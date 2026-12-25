import Probability.Paths.Rectangles

noncomputable section
open Classical Finset TourFiber
namespace LMGraph

abbrev Vertex (K t : ℕ) := Fin (K + if t = 0 then 0 else 1)
variable {K t : ℕ}

def num (i : Vertex K t) := i.val + 1

def edge (i j : Vertex K t) : Prop :=
  (num i ≤ K ∧ num j ≤ K ∧ K < num i + num j ∧
    (num i + num j ≠ K+1 ∨ t < num i)) ∨
  (num i ≤ t ∧ num j = K+1) ∨
  (num i = K+1 ∧ num j ≤ K ∧ K+1 ≤ t + num j)

def idx (b : ℕ) (i : Vertex K t) : Vertex K t :=
  ⟨i.val / b, lt_of_le_of_lt (Nat.div_le_self _ _) i.isLt⟩

abbrev Pair (K t : ℕ) := Vertex K t × Vertex K t
abbrev Color (K t : ℕ) := Pair K t ⊕ Pair K t

def square (b U : ℕ) (a c : Vertex K t) : Prop :=
  Nat.card {i // idx b i = a} = b ∧ Nat.card {j // idx b j = c} = b ∧
    ∀ i j, idx b i = a → idx b j = c →
      U < num i ∧ num i < K ∧ U < num j ∧ num j < K ∧ K+1+U < num i + num j

def key (b U : ℕ) (i j : Vertex K t) : Color K t :=
  if square b U (idx b i) (idx b j) then Sum.inl (idx b i,idx b j)
  else Sum.inr (i,j)

theorem square_edge {b U : ℕ} {a c i j : Vertex K t}
    (h : square b U a c) (hi : idx b i = a) (hj : idx b j = c) : edge i j := by
  obtain ⟨_,h1,_,h2,h3⟩ := h.2.2 i j hi hj
  exact Or.inl ⟨h1.le,h2.le,by omega,Or.inl (by omega)⟩

theorem cross (b U : ℕ) {i j k l : Vertex K t} (e : edge i j)
    (h : key b U i j = key b U k l) :
    edge i l ∧ key b U i l = key b U i j := by
  unfold key at *
  split_ifs at h with h1 h2 h3
  · obtain ⟨_,hl⟩ := Prod.mk.inj (Sum.inl.inj h)
    exact ⟨square_edge h1 rfl hl.symm, by rw [← hl, if_pos h1, if_pos h1]⟩
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact ⟨e,rfl⟩

def top (hK : 2 ≤ K) (t : ℕ) : Vertex K t := ⟨K-1,by omega⟩

def graph (hK : 2 ≤ K) (t b U : ℕ) : Rectangles (Vertex K t) (Color K t) where
  edge := edge
  key := key b U
  cross := fun e _ h => cross b U e h
  root := top hK t
  loop := by
    have h : num (top hK t) = K := by unfold num top; simp; omega
    unfold edge
    rw [h]
    omega
  fixed := by
    intro j _ h
    have hn (v : Vertex K t) : ¬square b U (idx b (top hK t)) (idx b v) := by
      intro hs
      have he := (hs.2.2 _ _ rfl rfl).2.1
      change K-1+1 < K at he
      omega
    simp only [key, if_neg (hn _), Sum.inr.injEq, Prod.mk.injEq] at h
    exact h.2

#print axioms graph

variable (hK : 2 ≤ K) (b U m : ℕ) [NeZero m]

theorem size (i j : Vertex K t) (he : edge i j) :
    let N := (graph hK t b U).network m
    N.cellSize (N.block i j) = 1 ∨ b^2 ≤ N.cellSize (N.block i j) := by
  let G := graph hK t b U
  let T := {e : G.Arc // key b U e.val.1 e.val.2 = key b U i j}
  change Nat.card T = 1 ∨ b^2 ≤ Nat.card T
  by_cases h : square b U (idx b i) (idx b j)
  · right
    let A := {v // idx b v = idx b i}
    let D := {v // idx b v = idx b j}
    let F (p : A × D) : T :=
      ⟨⟨(p.1.val,p.2.val),square_edge h p.1.property p.2.property⟩, by
        change key b U p.1.val p.2.val = _
        simp only [key,p.1.property,p.2.property,if_pos h]⟩
    have inj : Function.Injective F := by
      intro p z heq
      have he' : (p.1.val,p.2.val) = (z.1.val,z.2.val) :=
        congrArg (fun e : T => e.val.val) heq
      exact Prod.ext (Subtype.ext (Prod.mk.inj he').1) (Subtype.ext (Prod.mk.inj he').2)
    have e := Nat.card_le_card_of_injective F inj
    rw [Nat.card_prod,show Nat.card A = b from h.1,show Nat.card D = b from h.2.1] at e
    simpa [sq] using e
  · left
    let root : T := ⟨⟨(i,j),he⟩,rfl⟩
    have u : ∀ x : T, x = root := by
      rintro ⟨⟨⟨v,w⟩,e⟩,k⟩
      change key b U v w = key b U i j at k
      unfold key at k
      rw [if_neg h] at k
      split at k
      · contradiction
      · exact Subtype.ext (Subtype.ext (Sum.inr.inj k))
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => (u x).trans (u y).symm⟩,⟨root⟩⟩

#print axioms size

def weight (v : Vertex K t) := num v + 1

theorem lm_joint_hits (t d q r threshold : ℕ) (B : ℝ)
    (hd : 0 < d) (hq : q ≤ m) (hb : 0 < b) (hB : 0 < B)
    (hu : 0 < 1 - ((r*q : ℕ) : ℝ)^2 / (b : ℝ)^2)
    (hv : 0 < 1 - ((r*q : ℕ) : ℝ)^2 / B) :
    let N := (graph hK t b U).network m
    (Nat.card {s // N.violation weight d q threshold s} : ℝ) *
      (((threshold - q*(N.lowSlots B).card - 2*q*r)^r : ℕ) : ℝ) ≤ Nat.card N.Experiment *
      (loss (r*q) ((b : ℝ)^2) * loss (r*q) B * (N.mass weight d q B)^r) := by
  let G := graph hK t b U
  refine (G.network m).tour_hits weight d q B r threshold (fun _ => rfl)
    (fun _ => Nat.succ_pos _) hd hq (G.balanced m) _ (by positivity) hB ?_ hu hv
  intro i j hij
  rcases size hK b U m i j ((G.allowed_iff m i j).mp hij) with e|e
  · exact Or.inl e
  · right
    exact_mod_cast e

#print axioms lm_joint_hits
end LMGraph
