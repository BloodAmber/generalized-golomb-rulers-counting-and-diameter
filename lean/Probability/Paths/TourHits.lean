import Probability.Paths.JointHits

noncomputable section
open Classical Finset DisjointArcs
namespace TourFiber.Network
variable {m : ℕ} [NeZero m] {V C O I : Type}
variable (N : Network (ZMod m) O I V C)
variable (weight : V → ℕ) (d q : ℕ) (B : ℝ)

def allowed (v w : V) : Prop :=
  ∃ o i, N.src o = v ∧ N.dst i = w ∧ N.row o = N.col i

abbrev Run (V : Type) (q : ℕ) := Σ l : Fin (q+1), Fin (l.val+1) → V

def startV (t : Run (V:=V) q) (k : Fin t.1.val) := t.2 k.castSucc
def endV (t : Run (V:=V) q) (k : Fin t.1.val) := t.2 k.succ

def Qualifies (t : Run (V:=V) q) : Prop :=
  1 ≤ t.1.val ∧ (∑ k, weight (startV q t k)) = d ∧
    (∀ k, N.allowed (startV q t k) (endV q t k)) ∧
    ∀ k : Fin (t.1.val-1), B ≤ (N.degree (endV q t ⟨k.val,by omega⟩) : ℝ)

abbrev Paths := {t : Run (V:=V) q // N.Qualifies weight d q B t}

def lengths (t : N.Paths weight d q B) := t.val.1.val
def firsts (t : N.Paths weight d q B) := startV q t.val
def lasts (t : N.Paths weight d q B) := endV q t.val

def low (w : ZMod m → V) :=
  univ.filter (fun p => (N.degree (w p) : ℝ) < B)

theorem path_cover (hnext : ∀ p, N.next p = p + 1)
    {s : N.Experiment} {w : ZMod m → V} (reads : N.Reads w s)
    (hd : 0 < d) (p : ZMod m) (hp : p ∈ hitStarts (weight ∘ w) d q)
    (good : Disjoint (cyclicArc p (hitLength (weight ∘ w) d q p)) (N.low B w)) :
    ∃ t : N.Paths weight d q B, hitLength (weight ∘ w) d q p = t.val.1.val ∧
      ∀ k : Fin t.val.1.val, w (p + k.val) = startV q t.val k ∧
        w (p + k.val + 1) = endV q t.val k := by
  have hit := (mem_filter.mp hp).2
  obtain ⟨hmax,hsum⟩ := hitLength_spec hit
  let n := hitLength (weight ∘ w) d q p
  let t : Run (V:=V) q := ⟨⟨n,Nat.lt_succ_of_le hmax⟩,fun k => w (p + k.val)⟩
  have last (k : Fin n) : endV q t k = w (p+k.val+1) := by
    change w (p + ((k.val+1 : ℕ) : ZMod m)) = _
    simp [add_assoc]
  have ht : N.Qualifies weight d q B t := by
    refine ⟨one_le_hitLength hd hit, ?_, ?_, ?_⟩
    · unfold runWeight at hsum
      rw [← Fin.sum_univ_eq_sum_range] at hsum
      exact hsum
    · obtain ⟨e,_,src,step⟩ := reads
      intro k
      rw [last]
      let z := p + (k.val : ZMod m)
      refine ⟨e z, s.1.val (e z), src z, ?_, (s.1.property _).symm⟩
      rw [← s.2.property,step,src,hnext]
    · intro k
      rw [last]
      by_contra! h
      apply Finset.disjoint_left.mp good _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact mem_cyclicArc.mpr ⟨k.val+1,by change k.val+1 < t.1.val; omega,
        by simp [add_assoc]⟩
  exact ⟨⟨t,ht⟩,rfl,fun k => ⟨rfl,(last k).symm⟩⟩

#print axioms path_cover

variable [Fintype V] [Fintype C] [Fintype O] [Fintype I]

def lowSlots := univ.filter (fun o => (N.degree (N.src o) : ℝ) < B)

omit [Fintype V] [Fintype C] [Fintype I] in
theorem low_card {s : N.Experiment} {w : ZMod m → V}
    (h : N.Reads w s) :
    (N.low B w).card = (N.lowSlots B).card := by
  obtain ⟨e,_,src,_⟩ := h
  apply Finset.card_equiv e
  intro p
  simp [low,lowSlots,src]

def violation (h : ℕ) (s : N.Experiment) : Prop :=
  ∃ w, N.Reads w s ∧ h ≤ (hitStarts (weight ∘ w) d q).card

def mass : ℝ := ∑ t : N.Paths weight d q B,
  N.pathWeight (N.lengths weight d q B) (N.lasts weight d q B) t

theorem tour_hits (r h : ℕ)
    (hnext : ∀ p, N.next p = p + 1) (hw : ∀ v, 0 < weight v)
    (hd : 0 < d) (hq : q ≤ m)
    (hs : N.BalancedCells) (R : ℝ) (hr : 0 < R) (hb : 0 < B)
    (hc : ∀ v w, N.allowed v w → N.cellSize (N.block v w) = 1 ∨
      R ≤ (N.cellSize (N.block v w) : ℝ))
    (hu : 0 < 1 - ((r*q : ℕ) : ℝ)^2 / R)
    (hv : 0 < 1 - ((r*q : ℕ) : ℝ)^2 / B) :
    (Nat.card {s // N.violation weight d q h s} : ℝ) *
        (((h - q*(N.lowSlots B).card - 2*q*r)^r : ℕ) : ℝ) ≤ Nat.card N.Experiment *
      (loss (r*q) R * loss (r*q) B * (N.mass weight d q B)^r) := by
  refine N.joint_bound (N.lengths weight d q B) (N.firsts weight d q B)
    (N.lasts weight d q B) r q _ _ ?_ (fun t => Nat.le_of_lt_succ t.val.1.isLt)
    hs R B hr hb (fun t k => hc _ _ (t.property.2.2.1 k))
    (fun t k => t.property.2.2.2 k) hu hv
  rintro s ⟨w,reads,hits⟩
  refine le_trans ?_ (N.many_hits (N.lengths weight d q B) (N.firsts weight d q B)
    (N.lasts weight d q B) hnext (fun t => t.property.1) reads weight (fun p => hw _)
    d q r hd hq (N.low B w) (N.path_cover weight d q B hnext reads hd))
  rw [N.low_card B reads]
  exact Nat.pow_le_pow_left (by omega) r

#print axioms tour_hits
end TourFiber.Network
