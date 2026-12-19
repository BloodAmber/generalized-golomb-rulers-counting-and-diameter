import Diameter.Linear.Backward

noncomputable section
open Classical Finset TourFiber
namespace LMGraph
variable {K t : ℕ}

def unitCost (v : Vertex K t) : ℝ := (count v : ℝ)⁻¹

lemma prefixCost_rev (p : List (Vertex K t)) :
    prefixCost p = (p.reverse.tail.map unitCost).prod := by
  induction p with
  | nil => simp [prefixCost]
  | cons i l ih =>
    cases l with
    | nil => simp [prefixCost]
    | cons j l =>
      rw [prefixCost, ih, List.reverse_cons (a := i), List.tail_append_of_ne_nil (xs := (j :: l).reverse) (by simp)]
      simp [unitCost, mul_comm]

lemma chain_fn {n : ℕ} (f : Fin (n+1) → Vertex K t)
    (h : ∀ k : Fin n, edge (f k.castSucc) (f k.succ)) :
    (List.ofFn f).Chain' edge := by
  induction n with
  | zero => simp [List.ofFn_succ]
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun k => h k.succ)
    rw [List.ofFn_succ]
    rw [List.ofFn_succ] at ht ⊢
    exact List.chain'_cons.mpr ⟨h 0,ht⟩

lemma unit_prod {n : ℕ} (f : Fin (n+1) → Vertex K t) :
    ∏ k : Fin (n-1), unitCost (f ⟨k.val+1,by omega⟩) =
      ((List.ofFn (fun i : Fin n => f i.castSucc)).tail.map unitCost).prod := by
  cases n with
  | zero => simp
  | succ n =>
    rw [List.ofFn_succ, List.tail_cons, List.map_ofFn, List.prod_ofFn]
    rfl


structure Record (K t : ℕ) where
  hist : List (Vertex K t)
  last : Vertex K t
  dest : Vertex K t

namespace Record
variable (a : Record K t)
def word := a.hist.reverse ++ [a.last, a.dest]
def valid (d q : ℕ) : Prop :=
  a.hist ≠ [] ∧ a.hist.length ≤ q ∧ a.word.Chain' edge ∧
  (a.hist.map weight).sum + weight a.last = d
def cost := prefixCost a.hist * unitCost a.last

lemma word_injective : Function.Injective (word (K:=K) (t:=t)) := by
  rintro ⟨l,i,j⟩ ⟨l',i',j'⟩ h
  have he := congrArg List.reverse h
  simp [word] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  rfl

end Record

lemma vertices_injective (q : ℕ) :
    Function.Injective (fun a : Network.Run (Vertex K t) q => List.ofFn a.2) := by
  rintro ⟨n,f⟩ ⟨m,g⟩ h
  have he := congrArg List.length h
  simp only [List.length_ofFn] at he
  have hnm : n = m := Fin.ext (Nat.succ.inj he)
  subst m
  exact congrArg (Sigma.mk n) (List.ofFn_inj.mp h)

lemma weight_le (v : Vertex K t) : weight v ≤ K+2 := by
  unfold weight num
  have hv := v.isLt
  split_ifs at hv <;> omega

lemma extract {q d n : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) (hd : K+2 < d)
    (f : Fin (n+1) → Vertex K t)
    (h : ∀ k : Fin n, edge (f k.castSucc) (f k.succ))
    (hs : ∑ k : Fin n, weight (f k.castSucc) = d) :
    ∃ a : Record K t, a.valid d q ∧ a.word = List.ofFn f ∧
      a.cost = ∏ k : Fin (n-1), unitCost (f ⟨k.val+1,by omega⟩) := by
  let l := List.ofFn (fun k : Fin n => f k.castSucc)
  have hl : l.length = n := List.length_ofFn
  have hsum : (l.map weight).sum = d := by rw [show l = _ from rfl, List.map_ofFn, List.sum_ofFn]; exact hs
  have he : List.ofFn f = l ++ [f (Fin.last n)] := by
    rw [List.ofFn_succ', List.concat_eq_append]
  obtain ⟨j,p,hp⟩ : ∃ j p, l.reverse = j :: p := by
    cases hh : l.reverse with
    | nil => simp at hh; simp [hh] at hl; omega
    | cons j p => exact ⟨j,p,rfl⟩
  have hl' : l = p.reverse ++ [j] := by simpa using congrArg List.reverse hp
  have hlen : p.length + 1 = n := by simpa [hl'] using hl
  rw [hl'] at hsum
  simp at hsum
  have hne : p ≠ [] := by
    intro h0
    simp [h0] at hsum
    have := weight_le j
    omega
  let a : Record K t := ⟨p,j,f (Fin.last n)⟩
  have ha : a.word = List.ofFn f := by rw [he, hl']; simp [a, Record.word]
  refine ⟨a, ⟨hne, show p.length ≤ q by omega, ha.symm ▸ chain_fn f h, hsum⟩, ha, ?_⟩
  rw [unit_prod]
  change prefixCost p * unitCost j = (l.tail.map unitCost).prod
  rw [prefixCost_rev, hl', List.tail_append_of_ne_nil (by simpa)]
  simp

#print axioms extract

variable (hK : 2 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m]
local notation "G" => graph hK t b U
local notation "N" => Rectangles.network (graph hK t b U) m

include ht in
theorem path_data (q d : ℕ) (B : ℝ) (hd : K+2 < d) :
    ∃ S : Finset (Record K t), (∀ a ∈ S, a.valid d q) ∧
      (N).mass weight d q B = ∑ a ∈ S, a.cost := by
  let P := (N).Paths weight d q B
  have hex (s : P) : ∃ a : Record K t, a.valid d q ∧ a.word = List.ofFn s.val.2 ∧
      a.cost = (N).pathWeight ((N).lengths weight d q B) ((N).lasts weight d q B) s := by
    have ho := extract s.property.1 (Nat.le_of_lt_succ s.val.1.isLt) hd s.val.2
      (fun k => ((G).allowed_iff m _ _).mp (s.property.2.2.1 k)) s.property.2.1
    obtain ⟨a,ha,he,hc⟩ := ho
    refine ⟨a,ha,he,hc.trans ?_⟩
    unfold Network.pathWeight
    refine prod_congr rfl fun k _ => ?_
    have hdeg (v : Vertex K t) : (N).degree v = count v := in_degree hK ht b U v
    rw [hdeg]
    rfl
  choose f hf he hc using hex
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (vertices_injective q ((he x).symm.trans ((congrArg Record.word h).trans (he y))))
  refine ⟨univ.image f, ?_, ?_⟩
  · intro a ha
    obtain ⟨s,_,rfl⟩ := mem_image.mp ha
    exact hf s
  · rw [sum_image hi.injOn]
    exact sum_congr rfl fun s _ => (hc s).symm

#print axioms path_data
end LMGraph
