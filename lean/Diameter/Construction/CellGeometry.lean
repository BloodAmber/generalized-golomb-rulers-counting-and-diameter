import Probability.Paths.Rectangles
import Probability.Paths.Switching

noncomputable section
open Classical Finset
namespace TourFiber.Rectangles
variable {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : Rectangles V C) (i j : V)

def rowCell : Finset G.Arc := univ.filter fun e => G.color e = G.key i j ∧ e.val.1 = i
def colCell : Finset G.Arc := univ.filter fun e => G.color e = G.key i j ∧ e.val.2 = j

lemma cell_size :
    (G.rowCell i j).card * (G.colCell i j).card ≤
      (univ.filter fun e => G.color e = G.key i j).card := by
  rw [← card_product]
  let S := G.rowCell i j ×ˢ G.colCell i j
  have facts (x : G.Arc × G.Arc) (hx : x ∈ S) :
      G.color x.1 = G.key i j ∧ x.1.val.1 = i ∧
      G.color x.2 = G.key i j ∧ x.2.val.2 = j := by
    obtain ⟨a,b⟩ := mem_product.mp hx
    exact ⟨(mem_filter.mp a).2.1, (mem_filter.mp a).2.2, (mem_filter.mp b).2⟩
  have cross' (x : G.Arc × G.Arc) (hx : x ∈ S) :
      G.edge x.2.val.1 x.1.val.2 ∧ G.key x.2.val.1 x.1.val.2 = G.key i j := by
    obtain ⟨ha,_,hb,_⟩ := facts x hx
    have h := G.cross x.2.property x.1.property (hb.trans ha.symm)
    exact ⟨h.1, h.2.trans hb⟩
  refine card_le_card_of_injOn (fun x : G.Arc × G.Arc =>
    if hx : x ∈ S then (⟨(x.2.val.1,x.1.val.2), (cross' x hx).1⟩ : G.Arc) else x.1) ?_ ?_
  · intro x hx
    change x ∈ S at hx
    simp only [dif_pos hx]
    exact mem_filter.mpr ⟨mem_univ _, (cross' x hx).2⟩
  · intro x hx y hy he
    change x ∈ S at hx
    change y ∈ S at hy
    simp only [dif_pos hx, dif_pos hy] at he
    obtain ⟨h1,h2⟩ := Prod.mk.inj (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext (Prod.ext ((facts x hx).2.1.trans (facts y hy).2.1.symm) h2))
      (Subtype.ext (Prod.ext h1 ((facts x hx).2.2.2.trans (facts y hy).2.2.2.symm)))

def mult (p : Maps G.color G.color) :=
  (univ.filter fun e => e.val.1 = i ∧ (p.val e).val.2 = j).card

lemma mult_hits (p : Maps G.color G.color) :
    G.mult i j p = (Switch.hits (G.rowCell i j) (G.colCell i j) p).card := by
  unfold mult
  congr 1
  ext e
  simp only [Switch.hits, mem_inter, Switch.mem_pre, rowCell, colCell, mem_filter,
    mem_univ, true_and, p.property]
  constructor
  · rintro ⟨rfl,rfl⟩
    have h := (G.cross e.property (p.val e).property (p.property e).symm).2
    exact ⟨⟨h.symm,rfl⟩,h.symm,rfl⟩
  · exact fun h => ⟨h.1.2,h.2.2⟩

theorem mult_tail (k : ℕ) :
    (univ.filter fun p => k ≤ G.mult i j p).card * k.factorial ≤
      Fintype.card (Maps G.color G.color) := by
  simp_rw [G.mult_hits]
  exact Switch.factorial_tail (G.key i j) (G.rowCell i j) (G.colCell i j)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.1)
    (G.cell_size i j) k

#print axioms mult_tail

theorem max_tail (k : ℕ) :
    (univ.filter fun p => ∃ i j, k ≤ G.mult i j p).card * k.factorial ≤
      Fintype.card V ^ 2 * Fintype.card (Maps G.color G.color) := by
  let T (v : V × V) := univ.filter fun p => k ≤ G.mult v.1 v.2 p
  have hsub : (univ.filter fun p => ∃ i j, k ≤ G.mult i j p) ⊆ univ.biUnion T := by
    intro p hp
    obtain ⟨i,j,h⟩ := (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  calc
    _ ≤ (∑ v, (T v).card) * k.factorial :=
      Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _v : V × V, Fintype.card (Maps G.color G.color) := by
      rw [sum_mul]
      exact sum_le_sum fun v _ => G.mult_tail v.1 v.2 k
    _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, smul_eq_mul, sq]

#print axioms max_tail
end TourFiber.Rectangles
