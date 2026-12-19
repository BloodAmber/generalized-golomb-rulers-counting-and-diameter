import Diameter.Construction.CellMatching

noncomputable section
namespace RulerGrid
open Finset Real
variable {N h d : ℕ} {A : Finset ℕ}
abbrev Color := Fin 2 × Fin 2
abbrev Edge := ℕ × ℕ

def edges (A : Finset ℕ) (h d : ℕ) :=
  (A ×ˢ A).filter fun e => e.1 < e.2 ∧ d/h ≤ e.2-e.1 ∧ e.2-e.1 ≤ d/h+1

def color (e : Edge) : Color :=
  (⟨(e.2-e.1)%2,by omega⟩,⟨(e.1/(e.2-e.1))%2,by omega⟩)

def group (A : Finset ℕ) (h d : ℕ) (c : Color) :=
  (edges A h d).filter fun e => color e = c

lemma parity (x k : ℕ) (hk : 0 < k) : (x+k)/k%2 ≠ x/k%2 := by
  rw [Nat.add_div_right _ hk]
  omega

lemma color_matching (ha : A ⊆ range N) (h d : ℕ) (c : Color) :
    matching (group A h d c) (fun e => index N e.1) (fun e => index N e.2) := by
  have hn (e : Edge) (he : e ∈ group A h d c) :
      (index N e.1).val = e.1 ∧ (index N e.2).val = e.2 := by
    have ht := mem_product.mp (mem_filter.mp (mem_filter.mp he).1).1
    exact ⟨min_eq_left (mem_range.mp (ha ht.1)).le,min_eq_left (mem_range.mp (ha ht.2)).le⟩
  constructor
  · intro e he hh
    have := congrArg Fin.val hh
    have ht := hn e he
    have hl := (mem_filter.mp (mem_filter.mp he).1).2.1
    dsimp only at this
    omega
  intro e he f hf hne
  have he' := hn e he
  have hf' := hn f hf
  have hc := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
  obtain ⟨he1,he2,he3⟩ := (mem_filter.mp (mem_filter.mp he).1).2
  obtain ⟨hf1,hf2,hf3⟩ := (mem_filter.mp (mem_filter.mp hf).1).2
  have h1 : (e.2-e.1)%2 = (f.2-f.1)%2 := congrArg (fun x : Color => x.1.val) hc
  have h2 : e.1/(e.2-e.1)%2 = f.1/(f.2-f.1)%2 := congrArg (fun x : Color => x.2.val) hc
  have hk : f.2-f.1 = e.2-e.1 := by omega
  rw [hk] at h2
  have hi : f.1 ≠ e.1 := by intro h; exact hne (Prod.ext h (by omega))
  have hj : f.1 ≠ e.2 := by
    intro h
    exact parity e.1 (e.2-e.1) (by omega) (by rwa [show e.1+(e.2-e.1)=f.1 by omega,eq_comm])
  have hl : f.2 ≠ e.1 := by
    intro h
    exact parity f.1 (e.2-e.1) (by omega) (by rwa [show f.1+(e.2-e.1)=e.1 by omega])
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> intro ht <;> have := congrArg Fin.val ht <;> omega

def groupCount (A : Finset ℕ) (d : ℕ) (c : Color) (σ : Draw N h) :=
  ∑ e ∈ group A h d c, targetHit h d (e.2-e.1) (σ (index N e.1)) (σ (index N e.2))

lemma color_total (A : Finset ℕ) (d : ℕ) (σ : Draw N h) :
    ∑ c, groupCount A d c σ = (pairs (A.image (lifted σ)) d:ℝ) := by
  unfold groupCount group
  rw [sum_fiberwise_of_maps_to (fun e _ => mem_univ (color e)),lift_count,edges,sum_filter,
    sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  dsimp only
  by_cases hxy : x < y
  · rw [trial,if_pos hxy]
    split
    · rfl
    next hn =>
      symm
      apply if_neg
      intro he
      let s := (σ (index N x)).val
      let t := (σ (index N y)).val
      have hs : s < h := (σ (index N x)).isLt
      have ht : t < h := (σ (index N y)).isLt
      change d+s = h*(y-x)+t at he
      have hh : 0 < h := by omega
      have hx : (d+s)/h = y-x := by
        rw [he,add_comm,Nat.add_mul_div_left _ _ hh,Nat.div_eq_of_lt ht,zero_add]
      have h1 : d/h ≤ (d+s)/h := Nat.div_le_div_right (by omega)
      have h2 : (d+s)/h ≤ (d+h)/h := Nat.div_le_div_right (by omega)
      rw [Nat.add_div_right _ hh] at h2
      exact hn ⟨hxy,by omega,by omega⟩
  · simp [hxy,trial]

end RulerGrid
#print axioms RulerGrid.color_matching
#print axioms RulerGrid.color_total
