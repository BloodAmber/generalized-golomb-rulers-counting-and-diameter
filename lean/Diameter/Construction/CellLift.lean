import Diameter.Construction.CellSample

noncomputable section
namespace RulerGrid
open Finset Real
variable {h N : ℕ} {A : Finset ℕ}

def index (N x : ℕ) : Fin (N+1) := ⟨min x N,by omega⟩
abbrev Draw (N h : ℕ) := Fin (N+1) → Fin h

def lifted (σ : Draw N h) (x : ℕ) := h*x + (σ (index N x)).val

lemma lift_strict (σ : Draw N h) : StrictMono (lifted σ) := by
  intro x y hxy
  have h1 := Nat.mul_le_mul_left h (show x+1 ≤ y by omega)
  rw [Nat.mul_add,Nat.mul_one] at h1
  unfold lifted
  have := (σ (index N x)).isLt
  omega

lemma lift_gap (σ : Draw N h) {x y : ℕ} (hxy : x < y) (d : ℕ) :
    lifted σ y - lifted σ x = d ↔
      d + (σ (index N x)).val = h*(y-x) + (σ (index N y)).val := by
  have hx := lift_strict σ hxy
  unfold lifted at *
  rw [Nat.mul_sub]
  have hm := Nat.mul_le_mul_left h hxy.le
  omega

def targetHit (h d k : ℕ) (s t : Fin h) : ℝ :=
  if d+s.val = h*k+t.val then 1 else 0

lemma mean_hit (hh : 0 < h) (d k : ℕ) :
    avg (fun s => avg (targetHit h d k s)) = kernel h d k / (h:ℝ)^2 := by
  simp only [avg,Fintype.card_fin,← sum_div,div_div,← sq]
  rw [jitter_identity hh]
  simp only [targetHit]
  rw [← Fin.sum_univ_eq_sum_range (fun s => ∑ t ∈ range h,
    if d+s=h*k+t then (1:ℝ) else 0) h]
  simp_rw [← Fin.sum_univ_eq_sum_range (fun t => if d+_ = h*k+t then (1:ℝ) else 0) h]

def trial (N h : ℕ) (d x y : ℕ) (σ : Draw N h) :=
  if x < y then targetHit h d (y-x) (σ (index N x)) (σ (index N y)) else 0

lemma lift_count (A : Finset ℕ) (σ : Draw N h) (d : ℕ) :
    (pairs (A.image (lifted σ)) d:ℝ) = ∑ x ∈ A, ∑ y ∈ A, trial N h d x y σ := by
  rw [← energy_count,energy,sum_image (lift_strict σ).injective.injOn]
  apply sum_congr rfl
  intro x _
  rw [sum_image (lift_strict σ).injective.injOn]
  apply sum_congr rfl
  intro y _
  by_cases hxy : x < y
  · simp [trial,hxy,lift_strict σ hxy,lift_gap σ hxy,targetHit]
  · simp [trial,hxy,mt (lift_strict σ).lt_iff_lt.mp hxy]

theorem lift_average (ha : A ⊆ range N) (hh : 0 < h) (d : ℕ) :
    avg (fun σ : Draw N h => (pairs (A.image (lifted σ)) d:ℝ)) = jitterMean A h d := by
  haveI : NeZero h := ⟨hh.ne'⟩
  simp_rw [lift_count]
  rw [avg_sum A (fun x σ => ∑ y ∈ A, trial N h d x y σ),jitterMean,energy,sum_div]
  apply sum_congr rfl
  intro x hx
  rw [avg_sum A (fun y => trial N h d x y),sum_div]
  apply sum_congr rfl
  intro y hy
  unfold trial
  by_cases hxy : x < y
  · have hne : index N x ≠ index N y := by
      have hx' := mem_range.mp (ha hx)
      have hy' := mem_range.mp (ha hy)
      intro he
      have := congrArg Fin.val he
      simp [index,min_eq_left hx'.le,min_eq_left hy'.le] at this
      omega
    simp only [hxy,if_true]
    rw [pair_avg _ _ hne (targetHit h d (y-x)),mean_hit hh]
  · simp [hxy,avg_const]

end RulerGrid
#print axioms RulerGrid.lift_average
#print axioms RulerGrid.lift_count
