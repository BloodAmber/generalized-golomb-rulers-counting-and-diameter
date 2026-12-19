import Diameter.Grid.CellKernel

noncomputable section
namespace RulerGrid
open Finset Real
variable {h k d : ℕ} {p : ℝ}

lemma phase_identity (hh : 0 < h) (d k s : ℕ) :
    (if (d+s)/h = k then (1:ℝ) else 0) =
      ∑ t ∈ range h, if d+s = h*k+t then (1:ℝ) else 0 := by
  have hd (t : ℕ) (ht : t ∈ range h) (he : d+s = h*k+t) : (d+s)/h = k := by
    rw [he,add_comm,Nat.add_mul_div_left _ _ hh,Nat.div_eq_of_lt (mem_range.mp ht),zero_add]
  split
  next hk =>
    have hr := Nat.mod_add_div (d+s) h
    rw [hk] at hr
    rw [sum_eq_single_of_mem ((d+s)%h) (mem_range.mpr (Nat.mod_lt _ hh))]
    · rw [if_pos (by omega : d+s = h*k+(d+s)%h)]
    · intro t _ ht
      exact if_neg (by intro he; apply ht; omega)
  next hk =>
    exact (sum_eq_zero (fun t ht => if_neg (fun he => hk (hd t ht he)))).symm

theorem jitter_identity (hh : 0 < h) (d k : ℕ) :
    kernel h d k = ∑ s ∈ range h, ∑ t ∈ range h,
      if d+s = h*k+t then (1:ℝ) else 0 :=
  sum_congr rfl fun s _ => phase_identity hh d k s

theorem jitter_bound (hh : 0 < h) (hd : 0 < d) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : Finset ℕ) :
    ∑ k ∈ S, (k:ℝ)^p * kernel h d k ≤ h*((d:ℝ)/h)^p := by
  simp only [kernel,mul_sum]
  rw [sum_comm]
  have hm : ∑ s ∈ range h, (((d+s)/h:ℕ):ℝ) = (range h).card*((d:ℝ)/h) := by
    rw [floor_mean hh,card_range,mul_div_cancel₀ _ (by positivity)]
  refine le_trans ?_ ((power_average _ _ hp hp' (by positivity) (fun _ _ => by positivity) hm).trans_eq
    (by rw [card_range]))
  apply sum_le_sum
  intro s _
  by_cases hs : (d+s)/h ∈ S
  · rw [sum_eq_single_of_mem _ hs]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [sum_eq_zero (fun j hj => by simp [show (d+s)/h ≠ j by rintro rfl; contradiction])]
    positivity

lemma coarsen_sum (hh : 0 < h) (hk : 1 ≤ k) (S : Finset ℕ)
    (u : ℕ → ℝ) (hu : ∀ d, 0 ≤ u d) :
    ∑ d ∈ S, u d * kernel h d k ≤
      ∑ s ∈ range h, ∑ t ∈ range h, u (h*k+t-s) := by
  simp only [jitter_identity hh,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro s hs
  rw [sum_comm]
  apply sum_le_sum
  intro t ht
  have hh' : s < h*k := (mem_range.mp hs).trans_le (Nat.le_mul_of_pos_right h hk)
  by_cases ha : h*k+t-s ∈ S
  · rw [sum_eq_single_of_mem _ ha]
    · rw [if_pos (by omega : h*k+t-s+s = h*k+t),mul_one]
    · intro j _ hj
      simp [show j+s ≠ h*k+t by omega]
  · rw [sum_eq_zero (fun j hj => by simp [show j+s ≠ h*k+t by
        intro he; exact ha (by rwa [show h*k+t-s = j by omega])])]
    exact hu _

theorem coarsen_bound (hh : 0 < h) (hk : 1 ≤ k) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : Finset ℕ) :
    ∑ d ∈ S, (d:ℝ)^p * kernel h d k ≤ (h:ℝ)^2*((h:ℝ)*k)^p := by
  apply (coarsen_sum hh hk S (fun d => (d:ℝ)^p) (by intro; positivity)).trans
  let T := range h ×ˢ range h
  let x := fun i : ℕ × ℕ => ((h*k+i.2-i.1:ℕ):ℝ)
  have he : ∑ i ∈ T, x i = T.card*((h:ℝ)*k) := by
    have hr : ∑ i ∈ T, x i = ∑ i ∈ T, ((h:ℝ)*k + i.2 - i.1) := by
      apply sum_congr rfl
      intro i hi
      have hs := mem_range.mp (mem_product.mp hi).1
      have hh' := Nat.le_mul_of_pos_right h hk
      unfold x
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_mul]
    have ht : (∑ i ∈ T, (i.2:ℝ)) = ∑ i ∈ T, (i.1:ℝ) := by
      unfold T
      rw [sum_product,sum_product,sum_comm]
    rw [hr,sum_sub_distrib,sum_add_distrib,ht,sum_const,nsmul_eq_mul]
    ring
  have ht := power_average T x hp hp' (by positivity) (fun i _ => Nat.cast_nonneg _) he
  unfold T x at ht
  rw [sum_product,card_product,card_range,Nat.cast_mul,← sq] at ht
  exact ht

end RulerGrid
#print axioms RulerGrid.jitter_identity
#print axioms RulerGrid.jitter_bound
#print axioms RulerGrid.coarsen_bound
