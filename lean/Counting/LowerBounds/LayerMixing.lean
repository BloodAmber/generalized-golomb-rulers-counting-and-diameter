import Counting.LowerBounds.LayerCount

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}
variable {B : Finset ℕ} {w : ℕ → ℝ} {L : ℕ}
local notation "J" => Icc L (k+s)
local notation "E" => edgeMix B w
local notation "P" => kernel J B w
local notation "M" => degree J B w
open Shannon Real RulerScaling WordMass
variable {i : ℕ} {W : ℕ → List ℕ → ℝ} {t : ℝ}

variable {j : ℕ}
def mixingCost (k s : ℕ) (w : ℕ → ℝ) := ((k:ℝ)+s)^2 / (w (k+s))^2
local notation "U" => ((k:ℝ)+s)
local notation "p" => w (k+s)
local notation "A" => mixingCost k s w
lemma Profile.balance (h : Profile k s L B w) (hi : i ∈ J) (hj : j ∈ J) :
    M i * P i j = M j * P j i := by
  rw [h.flux hi,h.flux hj]
  unfold edgeMix
  refine sum_congr rfl fun b _ => ?_
  simp only [block,Nat.add_comm i j,and_left_comm]

lemma Profile.minor (h : Profile k s L B w) (hi : i ∈ J) (hj : j ∈ J)
    (hs : k+s < i+j) : p / M i ≤ P i j := by
  apply div_le_div_of_nonneg_right _ (h.mass hi).1.le
  unfold edgeMix
  apply le_trans _ (single_le_sum (fun b hb => mul_nonneg (h.nonneg b hb)
    (show 0 ≤ block b i j by unfold block; split <;> norm_num)) h.top)
  simp [block,(mem_Icc.mp hi).2,(mem_Icc.mp hj).2,hs]

lemma Profile.floor_mass (h : Profile k s L B w) (hi : i ∈ J) : p * L ≤ M i := by
  have ht : p * L ≤ ∑ j ∈ J, p * block (k+s) i j := by
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ h.top_pos.le
    unfold block
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hs : Ioc (k+s-L) (k+s) ⊆ (J).filter
        (fun j => i ≤ k+s ∧ j ≤ k+s ∧ k+s < i+j) := by
      intro j hj
      have := h.narrow
      have := h.small
      have := h.pos
      simp only [mem_Ioc,mem_Icc,mem_filter] at hj hi ⊢
      omega
    apply Nat.cast_le.mpr
    exact le_trans (by rw [Nat.card_Ioc]; have := (mem_Icc.mp hi).1; have := (mem_Icc.mp hi).2; omega)
      (card_le_card hs)
  apply ht.trans
  exact sum_le_sum fun j _ => single_le_sum (fun b hb => mul_nonneg (h.nonneg b hb)
    (show 0 ≤ block b i j by unfold block; split <;> norm_num)) h.top

theorem Profile.two_step (h : Profile k s L B w) (hi : i ∈ J) (hj : j ∈ J) :
    M j / A ≤ ∑ y ∈ J, P i y * P y j := by
  let S := Icc (max L (max (k+s+1-i) (k+s+1-j))) (k+s)
  have hs : S ⊆ J := by
    intro y hy
    simp only [S,mem_Icc] at hy ⊢
    omega
  have hc : S.card = min (min i j) (k+s+1-L) := by
    unfold S
    rw [Nat.card_Icc]
    omega
  have hn := h.top_pos
  have hu (x : ℕ) : M x ≤ ((k+s+1-L:ℕ):ℝ) := by
    have ht := sum_le_sum (s:=J) (fun y _ => (h.range x y).2)
    rwa [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc] at ht
  obtain ⟨hp,hp'⟩ := h.mass hi
  obtain ⟨hq,hq'⟩ := h.mass hj
  have hK := hp.trans_le hp'
  have hm : M i * M j ≤ S.card * U := by
    have hv : min (M i) (M j) ≤ S.card := by
      rw [hc,Nat.cast_min,Nat.cast_min]
      exact le_min (min_le_min (h.degree_le i) (h.degree_le j))
        ((min_le_left _ _).trans (hu i))
    rcases le_total (M i) (M j) with he|he
    · rw [min_eq_left he] at hv
      exact mul_le_mul hv hq' hq.le (by positivity)
    rw [min_eq_right he] at hv
    rw [mul_comm]
    exact mul_le_mul hv hp' hp.le (by positivity)
  calc
    _ ≤ ∑ _y ∈ S, p / M i * (p / U) := by
      rw [sum_const,nsmul_eq_mul,mixingCost]
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ U*p^2 by positivity)]
    _ ≤ ∑ y ∈ S, P i y * P y j := by
      refine sum_le_sum fun y hy => ?_
      have hym := hs hy
      simp only [S,mem_Icc] at hy
      apply mul_le_mul (h.minor hi hym (by omega)) _ (by positivity) (h.nn hi y)
      exact (div_le_div_of_nonneg_left hn.le (h.mass hym).1 (h.mass hym).2).trans
          (h.minor hym hj (by omega))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun y hy _ => mul_nonneg (h.nn hi _) (h.nn hy _))

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.two_step
