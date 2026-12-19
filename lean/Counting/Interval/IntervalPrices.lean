import Counting.Interval.IntervalDual

open Finset Real
namespace RulerInterval
noncomputable section

def height (K : ℕ) (δ : ℝ) (x : ℕ) : ℝ := min (K:ℝ) ((x:ℝ)+δ*K)
def rate (K : ℕ) (_δ : ℝ) : ℝ := log K/K
def price (K : ℕ) (δ : ℝ) (x : ℕ) : ℝ :=
  if x ∈ Icc 1 K then log (height K δ x) + δ - rate K δ*x else 0

structure Ready (K : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1
  scale : 1 < δ*K
  slack : 40 ≤ δ*log K

variable {K : ℕ} {δ : ℝ}
local notation "H" => height K δ
local notation "W" => price K δ
local notation "β" => rate K δ

lemma Ready.kpos (h : Ready K δ) : 0 < (K:ℝ) := by
  by_contra! hh
  linarith [mul_nonpos_of_nonneg_of_nonpos h.pos.le hh,h.scale]

lemma Ready.floor (h : Ready K δ) (x : ℕ) : δ*K ≤ H x :=
  le_min (mul_le_of_le_one_left h.kpos.le h.small) (le_add_of_nonneg_left (by positivity))

lemma Ready.hp (h : Ready K δ) (x : ℕ) : 1 < H x := h.scale.trans_le (h.floor _)
lemma Ready.hcap (_h : Ready K δ) (x : ℕ) : H x ≤ K := min_le_left _ _
lemma Ready.big (h : Ready K δ) : 1 < (K:ℝ) := (h.hp K).trans_le (h.hcap K)
lemma Ready.bp (h : Ready K δ) : 0 < β := div_pos (log_pos h.big) h.kpos
lemma Ready.be (h : Ready K δ) : β*K = log K := div_mul_cancel₀ _ h.kpos.ne'
lemma Ready.bs (h : Ready K δ) : β ≤ 1 := by
  unfold rate
  rw [div_le_iff₀ h.kpos,one_mul]
  linarith [log_le_sub_one_of_pos h.kpos]

lemma Ready.lower (h : Ready K δ) {x : ℕ} (hx : x ∈ Icc 1 K) :
    β/2*((K:ℝ)-x) ≤ W x := by
  have hp := zero_lt_one.trans (h.hp x)
  have ht := log_le_sub_one_of_pos (div_pos h.kpos hp)
  rw [log_div h.kpos.ne' hp.ne'] at ht
  have hx' : (x:ℝ) ≤ K := by exact_mod_cast (mem_Icc.mp hx).2
  have hh : (x:ℝ) ≤ H x := le_min hx' (le_add_of_nonneg_right (mul_nonneg h.pos.le h.kpos.le))
  have hs : 2 ≤ β * H x := by
    have hb := mul_le_mul_of_nonneg_left (h.floor x) h.bp.le
    have hv := h.slack
    rw [← h.be] at hv
    linarith
  have hu : (K:ℝ)/H x - 1 ≤ β/2*((K:ℝ)-x) := by
    apply le_of_mul_le_mul_right _ hp
    rw [sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hx')]
  rw [price,if_pos hx]
  linarith [h.be,h.pos]

lemma Ready.nn (h : Ready K δ) (x : ℕ) : 0 ≤ W x := by
  by_cases hx : x ∈ Icc 1 K
  · exact le_trans (mul_nonneg (half_pos h.bp).le (sub_nonneg.mpr
      (Nat.cast_le.mpr (mem_Icc.mp hx).2))) (h.lower hx)
  · simp [price,hx]

def term (K : ℕ) (δ : ℝ) (y x : ℕ) :=
  height K δ x * exp (-(rate K δ*x + price K δ x + price K δ (x+y)))

lemma Ready.inside (h : Ready K δ) {x : ℕ} (hx : x ∈ Icc 1 K) (y : ℕ) :
    term K δ y x = exp (-δ) * exp (-(W (x+y))) := by
  have he : W x = log (H x)+δ-β*x := if_pos hx
  have hx' : 0 < H x := lt_trans zero_lt_one (h.hp _)
  rw [term,he,← exp_add]
  conv_lhs => lhs; rw [← exp_log hx']
  rw [← exp_add]
  congr 1
  ring

lemma Ready.far (h : Ready K δ) {x : ℕ} (hx : K < x) (y : ℕ) :
    term K δ y x ≤ (K:ℝ)*exp (-(β*x)) := by
  simp only [term,price,mem_Icc,show ¬x ≤ K by omega,show ¬x+y ≤ K by omega,
    and_false,if_false,add_zero]
  exact mul_le_mul_of_nonneg_right (h.hcap _) (exp_pos _).le

lemma Ready.near (h : Ready K δ) (y : ℕ) {x : ℕ} (hx : x ∈ Icc 1 (K-y)) :
    term K δ y x ≤ exp (-(β/2*(((K-y:ℕ):ℝ)-x))) := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  rw [h.inside (mem_Icc.mpr ⟨hl,by omega⟩),← exp_add,exp_le_exp,Nat.cast_sub (by omega : y ≤ K)]
  have hs := h.lower (x:=x+y) (mem_Icc.mpr ⟨by omega,by omega⟩)
  rw [Nat.cast_add] at hs
  linarith [h.pos]

end
end RulerInterval
#print axioms RulerInterval.Ready.near
#print axioms RulerInterval.Ready.far
