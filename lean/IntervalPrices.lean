import IntervalDual

open Finset Real
namespace RulerInterval
noncomputable section

def height (K : ℕ) (δ : ℝ) (x : ℕ) : ℝ := max (δ*K) ((min x K:ℕ):ℝ)
def rate (K : ℕ) (δ : ℝ) : ℝ := log (δ*K)/K
def price (K : ℕ) (δ : ℝ) (x : ℕ) : ℝ :=
  if x ∈ Icc 1 K then log (height K δ x) + δ - rate K δ*x else 0

structure Ready (K : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1
  scale : 1 < δ*K
  slack : 6 ≤ δ^3*log (δ*K)

variable {K : ℕ} {δ : ℝ}
local notation "H" => height K δ
local notation "W" => price K δ
local notation "β" => rate K δ

lemma Ready.kpos (h : Ready K δ) : 0 < (K:ℝ) := by
  by_contra! hh
  linarith [mul_nonpos_of_nonneg_of_nonpos h.pos.le hh,h.scale]

lemma Ready.hp (h : Ready K δ) (x : ℕ) : 1 < H x :=
  h.scale.trans_le (le_max_left _ _)

lemma Ready.hcap (h : Ready K δ) (x : ℕ) : H x ≤ K :=
  max_le (mul_le_of_le_one_left h.kpos.le h.small) (Nat.cast_le.mpr (min_le_right _ _))

lemma Ready.bp (h : Ready K δ) : 0 < β := div_pos (log_pos h.scale) h.kpos
lemma Ready.be (h : Ready K δ) : β*K = log (δ*K) := div_mul_cancel₀ _ h.kpos.ne'
lemma Ready.bs (h : Ready K δ) : β ≤ 1 := by
  unfold rate
  rw [div_le_iff₀ h.kpos,one_mul]
  linarith [log_le_sub_one_of_pos (by linarith [h.scale] : 0 < δ*K),
    mul_le_of_le_one_left h.kpos.le h.small]

lemma Ready.lower (h : Ready K δ) {x : ℕ} (hx : x ∈ Icc 1 K) :
    β*((K:ℝ)-x) ≤ W x := by
  have hh := log_le_log (show 0 < δ*K by linarith [h.scale])
    (le_max_left (δ*K) ((min x K:ℕ):ℝ))
  rw [price,if_pos hx,mul_sub,h.be]
  unfold height
  linarith [h.pos]

lemma Ready.nn (h : Ready K δ) (x : ℕ) : 0 ≤ W x := by
  by_cases hx : x ∈ Icc 1 K
  · exact le_trans (mul_nonneg h.bp.le (sub_nonneg.mpr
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
    term K δ y x ≤ exp (-(β*(((K-y:ℕ):ℝ)-x))) := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  rw [h.inside (mem_Icc.mpr ⟨hl,by omega⟩),← exp_add,exp_le_exp,Nat.cast_sub (by omega : y ≤ K)]
  have hs := h.lower (x:=x+y) (mem_Icc.mpr ⟨by omega,by omega⟩)
  rw [Nat.cast_add] at hs
  linarith [h.pos]

end
end RulerInterval
#print axioms RulerInterval.Ready.near
#print axioms RulerInterval.Ready.far
