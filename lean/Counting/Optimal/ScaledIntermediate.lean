import Diameter.Linear.Intermediate
import Counting.Optimal.PowerBounds

noncomputable section
open Classical TourFiber Greedy Real LMGraph
namespace LMScale

def blocks (K : ℕ) := ⌊base K ^ 48⌋₊
def cutoff (K : ℕ) := ⌊base K ^ 102⌋₊
def lengthCap (K : ℕ) := ⌈50 * log K ^ 2⌉₊

lemma floor_big {x : ℝ} (hx : 100000 ≤ x) (n : ℕ) (hn : 0 < n) :
    x^n / 2 ≤ (⌊x^n⌋₊ : ℝ) := by
  have h := hx.trans (le_self_pow₀ (by linarith) hn.ne')
  linarith [Nat.lt_floor_add_one (x^n)]

lemma length_cap {K m d : ℕ} (hK : 30 ≤ K)
    (hm : K*(K+1)/2 ≤ m) (hl : 12000000 ≤ log K)
    (hd : (d : ℝ) ≤ 20*K*log K^2) :
    lengthCap K ≤ m ∧ d < ((lengthCap K+1)/2)*(K+3) := by
  have hk : (30 : ℝ) ≤ K := by exact_mod_cast hK
  have hx := base_large K hl
  have hx' : 100000 ≤ base K := by nlinarith
  have hq : 50 * log K ^ 2 ≤ (lengthCap K : ℝ) := Nat.le_ceil _
  have hq' : (lengthCap K : ℝ) ≤ 50 * log K ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hkk := base_pow K (by omega)
  have hh := pow_le_pow_right₀ (show 1 ≤ base K by linarith) (by decide : 2 ≤ 120)
  have hqm : (lengthCap K : ℝ) ≤ K := by nlinarith
  have hkm : K ≤ m := le_trans (Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
    (by nlinarith : K*2 ≤ K*(K+1))) hm
  refine ⟨le_trans (by exact_mod_cast hqm) hkm, ?_⟩
  let p := (lengthCap K+1)/2
  have hp : (lengthCap K : ℝ) ≤ 2*(p : ℝ) := by
    exact_mod_cast (show lengthCap K ≤ 2*p by unfold p; omega)
  have he : 20 * log K^2 < (p : ℝ) := by nlinarith
  have h0 := mul_lt_mul_of_pos_right he (show (0 : ℝ) < K by linarith)
  have hf : (d : ℝ) < p * ((K : ℝ)+3) := by nlinarith [Nat.cast_nonneg (α:=ℝ) p]
  exact_mod_cast hf

#print axioms length_cap

variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (m : ℕ) [NeZero m]
local notation "N" => Rectangles.network (graph hK t (blocks K) (cutoff K)) m

include ht in
theorem scaled_intermediate (hm : m = K*(K+1)/2+t) (h30 : 30 ≤ K)
    (hl : 12000000 ≤ log K) (d : ℕ) (hd : K+4+cutoff K ≤ d)
    (hd' : (d : ℝ) ≤ 20*K*log K^2) :
    (Nat.card {s : (N).Experiment // ∃ x, (N).Reads x s ∧
      d-1 ≤ (segSums (Network.readGaps weight x)).count d} : ℝ) /
      Nat.card (N).Experiment ≤ 4 / (K : ℝ)^10 := by
  let x := base K
  let r := ⌈x^20⌉₊
  let B := ⌊x^45⌋₊
  let q := lengthCap K
  let ξ := 1 / (10*x^18)
  have hL : log K ^ 2 ≤ x := base_large K hl
  have hx : 100000 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxK : x^120 = (K : ℝ) := base_pow K (by omega)
  have hr : x^20 ≤ (r : ℝ) := Nat.le_ceil _
  have hr' : (r : ℝ) ≤ 2*x^20 := by
    have h : (r : ℝ) < x^20+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_pow₀ (n:=20) hx1]
  have hq' : (q : ℝ) ≤ 51*x := by
    have h : (q : ℝ) < 50*log K^2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  obtain ⟨hq,hcut⟩ := length_cap h30 (m:=m) (by omega) hl hd'
  have hB : x^45 / 2 ≤ (B : ℝ) := floor_big hx _ (by decide)
  have hb : x^48 / 2 ≤ (blocks K : ℝ) := floor_big hx _ (by decide)
  have hb2 : x^45 / 2 ≤ (blocks K : ℝ)^2 := by
    have h1 := pow_le_pow_right₀ hx1 (by decide : 45 ≤ 48)
    have h2 := le_self_pow₀ hx1 (by decide : (48:ℕ) ≠ 0)
    nlinarith
  have hbp : 0 < (blocks K : ℝ) := lt_of_lt_of_le (by positivity) hb
  have hBp : 0 < (B : ℝ) := lt_of_lt_of_le (by positivity) hB
  have hx' : ξ ≤ 1/1000 := by
    unfold ξ
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [le_self_pow₀ hx1 (by decide : (18:ℕ) ≠ 0)])
  have hmg := margin (U:=(cutoff K : ℝ)) hx
    (Nat.floor_le (by change 0 ≤ x^102; positivity)) (Nat.lt_floor_add_one _).le
  rw [hxK] at hmg
  have hj := budget hx (Nat.cast_nonneg (α:=ℝ) r) (Nat.cast_nonneg (α:=ℝ) B)
    hr' hq' (Nat.floor_le (by positivity))
  rw [hxK] at hj
  have hdk : (K : ℝ)+4+cutoff K ≤ d := by exact_mod_cast hd
  refine (intermediate hK ht (blocks K) (cutoff K) m h30 d q r B ξ hd hcut hq
    (by exact_mod_cast hbp) (by exact_mod_cast hBp) ?_ ?_ (by unfold ξ; positivity)
    hx' hmg ?_).trans ?_
  · push_cast; exact loss_req hx (by positivity) (by positivity) hr' hq' hb2
  · push_cast; exact loss_req hx (by positivity) (by positivity) hr' hq' hB
  · push_cast
    exact hj.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · have hg := exp_le_exp.mpr (gain hl hL hr)
    have he : exp (10*log K) = (K : ℝ)^10 := by
      have hp : (0 : ℝ) < K := by positivity
      simpa [exp_log hp] using exp_nat_mul (log K) 10
    rw [exp_neg, he] at hg
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hg (by norm_num)

#print axioms scaled_intermediate
end LMScale
