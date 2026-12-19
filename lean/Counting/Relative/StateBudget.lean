import Counting.Exact.ShortState
import Counting.Relative.RelativeRate

noncomputable section
namespace RulerInterval.Relative
open Finset LMTransfer Classical Real

def budget (H : ℕ) := 2^(H+1) * (H+1)^(H+1)

def decode (H : ℕ) (p : Finset ℕ × (Fin (H+1) → Fin (H+1))) : State :=
  ⟨p.1, fun d => if h : d < H+1 then p.2 ⟨d,h⟩ else 0⟩

def pool (H : ℕ) := ((range (H+1)).powerset ×ˢ univ).image (decode H)

theorem contains {H : ℕ} (g : List ℕ) (hf : LMTransfer.fits H (state H g)) :
    state H g ∈ pool H := by
  let u : Fin (H+1) → Fin (H+1) := fun d =>
    ⟨(state H g).used d,by
      have := hf d (mem_range.mpr d.isLt)
      omega⟩
  refine mem_image.mpr ⟨((state H g).front,u),mem_product.mpr
    ⟨mem_powerset.mpr (fun x hx => mem_range.mpr (Nat.lt_succ_of_le
      (mem_filter.mp hx).2)),mem_univ _⟩,?_⟩
  unfold decode
  simp only [u,state]
  congr 1
  funext d
  by_cases hd : d ≤ H <;> simp [hd,Nat.lt_succ_iff]

theorem pool_bound (H : ℕ) : (pool H).card ≤ budget H := by
  apply card_image_le.trans
  simp [card_product,card_powerset,Fintype.card_fun,budget]

theorem budget_rate {K : ℝ} (hk : 100000 ≤ K) (hl : 3 ≤ log K) :
    (budget (cutoff K) : ℝ) ≤ exp (9*K^2) := by
  let H := cutoff K
  have hp : 0 < K := by linarith
  have hlog : 0 < log K := by linarith
  have hc : (H:ℝ) < 2*K^2/log K+1 := Nat.ceil_lt_add_one (by positivity)
  have ha := (lt_div_iff₀ hlog).mp (show (H:ℝ)-1 < 2*K^2/log K by linarith)
  have hb : ((H:ℝ)+1)*log K ≤ 3*K^2 := by nlinarith [small_log hk]
  have hu : (H:ℝ)+1 ≤ K^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) H]
  have ht := log_le_log (by positivity : 0 < (H:ℝ)+1) hu
  rw [log_pow] at ht
  norm_num at ht
  change (↑(2^(H+1)*(H+1)^(H+1) : ℕ) : ℝ) ≤ _
  push_cast
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp]
  push_cast
  have h2 : log 2 ≤ log K := log_le_log (by norm_num) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 ht)
    (by positivity : 0 ≤ (H:ℝ)+1)]

end RulerInterval.Relative
#print axioms RulerInterval.Relative.contains
#print axioms RulerInterval.Relative.pool_bound
#print axioms RulerInterval.Relative.budget_rate
