import Probability.Concentration.IntervalBet

noncomputable section
namespace RulerInterval.Pairs
open RulerMixing Finset
variable {K : ℕ}

/-- Expected payoff after m further draws in a row of size d. -/
def predict (d : ℕ) (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => u k
  | m+1, k => predict d u m k +
      (predict d u m (k+1) - predict d u m k) / d

lemma bounded {u : ℕ → ℝ} (hu : ∀ k, u k ∈ Set.Icc (0:ℝ) 1)
    {d : ℕ} (hd : 0 < d) (m k : ℕ) : predict d u m k ∈ Set.Icc (0:ℝ) 1 := by
  induction m generalizing k with
  | zero => exact hu k
  | succ m ih =>
    have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have hp : 0 < (d:ℝ) := by positivity
    obtain ⟨ha,hb⟩ := ih k
    obtain ⟨hc,he⟩ := ih (k+1)
    rw [predict]
    constructor
    · rw [← neg_le_iff_add_nonneg,← neg_div,div_le_iff₀ hp]
      nlinarith
    · rw [← le_sub_iff_add_le',div_le_iff₀ hp]
      nlinarith

def rowSum (y : Fin (K+1)) (m : ℕ) (u : ℕ → ℝ) (N : Fin (K+1) → ℕ) :=
  ∑ z ∈ refNeighbors K y, predict (refDeg K y) u m (N z)

def gain (y : Fin (K+1)) (m : ℕ) (u : ℕ → ℝ) (N : Fin (K+1) → ℕ) (x : ℕ) :=
  ∑ z ∈ refNeighbors K y, if x = z.val+1 then
    predict (refDeg K y) u m (N z+1) - predict (refDeg K y) u m (N z) else 0

lemma gain_at (y z : Fin (K+1)) (m : ℕ) (u : ℕ → ℝ) (N : Fin (K+1) → ℕ)
    (hz : z ∈ refNeighbors K y) :
    gain y m u N (z.val+1) =
      predict (refDeg K y) u m (N z+1) - predict (refDeg K y) u m (N z) := by
  rw [gain,sum_eq_single_of_mem z hz,if_pos rfl]
  intro w _ hw
  exact if_neg (fun h => hw (Fin.ext (Nat.add_right_cancel h).symm))

lemma gain_bound (y : Fin (K+1)) (m : ℕ) {u : ℕ → ℝ}
    (hu : ∀ k, u k ∈ Set.Icc (0:ℝ) 1) (N : Fin (K+1) → ℕ) (x : ℕ) :
    |gain y m u N x| ≤ 1 := by
  by_cases h : ∃ z ∈ refNeighbors K y, x = z.val+1
  · obtain ⟨z,hz,rfl⟩ := h
    rw [gain_at _ _ _ _ _ hz,abs_le]
    have h1 := bounded hu (refDeg_pos K y) m (N z+1)
    have h2 := bounded hu (refDeg_pos K y) m (N z)
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  · push_neg at h
    rw [gain,sum_eq_zero (fun z hz => if_neg (h z hz)),abs_zero]
    norm_num

lemma row_step (y : Fin (K+1)) (m : ℕ) (u : ℕ → ℝ) (N : Fin (K+1) → ℕ) (x : ℕ) :
    rowSum y m u (fun z => N z + if x = z.val+1 then 1 else 0) -
      rowSum y (m+1) u N =
      gain y m u N x - forecastRow K (y.val+1) (gain y m u N) := by
  have he : clip K (y.val+1) = y := by
    ext
    simp [clip, min_eq_left (Nat.le_of_lt_succ y.isLt)]
  rw [forecastRow,he]
  simp only [refTrans,ite_mul,zero_mul]
  rw [← sum_filter]
  change _ = _ - ∑ z ∈ refNeighbors K y, 1/(refDeg K y:ℝ)*gain y m u N (z.val+1)
  rw [rowSum,rowSum,← sum_sub_distrib,gain,← sum_sub_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [gain_at _ _ _ _ _ hz,predict]
  split <;> ring

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.row_step
#print axioms RulerInterval.Pairs.gain_bound
