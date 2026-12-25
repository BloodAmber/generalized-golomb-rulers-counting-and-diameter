import Counting.Relative.BlockCode

namespace RulerInterval.Relative.Fine
open Greedy Marks Layers Finset Real Filter Layers.Scale

lemma block_factor {S n H w K m : ℕ} (hk : 1 ≤ K) (hs : 2 ≤ S) (hn : S < n)
    (hh : H < S) (hw : w = n-S+2*H)
    (hc : ∀ A ∈ sets n lmCap, A.card < n/w*(m+1))
    (hd : sumShort H S S ≤ 2 * directed S) :
    (intervals n:ℝ) ≤ directed S * exp (5*log ((n:ℝ)+1) + m*log K + w/(K:ℝ)) := by
  have hp := sparse_pad (p:=n-(n-S+H)) (H:=H) (by omega) hs hh
  have ht : n * total H (n-(n-S+H)) ≤ directed S * (n+1)^5 := by
    calc
      _ ≤ (n+1) * ((n+1)^3 * ((n+1)*directed S)) := by
        have hu := hp.trans (Nat.mul_le_mul_left _ (hd.trans
          (Nat.mul_le_mul_right _ (show 2 ≤ n+1 by omega))))
        exact Nat.mul_le_mul (by omega)
          (hu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by ring
  have hu := Nat.cast_le (α:=ℝ) |>.mpr ht
  push_cast at hu
  apply (block_count (a:=n-S+H) (H:=H) hk (by omega) (by omega) hc).trans
  rw [← mul_assoc,add_assoc,exp_add (5*log ((n:ℝ)+1)),← mul_assoc,
    show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log (by positivity)]
  exact mul_le_mul_of_nonneg_right hu (exp_pos _).le

end RulerInterval.Relative.Fine
