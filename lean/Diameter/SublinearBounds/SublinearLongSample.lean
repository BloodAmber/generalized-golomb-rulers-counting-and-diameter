import Diameter.SublinearBounds.SublinearLongSlack

noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV Real Classical
variable (s : Settings) {n gap : ℕ} {c η : ℝ}

def longFailure (f : ℕ → ℕ) {m : ℕ} (w : Fin m → s.Letter) :=
  ∃ d, 2*s.K < d ∧ f d < (Greedy.segSums (s.gaps w)).count d

theorem long_sample (f : ℕ → ℕ) (hk : 100 ≤ s.K) (hc : 0 < c)
    (he : 0 < η) (he' : 4*η ≤ 1)
    (hm : ((n+3:ℕ):ℝ) ≤ (1-4*η)*c*(s.K:ℝ)^(-s.δ)*s.Z)
    (hl : 10000 ≤ s.rateScale)
    (hg : 40*log s.K ≤ (gap:ℝ))
    (hs : (gap:ℝ)+1+8*c ≤ c*(s.K:ℝ)^(1-s.δ))
    (hf : ∀ d, 2*s.K < d → 9999/10000*c*(d:ℝ)^(1-s.δ) ≤ f d) :
    ∑ w ∈ univ.filter (fun w : Fin (n+3) → s.Letter => s.longFailure f w),
      markovPathDist s.chain (n+3) w ≤
      (((n+3)*s.K:ℕ):ℝ) * (exp (-(c*(s.K:ℝ)^(1-s.δ)/100000000)) +
        s.K * (((2+gap:ℕ):ℝ)*exp (-(log (1+η)*(2*(c*(s.K:ℝ)^(1-s.δ)))/((2+gap:ℕ):ℝ))))) := by
  have hn := (Nat.cast_le (α:=ℝ) |>.mpr (show n ≤ n+3 by omega)).trans hm
  exact s.long_union hk (log_pos (by norm_num : (1:ℝ) < 10001/10000)).le f s.size he hg
    (fun d => s.budgetCoeff d * (c*(s.K:ℝ)^(1-s.δ)))
    (fun d _ => s.long_cut_bound d hc he he' hn hl hs)
    (fun d hd => s.exponent_margin hd hc f (hf d hd))

end Sublinear.Settings
#print axioms Sublinear.Settings.long_sample
