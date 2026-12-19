import Counting.LowerBounds.BlendShort
import Counting.LowerBounds.BlendLongTail

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

open Greedy Adjacency
local notation "D" => letters k r
variable {g : List ℕ} {c : ℝ}

lemma alphabet_card (h : Size k r) : (D).card ≤ k := by
  have := h.pos
  rw [letters,Nat.card_Icc]
  omega

lemma long_cost (h : Size k r) (hc : 0 ≤ c)
    (hg : ∀ x ∈ g, x ∈ D) (hw : Within k r c g) :
    (g.map (fun y => 2/mass k r y)).sum ≤ 2*(c*k) := by
  apply (budget hg hw (fun y => 2/mass k r y)
    (fun y hy => div_nonneg (by norm_num) (positive h hy).le)).trans
  have hh (x) (hx : x ∈ D) : mass k r x * (2/mass k r x) = 2 :=
    mul_div_cancel₀ _ (positive h hx).ne'
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (alphabet_card h)) hc]

theorem distance_tail (h : Size k r) (hi : i ∈ D) (hd : k < d)
    {η : ℝ} (hc : 0 < c) (he : 0 < η)
    (S : List (List ℕ)) (nd : S.Nodup)
    (hg : ∀ g ∈ S, ∀ x ∈ g, x ∈ D)
    (n : ℕ) (depth : ∀ g ∈ S, g.length = n)
    (adj : ∀ g ∈ S, AdjOk (k+1) g)
    (cap : ∀ g ∈ S, Within k r c g)
    (bad : ∀ g ∈ S, (1+η)*c*d+1 < ((segSums g).count d:ℝ)) :
    (S.map (walk k r i)).sum ≤ exp (-(((1+η)*log (1+η)-η)*(c*k)/2)) := by
  have hK : 0 < (k:ℝ) := (positive h hi).trans_le (mass_bounds h hi).2.2
  have hV := mul_pos hc hK
  by_cases hs : d < 2*(k+1)
  · exact short_tail h hi hd hs hc he S nd hg n depth adj cap bad
  · have ht := log_pos (show 1 < 1+η by linarith)
    have hv : 0 < (1+η)*(2*(c*k)) := by positivity
    apply le_trans (long_budget_tail h hi (by have := h.large; omega : k+2*r < d) ht.le hv S nd hg n depth adj (V:=c*k)
      (fun g hg' => long_cost h hc.le (hg g hg') (cap g hg')) ?_)
    · rw [exp_log (by positivity : 0 < 1+η),exp_le_exp]
      have hh : 0 ≤ (1+η)*log (1+η)-η := by linarith [log_rate he.le]
      linarith [mul_nonneg hh hV.le]
    · intro g h'
      have hh : 2*(k:ℝ) ≤ d := by exact_mod_cast (show 2*k ≤ d by omega)
      linarith [bad g h',mul_le_mul_of_nonneg_left hh (show 0 ≤ (1+η)*c by positivity)]

end RulerInterval.Blend
#print axioms RulerInterval.Blend.distance_tail
