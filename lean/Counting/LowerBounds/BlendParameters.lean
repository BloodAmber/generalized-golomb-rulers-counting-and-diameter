import Counting.LowerBounds.BlendRate

noncomputable section
namespace RulerInterval.Blend
open Finset Real Greedy
variable {k r i j d : ℕ}


set_option maxHeartbeats 2000000 in
theorem parameters {n : ℕ} (hr : 100 ≤ r) (hs : 10000*r ≤ k)
    (hw : (r:ℝ)*log (k+r:ℕ) ≤ (k:ℝ)/158)
    (hd : ((k+r:ℕ):ℝ) ≤ (r:ℝ)^2)
    (hn : ((k+r:ℕ):ℝ)^3/3 ≤ n) (hu : (n:ℝ) ≤ (k:ℝ)^4)
    (hl : 1 ≤ log k)
    (ht : 1536*((k+r:ℕ):ℝ)^4*log k ≤ (r:ℝ)^5) :
    mainTerm 1 (k+r) + 2*(r:ℝ)*k/3 ≤ log (sets n lmCap).card := by
  let X : ℝ := (k+r:ℕ)
  let R : ℝ := r
  let η := R^2/(4*X^2)
  let c := 1-40*η
  let m := ⌊X^2/2-95*R^2⌋₊
  have hR : 100 ≤ R := by unfold R; exact_mod_cast hr
  have hk : 10000*R ≤ (k:ℝ) := by unfold R; exact_mod_cast hs
  have hx : X = k+R := Nat.cast_add k r
  have hp : 0 < R := by linarith
  have hx2 : 2 ≤ X := by linarith
  have hX : 0 < X := by linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 10000*R)
    (show 10000*R ≤ X by linarith) 2
  have he : 0 < η := by unfold η; positivity
  have heq : η*X^2 = R^2/4 := by unfold η; field_simp; ring
  have he' : η ≤ 1/100 := by
    unfold η
    rw [div_le_iff₀ (by positivity)]
    linarith [sq_nonneg R]
  have hc : 1/2 ≤ c := by unfold c; linarith
  have hc' : c ≤ 1 := by unfold c; linarith
  have htail : 48*log k ≤ 1/2*η^2*R := by
    change 1536*X^4*log k ≤ R^5 at ht
    unfold η
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [ht]
  have hlow : 1 ≤ η*R := by
    linarith only [hl,htail,mul_le_mul_of_nonneg_right (show η^2 ≤ η by nlinarith only [he,he']) hp.le]
  have hm : (m:ℝ) ≤ X^2/2-95*R^2 := Nat.floor_le (by linarith [sq_nonneg R])
  have hm' : X^2/2-100*R^2 ≤ (m:ℝ) := by
    have : X^2/2-95*R^2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith only [this,hR]
  have hmass := mass_sum k r
  change X^2/2-72*R^2 ≤ _ at hmass
  have herr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k)
    (show (k:ℝ) ≤ X by linarith) 2) he.le
  have hmk : (m:ℝ) ≤ (k:ℝ)^2 := by
    rw [hx] at hm
    nlinarith only [hm,sq_nonneg ((k:ℝ)-R),sq_nonneg R]
  have hmz : (m:ℝ) ≤ ∑ i ∈ letters k r, mass k r i := by linarith [sq_nonneg R]
  refine improved hr hs hw hm' hmk hmz (shannon_lower ⟨by omega,by omega⟩ he
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hc : 0 < c) hlow ?_ m ?_ ?_ ?_ ?_)
  · linarith [sq_pos_of_pos hp]
  · have hb := mul_le_mul_of_nonneg_left hmass (le_trans (by norm_num : (0:ℝ) ≤ 1/2) hc : 0 ≤ c)
    have ha := mul_le_mul_of_nonneg_right hc' (show 0 ≤ η*(k:ℝ)^2 by positivity)
    unfold c at hb ha ⊢
    linarith [show 0 ≤ η*R^2 by positivity, sq_nonneg R]
  · change X ≤ R^2 at hd
    change X^3/3 ≤ (n:ℝ) at hn
    have hcost : (moment k + moment (k+2*r))/2 =
        X^3/3+X*R^2+X^2/2+R^2/2+X/6 := by
      rw [hx]
      unfold moment R
      push_cast
      ring
    rw [hcost]
    have hb : X*R^2+X^2/2+R^2/2+X/6 ≤ 3*X*R^2 := by
      nlinarith only [hx2,hd,mul_le_mul_of_nonneg_left hd hX.le]
    have ha := mul_le_mul_of_nonneg_right hc'
      (show 0 ≤ X*R^2+X^2/2+R^2/2+X/6 by positivity)
    unfold c at ha ⊢
    linarith only [ha,hb,hn,congrArg (fun t => t*X) heq,show 0 < X*R^2 by positivity]
  · intro x hxr
    have hx' : 6*R ≤ (x:ℝ) := by unfold R; exact_mod_cast hxr
    unfold lmCap
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    unfold c
    linarith only [hlow,mul_le_mul_of_nonneg_left hx' he.le,show 0 ≤ η^2*x by positivity]
  · exact scaled_prob (by linarith) (by positivity) hu hp.le (by linarith) he
      (by linarith) (by norm_num) (by norm_num) hc htail

end RulerInterval.Blend
#print axioms RulerInterval.Blend.parameters
