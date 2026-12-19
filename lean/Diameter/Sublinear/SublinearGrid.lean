import Diameter.SublinearBounds.SublinearConstruction
import Diameter.Sublinear.SublinearPrice

noncomputable section
namespace Sublinear
open Real Filter Topology

def radius (q c : ℝ) (n : ℕ) := (q*n/c)^(1/q)
def mesh (q c a : ℝ) (n : ℕ) := ⌈a*radius q c n⌉₊

variable {q c a : ℝ}

lemma radius_pos (hq : 0 < q) (hc : 0 < c) {n : ℕ} (hn : 0 < n) :
    0 < radius q c n := by unfold radius; positivity

lemma radius_pow (hq : 0 < q) (hc : 0 < c) (n : ℕ) :
    (radius q c n)^q = q*n/c := by
  unfold radius
  rw [← rpow_mul (by positivity),one_div,inv_mul_cancel₀ hq.ne',rpow_one]

lemma radius_top (hq : 0 < q) (hc : 0 < c) :
    Tendsto (radius q c) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => q*n/c) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop hq).atTop_mul_const (by positivity)
  exact (tendsto_rpow_atTop (by positivity : 0 < 1/q)).comp ht

lemma mesh_top (hq : 0 < q) (hc : 0 < c) (ha : 0 < a) :
    Tendsto (mesh q c a) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [((radius_top hq hc).const_mul_atTop ha).eventually
    (eventually_ge_atTop (M:ℝ))] with n hn
  exact Nat.cast_le.mp (hn.trans (Nat.le_ceil _))

lemma mesh_ratio (hq : 0 < q) (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun n => (mesh q c a n:ℝ)/radius q c n) atTop (𝓝 a) := by
  have ht : Tendsto (fun n => a+1/radius q c n) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).add
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (radius_top hq hc))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (le_div_iff₀ (radius_pos hq hc hn)).mpr (Nat.le_ceil _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hr := radius_pos hq hc hn
    rw [div_le_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne']
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ a*radius q c n)).le

lemma mesh_power (hq : 0 < q) (hc : 0 < c) (ha : 0 < a) (r : ℝ) :
    Tendsto (fun n => (mesh q c a n:ℝ)^r/(radius q c n)^r) atTop (𝓝 (a^r)) := by
  have h := (mesh_ratio hq hc ha).rpow_const (p:=r) (Or.inl ha.ne')
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_rpow (Nat.cast_nonneg _) (radius_pos hq hc hn).le _

end Sublinear
#print axioms Sublinear.mesh_power
