import Diameter.Grid.CellLayerCount
noncomputable section
namespace RulerGrid
open Real Finset
variable {h N m T : ℕ} {p a x : ℝ}

lemma layer_ratio (hp : 0 < p) (ha : 0 < a) (hm : 0 < m)
    (h1 : 2*p*m ≤ 1) (h2 : -p*log a*m ≤ 1/2) (hx : a ≤ x) :
    min 1 x + ((m:ℝ)-1) ≤ m*x^p := by
  have hx' := ha.trans_le hx
  rcases le_total 1 x with h|h
  · rw [min_eq_left h]
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) m) (one_le_rpow h hp.le)]
  rw [min_eq_right h]
  have hl := log_le_sub_one_of_pos (rpow_pos_of_pos hx' p)
  rw [log_rpow hx'] at hl
  have hm' : 0 < (m:ℝ) := by positivity
  have hz := mul_le_mul_of_nonneg_left hl hm'.le
  by_cases he : x ≤ 1/2
  · linarith [mul_le_mul_of_nonneg_left (log_le_log ha hx) (mul_pos hp hm').le]
  have hv := log_le_sub_one_of_pos (inv_pos.mpr hx')
  rw [log_inv] at hv
  have ht : 1-x⁻¹ ≥ -2*(1-x) := by
    apply le_of_mul_le_mul_left _ hx'
    nlinarith [mul_inv_cancel₀ hx'.ne']
  have hw : -2*(1-x) ≤ log x := by linarith
  linarith [mul_le_mul_of_nonneg_left hw (mul_pos hp hm').le,
    mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h)]

def sparse (T : ℕ) (σ : Layers N h m) := thin (layers σ) T

lemma raw_pairs (hh : 0 < h) (hn : 0 < N) (m : ℕ) {d : ℕ} (hd : 0 < d) :
    avg (fun σ : Layers N h m => (pairs (layers σ) d:ℝ)) ≤ (m:ℝ)^2*(N/h:ℝ) := by
  apply (union_pairs hh hn m hd).trans
  have h := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) ((d:ℝ)/h))
    (show 0 ≤ (N:ℝ)/h by positivity)
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) m)]

theorem sparse_mass (hh : 0 < h) (hn : 0 < N) (m T : ℕ) (ht : (T:ℝ)+1 ≤ 2*a*h) :
    (1-2*a*m)*m*N ≤ avg (fun σ : Layers N h m => ((sparse T σ).card:ℝ)) := by
  let B := (m:ℝ)^2*(N/h:ℝ)
  have hbase := (union_mass hh N m).trans (avg_le _ _ (fun σ => removed (layers σ) T))
  rw [avg_add,avg_sum _ (fun d (σ : Layers N h m) => (pairs (layers σ) d:ℝ))] at hbase
  have hl := sum_le_sum (s:=Ico 1 T) (fun d hd => raw_pairs hh hn m (mem_Ico.mp hd).1)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico] at hl
  have hb : 0 ≤ B := by unfold B; positivity
  have hu := hl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le T 1)) hb)
  change _ ≤ (T:ℝ)*B at hu
  have h1 := mul_le_mul_of_nonneg_right ht hb
  have h2 : (h:ℝ)*B = m^2*(N:ℝ) := by unfold B; field_simp
  have h3 : (m:ℝ)*((m:ℝ)-1)*(N/h:ℝ) ≤ B := by
    unfold B
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  unfold sparse
  have he := congrArg (fun z => 2*a*z) h2
  dsimp only at he
  linarith only [hbase,hu,h1,h3,he]

end RulerGrid
#print axioms RulerGrid.layer_ratio
#print axioms RulerGrid.sparse_mass
