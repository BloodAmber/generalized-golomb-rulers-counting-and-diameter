import Diameter.Grid.CellLayerTrim
noncomputable section
namespace RulerGrid
open Real Finset Classical
variable {h N m T : ℕ} {p a : ℝ}

def manyWeights (N h m T : ℕ) (P : Finset ℕ) :=
  avg (fun σ : Layers N h m => if sparse T σ = P then (1:ℝ) else 0)

lemma many_total (N h m : ℕ) (ht : 2 ≤ T) (v : Finset ℕ → ℝ) :
    total (N*h) (manyWeights N h m T) v =
      avg (fun σ : Layers N h m => v (sparse T σ)) := by
  unfold total manyWeights avg
  simp only [div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro σ _
  have hsub : layers σ ⊆ range (N*h) := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact lift_sub (Subset.refl (range N)) (σ i) hi
  have hs : sparse T σ ∈ patterns (N*h) := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((thin_sub _ _).trans hsub),?_⟩
    intro x hx y hy he
    exact (Nat.add_le_add_left ht _).trans (thin_spaced _ _ _ hx _ hy he)
  rw [sum_eq_single_of_mem _ hs]
  · simp
  intro P _ he
  simp [Ne.symm he]

theorem many_feasible (hp : 0 < p) (ha : 0 < a) (hm : 0 < m)
    (h1 : 2*p*m ≤ 1) (h2 : -p*log a*m ≤ 1/2)
    (hh : 0 < h) (hn : 0 < N) (ht : 2 ≤ T) (hat : a*h ≤ T) :
    feasible (N*h) p ((m:ℝ)^2*(N/h:ℝ)/(h:ℝ)^p) (manyWeights N h m T) := by
  refine ⟨fun P _ => ?_,fun d hd => ?_⟩
  · unfold manyWeights avg
    positivity
  rw [many_total N h m ht]
  by_cases hdt : d < T
  · haveI : NeZero h := ⟨hh.ne'⟩
    have hz (σ : Layers N h m) : pairs (sparse T σ) d = 0 :=
      separated_vanish (thin_spaced _ _) hdt
    simp only [hz,Nat.cast_zero,avg_const]
    positivity
  apply (avg_le _ _ (fun σ : Layers N h m =>
    Nat.cast_le (α:=ℝ) |>.mpr (pairs_mono (thin_sub (layers σ) T) d))).trans
  apply (union_pairs hh hn m hd).trans
  have hx : a ≤ (d:ℝ)/h :=
    (le_div_iff₀ (by positivity)).mpr (hat.trans (Nat.cast_le.mpr (le_of_not_gt hdt)))
  have hl := layer_ratio hp ha hm h1 h2 hx
  rw [div_rpow (by positivity) (by positivity)] at hl
  apply le_trans (b:= (m:ℝ)*(N/h:ℝ)*(min 1 ((d:ℝ)/h)+(m-1:ℝ)))
  · exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (m:ℝ)*(N/h:ℝ))).trans_eq
  ring

end RulerGrid
#print axioms RulerGrid.many_feasible
