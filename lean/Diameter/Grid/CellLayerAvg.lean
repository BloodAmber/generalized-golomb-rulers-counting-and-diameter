import Diameter.SmallExponent.CellMultiSet
noncomputable section
namespace RulerGrid
open Finset Real
variable {N h m : ℕ}
abbrev Layers (N h m : ℕ) := Fin m → Draw N h
def layer (σ : Layers N h m) (i : Fin m) := sampleGrid (σ i)
def layers (σ : Layers N h m) := univ.biUnion (layer σ)

lemma avg_le {X : Type} [Fintype X] (F G : X → ℝ) (ha : ∀ x, F x ≤ G x) : avg F ≤ avg G :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => ha x) (by positivity)

lemma avg_add {X : Type} [Fintype X] (F G : X → ℝ) :
    avg (fun x => F x+G x) = avg F+avg G := by rw [avg,sum_add_distrib,add_div]; rfl

lemma layer_one (hh : 0 < h) (i : Fin m) (F : Draw N h → ℝ) :
    avg (fun σ : Layers N h m => F (σ i)) = avg F := by
  haveI : NeZero h := ⟨hh.ne'⟩
  rw [resample i]
  simp only [Function.update_self,avg_const]

lemma layer_two (hh : 0 < h) (N d : ℕ) {i j : Fin m} (hne : i ≠ j) :
    avg (fun σ : Layers N h m => crossHits (layer σ i) (layer σ j) d) ≤ (N:ℝ)/h := by
  haveI : NeZero h := ⟨hh.ne'⟩
  unfold layer
  rw [pair_avg i j hne (fun σ τ : Draw N h => crossHits (sampleGrid σ) (sampleGrid τ) d)]
  exact grid_cross hh N d

lemma avg_array {X : Type} [Fintype X] {a b : ℝ} (F : Fin m → Fin m → X → ℝ)
    (ha : ∀ i, avg (F i i) ≤ a) (hb : ∀ i j, i ≠ j → avg (F i j) ≤ b) :
    avg (fun σ => ∑ i, ∑ j, F i j σ) ≤ m*(a+((m:ℝ)-1)*b) := by
  rw [avg_sum _ (fun i σ => ∑ j, F i j σ)]
  apply le_trans (b:=∑ _i : Fin m, (a+((m:ℝ)-1)*b))
  · apply sum_le_sum
    intro i _
    rw [avg_sum _ (F i)]
    apply le_trans (b:=∑ j : Fin m, ((if i=j then a-b else 0)+b))
    · apply sum_le_sum
      intro j _
      split
      next h => subst j; rw [sub_add_cancel]; exact ha i
      next h => rw [zero_add]; exact hb i j h
    rw [sum_add_distrib]
    simp
    linarith
  simp [mul_add]

end RulerGrid
#print axioms RulerGrid.avg_array
#print axioms RulerGrid.layer_two
