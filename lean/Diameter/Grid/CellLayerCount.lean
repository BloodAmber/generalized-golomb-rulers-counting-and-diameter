import Diameter.Grid.CellLayerAvg
noncomputable section
namespace RulerGrid
open Finset Real
variable {N h m d : ℕ}

theorem union_mass (hh : 0 < h) (N m : ℕ) :
    (m:ℝ)*N-m*((m:ℝ)-1)*(N/h:ℝ) ≤ avg (fun σ : Layers N h m => ((layers σ).card:ℝ)) := by
  haveI : NeZero h := ⟨hh.ne'⟩
  let F := fun i j (σ : Layers N h m) =>
    if i=j then (0:ℝ) else crossHits (layer σ i) (layer σ j) 0
  have hu := avg_array (a:=0) (b:=(N:ℝ)/h) F
    (fun i => by simp [F,avg_const]) (fun i j he => by
      simp only [F,if_neg he]
      exact layer_two hh N 0 he)
  have h := avg_le (fun _ : Layers N h m => (m:ℝ)*N)
    (fun σ => ((layers σ).card:ℝ)+∑ i, ∑ j, F i j σ) (by
      intro σ
      have hcard (i : Fin m) : (layer σ i).card = N := by
        rw [layer,sampleGrid,card_image_of_injective _ (lift_strict _).injective,card_range]
      have ha := union_lower univ (layer σ)
      simp only [hcard,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ha
      exact ha)
  rw [avg_const,avg_add] at h
  linarith

theorem union_pairs (hh : 0 < h) (hn : 0 < N) (m : ℕ) (hd : 0 < d) :
    avg (fun σ : Layers N h m => (pairs (layers σ) d:ℝ)) ≤
      m*((N:ℝ)/h*min 1 ((d:ℝ)/h)+((m:ℝ)-1)*(N/h:ℝ)) := by
  let F := fun i j (σ : Layers N h m) => crossHits (layer σ i) (layer σ j) d
  apply le_trans _ (avg_array F _ (fun i j => layer_two hh N d (i:=i) (j:=j)))
  · apply avg_le
    intro σ
    rw [pairs_step _ hd]
    apply (cross_left univ (layer σ) (layers σ) d).trans
    exact sum_le_sum fun i _ => cross_right univ (layer σ) (layer σ i) d
  intro i
  have he (σ : Layers N h m) : F i i σ = (pairs (sampleGrid (σ i)) d:ℝ) :=
    (pairs_step _ hd).symm
  rw [show F i i = fun σ : Layers N h m => (pairs (sampleGrid (σ i)) d:ℝ) from funext he]
  rw [layer_one hh i (fun τ : Draw N h => (pairs (sampleGrid τ) d:ℝ)),
    mul_min_of_nonneg _ _ (by positivity),mul_one]
  apply le_min (unscaled_mean hh hn hd)
  have hlin := grid_mean hh one_pos le_rfl (show 0 < (N:ℝ)/(h:ℝ)^2 by positivity)
    (N:=N) (by rw [rpow_one]; field_simp; ring) hd
  rw [rpow_one] at hlin
  apply hlin.trans_eq
  field_simp
  <;> ring

end RulerGrid
#print axioms RulerGrid.union_mass
#print axioms RulerGrid.union_pairs
