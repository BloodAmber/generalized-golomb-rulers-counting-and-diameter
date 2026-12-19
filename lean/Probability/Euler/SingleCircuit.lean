import Probability.Euler.LMBEST
import Probability.Circuits.GridAverage

open Classical TourFiber LastExit Finset
noncomputable section
namespace LMGraph
variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m]
local notation "G" => graph hK t b U
local notation "N" => Rectangles.network (graph hK t b U) m

theorem base_trees (p : Maps (G).color (G).color) :
    (Matrix.of ((G).lap p)).det =
      (Nat.card ((paired hK b U ht p).InTree (top hK t)) : ℝ) := by
  exact (paired hK b U ht p).directed_tree (top hK t)

private theorem natMean {α : Type} {a b : Fintype α} (f : α → ℕ) (x : ℕ)
    (e : (∑ p ∈ @Finset.univ α a, (f p : ℝ)) = (@Fintype.card α a : ℝ) * x) :
    (∑ p ∈ @Finset.univ α b, f p) = Nat.card α * x := by
  cases Subsingleton.elim b a
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast e

theorem mean_trees :
    (∑ p : Maps (G).color (G).color, Nat.card ((paired hK b U ht p).InTree (top hK t))) =
      Nat.card (Maps (G).color (G).color) *
      Nat.card ((paired hK b U ht (G).baseMap).InTree (top hK t)) := by
  have e := (G).determinant_mean
  simp_rw [base_trees hK ht b U] at e
  exact natMean _ _ e

theorem single_circuit (hm : m = K*(K+1)/2+t) :
    Nat.card {s : (N).Experiment // ∃ w, (N).Reads w s} *
      (∏ v : Vertex K t, count v) =
      Nat.card ((paired hK b U ht (G).baseMap).InTree (top hK t)) *
        Nat.card (N).Experiment := by
  let iso : {s : (N).Experiment // ∃ w, (N).Reads w s} ≃
      Σ p : Maps (G).color (G).color,
        {r : Maps (N).dst (N).src // ∃ w, (N).Reads w (p,r)} :=
    { toFun := fun ⟨⟨p,r⟩,h⟩ => ⟨p,r,h⟩
      invFun := fun ⟨p,r,h⟩ => ⟨⟨p,r⟩,h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr iso, Nat.card_sigma, sum_mul]
  simp_rw [paired_success hK ht b U m hm]
  rw [← sum_mul,mean_trees,Network.Experiment,Nat.card_prod]
  rw [mul_comm (Nat.card (Maps (G).color (G).color)),mul_assoc]
  rfl

#print axioms single_circuit
end LMGraph
