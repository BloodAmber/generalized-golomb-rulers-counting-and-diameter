import Counting.Complements.MaskLabels

namespace Orientation
open Matrix Finset LastExit TourFiber
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

abbrev Table (V : Type) := V → V → ℕ

def counts (G : BalancedDigraph V E) : Table V :=
  fun i j => Nat.card {a : E // arcType G a = (i,j)}

def weight (b : V → ℕ) : ℝ :=
  (((∑ j, b j) - 1).factorial : ℝ) / ∏ j, ((b j).factorial : ℝ)

def row (r i : V) (b : V → ℕ) : V → ℝ :=
  if i = r then BalancedDigraph.unitRow r
  else ∑ j, (b j : ℝ) • (BalancedDigraph.unitRow i - BalancedDigraph.unitRow j)

def normalized (r : V) (A : Table V) : Matrix V V ℝ :=
  Matrix.of fun i j => weight (A i) * row r i (A i) j

variable (G : BalancedDigraph V E)

lemma count_out (i j : V) : counts G i j =
    Fintype.card {a : G.Out i // G.dst a.val = j} := by
  rw [counts,Nat.card_eq_fintype_card]
  apply Fintype.card_congr
  exact ⟨fun a => ⟨⟨a.val,congrArg Prod.fst a.property⟩,congrArg Prod.snd a.property⟩,
    fun a => ⟨a.val.val,Prod.ext a.val.property a.property⟩,fun _ => rfl,fun _ => rfl⟩

lemma row_degree (i : V) : ∑ j, counts G i j = G.deg i := by
  have h := Fintype.sum_fiberwise (fun a : G.Out i => G.dst a.val) (fun _ => (1:ℕ))
  simpa [count_out,BalancedDigraph.deg] using h

lemma row_lap (r i : V) : row r i (counts G i) = G.rootedLaplacian r i := by
  unfold row BalancedDigraph.rootedLaplacian
  split
  · rfl
  rw [← Fintype.sum_fiberwise (fun a : G.Out i => G.dst a.val)]
  apply sum_congr rfl
  intro j _
  rw [count_out]
  simp_rw [show ∀ a : {a : G.Out i // G.dst a.val = j}, G.dst a.val.val = j from
    fun a => a.property]
  ext k
  simp [mul_sub]

lemma weight_product : (∏ i, weight (counts G i)) =
    (∏ i, ((G.deg i - 1).factorial : ℝ)) / (ways (arcType G) : ℝ) := by
  simp only [weight,row_degree,prod_div_distrib,ways,Fintype.prod_prod_type,Nat.cast_prod]
  rfl

theorem trace_det (e : E) (hu : ∀ a, G.src a = G.src e → a = e) :
    (Nat.card (traces G e) : ℝ) = (normalized (G.src e) (counts G)).det := by
  classical
  have hc := trace_card G e hu
  rw [Nat.card_eq_fintype_card,G.best_theorem_eulerTour] at hc
  have hw : 0 < ways (arcType G) := prod_pos fun _ _ => Nat.factorial_pos _
  have he := congrArg (Nat.cast (R:=ℝ)) hc
  push_cast at he
  unfold normalized
  simp_rw [row_lap]
  rw [det_mul_column,weight_product]
  have ht : Matrix.det (G.rootedLaplacian (G.src e)) = (Nat.card (G.InTree (G.src e)):ℝ) := G.directed_tree _
  rw [ht,div_mul_eq_mul_div,
    eq_div_iff (Nat.cast_pos.mpr hw).ne',mul_comm _ (Nat.card (G.InTree (G.src e)):ℝ)]
  rw [← he]
  congr 2
  exact (Nat.card_eq_fintype_card).symm

end
end Orientation
#print axioms Orientation.trace_det
