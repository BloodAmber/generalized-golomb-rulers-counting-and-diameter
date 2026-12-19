import Probability.Circuits.GridAverage

noncomputable section
open Classical LastExit Finset
namespace TourFiber.GridPartition

variable {V C : Type} [Fintype V] [DecidableEq V] (G : GridPartition V C)

abbrev Routing := Maps (fun e : G.Arc => e.val.2) (fun e : G.Arc => e.val.1)
abbrev Pairings := Maps G.color G.color
def degree (v : V) := Fintype.card {a : G.Arc // a.val.1 = v}

structure BalancedPositive : Prop where
  balance : ∀ v, Fintype.card {e : G.Arc // e.val.1 = v} =
    Fintype.card {e : G.Arc // e.val.2 = v}
  positive : ∀ v, ∃ e : G.Arc, e.val.1 = v

variable (h : G.BalancedPositive) (a : G.Arc) (ha : a.val.1 = G.root)

def pairedGraph (h : G.BalancedPositive) (p : G.Pairings) : BalancedDigraph (V) G.Arc where
  src e := e.val.1
  dst e := (p.val e).val.2
  balanced v := by
    let E : {e : G.Arc // (p.val e).val.2 = v} ≃ {e : G.Arc // e.val.2 = v} :=
      p.val.subtypeEquiv (fun _ => Iff.rfl)
    rw [Fintype.card_congr E]
    exact h.balance v
  nonempty_out := h.positive

def routes (h : G.BalancedPositive) (p : G.Pairings) : G.Routing ≃ (G.pairedGraph h p).SuccessorPerm where
  toFun r := ⟨p.val.trans r.val, fun o => r.property (p.val o)⟩
  invFun σ := ⟨p.val.symm.trans σ.val, fun i => by
    have h := σ.property (p.val.symm i)
    simp only [pairedGraph,Equiv.apply_symm_apply] at h
    exact h⟩
  left_inv r := by
    apply Subtype.ext
    exact Equiv.ext (fun i => congrArg r.val (p.val.apply_symm_apply i))
  right_inv σ := by
    apply Subtype.ext
    exact Equiv.ext (fun i => congrArg σ.val (p.val.symm_apply_apply i))

def oneCycle (s : G.Pairings × G.Routing) : Prop :=
  ∀ e : G.Arc, ∃ n : ℕ, (s.1.val.trans s.2.val)^[n] a = e

include h ha in
theorem count_fixed (p : G.Pairings) :
    Nat.card {r : G.Routing // G.oneCycle a (p,r)} * (∏ v : V, G.degree v) =
      Nat.card ((G.pairedGraph h p).InTree G.root) * Nat.card (G.Routing) := by
  let H := G.pairedGraph h p
  let iso : {r : G.Routing // G.oneCycle a (p,r)} ≃ H.EulerCircuit a :=
    (G.routes h p).subtypeEquiv (fun _ => Iff.rfl)
  have deg (v) : H.deg v = G.degree v := rfl
  have root : H.src a = G.root := ha
  rw [Nat.card_congr iso, Nat.card_congr (G.routes h p)]
  simpa only [Nat.card_eq_fintype_card,deg,root] using H.eulerCircuit_mul_prod_deg a

variable [Fintype C]

omit [Fintype C] in
theorem det_count (p : G.Pairings) :
    (Matrix.of (G.lap p)).det =
      (Nat.card ((G.pairedGraph h p).InTree G.root) : ℝ) :=
  (G.pairedGraph h p).directed_tree G.root

theorem tree_mean :
    (∑ p : G.Pairings, Nat.card ((G.pairedGraph h p).InTree G.root)) =
      Nat.card (G.Pairings) * Nat.card ((G.pairedGraph h G.baseMap).InTree G.root) := by
  have e := G.determinant_mean
  simp_rw [det_count G h] at e
  rw [Nat.card_eq_fintype_card (α:=G.Pairings)]
  change _ = _ * Nat.card ((G.pairedGraph h G.baseMap).InTree G.root)
  exact_mod_cast e

include ha in
theorem count_all :
    Nat.card {s : G.Pairings × G.Routing // G.oneCycle a s} * (∏ v : V, G.degree v) =
      Nat.card ((G.pairedGraph h G.baseMap).InTree G.root) *
        Nat.card (G.Pairings × G.Routing) := by
  let iso : {s : G.Pairings × G.Routing // G.oneCycle a s} ≃
      Σ p : G.Pairings, {r : G.Routing // G.oneCycle a (p,r)} :=
    { toFun := fun ⟨⟨p,r⟩,h⟩ => ⟨p,r,h⟩
      invFun := fun ⟨p,r,h⟩ => ⟨⟨p,r⟩,h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr iso, Nat.card_sigma, sum_mul]
  simp_rw [count_fixed G h a ha]
  rw [← sum_mul,tree_mean,Nat.card_prod]
  ring

def probability : ℝ :=
  (Nat.card {s : G.Pairings × G.Routing // G.oneCycle a s} : ℝ) /
    Nat.card (G.Pairings × G.Routing)

include h ha in
theorem probability_formula :
    G.probability a = (Matrix.of (G.lap G.baseMap)).det / ∏ v, (G.degree v : ℝ) := by
  let H := G.pairedGraph h G.baseMap
  let σ : H.SuccessorPerm := H.bijectionSystemEquivSuccessorPerm
    (fun v => Fintype.equivOfCardEq (H.balanced v).symm)
  letI : Nonempty (G.Pairings × G.Routing) :=
    ⟨(G.baseMap,(G.routes h G.baseMap).symm σ)⟩
  have hN : (0:ℝ) < Nat.card (G.Pairings × G.Routing) := Nat.cast_pos.mpr Nat.card_pos
  have hd : 0 < ∏ v, (G.degree v : ℝ) := by
    apply prod_pos
    intro v _
    obtain ⟨e,he⟩ := h.positive v
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨e,he⟩⟩)
  rw [probability,div_eq_div_iff hN.ne' hd.ne',G.det_count h]
  exact_mod_cast G.count_all h a ha

end TourFiber.GridPartition
#print axioms TourFiber.GridPartition.probability_formula
#print axioms TourFiber.GridPartition.count_all
