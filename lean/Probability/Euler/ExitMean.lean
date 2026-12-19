import Probability.Concentration.Concentration
import Probability.Euler.ExitExposure

noncomputable section
open Classical Finset RulerConcentration
namespace LastExit.BalancedDigraph
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : BalancedDigraph V E)

def uniformLists : FinProb G.ExitLists where
  w _ := (Fintype.card G.ExitLists : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by
    haveI : Nonempty G.ExitLists := ⟨fun v => Classical.choice
      (Fintype.card_pos_iff.mp (by rw [G.card_exitList]; exact Nat.factorial_pos _))⟩
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

def history (root : V) : Filtration G.ExitLists where
  Hist _ := List E
  proj t L := (G.walk L root).take t
  refines t _ _ h := by
    simpa [List.take_take, min_eq_left, min_eq_right] using congrArg (List.take t) h

def hit (root : V) (targets : List E → Finset E) (t : ℕ) (L : G.ExitLists) : ℝ :=
  ∑ e ∈ targets ((G.walk L root).take t), if (G.walk L root)[t]? = some e then 1 else 0

lemma hit_range (root : V) (targets : List E → Finset E) (t : ℕ) (L : G.ExitLists) :
    G.hit root targets t L ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hit
  cases h : (G.walk L root)[t]? with
  | none => simp
  | some e => by_cases he : e ∈ targets ((G.walk L root).take t) <;> simp [he]

lemma hit_adapted (root : V) (targets : List E → Finset E) (t : ℕ) :
    (G.history root).MeasurableAt (t+1) (G.hit root targets t) := by
  intro L M h
  have ht := (G.history root).refines t L M h
  change (G.walk L root).take t = (G.walk M root).take t at ht
  have hn : (G.walk L root)[t]? = (G.walk M root)[t]? := by
    change (G.walk L root).take (t+1) = (G.walk M root).take (t+1) at h
    simpa [List.getElem?_take] using congrArg (fun l : List E => l[t]?) h
  unfold hit
  rw [ht, hn]

def edgeMass (root : V) (t : ℕ) (p : List E) (e : E) : ℝ :=
  (Nat.card {L : G.ExitLists // G.Hist root t p L ∧ (G.walk L root)[t]? = some e} : ℝ)
    * (Fintype.card G.ExitLists : ℝ)⁻¹

local instance : DecidableEq (List E) := Classical.decEq _

lemma hit_sum (root : V) (targets : List E → Finset E) (t : ℕ) (p : List E) :
    (∑ L ∈ univ.filter (G.Hist root t p), G.uniformLists.w L * G.hit root targets t L) =
    ∑ e ∈ targets p, G.edgeMass root t p e := by
  calc
    _ = ∑ L ∈ univ.filter (G.Hist root t p), ∑ e ∈ targets p,
        if (G.walk L root)[t]? = some e then (Fintype.card G.ExitLists : ℝ)⁻¹ else 0 := by
      refine sum_congr rfl fun L hL => ?_
      have hp : (G.walk L root).take t = p := (mem_filter.mp hL).2
      rw [hit, hp, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      split <;> simp [uniformLists]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
      simp [edgeMass, Nat.card_eq_fintype_card, Fintype.card_subtype]

#print axioms hit_sum

lemma adaptive_mean (root : V) (t : ℕ) (p : List E) (S : Finset E)
    (hS : ∀ e ∈ S, G.src e = G.prefixEnd root p ∧ e ∉ p)
    (targets : List E → Finset E) (hsub : targets p ⊆ S)
    (hpos : 0 < G.uniformLists.fiberProb ((G.history root).proj t) p) :
    G.uniformLists.condExpect ((G.history root).proj t) p (G.hit root targets t) ≤
      ((targets p).card : ℝ) / S.card := by
  let q := G.uniformLists.fiberProb ((G.history root).proj t) p
  unfold FinProb.condExpect
  change (∑ L ∈ univ.filter (G.Hist root t p), G.uniformLists.w L * G.hit root targets t L) /
    q ≤ _
  rw [G.hit_sum]
  rcases S.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · have ht : targets p = ∅ := Subset.antisymm (h ▸ hsub) (empty_subset _)
    simp [h, ht]
  have hs : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ⟨a,ha⟩
  have hc (T : Finset E) (ht : T ⊆ S) :
      ∑ e ∈ T, G.edgeMass root t p e = (T.card : ℝ) * G.edgeMass root t p a := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    have he' := hS e (ht he)
    unfold edgeMass
    rw [G.card_hist_next_eq root t p (he'.1.trans (hS a ha).1.symm) he'.2 (hS a ha).2]
  have hb : (S.card : ℝ) * G.edgeMass root t p a ≤ q := by
    rw [← hc S (Subset.refl S), ← G.hit_sum root (fun _ => S) t p]
    change _ ≤ ∑ L ∈ univ.filter (G.Hist root t p), G.uniformLists.w L
    exact sum_le_sum fun L _ => mul_le_of_le_one_right (G.uniformLists.nonneg L)
      (G.hit_range root (fun _ => S) t L).2
  rw [hc _ hsub, div_le_div_iff₀ hpos hs, mul_assoc, mul_comm (G.edgeMass _ _ _ _)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

#print axioms adaptive_mean
end LastExit.BalancedDigraph
