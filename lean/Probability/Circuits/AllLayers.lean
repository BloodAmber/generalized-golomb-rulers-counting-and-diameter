import Probability.Circuits.LayerRatio

noncomputable section
open Classical Finset TourFiber LastExit LMGraph FullLayer PartialTrees
namespace AllLayers
variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U : ℕ)

def slots (K : ℕ) : ℝ := ∏ i : Fin K, ((i.val+1 : ℕ) : ℝ)
lemma slots_pos (K : ℕ) : 0 < slots K := prod_pos fun _ _ => by positivity

theorem degree_prod (hp : 0 < t) :
    (∏ v : Vertex K t, (count v : ℝ)) = slots K * t := by
  change (∏ v : Fin (K + if t = 0 then 0 else 1),
    ((if v.val+1 ≤ K then v.val+1 else t : ℕ) : ℝ)) = _
  rw [if_neg hp.ne',Fin.prod_univ_castSucc]
  have hh (v : Fin K) : v.castSucc.val + 1 ≤ K := v.isLt
  simp only [hh,↓reduceIte,Fin.val_last,Nat.not_succ_le_self]
  rfl

include hK b U in
theorem normalizer :
    ((K*(K+1)/2 : ℕ) : ℝ) * (M K 1).det = slots K * ratio K := by
  rw [initial hK b U]
  have e := trees hK b U (top hK 0)
  simp_rw [FullLayer.deg] at e
  exact e

def cycles (hK : 2 ≤ K) (t b U m : ℕ) [NeZero m] : ℝ :=
  let N := (graph hK t b U).network m
  (Nat.card {s : N.Experiment // ∃ w, N.Reads w s} : ℝ) / Nat.card N.Experiment

include ht in
lemma space_pos (m : ℕ) [NeZero m] :
    0 < (Nat.card ((graph hK t b U).network m).Experiment : ℝ) := by
  let G := graph hK t b U
  let N := G.network m
  let B := paired hK b U ht G.baseMap
  let σ : B.SuccessorPerm := B.bijectionSystemEquivSuccessorPerm
    (fun v => Fintype.equivOfCardEq (B.balanced v).symm)
  let r := (N.routes G.baseMap B rfl (fun _ => rfl)).symm σ
  letI : Nonempty N.Experiment := ⟨(G.baseMap,r)⟩
  exact Nat.cast_pos.mpr Nat.card_pos

include ht in
theorem partial_ratio (m : ℕ) [NeZero m] (hm : m = K*(K+1)/2+t) (hp : 0 < t) :
    cycles hK t b U m * slots K = (M K t).det / (t : ℝ) := by
  let N := (graph hK t b U).network m
  have e := congrArg (fun n : ℕ => (n:ℝ)) (single_circuit hK ht b U m hm)
  simp only [Nat.cast_mul,Nat.cast_prod] at e
  have treesEq := partial_trees hK ht hp b U
  dsimp only at treesEq
  rw [degree_prod hp,treesEq] at e
  unfold cycles
  dsimp only
  rw [div_mul_eq_mul_div,div_eq_div_iff (space_pos hK ht b U m).ne' (by positivity),mul_assoc]
  exact e

#print axioms partial_ratio

include ht in
theorem recurrence (m n : ℕ) [NeZero m] [NeZero n]
    (hm : m = K*(K+1)/2+t) (hn : n = K*(K+1)/2+(t-1)) (hp : 2 ≤ t) :
    cycles hK t b U m = cycles hK (t-1) b U n * multiplier K t := by
  apply mul_right_cancel₀ (slots_pos K).ne'
  rw [mul_right_comm (cycles hK (t-1) b U n), partial_ratio hK ht b U m hm (by omega),
    partial_ratio hK (show t-1 ≤ K by omega) b U n hn (by omega), step_ratio hp ht]

lemma ratio_ge_one (K : ℕ) : 1 ≤ ratio K := by
  unfold ratio
  split
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_rfl

theorem first_layer (m : ℕ) [NeZero m] (hm : m = K*(K+1)/2+1) :
    ((K*(K+1)/2 : ℕ) : ℝ) * cycles hK 1 b U m = ratio K := by
  apply mul_right_cancel₀ (slots_pos K).ne'
  rw [mul_assoc,partial_ratio hK (by omega : 1 ≤ K) b U m hm (by omega),
      Nat.cast_one,div_one,normalizer hK b U,mul_comm]

include ht in
/-- A uniform conditioning budget including every incomplete layer.
This lower bound needs no asymptotic parameters or regularity event. -/
theorem uniform_lower (m : ℕ) [NeZero m] (hm : m = K*(K+1)/2+t) :
    1 ≤ 2 * ((K*(K+1)/2 : ℕ) : ℝ) * cycles hK t b U m := by
  by_cases hz : t = 0
  · subst t
    rw [Nat.add_zero] at hm
    have e := full_probability hK b U m hm
    have h : (m:ℝ) * cycles hK 0 b U m = ratio K := by
      unfold cycles
      dsimp only
      rw [← mul_div_assoc,e,mul_div_cancel_right₀ _ (space_pos hK ht b U m).ne']
    rw [← hm,mul_assoc,h]
    linarith [ratio_ge_one K]
  let s : ℝ := ((K*(K+1)/2 : ℕ) : ℝ)
  let a := min t ((K+1)/2)
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : (t:ℝ) ≤ 2 * a := by exact_mod_cast (show t ≤ 2*a by unfold a; omega)
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hw := partial_ratio hK ht b U m hm (by omega)
  have hd := (eq_div_iff hp.ne').mp hw
  have sp := slots_pos K
  apply le_of_mul_le_mul_right _ (mul_pos sp hp)
  calc
    _ = slots K * t := one_mul _
    _ ≤ slots K * (2 * a) := mul_le_mul_of_nonneg_left ha sp.le
    _ ≤ slots K * (2 * a) * ratio K :=
      le_mul_of_one_le_right (by positivity) (ratio_ge_one _)
    _ = 2 * a * (s * (M K 1).det) := by
      unfold s
      rw [normalizer hK b U]
      ring
    _ = 2 * s * (a * (M K 1).det) := by ring
    _ ≤ 2 * s * (M K t).det :=
      mul_le_mul_of_nonneg_left (half_bound hK (by omega) ht) (by positivity)
    _ = _ := by rw [← hd]; unfold s; ring

#print axioms recurrence
#print axioms first_layer
#print axioms uniform_lower
end AllLayers
