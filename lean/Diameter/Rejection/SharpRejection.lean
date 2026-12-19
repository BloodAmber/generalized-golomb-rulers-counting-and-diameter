import Counting.Complements.JointRate
import Diameter.Superlinear.PowerMarks
import Diameter.Rejection.LowerRate

namespace Sharpness
open Saturation Greedy ExactRuler Adjacency Superlinear Filter Real

lemma exclude_many (f : ℕ → ℕ) (K : ℕ) :
    let W := validWords (K+1) (inventoryList f K)
    (good f K 0).length + (W.filter (many (K+1) (f (K+1)+1))).length ≤ W.length := by
  intro W
  let P := many (K+1) (f (K+1)+1)
  have hw : (good f K 0).length ≤ (W.filter (fun g => !P g)).length := by
    apply Superlinear.count_le (no_duplicates _ _ _)
    intro g hg
    obtain ⟨⟨hpos,hlen,hseg⟩,he⟩ := (mem_good _ _ _ _).mp hg
    rw [List.mem_filter]
    constructor
    · unfold W
      rw [mem_validWords_iff _ (inventoryList_sorted _ _),bridge]
      have hperm := (greedy_minimizer_iff_reduction _ _ _ _).mp ⟨hpos,hlen,hseg,he⟩ |>.1
      have hid : inventoryList f K = greedyList f K 0 := by
        cases K with
        | zero => simp [inventoryList,greedyList,greedyPrefix]
        | succ n =>
          have hs : stock f n (f (n+1)) = f := by funext i; simp [stock]; rintro rfl; rfl
          have hl := stock_list f n (f (n+1))
          rw [hs] at hl
          rw [hl]
          simp [greedyList,greedyPrefix]
      rw [hid]
      refine ⟨hperm,?_⟩
      cases K with
      | zero =>
        have h : g = [] := List.length_eq_zero_iff.mp (by simpa [cap,sumUpTo] using hlen)
        rw [h]; trivial
      | succ n =>
        obtain ⟨⟨_,hl,_⟩,hs⟩ := (mem_good _ _ _ _).mp (full_good.mpr hg)
        exact adjSumGe_of_greedy_eq_full f n g hpos hseg hl hs
    · have hh := (hits_le (K+1) g).trans (hseg (K+1))
      simp [P,many,show ¬ (f (K+1)+1 ≤ hits (K+1) g) by omega]
  have he : ∀ l : List (List ℕ), (l.filter (fun g => !P g)).length +
      (l.filter P).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons g l ih =>
      cases hp : P g <;> simp only [List.filter_cons,hp,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega
  exact (Nat.add_le_add_right hw _).trans (he W).le

/-- Both bounds apply to the very same rejection fraction. -/
private theorem sharp_of_lower {f : ℕ → ℕ} {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c)
    (lower : ∃ D : ℝ, 0 < D ∧ ∀ᶠ K : ℕ in atTop,
      let L := validWords (K+1) (inventoryList f K)
      (L.length:ℝ)*exp (-(D*(K:ℝ)^p)) ≤ ((L.filter (many (K+1) (f (K+1)+1))).length:ℝ)) :
    ∃ a D : ℝ, 0 < a ∧ a < D ∧ ∀ᶠ K : ℕ in atTop,
      let W := validWords (K+1) (inventoryList f K)
      let E := minimizers f (cap f K)
      E.Finite ∧ 0 < E.ncard ∧ 0 < W.length ∧
      W.length * invFact f K = adjProduct (K+1) (greedyList f K 0) ∧
      1 - (E.ncard:ℝ)/W.length ∈ Set.Icc (exp (-(D*(K:ℝ)^p))) (exp (-(a*(K:ℝ)^p))) := by
  obtain ⟨a,ha,hu⟩ := full_layer_count hp hc hf
  obtain ⟨D,hD,hl⟩ := lower
  obtain ⟨_,_,he⟩ := enumeration hp hc hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨a,D+a,ha,by linarith,?_⟩
  filter_upwards [hu,hl,eventually_ge_atTop (N+1)] with K htop hlow hK
  intro W E
  have hid : E.ncard = (good f K 0).length := by
    unfold E
    cases K with
    | zero => omega
    | succ n => exact (count_minimizers (hN n (by omega)).2.1).2
  obtain ⟨hfin,hpos,hw,hpr,_,hu'⟩ := htop
  refine ⟨hfin,hpos,hw,hpr,?_,hu'⟩
  have hwr : (0:ℝ) < W.length := Nat.cast_pos.mpr hw
  have hcnt : (E.ncard:ℝ) + ((W.filter (many (K+1) (f (K+1)+1))).length:ℝ) ≤ W.length := by
    rw [hid]
    exact_mod_cast exclude_many f K
  refine le_trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (show D ≤ D+a by linarith) (by positivity : 0 ≤ (K:ℝ)^p)))) ?_
  rw [le_sub_comm,div_le_iff₀ hwr]
  change (W.length:ℝ)*exp (-(D*(K:ℝ)^p)) ≤
    ((W.filter (many (K+1) (f (K+1)+1))).length:ℝ) at hlow
  linarith

/-- Both bounds apply to the very same rejection fraction. -/
theorem sharp_rejection {f : ℕ → ℕ} {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c) :
    ∃ a D : ℝ, 0 < a ∧ a < D ∧ ∀ᶠ K : ℕ in atTop,
      let W := validWords (K+1) (inventoryList f K)
      let E := minimizers f (cap f K)
      E.Finite ∧ 0 < E.ncard ∧ 0 < W.length ∧
      W.length * invFact f K = adjProduct (K+1) (greedyList f K 0) ∧
      1 - (E.ncard:ℝ)/W.length ∈ Set.Icc (exp (-(D*(K:ℝ)^p))) (exp (-(a*(K:ℝ)^p))) :=
  sharp_of_lower hp hc hf (many_lower hp hc hf)

/-- Both bounds apply to the very same rejection fraction. -/
theorem sharp_rejection_joint {f : ℕ → ℕ} {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c) :
    ∃ a D : ℝ, 0 < a ∧ a < D ∧ ∀ᶠ K : ℕ in atTop,
      let W := validWords (K+1) (inventoryList f K)
      let E := minimizers f (cap f K)
      E.Finite ∧ 0 < E.ncard ∧ 0 < W.length ∧
      W.length * invFact f K = adjProduct (K+1) (greedyList f K 0) ∧
      1 - (E.ncard:ℝ)/W.length ∈ Set.Icc (exp (-(D*(K:ℝ)^p))) (exp (-(a*(K:ℝ)^p))) :=
  sharp_of_lower hp hc hf (ComplementPairs.many_lower_joint hp hc hf)

end Sharpness
#print axioms Sharpness.sharp_rejection

#print axioms Sharpness.sharp_rejection_joint
