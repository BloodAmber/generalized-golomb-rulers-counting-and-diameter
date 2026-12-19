import Diameter.Superlinear.SuperlinearMain
import Foundations.PointSets

open Greedy ExactRuler Marks Filter Adjacency
namespace Superlinear

def admissible (f : ℕ → ℕ) (m : ℕ) (A : Finset ℕ) :=
  A.card = m+1 ∧ (sorted A).head? = some 0 ∧
  ∀ d, (differences (sorted A)).count d ≤ f d

def optimal (f : ℕ → ℕ) (m : ℕ) (A : Finset ℕ) :=
  admissible f m A ∧ ∀ B, admissible f m B → diameter A ≤ diameter B

variable {f : ℕ → ℕ} {m : ℕ} {p c : ℝ}

lemma decode {A : Finset ℕ} (ha : admissible f m A) :
    ∃ g, Valid f m g ∧ marks g = A := by
  obtain ⟨hc,hz,hd⟩ := ha
  have hs : (sorted A).Pairwise (· < ·) := Finset.sort_sorted_lt A
  have hn : (sorted A).length = m+1 := by rw [sorted,Finset.length_sort,hc]
  cases he : sorted A with
  | nil => simp [he] at hn
  | cons a l =>
    rw [he] at hz hs
    have : a = 0 := Option.some.inj hz
    subst a
    obtain ⟨g,hp,hg⟩ := recover 0 l hs
    have he' := he.trans hg.symm
    rw [he',length_points] at hn
    rw [he',distances] at hd
    refine ⟨g,⟨hp,by omega,hd⟩,?_⟩
    rw [marks,← he',sorted,Finset.sort_toFinset]

lemma encode {g : List ℕ} (hg : Valid f m g) : admissible f m (marks g) := by
  have hh := sorted_marks hg.1
  have hl := congrArg List.length hh
  rw [sorted,Finset.length_sort,length_points,hg.2.1] at hl
  unfold admissible
  rw [hh,distances]
  exact ⟨hl,rfl,hg.2.2⟩

lemma optimal_iff {g : List ℕ} (hg : Valid f m g) :
    optimal f m (marks g) ↔ Minimal f m g := by
  constructor
  · intro h
    refine ⟨hg,fun l hl => ?_⟩
    simpa only [diam hg.1,diam hl.1] using h.2 _ (encode hl)
  · intro h
    refine ⟨encode hg,fun B hB => ?_⟩
    obtain ⟨l,hl,rfl⟩ := decode hB
    rw [diam hg.1,diam hl.1]
    exact h.2 l hl

def minimizers (f : ℕ → ℕ) (m : ℕ) := {A | optimal f m A}

theorem diameter_formula (hp : 1 < p) (hc : 0 < c) (hf : Growth f p c) :
    ∀ᶠ m : ℕ in atTop, ∃ K t, m = cap f K+t ∧ t < f (K+1) ∧
      ∃ A ∈ minimizers f m, diameter A = greedySum f K t := by
  filter_upwards [all_sizes hp hc hf] with m hm
  obtain ⟨K,t,he,ht,g,hg,hs⟩ := hm
  exact ⟨K,t,he,ht,marks g,(optimal_iff hg.1).mpr hg,(diam hg.1.1).trans hs⟩

lemma count_minimizers {K : ℕ} (h : ∀ g, g ∈ good f K 0 ↔ Minimal f (cap f K) g) :
    (minimizers f (cap f K)).Finite ∧
    (minimizers f (cap f K)).ncard = (good f K 0).length := by
  let S := (good f K 0).toFinset
  have mem (g) : g ∈ (S : Set (List ℕ)) ↔ Minimal f (cap f K) g := by simp [S,h]
  have he : minimizers f (cap f K) = marks '' (S : Set (List ℕ)) := by
    ext A
    constructor
    · intro ha
      change optimal f (cap f K) A at ha
      obtain ⟨g,hg,rfl⟩ := decode ha.1
      exact ⟨g,(mem g).mpr ((optimal_iff hg).mp ha),rfl⟩
    · rintro ⟨g,hg,rfl⟩
      have hm := (mem g).mp hg
      exact (optimal_iff hm.1).mpr hm
  have hi : Set.InjOn marks (S : Set (List ℕ)) := fun g hg l hl =>
    marks_injective ((mem g).mp hg).1.1 ((mem l).mp hl).1.1
  rw [he,Set.ncard_image_of_injOn hi,Set.ncard_coe_Finset]
  exact ⟨S.finite_toSet.image _,List.toFinset_card_of_nodup (no_duplicates _ _ _)⟩

theorem relative_enumeration (hp : 1 < p) (hc : 0 < c) (hf : Growth f p c) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      let W := candidates f n (f (n+1))
      let E := minimizers f (cap f (n+1))
      E.Finite ∧ 0 < E.ncard ∧
      W.length * invFact f (n+1) = adjProduct (n+2) (greedyList f (n+1) 0) ∧
      1 - (E.ncard:ℝ)/W.length ∈ Set.Icc 0 (Real.exp (-(a*(n:ℝ)^p))) := by
  obtain ⟨a,ha,h⟩ := enumeration hp hc hf
  refine ⟨a,ha,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨hp',hm,he,hl⟩ := hn
  obtain ⟨hfin,heq⟩ := count_minimizers hm
  intro W E
  unfold E
  rw [heq]
  exact ⟨hfin,hp',he,hl⟩

/-- The full-layer statement in the manuscript's index K. -/
theorem full_layer_count (hp : 1 < p) (hc : 0 < c) (hf : Growth f p c) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ K : ℕ in atTop,
      let W := validWords (K+1) (inventoryList f K)
      let E := minimizers f (cap f K)
      E.Finite ∧ 0 < E.ncard ∧ 0 < W.length ∧
      W.length * invFact f K = adjProduct (K+1) (greedyList f K 0) ∧
      1 - (E.ncard:ℝ)/W.length ∈ Set.Icc 0 (Real.exp (-(a*(K:ℝ)^p))) := by
  obtain ⟨a,ha,h⟩ := relative_enumeration hp hc hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨a*(1/2:ℝ)^p,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+2)] with K hK
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hh := hN n (by omega)
  have he : stock f n (f (n+1)) = f := by funext i; simp [stock]; rintro rfl; rfl
  simp only [candidates,he] at hh
  intro W E
  refine ⟨hh.1,hh.2.1,?_,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.trans ?_⟩
  · by_contra hzero
    have hz : W.length = 0 := Nat.eq_zero_of_not_pos hzero
    have hle : 1 - (E.ncard:ℝ)/W.length ≤ Real.exp (-(a*(n:ℝ)^p)) := hh.2.2.2.2
    rw [hz,Nat.cast_zero,div_zero,sub_zero] at hle
    have hn : 0 < n := by omega
    exact (not_lt.mpr hle) (Real.exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity)))
  · apply Real.exp_le_exp.mpr
    apply neg_le_neg
    rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ ha.le
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    push_cast
    have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith

end Superlinear
#print axioms Superlinear.diameter_formula
#print axioms Superlinear.relative_enumeration
#print axioms Superlinear.full_layer_count
