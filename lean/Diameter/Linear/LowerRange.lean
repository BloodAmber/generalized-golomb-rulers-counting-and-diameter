import Diameter.Linear.SmallScore

noncomputable section
open Classical Finset TourFiber
namespace LMGraph
variable {K t u q : ℕ}

lemma num_bound (S : Finset (Vertex K t)) (a b : ℕ)
    (h : ∀ v ∈ S, a ≤ num v ∧ num v < b) : S.card ≤ b-a := by
  have hs : S.image num ⊆ Ico a b := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact mem_Ico.mpr (h v hv)
  have hi : Function.Injective (num (K:=K) (t:=t)) :=
    fun _ _ he => Fin.ext (Nat.succ.inj he)
  have hc := card_le_card hs
  rwa [card_image_of_injective _ hi, Nat.card_Ico] at hc

lemma triple_sum (hK : 2 ≤ K) (ht : t ≤ K) (hu : u ≤ K) (hu1 : 1 ≤ u) :
    ∑ i : Vertex K t, ((smallPrior i u).card : ℝ) / count i ≤ u := by
  let A : Finset (Vertex K t) := univ.filter fun i => num i ≤ K
  let B : Finset (Vertex K t) := univ.filter fun i => ¬num i ≤ K
  have hA : A.card ≤ K := by
    have h := num_bound A 1 (K+1) (fun v hv =>
      ⟨Nat.succ_pos _,Nat.lt_succ_of_le (mem_filter.mp hv).2⟩)
    omega
  have hB : B.card ≤ 1 := by
    have h := num_bound B (K+1) (K+2) (fun v hv => by
      have h1 := (mem_filter.mp hv).2
      have h2 := weight_le v
      unfold weight at h2
      omega)
    omega
  have hk : (0 : ℝ) < K := by positivity
  have h1 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  rw [← sum_filter_add_sum_filter_not univ (fun i : Vertex K t => num i ≤ K)]
  refine le_trans (add_le_add
    (sum_le_sum (s:=A) fun i hi => prior_fraction hK hu hu1 i (mem_filter.mp hi).2)
    (sum_le_sum (s:=B) (g:=fun _ => (1 : ℝ)) ?_)) ?_
  · intro i _
    rw [div_le_one (by exact_mod_cast count_pos i : 0 < (count i : ℝ))]
    exact_mod_cast ((card_le_card (filter_subset (fun j => num j < u) (prior i))).trans_eq
      (prior_card hK ht i))
  · rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have ha : (A.card : ℝ) ≤ K := by exact_mod_cast hA
    have hb : (B.card : ℝ) ≤ 1 := by exact_mod_cast hB
    have h := mul_le_mul_of_nonneg_right ha (div_nonneg (sub_nonneg.mpr h1) hk.le)
    rw [mul_div_cancel₀ _ hk.ne'] at h
    linarith

#print axioms triple_sum

theorem lower_range_mass (hK : 2 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m]
    (hu : u ≤ K) (hu1 : 1 ≤ u) (q : ℕ) (B : ℝ) :
    ((graph hK t b U).network m).mass weight (K+3+u) q B ≤ (K : ℝ)+2 := by
  obtain ⟨S,hs,he⟩ := path_data hK ht b U m q (K+3+u) B (by omega)
  rw [he, score_average hK ht (q+1) (by omega) S hs]
  refine (sum_le_sum fun i _ => past_small hK ht hu S hs i).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  let A := univ.filter fun i : Vertex K t => u ≤ num i
  have hA := num_bound A u (K+2) (fun v hv => by
    have h := weight_le v
    unfold weight at h
    exact ⟨(mem_filter.mp hv).2,by omega⟩)
  have ha : (A.card : ℝ) + u ≤ (K : ℝ)+2 :=
    by exact_mod_cast (show A.card + u ≤ K+2 by omega)
  exact (add_le_add_left (triple_sum (t:=t) hK ht hu hu1) (A.card : ℝ)).trans ha

#print axioms lower_range_mass
end LMGraph
