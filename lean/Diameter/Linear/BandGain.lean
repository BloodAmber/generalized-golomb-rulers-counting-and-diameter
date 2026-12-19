import Diameter.Linear.MassBound

noncomputable section
open Classical Finset TourFiber
namespace LMGraph
variable {K t d q : ℕ}

lemma save_sum {α : Type} (S T : Finset α) (h : T ⊆ S) (f : α → ℝ) (ε : ℝ)
    (h2 : ∀ x ∈ S, f x ≤ 2) (h1 : ∀ x ∈ T, f x ≤ 2-ε) :
    ∑ x ∈ S, f x ≤ 2 * S.card - T.card * ε := by
  have he := sum_le_sum (s:=S) (f:=fun x => f x + if x ∈ T then ε else 0)
    (g:=fun _ => (2 : ℝ)) (by
      intro x hx
      dsimp only
      split
      · rename_i ha; linarith [h1 x ha]
      · simpa using h2 x hx)
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at he
  linarith

lemma band_step (hK : 30 ≤ K) (ht : t ≤ K) (n : ℕ) (v : Vertex K t)
    (hv : v ∈ highBand K t) (f : List (Vertex K t) → ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (h2 : ∀ l, f l ≤ 2)
    (h1 : ∀ u ∈ highBand K t, past n u (fun l => f (v::l)) ≤ 2-ε) :
    past (n+1) v f ≤ 2 - ε/6 := by
  rw [past]
  have hp : (0 : ℝ) < count v := by exact_mod_cast count_pos v
  rw [inv_mul_le_iff₀ hp]
  have hc : (count v : ℝ) ≤ K := by
    have h := (mem_filter.mp hv).2.2
    exact_mod_cast (show count v ≤ K by unfold count; split <;> omega)
  have hs := band_size (t:=t) hK
  refine (save_sum _ _ (band_prior hv) _ ε ?_ h1).trans ?_
  · intro u _
    exact (past_mono n u _ (fun _ => 2) (fun _ => h2 _)).trans_eq
      (past_const (by omega) ht n u 2)
  · rw [prior_card (by omega) ht]
    nlinarith [mul_le_mul_of_nonneg_right hc he, mul_le_mul_of_nonneg_right hs he]

lemma band_score (hK : 30 ≤ K) (ht : t ≤ K)
    (hd : 2*K+4 ≤ d) (hd' : 10*d ≤ 21*K)
    (S : Finset (Record K t)) (hv : ∀ a ∈ S, a.valid d q)
    (i : Vertex K t) (hi : i ∈ highBand K t) :
    past (q+2) i (score S) ≤ 2 - (1/6)/6 := by
  have h := score_two (by omega) ht S hv
  refine band_step hK ht (q+1) i hi _ _ (by norm_num) h ?_
  intro j hj
  refine band_step hK ht q j hj _ 1 (by norm_num) (fun _ => h _) ?_
  intro k hk
  have hb (l : List (Vertex K t)) : score S (i::j::k::l) ≤ 1 := by
    apply parity_le (by omega) ht S hv
    intro a ha b hb pa pb
    rw [band_length hd hd' hi hj hk (hv a ha) pa, band_length hd hd' hi hj hk (hv b hb) pb]
  cases q with
  | zero => simpa [past, show (2 : ℝ) - 1 = 1 by norm_num] using hb []
  | succ n =>
    rw [past, show (2 : ℝ) - 1 = 1 by norm_num]
    have he : past (n+1) k (fun _ => 1) = 1 := past_const (by omega) ht _ _ _
    rw [past] at he
    refine le_trans ?_ he.le
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun u _ =>
      past_mono n u _ _ hb) (by positivity)

#print axioms band_step

theorem upper_mass (hK : 2 ≤ K) (h30 : 30 ≤ K) (ht : t ≤ K) (b U m : ℕ)
    [NeZero m] (hd : 2*K+4 ≤ d) (q : ℕ) (B : ℝ) :
    ((graph hK t b U).network m).mass weight d q B ≤ (1-1/1000) * (d-1 : ℝ) := by
  have hv : (Fintype.card (Vertex K t) : ℝ) ≤ (K : ℝ)+1 := by
    exact_mod_cast (show Fintype.card (Vertex K t) ≤ K+1 by
      unfold Vertex; rw [Fintype.card_fin]; split <;> omega)
  have hk : (30 : ℝ) ≤ K := by exact_mod_cast h30
  have hd0 : 2*(K : ℝ)+4 ≤ d := by exact_mod_cast hd
  by_cases hu : 10*d ≤ 21*K
  · obtain ⟨S,hs,he⟩ := path_data hK ht b U m q d B (by omega)
    rw [he, score_average hK ht (q+2) (by omega) S hs]
    refine (save_sum _ _ (subset_univ _) _ ((1/6)/6) ?_ (band_score h30 ht hd hu S hs)).trans ?_
    · intro i _
      exact (past_mono (q+2) i _ (fun _ => 2) (score_two hK ht S hs)).trans_eq
        (past_const hK ht _ _ _)
    · rw [card_univ]
      linarith [band_size (t:=t) h30]
  · have hu' : 21 * (K : ℝ) < 10 * d := by exact_mod_cast (lt_of_not_ge hu)
    refine (mass_two hK ht b U m (d:=d) (by omega) q B).trans ?_
    linarith

#print axioms upper_mass
end LMGraph
