import Diameter.Superlinear.LayerReduction

noncomputable section
open Classical Greedy ExactRuler RulerScaling Filter Topology Real Saturation Adjacency
namespace Superlinear

theorem attainment_of_rare {f : ℕ → ℕ} {p c a : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c) (ha : 0 < a) (hr : rare f p a) :
    ∀ᶠ K in atTop, ∀ t, t ≤ f (K+1) →
      ∃ g, Minimal f (cap f K+t) g ∧ g.sum = greedySum f K t := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((transfer hp hc hf ha hr).and (full_usable hp hc hf))
  filter_upwards [eventually_ge_atTop (N+1)] with K hK
  intro t ht
  have hgood : ∃ g, g ∈ good f K t := by
    by_cases h : Usable f K t
    · obtain ⟨g,hg,hres⟩ := survivor ((hN K (by omega)).1 t h).1
      exact ⟨g,candidate_good ht hg hres⟩
    · cases K with
      | zero => omega
      | succ n =>
        obtain ⟨h1,h2⟩ := hN n (by omega)
        obtain ⟨g,hg,hres⟩ := survivor (h1 _ h2).1
        have hsmall : t ≤ (n+2)*f 1 := by
          by_contra! he
          exact h ⟨by omega,he.le,ht⟩
        exact ⟨_,small_good hsmall hg hres⟩
  obtain ⟨g,hg⟩ := hgood
  have hlen := List.length_pos_of_mem hg
  exact ⟨g,(mem_minimal f K t hlen g).mp hg,((mem_good f K t g).mp hg).2⟩

lemma count_le {l k : List (List ℕ)} (hl : l.Nodup) (h : ∀ w ∈ l, w ∈ k) :
    l.length ≤ k.length := by
  rw [← List.toFinset_card_of_nodup hl]
  exact (Finset.card_le_card (show l.toFinset ⊆ k.toFinset from fun _ hw =>
    List.mem_toFinset.mpr (h _ (List.mem_toFinset.mp hw)))).trans (List.toFinset_card_le _)

lemma count_sandwich (f : ℕ → ℕ) (n : ℕ) :
    let W := candidates f n (f (n+1))
    let E := good f (n+1) 0
    E.length ≤ W.length ∧ W.length ≤ E.length + (failed f n (f (n+1))).length := by
  intro W E
  constructor
  · refine count_le (no_duplicates f (n+1) 0) (fun g hg => ?_)
    have h0 := full_good.mpr hg
    obtain ⟨⟨hpos,hlen,hseg⟩,he⟩ := (mem_good _ _ _ _).mp h0
    unfold W candidates
    rw [mem_validWords_iff _ (inventoryList_sorted _ _),stock_list,bridge]
    exact ⟨(greedy_minimizer_iff_reduction _ _ _ _).mp ⟨hpos,hlen,hseg,he⟩ |>.1,
      adjSumGe_of_greedy_eq_full _ _ _ hpos hseg hlen he⟩
  · rw [← List.length_append]
    refine count_le (nodup_validWords _ _) (fun g hg => ?_)
    rw [List.mem_append]
    by_cases h : Reserve f n g
    · exact Or.inl (full_good.mp (candidate_good le_rfl hg h))
    exact Or.inr (List.mem_filter.mpr ⟨hg,by simp [failure,h]⟩)

theorem enumeration_of_rare {f : ℕ → ℕ} {p c a : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c) (ha : 0 < a) (hr : rare f p a) :
    ∀ᶠ n in atTop,
      let W := candidates f n (f (n+1))
      let E := good f (n+1) 0
      0 < E.length ∧ (∀ g, g ∈ E ↔ Minimal f (cap f (n+1)) g) ∧
      W.length * invFact f (n+1) = adjProduct (n+2) (greedyList f (n+1) 0) ∧
      1 - (E.length:ℝ)/W.length ∈ Set.Icc 0 (exp (-((a/2)*(n:ℝ)^p/log n))) := by
  filter_upwards [transfer hp hc hf ha hr,full_usable hp hc hf] with n hn hv
  intro W E
  obtain ⟨h0,h1⟩ := hn _ hv
  obtain ⟨h2,h3⟩ := count_sandwich f n
  change (failed f n (f (n+1))).length < W.length at h0
  change E.length ≤ W.length at h2
  change W.length ≤ E.length + _ at h3
  have he : 0 < E.length := by omega
  have hw : (0:ℝ) < W.length := Nat.cast_pos.mpr (by omega)
  refine ⟨he,mem_minimal f (n+1) 0 he,?_,?_,?_⟩
  · have hs : stock f n (f (n+1)) = f := by funext i; simp [stock]; rintro rfl; rfl
    unfold W candidates
    rw [hs,inventory_count_mul_eq_adjProduct]
    congr 1
    have h := stock_list f n (f (n+1))
    rw [hs] at h
    rw [h]
    simp [greedyList,greedyPrefix]
  · exact sub_nonneg.mpr ((div_le_one hw).mpr (Nat.cast_le.mpr h2))
  · refine le_trans ?_ h1
    change 1 - (E.length:ℝ)/W.length ≤ ((failed f n (f (n+1))).length:ℝ)/W.length
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hw,one_mul,add_comm]
    exact_mod_cast h3

#print axioms attainment_of_rare
#print axioms enumeration_of_rare
end Superlinear
