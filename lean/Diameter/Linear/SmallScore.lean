import Diameter.Linear.MassBound

noncomputable section
open Classical Finset TourFiber
namespace LMGraph
variable {K t u q : ℕ}

lemma small_cases (hu : u ≤ K) {i j : Vertex K t} {l : List (Vertex K t)}
    {a : Record K t} (ha : a.valid (K+3+u) q) (hp : a.hist <+: i::j::l) :
    (a.hist = [i] ∧ u ≤ num i) ∨ (a.hist = [i,j] ∧ num j < u) := by
  have hc : (a.last :: a.hist).Chain' (fun x y => edge y x) := by
    have h := (List.chain'_reverse (R := fun x y => edge y x) (l := a.word)).mpr ha.2.2.1
    simp only [Record.word, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.reverse_reverse] at h
    exact (List.chain'_cons.mp h).2
  have hs := ha.2.2.2
  have hn := ha.1
  generalize a.hist = p at *
  match p with
  | [] => contradiction
  | [x] =>
    simp at hp
    subst x
    have h := weight_le a.last
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, weight] at hs
    unfold weight at h
    exact Or.inl ⟨rfl,by omega⟩
  | [x,y] =>
    simp at hp
    obtain ⟨rfl,rfl⟩ := hp
    have h := edge_lb (List.chain'_cons.mp hc).1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, weight] at hs
    unfold weight at h
    exact Or.inr ⟨rfl,by omega⟩
  | x::y::z::xs =>
    have h1 := edge_lb (List.chain'_cons.mp hc).1
    have h2 := edge_lb (List.chain'_cons.mp (List.chain'_cons.mp (List.chain'_cons.mp hc).2).2).1
    simp only [List.map_cons, List.sum_cons] at hs
    omega

lemma small_score (hK : 2 ≤ K) (ht : t ≤ K) (hu : u ≤ K)
    (S : Finset (Record K t)) (hv : ∀ a ∈ S, a.valid (K+3+u) q)
    (i j : Vertex K t) (l : List (Vertex K t)) :
    score S (i::j::l) ≤ (if u ≤ num i then 1 else 0) + (if num j < u then 1 else 0) := by
  let P (a : Record K t) := a.hist.length % 2 = 1
  have aux (T : Finset (Record K t)) (hT : T ⊆ S) (p : Prop) [Decidable p]
      (k : ℕ) (h : ∀ a ∈ T, a.hist <+: i::j::l → p ∧ a.hist.length % 2 = k) :
      score T (i::j::l) ≤ if p then 1 else 0 := by
    split
    · exact parity_le hK ht T (fun a ha => hv a (hT ha)) _
        (fun a ha b hb pa pb => (h a ha pa).2.trans (h b hb pb).2.symm)
    · rename_i hn
      exact le_of_eq (sum_eq_zero fun a ha => if_neg fun hp => hn (h a ha hp).1)
  unfold score
  rw [← sum_filter_add_sum_filter_not S P]
  apply add_le_add
  · refine aux _ (filter_subset _ _) _ 1 ?_
    intro a ha hp
    obtain ⟨ha,hp'⟩ := mem_filter.mp ha
    rcases small_cases hu (hv a ha) hp with h|h
    · exact ⟨h.2,hp'⟩
    · simp [P,h.1] at hp'
  · refine aux _ (filter_subset _ _) _ 0 ?_
    intro a ha hp
    obtain ⟨ha,hp'⟩ := mem_filter.mp ha
    rcases small_cases hu (hv a ha) hp with h|h
    · simp [P,h.1] at hp'
    · exact ⟨h.2,by simp [h.1]⟩

#print axioms small_score

def smallPrior (i : Vertex K t) (u : ℕ) := (prior i).filter fun j => num j < u

lemma prior_fraction (hK : 2 ≤ K) (hu : u ≤ K) (hu1 : 1 ≤ u)
    (i : Vertex K t) (hi : num i ≤ K) :
    ((smallPrior i u).card : ℝ) / count i ≤ ((u : ℝ)-1) / K := by
  have h : (smallPrior i u).card ≤ u - (K+1-num i) := by
    have hsub : (smallPrior i u).image num ⊆ Ico (K+1-num i) u := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨he,hj⟩ := mem_filter.mp hj
      have h := edge_lb (mem_filter.mp he).2
      unfold weight at h
      exact mem_Ico.mpr ⟨by omega,hj⟩
    have hinj : Function.Injective (num (K:=K) (t:=t)) :=
      fun _ _ he => Fin.ext (Nat.succ.inj he)
    have hc := card_le_card hsub
    rwa [card_image_of_injective _ hinj, Nat.card_Ico] at hc
  have hp : 0 < num i := Nat.succ_pos _
  rw [count, if_pos hi, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  by_cases hz : (smallPrior i u).card = 0
  · rw [hz, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by linarith) (by positivity)
  have hb : ((smallPrior i u).card : ℝ) + K + 1 ≤ (u : ℝ) + num i := by
    exact_mod_cast (show (smallPrior i u).card + K + 1 ≤ u + num i by omega)
  have ha : (num i : ℝ) ≤ K := by exact_mod_cast hi
  have h2 : (u : ℝ) ≤ K := by exact_mod_cast hu
  nlinarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) K),
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h2)]

#print axioms prior_fraction

lemma past_head (hK : 2 ≤ K) (ht : t ≤ K) (i : Vertex K t) (n : ℕ)
    (f : List (Vertex K t) → ℝ) (a : ℝ) (h : ∀ l, f (i::l) ≤ a) :
    past n i f ≤ a := by
  cases n with
  | zero => exact h []
  | succ n =>
    have he := past_const hK ht (n+1) i a
    rw [past] at he ⊢
    refine le_trans ?_ he.le
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => past_mono _ _ _ _ h)
      (by positivity)

lemma past_small (hK : 2 ≤ K) (ht : t ≤ K) (hu : u ≤ K)
    (S : Finset (Record K t)) (hv : ∀ a ∈ S, a.valid (K+3+u) q) (i : Vertex K t) :
    past (q+1) i (score S) ≤
      (if u ≤ num i then 1 else 0) + ((smallPrior i u).card : ℝ) / count i := by
  rw [past]
  have hp : (0 : ℝ) < count i := by exact_mod_cast count_pos _
  calc
    _ ≤ (count i : ℝ)⁻¹ * ∑ j ∈ prior i,
        ((if u ≤ num i then 1 else 0 : ℝ) + if num j < u then 1 else 0) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        past_head hK ht j q _ _ (small_score hK ht hu S hv i j)) (by positivity)
    _ = _ := by
      rw [sum_add_distrib, sum_const, ← sum_filter, sum_const, nsmul_eq_mul, nsmul_eq_mul,
        prior_card hK ht, mul_add, inv_mul_cancel_left₀ hp.ne', mul_one, div_eq_inv_mul]
      rfl

#print axioms past_small
end LMGraph
