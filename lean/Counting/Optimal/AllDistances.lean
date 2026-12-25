import Counting.Optimal.ScaledShort

noncomputable section
open Classical Finset TourFiber Greedy Real LMGraph
namespace LMScale
variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (m : ℕ) [NeZero m]
local notation "N" => Rectangles.network (graph hK t (blocks K) (cutoff K)) m

def bad (s : (N).Experiment) :=
  ∃ u : ℕ, fails hK (blocks K) (cutoff K) m (K+3+u) s
def success (s : (N).Experiment) :=
  ∃ x, (N).Reads x s ∧ (∀ d, (segSums (Network.readGaps weight x)).count d ≤ d-1) ∧
    ∀ d ≥ K+2, (segSums (Network.readGaps weight x)).count d ≤ d-2

include ht in
theorem all_bad (hm : m = K*(K+1)/2+t) (h30 : 30 ≤ K) (hl : 12000000 ≤ log K) :
    (Nat.card {s : (N).Experiment // bad hK m s} : ℝ) / Nat.card (N).Experiment ≤
      2 / (K : ℝ)^3 := by
  let U := cutoff K
  let P (u : ℕ) (s : (N).Experiment) := fails hK (blocks K) U m (K+3+u) s
  have hi : (fun s => ∃ u ≥ U+1, P u s) =
      (fun s : (N).Experiment => ∃ d ≥ K+4+U, ∃ x, (N).Reads x s ∧
        d-1 ≤ (segSums (Network.readGaps weight x)).count d) := by
    funext s
    apply propext
    constructor
    · rintro ⟨u,hu,h⟩
      exact ⟨K+3+u,by omega,h⟩
    · rintro ⟨d,hd,h⟩
      refine ⟨d-(K+3),by omega,?_⟩
      unfold P
      rwa [show K+3+(d-(K+3)) = d by omega]
  have h := split_tail P 0 (U+1) (1 / ((K : ℝ)^3 * (U+1))) (7 / (K : ℝ)^4)
    (by positivity) (fun u _ hu => scaled_short hK ht m h30 hl u (by omega : u ≤ U))
    (by rw [hi]; exact joint_above hK ht m hm h30 hl)
  have he : (fun s => ∃ u ≥ 0, P u s) = bad (t:=t) hK m := by
    funext s; simp [bad,P,U]
  rw [he] at h
  refine h.trans ?_
  push_cast
  have hk : (30 : ℝ) ≤ K := by exact_mod_cast h30
  have hc : ((U : ℝ)+1) * (1 / ((K : ℝ)^3 * (U+1))) = 1 / (K : ℝ)^3 := by
    field_simp
    ring
  rw [hc]
  have h7 : 7 / (K : ℝ)^4 ≤ 1 / (K : ℝ)^3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (show (7 : ℝ) ≤ K by linarith)
      (show 0 ≤ (K : ℝ)^3 by positivity)]
  simp only [div_eq_mul_inv] at h7 ⊢
  linarith

include ht in
theorem good_or_bad {s : (N).Experiment} (hr : ∃ w, (N).Reads w s) :
    success hK m s ∨ bad hK m s := by
  by_cases hb : bad hK m s
  · exact Or.inr hb
  obtain ⟨x,hx⟩ := hr
  have reserve (d : ℕ) (hd : K+2 ≤ d) :
      (segSums (Network.readGaps weight x)).count d ≤ d-2 := by
    by_cases hsmall : d ≤ K+2
    · have := tiny_count hK ht (blocks K) (cutoff K) m hx d (by omega) hsmall
      omega
    by_contra! h
    apply hb
    refine ⟨d-(K+3),?_⟩
    rw [show K+3+(d-(K+3)) = d by omega]
    exact ⟨x,hx,by omega⟩
  refine Or.inl ⟨x,hx,?_,reserve⟩
  intro d
  by_cases h0 : d = 0
  · subst d
    have hp : ∀ y ∈ Network.readGaps weight x, 0 < y := by
      intro y hy
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
      exact Nat.succ_pos _
    rw [Saturation.count_segSums_zero hp]
  by_cases hd : d ≤ K+2
  · have := tiny_count hK ht (blocks K) (cutoff K) m hx d (by omega) hd
    omega
  exact (reserve d (by omega)).trans (by omega)

#print axioms all_bad
#print axioms good_or_bad

lemma cover_count {Ω : Type} [Finite Ω] (C A B : Ω → Prop) (h : ∀ x, C x → A x ∨ B x) :
    Nat.card {x // C x} ≤ Nat.card {x // A x} + Nat.card {x // B x} := by
  letI := Fintype.ofFinite Ω
  have sub : univ.filter C ⊆ univ.filter A ∪ univ.filter B := by
    intro x hx
    simp only [mem_union, mem_filter, mem_univ, true_and]
    exact h x (mem_filter.mp hx).2
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using
    (card_le_card sub).trans (card_union_le _ _)

lemma success_arith {a b c n k s : ℝ} (hk : 30 ≤ k) (hn : 0 < n)
    (hc : 0 ≤ c) (hs : s ≤ k^2)
    (h : 1 ≤ 2*s*(c/n)) (hb : b/n ≤ 2/k^3) (ht : c ≤ a+b) :
    n ≤ 4*k^2*a := by
  have hp : 0 < k := by linarith
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (show 2*s ≤ 2*k^2 by linarith) (div_nonneg hc hn.le))
  rw [← mul_div_assoc, le_div_iff₀ hn] at h'
  rw [div_le_div_iff₀ hn (by positivity)] at hb
  have hb' : 4*k^2*b ≤ n := by
    apply le_of_mul_le_mul_right _ hp
    linarith [mul_le_mul_of_nonneg_right hk hn.le]
  linarith [mul_le_mul_of_nonneg_left ht (sq_nonneg k)]

include ht in
theorem success_count (hm : m = K*(K+1)/2+t) (h30 : 30 ≤ K) (hl : 12000000 ≤ log K) :
    Nat.card (N).Experiment ≤ 4*K^2*Nat.card {s : (N).Experiment // success hK m s} := by
  have hc := cover_count (fun s : (N).Experiment => ∃ w, (N).Reads w s)
    (success hK m) (bad hK m) (fun _ => good_or_bad hK ht m)
  have hs : K*(K+1)/2 ≤ K^2 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 2)]
    nlinarith
  have h := success_arith (a:=(Nat.card {s : (N).Experiment // success hK m s} : ℝ))
    (k:=K) (by exact_mod_cast h30)
    (AllLayers.space_pos hK ht (blocks K) (cutoff K) m)
    (by positivity) (by exact_mod_cast hs)
    (AllLayers.uniform_lower hK ht (blocks K) (cutoff K) m hm)
    (all_bad hK ht m hm h30 hl) (by exact_mod_cast hc)
  exact_mod_cast h

#print axioms success_count
end LMScale
