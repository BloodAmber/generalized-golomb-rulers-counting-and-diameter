import Probability.Windows.Empirical

noncomputable section
open Classical Finset RulerMixing RulerWindowTV Rounding Real RulerEntropy
namespace LMScale

def allowance (K m r s : ℕ) (z : ℝ) :=
  (s:ℝ)/((m-r+1:ℕ):ℝ) +
    √(((r+s:ℕ):ℝ) * (40*base K^222+z) / (2*((m-r+1:ℕ):ℝ))) +
    (3/4:ℝ)^(s/2) + 6*r/((K:ℝ)+1)

variable {K t m r s : ℕ} {z : ℝ}
variable {S T : Finset (Fin m → Fin (K+1))}

lemma subfamily_tv (ht : t ≤ K) (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hm : m = K*(K+1)/2+t) (hs : 1 ≤ s) (hr : r ≤ m)
    (ha : ∀ x ∈ S, Attains K t x)
    (hc : classes K t ⊆ S.image (fun x => unoriented (gaps x)))
    (hts : T ⊆ S) (hbig : (S.card:ℝ)*exp (-z) < T.card) :
    tv (jointRandWindow hr (uniformWords T)) (indepRandWindow m r (target K r)) ≤
      allowance K m r s z := by
  obtain ⟨hp,_,hg⟩ := entropy_gap ht hk hl
  have hh : (classes K t).card ≤ S.card :=
    (card_le_card hc).trans card_image_le
  have h0 : 0 < (S.card:ℝ) := hp.trans_le (Nat.cast_le.mpr hh)
  have ht0 : 0 < (T.card:ℝ) := (mul_pos h0 (exp_pos _)).trans hbig
  have hn := card_pos.mp (Nat.cast_pos.mp ht0)
  have hb := log_le_log (mul_pos h0 (exp_pos _)) hbig.le
  rw [log_mul h0.ne' (exp_pos _).ne',log_exp] at hb
  have hgap : log (denom K t) - log (T.card:ℝ) ≤ 40*base K^222+z := by
    linarith [log_le_log hp (Nat.cast_le.mpr hh)]
  refine (joint_le s hr hn).trans ((continuous_bound r s hn).trans ?_)
  refine add_le_add ((discrete_window t hm hn (fun x hx => ha x (hts hx)) hs hr).trans ?_) le_rfl
  exact add_le_add (add_le_add le_rfl (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap (by positivity))
      (by positivity)))) le_rfl

def forecast (f : Test m r (Fin (K+1))) :=
  ∑ a, indepRandWindow m r (target K r) a * f a

theorem one_tail (ht : t ≤ K) (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hm : m = K*(K+1)/2+t) (hs : 1 ≤ s) (hr : r ≤ m)
    (ha : ∀ x ∈ S, Attains K t x)
    (hc : classes K t ⊆ S.image (fun x => unoriented (gaps x)))
    (f : Test m r (Fin (K+1))) (hf : ∀ w, |f w| ≤ 1) (z : ℝ) :
    ((S.filter (fun x => forecast f + 2*allowance K m r s z < empirical hr f x)).card:ℝ)
      ≤ S.card*exp (-z) := by
  let B := S.filter (fun x => forecast f + 2*allowance K m r s z < empirical hr f x)
  by_contra! he
  have hbig : (S.card:ℝ)*exp (-z) < B.card := he
  have hn : B.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hbig))
  have ht' := subfamily_tv ht hk hl hm hs hr ha hc (filter_subset _ _) hbig
  have h1 := test_bound (jointRandWindow hr (uniformWords B))
    (indepRandWindow m r (target K r)) f hf
  rw [integrate_window] at h1
  have h2 : forecast f + 2*allowance K m r s z <
      ∑ x, uniformWords B x * empirical hr f x := by
    refine strict_avg _ (words_prob hn) _ _ (fun x hx => ?_)
    have hxB : x ∈ B := by
      by_contra hh
      simp [uniformWords,hh] at hx
    exact (mem_filter.mp hxB).2
  unfold forecast at h2
  linarith only [ht',h1,h2]

#print axioms subfamily_tv
#print axioms one_tail

theorem empirical_tail (ht : t ≤ K) (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hm : m = K*(K+1)/2+t) (hs : 1 ≤ s) (hr : r ≤ m)
    (ha : ∀ x ∈ S, Attains K t x)
    (hc : classes K t ⊆ S.image (fun x => unoriented (gaps x)))
    (f : Test m r (Fin (K+1))) (hf : ∀ w, |f w| ≤ 1) (z : ℝ) :
    ((S.filter (fun x => 2*allowance K m r s z < |empirical hr f x - forecast f|)).card:ℝ)
      ≤ 2*(S.card*exp (-z)) := by
  let E := 2*allowance K m r s z
  let bad (g : Test m r (Fin (K+1))) := S.filter (fun x => forecast g + E < empirical hr g x)
  have hsub : S.filter (fun x => E < |empirical hr f x - forecast f|) ⊆ bad f ∪ bad (-f) := by
    intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    rw [mem_union]
    rcases lt_abs.mp hb with h|h
    · exact Or.inl (mem_filter.mpr ⟨hx,by linarith⟩)
    · refine Or.inr (mem_filter.mpr ⟨hx,?_⟩)
      have he : empirical hr (-f) x = - empirical hr f x := by simp [empirical]
      have hg : forecast (-f) = -forecast f := by simp [forecast]
      rw [he,hg]
      linarith
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add,two_mul]
  exact add_le_add (one_tail ht hk hl hm hs hr ha hc f hf z)
    (one_tail ht hk hl hm hs hr ha hc (-f) (by simpa using hf) z)

#print axioms empirical_tail
end LMScale
