import Counting.LowerBounds.LayerFees

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}

variable {d : ℕ → ℝ} {F : List ℕ → ℝ}

lemma rebate_sum (g : List ℕ) (k s a : ℕ) :
    tally (rebate k s a) g =
      if a ≤ 2*k+6*s then tally (flags k s) g / ((k:ℝ)+s) else 0 := by
  induction g using List.reverseRecOn with
  | nil => simp [tally,rebate]
  | append_singleton g y ih =>
    rw [tally_snoc,tally_snoc,ih,rebate]
    split <;> simp [add_div]

lemma saving {c K S M : ℝ} (hc : 1/2 ≤ c) (hk : 0 < K)
    (hs : 0 ≤ S) (hs' : 1000*S ≤ K) (hm : K^2/4 ≤ M) :
    c*(2*(K+S)+4*S-M/(K+S)) + 6*S*(2*(K+6*S))/(K+S) ≤ c*(2*K) := by
  have hp : 0 < K+S := by linarith
  have ht : 100*S ≤ M/(K+S) := by
    rw [le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hs' hs,mul_le_mul_of_nonneg_right hs' hk.le]
  have hu : 6*S*(2*(K+6*S))/(K+S) ≤ 36*S := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hs' hs]
  linarith [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ c),mul_le_mul_of_nonneg_right hc hs]

theorem long_budget {L : ℕ} {c : ℝ} (hc : 1/2 ≤ c)
    (hk : 0 < k) (hs : 1000*s ≤ k) (ha : 2*k+2 ≤ a)
    (he : I = Icc L (k+s)) (hl : 1 ≤ L)
    (hd : ∀ y ∈ I, 0 < d y ∧ d y ≤ (k:ℝ)+s)
    (hm : (k:ℝ)^2/4 ≤ ∑ y ∈ I.filter (fun y => y+s ≤ k), d y)
    (h0 : F [] = 0)
    (hf : ∀ g y, y ∈ I → AdjOk (k+1) (g++[y]) →
      F (g++[y]) ≤ ((candidates I k a y g).card:ℝ)/d y)
    (hg : AdjOk (k+1) g) (hi : ∀ x ∈ g, x ∈ I)
    (hv : ∀ i ∈ I, (g.count i:ℝ) ≤ c*d i)
    (hb : ∀ i ∈ Ioc k (k+6*s), (segSums g).count i ≤ 2*i) :
    tally F g ≤ c*(min a (4*k):ℕ) := by
  have hI (x) (hx : x ∈ I) : 1 ≤ x ∧ x ≤ k+s := by
    rw [he,mem_Icc] at hx
    omega
  have hc' : 0 ≤ c := by linarith
  have ht := exposure (fun x hx => (hI x hx).2) (by omega) ha hd h0 hf hg hi
  have h1 := (word_fee hd hi hv he a).trans
    (mul_le_mul_of_nonneg_left (fee_sum hI hd a) hc')
  have h2 := credit k s a g
  rw [rebate_sum] at ht
  by_cases hu : a ≤ 2*k+6*s
  · rw [if_pos hu] at ht h1
    have h3 := (exceptions k s g).trans (load_bound (c:=2) (by norm_num)
      (fun i hii => by exact_mod_cast hb i hii))
    have h4 := div_le_div_of_nonneg_right h3 (by positivity : 0 ≤ (k:ℝ)+s)
    have h5 := saving hc (Nat.cast_pos.mpr hk) (Nat.cast_nonneg s) (by exact_mod_cast hs) hm
    have h6 := mul_le_mul_of_nonneg_left
      (show (2:ℝ)*k ≤ (min a (4*k):ℕ) by exact_mod_cast (show 2*k ≤ min a (4*k) by omega)) hc'
    linarith only [ht,h1,h2,h4,h5,h6]
  rw [if_neg hu] at ht h1
  have h6 := mul_le_mul_of_nonneg_left
    (show (2:ℝ)*k + 6*s ≤ (min a (4*k):ℕ) by exact_mod_cast (show 2*k+6*s ≤ min a (4*k) by omega)) hc'
  linarith

end RulerInterval.Layers
#print axioms RulerInterval.Layers.long_budget
