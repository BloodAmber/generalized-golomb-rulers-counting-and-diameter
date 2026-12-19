import Counting.LowerBounds.BlendTotals
import Counting.LowerBounds.BlendGood
import Counting.LowerBounds.BlendEntropy
import Counting.Exact.ShortInterval
import Counting.LowerBounds.LowerProbability

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

open Greedy ExactRuler Adjacency Saturation Marks
local notation "D" => letters k r

lemma path_set (h0 : Size k r) {c η : ℝ} (hc : 0 < c) (he : 0 < η)
    {n : ℕ} (hs : c*((moment k + moment (k+2*r))/2) < n)
    {f : ℕ → ℕ} (hf : ∀ i, 6*r ≤ i → (1+η)*c*i+1 ≤ (f i:ℝ))
    {g : List ℕ} (hg : ∀ i ∈ g, i ∈ D) (hw : Within k r c g)
    (ha : AdjOk (k+1) g)
    (hd : ∀ a ∈ Icc (k+1) n, ((segSums g).count a:ℝ) ≤ (1+η)*c*a+1)
    : marks g ∈ sets n f := by
  classical
  have hl : 1 ≤ 6*r := by have := h0.pos; omega
  have hu : 6*r ≤ k := by have := h0.large; omega
  have hp (i) (hi : i ∈ g) := hl.trans (mem_Icc.mp (hg i hi)).1
  have hh : g.sum < n := by exact_mod_cast (cost h0 hc.le hg hw).trans_lt hs
  rw [sets,mem_filter,mem_powerset]
  refine ⟨?_,?_⟩
  · intro x hx
    have := LMTransfer.build_le 0 g x (List.mem_toFinset.mp hx)
    exact mem_range.mpr (by omega)
  intro a
  rw [sorted_marks hp,distances]
  by_cases hm : a ∈ segSums g
  · by_cases hk : a ≤ k
    · have hpos := segSums_pos hp a hm
      rw [count_segSums_eq_count_add_multiSegSums,
        (adjSumGe_iff_count_multiSegSums_zero hp).mp ((bridge _ _).mp ha) a hpos hk,
        add_zero]
      by_cases h : a ∈ g
      · have h1 := hw a (hg a h)
        have h2 := hf a (mem_Icc.mp (hg a h)).1
        have h3 : mass k r a ≤ a := (mass_bounds h0 (hg a h)).2.1
        apply Nat.cast_le (α:=ℝ) |>.mp
        linarith [mul_le_mul_of_nonneg_left h3 hc.le,
          mul_nonneg (mul_nonneg he.le hc.le) (Nat.cast_nonneg (α:=ℝ) a)]
      · simp [List.count_eq_zero_of_not_mem h]
    · have hle : a ≤ n := by
        obtain ⟨l,s,t,rfl,_,rfl⟩ := mem_segSums_iff.mp hm
        simp only [List.sum_append] at hh
        omega
      exact Nat.cast_le (α:=ℝ) |>.mp ((hd a (mem_Icc.mpr ⟨by omega,hle⟩)).trans
        (hf a (by omega)))
  · simp [List.count_eq_zero_of_not_mem hm]


theorem finite_lower (h : Size k r) {η c : ℝ}
    (he : 0 < η) (hc : 0 < c) (hlow : 1 ≤ η*r)
    (hz : 2*η*(4*(k:ℝ)^2) < ∑ j ∈ D, mass k r j)
    (m : ℕ) (hbudget : (m:ℝ) + (2*c+4)*η*(4*(k:ℝ)^2) ≤ c*(∑ j ∈ D, mass k r j))
    {n : ℕ} (hs : c*((moment k + moment (k+2*r))/2) < n)
    (hf : ∀ x : ℕ, 6*r ≤ x → (1+η)*c*x+1 ≤ (lmCap x:ℝ))
    (hprob : (k:ℝ)*exp (-(log (1+η)*η*r)) +
      n*exp (-(((1+η)*log (1+η)-η)*(c*k)/2)) ≤ 1/2) :
    exponent k r m - log (4*(k:ℝ)) ≤ log (sets n lmCap).card := by
  have hi : k ∈ D := mem_Icc.mpr (by have := h.large; omega)
  obtain ⟨G,hg,hl,ha,hw,hd,hm⟩ := good_mass h hi he hc hlow hz m hbudget
    (Icc (k+1) n) (fun a h' => (mem_Icc.mp h').1)
  have ht : 1/2 ≤ ∑ g ∈ G, walk k r k g := by
    have hh : ((Icc (k+1) n).card:ℝ) ≤ n := by
      rw [Nat.card_Icc]
      exact_mod_cast (show n+1-(k+1) ≤ n by omega)
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (alphabet_card h))
        (exp_pos (-(log (1+η)*η*r))).le,
      mul_le_mul_of_nonneg_right hh (exp_pos (-(((1+η)*log (1+η)-η)*(c*k)/2))).le]
  have hsub : G.image marks ⊆ sets n lmCap := by
    intro A hA
    obtain ⟨g,hg',rfl⟩ := mem_image.mp hA
    exact path_set h hc he hs hf (hg g hg') (hw g hg') (ha g hg') (hd g hg')
  have hp (g) (hg' : g ∈ G) (x) (hx : x ∈ g) : 0 < x := by
    have := h.pos
    have := (mem_Icc.mp (hg g hg' x hx)).1
    omega
  have hinj : Set.InjOn marks (G : Set (List ℕ)) :=
    fun a ha b hb e => marks_injective (hp _ ha) (hp _ hb) e
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj] at hcard
  have hcnt (g) (hg' : g ∈ G) (x) : g.count x ≤ x := by
    classical
    have hv := (mem_filter.mp (hsub (mem_image_of_mem marks hg'))).2 x
    rw [sorted_marks (hp _ hg'),distances,count_segSums_eq_count_add_multiSegSums] at hv
    unfold lmCap at hv
    omega
  have hpos : 0 < (G.card:ℝ) := by
    by_contra! hx
    have : G = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast hx))
    norm_num [this] at ht
  exact (entropy h hi G hg hl hcnt ht).trans (log_le_log hpos (Nat.cast_le.mpr hcard))

end RulerInterval.Blend
#print axioms RulerInterval.Blend.finite_lower
