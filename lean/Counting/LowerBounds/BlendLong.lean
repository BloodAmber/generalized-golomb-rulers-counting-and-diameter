import Counting.LowerBounds.BlendMixing
open Greedy Adjacency Saturation Superlinear RulerScaling RulerConcentration

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

theorem two_endings {T d low : Nat} {g : List Nat} (hg : AdjOk T g) :
    ∃ i j : Nat, ∀ x, low ≤ x → x < low + T → d ∈ suffixSumsPlus x g → x = i ∨ x = j := by
  induction g with
  | nil =>
    exact ⟨d,d,by simp [suffixSumsPlus]; intros; omega⟩
  | cons a g ih =>
    by_cases h : d < (a::g).sum + low
    · obtain ⟨i,j,hij⟩ := ih (by cases g with | nil => trivial | cons => exact hg.2)
      refine ⟨i,j,fun x hx ht hd => hij x hx ht ?_⟩
      rw [suffixSumsPlus,List.mem_cons] at hd
      exact hd.resolve_left (by omega)
    · refine ⟨d-(a::g).sum,d-g.sum,?_⟩
      intro x hx ht hd
      rw [suffixSumsPlus,List.mem_cons] at hd
      rcases hd with hh|hh
      · omega
      cases g with
      | nil =>
        simp [suffixSumsPlus] at hh
        simp [hh]
      | cons b g =>
        have hab : T ≤ a+b := hg.1
        rw [suffixSumsPlus,List.mem_cons] at hh
        rcases hh with he|he
        · omega
        have := suffix_bound he
        simp only [List.sum_cons] at h
        omega

theorem two_increments {T d low : Nat} {g : List Nat} (hg : AdjOk T g)
    (hp : ∀ x ∈ g, 0 < x) :
    ∃ i j : Nat, ∀ x, low ≤ x → x < low + T →
      (segSums (g++[x])).count d - (segSums g).count d ≤
        (if x=i then 1 else 0) + (if x=j then 1 else 0) := by
  obtain ⟨i,j,h⟩ := two_endings (d:=d) (low:=low) hg
  refine ⟨i,j,?_⟩
  intro x hx ht
  rw [count_append_one g x d hp]
  split
  next he =>
    have := h x hx ht ((mem_suffixSumsPlus_iff g x d).mpr he)
    split <;> split <;> omega
  · omega


local notation "I" => letters k r
local notation "P" => prob k r

lemma one_target (h : Size k r) {y : ℕ} (hy : y ∈ I) (i : ℕ) :
    (∑ x ∈ I, P y x * (if x=i then 1 else 0)) ≤ 1 / mass k r y := by
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq']
  split
  · exact div_le_div_of_nonneg_right (edge_range ..).2 (positive h hy).le
  · exact div_nonneg zero_le_one (positive h hy).le

theorem long_step (h0 : Size k r) {y : ℕ} (hy : y ∈ I)
    {g : List ℕ} (hg : AdjOk (k+1) g) (hp : ∀ x ∈ g, 0 < x) (d : ℕ) :
    (∑ x ∈ I, P y x * increment g d x) ≤ 2 / mass k r y := by
  obtain ⟨i,j,h⟩ := two_increments (low:=6*r) (d:=d) hg hp
  have hi := add_le_add (one_target h0 hy i) (one_target h0 hy j)
  rw [← sum_add_distrib, ← add_div,one_add_one_eq_two] at hi
  apply le_trans _ hi
  apply sum_le_sum
  intro x hx
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (nn h0 hy x)
  unfold increment
  have h' := h x hx1 (by omega)
  split <;> split <;> simp_all only [if_true,if_false] <;> exact_mod_cast h'

theorem long_exponential (h0 : Size k r) {y : ℕ} (hy : y ∈ I)
    {g : List ℕ} (hg : AdjOk (k+1) g) (hp : ∀ x ∈ g, 0 < x) (d : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ x ∈ I, P y x * exp (t * increment g d x - (exp t-1)*(2/mass k r y))) ≤ 1 := by
  have h := long_step h0 hy hg hp d
  have he : 0 ≤ exp t-1 := sub_nonneg.mpr (one_le_exp ht)
  simp only [exp_sub,← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ (exp_pos _),one_mul]
  calc
    _ ≤ ∑ x ∈ I, (P y x + (exp t-1) * (P y x * increment g d x)) := by
      apply sum_le_sum
      intro x _
      have hi : increment g d x ∈ Set.Icc (0:ℝ) 1 := by
        rw [increment_eq g hp]
        split <;> simp
      have hi' := mul_le_mul_of_nonneg_left (exp_mul_le_linear_unit hi.1 hi.2 t)
        (nn h0 hy x)
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,stochastic h0 hy]
      rw [mul_div_assoc (exp t-1)]
      linarith [mul_le_mul_of_nonneg_left h he,add_one_le_exp ((exp t-1)*(2/mass k r y))]

end RulerInterval.Blend
#print axioms RulerInterval.Blend.long_exponential
