import Probability.Paths.MatchSwitch

noncomputable section
open Classical Finset
namespace TourFiber.Match
variable {X Y C : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq C]
variable (a : X → C) (b : Y → C) (A : Finset X) (P : X → Y → Prop)

lemma sparse_power (hP : ∀ x ∈ A, ∀ y z, P x y → P x z → y = z)
    (L : ℝ) (hl : 0 < L) (hs : ∀ x ∈ A, L ≤ ((fiber a x \ A).card : ℝ))
    (r k : ℕ) (hk : r ≤ k) :
    ((level A P a b k).card : ℝ) ≤ Fintype.card (Maps a b) * (A.card / L)^r := by
  let D := fun x => fiber a x \ A
  have hd (x) (hx : x ∈ A) : 0 < (D x).card := by exact_mod_cast (hl.trans_le (hs x hx))
  have hm : ∑ x ∈ A, (1 : ℝ) / (D x).card ≤ A.card / L := by
    calc
      _ ≤ ∑ _x ∈ A, (1 : ℝ)/L := by
        apply sum_le_sum
        intro x hx
        exact one_div_le_one_div_of_le hl (hs x hx)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one_div]
  induction r generalizing k with
  | zero => simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_univ (level A P a b k))
  | succ r ih =>
    have hh := level_step A P a b hP D
      (fun _ _ _ hy => (mem_filter.mp (mem_sdiff.mp hy).1).2)
      hd k (k-1) (fun x _ y hy => by
        have hya : y ∉ A := (mem_sdiff.mp hy).2
        rw [if_neg hya]
        omega)
    rw [pow_succ, ← mul_assoc (Fintype.card (Maps a b) : ℝ)]
    have ht : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have he := ih (k-1) (by omega)
    have hz : 0 ≤ ∑ x ∈ A, (1 : ℝ) / (D x).card := sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hb0 : 0 ≤ (Fintype.card (Maps a b) : ℝ) * (A.card / L)^r :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hl.le) _)
    have he' := mul_le_mul he hm hz hb0
    exact (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (level A P a b k).card) ht).trans (hh.trans he')

lemma dense_power (hP : ∀ x ∈ A, ∀ y z, P x y → P x z → y = z)
    (u : ℕ) (hm : mean A a ≤ u) :
    ((level A P a b (2*u)).card : ℝ) ≤ Fintype.card (Maps a b) * Real.exp (-(u:ℝ)/12) := by
  let r := (u+3)/4
  have hr : 4*r ≤ u+3 := by unfold r; omega
  have hr' : u ≤ 4*r := by unfold r; omega
  have hr0 : 2*r ≤ 2*u := by unfold r; omega
  have h := level_power A P a b hP (2/3) (by norm_num) r (2*u) hr0
    (hm.trans (by
      have he : 4*(r:ℝ) ≤ u+3 := by exact_mod_cast hr
      push_cast; linarith))
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have he : (2:ℝ)/3 ≤ Real.exp (-(1:ℝ)/3) := by linarith [Real.add_one_le_exp (-(1:ℝ)/3)]
  refine (pow_le_pow_left₀ (by norm_num) he r).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have he' : (u:ℝ) ≤ 4*r := by exact_mod_cast hr'
  linarith

#print axioms sparse_power
#print axioms dense_power
end TourFiber.Match
