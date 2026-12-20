import Counting.Interval.MarkTiltRows

noncomputable section
namespace RulerInterval.MarkTilt
open Finset Real Soft
variable {a t : ℝ} {n x y K : ℕ}

open Greedy

def capital (a t : ℝ) (n : ℕ) (l : List ℕ) :=
  Soft.height a n (l.reverse.head?.getD (2*n)) *
    exp (t*l.length - (4*a*l.sum + charge (fee a t n) l.reverse))

lemma height_one (_ha : 0 < a) (n x : ℕ) : 1 ≤ Soft.height a n x := by
  unfold Soft.height
  split
  · next hx =>
      have hx' : (1:ℝ) ≤ x := by exact_mod_cast (mem_Icc.mp hx).1
      exact hx'.trans (le_add_of_nonneg_right (by positivity))
  · simp

lemma capital_nn (ha : 0 < a) (t : ℝ) (n : ℕ) (l : List ℕ) : 0 ≤ capital a t n l :=
  mul_nonneg (zero_le_one.trans (height_one ha n _)) (exp_pos _).le

lemma step (ha : 0 < a) (t : ℝ) (n : ℕ) (l : List ℕ) :
    (∑ x ∈ Icc 1 n, capital a t n (l++[x])) ≤ capital a t n l := by
  unfold capital
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (row ha t n _) (exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun x hx => ?_
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.head?_cons,
    Option.getD_some,List.sum_append,List.sum_singleton,Nat.cast_add,List.length_append,
    List.length_singleton,Nat.cast_one,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (height_one ha n x))
  apply exp_le_exp.mpr
  linarith [charge_step (nn ha t n) (K:=2*n) (fun i hi => if_neg hi) (mem_Icc.mp hx).1 l.reverse]

theorem fixed (ha : 0 < a) (t : ℝ) (f : ℕ → ℕ) {u : ℝ}
    (L : List (List ℕ)) (nd : L.Nodup) (m : ℕ) (len : ∀ g ∈ L, g.length = m)
    (pos : ∀ g ∈ L, ∀ x ∈ g, 1 ≤ x) (diam : ∀ g ∈ L, g.sum ≤ n)
    (valid : ∀ g ∈ L, ∀ d, (segSums g).count d ≤ f d)
    (lower : ∀ g ∈ L, u ≤ t*m) :
    (L.length:ℝ) ≤ Soft.height a n (2*n) * exp (cost (4*a) (fee a t n) (2*n) n f - u) := by
  let R := L.map List.reverse
  have hr : R.Nodup := nd.map List.reverse_injective
  have letters (l) (hl : l ∈ R) (x) (hx : x ∈ l) : x ∈ Icc 1 n := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
    have hm := List.mem_reverse.mp hx
    exact mem_Icc.mpr ⟨pos g hg x hm,(List.single_le_sum (fun _ _ => Nat.zero_le _) _ hm).trans
      (diam g hg)⟩
  have depth (l) (hl : l ∈ R) : l.length = m := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
    rw [List.length_reverse,len g hg]
  have ht := PrefixTree.tree_bound _ _ R hr letters
    (capital_nn ha t n) (fun l _ => step ha t n l) m depth
  rw [show capital a t n [] = Soft.height a n (2*n) by simp [capital,charge,segSums]] at ht
  have low : ∀ g ∈ L, exp (-(cost (4*a) (fee a t n) (2*n) n f - u)) ≤ capital a t n g.reverse := by
    intro g hg
    unfold capital cost
    rw [List.reverse_reverse,List.sum_reverse,List.length_reverse,len g hg]
    refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (height_one ha _ _))
    apply exp_le_exp.mpr
    have hv := charge_le (nn ha t n) (K:=2*n) (fun i hi => if_neg hi) (valid g hg)
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (diam _ hg)) (show 0 ≤ 4*a by positivity),lower g hg]
  have sumlow : (L.length:ℝ) * exp (-(cost (4*a) (fee a t n) (2*n) n f - u)) ≤ (R.map (capital a t n)).sum := by
    unfold R
    rw [List.map_map]
    clear ht depth letters hr nd len pos diam valid lower R
    induction L with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,List.map_cons,
        List.sum_cons,Function.comp_apply]
      rw [add_comm]
      exact add_le_add (low _ (by simp)) (ih (fun g hg => low g (List.mem_cons_of_mem _ hg)))
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at sumlow
  exact sumlow.trans (mul_le_mul_of_nonneg_right ht (exp_pos _).le)

end RulerInterval.MarkTilt
#print axioms RulerInterval.MarkTilt.fixed
