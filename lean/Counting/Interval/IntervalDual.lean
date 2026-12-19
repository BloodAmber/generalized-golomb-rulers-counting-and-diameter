import Counting.Interval.IntervalCharge

open Finset Greedy Real
namespace RulerInterval
noncomputable section

structure Certificate (K n : ℕ) (β : ℝ) (w h : ℕ → ℝ) : Prop where
  beta : 0 ≤ β
  price : ∀ x, 0 ≤ w x
  support : ∀ x, x ∉ Icc 1 K → w x = 0
  height : ∀ x, 1 ≤ h x
  row : ∀ y, (∑ x ∈ Icc 1 n, h x * exp (-(β*x + w x + w (x+y)))) ≤ h y

variable {K n : ℕ} {β : ℝ} {w h : ℕ → ℝ}

theorem Certificate.step (C : Certificate K n β w h) (l : List ℕ) :
    (∑ x ∈ Icc 1 n, mass β w h K (l++[x])) ≤ mass β w h K l := by
  unfold mass
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (C.row _) (exp_pos _).le)
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.sum_append,List.sum_singleton,Nat.cast_add,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (C.height x))
  apply exp_le_exp.mpr
  linarith [charge_step C.price C.support (mem_Icc.mp hx).1 l.reverse]

def cost (β : ℝ) (w : ℕ → ℝ) (K n : ℕ) (f : ℕ → ℕ) :=
  β*n + ∑ d ∈ Icc 1 K, (f d:ℝ)*w d

theorem Certificate.fixed_length (C : Certificate K n β w h) (f : ℕ → ℕ)
    (L : List (List ℕ)) (nd : L.Nodup) (m : ℕ) (len : ∀ g ∈ L, g.length = m)
    (pos : ∀ g ∈ L, ∀ x ∈ g, 1 ≤ x) (diam : ∀ g ∈ L, g.sum ≤ n)
    (valid : ∀ g ∈ L, ∀ d, (segSums g).count d ≤ f d) :
    (L.length:ℝ) ≤ h K * exp (cost β w K n f) := by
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
    (mass_nn (fun x => le_trans zero_le_one (C.height x)) β w K)
    (fun l _ => C.step l) m depth
  rw [show mass β w h K [] = h K by simp [mass,charge,segSums]] at ht
  have low : ∀ g ∈ L, exp (-(cost β w K n f)) ≤ mass β w h K g.reverse := by
    intro g hg
    unfold mass
    rw [List.reverse_reverse,List.sum_reverse]
    refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (C.height _))
    apply exp_le_exp.mpr
    exact neg_le_neg (add_le_add (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (diam _ hg)) C.beta) (charge_le C.price C.support (valid g hg)))
  have sumlow : (L.length:ℝ) * exp (-(cost β w K n f)) ≤ (R.map (mass β w h K)).sum := by
    unfold R
    rw [List.map_map]
    clear ht depth letters hr nd len pos diam valid R
    induction L with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,List.map_cons,
        List.sum_cons,Function.comp_apply]
      rw [add_comm]
      exact add_le_add (low _ (by simp)) (ih (fun g hg => low g (List.mem_cons_of_mem _ hg)))
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at sumlow
  exact sumlow.trans (mul_le_mul_of_nonneg_right ht (exp_pos _).le)

end
end RulerInterval
#print axioms RulerInterval.Certificate.fixed_length
