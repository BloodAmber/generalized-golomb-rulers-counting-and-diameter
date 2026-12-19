import Counting.Relative.LengthTilt

noncomputable section
namespace RulerInterval.LengthTilt
open Greedy Finset Real
variable {K n : ℕ} {δ : ℝ}
local notation "β" => rate K δ
local notation "H" => height K δ

def capital (K : ℕ) (δ : ℝ) (l : List ℕ) :=
  height K δ (l.reverse.head?.getD K) *
    exp (-(3*rate K δ/4*l.sum + rate K δ/4*K*l.length + charge (reduced K δ) l.reverse))

def bill (K n : ℕ) (δ : ℝ) (f : ℕ → ℕ) (m : ℕ) :=
  cost (3*rate K δ/4) (reduced K δ) K n f + rate K δ/4*K*m

lemma capital_nn (h : Ready K δ) (l : List ℕ) : 0 ≤ capital K δ l :=
  mul_nonneg (zero_lt_one.trans (h.hp _)).le (exp_pos _).le

lemma step (h : Ready K δ) (l : List ℕ) :
    (∑ x ∈ Icc 1 n, capital K δ (l++[x])) ≤ capital K δ l := by
  unfold capital
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (row h n _) (exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun x hx => ?_
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.head?_cons,
    Option.getD_some,List.sum_append,List.sum_singleton,Nat.cast_add,List.length_append,
    List.length_singleton,Nat.cast_one,entry,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (zero_lt_one.trans (h.hp x)).le
  apply exp_le_exp.mpr
  linarith [charge_step (nn h) (K:=K) (fun i hi => if_neg hi) (mem_Icc.mp hx).1 l.reverse]

theorem fixed (h : Ready K δ) (f : ℕ → ℕ)
    (L : List (List ℕ)) (nd : L.Nodup) (m : ℕ) (len : ∀ g ∈ L, g.length = m)
    (pos : ∀ g ∈ L, ∀ x ∈ g, 1 ≤ x) (diam : ∀ g ∈ L, g.sum ≤ n)
    (valid : ∀ g ∈ L, ∀ d, (segSums g).count d ≤ f d) :
    (L.length:ℝ) ≤ H K * exp (bill K n δ f m) := by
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
    (capital_nn h) (fun l _ => step h l) m depth
  rw [show capital K δ [] = H K by simp [capital,charge,segSums]] at ht
  have low : ∀ g ∈ L, exp (-(bill K n δ f m)) ≤ capital K δ g.reverse := by
    intro g hg
    unfold capital bill cost
    rw [List.reverse_reverse,List.sum_reverse,List.length_reverse,len g hg]
    refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (h.hp _).le)
    apply exp_le_exp.mpr
    have hv := charge_le (nn h) (K:=K) (fun i hi => if_neg hi) (valid g hg)
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (diam _ hg)) h.bp.le]
  have sumlow : (L.length:ℝ) * exp (-(bill K n δ f m)) ≤ (R.map (capital K δ)).sum := by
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

end RulerInterval.LengthTilt
#print axioms RulerInterval.LengthTilt.fixed
