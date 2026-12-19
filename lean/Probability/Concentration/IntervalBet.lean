import Probability.Concentration.RowBet
namespace RulerInterval
open Real Finset Greedy
noncomputable section
variable {K n : ℕ} {δ t : ℝ} {F : List ℕ → ℕ → ℝ}
local notation "H" => height K δ
local notation "W" => price K δ
local notation "β" => rate K δ

def innovation (K : ℕ) (F : List ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | x::g => F g x - forecastRow K (g.head?.getD K) (F g) + innovation K F g

def capital (K : ℕ) (δ t : ℝ) (F : List ℕ → ℕ → ℝ) (l : List ℕ) :=
  mass (rate K δ) (price K δ) (height K δ) K l *
    exp (t*innovation K F l.reverse - l.length*(8*t^2+2*δ))

lemma capital_step (h : Ready K δ) (hs : 3 ≤ δ^2*K) (n : ℕ)
    (hf : ∀ g x, |F g x| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/4) (l : List ℕ) :
    ∑ x ∈ Icc 1 n, capital K δ t F (l++[x]) ≤ capital K δ t F l := by
  let g := l.reverse
  let y := g.head?.getD K
  let R := 8*t^2+2*δ
  let a := -(β*l.sum + charge W g) + t*innovation K F g - (l.length+1:ℝ)*R
  have hr := mul_le_mul_of_nonneg_right (row_bet h hs n y (hf g) ht ht') (exp_pos a).le
  rw [sum_mul] at hr
  apply le_trans _ (hr.trans (le_of_eq ?_))
  · apply sum_le_sum
    intro x hx
    have hc := charge_step h.nn (K:=K) (fun i hi => if_neg hi) (mem_Icc.mp hx).1 g
    simp only [capital,mass,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.sum_append,List.sum_singleton,Nat.cast_add,List.length_append,List.length_singleton,
      Nat.cast_one,List.head?_cons,Option.getD_some,innovation,term,mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (h.hp x).le)
    apply exp_le_exp.mpr
    unfold a R y g at *
    linarith
  · simp only [capital,mass,mul_assoc,← exp_add]
    unfold a R y g
    congr 2
    ring

theorem capital_bound (h : Ready K δ) (hs : 3 ≤ δ^2*K)
    (hf : ∀ g x, |F g x| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/4)
    (L : List (List ℕ)) (nd : L.Nodup) (letters : ∀ l ∈ L, ∀ i ∈ l, i ∈ Icc 1 n)
    (m : ℕ) (depth : ∀ l ∈ L, l.length = m) :
    (L.map (capital K δ t F)).sum ≤ K := by
  have hn (l) : 0 ≤ capital K δ t F l :=
    mul_nonneg (mass_nn (fun i => zero_le_one.trans (h.hp i).le) _ _ _ _) (exp_pos _).le
  apply le_trans (PrefixTree.tree_bound _ _ L nd letters hn
    (fun l _ => capital_step h hs n hf ht ht' l) m depth)
  simpa [capital,mass,charge,innovation,segSums] using h.hcap K

theorem innovation_count (h : Ready K δ) (hs : 3 ≤ δ^2*K)
    (hf : ∀ g x, |F g x| ≤ 1) (ht0 : 0 ≤ t) (ht' : t ≤ 1/4) (f : ℕ → ℕ)
    (L : List (List ℕ)) (nd : L.Nodup) (m : ℕ) (len : ∀ g ∈ L, g.length = m)
    (pos : ∀ g ∈ L, ∀ x ∈ g, 1 ≤ x) (diam : ∀ g ∈ L, g.sum ≤ n)
    (valid : ∀ g ∈ L, ∀ d, (segSums g).count d ≤ f d)
    {a : ℝ} (bad : ∀ g ∈ L, a ≤ t*innovation K F g - m*(8*t^2+2*δ)) :
    (L.length:ℝ) ≤ K * exp (cost β W K n f - a) := by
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
  have ht := capital_bound h hs hf ht0 ht' R hr letters m depth
  have C := h.certificate n
  have low : ∀ g ∈ L, exp (-(cost β W K n f - a)) ≤ capital K δ t F g.reverse := by
    intro g hg
    unfold capital mass
    rw [List.reverse_reverse,List.sum_reverse,List.length_reverse,len g hg,mul_assoc,← exp_add]
    refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (C.height _))
    apply exp_le_exp.mpr
    unfold cost
    linarith [bad g hg,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (diam _ hg)) C.beta,
      charge_le C.price C.support (valid g hg)]
  have sumlow : (L.length:ℝ) * exp (-(cost β W K n f - a)) ≤ (R.map (capital K δ t F)).sum := by
    unfold R
    rw [List.map_map]
    clear ht depth letters hr nd len pos diam valid bad R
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
#print axioms RulerInterval.capital_bound
#print axioms RulerInterval.innovation_count
