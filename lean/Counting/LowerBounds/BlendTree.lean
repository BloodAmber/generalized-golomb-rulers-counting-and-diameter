import Counting.LowerBounds.BlendPenalty

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

def walk (k r : ℕ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | x, y :: g => prob k r x y * walk k r y g

def last (i : ℕ) (g : List ℕ) := g.getLast?.getD i

lemma append (k r i j : ℕ) (g : List ℕ) :
    walk k r i (g ++ [j]) = walk k r i g * prob k r (last i g) j := by
  induction g generalizing i with
  | nil => simp [walk,last]
  | cons a g ih =>
    rw [List.cons_append,walk,walk,ih,← mul_assoc]
    cases g with
    | nil => simp [last]
    | cons b t =>
      have hn : b :: t ≠ [] := by simp
      simp [last,List.getLast?_eq_getLast hn]

lemma last_mem (hi : i ∈ letters k r) {g : List ℕ} (hg : ∀ x ∈ g, x ∈ letters k r) :
    last i g ∈ letters k r := by
  by_cases he : g = []
  · simpa [last,he] using hi
  rw [last,List.getLast?_eq_getLast he,Option.getD_some]
  exact hg _ (List.getLast_mem he)

def capital (k r i : ℕ) (g : List ℕ) :=
  (walk k r i g)^2 * exp (g.length * (log (k+r:ℕ) + gain k r) - (g.map (penalty k r)).sum) /
    base k r (last i g)

lemma capital_nn (k r i : ℕ) (g : List ℕ) : 0 ≤ capital k r i g := by
  unfold capital base
  positivity

lemma step (h : Size k r) (hi : i ∈ letters k r) (g : List ℕ)
    (hg : ∀ x ∈ g, x ∈ letters k r) :
    ∑ j ∈ letters k r, capital k r i (g++[j]) ≤ capital k r i g := by
  let x := last i g
  have hx := last_mem hi hg
  have hp := (base_bounds h hx).1
  let a := g.length * (log (k+r:ℕ) + gain k r) - (g.map (penalty k r)).sum
  have he (j) (hj : j ∈ letters k r) :
      capital k r i (g++[j]) = (walk k r i g)^2 * exp a * exp (gain k r) * prob k r x j ^2 := by
    have hj' := (base_bounds h hj).1
    rw [capital,append,mul_pow,List.length_append,List.length_singleton,Nat.cast_add,
      Nat.cast_one,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,
      show last i (g++[j]) = j by simp [last]]
    rw [show ((g.length:ℝ)+1)*(log (k+r:ℕ)+gain k r) - ((g.map (penalty k r)).sum+penalty k r j)
          = a + gain k r + log (base k r j) by unfold a penalty; ring,
        exp_add,exp_add,exp_log hj']
    unfold x
    field_simp
    ring
  rw [sum_congr rfl he,← mul_sum]
  have hu := (collision h hx).trans (show 1-gain k r ≤ exp (-gain k r) by
    linarith [add_one_le_exp (-gain k r)])
  rw [exp_neg] at hu
  have hs := mul_le_mul_of_nonneg_left hu (exp_pos (gain k r)).le
  rw [mul_inv_cancel₀ (exp_pos _).ne'] at hs
  rw [capital,le_div_iff₀ hp]
  have hn := mul_le_mul_of_nonneg_left hs (show 0 ≤ (walk k r i g)^2 * exp a by positivity)
  unfold a x at *
  linarith

theorem square_sum_bound (h : Size k r) (hi : i ∈ letters k r)
    (G : Finset (List ℕ)) (m : ℕ)
    (hg : ∀ g ∈ G, ∀ x ∈ g, x ∈ letters k r) (hl : ∀ g ∈ G, g.length = m) :
    ∑ g ∈ G, capital k r i g ≤ 1 := by
  have ht := PrefixTree.tree_bound (letters k r) (capital k r i) G.toList G.nodup_toList
    (fun g h' => hg g (mem_toList.mp h')) (capital_nn k r i)
    (by
      rintro p ⟨g,hg',hp⟩
      exact step h hi p (fun x hx => hg g (mem_toList.mp hg') x (hp.subset hx)))
    m (fun g h' => hl g (mem_toList.mp h'))
  rw [← List.sum_toFinset _ G.nodup_toList,Finset.toList_toFinset] at ht
  apply ht.trans
  have hp : 1 ≤ base k r i := by
    have hb := (base_bounds h hi).1
    unfold base at *
    exact_mod_cast (Nat.cast_pos.mp hb)
  simpa [capital,walk,last] using (one_div_le_one_div_of_le zero_lt_one hp)

end RulerInterval.Blend
#print axioms RulerInterval.Blend.square_sum_bound
