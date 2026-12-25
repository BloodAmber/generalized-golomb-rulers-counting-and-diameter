import Counting.Complements.StableWord
import Mathlib.Analysis.Complex.Polynomial.Basic
namespace ComplementPairs.Stage.Stable
open Polynomial Finset Adjacency Greedy
noncomputable section

theorem bernoulli {T : ℕ} {w : List ℕ} (hs : w.Pairwise (· ≤ ·))
    (hp : ∀ y ∈ w, 0 < y) (hn : 0 < (validWords T w).length) :
    ∃ P : Multiset ℝ, (∀ p ∈ P, 0 < p ∧ p ≤ 1) ∧
      ∀ z : ℂ, mass T (validWords T w) z / (validWords T w).length =
        (P.map fun p : ℝ => 1 - (p:ℂ) + p*z).prod := by
  obtain ⟨q,hq⟩ := massP T (validWords T w)
  have hr (r : ℂ) (h : r ∈ q.roots) : r.im = 0 ∧ r.re ≤ 0 := by
    apply word_roots hs hp hn
    rw [← hq]
    exact isRoot_of_mem_roots h
  let f := fun r : ℂ => 1 / (1-r.re)
  refine ⟨q.roots.map f,?_,fun z => ?_⟩
  · intro p h
    obtain ⟨r,hm,rfl⟩ := Multiset.mem_map.mp h
    have := (hr r hm).2
    have hd : 0 < 1-r.re := by linarith
    exact ⟨one_div_pos.mpr hd,(div_le_one hd).mpr (by linarith)⟩
  have h1 (L : List (List ℕ)) : mass T L 1 = L.length := by
    induction L with
    | nil => simp [mass]
    | cons a L ih => simp [mass,add_comm]
  rw [div_eq_iff (Nat.cast_ne_zero.mpr hn.ne'),← h1,← hq,← hq,
    eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits q),
    eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits q),mul_left_comm _ q.leadingCoeff,
    Multiset.map_map,← Multiset.prod_map_mul]
  congr 1
  apply congrArg Multiset.prod
  refine Multiset.map_congr rfl fun r h => ?_
  obtain ⟨hi,hl⟩ := hr r h
  have he : (r.re:ℂ) = r := Complex.ext rfl (by simp [hi])
  have hh : (1:ℂ)-r ≠ 0 := sub_ne_zero.mpr (by intro e; rw [← e] at hl; norm_num at hl)
  simp only [Function.comp_apply,f,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_sub,he]
  field_simp
  ring

end
end ComplementPairs.Stage.Stable
#print axioms ComplementPairs.Stage.Stable.bernoulli
