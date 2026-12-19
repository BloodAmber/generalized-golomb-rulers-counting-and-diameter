import Mathlib.Tactic

open Classical Finset
namespace PrefixTree
noncomputable section

/-- Every selected leaf has the prescribed depth. We only need a local
mass inequality along prefixes that occur in the selected set. -/
theorem tree_bound (I : Finset ℕ) (w : List ℕ → ℝ) (L : List (List ℕ))
    (nd : L.Nodup) (letters : ∀ g ∈ L, ∀ x ∈ g, x ∈ I)
    (hn : ∀ g, 0 ≤ w g)
    (step : ∀ p, (∃ g ∈ L, p <+: g) → ∑ x ∈ I, w (p++[x]) ≤ w p)
    (n : ℕ) (depth : ∀ g ∈ L, g.length = n) :
    (L.map w).sum ≤ w [] := by
  have aux (k : ℕ) (p : List ℕ) (S : List (List ℕ)) (hs : S.Nodup)
      (sub : ∀ g ∈ S, g ∈ L) (len : p.length+k=n) (pref : ∀ g ∈ S, p <+: g) :
      (S.map w).sum ≤ w p := by
    induction k generalizing p S with
    | zero =>
      have eq (g) (hg : g ∈ S) : g = p := by
        obtain ⟨l,rfl⟩ := pref g hg
        have h := depth _ (sub _ hg)
        rw [List.length_append] at h
        have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
        simp [hl]
      cases S with
      | nil => simpa using hn p
      | cons g gs =>
        have he := eq g (by simp)
        have hg : gs = [] := by
          cases gs with
          | nil => rfl
          | cons a t =>
            have ha := eq a (by simp)
            simp [he,ha] at hs
        simp [hg,he]
    | succ k ih =>
      by_cases hem : S = []
      · simpa [hem] using hn p
      obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil S hem
      apply le_trans _ (step p ⟨g,sub _ hg,pref _ hg⟩)
      let child (x : ℕ) (l : List ℕ) := decide (p++[x] <+: l)
      have cov (g) (hg : g ∈ S) : ∃ x ∈ I, child x g = true := by
        obtain ⟨l,rfl⟩ := pref g hg
        have h := depth _ (sub _ hg)
        rw [List.length_append] at h
        cases l with
        | nil => simp at h; omega
        | cons x xs =>
          refine ⟨x,letters _ (sub _ hg) x (by simp),decide_eq_true ?_⟩
          exact ⟨xs,by simp⟩
      have union (R : List (List ℕ)) (hr : ∀ g ∈ R, g ∈ S) :
          (R.map w).sum ≤ ∑ x ∈ I, ((R.filter (child x)).map w).sum := by
        induction R with
        | nil => simp
        | cons a t it =>
          obtain ⟨i,hi,he⟩ := cov a (hr _ (by simp))
          have h1 : w a ≤ ∑ x ∈ I, if child x a then w a else 0 := by
            have ht (x) (_ : x ∈ I) : 0 ≤ if child x a then w a else 0 := by
              split <;> simp [hn]
            simpa [he] using single_le_sum ht hi
          have eq (x) : (((a::t).filter (child x)).map w).sum =
              (if child x a then w a else 0) + ((t.filter (child x)).map w).sum := by
            cases h : child x a <;> simp [List.filter,h]
          simp only [eq,sum_add_distrib,List.map_cons,List.sum_cons]
          exact add_le_add h1 (it fun y hy => hr y (List.mem_cons_of_mem _ hy))
      apply le_trans (union S (fun _ h => h))
      apply sum_le_sum
      intro x _
      apply ih (p++[x]) _ (hs.filter _) (fun y hy => sub y (List.mem_filter.mp hy).1)
      · simp; omega
      · intro y hy
        exact of_decide_eq_true (List.mem_filter.mp hy).2
  exact aux n [] L nd (fun _ h => h) (by simp) (by simp)

end
end PrefixTree
#print axioms PrefixTree.tree_bound
