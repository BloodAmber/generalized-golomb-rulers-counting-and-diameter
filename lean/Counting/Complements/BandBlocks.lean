import Counting.Complements.BandTilt

namespace ComplementPairs.Stage.Threshold
open Adjacency Greedy Finset Real
noncomputable section

def block (T l i : ℕ) (A : ℕ → ℕ → ℕ) (j k : ℕ) : ℕ :=
  if j ≤ i ∧ 2*k < T ∧ (l = 0 ∨ l+k ≤ j) then A j k else 0

lemma biased_one {T : ℕ} {ws : List ℕ} {z : ℝ} (hz : 0 < z)
    (hn : 0 < (validWords T ws).length) : biased T ws z (fun _ => 1) = 1 := by
  unfold biased
  simp only [mul_one]
  apply div_self
  unfold avg
  apply div_ne_zero _ (Nat.cast_pos.mpr hn).ne'
  generalize validWords T ws = L at hn ⊢
  have h : 0 < (L.map (fun w => z ^ excess T (ws.count T) w)).sum := by
    cases L with
    | nil => simp at hn
    | cons w L =>
      rw [List.map_cons,List.sum_cons]
      refine add_pos_of_pos_of_nonneg (by positivity) ?_
      exact List.sum_nonneg (fun a ha => by
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
        positivity)
  exact h.ne'

def localTest (T : ℕ) (l : ℕ → ℕ) (F : ℕ → ArrayTest) (i : ℕ) (w : List ℕ) :=
  F i (block T (l i) i (row T w))

theorem biased_blocks {T : ℕ} {ws : List ℕ} {z : ℝ}
    (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) (hz : 0 < z)
    (S : Finset ℕ) (l : ℕ → ℕ) (F : ℕ → ArrayTest)
    (hr : ∀ i ∈ S, l i ≤ i ∧ i ≤ T/2)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → i < l j) :
    biased T ws z (fun w => ∏ i ∈ S, localTest T l F i w) =
      ∏ i ∈ S, biased T ws z (localTest T l F i) := by
  induction S using Finset.induction_on_max with
  | h0 => simpa using biased_one hz hn
  | step j S hj ih =>
    have hnot : j ∉ S := fun h => lt_irrefl j (hj j h)
    simp only [prod_insert hnot]
    by_cases hem : S = ∅
    · simp [hem]
    have hsep (i) (hi : i ∈ S) : i < l j :=
      hd i (mem_insert_of_mem hi) j (mem_insert_self _ _) (hj i hi)
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hem
    have hc : 0 < l j := Nat.zero_le i |>.trans_lt (hsep i hi)
    obtain ⟨hjl,hju⟩ := hr j (mem_insert_self _ _)
    have hR (w : List ℕ) :
        F j (block T (l j) j (rightRows T (l j) w)) = localTest T l F j w := by
      unfold localTest
      congr 1
      funext a b
      unfold block rightRows
      split_ifs <;> first | rfl | omega
    have hL (w : List ℕ) :
        (∏ i ∈ S, F i (block T (l i) i (leftRows T (l j) w))) =
        ∏ i ∈ S, localTest T l F i w := by
      apply prod_congr rfl
      intro a ha
      have := hsep a ha
      unfold localTest
      congr 1
      funext r k
      unfold block leftRows
      split_ifs <;> first | rfl | omega
    have h := biased_separation hc (hjl.trans hju) hs hp hn z
      (fun A => F j (block T (l j) j A)) (fun A => ∏ i ∈ S, F i (block T (l i) i A))
    simp only [hR,hL] at h
    rw [h,ih (fun a ha => hr a (mem_insert_of_mem ha))
      (fun a ha b hb => hd a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))]

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.biased_blocks
