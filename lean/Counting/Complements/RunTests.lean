import Counting.Complements.RunSlots
import Counting.Complements.FrontDecode

namespace EarlyRank
open ComplementPairs.Stage Adjacency
noncomputable section
variable {d n : ℕ}

open scoped Classical in
def earlyTest (X : Grid d n) (u : List ℕ) : ℝ :=
  if ∀ s : Cell d, inside (A s.val.1) (A s.val.2) u = (X s).val then 1 else 0

open scoped Classical in
def lateTest (Y : Grid d n) : ArrayTest := fun r =>
  if (∀ i : Fin d, r (low i) d = (stock d n).count (low i)) ∧
      (∀ s : Cell d, r (low s.val.1) (d+s.val.1.val-s.val.2.val) = (Y s).val)
  then 1 else 0

open scoped Classical in
lemma product_test (X Y : Grid d n) (w : List ℕ) :
    lateTest Y (tailRows (T d) (cut d) d w) * earlyTest X (early (T d) (cut d) w) =
      if tests X Y w then 1 else 0 := by
  have hl (i : Fin d) : cut d ≤ low i := by unfold low; omega
  have hk (s : Cell d) : d+s.val.1.val-s.val.2.val ≤ d := (columns s).2.2
  simp only [lateTest,earlyTest,tests,tailRows,left,hitA,hitB,hl,hk,le_refl,and_self,if_true]
  split_ifs <;> first | norm_num; done | tauto

open scoped Classical in
lemma nonzero {α : Type} (l : List α) (P : α → Prop) :
    avg l (fun w => if P w then 1 else 0) ≠ 0 ↔ ∃ w ∈ l, P w := by
  have he : (l.map (fun w => if P w then (1:ℝ) else 0)).sum =
      ((l.filter fun w => decide (P w)).length : ℝ) := by
    induction l with
    | nil => simp
    | cons a t ih => by_cases h : P a <;> simp [h,ih,add_comm]
  unfold avg
  rw [he,div_ne_zero_iff]
  simp only [Ne,Nat.cast_eq_zero,List.length_eq_zero_iff]
  constructor
  · rintro ⟨h,_⟩
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨w, by simpa using hw⟩
  · rintro ⟨w,hw,hp⟩
    exact ⟨List.ne_nil_of_mem (a:=w) (by simp [hw,hp]),List.ne_nil_of_mem hw⟩

def sortedStock (d n : ℕ) := (stock d n).mergeSort (fun a b => decide (a ≤ b))

lemma sorted (d n : ℕ) : (sortedStock d n).Pairwise (· ≤ ·) := by
  simpa [sortedStock] using
    List.sorted_mergeSort (le:=fun a b : ℕ => decide (a ≤ b))
      (by simp; intros; omega) (by simp; intros; omega) (stock d n)

lemma equivalent (w : List ℕ) :
    w ∈ validWords (T d) (sortedStock d n) ↔ w ∈ family d n := by
  rw [mem_validWords_iff _ (sorted d n),mem]
  have hp : (sortedStock d n).Perm (stock d n) := List.mergeSort_perm _ _
  exact and_congr ⟨fun h => h.trans hp,fun h => h.trans hp.symm⟩ Iff.rfl

theorem test_rank (d n : ℕ) :
    (sortedStock d n).length = 5*(d.choose 2*n)+1 ∧
    (sortedStock d n).Pairwise (· ≤ ·) ∧ (∀ z ∈ sortedStock d n, 0 < z) ∧
    0 < (validWords (T d) (sortedStock d n)).length ∧
    (Matrix.of fun X Y : Grid d n => avg (validWords (T d) (sortedStock d n))
      (fun w => lateTest Y (tailRows (T d) (cut d) d w) *
        earlyTest X (early (T d) (cut d) w))).rank = (n+1)^(d.choose 2) := by
  classical
  have hp : (sortedStock d n).Perm (stock d n) := List.mergeSort_perm _ _
  obtain ⟨hs,hpos,⟨w,hw⟩,_⟩ := early_rank d n
  refine ⟨hp.length_eq.trans hs, sorted d n,fun z hz => hpos z (hp.mem_iff.mp hz),
    List.length_pos_of_mem ((equivalent w).mpr hw),?_⟩
  let M := Matrix.of fun X Y : Grid d n => avg (validWords (T d) (sortedStock d n))
    (fun w => lateTest Y (tailRows (T d) (cut d) d w) * earlyTest X (early (T d) (cut d) w))
  have he (X Y : Grid d n) : M X Y ≠ 0 ↔ table d n X Y ≠ 0 := by
    simp only [M,Matrix.of_apply,product_test,nonzero,equivalent,entry]
  have h := RunContacts.grid_rank M.transpose
    (fun i => (he i i).mpr (diagonal i)) (fun x y hx => support y x ((he y x).mp hx))
  rw [Matrix.rank_transpose,cells] at h
  exact h

end
end EarlyRank
#print axioms EarlyRank.test_rank
