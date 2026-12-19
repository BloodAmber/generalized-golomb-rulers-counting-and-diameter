import Probability.Paths.Disjoint
import Foundations.Greedy

noncomputable section
open Classical Finset Greedy
namespace DisjointArcs
variable {m : ℕ} (w : ZMod m → ℕ)

def linearPart (s : ZMod m) (n : ℕ) :=
  List.ofFn (fun i : Fin n => w (s + (i.val : ZMod m)))

lemma linear_succ (s : ZMod m) (n : ℕ) :
    linearPart w s (n+1) = w s :: linearPart w (s+1) n := by
  rw [linearPart, List.ofFn_succ]
  simp [linearPart, add_assoc, add_comm (1 : ZMod m)]

lemma run_head (s : ZMod m) (n : ℕ) :
    runWeight w s (n+1) = w s + runWeight w (s+1) n := by
  simp [runWeight, sum_range_succ', add_comm (1 : ZMod m), add_assoc, add_comm, add_left_comm]

lemma linear_prefix (s : ZMod m) (n : ℕ) :
    prefixSums (linearPart w s n) =
      List.ofFn (fun i : Fin n => runWeight w s (i.val+1)) := by
  induction n generalizing s with
  | zero => simp [linearPart, prefixSums]
  | succ n ih =>
    rw [linear_succ, prefixSums, ih, List.map_ofFn, List.ofFn_succ]
    simp [run_head, runWeight_zero, Function.comp_def]

variable [NeZero m]
lemma linear_hits (d q T : ℕ) (hp : ∀ x, 0 < w x)
    (hadj : ∀ x, T ≤ w x + w (x+1)) (hq : d < ((q+1)/2)*T)
    (s : ZMod m) (n : ℕ) :
    (segSums (linearPart w s n)).count d ≤
      ∑ i : Fin n, if s + (i.val : ZMod m) ∈ hitStarts w d q then 1 else 0 := by
  induction n generalizing s with
  | zero => simp [linearPart, segSums]
  | succ n ih =>
    rw [linear_succ, segSums, List.count_append, ← linear_succ, Fin.sum_univ_succ]
    refine Nat.add_le_add ?_ ?_
    · rw [linear_prefix]
      simp only [Fin.val_zero, Nat.cast_zero, add_zero]
      split
      · refine List.nodup_iff_count_le_one.mp ?_ d
        rw [List.nodup_ofFn]
        exact fun i j h => Fin.ext (Nat.succ.inj ((runWeight_strictMono hp s).injective h))
      · rename_i h
        apply Nat.le_zero.mpr
        apply List.count_eq_zero.mpr
        intro hd
        obtain ⟨i,hi⟩ := List.mem_ofFn.mp hd
        apply h
        refine mem_filter.mpr ⟨mem_univ _, i.val+1, ?_, hi⟩
        by_contra! hlt
        exact (not_le_of_gt hq) ((Nat.mul_le_mul_right T (Nat.div_le_div_right (by omega : q+1 ≤ i.val+1))).trans
          ((half_mul_le_runWeight hadj s _).trans_eq hi))
    · simpa [add_assoc, add_comm (1 : ZMod m)] using ih (s+1)

#print axioms linear_hits

theorem count_le_hits (d q T : ℕ) (hp : ∀ x, 0 < w x)
    (hadj : ∀ x, T ≤ w x + w (x+1)) (hq : d < ((q+1)/2)*T) :
    (segSums (List.ofFn (fun i : Fin m => w (i.val : ZMod m)))).count d ≤
      (hitStarts w d q).card := by
  let f : Fin m → ZMod m := fun i => (i.val : ZMod m)
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    simpa [f, ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using
      congrArg ZMod.val h
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simp [ZMod.card]⟩)
  have he : ∑ i : Fin m, (if f i ∈ hitStarts w d q then 1 else 0 : ℕ) =
      (hitStarts w d q).card := by
    rw [show f = e from rfl, Equiv.sum_comp e (fun x => if x ∈ hitStarts w d q then 1 else 0)]
    simp
  simpa only [linearPart, zero_add, ← he, f] using linear_hits w d q T hp hadj hq 0 m

#print axioms count_le_hits
end DisjointArcs
