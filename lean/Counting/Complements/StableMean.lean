import Counting.Complements.RunFormula

namespace ComplementPairs.Stage.Threshold
open Adjacency Finset Greedy
noncomputable section

variable {R B D i T n : ℕ} {w : List ℕ}

lemma draw (i B : ℕ) (hd : 0 < D) (hn : n ≤ D) (a c : ℝ) (p q r : ℕ) :
    drawAll i B D n (fun x y _ => a + c*(x+(y:ℝ))) p q r =
    a+c*((p+(q:ℝ)) + (n:ℝ)*(2*B-(p+(q:ℝ)))/D) := by
  induction n generalizing a c with
  | zero => simp [drawAll]
  | succ n ih =>
    have he : step i i B (D-n) (fun x y _ => a+c*(x+(y:ℝ))) =
        (fun (x y _ : ℕ) => (a+c*(2*B)/(D-n:ℝ)) + (c-c/(D-n:ℝ))*(x+(y:ℝ))) := by
      funext x y z
      simp only [step,act,if_true,Bool.toNat_false,Bool.toNat_true,zero_mul,mul_zero,
        one_mul,Nat.sub_zero,Nat.add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : n ≤ D)]
      have hd' : (D:ℝ)-n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show D ≠ n by omega))
      field_simp
      ring
    rw [drawAll,he,ih (by omega)]
    have hd' : (D:ℝ)-n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show D ≠ n by omega))
    push_cast
    field_simp
    ring

lemma high (hr : 0 < R) (B : ℕ) (a c : ℝ) :
    highMean R B (fun r => a+c*r) = a+c*((R:ℝ)*B/(R+B-1:ℝ)) := by
  induction B generalizing a c with
  | zero => simp [highMean,weighted,runs]
  | succ b ih =>
    rw [high_step (by omega : 0 < R+b)]
    have hp : 0 < (R:ℝ)+b := by positivity
    refine Eq.trans (high_congr (g:=fun r => (a+c*R/(R+b:ℝ)) +
      (c-c/(R+b:ℝ))*r) ?_) ?_
    · intro r _ _
      push_cast
      field_simp
      ring
    rw [ih]
    by_cases h : b = 0
    · simp [h,mul_div_assoc]
    have hn : (R:ℝ)+b-1 ≠ 0 := by
      have : (1:ℝ) ≤ R := by exact_mod_cast hr
      have : (0:ℝ) < b := by positivity
      linarith
    push_cast
    rw [show (R:ℝ)+(b+1)-1 = R+b by ring]
    field_simp
    ring

def mean (T i R B n : ℕ) : ℝ :=
  if 2*i=T then B-(R:ℝ)*B/(R+B-1:ℝ) else (n:ℝ)*(2*B)/(R+B:ℝ)

def cost (T i : ℕ) (x y : ℕ) : ℝ := x + if 2*i=T then 0 else (y:ℝ)

lemma block_mean (T i : ℕ) (hr : 0 < R) (hn : n ≤ R+B) :
    block T i R B n (fun x y _ => cost T i x y) = mean T i R B n := by
  unfold block mean cost
  split
  · next h =>
      refine Eq.trans (high_congr (g:=fun r => (B:ℝ)+(-1)*r) ?_) ?_
      · intro r _ hb; simp [h,Nat.cast_sub hb,sub_eq_add_neg]
      rw [high hr]; ring
  · next h =>
      refine Eq.trans (high_congr (g:=fun r => ((n:ℝ)*(2*B)/(R+B:ℝ))+0*r) ?_) ?_
      · intro r _ _
        simpa [h] using draw i B (by omega : 0 < R+B) hn 0 1 0 0 (B-r)
      rw [high hr]; ring

theorem stage_mean (hs : w.Pairwise (· ≤ ·)) (hp : ∀ y ∈ w, 0 < y)
    (hn : 0 < (validWords T w).length) (hi : 0 < i) (hl : 2*i ≤ T)
    (hr : 0 < room T i w) :
    avg (validWords T w) (pairTest T i (cost T i)) =
      mean T i (room T i w) (w.count (T-i)) (w.count i) := by
  have hS : ∀ j ∈ ({i} : Finset ℕ), 0 < j ∧ 2*j ≤ T := by simpa using And.intro hi hl
  have he := evaluate hs hp hn hS (cost T)
  simp only [prod_singleton] at he
  rw [he]
  have hperm : ((mkOrder T w).map Prod.fst).Perm w := by
    simpa only [map_fst_zipIdx] using (mkOrder_perm T w).map Prod.fst
  have hv : 0 < (validPerms T w).length := by
    rw [labelled_count_eq_adjProduct T hs,← unlabelled_count_mul_eq_adjProduct T hs]
    exact Nat.mul_pos hn (multiplicityFact_pos _)
  obtain ⟨h,hb⟩ := value_block hi hl _ (validOrder_mkOrder T hs) (sorted hs) hv
    (fun x y _ => cost T i x y)
  simp only [localLaw,room,hperm.count_eq,hperm.countP_eq] at h hb
  rw [h]
  exact block_mean T i hr hb

lemma sum_cost (L : List (List ℕ)) (T : ℕ) (c : ℝ) (s : Finset ℕ) :
    (L.map (fun l => c + ∑ i ∈ s, pairTest T i (cost T i) l)).sum =
      L.length*c + ∑ i ∈ s, (L.map (pairTest T i (cost T i))).sum := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.cast_add,Nat.cast_one,
      sum_add_distrib]
    ring

theorem total_mean (hs : w.Pairwise (· ≤ ·)) (hp : ∀ y ∈ w, 0 < y)
    (hn : 0 < (validWords T w).length) (hr : ∀ i ∈ Icc 1 (T/2), 0 < room T i w) :
    avg (validWords T w) (fun l => ((segSums l).count T : ℝ)) =
      (w.count T : ℝ) + ∑ i ∈ Icc 1 (T/2), mean T i (room T i w) (w.count (T-i)) (w.count i) := by
  have he : ∀ l ∈ validWords T w, ((segSums l).count T : ℝ) =
      (w.count T : ℝ) + ∑ i ∈ Icc 1 (T/2), pairTest T i (cost T i) l := by
    intro l hl
    obtain ⟨hperm,ha⟩ := (mem_validWords_iff T hs l).mp hl
    rw [distance (fun x hx => hp x (hperm.mem_iff.mp hx)) ha,hperm.count_eq]
    simp [pairTest,cost,Nat.cast_ite]
  unfold avg
  rw [List.map_congr_left he,sum_cost,add_div,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne',
    sum_div]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_Icc.mp hi
  exact stage_mean hs hp hn (by omega) (by omega) (hr i hi)

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.stage_mean
#print axioms ComplementPairs.Stage.Threshold.total_mean
