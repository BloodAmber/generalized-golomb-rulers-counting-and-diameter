import Counting.Complements.BandTransfer

namespace ComplementPairs.Stage.Threshold
open Adjacency Greedy Finset Real
noncomputable section

lemma color_exp (d : ℕ) (hd : 0 < d) (S : Finset ℕ) (x : ℕ → ℝ) :
    (d:ℝ) * exp ((∑ i ∈ S, x i) / d) ≤
    ∑ r ∈ range d, ∏ i ∈ S with i%d = r, exp (x i) := by
  let a := (∑ i ∈ S, x i) / d
  let y := fun r => ∑ i ∈ S with i%d = r, x i
  have he : ∑ r ∈ range d, y r = ∑ i ∈ S, x i :=
    sum_fiberwise_of_maps_to (g:=fun i => i%d) (fun i _ => mem_range.mpr (Nat.mod_lt i hd)) _
  have hp : (d:ℝ)*a = ∑ i ∈ S, x i := mul_div_cancel₀ _ (by positivity)
  calc
    _ = ∑ r ∈ range d, ((y r - a)+1)*exp a := by
      rw [← sum_mul,sum_add_distrib,sum_sub_distrib,he,sum_const,sum_const,card_range,
        nsmul_eq_mul,nsmul_eq_mul,hp]
      simp [a]
    _ ≤ _ := by
      apply sum_le_sum
      intro r _
      rw [← Real.exp_sum]
      exact (mul_le_mul_of_nonneg_right (add_one_le_exp (y r-a)) (exp_pos a).le).trans_eq
        (by rw [← exp_add,sub_add_cancel])

lemma color_spacing {i j d : ℕ} (h : i%d = j%d) (hij : i < j) :
    i+d ≤ j := by
  have hi := Nat.mod_add_div i d
  have hj := Nat.mod_add_div j d
  have he : i/d < j/d := by
    by_contra! hn
    have := Nat.mul_le_mul_left d hn
    omega
  have hh := Nat.mul_le_mul_left d he
  rw [Nat.mul_succ] at hh
  omega

lemma avg_family (L : List (List ℕ)) (S : Finset ℕ) (f : ℕ → WordTest) :
    avg L (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, avg L (f i) := by
  unfold avg
  rw [← Finset.sum_div]
  congr 1
  induction L with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

theorem color_bound {K t d : ℕ} (hk : regular K) (ht : t ≤ K)
    (hd : 0 < d) (S : Finset ℕ) (F : ℕ → ArrayTest)
    (hr : ∀ i ∈ S, i ≤ (K+2)/2)
    (hm : ∀ i ∈ S, biased (K+2) (gaps K t) (biasPoint K t)
      (localTest (K+2) (fun j => j+1-d) (fun j A => exp (F j A)) i) ≤ 1) :
    avg (screened K t) (fun w => exp ((∑ i ∈ S,
      localTest (K+2) (fun j => j+1-d) F i w) / d)) ≤
      2*√(min K (K+1-t) : ℕ)/radius := by
  let l := fun j : ℕ => j+1-d
  let H := fun j A => exp (F j A)
  let C := 2*√(min K (K+1-t) : ℕ)/radius
  have rp := radius_pos
  have h0 : 0 ≤ C := by unfold C; positivity
  have hz : 0 ≤ biasPoint K t := by unfold biasPoint; positivity
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
  rw [← avg_scale]
  refine (avg_mono_word (fun w => color_exp d hd S
    (fun i => localTest (K+2) l F i w))).trans ?_
  rw [avg_family]
  change _ ≤ (d:ℝ)*C
  conv_rhs => rw [← show ∑ _r ∈ range d, C = (d:ℝ)*C by simp]
  apply sum_le_sum
  intro r _
  let U := S.filter (fun i => i%d = r)
  have huv : ∀ i ∈ U, l i ≤ i ∧ i ≤ (K+2)/2 := by
    intro i hi
    exact ⟨by unfold l; omega, hr i (mem_filter.mp hi).1⟩
  have sep : ∀ i ∈ U, ∀ j ∈ U, i < j → i < l j := by
    intro i hi j hj hij
    have := color_spacing ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hij
    unfold l
    omega
  refine (screened_blocks hk ht U l H huv sep (fun _ _ _ => (exp_pos _).le)).trans ?_
  apply mul_le_of_le_one_right h0
  refine prod_le_one ?_ (fun i hi => hm i (mem_filter.mp hi).1)
  intro i _
  unfold biased avg
  apply div_nonneg <;> apply div_nonneg _ (by positivity) <;> apply List.sum_nonneg
  · intro x hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    unfold localTest H
    positivity
  · intro x hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    positivity

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.color_bound
