import Counting.Relative.JointRate

noncomputable section
namespace RulerInterval.Relative.Joint
open Greedy Saturation Finset Real
variable {K m : ℕ} {D : Finset ℕ} {g : List ℕ} {u : ℝ}

lemma load_nn (K : ℕ) (D : Finset ℕ) (l : List ℕ) : 0 ≤ load K D l :=
  sum_nonneg fun d _ => mul_nonneg (by positivity) (rate_nn _ _)

lemma one_column (ha : AdjSumGe (K+2) g) (hp : ∀ y ∈ g, 0 < y)
    (d : ℕ) (hd : 64*K ≤ d) (hk : 0 < K) :
    ∑ x ∈ choices K g, ((prefixSums (x::g)).count d : ℝ) * rate K d ≤ 1/32 := by
  have he : rate K d ≤ 1/64 := by
    unfold rate
    rw [div_le_iff₀ (by positivity)]
    linarith [show 64*(K:ℝ) ≤ d by exact_mod_cast hd]
  have hhit : ((choices K g).filter (fun x => d ∈ prefixSums (x::g))).card ≤ 2 := by
    apply le_trans _ (two_choices ha d)
    refine card_le_card fun x hx => ?_
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_trans (le_max_left _ _) (mem_Icc.mp hx).1,
      (mem_Icc.mp hx).2⟩,hh⟩
  trans ∑ x ∈ choices K g, if d ∈ prefixSums (x::g) then (1:ℝ)/64 else 0
  · refine sum_le_sum fun x hx => ?_
    have hp' : ∀ y ∈ x::g, 0 < y := List.forall_mem_cons.mpr
      ⟨by have := (mem_Icc.mp hx).1; omega,hp⟩
    rw [LMTransfer.single hp']
    split <;> simp only [Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,he,le_refl]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hh : (((choices K g).filter (fun x => d ∈ prefixSums (x::g))).card:ℝ) ≤ 2 :=
    by exact_mod_cast hhit
  linarith

def tax (K : ℕ) (u : ℝ) := log (u*K/32)

lemma joint_row (hk : 0 < K) (hu : 0 < u)
    (hb : u*(2 + 4*log ((K:ℝ)+K^3)) ≤ 1/2)
    (hc : D.card = K) (hd : ∀ d ∈ D, 64*K ≤ d)
    (hg : g ∈ tree K m) (hm : (m+1)*(K+2) ≤ K^3) :
    ∑ x ∈ choices K g, exp (u*load K D (prefixSums (x::g))) ≤
      price (tax K u) (g.headD (K+2)) := by
  obtain ⟨hl,hp,ha⟩ := mem_tree.mp hg
  have hrow : ∑ x ∈ choices K g, load K D (prefixSums (x::g)) ≤ (K:ℝ)/32 := by
    unfold load
    rw [sum_comm]
    apply (sum_le_sum (fun d hd' => one_column ha
      (fun y hy => lt_of_lt_of_le (by decide) (hp y hy).1) d (hd d hd') hk)).trans
    rw [sum_const,hc,nsmul_eq_mul]; linarith
  apply le_trans (b:=∑ x ∈ choices K g, (1+2*u*load K D (prefixSums (x::g))))
  · refine sum_le_sum fun x hx => ?_
    have ht : x::g ∈ tree K (m+1) := by
      rw [tree,mem_biUnion]
      exact ⟨g,hg,mem_image_of_mem _ hx⟩
    obtain ⟨hl',hp',ha'⟩ := mem_tree.mp ht
    have hs : (x::g).sum ≤ K^3 := by
      apply le_trans _ hm
      rw [← hl']
      exact List.sum_le_card_nsmul _ _ (fun i hi => (hp' i hi).2)
    have h := (mul_le_mul_of_nonneg_left (row_load hk D _ ha' hs) hu.le).trans hb
    have hn := mul_nonneg hu.le (load_nn K D (prefixSums (x::g)))
    apply (Real.exp_bound_div_one_sub_of_interval hn (by linarith)).trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hn (sub_nonneg.mpr h)]
  have hsize : (choices K g).card ≤ g.headD (K+2)+1 := by
    rw [choices,Nat.card_Icc]; omega
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,price,tax,exp_log (by positivity)]
  exact add_le_add (by exact_mod_cast hsize) (by linarith [mul_le_mul_of_nonneg_left hrow hu.le])

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.joint_row
