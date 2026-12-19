import Counting.Complements.JointExcess
import Diameter.Rejection.ComplementTail
import Counting.Complements.JointParameters
import Counting.Complements.BandUpper

namespace ComplementPairs
open Adjacency Filter Real Finset

theorem joint_rate {p c : ℝ} {f : ℕ → ℕ} (hp : 1 < p) (hc : 0 < c)
    (hf : Superlinear.Growth f p c) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ K : ℕ in atTop,
      let W := validWords (K+1) (inventoryList f K)
      0 < W.length → ∃ r : ℕ,
        (∀ w, outcome (K+1) (band K) (fun _ => r) w = true →
          f (K+1) < Sharpness.hits (K+1) w ∧ f (K+1) < (Greedy.segSums w).count (K+1)) ∧
        exp (-(E*(K:ℝ)^p)) ≤
          ((W.filter (outcome (K+1) (band K) (fun _ => r))).length:ℝ) / W.length := by
  obtain ⟨a,ha,hsur⟩ := band_surplus hp hc hf
  obtain ⟨C,hC,hup⟩ := band_upper hp hc hf
  obtain ⟨E,hE,he⟩ := joint_parameters ha hC
  refine ⟨E,hE,?_⟩
  filter_upwards [hsur,hup,he,eventually_ge_atTop 600] with K hs hu hpar hk
  intro W hn
  specialize hs hn
  let z := (K:ℝ)^(p-1)
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hz : 1 ≤ z := one_le_rpow hk' (by linarith : 0 ≤ p-1)
  have heq : (K:ℝ)^p = K*z := by
    unfold z
    rw [mul_comm,← rpow_add_one (by linarith : (K:ℝ) ≠ 0),sub_add_cancel]
  obtain ⟨r,u,q,s,hr,hu0,hq,hq',hs0,hall⟩ := hpar z hz
  obtain ⟨hcard,hcard'⟩ := band_bounds hk
  have hm : f (K+1) < (band K).card*r := by
    have hh : (K:ℝ) ≤ 25*(band K).card := by exact_mod_cast hcard
    have hd : 0 < ((band K).card:ℝ) := by linarith
    have hf' := hu.1
    rw [heq] at hf'
    have hz' : 0 < z := by linarith
    have ht : (f (K+1):ℝ) < ((band K).card:ℝ)*r := by
      linarith [mul_lt_mul_of_pos_left hr hd,mul_le_mul_of_nonneg_right hh
        (show 0 ≤ C*z by positivity)]
    exact_mod_cast ht
  have hlow : ∀ i ∈ band K, 1 ≤ i ∧ 2*i<K+1 :=
    fun i hi => ⟨(hs i hi).1,(hs i hi).2.1⟩
  refine ⟨r,fun w hw => (outcome_excess (fun i hi => (hlow i hi).2) hm hw),?_⟩
  have bounds := fun (i : ℕ) (hi : i ∈ band K) => by
    obtain ⟨_,_,hl,hb,hd⟩ := hs i hi
    obtain ⟨hn',hb',hd'⟩ := hu.2 i hi
    rw [heq] at hl hb hd hn' hb' hd'
    exact hall (f i) (f (K+1-i)) (population K f i) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  refine le_trans (exp_le_exp.mpr ?_) (joint_lower K f hlow hn hu0 hq hq' hs0
    (r:=r) (fun i hi => (bounds i hi).1) (fun i hi => (bounds i hi).2.1)
    (fun i hi => (bounds i hi).2.2.1) (fun i hi => (bounds i hi).2.2.2.1))
  apply le_trans _ (sum_le_sum (s:=band K) (fun i hi => (bounds i hi).2.2.2.2))
  rw [sum_const,nsmul_eq_mul,heq]
  have hz' : 0 < z := by linarith
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard' : ((band K).card:ℝ) ≤ K)
    (show 0 ≤ E*z by positivity)]

theorem many_lower_joint {f : ℕ → ℕ} {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Superlinear.Growth f p c) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ K : ℕ in atTop,
      let L := validWords (K+1) (inventoryList f K)
      (L.length:ℝ)*exp (-(D*(K:ℝ)^p)) ≤
        ((L.filter (Sharpness.many (K+1) (f (K+1)+1))).length:ℝ) := by
  obtain ⟨E,hE,he⟩ := joint_rate hp hc hf
  refine ⟨E,hE,?_⟩
  filter_upwards [he] with K h
  intro L
  by_cases hn : 0 < L.length
  · obtain ⟨r,hr,hp'⟩ := h hn
    rw [mul_comm]
    refine ((le_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < L.length)).mp hp').trans ?_
    apply Nat.cast_le.mpr
    change (L.filter (outcome (K+1) (band K) (fun _ => r))).length ≤ _
    clear hp' hn
    induction L with
    | nil => exact le_rfl
    | cons w l ih =>
      have ht : outcome (K+1) (band K) (fun _ => r) w = true →
          Sharpness.many (K+1) (f (K+1)+1) w = true :=
        fun hw => decide_eq_true (hr w hw).1
      simp only [List.filter_cons]
      split_ifs <;> (try simp only [List.length_cons]) <;> first | omega | tauto
  · rw [show L.length = 0 by omega,Nat.cast_zero,zero_mul]
    positivity

end ComplementPairs
#print axioms ComplementPairs.joint_rate
#print axioms ComplementPairs.many_lower_joint
