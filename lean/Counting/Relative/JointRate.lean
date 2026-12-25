import Counting.Relative.ShorterOptimal

noncomputable section
namespace RulerInterval.Relative.Joint
open Greedy Saturation Finset Real

def rate (K d : ℕ) : ℝ := (K:ℝ)/(K+d:ℝ)

lemma rate_nn (K d : ℕ) : 0 ≤ rate K d := by unfold rate; positivity

lemma pair_price {K a x y : ℕ} (hk : 0 < K) (hp : K ≤ x+y) :
    rate K (a+x) + rate K (a+x+y) ≤
      4*(log (K+(a:ℝ)+x+y) - log (K+(a:ℝ))) := by
  let b : ℝ := K+(a:ℝ)
  have hb : 0 < b := by unfold b; positivity
  have hkb : (K:ℝ) ≤ b := by unfold b; simp
  have hp' : (K:ℝ) ≤ (x:ℝ)+y := by exact_mod_cast hp
  have h := log_le_sub_one_of_pos (show 0 < b/(b+K) by positivity)
  rw [log_div hb.ne' (by positivity)] at h
  have hm : (K:ℝ)/b ≤ 2*(1-b/(b+K)) := by
    field_simp
    rw [div_le_div_iff₀ hb (by positivity)]
    nlinarith
  have he := log_le_log (show 0 < b+K by positivity)
    (show b+K ≤ b+x+y by linarith)
  have h1 : rate K (a+x) ≤ (K:ℝ)/b := by
    unfold rate b
    push_cast
    gcongr
    simp
  have h2 : rate K (a+x+y) ≤ (K:ℝ)/b := by
    unfold rate b
    push_cast
    gcongr
    linarith [Nat.cast_nonneg (α:=ℝ) x,Nat.cast_nonneg (α:=ℝ) y]
  change _ ≤ 4*(log (b+x+y)-log b)
  linarith

lemma prefix_price {K : ℕ} (hk : 0 < K) (g : List ℕ) (ha : AdjSumGe (K+2) g) (a : ℕ) :
    ((prefixSums g).map (fun d => rate K (a+d))).sum ≤
      2 + 4*(log ((K:ℝ)+a+g.sum) - log ((K:ℝ)+a)) := by
  match g with
  | [] => simp [prefixSums]
  | [x] =>
    have he := log_le_log (show 0 < (K:ℝ)+a by positivity)
      (show (K:ℝ)+a ≤ K+(a:ℝ)+x by simp)
    have h1 : rate K (a+x) ≤ 1 := by
      unfold rate
      rw [div_le_iff₀ (by positivity)]
      simp; positivity
    simp only [prefixSums,List.map_nil,List.map_cons,List.sum_cons,List.sum_nil,add_zero]
    linarith
  | x::y::g =>
    have hxy : K+2 ≤ x+y := ha.1
    have hg : AdjSumGe (K+2) g := by
      cases g with
      | nil => trivial
      | cons z g => exact ha.2.2
    have ih := prefix_price hk g hg (a+x+y)
    have he := pair_price (a:=a) hk (show K ≤ x+y by omega)
    simp only [prefixSums,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
      Nat.cast_add,← add_assoc] at ih ⊢
    linarith

def load (K : ℕ) (D : Finset ℕ) (l : List ℕ) :=
  ∑ d ∈ D, (l.count d : ℝ) * rate K d

lemma load_le (K : ℕ) (D : Finset ℕ) (l : List ℕ) :
    load K D l ≤ (l.map (rate K)).sum := by
  induction l with
  | nil => simp [load]
  | cons x l ih =>
    simp only [load,List.count_cons,Nat.cast_add,add_mul,sum_add_distrib,
      List.map_cons,List.sum_cons] at *
    rw [add_comm (rate K x)]
    refine add_le_add ih ?_
    by_cases hx : x ∈ D
    · rw [sum_eq_single_of_mem x hx]
      · simp
      · intro d _ hd
        simp [Ne.symm hd,hd]
    · apply le_trans (b:=0) _ (rate_nn _ _)
      apply le_of_eq
      exact sum_eq_zero fun d hd => by
        have hn : x ≠ d := fun e => hx (e ▸ hd)
        simp [hn,Ne.symm hn]

lemma row_load {K : ℕ} (hk : 0 < K) (D : Finset ℕ) (g : List ℕ)
    (ha : AdjSumGe (K+2) g) (hs : g.sum ≤ K^3) :
    load K D (prefixSums g) ≤ 2 + 4*log ((K:ℝ)+K^3) := by
  have h := prefix_price hk g ha 0
  simp only [Nat.zero_add,Nat.cast_zero,add_zero] at h
  have he := log_le_log (show 0 < (K:ℝ)+g.sum by positivity)
    (show (K:ℝ)+g.sum ≤ (K:ℝ)+K^3 by exact_mod_cast Nat.add_le_add_left hs K)
  exact (load_le _ _ _).trans (h.trans (by linarith [log_nonneg (show 1 ≤ (K:ℝ) by exact_mod_cast hk)]))
end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.row_load
