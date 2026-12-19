import Counting.Relative.IntervalCapital

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset Real LMTransfer
variable {K n H m S : ℕ} {δ : ℝ}
local notation "β" => rate K δ
local notation "W" => RulerInterval.price K δ
local notation "Y" => height K δ

def value (K : ℕ) (δ : ℝ) (m : ℕ) (l : List ℕ) :=
  ∑ d ∈ range (m+1), stake K δ d l

lemma leaf_lower (h : Ready K δ) (hh : K ≤ H) (hs : S ≤ n) {g : List ℕ}
    (hg : g ∈ partialWords H m S \ LMTransfer.layer m S) :
    exp (-(cost β W K n lmCap - H*(log K/6))) ≤ value K δ m g.reverse := by
  obtain ⟨d,hd,he⟩ := excess_pair hg
  obtain ⟨hp,_,hv,hsum⟩ := (short_words _ _ _ _).mp (mem_sdiff.mp hg).1
  have hc : RulerInterval.charge W g ≤ ∑ i ∈ Icc 1 K, (lmCap i:ℝ)*W i := by
    rw [RulerInterval.charge,sum_prices (K:=K) (w:=W) (fun i hi => if_neg hi)]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hv i ((mem_Icc.mp hi).2.trans hh))) (h.nn i)
  refine le_trans ?_ (single_le_sum (f:=fun i => stake K δ i g.reverse)
    (fun i _ => stake_nn h i _) hd)
  simp only [stake,mass,List.reverse_reverse,List.sum_reverse,hsum,mul_assoc,← exp_add]
  refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (h.hp _).le)
  apply exp_le_exp.mpr
  unfold cost
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) h.bp.le,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he.le) (show 0 ≤ log K/6 by
      linarith [log_pos h.big])]

theorem interval_tail (h : Ready K δ) (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hn : (n:ℝ) ≤ (K:ℝ)^4) (hh : K ≤ H) (hs : S ≤ n) (m : ℕ) :
    (short H m S:ℝ) - N m S ≤ (m+1:ℝ)*K*exp (cost β W K n lmCap - H*(log K/6)) := by
  let B := partialWords H m S \ LMTransfer.layer m S
  let R := B.toList.map List.reverse
  have mem {l} (hl : l ∈ R) : l.reverse ∈ B := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
    simpa using hg
  have spec {l} (hl : l ∈ R) := (short_words _ _ _ _).mp (mem_sdiff.mp (mem hl)).1
  have letters (l) (hl : l ∈ R) (x) (hx : x ∈ l) : x ∈ Icc 1 n := by
    obtain ⟨hp,_,_,he⟩ := spec hl
    have hx' := List.mem_reverse.mpr hx
    exact mem_Icc.mpr ⟨hp x hx',(List.single_le_sum (fun _ _ => Nat.zero_le _) _ hx').trans
      (he.le.trans hs)⟩
  have step (l : List ℕ) (he : ∃ g ∈ R, l <+: g) :
      ∑ x ∈ Icc 1 n, value K δ m (l++[x]) ≤ value K δ m l := by
    obtain ⟨g,hg,r,rfl⟩ := he
    obtain ⟨hp,_,hv,_⟩ := spec hg
    rw [List.reverse_append] at hp hv
    have hv' : legalTo K l.reverse := suffix_to (l:=r.reverse)
      (fun d hd => hv d (hd.trans hh))
    unfold value
    rw [sum_comm]
    exact sum_le_sum fun d _ => stake_step h hk hl hn
      (fun x hx => hp x (List.mem_append_right _ hx)) hv' d
  have ht := PrefixTree.tree_bound _ _ R (B.nodup_toList.map List.reverse_injective)
    letters (fun l => sum_nonneg (fun i _ => stake_nn h i l)) step m
    (fun l hl => by simpa using (spec hl).2.1)
  have low : ∀ l ∈ R, exp (-(cost β W K n lmCap - H*(log K/6))) ≤ value K δ m l := by
    intro l hl
    simpa using leaf_lower h hh hs (mem hl)
  have hlow : (R.length:ℝ) * exp (-(cost β W K n lmCap - H*(log K/6))) ≤
      (R.map (value K δ m)).sum := by
    clear ht step letters spec mem
    generalize R = T at low ⊢
    induction T with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul,List.map_cons,List.sum_cons]
      rw [add_comm]
      exact add_le_add (low _ (by simp)) (ih (fun x hx => low x (List.mem_cons_of_mem _ hx)))
  have he : (B.card:ℝ) = (short H m S:ℝ) - N m S := by
    rw [partial_eq,size]
    unfold B
    rw [card_sdiff (full_subset _ _ _),Nat.cast_sub (card_le_card (full_subset _ _ _))]
  rw [← he]
  have hb := hlow.trans ht
  simp only [R,List.length_map,length_toList,
    nsmul_eq_mul,value,stake,mass,List.reverse_nil,List.sum_nil,RulerInterval.charge,segSums,
    List.map_nil,List.head?_nil,Option.getD_none,List.count_nil,Nat.cast_zero,mul_zero,
    zero_mul,add_zero,neg_zero,exp_zero,mul_one,sum_const,card_range,Nat.cast_succ] at hb
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.hcap K) (by positivity)) (exp_pos _).le)

end RulerInterval.Relative
#print axioms RulerInterval.Relative.interval_tail
