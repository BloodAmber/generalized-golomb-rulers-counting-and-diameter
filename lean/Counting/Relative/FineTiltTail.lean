import Counting.Relative.FineTiltCapital

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow)
variable {K n H m S R : ℕ} {c : ℝ}

variable (h : TiltRange K R c)
include h

def tiltBill (K R : ℕ) (c : ℝ) (n : ℕ) := cost (4*heat K c) (price K R c) (2*(R*K)) n lmCap

def tiltValue (K R : ℕ) (c : ℝ) (m : ℕ) (l : List ℕ) :=
  ∑ d ∈ range (m+1), tiltStake K R c d l

lemma tilt_leaf (hh : 2*(R*K) ≤ H) (hs : S ≤ n) {g : List ℕ}
    (hg : g ∈ partialWords H m S \ LMTransfer.layer m S) :
    exp (-(tiltBill K R c n - bias K c*m + toll K*m - H*(log K/6))) ≤ tiltValue K R c m g.reverse := by
  have hk := h.hk
  obtain ⟨d,hd,he⟩ := excess_pair hg
  obtain ⟨_,hlen,hv,hsum⟩ := (short_words _ _ _ _).mp (mem_sdiff.mp hg).1
  have hc : RulerInterval.charge (price K R c) g ≤ ∑ i ∈ Icc 1 (2*(R*K)), (lmCap i:ℝ)*price K R c i := by
    rw [RulerInterval.charge,sum_prices (K:=2*(R*K)) (w:=price K R c) (fun i hi => if_neg hi)]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hv i ((mem_Icc.mp hi).2.trans hh))) (MarkTilt.nn (heat_pos h) (bias K c) (R*K) i)
  refine le_trans ?_ (single_le_sum (f:=fun i => tiltStake K R c i g.reverse)
    (fun i _ => tiltStake_nn h i _) hd)
  simp only [tiltStake,mass,List.reverse_reverse,List.sum_reverse,List.length_reverse,hlen,hsum,mul_assoc,← exp_add]
  refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (MarkTilt.height_one (heat_pos h) (R*K) _))
  apply exp_le_exp.mpr
  unfold tiltBill cost
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by have := heat_pos h; positivity : 0 ≤ 4*heat K c),
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he.le) (show 0 ≤ log K/6 by
      linarith [log_pos (show 1 < (K:ℝ) by exact_mod_cast (show 1 < K by omega))])]

theorem tilt_tail
    (hn : (n:ℝ) ≤ (K:ℝ)^4) (hh : 2*(R*K) ≤ H) (hs : S ≤ n) (m : ℕ) :
    (short H m S:ℝ) - N m S ≤ (m+1:ℝ)*height K R c (2*(R*K))*exp (tiltBill K R c n - bias K c*m + toll K*m - H*(log K/6)) := by
  have hRK : K ≤ R*K := Nat.le_mul_of_pos_left K h.hr
  let B := partialWords H m S \ LMTransfer.layer m S
  let words := B.toList.map List.reverse
  have mem {l} (hl : l ∈ words) : l.reverse ∈ B := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
    simpa using hg
  have spec {l} (hl : l ∈ words) := (short_words _ _ _ _).mp (mem_sdiff.mp (mem hl)).1
  have letters (l) (hl : l ∈ words) (x) (hx : x ∈ l) : x ∈ Icc 1 n := by
    obtain ⟨hp,_,_,he⟩ := spec hl
    have hx' := List.mem_reverse.mpr hx
    exact mem_Icc.mpr ⟨hp x hx',(List.single_le_sum (fun _ _ => Nat.zero_le _) _ hx').trans
      (he.le.trans hs)⟩
  have step (l : List ℕ) (he : ∃ g ∈ words, l <+: g) :
      ∑ x ∈ Icc 1 n, tiltValue K R c m (l++[x]) ≤ tiltValue K R c m l := by
    obtain ⟨g,hg,r,rfl⟩ := he
    obtain ⟨hp,_,hv,_⟩ := spec hg
    rw [List.reverse_append] at hp hv
    have hv' : legalTo K l.reverse := suffix_to (l:=r.reverse)
      (fun d hd => hv d (hd.trans (by omega)))
    unfold tiltValue
    rw [sum_comm]
    exact sum_le_sum fun d _ => tiltStake_step h hn
      (fun x hx => hp x (List.mem_append_right _ hx)) hv' d
  have ht := PrefixTree.tree_bound _ _ words (B.nodup_toList.map List.reverse_injective)
    letters (fun l => sum_nonneg (fun i _ => tiltStake_nn h i l)) step m
    (fun l hl => by simpa using (spec hl).2.1)
  have low : ∀ l ∈ words, exp (-(tiltBill K R c n - bias K c*m + toll K*m - H*(log K/6))) ≤ tiltValue K R c m l := by
    intro l hl
    simpa using tilt_leaf h hh hs (mem hl)
  have hlow : (words.length:ℝ) * exp (-(tiltBill K R c n - bias K c*m + toll K*m - H*(log K/6))) ≤
      (words.map (tiltValue K R c m)).sum := by
    clear ht step letters spec mem
    generalize words = T at low ⊢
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
  simp only [words,List.length_map,length_toList,
    nsmul_eq_mul,tiltValue,tiltStake,mass,List.reverse_nil,List.sum_nil,RulerInterval.charge,segSums,
    List.length_nil,sub_zero,List.map_nil,List.head?_nil,Option.getD_none,List.count_nil,Nat.cast_zero,mul_zero,
    zero_mul,add_zero,neg_zero,exp_zero,mul_one,sum_const,card_range,Nat.cast_succ] at hb
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hb
  exact hb

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.tilt_tail
