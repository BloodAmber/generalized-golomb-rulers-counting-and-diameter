import Counting.Complements.StableMGF

namespace ComplementPairs.Stage.Threshold
open Adjacency Finset Greedy Real Stable
noncomputable section

variable {T : ℕ} {w : List ℕ}

lemma raw_upper (hs : w.Pairwise (· ≤ ·)) (hp : ∀ y ∈ w, 0 < y)
    (x : ℝ) (hx : 0 < x) (hu : x ≤ 1) :
    raw T (validWords T w) x ≤ (validWords T w).length * x^(w.count T) := by
  suffices ∀ L : List (List ℕ), L ⊆ validWords T w → raw T L x ≤ L.length * x^(w.count T)
    from this _ (by simp)
  intro L
  induction L with
  | nil => simp [raw]
  | cons a L ih =>
    intro hl
    obtain ⟨he,ha⟩ := (mem_validWords_iff T hs a).mp (hl (by simp))
    have hb : w.count T ≤ (segSums a).count T := by
      rw [distance (fun y hy => hp y (he.mem_iff.mp hy)) ha,he.count_eq]
      omega
    have hm : raw T (a::L) x = x^(segSums a).count T + raw T L x := by simp [raw]
    rw [hm,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ (x^_)]
    exact add_le_add (pow_le_pow_of_le_one hx.le hu hb)
      (ih (fun y hy => hl (by simp [hy])))

theorem shifted (hs : w.Pairwise (· ≤ ·)) (hp : ∀ y ∈ w, 0 < y)
    (hn : 0 < (validWords T w).length) (b : ℕ) (s : ℝ) (h : 0 ≤ s) :
    let L := validWords T w
    let μ := avg L (fun l => ((segSums l).count T : ℝ))
    ((passing T b L).length:ℝ)/L.length ≤
      exp (s*(b-(w.count T:ℝ)) + (exp (-s)-1)*(μ-w.count T)) := by
  obtain ⟨P,hP,he,hm⟩ := distribution hs hp hn
  have hu : ∀ x : ℝ, 0 < x → x ≤ 1 → gen P x ≤ x^(w.count T) := by
    intro x hx h1
    rw [← he]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < _)).mpr
    rw [mul_comm]
    exact raw_upper hs hp x hx h1
  dsimp only
  apply le_trans (div_le_div_of_nonneg_right (count_le _ _ _ _ h) (by positivity))
  rw [mul_comm,mul_div_assoc,congrFun he,hm]
  apply (mul_le_mul_of_nonneg_left (peel P hP _ hu _ (exp_pos _).le) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add,← exp_add]
  apply le_of_eq
  congr 1
  ring

def price (K t : ℕ) : ℝ :=
  let b := (K:ℝ)+1-t
  b * log (K/b) + b - K + (1-b/K)*(2+8*(1+log K))

theorem poisson_tail {K t : ℕ} (hk : 2 ≤ K) (ht : t ≤ K) (ht' : 1 ≤ t)
    (hn : 0 < (validWords (K+2) (gaps K t)).length) :
    let L := validWords (K+2) (gaps K t)
    ((passing (K+2) (K+1) L).length:ℝ)/L.length ≤ exp (price K t) := by
  let b := (K:ℝ)+1-t
  have hk' : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hb : 0 < b := by unfold b; linarith [show (t:ℝ) ≤ K by exact_mod_cast ht]
  have hu : b ≤ K := by unfold b; linarith [show (1:ℝ) ≤ t by exact_mod_cast ht']
  have hlog : 0 ≤ log (K/b) := log_nonneg ((one_le_div hb).mpr hu)
  apply (shifted (sorted K t) (greedyList_pos _ _ _) hn (K+1) _ hlog).trans
  apply exp_le_exp.mpr
  have hc : (gaps K t).count (K+2) = t := by simp [gaps,greedyList_count,greedyCount]
  rw [hc,exp_neg,exp_log (by positivity),inv_div,Nat.cast_add,Nat.cast_one]
  have hs : b/K-1 ≤ 0 := sub_nonpos.mpr ((div_le_one hk').mpr hu)
  have he := (estimate hk ht hn).1
  apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonpos_left
    (show (K:ℝ)-(2+8*(1+log K)) ≤ expected K t - t by linarith) hs))
  change log (K/b) * b + _ ≤ b*log (K/b)+b-K+(1-b/K)*(2+8*(1+log K))
  apply le_of_eq
  field_simp
  ring

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.shifted
#print axioms ComplementPairs.Stage.Threshold.poisson_tail
