import Counting.Complements.StableBernoulli
import Counting.Complements.StableBounds
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace ComplementPairs.Stage.Threshold
open Adjacency Finset Greedy Real Stable
noncomputable section

def gen (P : Multiset ℝ) (z : ℝ) := (P.map fun p => 1-p+p*z).prod

lemma gen_one (P : Multiset ℝ) : gen P 1 = 1 := by simp [gen]
lemma gen_d (P : Multiset ℝ) : HasDerivAt (gen P) P.sum 1 := by
  induction P using Multiset.induction_on with
  | empty => simpa [gen] using hasDerivAt_const (1:ℝ) (1:ℝ)
  | @cons p P ih =>
    have he : gen (p ::ₘ P) = fun x => (1-p+p*x)*gen P x := by funext; simp [gen]
    have h := ((hasDerivAt_const (1:ℝ) (1-p)).add ((hasDerivAt_id' (1:ℝ)).const_mul p)).mul ih
    rw [he]
    simpa [gen_one] using h

lemma gen_bound (P : Multiset ℝ) (h : ∀ p ∈ P, 0 < p ∧ p ≤ 1) (z : ℝ) (hz : 0 ≤ z) :
    gen P z ≤ exp ((z-1)*P.sum) := by
  induction P using Multiset.induction_on with
  | empty => simp [gen]
  | @cons p P ih =>
    obtain ⟨hp,hu⟩ := h p (by simp)
    have he : gen (p ::ₘ P) z = (1-p+p*z)*gen P z := by simp [gen]
    rw [he,Multiset.sum_cons,mul_add,exp_add]
    calc
      _ ≤ (1-p+p*z)*exp ((z-1)*P.sum) := mul_le_mul_of_nonneg_left
        (ih fun q hq => h q (by simp [hq])) (by nlinarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp ((z-1)*p)]) (exp_pos _).le

def raw (T : ℕ) (L : List (List ℕ)) (z : ℝ) :=
  (L.map fun l => z ^ (segSums l).count T).sum

lemma raw_d (T : ℕ) (L : List (List ℕ)) :
    HasDerivAt (raw T L) (L.map fun l => ((segSums l).count T:ℝ)).sum 1 := by
  induction L with
  | nil => simpa [raw] using hasDerivAt_const (1:ℝ) (0:ℝ)
  | cons a L ih =>
    have h := (hasDerivAt_pow ((segSums a).count T) (1:ℝ)).add ih
    simpa [raw] using h

theorem distribution {T : ℕ} {w : List ℕ} (hs : w.Pairwise (· ≤ ·))
    (hp : ∀ y ∈ w, 0 < y) (hn : 0 < (validWords T w).length) :
    ∃ P : Multiset ℝ, (∀ p ∈ P, 0 < p ∧ p ≤ 1) ∧
      (fun x => raw T (validWords T w) x / (validWords T w).length) = gen P ∧
      avg (validWords T w) (fun l => ((segSums l).count T : ℝ)) = P.sum := by
  obtain ⟨P,hP,he⟩ := bernoulli hs hp hn
  have eq : (fun x => raw T (validWords T w) x / (validWords T w).length) = gen P := by
    funext x
    apply Complex.ofReal_injective
    rw [Complex.ofReal_div,Complex.ofReal_natCast]
    have h1 : (raw T (validWords T w) x : ℂ) = mass T (validWords T w) x :=
      map_mass Complex.ofRealHom T _ x
    rw [h1,he]
    simp [gen,← Complex.ofRealHom_eq_coe,map_multiset_prod,Multiset.map_map,Function.comp_def]
  have h := (raw_d T (validWords T w)).div_const ((validWords T w).length:ℝ)
  rw [eq] at h
  have hh := h.unique (gen_d P)
  exact ⟨P,hP,eq,hh⟩

theorem mgf {T : ℕ} {w : List ℕ} (hs : w.Pairwise (· ≤ ·))
    (hp : ∀ y ∈ w, 0 < y) (hn : 0 < (validWords T w).length) (z : ℝ) (hz : 0 ≤ z) :
    raw T (validWords T w) z / (validWords T w).length ≤
      exp ((z-1)*avg (validWords T w) (fun l => ((segSums l).count T : ℝ))) := by
  obtain ⟨P,hP,eq,hh⟩ := distribution hs hp hn
  rw [hh,congrFun eq z]
  exact gen_bound P hP z hz

lemma peel (P : Multiset ℝ) (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 1) (t : ℕ)
    (h : ∀ x : ℝ, 0 < x → x ≤ 1 → gen P x ≤ x^t) (z : ℝ) (hz : 0 ≤ z) :
    gen P z ≤ z^t * exp ((z-1)*(P.sum-t)) := by
  induction t generalizing P with
  | zero => simpa using gen_bound P hp z hz
  | succ t ih =>
    have hm : 1 ∈ P := by
      by_contra hh
      have hl : ∀ x : ℝ, 0 ≤ x → 0 < gen P 0 ∧ gen P 0 ≤ gen P x := by
        intro x hx
        clear h
        induction P using Multiset.induction_on with
        | empty => simp [gen]
        | @cons p P ih' =>
          obtain ⟨ha,hb⟩ := hp p (by simp)
          have hc : 0 < 1-p := sub_pos.mpr (lt_of_le_of_ne hb (by intro e; simp [e] at hh))
          obtain ⟨hd,he⟩ := ih' (fun q hq => hp q (by simp [hq])) (by simp at hh; exact hh.2)
          simp only [gen,Multiset.map_cons,Multiset.prod_cons,mul_zero,add_zero] at hd he ⊢
          exact ⟨mul_pos hc hd,mul_le_mul (by nlinarith) he hd.le (by nlinarith)⟩
      have ha := (hl 0 le_rfl).1
      let x := min 1 (gen P 0/2)
      have hx : 0 < x := by unfold x; positivity
      have hu : x ≤ 1 := min_le_left _ _
      have hlt := (hl x hx.le).2.trans ((h x hx hu).trans
        (pow_le_of_le_one hx.le hu (show t+1 ≠ 0 by omega)))
      linarith [show x ≤ gen P 0/2 from min_le_right _ _]
    obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem hm
    have he (x : ℝ) : gen (1 ::ₘ Q) x = x*gen Q x := by simp [gen]
    have hq : ∀ x : ℝ, 0 < x → x ≤ 1 → gen Q x ≤ x^t := by
      intro x hx hu
      apply le_of_mul_le_mul_left _ hx
      rw [← he,← pow_succ']
      exact h x hx hu
    rw [he,Multiset.sum_cons,Nat.cast_succ,show 1+Q.sum-(t+1:ℝ) = Q.sum-t by ring,
      pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih Q (fun q hq => hp q (by simp [hq])) hq) hz

def passing (T b : ℕ) (L : List (List ℕ)) :=
  L.filter (fun l => decide ((segSums l).count T ≤ b))

lemma count_le (T b : ℕ) (L : List (List ℕ)) (s : ℝ) (hs : 0 ≤ s) :
    ((passing T b L).length : ℝ) ≤ raw T L (exp (-s)) * exp (s*b) := by
  induction L with
  | nil => simp [passing,raw]
  | cons a L ih =>
    have hh : raw T (a::L) (exp (-s)) = exp (-s) ^ (segSums a).count T + raw T L (exp (-s)) :=
      by simp [raw]
    rw [hh,add_mul,← exp_nat_mul,← exp_add,passing,List.filter_cons]
    change ((if _ then a :: passing T b L else passing T b L).length:ℝ) ≤ _
    split
    · next h =>
      simp only [decide_eq_true_eq] at h
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
      refine add_le_add (one_le_exp_iff.mpr ?_) ih
      have he : ((segSums a).count T:ℝ) ≤ b := by exact_mod_cast h
      nlinarith
    · exact ih.trans (le_add_of_nonneg_left (exp_pos _).le)

theorem chernoff {T : ℕ} {w : List ℕ} (hs : w.Pairwise (· ≤ ·))
    (hp : ∀ y ∈ w, 0 < y) (hn : 0 < (validWords T w).length)
    (b : ℕ) (s : ℝ) (h : 0 ≤ s) :
    let L := validWords T w
    let μ := avg L (fun l => ((segSums l).count T : ℝ))
    ((passing T b L).length:ℝ)/L.length ≤ exp (s*b + (exp (-s)-1)*μ) := by
  dsimp only
  apply le_trans (div_le_div_of_nonneg_right (count_le _ _ _ _ h) (by positivity))
  rw [mul_comm, mul_div_assoc,exp_add]
  exact mul_le_mul_of_nonneg_left (mgf hs hp hn _ (exp_pos _).le) (exp_pos _).le

lemma exponent {μ a s : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ μ) :
    s*a+(exp (-s)-1)*μ ≤ s*(a-μ)+s^2*μ := by
  have he : exp (-s) ≤ 1/(1+s) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp s])
  have hu : exp (-s) ≤ 1-s+s^2 := by
    apply he.trans
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show 0 ≤ s^3 by positivity]
  nlinarith [mul_le_mul_of_nonneg_right hu hm]

theorem greedy_tail {K t : ℕ} (hk : 2 ≤ K) (ht : t ≤ K)
    (hn : 0 < (validWords (K+2) (gaps K t)).length)
    (hg : 6+16*(1+log K) ≤ (t:ℝ)) :
    let L := validWords (K+2) (gaps K t)
    ((passing (K+2) (K+1) L).length:ℝ)/L.length ≤ exp (-((t:ℝ)^2)/(32*K)) := by
  let s := (t:ℝ)/(8*K)
  have sk : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have sh : 0 ≤ s := by unfold s; positivity
  obtain ⟨hl,hu⟩ := estimate hk ht hn
  have ht' : (t:ℝ) ≤ K := by exact_mod_cast ht
  have h1 : ((K+1:ℕ):ℝ) - expected K t ≤ -(t:ℝ)/2 := by push_cast; linarith
  have h2 : expected K t ≤ 2*K := by linarith
  apply (chernoff (sorted K t) (greedyList_pos _ _ _) hn (K+1) s sh).trans
  apply exp_le_exp.mpr
  apply (exponent sh (show 0 ≤ expected K t by linarith)).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left h1 sh)
    (mul_le_mul_of_nonneg_left h2 (sq_nonneg s))).trans
  unfold s
  apply le_of_eq
  field_simp
  ring

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.mgf
#print axioms ComplementPairs.Stage.Threshold.chernoff
#print axioms ComplementPairs.Stage.Threshold.greedy_tail
#print axioms ComplementPairs.Stage.Threshold.peel
