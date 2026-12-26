import Counting.Complements.SteinTilt
namespace ComplementPairs.Stage.Threshold
open Polynomial Adjacency Finset Greedy Real RulerInterval.Pairs
noncomputable section


def radius := exp (-2)

lemma radius_pos : 0 < radius := exp_pos _
lemma radius_le : radius ≤ 1 := exp_le_one_iff.mpr (by norm_num)

lemma run_test {w : List ℕ} {T i : ℕ} (hs : w.Pairwise (· ≤ ·)) (hp : ∀ y ∈ w, 0 < y)
    (hn : 0 < (validWords T w).length) (hi : 0 < i) (hl : 2*i ≤ T) (x : ℝ) :
    runPGF T i w x x =
      avg (validWords T w) (fun l => x^(edges i (T-i) l +
        if 2*i=T then 0 else edges (T-i) i l)) := by
  have hS : ∀ j ∈ ({i} : Finset ℕ), 0 < j ∧ 2*j ≤ T := by simpa using And.intro hi hl
  have he := evaluate hs hp hn hS (fun j p q => x^p*x^(if 2*j=T then 0 else q))
  simp only [prod_singleton,pairTest] at he
  rw [← run_value hs hn hi hl]
  simpa only [pow_add] using he.symm

lemma avg_lower (L : List (List ℕ)) (hl : 0 < L.length) (f : List ℕ → ℕ) (x : ℝ)
    (hx : |x| ≤ 1) :
    avg L (fun l => (0:ℝ)^f l) - |x| ≤ avg L (fun l => x^f l) := by
  have h (n : ℕ) : (0:ℝ)^n ≤ x^n+|x| := by
    cases n with
    | zero => simp
    | succ n =>
      rw [zero_pow (by omega : n+1 ≠ 0)]
      have hh : |x^(n+1)| ≤ |x| := by
        rw [abs_pow]
        exact pow_le_of_le_one (abs_nonneg _) hx (by omega)
      linarith [(abs_le.mp hh).1]
  have hm (M : List (List ℕ)) :
      (M.map (fun l => (0:ℝ)^f l)).sum ≤ (M.map (fun l => x^f l)).sum + M.length * |x| := by
    induction M with
    | nil => simp
    | cons l M ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith [h (f l)]
  unfold avg
  have hd : (0:ℝ) < L.length := by positivity
  rw [sub_le_iff_le_add,div_le_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne',mul_comm |x|]
  exact hm L

variable {K t : ℕ} {P : Multiset ℝ}

theorem no_small_root (hk : 0 < K)
    (hn : 0 < (validWords (K+2) (gaps K t)).length) {x : ℝ} (hx : |x| < radius) :
    0 < extra (K+2) (gaps K t) x := by
  apply prod_pos
  rintro (_|j) hj
  · simp at hj
  have h := mem_Icc.mp hj
  have hu := zero_stage t hk (show 2*j ≤ K by omega) hn
  have he := run_test (sorted K t) (greedyList_pos _ _ _) hn (by omega : 0 < j+1)
    (by omega : 2*(j+1) ≤ K+2)
  rw [he 0] at hu
  rw [he x]
  apply lt_of_lt_of_le _ (avg_lower _ hn _ x (hx.le.trans radius_le))
  have h1 : radius ≤ if j=0 then (1:ℝ) else exp (-2) := by
    split; exact radius_le; exact le_rfl
  exact sub_pos.mpr (hx.trans_le (h1.trans hu))

theorem separated (hk : 0 < K)
    (hn : 0 < (validWords (K+2) (gaps K t)).length) (hp : probs P)
    (he : poly (K+2) t (validWords (K+2) (gaps K t)) = pg P) :
    ∀ p ∈ P, radius*p ≤ 1-p := by
  intro p hm
  obtain ⟨hl,hu⟩ := hp p hm
  by_contra! hh
  have hpos : 0 < p := by
    by_contra! hp'
    have : p = 0 := by linarith
    norm_num [this] at hh
  let x := -((1-p)/p)
  have hx : |x| < radius := by
    unfold x
    rw [abs_neg,abs_of_nonneg (div_nonneg (by linarith) hl),div_lt_iff₀ hpos]
    exact hh
  have hz := no_small_root hk hn hx
  rw [← poly_extra (sorted K t) (greedyList_pos _ _ _) hn x,
    show (gaps K t).count (K+2) = t by simp [gaps,greedyList_count,greedyCount],he] at hz
  obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem hm
  have hh' : 1-p+p*x = 0 := by unfold x; field_simp
  rw [cons_pg,eval_mul,eval_add,eval_C,eval_mul,eval_C,eval_X,hh',zero_mul] at hz
  exact lt_irrefl _ hz

def amp := 1+1/radius
lemma amp_ge : 1 ≤ amp := by unfold amp; have := radius_pos; simp [this.le]
lemma amp_pos : 0 < amp := lt_of_lt_of_le zero_lt_one amp_ge

lemma trial {z p : ℝ} (hz : 0 < z) (hu : z ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1)
    (hr : radius*p ≤ 1-p) :
    z*p ≤ tilt z p ∧ tilt z p ≤ z*p + amp*z*p^2 ∧
    (tilt z p)^2 ≤ (amp*z)^2*p^2 := by
  have hd := denom hz hp
  have he : tilt z p ≤ amp*z*p := by
    rw [tilt,div_le_iff₀ hd]
    have ha : 1 ≤ amp*(1-p+p*z) := by
      have h1 : p ≤ (1-p)/radius := (le_div_iff₀ radius_pos).mpr (by linarith)
      have h2 : 1 ≤ amp*(1-p) := by
        rw [amp,add_mul,one_mul,one_div,inv_mul_eq_div]; linarith
      nlinarith [mul_nonneg amp_pos.le (mul_nonneg hp.1 hz.le)]
    nlinarith [mul_le_mul_of_nonneg_left ha (mul_nonneg hp.1 hz.le)]
  have h0 : 0 ≤ tilt z p := div_nonneg (mul_nonneg hp.1 hz.le) hd.le
  have eq : tilt z p - z*p = (1-z)*p*tilt z p := by
    rw [tilt]; field_simp; ring
  refine ⟨sub_nonneg.mp (eq.symm ▸ mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) hp.1) h0),?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left he hp.1,mul_nonneg (mul_nonneg hz.le hp.1) h0]
  · rw [← mul_pow]
    exact pow_le_pow_left₀ h0 he _

lemma tilted_bounds {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) (hp : probs P)
    (hr : ∀ p ∈ P, radius*p ≤ 1-p) :
    z*P.sum ≤ (tilted z P).sum ∧
    (tilted z P).sum ≤ z*P.sum + amp*z*squares P ∧
    squares (tilted z P) ≤ (amp*z)^2*squares P := by
  induction P using Multiset.induction_on with
  | empty => simp [tilted,squares]
  | @cons p P ih =>
    obtain ⟨ha,hb,hc⟩ := ih (fun q hq => hp q (by simp [hq])) (fun q hq => hr q (by simp [hq]))
    obtain ⟨h1,h2,h3⟩ := trial hz hu (hp p (by simp)) (hr p (by simp))
    have hs (p : ℝ) (P : Multiset ℝ) : squares (p ::ₘ P) = p^2+squares P := by simp [squares]
    rw [show tilted z (p ::ₘ P) = tilt z p ::ₘ tilted z P by simp [tilted],
      Multiset.sum_cons,Multiset.sum_cons,hs,hs]
    exact ⟨by linarith,by linarith,by linarith⟩

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.separated
#print axioms ComplementPairs.Stage.Threshold.tilted_bounds
