import Probability.Windows.OrientationRule

noncomputable section
namespace RulerMixing
open RulerWindowTV Finset
variable {A : Type} [Fintype A] [DecidableEq A] {m r i s : ℕ}

def pastJoint (μ : (Fin m → A) → ℝ) (s : ℕ) (hi : i+r ≤ m) :=
  pushforward (fun x => (prefixOf (show min i (i+1-s) ≤ m by omega) x,windowSlice i r hi x)) μ

def pastProduct (μ : (Fin m → A) → ℝ) (q : (Fin r → A) → ℝ) (s : ℕ)
    (hi : i+r ≤ m) (z : (Fin (min i (i+1-s)) → A) × (Fin r → A)) :=
  prefixDist μ (show min i (i+1-s) ≤ m by omega) z.1 * q z.2

lemma past_factor {μ : (Fin m → A) → ℝ} (hμ : IsProb μ)
    (hs : 1 ≤ s) (hi1 : s ≤ i) (hi : i+r ≤ m)
    (u : Fin (min i (i+1-s)) → A) (w : Fin r → A) :
    let a := min i (i+1-s)
    let gap := s-1
    have hlen : a+(gap+r) ≤ m := by omega
    pastJoint μ s hi (u,w) = prefixDist μ (show a ≤ m by omega) u *
      pushforward (lastR gap r) (condBlock μ hlen u) w := by
  intro a gap hlen
  have ha : a ≤ m := by omega
  have he (v : Fin (gap+r) → A) :
      prefixDist μ hlen (Fin.append u v) = prefixDist μ ha u * condBlock μ hlen u v := by
    by_cases h : prefixDist μ ha u = 0
    · have hsum := sum_prefixDist_append μ hlen u
      rw [h] at hsum
      rw [h,zero_mul]
      exact (sum_eq_zero_iff_of_nonneg (fun v' _ => pushforward_nonneg _ hμ.nonneg _)).mp
        hsum v (mem_univ v)
    · exact (mul_div_cancel₀ _ h).symm
  unfold pastJoint pushforward
  rw [mul_sum]
  simp_rw [← he]
  unfold prefixDist pushforward
  rw [← sum_biUnion]
  · congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,Prod.mk.injEq]
    constructor
    · rintro ⟨hu,hw⟩
      let v := (splitEquiv a (gap+r) (prefixOf hlen x)).2
      refine ⟨v,?_,?_⟩
      · rw [← hw]
        funext t
        change x ⟨a+(gap+t.val),_⟩ = x ⟨i+t.val,_⟩
        congr 1; ext; dsimp [a,gap]; omega
      · rw [← hu]
        exact ((splitEquiv a (gap+r)).left_inv (prefixOf hlen x)).symm
    · rintro ⟨v,hv,hx⟩
      constructor
      · funext t
        have h := congrFun hx (Fin.castAdd (gap+r) t)
        rw [Fin.append_left] at h
        exact h
      · rw [← hv]
        funext t
        have h := congrFun hx (Fin.natAdd a (Fin.natAdd gap t))
        rw [Fin.append_right] at h
        change x ⟨i+t.val,_⟩ = v (Fin.natAdd gap t)
        rw [← h]
        congr 1; ext; dsimp [a,gap,prefixOf]; omega
  · intro v _ v' _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro x hx hx'
    have h := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2
    apply hne
    funext j
    simpa only [Fin.append_right] using congrFun h (Fin.natAdd a j)

lemma past_tv {μ : (Fin m → A) → ℝ} (hμ : IsProb μ)
    {q : (Fin r → A) → ℝ} (hq : IsProb q) (s : ℕ) (hi : i+r ≤ m) :
    tv (pastJoint μ s hi) (pastProduct μ q s hi) ≤ condWindowTVToTarget r s μ q i := by
  unfold condWindowTVToTarget
  split
  · next h =>
      let aux (a : ℕ) (hlen : a+(s-1+r) ≤ m) :=
        ∑ u : Fin a → A, prefixDist μ (show a ≤ m by omega) u *
          tv (pushforward (lastR (s-1) r) (condBlock μ hlen u)) q
      have he : min i (i+1-s) = i-s+1 := by omega
      have heq : aux (min i (i+1-s)) (by omega) = aux (i-s+1) (by omega) := by
        congr 1
      refine le_of_eq (Eq.trans ?_ heq)
      unfold tv pastProduct aux
      rw [Fintype.sum_prod_type,mul_sum]
      refine sum_congr rfl fun u _ => ?_
      simp only [tv,mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [past_factor hμ h.2.2 h.1 hi,← mul_sub,abs_mul,
        abs_of_nonneg (show 0 ≤ prefixDist μ (show min i (i+1-s) ≤ m by omega) u from
          pushforward_nonneg _ hμ.nonneg _)]
      ring
  · apply tv_le_one (hμ.pushforward _)
    have hp : IsProb (prefixDist μ (show min i (i+1-s) ≤ m by omega)) := hμ.pushforward _
    constructor
    · exact fun z => mul_nonneg (hp.nonneg _) (hq.nonneg _)
    · unfold pastProduct
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum,hq.sum_eq_one,mul_one,hp.sum_eq_one]

abbrev PastData (A : Type) (m r s : ℕ) :=
  Σ j : Fin (m-r+1), (Fin (min j.val (j.val+1-s)) → A) × (Fin r → A)

def jointPast (hrm : r ≤ m) (μ : (Fin m → A) → ℝ) (s : ℕ) (z : PastData A m r s) :=
  1/((m-r+1:ℕ):ℝ) * pastJoint μ s (show z.1.val+r ≤ m by omega) z.2

def independentPast (hrm : r ≤ m) (μ : (Fin m → A) → ℝ) (q : (Fin r → A) → ℝ)
    (s : ℕ) (z : PastData A m r s) :=
  1/((m-r+1:ℕ):ℝ) * pastProduct μ q s (show z.1.val+r ≤ m by omega) z.2

theorem joint_past_bound (hrm : r ≤ m) {μ : (Fin m → A) → ℝ} (hμ : IsProb μ)
    {q : (Fin r → A) → ℝ} (hq : IsProb q) (s : ℕ) :
    tv (jointPast hrm μ s) (independentPast hrm μ q s) ≤
      (∑ j ∈ range (m-r+1), condWindowTVToTarget r s μ q j) / ((m-r+1:ℕ):ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => condWindowTVToTarget r s μ q j)]
  refine le_trans ?_ (div_le_div_of_nonneg_right (sum_le_sum (s:=univ)
    (fun j _ => past_tv hμ hq s (show (j:Fin (m-r+1)).val+r ≤ m by omega)))
    (Nat.cast_nonneg _))
  apply le_of_eq
  unfold tv jointPast independentPast
  rw [Fintype.sum_sigma,mul_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_sum,sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity)]
  ring

end RulerMixing
#print axioms RulerMixing.joint_past_bound
#print axioms RulerMixing.past_tv
#print axioms RulerMixing.past_factor
