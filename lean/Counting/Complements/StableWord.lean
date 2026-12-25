import Counting.Complements.StableLaw
import Mathlib.Algebra.Polynomial.Roots
namespace ComplementPairs.Stage.Stable
open Polynomial Finset Adjacency Greedy
noncomputable section
def Poly (f : ℂ → ℂ) := ∃ p : ℂ[X], ∀ z, p.eval z = f z
variable {f g : ℂ → ℂ}

lemma constP (x : ℂ) : Poly (fun _ => x) := ⟨C x,by simp⟩
lemma powP (n : ℕ) : Poly (fun z => z^n) := ⟨X^n,by simp⟩
lemma idP : Poly (fun z => z) := ⟨X,by simp⟩
lemma Poly.add (h : Poly f) (k : Poly g) : Poly (fun z => f z + g z) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨p+q,by simp [h,k]⟩
lemma Poly.mul (h : Poly f) (k : Poly g) : Poly (fun z => f z * g z) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨p*q,by simp [h,k]⟩
lemma Poly.div (h : Poly f) (x : ℂ) : Poly (fun z => f z / x) := by
  simp only [div_eq_mul_inv]
  exact h.mul (constP _)

lemma hyperP (a b k : ℕ) : Poly (H a b k) := by
  refine ⟨∑ i ∈ range (k+1), C ((a.choose i:ℂ) * b.choose (k-i)) * X^(k-i),fun z => ?_⟩
  rw [H,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,eval_finset_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : ((1+X : Polynomial ℂ)^a).coeff i = (a.choose i:ℂ) := by
    simpa using binom_linear (1:ℂ) 1 a i
  rw [h,show 1+C z*X = C 1+C z*X by simp,binom_linear]
  simp [mul_assoc]

lemma termP (R m k : ℕ) : Poly (fun z => term R m k z z) :=
  (hyperP _ _ _).mul (hyperP _ _ _)

lemma factorP (T i : ℕ) (w : List ℕ) : Poly (factor T i w) := by
  unfold Poly
  simp only [factor]
  cases w.count (T-i) with
  | zero => exact constP _
  | succ m =>
    by_cases he : 2*i=T
    · simp only [he,↓reduceIte]
      exact (hyperP _ _ _).div _
    simp only [he,↓reduceIte]
    cases w.count i with
    | zero => exact constP _
    | succ n => exact (((termP _ _ _).add (idP.mul (termP _ _ _))).div _).div _

lemma fullP (T : ℕ) (w : List ℕ) : Poly (full T w) := by
  have h (s : Finset ℕ) : Poly (fun z => ∏ i ∈ s, factor T i w z) := by
    induction s using Finset.induction_on with
    | empty => simp only [prod_empty]; exact constP _
    | @insert i s hi ih =>
      simp only [prod_insert hi]
      exact (factorP _ _ _).mul ih
  exact (powP _).mul (h _)

def mass (T : ℕ) (L : List (List ℕ)) (z : ℂ) :=
  (L.map fun l => z ^ (segSums l).count T).sum

lemma massP (T : ℕ) (L : List (List ℕ)) : Poly (mass T L) := by
  induction L with
  | nil => exact constP 0
  | cons l L ih =>
    exact (powP ((segSums l).count T)).add ih

lemma map_mass {K : Type} [CommRing K] (f : K →+* ℂ) (T : ℕ) (L : List (List ℕ)) (r : K) :
    f (L.map fun l => r ^ (segSums l).count T).sum = mass T L (f r) := by
  induction L with
  | nil => simp [mass]
  | cons l L ih => simp [mass] at ih ⊢; rw [ih]

variable {T : ℕ} {w : List ℕ}

theorem word_eq (hs : w.Pairwise (· ≤ ·)) (hp : ∀ y ∈ w, 0 < y)
    (hn : 0 < (validWords T w).length) (z : ℂ) :
    mass T (validWords T w) z / (validWords T w).length = full T w z := by
  obtain ⟨p,hp'⟩ := (massP T (validWords T w)).div ((validWords T w).length : ℂ)
  obtain ⟨q,hq⟩ := fullP T w
  have e : p = q := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro _ ⟨r,rfl⟩
    change p.eval _ = q.eval _
    rw [hp',hq,full_real hs hp hn]
    simp only [avg,Complex.ofReal_div,Complex.ofReal_natCast]
    exact congrArg (fun x : ℂ => x / (validWords T w).length) (map_mass Complex.ofRealHom T _ r).symm
  exact (hp' z).symm.trans (e ▸ hq z)

open scoped ComplexConjugate
theorem word_roots (hs : w.Pairwise (· ≤ ·)) (hp : ∀ y ∈ w, 0 < y)
    (hn : 0 < (validWords T w).length) {z : ℂ}
    (h : mass T (validWords T w) z = 0) : z.im = 0 ∧ z.re ≤ 0 := by
  have hu {x : ℂ} (hx : 0 < x.im) (he : mass T (validWords T w) x = 0) : False := by
    apply full_stable hs hp hn hx
    rw [← word_eq hs hp hn,he,zero_div]
  have hi : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with hl|he|hg
    · apply (hu (x:=conj z) (by simp [hl]) _).elim
      rw [← map_mass (starRingEnd ℂ) T _ z]
      rw [show ((validWords T w).map fun l => z ^ (segSums l).count T).sum = 0 from h,map_zero]
    · exact he
    · exact (hu hg h).elim
  refine ⟨hi,?_⟩
  apply le_of_not_gt
  intro he
  have ha : (z.re : ℂ) = z := Complex.ext rfl (by simp [hi])
  have hpos (L : List (List ℕ)) (hl : 0 < L.length) :
      0 < (L.map fun l => z.re ^ (segSums l).count T).sum := by
    induction L with
    | nil => simp at hl
    | cons l L ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases L with _|⟨a,L⟩
      · simp; positivity
      · exact add_pos (pow_pos he _) (ih (by simp))
  have he' := Complex.ofReal_injective.ne (hpos _ hn).ne'
  apply he'
  rw [← Complex.ofRealHom_eq_coe,map_mass,Complex.ofRealHom_eq_coe,ha,h,Complex.ofReal_zero]

end
end ComplementPairs.Stage.Stable
#print axioms ComplementPairs.Stage.Stable.word_eq
#print axioms ComplementPairs.Stage.Stable.word_roots
