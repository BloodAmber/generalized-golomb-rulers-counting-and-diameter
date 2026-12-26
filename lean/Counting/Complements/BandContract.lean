import Counting.Complements.BandChain

namespace LocalChain
open Finset Real
noncomputable section

variable {Ω : Type}

namespace Chain
variable (s : Chain Ω)

def cross (i n : ℕ) (A B : Ω → ℝ) :=
  s.E (A * segment s.f i (n+1)) * s.E (B * segment s.f i n) -
  s.E (A * segment s.f i n) * s.E (B * segment s.f i (n+1))

/-- Delete site i+1. The determinant without this site vanishes by separation.
In each remaining term one copy carries its deficit. -/
lemma cancel {i : ℕ} {A B : Ω → ℝ} (ha : s.past i A) (hb : s.past i B)
    (n : ℕ) :
    s.cross i (n+2) A B =
      -s.cross (i+2) n (A*s.f i*(1-s.f (i+1))) (B*s.f i)
      -s.cross (i+2) n (A*s.f i*s.f (i+1)) (B*s.f i*(1-s.f (i+1))) := by
  have h0 : s.cross (i+2) n (A*s.f i) (B*s.f i) = 0 := by
    unfold cross
    rw [s.split (s.step ha),s.split (s.step hb),s.split (s.step ha),s.split (s.step hb)]
    ring
  have h1 : s.cross i (n+2) A B =
      s.cross (i+2) n (A*s.f i*s.f (i+1)) (B*s.f i*s.f (i+1)) := by
    unfold cross
    rw [seg_head _ i (n+2),seg_head _ (i+1) (n+1),seg_head _ i (n+1),seg_head _ (i+1) n]
    simp only [mul_assoc]
  rw [h1]
  unfold cross at h0 ⊢
  simp only [mul_sub,mul_one,sub_mul,map_sub]
  linarith only [h0]

lemma contract {ε : ℝ} (he : s.light ε) (hz : 0 ≤ ε) (m i : ℕ) {A B : Ω → ℝ}
    (ha : s.past i A) (hb : s.past i B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |s.cross i (2*m) A B| ≤ (2*ε)^m * (s.E A * s.E B) := by
  induction m generalizing i A B with
  | zero =>
    rw [pow_zero,one_mul,Nat.mul_zero,cross,seg_zero,mul_one,mul_one]
    have aux (F : Ω → ℝ) (h : 0 ≤ F) :
        0 ≤ s.E (F * segment s.f i 1) ∧ s.E (F * segment s.f i 1) ≤ s.E F :=
      ⟨s.pos (mul_nonneg h (s.seg_bounds i 1).1),s.drop h (s.seg_bounds i 1).2⟩
    exact abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (aux A hA).2 (s.pos hB))
        (mul_nonneg (s.pos hA) (aux B hB).1)),
       sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left (aux B hB).2 (s.pos hA))
        (mul_nonneg (aux A hA).1 (s.pos hB)))⟩
  | succ m ih =>
    rw [Nat.mul_succ,s.cancel ha hb]
    have hU := mul_nonneg hA (s.lo i)
    have hV := mul_nonneg hB (s.lo i)
    have hd := sub_nonneg.mpr (s.hi (i+1))
    have hu := mul_nonneg hU hd
    have hv := mul_nonneg hV hd
    have hf := mul_nonneg hU (s.lo (i+1))
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    apply (add_le_add (ih _ (s.diff (s.step ha)) (s.more (s.step hb)) hu hV)
      (ih _ (s.step (s.step ha)) (s.diff (s.step hb)) hf hv)).trans
    rw [← mul_add,pow_succ,mul_assoc ((2*ε)^m) (2*ε)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (add_le_add (mul_le_mul (s.gap_loss he ha hA) (s.drop hB (s.hi i))
      (s.pos hV) (mul_nonneg (s.pos hA) hz))
      (mul_le_mul ((s.drop hU (s.hi _)).trans (s.drop hA (s.hi _)))
        (s.gap_loss he hb hB) (s.pos hv) (s.pos hA))).trans_eq ?_
    ring

end Chain
end
end LocalChain
#print axioms LocalChain.Chain.cancel
#print axioms LocalChain.Chain.contract
