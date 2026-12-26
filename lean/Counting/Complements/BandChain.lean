import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace LocalChain
open Finset Real
noncomputable section

variable {Ω : Type}

def segment (f : ℕ → Ω → ℝ) (i n : ℕ) : Ω → ℝ := ∏ j ∈ range n, f (i+j)

@[simp] lemma seg_zero (f : ℕ → Ω → ℝ) (i : ℕ) : segment f i 0 = 1 := by simp [segment]

lemma seg_head (f : ℕ → Ω → ℝ) (i n : ℕ) :
    segment f i (n+1) = f i * segment f (i+1) n := by
  simp only [segment,prod_range_succ',Nat.add_zero,Nat.add_right_comm i 1,← Nat.add_assoc]
  rw [mul_comm]

lemma seg_add (f : ℕ → Ω → ℝ) (i n m : ℕ) :
    segment f i (n+m) = segment f i n * segment f (i+n) m := by
  simp only [segment,prod_range_add,Nat.add_assoc]

lemma seg_last (f : ℕ → Ω → ℝ) (i n : ℕ) :
    segment f i (n+1) = segment f i n * f (i+n) := by simp [segment,prod_range_succ]

/-- A normalized positive expectation with a one-step gap. Past tests at i
use indices below i. Only factorization against future products is required. -/
structure Chain (Ω : Type) where
  E : (Ω → ℝ) →ₗ[ℝ] ℝ
  norm : E 1 = 1
  mono : Monotone E
  f : ℕ → Ω → ℝ
  lo : ∀ i, 0 ≤ f i
  hi : ∀ i, f i ≤ 1
  past : ℕ → (Ω → ℝ) → Prop
  unit : ∀ i, past i 1
  more : ∀ {i A}, past i A → past (i+1) A
  step : ∀ {i A}, past i A → past (i+1) (A * f i)
  diff : ∀ {i A}, past i A → past (i+1) (A * (1-f i))
  split : ∀ {i A}, past i A → ∀ n,
    E (A * segment f (i+1) n) = E A * E (segment f (i+1) n)

namespace Chain
variable (s : Chain Ω)

lemma pos {A : Ω → ℝ} (ha : 0 ≤ A) : 0 ≤ s.E A := by simpa using s.mono ha

lemma drop {A B : Ω → ℝ} (ha : 0 ≤ A) (hb : B ≤ 1) : s.E (A*B) ≤ s.E A :=
  s.mono (fun w => mul_le_of_le_one_right (ha w) (hb w))

lemma seg_bounds (i n : ℕ) : 0 ≤ segment s.f i n ∧ segment s.f i n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seg_last]
    exact ⟨mul_nonneg ih.1 (s.lo _), fun w => mul_le_one₀ (ih.2 w) (s.lo _ w) (s.hi _ w)⟩

lemma seg_past (i n : ℕ) : s.past (i+n) (segment s.f i n) := by
  induction n with
  | zero => simpa using s.unit i
  | succ n ih => rw [seg_last]; exact s.step ih

def light (ε : ℝ) : Prop := ∀ i, s.E (1-s.f i) ≤ ε

lemma gap_loss {i : ℕ} {A : Ω → ℝ} {ε : ℝ} (he : s.light ε)
    (ha : s.past i A) (h : 0 ≤ A) :
    s.E (A*s.f i*(1-s.f (i+1))) ≤ s.E A * ε := by
  have hi : 0 ≤ 1-s.f (i+1) := sub_nonneg.mpr (s.hi _)
  have hx := s.split ha 1
  rw [seg_head,seg_zero,mul_one] at hx
  calc
    _ ≤ s.E (A*(1-s.f (i+1))) :=
      s.mono (fun w => mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (h w) (s.hi _ w)) (hi w))
    _ = s.E A * s.E (1-s.f (i+1)) := by
      rw [mul_sub,mul_one,map_sub,hx,map_sub,s.norm,mul_sub,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (he _) (s.pos h)

end Chain
end
end LocalChain
#print axioms LocalChain.Chain.gap_loss
