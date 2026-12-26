import Counting.Complements.BandContract

namespace LocalChain
open Finset Real
noncomputable section

variable {Ω : Type}

namespace Chain
variable (s : Chain Ω)

def Z (i n : ℕ) := s.E (segment s.f i n)

@[simp] lemma initial (i : ℕ) : s.Z i 0 = 1 := by simp [Z,s.norm]

structure Good (q ε : ℝ) : Prop where
  light : s.light ε
  nonneg : 0 ≤ ε
  pos : 0 < q
  le : q ≤ 1
  slack : ε ≤ q*(1-q)

variable {s} {q ε : ℝ}

lemma successive (h : s.Good q ε) (i n : ℕ) :
    q * s.Z i n ≤ s.Z i (n+1) := by
  induction n with
  | zero =>
    have hm := h.light i
    rw [map_sub,s.norm] at hm
    rw [initial,mul_one,Z,seg_head,seg_zero,mul_one]
    nlinarith [sq_nonneg (1-q),h.slack]
  | succ n ih =>
    have hl := s.gap_loss h.light (s.seg_past i n) (s.seg_bounds i n).1
    rw [mul_sub,mul_one,map_sub,← seg_last,show i+n+1=i+(n+1) by omega,← seg_last] at hl
    change s.Z i (n+1) - s.Z i (n+1+1) ≤ s.Z i n * ε at hl
    have hp : 0 ≤ s.Z i n := s.pos (s.seg_bounds i n).1
    nlinarith only [hl,mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h.le),
      mul_le_mul_of_nonneg_left h.slack hp]

lemma Z_pos (h : s.Good q ε) (i n : ℕ) : 0 < s.Z i n := by
  induction n with
  | zero => simp
  | succ n ih => exact (mul_pos h.pos ih).trans_le (successive h i n)

lemma longer (h : s.Good q ε) (i n k : ℕ) : q^k * s.Z i n ≤ s.Z i (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih h.pos.le).trans (successive h i (n+k))

def logStep (s : Chain Ω) (i n : ℕ) := log (s.Z i (n+1)) - log (s.Z i n)

lemma log_pair {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d)
    (he : |a-b| ≤ c) (hl : d ≤ a) (hr : d ≤ b) :
    |log a - log b| ≤ c/d := by
  have aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hm : x-y ≤ c) (hk : d ≤ y) :
      log x - log y ≤ c/d := by
    rw [← log_div hx.ne' hy.ne']
    apply (log_le_sub_one_of_pos (div_pos hx hy)).trans
    rw [div_sub_one hy.ne']
    exact (div_le_div_of_nonneg_right hm hy.le).trans (div_le_div_of_nonneg_left hc hd hk)
  exact abs_sub_le_iff.mpr ⟨aux ha hb (abs_sub_le_iff.mp he).1 hr,
    aux hb ha (abs_sub_le_iff.mp he).2 hl⟩

theorem forget (h : s.Good q ε) (i m : ℕ) :
    |s.logStep 0 (i+2*m) - s.logStep i (2*m)| ≤ (2*ε/q^4)^m/q := by
  have hp := h.pos
  have hz := h.nonneg
  have h0 := s.seg_past 0 i
  rw [Nat.zero_add] at h0
  have hc := s.contract h.light hz m i h0 (s.unit i) (s.seg_bounds 0 i).1 zero_le_one
  rw [cross,one_mul,one_mul,s.norm,mul_one] at hc
  have he (k : ℕ) : segment s.f 0 i * segment s.f i k = segment s.f 0 (i+k) := by
    simpa only [Nat.zero_add] using (seg_add s.f 0 i k).symm
  rw [he,he] at hc
  let d := q^(2*m+1) * s.Z 0 i * q^(2*m)
  have p := Z_pos h 0 i
  have pd : 0 < d := by unfold d; positivity
  have hu (n : ℕ) : q^n ≤ s.Z i n := by simpa using longer h i 0 n
  have ha := mul_le_mul (longer h 0 i (2*m+1)) (hu (2*m))
    (by positivity) (Z_pos h _ _).le
  have hb := mul_le_mul (longer h 0 i (2*m)) (hu (2*m+1))
    (by positivity) (Z_pos h _ _).le
  rw [show q^(2*m)*s.Z 0 i*q^(2*m+1) = d by unfold d; ring] at hb
  have hh := log_pair (mul_pos (Z_pos h 0 (i+(2*m+1))) (Z_pos h i (2*m)))
    (mul_pos (Z_pos h 0 (i+2*m)) (Z_pos h i (2*m+1)))
    (by positivity : 0 ≤ (2*ε)^m*s.Z 0 i) pd hc ha hb
  rw [log_mul (Z_pos h _ _).ne' (Z_pos h _ _).ne',
    log_mul (Z_pos h _ _).ne' (Z_pos h _ _).ne',← Nat.add_assoc] at hh
  refine Eq.trans_le ?_ (hh.trans_eq ?_)
  · unfold logStep
    congr 1
    ring
  · unfold d
    rw [div_pow]
    field_simp
    ring

end Chain
end
end LocalChain
#print axioms LocalChain.Chain.successive
#print axioms LocalChain.Chain.forget
