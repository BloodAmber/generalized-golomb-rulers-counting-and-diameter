import Mathlib.Tactic
namespace ComplementPairs
noncomputable section

def ways (D B n r : ℕ) : ℝ :=
  if r ≤ n then (B.choose r:ℝ)*(D-B).choose (n-r) else 0

def draw (D B n r : ℕ) : ℝ := ways D B n r / D.choose n

lemma next_choose (b k : ℕ) :
    (b.choose (k+1):ℝ)*(k+1:ℝ) = (b.choose k:ℝ)*((b:ℝ)-k) := by
  by_cases h : k ≤ b
  · rw [← Nat.cast_sub h]
    exact_mod_cast Nat.choose_succ_right_eq b k
  · rw [Nat.choose_eq_zero_of_lt (show b < k+1 by omega),
      Nat.choose_eq_zero_of_lt (by omega : b < k)]
    simp

variable {D B n : ℕ}

lemma ways_miss (hb : B ≤ D) (r : ℕ) :
    ways D B (n+1) r * ((n:ℝ)+1-r) =
      ways D B n r * ((D:ℝ)-n-B+r) := by
  by_cases h : r ≤ n
  · simp only [ways,if_pos h,if_pos (show r ≤ n+1 by omega),
      show n+1-r=n-r+1 by omega]
    have hh := next_choose (D-B) (n-r)
    rw [Nat.cast_sub hb,Nat.cast_sub h] at hh
    linarith [congrArg (fun z : ℝ => (B.choose r:ℝ)*z) hh]
  · rw [ways,ways,if_neg h,zero_mul]
    split
    · have he : (n:ℝ)+1 = r := by exact_mod_cast (show n+1=r by omega)
      rw [he,sub_self,mul_zero]
    · simp

lemma ways_hit (r : ℕ) :
    ways D B (n+1) (r+1) * ((r:ℝ)+1) = ways D B n r * ((B:ℝ)-r) := by
  by_cases h : r ≤ n
  · simp only [ways, Nat.add_le_add_iff_right,h,↓reduceIte,Nat.add_sub_add_right]
    rw [mul_right_comm,next_choose,mul_right_comm]
  · simp [ways,h]

lemma draw_step (hb : B ≤ D) (hn : n < D) (r : ℕ) :
    ((D:ℝ)-n)*draw D B (n+1) r =
      ((D:ℝ)-n-B+r)*draw D B n r +
      if r = 0 then 0 else ((B:ℝ)-(r-1:ℕ))*draw D B n (r-1) := by
  have hp : 0 < (D.choose n:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn.le)
  have hq : 0 < (D.choose (n+1):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hh := next_choose D n
  have he : ((D:ℝ)-n)*draw D B (n+1) r =
      ways D B (n+1) r * ((n:ℝ)+1) / D.choose n := by
    unfold draw
    field_simp
    linarith [congrArg (fun z : ℝ => ways D B (n+1) r*z) hh]
  rw [he]
  have hm := ways_miss (n:=n) hb r
  cases r with
  | zero =>
    simp only [Nat.cast_zero,sub_zero,add_zero] at hm
    rw [hm,if_pos rfl,add_zero,Nat.cast_zero,add_zero,draw,← mul_div_assoc,mul_comm]
  | succ r =>
    rw [if_neg (by omega),Nat.succ_sub_one,draw,draw,← mul_div_assoc,
      ← mul_div_assoc,← add_div]
    rw [Nat.cast_succ] at hm ⊢
    congr 1
    linarith [ways_hit (D:=D) (B:=B) (n:=n) r]

end
end ComplementPairs
#print axioms ComplementPairs.draw_step
