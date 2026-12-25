import Counting.Complements.RunPoly

namespace ComplementPairs.Stage
noncomputable section

def drawAll (i B D : ℕ) : ℕ → Test → Test
  | 0, F => F
  | n+1, F => drawAll i B D n (step i i B (D-n) F)

lemma draw_first (i B D n : ℕ) (F : Test) :
    drawAll i B D (n+1) F = step i i B D (drawAll i B (D-1) n F) := by
  induction n generalizing F with
  | zero => simp [drawAll]
  | succ n ih =>
    rw [drawAll,ih,drawAll,show D-1-n=D-(n+1) by omega]

lemma slot_mix {B D p q a b c d : ℕ} (hb : b+p+d=B) (hc : c+q+d=B)
    (hs : a+b+c+d=D) (i : ℕ) (F : Test) :
    step i i B D F p q d =
      (a*F p q d + b*F (p+1) q d + c*F p (q+1) d + d*F (p+1) (q+1) (d-1)) / D := by
  have h1 := congrArg (Nat.cast (R:=ℝ)) hb
  have h2 := congrArg (Nat.cast (R:=ℝ)) hc
  have h3 := congrArg (Nat.cast (R:=ℝ)) hs
  push_cast at h1 h2 h3
  simp only [step,act,if_true,Bool.toNat_false,Bool.toNat_true,zero_mul,mul_zero,
    one_mul,Nat.sub_zero,Nat.add_zero]
  congr 1
  linear_combination (F p q d - F (p+1) q d)*h1 +
    (F p q d - F p (q+1) d)*h2 - F p q d*h3

lemma weighted_slot {u v : ℝ} {a b c d D n p q : ℕ} (hd : 0 < D) :
    ((a:ℝ)*(u^p*v^q*slotCoeff u v (a-1) b c d n / (D-1).choose n) +
      b*(u^(p+1)*v^q*slotCoeff u v a (b-1) c d n / (D-1).choose n) +
      c*(u^p*v^(q+1)*slotCoeff u v a b (c-1) d n / (D-1).choose n) +
      d*(u^(p+1)*v^(q+1)*slotCoeff u v a b c (d-1) n / (D-1).choose n)) / D =
      u^p*v^q*slotCoeff u v a b c d (n+1)/D.choose (n+1) := by
  have h := Nat.succ_mul_choose_eq (D-1) n
  rw [show (D-1).succ = D by omega] at h
  have he := congrArg (Nat.cast (R:=ℝ)) h
  push_cast at he
  simp only [← mul_div_assoc,← add_div,div_div,mul_comm ((D-1).choose n:ℝ) (D:ℝ),he]
  rw [← mul_div_mul_right (u^p*v^q*slotCoeff u v a b c d (n+1))
    (D.choose (n+1):ℝ) (by positivity : (n:ℝ)+1 ≠ 0)]
  congr 1
  simp only [pow_succ]
  linear_combination -u^p*v^q * slot_step u v a b c d n

theorem draw_coeff (i B : ℕ) (u v : ℝ) (n : ℕ) {D p q a b c d : ℕ}
    (hn : n ≤ D) (hb : b+p+d=B) (hc : c+q+d=B) (hs : a+b+c+d=D) :
    drawAll i B D n (fun x y _ => u^x*v^y) p q d =
      u^p*v^q*slotCoeff u v a b c d n / D.choose n := by
  induction n generalizing D p q a b c d with
  | zero => simp [drawAll,slot_zero]
  | succ n ih =>
    rw [draw_first,slot_mix hb hc hs]
    apply Eq.trans _ (weighted_slot (by omega : 0 < D))
    congr 1
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
    · by_cases h : a = 0
      · simp [h]
      rw [ih (a:=a-1) (b:=b) (c:=c) (by omega) hb hc (by omega)]
    · by_cases h : b = 0
      · simp [h]
      rw [ih (a:=a) (b:=b-1) (c:=c) (by omega) (by omega) hc (by omega)]
    · by_cases h : c = 0
      · simp [h]
      rw [ih (a:=a) (b:=b) (c:=c-1) (by omega) hb (by omega) (by omega)]
    · by_cases h : d = 0
      · simp [h]
      rw [ih (a:=a) (b:=b) (c:=c) (by omega) (by omega) (by omega) (by omega)]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.draw_first
#print axioms ComplementPairs.Stage.slot_mix
#print axioms ComplementPairs.Stage.weighted_slot
#print axioms ComplementPairs.Stage.draw_coeff
