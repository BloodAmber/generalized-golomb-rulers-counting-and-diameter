import Counting.Complements.StageLaw

namespace ComplementPairs.Stage

def runs (R B r : ℕ) : ℕ :=
  if B = 0 then (if r = 0 then 1 else 0)
  else if r = 0 then 0
  else R.choose r * (B - 1).choose (r - 1)

lemma runs_support {R B r : ℕ} (h : runs R B r ≠ 0) : r ≤ R ∧ r ≤ B := by
  unfold runs at h
  split_ifs at h with hB hr
  · subst hr; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · exact absurd rfl h
  · exact absurd rfl h
  · have hR : R.choose r ≠ 0 := left_ne_zero_of_mul h
    have hB' : (B - 1).choose (r - 1) ≠ 0 := right_ne_zero_of_mul h
    constructor
    · by_contra hlt
      exact hR (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt))
    · have hle : r - 1 ≤ B - 1 := by
        by_contra hlt
        exact hB' (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt))
      omega

theorem runs_step (R B r : ℕ) :
    (B + 1) * runs R (B + 1) (r + 1) =
      (B + (r + 1)) * runs R B (r + 1) + (R - r) * runs R B r := by
  cases B with
  | zero =>
    cases r with
    | zero =>
      simp [runs]
    | succ k =>
      simp [runs]
  | succ b =>
    cases r with
    | zero =>
      simp [runs]
    | succ k =>
      simp only [runs, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hR : R.choose (k + 1) * (R - (k + 1)) = R.choose (k + 2) * (k + 2) :=
        (Nat.choose_succ_right_eq R (k + 1)).symm
      have hsub : (R - (k + 1)) * (R.choose (k + 1) * b.choose k) =
          R.choose (k + 2) * ((k + 2) * b.choose k) := by
        calc
          (R - (k + 1)) * (R.choose (k + 1) * b.choose k)
              = (R.choose (k + 1) * (R - (k + 1))) * b.choose k := by ring
          _ = (R.choose (k + 2) * (k + 2)) * b.choose k := by rw [hR]
          _ = R.choose (k + 2) * ((k + 2) * b.choose k) := by ring
      have hb : (b + 2) * (b + 1).choose (k + 1) =
          (b + 1 + (k + 2)) * b.choose (k + 1) + (k + 2) * b.choose k := by
        by_cases hbk : b < k
        · have h1 : (b + 1).choose (k + 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          have h2 : b.choose (k + 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          have h3 : b.choose k = 0 :=
            Nat.choose_eq_zero_of_lt hbk
          simp [h1, h2, h3]
        · have hkb : k ≤ b := Nat.le_of_not_lt hbk
          have hpas : (b + 1).choose (k + 1) = b.choose k + b.choose (k + 1) :=
            Nat.choose_succ_succ b k
          have habs : b.choose k * (b - k) = b.choose (k + 1) * (k + 1) :=
            (Nat.choose_succ_right_eq b k).symm
          have hadd : b + 2 = (b - k) + (k + 2) := by omega
          calc
            (b + 2) * (b + 1).choose (k + 1)
                = (b + 2) * (b.choose k + b.choose (k + 1)) := by rw [hpas]
            _ = (b + 2) * b.choose k + (b + 2) * b.choose (k + 1) := by rw [mul_add]
            _ = ((b - k) + (k + 2)) * b.choose k + (b + 2) * b.choose (k + 1) := by
                  rw [← hadd]
            _ = b.choose k * (b - k) + (k + 2) * b.choose k + (b + 2) * b.choose (k + 1) := by
                  ring
            _ = b.choose (k + 1) * (k + 1) + (k + 2) * b.choose k + (b + 2) * b.choose (k + 1) := by
                  rw [habs]
            _ = (b + 1 + (k + 2)) * b.choose (k + 1) + (k + 2) * b.choose k := by
                  ring
      calc
        (b + 1 + 1) * (R.choose (k + 2) * (b + 1).choose (k + 1))
            = R.choose (k + 2) * ((b + 2) * (b + 1).choose (k + 1)) := by ring
        _ = R.choose (k + 2) * ((b + 1 + (k + 2)) * b.choose (k + 1) + (k + 2) * b.choose k) := by
              rw [hb]
        _ = (b + 1 + (k + 2)) * (R.choose (k + 2) * b.choose (k + 1)) +
              R.choose (k + 2) * ((k + 2) * b.choose k) := by ring
        _ = (b + 1 + (k + 2)) * (R.choose (k + 2) * b.choose (k + 1)) +
              (R - (k + 1)) * (R.choose (k + 1) * b.choose k) := by rw [hsub]

end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.runs_step
#print axioms ComplementPairs.Stage.runs_support
