import Counting.Complements.MaskLaw

namespace Orientation
open Finset
noncomputable section

/-- Each profile can have a different active alphabet and different decorations. -/
structure Join where
  V : Type
  X : Type
  Y : Type
  [fv : Fintype V]
  [fx : Fintype X]
  [fy : Fintype Y]
  [dv : DecidableEq V]
  s : V → Bool
  r : V
  root : s r = false
  A : X → Table V
  B : Y → Table V
  ok : ∀ x y, Admissible r (assemble s (A x) (B y))

attribute [instance] Join.fv Join.fx Join.fy Join.dv

def Join.total (p : Join) (u : p.X → ℝ) (v : p.Y → ℝ) : ℝ :=
  ∑ x, ∑ y, (Nat.card (inventory p.r (assemble p.s (p.A x) (p.B y))) : ℝ) * (u x * v y)

theorem join_rank {D I J : Type} [Fintype D] [Fintype I] [Fintype J]
    (p : D → Join) (u : ∀ d, I → (p d).X → ℝ) (v : ∀ d, J → (p d).Y → ℝ)
    (b : ℕ) (hb : ∀ d, Fintype.card (p d).V ≤ b+1) :
    (Matrix.of fun i j => ∑ d, (p d).total (u d i) (v d j)).rank ≤
      Fintype.card D * 2^b := by
  classical
  have h := fun d => joint_tests (p d).root (p d).A (p d).B (p d).ok
  choose f g he using fun d => (h d).2
  let C := Σ d, ↥(cuts (p d).s (p d).r)
  let P : Matrix I C ℝ := Matrix.of fun i t =>
    ∑ x, f t.1 t.2.val x * u t.1 i x
  let Q : Matrix C J ℝ := Matrix.of fun t j =>
    ∑ y, g t.1 t.2.val y * v t.1 j y
  have eq : (Matrix.of fun i j => ∑ d, (p d).total (u d i) (v d j)) = P * Q := by
    ext i j
    rw [Matrix.of_apply,Matrix.mul_apply,Fintype.sum_sigma]
    apply sum_congr rfl
    intro d _
    unfold Join.total
    rw [he d]
    exact Finset.sum_subtype _ (fun _ => Iff.rfl) _
  rw [eq]
  refine (Matrix.rank_mul_le_left P Q).trans (P.rank_le_card_width.trans ?_)
  rw [Fintype.card_sigma,← card_univ,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d _
  rw [Fintype.card_coe]
  refine (h d).1.trans ?_
  have hd := hb d
  cases e : Fintype.card (p d).V - 1 with
  | zero => exact by cases (chosen (p d).s).card <;> simp [Nat.one_le_two_pow]
  | succ n =>
    exact (Nat.choose_succ_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) (by omega))

/-- Two endpoint margins and the internal high-high contribution to the last row. -/
abbrev Profile (h m : ℕ) := Fin (3*(h+1)) → Fin (m+1)

theorem profile_rank {h m : ℕ} {I J : Type} [Fintype I] [Fintype J]
    (p : Profile h m → Join) (u : ∀ d, I → (p d).X → ℝ) (v : ∀ d, J → (p d).Y → ℝ)
    (hb : ∀ d, Fintype.card (p d).V ≤ 2*(h+1)+1) :
    (Matrix.of fun i j => ∑ d, (p d).total (u d i) (v d j)).rank ≤
      (m+1)^(3*(h+1)) * 2^(2*(h+1)) := by
  simpa only [Profile,Fintype.card_fun,Fintype.card_fin] using join_rank p u v _ hb

end
end Orientation
#print axioms Orientation.join_rank
#print axioms Orientation.profile_rank
