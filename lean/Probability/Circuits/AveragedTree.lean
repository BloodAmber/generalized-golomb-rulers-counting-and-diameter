import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

noncomputable section
open Classical Finset Matrix
namespace AveragedTree

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- Average over a rectangle of centered perturbations. The selected rows
are exchangeable. No independence among entries or rows is assumed. -/
theorem average_det (A : ι → ι → ℝ) (X : Ω → ι → ι → ℝ) (rows : Set ι)
    (center : ∀ i, ∑ ω, X ω i = 0)
    (zero : ∀ ω i, i ∉ rows → X ω i = 0)
    (swap : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j → ∃ e : Equiv.Perm Ω,
      ∀ ω, X (e ω) = X ω ∘ Equiv.swap i j) :
    (∑ ω, (Matrix.of (X ω + A)).det) = Fintype.card Ω * (Matrix.of A).det := by
  let F := (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
  let M := F.toMultilinearMap
  change (∑ ω, M (X ω + A)) = Fintype.card Ω * M A
  simp_rw [M.map_add_univ]
  rw [sum_comm, sum_eq_single (∅ : Finset ι)]
  · simp
  · intro s _ hs
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    by_cases sub : ∀ j ∈ s, j ∈ rows
    · by_cases other : ∃ j ∈ s, i ≠ j
      · obtain ⟨j,hj,hij⟩ := other
        obtain ⟨e,he⟩ := swap i (sub i hi) j (sub j hj) hij
        have pair (ω) : M (s.piecewise (X (e ω)) A) = - M (s.piecewise (X ω) A) := by
          have hd : s.piecewise (X (e ω)) A = s.piecewise (X ω) A ∘ Equiv.swap i j := by
            rw [he]
            funext k
            by_cases hki : k = i
            · subst k; simp [hi,hj]
            by_cases hkj : k = j
            · subst k; simp [hi,hj]
            simp [Finset.piecewise,Equiv.swap_apply_of_ne_of_ne hki hkj]
          rw [hd]
          exact F.map_swap _ hij
        have h := Equiv.sum_comp e (fun ω => M (s.piecewise (X ω) A))
        simp only [pair, sum_neg_distrib] at h
        linarith
      · have hh (ω) : s.piecewise (X ω) A = Function.update A i (X ω i) := by
          funext k
          by_cases hk : k = i
          · subst k; simp [hi]
          have hn : k ∉ s := fun h => other ⟨k,h,Ne.symm hk⟩
          simp [hn,hk]
        simp_rw [hh]
        change (∑ ω, M.toLinearMap A i (X ω i)) = 0
        rw [← map_sum,center,map_zero]
    · push_neg at sub
      obtain ⟨j,hj,hout⟩ := sub
      apply sum_eq_zero
      intro ω _
      exact M.map_coord_zero j (by simp [hj,zero ω j hout])
  · simp

#print axioms average_det

variable {R C : Type} [Fintype R] [Fintype C]

abbrev Pairing (R C : Type) := Equiv.Perm (R × C)

def changeRow (F : C → ι → ℝ) (p : Pairing R C) (i : R) :=
  ∑ k : C, (F k - F (p (i,k)).2)

def exchange (e : Equiv.Perm R) : Equiv.Perm (Pairing R C) where
  toFun p := (Equiv.prodCongr e (Equiv.refl C)).trans p
  invFun p := (Equiv.prodCongr e.symm (Equiv.refl C)).trans p
  left_inv p := by ext ⟨i,j⟩ <;> simp
  right_inv p := by ext ⟨i,j⟩ <;> simp

omit [Fintype ι] [DecidableEq ι] in
lemma centered (F : C → ι → ℝ) (i : R) :
    ∑ p : Pairing R C, changeRow F p i = 0 := by
  have zero (p : Pairing R C) : ∑ j, changeRow F p j = 0 := by
    unfold changeRow
    rw [← Fintype.sum_prod_type',sum_sub_distrib,
      Equiv.sum_comp p (fun z => F z.2), sub_self]
  have eq (j : R) : (∑ p : Pairing R C, changeRow F p j) =
      ∑ p : Pairing R C, changeRow F p i := by
    rw [← Equiv.sum_comp (exchange (Equiv.swap j i)) (fun p => changeRow F p j)]
    simp [changeRow,exchange]
  have hh : ∑ j : R, ∑ p : Pairing R C, changeRow F p j = 0 := by
    rw [sum_comm]
    exact sum_eq_zero (fun p _ => zero p)
  rw [sum_congr rfl (fun j _ => eq j),sum_const,card_univ] at hh
  haveI : Nonempty R := ⟨i⟩
  funext k
  have e := congrFun hh k
  simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast (Fintype.card_pos (α:=R)).ne')

#print axioms centered

/-- The map row may omit rows such as the deleted root. F supplies
the column vectors restricted to the surviving coordinates. -/
def delta (row : ι → Option R) (F : C → ι → ℝ) (p : Pairing R C) (i : ι) : ι → ℝ :=
  match row i with
  | none => 0
  | some a => changeRow F p a

theorem rectangle_average (A : ι → ι → ℝ) (row : ι → Option R)
    (inj : ∀ i j a, row i = some a → row j = some a → i = j) (F : C → ι → ℝ) :
    (∑ p : Pairing R C, (Matrix.of (delta row F p + A)).det) =
      Fintype.card (Pairing R C) * (Matrix.of A).det := by
  refine average_det A _ {i | ∃ a, row i = some a} ?_ ?_ ?_
  · intro i
    cases e : row i with
    | none => simp [delta,e]
    | some a => simpa only [delta,e] using centered F a
  · intro p i hi
    cases e : row i with
    | none => simp [delta,e]
    | some a => exact False.elim (hi ⟨a,e⟩)
  · rintro i ⟨a,ha⟩ j ⟨b,hb⟩ hij
    refine ⟨exchange (Equiv.swap a b),fun p => ?_⟩
    funext k
    by_cases hki : k = i
    · subst k; simp [delta,ha,hb,changeRow,exchange]
    by_cases hkj : k = j
    · subst k; simp [delta,ha,hb,changeRow,exchange]
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hki hkj]
    cases e : row k with
    | none => simp [delta,e]
    | some c =>
      have ca : c ≠ a := fun h => hki (inj k i a (h ▸ e) ha)
      have cb : c ≠ b := fun h => hkj (inj k j b (h ▸ e) hb)
      simp [delta,e,changeRow,exchange,Equiv.swap_apply_of_ne_of_ne ca cb]

#print axioms rectangle_average

section
variable {β : Type} [Fintype β]
variable {Λ : β → Type} [∀ i, Fintype (Λ i)] [∀ i, Nonempty (Λ i)]

def replaceOne (i : β) : Equiv.Perm (((j : β) → Λ j) × Λ i) :=
  let f : (((j : β) → Λ j) × Λ i) → (((j : β) → Λ j) × Λ i) :=
    fun p => (Function.update p.1 i p.2,p.1 i)
  have hf : Function.Involutive f := by intro p; simp [f]
  ⟨f,f,hf,hf⟩

theorem block_average
    (A : ι → ι → ℝ) (X : (i : β) → Λ i → ι → ι → ℝ)
    (h : ∀ i (B : ι → ι → ℝ), (∑ p, (Matrix.of (X i p + B)).det) =
      Fintype.card (Λ i) * (Matrix.of B).det) (s : Finset β) :
    (∑ p : (i : β) → Λ i, (Matrix.of ((∑ i ∈ s, X i (p i)) + A)).det) =
      Fintype.card ((i : β) → Λ i) * (Matrix.of A).det := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let f (p : (i : β) → Λ i) := (Matrix.of ((∑ j ∈ insert i s, X j (p j)) + A)).det
    have step (p : (i : β) → Λ i) (w : Λ i) :
        f ((replaceOne i (p,w)).1) =
          (Matrix.of (X i w + ((∑ j ∈ s, X j (p j)) + A))).det := by
      change f (Function.update p i w) = _
      have ee : (∑ j ∈ s, X j (Function.update p i w j)) = ∑ j ∈ s, X j (p j) :=
        sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      unfold f
      rw [sum_insert hi,Function.update_self,ee,add_assoc]
    have eq := Equiv.sum_comp (replaceOne (Λ:=Λ) i)
      (fun z : ((i : β) → Λ i) × Λ i => f z.1)
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
    simp only [step,h,sum_const,card_univ,nsmul_eq_mul,← mul_sum,ih] at eq
    exact mul_left_cancel₀ (by exact_mod_cast (Fintype.card_pos (α:=Λ i)).ne' :
      (Fintype.card (Λ i) : ℝ) ≠ 0) eq.symm

#print axioms block_average
end

theorem rectangles_average {β : Type} [Fintype β] {S T : β → Type}
    [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
    (A : ι → ι → ℝ) (row : (i : β) → ι → Option (S i))
    (inj : ∀ u i j a, row u i = some a → row u j = some a → i = j)
    (F : (i : β) → T i → ι → ℝ) :
    (∑ p : (i : β) → Pairing (S i) (T i),
      (Matrix.of ((∑ i, delta (row i) (F i) (p i)) + A)).det) =
      Fintype.card ((i : β) → Pairing (S i) (T i)) * (Matrix.of A).det :=
  block_average A (fun i => delta (row i) (F i))
    (fun i B => rectangle_average B (row i) (inj i) (F i)) univ

#print axioms rectangles_average
end AveragedTree
