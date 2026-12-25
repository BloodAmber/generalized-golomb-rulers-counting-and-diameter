import Counting.Complements.SignedReady

namespace SignedCover
open Matrix Finset
variable {R : Type} [CommRing R] {n : ℕ}

abbrev Evaluate (R : Type) := ∀ m, Square R m → R

def visit (b : Bool) (f : Evaluate R) (A : Square R (n+2)) (r : Fin (n+1)) : R :=
  let s := Iic r
  let S := older r
  let D := defer A r.succ S
  (f _ (waitCol D r.succ S) +
    ∑ i ∈ S, phase b ^ (r.succ.val+i.val) * A i r.succ *
      f _ (minor D i r.succ)) +
    ∑ j ∈ s, phase b ^ (r.succ.val+j.val) * A r.succ j.castSucc *
      (let B := minor A r.succ j.castSucc
       f _ (waitCol B r s) +
        ∑ i ∈ s, (phase b ^ (r.succ.val+i.val) * phase b) * A i.castSucc r.succ *
          f _ (minor B i r))

lemma visit_eq (b : Bool) (f : Evaluate R) (A : Square R (n+2)) (r : Fin (n+1))
    (ha : Ready (r.val+1) A) {k : ℕ} (hk : k+r.val = n)
    (hf : ∀ m (B : Square R m), k ≤ m → Ready (m-k) B → f m B = valueOf b B) :
    visit b f A r = valueOf b A := by
  rw [two_ports b A r (Iic r) (fun _ h => mem_Iic.mp h)]
  unfold visit
  dsimp only
  have h₂ : n+2-k = r.val+2 := by omega
  have h₁ : n+1-k = r.val+1 := by omega
  have h₀ : n-k = r.val := by omega
  congr 1
  · congr 1
    · exact hf _ _ (by omega) (by rw [h₂]; exact ha.wait)
    · refine sum_congr rfl fun i hi => congrArg (HMul.hMul _) ?_
      exact hf _ _ (by omega) (by rw [h₁]; exact ha.left hi)
  · refine sum_congr rfl fun j hj => congrArg (HMul.hMul _) ?_
    congr 1
    · exact hf _ _ (by omega) (by rw [h₁]; exact ha.right hj)
    · refine sum_congr rfl fun i hi => congrArg (HMul.hMul _) ?_
      exact hf _ _ (by omega) (by rw [h₀]; exact ha.both hi hj)

/-- k counts the future vertices. With no future vertices the only
successful state has no unmatched ports. -/
def run (b : Bool) : ℕ → Evaluate R
  | 0, m, _ => if m = 0 then 1 else 0
  | _+1, 0, _ => 0
  | k+1, 1, A => run b k 1 A
  | k+1, n+2, A =>
    if h : k ≤ n then visit b (run b k) A ⟨n-k,by omega⟩
    else run b k _ A

lemma Ready.first {A : Square R n} (h : Ready 0 A) : Ready 1 A := by
  intro i j hij
  exact h i j (.inr (by omega))

theorem run_eq (b : Bool) (k m : ℕ) (A : Square R m) (hk : k ≤ m)
    (h : Ready (m-k) A) : run b k m A = valueOf b A := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => cases b <;> simp [run,valueOf,permanent_isEmpty]
    | succ n =>
      have he : A = 0 := by
        ext i j
        exact h i j (.inl ⟨i.isLt,j.isLt⟩)
      subst A
      cases b <;> simp [run,valueOf]
  | succ k ih =>
    match m with
    | 0 => omega
    | 1 =>
      rw [run]
      have e : k = 0 := by omega
      subst k
      exact ih _ _ (by omega) h.first
    | n+2 =>
      rw [run]
      split
      · apply visit_eq _ _ _ _ _ (k:=k) _ ih
        · simp only
          rwa [show n-k+1 = n+2-(k+1) by omega]
        · simp only; omega
      · apply ih _ _ (by omega)
        rw [show n+2-k = 1 by omega]
        rw [show n+2-(k+1) = 0 by omega] at h
        exact h.first

theorem loopless (b : Bool) (A : Square R n) (h : ∀ i, A i i = 0) :
    run b n n A = valueOf b A := by
  apply run_eq _ _ _ _ le_rfl
  intro i j hij
  have e : i = j := Fin.ext (by omega)
  rw [e,h]

end SignedCover
#print axioms SignedCover.run_eq
#print axioms SignedCover.loopless
