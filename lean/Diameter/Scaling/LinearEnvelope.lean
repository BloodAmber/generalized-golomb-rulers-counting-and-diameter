import Diameter.Scaling.Scaling

noncomputable section
open Finset
namespace RulerScaling

/-- A comparison at a single cut. No order between consecutive weights is assumed. -/
def Envelope (b : ℕ → ℝ) (l : ℕ) (η D : ℝ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → j ≤ l → b j ≤ (1+η)*D*j) ∧
  (∀ j : ℕ, l ≤ j → (1-η)*D*j ≤ b j)

lemma linear_prefix (n : ℕ) :
    prefixSum (fun j => (j:ℝ)) n = (n:ℝ)*(n+1)/2 := by
  induction n with
  | zero => simp [prefixSum_zero]
  | succ n ih => rw [prefixSum_succ,ih,Nat.cast_succ]; ring

lemma envelope_lower {k l : ℕ} {b : ℕ → ℝ} {η D : ℝ}
    (hk : 1 ≤ k) (hkl : k ≤ l) (hη : 0 ≤ η) (hD : 0 ≤ D)
    (h : Envelope b l η D) :
    (1-2*η)*D*k*l ≤ excess (k+l) b k := by
  have hl : 1 ≤ l := hk.trans hkl
  let u : ℕ → ℝ := fun j => j
  have hh : (1-η)*D * (prefixSum u (k+l-1)-prefixSum u (l-1)) ≤
      prefixSum b (k+l-1)-prefixSum b (l-1) := by
    rw [← prefixSum_eq_sum_sub u (by omega : l-1 ≤ k+l-1),
      ← prefixSum_eq_sum_sub b (by omega : l-1 ≤ k+l-1),mul_sum]
    exact sum_le_sum fun j hj => h.2 j (by have := (mem_Icc.mp hj).1; omega)
  have hs : prefixSum b (k-1) ≤ (1+η)*D*prefixSum u (k-1) := by
    unfold prefixSum
    rw [mul_sum]
    exact sum_le_sum fun j hj => h.1 j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
  unfold u at hh hs
  rw [linear_prefix,linear_prefix,Nat.cast_sub (by omega),Nat.cast_sub hl] at hh
  rw [linear_prefix,Nat.cast_sub hk] at hs
  push_cast at hh hs
  rw [excess,totalMass,show k+l-k = l by omega]
  have he : (0:ℝ) ≤ η*D*k*((l:ℝ)-k+1) := by
    have : (k:ℝ) ≤ l := by exact_mod_cast hkl
    exact mul_nonneg (by positivity) (by linarith)
  linarith only [he,hh,hs]

lemma mirrored_lower {i j : ℕ} {b : ℕ → ℝ} {η D : ℝ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hη : 0 ≤ η) (hD : 0 ≤ D)
    (h : Envelope b (max i j) η D) :
    (1-2*η)*D*i*j ≤ excess (i+j) b i := by
  rcases le_total i j with he|he
  · rw [max_eq_right he] at h
    exact envelope_lower hi he hη hD h
  rw [max_eq_left he] at h
  rw [← excess_symm (i+j) b hi (by omega),show i+j-i = j by omega,
      Nat.add_comm i j,mul_right_comm]
  exact envelope_lower hj he hη hD h

#print axioms mirrored_lower
end RulerScaling
