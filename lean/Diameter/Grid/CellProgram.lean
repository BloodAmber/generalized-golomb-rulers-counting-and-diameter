import Diameter.Construction.CellTransfer

noncomputable section
namespace RulerGrid
open Finset Real Classical
variable {h W m : ℕ} {A : Finset ℕ} {c p : ℝ}

def patterns (W : ℕ) := (range W).powerset.filter fun P => spaced P 2

def total (W : ℕ) (w : Finset ℕ → ℝ) (v : Finset ℕ → ℝ) :=
  ∑ P ∈ patterns W, w P * v P

def feasible (W : ℕ) (p M : ℝ) (w : Finset ℕ → ℝ) :=
  (∀ P ∈ patterns W, 0 ≤ w P) ∧
  ∀ k : ℕ, 0 < k → total W w (fun P => (pairs P k:ℝ)) ≤ M*(k:ℝ)^p

def weights (A : Finset ℕ) (h W m : ℕ) (P : Finset ℕ) :=
  (∑ s ∈ range h, ∑ b ∈ range m,
    if block (snapped A h s) W b = P then (1:ℝ) else 0) / h

lemma total_weights (hh : 0 < h) (A : Finset ℕ) (W m : ℕ) (v : Finset ℕ → ℝ) :
    total W (weights A h W m) v =
      (∑ s ∈ range h, ∑ b ∈ range m, v (block (snapped A h s) W b)) / h := by
  simp only [total,weights,div_mul_eq_mul_div,← sum_div,sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have hx : block (snapped A h s) W b ∈ patterns W :=
    mem_filter.mpr ⟨mem_powerset.mpr (block_sub _ _ _),
      block_spaced (thin_cell_spaced hh A s) W b⟩
  rw [sum_eq_single_of_mem _ hx]
  · simp
  · intro P _ hp
    simp [Ne.symm hp]

theorem grid_program (hh : 0 < h) (hw : 0 < W) (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : 0 ≤ c)
    (ha : ∀ x ∈ A, x+h ≤ m*W*h)
    (hf : ∀ d ≥ h, (pairs A d:ℝ) ≤ c*(d:ℝ)^p) :
    ∃ w, feasible W p (c*h*(h:ℝ)^p) w ∧
      total W w (fun _ => 1) = m ∧ total W w (fun P => (P.card:ℝ)) = (thin A (2*h)).card := by
  refine ⟨weights A h W m,⟨?_,?_⟩,?_,?_⟩
  · intro P _
    refine div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_) (by positivity)
    split <;> norm_num
  · intro k _
    rw [total_weights hh,div_le_iff₀ (by positivity)]
    have hb := sum_le_sum (s:=range h) (fun s hs =>
      block_pairs (snapped_sub hh ha hs) hw k)
    refine (hb.trans (transfer hh hp hp' hc hf k)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    ring
  · rw [total_weights hh]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
    field_simp
  · rw [total_weights hh]
    have hb (s) (hs : s ∈ range h) :
        ∑ b ∈ range m, ((block (snapped A h s) W b).card:ℝ) = (thin A (2*h)).card := by
      exact_mod_cast (block_total (snapped_sub hh ha hs) hw).trans (snapped_card hh A s)
    rw [sum_congr rfl hb,sum_const,card_range,nsmul_eq_mul]
    field_simp

theorem dual_bound {M b : ℝ} {w : Finset ℕ → ℝ} {q : ℕ → ℝ}
    (hf : feasible W p M w) (hq : ∀ k ∈ Ico 1 W, 0 ≤ q k)
    (hb : ∀ P ∈ patterns W, (P.card:ℝ) ≤ b + ∑ k ∈ Ico 1 W, q k*(pairs P k:ℝ)) :
    total W w (fun P => (P.card:ℝ)) ≤
      b*total W w (fun _ => 1) + M*∑ k ∈ Ico 1 W, q k*(k:ℝ)^p := by
  apply (sum_le_sum (fun P hP => mul_le_mul_of_nonneg_left (hb P hP) (hf.1 P hP))).trans
  simp only [mul_add,sum_add_distrib,total,mul_one,← sum_mul]
  rw [mul_comm _ b]
  apply add_le_add_left
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro k hk
  have hh := mul_le_mul_of_nonneg_left (hf.2 k (mem_Ico.mp hk).1) (hq k hk)
  rw [total,mul_sum] at hh
  convert hh using 1
  · apply sum_congr rfl; intros; ring
  · ring

end RulerGrid
#print axioms RulerGrid.grid_program
#print axioms RulerGrid.dual_bound
