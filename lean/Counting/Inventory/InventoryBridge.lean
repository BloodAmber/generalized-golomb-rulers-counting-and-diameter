import Probability.Concentration.WordMass
import Diameter.Scaling.Scaling
import Counting.Inventory.Inventory
import Counting.Inventory.InventoryCount

open Finset RulerScaling InventoryCount
namespace InventoryBridge
noncomputable section

variable {n : ℕ} {b : ℕ → ℕ}
local notation "B" => (fun i => (b i : ℝ))
local notation "H" => tailMass (n+1) B

theorem gap_cast {i : ℕ} (h : 0 < excess (n+1) B i) :
    (gapCount b n i : ℝ) = excess (n+1) B i := by
  simp only [excess, totalMass, RulerScaling.prefixSum, Nat.add_sub_cancel,
    show n+1-i-1 = n-i by omega] at h ⊢
  have e : (∑ j ∈ Icc 1 (i-1), b j) + (∑ j ∈ Icc 1 (n-i), b j) ≤
      ∑ j ∈ Icc 1 n, b j := by
    exact_mod_cast (show (∑ j ∈ Icc 1 (i-1), (b j : ℝ)) +
      (∑ j ∈ Icc 1 (n-i), (b j : ℝ)) ≤ ∑ j ∈ Icc 1 n, (b j : ℝ) by linarith)
  unfold gapCount
  rw [Nat.sub_sub, Nat.cast_sub e, Nat.cast_add, sub_add_eq_sub_sub]
  simp

theorem normalized_count (hn : 1 ≤ n)
    (hG : ∀ i, 1 ≤ i → i ≤ n → 0 < excess (n+1) B i)
    (hGb : ∀ i, 1 ≤ i → i < n → B i < excess (n+1) B i) :
    1 ≤ (∏ i ∈ Icc 1 n, ((gapCount b n i : ℝ)+1)) *
       ((Adjacency.validWords (n+1) (Adjacency.inventoryList b n)).length : ℝ) *
       (∏ i ∈ Icc 1 n, ((b i : ℝ) / (H i)^2)^b i) := by
  have ht : 2 ≤ n+1 := by omega
  have hp : ∀ i ∈ Icc 1 n, 0 < H i := fun i hi =>
    tailMass_pos ht hG hGb (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have hf : ∀ i ∈ Icc 1 n, (gapCount b n i : ℝ) = H i * H (n+1-i) := by
    intro i hi
    obtain ⟨a,c⟩ := mem_Icc.mp hi
    rw [gap_cast (hG i a c), tailMass_mul_symm ht hG hGb a c]
  have hd : ∀ i ∈ Icc 1 n, (b i : ℝ) = H i * (H (n+1-i) - H (n-i)) := by
    intro i hi
    obtain ⟨a,c⟩ := mem_Icc.mp hi
    have ha := tailMass_increment ht hG hGb (i := n+1-i) (by omega) (by omega)
    rw [show n+1-i-1 = n-i by omega, show n+1-(n+1-i) = i by omega] at ha
    rw [ha, mul_comm, letterMass_mul_tailMass ht hG hGb a c]
  have hb : ∀ i ∈ Icc 1 n, b i ≤ gapCount b n i := by
    intro i hi
    have h0 : 0 ≤ H (n-i) := by
      by_cases he : n-i = 0
      · rw [he, tailMass_zero]
      · exact (hp _ (mem_Icc.mpr ⟨by omega, by omega⟩)).le
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [hd i hi, hf i hi]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ h0) (hp i hi).le
  refine (Inventory.inventory_bound n _ b _ hb hf (tailMass_zero _ _) hp hd).trans ?_
  have hc : (∏ i ∈ Icc 1 n, ((gapCount b n i).choose (b i) : ℝ)) ≤
      ((Adjacency.validWords (n+1) (Adjacency.inventoryList b n)).length : ℝ) := by
    exact_mod_cast prod_choose_le_validWords_length b n
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
    (prod_nonneg fun _ _ => by positivity)) (prod_nonneg fun _ _ => by positivity)

#print axioms normalized_count

local notation "A" => scaleFactor (n+1) B
local notation "M" => totalMass (n+1) B
local notation "W" => Adjacency.validWords (n+1) (Adjacency.inventoryList b n)

theorem endpoint (hn : 1 ≤ n)
    (hG : ∀ i, 1 ≤ i → i ≤ n → 0 < excess (n+1) B i)
    (hGb : ∀ i, 1 ≤ i → i < n → B i < excess (n+1) B i)
    {i : ℕ} (hi : i ∈ Icc 1 n) : 1 ≤ A * H i := by
  obtain ⟨a,c⟩ := mem_Icc.mp hi
  have ht : 2 ≤ n+1 := by omega
  have e := gap_cast (hG i a c)
  have g : 0 < gapCount b n i := Nat.cast_pos (α := ℝ) |>.mp (e.symm ▸ hG i a c)
  have u : (1 : ℝ) ≤ (gapCount b n i : ℝ) := by exact_mod_cast g
  rw [e] at u
  have ha := scaleFactor_pos ht hG hGb
  have h := normProfile_ge_excess_div_A_sq ht (fun _ _ _ => Nat.cast_nonneg _) hG hGb a c
  exact u.trans (by
    rw [tailMass, ← mul_assoc, ← sq, mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos ha)).mp h)

theorem mass_to_fraction (hn : 1 ≤ n)
    (hG : ∀ i, 1 ≤ i → i ≤ n → 0 < excess (n+1) B i)
    (hGb : ∀ i, 1 ≤ i → i < n → B i < excess (n+1) B i)
    (P : List ℕ → ℝ)
    (hw : ∀ w ∈ W, ∃ i ∈ Icc 1 n, ∃ j ∈ Icc 1 n,
      P w = H i * H j / M * ∏ k ∈ Icc 1 n, ((b k : ℝ) / (H k)^2)^b k)
    (E : List (List ℕ)) (hE : ∀ w ∈ E, w ∈ W) :
    (E.length : ℝ) ≤ (W).length * (∏ i ∈ Icc 1 n, ((gapCount b n i : ℝ)+1)) *
        A^2 * M * (E.map P).sum := by
  have hm : 0 < M := by
    have hu := hG 1 le_rfl hn
    unfold excess at hu
    have hnn (j : ℕ) : 0 ≤ RulerScaling.prefixSum B j :=
      sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    exact lt_of_lt_of_le hu ((sub_le_self _ (hnn _)).trans (sub_le_self _ (hnn _)))
  let C := (∏ i ∈ Icc 1 n, ((gapCount b n i : ℝ)+1))
  have hc : 0 ≤ C := prod_nonneg (fun _ _ => by positivity)
  have single (w) (he : w ∈ W) : 1 ≤ ((W).length : ℝ) * C * A^2 * M * P w := by
    obtain ⟨i,hi,j,hj,hp⟩ := hw w he
    rw [hp, ← mul_assoc, mul_assoc _ M, mul_div_cancel₀ _ hm.ne']
    have ep := one_le_mul_of_one_le_of_one_le (endpoint hn hG hGb hi) (endpoint hn hG hGb hj)
    rw [mul_mul_mul_comm, ← sq] at ep
    rw [mul_assoc _ (A^2), mul_comm ((W).length : ℝ)]
    exact (normalized_count hn hG hGb).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) ep) (prod_nonneg fun _ _ => by positivity))
  clear hw
  induction E with
  | nil => simp
  | cons w l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons, mul_add]
    rw [add_comm (l.length : ℝ)]
    exact add_le_add (single w (hE w (by simp))) (ih (fun x hx => hE x (by simp [hx])))

#print axioms mass_to_fraction

/-- A direct transfer from stationary path mass to the number of bad words.
No lower bound on any individual multiplicity is required. -/
theorem event_bound (hn : 1 ≤ n)
    (hG : ∀ i, 1 ≤ i → i ≤ n → 0 < excess (n+1) B i)
    (hGb : ∀ i, 1 ≤ i → i < n → B i < excess (n+1) B i)
    (bad : List ℕ → Bool) :
    (((W).filter bad).length : ℝ) / (W).length ≤
       (∏ i ∈ Icc 1 n, ((gapCount b n i : ℝ)+1)) * A^2 * M *
         (((W).filter bad).map (WordMass.stationaryMass n b)).sum := by
  have hp : 0 < ((W).length : ℝ) := by
    by_contra! h
    have z := le_antisymm h (Nat.cast_nonneg _)
    have e := normalized_count hn hG hGb
    rw [z, mul_zero, zero_mul] at e
    norm_num at e
  rw [div_le_iff₀ hp]
  have u := mass_to_fraction hn hG hGb (WordMass.stationaryMass n b)
    (fun _ hw => WordMass.mass_eq hn hG hGb hw) ((W).filter bad)
    (fun _ hw => (List.mem_filter.mp hw).1)
  exact u.trans_eq (by ring)

#print axioms event_bound
end
end InventoryBridge
