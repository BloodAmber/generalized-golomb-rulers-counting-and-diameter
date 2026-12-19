import Diameter.Construction.CellSandwich
import Counting.Interval.IntervalFamily
import Diameter.SublinearBounds.SublinearMinimum

noncomputable section
namespace RulerGrid
open Finset Sublinear RulerInterval Marks
variable {n L W h : ℕ} {f : ℕ → ℕ} {A : Finset ℕ} {M b p D : ℝ}

theorem span_upper (hn : 1 ≤ n) (ha : A ⊆ range L) (hc : n ≤ A.card)
    (hf : ∀ d, pairs A d ≤ f d) :
    minimumSpan f n ∈ spans f n ∧ minimumSpan f n ≤ L := by
  obtain ⟨B,hB,he⟩ := exists_subset_card_eq hc
  have hs : B ∈ sets L f := by
    simp only [sets,mem_filter,mem_powerset]
    exact ⟨hB.trans ha,fun d => (pairs_mono hB d).trans (hf d)⟩
  obtain ⟨_,hp,hl,hd⟩ := word_valid hs (card_pos.mp (he.symm ▸ hn : 1 ≤ B.card))
  have hw : (revWord B).length = n-1 := by rw [word_length,gaps,he]
  have hm : (revWord B).sum ∈ spans f n := span_mem ⟨hp,hw,hd⟩
  exact ⟨Nat.sInf_mem ⟨_,hm⟩,(Nat.sInf_le hm).trans hl⟩

lemma mark_le_end (a : ℕ) (g : List ℕ) :
    ∀ x ∈ points a g, x ≤ a + g.sum := by
  induction g generalizing a with
  | nil => simp [points, Greedy.prefixSums]
  | cons y g ih =>
    intro x hx
    rw [Marks.step, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · have h' := ih (a + y) x hx
      simp [List.sum_cons] at h' ⊢
      omega

theorem span_lower (hs : minimumSpan f n ∈ spans f n) (hn : 1 ≤ n)
    (hh : 0 < h) (hw : 0 < W) (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 < b)
    (hm : 0 < M) (hd : 0 ≤ D)
    (hf : ∀ d ≥ h, (f d:ℝ) ≤ b*(d:ℝ)^p)
    (hall : ∀ d : ℕ, 0 < d → (f d:ℝ) ≤ b*(d:ℝ)^p+D)
    (hsize : b*h*(h:ℝ)^p*M + (↑(2*h:ℕ):ℝ)*(b*(↑(2*h:ℕ):ℝ)^p+D) ≤ n) :
    (b*h*(h:ℝ)^p*optimum W p M-2)*(W:ℝ)*h ≤ minimumSpan f n := by
  obtain ⟨A,ha,he⟩ := hs
  have hcard := ha.1.trans (Nat.sub_add_cancel hn)
  let m := minimumSpan f n / (W*h)
  have ht : minimumSpan f n < (m+1)*(W*h) := by
    rw [Nat.add_mul,one_mul]
    have := Nat.mod_add_div (minimumSpan f n) (W*h)
    have := Nat.mod_lt (minimumSpan f n) (Nat.mul_pos hw hh)
    unfold m
    rw [mul_comm _ (W*h)]
    omega
  have hx : ∀ x ∈ A, x+h ≤ (m+2)*W*h := by
    obtain ⟨g,hg,rfl⟩ := Superlinear.decode ha
    rw [diam hg.1] at he
    intro x hx
    have hl := mark_le_end 0 g x (List.mem_toFinset.mp hx)
    rw [mul_assoc,show m+2 = m+1+1 by rfl,Nat.add_mul,one_mul]
    have := Nat.le_mul_of_pos_left h hw
    omega
  have hcnt (d) : (pairs A d:ℝ) ≤ f d := Nat.cast_le.mpr (ha.2.2 d)
  have hu := compress_bound hh hw hp hp' hb hm hd hx
    (fun d h => (hcnt d).trans (hf d h)) (fun d h => (hcnt d).trans (hall d h))
    (by rw [hcard]; exact hsize)
  push_cast at hu
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_right (show b*h*(h:ℝ)^p*optimum W p M-2 ≤ m by linarith)
    (show 0 ≤ (W:ℝ)*h by positivity)).trans
  exact_mod_cast (Nat.div_mul_le_self (minimumSpan f n) (W*h))

end RulerGrid
#print axioms RulerGrid.span_upper
#print axioms RulerGrid.span_lower
