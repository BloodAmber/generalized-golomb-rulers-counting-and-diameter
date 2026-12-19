import Diameter.Construction.CellRound

noncomputable section
namespace RulerGrid
open Finset Real
variable {W G m h : ℕ} {p M R b c t a D : ℝ} {w : Finset ℕ → ℝ}

def values (W : ℕ) (p M : ℝ) : Set ℝ :=
  {x | ∃ w, feasible W p 1 w ∧ mass W w = M ∧ cost W w = x}

def optimum (W : ℕ) (p M : ℝ) := sInf (values W p M)

lemma values_bdd (W : ℕ) (p M : ℝ) : BddBelow (values W p M) := by
  refine ⟨0,?_⟩
  rintro _ ⟨v,hv,_,rfl⟩
  exact sum_nonneg fun P hP => mul_nonneg (hv.1 P hP) zero_le_one

lemma scaled_bound (hw : feasible W p R w) (hr : 0 < R) (hm : 0 < M)
    (ht : R*M ≤ mass W w) : R*optimum W p M ≤ cost W w := by
  let z := M / mass W w
  have hpos := (mul_pos hr hm).trans_le ht
  have hz : 0 ≤ z := div_nonneg hm.le hpos.le
  have he : R*z ≤ 1 := by rw [show R*z = R*M / mass W w by unfold z; ring,div_le_iff₀ hpos,one_mul]; exact ht
  let v := fun P => z*w P
  have hv (u : Finset ℕ → ℝ) : total W v u = z*total W w u := by
    simp only [total,v,mul_sum,mul_assoc]
  have hf : feasible W p 1 v := by
    refine ⟨fun P hP => mul_nonneg hz (hw.1 P hP),?_⟩
    intro k hk
    rw [hv]
    apply (mul_le_mul_of_nonneg_left (hw.2 k hk) hz).trans
    rw [← mul_assoc,mul_comm z R]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  have hm' : mass W v = M := by
    rw [mass,hv]
    exact div_mul_cancel₀ _ hpos.ne'
  have hc : 0 ≤ cost W w := sum_nonneg fun P hP => mul_nonneg (hw.1 P hP) zero_le_one
  apply (mul_le_mul_of_nonneg_left (csInf_le (values_bdd W p M)
    (show cost W v ∈ values W p M from ⟨v,hf,hm',rfl⟩)) hr.le).trans
  rw [cost,hv,← mul_assoc]
  exact mul_le_of_le_one_left hc he

theorem compress_bound {A : Finset ℕ} (hh : 0 < h) (hw : 0 < W)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 < b) (hm : 0 < M) (hd : 0 ≤ D)
    (ha : ∀ x ∈ A, x+h ≤ m*W*h)
    (hf : ∀ d ≥ h, (pairs A d:ℝ) ≤ b*(d:ℝ)^p)
    (hall : ∀ d : ℕ, 0 < d → (pairs A d:ℝ) ≤ b*(d:ℝ)^p+D)
    (hn : b*h*(h:ℝ)^p*M + (↑(2*h:ℕ):ℝ)*(b*(↑(2*h:ℕ):ℝ)^p+D) ≤ A.card) :
    b*h*(h:ℝ)^p*optimum W p M ≤ m := by
  obtain ⟨v,hv,hc,hmass⟩ := grid_program hh hw hp hp' hb.le ha hf
  rw [← hc]
  apply scaled_bound hv (by positivity) hm
  rw [mass,hmass]
  exact le_of_add_le_add_right (hn.trans (thin_loss hp hb.le hd hall (2*h)))

theorem expand_bound {f : ℕ → ℕ} (hw : feasible W p 1 w) (hh : 0 < h)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 1 ≤ G) (hm : mass W w ≤ (G:ℝ)^p)
    (hb : 0 ≤ b) (ht : 0 < t) (hcost : (exp t-1)*b < t*c)
    (hsmall : b*h*(h:ℝ)^p*cost W w*(W+G:ℝ)*h*4*exp (-a) < 1)
    (hslack : 4*a ≤ (t*c-(exp t-1)*b)*(h:ℝ)^p)
    (hf : ∀ d ≥ h, c*(d:ℝ)^p ≤ f d) :
    ∃ L : ℕ, ∃ B ⊆ range L, (L:ℝ) ≤ b*h*(h:ℝ)^p*cost W w*(W+G:ℝ)*h ∧
      b*h*(h:ℝ)^p*mass W w-loss W ≤ B.card ∧ ∀ d, pairs B d ≤ f d := by
  obtain ⟨N,A,ha,hn,hs,hcard,hk⟩ := rounded_blocks hw
    (show 0 ≤ b*h*(h:ℝ)^p by positivity) hp hg hm
  have hl := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) h)
  have hsm := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (show (0:ℝ) ≤ 4 by norm_num)) (exp_pos (-a)).le) hsmall
  obtain ⟨B,hB,he,hd⟩ := realize ha hs hh hp hp' hb ht hcost hsm hslack hf hk
  exact ⟨_,B,hB,by rw [Nat.cast_mul]; exact hl,by rw [he]; exact hcard,hd⟩

end RulerGrid
#print axioms RulerGrid.compress_bound
#print axioms RulerGrid.expand_bound
