import Counting.Relative.TwoChoices

noncomputable section
namespace RulerInterval.Relative
open Greedy Saturation Finset Real
variable {K d : ℕ} {g : List ℕ} (u : ℝ)

def choices (K : ℕ) (g : List ℕ) :=
  Icc (max 2 (K+2 - g.headD (K+2))) (K+2)

def price (a : ℕ) := (a:ℝ)+1+2*exp u
def product (g : List ℕ) := (g.map (price u)).prod

lemma price_pos (a : ℕ) : 0 < price u a := by unfold price; positivity
lemma product_pos (l : List ℕ) : 0 < product u l := by
  induction l with
  | nil => simp [product]
  | cons a l ih => exact mul_pos (price_pos u a) ih

def tilted (K d : ℕ) (g : List ℕ) :=
  price u (g.headD (K+2)) * exp (((segSums g).count d:ℝ)*u) / product u g

lemma tilt_step (x : ℕ) (K d : ℕ) (g : List ℕ) :
    tilted u K d (x::g) =
      exp (((prefixSums (x::g)).count d:ℝ)*u) *
      (exp (((segSums g).count d:ℝ)*u) / product u g) := by
  have h := (price_pos u x).ne'
  simp only [tilted,segSums,List.count_append,Nat.cast_add,add_mul,exp_add,List.headD_cons,
    show product u (x::g) = price u x * product u g from rfl]
  rw [mul_div_mul_left _ _ h,mul_div_assoc]

lemma tilt_row (ha : AdjSumGe (K+2) g) (hp : ∀ y ∈ g, 0 < y) (d : ℕ) :
    (∑ x ∈ choices K g, exp (((prefixSums (x::g)).count d:ℝ)*u)) ≤
      price u (g.headD (K+2)) := by
  have hsize : (choices K g).card ≤ g.headD (K+2)+1 := by
    rw [choices,Nat.card_Icc]; omega
  have hhit : ((choices K g).filter (fun x => d ∈ prefixSums (x::g))).card ≤ 2 := by
    apply le_trans _ (two_choices ha d)
    refine card_le_card fun x hx => ?_
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_trans (le_max_left _ _) (mem_Icc.mp hx).1,
      (mem_Icc.mp hx).2⟩,he⟩
  apply le_trans (b:=∑ x ∈ choices K g, (1+(if d ∈ prefixSums (x::g) then exp u else 0)))
  · apply sum_le_sum
    intro x hx
    have hp' : ∀ y ∈ x::g, 0 < y := List.forall_mem_cons.mpr
      ⟨by have := (mem_Icc.mp hx).1; omega,hp⟩
    rw [LMTransfer.single hp']
    split <;> simp
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  unfold price
  exact add_le_add (by exact_mod_cast hsize)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hhit) (exp_pos _).le)

end RulerInterval.Relative
#print axioms RulerInterval.Relative.tilt_row
