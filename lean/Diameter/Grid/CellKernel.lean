import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace RulerGrid
open Finset Real
variable {p : ℝ} {h : ℕ}

def kernel (h d k : ℕ) : ℝ :=
  ∑ s ∈ range h, if (d+s)/h = k then (1:ℝ) else 0

lemma kernel_nn (h d k : ℕ) : 0 ≤ kernel h d k := by
  unfold kernel
  exact sum_nonneg fun _ _ => by split <;> norm_num

lemma residue_sum (hh : 0 < h) (x : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ range h, f ((x+s)%h) = ∑ s ∈ range h, f s := by
  let g := fun s => (x+s)%h
  have hi : Set.InjOn g (range h) := by
    intro a ha b hb hab
    exact (Nat.ModEq.add_left_cancel' x (show x+a ≡ x+b [MOD h] from hab)).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  have he : (range h).image g = range h := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun s _ => mem_range.mpr (Nat.mod_lt _ hh)
    · exact (card_image_iff.mpr hi).ge
  exact (sum_image hi (f:=f)).symm.trans (congrArg (fun S => ∑ s ∈ S, f s) he)

lemma coarse_count (hh : 0 < h) (x d : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ range h, f ((x+d+s)/h - (x+s)/h) =
      ∑ s ∈ range h, f ((d+s)/h) := by
  rw [← residue_sum hh x (fun s => f ((d+s)/h))]
  refine sum_congr rfl fun s _ => ?_
  have he : x+d+s = (d+(x+s)%h)+h*((x+s)/h) := by
    linarith [Nat.mod_add_div (x+s) h]
  rw [he,Nat.add_mul_div_left _ _ hh,Nat.add_sub_cancel]

lemma floor_mean (hh : 0 < h) (d : ℕ) :
    ∑ s ∈ range h, (((d+s)/h:ℕ):ℝ) = d := by
  have he (s : ℕ) :
      (((d+s)%h:ℕ):ℝ) + h*(((d+s)/h:ℕ):ℝ) = (d:ℝ)+s := by
    exact_mod_cast Nat.mod_add_div (d+s) h
  have hs := sum_congr (s₁:=range h) rfl (fun s _ => he s)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,
    residue_sum hh d (fun j => (j:ℝ)),sum_const,card_range,nsmul_eq_mul] at hs
  apply mul_left_cancel₀ (show (h:ℝ) ≠ 0 by positivity)
  linarith

lemma tangent (hp : 0 ≤ p) (hp' : p ≤ 1) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    x^p ≤ a^p + (a^p*p/a)*(x-a) := by
  have ht := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ x/a-1 by linarith [div_nonneg hx ha.le]) hp hp'
  rw [show 1+(x/a-1)=x/a by ring,div_rpow hx ha.le,div_le_iff₀ (by positivity)] at ht
  exact ht.trans_eq (by field_simp; ring)

lemma power_average {ι : Type} (S : Finset ι) (x : ι → ℝ) {a : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 < a) (hx : ∀ i ∈ S, 0 ≤ x i)
    (hm : ∑ i ∈ S, x i = S.card*a) :
    ∑ i ∈ S, x i^p ≤ S.card*a^p := by
  have h1 := sum_le_sum (fun i hi => tangent hp hp' (hx i hi) ha)
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,hm,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,sub_self,mul_zero,add_zero] at h1
  exact h1

end RulerGrid
#print axioms RulerGrid.coarse_count
#print axioms RulerGrid.floor_mean
#print axioms RulerGrid.power_average
