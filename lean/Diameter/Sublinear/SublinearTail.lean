import Diameter.Sublinear.SublinearSparse

noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV RulerMixing Real
variable (s : Settings) {r m : ℕ}

def residue (S : Finset ℕ) (b k : ℕ) := S.filter (fun j => j % b = k)

lemma separated (S : Finset ℕ) (b k : ℕ) {i j : ℕ}
    (hi : i ∈ residue S b k) (hj : j ∈ residue S b k) (h : i < j) : i+b ≤ j := by
  have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hi' := Nat.mod_add_div i b
  have hj' := Nat.mod_add_div j b
  have hh : i/b < j/b := by
    by_contra! h'
    have := Nat.mul_le_mul_left b h'
    omega
  have := Nat.mul_le_mul_left b hh
  rw [Nat.mul_succ] at this
  omega

lemma score_split (E : (Fin r → s.Letter) → Bool) (S : Finset ℕ)
    {b : ℕ} (hb : 0 < b) (w : Fin m → s.Letter) (θ c : ℝ) :
    ∑ k ∈ range b, (θ*s.score E (residue S b k) w - (residue S b k).card*c) =
      θ*s.score E S w - S.card*c := by
  have hm : ∀ j ∈ S, j%b ∈ range b := fun j _ => mem_range.mpr (Nat.mod_lt j hb)
  have hc : ∑ k ∈ range b, ((residue S b k).card:ℝ) = S.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f:=fun j => j%b) hm).symm
  rw [sum_sub_distrib,← mul_sum,← sum_mul,hc]
  unfold score residue
  rw [sum_fiberwise_of_maps_to (g:=fun j => j%b) hm]

theorem window_tail (E : (Fin r → s.Letter) → Bool) (S : Finset ℕ) (gap : ℕ)
    (hb : 0 < r+gap) (hS : ∀ j ∈ S, gap < j ∧ j+r ≤ m)
    {θ : ℝ} (ht : 0 ≤ θ) (x : ℝ) :
    let b := r+gap
    let c := (exp θ-1)*s.eventBound E gap
    ∑ w ∈ univ.filter (fun w : Fin m → s.Letter =>
        S.card*c + b*x ≤ θ*s.score E S w), markovPathDist s.chain m w ≤
        b*exp (-x) := by
  intro b c
  let p := markovPathDist s.chain m
  let T := univ.filter (fun w : Fin m → s.Letter => S.card*c+b*x ≤ θ*s.score E S w)
  let F (k : ℕ) (w : Fin m → s.Letter) :=
    θ*s.score E (residue S b k) w - (residue S b k).card*c
  have hu (k : ℕ) : ∑ w, p w * exp (F k w - x) ≤ exp (-x) := by
    let R := residue S b k
    have hm := s.sparse_moment E R gap (fun j h => hS j (mem_filter.mp h).1)
      (fun i hi j hj hij => by rw [Nat.add_assoc]; exact separated S b k hi hj hij) ht
    calc
      _ = s.moment E R m θ * exp (-(R.card*c)-x) := by
        rw [moment,sum_mul]
        apply sum_congr rfl
        intro w _
        rw [mul_assoc,← exp_add]
        unfold F R p
        ring_nf
      _ ≤ exp (R.card*c) * exp (-(R.card*c)-x) :=
        mul_le_mul_of_nonneg_right hm (exp_pos _).le
      _ = _ := by rw [← exp_add]; ring_nf
  have hp := (isProb_markovPathDist s.chain m).nonneg
  calc
    _ ≤ ∑ w ∈ T, ∑ k ∈ range b, p w * exp (F k w-x) := by
      apply sum_le_sum
      intro w hw
      have hh := (mem_filter.mp hw).2
      have hex : ∃ k ∈ range b, x ≤ F k w := by
        by_contra! h
        have he := sum_lt_sum_of_nonempty (show (range b).Nonempty from ⟨0,mem_range.mpr hb⟩) h
        rw [sum_const,nsmul_eq_mul,card_range] at he
        have he' : ∑ k ∈ range b, F k w = θ*s.score E S w - S.card*c :=
          s.score_split E S hb w θ c
        linarith
      obtain ⟨k,hk,h⟩ := hex
      exact (le_mul_of_one_le_right (hp w) (one_le_exp_iff.mpr (sub_nonneg.mpr h))).trans
        (single_le_sum (f:=fun j => p w * exp (F j w-x))
          (fun _ _ => mul_nonneg (hp w) (exp_pos _).le) hk)
    _ ≤ ∑ k ∈ range b, exp (-x) := by
      rw [sum_comm]
      exact sum_le_sum fun k _ => (sum_le_univ_sum_of_nonneg
        (fun w => mul_nonneg (hp w) (exp_pos (F k w-x)).le)).trans (hu k)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]

end Sublinear.Settings
#print axioms Sublinear.Settings.window_tail
