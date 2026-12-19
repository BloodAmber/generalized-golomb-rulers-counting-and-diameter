import Counting.LowerBounds.LayerDistances
import Counting.LowerBounds.ShannonWalk

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}
variable {B : Finset ℕ} {w : ℕ → ℝ} {L : ℕ}
local notation "J" => Icc L (k+s)
local notation "E" => edgeMix B w
local notation "P" => kernel J B w
local notation "M" => degree J B w
open Shannon Real RulerScaling WordMass
variable {i : ℕ} {W : ℕ → List ℕ → ℝ} {t : ℝ}

lemma Law_append (h : Law I (kernel I B w) W) (g : List ℕ) (i x : ℕ) :
    W i (g++[x]) = W i g * kernel I B w (g.getLast?.getD i) x := by
  induction g generalizing i with
  | nil => simp [h.step,h.start]
  | cons a g ih =>
    rw [List.cons_append,h.step,h.step,ih,← mul_assoc]
    cases g <;> simp [List.getLast?_eq_getLast_of_ne_nil]

lemma Profile.mgf (h : Profile k s L B w) (hy : y ∈ J) (a : ℕ) (t : ℝ)
    (hp : ∀ x ∈ g++[y], 0 < x) :
    (∑ x ∈ J, P y x * exp (t*increment (g++[y]) a x -
      (exp t-1)*forecast J P a (g++[y]))) ≤ 1 := by
  simp only [exp_sub,← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ (exp_pos _),one_mul]
  apply le_trans _ (add_one_le_exp _)
  nth_rw 2 [← h.stochastic hy]
  unfold forecast
  rw [if_neg (by simp),mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [increment_eq _ hp,mem_suffixSumsPlus_iff]
  simp only [List.getLast?_concat,Option.getD_some]
  split <;> simp
  linarith

def stake (I : Finset ℕ) (Q : ℕ → ℕ → ℝ) (W : ℕ → List ℕ → ℝ)
    (i a : ℕ) (t : ℝ) (g : List ℕ) :=
  |W i g| * exp (t*((segSums g).count a:ℝ) - (exp t-1)*tally (forecast I Q a) g.dropLast)

lemma stake_nn (g : List ℕ) : 0 ≤ stake J P W i a t g := by unfold stake; positivity

lemma Profile.stake_step (h : Profile k s L B w) (hw : Law J P W)
    (hy : y ∈ J) (hp : ∀ x ∈ g++[y], 0 < x) (a i x : ℕ) (t : ℝ) :
    stake J P W i a t (g++[y]++[x]) = stake J P W i a t (g++[y]) *
      (P y x * exp (t*increment (g++[y]) a x - (exp t-1)*forecast J P a (g++[y]))) := by
  unfold stake
  rw [Law_append hw (g++[y]),List.getLast?_concat,Option.getD_some,abs_mul,
    abs_of_nonneg (h.nn hy _),increment_add _ hp,List.dropLast_concat,List.dropLast_concat,
    tally_snoc]
  generalize ((segSums (g++[y])).count a:ℝ) = N
  generalize increment (g++[y]) a x = v
  generalize tally (forecast J P a) g = u
  generalize forecast J P a (g++[y]) = b
  rw [show t*(N+v)-(exp t-1)*(u+b)=t*N-(exp t-1)*u+(t*v-(exp t-1)*b) by ring,exp_add]
  ring

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.stake_step
#print axioms RulerInterval.Layers.Profile.mgf
