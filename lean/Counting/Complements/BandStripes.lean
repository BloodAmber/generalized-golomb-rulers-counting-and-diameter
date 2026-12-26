import Counting.Complements.BandWindow
import Counting.Complements.BandTransfer

namespace ComplementPairs.Stage.Threshold
open Adjacency Greedy Finset Real
noncomputable section

open LocalChain

def tiltMean (T : ℕ) (ws : List ℕ) (z : ℝ) : WordTest →ₗ[ℝ] ℝ where
  toFun := biased T ws z
  map_add' f g := by
    have h (L : List (List ℕ)) (W : WordTest) :
        (L.map fun w => W w * (f w + g w)).sum =
        (L.map fun w => W w * f w).sum + (L.map fun w => W w * g w).sum := by
      induction L with
      | nil => simp
      | cons a L ih => simp only [List.map_cons,List.sum_cons,ih]; ring
    simp only [biased,avg,Pi.add_apply,h,add_div]
  map_smul' r f := by
    change biased T ws z (r • f) = r * biased T ws z f
    unfold biased
    rw [← mul_div_assoc,← avg_scale]
    congr 2
    funext w
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

structure BandData where
  T : ℕ
  ws : List ℕ
  z : ℝ
  d : ℕ
  hd : 0 < d
  width : 2*(d-1) < T
  hz : 0 < z
  hs : ws.Pairwise (· ≤ ·)
  hp : ∀ y ∈ ws, 0 < y
  hn : 0 < (validWords T ws).length
  weight : ℕ → ℝ
  hw : ∀ k < d, 0 ≤ weight k

namespace BandData
variable (s : BandData)

def rows := range (s.T/2+1)
def group (i : ℕ) := s.rows.filter fun j => j/s.d = i
def cost (A : ℕ → ℕ → ℕ) (j : ℕ) := ∑ k ∈ range s.d, s.weight k * A j k
def factor (A : ℕ → ℕ → ℕ) (i : ℕ) := exp (-(∑ j ∈ s.group i, s.cost A j))
def W (i : ℕ) (w : List ℕ) := s.factor (row s.T w) i

lemma bounds (i : ℕ) (w : List ℕ) : 0 ≤ s.W i w ∧ s.W i w ≤ 1 := by
  unfold W factor
  refine ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
  exact sum_nonneg fun j _ => sum_nonneg fun k hk =>
    mul_nonneg (s.hw k (mem_range.mp hk)) (Nat.cast_nonneg _)

lemma visible {i : ℕ} {A B : ℕ → ℕ → ℕ}
    (h : ∀ j ∈ s.group i, ∀ k < s.d, A j k = B j k) :
    s.factor A i = s.factor B i := by
  unfold factor cost
  congr 2
  apply sum_congr rfl
  intro j hj
  exact sum_congr rfl fun k hk => congrArg (fun x : ℕ => s.weight k * x) (h j hj k (mem_range.mp hk))

lemma left {i c : ℕ} (hl : (i+1)*s.d ≤ c) (w : List ℕ) :
    s.W i w = s.factor (leftRows s.T c w) i := by
  apply s.visible
  intro j hj k hk
  have hj' := (mem_filter.mp hj).2
  have h := (Nat.div_lt_iff_lt_mul s.hd).mp (show j/s.d < i+1 by omega)
  have := s.width
  rw [leftRows,if_pos (by omega)]

lemma right {i a : ℕ} (ha : i+1 ≤ a) (w : List ℕ) :
    s.W a w = s.factor (rightRows s.T (i*s.d+1) w) a := by
  apply s.visible
  intro j hj k hk
  have hj' := (mem_filter.mp hj).2
  have h := (Nat.le_div_iff_mul_le s.hd).mp (show i+1 ≤ j/s.d by omega)
  rw [Nat.succ_mul] at h
  have := s.width
  rw [rightRows,if_pos (by omega)]

def history (i : ℕ) (A : WordTest) :=
  ∀ c ≥ i*s.d, ∃ H : ArrayTest, ∀ w, A w = H (leftRows s.T c w)

lemma history_split {i : ℕ} {A : WordTest} (ha : s.history i A) (n : ℕ) :
    biased s.T s.ws s.z (A * segment s.W (i+1) n) =
      biased s.T s.ws s.z A * biased s.T s.ws s.z (segment s.W (i+1) n) := by
  by_cases h : i*s.d+1 ≤ s.T/2
  · obtain ⟨G,hg⟩ := ha (i*s.d+1) (by omega)
    let F : ArrayTest := fun R => ∏ a ∈ range n, s.factor R (i+1+a)
    have hf : segment s.W (i+1) n = fun w => F (rightRows s.T (i*s.d+1) w) := by
      funext w
      rw [LocalChain.segment,prod_apply]
      exact prod_congr rfl fun a _ => s.right (by omega : i+1 ≤ i+1+a) w
    rw [mul_comm A,mul_comm (biased _ _ _ A),hf,funext hg]
    exact biased_separation (by omega) h s.hs s.hp s.hn s.z F G
  · have hw : segment s.W (i+1) n = 1 := by
      apply prod_eq_one
      intro a _
      have hem : s.group (i+1+a) = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro j hj
        obtain ⟨hr,he⟩ := mem_filter.mp hj
        rw [rows,mem_range] at hr
        have hu := (Nat.le_div_iff_mul_le s.hd).mp (show i+1 ≤ j/s.d by omega)
        rw [Nat.succ_mul] at hu
        have := s.hd
        omega
      funext w
      simp [W,factor,hem]
    rw [hw,mul_one,show biased s.T s.ws s.z 1 = 1 from biased_one s.hz s.hn,mul_one]

def chain : Chain (List ℕ) where
  E := tiltMean s.T s.ws s.z
  norm := biased_one s.hz s.hn
  mono := fun _ _ h => bias_mono s.hz.le h
  f := s.W
  lo := fun i w => (s.bounds i w).1
  hi := fun i w => (s.bounds i w).2
  past := s.history
  unit := fun _ _ _ => ⟨fun _ => 1,fun _ => rfl⟩
  more := by
    intro i A ha c hc
    rw [Nat.succ_mul] at hc
    exact ha c (by omega)
  step := by
    intro i A ha c hc
    obtain ⟨G,hg⟩ := ha c (by rw [Nat.succ_mul] at hc; omega)
    exact ⟨fun R => G R * s.factor R i,fun w => by rw [Pi.mul_apply,hg,s.left hc]⟩
  diff := by
    intro i A ha c hc
    obtain ⟨G,hg⟩ := ha c (by rw [Nat.succ_mul] at hc; omega)
    exact ⟨fun R => G R * (1-s.factor R i),fun w => by
      rw [Pi.mul_apply,hg,Pi.sub_apply,s.left hc]; rfl⟩
  split := fun ha n => s.history_split ha n

end BandData

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.BandData.right
