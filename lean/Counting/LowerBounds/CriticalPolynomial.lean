import Counting.LowerBounds.CriticalLDP

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers.Scale MarkTilt Deletion
open scoped Topology
variable {K n j : ℕ} {f : ℕ → ℕ} {c d r s t u v : ℝ}

def activity (c : ℝ) (K : ℕ) := exp ((c-1)*log K)
def partition (f : ℕ → ℕ) (c : ℝ) (n : ℕ) :=
  ∑ A ∈ sets n f, activity c (layer 1 n)^A.card
def centerCost (c : ℝ) (K : ℕ) := mainTerm 1 K + (c-1)*log K*((K:ℝ)^2/2)
def pressure (f : ℕ → ℕ) (c : ℝ) (n : ℕ) :=
  (log (partition f c n)-centerCost c (layer 1 n))/size (layer 1 n)

lemma partition_pos (f : ℕ → ℕ) (c : ℝ) (n : ℕ) : 0 < partition f c n := by
  unfold partition activity
  exact sum_pos (fun A _ => by positivity) (card_pos.mp (Nat.cast_pos.mp (positive_count n f)))

lemma slice_term (f : ℕ → ℕ) (c : ℝ) (n j : ℕ) :
    (∑ A ∈ (sets n f).filter (fun A => A.card = j), activity c (layer 1 n)^A.card) =
      (((sets n f).filter fun A => A.card = j).card:ℝ)*
        exp (j*((c-1)*log (layer 1 n))) := by
  rw [exp_nat_mul,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun A hA => by rw [(mem_filter.mp hA).2]; rfl

lemma cancellation (hp : 0 < (K:ℝ)) (hl : 0 < log K) (c v : ℝ) (j : ℕ) :
    let D := ((K:ℝ)^2/2-j)*log K/size K
    mainTerm 1 K+(v-(1-c)*D)*size K+j*((c-1)*log K) =
      centerCost c K+v*size K := by
  have hx : 0 < size K := by unfold size; positivity
  dsimp only [centerCost]
  rw [sub_mul,mul_assoc (1-c),div_mul_cancel₀ _ hx.ne']
  ring

lemma Control.partition_upper (h : Control f r K) (hc : 0 < c) (hk : 4 ≤ (K:ℝ))
    (hl : 4 ≤ log K) (hb : 4 ≤ c*log K) (hn : (n:ℝ) ≤ ((K:ℝ)+1)^3/3)
    (he : layer 1 n = K) :
    partition f c n ≤ ((n:ℝ)+1)*exp (centerCost c K+rate c r K*size K) := by
  classical
  have hh : ∀ A ∈ sets n f, A.card ∈ range (n+1) := by
    intro A hA
    rw [mem_range,Nat.lt_succ_iff]
    simpa using card_le_card (mem_powerset.mp (mem_filter.mp hA).1)
  unfold partition
  rw [← sum_fiberwise_of_maps_to (g:=Finset.card) hh]
  have hu (j) (_ : j ∈ range (n+1)) :
      (∑ A ∈ (sets n f).filter (fun A => A.card = j), activity c (layer 1 n)^A.card) ≤
        exp (centerCost c K+rate c r K*size K) := by
    let D := ((K:ℝ)^2/2-j)*log K/size K
    have h1 := bound (u:=(1-c)*D) h hc hk hl hb hn
      ((sets n f).filter fun A => A.card = j) (filter_subset _ _)
      (fun A ha => by unfold deficit; rw [(mem_filter.mp ha).2])
    rw [slice_term,he]
    apply (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans
    rw [← exp_add,cancellation (by linarith) (by linarith)]
  simpa [nsmul_eq_mul] using sum_le_sum hu

end RulerInterval.Critical
#print axioms RulerInterval.Critical.Control.partition_upper
