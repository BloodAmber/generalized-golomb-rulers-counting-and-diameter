import Counting.LowerBounds.LayerForecast
import Counting.Interval.WeightedLog

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}

structure Profile (k s L : ℕ) (B : Finset ℕ) (w : ℕ → ℝ) : Prop where
  pos : 0 < k
  narrow : 1000*s ≤ k
  low : 1 ≤ L
  small : L ≤ s+1
  support : ∀ b ∈ B, k ≤ b ∧ b ≤ k+s
  nonneg : ∀ b ∈ B, 0 ≤ w b
  total : ∑ b ∈ B, w b = 1
  top : k+s ∈ B
  top_pos : 0 < w (k+s)

variable {B : Finset ℕ} {w : ℕ → ℝ} {L : ℕ}
local notation "J" => Icc L (k+s)
local notation "E" => edgeMix B w
local notation "P" => kernel J B w
def degree (I B : Finset ℕ) (w : ℕ → ℝ) (y : ℕ) := ∑ x ∈ I, edgeMix B w y x
local notation "M" => degree J B w

lemma Profile.range (h : Profile k s L B w) (y x : ℕ) :
    0 ≤ E y x ∧ E y x ≤ 1 := by
  unfold edgeMix
  constructor
  · exact sum_nonneg fun b hb => mul_nonneg (h.nonneg b hb) (by unfold block; split <;> simp)
  apply le_trans _ h.total.le
  exact sum_le_sum fun b hb => mul_le_of_le_one_right (h.nonneg b hb)
    (by unfold block; split <;> simp)

lemma Profile.unsupported (h : Profile k s L B w) (hh : y+x ≤ k) : E y x = 0 := by
  apply sum_eq_zero
  intro b hb
  have := (h.support b hb).1
  simp [block,show ¬ b < y+x by omega]

lemma Profile.mass (h : Profile k s L B w) (hy : y ∈ J) :
    0 < M y ∧ M y ≤ (k:ℝ)+s := by
  have hl := h.low
  obtain ⟨hy1,hy2⟩ := mem_Icc.mp hy
  unfold degree
  constructor
  · apply sum_pos'
    · exact fun i _ => (h.range y i).1
    refine ⟨k+s,mem_Icc.mpr ⟨by omega,le_rfl⟩,?_⟩
    unfold edgeMix
    apply sum_pos' (fun b hb => mul_nonneg (h.nonneg b hb) (by unfold block; split <;> simp))
    exact ⟨k+s,h.top,by simpa [block,hy2,show k+s < y+(k+s) by omega] using h.top_pos⟩
  apply (sum_le_sum (s:=J) (fun x _ => (h.range y x).2)).trans
  rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,← Nat.cast_add]
  exact Nat.cast_le.mpr (by omega)

lemma Profile.interior (h : Profile k s L B w) (hy : y+s ≤ k) :
    (y:ℝ) ≤ M y := by
  unfold degree edgeMix
  rw [sum_comm,← one_mul (y:ℝ),← h.total,sum_mul]
  refine sum_le_sum fun b hb => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg b hb)
  have := h.small
  obtain ⟨hb1,hb2⟩ := h.support b hb
  unfold block
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hs : Ioc (b-y) b ⊆ (J).filter (fun x => y ≤ b ∧ x ≤ b ∧ b < y+x) := by
    intro i hi
    simp only [mem_Ioc,mem_Icc,mem_filter] at *
    omega
  apply Nat.cast_le.mpr
  apply le_trans _ (card_le_card hs)
  rw [Nat.card_Ioc]
  omega

lemma Profile.bulk (h : Profile k s L B w) :
    (k:ℝ)^2/4 ≤ ∑ y ∈ (J).filter (fun y => y+s ≤ k), M y := by
  have hn := h.narrow
  have hl := h.small
  have hs : Icc (s+1) (k-s) ⊆ (J).filter (fun y => y+s ≤ k) := by
    intro i hi
    simp only [mem_Icc,mem_filter] at *
    omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (fun i hi _ => (h.mass (mem_filter.mp hi).1).1.le))
  apply le_trans _ (sum_le_sum (s:=Icc (s+1) (k-s))
    (fun i hi => h.interior (mem_filter.mp (hs hi)).2))
  have hd : Disjoint (Icc 1 s) (Icc (s+1) (k-s)) := by
    simp only [disjoint_left,mem_Icc]; intros; omega
  have he : Icc 1 s ∪ Icc (s+1) (k-s) = Icc 1 (k-s) := by
    ext; simp only [mem_union,mem_Icc]; omega
  have ht := linear_sum (k-s)
  rw [← he,sum_union hd,linear_sum,Nat.cast_sub (by omega : s ≤ k)] at ht
  have hh : 1000*(s:ℝ) ≤ k := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) k),
    Nat.cast_nonneg (α:=ℝ) s]

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.interior
