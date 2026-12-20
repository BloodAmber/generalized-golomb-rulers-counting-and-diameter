import Counting.LowerBounds.LayerSlack

noncomputable section
namespace RulerInterval.Layers
open Finset Real Greedy
variable {k s K n L : ℕ} {B : Finset ℕ} {w : ℕ → ℝ} {η : ℝ}
local notation "U" => ((k+s:ℕ):ℝ)
local notation "p" => w (k+s)
local notation "A" => mixingCost k s w
local notation "Z" => inventory L B w
local notation "J" => Icc L (k+s)

def gridPenalty (K k s : ℕ) (G : ℝ) :=
  (K:ℝ)*(K+1)/4+8*(s:ℝ)^2-((k:ℝ)-2*s)*G

set_option maxHeartbeats 800000 in
theorem Profile.scaled_capacity {f : ℕ → ℕ} {c : ℝ} {m : ℕ} (h : Profile k s L B w)
    (hk : k ≤ K) (hu : K ≤ k+s) (hk' : 2 ≤ K)
    (hn : (n:ℝ) ≤ U^4) (he : 0 < η) (he' : η ≤ 1/6)
    (ht : 192*log U ≤ η^2*(p*L)) (hl : 1 ≤ η*(p*L))
    (hf : ∀ i, f i ≤ 2*i) (hlo : ∀ i ∈ J, c*i < ((f i+1:ℕ):ℝ))
    (hh : ∀ i ∈ Ioc k n, (1+η)*c*(min i (4*k):ℕ)+1 < ((f i+1:ℕ):ℝ))
    (hc0 : 1/2 ≤ c)
    (hz : 10*η*A < Z) (hs : c*(∑ b ∈ B, w b * Blend.moment b) < n)
    (hd : 0 ≤ gridPenalty K k s (gain k s B w)) (hr : (m:ℝ) + (2*c+4)*η*A ≤ c*Z) :
    (m:ℝ)*log K - c*gridPenalty K k s (gain k s B w) - 1 - 2*c*U ≤
      log (countFor f n m) := by
  have ha : 0 ≤ A := (sq_nonneg _).trans h.upper_mass.2.2.1
  have hx := mul_nonneg he.le ha
  have hZ : 0 < Z := by linarith
  have hmz : (m:ℝ) ≤ c*Z := by
    linarith [mul_nonneg (show 0 ≤ 2*c+4 by linarith) hx]
  have hb : 2 ≤ U := by exact_mod_cast hk'.trans hu
  have hc : 0 < U := by linarith
  have hlog : 0 ≤ log U := log_nonneg (by linarith)
  have hv := h.variational hk hu hc0 hf hlo he hh hs hl (by linarith) hr
  have herr := mul_le_mul_of_nonneg_right (h.errors hc0 hb hn he he' ht)
    (show 0 ≤ m*log U by positivity)
  have hcp : 0 ≤ c := by linarith
  have hsmall : 2/U^2*(m*log U) ≤ 2*c*U := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (hmz.trans (mul_le_mul_of_nonneg_left h.upper_mass.2.1 (by linarith : 0 ≤ c))) hlog,
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hc) (show 0 ≤ c*U^2 by positivity),show 0 ≤ c*U^2 by positivity]
  have hpen := mul_le_mul_of_nonneg_right hmz hd
  apply le_of_mul_le_mul_left _ hZ
  unfold gridPenalty at hpen ⊢
  linarith only [hv,hpen,mul_le_mul_of_nonneg_left (herr.trans hsmall) hZ.le]

set_option maxHeartbeats 800000 in
theorem Profile.by_capacity {f : ℕ → ℕ} {c : ℝ} {m : ℕ} (h : Profile k s L B w)
    (hk : k ≤ K) (hu : K ≤ k+s) (hk' : 2 ≤ K)
    (hn : (n:ℝ) ≤ U^4) (he : 0 < η) (he' : η ≤ 1/6)
    (ht : 192*log U ≤ η^2*(p*L)) (hl : 1 ≤ η*(p*L))
    (hf : ∀ i, f i ≤ i) (hlo : ∀ i ∈ J, c*i < ((f i+1:ℕ):ℝ))
    (hh : ∀ i ∈ Ioc k n, (1+η)*c*i+1 < ((f i+1:ℕ):ℝ))
    (hc0 : 1/2 ≤ c) (hc1 : c ≤ 1)
    (hz : 10*η*A < Z) (hs : c*(∑ b ∈ B, w b * Blend.moment b) < n)
    (hd : 0 ≤ gridPenalty K k s (gain k s B w)) (hr : (m:ℝ) + (2*c+4)*η*A ≤ c*Z) :
    (m:ℝ)*log K - gridPenalty K k s (gain k s B w) - 1 - 2*U ≤
      log (countFor f n m) := by
  have hh' (i) (hi : i ∈ Ioc k n) : (1+η)*c*(min i (4*k):ℕ)+1 < ((f i+1:ℕ):ℝ) := by
    have hc : 0 ≤ c := by linarith
    exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (min_le_left i (4*k))) (by positivity : 0 ≤ (1+η)*c)) _) (hh i hi)
  have hv := h.scaled_capacity hk hu hk' hn he he' ht hl
    (fun i => (hf i).trans (by omega)) hlo hh' hc0 hz hs hd hr
  linarith only [hv,mul_le_of_le_one_left hd hc1,
    mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) (k+s)) hc1]

set_option maxHeartbeats 800000 in
theorem Profile.by_size {m : ℕ} (h : Profile k s L B w)
    (hk : k ≤ K) (hu : K ≤ k+s) (hk' : 2 ≤ K)
    (hn : (n:ℝ) ≤ U^4) (he : 0 < η) (he' : η ≤ 1/6)
    (ht : 192*log U ≤ η^2*(p*L)) (hl : 1 ≤ η*(p*L))
    (hz : 10*η*A < Z) (hs : ∑ b ∈ B, w b * Blend.moment b < n)
    (hd : 0 ≤ gridPenalty K k s (gain k s B w)) (hm : (m:ℝ) ≤ Z-9*η*A) :
    (m:ℝ)*log K - gridPenalty K k s (gain k s B w) - 1 - 2*U ≤
      log (countAt n m) := by
  have ha : 0 ≤ A := (sq_nonneg _).trans h.upper_mass.2.2.1
  have hx := mul_nonneg he.le ha
  have hZ : 0 < Z := by linarith
  have hh : ∀ i ∈ Ioc k n, (1+η)*(1-3*η)*i+1 < (i:ℝ) := by
    intro i hi
    have hi' : L ≤ i := by
      have := h.small
      have := h.narrow
      have := (mem_Ioc.mp hi).1
      omega
    have hi'' : p*L ≤ (i:ℝ) :=
      (mul_le_of_le_one_left (by positivity) h.upper_mass.2.2.2).trans (Nat.cast_le.mpr hi')
    linarith [mul_le_mul_of_nonneg_left hi'' he.le,show 0 ≤ η^2*i by positivity]
  have hcost : (1-3*η)*(∑ b ∈ B, w b * Blend.moment b) < n := by
    have hp : 0 ≤ ∑ b ∈ B, w b * Blend.moment b :=
      sum_nonneg fun b hb => mul_nonneg (h.nonneg b hb) (by unfold Blend.moment; positivity)
    exact (mul_le_of_le_one_left hp (by linarith)).trans_lt hs
  have hr : (m:ℝ) + (2*(1-3*η)+4)*η*A ≤ (1-3*η)*Z := by
    have hza := h.upper_mass.2.1.trans h.upper_mass.2.2.1
    linarith [mul_le_mul_of_nonneg_left hza he.le,show 0 ≤ η^2*A by positivity]
  have eq (i : ℕ) (hi : 0 < i) : lmCap i+1 = i := by unfold lmCap; omega
  apply h.by_capacity (f:=lmCap) hk hu hk' hn he he' ht hl (fun i => Nat.sub_le i 1)
    _ _ (by linarith) (by linarith) hz hcost hd hr
  · intro i hi
    have hp := h.low.trans (mem_Icc.mp hi).1
    rw [eq i hp]
    exact mul_lt_of_lt_one_left (Nat.cast_pos.mpr hp) (by linarith)
  · intro i hi
    rw [eq i (by have := (mem_Ioc.mp hi).1; omega)]
    exact hh i hi

set_option maxHeartbeats 800000 in
theorem Profile.rounded (h : Profile k s L B w)
    (hk : k ≤ K) (hu : K ≤ k+s) (hk' : 2 ≤ K)
    (hn : (n:ℝ) ≤ U^4) (he : 0 < η) (he' : η ≤ 1/6)
    (ht : 192*log U ≤ η^2*(p*L)) (hl : 1 ≤ η*(p*L))
    (hz : 10*η*A < Z) (hs : ∑ b ∈ B, w b * Blend.moment b < n)
    (hd : 0 ≤ gridPenalty K k s (gain k s B w)) :
    (Z-9*η*A-1)*log K - gridPenalty K k s (gain k s B w) - 1 - 2*U ≤
      log (sets n lmCap).card := by
  let m := ⌊Z-9*η*A⌋₊
  have ha : 0 ≤ A := (sq_nonneg _).trans h.upper_mass.2.2.1
  have hx := mul_nonneg he.le ha
  have hZ : 0 < Z := by linarith
  have hm : (m:ℝ) ≤ Z-9*η*A := Nat.floor_le (by linarith)
  have hm' : Z-9*η*A-1 ≤ (m:ℝ) := by
    unfold m
    linarith [Nat.lt_floor_add_one (Z-9*η*A)]
  have hu' := h.by_size hk hu hk' hn he he' ht hl hz hs hd hm
  have hp : 0 < (countAt n m:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hh := log_le_log hp (Nat.cast_le.mpr (countAt_le n m))
  have hkm := mul_le_mul_of_nonneg_right hm'
    (log_nonneg (by exact_mod_cast (show 1 ≤ K by omega)) : 0 ≤ log K)
  linarith

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.by_size
#print axioms RulerInterval.Layers.Profile.rounded
