import Diameter.Scaling.ShortSaving

namespace RulerInterval
open RulerScaling Finset
noncomputable section

def degree (K L i : ℕ) := min i (K+1-L)
def inventory (K L i : ℕ) := if i ∈ Icc L K then degree K L i else 0
def stockR (K L i : ℕ) : ℝ := inventory K L i
def alive (K L i : ℕ) : ℝ := if i ∈ Icc L K then 1 else 0

variable {K L : ℕ}

lemma degree_pos (hu : L ≤ K) {i : ℕ} (hi : 1 ≤ i) : 0 < degree K L i := by
  unfold degree
  omega

lemma degree_sum {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ K) (_hl : 1 ≤ L) (hu : L ≤ K) :
    ∑ j ∈ Icc (K+1-i) K, alive K L j = (degree K L i:ℝ) := by
  unfold alive
  rw [← sum_filter]
  have h : (Icc (K+1-i) K).filter (fun j => j ∈ Icc L K) = Icc (max (K+1-i) L) K := by
    ext
    simp only [mem_filter,mem_Icc]
    omega
  rw [h,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]
  unfold degree
  congr 1
  omega

lemma scaling_data (hl : 1 ≤ L) (hu : L ≤ K) :
    (∀ i, 1 ≤ i → i ≤ K → 0 < ∑ j ∈ Icc (K+1-i) K, alive K L j) ∧
    (∀ i, 1 ≤ i → i ≤ K →
      alive K L i * (∑ j ∈ Icc (K+1-i) K, alive K L j) = stockR K L i) := by
  constructor
  · intro i h h'
    rw [degree_sum h h' hl hu]
    exact Nat.cast_pos.mpr (degree_pos hu h)
  · intro i h h'
    rw [degree_sum h h' hl hu]
    by_cases hh : i ∈ Icc L K <;> simp [stockR,inventory,alive,hh]

theorem regular (hl : 1 ≤ L) (hu : L ≤ K) : Regular (K+1) (stockR K L) := by
  have ht : 2 ≤ K+1 := by omega
  obtain ⟨hp,he⟩ := scaling_data hl hu
  obtain ⟨hn,hg,hs⟩ := (exists_symmetric_scaling_iff ht (stockR K L)).mp
    ⟨alive K L,fun i _ _ => by unfold alive; split <;> norm_num,hp,he⟩
  exact ⟨ht,hn,hg,hs⟩

theorem tail_eq (hl : 1 ≤ L) (hu : L ≤ K) {i} (hi : i ∈ Icc 1 K) :
    tailMass (K+1) (stockR K L) i = (degree K L i:ℝ) := by
  obtain ⟨hp,he⟩ := scaling_data hl hu
  obtain ⟨ha,hb⟩ := mem_Icc.mp hi
  exact ((unique_symmetric_scaling (regular hl hu).size hp he).1 i ha hb).symm.trans
    (degree_sum ha hb hl hu)

theorem letter_eq (hl : 1 ≤ L) (hu : L ≤ K) {i} (hi : i ∈ Icc 1 K) :
    letterMass (K+1) (stockR K L) i = alive K L i := by
  obtain ⟨hp,he⟩ := scaling_data hl hu
  obtain ⟨ha,hb⟩ := mem_Icc.mp hi
  exact ((unique_symmetric_scaling (regular hl hu).size hp he).2 i ha hb).symm

theorem kernel_eq (hl : 1 ≤ L) (hu : L ≤ K) {i j}
    (hi : i ∈ Icc 1 K) (hj : j ∈ Icc 1 K) :
    transitionKernel (K+1) (stockR K L) i j =
      if j ∈ Icc L K ∧ K+1 ≤ i+j then (1:ℝ)/degree K L i else 0 := by
  rw [transitionKernel,letter_eq hl hu hj,tail_eq hl hu hi,alive]
  split_ifs <;> first | rfl | simp_all

theorem scale_eq (hl : 1 ≤ L) (hu : L ≤ K) :
    scaleFactor (K+1) (stockR K L) = ((K+1-L:ℕ):ℝ) := by
  rw [← tailMass_top (regular hl hu).size,Nat.add_sub_cancel,
    tail_eq hl hu (mem_Icc.mpr ⟨by omega,le_rfl⟩),degree,min_eq_right (by omega)]

lemma peak (hl : 1 ≤ L) (hu : L ≤ K) :
    ∀ z ∈ Icc 1 K, letterMass (K+1) (stockR K L) z ≤ 1 := by
  intro z hz
  rw [letter_eq hl hu hz,alive]
  split <;> simp

theorem short_cost (hl : 1 ≤ L) (hu : L ≤ K) (u : ℕ) :
    shortCost (K+1) (stockR K L) u ≤ K := by
  have h := (regular hl hu).cancel_short u zero_le_one (peak hl hu) (fun _ => 0)
    (by simp) (by simp) (fun _ _ z hz _ => by simpa using peak hl hu z hz)
  have he : ((K+1-L:ℕ):ℝ) ≤ K := by exact_mod_cast (show K+1-L ≤ K by omega)
  apply le_trans _ he
  simpa [shortCost,scale_eq hl hu] using h

end
end RulerInterval
#print axioms RulerInterval.short_cost
#print axioms RulerInterval.kernel_eq
