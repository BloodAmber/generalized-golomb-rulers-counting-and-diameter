import Counting.LowerBounds.ShannonWalk

noncomputable section
namespace RulerInterval.Shannon
open Finset Real
variable {D : Finset ℕ} {P : ℕ → ℕ → ℝ} {d : ℕ → ℝ} {m : ℕ}

variable {W : ℕ → List ℕ → ℝ}

def flowEntropy (D : Finset ℕ) (d : ℕ → ℝ) (E : ℕ → ℕ → ℝ) :=
  ∑ i ∈ D, ((∑ j ∈ D, info (E i j)) - info (d i))

lemma Law.flow (h : Law D P W) {E : ℕ → ℕ → ℝ}
    (he : ∀ i ∈ D, ∀ j ∈ D, d i * P i j = E i j) :
    (∑ i ∈ D, d i * rate D P i) = flowEntropy D d E := by
  apply sum_congr rfl
  intro i hi
  rw [eq_sub_iff_add_eq]
  have hh : ∑ j ∈ D, info (E i j) = ∑ j ∈ D, info (d i * P i j) :=
    sum_congr rfl (fun j hj => by rw [he i hi j hj])
  rw [hh]
  simp only [product,sum_add_distrib,← mul_sum,h.row i hi,mul_one,rate,add_comm]

theorem Law.count (h : Law D P W) {E : ℕ → ℕ → ℝ}
    (he : ∀ i ∈ D, ∀ j ∈ D, d i * P i j = E i j)
    (hd : ∀ j ∈ D, (∑ i ∈ D, d i * P i j) = d j)
    (hp : ∀ i ∈ D, 0 ≤ d i)
    {N k : ℕ} (hn : 1 ≤ N) (hk : 1 ≤ k) (hs : D.card ≤ k) {ε : ℝ}
    (hg : ∀ i ∈ D, ∃ G : Finset (List ℕ), G ⊆ words D m ∧
      1-ε ≤ ∑ g ∈ G, W i g ∧ G.card ≤ N) :
    m * flowEntropy D d E ≤ (∑ i ∈ D, d i) * (log N + 1 + ε*(m*log k)) := by
  rw [← h.flow he,← h.stationary hd,sum_mul]
  apply sum_le_sum
  intro i hi
  obtain ⟨G,hG,hm,hc⟩ := hg i hi
  have ht : (words D m).card ≤ k^m := by
    rw [word_count]
    exact Nat.pow_le_pow_left hs m
  have hu := retained (p:=W i) (fun g h' => h.nonneg i hi g (mem_words.mp h').1)
    (h.total m i hi) hG hm (by exact_mod_cast hn : (1:ℝ) ≤ N)
    (by exact_mod_cast one_le_pow₀ hk (n:=m) : (1:ℝ) ≤ ((k^m:ℕ):ℝ))
    (Nat.cast_le.mpr hc) (Nat.cast_le.mpr ht)
  rw [Nat.cast_pow,log_pow] at hu
  exact mul_le_mul_of_nonneg_left hu (hp i hi)

end RulerInterval.Shannon
#print axioms RulerInterval.Shannon.Law.count
