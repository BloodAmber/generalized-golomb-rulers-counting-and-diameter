import Counting.Complements.PoolBounds
import Diameter.Rejection.ComplementBand
namespace ComplementPairs
open Adjacency Finset Sharpness

lemma population_step {K i : ℕ} {b : ℕ → ℕ} (hi : 1 ≤ i) (ht : 2*(i+1)<K+1) (hp : 0 < b i)
    (hn : 0 < (validWords (K+1) (inventoryList b K)).length) :
    population K b (i+1) + b i = population K b i + b (K-i) := by
  have h := (max_le_iff.mp (population_bounds K b hi (by omega) hn)).1
  have he : Icc (K+1-(i+1)) K = insert (K-i) (Icc (K+1-i) K) := by
    ext j; simp only [mem_insert,mem_Icc]; omega
  have hl : Icc 1 (i+1-1) = insert i (Icc 1 (i-1)) := by
    ext j; simp only [mem_insert,mem_Icc]; omega
  unfold population at *
  rw [he,hl,sum_insert (by simp only [mem_Icc]; omega),
    sum_insert (by simp only [mem_Icc]; omega)]

  omega

theorem population_surplus {K i : ℕ} {b : ℕ → ℕ} {d : ℝ}
    (hn : 0 < (validWords (K+1) (inventoryList b K)).length)
    (hd : 0 < d)
    (gap : ∀ j, middle K j → d ≤ (b j:ℝ) ∧ (b j:ℝ)+d ≤ b (K+1-j))
    (hk : 48 ≤ K) (hi : 7*K ≤ 24*i) (ht : 3*i ≤ K) :
    (K:ℝ)/48*d ≤ (population K b i:ℝ) - b i := by
  let m := (K+3)/4
  have hm : K ≤ 4*m ∧ 4*m ≤ K+3 := by unfold m; omega
  have aux : ∀ j ≥ m, 3*j ≤ K →
      ((j:ℝ)-m)*d ≤ (population K b j:ℝ) - b j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro h
      have h0 := (max_le_iff.mp (population_bounds K b (i:=m) (by omega) (by omega) hn)).1
      simp only [sub_self,zero_mul,sub_nonneg]
      exact_mod_cast h0
    | succ j hj ih =>
      intro h
      have hp : 0 < b j := by
        exact_mod_cast (hd.trans_le (gap j ⟨by omega,by omega⟩).1)
      have he := population_step (K:=K) (i:=j) (by omega) (by omega) hp hn
      have he' : (population K b (j+1):ℝ) + b j = (population K b j:ℝ) + b (K-j) := by
        exact_mod_cast he
      have hg := (gap (j+1) ⟨by omega,h⟩).2
      rw [show K+1-(j+1) = K-j by omega] at hg
      rw [Nat.cast_succ]
      linarith [ih (by omega)]
  have hmi : (K:ℝ)/48 ≤ (i:ℝ)-m := by
    have h : (K:ℝ)+48*m ≤ 48*i := by exact_mod_cast (show K+48*m ≤ 48*i by omega)
    linarith
  exact (mul_le_mul_of_nonneg_right hmi hd.le).trans (aux i (by omega) ht)

def band (K : ℕ) := Icc ((7*K+23)/24) (K/3)

lemma band_bounds {K : ℕ} (hk : 600 ≤ K) :
    K ≤ 25*(band K).card ∧ (band K).card ≤ K := by
  unfold band
  rw [Nat.card_Icc]
  omega

open Filter in
theorem band_surplus {p c : ℝ} {f : ℕ → ℕ} (hp : 1 < p) (hc : 0 < c)
    (hf : Superlinear.Growth f p c) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ K : ℕ in atTop,
      0 < (validWords (K+1) (inventoryList f K)).length →
      ∀ i ∈ band K, 1 ≤ i ∧ 2*i<K+1 ∧ a*(K:ℝ)^p ≤ f i ∧
        (f i:ℝ)+a*(K:ℝ)^p ≤ f (K+1-i) ∧
        (K:ℝ)/48*(a*(K:ℝ)^p) ≤ (population K f i:ℝ) - f i := by
  obtain ⟨a,ha,hg⟩ := complement_gap hp hc hf
  refine ⟨a,ha,?_⟩
  filter_upwards [hg,eventually_ge_atTop 600] with K gap hk hn i hi
  obtain ⟨hl,hr⟩ := mem_Icc.mp hi
  have hm : middle K i := ⟨by omega,by omega⟩
  exact ⟨by omega,by omega,(gap i hm).1,(gap i hm).2,
    population_surplus hn (by positivity) gap (by omega) (by omega) (by omega)⟩

end ComplementPairs
#print axioms ComplementPairs.band_surplus
#print axioms ComplementPairs.band_bounds
