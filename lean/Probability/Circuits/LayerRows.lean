import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

noncomputable section
open Classical Finset Matrix

namespace LayerRows

def M (K t : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j =>
    (if i = j then ((i.val : ℝ) + 1) else 0) -
      (if K + 1 < (i.val + 1) + (j.val + 1) ∨
          (K + 1 = (i.val + 1) + (j.val + 1) ∧ t < i.val + 1) then (1 : ℝ) else 0)

private def cond (K t : ℕ) (i j : Fin K) : Prop :=
  K + 1 < (i.val + 1) + (j.val + 1) ∨
    (K + 1 = (i.val + 1) + (j.val + 1) ∧ t ≤ i.val + 1)

private lemma cond_iff_pred {K t : ℕ} (ht2 : 2 ≤ t) (i j : Fin K) :
    (K + 1 < (i.val + 1) + (j.val + 1) ∨
        (K + 1 = (i.val + 1) + (j.val + 1) ∧ t - 1 < i.val + 1)) ↔
      cond K t i j := by
  unfold cond
  omega

private lemma card_fin_Ico (K a b : ℕ) (hb : b ≤ K) :
    (Finset.univ.filter fun i : Fin K => a ≤ i.val ∧ i.val < b).card = b - a := by
  have hbij : (Finset.univ.filter fun i : Fin K => a ≤ i.val ∧ i.val < b).card =
      (Finset.Ico a b).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      exact ⟨⟨n, by omega⟩, by simp [hn.1, hn.2], rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma row_eq {K t : ℕ} (ht2 : 2 ≤ t) (htK : t ≤ K) {x : Fin K → ℝ}
    (hx : (M K (t - 1)).mulVec x = Pi.single ⟨t - 1, by omega⟩ (1 : ℝ)) (i : Fin K) :
    ((i.val : ℝ) + 1) * x i - ∑ j : Fin K, (if cond K t i j then x j else 0) =
      if i.val + 1 = t then (1 : ℝ) else 0 := by
  have hi := congr_fun hx i
  simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.single_apply] at hi
  have hlhs :
      ∑ j : Fin K,
        ((if i = j then ((i.val : ℝ) + 1) else 0) -
          (if K + 1 < (i.val + 1) + (j.val + 1) ∨
              (K + 1 = (i.val + 1) + (j.val + 1) ∧ t - 1 < i.val + 1) then (1 : ℝ) else 0)) * x j =
      ((i.val : ℝ) + 1) * x i - ∑ j : Fin K, (if cond K t i j then x j else 0) := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    · simp [ite_mul, zero_mul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [if_congr (cond_iff_pred ht2 i j) rfl rfl]
      split_ifs <;> simp
  have hrhs :
      (if i = ⟨t - 1, by omega⟩ then (1 : ℝ) else 0) =
        if i.val + 1 = t then (1 : ℝ) else 0 := by
    by_cases h : i.val + 1 = t
    · have hi' : i = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [if_pos hi', if_pos h]
    · have hi' : i ≠ ⟨t - 1, by omega⟩ := by
        intro heq
        have := congr_arg Fin.val heq
        simp at this
        omega
      rw [if_neg hi', if_neg h]
  rw [← hlhs, ← hrhs]
  exact hi

private lemma sum_rows_eq {K t : ℕ} (ht2 : 2 ≤ t) (htK : t ≤ K) {x : Fin K → ℝ}
    (hx : (M K (t - 1)).mulVec x = Pi.single ⟨t - 1, by omega⟩ (1 : ℝ))
    (S : Finset (Fin K)) (hS : ⟨t - 1, by omega⟩ ∈ S) :
    ∑ j : Fin K,
      ((if j ∈ S then ((j.val : ℝ) + 1) else 0) -
        ((S.filter fun i => cond K t i j).card : ℝ)) * x j = 1 := by
  have hsum :
      ∑ i ∈ S, (((i.val : ℝ) + 1) * x i - ∑ j : Fin K, if cond K t i j then x j else 0) =
      ∑ i ∈ S, if i.val + 1 = t then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ => row_eq ht2 htK hx i
  have hrhs : (∑ i ∈ S, if i.val + 1 = t then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨t - 1, by omega⟩]
    · simp [show t - 1 + 1 = t by omega]
    · intro i _ hne
      have : i.val + 1 ≠ t := by
        intro h
        exact hne (Fin.ext (by dsimp; omega))
      simp [this]
    · intro hnot
      exact absurd hS hnot
  rw [hrhs] at hsum
  rw [Finset.sum_sub_distrib] at hsum
  have h1 :
      ∑ i ∈ S, ((i.val : ℝ) + 1) * x i =
      ∑ j : Fin K, (if j ∈ S then ((j.val : ℝ) + 1) else 0) * x j := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp
  have h2 :
      ∑ i ∈ S, ∑ j : Fin K, (if cond K t i j then x j else 0) =
      ∑ j : Fin K, ((S.filter fun i => cond K t i j).card : ℝ) * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, ← Finset.sum_sub_distrib] at hsum
  refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans hsum
  ring

theorem sum_tail_eq_one {K t : ℕ} (ht2 : 2 ≤ t) (htK : t ≤ K) {x : Fin K → ℝ}
    (hx : (M K (t - 1)).mulVec x = Pi.single ⟨t - 1, by omega⟩ (1 : ℝ)) :
    ∑ j : Fin K, (if K + 1 - t < j.val + 1 then x j else 0) = 1 := by
  have h := sum_rows_eq ht2 htK hx Finset.univ (Finset.mem_univ _)
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : K + 1 - t < j.val + 1
  · have hfilt :
        (Finset.univ.filter fun i : Fin K => cond K t i j) =
        (Finset.univ.filter fun i : Fin K => K - j.val ≤ i.val ∧ i.val < K) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cond]
      omega
    rw [hfilt, card_fin_Ico K (K - j.val) K le_rfl]
    have hsub : K - (K - j.val) = j.val := by omega
    rw [hsub]
    simp [hj]
  · have hfilt :
        (Finset.univ.filter fun i : Fin K => cond K t i j) =
        (Finset.univ.filter fun i : Fin K => K - (j.val + 1) ≤ i.val ∧ i.val < K) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cond]
      omega
    rw [hfilt, card_fin_Ico K (K - (j.val + 1)) K le_rfl]
    have hsub : K - (K - (j.val + 1)) = j.val + 1 := by omega
    rw [hsub]
    simp [hj]

theorem layer_row_entry_lt {K t : ℕ} (ht2 : 2 ≤ t) (htK : t ≤ K)
    (hlt : t < K + 1 - t) {x : Fin K → ℝ}
    (hx : (M K (t - 1)).mulVec x = Pi.single ⟨t - 1, by omega⟩ (1 : ℝ)) :
    let l : ℕ := K + 1 - t
    x ⟨K - t, by omega⟩ = ((l : ℝ) + 1) / ((l : ℝ) * ((t : ℝ) - 1)) := by
  intro l
  have hl_eq : l = K + 1 - t := rfl
  have htail := sum_tail_eq_one ht2 htK hx
  let S : Finset (Fin K) := Finset.univ.filter fun i : Fin K => t ≤ i.val + 1 ∧ i.val + 1 ≤ l
  have hmemS : ⟨t - 1, by omega⟩ ∈ S := by
    simp [S]
    omega
  have hS := sum_rows_eq ht2 htK hx S hmemS
  have hmid :
      ((t : ℝ) - 1) * (∑ j : Fin K, if t ≤ j.val + 1 ∧ j.val + 1 ≤ l then x j else 0) -
        ((l : ℝ) - (t : ℝ) + 1) * (∑ j : Fin K, if l < j.val + 1 then x j else 0) = 1 := by
    refine Eq.trans ?_ hS
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : j.val + 1 < t
    · have hfilt : S.filter (fun i => cond K t i j) = ∅ := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty,
          iff_false, cond]
        omega
      have hnotS : j ∉ S := by simp [S]; omega
      have hnotl : ¬ l < j.val + 1 := by omega
      have hnotmid : ¬ (t ≤ j.val + 1 ∧ j.val + 1 ≤ l) := by omega
      rw [hfilt, if_neg hnotmid, if_neg hnotl, if_neg hnotS]
      simp
    · by_cases h2 : j.val + 1 ≤ l
      · have hfilt :
            S.filter (fun i => cond K t i j) =
            Finset.univ.filter (fun i : Fin K => K - (j.val + 1) ≤ i.val ∧ i.val < l) := by
          ext i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, cond]
          omega
        rw [hfilt, card_fin_Ico K (K - (j.val + 1)) l (by omega)]
        have hjS : j ∈ S := by simp [S]; omega
        have hnotl : ¬ l < j.val + 1 := by omega
        have hmidj : t ≤ j.val + 1 ∧ j.val + 1 ≤ l := by omega
        have hcard' : ((l - (K - (j.val + 1)) : ℕ) : ℝ) = ((j.val : ℝ) + 1) - ((t : ℝ) - 1) := by
          have hnat : l - (K - (j.val + 1)) + (t - 1) = j.val + 1 := by omega
          have hcast : ((l - (K - (j.val + 1)) : ℕ) : ℝ) + ((t - 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) := by
            exact_mod_cast hnat
          have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          push_cast at hcast
          linarith
        rw [if_pos hmidj, if_neg hnotl, if_pos hjS, hcard']
        ring
      · have hfilt :
            S.filter (fun i => cond K t i j) =
            Finset.univ.filter (fun i : Fin K => t - 1 ≤ i.val ∧ i.val < l) := by
          ext i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, cond]
          omega
        rw [hfilt, card_fin_Ico K (t - 1) l (by omega)]
        have hnotS : j ∉ S := by simp [S]; omega
        have hlj : l < j.val + 1 := by omega
        have hnotmid : ¬ (t ≤ j.val + 1 ∧ j.val + 1 ≤ l) := by omega
        have hcard' : ((l - (t - 1) : ℕ) : ℝ) = (l : ℝ) - (t : ℝ) + 1 := by
          have hnat : l - (t - 1) + (t - 1) = l := by omega
          have hcast : ((l - (t - 1) : ℕ) : ℝ) + ((t - 1 : ℕ) : ℝ) = (l : ℝ) := by
            exact_mod_cast hnat
          have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          linarith
        rw [if_neg hnotmid, if_pos hlj, if_neg hnotS, hcard']
        ring
  rw [htail, mul_one] at hmid
  have hrowl := row_eq ht2 htK hx ⟨K - t, by omega⟩
  have hrowl_val : ((⟨K - t, by omega⟩ : Fin K).val : ℝ) + 1 = (l : ℝ) := by
    have : K - t + 1 = l := by omega
    exact_mod_cast this
  have hrowl_ne : (⟨K - t, by omega⟩ : Fin K).val + 1 ≠ t := by simp; omega
  rw [hrowl_val, if_neg hrowl_ne] at hrowl
  have hrowl_sum :
      (∑ j : Fin K, if cond K t ⟨K - t, by omega⟩ j then x j else 0) =
      (∑ j : Fin K, if t ≤ j.val + 1 ∧ j.val + 1 ≤ l then x j else 0) +
      (∑ j : Fin K, if l < j.val + 1 then x j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcond : cond K t ⟨K - t, by omega⟩ j ↔ t ≤ j.val + 1 := by
      simp [cond]
      omega
    rw [if_congr hcond rfl rfl]
    by_cases h1 : t ≤ j.val + 1
    · by_cases h2 : j.val + 1 ≤ l
      · have : ¬ l < j.val + 1 := by omega
        simp [h1, h2, this]
      · have : l < j.val + 1 := by omega
        simp [h1, h2, this]
    · have : ¬ l < j.val + 1 := by omega
      simp [h1, this]
  rw [hrowl_sum, htail] at hrowl
  have hl_ne : (l : ℝ) ≠ 0 := by
    have : 0 < l := by omega
    positivity
  have ht_ne : (t : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    linarith
  field_simp [hl_ne, ht_ne]
  nlinarith

theorem layer_row_entry_eq {K t : ℕ} (ht2 : 2 ≤ t) (htK : t ≤ K)
    (heq : t = K + 1 - t) {x : Fin K → ℝ}
    (hx : (M K (t - 1)).mulVec x = Pi.single ⟨t - 1, by omega⟩ (1 : ℝ)) :
    x ⟨K - t, by omega⟩ = 2 / ((t : ℝ) - 1) := by
  have htail := sum_tail_eq_one ht2 htK hx
  have hrow := row_eq ht2 htK hx ⟨K - t, by omega⟩
  have hval : ((⟨K - t, by omega⟩ : Fin K).val : ℝ) + 1 = (t : ℝ) := by
    have : K - t + 1 = t := by omega
    exact_mod_cast this
  have hite : (⟨K - t, by omega⟩ : Fin K).val + 1 = t := by simp; omega
  rw [hval, if_pos hite] at hrow
  have hsum :
      (∑ j : Fin K, if cond K t ⟨K - t, by omega⟩ j then x j else 0) =
      x ⟨K - t, by omega⟩ + ∑ j : Fin K, if K + 1 - t < j.val + 1 then x j else 0 := by
    have hsingle : x ⟨K - t, by omega⟩ =
        ∑ j : Fin K, if j = ⟨K - t, by omega⟩ then x j else 0 := by
      simp
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcond : cond K t ⟨K - t, by omega⟩ j ↔ t ≤ j.val + 1 := by
      simp [cond]
      omega
    rw [if_congr hcond rfl rfl]
    by_cases hj : j = ⟨K - t, by omega⟩
    · subst hj
      simp [show t ≤ K - t + 1 by omega, show ¬ K + 1 - t < K - t + 1 by omega]
    · have hjval : j.val ≠ K - t := fun h => hj (Fin.ext h)
      by_cases h1 : t ≤ j.val + 1
      · have h2 : K + 1 - t < j.val + 1 := by omega
        simp [hj, h1, h2]
      · have h2 : ¬ K + 1 - t < j.val + 1 := by omega
        simp [hj, h1, h2]
  rw [hsum, htail] at hrow
  have ht_ne : (t : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    linarith
  field_simp [ht_ne]
  linarith

theorem layer_row_entry_gt {K t : ℕ} (ht2 : 2 ≤ t) (htK : t ≤ K)
    (hgt : K + 1 - t < t) {x : Fin K → ℝ}
    (hx : (M K (t - 1)).mulVec x = Pi.single ⟨t - 1, by omega⟩ (1 : ℝ)) :
    let l : ℕ := K + 1 - t
    x ⟨K - t, by omega⟩ = ((l : ℝ) - 1) / ((l : ℝ) * (t : ℝ) + 1) := by
  intro l
  have hl_eq : l = K + 1 - t := rfl
  have htail := sum_tail_eq_one ht2 htK hx
  have hrowl := row_eq ht2 htK hx ⟨K - t, by omega⟩
  have hrowl_val : ((⟨K - t, by omega⟩ : Fin K).val : ℝ) + 1 = (l : ℝ) := by
    have : K - t + 1 = l := by omega
    exact_mod_cast this
  have hrowl_ne : (⟨K - t, by omega⟩ : Fin K).val + 1 ≠ t := by simp; omega
  rw [hrowl_val, if_neg hrowl_ne] at hrowl
  have hrowl_sum :
      (∑ j : Fin K, if cond K t ⟨K - t, by omega⟩ j then x j else 0) =
      ∑ j : Fin K, if t < j.val + 1 then x j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcond : cond K t ⟨K - t, by omega⟩ j ↔ t < j.val + 1 := by
      simp [cond]
      omega
    rw [if_congr hcond rfl rfl]
  rw [hrowl_sum] at hrowl
  have hsplit :
      (∑ j : Fin K, if l < j.val + 1 then x j else 0) =
      (∑ j : Fin K, if l < j.val + 1 ∧ j.val + 1 ≤ t then x j else 0) +
      (∑ j : Fin K, if t < j.val + 1 then x j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : l < j.val + 1
    · by_cases h2 : j.val + 1 ≤ t
      · have : ¬ t < j.val + 1 := by omega
        simp [h1, h2, this]
      · have : t < j.val + 1 := by omega
        simp [h1, h2, this]
    · have : ¬ t < j.val + 1 := by omega
      simp [h1, this]
  let S : Finset (Fin K) := Finset.univ.filter fun i : Fin K => l < i.val + 1 ∧ i.val + 1 ≤ t
  have hmemS : ⟨t - 1, by omega⟩ ∈ S := by
    simp [S]
    omega
  have hS := sum_rows_eq ht2 htK hx S hmemS
  have hmid :
      (l : ℝ) * (∑ j : Fin K, if l < j.val + 1 ∧ j.val + 1 ≤ t then x j else 0) -
        x ⟨K - t, by omega⟩ -
        ((t : ℝ) - (l : ℝ)) * (∑ j : Fin K, if t < j.val + 1 then x j else 0) = 1 := by
    refine Eq.trans ?_ hS
    have hsingle : x ⟨K - t, by omega⟩ =
        ∑ j : Fin K, if j = ⟨K - t, by omega⟩ then x j else 0 := by
      simp
    rw [hsingle, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : j.val + 1 < l
    · have hfilt : S.filter (fun i => cond K t i j) = ∅ := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty,
          iff_false, cond]
        omega
      have hnotS : j ∉ S := by simp [S]; omega
      have hne : j ≠ ⟨K - t, by omega⟩ := fun h => by
        have := congr_arg Fin.val h; simp at this; omega
      have hnotmid : ¬ (l < j.val + 1 ∧ j.val + 1 ≤ t) := by omega
      have hnott : ¬ t < j.val + 1 := by omega
      rw [hfilt, if_neg hnotmid, if_neg hne, if_neg hnott, if_neg hnotS]
      simp
    · by_cases h2 : j.val + 1 = l
      · have hjeq : j = ⟨K - t, by omega⟩ := Fin.ext (by dsimp; omega)
        have hfilt :
            S.filter (fun i => cond K t i j) =
            Finset.univ.filter (fun i : Fin K => t - 1 ≤ i.val ∧ i.val < t) := by
          ext i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, cond]
          omega
        rw [hfilt, card_fin_Ico K (t - 1) t (by omega)]
        have hsub : t - (t - 1) = 1 := by omega
        rw [hsub]
        have hnotS : j ∉ S := by simp [S]; omega
        have hnotmid : ¬ (l < j.val + 1 ∧ j.val + 1 ≤ t) := by omega
        have hnott : ¬ t < j.val + 1 := by omega
        rw [if_neg hnotmid, if_pos hjeq, if_neg hnott, if_neg hnotS]
        simp
      · by_cases h3 : j.val + 1 ≤ t
        · have hfilt :
              S.filter (fun i => cond K t i j) =
              Finset.univ.filter (fun i : Fin K => K - j.val ≤ i.val ∧ i.val < t) := by
            ext i
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, cond]
            omega
          rw [hfilt, card_fin_Ico K (K - j.val) t (by omega)]
          have hjS : j ∈ S := by simp [S]; omega
          have hne : j ≠ ⟨K - t, by omega⟩ := fun h => by
            have := congr_arg Fin.val h; simp at this; omega
          have hmidj : l < j.val + 1 ∧ j.val + 1 ≤ t := by omega
          have hnott : ¬ t < j.val + 1 := by omega
          have hcard' : ((t - (K - j.val) : ℕ) : ℝ) = ((j.val : ℝ) + 1) - (l : ℝ) := by
            have hnat : t - (K - j.val) + l = j.val + 1 := by omega
            have hcast : ((t - (K - j.val) : ℕ) : ℝ) + (l : ℝ) = ((j.val + 1 : ℕ) : ℝ) := by
              exact_mod_cast hnat
            push_cast at hcast
            linarith
          rw [if_pos hmidj, if_neg hne, if_neg hnott, if_pos hjS, hcard']
          ring
        · have hfilt :
              S.filter (fun i => cond K t i j) =
              Finset.univ.filter (fun i : Fin K => l ≤ i.val ∧ i.val < t) := by
            ext i
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, cond]
            omega
          rw [hfilt, card_fin_Ico K l t (by omega)]
          have hnotS : j ∉ S := by simp [S]; omega
          have hne : j ≠ ⟨K - t, by omega⟩ := fun h => by
            have := congr_arg Fin.val h; simp at this; omega
          have hnotmid : ¬ (l < j.val + 1 ∧ j.val + 1 ≤ t) := by omega
          have htj : t < j.val + 1 := by omega
          have hcard' : ((t - l : ℕ) : ℝ) = (t : ℝ) - (l : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          rw [if_neg hnotmid, if_neg hne, if_pos htj, if_neg hnotS, hcard']
          ring
  have hden : (l : ℝ) * (t : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]
  nlinarith

theorem layer_row_entry {K t : ℕ} (ht2 : 2 ≤ t) (htK : t ≤ K) {x : Fin K → ℝ}
    (hx : (M K (t - 1)).mulVec x = Pi.single ⟨t - 1, by omega⟩ (1 : ℝ)) :
    let l : ℕ := K + 1 - t
    x ⟨K - t, by omega⟩ =
      if t < l then ((l : ℝ) + 1) / ((l : ℝ) * ((t : ℝ) - 1))
      else if t = l then 2 / ((t : ℝ) - 1)
      else ((l : ℝ) - 1) / ((l : ℝ) * (t : ℝ) + 1) := by
  intro l
  by_cases hlt : t < l
  · rw [if_pos hlt]
    exact layer_row_entry_lt ht2 htK hlt hx
  · rw [if_neg hlt]
    by_cases heq : t = l
    · rw [if_pos heq]
      exact layer_row_entry_eq ht2 htK heq hx
    · rw [if_neg heq]
      have hgt : K + 1 - t < t := by omega
      exact layer_row_entry_gt ht2 htK hgt hx

#print axioms layer_row_entry

end LayerRows
