import Probability.Euler.LMGraph

noncomputable section
open Classical Finset TourFiber
namespace LMGraph

variable {K t : ℕ}

private theorem card_fin_Ico (n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    Nat.card {x : Fin n // a ≤ x.val ∧ x.val < b} = b - a := by
  let e : {x : Fin n // a ≤ x.val ∧ x.val < b} ≃ Fin (b - a) :=
    { toFun := fun x => ⟨x.val.val - a, by have := x.property; omega⟩
      invFun := fun k => ⟨⟨a + k.val, by have := k.isLt; omega⟩, by dsimp; have := k.isLt; omega⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Fin.ext
        have := x.property
        dsimp
        omega
      right_inv := fun k => by
        apply Fin.ext
        dsimp
        omega }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem sum_fin_succ (n : ℕ) :
    ∑ i : Fin n, (i.val + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih]
    have h : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by omega)]

theorem out_degree (hK : 2 ≤ K) (ht : t ≤ K) (b U : ℕ) (v : Vertex K t) :
    Nat.card {e : (graph hK t b U).Arc // e.val.1 = v} =
      if num v ≤ K then num v else t := by
  let e1 : {e : (graph hK t b U).Arc // e.val.1 = v} ≃ {w : Vertex K t // edge v w} :=
    { toFun := fun x => ⟨x.val.val.2, by simpa [graph, x.property] using x.val.property⟩
      invFun := fun w => ⟨⟨(v, w.val), w.property⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨u, w⟩, he⟩, h⟩
        change u = v at h
        subst h
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e1]
  by_cases hv : num v ≤ K
  · rw [if_pos hv]
    by_cases hvt : num v ≤ t
    · have ht0 : t ≠ 0 := by unfold num at hvt; omega
      have hcard : K + (if t = 0 then 0 else 1) = K + 1 := by simp [ht0]
      have hiff : ∀ w : Vertex K t, edge v w ↔ K + 1 - num v ≤ w.val ∧ w.val < K + 1 := by
        intro w
        have hwlt : w.val < K + 1 := by have := w.isLt; omega
        unfold edge num at *
        omega
      let e2 : {w : Vertex K t // edge v w} ≃
          {w : Vertex K t // K + 1 - num v ≤ w.val ∧ w.val < K + 1} :=
        Equiv.subtypeEquivRight hiff
      rw [Nat.card_congr e2, card_fin_Ico _ _ _ (by unfold num at *; omega) (by omega)]
      unfold num at *
      omega
    · have hiff : ∀ w : Vertex K t, edge v w ↔ K - num v ≤ w.val ∧ w.val < K := by
        intro w
        unfold edge num at *
        omega
      let e2 : {w : Vertex K t // edge v w} ≃
          {w : Vertex K t // K - num v ≤ w.val ∧ w.val < K} :=
        Equiv.subtypeEquivRight hiff
      rw [Nat.card_congr e2, card_fin_Ico _ _ _ (by unfold num at *; omega) (by omega)]
      unfold num at *
      omega
  · rw [if_neg hv]
    have hvlt := v.isLt
    have ht0 : t ≠ 0 := by
      intro h0
      simp only [h0, ↓reduceIte, add_zero] at hvlt
      unfold num at hv
      omega
    have hvK : num v = K + 1 := by
      simp only [ht0, ↓reduceIte] at hvlt
      unfold num at *
      omega
    have hiff : ∀ w : Vertex K t, edge v w ↔ K - t ≤ w.val ∧ w.val < K := by
      intro w
      unfold edge num at *
      omega
    let e2 : {w : Vertex K t // edge v w} ≃
        {w : Vertex K t // K - t ≤ w.val ∧ w.val < K} :=
      Equiv.subtypeEquivRight hiff
    rw [Nat.card_congr e2, card_fin_Ico _ _ _ (by omega) (by omega)]
    omega

theorem in_degree (hK : 2 ≤ K) (ht : t ≤ K) (b U : ℕ) (v : Vertex K t) :
    Nat.card {e : (graph hK t b U).Arc // e.val.2 = v} =
      if num v ≤ K then num v else t := by
  let e1 : {e : (graph hK t b U).Arc // e.val.2 = v} ≃ {u : Vertex K t // edge u v} :=
    { toFun := fun x => ⟨x.val.val.1, by simpa [graph, x.property] using x.val.property⟩
      invFun := fun u => ⟨⟨(u.val, v), u.property⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨u, w⟩, he⟩, h⟩
        change w = v at h
        subst h
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e1]
  by_cases hv : num v ≤ K
  · rw [if_pos hv]
    by_cases htv : K + 1 ≤ t + num v
    · have ht0 : t ≠ 0 := by omega
      have hiff : ∀ u : Vertex K t, edge u v ↔ K + 1 - num v ≤ u.val ∧ u.val < K + 1 := by
        intro u
        have hult : u.val < K + 1 := by have := u.isLt; simp only [ht0, ↓reduceIte] at this; exact this
        unfold edge num at *
        omega
      let e2 : {u : Vertex K t // edge u v} ≃
          {u : Vertex K t // K + 1 - num v ≤ u.val ∧ u.val < K + 1} :=
        Equiv.subtypeEquivRight hiff
      rw [Nat.card_congr e2, card_fin_Ico _ _ _ (by unfold num at *; omega) (by simp [ht0])]
      unfold num at *
      omega
    · have hiff : ∀ u : Vertex K t, edge u v ↔ K - num v ≤ u.val ∧ u.val < K := by
        intro u
        unfold edge num at *
        omega
      let e2 : {u : Vertex K t // edge u v} ≃
          {u : Vertex K t // K - num v ≤ u.val ∧ u.val < K} :=
        Equiv.subtypeEquivRight hiff
      rw [Nat.card_congr e2, card_fin_Ico _ _ _ (by unfold num at *; omega) (by omega)]
      unfold num at *
      omega
  · rw [if_neg hv]
    have hvlt := v.isLt
    have ht0 : t ≠ 0 := by
      intro h0
      simp only [h0, ↓reduceIte, add_zero] at hvlt
      unfold num at hv
      omega
    have hvK : num v = K + 1 := by
      simp only [ht0, ↓reduceIte] at hvlt
      unfold num at *
      omega
    have hiff : ∀ u : Vertex K t, edge u v ↔ 0 ≤ u.val ∧ u.val < t := by
      intro u
      unfold edge num at *
      omega
    let e2 : {u : Vertex K t // edge u v} ≃
        {u : Vertex K t // 0 ≤ u.val ∧ u.val < t} :=
      Equiv.subtypeEquivRight hiff
    rw [Nat.card_congr e2, card_fin_Ico _ _ _ (by omega) (by simp only [ht0, ↓reduceIte]; omega)]
    omega

theorem arc_card (hK : 2 ≤ K) (ht : t ≤ K) (b U : ℕ) :
    Nat.card (graph hK t b U).Arc = K * (K + 1) / 2 + t := by
  let G := graph hK t b U
  let e : G.Arc ≃ Σ v : Vertex K t, {a : G.Arc // a.val.1 = v} :=
    { toFun := fun a => ⟨a.val.1, ⟨a, rfl⟩⟩
      invFun := fun p => p.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨v, ⟨a, rfl⟩⟩
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum : ∀ v : Vertex K t,
      Fintype.card {a : G.Arc // a.val.1 = v} = if num v ≤ K then num v else t := by
    intro v
    rw [← Nat.card_eq_fintype_card]
    exact out_degree hK ht b U v
  simp_rw [hsum]
  by_cases ht0 : t = 0
  · subst ht0
    have h1 : ∀ v : Vertex K 0, (if num v ≤ K then num v else 0) = v.val + 1 := by
      intro v
      have hv := v.isLt
      simp only [↓reduceIte, add_zero] at hv
      unfold num
      rw [if_pos (by omega)]
    simp_rw [h1]
    change ∑ v : Fin (K + 0), (v.val + 1) = K * (K + 1) / 2 + 0
    simp [sum_fin_succ]
  · have hcast : K + (if t = 0 then 0 else 1) = K + 1 := by simp [ht0]
    let eV : Vertex K t ≃ Fin (K + 1) := finCongr hcast
    rw [← Equiv.sum_comp eV.symm]
    rw [Fin.sum_univ_castSucc]
    have hbody : ∀ i : Fin K,
        (if num (eV.symm i.castSucc) ≤ K then num (eV.symm i.castSucc) else t) = i.val + 1 := by
      intro i
      have hv : (eV.symm i.castSucc).val = i.val := by simp [eV]
      unfold num
      rw [hv, if_pos (by omega)]
    have hlast : (if num (eV.symm (Fin.last K)) ≤ K then num (eV.symm (Fin.last K)) else t) = t := by
      have hv : (eV.symm (Fin.last K)).val = K := by simp [eV]
      unfold num
      rw [hv, if_neg (by omega)]
    simp_rw [hbody]
    rw [hlast, sum_fin_succ]

#print axioms out_degree
#print axioms in_degree
#print axioms arc_card

end LMGraph
