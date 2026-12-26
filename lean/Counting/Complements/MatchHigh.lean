import Counting.Complements.MatchScreenMean

namespace SlotMatch.Cut
open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
noncomputable section

private lemma draw_z {D n : ℕ} (i B : ℕ) (hd : 0 < D) (hn : n ≤ D) (c : ℝ) (p q z : ℕ) :
    drawAll i B D n (fun _ _ z => c * (z : ℝ)) p q z =
      c * (z : ℝ) * ((D : ℝ) - n) / D := by
  induction n generalizing c with
  | zero =>
    have hd' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    simp [drawAll, hd']
  | succ n ih =>
    have hd' : (D : ℝ) - n ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (show D ≠ n by omega))
    have he : step i i B (D - n) (fun _ _ z => c * (z : ℝ)) =
        (fun (_ _ z : ℕ) => (c * ((D : ℝ) - n - 1) / ((D : ℝ) - n)) * (z : ℝ)) := by
      funext x y z
      simp only [step, act, if_true, Bool.toNat_false, Bool.toNat_true, zero_mul, mul_zero,
        one_mul, Nat.sub_zero, Nat.add_zero, Nat.cast_sub (by omega : n ≤ D)]
      cases z with
      | zero => simp
      | succ z =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
    rw [drawAll, he, ih (by omega)]
    push_cast
    field_simp
    ring

lemma high_value {K i : ℕ} (t : ℕ) (hi : 0 < i) (hu : 2*i < K+2) :
    value (K+2) i (mkOrder (K+2) (gaps K t)) (fun _ _ z => (z:ℝ)) ≤ (K:ℝ)/i := by
  have hperm : ((mkOrder (K+2) (gaps K t)).map Prod.fst).Perm (gaps K t) := by
    simpa only [map_fst_zipIdx] using (mkOrder_perm (K+2) (gaps K t)).map Prod.fst
  have hv : 0 < (validPerms (K+2) (gaps K t)).length := by
    rw [labelled_count_eq_adjProduct (K+2) (Threshold.sorted K t),
      ← unlabelled_count_mul_eq_adjProduct (K+2) (Threshold.sorted K t)]
    exact Nat.mul_pos (proposals_pos K t) (multiplicityFact_pos _)
  obtain ⟨hval, hb⟩ := value_block hi (by omega) _
    (validOrder_mkOrder (K+2) (Threshold.sorted K t))
    (ComplementPairs.Stage.sorted (Threshold.sorted K t)) hv (fun _ _ z => (z:ℝ))
  rw [hval]
  simp only [localLaw, ComplementPairs.Stage.block, ComplementPairs.Stage.room,
    hperm.count_eq, hperm.countP_eq,
    show 2*i ≠ K+2 by omega, ↓reduceIte] at hb ⊢
  rcases i with _ | j
  · omega
  have hj : 2*j < K := by omega
  have hroom : ComplementPairs.Stage.room (K+2) (j+1) (gaps K t) = 1 + t + j * (K - j + 1) :=
    room_eq t (by omega)
  have hB : (gaps K t).count (K + 2 - (j + 1)) = K - j := by
    rw [show K + 2 - (j + 1) = K - j + 1 by omega]
    exact stock_count t (Nat.sub_le K j)
  have hn : (gaps K t).count (j + 1) = j := stock_count t (by omega)
  change highMean (ComplementPairs.Stage.room (K+2) (j+1) (gaps K t))
    ((gaps K t).count (K+2-(j+1)))
    (fun r => drawAll (j+1) ((gaps K t).count (K+2-(j+1)))
      (ComplementPairs.Stage.room (K+2) (j+1) (gaps K t) + (gaps K t).count (K+2-(j+1)))
      ((gaps K t).count (j+1)) (fun _ _ z => (z:ℝ)) 0 0
      ((gaps K t).count (K+2-(j+1)) - r)) ≤ (K:ℝ) / (j+1 : ℕ)
  change (gaps K t).count (j+1) ≤
    ComplementPairs.Stage.room (K+2) (j+1) (gaps K t) + (gaps K t).count (K+2-(j+1)) at hb
  rw [hroom, hB, hn] at hb ⊢
  set B := K - j
  set R := 1 + t + j * (B + 1)
  have hR : 0 < R := by positivity
  have hBpos : 1 ≤ B := by omega
  have hDpos : 0 < R + B := by omega
  set s : ℝ := ((R + B : ℕ) - j : ℝ) / (R + B : ℕ)
  have hmean :
      highMean R B (fun r => drawAll (j+1) B (R+B) j (fun _ _ z => (z:ℝ)) 0 0 (B - r)) =
        s * ((B : ℝ) * ((B : ℝ) - 1) / ((R : ℝ) + B - 1)) := by
    refine Eq.trans (high_congr (g := fun r => (B : ℝ) * s + (-s) * r) ?_) ?_
    · intro r _ hrB
      have hdraw := draw_z (j+1) B hDpos hb 1 0 0 (B - r)
      simp only [one_mul] at hdraw
      rw [hdraw, Nat.cast_sub hrB]
      dsimp only [s]
      ring
    rw [high hR B]
    have hden : (R : ℝ) + B - 1 ≠ 0 := by
      have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
      have h2 : (1 : ℝ) ≤ B := by exact_mod_cast hBpos
      linarith
    field_simp [hden]
    ring
  rw [hmean]
  have hs_le : s ≤ 1 := by
    dsimp only [s]
    rw [div_le_one (by exact_mod_cast hDpos)]
    have : (0 : ℝ) ≤ j := by positivity
    linarith
  have hden_pos : (0 : ℝ) < (R : ℝ) + B - 1 := by
    have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have h2 : (1 : ℝ) ≤ B := by exact_mod_cast hBpos
    linarith
  have hfrac_nonneg : 0 ≤ (B : ℝ) * ((B : ℝ) - 1) / ((R : ℝ) + B - 1) := by
    have h2 : (1 : ℝ) ≤ B := by exact_mod_cast hBpos
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hden_pos.le
  calc
    s * ((B : ℝ) * ((B : ℝ) - 1) / ((R : ℝ) + B - 1))
        ≤ 1 * ((B : ℝ) * ((B : ℝ) - 1) / ((R : ℝ) + B - 1)) :=
          mul_le_mul_of_nonneg_right hs_le hfrac_nonneg
    _ = (B : ℝ) * ((B : ℝ) - 1) / ((R : ℝ) + B - 1) := one_mul _
    _ ≤ (K : ℝ) / (j + 1 : ℕ) := by
          rw [div_le_div_iff₀ hden_pos (by positivity)]
          have hK : (K : ℝ) = (B : ℝ) + j := by
            have : K = B + j := by omega
            exact_mod_cast this
          have hR_eq : (R : ℝ) = 1 + t + j * ((B : ℝ) + 1) := by
            dsimp only [R]
            push_cast
            ring
          have hB0 : (0 : ℝ) ≤ B := by positivity
          have hj0 : (0 : ℝ) ≤ j := by positivity
          have ht0 : (0 : ℝ) ≤ t := by positivity
          rw [hK, hR_eq]
          push_cast
          nlinarith

end
end SlotMatch.Cut
#print axioms SlotMatch.Cut.high_value
