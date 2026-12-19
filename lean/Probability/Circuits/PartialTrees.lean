import Probability.Euler.SingleCircuit
import Probability.Circuits.TreeDerivative

noncomputable section
open Classical Matrix Finset TourFiber LastExit LastExit.BalancedDigraph LMGraph
namespace PartialTrees

def M (K t : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j =>
    (if i = j then ((i.val : ℝ) + 1) else 0) -
    (if K + 1 < (i.val + 1) + (j.val + 1) ∨
        (K + 1 = (i.val + 1) + (j.val + 1) ∧ t < i.val + 1) then (1 : ℝ) else 0)

theorem targets {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U : ℕ) (i j : Vertex K t) :
    let G := graph hK t b U
    let B := paired hK b U ht G.baseMap
    (∑ e : B.Out i, unitRow (B.dst e.val) j) =
      if LMGraph.edge i j then (1 : ℝ) else 0 := by
  intro G B
  let e : B.Out i ≃ {w : Vertex K t // LMGraph.edge i w} :=
    { toFun := fun x => ⟨x.val.val.2, by
        have h : x.val.val.1 = i := x.property
        exact (congrArg (fun v => LMGraph.edge v x.val.val.2) h).mp x.val.property⟩
      invFun := fun w => ⟨⟨(i, w.val), w.property⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨v, w⟩, he⟩, h⟩
        change v = i at h
        subst v; rfl
      right_inv _ := rfl }
  refine (Fintype.sum_equiv e _ (fun v => unitRow v.val j) (fun _ => rfl)).trans ?_
  rw [← Finset.sum_subtype (univ.filter (LMGraph.edge i)) (by simp) (fun v => unitRow v j)]
  simp [unitRow]

theorem partial_trees {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (hp : 0 < t) (b U : ℕ) :
    let G := graph hK t b U
    let B := paired hK b U ht G.baseMap
    (Nat.card (B.InTree (top hK t)) : ℝ) = (M K t).det := by
  intro G B
  have hcard : K + (if t = 0 then 0 else 1) = K + 1 := by simp [hp.ne']
  let eV : Vertex K t ≃ Fin (K + 1) := finCongr hcard
  let v : Vertex K t := eV.symm (Fin.last K)
  rw [B.trees_root (top hK t) v, ← B.directed_tree v]
  let A : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
    Matrix.reindex eV eV (Matrix.of (B.rootedLaplacian v))
  have hdet : (Matrix.of (B.rootedLaplacian v)).det = A.det :=
    (Matrix.det_reindex_self eV (Matrix.of (B.rootedLaplacian v))).symm
  rw [hdet, Matrix.det_succ_row A (Fin.last K)]
  have hrow : ∀ j : Fin (K + 1), A (Fin.last K) j = if j = Fin.last K then 1 else 0 := by
    intro j
    change B.rootedLaplacian v (eV.symm (Fin.last K)) (eV.symm j) = _
    have hvv : eV.symm (Fin.last K) = v := rfl
    rw [hvv, rootedLaplacian, if_pos rfl, unitRow]
    by_cases hj : j = Fin.last K
    · subst hj; simp [v]
    · have hne : v ≠ eV.symm j := fun h => hj (eV.symm.injective h).symm
      simp [hj, hne]
  have hsum :
      (∑ j : Fin (K + 1),
        (-1 : ℝ) ^ ((Fin.last K : ℕ) + (j : ℕ)) * A (Fin.last K) j *
          (A.submatrix (Fin.last K).succAbove j.succAbove).det) =
      (A.submatrix (Fin.last K).succAbove (Fin.last K).succAbove).det := by
    rw [Finset.sum_eq_single (Fin.last K)]
    · rw [hrow (Fin.last K), if_pos rfl]
      have hpow : (-1 : ℝ) ^ ((Fin.last K : ℕ) + (Fin.last K : ℕ)) = 1 := by
        rw [← two_mul]
        exact Even.neg_one_pow (even_two_mul _)
      rw [hpow, mul_one, one_mul]
    · intro j _ hj
      rw [hrow j, if_neg hj, mul_zero, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  rw [hsum]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_last]
  change B.rootedLaplacian v (eV.symm i.castSucc) (eV.symm j.castSucc) = M K t i j
  have hvi : (eV.symm i.castSucc).val = i.val := by simp [eV]
  have hvj : (eV.symm j.castSucc).val = j.val := by simp [eV]
  have hvval : v.val = K := by simp [v, eV]
  have hne : eV.symm i.castSucc ≠ v := by
    intro h
    have := congrArg Fin.val h
    rw [hvi, hvval] at this
    omega
  rw [rootedLaplacian, if_neg hne]
  simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [targets hK ht b U]
  have hdeg : (Fintype.card (B.Out (eV.symm i.castSucc)) : ℝ) = (i.val : ℝ) + 1 := by
    have hd : Fintype.card (B.Out (eV.symm i.castSucc)) = i.val + 1 := by
      change Fintype.card {e : G.Arc // e.val.1 = eV.symm i.castSucc} = _
      rw [← Nat.card_eq_fintype_card, out_degree hK ht b U]
      unfold num
      rw [hvi, if_pos (by omega)]
    exact_mod_cast hd
  have hunit : unitRow (eV.symm i.castSucc) (eV.symm j.castSucc) =
      if i = j then (1 : ℝ) else 0 := by
    unfold unitRow
    by_cases hij : i = j
    · subst hij; simp
    · have hne' : eV.symm i.castSucc ≠ eV.symm j.castSucc :=
        fun h => hij (Fin.castSucc_injective K (eV.symm.injective h))
      simp [hij, hne']
  have hedge : LMGraph.edge (eV.symm i.castSucc) (eV.symm j.castSucc) ↔
      K + 1 < (i.val + 1) + (j.val + 1) ∨
        (K + 1 = (i.val + 1) + (j.val + 1) ∧ t < i.val + 1) := by
    unfold LMGraph.edge num
    rw [hvi, hvj]
    have hi : i.val < K := i.isLt
    have hj : j.val < K := j.isLt
    omega
  rw [hdeg, hunit, show (if LMGraph.edge (eV.symm i.castSucc) (eV.symm j.castSucc) then (1 : ℝ) else 0) =
    if K + 1 < (i.val + 1) + (j.val + 1) ∨
      (K + 1 = (i.val + 1) + (j.val + 1) ∧ t < i.val + 1) then (1 : ℝ) else 0 from by
    simp only [hedge]]
  simp only [M, of_apply]
  by_cases hij : i = j <;> simp [hij]

#print axioms partial_trees

end PartialTrees
