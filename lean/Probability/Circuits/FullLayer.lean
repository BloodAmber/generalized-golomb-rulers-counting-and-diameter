import Probability.Euler.SingleCircuit
import Probability.Circuits.ThresholdSpectrum
import Probability.Circuits.ParityProduct

noncomputable section
open Classical Matrix Finset TourFiber LastExit LastExit.BalancedDigraph LMGraph ThresholdSpectrum
namespace FullLayer

variable {K : ℕ} (hK : 2 ≤ K) (b U : ℕ)

abbrev base := paired hK b U (Nat.zero_le K) (graph hK 0 b U).baseMap
local notation "G" => base hK b U

theorem deg (i : Vertex K 0) : (G).deg i = i.val+1 := by
  have h : i.val < K := i.isLt
  change Fintype.card {e : (graph hK 0 b U).Arc // e.val.1 = i} = _
  rw [← Nat.card_eq_fintype_card,out_degree hK (Nat.zero_le K), if_pos (show num i ≤ K from h)]
  rfl

theorem targets (i j : Vertex K 0) :
    (∑ e : (G).Out i, unitRow ((G).dst e.val) j) =
      if K ≤ i.val+j.val+1 then 1 else 0 := by
  let e : (G).Out i ≃ {w : Vertex K 0 // LMGraph.edge i w} :=
    { toFun := fun x => ⟨x.val.val.2,by
        have h : x.val.val.1 = i := x.property
        exact (congrArg (fun v => LMGraph.edge v x.val.val.2) h).mp x.val.property⟩
      invFun := fun w => ⟨⟨(i,w.val),w.property⟩,rfl⟩
      left_inv := by
        rintro ⟨⟨⟨v,w⟩,he⟩,h⟩
        change v = i at h
        subst v; rfl
      right_inv _ := rfl }
  have h : LMGraph.edge i j ↔ K ≤ i.val+j.val+1 := by
    have hi : i.val < K := i.isLt
    have hj : j.val < K := j.isLt
    unfold LMGraph.edge num
    omega
  refine (Fintype.sum_equiv e _ (fun v => unitRow v.val j) (fun _ => rfl)).trans ?_
  rw [← Finset.sum_subtype (univ.filter (LMGraph.edge i)) (by simp) (fun v => unitRow v j)]
  simp [unitRow,h]

theorem det_scale (z : ℝ) :
    (Matrix.of (z • (G).degreeRows + (G).lapRows)).det =
      (∏ i, ((G).deg i : ℝ)) * (∏ j : Fin K, factor j.val z) := by
  let M := (z+1) • (1 : Matrix (Fin K) (Fin K) ℝ) - P K
  have h (i : Vertex K 0) :
      (z • (G).degreeRows + (G).lapRows) i = ((G).deg i : ℝ) • M i := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, degreeRows, lapRows,Finset.sum_apply,
      Pi.sub_apply,smul_eq_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    rw [targets hK b U i j]
    change z * (((G).deg i : ℝ) * unitRow i j) +
      (((G).deg i : ℝ) * unitRow i j - _) = _
    rw [deg]
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, P,
      of_apply,unitRow,smul_eq_mul,Nat.cast_add,Nat.cast_one]
    by_cases he : i = j <;> by_cases ha : K ≤ i.val+j.val+1 <;>
      simp only [ha,↓reduceIte] <;> simp only [he,↓reduceIte] <;> field_simp <;> ring
  let F := (Matrix.detRowAlternating : (Fin K → ℝ) [⋀^Fin K]→ₗ[ℝ] ℝ).toMultilinearMap
  rw [funext h]
  have e := F.map_smul_univ (fun i : Fin K => ((G).deg i : ℝ)) M
  refine e.trans ?_
  change _ * M.det = _
  rw [show M.det = _ from spectrum K (z+1)]
  rfl

#print axioms det_scale

theorem trees (r : Vertex K 0) :
    (((K*(K+1)/2 : ℕ) : ℝ) * Nat.card ((G).InTree r)) =
      (∏ i, ((G).deg i : ℝ)) * ratio K := by
  have h := (G).tree_derivative r
  simp_rw [det_scale] at h
  have es : (∑ i, (G).deg i) = K*(K+1)/2 := by
    unfold BalancedDigraph.deg
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv (G).src),
        ← Nat.card_eq_fintype_card]
    simpa using arc_card hK (Nat.zero_le K) b U
  rw [← Nat.cast_sum,es] at h
  exact h.unique ((derivative K (by omega)).const_mul _)

theorem full_probability (m : ℕ) [NeZero m] (hm : m = K*(K+1)/2) :
    let N := (graph hK 0 b U).network m
    (m : ℝ) * Nat.card {s : N.Experiment // ∃ w, N.Reads w s} =
      ratio K * Nat.card N.Experiment := by
  intro N
  have h := single_circuit hK (Nat.zero_le K) b U m (by omega)
  have eq (v : Vertex K 0) : count v = (G).deg v := by
    rw [deg,count,if_pos (show num v ≤ K from v.isLt)]
    rfl
  simp_rw [eq] at h
  have e := congrArg (fun n : ℕ => (n : ℝ)) h
  simp only [Nat.cast_mul,Nat.cast_prod] at e
  have hp : 0 < (∏ i, ((G).deg i : ℝ)) :=
    prod_pos (fun i _ => Nat.cast_pos.mpr ((G).deg_pos i))
  have u := trees hK b U (top hK 0)
  rw [← hm] at u
  apply mul_left_cancel₀ hp.ne'
  calc
    _ = (m : ℝ) * ((Nat.card {s : N.Experiment // ∃ w, N.Reads w s} : ℝ) *
        ∏ i, ((G).deg i : ℝ)) := by ring
    _ = _ := by rw [e,← mul_assoc,u,mul_assoc]

#print axioms full_probability

theorem single_cycle_ratio (m : ℕ) [NeZero m] (hm : m = K*(K+1)/2) :
    let N := (graph hK 0 b U).network m
    (Nat.card {s : N.Experiment // ∃ w, N.Reads w s} : ℝ) / Nat.card N.Experiment =
      (if K % 2 = 0 then 1 + 1/(K:ℝ) else 1) / m := by
  intro N
  let p := (graph hK 0 b U).baseMap
  let σ : (G).SuccessorPerm := (G).bijectionSystemEquivSuccessorPerm
    (fun v => Fintype.equivOfCardEq ((G).balanced v).symm)
  let r := (N.routes p (G) rfl (fun _ => rfl)).symm σ
  letI : Nonempty N.Experiment := ⟨(p,r)⟩
  have hp : 0 < (Nat.card N.Experiment : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [div_eq_div_iff hp.ne' (Nat.cast_ne_zero.mpr (NeZero.ne m)),mul_comm _ (m:ℝ)]
  exact full_probability hK b U m hm

#print axioms single_cycle_ratio
end FullLayer
