import Probability.Euler.LMCounts
import Probability.Euler.TourBEST

open Classical TourFiber LastExit Finset
noncomputable section
namespace LMGraph

variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U : ℕ)
local notation "G" => graph hK t b U

def count (v : Vertex K t) := if num v ≤ K then num v else t

theorem count_pos (v : Vertex K t) : 0 < count v := by
  unfold count num
  have hv := v.isLt
  split <;> split_ifs at hv <;> omega

def paired (ht : t ≤ K) (p : Maps (G).color (G).color) :
    BalancedDigraph (Vertex K t) (G).Arc where
  src e := e.val.1
  dst e := (p.val e).val.2
  balanced v := by
    let E : {e : (G).Arc // (p.val e).val.2 = v} ≃ {e : (G).Arc // e.val.2 = v} :=
      p.val.subtypeEquiv (fun _ => Iff.rfl)
    rw [Fintype.card_congr E, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      out_degree hK ht, in_degree hK ht]
  nonempty_out v := by
    have e : 0 < Nat.card {a : (G).Arc // a.val.1 = v} := by
      rw [out_degree hK ht]
      exact count_pos v
    obtain ⟨a,ha⟩ := Nat.card_pos_iff.mp e |>.1.some
    exact ⟨a,ha⟩

variable (m : ℕ) [NeZero m]
local notation "N" => Rectangles.network (graph hK t b U) m

include ht in
theorem paired_success (hm : m = K*(K+1)/2+t) (p : Maps (G).color (G).color) :
    Nat.card {r : Maps (N).dst (N).src // ∃ w, (N).Reads w (p,r)} *
      (∏ v : Vertex K t, count v) =
    Nat.card ((paired hK b U ht p).InTree (top hK t)) *
      Nat.card (Maps (N).dst (N).src) := by
  have hcard : m = Fintype.card (G).Arc := by
    rw [← Nat.card_eq_fintype_card, arc_card hK ht]; exact hm
  have deg (v) : (paired hK b U ht p).deg v = count v := by
    change Fintype.card {e : (G).Arc // e.val.1 = v} = _
    rw [← Nat.card_eq_fintype_card]
    exact out_degree hK ht b U v
  have h := (N).conditional_count p (paired hK b U ht p) rfl (fun _ => rfl)
    hcard rfl (fun _ => rfl)
  simp_rw [deg] at h
  exact h

#print axioms paired_success

include ht in
theorem low_slots (B : ℕ) : ((N).lowSlots B).card ≤ B^2 + B := by
  let S := univ.filter (fun v : Vertex K t => count v < B)
  have vertices : S.card ≤ B+1 := by
    have sub : S.image Fin.val ⊆ insert K (range B) := by
      intro i hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      have e := (mem_filter.mp hv).2
      simp only [mem_insert,mem_range]
      unfold count num at e
      have h := v.isLt
      split at e <;> split_ifs at h <;> omega
    rw [← card_image_of_injective S Fin.val_injective]
    exact (card_le_card sub).trans (by simpa using card_insert_le K (range B))
  have source (o) (ho : o ∈ (N).lowSlots B) : o.val.1 ∈ S := by
    have e := (mem_filter.mp ho).2
    change (Nat.card {a : (G).Arc // a.val.2 = o.val.1} : ℝ) < (B : ℝ) at e
    rw [in_degree hK ht] at e
    exact mem_filter.mpr ⟨mem_univ _, by unfold count; exact_mod_cast e⟩
  have hsum := sum_fiberwise_of_maps_to (g := fun a : (G).Arc => a.val.1) source
    (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hsum
  rw [← hsum]
  calc
    _ ≤ ∑ _v ∈ S, B := by
      apply sum_le_sum
      intro v hv
      have hc : count v < B := (mem_filter.mp hv).2
      refine le_trans (card_le_card (filter_subset_filter (fun a : (G).Arc => a.val.1 = v)
        (subset_univ _))) ?_
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact (out_degree hK ht b U v).le.trans hc.le
    _ ≤ (B+1)*B := by simpa using Nat.mul_le_mul_right B vertices
    _ = _ := by ring

#print axioms low_slots
end LMGraph
