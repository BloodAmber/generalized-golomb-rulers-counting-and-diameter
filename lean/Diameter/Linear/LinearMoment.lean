import Probability.Paths.LinearHits
import Probability.Paths.ReadEvent
import Probability.Euler.LMBEST

noncomputable section
open Classical TourFiber Greedy DisjointArcs
namespace LMGraph
variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m]
local notation "G" => graph hK t b U
local notation "N" => Rectangles.network (graph hK t b U) m

lemma read_adj {s : (N).Experiment} {x : ZMod m → Vertex K t} (h : (N).Reads x s)
    (z : ZMod m) : K+3 ≤ weight (x z) + weight (x (z+1)) := by
  obtain ⟨e,_,hs,step⟩ := h
  have hnext : (N).next z = z+1 := rfl
  have hd : (N).dst (s.1.val (e z)) = x (z+1) := by
    rw [← s.2.property, step, hnext, hs]
  have he : edge (x z) (x (z+1)) := by
    rw [← hs z, ← hd]
    exact ((G).cross (e z).property (s.1.val (e z)).property (s.1.property (e z)).symm).1
  unfold edge num at he
  unfold weight num
  omega

include ht in
theorem linear_moment (d q r B : ℕ)
    (hd : 0 < d) (hcut : d < ((q+1)/2)*(K+3)) (hq : q ≤ m) (hb : 0 < b) (hB : 0 < B)
    (hu : 0 < 1 - ((r*q : ℕ) : ℝ)^2 / (b : ℝ)^2)
    (hv : 0 < 1 - ((r*q : ℕ) : ℝ)^2 / B) :
    (Nat.card {s : (N).Experiment // ∃ x, (N).Reads x s ∧
      d-1 ≤ (segSums (Network.readGaps weight x)).count d} : ℝ) *
      (((d - 1 - q*(B^2+B) - 2*q*r)^r : ℕ) : ℝ) ≤ Nat.card (N).Experiment *
      (loss (r*q) ((b : ℝ)^2) * loss (r*q) B * ((N).mass weight d q B)^r) := by
  refine le_trans ?_ (lm_joint_hits hK b U m t d q r (d-1) B hd hq hb (by exact_mod_cast hB) hu hv)
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply Nat.cast_le.mpr
    refine Nat.card_le_card_of_injective (fun s => ⟨s.val, ?_⟩) ?_
    all_goals try exact fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    obtain ⟨x,hx,hcnt⟩ := s.property
    exact ⟨x,hx,hcnt.trans (count_le_hits (weight ∘ x) d q (K+3) (fun _ => Nat.succ_pos _)
      (read_adj hK b U m hx) hcut)⟩
  · apply Nat.cast_le.mpr
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_right
      (Nat.sub_le_sub_left (Nat.mul_le_mul_left q (low_slots hK ht b U m B)) (d-1)) _) r

#print axioms linear_moment
end LMGraph
