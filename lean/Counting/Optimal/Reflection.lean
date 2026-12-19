import Counting.Optimal.CountingMinima
import Counting.Optimal.RulerEntropy

noncomputable section
open Classical Finset TourFiber Greedy ExactRuler LMGraph
namespace LMScale

def unoriented (g : List ℕ) : Finset (List ℕ) := {g,g.reverse}
def classes (K t : ℕ) := (good lmCap (K+1) t).toFinset.image unoriented

lemma orientation_iff (g h : List ℕ) :
    unoriented g = unoriented h ↔ g = h ∨ g = h.reverse := by
  constructor
  · intro he
    have hg : g ∈ unoriented g := by simp [unoriented]
    rw [he] at hg
    simpa [unoriented] using hg
  · rintro (rfl | rfl)
    · rfl
    · ext x
      simp [unoriented,or_comm]

lemma twice (K t : ℕ) : (good lmCap (K+1) t).length ≤ 2*(classes K t).card := by
  rw [← List.toFinset_card_of_nodup (no_duplicates lmCap (K+1) t)]
  have sub : (good lmCap (K+1) t).toFinset ⊆ (classes K t).biUnion id := by
    intro g hg
    exact mem_biUnion.mpr ⟨unoriented g,mem_image_of_mem _ hg,by simp [unoriented]⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _g ∈ classes K t, 2 := by
      refine sum_le_sum fun g hg => ?_
      obtain ⟨w,_,rfl⟩ := mem_image.mp hg
      exact (card_insert_le _ _).trans (by simp)
    _ = _ := by simp [mul_comm]

lemma encode {K t m : ℕ} (hm : m = K*(K+1)/2+t) (g : List ℕ)
    (hg : g ∈ good lmCap (K+1) t) :
    ∃ x : Fin m → Fin (K+1), RulerEntropy.Attains K t x ∧ RulerEntropy.gaps x = g := by
  obtain ⟨⟨hp,hn,hs⟩,he⟩ := (mem_good _ _ _ _).mp hg
  have hc := (greedy_eq_iff_count_of_segSums _ _ _ _ hp hs hn).mp he
  rw [cap_lmCap_eq,← hm] at hn
  have hbound (y : ℕ) (hy : y ∈ g) : 2 ≤ y ∧ y ≤ K+2 := by
    have h := List.count_pos_iff.mpr hy
    rw [hc] at h
    unfold greedyCount lmCap at h
    split at h <;> [omega; split at h <;> [omega;split at h <;> omega]]
  let x : Fin m → Fin (K+1) := fun i =>
    ⟨g[i.val]'(by omega) - 2,by have := hbound _ (List.getElem_mem (show i.val < g.length by omega)); omega⟩
  have hx : RulerEntropy.gaps x = g := by
    unfold RulerEntropy.gaps
    apply List.ext_getElem
    · simp [hn]
    intro i hi hj
    rw [List.getElem_ofFn]
    exact Nat.sub_add_cancel (hbound _ (List.getElem_mem hj)).1
  refine ⟨x,?_,hx⟩
  unfold RulerEntropy.Attains
  rw [hx,he,greedySum_lmCap_eq]
  exact ⟨hs,rfl⟩

#print axioms encode

lemma oriented_upper {K t m : ℕ} (hm : m = K*(K+1)/2+t) :
    ((good lmCap (K+1) t).length : ℝ) ≤ RulerEntropy.denom K t := by
  let S := univ.filter (fun x : Fin m → Fin (K+1) => RulerEntropy.Attains K t x)
  have hsub : (good lmCap (K+1) t).toFinset ⊆ S.image RulerEntropy.gaps := by
    intro g hg
    obtain ⟨x,hx,he⟩ := encode hm g (List.mem_toFinset.mp hg)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,he⟩
  rw [← List.toFinset_card_of_nodup (no_duplicates lmCap (K+1) t)]
  exact (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)).trans
    (RulerEntropy.cardinality t hm S (fun _ h => (mem_filter.mp h).2))

lemma class_upper (K t : ℕ) :
    ((classes K t).card : ℝ) ≤ RulerEntropy.denom K t := by
  refine le_trans (Nat.cast_le.mpr (show (classes K t).card ≤ (good lmCap (K+1) t).length
    from card_image_le.trans (List.toFinset_card_le _))) ?_
  exact oriented_upper rfl

variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (m : ℕ) [NeZero m]
local notation "N" => Rectangles.network (graph hK t (blocks K) (cutoff K)) m

include ht in
theorem class_lower (hm : m = K*(K+1)/2+t) (h30 : 30 ≤ K) (hl : 12000000 ≤ Real.log K) :
    ways (N).col * ways (N).src ≤ 8*K^2 *
      ((classes K t).card * (ways (N).outColor * ways (N).inColor)) := by
  refine (count_minima hK ht m hm h30 hl).trans ?_
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (twice K t))).trans_eq (by ring)

#print axioms class_lower
#print axioms class_upper
end LMScale
