import Counting.Optimal.AllDistances
import Foundations.ExactRuler

noncomputable section
open Classical Finset TourFiber Greedy Real LMGraph
namespace LMScale

lemma count_fin (n : ℕ) (f : Fin n → ℕ) (d : ℕ) :
    (List.ofFn f).count d = ∑ i, if f i = d then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Fin.sum_univ_succ]
    simp [add_comm]

variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m]
local notation "N" => Rectangles.network (graph hK t b U) m

include ht in
theorem inventory {s : (N).Experiment} {w : ZMod m → Vertex K t} (hr : (N).Reads w s)
    (d : ℕ) : (Network.readGaps weight w).count d = greedyCount lmCap (K+1) t d := by
  obtain ⟨e,_,hs,_⟩ := hr
  let f : Fin m → ZMod m := fun i => (i.val : ZMod m)
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    simpa [f,ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using
      congrArg ZMod.val h
  let E := (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simp [ZMod.card]⟩)).trans e
  rw [Network.readGaps, count_fin]
  calc
    _ = ∑ a : (graph hK t b U).Arc, if weight a.val.1 = d then 1 else 0 := by
      refine Fintype.sum_equiv E _ _ ?_
      intro i
      have he : (E i).val.1 = w (i.val : ZMod m) := hs _
      rw [he]
    _ = _ := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      by_cases h : ∃ v : Vertex K t, weight v = d
      · obtain ⟨v,rfl⟩ := h
        simp only [weigh_inj.eq_iff]
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, out_degree hK ht]
        have hv := weight_le v
        unfold weight num at hv
        by_cases hn : num v ≤ K
        · simp [greedyCount, lmCap, weight, hn]
        · have he : num v = K+1 := by unfold num at *; omega
          simp [greedyCount, lmCap, weight, he]
      · have hn (v : Vertex K t) : weight v ≠ d := fun hv => h ⟨v,hv⟩
        simp [hn]
        have h1 : d < 2 ∨ K+2 < d ∨ (d = K+2 ∧ t = 0) := by
          by_cases ha : d < 2
          · exact Or.inl ha
          by_cases hb : K+2 < d
          · exact Or.inr (Or.inl hb)
          by_cases hc : d = K+2 ∧ t = 0
          · exact Or.inr (Or.inr hc)
          have hlt : d-2 < K + (if t = 0 then 0 else 1) := by split <;> omega
          exact (h ⟨⟨d-2,hlt⟩,show d-2+1+1 = d by omega⟩).elim
        unfold greedyCount lmCap
        split <;> [rfl; split <;> [omega; split <;> omega]]

#print axioms inventory

include ht in
theorem read_diameter (hm : m = K*(K+1)/2+t) {s : (N).Experiment}
    {w : ZMod m → Vertex K t} (hr : (N).Reads w s)
    (hs : ∀ d, (segSums (Network.readGaps weight w)).count d ≤ d-1) :
    ExactRuler.Valid lmCap m (Network.readGaps weight w) ∧
    (Network.readGaps weight w).sum = K*(K+1)*(K+2)/3+t*(K+2) := by
  have hp : ∀ y ∈ Network.readGaps weight w, 0 < y := by
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact Nat.succ_pos _
  have hn : (Network.readGaps weight w).length = m := List.length_ofFn
  refine ⟨⟨hp,hn,hs⟩,?_⟩
  rw [← greedySum_lmCap_eq]
  exact (greedy_eq_iff_count_of_segSums lmCap (K+1) t _ hp hs
    (by rw [cap_lmCap_eq,hn]; exact hm)).mpr (inventory hK ht b U m hr)

include hK ht in
theorem attain (hm : m = K*(K+1)/2+t) (h30 : 30 ≤ K) (hl : 12000000 ≤ log K) :
    ∃ g, ExactRuler.Minimal lmCap m g ∧
      g.sum = K*(K+1)*(K+2)/3+t*(K+2) := by
  have hc := success_count hK ht m hm h30 hl
  have hp : 0 < Nat.card ((graph hK t (blocks K) (cutoff K)).network m).Experiment :=
    by exact_mod_cast AllLayers.space_pos hK ht (blocks K) (cutoff K) m
  have hpos := Nat.pos_of_mul_pos_left (hp.trans_le hc)
  obtain ⟨s,x,hx,hs,_⟩ := (Nat.card_pos_iff.mp hpos).1.some
  obtain ⟨hv,he⟩ := read_diameter hK ht (blocks K) (cutoff K) m hm hx hs
  refine ⟨_,⟨hv,?_⟩,he⟩
  intro g hg
  rw [he]
  exact lm_ruler_lower_bound K t g hg.1 hg.2.2 (hg.2.1.trans hm)

/-- All layer sizes, including a nonempty partial final layer. -/
theorem exact_diameter (K t : ℕ) (ht : t ≤ K) (h30 : 30 ≤ K)
    (hl : 12000000 ≤ log K) :
    ∃ g, ExactRuler.Minimal lmCap (K*(K+1)/2+t) g ∧
      g.sum = K*(K+1)*(K+2)/3+t*(K+2) := by
  have h : K ≤ K*(K+1)/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by nlinarith)
  letI : NeZero (K*(K+1)/2+t) := ⟨by omega⟩
  exact attain (by omega) ht _ rfl h30 hl

#print axioms exact_diameter
end LMScale
