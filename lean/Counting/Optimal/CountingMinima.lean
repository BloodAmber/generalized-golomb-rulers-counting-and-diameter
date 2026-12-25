import Counting.Optimal.Attainment

noncomputable section
open Classical Finset TourFiber Greedy Real LMGraph
namespace LMScale

lemma read_inj {K t m : ℕ} [NeZero m] :
    Function.Injective (Network.readGaps (m:=m) (weight (K:=K) (t:=t))) := by
  intro w v h
  have he := List.ofFn_inj.mp h
  funext z
  have hz := congrFun he (⟨z.val,z.val_lt⟩ : Fin m)
  simpa using weigh_inj hz

lemma anchor_read {P O I V C : Type} (N : Network P O I V C)
    {w : P → V} {s : N.Experiment} (h : N.Reads w s) :
    N.outs w N.root = N.outColor N.anchor := by
  obtain ⟨e,he,hs,hstep⟩ := h
  have h1 : w N.root = N.src N.anchor := by rw [← hs,he]
  have h2 : w (N.next N.root) = N.dst (s.1.val N.anchor) := by
    rw [← hs, ← hstep, he, s.2.property]
  unfold Network.outs Network.outColor
  rw [h1,h2,N.rectangle _ _ (s.1.property _).symm]

lemma fiber_upper {P O I V C W : Type} [Fintype P] [Fintype O] [Fintype I]
    [Fintype V] [Fintype C] (N : Network P O I V C)
    (A : N.Experiment → Prop) (words : Finset W)
    (f : (P → V) → W) (hf : Function.Injective f)
    (h : ∀ s, A s → ∃ w, N.Reads w s ∧ f w ∈ words) :
    Nat.card {s // A s} ≤ words.card * (ways N.outColor * ways N.inColor) := by
  let T := {s // A s}
  choose w hw hm using fun s : T => h s.val s.property
  let B := ways N.outColor * ways N.inColor
  let R (x : P → V) := {s // N.Reads x s}
  have hc (x : P → V) (hx : ∃ s, N.Reads x s) : Fintype.card (R x) = B := by
    rw [← Nat.card_eq_fintype_card]
    exact Network.exact_fiber (anchor_read N hx.choose_spec) hx
  let E (x : P → V) (hx : ∃ s, N.Reads x s) := Fintype.equivFinOfCardEq (hc x hx)
  let code (s : T) : words × Fin B :=
    (⟨f (w s),hm s⟩, E (w s) ⟨s.val,hw s⟩ ⟨s.val,hw s⟩)
  have hin : Function.Injective code := by
    intro s t he
    have hw' : w s = w t := hf (congrArg (fun y : words × Fin B => y.1.val) he)
    have hi := congrArg (fun y : words × Fin B => y.2) he
    have aux (x y : P → V) (hxy : x = y) (a : N.Reads x s.val) (b : N.Reads y t.val)
        (heq : E x ⟨_,a⟩ ⟨_,a⟩ = E y ⟨_,b⟩ ⟨_,b⟩) : s = t := by
      subst y
      exact Subtype.ext (Subtype.mk.inj ((E x ⟨_,a⟩).injective heq))
    exact aux _ _ hw' (hw s) (hw t) hi
  have hcard := Nat.card_le_card_of_injective code hin
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α:=↥words), Fintype.card_coe, Nat.card_eq_fintype_card (α:=Fin B), Fintype.card_fin] at hcard
  exact hcard

#print axioms fiber_upper

variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (m : ℕ) [NeZero m]
local notation "N" => Rectangles.network (graph hK t (blocks K) (cutoff K)) m

/-- Greedy words with room for one new pair at every distance above the inventory. -/
def spacious (K t : ℕ) :=
  (ExactRuler.good lmCap (K+1) t).toFinset.filter
    (fun g => ∀ d ≥ K+2, (segSums g).count d ≤ d-2)

lemma spacious_le (K t : ℕ) :
    (spacious K t).card ≤ (ExactRuler.good lmCap (K+1) t).length :=
  (card_le_card (filter_subset _ _)).trans (List.toFinset_card_le _)

include ht in
theorem count_spacious (hm : m = K*(K+1)/2+t) (h30 : 30 ≤ K) (hl : 12000000 ≤ log K) :
    ways (N).col * ways (N).src ≤ 4*K^2 *
      ((spacious K t).card * (ways (N).outColor * ways (N).inColor)) := by
  have hp : 0 < Nat.card (N).Experiment := by
    exact_mod_cast AllLayers.space_pos hK ht (blocks K) (cutoff K) m
  let s := (Nat.card_pos_iff.mp hp).1.some
  rw [← (N).full_count s]
  refine (success_count hK ht m hm h30 hl).trans (Nat.mul_le_mul_left _ ?_)
  refine fiber_upper (N) _ _ (Network.readGaps weight) read_inj ?_
  rintro r ⟨x,hr,hx,hrm⟩
  refine ⟨x,hr,mem_filter.mpr ⟨List.mem_toFinset.mpr ((ExactRuler.mem_good _ _ _ _).mpr ?_),hrm⟩⟩
  rw [cap_lmCap_eq, ← hm, greedySum_lmCap_eq]
  exact read_diameter hK ht (blocks K) (cutoff K) m hm hr hx

include ht in
theorem count_minima (hm : m = K*(K+1)/2+t) (h30 : 30 ≤ K) (hl : 12000000 ≤ log K) :
    ways (N).col * ways (N).src ≤ 4*K^2 *
      ((ExactRuler.good lmCap (K+1) t).length * (ways (N).outColor * ways (N).inColor)) := by
  exact (count_spacious hK ht m hm h30 hl).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (spacious_le K t)))

#print axioms count_spacious
#print axioms count_minima
end LMScale
