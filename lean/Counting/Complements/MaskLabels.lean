import Probability.Circuits.MatrixTrees

noncomputable section
open Classical
namespace Orientation
open LastExit TourFiber

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : BalancedDigraph V E) (e : E)

def arcType (a : E) := (G.src a, G.dst a)

def traces := Set.range (fun t : G.EulerTour e => t.edges.map (arcType G))

private lemma isTrailFrom_map {v₀ v₁ : V} {es : List E}
    (σ : Maps (arcType G) (arcType G)) (h : G.IsTrailFrom v₀ v₁ es) :
    G.IsTrailFrom v₀ v₁ (es.map σ.val) := by
  induction h with
  | nil v => exact BalancedDigraph.IsTrailFrom.nil v
  | @cons v₀ v₁ a as hsrc htail ih =>
    have hty := σ.property a
    have hs : G.src (σ.val a) = G.src a := congrArg Prod.fst hty
    have hd : G.dst (σ.val a) = G.dst a := congrArg Prod.snd hty
    exact BalancedDigraph.IsTrailFrom.cons (hs.trans hsrc) (hd.symm ▸ ih)

private def tourEquiv (t : G.EulerTour e) : Fin (Fintype.card E) ≃ E :=
  Equiv.ofBijective
    (fun i => t.edges[i.val]'(by rw [G.eulerTour_length t]; exact i.isLt))
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp⟩
      intro i j hij
      have hinj := List.nodup_iff_injective_getElem.mp t.nodup
      have heq : (⟨i.val, by rw [G.eulerTour_length t]; exact i.isLt⟩ : Fin t.edges.length) =
          ⟨j.val, by rw [G.eulerTour_length t]; exact j.isLt⟩ := hinj hij
      exact Fin.ext (Fin.mk.inj heq))

private def mapTour (hu : ∀ a, G.src a = G.src e → a = e)
    (σ : Maps (arcType G) (arcType G)) (t : G.EulerTour e) : G.EulerTour e where
  edges := t.edges.map σ.val
  nodup := t.nodup.map σ.val.injective
  mem_all a := List.mem_map.mpr ⟨σ.val.symm a, t.mem_all _, σ.val.apply_symm_apply a⟩
  head_eq := by
    have he : σ.val e = e := hu (σ.val e) (congrArg Prod.fst (σ.property e))
    rw [List.head?_map, t.head_eq, Option.map_some', he]
  trail := isTrailFrom_map G σ t.trail

private lemma mapTour_trace (hu : ∀ a, G.src a = G.src e → a = e)
    (σ : Maps (arcType G) (arcType G)) (t : G.EulerTour e) :
    (mapTour G e hu σ t).edges.map (arcType G) = t.edges.map (arcType G) := by
  simp only [mapTour, List.map_map]
  exact List.map_congr_left fun a _ => σ.property a

theorem trace_card (hu : ∀ a, G.src a = G.src e → a = e) :
    Nat.card (G.EulerTour e) = Nat.card (traces G e) * ways (arcType G) := by
  let Φ : traces G e × Maps (arcType G) (arcType G) → G.EulerTour e :=
    fun p => mapTour G e hu p.2 (Classical.choose p.1.property)
  have hbij : Function.Bijective Φ := by
    constructor
    · rintro ⟨w₁, σ₁⟩ ⟨w₂, σ₂⟩ h
      have hw : w₁ = w₂ := by
        apply Subtype.ext
        have htr := congrArg (fun t : G.EulerTour e => t.edges.map (arcType G)) h
        dsimp only [Φ] at htr
        have hw₁ : (Classical.choose w₁.property).edges.map (arcType G) = w₁.val :=
          Classical.choose_spec w₁.property
        have hw₂ : (Classical.choose w₂.property).edges.map (arcType G) = w₂.val :=
          Classical.choose_spec w₂.property
        rw [mapTour_trace, mapTour_trace, hw₁, hw₂] at htr
        exact htr
      subst hw
      have hed := congrArg BalancedDigraph.EulerTour.edges h
      dsimp only [Φ, mapTour] at hed
      have hσ : σ₁ = σ₂ := by
        apply Subtype.ext
        apply Equiv.ext
        intro a
        exact List.map_inj_left.mp hed a ((Classical.choose w₁.property).mem_all a)
      exact Prod.ext rfl hσ
    · intro t
      let w : traces G e := ⟨t.edges.map (arcType G), ⟨t, rfl⟩⟩
      let t₀ : G.EulerTour e := Classical.choose w.property
      have ht₀ : t₀.edges.map (arcType G) = t.edges.map (arcType G) :=
        Classical.choose_spec w.property
      let e₁ := tourEquiv G e t₀
      let e₂ := tourEquiv G e t
      let σ : Maps (arcType G) (arcType G) :=
        ⟨e₁.symm.trans e₂, fun a => by
          set i := e₁.symm a
          have ha : a = e₁ i := (e₁.apply_symm_apply a).symm
          have h1 : (t₀.edges.map (arcType G))[i.val]'(by
              rw [List.length_map, G.eulerTour_length t₀]; exact i.isLt) = arcType G (e₁ i) := by
            simp [e₁, tourEquiv]
          have h2 : (t.edges.map (arcType G))[i.val]'(by
              rw [List.length_map, G.eulerTour_length t]; exact i.isLt) = arcType G (e₂ i) := by
            simp [e₂, tourEquiv]
          rw [Equiv.trans_apply, ← h2]
          conv_rhs => rw [ha, ← h1]
          simp [ht₀]⟩
      refine ⟨(w, σ), ?_⟩
      apply G.eulerTour_ext
      dsimp only [Φ, mapTour]
      apply List.ext_getElem
      · rw [List.length_map, G.eulerTour_length t₀, G.eulerTour_length t]
      · intro i hi₁ hi₂
        have hi : i < Fintype.card E := by rw [← G.eulerTour_length t]; exact hi₂
        have hstep : σ.val (e₁ ⟨i, hi⟩) = e₂ ⟨i, hi⟩ := by
          simp [σ]
        simpa [e₁, e₂, tourEquiv] using hstep
  rw [← Nat.card_congr (Equiv.ofBijective Φ hbij), Nat.card_prod,
    TourFiber.card_maps (arcType G) (arcType G) ⟨Equiv.refl E, fun _ => rfl⟩]

end Orientation

#print axioms Orientation.trace_card
