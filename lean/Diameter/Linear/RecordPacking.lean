import Diameter.Linear.PathData

noncomputable section
open Classical Finset
namespace LMGraph
variable {K t d q : ℕ}

lemma edge_lb {i j : Vertex K t} (h : edge i j) : K+3 ≤ weight i + weight j := by
  unfold edge num at h
  unfold weight num
  omega

lemma weigh_inj : Function.Injective (weight (K:=K) (t:=t)) := by
  intro x y h
  unfold weight num at h
  exact Fin.ext (by omega)

lemma record_prior {a : Record K t} (ha : a.valid d q) :
    a.hist.Chain' (fun x y => edge y x) := by
  have hc := (List.chain'_append.mp ha.2.2.1).1
  exact List.chain'_reverse.mp hc

lemma record_exit {a : Record K t} (ha : a.valid d q) : edge a.last a.dest :=
  List.chain'_pair.mp (List.chain'_append.mp ha.2.2.1).2.1

lemma same_hist_aux {a b : Record K t} {l : List (Vertex K t)}
    (ha : a.valid d q) (hb : b.valid d q) (pa : a.hist <+: l) (pb : b.hist <+: l)
    (hpar : a.hist.length % 2 = b.hist.length % 2)
    (hle : a.hist.length ≤ b.hist.length) : a.hist = b.hist := by
  have hp : a.hist <+: b.hist := by
    rw [List.prefix_iff_eq_take] at pa pb ⊢
    rw [congrArg (List.take a.hist.length) pb, List.take_take, min_eq_left hle]
    exact pa
  obtain ⟨u,hu⟩ := hp
  cases u with
  | nil => simpa using hu
  | cons i u =>
    cases u with
    | nil => rw [← hu, List.length_append] at hpar; simp at hpar; omega
    | cons j u =>
      have hc := record_prior hb
      rw [← hu] at hc
      have he := edge_lb (List.chain'_cons.mp (List.chain'_append.mp hc).2.1).1
      have hs := hb.2.2.2
      rw [← hu, List.map_append, List.sum_append] at hs
      simp only [List.map_cons, List.sum_cons] at hs
      have := ha.2.2.2
      have := weight_le a.last
      omega

lemma same_hist {a b : Record K t} {l : List (Vertex K t)}
    (ha : a.valid d q) (hb : b.valid d q) (pa : a.hist <+: l) (pb : b.hist <+: l)
    (hpar : a.hist.length % 2 = b.hist.length % 2) : a.hist = b.hist := by
  rcases le_total a.hist.length b.hist.length with h|h
  · exact same_hist_aux ha hb pa pb hpar h
  · exact (same_hist_aux hb ha pb pa hpar.symm h).symm

lemma out_card (hK : 2 ≤ K) (ht : t ≤ K) (v : Vertex K t) :
    (univ.filter (fun u => edge v u)).card = count v := by
  let G := graph hK t 1 0
  let e : {a : G.Arc // a.val.1 = v} ≃ {u : Vertex K t // edge v u} :=
    { toFun := fun a => ⟨a.val.val.2, by simpa [G, graph, a.property] using a.val.property⟩
      invFun := fun u => ⟨⟨(v,u.val), u.property⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨x,y⟩, he⟩, h⟩
        change x = v at h
        subst x
        rfl
      right_inv := fun _ => rfl }
  have h := out_degree hK ht 1 0 v
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  exact h

#print axioms same_hist

def score (S : Finset (Record K t)) (l : List (Vertex K t)) :=
  ∑ a ∈ S, if a.hist <+: l then unitCost a.last else 0

lemma parity_le (hK : 2 ≤ K) (ht : t ≤ K) (S : Finset (Record K t))
    (hv : ∀ a ∈ S, a.valid d q) (l : List (Vertex K t))
    (hpar : ∀ a ∈ S, ∀ b ∈ S, a.hist <+: l → b.hist <+: l →
      a.hist.length % 2 = b.hist.length % 2) :
    score S l ≤ 1 := by
  let T := S.filter (fun a => a.hist <+: l)
  unfold score
  rw [← sum_filter]
  change ∑ a ∈ T, unitCost a.last ≤ 1
  rcases T.eq_empty_or_nonempty with h|⟨a,ha⟩
  · simp [h]
  have ht' (b : Record K t) (hb : b ∈ T) : b.hist = a.hist ∧ b.last = a.last := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hb
    obtain ⟨h3,h4⟩ := mem_filter.mp ha
    have he := same_hist (hv b h1) (hv a h3) h2 h4 (hpar b h1 a h3 h2 h4)
    have hs := (hv b h1).2.2.2
    rw [he] at hs
    exact ⟨he,weigh_inj (Nat.add_left_cancel (hs.trans (hv a h3).2.2.2.symm))⟩
  have hcard : T.card ≤ count a.last := by
    rw [← out_card hK ht]
    refine card_le_card_of_injOn Record.dest ?_ ?_
    · intro b hb
      rw [← (ht' b hb).2]
      exact mem_filter.mpr ⟨mem_univ _,record_exit (hv b (mem_filter.mp hb).1)⟩
    · intro b hb c hc h
      apply Record.word_injective
      simp only [Record.word, (ht' b hb).1, (ht' c hc).1, (ht' b hb).2, (ht' c hc).2, h]
  have hp : (0 : ℝ) < count a.last := by exact_mod_cast count_pos _
  rw [sum_congr (s₂ := T) (g := fun _ => unitCost a.last) rfl
    (fun b hb => congrArg unitCost (ht' b hb).2), sum_const, nsmul_eq_mul, unitCost,
    ← div_eq_mul_inv, div_le_one hp]
  exact_mod_cast hcard

lemma score_two (hK : 2 ≤ K) (ht : t ≤ K) (S : Finset (Record K t))
    (hv : ∀ a ∈ S, a.valid d q) (l : List (Vertex K t)) : score S l ≤ 2 := by
  let P (a : Record K t) := a.hist.length % 2 = 0
  have h0 := parity_le hK ht (S.filter P) (fun a ha => hv a (mem_filter.mp ha).1) l
    (fun _ ha _ hb _ _ => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have h1 := parity_le hK ht (S.filter (fun a => ¬ P a))
    (fun a ha => hv a (mem_filter.mp ha).1) l (by
      intro a ha b hb _ _
      simp only [mem_filter, P] at ha hb
      omega)
  unfold score at *
  rw [← sum_filter_add_sum_filter_not S P]
  linarith

#print axioms score_two
end LMGraph
