import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# BEST Theorem via Last-Exit In-Trees and Deterministic Exit-List Walks

This file proves the BEST theorem (de Bruijn–van Aardenne-Ehrenfest–Smith–Tutte)
for finite directed labeled balanced multigraphs with a fixed first edge `e₀`,
using actual outgoing edge lists and the deterministic greedy walk that pops the
next unused exit at the current vertex:

1. `walk_uses_all_iff_isInTree`: for any exit-list system `L` and start vertex `root`,
   the deterministic greedy walk uses all edges if and only if the last exits at
   non-root vertices form a spanning in-tree (arborescence) rooted at `root`.
2. `successfulRootedExitListsEquivEulerTour` and `eulerTourEquivEulerCircuit`:
   exact bijections between successful rooted exit-list systems (with first exit `e₀`),
   Eulerian edge-list tours starting with `e₀`, and single-cycle edge-successor
   permutations.
3. `best_theorem_eulerTour`, `best_theorem_eulerCircuit`, and
   `card_successful_rootedExitLists`: exact enumeration `τ(root) * ∏ v, (deg v - 1)!`.
4. `card_rootedExitLists_mul_deg`, `card_successorPerm`, `eulerCircuit_mul_prod_deg`,
   and `rootedExitLists_success_ratio`: exact counting identities for conditioning
   in `optimal.md` Sections 1 and 4.
-/

noncomputable section
open Classical

namespace LastExit

section ListHelpers

lemma nodup_idxOf_getElem {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (i : ℕ) (hi : i < l.length) : l.idxOf l[i] = i := by
  have hlt : l.idxOf l[i] < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  have hget : l[l.idxOf l[i]]'hlt = l[i]'hi := List.getElem_idxOf hlt
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have heq : (⟨l.idxOf l[i], hlt⟩ : Fin l.length) = ⟨i, hi⟩ := hinj hget
  exact Fin.mk.inj heq

lemma getElem_zero_of_head? {α : Type*} {l : List α} {a : α}
    (h : l.head? = some a) (h0 : 0 < l.length) : l[0]'h0 = a := by
  cases l with
  | nil => simp at h0
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    exact h

lemma getLast_append_cons {α : Type*} (p : List α) (x : α) (xs : List α) :
    (p ++ x :: xs).getLast (by simp) = (x :: xs).getLast (List.cons_ne_nil x xs) := by
  induction p with
  | nil => rfl
  | cons y ys ih => simp [List.getLast_cons, ih]

lemma suffix_nil_of_getLast_mem_prefix {α : Type*} {l p s : List α} (hnd : l.Nodup)
    (hl : l ≠ []) (happ : p ++ s = l) (hmem : l.getLast hl ∈ p) : s = [] := by
  cases s with
  | nil => rfl
  | cons x xs =>
    subst happ
    have hlast : (p ++ x :: xs).getLast hl = (x :: xs).getLast (List.cons_ne_nil x xs) :=
      getLast_append_cons p x xs
    have hmem_s : (p ++ x :: xs).getLast hl ∈ x :: xs := by
      rw [hlast]
      exact List.getLast_mem (List.cons_ne_nil x xs)
    exact ((List.nodup_append.mp hnd).2.2 hmem hmem_s).elim

lemma idxOf_lt_of_sublist_pair {α : Type*} [DecidableEq α] {l : List α} {a b : α}
    (hnd : l.Nodup) (hsub : List.Sublist [a, b] l) : l.idxOf a < l.idxOf b := by
  induction l with
  | nil => cases hsub
  | cons x xs ih =>
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnd).1
    cases hsub with
    | cons _ htail =>
      have hx_ne_a : x ≠ a := fun h => hx_not_xs (h ▸ htail.subset (by simp))
      have hx_ne_b : x ≠ b := fun h => hx_not_xs (h ▸ htail.subset (by simp))
      simp only [List.idxOf_cons_ne _ hx_ne_a, List.idxOf_cons_ne _ hx_ne_b]
      have := ih hnd_xs htail
      omega
    | cons₂ _ htail =>
      have hb_in_xs : b ∈ xs := List.singleton_sublist.mp htail
      have hne : a ≠ b := fun h => hx_not_xs (h ▸ hb_in_xs)
      simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hne]
      omega

end ListHelpers

section Graph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A finite directed labeled balanced multigraph in which every vertex has
positive outdegree (and hence positive indegree). -/
structure BalancedDigraph (V E : Type*) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] where
  src : E → V
  dst : E → V
  balanced : ∀ v : V, Fintype.card {e : E // src e = v} = Fintype.card {e : E // dst e = v}
  nonempty_out : ∀ v : V, ∃ e : E, src e = v

namespace BalancedDigraph

variable (G : BalancedDigraph V E)

/-- Outgoing edges at vertex `v`. -/
abbrev Out (v : V) := {e : E // G.src e = v}

/-- Incoming edges at vertex `v`. -/
abbrev In (v : V) := {e : E // G.dst e = v}

/-- Outdegree (equal to indegree) of vertex `v`. -/
def deg (v : V) : ℕ := Fintype.card (G.Out v)

lemma deg_pos (v : V) : 0 < G.deg v := by
  obtain ⟨e, he⟩ := G.nonempty_out v
  exact Fintype.card_pos_iff.mpr ⟨⟨e, he⟩⟩

lemma card_in_eq_deg (v : V) : Fintype.card (G.In v) = G.deg v :=
  (G.balanced v).symm

/-! ### Exit lists and last exits -/

/-- A valid outgoing edge list at vertex `v`: a duplicate-free list containing
every outgoing edge of `v` and no other edges. -/
def ExitList (v : V) :=
  {l : List E // l.Nodup ∧ ∀ e : E, e ∈ l ↔ G.src e = v}

/-- An exit-list system assigns a valid outgoing edge list to every vertex. -/
abbrev ExitLists := ∀ v : V, G.ExitList v

/-- A rooted exit-list system with fixed first outgoing edge `e₀` at `G.src e₀`. -/
abbrev RootedExitLists (e₀ : E) :=
  {L : G.ExitLists // (L (G.src e₀)).val.head? = some e₀}

lemma exitList_ne_nil {v : V} (l : G.ExitList v) : l.val ≠ [] := by
  intro h
  obtain ⟨e, he⟩ := G.nonempty_out v
  have hmem : e ∈ l.val := (l.property.2 e).mpr he
  rw [h] at hmem
  simp at hmem

lemma exitList_length {v : V} (l : G.ExitList v) : l.val.length = G.deg v := by
  have h1 : l.val.toFinset = Finset.univ.filter (fun e : E => G.src e = v) := by
    ext e
    simp [l.property.2]
  have h2 : l.val.length = l.val.toFinset.card := (List.toFinset_card_of_nodup l.property.1).symm
  rw [h2, h1, deg, Fintype.card_subtype]

/-- Bijection between valid exit lists at `v` and bijections `Fin (deg v) ≃ Out v`. -/
def exitListEquivFin (v : V) : G.ExitList v ≃ (Fin (G.deg v) ≃ G.Out v) where
  toFun l :=
    Equiv.ofBijective
      (fun i => ⟨l.val[i.val]'(by rw [G.exitList_length l]; exact i.isLt),
        (l.property.2 _).mp (List.getElem_mem _)⟩)
      (by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨?_, by simp [deg]⟩
        intro i j hij
        have hval : l.val[i.val]'(by rw [G.exitList_length l]; exact i.isLt) =
            l.val[j.val]'(by rw [G.exitList_length l]; exact j.isLt) := congrArg Subtype.val hij
        have hinj := List.nodup_iff_injective_getElem.mp l.property.1
        have heq : (⟨i.val, by rw [G.exitList_length l]; exact i.isLt⟩ : Fin l.val.length) =
            ⟨j.val, by rw [G.exitList_length l]; exact j.isLt⟩ := hinj hval
        exact Fin.ext (Fin.mk.inj heq))
  invFun f :=
    ⟨List.ofFn (fun i : Fin (G.deg v) => (f i).val),
      by
        rw [List.nodup_iff_injective_getElem]
        intro i j hij
        simp only [List.getElem_ofFn] at hij
        have h1 : (⟨i.val, by simpa using i.isLt⟩ : Fin (G.deg v)) =
            ⟨j.val, by simpa using j.isLt⟩ := f.injective (Subtype.ext hij)
        exact Fin.ext (Fin.mk.inj h1),
      by
        intro e
        constructor
        · intro h
          obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
          rw [← hi]
          exact (f i).property
        · intro h
          refine List.mem_ofFn.mpr ⟨f.symm ⟨e, h⟩, ?_⟩
          simp⟩
  left_inv l := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp [G.exitList_length l]
    · intro i hi1 hi2
      simp
  right_inv f := by
    ext i
    simp

instance instFintypeExitList (v : V) : Fintype (G.ExitList v) :=
  Fintype.ofEquiv (Fin (G.deg v) ≃ G.Out v) (G.exitListEquivFin v).symm

/-- The last outgoing edge in a valid exit list at `v`. -/
def lastExit {v : V} (l : G.ExitList v) : G.Out v :=
  ⟨l.val.getLast (G.exitList_ne_nil l),
    (l.property.2 _).mp (List.getLast_mem (G.exitList_ne_nil l))⟩

/-! ### Spanning in-trees (arborescences) -/

/-- A choice of one outgoing edge at every non-root vertex. -/
abbrev OutChoice (root : V) := ∀ v : V, v ≠ root → G.Out v

/-- The parent map induced by an `OutChoice`, fixing `root`. -/
def parent {root : V} (t : G.OutChoice root) (v : V) : V :=
  if h : v = root then root else G.dst (t v h).val

/-- `t` forms a spanning in-tree (arborescence) rooted at `root` if iterating
its parent map from every vertex eventually reaches `root`. -/
def IsInTree {root : V} (t : G.OutChoice root) : Prop :=
  ∀ v : V, ∃ k : ℕ, (G.parent t)^[k] v = root

/-- Spanning in-trees rooted at `root`. -/
abbrev InTree (root : V) := {t : G.OutChoice root // G.IsInTree t}

/-- The `OutChoice` obtained by taking the last exit of `L` at each non-root vertex. -/
def lastExitChoice (L : G.ExitLists) (root : V) : G.OutChoice root :=
  fun v _ => G.lastExit (L v)

/-! ### Directed trails and balance -/

/-- `IsTrailFrom v₀ v₁ es` means `es` is a directed walk of edges starting at `v₀`
and ending at `v₁`. -/
inductive IsTrailFrom : V → V → List E → Prop
  | nil (v : V) : IsTrailFrom v v []
  | cons {v₀ v₁ : V} {e : E} {es : List E} (hsrc : G.src e = v₀)
      (htail : IsTrailFrom (G.dst e) v₁ es) : IsTrailFrom v₀ v₁ (e :: es)

lemma isTrailFrom_countP_balance {v₀ v₁ : V} {es : List E} (h : G.IsTrailFrom v₀ v₁ es) (u : V) :
    es.countP (fun e => decide (G.src e = u)) + (if u = v₁ then 1 else 0) =
    es.countP (fun e => decide (G.dst e = u)) + (if u = v₀ then 1 else 0) := by
  induction h with
  | nil v => simp
  | cons hsrc htail ih =>
    simp only [List.countP_cons, hsrc]
    split_ifs at ih ⊢ <;> simp_all

lemma isTrailFrom_getElem_src {v₀ v₁ : V} {es : List E} (h : G.IsTrailFrom v₀ v₁ es) :
    (∀ (h0 : 0 < es.length), G.src es[0] = v₀) ∧
    (∀ (i : ℕ) (hi : i + 1 < es.length), G.src es[i + 1] = G.dst es[i]) ∧
    (∀ (hl : es ≠ []), G.dst (es.getLast hl) = v₁) := by
  induction h with
  | nil v => simp
  | @cons v₀ v₁ e es hsrc htail ih =>
    refine ⟨fun _ => hsrc, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact ih.1 (by simpa using hi)
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact ih.2.1 j (by simpa using hi)
    · intro _
      cases es with
      | nil =>
        cases htail
        simp
      | cons e' es' =>
        simp only [List.getLast_cons (List.cons_ne_nil e' es')]
        exact ih.2.2 (List.cons_ne_nil e' es')

/-! ### Deterministic greedy walk on exit lists -/

/-- Run the deterministic greedy walk for at most `n` steps from vertex `v` with
remaining exit lists `rem`, returning `(emittedEdges, endVertex, endRem)`. -/
def walkAux : V → (V → List E) → ℕ → List E × V × (V → List E)
  | v, rem, 0 => ([], v, rem)
  | v, rem, n + 1 =>
    match rem v with
    | [] => ([], v, rem)
    | e :: rest =>
      let res := walkAux (G.dst e) (Function.update rem v rest) n
      (e :: res.1, res.2.1, res.2.2)

/-- The deterministic greedy walk starting at `root` on exit lists `L`, run for
`|E|` steps. -/
def walk (L : G.ExitLists) (root : V) : List E :=
  (G.walkAux root (fun v => (L v).val) (Fintype.card E)).1

lemma walkAux_spec (v : V) (rem : V → List E) (n : ℕ)
    (hrem : ∀ u e, e ∈ rem u → G.src e = u) :
    let res := G.walkAux v rem n
    G.IsTrailFrom v res.2.1 res.1 ∧
    (∀ u, res.1.filter (fun e => decide (G.src e = u)) ++ res.2.2 u = rem u) ∧
    (res.1.length < n → res.2.2 res.2.1 = []) := by
  induction n generalizing v rem with
  | zero =>
    simp [walkAux, IsTrailFrom.nil]
  | succ n ih =>
    simp only [walkAux]
    cases hrv : rem v with
    | nil =>
      refine ⟨IsTrailFrom.nil v, ?_, ?_⟩
      · intro u; simp
      · intro _; exact hrv
    | cons e rest =>
      have he_src : G.src e = v := hrem v e (by simp [hrv])
      have hrem' : ∀ u e', e' ∈ Function.update rem v rest u → G.src e' = u := by
        intro u e' he'
        by_cases huv : u = v
        · subst huv
          simp only [Function.update_self] at he'
          exact hrem u e' (by simp [hrv, he'])
        · simp only [Function.update_of_ne huv] at he'
          exact hrem u e' he'
      obtain ⟨htrail, hpart, hstuck⟩ := ih (G.dst e) (Function.update rem v rest) hrem'
      refine ⟨IsTrailFrom.cons he_src htrail, ?_, ?_⟩
      · intro u
        have hu := hpart u
        by_cases huv : u = v
        · subst huv
          simp only [List.filter_cons, he_src, decide_true, ↓reduceIte, List.cons_append]
          simp only [Function.update_self] at hu
          rw [hu, hrv]
        · have hne : decide (G.src e = u) = false := by
            simp [he_src, Ne.symm huv]
          simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
          simp only [Function.update_of_ne huv] at hu
          exact hu
      · intro hlt
        simp only [List.length_cons] at hlt
        exact hstuck (by omega)

lemma list_length_eq_sum_filter_src (es : List E) :
    es.length = ∑ u : V, (es.filter (fun e => decide (G.src e = u))).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.length_cons, List.filter_cons]
    have hsum : ∑ u : V, (if decide (G.src e = u) = true then e :: es.filter (fun x => decide (G.src x = u))
        else es.filter (fun x => decide (G.src x = u))).length
      = ∑ u : V, ((if G.src e = u then 1 else 0) + (es.filter (fun x => decide (G.src x = u))).length) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : G.src e = u
      · simp [h]; omega
      · simp [h]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), ← ih]
    omega

lemma sum_deg_eq_card_edges : ∑ u : V, G.deg u = Fintype.card E := by
  simp only [deg, Fintype.card_subtype]
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp
  · intro u _ v _ huv
    exact Finset.disjoint_left.mpr fun e hu hv =>
      huv ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2)

lemma walkAux_full_props (L : G.ExitLists) (root : V) :
    let res := G.walkAux root (fun v => (L v).val) (Fintype.card E)
    res.1.Nodup ∧
    res.1.length + ∑ u : V, (res.2.2 u).length = Fintype.card E ∧
    res.2.2 res.2.1 = [] ∧
    res.2.1 = root ∧
    (∀ u, res.1.countP (fun e => decide (G.src e = u)) =
          res.1.countP (fun e => decide (G.dst e = u))) := by
  have hrem : ∀ u e, e ∈ (L u).val → G.src e = u := fun u e he => ((L u).property.2 e).mp he
  obtain ⟨htrail, hpart, hstuck⟩ := G.walkAux_spec root (fun v => (L v).val) (Fintype.card E) hrem
  set res := G.walkAux root (fun v => (L v).val) (Fintype.card E) with hres_def
  have hsum : res.1.length + ∑ u : V, (res.2.2 u).length = Fintype.card E := by
    rw [G.list_length_eq_sum_filter_src res.1, ← Finset.sum_add_distrib]
    have hterm : ∀ u : V, (res.1.filter (fun e => decide (G.src e = u))).length + (res.2.2 u).length = G.deg u := by
      intro u
      rw [← List.length_append, hpart u, G.exitList_length]
    simp_rw [hterm]
    exact G.sum_deg_eq_card_edges
  have hnodup : res.1.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro e
    have hcount_filter : List.count e (res.1.filter (fun x => decide (G.src x = G.src e))) = List.count e res.1 := by
      rw [List.count_filter]
      simp
    have hnodup_u : (res.1.filter (fun x => decide (G.src x = G.src e))).Nodup := by
      have hnd := (L (G.src e)).property.1
      rw [← hpart (G.src e)] at hnd
      exact (List.nodup_append.mp hnd).1
    rw [← hcount_filter]
    exact List.nodup_iff_count_le_one.mp hnodup_u e
  have hend_empty : res.2.2 res.2.1 = [] := by
    by_cases hlt : res.1.length < Fintype.card E
    · exact hstuck hlt
    · have hzero : ∑ u : V, (res.2.2 u).length = 0 := by omega
      have h0 : (res.2.2 res.2.1).length = 0 :=
        Finset.sum_eq_zero_iff.mp hzero res.2.1 (Finset.mem_univ _)
      exact List.eq_nil_of_length_eq_zero h0
  have hdst_le : ∀ u, res.1.countP (fun e => decide (G.dst e = u)) ≤ G.deg u := by
    intro u
    rw [List.countP_eq_length_filter]
    have hnd : (res.1.filter (fun e => decide (G.dst e = u))).Nodup := hnodup.filter _
    rw [← List.toFinset_card_of_nodup hnd, ← G.card_in_eq_deg u, Fintype.card_subtype]
    apply Finset.card_le_card
    intro e he
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
    simp [he.2]
  have hsrc_add : ∀ u, res.1.countP (fun e => decide (G.src e = u)) + (res.2.2 u).length = G.deg u := by
    intro u
    rw [List.countP_eq_length_filter, ← List.length_append, hpart u, G.exitList_length]
  have hv_end : res.2.1 = root := by
    have hbal := G.isTrailFrom_countP_balance htrail res.2.1
    have hsrc_end : res.1.countP (fun e => decide (G.src e = res.2.1)) = G.deg res.2.1 := by
      have := hsrc_add res.2.1
      rw [hend_empty] at this
      simpa using this
    have hdst_end := hdst_le res.2.1
    simp only [↓reduceIte] at hbal
    by_contra hne
    simp only [if_neg hne] at hbal
    omega
  have hbal_all : ∀ u, res.1.countP (fun e => decide (G.src e = u)) =
      res.1.countP (fun e => decide (G.dst e = u)) := by
    intro u
    have hbal := G.isTrailFrom_countP_balance htrail u
    rw [hv_end] at hbal
    omega
  exact ⟨hnodup, hsum, hend_empty, hv_end, hbal_all⟩

/-! ### Core Equivalence: Last Exits Form an In-Tree ↔ Greedy Walk Uses All Edges -/

/-- **Core Equivalence**: The deterministic greedy walk from `root` on exit-list
system `L` uses all edges of `G` if and only if the last exits at non-root
vertices form a spanning in-tree rooted at `root`. -/
theorem walk_uses_all_iff_isInTree (L : G.ExitLists) (root : V) :
    (G.walk L root).length = Fintype.card E ↔ G.IsInTree (G.lastExitChoice L root) := by
  have hrem : ∀ u e, e ∈ (L u).val → G.src e = u := fun u e he => ((L u).property.2 e).mp he
  obtain ⟨htrail, hpart, _⟩ := G.walkAux_spec root (fun v => (L v).val) (Fintype.card E) hrem
  obtain ⟨hnodup, hsum, hend_empty, hv_end, hbal_all⟩ := G.walkAux_full_props L root
  set res := G.walkAux root (fun v => (L v).val) (Fintype.card E) with hres_def
  change res.1.length = Fintype.card E ↔ G.IsInTree (G.lastExitChoice L root)
  constructor
  · -- Direction (⇒): Greedy walk uses all edges → last exits form a spanning in-tree.
    intro hfull
    have hall_mem : ∀ e : E, e ∈ res.1 := by
      have hcard : res.1.toFinset.card = Fintype.card E := by
        rw [List.toFinset_card_of_nodup hnodup, hfull]
      have huniv : res.1.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
      intro e
      have : e ∈ res.1.toFinset := by rw [huniv]; exact Finset.mem_univ e
      exact List.mem_toFinset.mp this
    have hrem_nil : ∀ u : V, res.2.2 u = [] := by
      intro u
      have hzero : ∑ w : V, (res.2.2 w).length = 0 := by omega
      exact List.eq_nil_of_length_eq_zero (Finset.sum_eq_zero_iff.mp hzero u (Finset.mem_univ u))
    have hfilter_eq : ∀ u : V, res.1.filter (fun e => decide (G.src e = u)) = (L u).val := by
      intro u
      have := hpart u
      rw [hrem_nil u, List.append_nil] at this
      exact this
    -- For every vertex u and every outgoing edge e' of u, index of e' ≤ index of lastExit u
    have hidx_le : ∀ (u : V) (e' : E), G.src e' = u →
        res.1.idxOf e' ≤ res.1.idxOf (G.lastExit (L u)).val := by
      intro u e' hsrc'
      by_contra hlt
      push_neg at hlt
      set e_last := (G.lastExit (L u)).val
      have hsub : List.Sublist (L u).val res.1 := by
        rw [← hfilter_eq u]
        exact List.filter_sublist
      have he_mem : e' ∈ (L u).val := ((L u).property.2 e').mpr hsrc'
      have hne_nil := G.exitList_ne_nil (L u)
      have hdrop : (L u).val.dropLast ++ [e_last] = (L u).val :=
        List.dropLast_append_getLast hne_nil
      have hsub' : List.Sublist ((L u).val.dropLast ++ [e_last]) res.1 := by
        rw [hdrop]; exact hsub
      have hmem_init : e' ∈ (L u).val.dropLast := by
        rw [← hdrop, List.mem_append, List.mem_singleton] at he_mem
        rcases he_mem with h | rfl
        · exact h
        · omega
      have hpair : List.Sublist [e', e_last] ((L u).val.dropLast ++ [e_last]) :=
        (List.singleton_sublist.mpr hmem_init).append (List.Sublist.refl [e_last])
      have hpair_res : List.Sublist [e', e_last] res.1 := hpair.trans hsub'
      have hidx_lt : res.1.idxOf e' < res.1.idxOf e_last :=
        idxOf_lt_of_sublist_pair hnodup hpair_res
      omega
    -- Now prove IsInTree by strong induction on (Fintype.card E - res.1.idxOf (lastExit u))
    intro v
    suffices ∀ d : ℕ, ∀ u : V, (u ≠ root → Fintype.card E - res.1.idxOf (G.lastExit (L u)).val ≤ d) →
        ∃ k : ℕ, (G.parent (G.lastExitChoice L root))^[k] u = root by
      exact this (Fintype.card E) v (fun _ => Nat.sub_le _ _)
    intro d
    induction d with
    | zero =>
      intro u hu
      by_cases hur : u = root
      · exact ⟨0, hur⟩
      · have hlt : res.1.idxOf (G.lastExit (L u)).val < Fintype.card E := by
          rw [← hfull]
          exact List.idxOf_lt_length_iff.mpr (hall_mem _)
        have := hu hur
        omega
    | succ d ih =>
      intro u hu
      by_cases hur : u = root
      · exact ⟨0, hur⟩
      · set e := (G.lastExit (L u)).val
        set w := G.dst e
        have hw_eq : G.parent (G.lastExitChoice L root) u = w := by
          simp [parent, hur, lastExitChoice, e, w]
        by_cases hwr : w = root
        · exact ⟨1, by simp [hw_eq, hwr]⟩
        · have he_lt : res.1.idxOf e < res.1.length := List.idxOf_lt_length_iff.mpr (hall_mem e)
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt he_lt) with hstep_lt | heq
          · set e' := res.1[res.1.idxOf e + 1]'hstep_lt
            have he'_src : G.src e' = w := by
              have htr := (G.isTrailFrom_getElem_src htrail).2.1 (res.1.idxOf e) hstep_lt
              simpa [e', w, List.getElem_idxOf] using htr
            have he'_idx : res.1.idxOf e' = res.1.idxOf e + 1 :=
              nodup_idxOf_getElem hnodup (res.1.idxOf e + 1) hstep_lt
            have hle_w : res.1.idxOf e' ≤ res.1.idxOf (G.lastExit (L w)).val :=
              hidx_le w e' he'_src
            have hu' : Fintype.card E - res.1.idxOf e ≤ d + 1 := hu hur
            have hbound : Fintype.card E - res.1.idxOf (G.lastExit (L w)).val ≤ d := by
              omega
            obtain ⟨k, hk⟩ := ih w (fun _ => hbound)
            exact ⟨k + 1, by rw [Function.iterate_succ_apply, hw_eq, hk]⟩
          · have hne_res : res.1 ≠ [] := by
              intro hnil; rw [hnil] at he_lt; simp at he_lt
            have hlast_e : res.1.getLast hne_res = e := by
              rw [List.getLast_eq_getElem]
              have hidx_eq : res.1.length - 1 = res.1.idxOf e := by omega
              simp only [hidx_eq, List.getElem_idxOf]
            have hdst_root : G.dst e = root := by
              rw [← hlast_e, (G.isTrailFrom_getElem_src htrail).2.2 hne_res, hv_end]
            exact absurd hdst_root hwr
  · -- Direction (⇐): Last exits form a spanning in-tree → greedy walk uses all edges.
    intro htree
    have hrem_nil : ∀ u : V, res.2.2 u = [] := by
      intro u
      obtain ⟨k, hk⟩ := htree u
      induction k generalizing u with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at hk
        rw [hk, ← hv_end]
        exact hend_empty
      | succ k ih =>
        by_cases hur : u = root
        · rw [hur, ← hv_end]
          exact hend_empty
        · rw [Function.iterate_succ_apply] at hk
          set e := (G.lastExit (L u)).val
          set w := G.dst e
          have hpar : G.parent (G.lastExitChoice L root) u = w := by
            simp [parent, hur, lastExitChoice, e, w]
          rw [hpar] at hk
          have hw_nil : res.2.2 w = [] := ih w hk
          have hsrc_w : res.1.countP (fun x => decide (G.src x = w)) = G.deg w := by
            rw [List.countP_eq_length_filter]
            have hp := hpart w
            rw [hw_nil, List.append_nil] at hp
            rw [hp, G.exitList_length]
          have hdst_w : res.1.countP (fun x => decide (G.dst x = w)) = G.deg w := by
            rw [← hbal_all w, hsrc_w]
          have he_in_res : e ∈ res.1 := by
            have hfilt_nd : (res.1.filter (fun x => decide (G.dst x = w))).Nodup := hnodup.filter _
            have hsub_fin : (res.1.filter (fun x => decide (G.dst x = w))).toFinset ⊆
                Finset.univ.filter (fun x : E => G.dst x = w) := by
              intro x hx
              simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
              simp [hx.2]
            have hcard_eq : (res.1.filter (fun x => decide (G.dst x = w))).toFinset.card =
                (Finset.univ.filter (fun x : E => G.dst x = w)).card := by
              rw [List.toFinset_card_of_nodup hfilt_nd, ← List.countP_eq_length_filter, hdst_w,
                ← G.card_in_eq_deg w, Fintype.card_subtype]
            have heq_fin := Finset.eq_of_subset_of_card_le hsub_fin (le_of_eq hcard_eq.symm)
            have he_mem_fin : e ∈ Finset.univ.filter (fun x : E => G.dst x = w) := by simp [w]
            rw [← heq_fin, List.mem_toFinset, List.mem_filter] at he_mem_fin
            exact he_mem_fin.1
          have he_in_pref : e ∈ res.1.filter (fun x => decide (G.src x = u)) := by
            rw [List.mem_filter]
            exact ⟨he_in_res, by simp [e, (G.lastExit (L u)).property]⟩
          exact suffix_nil_of_getLast_mem_prefix (L u).property.1 (G.exitList_ne_nil (L u))
            (hpart u) he_in_pref
    have hsum_zero : ∑ u : V, (res.2.2 u).length = 0 :=
      Finset.sum_eq_zero fun u _ => by simp [hrem_nil u]
    omega

/-! ### Bijections with Eulerian Tours and Single-Cycle Successor Permutations -/

/-- An Eulerian tour of `G` with fixed first edge `e₀`, represented as a list of edges. -/
structure EulerTour (e₀ : E) where
  edges : List E
  nodup : edges.Nodup
  mem_all : ∀ e : E, e ∈ edges
  head_eq : edges.head? = some e₀
  trail : G.IsTrailFrom (G.src e₀) (G.src e₀) edges

lemma eulerTour_ext {e₀ : E} {t₁ t₂ : G.EulerTour e₀} (h : t₁.edges = t₂.edges) : t₁ = t₂ := by
  cases t₁; cases t₂; simp only at h; subst h; rfl

lemma eulerTour_length {e₀ : E} (t : G.EulerTour e₀) : t.edges.length = Fintype.card E := by
  rw [← List.toFinset_card_of_nodup t.nodup]
  have huniv : t.edges.toFinset = Finset.univ := by
    ext e; simp [t.mem_all e]
  rw [huniv, Finset.card_univ]

/-- Walking a list of edges whose filter at every vertex equals `rem` recovers the list. -/
lemma walkAux_of_filter_eq {v₀ v₁ : V} {es : List E} (htrail : G.IsTrailFrom v₀ v₁ es)
    (rem : V → List E) (hrem : ∀ u, rem u = es.filter (fun e => decide (G.src e = u)))
    (n : ℕ) (hn : es.length ≤ n) :
    (G.walkAux v₀ rem n).1 = es := by
  induction htrail generalizing rem n with
  | nil v =>
    cases n with
    | zero => rfl
    | succ n =>
      simp [walkAux, hrem v]
  | @cons v₀ v₁ e es hsrc htail ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hrv : rem v₀ = e :: es.filter (fun x => decide (G.src x = v₀)) := by
        rw [hrem v₀, List.filter_cons, hsrc]
        simp
      simp only [walkAux, hrv]
      congr 1
      apply ih (Function.update rem v₀ (es.filter (fun x => decide (G.src x = v₀))))
      · intro u
        by_cases huv : u = v₀
        · subst huv; simp
        · rw [Function.update_of_ne huv, hrem u, List.filter_cons]
          have hne : decide (G.src e = u) = false := by simp [hsrc, Ne.symm huv]
          simp [hne]
      · simp only [List.length_cons] at hn; omega

/-- Bijection between successful rooted exit-list systems and Eulerian tours
with fixed first edge `e₀`. -/
def successfulRootedExitListsEquivEulerTour (e₀ : E) :
    {L : G.RootedExitLists e₀ // (G.walk L.val (G.src e₀)).length = Fintype.card E} ≃
      G.EulerTour e₀ where
  toFun L :=
    { edges := G.walk L.val.val (G.src e₀)
      nodup := (G.walkAux_full_props L.val.val (G.src e₀)).1
      mem_all := by
        have hnodup' : (G.walk L.val.val (G.src e₀)).Nodup :=
          (G.walkAux_full_props L.val.val (G.src e₀)).1
        have hcard : (G.walk L.val.val (G.src e₀)).toFinset.card = Fintype.card E := by
          rw [List.toFinset_card_of_nodup hnodup', L.property]
        have huniv := Finset.eq_univ_of_card _ hcard
        intro e
        exact List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ e)
      head_eq := by
        have hcard_pos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hcard_pos)
        have hheadL := L.val.property
        cases hL0 : (L.val.val (G.src e₀)).val with
        | nil => rw [hL0] at hheadL; simp at hheadL
        | cons e' rest =>
          rw [hL0] at hheadL
          simp only [List.head?_cons, Option.some.injEq] at hheadL
          subst hheadL
          simp [walk, hm, walkAux, hL0]
      trail := by
        have hrem : ∀ u e, e ∈ (L.val.val u).val → G.src e = u :=
          fun u e he => ((L.val.val u).property.2 e).mp he
        have htrail := (G.walkAux_spec (G.src e₀) (fun v => (L.val.val v).val) (Fintype.card E) hrem).1
        have hv_end := (G.walkAux_full_props L.val.val (G.src e₀)).2.2.2.1
        rw [hv_end] at htrail
        exact htrail }
  invFun t :=
    ⟨⟨fun v =>
        ⟨t.edges.filter (fun e => decide (G.src e = v)),
          t.nodup.filter _,
          fun e => by simp [t.mem_all e]⟩,
      by
        dsimp only
        cases hed : t.edges with
        | nil => have := t.head_eq; rw [hed] at this; simp at this
        | cons e' rest =>
          have := t.head_eq
          rw [hed] at this
          simp only [List.head?_cons, Option.some.injEq] at this
          subst this
          simp [hed]⟩,
      by
        have hwalk_eq : G.walk (fun v => ⟨t.edges.filter (fun e => decide (G.src e = v)),
            t.nodup.filter _, fun e => by simp [t.mem_all e]⟩) (G.src e₀) = t.edges :=
          G.walkAux_of_filter_eq t.trail
            (fun v => t.edges.filter (fun e => decide (G.src e = v))) (fun _ => rfl)
            (Fintype.card E) (le_of_eq (G.eulerTour_length t))
        rw [hwalk_eq, G.eulerTour_length t]⟩
  left_inv L := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    apply Subtype.ext
    have hrem : ∀ u e, e ∈ (L.val.val u).val → G.src e = u :=
      fun u e he => ((L.val.val u).property.2 e).mp he
    obtain ⟨_, hpart, _⟩ := G.walkAux_spec (G.src e₀) (fun v => (L.val.val v).val) (Fintype.card E) hrem
    obtain ⟨_, hsum, _, _, _⟩ := G.walkAux_full_props L.val.val (G.src e₀)
    have hfull : (G.walk L.val.val (G.src e₀)).length = Fintype.card E := L.property
    have hzero : ∑ u : V, ((G.walkAux (G.src e₀) (fun v => (L.val.val v).val) (Fintype.card E)).2.2 u).length = 0 := by
      change (G.walk L.val.val (G.src e₀)).length + _ = _ at hsum
      omega
    have hnil : (G.walkAux (G.src e₀) (fun v => (L.val.val v).val) (Fintype.card E)).2.2 v = [] :=
      List.eq_nil_of_length_eq_zero (Finset.sum_eq_zero_iff.mp hzero v (Finset.mem_univ v))
    have hp := hpart v
    rw [hnil, List.append_nil] at hp
    exact hp
  right_inv t := by
    apply G.eulerTour_ext
    exact G.walkAux_of_filter_eq t.trail
      (fun v => t.edges.filter (fun e => decide (G.src e = v))) (fun _ => rfl)
      (Fintype.card E) (le_of_eq (G.eulerTour_length t))

/-- Edge-successor permutations compatible with vertex incidences (`src (σ e) = dst e`). -/
abbrev SuccessorPerm :=
  {σ : Equiv.Perm E // ∀ e : E, G.src (σ e) = G.dst e}

/-- Single-cycle edge-successor permutations (Eulerian circuits). -/
abbrev EulerCircuit (e₀ : E) :=
  {σ : G.SuccessorPerm // ∀ e : E, ∃ k : ℕ, σ.val^[k] e₀ = e}

/-- Bijection between local incoming-to-outgoing bijections at each vertex and
global edge-successor permutations. -/
def bijectionSystemEquivSuccessorPerm :
    (∀ v : V, G.In v ≃ G.Out v) ≃ G.SuccessorPerm where
  toFun f :=
    ⟨{ toFun := fun e => (f (G.dst e) ⟨e, rfl⟩).val
       invFun := fun e => ((f (G.src e)).symm ⟨e, rfl⟩).val
       left_inv := fun e => by
         dsimp only
         have hcast : ∀ {u v : V} (h : u = v) (x : E) (hx : G.src x = u),
             ((f u).symm ⟨x, hx⟩).val = ((f v).symm ⟨x, h ▸ hx⟩).val := by
           rintro u _ rfl x hx; rfl
         rw [hcast (f (G.dst e) ⟨e, rfl⟩).property _ rfl]
         exact congrArg Subtype.val ((f (G.dst e)).symm_apply_apply ⟨e, rfl⟩)
       right_inv := fun e => by
         dsimp only
         have hcast : ∀ {u v : V} (h : u = v) (x : E) (hx : G.dst x = u),
             (f u ⟨x, hx⟩).val = (f v ⟨x, h ▸ hx⟩).val := by
           rintro u _ rfl x hx; rfl
         rw [hcast ((f (G.src e)).symm ⟨e, rfl⟩).property _ rfl]
         exact congrArg Subtype.val ((f (G.src e)).apply_symm_apply ⟨e, rfl⟩) },
     fun e => (f (G.dst e) ⟨e, rfl⟩).property⟩
  invFun σ v :=
    { toFun := fun e => ⟨σ.val e.val, (σ.property e.val).trans e.property⟩
      invFun := fun e => ⟨σ.val.symm e.val, by
        have := σ.property (σ.val.symm e.val)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm.trans e.property⟩
      left_inv := fun e => Subtype.ext (σ.val.symm_apply_apply e.val)
      right_inv := fun e => Subtype.ext (σ.val.apply_symm_apply e.val) }
  left_inv f := by
    funext v
    ext ⟨e, he⟩
    subst he
    rfl
  right_inv σ := by
    apply Subtype.ext
    ext e
    rfl

/-- Orbit properties of a single-cycle edge-successor permutation. -/
lemma eulerCircuit_orbit_props {e₀ : E} (σ : G.EulerCircuit e₀) :
    let m := Fintype.card E
    let l : List E := List.ofFn (fun i : Fin m => σ.val.val^[i.val] e₀)
    l.Nodup ∧ (∀ e : E, e ∈ l) ∧ σ.val.val^[m] e₀ = e₀ := by
  set m := Fintype.card E
  have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨e₀⟩
  let f_orb : Fin m → E := fun i => σ.val.val^[i.val] e₀
  let l : List E := List.ofFn f_orb
  have hlen : l.length = m := List.length_ofFn
  -- Find the smallest positive period d of e₀ under σ
  have hex : ∃ d > 0, σ.val.val^[d] e₀ = e₀ := by
    have hfin : ¬ Function.Injective (fun n : ℕ => σ.val.val^[n] e₀) :=
      not_injective_infinite_finite _
    rw [Function.Injective] at hfin
    push_neg at hfin
    obtain ⟨a, b, hab, hne⟩ := hfin
    have hlt_or : a < b ∨ b < a := by omega
    rcases hlt_or with hlt | hlt
    · refine ⟨b - a, by omega, ?_⟩
      have hba : a + (b - a) = b := by omega
      rw [← hba, Function.iterate_add_apply] at hab
      exact (σ.val.val.bijective.iterate a).1 hab.symm
    · refine ⟨a - b, by omega, ?_⟩
      have hab' : b + (a - b) = a := by omega
      rw [← hab', Function.iterate_add_apply] at hab
      exact (σ.val.val.bijective.iterate b).1 hab
  let d := Nat.find hex
  have hd_pos : 0 < d := (Nat.find_spec hex).1
  have hd_eq : σ.val.val^[d] e₀ = e₀ := (Nat.find_spec hex).2
  have hmul : ∀ q : ℕ, σ.val.val^[d * q] e₀ = e₀ := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hd_eq]
  have hmod : ∀ n : ℕ, σ.val.val^[n] e₀ = σ.val.val^[n % d] e₀ := by
    intro n
    have hdiv : n % d + d * (n / d) = n := by
      have := Nat.div_add_mod n d; omega
    conv_lhs => rw [← hdiv, Function.iterate_add_apply, hmul]
  have hm_le_d : m ≤ d := by
    have hsurj_d : Function.Surjective (fun i : Fin d => σ.val.val^[i.val] e₀) := by
      intro x
      obtain ⟨n, hn⟩ := σ.property x
      exact ⟨⟨n % d, Nat.mod_lt n hd_pos⟩, (hmod n).symm.trans hn⟩
    simpa [m] using Fintype.card_le_of_surjective _ hsurj_d
  have hinj : Function.Injective f_orb := by
    intro i j hij
    dsimp only [f_orb] at hij
    ext
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := by omega
    rcases hlt_or with hlt | hlt
    · have hba : i.val + (j.val - i.val) = j.val := by omega
      have hij' : σ.val.val^[i.val] (σ.val.val^[j.val - i.val] e₀) = σ.val.val^[i.val] e₀ := by
        rw [← Function.iterate_add_apply, hba, hij]
      exact Nat.find_min hex (by omega) ⟨by omega, (σ.val.val.bijective.iterate i.val).1 hij'⟩
    · have hba : j.val + (i.val - j.val) = i.val := by omega
      have hij' : σ.val.val^[j.val] (σ.val.val^[i.val - j.val] e₀) = σ.val.val^[j.val] e₀ := by
        rw [← Function.iterate_add_apply, hba, hij.symm]
      exact Nat.find_min hex (by omega) ⟨by omega, (σ.val.val.bijective.iterate j.val).1 hij'⟩
  have hbij : Function.Bijective f_orb :=
    (Fintype.bijective_iff_injective_and_card f_orb).mpr ⟨hinj, by simp [m]⟩
  have hnodup : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    simp only [l, List.getElem_ofFn] at hij
    have h1 := hinj hij
    exact Fin.ext (Fin.mk.inj h1)
  have hmem_all : ∀ e : E, e ∈ l := by
    intro e
    obtain ⟨i, hi⟩ := hbij.2 e
    exact List.mem_ofFn.mpr ⟨i, hi⟩
  have hperiod_m : σ.val.val^[m] e₀ = e₀ := by
    obtain ⟨k, hk⟩ := hbij.2 (σ.val.val^[m] e₀)
    dsimp only [f_orb] at hk
    by_cases hk0 : k.val = 0
    · simpa [hk0] using hk.symm
    · have hadd : k.val + (m - k.val) = m := by omega
      have h1 : σ.val.val^[k.val] (σ.val.val^[m - k.val] e₀) = σ.val.val^[k.val] e₀ := by
        rw [← Function.iterate_add_apply, hadd, hk]
      have h2 : f_orb ⟨m - k.val, by omega⟩ = f_orb ⟨0, hm_pos⟩ :=
        (σ.val.val.bijective.iterate k.val).1 h1
      have h3 := Fin.mk.inj (hinj h2)
      omega
  exact ⟨hnodup, hmem_all, hperiod_m⟩

/-- Forward map from Eulerian edge-list tours to single-cycle successor permutations. -/
def eulerTourToCircuit (e₀ : E) (t : G.EulerTour e₀) : G.EulerCircuit e₀ := by
  set m := Fintype.card E with hm_def
  have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨e₀⟩
  have hlen : t.edges.length = m := G.eulerTour_length t
  let f : E → E := fun e =>
    t.edges[(t.edges.idxOf e + 1) % m]'(by rw [hlen]; exact Nat.mod_lt _ hm_pos)
  let g : E → E := fun e =>
    t.edges[(t.edges.idxOf e + m - 1) % m]'(by rw [hlen]; exact Nat.mod_lt _ hm_pos)
  have hf_idx : ∀ i : ℕ, (hi : i < m) →
      f (t.edges[i]'(by rw [hlen]; exact hi)) =
        t.edges[(i + 1) % m]'(by rw [hlen]; exact Nat.mod_lt _ hm_pos) := by
    intro i hi
    simp only [f, nodup_idxOf_getElem t.nodup i (by rw [hlen]; exact hi)]
  have hfg : ∀ e, g (f e) = e := by
    intro e
    have hi : t.edges.idxOf e < m := hlen ▸ List.idxOf_lt_length_iff.mpr (t.mem_all e)
    have h1 : t.edges.idxOf (f e) = (t.edges.idxOf e + 1) % m :=
      nodup_idxOf_getElem t.nodup _ _
    simp only [g, h1]
    have hmod : ((t.edges.idxOf e + 1) % m + m - 1) % m = t.edges.idxOf e := by
      by_cases hlast : t.edges.idxOf e + 1 = m
      · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hlt : t.edges.idxOf e + 1 < m := by omega
        have hinner : (t.edges.idxOf e + 1) % m = t.edges.idxOf e + 1 := Nat.mod_eq_of_lt hlt
        rw [hinner]
        have : t.edges.idxOf e + 1 + m - 1 = t.edges.idxOf e + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    simp only [hmod, List.getElem_idxOf]
  have hgf : ∀ e, f (g e) = e := by
    intro e
    have hi : t.edges.idxOf e < m := hlen ▸ List.idxOf_lt_length_iff.mpr (t.mem_all e)
    have h1 : t.edges.idxOf (g e) = (t.edges.idxOf e + m - 1) % m :=
      nodup_idxOf_getElem t.nodup _ _
    simp only [f, h1]
    have hmod : ((t.edges.idxOf e + m - 1) % m + 1) % m = t.edges.idxOf e := by
      by_cases h0 : t.edges.idxOf e = 0
      · rw [h0, zero_add]
        have hinner : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
        rw [hinner]
        have hsub : m - 1 + 1 = m := by omega
        rw [hsub, Nat.mod_self]
      · have hadd : t.edges.idxOf e + m - 1 = (t.edges.idxOf e - 1) + m := by omega
        rw [hadd, Nat.add_mod_right]
        have hinner : (t.edges.idxOf e - 1) % m = t.edges.idxOf e - 1 := Nat.mod_eq_of_lt (by omega)
        rw [hinner]
        have hsub : t.edges.idxOf e - 1 + 1 = t.edges.idxOf e := by omega
        rw [hsub, Nat.mod_eq_of_lt hi]
    simp only [hmod, List.getElem_idxOf]
  let σ : Equiv.Perm E := ⟨f, g, hfg, hgf⟩
  have hcompat : ∀ e : E, G.src (σ e) = G.dst e := by
    intro e
    have hi : t.edges.idxOf e < m := hlen ▸ List.idxOf_lt_length_iff.mpr (t.mem_all e)
    by_cases hlast : t.edges.idxOf e + 1 < m
    · have hmod : (t.edges.idxOf e + 1) % m = t.edges.idxOf e + 1 := Nat.mod_eq_of_lt hlast
      change G.src (t.edges[(t.edges.idxOf e + 1) % m]'(by rw [hlen]; exact Nat.mod_lt _ hm_pos)) = G.dst e
      simp only [hmod]
      have htr := (G.isTrailFrom_getElem_src t.trail).2.1 (t.edges.idxOf e) (by rw [hlen]; exact hlast)
      simpa [List.getElem_idxOf] using htr
    · have heq : t.edges.idxOf e + 1 = m := by omega
      have hmod : (t.edges.idxOf e + 1) % m = 0 := by rw [heq, Nat.mod_self]
      change G.src (t.edges[(t.edges.idxOf e + 1) % m]'(by rw [hlen]; exact Nat.mod_lt _ hm_pos)) = G.dst e
      simp only [hmod]
      have h0 : G.src (t.edges[0]'(by rw [hlen]; exact hm_pos)) = G.src e₀ :=
        (G.isTrailFrom_getElem_src t.trail).1 (by rw [hlen]; exact hm_pos)
      have hne : t.edges ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
      have hlast_e : t.edges.getLast hne = e := by
        rw [List.getLast_eq_getElem]
        have hidx_eq : t.edges.length - 1 = t.edges.idxOf e := by omega
        simp only [hidx_eq, List.getElem_idxOf]
      have hdst : G.dst e = G.src e₀ := by
        rw [← hlast_e]
        exact (G.isTrailFrom_getElem_src t.trail).2.2 hne
      rw [h0, hdst]
  have h0_eq : t.edges[0]'(by rw [hlen]; exact hm_pos) = e₀ :=
    getElem_zero_of_head? t.head_eq (by rw [hlen]; exact hm_pos)
  have hiter : ∀ k : ℕ, σ^[k] e₀ = t.edges[k % m]'(by rw [hlen]; exact Nat.mod_lt _ hm_pos) := by
    intro k
    induction k with
    | zero => simp [h0_eq]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change f (t.edges[k % m]'(by rw [hlen]; exact Nat.mod_lt _ hm_pos)) = _
      rw [hf_idx (k % m) (Nat.mod_lt _ hm_pos)]
      congr 1
      simp [Nat.add_mod]
  have horbit : ∀ e : E, ∃ k : ℕ, σ^[k] e₀ = e := by
    intro e
    refine ⟨t.edges.idxOf e, ?_⟩
    rw [hiter]
    have hi : t.edges.idxOf e < m := hlen ▸ List.idxOf_lt_length_iff.mpr (t.mem_all e)
    simp [Nat.mod_eq_of_lt hi]
  exact ⟨⟨σ, hcompat⟩, horbit⟩

/-- Inverse map from single-cycle successor permutations to Eulerian edge-list tours. -/
def eulerCircuitToTour (e₀ : E) (σ : G.EulerCircuit e₀) : G.EulerTour e₀ :=
  { edges := List.ofFn (fun i : Fin (Fintype.card E) => σ.val.val^[i.val] e₀)
    nodup := (G.eulerCircuit_orbit_props σ).1
    mem_all := (G.eulerCircuit_orbit_props σ).2.1
    head_eq := by
      have hm_pos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
      have hne : (List.ofFn (fun i : Fin (Fintype.card E) => σ.val.val^[i.val] e₀)) ≠ [] := by
        intro h
        have := congrArg List.length h
        simp at this
        omega
      rw [List.head?_eq_head hne, List.head_eq_getElem_zero]
      simp
    trail := by
      set m := Fintype.card E
      have hperiod_m : σ.val.val^[m] e₀ = e₀ := (G.eulerCircuit_orbit_props σ).2.2
      suffices ∀ (k : ℕ) (hk : k ≤ m),
          G.IsTrailFrom (G.src (σ.val.val^[m - k] e₀)) (G.src e₀)
            (List.ofFn (fun i : Fin k => σ.val.val^[m - k + i.val] e₀)) by
        have h := this m (le_refl m)
        simpa using h
      intro k
      induction k with
      | zero =>
        intro _
        rw [Nat.sub_zero, hperiod_m, List.ofFn_zero]
        exact IsTrailFrom.nil _
      | succ k ih =>
        intro hk
        rw [List.ofFn_succ]
        refine IsTrailFrom.cons (by simp) ?_
        have hdst : G.dst (σ.val.val^[m - (k + 1) + (0 : Fin (k + 1)).val] e₀) =
            G.src (σ.val.val^[m - k] e₀) := by
          have h1 : m - k = (m - (k + 1)) + 1 := by omega
          simp only [Fin.val_zero, add_zero]
          rw [h1, Function.iterate_succ_apply', σ.val.property]
        rw [hdst]
        have hfn : (fun i : Fin k => σ.val.val^[m - (k + 1) + i.succ.val] e₀) =
            (fun i : Fin k => σ.val.val^[m - k + i.val] e₀) := by
          funext i
          have hidx : m - (k + 1) + i.succ.val = m - k + i.val := by
            change m - (k + 1) + (i.val + 1) = m - k + i.val
            omega
          rw [hidx]
        rw [hfn]
        exact ih (by omega) }

/-- Bijection between Eulerian edge-list tours starting with `e₀` and
single-cycle edge-successor permutations. -/
def eulerTourEquivEulerCircuit (e₀ : E) :
    G.EulerTour e₀ ≃ G.EulerCircuit e₀ where
  toFun := G.eulerTourToCircuit e₀
  invFun := G.eulerCircuitToTour e₀
  left_inv t := by
    apply G.eulerTour_ext
    set m := Fintype.card E
    have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨e₀⟩
    have hlen : t.edges.length = m := G.eulerTour_length t
    have h0 : t.edges[0]'(by rw [hlen]; exact hm_pos) = e₀ :=
      getElem_zero_of_head? t.head_eq (by rw [hlen]; exact hm_pos)
    have hstep : ∀ e : E, (G.eulerTourToCircuit e₀ t).val.val e =
        t.edges[(t.edges.idxOf e + 1) % m]'(by rw [hlen]; exact Nat.mod_lt _ hm_pos) := fun _ => rfl
    have hiter : ∀ j (hj : j < m),
        (G.eulerTourToCircuit e₀ t).val.val^[j] e₀ = t.edges[j]'(by rw [hlen]; exact hj) := by
      intro j
      induction j with
      | zero => intro _; exact h0.symm
      | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', ih (by omega), hstep,
          nodup_idxOf_getElem t.nodup j (by rw [hlen]; omega)]
        simp only [Nat.mod_eq_of_lt hj]
    change List.ofFn (fun i : Fin m => (G.eulerTourToCircuit e₀ t).val.val^[i.val] e₀) = t.edges
    apply List.ext_getElem
    · rw [List.length_ofFn, hlen]
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      exact hiter i (by simpa [hlen] using hi2)
  right_inv σ := by
    apply Subtype.ext
    apply Subtype.ext
    ext e
    set m := Fintype.card E
    have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨e₀⟩
    obtain ⟨hl_nodup, hl_mem, hperiod_m⟩ := G.eulerCircuit_orbit_props σ
    let l : List E := List.ofFn (fun i : Fin m => σ.val.val^[i.val] e₀)
    have hlen : l.length = m := List.length_ofFn
    change l[(l.idxOf e + 1) % m]'(by rw [hlen]; exact Nat.mod_lt _ hm_pos) = σ.val.val e
    have hi_len : l.idxOf e < l.length := List.idxOf_lt_length_iff.mpr (hl_mem e)
    have hi : l.idxOf e < m := hlen ▸ hi_len
    have he_eq : σ.val.val^[l.idxOf e] e₀ = e := by
      have hget : l[l.idxOf e]'hi_len = e := List.getElem_idxOf hi_len
      have hget' : l[l.idxOf e]'hi_len = σ.val.val^[l.idxOf e] e₀ :=
        List.getElem_ofFn (f := fun i : Fin m => σ.val.val^[i.val] e₀) hi_len
      exact hget'.symm.trans hget
    rw [List.getElem_ofFn]
    simp only
    by_cases hlast : l.idxOf e + 1 < m
    · rw [Nat.mod_eq_of_lt hlast, Function.iterate_succ_apply', he_eq]
    · have heq : l.idxOf e + 1 = m := by omega
      rw [heq, Nat.mod_self]
      have : σ.val.val e = σ.val.val^[m] e₀ := by
        rw [← heq, Function.iterate_succ_apply', he_eq]
      rw [this, hperiod_m]
      rfl

instance instFintypeEulerTour (e₀ : E) : Fintype (G.EulerTour e₀) :=
  Fintype.ofEquiv (G.EulerCircuit e₀) (G.eulerTourEquivEulerCircuit e₀).symm

/-! ### Counting Exit Lists and the BEST Theorem -/

lemma card_exitList (v : V) : Fintype.card (G.ExitList v) = (G.deg v).factorial := by
  rw [Fintype.card_congr (G.exitListEquivFin v)]
  have e : (Fin (G.deg v) ≃ G.Out v) ≃ Equiv.Perm (Fin (G.deg v)) :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (by simp [deg]))
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

/-- Bijection between exit lists at `v` with fixed first element `e` and
permutations of the remaining `deg v - 1` outgoing edges. -/
def exitListHeadEquiv (v : V) (e : G.Out v) :
    {l : G.ExitList v // l.val.head? = some e.val} ≃
      (Fin (G.deg v - 1) ≃ {x : G.Out v // x ≠ e}) where
  toFun l :=
    let e' : Fin (G.deg v) ≃ G.Out v := G.exitListEquivFin v l.val
    have h0 : e' ⟨0, G.deg_pos v⟩ = e := by
      apply Subtype.ext
      exact getElem_zero_of_head? l.property (by rw [G.exitList_length l.val]; exact G.deg_pos v)
    Equiv.ofBijective
      (fun i => ⟨e' ⟨i.val + 1, by have := G.deg_pos v; omega⟩, by
        intro heq
        have := e'.injective (heq.trans h0.symm)
        simp at this⟩)
      (by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨?_, ?_⟩
        · intro i j hij
          have := e'.injective (congrArg Subtype.val hij)
          ext; simpa using Fin.mk.inj this
        · simp [Fintype.card_subtype_compl, deg])
  invFun f := by
    let l_list : List E := e.val :: List.ofFn (fun i : Fin (G.deg v - 1) => (f i).val.val)
    have hnd : l_list.Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
        exact (f i).property (Subtype.ext hi)
      · rw [List.nodup_iff_injective_getElem]
        intro i j hij
        simp only [List.getElem_ofFn] at hij
        have h1 : (⟨i.val, by simpa using i.isLt⟩ : Fin (G.deg v - 1)) =
            ⟨j.val, by simpa using j.isLt⟩ := f.injective (Subtype.ext (Subtype.ext hij))
        exact Fin.ext (Fin.mk.inj h1)
    have hmem : ∀ x : E, x ∈ l_list ↔ G.src x = v := by
      intro x
      constructor
      · intro hx
        simp only [l_list, List.mem_cons, List.mem_ofFn] at hx
        rcases hx with rfl | ⟨i, rfl⟩
        · exact e.property
        · exact (f i).val.property
      · intro hx
        by_cases hxe : (⟨x, hx⟩ : G.Out v) = e
        · have : x = e.val := congrArg Subtype.val hxe
          simp [l_list, this]
        · simp only [l_list, List.mem_cons, List.mem_ofFn]
          right
          refine ⟨f.symm ⟨⟨x, hx⟩, hxe⟩, ?_⟩
          simp
    exact ⟨⟨l_list, hnd, hmem⟩, rfl⟩
  left_inv l := by
    apply Subtype.ext
    apply Subtype.ext
    have hd : 0 < G.deg v := G.deg_pos v
    have hlen : l.val.val.length = G.deg v := G.exitList_length l.val
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro i hi1 hi2
      cases i with
      | zero =>
        exact (getElem_zero_of_head? l.property hi2).symm
      | succ j =>
        simp [exitListEquivFin]
  right_inv f := by
    ext i
    simp [exitListEquivFin]

lemma card_exitList_head (v : V) (e : G.Out v) :
    Fintype.card {l : G.ExitList v // l.val.head? = some e.val} = (G.deg v - 1).factorial := by
  rw [Fintype.card_congr (G.exitListHeadEquiv v e)]
  have hcard : Fintype.card {x : G.Out v // x ≠ e} = G.deg v - 1 := by
    simp [Fintype.card_subtype_compl, deg]
  have e' : (Fin (G.deg v - 1) ≃ {x : G.Out v // x ≠ e}) ≃ Equiv.Perm (Fin (G.deg v - 1)) :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hcard)
  rw [Fintype.card_congr e', Fintype.card_perm, Fintype.card_fin]

/-- Reversing an exit list turns its last element into its first element. -/
def exitListLastEquivHead (v : V) (e : G.Out v) :
    {l : G.ExitList v // G.lastExit l = e} ≃
      {l : G.ExitList v // l.val.head? = some e.val} where
  toFun l :=
    ⟨⟨l.val.val.reverse, List.nodup_reverse.mpr l.val.property.1,
      fun x => by simp [l.val.property.2]⟩,
      by
        rw [List.head?_reverse, List.getLast?_eq_getLast_of_ne_nil (G.exitList_ne_nil l.val)]
        exact congrArg some (congrArg Subtype.val l.property)⟩
  invFun l :=
    ⟨⟨l.val.val.reverse, List.nodup_reverse.mpr l.val.property.1,
      fun x => by simp [l.val.property.2]⟩,
      by
        apply Subtype.ext
        have hne : l.val.val.reverse ≠ [] := by
          simp [G.exitList_ne_nil l.val]
        have h1 : (l.val.val.reverse).getLast hne = l.val.val.head (G.exitList_ne_nil l.val) :=
          List.getLast_reverse hne
        have h2 : some (l.val.val.head (G.exitList_ne_nil l.val)) = some e.val := by
          rw [← List.head?_eq_head (G.exitList_ne_nil l.val), l.property]
        exact h1.trans (Option.some.inj h2)⟩
  left_inv l := by apply Subtype.ext; apply Subtype.ext; simp
  right_inv l := by apply Subtype.ext; apply Subtype.ext; simp

lemma card_exitList_last (v : V) (e : G.Out v) :
    Fintype.card {l : G.ExitList v // G.lastExit l = e} = (G.deg v - 1).factorial := by
  rw [Fintype.card_congr (G.exitListLastEquivHead v e), G.card_exitList_head v e]

/-- Decompose rooted exit-list systems whose last exits form an in-tree by their
underlying spanning in-tree `t : InTree (src e₀)`. -/
def rootedInTreeExitListsEquivSigma (e₀ : E) :
    {L : G.RootedExitLists e₀ // G.IsInTree (G.lastExitChoice L.val (G.src e₀))} ≃
      (t : G.InTree (G.src e₀)) ×
        ({l : G.ExitList (G.src e₀) // l.val.head? = some e₀} ×
          ∀ v : {u : V // u ≠ G.src e₀}, {l : G.ExitList v.val // G.lastExit l = t.val v.val v.property}) where
  toFun L :=
    ⟨⟨G.lastExitChoice L.val.val (G.src e₀), L.property⟩,
      ⟨L.val.val (G.src e₀), L.val.property⟩,
      fun v => ⟨L.val.val v.val, rfl⟩⟩
  invFun p :=
    ⟨⟨fun v => if h : v = G.src e₀ then h ▸ p.2.1.val else (p.2.2 ⟨v, h⟩).val,
      by simp [p.2.1.property]⟩,
      by
        have hchoice : G.lastExitChoice
            (fun v => if h : v = G.src e₀ then h ▸ p.2.1.val else (p.2.2 ⟨v, h⟩).val)
            (G.src e₀) = p.1.val := by
          funext v hv
          simp only [lastExitChoice, dif_neg hv]
          exact (p.2.2 ⟨v, hv⟩).property
        rw [hchoice]
        exact p.1.property⟩
  left_inv L := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    by_cases h : v = G.src e₀
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨⟨t, ht⟩, ⟨l0, hl0⟩, rest⟩
    have hchoice : G.lastExitChoice
        (fun v => if h : v = G.src e₀ then h ▸ l0 else (rest ⟨v, h⟩).val)
        (G.src e₀) = t := by
      funext v hv
      simp only [lastExitChoice, dif_neg hv]
      exact (rest ⟨v, hv⟩).property
    have hsig : ∀ (t₁ t₂ : G.InTree (G.src e₀)) (h : t₁ = t₂)
        (a₁ a₂ : {l : G.ExitList (G.src e₀) // l.val.head? = some e₀}) (ha : a₁ = a₂)
        (b₁ : ∀ v : {u : V // u ≠ G.src e₀}, {l : G.ExitList v.val // G.lastExit l = t₁.val v.val v.property})
        (b₂ : ∀ v : {u : V // u ≠ G.src e₀}, {l : G.ExitList v.val // G.lastExit l = t₂.val v.val v.property})
        (hb : ∀ v, (b₁ v).val = (b₂ v).val),
        (⟨t₁, a₁, b₁⟩ : (t : G.InTree (G.src e₀)) ×
          ({l : G.ExitList (G.src e₀) // l.val.head? = some e₀} ×
            ∀ v : {u : V // u ≠ G.src e₀}, {l : G.ExitList v.val // G.lastExit l = t.val v.val v.property})) =
        ⟨t₂, a₂, b₂⟩ := by
      rintro t₁ _ rfl a₁ _ rfl b₁ b₂ hb
      congr 1
      refine Prod.ext rfl ?_
      funext v
      exact Subtype.ext (hb v)
    exact hsig _ _ (Subtype.ext hchoice) _ _ (Subtype.ext (by simp)) _ _ (fun ⟨v, hv⟩ => by simp [hv])

/-- Exact count of rooted exit-list systems whose last exits form a spanning in-tree. -/
theorem card_rootedExitLists_isInTree (e₀ : E) :
    Fintype.card {L : G.RootedExitLists e₀ // G.IsInTree (G.lastExitChoice L.val (G.src e₀))} =
      Fintype.card (G.InTree (G.src e₀)) * ∏ v : V, (G.deg v - 1).factorial := by
  rw [Fintype.card_congr (G.rootedInTreeExitListsEquivSigma e₀), Fintype.card_sigma]
  have hfiber : ∀ t : G.InTree (G.src e₀),
      Fintype.card ({l : G.ExitList (G.src e₀) // l.val.head? = some e₀} ×
        ∀ v : {u : V // u ≠ G.src e₀}, {l : G.ExitList v.val // G.lastExit l = t.val v.val v.property}) =
      ∏ v : V, (G.deg v - 1).factorial := by
    intro t
    rw [Fintype.card_prod, Fintype.card_pi]
    have hhead : Fintype.card {l : G.ExitList (G.src e₀) // l.val.head? = some e₀} =
        (G.deg (G.src e₀) - 1).factorial :=
      G.card_exitList_head (G.src e₀) ⟨e₀, rfl⟩
    rw [hhead]
    have hrest : ∏ v : {u : V // u ≠ G.src e₀},
        Fintype.card {l : G.ExitList v.val // G.lastExit l = t.val v.val v.property} =
        ∏ v ∈ Finset.univ.erase (G.src e₀), (G.deg v - 1).factorial := by
      simp_rw [G.card_exitList_last]
      exact (Finset.prod_subtype (Finset.univ.erase (G.src e₀)) (by intro x; simp)
        (fun v => (G.deg v - 1).factorial)).symm
    rw [hrest, Finset.mul_prod_erase Finset.univ (fun v => (G.deg v - 1).factorial) (Finset.mem_univ _)]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Exact count of successful rooted exit-list systems (whose deterministic greedy
walk uses all edges). -/
theorem card_successful_rootedExitLists (e₀ : E) :
    Fintype.card {L : G.RootedExitLists e₀ // (G.walk L.val (G.src e₀)).length = Fintype.card E} =
      Fintype.card (G.InTree (G.src e₀)) * ∏ v : V, (G.deg v - 1).factorial := by
  have heq : {L : G.RootedExitLists e₀ // (G.walk L.val (G.src e₀)).length = Fintype.card E} ≃
      {L : G.RootedExitLists e₀ // G.IsInTree (G.lastExitChoice L.val (G.src e₀))} :=
    Equiv.subtypeEquivRight fun L => G.walk_uses_all_iff_isInTree L.val (G.src e₀)
  rw [Fintype.card_congr heq, G.card_rootedExitLists_isInTree e₀]

/-- **BEST Theorem (Eulerian tours with fixed first edge `e₀`)**:
The number of Eulerian tours starting with `e₀` equals the number of spanning
in-trees rooted at `src e₀` times `∏ v, (deg v - 1)!`. -/
theorem best_theorem_eulerTour (e₀ : E) :
    Fintype.card (G.EulerTour e₀) =
      Fintype.card (G.InTree (G.src e₀)) * ∏ v : V, (G.deg v - 1).factorial := by
  rw [← Fintype.card_congr (G.successfulRootedExitListsEquivEulerTour e₀),
    G.card_successful_rootedExitLists e₀]

/-- **BEST Theorem (Single-cycle successor permutations)**:
The number of single-cycle edge-successor permutations equals the number of
spanning in-trees rooted at `src e₀` times `∏ v, (deg v - 1)!`. -/
theorem best_theorem_eulerCircuit (e₀ : E) :
    Fintype.card (G.EulerCircuit e₀) =
      Fintype.card (G.InTree (G.src e₀)) * ∏ v : V, (G.deg v - 1).factorial := by
  rw [← Fintype.card_congr (G.eulerTourEquivEulerCircuit e₀), G.best_theorem_eulerTour e₀]

/-! ### Conditioning Identities for `optimal.md` Sections 1 and 4 -/

/-- Exact count of all edge-successor permutations (equivalently, local
incoming-to-outgoing bijection systems): `∏ v, (deg v)!`. -/
theorem card_successorPerm :
    Fintype.card G.SuccessorPerm = ∏ v : V, (G.deg v).factorial := by
  rw [← Fintype.card_congr G.bijectionSystemEquivSuccessorPerm, Fintype.card_pi]
  refine Finset.prod_congr rfl fun v _ => ?_
  have e : (G.In v ≃ G.Out v) ≃ Equiv.Perm (G.Out v) :=
    Equiv.equivCongr (Fintype.equivOfCardEq (G.card_in_eq_deg v)) (Equiv.refl _)
  rw [Fintype.card_congr e, Fintype.card_perm, deg]

/-- Exact count of all rooted exit-list systems with fixed first edge `e₀`:
`deg (src e₀) * |RootedExitLists e₀| = ∏ v, (deg v)!`. -/
theorem card_rootedExitLists_mul_deg (e₀ : E) :
    G.deg (G.src e₀) * Fintype.card (G.RootedExitLists e₀) = ∏ v : V, (G.deg v).factorial := by
  let iso : G.RootedExitLists e₀ ≃
      {l : G.ExitList (G.src e₀) // l.val.head? = some e₀} ×
        ∀ v : {u : V // u ≠ G.src e₀}, G.ExitList v.val :=
    { toFun := fun L => (⟨L.val (G.src e₀), L.property⟩, fun v => L.val v.val)
      invFun := fun p => ⟨fun v => if h : v = G.src e₀ then h ▸ p.1.val else p.2 ⟨v, h⟩,
        by simp [p.1.property]⟩
      left_inv := fun L => by
        apply Subtype.ext; funext v
        by_cases h : v = G.src e₀
        · subst h; simp
        · simp [h]
      right_inv := fun p => by
        rcases p with ⟨⟨l0, hl0⟩, rest⟩
        refine Prod.ext (Subtype.ext (by simp)) ?_
        funext ⟨v, hv⟩; simp [hv] }
  rw [Fintype.card_congr iso, Fintype.card_prod, Fintype.card_pi,
    G.card_exitList_head (G.src e₀) ⟨e₀, rfl⟩]
  have hrest : ∏ v : {u : V // u ≠ G.src e₀}, Fintype.card (G.ExitList v.val) =
      ∏ v ∈ Finset.univ.erase (G.src e₀), (G.deg v).factorial := by
    simp_rw [G.card_exitList]
    exact (Finset.prod_subtype (Finset.univ.erase (G.src e₀)) (by intro x; simp)
      (fun v => (G.deg v).factorial)).symm
  rw [hrest, ← mul_assoc, Nat.mul_factorial_pred (G.deg_pos (G.src e₀)).ne',
    Finset.mul_prod_erase Finset.univ (fun v => (G.deg v).factorial) (Finset.mem_univ _)]

/-- Denominator-cleared single-circuit probability identity (`optimal.md` Section 1):
`|EulerCircuit e₀| * ∏ v, deg v = |InTree (src e₀)| * |SuccessorPerm|`. -/
theorem eulerCircuit_mul_prod_deg (e₀ : E) :
    Fintype.card (G.EulerCircuit e₀) * ∏ v : V, G.deg v =
      Fintype.card (G.InTree (G.src e₀)) * Fintype.card G.SuccessorPerm := by
  rw [G.best_theorem_eulerCircuit e₀, G.card_successorPerm, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [mul_comm, Nat.mul_factorial_pred (G.deg_pos v).ne']

/-- Denominator-cleared conditioning identity between the rooted exit-list walk
and the single-circuit model (`optimal.md` Section 4):
the exit-list success probability is `deg (src e₀)` times the single-circuit
probability. -/
theorem rootedExitLists_success_ratio (e₀ : E) :
    Fintype.card {L : G.RootedExitLists e₀ // (G.walk L.val (G.src e₀)).length = Fintype.card E} *
        Fintype.card G.SuccessorPerm =
      G.deg (G.src e₀) * Fintype.card (G.EulerCircuit e₀) *
        Fintype.card (G.RootedExitLists e₀) := by
  rw [G.card_successful_rootedExitLists e₀, G.best_theorem_eulerCircuit e₀,
    G.card_successorPerm, ← G.card_rootedExitLists_mul_deg e₀]
  ring

end BalancedDigraph
end Graph

#print axioms BalancedDigraph.walk_uses_all_iff_isInTree
#print axioms BalancedDigraph.best_theorem_eulerTour
#print axioms BalancedDigraph.best_theorem_eulerCircuit
#print axioms BalancedDigraph.card_successful_rootedExitLists
#print axioms BalancedDigraph.card_rootedExitLists_mul_deg
#print axioms BalancedDigraph.card_successorPerm
#print axioms BalancedDigraph.eulerCircuit_mul_prod_deg
#print axioms BalancedDigraph.rootedExitLists_success_ratio

end LastExit
