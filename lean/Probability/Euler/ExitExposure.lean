import Probability.Euler.LastExit

/-!
# Sequential Exposure of Random Exit Lists

This file establishes the conditional uniformity of the next edge emitted by the
deterministic greedy walk on an unconditioned exit-list system `L : G.ExitLists`
(used in `optimal.md` Section 4):

1. `hist_next_src_and_not_mem`: whenever a history `pref = (G.walk L root).take t`
   occurs and the walk has a next edge `(G.walk L root)[t]? = some e`, the source
   of `e` is the deterministic endpoint `G.prefixEnd root pref` and `e ∉ pref`.
2. `histNextEquiv` and `card_hist_next_eq`: for any two edges `e, e'` with the
   same source (`G.src e = G.src e'`) and neither occurring in `pref`, swapping
   `e` and `e'` across all exit lists gives an involution preserving the first `t`
   steps and exchanging `(G.walk L root)[t]? = some e` with `some e'`, so the two
   event cardinalities (`Nat.card`) are equal.
-/

noncomputable section
open Classical

namespace LastExit
namespace BalancedDigraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : BalancedDigraph V E)

/-- Event that the first `t` edges of the greedy walk from `root` equal `pref`. -/
abbrev Hist (root : V) (t : ℕ) (pref : List E) (L : G.ExitLists) : Prop :=
  (G.walk L root).take t = pref

/-- The vertex reached after traversing `pref` starting from `root`:
`root` if `pref` is empty, and `G.dst` of its last edge otherwise. -/
def prefixEnd (root : V) (pref : List E) : V :=
  match pref.getLast? with
  | none => root
  | some e => G.dst e

/-- Swapping two edges with the same source preserves `G.src`. -/
lemma src_swap_eq {e e' : E} (hsrc : G.src e = G.src e') (x : E) :
    G.src (Equiv.swap e e' x) = G.src x := by
  by_cases h1 : x = e
  · subst h1
    simp [hsrc]
  · by_cases h2 : x = e'
    · subst h2
      simp [hsrc]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Swap two edges with the same source inside a single exit list at `v`. -/
def swapExitList {e e' : E} (hsrc : G.src e = G.src e') {v : V} (l : G.ExitList v) :
    G.ExitList v :=
  ⟨l.val.map (Equiv.swap e e'),
    l.property.1.map (Equiv.swap e e').injective,
    fun x => by
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        rw [G.src_swap_eq hsrc]
        exact (l.property.2 y).mp hy
      · intro hx
        refine List.mem_map.mpr ⟨Equiv.swap e e' x, ?_, Equiv.swap_apply_self e e' x⟩
        exact (l.property.2 _).mpr ((G.src_swap_eq hsrc x).trans hx)⟩

/-- Swap two edges with the same source across every vertex's exit list. -/
def swapExitLists {e e' : E} (hsrc : G.src e = G.src e') (L : G.ExitLists) : G.ExitLists :=
  fun v => G.swapExitList hsrc (L v)

lemma swapExitLists_involutive {e e' : E} (hsrc : G.src e = G.src e') (L : G.ExitLists) :
    G.swapExitLists hsrc (G.swapExitLists hsrc L) = L := by
  funext v
  apply Subtype.ext
  change ((L v).val.map (Equiv.swap e e')).map (Equiv.swap e e') = (L v).val
  rw [List.map_map]
  have hcomp : (Equiv.swap e e' : E → E) ∘ (Equiv.swap e e' : E → E) = id := by
    funext x
    exact Equiv.swap_apply_self e e' x
  rw [hcomp, List.map_id]

/-- Mapping `Equiv.swap e e'` over all remaining exit lists leaves the first `t`
emitted edges of `walkAux` unchanged whenever neither `e` nor `e'` appears in those
`t` steps, and maps the `t`-th emitted edge (if any) by `Equiv.swap e e'`. -/
lemma walkAux_map_swap (e e' : E) (v : V) (rem : V → List E) (n t : ℕ)
    (he : e ∉ (G.walkAux v rem n).1.take t)
    (he' : e' ∉ (G.walkAux v rem n).1.take t) :
    (G.walkAux v (fun u => (rem u).map (Equiv.swap e e')) n).1.take t =
      (G.walkAux v rem n).1.take t ∧
    (G.walkAux v (fun u => (rem u).map (Equiv.swap e e')) n).1[t]? =
      ((G.walkAux v rem n).1[t]?).map (Equiv.swap e e') := by
  induction t generalizing v rem n with
  | zero =>
    refine ⟨by simp, ?_⟩
    cases n with
    | zero => simp [walkAux]
    | succ m =>
      cases hrv : rem v with
      | nil => simp [walkAux, hrv]
      | cons a rest => simp [walkAux, hrv]
  | succ k ih =>
    cases n with
    | zero => simp [walkAux]
    | succ m =>
      cases hrv : rem v with
      | nil => simp [walkAux, hrv]
      | cons a rest =>
        simp only [walkAux, hrv, List.take_succ_cons, List.mem_cons, not_or] at he he'
        have hne1 : a ≠ e := Ne.symm he.1
        have hne2 : a ≠ e' := Ne.symm he'.1
        have hfix : Equiv.swap e e' a = a := Equiv.swap_apply_of_ne_of_ne hne1 hne2
        have hupd : Function.update (fun u => (rem u).map (Equiv.swap e e')) v
              (rest.map (Equiv.swap e e')) =
            fun u => (Function.update rem v rest u).map (Equiv.swap e e') := by
          funext u
          by_cases huv : u = v
          · subst huv; simp
          · simp [Function.update_of_ne huv]
        obtain ⟨htake, hnext⟩ := ih (G.dst a) (Function.update rem v rest) m he.2 he'.2
        simp only [walkAux, hrv, List.map_cons, hfix, hupd, List.take_succ_cons,
          List.getElem?_cons_succ]
        exact ⟨congrArg (a :: ·) htake, hnext⟩

/-- Under `swapExitLists`, if neither `e` nor `e'` occurs in the first `t` steps of
`G.walk L root`, then the first `t` steps are unchanged and step `t` is mapped by
`Equiv.swap e e'`. -/
lemma walk_swapExitLists_take_and_next (root : V) (t : ℕ) (L : G.ExitLists)
    {e e' : E} (hsrc : G.src e = G.src e')
    (he : e ∉ (G.walk L root).take t)
    (he' : e' ∉ (G.walk L root).take t) :
    (G.walk (G.swapExitLists hsrc L) root).take t = (G.walk L root).take t ∧
    (G.walk (G.swapExitLists hsrc L) root)[t]? =
      ((G.walk L root)[t]?).map (Equiv.swap e e') := by
  exact G.walkAux_map_swap e e' root (fun v => (L v).val) (Fintype.card E) t he he'

/-- Involution/bijection between exit-list systems realizing history `pref` followed
by `e` and those realizing `pref` followed by `e'`, for any `e, e' ∉ pref` with
`G.src e = G.src e'`. -/
def histNextEquiv (root : V) (t : ℕ) (pref : List E) {e e' : E}
    (hsrc : G.src e = G.src e') (he : e ∉ pref) (he' : e' ∉ pref) :
    {L : G.ExitLists // G.Hist root t pref L ∧ (G.walk L root)[t]? = some e} ≃
      {L : G.ExitLists // G.Hist root t pref L ∧ (G.walk L root)[t]? = some e'} where
  toFun L :=
    ⟨G.swapExitLists hsrc L.val, by
      have hhe : e ∉ (G.walk L.val root).take t := by rw [L.property.1]; exact he
      have hhe' : e' ∉ (G.walk L.val root).take t := by rw [L.property.1]; exact he'
      obtain ⟨htake, hnext⟩ := G.walk_swapExitLists_take_and_next root t L.val hsrc hhe hhe'
      exact ⟨htake.trans L.property.1, by rw [hnext, L.property.2]; simp⟩⟩
  invFun L :=
    ⟨G.swapExitLists hsrc L.val, by
      have hhe : e ∉ (G.walk L.val root).take t := by rw [L.property.1]; exact he
      have hhe' : e' ∉ (G.walk L.val root).take t := by rw [L.property.1]; exact he'
      obtain ⟨htake, hnext⟩ := G.walk_swapExitLists_take_and_next root t L.val hsrc hhe hhe'
      exact ⟨htake.trans L.property.1, by rw [hnext, L.property.2]; simp⟩⟩
  left_inv L := Subtype.ext (G.swapExitLists_involutive hsrc L.val)
  right_inv L := Subtype.ext (G.swapExitLists_involutive hsrc L.val)

/-- Conditional uniformity of the next exposed edge: for any two edges `e, e'`
with the same source and neither in `pref`, the number of exit-list systems
(`Nat.card`) realizing `Hist root t pref` and next edge `e` equals the number
realizing `Hist root t pref` and next edge `e'`. -/
theorem card_hist_next_eq (root : V) (t : ℕ) (pref : List E) {e e' : E}
    (hsrc : G.src e = G.src e') (he : e ∉ pref) (he' : e' ∉ pref) :
    Nat.card {L : G.ExitLists // G.Hist root t pref L ∧ (G.walk L root)[t]? = some e} =
      Nat.card {L : G.ExitLists // G.Hist root t pref L ∧ (G.walk L root)[t]? = some e'} :=
  Nat.card_congr (G.histNextEquiv root t pref hsrc he he')

/-- Whenever history `pref` occurs in an actual greedy walk `G.walk L root` and
step `t` emits an edge `e`, the source of `e` is the vertex `G.prefixEnd root pref`
determined solely by `root` and `pref`, and `e` does not appear in `pref`. -/
theorem hist_next_src_and_not_mem (root : V) (t : ℕ) (pref : List E)
    (L : G.ExitLists) (e : E)
    (hhist : G.Hist root t pref L) (hnext : (G.walk L root)[t]? = some e) :
    G.src e = G.prefixEnd root pref ∧ e ∉ pref := by
  have hrem : ∀ u x, x ∈ (L u).val → G.src x = u :=
    fun u x hx => ((L u).property.2 x).mp hx
  have htrail := (G.walkAux_spec root (fun v => (L v).val) (Fintype.card E) hrem).1
  have hnodup : (G.walk L root).Nodup := (G.walkAux_full_props L root).1
  have ht_lt : t < (G.walk L root).length := by
    by_contra hge
    push_neg at hge
    rw [List.getElem?_eq_none hge] at hnext
    cases hnext
  have hget : (G.walk L root)[t]'ht_lt = e := by
    rw [List.getElem?_eq_getElem ht_lt] at hnext
    exact Option.some.inj hnext
  have hsrc : G.src e = G.prefixEnd root pref := by
    cases t with
    | zero =>
      have hpref : pref = [] := by simpa [Hist] using hhist.symm
      rw [hpref, prefixEnd]
      simp only [List.getLast?_nil]
      rw [← hget]
      exact (G.isTrailFrom_getElem_src htrail).1 ht_lt
    | succ k =>
      have hlen_pref : pref.length = k + 1 := by
        rw [← hhist, List.length_take]
        omega
      have hlast_eq : pref.getLast? = some ((G.walk L root)[k]'(by omega)) := by
        rw [List.getLast?_eq_getElem?, hlen_pref, Nat.add_sub_cancel]
        have hpk : pref[k]? = ((G.walk L root).take (k + 1))[k]? := congrArg (·[k]?) hhist.symm
        rw [hpk, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)]
      rw [prefixEnd, hlast_eq]
      rw [← hget]
      exact (G.isTrailFrom_getElem_src htrail).2.1 k ht_lt
  have hnot_mem : e ∉ pref := by
    intro hmem
    rw [← hhist] at hmem
    obtain ⟨i, hi, hget_i⟩ := List.getElem_of_mem hmem
    have hi_lt_t : i < t := by
      rw [List.length_take] at hi
      omega
    have hi_lt_w : i < (G.walk L root).length := by omega
    rw [List.getElem_take] at hget_i
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have hfin : (⟨i, hi_lt_w⟩ : Fin (G.walk L root).length) = ⟨t, ht_lt⟩ :=
      hinj (hget_i.trans hget.symm)
    have hit : i = t := Fin.mk.inj hfin
    omega
  exact ⟨hsrc, hnot_mem⟩

theorem hist_next_src (root : V) (t : ℕ) (pref : List E)
    (L : G.ExitLists) (e : E)
    (hhist : G.Hist root t pref L) (hnext : (G.walk L root)[t]? = some e) :
    G.src e = G.prefixEnd root pref :=
  (G.hist_next_src_and_not_mem root t pref L e hhist hnext).1

theorem hist_next_not_mem (root : V) (t : ℕ) (pref : List E)
    (L : G.ExitLists) (e : E)
    (hhist : G.Hist root t pref L) (hnext : (G.walk L root)[t]? = some e) :
    e ∉ pref :=
  (G.hist_next_src_and_not_mem root t pref L e hhist hnext).2

end BalancedDigraph
end LastExit

#print axioms LastExit.BalancedDigraph.card_hist_next_eq
#print axioms LastExit.BalancedDigraph.hist_next_src_and_not_mem
#print axioms LastExit.BalancedDigraph.hist_next_src
#print axioms LastExit.BalancedDigraph.hist_next_not_mem
