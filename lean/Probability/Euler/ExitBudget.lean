import Probability.Euler.LastExit
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Harmonic Exit-Budget Bound for Greedy Exit-List Walks

For a finite balanced digraph `G`, start vertex `root`, and exit-list system `L`,
let `p_t = (G.walk L root).take t` be the `t`-step prefix of the deterministic greedy
walk, `G.current root p` be the current vertex after `p`, and `G.available root p` be
the finset of unused outgoing edges at `G.current root p`.

Using a step-by-step harmonic potential `Φ(rem) = ∑ u, H_{|rem u|}` over `walkAux`,
this file proves:
1. `walk_exit_budget_harmonic`:
   `∑ t ∈ Finset.range (Fintype.card E), 1 / (G.available root p_t).card ≤ ∑ v, H_{G.deg v}`.
2. `walk_exit_budget` / `walk_exit_budget_nat`:
   when `K ≥ 1` and `G.deg v ≤ K` for all `v`,
   `∑ t ∈ Finset.range (Fintype.card E), 1 / (G.available root p_t).card ≤ |V| * (1 + log K)`.
   In particular, if the walk stalls early, every remaining step has `0` available edges
   and contributes `1 / 0 = 0` in `ℝ`.
-/

namespace LastExit.BalancedDigraph

section Definitions

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : BalancedDigraph V E)

/-- Current vertex after traversing edge prefix `p` starting from `root`. -/
def current (root : V) (p : List E) : V :=
  (p.getLast?.map G.dst).getD root

/-- Unused outgoing edges at the current vertex after traversing edge prefix `p`. -/
def available (root : V) (p : List E) : Finset E :=
  Finset.univ.filter (fun e => G.src e = G.current root p ∧ e ∉ p)

lemma current_nil (root : V) : G.current root [] = root := rfl

lemma current_append_singleton (root : V) (p : List E) (e : E) :
    G.current root (p ++ [e]) = G.dst e := by
  simp [current]

end Definitions

noncomputable section

/-- The `n`-th harmonic number as a real number: `∑_{i=0}^{n-1} 1 / (i + 1)`. -/
def harmonic (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (1 : ℝ) / ((i + 1 : ℕ) : ℝ)

lemma harmonic_zero : harmonic 0 = 0 := by
  simp [harmonic]

lemma harmonic_succ (n : ℕ) : harmonic (n + 1) = harmonic n + (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  simp [harmonic, Finset.sum_range_succ]

lemma harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n := by
  apply Finset.sum_nonneg
  intro i _
  positivity

lemma harmonic_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    harmonic n ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [harmonic]
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hih := ih hk1
      rw [harmonic_succ]
      have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hlog : Real.log (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ≤
          ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hm1_pos)] at hlog
      have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤
          Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have hsub : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 =
            -((1 : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        linarith
      linarith

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : BalancedDigraph V E)

private lemma available_card_eq_length (root : V) (pref : List E) (v : V) (rem : V → List E)
    (hcur : G.current root pref = v)
    (hnodup : (rem v).Nodup)
    (hmem : ∀ e, e ∈ rem v ↔ G.src e = v ∧ e ∉ pref) :
    (G.available root pref).card = (rem v).length := by
  have hfin : G.available root pref = (rem v).toFinset := by
    ext e
    simp [available, hcur, hmem]
  rw [hfin, List.toFinset_card_of_nodup hnodup]

/-- Step-by-step harmonic potential bound for `walkAux`. -/
lemma walkAux_exit_budget (root : V) (n : ℕ) (pref : List E) (v : V) (rem : V → List E)
    (hcur : G.current root pref = v)
    (hnodup : ∀ u, (rem u).Nodup)
    (hmem : ∀ u e, e ∈ rem u ↔ G.src e = u ∧ e ∉ pref) :
    ∑ t ∈ Finset.range n,
      (1 : ℝ) / ((G.available root (pref ++ (G.walkAux v rem n).1.take t)).card : ℝ) ≤
    ∑ u : V, harmonic (rem u).length := by
  induction n generalizing pref v rem with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Finset.sum_nonneg fun u _ => harmonic_nonneg _
  | succ n ih =>
    simp only [walkAux]
    cases hrv : rem v with
    | nil =>
      have hcard0 : (G.available root pref).card = 0 := by
        rw [G.available_card_eq_length root pref v rem hcur (hnodup v) (hmem v), hrv]
        rfl
      have hzero : ∀ t ∈ Finset.range (n + 1),
          (1 : ℝ) / ((G.available root (pref ++ ([] : List E).take t)).card : ℝ) = 0 := by
        intro t _
        simp [hcard0]
      rw [Finset.sum_eq_zero hzero]
      exact Finset.sum_nonneg fun u _ => harmonic_nonneg _
    | cons e rest =>
      have hnd_v : (e :: rest).Nodup := by
        rw [← hrv]
        exact hnodup v
      obtain ⟨he_not_rest, hnd_rest⟩ := List.nodup_cons.mp hnd_v
      have he_props : G.src e = v ∧ e ∉ pref := (hmem v e).mp (by simp [hrv])
      have hcard0 : (G.available root pref).card = rest.length + 1 := by
        rw [G.available_card_eq_length root pref v rem hcur (hnodup v) (hmem v), hrv]
        simp
      have hcur' : G.current root (pref ++ [e]) = G.dst e :=
        G.current_append_singleton root pref e
      have hnodup' : ∀ u, (Function.update rem v rest u).Nodup := by
        intro u
        by_cases huv : u = v
        · subst huv
          simpa using hnd_rest
        · simpa [Function.update_of_ne huv] using hnodup u
      have hmem' : ∀ u e', e' ∈ Function.update rem v rest u ↔
          G.src e' = u ∧ e' ∉ pref ++ [e] := by
        intro u e'
        by_cases huv : u = v
        · subst huv
          simp only [Function.update_self, List.mem_append, List.mem_singleton, not_or]
          constructor
          · intro he'
            have hne : e' ≠ e := fun h => he_not_rest (h ▸ he')
            have hp := (hmem u e').mp (by simp [hrv, he'])
            exact ⟨hp.1, hp.2, hne⟩
          · rintro ⟨hsrc, hnotp, hne⟩
            have hmem_v : e' ∈ e :: rest := by
              rw [← hrv]
              exact (hmem u e').mpr ⟨hsrc, hnotp⟩
            simpa [hne] using hmem_v
        · simp only [Function.update_of_ne huv, List.mem_append, List.mem_singleton, not_or]
          constructor
          · intro he'
            have hp := (hmem u e').mp he'
            have hne : e' ≠ e := fun h => huv (hp.1.symm.trans (h ▸ he_props.1))
            exact ⟨hp.1, hp.2, hne⟩
          · rintro ⟨hsrc, hnotp, _⟩
            exact (hmem u e').mpr ⟨hsrc, hnotp⟩
      have hih := ih (pref ++ [e]) (G.dst e) (Function.update rem v rest) hcur' hnodup' hmem'
      rw [Finset.sum_range_succ']
      have htake_succ : ∀ s : ℕ,
          pref ++ (e :: (G.walkAux (G.dst e) (Function.update rem v rest) n).1).take (s + 1) =
          (pref ++ [e]) ++ (G.walkAux (G.dst e) (Function.update rem v rest) n).1.take s := by
        intro s
        simp [List.append_assoc]
      simp_rw [htake_succ]
      have hterm0 :
          (1 : ℝ) /
            ((G.available root
              (pref ++ (e :: (G.walkAux (G.dst e) (Function.update rem v rest) n).1).take 0)).card :
              ℝ) =
          (1 : ℝ) / ((rest.length + 1 : ℕ) : ℝ) := by
        simp [hcard0]
      rw [hterm0]
      have hpot :
          (∑ u : V, harmonic (Function.update rem v rest u).length) +
            (1 : ℝ) / ((rest.length + 1 : ℕ) : ℝ) =
          ∑ u : V, harmonic (rem u).length := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
            ← Finset.add_sum_erase _ (fun u => harmonic (rem u).length) (Finset.mem_univ v)]
        have hrest_sum :
            ∑ u ∈ Finset.univ.erase v, harmonic (Function.update rem v rest u).length =
            ∑ u ∈ Finset.univ.erase v, harmonic (rem u).length := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
        rw [hrest_sum, Function.update_self, hrv, List.length_cons, harmonic_succ]
        ring
      linarith

/-- Exact harmonic exit-budget bound for `G.walk L root`. -/
theorem walk_exit_budget_harmonic (L : G.ExitLists) (root : V) :
    ∑ t ∈ Finset.range (Fintype.card E),
      (1 : ℝ) / ((G.available root ((G.walk L root).take t)).card : ℝ) ≤
    ∑ v : V, harmonic (G.deg v) := by
  have h := G.walkAux_exit_budget root (Fintype.card E) [] root (fun v => (L v).val)
    (G.current_nil root)
    (fun u => (L u).property.1)
    (fun u e => by simp [(L u).property.2 e])
  simp only [List.nil_append] at h
  have hdeg : ∀ u : V, ((L u).val).length = G.deg u := fun u => G.exitList_length (L u)
  simp_rw [hdeg] at h
  exact h

/-- Logarithmic exit-budget bound for `G.walk L root` with real degree cap `K ≥ 1`. -/
theorem walk_exit_budget (L : G.ExitLists) (root : V) {K : ℝ}
    (_hK : 1 ≤ K) (hdeg : ∀ v : V, (G.deg v : ℝ) ≤ K) :
    ∑ t ∈ Finset.range (Fintype.card E),
      (1 : ℝ) / ((G.available root ((G.walk L root).take t)).card : ℝ) ≤
    (Fintype.card V : ℝ) * (1 + Real.log K) := by
  calc
    ∑ t ∈ Finset.range (Fintype.card E),
        (1 : ℝ) / ((G.available root ((G.walk L root).take t)).card : ℝ)
      ≤ ∑ v : V, harmonic (G.deg v) := G.walk_exit_budget_harmonic L root
    _ ≤ ∑ _v : V, (1 + Real.log K) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hpos_nat : 1 ≤ G.deg v := G.deg_pos v
      have hpos_real : (0 : ℝ) < (G.deg v : ℝ) := by exact_mod_cast G.deg_pos v
      calc
        harmonic (G.deg v) ≤ 1 + Real.log (G.deg v : ℝ) := harmonic_le_one_add_log hpos_nat
        _ ≤ 1 + Real.log K := by
          linarith [Real.log_le_log hpos_real (hdeg v)]
    _ = (Fintype.card V : ℝ) * (1 + Real.log K) := by
      simp
      ring

/-- Logarithmic exit-budget bound for `G.walk L root` with natural-number degree cap `K ≥ 1`. -/
theorem walk_exit_budget_nat (L : G.ExitLists) (root : V) {K : ℕ}
    (hK : 1 ≤ K) (hdeg : ∀ v : V, G.deg v ≤ K) :
    ∑ t ∈ Finset.range (Fintype.card E),
      (1 : ℝ) / ((G.available root ((G.walk L root).take t)).card : ℝ) ≤
    (Fintype.card V : ℝ) * (1 + Real.log (K : ℝ)) :=
  G.walk_exit_budget L root (by exact_mod_cast hK) (fun v => by exact_mod_cast hdeg v)

#print axioms walk_exit_budget_harmonic
#print axioms walk_exit_budget
#print axioms walk_exit_budget_nat

end

end LastExit.BalancedDigraph
