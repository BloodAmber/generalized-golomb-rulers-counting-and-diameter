import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
  Deterministic disjoint-arc counting on a cycle `ZMod m`
  (Section 3 of `optimal.md`, "Transferring the slack to tours").

  Given an `m`-element cycle `ZMod m`, a set of hitting starting positions `H`,
  and a path/run length `len s ≤ q` for each start `s`, we represent each run
  by its actual cyclic arc set
    `cyclicArc s ℓ = {s, s + 1, ..., s + (ℓ - 1)} ⊆ ZMod m`.

  Main results:
  1. `runWeight_strictMono` / `unique_length_of_runWeight`:
     with positive cyclic weights, each start has at most one run length
     achieving a given target sum `d`, and a pair-sum lower bound `T` bounds
     the length via `(ℓ / 2) * T ≤ runWeight w s ℓ`.
  2. `card_filter_disjoint_bad_ge`:
     discarding runs whose arc intersects a bad set `bad` loses at most
     `q * bad.card` starts.
  3. `card_overlapping_le` / `card_overlapping_le_two_mul`:
     each chosen run of length `≤ q` overlaps at most `2 * q - 1` (hence at
     most `2 * q`) starts on the cycle.
  4. `card_disjointTuples_ge_prod` / `card_disjointTuples_ge_pow`:
     the number of ordered `r`-tuples of starts in `H` with pairwise disjoint
     arc sets is at least
       `∏ k ∈ Finset.range r, (H.card - k * (2 * q - 1))`
     and in particular at least `(H.card - 2 * q * r) ^ r`.
  5. `section3_disjoint_tuples_lower_bound`:
     end-to-end combination starting from a positive weight function on `ZMod m`,
     target sum `d`, length cap `q`, and low-degree/bad vertex set `bad`.

  No custom axioms, no `sorry`, no `native_decide`.
-/

namespace DisjointArcs

/-! ## 1. Cyclic arcs and run weights on `ZMod m` -/

/-- The cyclic arc of `ℓ` consecutive positions starting at `s` on `ZMod m`:
    `{s + 0, s + 1, ..., s + (ℓ - 1)}`. -/
def cyclicArc {m : ℕ} (s : ZMod m) (ℓ : ℕ) : Finset (ZMod m) :=
  (Finset.range ℓ).image (fun k : ℕ => s + (k : ZMod m))

lemma mem_cyclicArc {m : ℕ} {s x : ZMod m} {ℓ : ℕ} :
    x ∈ cyclicArc s ℓ ↔ ∃ k < ℓ, s + (k : ZMod m) = x := by
  simp [cyclicArc]

lemma cyclicArc_zero {m : ℕ} (s : ZMod m) : cyclicArc s 0 = ∅ := by
  simp [cyclicArc]

lemma self_mem_cyclicArc {m : ℕ} (s : ZMod m) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    s ∈ cyclicArc s ℓ := by
  rw [mem_cyclicArc]
  exact ⟨0, hℓ, by simp⟩

lemma card_cyclicArc_le {m : ℕ} (s : ZMod m) (ℓ : ℕ) :
    (cyclicArc s ℓ).card ≤ ℓ := by
  calc
    (cyclicArc s ℓ).card ≤ (Finset.range ℓ).card := Finset.card_image_le
    _ = ℓ := Finset.card_range ℓ

/-- Sum of `ℓ` consecutive weights starting at `s` on `ZMod m`. -/
def runWeight {m : ℕ} (w : ZMod m → ℕ) (s : ZMod m) (ℓ : ℕ) : ℕ :=
  ∑ k ∈ Finset.range ℓ, w (s + (k : ZMod m))

lemma runWeight_zero {m : ℕ} (w : ZMod m → ℕ) (s : ZMod m) :
    runWeight w s 0 = 0 := by
  simp [runWeight]

lemma runWeight_succ {m : ℕ} (w : ZMod m → ℕ) (s : ZMod m) (ℓ : ℕ) :
    runWeight w s (ℓ + 1) = runWeight w s ℓ + w (s + (ℓ : ZMod m)) := by
  simp [runWeight, Finset.sum_range_succ]

/-- With strictly positive weights, `runWeight w s` is strictly increasing in length. -/
theorem runWeight_strictMono {m : ℕ} {w : ZMod m → ℕ} (hw : ∀ x, 0 < w x) (s : ZMod m) :
    StrictMono (runWeight w s) := by
  refine strictMono_nat_of_lt_succ ?_
  intro ℓ
  rw [runWeight_succ]
  have hpos := hw (s + (ℓ : ZMod m))
  omega

/-- Each starting position has at most one run length achieving a given target weight `d`. -/
theorem unique_length_of_runWeight {m : ℕ} {w : ZMod m → ℕ} (hw : ∀ x, 0 < w x)
    (s : ZMod m) {ℓ₁ ℓ₂ d : ℕ}
    (h₁ : runWeight w s ℓ₁ = d) (h₂ : runWeight w s ℓ₂ = d) :
    ℓ₁ = ℓ₂ :=
  (runWeight_strictMono hw s).injective (h₁.trans h₂.symm)

/-- If every two adjacent weights on the cycle sum to at least `T`, then a run of
    length `ℓ` has weight at least `(ℓ / 2) * T`. -/
theorem half_mul_le_runWeight {m : ℕ} {w : ZMod m → ℕ} {T : ℕ}
    (hadj : ∀ x : ZMod m, T ≤ w x + w (x + 1)) (s : ZMod m) :
    ∀ ℓ : ℕ, (ℓ / 2) * T ≤ runWeight w s ℓ
  | 0 => by simp [runWeight]
  | 1 => by simp [runWeight]
  | ℓ + 2 => by
      have ih := half_mul_le_runWeight hadj s ℓ
      have hpair : T ≤ w (s + (ℓ : ZMod m)) + w (s + ((ℓ + 1 : ℕ) : ZMod m)) := by
        simpa [Nat.cast_add, add_assoc] using hadj (s + (ℓ : ZMod m))
      have hstep :
          runWeight w s (ℓ + 2) =
            runWeight w s ℓ + (w (s + (ℓ : ZMod m)) + w (s + ((ℓ + 1 : ℕ) : ZMod m))) := by
        rw [runWeight_succ, runWeight_succ, add_assoc]
      have hdiv : (ℓ + 2) / 2 = ℓ / 2 + 1 := by omega
      rw [hdiv, Nat.add_mul, Nat.one_mul, hstep]
      exact Nat.add_le_add ih hpair

/-! ## 2. Discarding runs that hit a bad (low-degree) set -/

/-- Starts `s` whose arc of length `≤ q` can contain a given position `b`. -/
def backwardWindow {m : ℕ} (q : ℕ) (b : ZMod m) : Finset (ZMod m) :=
  (Finset.range q).image (fun k : ℕ => b - (k : ZMod m))

lemma card_backwardWindow_le {m : ℕ} (q : ℕ) (b : ZMod m) :
    (backwardWindow q b).card ≤ q := by
  calc
    (backwardWindow q b).card ≤ (Finset.range q).card := Finset.card_image_le
    _ = q := Finset.card_range q

lemma mem_backwardWindow_of_mem_cyclicArc {m : ℕ} {q : ℕ} {s b : ZMod m} {ℓ : ℕ}
    (hℓ : ℓ ≤ q) (hb : b ∈ cyclicArc s ℓ) :
    s ∈ backwardWindow q b := by
  rw [mem_cyclicArc] at hb
  rcases hb with ⟨k, hk, hEq⟩
  rw [backwardWindow, Finset.mem_image]
  refine ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le hk hℓ), ?_⟩
  rw [← hEq, add_sub_cancel_right]

/-- At most `q * bad.card` starts in `H` have a run of length `≤ q` intersecting `bad`. -/
theorem card_filter_not_disjoint_bad_le {m : ℕ} (H bad : Finset (ZMod m))
    (len : ZMod m → ℕ) (q : ℕ) (hlen : ∀ s ∈ H, len s ≤ q) :
    (H.filter (fun s => ¬ Disjoint (cyclicArc s (len s)) bad)).card ≤ q * bad.card := by
  have hsub :
      H.filter (fun s => ¬ Disjoint (cyclicArc s (len s)) bad) ⊆
        bad.biUnion (backwardWindow q) := by
    intro s hs
    rw [Finset.mem_filter] at hs
    rcases hs with ⟨hsH, hnotdisj⟩
    rw [Finset.not_disjoint_iff] at hnotdisj
    rcases hnotdisj with ⟨b, hbarc, hbbad⟩
    rw [Finset.mem_biUnion]
    exact ⟨b, hbbad, mem_backwardWindow_of_mem_cyclicArc (hlen s hsH) hbarc⟩
  calc
    (H.filter (fun s => ¬ Disjoint (cyclicArc s (len s)) bad)).card
        ≤ (bad.biUnion (backwardWindow q)).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ bad, (backwardWindow q b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ bad, q := Finset.sum_le_sum (fun b _ => card_backwardWindow_le q b)
    _ = bad.card * q := by simp
    _ = q * bad.card := Nat.mul_comm _ _

/-- Discarding runs that intersect `bad` leaves at least `H.card - q * bad.card` starts. -/
theorem card_filter_disjoint_bad_ge {m : ℕ} (H bad : Finset (ZMod m))
    (len : ZMod m → ℕ) (q : ℕ) (hlen : ∀ s ∈ H, len s ≤ q) :
    H.card - q * bad.card ≤
      (H.filter (fun s => Disjoint (cyclicArc s (len s)) bad)).card := by
  have hsplit :=
    Finset.filter_card_add_filter_neg_card_eq_card
      (s := H) (p := fun s => Disjoint (cyclicArc s (len s)) bad)
  have hbad := card_filter_not_disjoint_bad_le H bad len q hlen
  omega

/-! ## 3. Overlap window and the `2q - 1` (hence `2q`) exclusion bound -/

/-- The cyclic window of `2q - 1` offsets around `s` containing every start `t`
    whose arc of length `≤ q` can overlap an arc of length `≤ q` starting at `s`. -/
def overlapWindow {m : ℕ} (q : ℕ) (s : ZMod m) : Finset (ZMod m) :=
  (Finset.range (2 * q - 1)).image
    (fun j : ℕ => s + (j : ZMod m) - ((q - 1 : ℕ) : ZMod m))

lemma card_overlapWindow_le {m : ℕ} (q : ℕ) (s : ZMod m) :
    (overlapWindow q s).card ≤ 2 * q - 1 := by
  calc
    (overlapWindow q s).card ≤ (Finset.range (2 * q - 1)).card := Finset.card_image_le
    _ = 2 * q - 1 := Finset.card_range (2 * q - 1)

lemma card_overlapWindow_le_two_mul {m : ℕ} (q : ℕ) (s : ZMod m) :
    (overlapWindow q s).card ≤ 2 * q :=
  (card_overlapWindow_le q s).trans (Nat.sub_le _ _)

/-- If `cyclicArc s ℓ₁` and `cyclicArc t ℓ₂` overlap with `ℓ₁, ℓ₂ ≤ q`,
    then `t ∈ overlapWindow q s`. -/
lemma mem_overlapWindow_of_not_disjoint {m : ℕ} {q ℓ₁ ℓ₂ : ℕ} {s t : ZMod m}
    (h₁ : ℓ₁ ≤ q) (h₂ : ℓ₂ ≤ q)
    (hnd : ¬ Disjoint (cyclicArc s ℓ₁) (cyclicArc t ℓ₂)) :
    t ∈ overlapWindow q s := by
  rw [Finset.not_disjoint_iff] at hnd
  rcases hnd with ⟨x, hxs, hxt⟩
  rw [mem_cyclicArc] at hxs hxt
  rcases hxs with ⟨k₁, hk₁, hEq₁⟩
  rcases hxt with ⟨k₂, hk₂, hEq₂⟩
  have hk₁q : k₁ < q := lt_of_lt_of_le hk₁ h₁
  have hk₂q : k₂ < q := lt_of_lt_of_le hk₂ h₂
  rw [overlapWindow, Finset.mem_image]
  refine ⟨k₁ + (q - 1 - k₂), Finset.mem_range.mpr (by omega), ?_⟩
  have hnat : k₁ + (q - 1 - k₂) + k₂ = k₁ + (q - 1) := by omega
  have hcast :
      ((k₁ + (q - 1 - k₂) : ℕ) : ZMod m) + (k₂ : ZMod m) =
        (k₁ : ZMod m) + ((q - 1 : ℕ) : ZMod m) := by
    simpa [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod m)) hnat
  have hst : s + (k₁ : ZMod m) = t + (k₂ : ZMod m) := hEq₁.trans hEq₂.symm
  have hstep :
      s + ((k₁ + (q - 1 - k₂) : ℕ) : ZMod m) + (k₂ : ZMod m) =
        t + (k₂ : ZMod m) + ((q - 1 : ℕ) : ZMod m) := by
    calc
      s + ((k₁ + (q - 1 - k₂) : ℕ) : ZMod m) + (k₂ : ZMod m)
          = s + (((k₁ + (q - 1 - k₂) : ℕ) : ZMod m) + (k₂ : ZMod m)) := by abel
      _ = s + ((k₁ : ZMod m) + ((q - 1 : ℕ) : ZMod m)) := by rw [hcast]
      _ = (s + (k₁ : ZMod m)) + ((q - 1 : ℕ) : ZMod m) := by abel
      _ = t + (k₂ : ZMod m) + ((q - 1 : ℕ) : ZMod m) := by rw [hst]
  have hcancel :
      s + ((k₁ + (q - 1 - k₂) : ℕ) : ZMod m) = t + ((q - 1 : ℕ) : ZMod m) := by
    have hstep' :
        (s + ((k₁ + (q - 1 - k₂) : ℕ) : ZMod m)) + (k₂ : ZMod m) =
          (t + ((q - 1 : ℕ) : ZMod m)) + (k₂ : ZMod m) := by
      calc
        (s + ((k₁ + (q - 1 - k₂) : ℕ) : ZMod m)) + (k₂ : ZMod m)
            = t + (k₂ : ZMod m) + ((q - 1 : ℕ) : ZMod m) := hstep
        _ = (t + ((q - 1 : ℕ) : ZMod m)) + (k₂ : ZMod m) := by abel
    exact add_right_cancel hstep'
  rw [hcancel, add_sub_cancel_right]

/-- A single chosen start `s` excludes at most `2q - 1` starts in `H` by arc overlap. -/
theorem card_overlapping_le {m : ℕ} (H : Finset (ZMod m)) (len : ZMod m → ℕ) (q : ℕ)
    (hlen : ∀ x ∈ H, len x ≤ q) {s : ZMod m} (hs : len s ≤ q) :
    (H.filter (fun t => ¬ Disjoint (cyclicArc s (len s)) (cyclicArc t (len t)))).card
      ≤ 2 * q - 1 := by
  have hsub :
      H.filter (fun t => ¬ Disjoint (cyclicArc s (len s)) (cyclicArc t (len t))) ⊆
        overlapWindow q s := by
    intro t ht
    rw [Finset.mem_filter] at ht
    exact mem_overlapWindow_of_not_disjoint hs (hlen t ht.1) ht.2
  exact (Finset.card_le_card hsub).trans (card_overlapWindow_le q s)

/-- A single chosen start `s` excludes at most `2q` starts in `H` by arc overlap. -/
theorem card_overlapping_le_two_mul {m : ℕ} (H : Finset (ZMod m)) (len : ZMod m → ℕ) (q : ℕ)
    (hlen : ∀ x ∈ H, len x ≤ q) {s : ZMod m} (hs : len s ≤ q) :
    (H.filter (fun t => ¬ Disjoint (cyclicArc s (len s)) (cyclicArc t (len t)))).card
      ≤ 2 * q :=
  (card_overlapping_le H len q hlen hs).trans (Nat.sub_le _ _)

/-- After fixing `k` starts `g : Fin k → ZMod m` (each of length `≤ q`), the number of
    starts `t ∈ H` whose arc is disjoint from all `k` chosen arcs is at least
    `H.card - k * (2 * q - 1)`. -/
theorem card_available_after_tuple {m : ℕ} (H : Finset (ZMod m)) (len : ZMod m → ℕ) (q : ℕ)
    (hlen : ∀ x ∈ H, len x ≤ q) {k : ℕ} (g : Fin k → ZMod m)
    (hg : ∀ i : Fin k, len (g i) ≤ q) :
    H.card - k * (2 * q - 1) ≤
      (H.filter (fun t => ∀ i : Fin k,
        Disjoint (cyclicArc (g i) (len (g i))) (cyclicArc t (len t)))).card := by
  have hsub :
      H.filter (fun t => ¬ ∀ i : Fin k,
          Disjoint (cyclicArc (g i) (len (g i))) (cyclicArc t (len t))) ⊆
        Finset.univ.biUnion (fun i : Fin k => overlapWindow q (g i)) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rcases ht with ⟨htH, hnotall⟩
    push_neg at hnotall
    rcases hnotall with ⟨i, hnd⟩
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, mem_overlapWindow_of_not_disjoint (hg i) (hlen t htH) hnd⟩
  have hexcl :
      (H.filter (fun t => ¬ ∀ i : Fin k,
          Disjoint (cyclicArc (g i) (len (g i))) (cyclicArc t (len t)))).card
        ≤ k * (2 * q - 1) := by
    calc
      (H.filter (fun t => ¬ ∀ i : Fin k,
          Disjoint (cyclicArc (g i) (len (g i))) (cyclicArc t (len t)))).card
          ≤ (Finset.univ.biUnion (fun i : Fin k => overlapWindow q (g i))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ i : Fin k, (overlapWindow q (g i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, (2 * q - 1) :=
            Finset.sum_le_sum (fun i _ => card_overlapWindow_le q (g i))
      _ = k * (2 * q - 1) := by simp
  have hsplit :=
    Finset.filter_card_add_filter_neg_card_eq_card
      (s := H)
      (p := fun t => ∀ i : Fin k, Disjoint (cyclicArc (g i) (len (g i))) (cyclicArc t (len t)))
  omega

/-! ## 4. Ordered `r`-tuples of pairwise disjoint arcs -/

/-- All ordered `r`-tuples of starts in `H` whose cyclic arcs are pairwise disjoint. -/
def disjointTuples {m : ℕ} (H : Finset (ZMod m)) (len : ZMod m → ℕ) (r : ℕ) :
    Finset (Fin r → ZMod m) :=
  (Fintype.piFinset (fun _ : Fin r => H)).filter (fun f =>
    ∀ i j : Fin r, i ≠ j →
      Disjoint (cyclicArc (f i) (len (f i))) (cyclicArc (f j) (len (f j))))

lemma mem_disjointTuples {m : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ} {r : ℕ}
    {f : Fin r → ZMod m} :
    f ∈ disjointTuples H len r ↔
      (∀ i : Fin r, f i ∈ H) ∧
      (∀ i j : Fin r, i ≠ j →
        Disjoint (cyclicArc (f i) (len (f i))) (cyclicArc (f j) (len (f j)))) := by
  simp [disjointTuples, Fintype.mem_piFinset]

/-- If every arc in `H` is nonempty (`1 ≤ len s`), then every tuple in
    `disjointTuples H len r` has pairwise distinct starting points. -/
theorem injective_of_mem_disjointTuples {m : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ} {r : ℕ}
    (hpos : ∀ s ∈ H, 1 ≤ len s) {f : Fin r → ZMod m} (hf : f ∈ disjointTuples H len r) :
    Function.Injective f := by
  rw [mem_disjointTuples] at hf
  rcases hf with ⟨hfH, hfdisj⟩
  intro i j hij
  by_contra hne
  have hdisj := hfdisj i j hne
  have hmem₁ : f i ∈ cyclicArc (f i) (len (f i)) :=
    self_mem_cyclicArc (f i) (hpos (f i) (hfH i))
  have hmem₂ : f i ∈ cyclicArc (f j) (len (f j)) := by
    rw [hij]
    exact self_mem_cyclicArc (f j) (hpos (f j) (hfH j))
  exact Finset.disjoint_left.mp hdisj hmem₁ hmem₂

/-- Exact sequential product lower bound on the number of ordered `r`-tuples
    with pairwise disjoint cyclic arcs. -/
theorem card_disjointTuples_ge_prod {m : ℕ} (H : Finset (ZMod m)) (len : ZMod m → ℕ) (q : ℕ)
    (hlen : ∀ x ∈ H, len x ≤ q) :
    ∀ r : ℕ, ∏ k ∈ Finset.range r, (H.card - k * (2 * q - 1)) ≤ (disjointTuples H len r).card
  | 0 => by
      have hcard : (disjointTuples H len 0).card = 1 := by
        have huniv : disjointTuples H len 0 = {Fin.elim0} := by
          ext f
          simp only [mem_disjointTuples, Finset.mem_singleton]
          constructor
          · intro _
            ext i
            exact Fin.elim0 i
          · intro _
            exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
        rw [huniv, Finset.card_singleton]
      simp [hcard]
  | r + 1 => by
      have ih := card_disjointTuples_ge_prod H len q hlen r
      let avail : (Fin r → ZMod m) → Finset (ZMod m) := fun g =>
        H.filter (fun t => ∀ i : Fin r,
          Disjoint (cyclicArc (g i) (len (g i))) (cyclicArc t (len t)))
      let S := (disjointTuples H len r).sigma avail
      let φ : (Σ _ : Fin r → ZMod m, ZMod m) → (Fin (r + 1) → ZMod m) :=
        fun p => Fin.snoc p.1 p.2
      have hφ_mem : ∀ p ∈ S, φ p ∈ disjointTuples H len (r + 1) := by
        intro p hp
        rcases p with ⟨g, t⟩
        rw [Finset.mem_sigma] at hp
        rcases hp with ⟨hg, ht⟩
        rw [mem_disjointTuples] at hg ⊢
        rw [Finset.mem_filter] at ht
        rcases hg with ⟨hgH, hgdisj⟩
        rcases ht with ⟨htH, htdisj⟩
        refine ⟨?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa [φ] using htH
          · intro j
            simpa [φ] using hgH j
        · intro i j
          refine Fin.lastCases ?_ ?_ i
          · refine Fin.lastCases ?_ ?_ j
            · intro hij
              exact (hij rfl).elim
            · intro j' _
              simpa [φ] using (htdisj j').symm
          · intro i'
            refine Fin.lastCases ?_ ?_ j
            · intro _
              simpa [φ] using htdisj i'
            · intro j' hij
              have hne : i' ≠ j' := fun h => hij (by rw [h])
              simpa [φ] using hgdisj i' j' hne
      have hφ_inj : Set.InjOn φ (S : Set (Σ _ : Fin r → ZMod m, ZMod m)) := by
        intro p₁ _ p₂ _ hEq
        rcases p₁ with ⟨g₁, t₁⟩
        rcases p₂ with ⟨g₂, t₂⟩
        have ht : t₁ = t₂ := by
          have := congr_fun hEq (Fin.last r)
          simpa [φ] using this
        have hg : g₁ = g₂ := by
          funext i
          have := congr_fun hEq i.castSucc
          simpa [φ] using this
        subst ht
        subst hg
        rfl
      have hcard_le : S.card ≤ (disjointTuples H len (r + 1)).card := by
        calc
          S.card = (S.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
          _ ≤ (disjointTuples H len (r + 1)).card := by
                refine Finset.card_le_card ?_
                intro f hf
                rcases Finset.mem_image.mp hf with ⟨p, hp, rfl⟩
                exact hφ_mem p hp
      have hS_ge :
          (disjointTuples H len r).card * (H.card - r * (2 * q - 1)) ≤ S.card := by
        rw [Finset.card_sigma]
        calc
          (disjointTuples H len r).card * (H.card - r * (2 * q - 1))
              = ∑ _g ∈ disjointTuples H len r, (H.card - r * (2 * q - 1)) := by simp
          _ ≤ ∑ g ∈ disjointTuples H len r, (avail g).card := by
                refine Finset.sum_le_sum ?_
                intro g hg
                have hgH : ∀ i : Fin r, g i ∈ H := (mem_disjointTuples.mp hg).1
                exact card_available_after_tuple H len q hlen g (fun i => hlen (g i) (hgH i))
      rw [Finset.prod_range_succ]
      calc
        (∏ k ∈ Finset.range r, (H.card - k * (2 * q - 1))) * (H.card - r * (2 * q - 1))
            ≤ (disjointTuples H len r).card * (H.card - r * (2 * q - 1)) :=
              Nat.mul_le_mul_right _ ih
        _ ≤ S.card := hS_ge
        _ ≤ (disjointTuples H len (r + 1)).card := hcard_le

/-- Coarse `(hits - 2qr)^r` lower bound matching `optimal.md` Section 3. -/
theorem card_disjointTuples_ge_pow {m : ℕ} (H : Finset (ZMod m)) (len : ZMod m → ℕ) (q r : ℕ)
    (hlen : ∀ x ∈ H, len x ≤ q) :
    (H.card - 2 * q * r) ^ r ≤ (disjointTuples H len r).card := by
  have hprod := card_disjointTuples_ge_prod H len q hlen r
  have hpow :
      (H.card - 2 * q * r) ^ r ≤ ∏ k ∈ Finset.range r, (H.card - k * (2 * q - 1)) := by
    calc
      (H.card - 2 * q * r) ^ r
          = ∏ _k ∈ Finset.range r, (H.card - 2 * q * r) := by simp
      _ ≤ ∏ k ∈ Finset.range r, (H.card - k * (2 * q - 1)) := by
            refine Finset.prod_le_prod' ?_
            intro k hk
            have hkr : k ≤ r := le_of_lt (Finset.mem_range.mp hk)
            have hsub : k * (2 * q - 1) ≤ 2 * q * r := by
              calc
                k * (2 * q - 1) ≤ k * (2 * q) := Nat.mul_le_mul_left k (Nat.sub_le _ _)
                _ = 2 * q * k := Nat.mul_comm _ _
                _ ≤ 2 * q * r := Nat.mul_le_mul_left (2 * q) hkr
            exact Nat.sub_le_sub_left hsub H.card
  exact hpow.trans hprod

/-! ## 5. End-to-end deterministic Section 3 theorem -/

/-- The unique length `≤ q` of a run starting at `s` with weight `d`, or `0` if none exists. -/
def hitLength {m : ℕ} (w : ZMod m → ℕ) (d q : ℕ) (s : ZMod m) : ℕ :=
  match (List.range (q + 1)).find? (fun ℓ => decide (runWeight w s ℓ = d)) with
  | some ℓ => ℓ
  | none => 0

/-- Starts `s : ZMod m` admitting a run of length `≤ q` with total weight `d`. -/
def hitStarts {m : ℕ} [NeZero m] (w : ZMod m → ℕ) (d q : ℕ) : Finset (ZMod m) :=
  Finset.univ.filter (fun s => ∃ ℓ ≤ q, runWeight w s ℓ = d)

lemma hitLength_spec {m : ℕ} {w : ZMod m → ℕ} {d q : ℕ} {s : ZMod m}
    (h : ∃ ℓ ≤ q, runWeight w s ℓ = d) :
    hitLength w d q s ≤ q ∧ runWeight w s (hitLength w d q s) = d := by
  unfold hitLength
  cases hfind : (List.range (q + 1)).find? (fun ℓ => decide (runWeight w s ℓ = d)) with
  | some ℓ =>
      have hmem : ℓ ∈ List.range (q + 1) := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      exact ⟨Nat.lt_succ_iff.mp (List.mem_range.mp hmem), of_decide_eq_true hpred⟩
  | none =>
      rcases h with ⟨ℓ, hℓq, hℓw⟩
      have hmem : ℓ ∈ List.range (q + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hℓq)
      have hfalse := List.find?_eq_none.mp hfind ℓ hmem
      simp [hℓw] at hfalse

lemma hitLength_eq_of_runWeight {m : ℕ} {w : ZMod m → ℕ} (hw : ∀ x, 0 < w x)
    {d q ℓ : ℕ} {s : ZMod m} (hℓq : ℓ ≤ q) (hℓw : runWeight w s ℓ = d) :
    hitLength w d q s = ℓ := by
  have hspec := hitLength_spec (w := w) (d := d) (q := q) (s := s) ⟨ℓ, hℓq, hℓw⟩
  exact unique_length_of_runWeight hw s hspec.2 hℓw

lemma one_le_hitLength {m : ℕ} {w : ZMod m → ℕ} {d q : ℕ} {s : ZMod m}
    (hd : 0 < d) (h : ∃ ℓ ≤ q, runWeight w s ℓ = d) :
    1 ≤ hitLength w d q s := by
  have hspec := hitLength_spec h
  by_contra h0
  have hzero : hitLength w d q s = 0 := by omega
  rw [hzero, runWeight_zero] at hspec
  omega

/-- Combined deterministic bound for Section 3 of `optimal.md`:
    starting from positive cyclic weights `w` on `ZMod m`, target sum `d > 0`,
    length bound `q`, and low-degree/bad vertex set `bad`, let `H` be all starts
    with a run of length `≤ q` of weight `d`, and `goodH` those whose arc avoids
    `bad`. Then:
    1. Every `s ∈ H` has a unique length `hitLength w d q s ∈ [1, q]` achieving `d`.
    2. `(H.card - q * bad.card - 2 * q * r) ^ r ≤ (disjointTuples goodH (hitLength w d q) r).card`.
    3. Every tuple in `disjointTuples goodH (hitLength w d q) r` is injective and
       consists of `r` starts with pairwise disjoint arcs avoiding `bad`. -/
theorem section3_disjoint_tuples_lower_bound
    {m : ℕ} [NeZero m] (w : ZMod m → ℕ) (hw : ∀ x, 0 < w x)
    (d q r : ℕ) (hd : 0 < d) (bad : Finset (ZMod m)) :
    let H := hitStarts w d q
    let len := hitLength w d q
    let goodH := H.filter (fun s => Disjoint (cyclicArc s (len s)) bad)
    (∀ s ∈ H, 1 ≤ len s ∧ len s ≤ q ∧ runWeight w s (len s) = d ∧
        ∀ ℓ, runWeight w s ℓ = d → ℓ = len s) ∧
    (H.card - q * bad.card - 2 * q * r) ^ r ≤ (disjointTuples goodH len r).card ∧
    (∀ f ∈ disjointTuples goodH len r, Function.Injective f) := by
  intro H len goodH
  have hH_len : ∀ s ∈ H, len s ≤ q := by
    intro s hs
    exact (hitLength_spec (Finset.mem_filter.mp hs).2).1
  have hgood_len : ∀ s ∈ goodH, len s ≤ q := by
    intro s hs
    exact hH_len s (Finset.mem_filter.mp hs).1
  have hgood_pos : ∀ s ∈ goodH, 1 ≤ len s := by
    intro s hs
    exact one_le_hitLength hd (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have hex : ∃ ℓ ≤ q, runWeight w s ℓ = d := (Finset.mem_filter.mp hs).2
    have hspec := hitLength_spec hex
    refine ⟨one_le_hitLength hd hex, hspec.1, hspec.2, ?_⟩
    intro ℓ hℓ
    exact unique_length_of_runWeight hw s hℓ hspec.2
  · have hgood_card : H.card - q * bad.card ≤ goodH.card :=
      card_filter_disjoint_bad_ge H bad len q hH_len
    have hpow := card_disjointTuples_ge_pow goodH len q r hgood_len
    have hmono : (H.card - q * bad.card - 2 * q * r) ^ r ≤ (goodH.card - 2 * q * r) ^ r :=
      Nat.pow_le_pow_left (Nat.sub_le_sub_right hgood_card (2 * q * r)) r
    exact hmono.trans hpow
  · intro f hf
    exact injective_of_mem_disjointTuples hgood_pos hf

end DisjointArcs

#print axioms DisjointArcs.unique_length_of_runWeight
#print axioms DisjointArcs.half_mul_le_runWeight
#print axioms DisjointArcs.card_filter_disjoint_bad_ge
#print axioms DisjointArcs.card_overlapping_le
#print axioms DisjointArcs.card_overlapping_le_two_mul
#print axioms DisjointArcs.card_disjointTuples_ge_prod
#print axioms DisjointArcs.card_disjointTuples_ge_pow
#print axioms DisjointArcs.section3_disjoint_tuples_lower_bound
