import Std
import Foundations.Greedy

/-
  Saturation exclusion, adjacent-sum threshold, and complete reduction
  from greedy minimum diameter equality to residual multi-segment constraints.

  Built on top of `Greedy.lean` (pure Lean 4 + Std/Init only; no `sorry`,
  no `axiom`, no `native_decide`).
-/

namespace Saturation

open Greedy

/-! ## Multi-term contiguous segment sums and exact decomposition of `segSums` -/

/-- Non-empty prefix sums of length ≥ 2 (i.e., sums of prefixes `x :: y :: ...`). -/
def multiPrefixSums : List Nat → List Nat
  | [] => []
  | x :: xs => (prefixSums xs).map (x + ·)

/-- All contiguous segment sums of length ≥ 2. -/
def multiSegSums : List Nat → List Nat
  | [] => []
  | x :: xs => multiPrefixSums (x :: xs) ++ multiSegSums xs

/-- `segSums g` is a permutation of single gaps `g` together with multi-term
    contiguous segment sums `multiSegSums g`. -/
theorem segSums_perm_append_multiSegSums :
    ∀ g : List Nat, (segSums g).Perm (g ++ multiSegSums g)
  | [] => List.Perm.refl []
  | x :: xs => by
    simp only [segSums, prefixSums, multiSegSums, multiPrefixSums, List.cons_append]
    apply List.Perm.cons x
    have ih := segSums_perm_append_multiSegSums xs
    have h1 :
        ((prefixSums xs).map (x + ·) ++ segSums xs).Perm
          ((prefixSums xs).map (x + ·) ++ (xs ++ multiSegSums xs)) :=
      List.Perm.append_left _ ih
    have h2 :
        ((prefixSums xs).map (x + ·) ++ (xs ++ multiSegSums xs)).Perm
          (xs ++ ((prefixSums xs).map (x + ·) ++ multiSegSums xs)) := by
      have ha :
          ((prefixSums xs).map (x + ·) ++ (xs ++ multiSegSums xs)).Perm
            (((prefixSums xs).map (x + ·) ++ xs) ++ multiSegSums xs) := by
        rw [List.append_assoc]
      have hb :
          (((prefixSums xs).map (x + ·) ++ xs) ++ multiSegSums xs).Perm
            ((xs ++ (prefixSums xs).map (x + ·)) ++ multiSegSums xs) :=
        List.Perm.append_right _ (List.perm_append_comm)
      have hc :
          ((xs ++ (prefixSums xs).map (x + ·)) ++ multiSegSums xs).Perm
            (xs ++ ((prefixSums xs).map (x + ·) ++ multiSegSums xs)) := by
        rw [List.append_assoc]
      exact ha.trans (hb.trans hc)
    exact h1.trans h2

/-- Exact multiplicity decomposition:
    `(segSums g).count d = g.count d + (multiSegSums g).count d`. -/
theorem count_segSums_eq_count_add_multiSegSums (g : List Nat) (d : Nat) :
    (segSums g).count d = g.count d + (multiSegSums g).count d := by
  have hperm := segSums_perm_append_multiSegSums g
  rw [List.Perm.count_eq hperm, List.count_append]

private theorem list_sum_append (l₁ l₂ : List Nat) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    simp [ih]
    omega

theorem prefixSums_pos :
    ∀ {g : List Nat}, (∀ d ∈ g, 0 < d) → ∀ s ∈ prefixSums g, 0 < s
  | [], _, _, hs => nomatch hs
  | x :: xs, hpos, s, hs => by
    simp only [prefixSums, List.mem_cons, List.mem_map] at hs
    have hx : 0 < x := hpos x (List.mem_cons_self ..)
    rcases hs with rfl | ⟨d', hd', rfl⟩
    · exact hx
    · have hd'pos : 0 < d' :=
        prefixSums_pos (fun d hd => hpos d (List.mem_cons_of_mem x hd)) d' hd'
      omega

theorem segSums_pos :
    ∀ {g : List Nat}, (∀ d ∈ g, 0 < d) → ∀ s ∈ segSums g, 0 < s
  | [], _, _, hs => nomatch hs
  | x :: xs, hpos, s, hs => by
    simp only [segSums, List.mem_append] at hs
    rcases hs with h1 | h2
    · exact prefixSums_pos hpos s h1
    · exact segSums_pos (fun d hd => hpos d (List.mem_cons_of_mem x hd)) s h2

theorem multiSegSums_ge_two :
    ∀ {g : List Nat}, (∀ d ∈ g, 0 < d) → ∀ s ∈ multiSegSums g, 2 ≤ s
  | [], _, _, hs => nomatch hs
  | x :: xs, hpos, s, hs => by
    simp only [multiSegSums, multiPrefixSums, List.mem_append, List.mem_map] at hs
    have hx : 0 < x := hpos x (List.mem_cons_self ..)
    have hxspos : ∀ d ∈ xs, 0 < d := fun d hd => hpos d (List.mem_cons_of_mem x hd)
    rcases hs with ⟨d', hd', rfl⟩ | h2
    · have hd'pos : 0 < d' := prefixSums_pos hxspos d' hd'
      omega
    · exact multiSegSums_ge_two hxspos s h2

theorem count_segSums_zero {g : List Nat} (hpos : ∀ d ∈ g, 0 < d) :
    (segSums g).count 0 = 0 :=
  List.count_eq_zero.mpr (fun hmem => Nat.lt_irrefl 0 (segSums_pos hpos 0 hmem))

/-! ## Sublist, slice, and mark-difference characterizations of `multiSegSums` -/

theorem mem_prefixSums_iff :
    ∀ {g : List Nat} {d : Nat},
      d ∈ prefixSums g ↔ ∃ s q, g = s ++ q ∧ 1 ≤ s.length ∧ s.sum = d
  | [], d => by
    simp only [prefixSums, List.not_mem_nil, false_iff]
    rintro ⟨s, q, heq, hlen, _⟩
    cases s with
    | nil => simp at hlen
    | cons _ _ => simp at heq
  | x :: xs, d => by
    simp only [prefixSums, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨d', hd', rfl⟩)
      · exact ⟨[d], xs, rfl, Nat.le_refl 1, by simp⟩
      · rcases mem_prefixSums_iff.mp hd' with ⟨s', q', hxs, hlen', hsum'⟩
        refine ⟨x :: s', q', by simp [hxs], by simp, ?_⟩
        simp [hsum']
    · rintro ⟨s, q, heq, hlen, hsum⟩
      cases s with
      | nil => simp at hlen
      | cons y s' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        cases s' with
        | nil =>
          left
          simp at hsum
          exact hsum.symm
        | cons z s'' =>
          right
          refine ⟨(z :: s'').sum, mem_prefixSums_iff.mpr ⟨z :: s'', q, rfl, by simp, rfl⟩, ?_⟩
          simp [List.sum_cons] at hsum ⊢
          exact hsum

theorem mem_segSums_iff :
    ∀ {g : List Nat} {d : Nat},
      d ∈ segSums g ↔ ∃ p s q, g = p ++ s ++ q ∧ 1 ≤ s.length ∧ s.sum = d
  | [], d => by
    simp only [segSums, List.not_mem_nil, false_iff]
    rintro ⟨p, s, q, heq, hlen, _⟩
    have h := congrArg List.length heq
    simp at h
    omega
  | x :: xs, d => by
    simp only [segSums, List.mem_append, mem_prefixSums_iff, mem_segSums_iff]
    constructor
    · rintro (⟨s, q, heq, hlen, hsum⟩ | ⟨p', s, q, heq, hlen, hsum⟩)
      · exact ⟨[], s, q, by simp [heq], hlen, hsum⟩
      · exact ⟨x :: p', s, q, by simp [heq], hlen, hsum⟩
    · rintro ⟨p, s, q, heq, hlen, hsum⟩
      cases p with
      | nil =>
        left
        exact ⟨s, q, by simpa using heq, hlen, hsum⟩
      | cons y p' =>
        right
        simp only [List.cons_append, List.cons.injEq] at heq
        exact ⟨p', s, q, heq.2, hlen, hsum⟩

theorem mem_multiPrefixSums_iff :
    ∀ {g : List Nat} {d : Nat},
      d ∈ multiPrefixSums g ↔ ∃ s q, g = s ++ q ∧ 2 ≤ s.length ∧ s.sum = d
  | [], d => by
    simp only [multiPrefixSums, List.not_mem_nil, false_iff]
    rintro ⟨s, q, heq, hlen, _⟩
    have h := congrArg List.length heq
    simp at h
    omega
  | x :: xs, d => by
    simp only [multiPrefixSums, List.mem_map, mem_prefixSums_iff]
    constructor
    · rintro ⟨d', ⟨s', q', hxs, hlen', hsum'⟩, rfl⟩
      refine ⟨x :: s', q', by simp [hxs], by simp; omega, ?_⟩
      simp [hsum']
    · rintro ⟨s, q, heq, hlen, hsum⟩
      cases s with
      | nil => simp at hlen
      | cons y s' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        refine ⟨s'.sum, ⟨s', q, rfl, by simp at hlen; omega, rfl⟩, ?_⟩
        simp [List.sum_cons] at hsum ⊢
        exact hsum

/-- Exact characterization of `multiSegSums`: `d ∈ multiSegSums g` iff `g` contains
    a contiguous subsegment `s` of length ≥ 2 with sum `d`. -/
theorem mem_multiSegSums_iff :
    ∀ {g : List Nat} {d : Nat},
      d ∈ multiSegSums g ↔ ∃ p s q, g = p ++ s ++ q ∧ 2 ≤ s.length ∧ s.sum = d
  | [], d => by
    simp only [multiSegSums, List.not_mem_nil, false_iff]
    rintro ⟨p, s, q, heq, hlen, _⟩
    have h := congrArg List.length heq
    simp at h
    omega
  | x :: xs, d => by
    simp only [multiSegSums, List.mem_append, mem_multiPrefixSums_iff, mem_multiSegSums_iff]
    constructor
    · rintro (⟨s, q, heq, hlen, hsum⟩ | ⟨p', s, q, heq, hlen, hsum⟩)
      · exact ⟨[], s, q, by simp [heq], hlen, hsum⟩
      · exact ⟨x :: p', s, q, by simp [heq], hlen, hsum⟩
    · rintro ⟨p, s, q, heq, hlen, hsum⟩
      cases p with
      | nil =>
        left
        exact ⟨s, q, by simpa using heq, hlen, hsum⟩
      | cons y p' =>
        right
        simp only [List.cons_append, List.cons.injEq] at heq
        exact ⟨p', s, q, heq.2, hlen, hsum⟩

/-- Contiguous slice `g[i..j)` as a list. -/
def slice (g : List Nat) (i j : Nat) : List Nat :=
  (g.drop i).take (j - i)

/-- Mark position `i` (partial sum of the first `i` gaps). -/
def mark (g : List Nat) (i : Nat) : Nat :=
  (g.take i).sum

private theorem take_append_slice (g : List Nat) {i j : Nat} (hij : i ≤ j) :
    g.take i ++ slice g i j = g.take j := by
  unfold slice
  have h1 : g.take i ++ (g.drop i).take (j - i) = g.take (i + (j - i)) := by
    rw [List.take_add]
  rw [h1, Nat.add_sub_of_le hij]

theorem mark_add_slice_sum (g : List Nat) {i j : Nat} (hij : i ≤ j) :
    mark g i + (slice g i j).sum = mark g j := by
  unfold mark
  rw [← list_sum_append, take_append_slice g hij]

theorem mark_sub_eq_slice_sum (g : List Nat) {i j : Nat} (hij : i ≤ j) :
    mark g j - mark g i = (slice g i j).sum := by
  have h := mark_add_slice_sum g hij
  omega

theorem slice_length (g : List Nat) {i j : Nat} (hj : j ≤ g.length) :
    (slice g i j).length = j - i := by
  unfold slice
  rw [List.length_take, List.length_drop]
  omega

theorem mark_strict_mono (g : List Nat) (hpos : ∀ d ∈ g, 0 < d)
    {i j : Nat} (hij : i < j) (hj : j ≤ g.length) :
    mark g i < mark g j := by
  have hsum := mark_add_slice_sum g (Nat.le_of_lt hij)
  have hlen : (slice g i j).length = j - i := slice_length g hj
  have hne : slice g i j ≠ [] := by
    intro hnil
    rw [hnil] at hlen
    simp at hlen
    omega
  cases h : slice g i j with
  | nil => exact absurd h hne
  | cons a rest =>
    have ha_mem : a ∈ g := by
      have h1 : a ∈ slice g i j := by rw [h]; exact List.mem_cons_self ..
      exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    have ha_pos : 0 < a := hpos a ha_mem
    have hslice_pos : 0 < (slice g i j).sum := by
      rw [h]
      simp [List.sum_cons]
      omega
    omega

theorem mem_multiSegSums_iff_slice {g : List Nat} {d : Nat} :
    d ∈ multiSegSums g ↔ ∃ i j, i + 2 ≤ j ∧ j ≤ g.length ∧ (slice g i j).sum = d := by
  rw [mem_multiSegSums_iff]
  constructor
  · rintro ⟨p, s, q, rfl, hlen, hsum⟩
    refine ⟨p.length, p.length + s.length, by omega, by simp, ?_⟩
    unfold slice
    have hsub : p.length + s.length - p.length = s.length := by omega
    rw [hsub, List.append_assoc, List.drop_left, List.take_left]
    exact hsum
  · rintro ⟨i, j, hij, hj, hsum⟩
    refine ⟨g.take i, slice g i j, g.drop j, ?_, ?_, hsum⟩
    · rw [take_append_slice g (by omega), List.take_append_drop]
    · rw [slice_length g hj]; omega

theorem mem_multiSegSums_iff_mark_sub {g : List Nat} {d : Nat} :
    d ∈ multiSegSums g ↔ ∃ i j, i + 2 ≤ j ∧ j ≤ g.length ∧ mark g j - mark g i = d := by
  rw [mem_multiSegSums_iff_slice]
  constructor
  · rintro ⟨i, j, hij, hj, hsum⟩
    exact ⟨i, j, hij, hj, by rw [mark_sub_eq_slice_sum g (by omega)]; exact hsum⟩
  · rintro ⟨i, j, hij, hj, hsub⟩
    exact ⟨i, j, hij, hj, by rw [← mark_sub_eq_slice_sum g (by omega)]; exact hsub⟩

/-! ## Adjacent-sum threshold and equivalence with multi-term segment sums -/

/-- Every adjacent pair `(a, b)` in `g` satisfies `T ≤ a + b`. -/
def AdjSumGe (T : Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => T ≤ a + b ∧ AdjSumGe T (b :: xs)

theorem adjSumGe_iff_infix {T : Nat} :
    ∀ {g : List Nat}, AdjSumGe T g ↔ ∀ p a b q, g = p ++ [a, b] ++ q → T ≤ a + b
  | [] => by
    simp only [AdjSumGe, true_iff]
    intro p a b q heq
    have h := congrArg List.length heq
    simp at h
    omega
  | [x] => by
    simp only [AdjSumGe, true_iff]
    intro p a b q heq
    have h := congrArg List.length heq
    simp at h
    omega
  | x :: y :: xs => by
    simp only [AdjSumGe, adjSumGe_iff_infix (g := y :: xs)]
    constructor
    · rintro ⟨hxy, hrest⟩ p a b q heq
      cases p with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact hxy
      | cons z p' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact hrest p' a b q heq.2
    · intro hall
      refine ⟨hall [] x y xs rfl, ?_⟩
      intro p' a b q heq
      exact hall (x :: p') a b q (by simp [heq])

theorem adjSumGe_iff_getElem {T : Nat} :
    ∀ {g : List Nat}, AdjSumGe T g ↔ ∀ i (hi : i + 1 < g.length), T ≤ g[i] + g[i + 1]
  | [] => by
    simp [AdjSumGe]
  | [x] => by
    simp only [AdjSumGe, List.length_singleton, true_iff]
    intro i hi
    omega
  | x :: y :: xs => by
    simp only [AdjSumGe, adjSumGe_iff_getElem (g := y :: xs)]
    constructor
    · rintro ⟨hxy, hrest⟩ i hi
      cases i with
      | zero => exact hxy
      | succ k =>
        exact hrest k (by simp at hi ⊢; omega)
    · intro hall
      refine ⟨hall 0 (by simp), ?_⟩
      intro k hk
      exact hall (k + 1) (by simp at hk ⊢; omega)

private theorem slice_two_eq {g : List Nat} {i : Nat} (hi : i + 1 < g.length) :
    slice g i (i + 2) = [g[i], g[i + 1]] := by
  unfold slice
  rw [show i + 2 - i = 2 by omega]
  induction g generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      cases xs with
      | nil => simp at hi
      | cons y ys => simp
    | succ k =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (i := k) (by simp at hi; omega)

/-- Equivalence with the 2-step mark-skip condition (`RulerLong.at_most_two`'s `skip`). -/
theorem adjSumGe_iff_mark_skip {T : Nat} {g : List Nat} :
    AdjSumGe T g ↔ ∀ i, i + 2 ≤ g.length → mark g i + T ≤ mark g (i + 2) := by
  rw [adjSumGe_iff_getElem]
  constructor
  · intro h i hi
    have h1 : i + 1 < g.length := by omega
    have hadj := h i h1
    have hm := mark_add_slice_sum g (i := i) (j := i + 2) (by omega)
    rw [slice_two_eq h1] at hm
    simp at hm
    omega
  · intro h i hi
    have hm := mark_add_slice_sum g (i := i) (j := i + 2) (by omega)
    rw [slice_two_eq hi] at hm
    simp at hm
    have hskip := h i (by omega)
    omega

/-- Under positivity of gaps, the adjacent-sum threshold `AdjSumGe T g` is equivalent
    to every multi-term contiguous segment (of any length ≥ 2) having sum `≥ T`. -/
theorem adjSumGe_iff_forall_multi_segment {T : Nat} {g : List Nat} :
    AdjSumGe T g ↔ ∀ p s q, g = p ++ s ++ q → 2 ≤ s.length → T ≤ s.sum := by
  rw [adjSumGe_iff_infix]
  constructor
  · intro hadj p s q heq hlen
    match s with
    | [] => simp at hlen
    | [_] => simp at hlen
    | a :: b :: rest =>
      have hab : T ≤ a + b := hadj p a b (rest ++ q) (by
        rw [heq]
        simp [List.append_assoc])
      simp [List.sum_cons]
      omega
  · intro hmulti p a b q heq
    have h := hmulti p [a, b] q heq (by simp)
    simp at h
    exact h

/-- `AdjSumGe T g` is equivalent to every element of `multiSegSums g` being `≥ T`. -/
theorem adjSumGe_iff_forall_mem_multiSegSums {T : Nat} {g : List Nat} :
    AdjSumGe T g ↔ ∀ d ∈ multiSegSums g, T ≤ d := by
  rw [adjSumGe_iff_forall_multi_segment]
  constructor
  · intro h d hd
    rcases mem_multiSegSums_iff.mp hd with ⟨p, s, q, heq, hlen, rfl⟩
    exact h p s q heq hlen
  · intro h p s q heq hlen
    exact h s.sum (mem_multiSegSums_iff.mpr ⟨p, s, q, heq, hlen, rfl⟩)

/-- Under positivity, `AdjSumGe (K + 1) g` is equivalent to no multi-term segment
    having sum in `{1, ..., K}`. -/
theorem adjSumGe_iff_count_multiSegSums_zero {K : Nat} {g : List Nat}
    (hpos : ∀ d ∈ g, 0 < d) :
    AdjSumGe (K + 1) g ↔ ∀ d, 1 ≤ d → d ≤ K → (multiSegSums g).count d = 0 := by
  rw [adjSumGe_iff_forall_mem_multiSegSums]
  constructor
  · intro h d _ hdK
    exact List.count_eq_zero.mpr (fun hmem => by
      have hge := h d hmem
      omega)
  · intro h d hmem
    have hge2 : 2 ≤ d := multiSegSums_ge_two hpos d hmem
    by_cases hdK : d ≤ K
    · have hzero := h d (by omega) hdK
      exact False.elim ((List.count_eq_zero.mp hzero) hmem)
    · omega

/-! ## Saturation exclusion: multi-term sums cannot equal saturated distances -/

/-- If a distance `d` is saturated by single gaps (`g.count d = f d`) under the
    contiguous-segment multiplicity bound `(segSums g).count d ≤ f d`, then `d`
    cannot occur as any multi-term contiguous segment sum. -/
theorem multiSegSums_count_eq_zero_of_saturated (f : Nat → Nat) (g : List Nat) (d : Nat)
    (hseg : (segSums g).count d ≤ f d)
    (hsat : g.count d = f d) :
    (multiSegSums g).count d = 0 := by
  have hdec := count_segSums_eq_count_add_multiSegSums g d
  omega

theorem not_mem_multiSegSums_of_saturated (f : Nat → Nat) (g : List Nat) (d : Nat)
    (hseg : (segSums g).count d ≤ f d)
    (hsat : g.count d = f d) :
    d ∉ multiSegSums g :=
  List.count_eq_zero.mp (multiSegSums_count_eq_zero_of_saturated f g d hseg hsat)

theorem multi_segment_sum_ne_of_saturated (f : Nat → Nat) (g : List Nat) (d : Nat)
    (hseg : (segSums g).count d ≤ f d)
    (hsat : g.count d = f d) :
    ∀ p s q, g = p ++ s ++ q → 2 ≤ s.length → s.sum ≠ d := by
  intro p s q heq hlen hsum
  have hmem : d ∈ multiSegSums g := mem_multiSegSums_iff.mpr ⟨p, s, q, heq, hlen, hsum⟩
  exact not_mem_multiSegSums_of_saturated f g d hseg hsat hmem

/-! ## Consequences of greedy minimum diameter equality -/

/-- At greedy minimum diameter equality `g.sum = greedySum f K t`, every distance
    `1 ≤ d ≤ K` is saturated by single gaps and cannot be formed by any multi-term
    contiguous segment. -/
theorem multi_segment_ne_saturated_of_greedy_eq
    (f : Nat → Nat) (K t : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hseg : ∀ d, (segSums g).count d ≤ f d)
    (hlen : g.length = cap f K + t)
    (heq : g.sum = greedySum f K t) :
    ∀ d, 1 ≤ d → d ≤ K →
      g.count d = f d ∧
      (multiSegSums g).count d = 0 ∧
      d ∉ multiSegSums g ∧
      (∀ p s q, g = p ++ s ++ q → 2 ≤ s.length → s.sum ≠ d) := by
  have hcnt := (greedy_eq_iff_count_of_segSums f K t g hpos hseg hlen).mp heq
  intro d hd1 hdK
  have hsat : g.count d = f d := by
    have h := hcnt d
    unfold greedyCount at h
    have h0 : d ≠ 0 := by omega
    simp [h0, hdK] at h
    exact h
  refine ⟨hsat,
    multiSegSums_count_eq_zero_of_saturated f g d (hseg d) hsat,
    not_mem_multiSegSums_of_saturated f g d (hseg d) hsat,
    multi_segment_sum_ne_of_saturated f g d (hseg d) hsat⟩

/-- At greedy minimum diameter equality, every multi-term contiguous segment sum is
    at least `K + 1`. -/
theorem multiSegSums_ge_of_greedy_eq
    (f : Nat → Nat) (K t : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hseg : ∀ d, (segSums g).count d ≤ f d)
    (hlen : g.length = cap f K + t)
    (heq : g.sum = greedySum f K t) :
    ∀ d ∈ multiSegSums g, K + 1 ≤ d := by
  have hsat := multi_segment_ne_saturated_of_greedy_eq f K t g hpos hseg hlen heq
  have hadj : AdjSumGe (K + 1) g :=
    (adjSumGe_iff_count_multiSegSums_zero hpos).mpr (fun d hd1 hdK => (hsat d hd1 hdK).2.1)
  exact adjSumGe_iff_forall_mem_multiSegSums.mp hadj

/-- Adjacent-sum threshold: at greedy minimum diameter equality, every adjacent pair
    of gaps satisfies `a + b ≥ K + 1`. -/
theorem adjSumGe_of_greedy_eq
    (f : Nat → Nat) (K t : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hseg : ∀ d, (segSums g).count d ≤ f d)
    (hlen : g.length = cap f K + t)
    (heq : g.sum = greedySum f K t) :
    AdjSumGe (K + 1) g :=
  adjSumGe_iff_forall_mem_multiSegSums.mpr
    (multiSegSums_ge_of_greedy_eq f K t g hpos hseg hlen heq)

/-- Index form of the adjacent-sum threshold: `g[i] + g[i + 1] ≥ K + 1`. -/
theorem adj_getElem_ge_of_greedy_eq
    (f : Nat → Nat) (K t : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hseg : ∀ d, (segSums g).count d ≤ f d)
    (hlen : g.length = cap f K + t)
    (heq : g.sum = greedySum f K t) :
    ∀ i (hi : i + 1 < g.length), K + 1 ≤ g[i] + g[i + 1] :=
  adjSumGe_iff_getElem.mp (adjSumGe_of_greedy_eq f K t g hpos hseg hlen heq)

/-- Mark-skip form of the adjacent-sum threshold: `mark g i + (K + 1) ≤ mark g (i + 2)`. -/
theorem mark_skip_of_greedy_eq
    (f : Nat → Nat) (K t : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hseg : ∀ d, (segSums g).count d ≤ f d)
    (hlen : g.length = cap f K + t)
    (heq : g.sum = greedySum f K t) :
    ∀ i, i + 2 ≤ g.length → mark g i + (K + 1) ≤ mark g (i + 2) :=
  adjSumGe_iff_mark_skip.mp (adjSumGe_of_greedy_eq f K t g hpos hseg hlen heq)

/-- Full-cutoff strengthening: if `t = f (K + 1)`, then `K + 1` is also saturated,
    so every adjacent pair sums to at least `K + 2`. -/
theorem adjSumGe_of_greedy_eq_full
    (f : Nat → Nat) (K : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hseg : ∀ d, (segSums g).count d ≤ f d)
    (hlen : g.length = cap f K + f (K + 1))
    (heq : g.sum = greedySum f K (f (K + 1))) :
    AdjSumGe (K + 2) g := by
  have hlen' : g.length = cap f (K + 1) + 0 := by
    simp [cap, sumUpTo, hlen]
  have heq' : g.sum = greedySum f (K + 1) 0 := by
    simp only [greedySum, weightedCap, sumUpTo, Nat.zero_mul, Nat.add_zero] at heq ⊢
    rw [heq, Nat.mul_comm (K + 1) (f (K + 1))]
  exact adjSumGe_of_greedy_eq f (K + 1) 0 g hpos hseg hlen' heq'

/-! ## Reverse equivalence and complete reduction to residual distance constraints -/

private theorem perm_sum_eq {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp; omega
  | trans _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂

/-- Given that `g` is a permutation of `greedyList f K t`, the full contiguous-segment
    constraint `∀ d, (segSums g).count d ≤ f d` is equivalent to:
    1. the adjacent-sum threshold `AdjSumGe (K + 1) g`,
    2. the residual budget at the cutoff `t + (multiSegSums g).count (K + 1) ≤ f (K + 1)`, and
    3. the residual distance constraints above the cutoff
       `∀ d, K + 2 ≤ d → (multiSegSums g).count d ≤ f d`. -/
theorem segSums_le_iff_of_perm_greedyList
    (f : Nat → Nat) (K t : Nat) (g : List Nat)
    (hperm : g.Perm (greedyList f K t)) :
    (∀ d, (segSums g).count d ≤ f d) ↔
      AdjSumGe (K + 1) g ∧
      t + (multiSegSums g).count (K + 1) ≤ f (K + 1) ∧
      ∀ d, K + 2 ≤ d → (multiSegSums g).count d ≤ f d := by
  have hcnt : ∀ d, g.count d = greedyCount f K t d := fun d => by
    rw [List.Perm.count_eq hperm, greedyList_count]
  have hpos : ∀ d ∈ g, 0 < d := fun d hd =>
    greedyList_pos f K t d ((List.Perm.mem_iff hperm).mp hd)
  constructor
  · intro hseg
    have hadj : AdjSumGe (K + 1) g := by
      rw [adjSumGe_iff_count_multiSegSums_zero hpos]
      intro d hd1 hdK
      have hsat : g.count d = f d := by
        have h := hcnt d
        unfold greedyCount at h
        have h0 : d ≠ 0 := by omega
        simp [h0, hdK] at h
        exact h
      exact multiSegSums_count_eq_zero_of_saturated f g d (hseg d) hsat
    have hcut : t + (multiSegSums g).count (K + 1) ≤ f (K + 1) := by
      have hdec := count_segSums_eq_count_add_multiSegSums g (K + 1)
      have hgc : g.count (K + 1) = t := by
        have h := hcnt (K + 1)
        unfold greedyCount at h
        have h0 : K + 1 ≠ 0 := by omega
        have hle : ¬ (K + 1 ≤ K) := by omega
        simp [h0, hle] at h
        exact h
      have hs := hseg (K + 1)
      omega
    have habove : ∀ d, K + 2 ≤ d → (multiSegSums g).count d ≤ f d := by
      intro d hd
      have hdec := count_segSums_eq_count_add_multiSegSums g d
      have hs := hseg d
      omega
    exact ⟨hadj, hcut, habove⟩
  · rintro ⟨hadj, hcut, habove⟩ d
    rw [count_segSums_eq_count_add_multiSegSums]
    by_cases h0 : d = 0
    · subst h0
      rw [← count_segSums_eq_count_add_multiSegSums, count_segSums_zero hpos]
      exact Nat.zero_le _
    · by_cases hdK : d ≤ K
      · have hgc : g.count d = f d := by
          have h := hcnt d
          unfold greedyCount at h
          simp [h0, hdK] at h
          exact h
        have hm0 : (multiSegSums g).count d = 0 :=
          (adjSumGe_iff_count_multiSegSums_zero hpos).mp hadj d (by omega) hdK
        omega
      · by_cases hdK1 : d = K + 1
        · subst hdK1
          have hgc : g.count (K + 1) = t := by
            have h := hcnt (K + 1)
            unfold greedyCount at h
            simp [h0, hdK] at h
            exact h
          omega
        · have hgc : g.count d = 0 := by
            have h := hcnt d
            unfold greedyCount at h
            simp [h0, hdK, hdK1] at h
            exact h
          have hm := habove d (by omega)
          omega

/-- Complete reduction for general capacity `f`:
    a positive gap sequence of length `cap f K + t` satisfies the full contiguous-segment
    distance bound `∀ d, (segSums g).count d ≤ f d` and attains the greedy minimum diameter
    `g.sum = greedySum f K t` if and only if:
    1. `g` is a permutation of `greedyList f K t`,
    2. every adjacent pair sums to at least `K + 1`,
    3. `t + (multiSegSums g).count (K + 1) ≤ f (K + 1)`, and
    4. for all `d ≥ K + 2`, `(multiSegSums g).count d ≤ f d`. -/
theorem greedy_minimizer_iff_reduction (f : Nat → Nat) (K t : Nat) (g : List Nat) :
    ((∀ d ∈ g, 0 < d) ∧
      g.length = cap f K + t ∧
      (∀ d, (segSums g).count d ≤ f d) ∧
      g.sum = greedySum f K t) ↔
    (g.Perm (greedyList f K t) ∧
      AdjSumGe (K + 1) g ∧
      t + (multiSegSums g).count (K + 1) ≤ f (K + 1) ∧
      ∀ d, K + 2 ≤ d → (multiSegSums g).count d ≤ f d) := by
  constructor
  · rintro ⟨hpos, hlen, hseg, heq⟩
    have hperm : g.Perm (greedyList f K t) :=
      (greedy_eq_iff_perm_of_segSums f K t g hpos hseg hlen).mp heq
    have hrest := (segSums_le_iff_of_perm_greedyList f K t g hperm).mp hseg
    exact ⟨hperm, hrest⟩
  · rintro ⟨hperm, hadj, hcut, habove⟩
    have hpos : ∀ d ∈ g, 0 < d := fun d hd =>
      greedyList_pos f K t d ((List.Perm.mem_iff hperm).mp hd)
    have hlen : g.length = cap f K + t := by
      rw [List.Perm.length_eq hperm, greedyList_length]
    have heq : g.sum = greedySum f K t := by
      rw [perm_sum_eq hperm, greedyList_sum]
    have hseg : ∀ d, (segSums g).count d ≤ f d :=
      (segSums_le_iff_of_perm_greedyList f K t g hperm).mpr ⟨hadj, hcut, habove⟩
    exact ⟨hpos, hlen, hseg, heq⟩

/-- Subtraction form of the complete reduction under `t ≤ f (K + 1)`. -/
theorem greedy_minimizer_iff_reduction_sub (f : Nat → Nat) (K t : Nat)
    (ht : t ≤ f (K + 1)) (g : List Nat) :
    ((∀ d ∈ g, 0 < d) ∧
      g.length = cap f K + t ∧
      (∀ d, (segSums g).count d ≤ f d) ∧
      g.sum = greedySum f K t) ↔
    (g.Perm (greedyList f K t) ∧
      AdjSumGe (K + 1) g ∧
      (multiSegSums g).count (K + 1) ≤ f (K + 1) - t ∧
      ∀ d, K + 2 ≤ d → (multiSegSums g).count d ≤ f d) := by
  rw [greedy_minimizer_iff_reduction f K t g]
  constructor
  · rintro ⟨hperm, hadj, hcut, habove⟩
    exact ⟨hperm, hadj, by omega, habove⟩
  · rintro ⟨hperm, hadj, hcut, habove⟩
    exact ⟨hperm, hadj, by omega, habove⟩

/-- Complete reduction in the full-cutoff case `t = 0` (every distance `1 ≤ d ≤ K`
    saturated, no partial cutoff copies). -/
theorem greedy_minimizer_iff_reduction_zero (f : Nat → Nat) (K : Nat) (g : List Nat) :
    ((∀ d ∈ g, 0 < d) ∧
      g.length = cap f K ∧
      (∀ d, (segSums g).count d ≤ f d) ∧
      g.sum = weightedCap f K) ↔
    (g.Perm (greedyPrefix f K) ∧
      AdjSumGe (K + 1) g ∧
      ∀ d, K + 1 ≤ d → (multiSegSums g).count d ≤ f d) := by
  have hred := greedy_minimizer_iff_reduction f K 0 g
  simp only [greedyList, List.replicate_zero, List.append_nil, greedySum,
    Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hred
  rw [hred]
  constructor
  · rintro ⟨hperm, hadj, hcut, habove⟩
    refine ⟨hperm, hadj, ?_⟩
    intro d hd
    by_cases heq : d = K + 1
    · subst heq; exact hcut
    · exact habove d (by omega)
  · rintro ⟨hperm, hadj, hall⟩
    exact ⟨hperm, hadj, hall (K + 1) (Nat.le_refl _), fun d hd => hall d (by omega)⟩

/-! ## Specialization to Linear-Multiplicity (LM) rulers (`f d = d - 1`) -/

/-- For an LM ruler attaining the exact greedy minimum diameter
    `K(K+1)(K+2)/3 + t(K+2)` with `m = K(K+1)/2 + t` gaps:
    1. no multi-term contiguous segment sums to any `d ≤ K + 1`,
    2. every adjacent pair of gaps satisfies `a + b ≥ K + 2`,
    3. `t + (multiSegSums g).count (K + 2) ≤ K + 1`, and
    4. for all `d ≥ K + 3`, `(multiSegSums g).count d ≤ d - 1`. -/
theorem lm_ruler_adjSumGe_of_eq (K t : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hseg : ∀ d, (segSums g).count d ≤ d - 1)
    (hlen : g.length = K * (K + 1) / 2 + t)
    (heq : g.sum = K * (K + 1) * (K + 2) / 3 + t * (K + 2)) :
    AdjSumGe (K + 2) g := by
  apply adjSumGe_of_greedy_eq lmCap (K + 1) t g hpos hseg
  · rw [cap_lmCap_eq]; exact hlen
  · rw [greedySum_lmCap_eq]; exact heq

/-- Complete reduction for minimum-diameter LM rulers. -/
theorem lm_ruler_minimizer_iff_reduction (K t : Nat) (g : List Nat) :
    ((∀ d ∈ g, 0 < d) ∧
      g.length = K * (K + 1) / 2 + t ∧
      (∀ d, (segSums g).count d ≤ d - 1) ∧
      g.sum = K * (K + 1) * (K + 2) / 3 + t * (K + 2)) ↔
    (g.Perm (greedyList lmCap (K + 1) t) ∧
      AdjSumGe (K + 2) g ∧
      t + (multiSegSums g).count (K + 2) ≤ K + 1 ∧
      ∀ d, K + 3 ≤ d → (multiSegSums g).count d ≤ d - 1) := by
  have h := greedy_minimizer_iff_reduction lmCap (K + 1) t g
  rw [cap_lmCap_eq, greedySum_lmCap_eq] at h
  simpa [lmCap] using h

/-- Subtraction form of the complete LM-ruler reduction under `t ≤ K + 1`. -/
theorem lm_ruler_minimizer_iff_reduction_sub (K t : Nat) (ht : t ≤ K + 1) (g : List Nat) :
    ((∀ d ∈ g, 0 < d) ∧
      g.length = K * (K + 1) / 2 + t ∧
      (∀ d, (segSums g).count d ≤ d - 1) ∧
      g.sum = K * (K + 1) * (K + 2) / 3 + t * (K + 2)) ↔
    (g.Perm (greedyList lmCap (K + 1) t) ∧
      AdjSumGe (K + 2) g ∧
      (multiSegSums g).count (K + 2) ≤ K + 1 - t ∧
      ∀ d, K + 3 ≤ d → (multiSegSums g).count d ≤ d - 1) := by
  have h := greedy_minimizer_iff_reduction_sub lmCap (K + 1) t (by simpa [lmCap] using ht) g
  rw [cap_lmCap_eq, greedySum_lmCap_eq] at h
  simpa [lmCap] using h

end Saturation

#print axioms Saturation.count_segSums_eq_count_add_multiSegSums
#print axioms Saturation.mem_multiSegSums_iff
#print axioms Saturation.mem_multiSegSums_iff_mark_sub
#print axioms Saturation.adjSumGe_iff_forall_multi_segment
#print axioms Saturation.adjSumGe_iff_mark_skip
#print axioms Saturation.multi_segment_sum_ne_of_saturated
#print axioms Saturation.multi_segment_ne_saturated_of_greedy_eq
#print axioms Saturation.adjSumGe_of_greedy_eq
#print axioms Saturation.segSums_le_iff_of_perm_greedyList
#print axioms Saturation.greedy_minimizer_iff_reduction
#print axioms Saturation.greedy_minimizer_iff_reduction_sub
#print axioms Saturation.greedy_minimizer_iff_reduction_zero
#print axioms Saturation.lm_ruler_adjSumGe_of_eq
#print axioms Saturation.lm_ruler_minimizer_iff_reduction
#print axioms Saturation.lm_ruler_minimizer_iff_reduction_sub
