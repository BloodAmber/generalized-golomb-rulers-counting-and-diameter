import Probability.Paths.Disjoint

/-!
  Packing pairwise disjoint cyclic arcs on `ZMod m` into a single sigma index type.

  Given `r` lengths `L : Fin r → ℕ`, we form:
  - `U L := Σ i : Fin r, Fin (L i)` for all arc positions,
  - `D L := Σ i : Fin r, Fin (L i - 1)` for all internal step pairs,
  with embeddings `a b : D L ↪ U L` selecting adjacent indices `k` and `k + 1`.

  For any tuple `f ∈ DisjointArcs.disjointTuples H len r` whose arc lengths satisfy
  `1 ≤ len s ∧ len s ≤ m` on `H`, we construct an embedding
  `positions : U (len ∘ f) ↪ ZMod m` sending `⟨i, k⟩ ↦ f i + k`, show that
  - `positions (a d) + 1 = positions (b d)` for every internal step `d`,
  - every `positions u` lies in `DisjointArcs.cyclicArc (f u.1) (len (f u.1))`,
  - `f` is recovered from the initial positions `⟨i, 0⟩`,
  - `Fintype.card (U L) ≤ r * q` and `Fintype.card (D L) ≤ r * q` whenever `∀ i, L i ≤ q`.

  No custom axioms, no `sorry`, no `native_decide`.
-/

namespace ArcPacking

/-! ## 1. Index types `U`, `D` and adjacent-step embeddings `a`, `b` -/

/-- All positions across `r` arcs of lengths `L : Fin r → ℕ`. -/
abbrev U {r : ℕ} (L : Fin r → ℕ) := Σ i : Fin r, Fin (L i)

/-- All internal adjacency steps across `r` arcs of lengths `L : Fin r → ℕ`. -/
abbrev D {r : ℕ} (L : Fin r → ℕ) := Σ i : Fin r, Fin (L i - 1)

/-- First endpoint `⟨i, k⟩` of an internal step `⟨i, k⟩ : D L`. -/
def a {r : ℕ} (L : Fin r → ℕ) : D L ↪ U L where
  toFun d := ⟨d.1, ⟨d.2.val, by omega⟩⟩
  inj' := by
    rintro ⟨i₁, ⟨k₁, hk₁⟩⟩ ⟨i₂, ⟨k₂, hk₂⟩⟩ hEq
    cases hEq
    rfl

/-- Second endpoint `⟨i, k + 1⟩` of an internal step `⟨i, k⟩ : D L`. -/
def b {r : ℕ} (L : Fin r → ℕ) : D L ↪ U L where
  toFun d := ⟨d.1, ⟨d.2.val + 1, by omega⟩⟩
  inj' := by
    rintro ⟨i₁, ⟨k₁, hk₁⟩⟩ ⟨i₂, ⟨k₂, hk₂⟩⟩ hEq
    injection hEq with hi hk
    subst hi
    have hval : k₁ + 1 = k₂ + 1 := by
      simpa using congrArg Fin.val (eq_of_heq hk)
    have hkEq : k₁ = k₂ := Nat.succ.inj hval
    subst hkEq
    rfl

@[simp]
lemma a_apply {r : ℕ} (L : Fin r → ℕ) (i : Fin r) (k : Fin (L i - 1)) :
    a L ⟨i, k⟩ = ⟨i, ⟨k.val, by omega⟩⟩ := rfl

@[simp]
lemma b_apply {r : ℕ} (L : Fin r → ℕ) (i : Fin r) (k : Fin (L i - 1)) :
    b L ⟨i, k⟩ = ⟨i, ⟨k.val + 1, by omega⟩⟩ := rfl

/-! ## 2. Embedding pairwise disjoint arcs into `ZMod m` -/

/-- The embedding `U (len ∘ f) ↪ ZMod m` sending `⟨i, k⟩` to `f i + k`. -/
def positions {m r : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ} {f : Fin r → ZMod m}
    (hf : f ∈ DisjointArcs.disjointTuples H len r)
    (h : ∀ s ∈ H, 1 ≤ len s ∧ len s ≤ m) :
    U (len ∘ f) ↪ ZMod m where
  toFun u := f u.1 + (u.2.val : ZMod m)
  inj' := by
    rcases DisjointArcs.mem_disjointTuples.mp hf with ⟨hfH, hfdisj⟩
    rintro ⟨i₁, ⟨k₁, hk₁⟩⟩ ⟨i₂, ⟨k₂, hk₂⟩⟩ hEq
    change f i₁ + (k₁ : ZMod m) = f i₂ + (k₂ : ZMod m) at hEq
    have hi : i₁ = i₂ := by
      by_contra hne
      have hmem₁ : f i₁ + (k₁ : ZMod m) ∈ DisjointArcs.cyclicArc (f i₁) (len (f i₁)) :=
        DisjointArcs.mem_cyclicArc.mpr ⟨k₁, hk₁, rfl⟩
      have hmem₂ : f i₁ + (k₁ : ZMod m) ∈ DisjointArcs.cyclicArc (f i₂) (len (f i₂)) :=
        DisjointArcs.mem_cyclicArc.mpr ⟨k₂, hk₂, hEq.symm⟩
      exact Finset.disjoint_left.mp (hfdisj i₁ i₂ hne) hmem₁ hmem₂
    subst hi
    have hcast : (k₁ : ZMod m) = (k₂ : ZMod m) := add_left_cancel hEq
    have hmod : k₁ ≡ k₂ [MOD m] := (ZMod.natCast_eq_natCast_iff k₁ k₂ m).mp hcast
    have hle : len (f i₁) ≤ m := (h (f i₁) (hfH i₁)).2
    have hk₁m : k₁ < m := lt_of_lt_of_le hk₁ hle
    have hk₂m : k₂ < m := lt_of_lt_of_le hk₂ hle
    have hkEq : k₁ = k₂ := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hk₁m, Nat.mod_eq_of_lt hk₂m] using hmod
    subst hkEq
    rfl

@[simp]
lemma positions_apply {m r : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ} {f : Fin r → ZMod m}
    (hf : f ∈ DisjointArcs.disjointTuples H len r)
    (h : ∀ s ∈ H, 1 ≤ len s ∧ len s ≤ m)
    (u : U (len ∘ f)) :
    positions hf h u = f u.1 + (u.2.val : ZMod m) := rfl

/-- Adjacent internal indices map to consecutive positions on `ZMod m`. -/
theorem positions_step {m r : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ} {f : Fin r → ZMod m}
    (hf : f ∈ DisjointArcs.disjointTuples H len r)
    (h : ∀ s ∈ H, 1 ≤ len s ∧ len s ≤ m)
    (d : D (len ∘ f)) :
    positions hf h (a (len ∘ f) d) + 1 = positions hf h (b (len ∘ f) d) := by
  rcases d with ⟨i, k⟩
  simp [positions, Nat.cast_add, add_assoc]

/-- Every embedded position lies in the cyclic arc of its corresponding start `f u.1`. -/
theorem positions_mem_cyclicArc {m r : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ}
    {f : Fin r → ZMod m}
    (hf : f ∈ DisjointArcs.disjointTuples H len r)
    (h : ∀ s ∈ H, 1 ≤ len s ∧ len s ≤ m)
    (u : U (len ∘ f)) :
    positions hf h u ∈ DisjointArcs.cyclicArc (f u.1) (len (f u.1)) := by
  rcases u with ⟨i, k⟩
  exact DisjointArcs.mem_cyclicArc.mpr ⟨k.val, k.isLt, rfl⟩

/-! ## 3. Recovering `f` from the initial positions of each arc -/

/-- The initial position `⟨i, 0⟩` of the `i`-th arc when every arc has length at least `1`. -/
def firstIndex {r : ℕ} {L : Fin r → ℕ} (hL : ∀ i, 1 ≤ L i) (i : Fin r) : U L :=
  ⟨i, ⟨0, hL i⟩⟩

/-- Recover the tuple of starting positions on `ZMod m` from a placement `U L → ZMod m`. -/
def recoverStarts {m r : ℕ} {L : Fin r → ℕ} (hL : ∀ i, 1 ≤ L i) (p : U L → ZMod m) :
    Fin r → ZMod m :=
  fun i => p (firstIndex hL i)

lemma one_le_len_comp {m r : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ} {f : Fin r → ZMod m}
    (hf : f ∈ DisjointArcs.disjointTuples H len r)
    (h : ∀ s ∈ H, 1 ≤ len s ∧ len s ≤ m) :
    ∀ i : Fin r, 1 ≤ (len ∘ f) i :=
  fun i => (h (f i) ((DisjointArcs.mem_disjointTuples.mp hf).1 i)).1

/-- The `0`-th index of the `i`-th arc is mapped by `positions` to `f i`. -/
theorem positions_firstIndex {m r : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ}
    {f : Fin r → ZMod m}
    (hf : f ∈ DisjointArcs.disjointTuples H len r)
    (h : ∀ s ∈ H, 1 ≤ len s ∧ len s ≤ m)
    (i : Fin r) :
    positions hf h (firstIndex (one_le_len_comp hf h) i) = f i := by
  simp [firstIndex, positions]

/-- The tuple `f` is recovered from `positions hf h` by evaluating at the initial indices. -/
theorem recoverStarts_positions {m r : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ}
    {f : Fin r → ZMod m}
    (hf : f ∈ DisjointArcs.disjointTuples H len r)
    (h : ∀ s ∈ H, 1 ≤ len s ∧ len s ≤ m) :
    recoverStarts (one_le_len_comp hf h) (positions hf h) = f := by
  funext i
  exact positions_firstIndex hf h i

/-- Embedding `U L ↪ ZMod m` for a fixed length profile `L` matching `len ∘ f`. -/
def positionsOfLen {m r : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ} {L : Fin r → ℕ}
    {f : Fin r → ZMod m}
    (hf : f ∈ DisjointArcs.disjointTuples H len r)
    (h : ∀ s ∈ H, 1 ≤ len s ∧ len s ≤ m)
    (hL : ∀ i, len (f i) = L i) :
    U L ↪ ZMod m :=
  (Equiv.sigmaCongrRight (fun i => finCongr (hL i).symm)).toEmbedding.trans (positions hf h)

@[simp]
lemma positionsOfLen_apply {m r : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ} {L : Fin r → ℕ}
    {f : Fin r → ZMod m}
    (hf : f ∈ DisjointArcs.disjointTuples H len r)
    (h : ∀ s ∈ H, 1 ≤ len s ∧ len s ≤ m)
    (hL : ∀ i, len (f i) = L i)
    (u : U L) :
    positionsOfLen hf h hL u = f u.1 + (u.2.val : ZMod m) := rfl

theorem positionsOfLen_step {m r : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ} {L : Fin r → ℕ}
    {f : Fin r → ZMod m}
    (hf : f ∈ DisjointArcs.disjointTuples H len r)
    (h : ∀ s ∈ H, 1 ≤ len s ∧ len s ≤ m)
    (hL : ∀ i, len (f i) = L i)
    (d : D L) :
    positionsOfLen hf h hL (a L d) + 1 = positionsOfLen hf h hL (b L d) := by
  rcases d with ⟨i, k⟩
  simp [positionsOfLen_apply, Nat.cast_add, add_assoc]

theorem positionsOfLen_mem_cyclicArc {m r : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ}
    {L : Fin r → ℕ} {f : Fin r → ZMod m}
    (hf : f ∈ DisjointArcs.disjointTuples H len r)
    (h : ∀ s ∈ H, 1 ≤ len s ∧ len s ≤ m)
    (hL : ∀ i, len (f i) = L i)
    (u : U L) :
    positionsOfLen hf h hL u ∈ DisjointArcs.cyclicArc (f u.1) (len (f u.1)) := by
  rcases u with ⟨i, k⟩
  exact DisjointArcs.mem_cyclicArc.mpr ⟨k.val, by rw [hL i]; exact k.isLt, rfl⟩

/-- Two tuples with the same length profile `L` and the same induced embedding are equal. -/
theorem eq_of_positionsOfLen_eq {m r : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ}
    {L : Fin r → ℕ} {f₁ f₂ : Fin r → ZMod m}
    (hf₁ : f₁ ∈ DisjointArcs.disjointTuples H len r)
    (hf₂ : f₂ ∈ DisjointArcs.disjointTuples H len r)
    (h : ∀ s ∈ H, 1 ≤ len s ∧ len s ≤ m)
    (hL₁ : ∀ i, len (f₁ i) = L i)
    (hL₂ : ∀ i, len (f₂ i) = L i)
    (hEq : positionsOfLen hf₁ h hL₁ = positionsOfLen hf₂ h hL₂) :
    f₁ = f₂ := by
  have hLpos : ∀ i, 1 ≤ L i := fun i => by
    rw [← hL₁ i]
    exact one_le_len_comp hf₁ h i
  funext i
  have hi := congrArg (fun p : U L ↪ ZMod m => p (firstIndex hLpos i)) hEq
  simpa [firstIndex, positionsOfLen_apply] using hi

/-! ## 4. Cardinality bounds for `U` and `D` -/

theorem card_U_eq {r : ℕ} (L : Fin r → ℕ) :
    Fintype.card (U L) = ∑ i : Fin r, L i := by
  simp [U]

theorem card_D_eq {r : ℕ} (L : Fin r → ℕ) :
    Fintype.card (D L) = ∑ i : Fin r, (L i - 1) := by
  simp [D]

/-- If every arc has length at most `q`, then `|U L| ≤ r * q`. -/
theorem card_U_le {r q : ℕ} (L : Fin r → ℕ) (hL : ∀ i, L i ≤ q) :
    Fintype.card (U L) ≤ r * q := by
  calc
    Fintype.card (U L) = ∑ i : Fin r, L i := card_U_eq L
    _ ≤ ∑ _i : Fin r, q := Finset.sum_le_sum (fun i _ => hL i)
    _ = r * q := by simp

/-- If every arc has length at most `q`, then `|D L| ≤ r * q`. -/
theorem card_D_le {r q : ℕ} (L : Fin r → ℕ) (hL : ∀ i, L i ≤ q) :
    Fintype.card (D L) ≤ r * q := by
  calc
    Fintype.card (D L) ≤ Fintype.card (U L) := Fintype.card_le_of_embedding (a L)
    _ ≤ r * q := card_U_le L hL

theorem natCard_U_le {r q : ℕ} (L : Fin r → ℕ) (hL : ∀ i, L i ≤ q) :
    Nat.card (U L) ≤ r * q := by
  rw [Nat.card_eq_fintype_card]
  exact card_U_le L hL

theorem natCard_D_le {r q : ℕ} (L : Fin r → ℕ) (hL : ∀ i, L i ≤ q) :
    Nat.card (D L) ≤ r * q := by
  rw [Nat.card_eq_fintype_card]
  exact card_D_le L hL

/-- Specialization of `card_U_le` to `U (len ∘ f)` when `len ≤ q` on `H`. -/
theorem card_U_comp_le {m r q : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ}
    {f : Fin r → ZMod m} (hf : f ∈ DisjointArcs.disjointTuples H len r)
    (hlen : ∀ s ∈ H, len s ≤ q) :
    Fintype.card (U (len ∘ f)) ≤ r * q :=
  card_U_le (len ∘ f) (fun i => hlen (f i) ((DisjointArcs.mem_disjointTuples.mp hf).1 i))

/-- Specialization of `card_D_le` to `D (len ∘ f)` when `len ≤ q` on `H`. -/
theorem card_D_comp_le {m r q : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ}
    {f : Fin r → ZMod m} (hf : f ∈ DisjointArcs.disjointTuples H len r)
    (hlen : ∀ s ∈ H, len s ≤ q) :
    Fintype.card (D (len ∘ f)) ≤ r * q :=
  card_D_le (len ∘ f) (fun i => hlen (f i) ((DisjointArcs.mem_disjointTuples.mp hf).1 i))

theorem natCard_U_comp_le {m r q : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ}
    {f : Fin r → ZMod m} (hf : f ∈ DisjointArcs.disjointTuples H len r)
    (hlen : ∀ s ∈ H, len s ≤ q) :
    Nat.card (U (len ∘ f)) ≤ r * q := by
  rw [Nat.card_eq_fintype_card]
  exact card_U_comp_le hf hlen

theorem natCard_D_comp_le {m r q : ℕ} {H : Finset (ZMod m)} {len : ZMod m → ℕ}
    {f : Fin r → ZMod m} (hf : f ∈ DisjointArcs.disjointTuples H len r)
    (hlen : ∀ s ∈ H, len s ≤ q) :
    Nat.card (D (len ∘ f)) ≤ r * q := by
  rw [Nat.card_eq_fintype_card]
  exact card_D_comp_le hf hlen

end ArcPacking

#print axioms ArcPacking.a
#print axioms ArcPacking.b
#print axioms ArcPacking.positions
#print axioms ArcPacking.positions_step
#print axioms ArcPacking.positions_mem_cyclicArc
#print axioms ArcPacking.positions_firstIndex
#print axioms ArcPacking.recoverStarts_positions
#print axioms ArcPacking.positionsOfLen
#print axioms ArcPacking.positionsOfLen_step
#print axioms ArcPacking.positionsOfLen_mem_cyclicArc
#print axioms ArcPacking.eq_of_positionsOfLen_eq
#print axioms ArcPacking.card_U_le
#print axioms ArcPacking.card_D_le
#print axioms ArcPacking.card_U_comp_le
#print axioms ArcPacking.card_D_comp_le
