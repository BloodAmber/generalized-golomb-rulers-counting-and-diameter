import Std

/-!
  Exact product counting for permutations and gap words with adjacency
  constraints `a + b ≥ T` (Part III, Section 1 and Theorem 6 of `superlinear.md`).

  Pure Lean 4 (Init/Std only), no `sorry`, no `axiom`, no `native_decide`.
-/

namespace Adjacency

abbrev Item := Nat × Nat

/-! ## 1. Adjacency predicate and basic list helpers -/

/-- Adjacent pairs in a weight list all sum to at least `T`. -/
def AdjOk (T : Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a + b ≥ T ∧ AdjOk T (b :: rest)

/-- Boolean decision procedure for `AdjOk`. -/
def adjOkB (T : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a + b ≥ T) && adjOkB T (b :: rest)

theorem adjOkB_eq_true_iff (T : Nat) : ∀ l : List Nat, adjOkB T l = true ↔ AdjOk T l
  | [] => by simp [adjOkB, AdjOk]
  | [_] => by simp [adjOkB, AdjOk]
  | a :: b :: rest => by
    simp [adjOkB, AdjOk, adjOkB_eq_true_iff T (b :: rest)]

/-- Labelled adjacency predicate. -/
def AdjOkItem (T : Nat) (l : List Item) : Prop :=
  AdjOk T (l.map Prod.fst)

def adjOkItemB (T : Nat) (l : List Item) : Bool :=
  adjOkB T (l.map Prod.fst)

theorem adjOkItemB_eq_true_iff (T : Nat) (l : List Item) :
    adjOkItemB T l = true ↔ AdjOkItem T l :=
  adjOkB_eq_true_iff T (l.map Prod.fst)

/-- Incompatible predicate for inserting a weight `w`. -/
def isBad (T : Nat) (w : Nat) (y : Item) : Bool :=
  decide (w + y.1 < T)

/-- No two adjacent elements satisfy `p`. -/
def NoAdjBad (p : α → Bool) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => ¬ (p a = true ∧ p b = true) ∧ NoAdjBad p (b :: rest)

theorem two_mul_countP_le_length_succ (p : α → Bool) :
    ∀ l : List α, NoAdjBad p l → 2 * l.countP p ≤ l.length + 1
  | [], _ => by simp
  | [a], _ => by
    cases h : p a <;> simp [h]
  | a :: b :: rest, h => by
    obtain ⟨hab, hrest⟩ := h
    cases ha : p a
    · have ih := two_mul_countP_le_length_succ p (b :: rest) hrest
      simp only [List.countP_cons, ha, Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih ⊢
      omega
    · have hb : p b = false := by
        cases hb' : p b
        · rfl
        · exact False.elim (hab ⟨ha, hb'⟩)
      have hrest' : NoAdjBad p rest := by
        cases rest with
        | nil => trivial
        | cons c cs => exact hrest.2
      have ih := two_mul_countP_le_length_succ p rest hrest'
      simp only [List.countP_cons, ha, hb, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega

/-- Product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | a :: as => a * listProd as

theorem listProd_append (l₁ l₂ : List Nat) :
    listProd (l₁ ++ l₂) = listProd l₁ * listProd l₂ := by
  induction l₁ with
  | nil => simp [listProd]
  | cons a as ih => simp [listProd, ih, Nat.mul_assoc]

theorem listProd_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) :
    listProd l₁ = listProd l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [listProd, ih]
  | swap x y l =>
    simp only [listProd]
    rw [← Nat.mul_assoc, Nat.mul_comm y x, Nat.mul_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem nodup_append_of_disjoint {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ a ∈ l₁, a ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h₂
  | cons a as ih =>
    rw [List.nodup_cons] at h₁
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h₁.2 (fun b hb => hdisj b (by simp [hb]))⟩
    rw [List.mem_append]
    rintro (ha | ha)
    · exact h₁.1 ha
    · exact hdisj a (by simp) ha

theorem nodup_map_of_inj {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hinj h.2⟩
    rw [List.mem_map]
    rintro ⟨b, hb, hfab⟩
    have := hinj b a hfab
    subst this
    exact h.1 hb

theorem length_flatMap_const (f : α → List β) (k : Nat) :
    ∀ l : List α, (∀ a ∈ l, (f a).length = k) → (l.flatMap f).length = l.length * k
  | [], _ => by simp
  | a :: as, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a (by simp), length_flatMap_const f k as (fun b hb => h b (by simp [hb]))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem nodup_flatMap_of_disjoint {f : α → List β} :
    ∀ {l : List α}, l.Nodup →
      (∀ a ∈ l, (f a).Nodup) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ z, z ∈ f a → z ∉ f b) →
      (l.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: as, hnd, hf, hdisj => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    refine nodup_append_of_disjoint (hf a (by simp)) ?_ ?_
    · exact nodup_flatMap_of_disjoint hnd.2
        (fun b hb => hf b (by simp [hb]))
        (fun b hb c hc hne z hz => hdisj b (by simp [hb]) c (by simp [hc]) hne z hz)
    · intro z hza hzas
      rw [List.mem_flatMap] at hzas
      obtain ⟨b, hb, hzb⟩ := hzas
      have hne : a ≠ b := fun h => hnd.1 (h ▸ hb)
      exact hdisj a (by simp) b (by simp [hb]) hne z hza hzb

/-! ## 2. All insertions and valid insertions -/

/-- All ways to insert `x` into `l`. -/
def insertAll (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

theorem mem_insertAll_iff {x : α} :
    ∀ {l p : List α}, p ∈ insertAll x l ↔ ∃ l₁ l₂, l = l₁ ++ l₂ ∧ p = l₁ ++ x :: l₂
  | [], p => by
    simp only [insertAll, List.mem_singleton]
    constructor
    · intro hp
      exact ⟨[], [], rfl, hp⟩
    · rintro ⟨l₁, l₂, hl, hp⟩
      cases l₁ with
      | nil =>
        cases l₂ with
        | nil => simpa using hp
        | cons _ _ => simp at hl
      | cons _ _ => simp at hl
  | y :: ys, p => by
    simp only [insertAll, List.mem_cons, List.mem_map, mem_insertAll_iff]
    constructor
    · rintro (rfl | ⟨q, ⟨l₁, l₂, hys, rfl⟩, rfl⟩)
      · exact ⟨[], y :: ys, rfl, rfl⟩
      · exact ⟨y :: l₁, l₂, by simp [hys], rfl⟩
    · rintro ⟨l₁, l₂, hl, hp⟩
      cases l₁ with
      | nil =>
        simp only [List.nil_append] at hl hp
        left; exact hp.trans (by rw [hl])
      | cons z zs =>
        simp only [List.cons_append, List.cons.injEq] at hl
        rcases hl with ⟨rfl, rfl⟩
        right
        exact ⟨zs ++ x :: l₂, ⟨zs, l₂, rfl, rfl⟩, by simpa using hp.symm⟩

theorem perm_of_mem_insertAll {x : α} {l p : List α} (hp : p ∈ insertAll x l) :
    p.Perm (x :: l) := by
  rw [mem_insertAll_iff] at hp
  rcases hp with ⟨l₁, l₂, rfl, rfl⟩
  exact List.perm_middle

theorem erase_of_mem_insertAll [BEq α] [LawfulBEq α] {x : α} {l p : List α}
    (hx : x ∉ l) (hp : p ∈ insertAll x l) : p.erase x = l := by
  rw [mem_insertAll_iff] at hp
  rcases hp with ⟨l₁, l₂, rfl, rfl⟩
  induction l₁ with
  | nil => simp
  | cons y ys ih =>
    have hxy : y ≠ x := fun h => hx (by simp [h])
    have hbeq : (y == x) = false := beq_false_of_ne hxy
    simp only [List.cons_append, List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
    congr 1
    exact ih (fun h => hx (by simp [h]))

theorem mem_insertAll_erase [BEq α] [LawfulBEq α] {x : α} :
    ∀ {p : List α}, x ∈ p → p ∈ insertAll x (p.erase x)
  | [], hx => by simp at hx
  | y :: ys, hx => by
    by_cases hxy : y = x
    · subst hxy
      simp only [List.erase_cons_head]
      exact mem_insertAll_iff.mpr ⟨[], ys, rfl, rfl⟩
    · have hbeq : (y == x) = false := beq_false_of_ne hxy
      have hx' : x ∈ ys := by
        simp only [List.mem_cons] at hx
        exact hx.resolve_left (Ne.symm hxy)
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, insertAll, List.mem_cons]
      right
      exact List.mem_map.mpr ⟨ys, mem_insertAll_erase hx', rfl⟩

theorem nodup_insertAll {x : α} :
    ∀ {l : List α}, x ∉ l → (insertAll x l).Nodup
  | [], _ => by simp [insertAll]
  | y :: ys, hx => by
    have hxy : x ≠ y := fun h => hx (by simp [h])
    have hxys : x ∉ ys := fun h => hx (by simp [h])
    simp only [insertAll, List.nodup_cons, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, _, hq⟩
      exact hxy (List.cons.inj hq).1.symm
    · exact nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) (nodup_insertAll hxys)

/-- All ways to insert `x` into `l` preserving `AdjOkItem T`. -/
def validInsertions (T : Nat) (x : Item) (l : List Item) : List (List Item) :=
  (insertAll x l).filter (adjOkItemB T)

theorem mem_validInsertions_iff (T : Nat) (x : Item) (l p : List Item) :
    p ∈ validInsertions T x l ↔ p ∈ insertAll x l ∧ AdjOkItem T p := by
  simp [validInsertions, adjOkItemB_eq_true_iff]

theorem nodup_validInsertions (T : Nat) {x : Item} {l : List Item} (hx : x ∉ l) :
    (validInsertions T x l).Nodup :=
  (nodup_insertAll hx).filter _

/-- Key counting lemma: inserting `x` into an `AdjOk` list `l` with no two
    adjacent bad elements has exactly `l.length + 1 - 2 * badCount` valid slots. -/
theorem length_validInsertions (T : Nat) (x : Item) :
    ∀ (l : List Item), AdjOkItem T l → NoAdjBad (isBad T x.1) l →
      (validInsertions T x l).length = l.length + 1 - 2 * l.countP (isBad T x.1)
  | [], _, _ => by
    simp [validInsertions, insertAll, adjOkItemB, adjOkB]
  | [y], _, _ => by
    simp only [validInsertions, insertAll, List.filter_cons, List.filter_nil,
      adjOkItemB, List.map, adjOkB, Bool.and_true, List.countP_cons, List.countP_nil,
      isBad, List.length_singleton]
    by_cases h : x.1 + y.1 ≥ T
    · have h1 : decide (x.1 + y.1 ≥ T) = true := decide_eq_true h
      have h2 : decide (y.1 + x.1 ≥ T) = true := decide_eq_true (by omega)
      have h3 : decide (x.1 + y.1 < T) = false := decide_eq_false (by omega)
      simp [h1, h2, h3]
    · have h1 : decide (x.1 + y.1 ≥ T) = false := decide_eq_false h
      have h2 : decide (y.1 + x.1 ≥ T) = false := decide_eq_false (by omega)
      have h3 : decide (x.1 + y.1 < T) = true := decide_eq_true (by omega)
      simp [h1, h2, h3]
  | y :: z :: zs, hAdj, hNoBad => by
    have hyz : y.1 + z.1 ≥ T := hAdj.1
    have hAdj' : AdjOkItem T (z :: zs) := hAdj.2
    have hAdj'' : AdjOkItem T zs := by
      cases zs with
      | nil => trivial
      | cons _ _ => exact hAdj'.2
    have hNoBad' : NoAdjBad (isBad T x.1) (z :: zs) := hNoBad.2
    have ih := length_validInsertions T x (z :: zs) hAdj' hNoBad'
    have hbound := two_mul_countP_le_length_succ (isBad T x.1) (z :: zs) hNoBad'
    -- Compare the tails of `validInsertions T x (y :: z :: zs)` and `validInsertions T x (z :: zs)`
    have htail :
        (((insertAll x zs).map ((y :: ·) ∘ (z :: ·))) |>.filter (adjOkItemB T)).length =
        (((insertAll x zs).map (z :: ·)) |>.filter (adjOkItemB T)).length := by
      rw [← List.map_map, List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro q hq
      rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
      simp only [Function.comp, adjOkItemB, List.map, adjOkB]
      have hyzb : decide (y.1 + z.1 ≥ T) = true := decide_eq_true hyz
      simp [hyzb]
    have hAdjB' : adjOkItemB T (z :: zs) = true := (adjOkItemB_eq_true_iff T (z :: zs)).mpr hAdj'
    have hAdjB : adjOkItemB T (y :: z :: zs) = true := (adjOkItemB_eq_true_iff T (y :: z :: zs)).mpr hAdj
    have hsplit1 :
        (validInsertions T x (z :: zs)).length =
        (if x.1 + z.1 ≥ T then 1 else 0) +
        (((insertAll x zs).map (z :: ·)).filter (adjOkItemB T)).length := by
      simp only [validInsertions, insertAll, List.filter_cons]
      have hcond : adjOkItemB T (x :: z :: zs) = decide (x.1 + z.1 ≥ T) := by
        simp only [adjOkItemB, List.map, adjOkB]
        have : adjOkB T (z.1 :: zs.map Prod.fst) = true := hAdjB'
        simp [this]
      rw [hcond]
      by_cases hxz : x.1 + z.1 ≥ T <;> simp [hxz, Nat.add_comm]
    have hsplit2 :
        (validInsertions T x (y :: z :: zs)).length =
        (if x.1 + y.1 ≥ T then 1 else 0) +
        (if y.1 + x.1 ≥ T ∧ x.1 + z.1 ≥ T then 1 else 0) +
        (((insertAll x zs).map (z :: ·)).filter (adjOkItemB T)).length := by
      simp only [validInsertions, insertAll, List.map_cons, List.filter_cons]
      have hcond1 : adjOkItemB T (x :: y :: z :: zs) = decide (x.1 + y.1 ≥ T) := by
        simp only [adjOkItemB, List.map, adjOkB]
        have hyzb : decide (y.1 + z.1 ≥ T) = true := decide_eq_true hyz
        have hzs : adjOkB T (z.1 :: zs.map Prod.fst) = true := hAdjB'
        simp [hyzb, hzs]
      have hcond2 : adjOkItemB T (y :: x :: z :: zs) =
          (decide (y.1 + x.1 ≥ T) && decide (x.1 + z.1 ≥ T)) := by
        simp only [adjOkItemB, List.map, adjOkB]
        have : adjOkB T (z.1 :: zs.map Prod.fst) = true := hAdjB'
        simp [this]
      rw [hcond1, hcond2]
      by_cases hxy : x.1 + y.1 ≥ T <;> by_cases hxz : x.1 + z.1 ≥ T
      · have hyx : y.1 + x.1 ≥ T := by omega
        simp [hxy, hyx, hxz, htail]; omega
      · have hyx : y.1 + x.1 ≥ T := by omega
        simp [hxy, hyx, hxz, htail]; omega
      · have hyx : ¬ (y.1 + x.1 ≥ T) := by omega
        simp [hxy, hyx, hxz, htail]
      · have hyx : ¬ (y.1 + x.1 ≥ T) := by omega
        simp [hxy, hyx, hxz, htail]
    by_cases hxy : x.1 + y.1 ≥ T
    · have hby : isBad T x.1 y = false := decide_eq_false (by omega)
      have hyx : y.1 + x.1 ≥ T := by omega
      simp only [List.countP_cons, hby, Bool.false_eq_true, ↓reduceIte, List.length_cons] at *
      by_cases hxz : x.1 + z.1 ≥ T <;> simp only [hxy, hyx, hxz, and_self, and_false, ↓reduceIte] at hsplit1 hsplit2 <;> omega
    · have hby : isBad T x.1 y = true := decide_eq_true (by omega)
      have hbz : isBad T x.1 z = false := by
        cases h : isBad T x.1 z
        · rfl
        · exact False.elim (hNoBad.1 ⟨hby, h⟩)
      have hxz : x.1 + z.1 ≥ T := by
        simp only [isBad, decide_eq_false_iff_not] at hbz
        omega
      have hyx : ¬ (y.1 + x.1 ≥ T) := by omega
      simp only [List.countP_cons, hby, ↓reduceIte, List.length_cons] at *
      simp only [hxy, hyx, hxz, false_and, ↓reduceIte] at hsplit1 hsplit2
      omega

/-! ## 3. Valid insertion orders and `buildValid` -/

/-- `ValidOrder T order` means that at each step `x :: xs` (where `x` is inserted
    after all elements of `xs`), compatibility with `x` coincides with being high (`2 * y.1 ≥ T`). -/
def ValidOrder (T : Nat) : List Item → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x.1 + y.1 ≥ T ↔ 2 * y.1 ≥ T) ∧ ValidOrder T xs

/-- Iterated valid insertion following `order` (tail inserted first, head inserted last). -/
def buildValid (T : Nat) : List Item → List (List Item)
  | [] => [[]]
  | x :: xs => (buildValid T xs).flatMap (validInsertions T x)

/-- Product of valid-slot counts along `order`. -/
def orderProduct (T : Nat) : List Item → Nat
  | [] => 1
  | x :: xs => (xs.length + 1 - 2 * xs.countP (isBad T x.1)) * orderProduct T xs

theorem noAdjBad_of_adjOkItem (T : Nat) (x : Item) :
    ∀ {l : List Item}, AdjOkItem T l →
      (∀ y ∈ l, x.1 + y.1 < T → 2 * y.1 < T) →
      NoAdjBad (isBad T x.1) l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: rest, hAdj, hlow => by
    refine ⟨?_, noAdjBad_of_adjOkItem T x hAdj.2 (fun y hy => hlow y (by simp [hy]))⟩
    rintro ⟨ha, hb⟩
    simp only [isBad, decide_eq_true_eq] at ha hb
    have ha' := hlow a (by simp) ha
    have hb' := hlow b (by simp) hb
    have hab : a.1 + b.1 ≥ T := hAdj.1
    omega

theorem adjOkItem_erase (T : Nat) (x : Item) :
    ∀ {p : List Item}, p.Nodup → AdjOkItem T p →
      (∀ y ∈ p, y ≠ x → x.1 + y.1 ≥ T → 2 * y.1 ≥ T) →
      AdjOkItem T (p.erase x)
  | [], _, _, _ => trivial
  | [a], _, _, _ => by
    by_cases h : a = x
    · subst h; simp [AdjOkItem, AdjOk]
    · have hbeq : (a == x) = false := beq_false_of_ne h
      simp [List.erase_cons, hbeq, AdjOkItem, AdjOk]
  | a :: b :: rest, hnd, hAdj, hhigh => by
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      simpa [List.erase_cons_head] using hAdj.2
    · have hba : (a == x) = false := beq_false_of_ne hax
      by_cases hbx : b = x
      · subst hbx
        simp only [List.erase_cons, hba, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        cases rest with
        | nil => trivial
        | cons c cs =>
          have hcx : c ≠ b := by
            rw [List.nodup_cons] at hnd
            intro h; subst h; exact hnd.2.1 (by simp)
          have hab : a.1 + b.1 ≥ T := hAdj.1
          have hbc : b.1 + c.1 ≥ T := hAdj.2.1
          have ha2 : 2 * a.1 ≥ T := hhigh a (by simp) hax (by omega)
          have hc2 : 2 * c.1 ≥ T := hhigh c (by simp) hcx hbc
          exact ⟨by omega, hAdj.2.2⟩
      · have hbb : (b == x) = false := beq_false_of_ne hbx
        have ih := adjOkItem_erase T x hnd.2 hAdj.2 (fun y hy => hhigh y (by simp [hy]))
        simp only [List.erase_cons, hba, hbb, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        exact ⟨hAdj.1, ih⟩

theorem mem_buildValid_sound (T : Nat) :
    ∀ {order p : List Item}, p ∈ buildValid T order → p.Perm order ∧ AdjOkItem T p
  | [], p, hp => by
    simp only [buildValid, List.mem_singleton] at hp
    subst hp
    exact ⟨List.Perm.refl [], trivial⟩
  | x :: xs, p, hp => by
    simp only [buildValid, List.mem_flatMap, mem_validInsertions_iff] at hp
    rcases hp with ⟨l, hl, hpins, hAdj⟩
    have ⟨hlperm, _⟩ := mem_buildValid_sound T hl
    exact ⟨(perm_of_mem_insertAll hpins).trans (hlperm.cons x), hAdj⟩

theorem perm_cons_erase_beq [BEq α] [LawfulBEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → (x :: l.erase x).Perm l
  | [], hx => by simp at hx
  | y :: ys, hx => by
    by_cases hxy : y = x
    · subst hxy; simp [List.erase_cons_head]
    · have hbeq : (y == x) = false := beq_false_of_ne hxy
      have hx' : x ∈ ys := by
        simp only [List.mem_cons] at hx
        exact hx.resolve_left (Ne.symm hxy)
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact (List.Perm.swap y x _).trans ((perm_cons_erase_beq hx').cons y)

theorem mem_buildValid_iff (T : Nat) :
    ∀ {order : List Item}, order.Nodup → ValidOrder T order →
      ∀ p, p ∈ buildValid T order ↔ p.Perm order ∧ AdjOkItem T p
  | [], _, _, p => by
    simp only [buildValid, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨List.Perm.refl [], trivial⟩
    · rintro ⟨hperm, _⟩; exact (List.Perm.nil_eq hperm.symm).symm
  | x :: xs, hnd, hvo, p => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hrel, hvo'⟩ := hvo
    constructor
    · exact mem_buildValid_sound T
    · rintro ⟨hperm, hAdj⟩
      have hxp : x ∈ p := hperm.mem_iff.mpr (by simp)
      have hpnd : p.Nodup := (List.Perm.nodup_iff hperm).mpr (List.nodup_cons.mpr hnd)
      have hperm_erase : (p.erase x).Perm xs := by
        have h1 : (x :: p.erase x).Perm p := perm_cons_erase_beq hxp
        exact (List.perm_cons x).mp (h1.trans hperm)
      have hAdj_erase : AdjOkItem T (p.erase x) := by
        refine adjOkItem_erase T x hpnd hAdj ?_
        intro y hyp hyx hxy
        have hyxs : y ∈ xs := by
          have hy' := hperm.mem_iff.mp hyp
          simp only [List.mem_cons] at hy'
          exact hy'.resolve_left hyx
        exact (hrel y hyxs).mp hxy
      have hmem_xs : p.erase x ∈ buildValid T xs :=
        (mem_buildValid_iff T hnd.2 hvo' (p.erase x)).mpr ⟨hperm_erase, hAdj_erase⟩
      simp only [buildValid, List.mem_flatMap, mem_validInsertions_iff]
      exact ⟨p.erase x, hmem_xs, mem_insertAll_erase hxp, hAdj⟩

theorem nodup_buildValid (T : Nat) :
    ∀ {order : List Item}, order.Nodup → (buildValid T order).Nodup
  | [], _ => by simp [buildValid]
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [buildValid]
    refine nodup_flatMap_of_disjoint (nodup_buildValid T hnd.2) ?_ ?_
    · intro l hl
      have hlperm := (mem_buildValid_sound T hl).1
      have hxl : x ∉ l := fun h => hnd.1 (hlperm.mem_iff.mp h)
      exact nodup_validInsertions T hxl
    · intro l₁ hl₁ l₂ hl₂ hne p hp₁ hp₂
      have hxl₁ : x ∉ l₁ := fun h => hnd.1 ((mem_buildValid_sound T hl₁).1.mem_iff.mp h)
      have hxl₂ : x ∉ l₂ := fun h => hnd.1 ((mem_buildValid_sound T hl₂).1.mem_iff.mp h)
      have he₁ := erase_of_mem_insertAll hxl₁ ((mem_validInsertions_iff T x l₁ p).mp hp₁).1
      have he₂ := erase_of_mem_insertAll hxl₂ ((mem_validInsertions_iff T x l₂ p).mp hp₂).1
      exact hne (he₁.symm.trans he₂)

theorem length_buildValid (T : Nat) :
    ∀ {order : List Item}, ValidOrder T order →
      (buildValid T order).length = orderProduct T order
  | [], _ => rfl
  | x :: xs, hvo => by
    obtain ⟨hrel, hvo'⟩ := hvo
    simp only [buildValid, orderProduct]
    rw [length_flatMap_const (validInsertions T x)
        (xs.length + 1 - 2 * xs.countP (isBad T x.1))]
    · rw [length_buildValid T hvo', Nat.mul_comm]
    · intro l hl
      have ⟨hlperm, hlAdj⟩ := mem_buildValid_sound T hl
      have hNoBad : NoAdjBad (isBad T x.1) l := by
        refine noAdjBad_of_adjOkItem T x hlAdj ?_
        intro y hyl hxy
        have hyxs : y ∈ xs := hlperm.mem_iff.mp hyl
        have hiff := hrel y hyxs
        omega
      rw [length_validInsertions T x l hlAdj hNoBad, hlperm.length_eq, hlperm.countP_eq]

/-! ## 4. Merge order from sorted weights and the exact product formula -/

/-- Number of elements `u` in `ws` compatible with `w` (`u + w ≥ T`). -/
def compatCount (T : Nat) (ws : List Nat) (w : Nat) : Nat :=
  ws.countP (fun u => decide (u + w ≥ T))

/-- Factor `R_j - (j + 1) + 2 - 1_{2 w_j ≥ T}` for 0-based index `j` and weight `w`. -/
def adjFactor (T : Nat) (ws : List Nat) (j : Nat) (w : Nat) : Nat :=
  compatCount T ws w + 2 - (j + 1) - (if 2 * w ≥ T then 1 else 0)

/-- Exact product `∏_{j=0}^{m-1} (R_j - (j+1) + 2 - 1_{2 w_j ≥ T})`. -/
def adjProduct (T : Nat) (ws : List Nat) : Nat :=
  listProd (ws.zipIdx.map (fun x => adjFactor T ws x.2 x.1))

/-- Merge decreasing low items `ls` and increasing high items `hs` into a `ValidOrder`. -/
def mergeOrder (T : Nat) : List Item → List Item → List Item
  | [], hs => hs
  | ls, [] => ls
  | l :: ls, h :: hs =>
    if l.1 + h.1 ≥ T then
      l :: mergeOrder T ls (h :: hs)
    else
      h :: mergeOrder T (l :: ls) hs
termination_by ls hs => ls.length + hs.length

/-- Construct the valid insertion order from a weight list `ws`. -/
def mkOrder (T : Nat) (ws : List Nat) : List Item :=
  let items := ws.zipIdx
  let lows := items.filter (fun x => decide (2 * x.1 < T))
  let highs := items.filter (fun x => decide (2 * x.1 ≥ T))
  mergeOrder T lows.reverse highs

theorem mergeOrder_perm (T : Nat) :
    ∀ (ls hs : List Item), (mergeOrder T ls hs).Perm (ls ++ hs)
  | [], hs => by simp [mergeOrder]
  | l :: ls, [] => by simp [mergeOrder]
  | l :: ls, h :: hs => by
    rw [mergeOrder]
    split
    · exact (mergeOrder_perm T ls (h :: hs)).cons l
    · have ih := mergeOrder_perm T (l :: ls) hs
      have h1 : (h :: mergeOrder T (l :: ls) hs).Perm (h :: ((l :: ls) ++ hs)) := ih.cons h
      have h2 : (h :: ((l :: ls) ++ hs)).Perm ((l :: ls) ++ h :: hs) := List.perm_middle.symm
      exact h1.trans h2
termination_by ls hs => ls.length + hs.length

theorem mkOrder_perm (T : Nat) (ws : List Nat) :
    (mkOrder T ws).Perm ws.zipIdx := by
  unfold mkOrder
  have h1 := mergeOrder_perm T
    ((ws.zipIdx.filter (fun x => decide (2 * x.1 < T))).reverse)
    (ws.zipIdx.filter (fun x => decide (2 * x.1 ≥ T)))
  have hrev :
      ((ws.zipIdx.filter (fun x => decide (2 * x.1 < T))).reverse ++
        ws.zipIdx.filter (fun x => decide (2 * x.1 ≥ T))).Perm
      (ws.zipIdx.filter (fun x => decide (2 * x.1 < T)) ++
        ws.zipIdx.filter (fun x => decide (2 * x.1 ≥ T))) :=
    List.Perm.append_right _ (List.reverse_perm _)
  have hpart : ∀ (l : List Item),
      (l.filter (fun x => decide (2 * x.1 < T)) ++
        l.filter (fun x => decide (2 * x.1 ≥ T))).Perm l := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      by_cases h : 2 * a.1 < T
      · have h1 : decide (2 * a.1 < T) = true := decide_eq_true h
        have h2 : decide (2 * a.1 ≥ T) = false := decide_eq_false (by omega)
        simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.cons_append]
        exact ih.cons a
      · have h1 : decide (2 * a.1 < T) = false := decide_eq_false h
        have h2 : decide (2 * a.1 ≥ T) = true := decide_eq_true (by omega)
        simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact List.perm_middle.trans (ih.cons a)
  exact h1.trans (hrev.trans (hpart ws.zipIdx))

theorem validOrder_mergeOrder (T : Nat) :
    ∀ (ls hs : List Item),
      (∀ x ∈ ls, 2 * x.1 < T) →
      (∀ y ∈ hs, 2 * y.1 ≥ T) →
      ls.Pairwise (fun a b => a.1 ≥ b.1) →
      hs.Pairwise (fun a b => a.1 ≤ b.1) →
      ValidOrder T (mergeOrder T ls hs)
  | [], hs, _, hhigh, _, hhs_inc => by
    clear hhs_inc
    simp only [mergeOrder]
    induction hs with
    | nil => trivial
    | cons h hs' ih =>
      refine ⟨?_, ih (fun y hy => hhigh y (by simp [hy]))⟩
      intro y hy
      have hh := hhigh h (by simp)
      have hy' := hhigh y (by simp [hy])
      omega
  | l :: ls, [], hlow, _, hls_dec, _ => by
    clear hls_dec
    simp only [mergeOrder]
    induction ls generalizing l with
    | nil => exact ⟨fun _ hy => by simp at hy, trivial⟩
    | cons l' ls' ih =>
      refine ⟨?_, ih l' (fun x hx => hlow x (by simp [hx]))⟩
      intro y hy
      have hl := hlow l (by simp)
      have hy' := hlow y (by simp [hy])
      omega
  | l :: ls, h :: hs, hlow, hhigh, hls_dec, hhs_inc => by
    rw [mergeOrder]
    rw [List.pairwise_cons] at hls_dec hhs_inc
    split
    · rename_i hlh
      refine ⟨?_, validOrder_mergeOrder T ls (h :: hs)
        (fun x hx => hlow x (by simp [hx])) hhigh hls_dec.2
        (List.pairwise_cons.mpr hhs_inc)⟩
      intro y hy
      have hy' := (mergeOrder_perm T ls (h :: hs)).mem_iff.mp hy
      rw [List.mem_append] at hy'
      rcases hy' with hyls | hyhs
      · have hl := hlow l (by simp)
        have hy2 := hlow y (by simp [hyls])
        omega
      · have hy2 := hhigh y hyhs
        have hge : h.1 ≤ y.1 := by
          simp only [List.mem_cons] at hyhs
          rcases hyhs with rfl | hyhs'
          · exact Nat.le_refl _
          · exact hhs_inc.1 y hyhs'
        omega
    · rename_i hlh
      refine ⟨?_, validOrder_mergeOrder T (l :: ls) hs
        hlow (fun y hy => hhigh y (by simp [hy]))
        (List.pairwise_cons.mpr hls_dec) hhs_inc.2⟩
      intro y hy
      have hy' := (mergeOrder_perm T (l :: ls) hs).mem_iff.mp hy
      rw [List.mem_append] at hy'
      rcases hy' with hyls | hyhs
      · have hy2 := hlow y hyls
        have hle : y.1 ≤ l.1 := by
          simp only [List.mem_cons] at hyls
          rcases hyls with rfl | hyls'
          · exact Nat.le_refl _
          · exact hls_dec.1 y hyls'
        omega
      · have hh := hhigh h (by simp)
        have hy2 := hhigh y (by simp [hyhs])
        omega
termination_by ls hs => ls.length + hs.length

/-- Pointwise factor identity along `mergeOrder`: every step's insertion factor
    equals `adjFactor T ws x.2 x.1`. -/
theorem orderProduct_mergeOrder (T : Nat) (ws : List Nat) :
    ∀ (ls hs : List Item),
      (∀ x ∈ ls, 2 * x.1 < T) →
      (∀ y ∈ hs, 2 * y.1 ≥ T) →
      ls.Pairwise (fun a b => a.1 ≥ b.1) →
      hs.Pairwise (fun a b => a.1 ≤ b.1) →
      (ls.map Prod.snd = (List.range ls.length).reverse) →
      (∀ (i : Nat) (hi : i < hs.length), hs[i].2 + hs.length = ws.length + i) →
      (∀ x ∈ ls, compatCount T ws x.1 = hs.countP (fun y => decide (y.1 + x.1 ≥ T))) →
      (∀ y ∈ hs, ws.countP (fun u => decide (u + y.1 < T)) = ls.countP (fun x => decide (x.1 + y.1 < T))) →
      orderProduct T (mergeOrder T ls hs) =
        listProd ((mergeOrder T ls hs).map (fun x => adjFactor T ws x.2 x.1)) := by
  intro ls hs
  induction hlen : ls.length + hs.length generalizing ls hs with
  | zero =>
    intro _ _ _ _ _ _ _ _
    cases ls <;> cases hs <;> simp [mergeOrder, orderProduct, listProd] at hlen ⊢
  | succ n ih =>
    intro hlow hhigh hls_dec hhs_inc hls_idx hhs_idx hcompatL hincompatH
    cases ls with
    | nil =>
      cases hs with
      | nil => simp at hlen
      | cons h hs' =>
        simp only [mergeOrder, orderProduct, List.map_cons, listProd]
        have hbad0 : hs'.countP (isBad T h.1) = 0 := by
          rw [List.countP_eq_zero]
          intro y hy
          have hh := hhigh h (by simp)
          have hy' := hhigh y (by simp [hy])
          simp only [isBad, decide_eq_true_eq]
          omega
        have hin0 : ws.countP (fun u => decide (u + h.1 < T)) = 0 := by
          simpa using hincompatH h (by simp)
        have hR : compatCount T ws h.1 = ws.length := by
          have hsum := List.length_eq_countP_add_countP (l := ws) (p := fun u => decide (u + h.1 ≥ T))
          have hneg : ws.countP (fun u => decide (¬ decide (u + h.1 ≥ T) = true)) =
              ws.countP (fun u => decide (u + h.1 < T)) := by
            congr 1; funext u; by_cases hu : u + h.1 ≥ T
            · simp [hu, decide_eq_false (show ¬ (u + h.1 < T) by omega)]
            · simp [hu, decide_eq_true (show u + h.1 < T by omega)]
          unfold compatCount
          omega
        have hh2 : 2 * h.1 ≥ T := hhigh h (by simp)
        have hidx0 : h.2 + (hs'.length + 1) = ws.length := by
          have := hhs_idx 0 (by simp)
          simpa using this
        have hfac : hs'.length + 1 - 2 * hs'.countP (isBad T h.1) = adjFactor T ws h.2 h.1 := by
          rw [hbad0]
          unfold adjFactor
          simp only [hh2, ↓reduceIte]
          omega
        rw [hfac]
        congr 1
        have hmo : mergeOrder T [] hs' = hs' := by simp [mergeOrder]
        rw [← hmo]
        exact ih [] hs' (by simp at hlen ⊢; omega)
          (fun _ hx => by simp at hx)
          (fun y hy => hhigh y (by simp [hy]))
          List.Pairwise.nil
          (List.pairwise_cons.mp hhs_inc).2
          (by simp)
          (fun i hi => by
            have := hhs_idx (i + 1) (by simp; omega)
            simp at this; omega)
          (fun _ hx => by simp at hx)
          (fun y hy => hincompatH y (by simp [hy]))
    | cons l ls' =>
      cases hs with
      | nil =>
        simp only [mergeOrder, orderProduct, List.map_cons, listProd]
        have hbadAll : ls'.countP (isBad T l.1) = ls'.length := by
          rw [List.countP_eq_length]
          intro x hx
          have hl := hlow l (by simp)
          have hx' := hlow x (by simp [hx])
          simp only [isBad, decide_eq_true_eq]
          omega
        have hR0 : compatCount T ws l.1 = 0 := by
          simpa using hcompatL l (by simp)
        have hl2 : ¬ (2 * l.1 ≥ T) := by
          have := hlow l (by simp); omega
        have hlidx : l.2 = ls'.length ∧ ls'.map Prod.snd = (List.range ls'.length).reverse := by
          simp only [List.map_cons, List.length_cons, List.range_succ, List.reverse_append,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            List.cons.injEq] at hls_idx
          exact hls_idx
        have hfac : ls'.length + 1 - 2 * ls'.countP (isBad T l.1) = adjFactor T ws l.2 l.1 := by
          rw [hbadAll]
          unfold adjFactor
          simp only [hl2, ↓reduceIte, hR0, hlidx.1]
          omega
        rw [hfac]
        congr 1
        have hmo : mergeOrder T ls' [] = ls' := by cases ls' <;> simp [mergeOrder]
        rw [← hmo]
        exact ih ls' [] (by simp at hlen ⊢; omega)
          (fun x hx => hlow x (by simp [hx]))
          (fun _ hy => by simp at hy)
          (List.pairwise_cons.mp hls_dec).2
          List.Pairwise.nil
          hlidx.2
          (fun _ hi => by simp at hi)
          (fun x hx => hcompatL x (by simp [hx]))
          (fun _ hy => by simp at hy)
      | cons h hs' =>
        rw [mergeOrder]
        have hls_dec' := List.pairwise_cons.mp hls_dec
        have hhs_inc' := List.pairwise_cons.mp hhs_inc
        split
        · rename_i hlh
          simp only [orderProduct, List.map_cons, listProd]
          have hperm_rest := mergeOrder_perm T ls' (h :: hs')
          have hlen_rest : (mergeOrder T ls' (h :: hs')).length = ls'.length + (hs'.length + 1) := by
            rw [hperm_rest.length_eq, List.length_append, List.length_cons]
          have hbad_rest : (mergeOrder T ls' (h :: hs')).countP (isBad T l.1) = ls'.length := by
            rw [hperm_rest.countP_eq, List.countP_append]
            have h1 : ls'.countP (isBad T l.1) = ls'.length := by
              rw [List.countP_eq_length]
              intro x hx
              have hl := hlow l (by simp)
              have hx' := hlow x (by simp [hx])
              simp only [isBad, decide_eq_true_eq]; omega
            have h2 : (h :: hs').countP (isBad T l.1) = 0 := by
              rw [List.countP_eq_zero]
              intro y hy
              have hge : h.1 ≤ y.1 := by
                simp only [List.mem_cons] at hy
                rcases hy with rfl | hy'
                · exact Nat.le_refl _
                · exact hhs_inc'.1 y hy'
              simp only [isBad, decide_eq_true_eq]; omega
            omega
          have hR : compatCount T ws l.1 = hs'.length + 1 := by
            rw [hcompatL l (by simp)]
            have hall : (h :: hs').countP (fun y => decide (y.1 + l.1 ≥ T)) = (h :: hs').length := by
              rw [List.countP_eq_length]
              intro y hy
              have hge : h.1 ≤ y.1 := by
                simp only [List.mem_cons] at hy
                rcases hy with rfl | hy'
                · exact Nat.le_refl _
                · exact hhs_inc'.1 y hy'
              simp only [decide_eq_true_eq]; omega
            simpa using hall
          have hlidx : l.2 = ls'.length ∧ ls'.map Prod.snd = (List.range ls'.length).reverse := by
            simp only [List.map_cons, List.length_cons, List.range_succ, List.reverse_append,
              List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              List.cons.injEq] at hls_idx
            exact hls_idx
          have hl2 : ¬ (2 * l.1 ≥ T) := by have := hlow l (by simp); omega
          have hfac : (mergeOrder T ls' (h :: hs')).length + 1 -
              2 * (mergeOrder T ls' (h :: hs')).countP (isBad T l.1) = adjFactor T ws l.2 l.1 := by
            rw [hlen_rest, hbad_rest]
            unfold adjFactor
            simp only [hl2, ↓reduceIte, hR, hlidx.1]
            omega
          rw [hfac]
          congr 1
          exact ih ls' (h :: hs') (by simp at hlen ⊢; omega)
            (fun x hx => hlow x (by simp [hx]))
            hhigh
            hls_dec'.2
            hhs_inc
            hlidx.2
            hhs_idx
            (fun x hx => hcompatL x (by simp [hx]))
            (fun y hy => by
              have hprev := hincompatH y hy
              have hge : h.1 ≤ y.1 := by
                simp only [List.mem_cons] at hy
                rcases hy with rfl | hy'
                · exact Nat.le_refl _
                · exact hhs_inc'.1 y hy'
              have hnot : decide (l.1 + y.1 < T) = false := decide_eq_false (by omega)
              simp only [List.countP_cons, hnot, Bool.false_eq_true, ↓reduceIte] at hprev
              exact hprev)
        · rename_i hlh
          simp only [orderProduct, List.map_cons, listProd]
          have hperm_rest := mergeOrder_perm T (l :: ls') hs'
          have hlen_rest : (mergeOrder T (l :: ls') hs').length = (ls'.length + 1) + hs'.length := by
            rw [hperm_rest.length_eq, List.length_append, List.length_cons]
          have hbad_rest : (mergeOrder T (l :: ls') hs').countP (isBad T h.1) = ls'.length + 1 := by
            rw [hperm_rest.countP_eq, List.countP_append]
            have h1 : (l :: ls').countP (isBad T h.1) = (l :: ls').length := by
              rw [List.countP_eq_length]
              intro x hx
              have hle : x.1 ≤ l.1 := by
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact Nat.le_refl _
                · exact hls_dec'.1 x hx'
              simp only [isBad, decide_eq_true_eq]; omega
            have h2 : hs'.countP (isBad T h.1) = 0 := by
              rw [List.countP_eq_zero]
              intro y hy
              have hh := hhigh h (by simp)
              have hy' := hhigh y (by simp [hy])
              simp only [isBad, decide_eq_true_eq]; omega
            simp [h1, h2]
          have hin : ws.countP (fun u => decide (u + h.1 < T)) = ls'.length + 1 := by
            rw [hincompatH h (by simp)]
            have hall : (l :: ls').countP (fun x => decide (x.1 + h.1 < T)) = (l :: ls').length := by
              rw [List.countP_eq_length]
              intro x hx
              have hle : x.1 ≤ l.1 := by
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact Nat.le_refl _
                · exact hls_dec'.1 x hx'
              simp only [decide_eq_true_eq]; omega
            simpa using hall
          have hR : compatCount T ws h.1 + (ls'.length + 1) = ws.length := by
            have hsum := List.length_eq_countP_add_countP (l := ws) (p := fun u => decide (u + h.1 ≥ T))
            have hneg : ws.countP (fun u => decide (¬ decide (u + h.1 ≥ T) = true)) =
                ws.countP (fun u => decide (u + h.1 < T)) := by
              congr 1; funext u; by_cases hu : u + h.1 ≥ T
              · simp [hu, decide_eq_false (show ¬ (u + h.1 < T) by omega)]
              · simp [hu, decide_eq_true (show u + h.1 < T by omega)]
            unfold compatCount
            omega
          have hh2 : 2 * h.1 ≥ T := hhigh h (by simp)
          have hidx0 : h.2 + (hs'.length + 1) = ws.length := by
            have := hhs_idx 0 (by simp)
            simpa using this
          have hfac : (mergeOrder T (l :: ls') hs').length + 1 -
              2 * (mergeOrder T (l :: ls') hs').countP (isBad T h.1) = adjFactor T ws h.2 h.1 := by
            rw [hlen_rest, hbad_rest]
            unfold adjFactor
            simp only [hh2, ↓reduceIte]
            omega
          rw [hfac]
          congr 1
          exact ih (l :: ls') hs' (by simp at hlen ⊢; omega)
            hlow
            (fun y hy => hhigh y (by simp [hy]))
            hls_dec
            hhs_inc'.2
            hls_idx
            (fun i hi => by
              have := hhs_idx (i + 1) (by simp; omega)
              simp at this; omega)
            (fun x hx => by
              have hprev := hcompatL x hx
              have hle : x.1 ≤ l.1 := by
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact Nat.le_refl _
                · exact hls_dec'.1 x hx'
              have hnot : decide (h.1 + x.1 ≥ T) = false := decide_eq_false (by omega)
              simp only [List.countP_cons, hnot, Bool.false_eq_true, ↓reduceIte] at hprev
              exact hprev)
            (fun y hy => hincompatH y (by simp [hy]))

/-! ## 5. Connecting `mkOrder` to sorted `ws` and `adjProduct` -/

theorem map_fst_zipIdx (ws : List Nat) (k : Nat) :
    (ws.zipIdx k).map Prod.fst = ws := by
  induction ws generalizing k with
  | nil => simp
  | cons w ws ih => simp [List.zipIdx_cons, ih]

theorem map_snd_zipIdx (ws : List Nat) (k : Nat) :
    (ws.zipIdx k).map Prod.snd = List.range' k ws.length := by
  induction ws generalizing k with
  | nil => simp
  | cons w ws ih => simp [List.zipIdx_cons, List.range'_succ, ih]

theorem zipIdx_pairwise_fst {ws : List Nat} (hSorted : ws.Pairwise (· ≤ ·)) :
    ∀ (k : Nat), (ws.zipIdx k).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction hSorted with
  | nil => intro _; simp
  | @cons a ws' hhead _ ih =>
    intro k
    simp only [List.zipIdx_cons, List.pairwise_cons]
    refine ⟨?_, ih (k + 1)⟩
    intro b hb
    have hb1 : b.1 ∈ ws' := by
      have hmem : b.1 ∈ (ws'.zipIdx (k + 1)).map Prod.fst := List.mem_map.mpr ⟨b, hb, rfl⟩
      simpa [map_fst_zipIdx] using hmem
    exact hhead b.1 hb1

theorem zipIdx_nodup (ws : List Nat) (k : Nat) : (ws.zipIdx k).Nodup := by
  induction ws generalizing k with
  | nil => simp
  | cons w ws ih =>
    simp only [List.zipIdx_cons, List.nodup_cons]
    refine ⟨?_, ih (k + 1)⟩
    intro hmem
    have hge : ∀ x ∈ ws.zipIdx (k + 1), k + 1 ≤ x.2 := by
      intro x hx
      have hx2 : x.2 ∈ (ws.zipIdx (k + 1)).map Prod.snd := List.mem_map.mpr ⟨x, hx, rfl⟩
      rw [map_snd_zipIdx] at hx2
      simp only [List.mem_range', Nat.mul_one] at hx2
      omega
    have := hge (w, k) hmem
    omega

theorem filter_split_of_pairwise (T : Nat) :
    ∀ {l : List Item}, l.Pairwise (fun a b => a.1 ≤ b.1) →
      l.filter (fun x => decide (2 * x.1 < T)) ++ l.filter (fun x => decide (2 * x.1 ≥ T)) = l
  | [], _ => rfl
  | a :: as, h => by
    rw [List.pairwise_cons] at h
    by_cases ha : 2 * a.1 < T
    · have h1 : decide (2 * a.1 < T) = true := decide_eq_true ha
      have h2 : decide (2 * a.1 ≥ T) = false := decide_eq_false (by omega)
      simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      congr 1
      exact filter_split_of_pairwise T h.2
    · have h1 : decide (2 * a.1 < T) = false := decide_eq_false ha
      have h2 : decide (2 * a.1 ≥ T) = true := decide_eq_true (by omega)
      have hall_low : as.filter (fun x => decide (2 * x.1 < T)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have hab := h.1 b hb
        simp only [decide_eq_true_eq]; omega
      have hall_high : as.filter (fun x => decide (2 * x.1 ≥ T)) = as := by
        rw [List.filter_eq_self]
        intro b hb
        have hab := h.1 b hb
        simp only [decide_eq_true_eq]; omega
      simp [List.filter_cons, h1, h2, hall_low, hall_high]

theorem pairwise_reverse_ge :
    ∀ {l : List Item}, l.Pairwise (fun a b => a.1 ≤ b.1) → l.reverse.Pairwise (fun a b => a.1 ≥ b.1)
  | [], _ => by simp
  | a :: as, h => by
    rw [List.pairwise_cons] at h
    rw [List.reverse_cons]
    refine List.pairwise_append.mpr ⟨pairwise_reverse_ge h.2, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    rw [List.mem_reverse] at hx
    exact h.1 x hx

theorem validOrder_mkOrder (T : Nat) {ws : List Nat} (hSorted : ws.Pairwise (· ≤ ·)) :
    ValidOrder T (mkOrder T ws) := by
  unfold mkOrder
  have hpw := zipIdx_pairwise_fst hSorted 0
  refine validOrder_mergeOrder T _ _ ?_ ?_ ?_ ?_
  · intro x hx
    rw [List.mem_reverse, List.mem_filter] at hx
    simpa using hx.2
  · intro y hy
    rw [List.mem_filter] at hy
    simpa using hy.2
  · exact pairwise_reverse_ge (hpw.filter _)
  · exact hpw.filter _

theorem orderProduct_mkOrder (T : Nat) {ws : List Nat} (hSorted : ws.Pairwise (· ≤ ·)) :
    orderProduct T (mkOrder T ws) = adjProduct T ws := by
  unfold mkOrder adjProduct
  dsimp only
  let items := ws.zipIdx
  let lows := items.filter (fun x => decide (2 * x.1 < T))
  let highs := items.filter (fun x => decide (2 * x.1 ≥ T))
  change orderProduct T (mergeOrder T lows.reverse highs) =
    listProd (items.map (fun x => adjFactor T ws x.2 x.1))
  have hpw : items.Pairwise (fun a b => a.1 ≤ b.1) := zipIdx_pairwise_fst hSorted 0
  have hsplit : lows ++ highs = items := filter_split_of_pairwise T hpw
  have hlen_items : items.length = ws.length := List.length_zipIdx
  have hlen_split : lows.length + highs.length = ws.length := by
    rw [← List.length_append, hsplit, hlen_items]
  have hsnd_items : items.map Prod.snd = List.range ws.length := by
    rw [map_snd_zipIdx, List.range'_eq_map_range]
    simp
  have hsnd_split : lows.map Prod.snd ++ highs.map Prod.snd = List.range ws.length := by
    rw [← List.map_append, hsplit, hsnd_items]
  have hlows_snd : lows.map Prod.snd = List.range lows.length := by
    have hrange : List.range ws.length = List.range lows.length ++ List.range' lows.length highs.length := by
      have : ws.length = lows.length + highs.length := hlen_split.symm
      rw [this, List.range_add]
      congr 1
      rw [List.range'_eq_map_range]
    rw [hrange] at hsnd_split
    have h1 := List.append_inj hsnd_split (by simp)
    exact h1.1
  have hhighs_snd : highs.map Prod.snd = List.range' lows.length highs.length := by
    have hrange : List.range ws.length = List.range lows.length ++ List.range' lows.length highs.length := by
      have : ws.length = lows.length + highs.length := hlen_split.symm
      rw [this, List.range_add]
      congr 1
      rw [List.range'_eq_map_range]
    rw [hrange] at hsnd_split
    have h1 := List.append_inj hsnd_split (by simp)
    exact h1.2
  have hstep := orderProduct_mergeOrder T ws lows.reverse highs
    (fun x hx => by rw [List.mem_reverse, List.mem_filter] at hx; simpa using hx.2)
    (fun y hy => by rw [List.mem_filter] at hy; simpa using hy.2)
    (pairwise_reverse_ge (hpw.filter _))
    (hpw.filter _)
    (by rw [List.map_reverse, List.length_reverse, hlows_snd])
    (fun i hi => by
      have hget : (highs.map Prod.snd)[i]'(by simp [hi]) = (List.range' lows.length highs.length)[i]'(by simp [hi]) := by
        simp [hhighs_snd]
      rw [List.getElem_map, List.getElem_range'] at hget
      omega)
    (fun x hx => by
      rw [List.mem_reverse, List.mem_filter] at hx
      have hx2 : 2 * x.1 < T := by simpa using hx.2
      unfold compatCount
      have hws : ws = (lows ++ highs).map Prod.fst := by
        rw [hsplit]; exact (map_fst_zipIdx ws 0).symm
      rw [hws, List.map_append, List.countP_append, List.countP_map, List.countP_map]
      have hzero : lows.countP ((fun u => decide (u + x.1 ≥ T)) ∘ Prod.fst) = 0 := by
        rw [List.countP_eq_zero]
        intro z hz
        rw [List.mem_filter] at hz
        have hz2 : 2 * z.1 < T := by simpa using hz.2
        simp only [Function.comp, decide_eq_true_eq]; omega
      rw [hzero, Nat.zero_add]
      rfl)
    (fun y hy => by
      rw [List.mem_filter] at hy
      have hy2 : 2 * y.1 ≥ T := by simpa using hy.2
      have hws : ws = (lows ++ highs).map Prod.fst := by
        rw [hsplit]; exact (map_fst_zipIdx ws 0).symm
      rw [hws, List.map_append, List.countP_append, List.countP_map, List.countP_map]
      have hzero : highs.countP ((fun u => decide (u + y.1 < T)) ∘ Prod.fst) = 0 := by
        rw [List.countP_eq_zero]
        intro z hz
        rw [List.mem_filter] at hz
        have hz2 : 2 * z.1 ≥ T := by simpa using hz.2
        simp only [Function.comp, decide_eq_true_eq]; omega
      rw [hzero, Nat.add_zero, List.countP_reverse]
      rfl)
  rw [hstep]
  exact listProd_perm ((mkOrder_perm T ws).map (fun x => adjFactor T ws x.2 x.1))

/-- The duplicate-free list of all valid labelled permutations of `ws.zipIdx`. -/
def validPerms (T : Nat) (ws : List Nat) : List (List Item) :=
  buildValid T (mkOrder T ws)

theorem nodup_validPerms (T : Nat) (ws : List Nat) :
    (validPerms T ws).Nodup := by
  unfold validPerms
  have hnd : (mkOrder T ws).Nodup :=
    (List.Perm.nodup_iff (mkOrder_perm T ws)).mpr (zipIdx_nodup ws 0)
  exact nodup_buildValid T hnd

theorem mem_validPerms_iff (T : Nat) {ws : List Nat} (hSorted : ws.Pairwise (· ≤ ·))
    (p : List Item) :
    p ∈ validPerms T ws ↔ p.Perm ws.zipIdx ∧ AdjOkItem T p := by
  unfold validPerms
  have hnd : (mkOrder T ws).Nodup :=
    (List.Perm.nodup_iff (mkOrder_perm T ws)).mpr (zipIdx_nodup ws 0)
  rw [mem_buildValid_iff T hnd (validOrder_mkOrder T hSorted) p]
  constructor
  · rintro ⟨hperm, hAdj⟩
    exact ⟨hperm.trans (mkOrder_perm T ws), hAdj⟩
  · rintro ⟨hperm, hAdj⟩
    exact ⟨hperm.trans (mkOrder_perm T ws).symm, hAdj⟩

/-- Main theorem (labelled): the exact number of labelled permutations of `ws.zipIdx`
    with adjacent weight sums at least `T` equals `adjProduct T ws`. -/
theorem labelled_count_eq_adjProduct (T : Nat) {ws : List Nat} (hSorted : ws.Pairwise (· ≤ ·)) :
    (validPerms T ws).length = adjProduct T ws := by
  unfold validPerms
  rw [length_buildValid T (validOrder_mkOrder T hSorted)]
  exact orderProduct_mkOrder T hSorted

/-! ## 6. Forgetting labels: unlabelled gap words and multiplicity factorials -/

/-- Product of multiplicity factorials `∏_w (ws.count w)!`, computed recursively. -/
def multiplicityFact : List Nat → Nat
  | [] => 1
  | a :: w' => (w'.count a + 1) * multiplicityFact w'

theorem multiplicityFact_pos : ∀ ws : List Nat, 0 < multiplicityFact ws
  | [] => by simp [multiplicityFact]
  | a :: w' => by
    simp only [multiplicityFact]
    exact Nat.mul_pos (Nat.succ_pos _) (multiplicityFact_pos w')

theorem multiplicityFact_perm {w₁ w₂ : List Nat} (h : w₁.Perm w₂) :
    multiplicityFact w₁ = multiplicityFact w₂ := by
  induction h with
  | nil => rfl
  | @cons x l₁ l₂ hp ih =>
    simp only [multiplicityFact, ih, hp.count_eq]
  | @swap x y l =>
    simp only [multiplicityFact]
    by_cases hxy : x = y
    · subst hxy
      simp [List.count_cons_self]
    · have h1 : (y :: l).count x = l.count x := by
        rw [List.count_cons, beq_false_of_ne (Ne.symm hxy)]; simp
      have h2 : (x :: l).count y = l.count y := by
        rw [List.count_cons, beq_false_of_ne hxy]; simp
      rw [h1, h2, ← Nat.mul_assoc, Nat.mul_comm (l.count y + 1) (l.count x + 1), Nat.mul_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- All labellings of `w` using distinct items from `items`. -/
def liftWord : List Item → List Nat → List (List Item)
  | _, [] => [[]]
  | items, a :: w' =>
    (items.filter (fun x => x.1 == a)).flatMap (fun x =>
      (liftWord (items.erase x) w').map (x :: ·))

theorem count_map_fst_eq_length_filter (items : List Item) (a : Nat) :
    (items.filter (fun x => x.1 == a)).length = (items.map Prod.fst).count a := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons, List.count_cons]
    by_cases h : x.1 = a
    · subst h
      simp [ih]
    · have hbeq : (x.1 == a) = false := beq_false_of_ne h
      simp [hbeq, ih]

theorem nodup_erase_beq [BEq α] [LawfulBEq α] {x : α} :
    ∀ {l : List α}, l.Nodup → (l.erase x).Nodup
  | [], _ => List.nodup_nil
  | y :: ys, h => by
    rw [List.nodup_cons] at h
    by_cases hxy : y = x
    · subst hxy; simp [List.erase_cons_head, h.2]
    · have hbeq : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, nodup_erase_beq h.2⟩
      intro hy
      exact h.1 (List.mem_of_mem_erase hy)

theorem mem_liftWord_iff :
    ∀ (w : List Nat) (items : List Item),
      items.Nodup → w.Perm (items.map Prod.fst) →
      ∀ p, p ∈ liftWord items w ↔ p.Perm items ∧ p.map Prod.fst = w
  | [], items, _, hperm, p => by
    have hitems : items = [] := by
      have hnil := (List.Perm.nil_eq hperm).symm
      exact List.map_eq_nil_iff.mp hnil
    subst hitems
    simp only [liftWord, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨List.Perm.refl [], rfl⟩
    · rintro ⟨hp, _⟩; exact (List.Perm.nil_eq hp.symm).symm
  | a :: w', items, hnd, hperm, p => by
    simp only [liftWord, List.mem_flatMap, List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨x, ⟨hxmem, hx1⟩, q, hq, rfl⟩
      have hxa : x.1 = a := eq_of_beq hx1
      have hpe : (x :: items.erase x).Perm items := perm_cons_erase_beq hxmem
      have hw' : w'.Perm ((items.erase x).map Prod.fst) := by
        have h1 : (a :: w').Perm (a :: (items.erase x).map Prod.fst) := by
          have h2 : (items.map Prod.fst).Perm (a :: (items.erase x).map Prod.fst) := by
            rw [← hxa]; exact (hpe.symm.map Prod.fst)
          exact hperm.trans h2
        exact (List.perm_cons a).mp h1
      have ⟨hqperm, hqmap⟩ := (mem_liftWord_iff w' (items.erase x) (nodup_erase_beq hnd) hw' q).mp hq
      exact ⟨(hqperm.cons x).trans hpe, by simp [hxa, hqmap]⟩
    · rintro ⟨hpperm, hpmap⟩
      cases p with
      | nil => simp at hpmap
      | cons x q =>
        simp only [List.map_cons, List.cons.injEq] at hpmap
        rcases hpmap with ⟨hxa, hqmap⟩
        have hxmem : x ∈ items := hpperm.mem_iff.mp (by simp)
        have hpe : (x :: items.erase x).Perm items := perm_cons_erase_beq hxmem
        have hqperm : q.Perm (items.erase x) :=
          (List.perm_cons x).mp (hpperm.trans hpe.symm)
        have hw' : w'.Perm ((items.erase x).map Prod.fst) := by
          rw [← hqmap]; exact hqperm.map Prod.fst
        refine ⟨x, ⟨hxmem, by simp [hxa]⟩, q, ?_, rfl⟩
        exact (mem_liftWord_iff w' (items.erase x) (nodup_erase_beq hnd) hw' q).mpr ⟨hqperm, hqmap⟩

theorem nodup_liftWord :
    ∀ (w : List Nat) (items : List Item),
      items.Nodup → w.Perm (items.map Prod.fst) →
      (liftWord items w).Nodup
  | [], _, _, _ => by simp [liftWord]
  | a :: w', items, hnd, hperm => by
    simp only [liftWord]
    refine nodup_flatMap_of_disjoint (hnd.filter _) ?_ ?_
    · intro x hx
      rw [List.mem_filter] at hx
      have hxa : x.1 = a := eq_of_beq hx.2
      have hpe : (x :: items.erase x).Perm items := perm_cons_erase_beq hx.1
      have hw' : w'.Perm ((items.erase x).map Prod.fst) := by
        have h1 : (a :: w').Perm (a :: (items.erase x).map Prod.fst) := by
          have h2 : (items.map Prod.fst).Perm (a :: (items.erase x).map Prod.fst) := by
            rw [← hxa]; exact hpe.symm.map Prod.fst
          exact hperm.trans h2
        exact (List.perm_cons a).mp h1
      exact nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2)
        (nodup_liftWord w' (items.erase x) (nodup_erase_beq hnd) hw')
    · intro x₁ _ x₂ _ hne p hp₁ hp₂
      rw [List.mem_map] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩
      rcases hp₂ with ⟨_, _, h⟩
      exact hne (List.cons.inj h).1.symm

theorem length_liftWord :
    ∀ (w : List Nat) (items : List Item),
      items.Nodup → w.Perm (items.map Prod.fst) →
      (liftWord items w).length = multiplicityFact w
  | [], _, _, _ => by simp [liftWord, multiplicityFact]
  | a :: w', items, hnd, hperm => by
    simp only [liftWord, multiplicityFact]
    rw [length_flatMap_const _ (multiplicityFact w')]
    · rw [count_map_fst_eq_length_filter, ← hperm.count_eq, List.count_cons_self]
    · intro x hx
      rw [List.mem_filter] at hx
      have hxa : x.1 = a := eq_of_beq hx.2
      have hpe : (x :: items.erase x).Perm items := perm_cons_erase_beq hx.1
      have hw' : w'.Perm ((items.erase x).map Prod.fst) := by
        have h1 : (a :: w').Perm (a :: (items.erase x).map Prod.fst) := by
          have h2 : (items.map Prod.fst).Perm (a :: (items.erase x).map Prod.fst) := by
            rw [← hxa]; exact hpe.symm.map Prod.fst
          exact hperm.trans h2
        exact (List.perm_cons a).mp h1
      rw [List.length_map]
      exact length_liftWord w' (items.erase x) (nodup_erase_beq hnd) hw'

/-- Remove duplicate elements from a list while preserving membership. -/
def dedupList [BEq α] : List α → List α
  | [] => []
  | a :: as => if as.contains a then dedupList as else a :: dedupList as

theorem mem_dedupList_iff [BEq α] [LawfulBEq α] (x : α) :
    ∀ l : List α, x ∈ dedupList l ↔ x ∈ l
  | [] => by simp [dedupList]
  | a :: as => by
    simp only [dedupList]
    split
    · rename_i hmem
      have ha : a ∈ as := List.contains_iff_mem.mp hmem
      rw [mem_dedupList_iff x as]
      simp only [List.mem_cons]
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun heq => heq ▸ ha) id⟩
    · simp [mem_dedupList_iff x as]

theorem nodup_dedupList [BEq α] [LawfulBEq α] :
    ∀ l : List α, (dedupList l).Nodup
  | [] => List.nodup_nil
  | a :: as => by
    simp only [dedupList]
    split
    · exact nodup_dedupList as
    · rename_i hnot
      rw [List.nodup_cons]
      refine ⟨?_, nodup_dedupList as⟩
      rw [mem_dedupList_iff]
      intro ha
      exact hnot (List.contains_iff_mem.mpr ha)

/-- The duplicate-free list of all valid unlabelled gap words with inventory `ws`. -/
def validWords (T : Nat) (ws : List Nat) : List (List Nat) :=
  dedupList ((validPerms T ws).map (List.map Prod.fst))

theorem nodup_validWords (T : Nat) (ws : List Nat) :
    (validWords T ws).Nodup :=
  nodup_dedupList _

theorem mem_validWords_iff (T : Nat) {ws : List Nat} (hSorted : ws.Pairwise (· ≤ ·))
    (w : List Nat) :
    w ∈ validWords T ws ↔ w.Perm ws ∧ AdjOk T w := by
  unfold validWords
  rw [mem_dedupList_iff, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have ⟨hpperm, hpAdj⟩ := (mem_validPerms_iff T hSorted p).mp hp
    have hwperm : (p.map Prod.fst).Perm ws := by
      have h1 := hpperm.map Prod.fst
      rwa [map_fst_zipIdx] at h1
    exact ⟨hwperm, hpAdj⟩
  · rintro ⟨hwperm, hwAdj⟩
    have hwperm' : w.Perm (ws.zipIdx.map Prod.fst) := by
      rwa [map_fst_zipIdx]
    have hlen : 0 < (liftWord ws.zipIdx w).length := by
      rw [length_liftWord w ws.zipIdx (zipIdx_nodup ws 0) hwperm']
      exact multiplicityFact_pos w
    cases hlift : liftWord ws.zipIdx w with
    | nil => simp [hlift] at hlen
    | cons p rest =>
      have hpmem : p ∈ liftWord ws.zipIdx w := by rw [hlift]; simp
      have ⟨hpperm, hpmap⟩ := (mem_liftWord_iff w ws.zipIdx (zipIdx_nodup ws 0) hwperm' p).mp hpmem
      refine ⟨p, ?_, hpmap⟩
      exact (mem_validPerms_iff T hSorted p).mpr ⟨hpperm, by unfold AdjOkItem; rwa [hpmap]⟩

theorem perm_of_nodup_mem_iff [BEq α] [LawfulBEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.Perm l₂
  | [], l₂, _, _, hiff => by
    cases l₂ with
    | nil => exact List.Perm.refl []
    | cons y ys => exact False.elim ((hiff y).mpr (by simp) |> List.not_mem_nil)
  | a :: as, l₂, hnd₁, hnd₂, hiff => by
    rw [List.nodup_cons] at hnd₁
    have ha₂ : a ∈ l₂ := (hiff a).mp (by simp)
    have hpe : (a :: l₂.erase a).Perm l₂ := perm_cons_erase_beq ha₂
    have hnd₂' : (l₂.erase a).Nodup := nodup_erase_beq hnd₂
    have hiff' : ∀ x, x ∈ as ↔ x ∈ l₂.erase a := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        constructor
        · intro h; exact False.elim (hnd₁.1 h)
        · intro h
          have hnd_cons : (x :: l₂.erase x).Nodup := (List.Perm.nodup_iff hpe).mpr hnd₂
          exact False.elim ((List.nodup_cons.mp hnd_cons).1 h)
      · have h1 : x ∈ l₂ ↔ x ∈ l₂.erase a := by
          have := hpe.mem_iff (a := x)
          simp only [List.mem_cons] at this
          exact ⟨fun hx => (this.mpr hx).resolve_left hxa, fun hx => this.mp (Or.inr hx)⟩
        have h2 : x ∈ as ↔ x ∈ l₂ := by
          have := hiff x
          simp only [List.mem_cons] at this
          exact ⟨fun hx => this.mp (Or.inr hx), fun hx => (this.mpr hx).resolve_left hxa⟩
        exact h2.trans h1
    exact ((perm_of_nodup_mem_iff hnd₁.2 hnd₂' hiff').cons a).trans hpe

/-- Main theorem (unlabelled, multiplicative form):
    `#(validWords T ws) * ∏_w (ws.count w)! = adjProduct T ws`. -/
theorem unlabelled_count_mul_eq_adjProduct (T : Nat) {ws : List Nat}
    (hSorted : ws.Pairwise (· ≤ ·)) :
    (validWords T ws).length * multiplicityFact ws = adjProduct T ws := by
  let lifted := (validWords T ws).flatMap (liftWord ws.zipIdx)
  have hlifted_nd : lifted.Nodup := by
    refine nodup_flatMap_of_disjoint (nodup_validWords T ws) ?_ ?_
    · intro w hw
      have hwperm : w.Perm (ws.zipIdx.map Prod.fst) := by
        rw [map_fst_zipIdx]; exact ((mem_validWords_iff T hSorted w).mp hw).1
      exact nodup_liftWord w ws.zipIdx (zipIdx_nodup ws 0) hwperm
    · intro w₁ hw₁ w₂ hw₂ hne p hp₁ hp₂
      have hw₁' : w₁.Perm (ws.zipIdx.map Prod.fst) := by
        rw [map_fst_zipIdx]; exact ((mem_validWords_iff T hSorted w₁).mp hw₁).1
      have hw₂' : w₂.Perm (ws.zipIdx.map Prod.fst) := by
        rw [map_fst_zipIdx]; exact ((mem_validWords_iff T hSorted w₂).mp hw₂).1
      have hm₁ := ((mem_liftWord_iff w₁ ws.zipIdx (zipIdx_nodup ws 0) hw₁' p).mp hp₁).2
      have hm₂ := ((mem_liftWord_iff w₂ ws.zipIdx (zipIdx_nodup ws 0) hw₂' p).mp hp₂).2
      exact hne (hm₁.symm.trans hm₂)
  have hmem_iff : ∀ p, p ∈ lifted ↔ p ∈ validPerms T ws := by
    intro p
    rw [mem_validPerms_iff T hSorted p]
    simp only [lifted, List.mem_flatMap]
    constructor
    · rintro ⟨w, hw, hp⟩
      have ⟨hwperm, hwAdj⟩ := (mem_validWords_iff T hSorted w).mp hw
      have hwperm' : w.Perm (ws.zipIdx.map Prod.fst) := by rwa [map_fst_zipIdx]
      have ⟨hpperm, hpmap⟩ := (mem_liftWord_iff w ws.zipIdx (zipIdx_nodup ws 0) hwperm' p).mp hp
      exact ⟨hpperm, by unfold AdjOkItem; rwa [hpmap]⟩
    · rintro ⟨hpperm, hpAdj⟩
      refine ⟨p.map Prod.fst, ?_, ?_⟩
      · rw [mem_validWords_iff T hSorted]
        have hwperm : (p.map Prod.fst).Perm ws := by
          have := hpperm.map Prod.fst; rwa [map_fst_zipIdx] at this
        exact ⟨hwperm, hpAdj⟩
      · have hwperm' : (p.map Prod.fst).Perm (ws.zipIdx.map Prod.fst) := hpperm.map Prod.fst
        exact (mem_liftWord_iff (p.map Prod.fst) ws.zipIdx (zipIdx_nodup ws 0) hwperm' p).mpr
          ⟨hpperm, rfl⟩
  have hperm_all : lifted.Perm (validPerms T ws) :=
    perm_of_nodup_mem_iff hlifted_nd (nodup_validPerms T ws) hmem_iff
  have hlen_lifted : lifted.length = (validWords T ws).length * multiplicityFact ws := by
    refine length_flatMap_const (liftWord ws.zipIdx) (multiplicityFact ws) (validWords T ws) ?_
    intro w hw
    have hwperm := ((mem_validWords_iff T hSorted w).mp hw).1
    have hwperm' : w.Perm (ws.zipIdx.map Prod.fst) := by rwa [map_fst_zipIdx]
    rw [length_liftWord w ws.zipIdx (zipIdx_nodup ws 0) hwperm']
    exact multiplicityFact_perm hwperm
  rw [← hlen_lifted, hperm_all.length_eq, labelled_count_eq_adjProduct T hSorted]

theorem multiplicityFact_dvd_adjProduct (T : Nat) {ws : List Nat}
    (hSorted : ws.Pairwise (· ≤ ·)) :
    multiplicityFact ws ∣ adjProduct T ws :=
  ⟨(validWords T ws).length, by rw [Nat.mul_comm, unlabelled_count_mul_eq_adjProduct T hSorted]⟩

/-- Main theorem (unlabelled, exact quotient form):
    `#(validWords T ws) = adjProduct T ws / ∏_w (ws.count w)!`. -/
theorem unlabelled_count_eq_adjProduct_div (T : Nat) {ws : List Nat}
    (hSorted : ws.Pairwise (· ≤ ·)) :
    (validWords T ws).length = adjProduct T ws / multiplicityFact ws := by
  rw [← unlabelled_count_mul_eq_adjProduct T hSorted,
    Nat.mul_div_cancel _ (multiplicityFact_pos ws)]

/-! ## 7. Specialization to an inventory `b : Nat → Nat` on `1..B` -/

/-- Factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Sorted canonical weight list for inventory `b` on `1..B`:
    `b 1` copies of `1`, ..., `b B` copies of `B`. -/
def inventoryList (b : Nat → Nat) : Nat → List Nat
  | 0 => []
  | B + 1 => inventoryList b B ++ List.replicate (b (B + 1)) (B + 1)

/-- Denominator `∏_{i=1}^B (b i)!`. -/
def invFact (b : Nat → Nat) : Nat → Nat
  | 0 => 1
  | B + 1 => invFact b B * fact (b (B + 1))

theorem mem_inventoryList_le (b : Nat → Nat) :
    ∀ {B x : Nat}, x ∈ inventoryList b B → 1 ≤ x ∧ x ≤ B
  | 0, _, hx => by simp [inventoryList] at hx
  | B + 1, x, hx => by
    simp only [inventoryList, List.mem_append, List.mem_replicate] at hx
    rcases hx with h | ⟨_, rfl⟩
    · have := mem_inventoryList_le b h
      omega
    · omega

theorem inventoryList_sorted (b : Nat → Nat) :
    ∀ B : Nat, (inventoryList b B).Pairwise (· ≤ ·)
  | 0 => List.Pairwise.nil
  | B + 1 => by
    simp only [inventoryList]
    refine List.pairwise_append.mpr ⟨inventoryList_sorted b B, ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr (Nat.le_refl _))
    · intro x hx y hy
      rw [List.mem_replicate] at hy
      have hxle := (mem_inventoryList_le b hx).2
      omega

theorem inventoryList_count (b : Nat → Nat) (i : Nat) :
    ∀ B : Nat, (inventoryList b B).count i = if 1 ≤ i ∧ i ≤ B then b i else 0
  | 0 => by
    simp only [inventoryList, List.count_nil]
    split <;> omega
  | B + 1 => by
    simp only [inventoryList, List.count_append, inventoryList_count b i B, List.count_replicate]
    by_cases hi : i = B + 1
    · subst hi
      have h1 : ¬ (1 ≤ B + 1 ∧ B + 1 ≤ B) := by omega
      have h2 : 1 ≤ B + 1 ∧ B + 1 ≤ B + 1 := by omega
      simp [h1, h2]
      omega
    · have hbeq : (B + 1 == i) = false := beq_false_of_ne (Ne.symm hi)
      by_cases hle : 1 ≤ i ∧ i ≤ B
      · have hle' : 1 ≤ i ∧ i ≤ B + 1 := by omega
        simp [hbeq, hle, hle']
      · have hle' : ¬ (1 ≤ i ∧ i ≤ B + 1) := by omega
        simp [hbeq, hle, hle']

theorem multiplicityFact_replicate_append (x : Nat) :
    ∀ (k : Nat) (rest : List Nat), x ∉ rest →
      multiplicityFact (List.replicate k x ++ rest) = fact k * multiplicityFact rest
  | 0, rest, _ => by simp [fact]
  | k + 1, rest, hnot => by
    simp only [List.replicate_succ, List.cons_append, multiplicityFact, fact]
    rw [multiplicityFact_replicate_append x k rest hnot]
    have hcnt : (List.replicate k x ++ rest).count x = k := by
      rw [List.count_append, List.count_replicate_self, List.count_eq_zero.mpr hnot, Nat.add_zero]
    rw [hcnt, Nat.mul_assoc]

theorem multiplicityFact_inventoryList (b : Nat → Nat) :
    ∀ B : Nat, multiplicityFact (inventoryList b B) = invFact b B
  | 0 => rfl
  | B + 1 => by
    simp only [inventoryList, invFact]
    have hperm : (inventoryList b B ++ List.replicate (b (B + 1)) (B + 1)).Perm
        (List.replicate (b (B + 1)) (B + 1) ++ inventoryList b B) :=
      List.perm_append_comm
    rw [multiplicityFact_perm hperm]
    have hnot : B + 1 ∉ inventoryList b B := fun h => by
      have := (mem_inventoryList_le b h).2; omega
    rw [multiplicityFact_replicate_append (B + 1) (b (B + 1)) (inventoryList b B) hnot,
      multiplicityFact_inventoryList b B, Nat.mul_comm]

/-- Theorem 6 / Section 1 exact inventory counting formula (multiplicative form):
    `#(validWords T (inventoryList b B)) * ∏_{i=1}^B (b i)! = adjProduct T (inventoryList b B)`. -/
theorem inventory_count_mul_eq_adjProduct (T : Nat) (b : Nat → Nat) (B : Nat) :
    (validWords T (inventoryList b B)).length * invFact b B =
      adjProduct T (inventoryList b B) := by
  rw [← multiplicityFact_inventoryList b B]
  exact unlabelled_count_mul_eq_adjProduct T (inventoryList_sorted b B)

/-- Theorem 6 / Section 1 exact inventory counting formula (exact quotient form):
    `#(validWords T (inventoryList b B)) = adjProduct T (inventoryList b B) / ∏_{i=1}^B (b i)!`. -/
theorem inventory_count_eq_adjProduct_div (T : Nat) (b : Nat → Nat) (B : Nat) :
    (validWords T (inventoryList b B)).length =
      adjProduct T (inventoryList b B) / invFact b B := by
  rw [← multiplicityFact_inventoryList b B]
  exact unlabelled_count_eq_adjProduct_div T (inventoryList_sorted b B)

#print axioms labelled_count_eq_adjProduct
#print axioms unlabelled_count_mul_eq_adjProduct
#print axioms unlabelled_count_eq_adjProduct_div
#print axioms inventory_count_mul_eq_adjProduct
#print axioms inventory_count_eq_adjProduct_div

end Adjacency
