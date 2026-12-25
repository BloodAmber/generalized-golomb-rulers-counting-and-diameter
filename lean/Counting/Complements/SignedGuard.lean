import Counting.Complements.SignedLinks

namespace SignedCover
abbrev Node := Option Token
abbrev Arc := Node × Node

def arcs (a : Node) (t : List Token) := links none a (t.map some)

def isLate : Node → Prop
  | some (.inr _) => True
  | _ => False

def guard (p : ℕ → Bool) (a : Node) : Node → Prop
  | none => isLate a
  | some (.inr x) => p x = false
  | some (.inl u) => isLate a ∧ u ≠ [] ∧ early p u

def guards (p : ℕ → Bool) (a : Node) (t : List Token) :=
  ∀ e ∈ arcs a t, guard p e.1 e.2

lemma guards_cons (p : ℕ → Bool) (a : Node) (x : Token) (t : List Token) :
    guards p a (x::t) ↔ guard p a (some x) ∧ guards p (some x) t :=
  List.forall_mem_cons

lemma guards_nil (p : ℕ → Bool) (a : Node) : guards p a [] ↔ isLate a := by
  simp [guards,arcs,links,guard]

variable {p : ℕ → Bool} {t : List Token}

theorem Path.guards_all (h : Path p t) (a : Node) : guards p a t := by
  induction h generalizing a with
  | last x hx => exact (guards_cons ..).mpr ⟨hx,(guards_nil ..).mpr trivial⟩
  | @step x u l hx hu _ ih =>
    refine (guards_cons ..).mpr ⟨hx,?_⟩
    cases u with
    | nil => exact ih _
    | cons y ys => exact (guards_cons ..).mpr ⟨⟨trivial,by simp,hu⟩,ih _⟩

theorem path_of_guards {t : List Token} (a : Node) (ha : ¬ isLate a) (h : guards p a t) : Path p t := by
  match t with
  | [] => exact (ha ((guards_nil ..).mp h)).elim
  | .inl u :: l => exact (ha ((guards_cons ..).mp h).1.1).elim
  | .inr x :: l =>
    obtain ⟨hx,hl⟩ := (guards_cons ..).mp h
    match l with
    | [] => exact .last x hx
    | y::ys =>
      cases y with
      | inr z =>
        have hr : guards p none (.inr z::ys) :=
          (guards_cons ..).mpr ((guards_cons p (some (.inr x)) _ _).mp hl)
        exact .step x [] hx (by simp [early]) (path_of_guards none (by simp [isLate]) hr)
      | inl u =>
        obtain ⟨⟨_,hn,hu⟩,ht⟩ := (guards_cons ..).mp hl
        have hh := Path.step x u hx hu (path_of_guards (some (.inl u)) (by simp [isLate]) ht)
        cases u with
        | nil => contradiction
        | cons => exact hh
termination_by t.length
decreasing_by all_goals simp <;> omega

theorem path_iff : Path p t ↔ guards p none t :=
  ⟨fun h => h.guards_all _,path_of_guards none (by simp [isLate])⟩

end SignedCover
#print axioms SignedCover.path_iff
