import Counting.Complements.SignedFactor

namespace SignedCover

abbrev Gaps := List ℕ
abbrev Code := Gaps × List Token × Gaps
def early (p : ℕ → Bool) (u : Gaps) := ∀ a ∈ u, p a = true

def gap : Gaps → List Token
  | [] => []
  | a::u => [.inl (a::u)]

/-- The first and last tokens are late. Successive late tokens may be
separated by exactly one nonempty early block. -/
inductive Path (p : ℕ → Bool) : List Token → Prop
  | last (x : ℕ) (hx : p x = false) : Path p [.inr x]
  | step (x : ℕ) (u : Gaps) {t : List Token} (hx : p x = false)
      (hu : early p u) (ht : Path p t) : Path p (.inr x :: (gap u ++ t))

def expand : Token → Gaps
  | .inl u => u
  | .inr x => [x]

def unpack (c : Code) := c.1 ++ (c.2.1.flatMap expand ++ c.2.2)

def parse (p : ℕ → Bool) : Gaps → Code
  | [] => ([],[],[])
  | x::w =>
    let (u,t,v) := parse p w
    if p x then (x::u,t,v)
    else if t = [] then ([],[.inr x],u) else ([],.inr x :: (gap u ++ t),v)

variable {p : ℕ → Bool} {u v w : Gaps} {t : List Token}

lemma Path.ne (ht : Path p t) : t ≠ [] := by cases ht <;> simp

lemma parse_prefix (hu : early p u) (h : parse p w = ([],t,v)) :
    parse p (u ++ w) = (u,t,v) := by
  induction u with
  | nil => exact h
  | cons x u ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp hu
    simp [parse,ih ht,hx]

lemma parse_early (hu : early p u) : parse p u = (u,[],[]) := by
  simpa using parse_prefix hu (w:=[]) (t:=[]) (v:=[]) rfl

lemma expand_gap (u : Gaps) : (gap u).flatMap expand = u := by
  cases u <;> simp [gap,expand]

theorem inverse (hu : early p u) (ht : Path p t) (hv : early p v) :
    parse p (unpack (u,t,v)) = (u,t,v) := by
  apply parse_prefix hu
  induction ht with
  | last x hx => simp [expand,parse,hx,parse_early hv]
  | @step x a l hx ha hl ih =>
    have e := parse_prefix ha ih
    simp [List.flatMap_append,expand,expand_gap,parse,hx,e,hl.ne]

theorem parse_spec (p : ℕ → Bool) (w : Gaps) :
    let (u,t,v) := parse p w
    early p u ∧ early p v ∧ ((t = [] ∧ v = []) ∨ Path p t) ∧ unpack (u,t,v) = w := by
  induction w with
  | nil => simp [parse,early,unpack]
  | cons x w ih =>
    obtain ⟨u,t,v,e⟩ : ∃ u t v, parse p w = (u,t,v) := by exact ⟨_,_,_,rfl⟩
    rw [e] at ih
    obtain ⟨hu,hv,ht,he⟩ := ih
    cases hx : p x
    · rcases ht with ⟨rfl,rfl⟩ | ht
      · rw [parse]
        simp only [e,hx,Bool.false_eq_true,if_false,if_true]
        refine ⟨by simp [early],hu,.inr (.last x hx),?_⟩
        simpa [unpack,expand] using congrArg (List.cons x) he
      · rw [parse]
        simp only [hx,Bool.false_eq_true,if_false,e,ht.ne]
        refine ⟨by simp [early],hv,.inr (.step _ _ hx hu ht),?_⟩
        simp [unpack,expand,expand_gap] at he ⊢
        exact he
    · rw [parse]
      simp only [hx,if_true,e]
      exact ⟨List.forall_mem_cons.mpr ⟨hx,hu⟩,hv,ht,congrArg (List.cons x) he⟩

end SignedCover
#print axioms SignedCover.inverse
#print axioms SignedCover.parse_spec
