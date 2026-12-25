import Counting.Complements.RunJoin

namespace Pieces
variable {α : Type} (p : α → Bool)

/-- The first piece can be empty. All interior pieces are nonempty.
An empty final piece is allowed only on the early side. -/
inductive Runs : Bool → List (List α) → Prop
  | last (u : List α) (hu : ∀ a ∈ u, p a = true) : Runs true [u]
  | step {b : Bool} {u v : List α} {t : List (List α)}
      (hu : ∀ a ∈ u, p a = b) (hv : v = [] → t = [] ∧ b = false)
      (ht : Runs (!b) (v::t)) : Runs b (u::v::t)

variable {p} {b : Bool} {u v : List α} {t : List (List α)}

lemma Runs.head (h : Runs p b (u::t)) : ∀ a ∈ u, p a = b := by
  cases h <;> assumption

lemma Runs.extend (h : Runs p b (u::t)) {x : α} (hx : p x = b) :
    Runs p b ((x::u)::t) := by
  cases h with
  | last _ hu => exact .last _ (List.forall_mem_cons.mpr ⟨hx,hu⟩)
  | step hu hv ht => exact .step (List.forall_mem_cons.mpr ⟨hx,hu⟩) hv ht

lemma exists_runs (p : α → Bool) (w : List α) :
    ∃ u t, Runs p true (u::t) ∧ (u::t).flatten = w := by
  induction w with
  | nil => exact ⟨[],[],.last _ (by simp),rfl⟩
  | cons x w ih =>
    obtain ⟨u,t,h,rfl⟩ := ih
    cases hx : p x
    · cases u with
      | cons a u =>
        refine ⟨[],[x]::(a::u)::t,.step (by simp) (by simp)
          (.step (by simp [hx]) (by simp) h),?_⟩
        simp
      | nil =>
        cases h with
        | last =>
          exact ⟨[],[[x],[]],.step (by simp) (by simp)
            (.step (by simp [hx]) (by simp) (.last _ (by simp))),rfl⟩
        | @step _ _ v t _ _ ht =>
          exact ⟨[],(x::v)::t,.step (by simp) (by simp) (ht.extend hx),by simp⟩
    · exact ⟨x::u,t,h.extend hx,rfl⟩

lemma Runs.take (h : Runs p b (u::t)) :
    (u::t).flatten.takeWhile (fun a => p a == b) = u := by
  have ha := h.head
  have hz : t.flatten.takeWhile (fun a => p a == b) = [] := by
    cases h with
    | last => rfl
    | @step b u v t _ hv ht =>
      cases v with
      | nil => simp [(hv rfl).1]
      | cons x v =>
        have hx := ht.head x (by simp)
        cases b <;> simp [hx,List.takeWhile]
  rw [List.flatten_cons]
  clear h
  induction u with
  | nil => simpa using hz
  | cons a u ih =>
    simp only [List.forall_mem_cons] at ha
    simp [List.takeWhile,ha.1,ih ha.2]

lemma Runs.unique {l r : List (List α)} (hl : Runs p b l) (hr : Runs p b r)
    (he : l.flatten = r.flatten) : l = r := by
  induction hl generalizing r with
  | last u hu =>
    cases hr with
    | last => simpa using he
    | @step b s v t hs hv ht =>
      have eq := (Runs.last (p:=p) u hu).take
      rw [he,(Runs.step hs hv ht).take] at eq
      subst s
      simp at he
      have := hv he.1
      simp at this
  | @step b u v t hu hv ht ih =>
    cases r with
    | nil => cases hr
    | cons s r =>
      have eq := (Runs.step hu hv ht).take
      rw [he,hr.take] at eq
      subst s
      cases hr with
      | last =>
        simp at he
        have := hv he.1
        simp at this
      | step _ _ h =>
        simp only [List.flatten_cons] at he ⊢
        have h' := List.append_cancel_left he
        exact congrArg (List.cons u) (ih h (by simpa only [List.flatten_cons] using h'))

end Pieces
#print axioms Pieces.exists_runs
#print axioms Pieces.Runs.unique
