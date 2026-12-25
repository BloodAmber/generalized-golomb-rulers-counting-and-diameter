import Counting.Complements.RunPartition

namespace Pieces
variable {α γ : Type}
abbrev Port (γ : Type) := Option (Bool × γ)

def side : Port γ → Bool
  | none => true
  | some (b,_) => b

variable (p : α → Bool) (first last : List α → γ)

def entry (x : Port γ) (u : List α) : Prop :=
  ∀ a, x = some (true,a) → a = first u

def exitAt (b : Bool) (y : Port γ) (u : List α) : Prop :=
  match y with
  | none => b = true
  | some (s,a) => s = (!b) ∧ (b = true → a = last u)

structure Local (x y : Port γ) (u : List α) : Prop where
  color : ∀ a ∈ u, p a = side x
  start : entry first x u
  stop : exitAt last (side x) y u
  empty : u = [] → x = none ∨ y = none

def Fits : Port γ → List (Port γ) → List (List α) → Prop
  | x, [], [u] => Local p first last x none u
  | x, y::z, u::t => y ≠ none ∧ Local p first last x y u ∧ Fits y z t
  | _, _, _ => False

variable {p first last} {x y : Port γ} {u v : List α} {t : List (List α)}
    {z : List (Port γ)}

lemma Fits.head (h : Fits p first last x z (u::t)) :
    entry first x u ∧ (u = [] → x = none ∨ t = []) := by
  cases z with
  | nil =>
    cases t with
    | nil => exact ⟨(show Local p first last x none u from h).start,fun _ => .inr rfl⟩
    | cons => simp [Fits] at h
  | cons y z =>
    rw [Fits] at h
    exact ⟨h.2.1.start,fun e => .inl ((h.2.1.empty e).resolve_right h.1)⟩

lemma Fits.runs {l : List (List α)} (h : Fits p first last x z l) : Runs p (side x) l := by
  induction z generalizing x l with
  | nil =>
    match l with
    | [] | _::_::_ => simp [Fits] at h
    | [a] =>
      rw [Fits] at h
      have he : side x = true := h.stop
      rw [he]
      exact .last _ (he ▸ h.color)
  | cons y z ih =>
    cases l with
    | nil => simp [Fits] at h
    | cons u t =>
      rw [Fits] at h
      obtain ⟨hy,hu,ht⟩ := h
      obtain _|⟨b,a⟩ := y
      · contradiction
      have he : b = (!side x) := hu.stop.1
      have hr := ih ht
      cases t with
      | nil => cases hr
      | cons v l =>
        refine .step hu.color (fun hv => ?_) ?_
        · have hl := ((Fits.head ht).2 hv).resolve_left hy
          subst l
          have ht' : b = true := by
            change Runs p b [v] at hr
            cases hr
            rfl
          exact ⟨rfl,by rw [ht'] at he; cases e : side x <;> simp [e] at he ⊢⟩
        · simpa only [side,he] using hr

def boundary (first last : List α → γ) (b : Bool) (u v : List α) : Port γ :=
  some (!b, if b then last u else first v)

lemma Fits.bound {y : Port γ} (h : Fits p first last x (y::z) (u::v::t)) :
    y = boundary first last (side x) u v := by
  rw [Fits] at h
  obtain ⟨hy,hu,ht⟩ := h
  obtain _|⟨b,a⟩ := y
  · contradiction
  have he : b = (!side x) := hu.stop.1
  have hs : side x = true → a = last u := hu.stop.2
  have ha := ht.head.1 a
  cases e : side x <;> simp_all [boundary]

lemma Fits.unique {z' : List (Port γ)} {l : List (List α)}
    (h : Fits p first last x z l) (h' : Fits p first last x z' l) : z = z' := by
  induction z generalizing x z' l with
  | nil =>
    match l with
    | [] | _::_::_ => simp [Fits] at h
    | [u] => cases z' <;> simp [Fits] at h' ⊢
  | cons y z ih =>
    match l with
    | [] | [_] => simp [Fits] at h
    | u::v::t =>
      cases z' with
      | nil => simp [Fits] at h'
      | cons y' z' =>
        have he := h.bound.trans h'.bound.symm
        subst y'
        rw [Fits] at h h'
        exact congrArg (List.cons y) (ih h.2.2 h'.2.2)

end Pieces
#print axioms Pieces.Fits.runs
#print axioms Pieces.Fits.unique
