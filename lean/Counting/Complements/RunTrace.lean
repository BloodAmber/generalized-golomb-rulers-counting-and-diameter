import Counting.Complements.RunPorts
import Counting.Complements.RunBuckets

namespace Pieces
open Orientation
variable {α γ : Type} {p : α → Bool} {first last : List α → γ}
  {x : Port γ} {u : List α} {t : List (List α)} {z : List (Port γ)}

lemma label_runs (h : Runs p (side x) (u::t))
    (hs : entry first x u) (he : u = [] → x = none ∨ t = []) :
    ∃ z, Fits p first last x z (u::t) := by
  induction t generalizing x u with
  | nil =>
    have hi : side x = true := by
      generalize side x = b at h ⊢
      cases h
      rfl
    exact ⟨[],(show Local p first last x none u from ⟨h.head,hs,hi,fun _ => .inr rfl⟩)⟩
  | cons v t ih =>
    let y := boundary first last (side x) u v
    have hy : side y = (!side x) := rfl
    have hstart : entry first y v := by
      intro a ha
      cases h' : side x <;> simp [y,boundary,h'] at ha
      exact ha.symm
    have hstop : exitAt last (side x) y u := by
      cases h' : side x <;> simp [y,boundary,h',exitAt]
    have hh := h.head
    have ht : Runs p (side y) (v::t) ∧ (v=[] → t=[]) := by
      rw [hy]
      generalize side x = b at h ⊢
      cases h with
      | step _ hv ht => exact ⟨ht,fun e => (hv e).1⟩
    obtain ⟨z,hz⟩ := ih ht.1 hstart (fun e => .inr (ht.2 e))
    refine ⟨y::z,?_⟩
    rw [Fits]
    exact ⟨by simp [y,boundary],⟨hh,hs,hstop,fun e =>
      .inl ((he e).resolve_right (by simp))⟩,hz⟩

abbrev Key (γ : Type) := Port γ × Port γ
abbrev Mark (α γ : Type) := Key γ × List α

def allowed (p : α → Bool) (first last : List α → γ) (a : Mark α γ) :=
  Local p first last a.1.1 a.1.2 a.2

lemma marked (m : List (Mark α γ)) (h : m.map Prod.fst = chain none x z) :
    Fits p first last x z (m.map Prod.snd) ↔
      none ∉ z ∧ ∀ a ∈ m, allowed p first last a := by
  induction z generalizing m x with
  | nil =>
    match m with
    | [] | _::_::_ => simp [chain] at h
    | [(e,u)] =>
      simp [chain] at h
      subst e
      simp [Fits,allowed]
  | cons y z ih =>
    cases m with
    | nil => simp [chain] at h
    | cons a m =>
      rcases a with ⟨e,u⟩
      simp only [List.map_cons,chain,List.cons.injEq] at h
      obtain ⟨rfl,ht⟩ := h
      simp only [List.map_cons,Fits,ih m ht,List.forall_mem_cons,allowed]
      simp only [List.mem_cons,not_or,ne_eq,eq_comm (a:=none) (b:=y)]
      tauto

lemma Fits.length {l : List (List α)} (h : Fits p first last x z l) :
    (chain none x z).length = l.length := by
  induction z generalizing x l with
  | nil =>
    match l with
    | [] | _::_::_ => simp [Fits] at h
    | [_] => rfl
  | cons y z ih =>
    cases l with
    | nil => simp [Fits] at h
    | cons u l =>
      rw [Fits] at h
      simp [chain,ih h.2.2]

def records (p : α → Bool) (first last : List α → γ) (w : List α)
    (q : List (Port γ) × List (Mark α γ)) :=
  q.2.map Prod.fst = chain none none q.1 ∧ none ∉ q.1 ∧
    (∀ a ∈ q.2, allowed p first last a) ∧ (q.2.map Prod.snd).flatten = w

theorem encode_unique (p : α → Bool) (first last : List α → γ) (w : List α) :
    ∃! q, records p first last w q := by
  obtain ⟨u,t,h,rfl⟩ := exists_runs p w
  obtain ⟨z,hz⟩ := label_runs (x:=none) (first:=first) (last:=last) h
    (by simp [entry]) (fun _ => .inl rfl)
  let m := (chain none none z).zip (u::t)
  have ha : m.map Prod.fst = chain none none z := List.map_fst_zip hz.length.le
  have hb : m.map Prod.snd = u::t := List.map_snd_zip hz.length.ge
  have hs := (marked (p:=p) (first:=first) (last:=last) m ha).mp (by rw [hb]; exact hz)
  refine ⟨(z,m),⟨ha,hs.1,hs.2,by simp [hb]⟩,?_⟩
  rintro ⟨z',m'⟩ ⟨he,hn,hl,hf⟩
  dsimp only at he hn hl hf
  have hh := (marked m' he).mpr ⟨hn,hl⟩
  have eq := hh.runs.unique h hf
  rw [eq] at hh
  have ez := hh.unique hz
  subst z'
  have em : m' = m := by
    unfold m
    rw [← he,← eq]
    clear he hl hf eq
    induction m' with
    | nil => rfl
    | cons a l ih => simp [← ih]
  rw [em]

end Pieces
#print axioms Pieces.encode_unique
