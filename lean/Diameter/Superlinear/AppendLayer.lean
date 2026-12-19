import Foundations.ExactRuler
import Foundations.SegmentEnd
import Mathlib.Tactic

/-
  Small-t layer-append reduction:
  If `g ∈ ExactRuler.good f K 0` has slack `t` on all long distances `d ≥ K + 1`,
  i.e. `(Greedy.segSums g).count d + t ≤ f d`, then appending `t` copies of `K + 1`
  yields a word in `ExactRuler.good f K t` (hence `ExactRuler.Minimal f (cap f K + t)`),
  inducing an injection and a length lower bound from full-layer words with slack `t`
  into `ExactRuler.good f K t`.
-/

namespace AppendLayer

open Greedy Saturation ExactRuler
open Classical

/-! ## Single-step and iterated append bounds via `Saturation.count_append_one` -/

/-- Short distances `d < x` cannot be newly created when appending `x`. -/
theorem count_append_one_eq_of_lt {g : List Nat} {x d : Nat}
    (hp : ∀ y ∈ g, 0 < y) (hd : d < x) :
    (segSums (g ++ [x])).count d = (segSums g).count d := by
  rw [Saturation.count_append_one g x d hp]
  have hno : ¬ ∃ i ≤ g.length, mark g i + d = mark g g.length + x := by
    rintro ⟨i, hi, heq⟩
    have hle := mark_add_slice_sum g hi
    omega
  simp [hno]

/-- Appending a single gap `x` increases the count of any distance `d` by at most `1`. -/
theorem count_append_one_le {g : List Nat} {x d : Nat}
    (hp : ∀ y ∈ g, 0 < y) :
    (segSums (g ++ [x])).count d ≤ (segSums g).count d + 1 := by
  rw [Saturation.count_append_one g x d hp]
  split <;> omega

private theorem pos_append_replicate {g : List Nat} {x t : Nat}
    (hp : ∀ y ∈ g, 0 < y) (hx : 0 < x) :
    ∀ y ∈ g ++ List.replicate t x, 0 < y := by
  intro y hy
  rw [List.mem_append, List.mem_replicate] at hy
  rcases hy with hy | ⟨_, rfl⟩
  · exact hp y hy
  · exact hx

/-- Short distances `d < x` are unchanged after appending `t` copies of `x`. -/
theorem count_append_replicate_eq_of_lt {g : List Nat} {x t d : Nat}
    (hp : ∀ y ∈ g, 0 < y) (hx : 0 < x) (hd : d < x) :
    (segSums (g ++ List.replicate t x)).count d = (segSums g).count d := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    rw [count_append_one_eq_of_lt (pos_append_replicate hp hx) hd, ih]

/-- Appending `t` copies of `x` increases the count of any distance `d` by at most `t`. -/
theorem count_append_replicate_le {g : List Nat} {x t d : Nat}
    (hp : ∀ y ∈ g, 0 < y) (hx : 0 < x) :
    (segSums (g ++ List.replicate t x)).count d ≤ (segSums g).count d + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    have hstep := count_append_one_le (d := d) (x := x) (pos_append_replicate (t := t) hp hx)
    omega

/-! ## Small-`t` reduction into `ExactRuler.good f K t` -/

private theorem list_sum_append (l₁ l₂ : List Nat) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons a as ih =>
    simp [ih]
    omega

/-- Main small-`t` append reduction: a full-layer good word `g ∈ ExactRuler.good f K 0`
    with slack `t` on all long distances `d ≥ K + 1` extends to `ExactRuler.good f K t`. -/
theorem append_replicate_mem_good (f : Nat → Nat) (K t : Nat) {g : List Nat}
    (hg : g ∈ ExactRuler.good f K 0)
    (hslack : ∀ d, K + 1 ≤ d → (segSums g).count d + t ≤ f d) :
    g ++ List.replicate t (K + 1) ∈ ExactRuler.good f K t := by
  obtain ⟨⟨hpos, hlen, hcnt⟩, hsum⟩ := (ExactRuler.mem_good f K 0 g).mp hg
  rw [ExactRuler.mem_good]
  refine ⟨⟨pos_append_replicate hpos (Nat.succ_pos K), ?_, ?_⟩, ?_⟩
  · simp [hlen]
  · intro d
    by_cases hd : d < K + 1
    · rw [count_append_replicate_eq_of_lt hpos (Nat.succ_pos K) hd]
      exact hcnt d
    · have hle := count_append_replicate_le (x := K + 1) (d := d) (t := t) hpos (by omega)
      have hs := hslack d (by omega)
      omega
  · rw [list_sum_append, sum_replicate]
    simp only [greedySum, Nat.zero_mul, Nat.add_zero] at hsum ⊢
    omega

/-! ## Strict and minimal conclusions -/

/-- The extended word `g ++ List.replicate t (K + 1)` is `ExactRuler.Minimal`. -/
theorem append_replicate_minimal (f : Nat → Nat) (K t : Nat) {g : List Nat}
    (hg : g ∈ ExactRuler.good f K 0)
    (hslack : ∀ d, K + 1 ≤ d → (segSums g).count d + t ≤ f d) :
    ExactRuler.Minimal f (cap f K + t) (g ++ List.replicate t (K + 1)) := by
  have hmem := append_replicate_mem_good f K t hg hslack
  have hne : (ExactRuler.good f K t).length > 0 :=
    List.length_pos_of_mem hmem
  exact (ExactRuler.mem_minimal f K t hne _).mp hmem

/-- Strict slack on all long distances `d ≥ K + 1` is preserved after appending `t` copies of `K + 1`. -/
theorem append_replicate_strict (f : Nat → Nat) (K t : Nat) {g : List Nat}
    (hp : ∀ y ∈ g, 0 < y)
    (hstrict : ∀ d, K + 1 ≤ d → (segSums g).count d + t < f d) :
    ∀ d, K + 1 ≤ d → (segSums (g ++ List.replicate t (K + 1))).count d < f d := by
  intro d hd
  have hle := count_append_replicate_le (x := K + 1) (d := d) (t := t) hp (by omega)
  have hs := hstrict d hd
  omega

/-- Strict slack `(segSums g).count d < f d` for all `d ≥ K + 1` yields a `t = 1` good word. -/
theorem append_one_mem_good_of_strict (f : Nat → Nat) (K : Nat) {g : List Nat}
    (hg : g ∈ ExactRuler.good f K 0)
    (hstrict : ∀ d, K + 1 ≤ d → (segSums g).count d < f d) :
    g ++ [K + 1] ∈ ExactRuler.good f K 1 :=
  append_replicate_mem_good f K 1 hg (fun d hd => hstrict d hd)

/-- Strict slack `(segSums g).count d < f d` for all `d ≥ K + 1` yields a `t = 1` minimal word. -/
theorem append_one_minimal_of_strict (f : Nat → Nat) (K : Nat) {g : List Nat}
    (hg : g ∈ ExactRuler.good f K 0)
    (hstrict : ∀ d, K + 1 ≤ d → (segSums g).count d < f d) :
    ExactRuler.Minimal f (cap f K + 1) (g ++ [K + 1]) :=
  append_replicate_minimal f K 1 hg (fun d hd => hstrict d hd)

/-- Existence of a full-layer good word with slack `t` certifies nonemptiness of
    `ExactRuler.good f K t` and identifies it with `ExactRuler.Minimal f (cap f K + t)`. -/
theorem mem_good_iff_minimal_of_exists_slack (f : Nat → Nat) (K t : Nat)
    (hex : ∃ g ∈ ExactRuler.good f K 0,
      ∀ d, K + 1 ≤ d → (segSums g).count d + t ≤ f d)
    (w : List Nat) :
    w ∈ ExactRuler.good f K t ↔ ExactRuler.Minimal f (cap f K + t) w := by
  obtain ⟨g, hg, hslack⟩ := hex
  have hne : (ExactRuler.good f K t).length > 0 :=
    List.length_pos_of_mem (append_replicate_mem_good f K t hg hslack)
  exact ExactRuler.mem_minimal f K t hne w

/-! ## Injection and length lower bound -/

/-- Appending `List.replicate t (K + 1)` is injective on gap lists. -/
theorem append_replicate_injective (K t : Nat) :
    Function.Injective (fun g : List Nat => g ++ List.replicate t (K + 1)) := by
  intro g₁ g₂ h
  exact List.append_cancel_right h

/-- Embedding from full-layer good words with slack `t` into partial-layer good words. -/
def embedGood (f : Nat → Nat) (K t : Nat) :
    {g : List Nat // g ∈ ExactRuler.good f K 0 ∧
      ∀ d, K + 1 ≤ d → (segSums g).count d + t ≤ f d} →
    {w : List Nat // w ∈ ExactRuler.good f K t} :=
  fun ⟨g, hg, hslack⟩ =>
    ⟨g ++ List.replicate t (K + 1), append_replicate_mem_good f K t hg hslack⟩

theorem embedGood_injective (f : Nat → Nat) (K t : Nat) :
    Function.Injective (embedGood f K t) := by
  rintro ⟨g₁, _, _⟩ ⟨g₂, _, _⟩ h
  have heq : g₁ ++ List.replicate t (K + 1) = g₂ ++ List.replicate t (K + 1) :=
    congrArg Subtype.val h
  exact Subtype.ext (append_replicate_injective K t heq)

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := length_le_of_nodup_subset hnd.2 hsub'
    have hlen : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- Any duplicate-free list of full-layer good words with slack `t` has length at most
    `(ExactRuler.good f K t).length`. -/
theorem length_le_good_of_nodup (f : Nat → Nat) (K t : Nat) {L : List (List Nat)}
    (hnd : L.Nodup)
    (hsub : ∀ g ∈ L, g ∈ ExactRuler.good f K 0 ∧
      ∀ d, K + 1 ≤ d → (segSums g).count d + t ≤ f d) :
    L.length ≤ (ExactRuler.good f K t).length := by
  let mapped := L.map (fun g => g ++ List.replicate t (K + 1))
  have hnd_map : mapped.Nodup :=
    List.Nodup.map (append_replicate_injective K t) hnd
  have hsub_map : ∀ w ∈ mapped, w ∈ ExactRuler.good f K t := by
    intro w hw
    rw [List.mem_map] at hw
    rcases hw with ⟨g, hgL, rfl⟩
    obtain ⟨hg, hslack⟩ := hsub g hgL
    exact append_replicate_mem_good f K t hg hslack
  have hle := length_le_of_nodup_subset hnd_map hsub_map
  simpa [mapped] using hle

/-- The sublist of `ExactRuler.good f K 0` consisting of full-layer good words with slack `t`. -/
noncomputable def slackGood (f : Nat → Nat) (K t : Nat) : List (List Nat) :=
  (ExactRuler.good f K 0).filter
    (fun g => decide (∀ d, K + 1 ≤ d → (segSums g).count d + t ≤ f d))

theorem mem_slackGood (f : Nat → Nat) (K t : Nat) (g : List Nat) :
    g ∈ slackGood f K t ↔
      g ∈ ExactRuler.good f K 0 ∧ ∀ d, K + 1 ≤ d → (segSums g).count d + t ≤ f d := by
  simp [slackGood]

theorem nodup_slackGood (f : Nat → Nat) (K t : Nat) :
    (slackGood f K t).Nodup :=
  (ExactRuler.no_duplicates f K 0).filter _

/-- Length lower bound: the number of full-layer good words with slack `t` is at most
    `(ExactRuler.good f K t).length`. -/
theorem slackGood_length_le_good (f : Nat → Nat) (K t : Nat) :
    (slackGood f K t).length ≤ (ExactRuler.good f K t).length :=
  length_le_good_of_nodup f K t (nodup_slackGood f K t)
    (fun g hg => (mem_slackGood f K t g).mp hg)

#print axioms count_append_one_eq_of_lt
#print axioms count_append_one_le
#print axioms count_append_replicate_eq_of_lt
#print axioms count_append_replicate_le
#print axioms append_replicate_mem_good
#print axioms append_replicate_minimal
#print axioms append_replicate_strict
#print axioms append_one_mem_good_of_strict
#print axioms append_one_minimal_of_strict
#print axioms mem_good_iff_minimal_of_exists_slack
#print axioms append_replicate_injective
#print axioms embedGood_injective
#print axioms length_le_good_of_nodup
#print axioms slackGood_length_le_good

end AppendLayer
