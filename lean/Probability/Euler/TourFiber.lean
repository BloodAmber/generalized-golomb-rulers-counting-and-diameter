import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-! Exact enumeration of rooted slot configurations. No probabilistic
independence of overlapping paths is used. -/
noncomputable section
open Classical
namespace TourFiber

variable {P O I V C X Y Z : Type}

abbrev Maps (a : X → Z) (b : Y → Z) :=
  {e : X ≃ Y // ∀ x, b (e x) = a x}

def fibers (a : X → Z) (b : Y → Z) :
    Maps a b ≃ ((z : Z) → {x // a x = z} ≃ {y // b y = z}) where
  toFun e z := e.val.subtypeEquiv (fun x => by simp only [e.property])
  invFun f :=
    ⟨(Equiv.sigmaFiberEquiv a).symm.trans
      ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv b)),
      fun x => (f (a x) ⟨x,rfl⟩).property⟩
  left_inv e := by
    apply Subtype.ext
    ext x
    rfl
  right_inv f := by
    funext z
    ext x
    rcases x with ⟨x,rfl⟩
    rfl

def translate (a : X → Z) (b : Y → Z) (e : Maps a b) :
    Maps a b ≃ Maps b b where
  toFun f := ⟨e.val.symm.trans f.val, fun y => by
    rw [Equiv.trans_apply, f.property, ← e.property, Equiv.apply_symm_apply]⟩
  invFun g := ⟨e.val.trans g.val, fun x => by
    rw [Equiv.trans_apply, g.property, e.property]⟩
  left_inv f := by apply Subtype.ext; ext x; simp
  right_inv g := by apply Subtype.ext; ext y; simp

def ways [Fintype Z] (b : Y → Z) :=
  ∏ z, (Nat.card {y // b y = z}).factorial

theorem card_maps [Fintype Y] [Fintype Z] (a : X → Z) (b : Y → Z)
    (e : Maps a b) : Nat.card (Maps a b) = ways b := by
  rw [Nat.card_congr (translate a b e), Nat.card_congr (fibers b b)]
  unfold ways
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_perm]

structure Network (P O I V C : Type) where
  next : Equiv.Perm P
  root : P
  orbit : ∀ p, ∃ n : ℕ, next^[n] root = p
  src : O → V
  dst : I → V
  row : O → C
  col : I → C
  block : V → V → C
  rectangle : ∀ o i, row o = col i → block (src o) (dst i) = row o
  anchor : O
  fixed : ∀ o, src o = src anchor → row o = row anchor → o = anchor

namespace Network
variable (N : Network P O I V C)

abbrev Experiment := Maps N.row N.col × Maps N.dst N.src

def outs (w : P → V) (p : P) := (w p, N.block (w p) (w (N.next p)))
def ins (w : P → V) (p : P) := (w (N.next p), N.block (w p) (w (N.next p)))
def outColor (o : O) := (N.src o, N.row o)
def inColor (i : I) := (N.dst i, N.col i)
abbrev Assign (w : P → V) :=
  Maps (N.outs w) N.outColor × Maps (N.ins w) N.inColor

def wire {w : P → V} (a : N.Assign w) : N.Experiment :=
  (⟨a.1.val.symm.trans a.2.val, fun o => by
      obtain ⟨p,rfl⟩ := a.1.val.surjective o
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact (congrArg Prod.snd (a.2.property p)).trans
        (congrArg Prod.snd (a.1.property p)).symm⟩,
   ⟨a.2.val.symm.trans (N.next.trans a.1.val), fun i => by
      obtain ⟨p,rfl⟩ := a.2.val.surjective i
      rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
      exact (congrArg Prod.fst (a.1.property (N.next p))).trans
        (congrArg Prod.fst (a.2.property p)).symm⟩)

def Reads (w : P → V) (s : N.Experiment) : Prop :=
  ∃ e : P ≃ O, e N.root = N.anchor ∧
    (∀ p, N.src (e p) = w p) ∧ (∀ p, s.2.val (s.1.val (e p)) = e (N.next p))

theorem unique_read {s : N.Experiment} {e f : P ≃ O}
    (he : e N.root = N.anchor) (hf : f N.root = N.anchor)
    (se : ∀ p, s.2.val (s.1.val (e p)) = e (N.next p))
    (sf : ∀ p, s.2.val (s.1.val (f p)) = f (N.next p)) : e = f := by
  apply Equiv.ext
  intro p
  obtain ⟨n,rfl⟩ := N.orbit p
  induction n with
  | zero => exact he.trans hf.symm
  | succ n ih => rw [Function.iterate_succ_apply', ← se, ← sf, ih]

theorem unique_word {s : N.Experiment} {w v : P → V}
    (a : N.Reads w s) (b : N.Reads v s) : w = v := by
  obtain ⟨e,he,ae,se⟩ := a
  obtain ⟨f,hf,af,sf⟩ := b
  cases N.unique_read he hf se sf
  exact funext fun p => (ae p).symm.trans (af p)

theorem wireEdge {w : P → V} (a : N.Assign w) (p : P) :
    (N.wire a).1.val (a.1.val p) = a.2.val p := by simp [wire]
theorem wireStep {w : P → V} (a : N.Assign w) (p : P) :
    (N.wire a).2.val ((N.wire a).1.val (a.1.val p)) = a.1.val (N.next p) := by
  simp [wire]

variable {N} {w : P → V}
theorem anchor_at (hw : N.outs w N.root = N.outColor N.anchor)
    (a : N.Assign w) : a.1.val N.root = N.anchor := by
  have h := (a.1.property N.root).trans hw
  exact N.fixed _ (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem wire_injective (hw : N.outs w N.root = N.outColor N.anchor) :
    Function.Injective (N.wire (w := w)) := by
  intro a b h
  have sb := N.wireStep b
  rw [← h] at sb
  have he := N.unique_read (anchor_at hw a) (anchor_at hw b) (N.wireStep a) sb
  apply Prod.ext (Subtype.ext he)
  apply Subtype.ext
  apply Equiv.ext
  intro p
  exact (N.wireEdge a p).symm.trans (by rw [h, he, N.wireEdge])

theorem wire_range (s : N.Experiment) (h : N.Reads w s) :
    ∃ a : N.Assign w, N.wire a = s := by
  obtain ⟨e, _, he, hs⟩ := h
  have hv (p : P) : N.dst (s.1.val (e p)) = w (N.next p) := by
    rw [← s.2.property, hs, he]
  have hc (p : P) : N.block (w p) (w (N.next p)) = N.row (e p) := by
    rw [← he p, ← hv p]
    exact N.rectangle _ _ (s.1.property _).symm
  let a : N.Assign w :=
    (⟨e, fun p => Prod.ext (he p) (hc p).symm⟩,
     ⟨e.trans s.1.val, fun p => Prod.ext (hv p) ((s.1.property _).trans (hc p).symm)⟩)
  refine ⟨a, Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    apply Equiv.ext
    intro o
    obtain ⟨p,rfl⟩ := e.surjective o
    exact N.wireEdge a p
  · apply Subtype.ext
    apply Equiv.ext
    intro i
    obtain ⟨p,rfl⟩ := (e.trans s.1.val).surjective i
    change (a.2.val.symm.trans (N.next.trans e)) (a.2.val p) = s.2.val (s.1.val (e p))
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply, hs]

def wireEquiv (hw : N.outs w N.root = N.outColor N.anchor) :
    N.Assign w ≃ {s : N.Experiment // N.Reads w s} :=
  Equiv.ofBijective (fun a => ⟨N.wire a, a.1.val, anchor_at hw a,
    fun p => congrArg Prod.fst (a.1.property p), N.wireStep a⟩) (by
    constructor
    · intro a b h
      exact wire_injective hw (congrArg Subtype.val h)
    · rintro ⟨s, hs⟩
      obtain ⟨a,ha⟩ := wire_range s hs
      exact ⟨a, Subtype.ext ha⟩)

variable [Fintype O] [Fintype I] [Fintype V] [Fintype C]

theorem exact_fiber (hw : N.outs w N.root = N.outColor N.anchor)
    (hs : ∃ s, N.Reads w s) :
    Nat.card {s : N.Experiment // N.Reads w s} =
      ways N.outColor * ways N.inColor := by
  obtain ⟨s,h⟩ := hs
  obtain ⟨a,_⟩ := wire_range s h
  rw [← Nat.card_congr (wireEquiv hw), Nat.card_prod,
    card_maps _ _ a.1, card_maps _ _ a.2]

theorem full_count (s : N.Experiment) :
    Nat.card N.Experiment = ways N.col * ways N.src := by
  rw [Nat.card_prod, card_maps _ _ s.1, card_maps _ _ s.2]

#print axioms exact_fiber
#print axioms full_count
#print axioms unique_word
end Network
end TourFiber

namespace TourFiber
open Classical
noncomputable section
variable {X Y Z : Type} (a : X → Z) (b : Y → Z)

/-- Refine a color by singling out each prescribed slot.
This avoids subtracting overlapping event probabilities. -/
def refineColor (a : X → Z) (S : Set X) (x : X) : Z ⊕ X :=
  if x ∈ S then Sum.inr x else Sum.inl (a x)

def extensions (e : Maps a b) (S : Set X) :
    {f : Maps a b // ∀ x ∈ S, f.val x = e.val x} ≃
      Maps (refineColor a S) (refineColor a S) where
  toFun f := ⟨f.val.val.trans e.val.symm, by
    intro x
    change refineColor a S (e.val.symm (f.val.val x)) = _
    by_cases h : x ∈ S
    · rw [f.property x h, Equiv.symm_apply_apply]
    have hn : e.val.symm (f.val.val x) ∉ S := by
      intro hs
      have h' := f.property _ hs
      rw [Equiv.apply_symm_apply] at h'
      exact h ((f.val.val.injective h') ▸ hs)
    simp only [refineColor, if_neg h, if_neg hn]
    rw [← e.property, Equiv.apply_symm_apply, f.val.property]⟩
  invFun f := by
    have spec (x : X) : a (f.val x) = a x ∧ (x ∈ S → f.val x = x) := by
      have h := f.property x
      unfold refineColor at h
      split at h <;> split at h <;> simp_all
    exact ⟨⟨f.val.trans e.val, fun x => (e.property _).trans (spec x).1⟩,
      fun x h => by rw [Equiv.trans_apply, (spec x).2 h]⟩
  left_inv f := by apply Subtype.ext; apply Subtype.ext; ext; simp
  right_inv f := by apply Subtype.ext; ext; simp

theorem pinned_count [Fintype X] [Fintype Z] (e : Maps a b) (S : Set X) :
    Nat.card {f : Maps a b // ∀ x ∈ S, f.val x = e.val x} =
    ways (refineColor a S) := by
  rw [Nat.card_congr (extensions a b e S)]
  exact card_maps _ _ ⟨Equiv.refl _,fun _ => rfl⟩


variable [Fintype X] [Fintype Z]

def pins (a : X → Z) (S : Set X) (z : Z) :=
  Nat.card {x : {i // a i = z} // x.val ∈ S}

def cost (a : X → Z) (S : Set X) :=
  ∏ z, (Nat.card {x // a x = z}).descFactorial (pins a S z)

theorem conditioned_count (e : Maps a b) (S : Set X) :
    Nat.card {f : Maps a b // ∀ x ∈ S, f.val x = e.val x} * cost a S =
    Nat.card (Maps a b) := by
  have full : Nat.card (Maps a b) = ways a := by
    let iso : Maps a b ≃ Maps a a :=
      { toFun := fun f => ⟨f.val.trans e.val.symm, fun x => by
          rw [Equiv.trans_apply, ← e.property, Equiv.apply_symm_apply, f.property]⟩
        invFun := fun f => ⟨f.val.trans e.val, fun x => by
          rw [Equiv.trans_apply, e.property, f.property]⟩
        left_inv := by intro f; apply Subtype.ext; ext; simp
        right_inv := by intro f; apply Subtype.ext; ext; simp }
    rw [Nat.card_congr iso]
    exact card_maps _ _ ⟨Equiv.refl _,fun _ => rfl⟩
  rw [pinned_count a b e, full]
  unfold ways cost
  rw [Fintype.prod_sum_type]
  have single (x : X) :
      (Nat.card {i // refineColor a S i = Sum.inr x}).factorial = 1 := by
    have h : Fintype.card {i // refineColor a S i = Sum.inr x} ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      rintro ⟨i,hi⟩ ⟨j,hj⟩
      unfold refineColor at hi hj
      split at hi <;> split at hj <;> simp_all
    rw [Nat.card_eq_fintype_card]
    exact Nat.factorial_eq_one.mpr h
  simp only [single, Finset.prod_const_one, mul_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro z _
  let E : {i // refineColor a S i = Sum.inl z} ≃ {x : {i // a i = z} // x.val ∉ S} :=
    { toFun := fun ⟨i,h⟩ => by
        have h' : a i = z ∧ i ∉ S := by
          unfold refineColor at h
          split at h <;> simp_all
        exact ⟨⟨i,h'.1⟩,h'.2⟩
      invFun := fun ⟨⟨i,h⟩,hh⟩ => ⟨i, by simp [refineColor, show i ∉ S from hh,h]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr E]
  unfold pins
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl (fun x : {i // a i = z} => x.val ∈ S)]
  exact Nat.factorial_mul_descFactorial (Fintype.card_subtype_le _)

#print axioms conditioned_count
end
end TourFiber
