import Counting.Complements.PieceAppend
import Counting.Complements.RunFibre

namespace Pieces
open ComplementPairs.Stage Adjacency Finset
variable {T c h j k : ℕ}

abbrev Node (h : ℕ) := Port (Fin (h+1))
abbrev Piece (h : ℕ) := Mark ℕ (Fin (h+1))

def tag (T c h : ℕ) : Option ℕ → Fin (h+1)
  | none => 0
  | some x => if hx : x ≤ T-c+h then ⟨x-(T-c),by omega⟩ else 0

def decode (T c : ℕ) : Node h → Option ℕ
  | none => none
  | some (_,i) => if i.val = 0 then none else some (T-c+i.val)

def top (T c h : ℕ) (w : List ℕ) := tag T c h w.head?
def bot (T c h : ℕ) (w : List ℕ) := tag T c h w.getLast?

def exposed (T c : ℕ) (x : Option ℕ) := ∀ a, x = some a → T-c < a

def lead (T c : ℕ) (x : Node h) (u : List ℕ) :=
  x ≠ none → side x = true → exposed T c u.head?

def trail (T c : ℕ) (y : Node h) (u : List ℕ) :=
  side y = false → exposed T c u.getLast?

def good (T c : ℕ) (a : Piece h) :=
  AdjOk T a.2 ∧ lead T c a.1.1 a.2 ∧ trail T c a.1.2 a.2

def before (T c j k : ℕ) (x : Node h) (w : List ℕ) :=
  if side x then 0 else bond T j k (decode T c x) w.head?

def after (T c j k : ℕ) (y : Node h) (w : List ℕ) :=
  if side y then bond T j k w.getLast? (decode T c y) else 0

def charge (T c j k : ℕ) (a : Piece h) :=
  row T a.2 j k + before T c j k a.1.1 a.2 + after T c j k a.1.2 a.2

@[simp] lemma bond_zero_left (T j k : ℕ) (x : Option ℕ) : bond T j k none x = 0 := by
  simp [bond]

@[simp] lemma bond_zero_right (T j k : ℕ) (x : Option ℕ) : bond T j k x none = 0 := by
  simp [bond]

lemma show_tag {a : ℕ} (ha : T-c < a) (b : Bool) :
    decode T c (some (b, tag T c h (some a))) =
      if a ≤ T-c+h then some a else none := by
  by_cases e : a ≤ T-c+h
  · simp [decode,tag,e,show a-(T-c) ≠ 0 by omega]
    omega
  · simp [decode,tag,e]

lemma border_sum {x y : Option ℕ} (hk : k ≤ h)
    (hx : exposed T c x) (hy : ∀ b, y = some b → c ≤ b) :
    bond T j k x y = bond T j k (decode T c (some (false,tag T c h x))) y ∧
    bond T j k y x = bond T j k y (decode T c (some (true,tag T c h x))) := by
  cases x with
  | none => simp [tag,decode]
  | some a =>
    rw [show_tag (hx a rfl),show_tag (hx a rfl)]
    split
    · exact ⟨rfl,rfl⟩
    rw [bond_zero_left,bond_zero_right]
    cases y with
    | none => simp
    | some b =>
      have := hy b rfl
      constructor <;> apply sum_eq_zero <;> intro i hi <;>
        rw [mem_Ico] at hi <;> simp only [Option.some.injEq] <;>
        split_ifs <;> first | rfl | exfalso; omega

lemma boundary_valid {u v : List ℕ} {y : Node h} (hy : y ≠ none)
    (hu : ∀ a ∈ u, color T c a = (!side y))
    (hv : ∀ a ∈ v, color T c a = side y)
    (hne : side y = true → u ≠ []) (hne' : side y = false → v ≠ []) :
    cross (fun a b => T ≤ a+b) u v ↔ trail T c y u ∧ lead T c y v := by
  have ha (a) (e : u.getLast? = some a) := hu a (List.mem_of_getLast? e)
  have hb (b) (e : v.head? = some b) := hv b (List.mem_of_mem_head? e)
  simp only [color,stage] at ha hb
  unfold cross lead trail exposed
  cases hu' : u.getLast? with
  | none =>
    have := List.getLast?_eq_none_iff.mp hu'
    have : side y = false := by cases e : side y <;> simp_all
    simp [this]
  | some a =>
    cases hv' : v.head? with
    | none =>
      have := List.head?_eq_none_iff.mp hv'
      have : side y = true := by cases e : side y <;> simp_all
      simp [this]
    | some b =>
      specialize ha a hu'
      specialize hb b hv'
      cases e : side y <;> simp [e,hy] at ha hb ⊢ <;> omega

end Pieces
#print axioms Pieces.boundary_valid
#print axioms Pieces.border_sum
