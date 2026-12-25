import Counting.Complements.SignedCanonical
import Counting.Complements.SignedPermanent
import Mathlib.Data.Fintype.Powerset

namespace SignedCover.Future
open Finset Matrix
variable {D F G R : Type} [LinearOrder D] [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G] [CommRing R] {N n : ℕ}

omit [LinearOrder D] in
theorem ordinary_eq (K : Future D F R) (x y : Fin n → D) :
    (K.residual x y).permanent = K.ordinary x y := by
  rw [← permanent_transpose]
  rfl

abbrev Counts (D : Type) (N : ℕ) := (D → Fin (N+1)) × (D → Fin (N+1))
abbrev State (D : Type) (N : ℕ) := Counts D N × Finset D × Finset D

structure Ordinary (D : Type) (N : ℕ) where
  n : ℕ
  bound : n ≤ N
  outPort : Fin n → D
  inPort : Fin n → D

def bounded (x : Fin n → D) (h : n ≤ N) (d : D) : Fin (N+1) :=
  ⟨freq x d, Nat.lt_succ_of_le ((Fintype.card_subtype_le (fun a => x a = d)).trans
    ((Fintype.card_fin n).le.trans h))⟩

def Ordinary.code (a : Ordinary D N) : Counts D N :=
  (bounded a.outPort a.bound,bounded a.inPort a.bound)

noncomputable def readCounts (K : Future D F R) : Counts D N → R :=
  Function.extend Ordinary.code (fun a : Ordinary D N => K.ordinary a.outPort a.inPort) (fun _ => 0)

lemma readCounts_eq (K : Future D F R) (a : Ordinary D N) :
    K.readCounts a.code = (K.residual a.outPort a.inPort).permanent := by
  rw [ordinary_eq]
  apply Function.FactorsThrough.extend_apply
  intro b c he
  apply K.ordinary_compress
  · exact funext fun d => congrArg Fin.val (congrFun (congrArg Prod.fst he) d)
  · exact funext fun d => congrArg Fin.val (congrFun (congrArg Prod.snd he) d)

noncomputable def readSets (L : Future D G R) (s t : Finset D) : R :=
  if h : t.card = s.card then
    (L.residual (s.orderEmbOfFin rfl) (t.orderEmbOfFin h)).det else 0

lemma readSets_eq (L : Future D G R) (s t : Finset D) (hs : s.card = n) (ht : t.card = n) :
    L.readSets s t = (L.residual (s.orderEmbOfFin hs) (t.orderEmbOfFin ht)).det := by
  subst n
  simp [readSets,ht]

open scoped Classical in
noncomputable def factor (x y : Fin n → D) : R :=
  if Function.Injective x ∧ Function.Injective y then
    (-1 : R) ^ (inversions x + inversions y) else 0

theorem signed_compress (L : Future D G R) (x y : Fin n → D) :
    (L.residual x y).det = factor x y * L.readSets (types x) (types y) := by
  classical
  unfold factor
  split
  · next h =>
    rw [readSets_eq _ _ _ (size h.1) (size h.2)]
    exact L.sorted_det h.1 h.2
  · next h => rw [zero_mul,L.clash x y (not_and_or.mp h)]

noncomputable def decode (K : Future D F R) (L : Future D G R) (s : State D N) :=
  K.readCounts s.1 * L.readSets s.2.1 s.2.2

def encode (a : Ordinary D N) (x y : Fin n → D) : State D N :=
  (a.code,types x,types y)

theorem compress (K : Future D F R) (L : Future D G R) (a : Ordinary D N)
    (x y : Fin n → D) :
    (K.residual a.outPort a.inPort).permanent * (L.residual x y).det =
      factor x y * decode K L (encode a x y) := by
  simp only [decode,encode,readCounts_eq,signed_compress,mul_left_comm]

theorem state_count [Fintype D] (N : ℕ) :
    Fintype.card (State D N) = (N+1)^(2 * Fintype.card D) * 4^Fintype.card D := by
  classical
  simp only [State,Counts,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_finset, two_mul,pow_add,← mul_pow]

end SignedCover.Future
#print axioms SignedCover.Future.compress
#print axioms SignedCover.Future.state_count
