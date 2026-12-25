import Counting.Complements.SignedState

namespace SignedCover.Future
open Finset Matrix

/-- A history records only its residual ports. The previous cofactor signs
and weights are supplied separately. -/
structure History (D : Type) (N : ℕ) where
  plain : Ordinary D N
  n : ℕ
  rows : Fin n → D
  cols : Fin n → D

variable {D R I C : Type} [LinearOrder D] [Fintype D] [CommRing R] {N : ℕ}

def History.state (h : History D N) := encode h.plain h.rows h.cols

noncomputable def aggregate (s : Finset I) (H : I → History D N) (w : I → R)
    (z : State D N) : R :=
  ∑ i ∈ s with (H i).state = z, w i * factor (H i).rows (H i).cols

variable {F G : C → Type} [∀ c, Fintype (F c)] [∀ c, DecidableEq (F c)]
  [∀ c, Fintype (G c)] [∀ c, DecidableEq (G c)]

/-- Each remaining coloring has its own two matrices and may have a
different number of future vertices on each side. -/
theorem aggregate_eq (s : Finset I) (H : I → History D N) (w : I → R)
    (t : Finset C) (b : C → R) (K : ∀ c, Future D (F c) R) (L : ∀ c, Future D (G c) R) :
    (∑ i ∈ s, w i * ∑ c ∈ t, b c *
      (((K c).residual (H i).plain.outPort (H i).plain.inPort).permanent *
        ((L c).residual (H i).rows (H i).cols).det)) =
    ∑ z : State D N, aggregate s H w z * ∑ c ∈ t, b c * decode (K c) (L c) z := by
  rw [← sum_fiberwise_of_maps_to (g:=fun i => (H i).state)
    (t:=univ) (fun i _ => mem_univ _) (fun i => w i * ∑ c ∈ t, b c *
      (((K c).residual (H i).plain.outPort (H i).plain.inPort).permanent *
        ((L c).residual (H i).rows (H i).cols).det)) (s:=s)]
  refine sum_congr rfl fun z _ => ?_
  rw [aggregate,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← (mem_filter.mp hi).2,mul_sum,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [compress]
  unfold History.state
  ring

end SignedCover.Future
#print axioms SignedCover.Future.aggregate_eq
