import Counting.Complements.SignedHide
import Counting.Complements.SignedGrouped

namespace SignedCover.Future

open Matrix Finset
variable {T h s N : ℕ} {C I R : Type} [CommRing R]

def History.high (b : History ℕ N) (m : ℕ) : Prop :=
  (∀ i, m ≤ b.plain.outPort i) ∧ (∀ i, m ≤ b.plain.inPort i) ∧
  (∀ i, m ≤ b.rows i) ∧ (∀ i, m ≤ b.cols i)

variable {F G : C → Type} [∀ c, Fintype (F c)] [∀ c, DecidableEq (F c)]
  [∀ c, Fintype (G c)] [∀ c, DecidableEq (G c)]

noncomputable def combine {D : Type} [LinearOrder D] [Fintype D] (H : I → History D N)
    (a : Finset I) (w : I → R) (t : Finset C) (b : C → R)
    (K : ∀ c, Future D (F c) R) (L : ∀ c, Future D (G c) R) :=
  ∑ q : State D N, aggregate a H w q * ∑ c ∈ t, b c * decode (K c) (L c) q

/-- Conditional on a cut, labels above the visible interval can be merged
before summing over possible future colorings. The coefficients may already
include the signs of previously removed rows and columns. -/
theorem band_aggregate (H : I → History ℕ N) (a : Finset I) (w : I → R)
    (t : Finset C) (b : C → R) (z : Fin (h+1) → R)
    (u : ∀ c, F c → ℕ) (v : ∀ c, G c → ℕ)
    (M : ∀ c, F c → F c → R) (L : ∀ c, G c → G c → R)
    (ha : ∀ i ∈ a, (H i).high (T-s))
    (hu : ∀ c ∈ t, ∀ j, s ≤ u c j) (hv : ∀ c ∈ t, ∀ j, s ≤ v c j) :
    (∑ i ∈ a, w i * ∑ c ∈ t, b c *
      (((raw T h z (u c) (M c)).residual (H i).plain.outPort (H i).plain.inPort).permanent *
        ((raw T h z (v c) (L c)).residual (H i).rows (H i).cols).det)) =
    combine (fun i => (H i).map (hide T h s)) a w t b
      (fun c => compact T h s z (u c) (M c)) (fun c => compact T h s z (v c) (L c)) := by
  have he := aggregate_eq (F:=F) (G:=G) a (fun i => (H i).map (hide T h s)) w t b
    (fun c => compact T h s z (u c) (M c)) (fun c => compact T h s z (v c) (L c))
  refine Eq.trans ?_ he
  refine sum_congr rfl fun i hi => congrArg (w i * ·) (sum_congr rfl fun c hc => ?_)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha i hi
  rw [hide_matrix z _ _ (hu c hc) _ _ h₁ h₂,hide_matrix z _ _ (hv c hc) _ _ h₃ h₄]
  rfl

/-- Add h+1 hit counters with values from 0 through m. -/
theorem band_states (h N m : ℕ) :
    Fintype.card (State (Tag h) N × (Fin (h+1) → Fin (m+1))) =
      (N+1)^(2*(h+2)) * 4^(h+2) * (m+1)^(h+1) := by
  simp only [State,Counts,Tag,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_finset]
  rw [two_mul,pow_add (N+1) (h+2) (h+2),← mul_pow (2 : ℕ) 2]
  rfl

end SignedCover.Future
#print axioms SignedCover.Future.band_aggregate
#print axioms SignedCover.Future.band_states
