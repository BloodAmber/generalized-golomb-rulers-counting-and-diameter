import Counting.Complements.SignedContinue

namespace SignedCover.Future
open Finset
variable {T h s N : ℕ} {C I R : Type} [CommRing R] {f g : C → ℕ}

/-- Sum the recursively evaluated two-port histories. The sizes of the
future color classes and their edge tables may depend on the coloring. -/
theorem recursive_sweep (H : I → History ℕ N) (a : Finset I) (w : I → R)
    (t : Finset C) (b : C → R) (z : Fin (h+1) → R)
    (u : ∀ c, Fin (f c) → ℕ) (v : ∀ c, Fin (g c) → ℕ)
    (M : ∀ c, Fin (f c) → Fin (f c) → R) (L : ∀ c, Fin (g c) → Fin (g c) → R)
    (ha : ∀ i ∈ a, (H i).high (T-s))
    (hu : ∀ c ∈ t, ∀ j, s ≤ u c j) (hv : ∀ c ∈ t, ∀ j, s ≤ v c j)
    (hm : ∀ c ∈ t, ∀ j, M c j j = 0) (hl : ∀ c ∈ t, ∀ j, L c j j = 0) :
    (∑ i ∈ a, w i * ∑ c ∈ t, b c *
      ((raw T h z (u c) (M c)).continueWith (H i).plain.outPort (H i).plain.inPort
          (Equiv.refl _) false *
        (raw T h z (v c) (L c)).continueWith (H i).rows (H i).cols (Equiv.refl _) true)) =
    combine (fun i => (H i).map (hide T h s)) a w t b
      (fun c => compact T h s z (u c) (M c)) (fun c => compact T h s z (v c) (L c)) := by
  refine Eq.trans ?_ (band_aggregate (F:=fun c => Fin (f c)) (G:=fun c => Fin (g c))
    H a w t b z u v M L ha hu hv)
  refine sum_congr rfl fun i _ => congrArg (w i * ·) (sum_congr rfl fun c hc => ?_)
  rw [continuation _ _ _ _ (hm c hc),continuation _ _ _ _ (hl c hc)]
  rfl

end SignedCover.Future
#print axioms SignedCover.Future.recursive_sweep
