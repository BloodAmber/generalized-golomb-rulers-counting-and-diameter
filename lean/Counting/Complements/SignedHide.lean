import Counting.Complements.SignedAggregate

namespace SignedCover.Future
open Matrix Finset
variable {A D F G R : Type} {N : ℕ}

def History.map (f : A → D) (b : History A N) : History D N :=
  ⟨⟨b.plain.n,b.plain.bound,f ∘ b.plain.outPort,f ∘ b.plain.inPort⟩,
    b.n,f ∘ b.rows,f ∘ b.cols⟩

variable [CommRing R]

/-- Agreement is needed only for the pending ports, not for arbitrary labels. -/
lemma retag {K : Future A F R} {L : Future D F R} (f : A → D)
    {B : Type} (x y : B → A)
    (ho : ∀ a j, K.outgoing (x a) j = L.outgoing (f (x a)) j)
    (hi : ∀ a j, K.incoming j (y a) = L.incoming j (f (y a)))
    (hr : K.rest = L.rest) :
    K.residual x y = L.residual (f ∘ x) (f ∘ y) := by
  ext i j
  cases i <;> cases j <;> simp [residual,ho,hi,hr]

abbrev Tag (h : ℕ) := Fin (h+2)

def hide (T h s x : ℕ) : Tag h :=
  ⟨min (h+1) (x-(T-s)),by omega⟩

def reveal (T h s : ℕ) (z : Tag h) : ℕ := T-s+z.val

def edge (T h : ℕ) (z : Fin (h+1) → R) (x y : ℕ) : R :=
  if T ≤ x+y then if hk : x+y-T ≤ h then z ⟨x+y-T,by omega⟩ else 1 else 0

lemma hide_exact {T h s x y : ℕ} (z : Fin (h+1) → R) (hx : T-s ≤ x) (hy : s ≤ y) :
    edge T h z x y = edge T h z (reveal T h s (hide T h s x)) y := by
  by_cases he : x ≤ T-s+h
  · have eq : reveal T h s (hide T h s x) = x := by unfold reveal hide; simp only; omega
    rw [eq]
  · have e : reveal T h s (hide T h s x) = T-s+(h+1) := by unfold reveal hide; simp only; omega
    rw [e]
    unfold edge
    split_ifs <;> first | rfl | omega

lemma hide_next {T h s t x : ℕ} (hst : s ≤ t) (hx : T-s ≤ x) :
    hide T h t (reveal T h s (hide T h s x)) = hide T h t x := by
  ext
  simp only [hide,reveal]
  omega

def raw (T h : ℕ) (z : Fin (h+1) → R) (b : F → ℕ) (M : F → F → R) :
    Future ℕ F R := ⟨fun x j => edge T h z x (b j),fun j x => edge T h z x (b j),M⟩

def compact (T h s : ℕ) (z : Fin (h+1) → R) (b : F → ℕ) (M : F → F → R) :
    Future (Tag h) F R :=
  ⟨fun x j => edge T h z (reveal T h s x) (b j),
    fun j x => edge T h z (reveal T h s x) (b j),M⟩

lemma hide_matrix {T h s : ℕ} (z : Fin (h+1) → R) (b : F → ℕ) (M : F → F → R)
    (hb : ∀ j, s ≤ b j) {B : Type} (x y : B → ℕ)
    (hx : ∀ i, T-s ≤ x i) (hy : ∀ i, T-s ≤ y i) :
    (raw T h z b M).residual x y =
    (compact T h s z b M).residual (hide T h s ∘ x) (hide T h s ∘ y) :=
  retag _ _ _ (fun i j => hide_exact z (hx i) (hb j))
    (fun i j => hide_exact z (hy i) (hb j)) rfl

end SignedCover.Future
#print axioms SignedCover.Future.hide_matrix
#print axioms SignedCover.Future.hide_next
