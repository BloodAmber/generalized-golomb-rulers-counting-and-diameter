import Std

/- The pair/triple mass bound of Part III, Section 4.
   Natural weights and a common denominator D give exact rational arithmetic.
   L lists the occupied positive letters. -/
namespace RulerMass

def total (L : List Nat) (f : Nat → Nat) := (L.map f).sum

theorem mono {L : List Nat} {f g : Nat → Nat}
    (h : ∀ x ∈ L, f x ≤ g x) : total L f ≤ total L g := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    exact Nat.add_le_add (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem plus (L : List Nat) (f g : Nat → Nat) :
    total L (fun x => f x + g x) = total L f + total L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem scale (L : List Nat) (k : Nat) (f : Nat → Nat) :
    total L (fun x => k * f x) = k * total L f := by
  induction L with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at *
    rw [ih]

theorem zeroTotal (L : List Nat) : total L (fun _ => 0) ≤ 0 := by
  induction L <;> simp_all [total]

def tailMass (L : List Nat) (a : Nat → Nat) (u : Nat) :=
  total L (fun x => if u < x then a x else 0)

def allowed (a : Nat → Nat) (T y x : Nat) :=
  if T ≤ x + y then a x else 0

theorem subset_ratio (L : List Nat) (a : Nat → Nat) (T y u : Nat) :
    let H := total L (allowed a T y)
    let W := total L (fun x => if x ≤ u then allowed a T y x else 0)
    let A := total L a
    A * W ≤ (A - tailMass L a u) * H := by
  intro H W A
  have ha : H ≤ A := by
    apply mono
    intro x _
    unfold allowed
    split <;> simp
  have hw : W ≤ H := by
    apply mono
    intro x _
    split <;> simp
  by_cases e : T ≤ u + 1 + y
  · have eq : H = W + tailMass L a u := by
      unfold H W tailMass
      rw [← plus]
      congr 1
      funext x
      by_cases hx : x ≤ u
      · simp [hx, Nat.not_lt.mpr hx]
      · have ex : T ≤ x + y := by omega
        simp [hx, Nat.lt_of_not_ge hx, allowed, ex]
    have ht : tailMass L a u ≤ A := by omega
    have hh := Nat.mul_le_mul_left (tailMass L a u) ha
    rw [Nat.sub_mul]
    have hrew : A * H = A * W + tailMass L a u * A := by
      rw [eq, Nat.mul_add, Nat.mul_comm A (tailMass L a u)]
    omega
  · have hz : W = 0 := by
      unfold W
      have eq : (fun x => if x ≤ u then allowed a T y x else 0) = fun _ => 0 := by
        funext x
        unfold allowed
        split
        · split <;> omega
        · rfl
      rw [eq]
      apply Nat.eq_zero_of_le_zero
      exact zeroTotal L
    simp [hz]

def pair (a : Nat → Nat) (T u x : Nat) :=
  if u < x then a x * a (T + u - x) else 0

def triple (a : Nat → Nat) (T u y x : Nat) :=
  if x ≤ u then allowed a T y x * a (T + u - (x + y)) else 0

-- a vanishes outside the alphabet. For a middle letter y, the scaled
-- triple contribution r y is defined by clearing its denominator H_y.
theorem short_mass (L : List Nat) (a r : Nat → Nat) (T u D peak : Nat)
    (bound : ∀ i, a i ≤ peak)
    (pos : ∀ y ∈ L, 0 < total L (allowed a T y))
    (clearDenom : ∀ y ∈ L, r y * total L (allowed a T y) =
        D * a y * total L (triple a T u y)) :
    D * total L (pair a T u) + total L r ≤ D * peak * total L a := by
  let A := total L a
  let F := tailMass L a u
  have hF : F ≤ A := by
    apply mono
    intro i _
    split <;> simp
  have hp : total L (pair a T u) ≤ peak * F := by
    unfold F tailMass
    rw [← scale]
    apply mono
    intro i _
    unfold pair
    split
    · rw [Nat.mul_comm peak]
      exact Nat.mul_le_mul_left _ (bound _)
    · simp
  have hr : total L r ≤ D * peak * (A - F) := by
    by_cases ha : A = 0
    · have emp : L = [] := by
        cases L with
        | nil => rfl
        | cons z zs =>
          have ht := pos z (by simp)
          have hl : total (z :: zs) (allowed a T z) ≤ total (z :: zs) a := by
            apply mono
            intro x _
            unfold allowed
            split <;> simp
          exact False.elim (by unfold A at ha; omega)
      rw [emp]
      simp [total]
    apply Nat.le_of_mul_le_mul_left (c := A) _ (by omega)
    rw [Nat.mul_comm A (D * peak * (A - F))]
    change A * total L r ≤ D * peak * (A - F) * total L a
    rw [← scale, ← scale]
    apply mono
    intro y hy
    let H := total L (allowed a T y)
    let W := total L (fun x => if x ≤ u then allowed a T y x else 0)
    have hw : total L (triple a T u y) ≤ peak * W := by
      unfold W
      rw [← scale]
      apply mono
      intro i _
      unfold triple
      split
      · rw [Nat.mul_comm peak]
        exact Nat.mul_le_mul_left _ (bound _)
      · simp
    have hs : A * W ≤ (A - F) * H := subset_ratio L a T y u
    apply Nat.le_of_mul_le_mul_right (c := H) _ (pos y hy)
    calc
      A * r y * H = A * (D * a y * total L (triple a T u y)) := by
        rw [Nat.mul_assoc, ← clearDenom y hy]
      _ ≤ A * (D * a y * (peak * W)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)
      _ = (D * peak * a y) * (A * W) := by ac_rfl
      _ ≤ (D * peak * a y) * ((A - F) * H) := Nat.mul_le_mul_left _ hs
      _ = D * peak * (A - F) * a y * H := by ac_rfl
  calc
    _ ≤ D * (peak * F) + D * peak * (A - F) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hp) hr
    _ = D * peak * total L a := by
      rw [← Nat.mul_assoc, ← Nat.mul_add, Nat.add_sub_of_le hF]

#print axioms subset_ratio
#print axioms short_mass
end RulerMass
