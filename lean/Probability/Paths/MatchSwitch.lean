import Mathlib.Tactic
import Probability.Euler.TourFiber

noncomputable section
open Classical Finset
namespace TourFiber.Match
variable {X Y C : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq C]
variable {a : X → C} {b : Y → C}
variable (A : Finset X) (P : X → Y → Prop)

def hits (p : Maps a b) := A.filter fun x => P x (p.val x)
def level (a : X → C) (b : Y → C) (k : ℕ) :=
  univ.filter (fun p : Maps a b => k ≤ (hits A P p).card)
def fiber (a : X → C) (x : X) := univ.filter fun y => a x = a y

def exchange (p : Maps a b) (x y : X) (h : a x = a y) : Maps a b :=
  ⟨(Equiv.swap x y).trans p.val, fun i => by
    rw [Equiv.trans_apply, p.property]
    by_cases hi : i = x
    · simp [hi,h]
    by_cases hj : i = y
    · simp [hj,h]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]⟩

omit [Fintype X] [Fintype Y] [DecidableEq C] in
lemma loses (p : Maps a b) (x y : X) (h : a x = a y) :
    (hits A P p).card ≤ (hits A P (exchange p x y h)).card + (if y ∈ A then 2 else 1) := by
  let T := hits A P (exchange p x y h)
  have hs : hits A P p ⊆ insert x (insert y T) := by
    intro i hi
    by_cases hx : i = x
    · simp [hx]
    by_cases hy : i = y
    · simp [hy]
    have h0 : i ∈ T := by
      simpa [T,hits,exchange,Equiv.swap_apply_of_ne_of_ne hx hy] using hi
    exact mem_insert_of_mem (mem_insert_of_mem h0)
  split
  · exact (card_le_card hs).trans (by
      have := card_insert_le x (insert y T)
      have := card_insert_le y T
      change _ ≤ T.card + 2
      omega)
  · rename_i hy
    have hs' : hits A P p ⊆ insert x T := by
      intro i hi
      have hne : i ≠ y := fun he => hy (he ▸ (mem_filter.mp hi).1)
      simpa [hne] using hs hi
    exact (card_le_card hs').trans (card_insert_le _ _)

omit [Fintype X] [Fintype Y] [DecidableEq C] in
lemma recover (x : X) (hP : ∀ y z, P x y → P x z → y = z)
    (p q : Maps a b) (y z : X) (hy : a x = a y) (hz : a x = a z)
    (hp : P x (p.val x)) (hq : P x (q.val x))
    (he : exchange p x y hy = exchange q x z hz) : p = q ∧ y = z := by
  have hey : (exchange p x y hy).val y = p.val x := by simp [exchange]
  have hez : (exchange q x z hz).val z = q.val x := by simp [exchange]
  rw [he] at hey
  have heq := (exchange q x z hz).val.injective (hey.trans ((hP _ _ hp hq).trans hez.symm))
  subst z
  refine ⟨Subtype.ext ?_,rfl⟩
  ext i
  have e := congrArg (fun s : Maps a b => s.val (Equiv.swap x y i)) he
  simpa [exchange] using e

#print axioms loses
#print axioms recover

lemma slot_count (x : X) (hP : ∀ y z, P x y → P x z → y = z) (D : Finset X)
    (hc : ∀ y ∈ D, a x = a y) (k j : ℕ)
    (hk : ∀ y ∈ D, j + (if y ∈ A then 2 else 1) ≤ k) :
    ((level A P a b k).filter (fun p => x ∈ hits A P p)).card * D.card ≤
      (level A P a b j).card := by
  rw [← card_product]
  let f (s : Maps a b × X) := if h : a x = a s.2 then exchange s.1 x s.2 h else s.1
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨p,y⟩ h
    obtain ⟨hp,hy⟩ := mem_product.mp h
    have he := hc y hy
    have h1 : k ≤ (hits A P p).card := (mem_filter.mp (mem_filter.mp hp).1).2
    have h2 := loses A P p x y he
    have h3 := hk y hy
    simp only [f, dif_pos he]
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  · rintro ⟨p,y⟩ hp ⟨q,z⟩ hq he
    obtain ⟨hp,hy⟩ := mem_product.mp hp
    obtain ⟨hq,hz⟩ := mem_product.mp hq
    simp only [f, dif_pos (hc y hy), dif_pos (hc z hz)] at he
    obtain ⟨rfl,rfl⟩ := recover P x hP p q y z (hc y hy) (hc z hz)
      (mem_filter.mp (mem_filter.mp hp).2).2 (mem_filter.mp (mem_filter.mp hq).2).2 he
    rfl

lemma level_step (a : X → C) (b : Y → C) (hP : ∀ x ∈ A, ∀ y z, P x y → P x z → y = z)
    (D : X → Finset X) (hc : ∀ x ∈ A, ∀ y ∈ D x, a x = a y)
    (hd : ∀ x ∈ A, 0 < (D x).card) (k j : ℕ)
    (hk : ∀ x ∈ A, ∀ y ∈ D x, j + (if y ∈ A then 2 else 1) ≤ k) :
    (level A P a b k).card * (k : ℝ) ≤
      (level A P a b j).card * ∑ x ∈ A, (1 : ℝ)/(D x).card := by
  let T := level A P a b k
  let H (x : X) := T.filter fun p => x ∈ hits A P p
  have hsum : T.card * k ≤ ∑ x ∈ A, (H x).card := by
    calc
      _ = ∑ _p ∈ T, k := by simp
      _ ≤ ∑ p ∈ T, (hits A P p).card := sum_le_sum fun p hp => (mem_filter.mp hp).2
      _ = _ := by
        have eq (p : Maps a b) : (hits A P p).card =
            ∑ x ∈ A, if x ∈ hits A P p then 1 else 0 := by
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (show hits A P p ⊆ A from filter_subset _ _)]
          simp
        simp_rw [eq]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => by simp [H]
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr hsum
  rw [Nat.cast_mul, Nat.cast_sum] at h1
  rw [mul_sum]
  refine h1.trans (sum_le_sum fun x hx => ?_)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by exact_mod_cast hd x hx : (0:ℝ) < (D x).card)]
  exact_mod_cast (slot_count (b:=b) A P x (hP x hx) (D x) (hc x hx) k j (hk x hx))

#print axioms level_step

def mean (a : X → C) := ∑ x ∈ A, (1 : ℝ) / (fiber a x).card

lemma level_power (a : X → C) (b : Y → C) (hP : ∀ x ∈ A, ∀ y z, P x y → P x z → y = z)
    (δ : ℝ) (hd : 0 ≤ δ) (r k : ℕ) (hk : 2*r ≤ k)
    (hm : mean A a ≤ δ * ((k : ℝ) - 2*r + 2)) :
    ((level A P a b k).card : ℝ) ≤ Fintype.card (Maps a b) * δ^r := by
  induction r generalizing k with
  | zero => simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_univ (level A P a b k))
  | succ r ih =>
    have h2 : 2 ≤ k := by omega
    have hh := level_step A P a b hP (fiber a)
      (fun _ _ _ hy => (mem_filter.mp hy).2)
      (fun x _ => card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
      k (k-2) (fun _ _ _ _ => by split <;> omega)
    have he : ((k-2 : ℕ) : ℝ) = k - 2 := by rw [Nat.cast_sub h2]; norm_num
    have hi := ih (k-2) (by omega) (by rw [he]; push_cast at hm; linarith)
    have hm' : mean A a ≤ δ * k := hm.trans (mul_le_mul_of_nonneg_left
      (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) r]) hd)
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < k by exact_mod_cast (by omega : 0 < k))
    refine hh.trans ?_
    rw [pow_succ, ← mul_assoc, mul_assoc _ δ]
    exact mul_le_mul hi hm' (by positivity) (by positivity)

#print axioms level_power
end TourFiber.Match
