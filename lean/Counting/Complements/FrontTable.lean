import Counting.Complements.BandLaw

namespace ComplementPairs.Stage
open Adjacency Finset
noncomputable section

def label (T c : ℕ) {h : ℕ} (i : Fin (h+1)) : ℕ :=
  if i.val = 0 then 0 else T - c + i.val

abbrev Code (h m : ℕ) := Fin (h+1) → Fin (h+1) → Fin (m+2)

private def freeStep (T d u v a b : ℕ) : ℕ := by
  classical
  exact if free T a ∧ free T b ∧ shade T d a = u ∧ shade T d b = v then 1 else 0

private def walkNat (f : ℕ → ℕ → ℕ) (a : ℕ) : List ℕ → ℕ
  | [] => f a 0
  | b :: l => f a b + walkNat f b l

def encode (T c h m : ℕ) (w : List ℕ) : Code h m :=
  fun i j =>
    ⟨min (walkNat (freeStep T (c - h) (label T c i) (label T c j)) 0 w) (m + 1),
      Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

def unpack (T c : ℕ) {h m : ℕ} (a : Code h m) (g : Cost) : ℝ :=
  ∑ i : Fin (h+1), ∑ j : Fin (h+1), ((a i j).val : ℝ) * g (label T c i) (label T c j)

private lemma walkNat_le (f : ℕ → ℕ → ℕ) (hf : ∀ x y, f x y ≤ 1) (a : ℕ) (w : List ℕ) :
    walkNat f a w ≤ w.length + 1 := by
  induction w generalizing a with
  | nil => simpa [walkNat] using hf a 0
  | cons b l ih =>
    simp only [walkNat, List.length_cons]
    have h1 := hf a b
    have h2 := ih b
    omega

private lemma walkNat_cast (f : ℕ → ℕ → ℕ) (a : ℕ) (w : List ℕ) :
    (walkNat f a w : ℝ) = walk (fun x y => (f x y : ℝ)) a w := by
  induction w generalizing a with
  | nil => rfl
  | cons b l ih => simp [walkNat, walk, ih]

private lemma state_atom (T d u v : ℕ) (w : List ℕ) :
    (walkNat (freeStep T d u v) 0 w : ℝ) = state T d w (atom u v) (fun _ _ => 0) := by
  rw [walkNat_cast]
  unfold state
  congr 1
  funext a b
  classical
  simp only [freeStep, toll, atom, ite_self, add_zero]
  by_cases hf : free T a ∧ free T b
  · by_cases hs : shade T d a = u ∧ shade T d b = v
    · simp [hf, hs]
    · simp [hf, hs]
  · have : ¬(free T a ∧ free T b ∧ shade T d a = u ∧ shade T d b = v) := by tauto
    simp [hf, this]

private lemma walk_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ → ℝ) (a : ℕ) (w : List ℕ) :
    walk (fun x y => ∑ i ∈ s, f i x y) a w = ∑ i ∈ s, walk (f i) a w := by
  induction w generalizing a with
  | nil => rfl
  | cons b l ih => simp [walk, ih, Finset.sum_add_distrib]

private lemma walk_mul_right (c : ℝ) (f : ℕ → ℕ → ℝ) (a : ℕ) (w : List ℕ) :
    walk (fun x y => f x y * c) a w = walk f a w * c := by
  induction w generalizing a with
  | nil => rfl
  | cons b l ih => simp [walk, ih, add_mul]

private lemma state_sum {ι : Type*} (T d : ℕ) (w : List ℕ) (s : Finset ι) (f : ι → Cost) :
    state T d w (fun a b => ∑ i ∈ s, f i a b) (fun _ _ => 0) =
      ∑ i ∈ s, state T d w (f i) (fun _ _ => 0) := by
  unfold state
  have ht : toll T d (fun a b => ∑ i ∈ s, f i a b) (fun _ _ => 0) =
      fun a b => ∑ i ∈ s, toll T d (f i) (fun _ _ => 0) a b := by
    funext a b
    classical
    simp only [toll, ite_self, add_zero]
    split_ifs <;> simp
  rw [ht, walk_sum]

private lemma state_mul_right (T d : ℕ) (w : List ℕ) (f : Cost) (r : ℝ) :
    state T d w (fun a b => f a b * r) (fun _ _ => 0) =
      state T d w f (fun _ _ => 0) * r := by
  unfold state
  have ht : toll T d (fun a b => f a b * r) (fun _ _ => 0) =
      fun a b => toll T d f (fun _ _ => 0) a b * r := by
    funext a b
    classical
    simp only [toll, ite_self, add_zero]
    split_ifs <;> ring
  rw [ht, walk_mul_right]

private lemma label_injective {T c h : ℕ} : Function.Injective (label T c (h := h)) := by
  intro i j hij
  unfold label at hij
  ext
  split_ifs at hij <;> omega

private lemma exists_label {T c h a : ℕ} (hc : h < c) (hu : 2 * c ≤ T)
    (ha : a = 0 ∨ (T - c < a ∧ a ≤ T - (c - h))) :
    ∃ i : Fin (h + 1), label T c i = a := by
  rcases ha with rfl | ⟨h1, h2⟩
  · exact ⟨⟨0, Nat.succ_pos h⟩, by simp [label]⟩
  · refine ⟨⟨a - (T - c), by omega⟩, ?_⟩
    unfold label
    simp only
    rw [if_neg (by omega)]
    omega

lemma unpack_eq {T c h m : ℕ} {w : List ℕ} (hm : w.length ≤ m)
    (hs : ∀ f g : Cost,
      (∀ a b, (a=0 ∨ (T-c < a ∧ a ≤ T-(c-h))) → (b=0 ∨ (T-c < b ∧ b ≤ T-(c-h))) → f a b = g a b) →
      state T (c-h) w f (fun _ _ => 0) = state T (c-h) w g (fun _ _ => 0))
    (hc : h < c) (hu : 2*c ≤ T) (g : Cost) :
    unpack T c (encode T c h m w) g = state T (c-h) w g (fun _ _ => 0) := by
  let g' : Cost := fun a b =>
    ∑ i : Fin (h+1), ∑ j : Fin (h+1),
      atom (label T c i) (label T c j) a b * g (label T c i) (label T c j)
  have h1 : unpack T c (encode T c h m w) g = state T (c-h) w g' (fun _ _ => 0) := by
    unfold unpack
    rw [state_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [state_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [state_mul_right, ← state_atom]
    congr 2
    unfold encode
    have hle : walkNat (freeStep T (c - h) (label T c i) (label T c j)) 0 w ≤ m + 1 := by
      have := walkNat_le (freeStep T (c - h) (label T c i) (label T c j))
        (fun x y => by classical unfold freeStep; split_ifs <;> omega) 0 w
      omega
    exact Nat.min_eq_left hle
  rw [h1]
  apply hs g' g
  intro a b ha hb
  obtain ⟨i₀, rfl⟩ := exists_label hc hu ha
  obtain ⟨j₀, rfl⟩ := exists_label hc hu hb
  dsimp only [g']
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp [atom]
    · intro j _ hj
      have : label T c j₀ ≠ label T c j := fun h' => hj (label_injective h').symm
      simp [atom, this]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    have : label T c i₀ ≠ label T c i := fun h' => hi (label_injective h').symm
    simp [atom, this]
  · intro h'; exact (h' (Finset.mem_univ _)).elim

def fromState (T c h m : ℕ) (R : State) : Code h m :=
  fun i j => ⟨min ⌊R (atom (label T c i) (label T c j)) (fun _ _ => 0)⌋₊ (m+1),
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

lemma fromState_eq (T c h m : ℕ) (w : List ℕ) :
    fromState T c h m (state T (c-h) w) = encode T c h m w := by
  funext i j
  apply Fin.ext
  simp only [fromState,encode,← state_atom,Nat.floor_natCast]

end
end ComplementPairs.Stage

#print axioms ComplementPairs.Stage.unpack_eq
#print axioms ComplementPairs.Stage.fromState_eq
