import Counting.Complements.BandLaw

namespace ComplementPairs.Stage
open Adjacency
noncomputable section

abbrev Slots := Cost → ℝ

def pool (T d : ℕ) (w : List ℕ) : Slots := fun g => state T d w g (fun _ _ => 0)

lemma start_pool {T c d : ℕ} (hd : 0 < d) (hc : d ≤ c) (hu : 2*c ≤ T)
    {w : List ℕ} (he : ∀ a ∈ w, stage T a < c) (g k : Cost) :
    state T d w g (fun a b => if c ≤ a ∧ c ≤ b then k a b else 0) =
    pool T d w (fun a b => g a b + if a ≠ 0 ∧ b ≠ 0 then k a b else 0) := by
  classical
  unfold pool state
  apply walk_congr
  intro a ha b hb
  have hst : ∀ x ∈ (0 :: w ++ [0]), stage T x < c := by
    intro x hx
    simp at hx
    rcases hx with rfl | hx | rfl
    · unfold stage; omega
    · exact he x hx
    · unfold stage; omega
  have hsa := hst a ha
  have hsb := hst b hb
  have hiff : ∀ x, stage T x < c → d ≤ stage T x → (c ≤ x ↔ free T x) := by
    intro x hx hdx
    unfold stage at hx hdx
    unfold free
    omega
  unfold toll
  simp only [ite_self, add_zero]
  by_cases hfa : free T a ∧ free T b
  · rw [if_pos hfa, if_pos hfa]
    by_cases hda : d ≤ stage T a ∧ d ≤ stage T b
    · have h1 : shade T d a = a := if_pos hda.1
      have h2 : shade T d b = b := if_pos hda.2
      have hne1 : shade T d a ≠ 0 := (shade_ne hd).mpr hda.1
      have hne2 : shade T d b ≠ 0 := (shade_ne hd).mpr hda.2
      have hca : c ≤ a := (hiff a hsa hda.1).mpr hfa.1
      have hcb : c ≤ b := (hiff b hsb hda.2).mpr hfa.2
      rw [if_pos hda, if_pos ⟨hca, hcb⟩, if_pos ⟨hne1, hne2⟩, h1, h2]
    · have hne : ¬ (shade T d a ≠ 0 ∧ shade T d b ≠ 0) := by
        rwa [shade_ne hd, shade_ne hd]
      rw [if_neg hda, if_neg hne, add_zero]
  · rw [if_neg hfa, if_neg hfa, zero_add]
    by_cases hda : d ≤ stage T a ∧ d ≤ stage T b
    · have hnc : ¬ (c ≤ a ∧ c ≤ b) := by
        intro hcab
        exact hfa ⟨(hiff a hsa hda.1).mp hcab.1, (hiff b hsb hda.2).mp hcab.2⟩
      rw [if_pos hda, if_neg hnc]
    · rw [if_neg hda]

lemma pool_support {T c d : ℕ} (hd : 0 < d) (hc : d ≤ c) (hu : 2*c ≤ T)
    {w : List ℕ} (he : ∀ a ∈ w, stage T a < c) {f g : Cost}
    (h : ∀ a b, (a=0 ∨ (T-c < a ∧ a ≤ T-d)) → (b=0 ∨ (T-c < b ∧ b ≤ T-d)) → f a b = g a b) :
    pool T d w f = pool T d w g := by
  classical
  unfold pool state
  apply walk_congr
  intro a ha b hb
  have hst : ∀ x ∈ (0 :: w ++ [0]), stage T x < c := by
    intro x hx
    simp at hx
    rcases hx with rfl | hx | rfl
    · unfold stage; omega
    · exact he x hx
    · unfold stage; omega
  have hsupp : ∀ x, stage T x < c → free T x →
      shade T d x = 0 ∨ (T - c < shade T d x ∧ shade T d x ≤ T - d) := by
    intro x hx hfx
    unfold shade
    split
    next hdx =>
      right
      unfold stage at hx hdx
      unfold free at hfx
      omega
    next => left; rfl
  unfold toll
  simp only [ite_self, add_zero]
  by_cases hfa : free T a ∧ free T b
  · rw [if_pos hfa, if_pos hfa]
    exact h _ _ (hsupp a (hst a ha) hfa.1) (hsupp b (hst b hb) hfa.2)
  · rw [if_neg hfa, if_neg hfa]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.start_pool
#print axioms ComplementPairs.Stage.pool_support
