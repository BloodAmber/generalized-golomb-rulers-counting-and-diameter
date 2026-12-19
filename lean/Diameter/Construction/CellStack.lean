import Diameter.Construction.CellRealization
noncomputable section
namespace RulerGrid
open Finset Classical
variable {W G : ℕ} {P A : Finset ℕ}

lemma pairs_card (A : Finset ℕ) (d : ℕ) : pairs A d ≤ A.card := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [← energy_count,energy,show (A.card:ℝ) = ∑ _x ∈ A, (1:ℝ) by simp]
  apply sum_le_sum
  intro x _
  by_cases h : x+d ∈ A
  · rw [sum_eq_single_of_mem _ h]
    · split_ifs <;> norm_num
    intro y _ hy
    split_ifs <;> first | rfl | omega
  · rw [sum_eq_zero (fun y hy => by
      have ht : x < y → y-x ≠ d := fun h' he => h (by rwa [show x+d=y by omega])
      by_cases hxy : x < y
      · simp [hxy,ht hxy]
      · simp [hxy])]
    norm_num

def join (P A : Finset ℕ) (L : ℕ) := P ∪ A.image (L+·)

lemma separated (hp : P ⊆ range W) (A : Finset ℕ) (G : ℕ) :
    Disjoint P (A.image (W+G+·)) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨y,_,rfl⟩ := mem_image.mp hy
  have := mem_range.mp (hp hx)
  omega

lemma join_pairs (hp : P ⊆ range W) (A : Finset ℕ) {k : ℕ} (hk : k ≤ G) :
    (pairs (join P A (W+G)) k:ℝ) = (pairs P k:ℝ)+(pairs A k:ℝ) := by
  let L := W+G
  have hi : Function.Injective (L+·) := fun _ _ he => Nat.add_left_cancel he
  have hd := separated hp A G
  simp only [← energy_count,energy,join]
  rw [sum_union hd,sum_image hi.injOn]
  congr 1
  · apply sum_congr rfl
    intro x hx
    have ht := mem_range.mp (hp hx)
    rw [sum_union hd,sum_image hi.injOn,sum_eq_zero (s:=A),add_zero]
    intro y _
    unfold L
    simp [show W+G+y-x ≠ k by omega]
  · apply sum_congr rfl
    intro x _
    rw [sum_union hd,sum_image hi.injOn,sum_eq_zero (s:=P),zero_add]
    · simp [Nat.add_sub_add_left]
    intro y hy
    have ht := mem_range.mp (hp hy)
    unfold L
    simp [show ¬ W+G+x < y by omega]

theorem stack (W G : ℕ) (hg : 1 ≤ G) (l : List (Finset ℕ))
    (hl : ∀ P ∈ l, P ∈ patterns W) :
    ∃ A ⊆ range (l.length*(W+G)), spaced A 2 ∧
      A.card = (l.map Finset.card).sum ∧ ∀ k ≤ G,
      (pairs A k:ℝ) = (l.map fun P => (pairs P k:ℝ)).sum := by
  induction l with
  | nil =>
    refine ⟨∅,by simp,by simp [spaced],by simp,fun k _ => ?_⟩
    simp [pairs,Marks.sorted,Marks.differences]
  | cons P l ih =>
    obtain ⟨A,ha,hs,hc,hd⟩ := ih (fun Q hQ => hl Q (by simp [hQ]))
    obtain ⟨hp,hp'⟩ := mem_filter.mp (hl P (by simp))
    have hp := mem_powerset.mp hp
    refine ⟨join P A (W+G),?_,?_,?_,?_⟩
    · intro x hx
      rw [mem_range,List.length_cons,Nat.succ_mul]
      rcases mem_union.mp hx with hx|hx
      · have := mem_range.mp (hp hx); omega
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        have := mem_range.mp (ha hy)
        omega
    · intro x hx y hy hxy
      rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
      · exact hp' _ hx _ hy hxy
      · obtain ⟨z,_,rfl⟩ := mem_image.mp hy
        have := mem_range.mp (hp hx)
        omega
      · obtain ⟨z,_,rfl⟩ := mem_image.mp hx
        have := mem_range.mp (hp hy)
        omega
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
        have := hs a ha b hb (by omega)
        omega
    · rw [join,card_union_of_disjoint (separated hp A G),
        card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),hc]
      simp
    · intro k hk
      rw [join_pairs hp A hk,hd k hk]
      simp

end RulerGrid
#print axioms RulerGrid.stack
#print axioms RulerGrid.pairs_card
