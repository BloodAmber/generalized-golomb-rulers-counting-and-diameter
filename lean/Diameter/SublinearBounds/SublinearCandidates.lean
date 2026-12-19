import Diameter.Sublinear.SublinearChain
import Diameter.Superlinear.TwoEndings

namespace Sublinear
open Saturation Superlinear Adjacency Finset

lemma previous_hit {d k i : ℕ} (h : k < d) (g : List ℕ)
    (hm : d ∈ suffixSumsPlus k (g++[i])) :
    d-k ∈ suffixSumsPlus i g := by
  induction g with
  | nil =>
    simp [suffixSumsPlus] at hm ⊢
    omega
  | cons a g ih =>
    simp only [List.cons_append,suffixSumsPlus,List.mem_cons] at hm ⊢
    rcases hm with he | he
    · left
      simp only [List.sum_cons,List.sum_append,List.sum_singleton,List.sum_nil] at he ⊢
      omega
    · exact Or.inr (ih he)

def stripe (K x : ℕ) : Prop := 4*K ≤ 5*x ∧ 25*x ≤ 24*K

lemma suffix_floor {x d a b c : ℕ} (g : List ℕ)
    (hm : d ∈ suffixSumsPlus x (g++[a,b,c])) :
    d=x ∨ d=c+x ∨ d=b+c+x ∨ a+b+c+x ≤ d := by
  induction g with
  | nil =>
    simp [suffixSumsPlus] at hm
    omega
  | cons z g ih =>
    rw [List.cons_append,suffixSumsPlus,List.mem_cons] at hm
    rcases hm with h|h
    · simp only [List.sum_cons,List.sum_append,List.sum_nil] at h
      omega
    · exact ih h

namespace Settings
variable (s : Settings) {d : ℕ}

lemma two_choices {g : List ℕ} (hg : AdjOk (s.K+1) g) (S : Finset s.Letter)
    (h : ∀ x ∈ S, d ∈ suffixSumsPlus x.val g) : S.card ≤ 2 := by
  obtain ⟨i,j,hij⟩ := two_endings (d:=d) hg
  have hsub : S.image Subtype.val ⊆ ({i,j} : Finset ℕ) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hl,hr⟩ := mem_Icc.mp (s.index x)
    simp only [mem_insert,mem_singleton]
    exact hij _ hl (by omega) (h x hx)
  rw [← card_image_of_injective S Subtype.val_injective]
  exact (card_le_card hsub).trans (by simpa using card_insert_le i ({j} : Finset ℕ))

def candidates (d : ℕ) (g : List ℕ) (i : s.Letter) :=
  univ.filter (fun k : s.Letter =>
    s.K < i.val+k.val ∧ d ∈ suffixSumsPlus k.val g)

theorem one_choice {a b c : ℕ} (g : List ℕ) (i : s.Letter)
    (ha : stripe s.K a) (hb : stripe s.K b) (hc : stripe s.K c)
    (hd : 2*s.K < d) (hu : 10*d ≤ 21*s.K) :
    (s.candidates d (g++[a,b,c]) i).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x hx y hy
  have h1 := suffix_floor g (mem_filter.mp hx).2.2
  have h2 := suffix_floor g (mem_filter.mp hy).2.2
  have h3 := mem_Icc.mp (s.index x)
  have h4 := mem_Icc.mp (s.index y)
  unfold stripe at *
  exact Subtype.ext (by omega)

theorem previous_choices (k : s.Letter) {g : List ℕ} (hg : AdjOk (s.K+1) g)
    (hd : 2*s.K < d) :
    (univ.filter (fun i : s.Letter => k ∈ s.candidates d (g++[i.val]) i)).card ≤ 2 := by
  have hk := mem_Icc.mp (s.index k)
  apply s.two_choices (d:=d-k.val) hg
  intro i hi
  exact previous_hit (by omega) g (mem_filter.mp (mem_filter.mp hi).2).2.2

end Settings
end Sublinear
#print axioms Sublinear.Settings.one_choice
#print axioms Sublinear.Settings.previous_choices
