import Counting.Relative.ActivityError

noncomputable section
namespace RulerInterval.Activity
open Greedy Finset Real Relative Filter
open scoped Classical
variable {K n j : ℕ}

open LMTransfer Marks

def polynomial (S : Finset (Finset ℕ)) (z : ℂ) := ∑ A ∈ S, z ^ A.card

def trimmed (K n : ℕ) (z : ℂ) :=
  (if keep K 0 then (1:ℂ) else 0) +
  ∑ a ∈ range n, ∑ m ∈ (range n).filter (fun m => keep K (m+1)), ∑ D ∈ range n,
    if a+D < n then (short (horizon K) m D:ℂ) * z^(m+1) else 0

theorem transfer (K n : ℕ) (z : ℂ) :
    polynomial (band K (relaxed K n)) z = trimmed K n z := by
  let B := relaxed K n
  let L := fun m D => words (horizon K) m D (state (horizon K) [])
  have hB : ∀ A, A ∈ B ↔ A ⊆ range n ∧ test (horizon K) (differences (sorted A)) :=
    fun _ => cut_spec
  have hL := short_words (horizon K)
  let w := fun j : ℕ => if keep K j then z^j else 0
  let E := B.filter Finset.Nonempty
  have he : B = insert ∅ E := by
    ext A
    by_cases h : A = ∅
    · subst A
      simp [hB,sorted,differences,test]
    · simp [E,h,Finset.nonempty_iff_ne_empty]
  have h0 : (∅ : Finset ℕ) ∉ E := by simp [E]
  have hm : Set.MapsTo index E (↑(range n ×ˢ range n ×ˢ range n :
      Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) := by
    intro A ha
    obtain ⟨h1,h2,_⟩ := propertiesFor hB hL ha
    simp only [mem_coe,mem_product,mem_range,index]
    omega
  have hf (a m D : ℕ) :
      ∑ A ∈ E.filter (fun A => index A = (a,m,D)), w A.card =
        if keep K (m+1) then
          (if a+D < n then (short (horizon K) m D:ℂ)*z^(m+1) else 0) else 0 := by
    let F := E.filter (fun A => index A = (a,m,D))
    have hx : ∑ A ∈ F, w A.card = ∑ _A ∈ F, w (m+1) := by
      refine sum_congr rfl fun A ha => ?_
      obtain ⟨hm',hi⟩ := mem_filter.mp ha
      have hh := congrArg List.length (code_spec (mem_filter.mp hm').2).2
      rw [length_points,sorted,length_sort] at hh
      have hl : (code A).2.length = m := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hi
      rw [← hh,hl]
    rw [hx,sum_const,nsmul_eq_mul]
    have hc : F.card = if a+D < n then (L m D).card else 0 := fiberFor hB hL a m D
    rw [hc]
    by_cases h : keep K (m+1) <;> by_cases h' : a+D < n <;>
      simp [w,h,h',short,count_eq,L]
  have eq : polynomial (band K (relaxed K n)) z = ∑ A ∈ B, w A.card := by
    rw [polynomial,band,sum_filter]
  rw [eq,he,sum_insert h0,← sum_fiberwise_of_maps_to hm,sum_product,trimmed]
  simp only [card_empty,sum_product,hf]
  apply congrArg₂ (· + ·)
  · simp [w]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : keep K (m+1) <;> simp [h]

end RulerInterval.Activity
#print axioms RulerInterval.Activity.transfer
