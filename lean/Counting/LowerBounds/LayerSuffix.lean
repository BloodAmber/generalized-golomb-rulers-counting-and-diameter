import Counting.LowerBounds.BlendLong

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}

def near (k s : ℕ) (g : List ℕ) := ∃ d ∈ Ioc k (k+6*s), d ∈ suffixSumsPlus 0 g

lemma suffix_split (g : List ℕ) (x y a : ℕ) :
    a ∈ suffixSumsPlus x (g++[y]) ↔ a = x ∨ a ∈ suffixSumsPlus (y+x) g := by
  induction g with
  | nil => simp [suffixSumsPlus,or_comm]
  | cons z g ih =>
    rw [List.cons_append,suffixSumsPlus,List.mem_cons,ih,suffixSumsPlus,List.mem_cons]
    simp only [List.sum_cons,List.sum_append,List.sum_singleton,List.sum_nil,Nat.add_zero]
    rw [show z+(g.sum+y)+x=z+g.sum+(y+x) by omega]
    tauto

lemma suffix_shift (h : a ∈ suffixSumsPlus x g) :
    ∃ d ∈ suffixSumsPlus 0 g, a = d+x := by
  induction g with
  | nil => simp [suffixSumsPlus] at *; exact h
  | cons z g ih =>
    rw [suffixSumsPlus,List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨(z::g).sum,by simp [suffixSumsPlus],rfl⟩
    obtain ⟨d,hd,he⟩ := ih h
    exact ⟨d,by simp [suffixSumsPlus,hd],he⟩

lemma unique_short (hg : AdjOk (k+1) g) (hz : z ∈ suffixSumsPlus 0 g)
    (hp : 0 < z) (hu : z ≤ k) : z = g.getLast?.getD 0 := by
  induction g with
  | nil => simp [suffixSumsPlus] at hz; omega
  | cons i g ih =>
    cases g with
    | nil => simp [suffixSumsPlus] at hz; simp; omega
    | cons j g =>
      have := hg.1
      rw [suffixSumsPlus,List.mem_cons] at hz
      simp only [List.sum_cons] at hz
      have hh := ih hg.2 (hz.resolve_left (by omega))
      simpa using hh

lemma unique_hit (hg : AdjOk (k+1) g) (hn : ¬ near k s g)
    (hl : 2*k+2 ≤ a) (hu : a ≤ 2*k+6*s)
    (hx : x ≤ k+s) (hy : y+s ≤ k) (had : k < y+x)
    (hh : a ∈ suffixSumsPlus x (g++[y])) :
    x = a-y-g.getLast?.getD 0 := by
  have hh' := ((suffix_split g x y a).mp hh).resolve_left (by omega)
  obtain ⟨d,hd,he⟩ := suffix_shift hh'
  have hd' : d ≤ k := by
    by_contra! h
    exact hn ⟨d,mem_Ioc.mpr ⟨h,by omega⟩,hd⟩
  have := unique_short hg hd (by omega) hd'
  omega

end RulerInterval.Layers
#print axioms RulerInterval.Layers.unique_hit
