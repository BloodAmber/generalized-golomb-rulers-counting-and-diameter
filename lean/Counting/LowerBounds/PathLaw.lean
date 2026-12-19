import Counting.LowerBounds.VisitDistances

namespace RulerInterval
open Finset RulerScaling WordMass Real
noncomputable section
variable {K L : ℕ}
local notation "D" => Icc L K
local notation "P" => transitionKernel (K+1) (stockR K L)
local notation "M" => stationaryMass K (inventory K L)
local notation "d" => degree K L

open Adjacency
local notation "B" => stockR K L
local notation "Z" => totalMass (K+1) B

lemma support (hl : 1 ≤ L) (hu : L ≤ K) (g : List ℕ) (hg : ∀ i ∈ g, i ∈ D) :
    0 ≤ transProd (K+1) B g ∧ (transProd (K+1) B g ≠ 0 → AdjOk (K+1) g) := by
  induction g with
  | nil => simp [transProd,AdjOk]
  | cons x xs ih =>
    cases xs with
    | nil => simp [transProd,AdjOk]
    | cons y ys =>
      have hx := hg x (by simp)
      have hy := hg y (by simp)
      obtain ⟨hn,ha⟩ := ih (fun i hi => hg i (by simp [hi]))
      rw [transProd]
      refine ⟨mul_nonneg (kernel_nn hl hu hx y) hn,fun h => ⟨?_,ha (right_ne_zero_of_mul h)⟩⟩
      by_contra he
      rw [kernel_eq hl hu (alphabet hl hx) (alphabet hl hy),if_neg (fun h => he h.2),
        zero_mul] at h
      exact h rfl

lemma mass_support (hl : 1 ≤ L) (hu : L ≤ K) (g : List ℕ) (hg : ∀ i ∈ g, i ∈ D) :
    0 ≤ M g ∧ (M g ≠ 0 → AdjOk (K+1) g) := by
  obtain ⟨hn,ha⟩ := support hl hu g hg
  cases g with
  | nil => simp [stationaryMass]
  | cons x xs =>
    rw [stationaryMass]
    exact ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) (total_pos hl hu).le) hn,
      fun h => ha (right_ne_zero_of_mul h)⟩

theorem path_law (hl : 1 ≤ L) (hu : L ≤ K) (n : ℕ) :
    ∃ S : Finset (List ℕ), (∀ g ∈ S, ∀ i ∈ g, i ∈ D) ∧
      (∀ g ∈ S, g.length = n+1) ∧ (∑ g ∈ S, M g) = 1 := by
  induction n with
  | zero =>
    refine ⟨(D).image (fun x => [x]),?_,?_,?_⟩
    · intro g hg
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
      simpa using hx
    · intro g hg
      obtain ⟨x,_,rfl⟩ := mem_image.mp hg
      rfl
    · rw [sum_image (by intro x _ y _ h; simpa using h)]
      have he (x) : M [x] = B x / Z := by
        simp only [stationaryMass,transProd,mul_one]; rfl
      simp only [he,← sum_div,total_eq hl,div_self (total_pos hl hu).ne']
  | succ n ih =>
    obtain ⟨S,hs,hn,hm⟩ := ih
    let a := fun p : List ℕ × ℕ => p.1 ++ [p.2]
    refine ⟨(S ×ˢ D).image a,?_,?_,?_⟩
    · intro g hg
      obtain ⟨⟨p,x⟩,hp,rfl⟩ := mem_image.mp hg
      obtain ⟨hp,hx⟩ := mem_product.mp hp
      intro i hi
      simp only [a,List.mem_append,List.mem_singleton] at hi
      rcases hi with h|rfl
      · exact hs p hp i h
      · exact hx
    · intro g hg
      obtain ⟨⟨p,x⟩,hp,rfl⟩ := mem_image.mp hg
      simp [a,hn p (mem_product.mp hp).1]
    · have inj : Function.Injective a := by
        rintro ⟨p,x⟩ ⟨q,y⟩ h
        have he := congrArg List.reverse h
        simp [a] at he
        exact Prod.ext he.2 he.1
      rw [sum_image inj.injOn,sum_product,← hm]
      refine sum_congr rfl fun g hg => ?_
      have hh := hn g hg
      induction g using List.reverseRecOn with
      | nil => simp at hh
      | append_singleton p y _ =>
        have hy := hs _ hg y (by simp)
        change ∑ x ∈ D, M (p++[y]++[x]) = M (p++[y])
        have he (x) : M (p++[y]++[x]) = M (p++[y])*P y x := mass_snoc _ _ _ _ _
        simp only [he,← mul_sum,stochastic hl hu hy,mul_one]

end
end RulerInterval
#print axioms RulerInterval.path_law
#print axioms RulerInterval.mass_support
