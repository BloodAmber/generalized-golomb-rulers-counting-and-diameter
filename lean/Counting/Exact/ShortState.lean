import Counting.Exact.FreeProduct

namespace LMTransfer
open Greedy ExactRuler Finset

structure State where
  front : Finset ℕ
  used : ℕ → ℕ

def state (m : ℕ) (g : List ℕ) : State :=
  ⟨(Marks.points 0 g).toFinset.filter (· ≤ m),
    fun d => if d ≤ m then (segSums g).count d else 0⟩

def step (m x : ℕ) (s : State) : State :=
  let P := (s.front.image (x + ·)).filter (· ≤ m)
  ⟨insert 0 P, fun d => s.used d + if d ∈ P then 1 else 0⟩

def fits (m : ℕ) (s : State) : Prop := ∀ d ∈ range (m+1), s.used d ≤ d-1
instance (m : ℕ) (s : State) : Decidable (fits m s) := by unfold fits; infer_instance

lemma single {g : List ℕ} (hp : ∀ x ∈ g, 0 < x) (d : ℕ) :
    (prefixSums g).count d = if d ∈ prefixSums g then 1 else 0 := by
  have h := (Marks.ordered 0 g hp).imp (fun h => ne_of_lt h)
  have hn : (prefixSums g).Nodup := by
    simpa [Marks.points,List.Nodup] using (List.pairwise_cons.mp h).2
  split
  · exact List.count_eq_one_of_mem hn ‹_›
  · exact List.count_eq_zero_of_not_mem ‹_›

lemma short_bound {g : List ℕ} (hp : ∀ x ∈ g, 0 < x) (d : ℕ) :
    (segSums g).count d ≤ g.length := by
  induction g with
  | nil => simp [segSums]
  | cons a g ih =>
    have h := ih (fun x hx => hp x (by simp [hx]))
    rw [segSums,List.count_append,single hp,List.length_cons]
    split <;> omega

lemma fits_iff {g : List ℕ} {m : ℕ} (hp : ∀ x ∈ g, 0 < x) (hl : g.length ≤ m) :
    fits m (state m g) ↔ ∀ d, (segSums g).count d ≤ lmCap d := by
  simp only [fits,mem_range,Nat.lt_succ_iff,state,lmCap]
  constructor
  · intro h d
    by_cases hd : d ≤ m
    · simpa [hd] using h d hd
    · have := short_bound hp d
      omega
  · intro h d hd
    simpa [hd] using h d

lemma transition {g : List ℕ} {x : ℕ} (m : ℕ) (hp : ∀ y ∈ x::g, 0 < y) :
    step m x (state m g) = state m (x::g) := by
  let P := (((state m g).front.image (x + ·)).filter (· ≤ m))
  have he (d : ℕ) : d ∈ P ↔ d ∈ prefixSums (x::g) ∧ d ≤ m := by
    simp only [P,state,mem_filter,mem_image,List.mem_toFinset,Marks.points,
      List.mem_cons,List.mem_map,zero_add,prefixSums]
    constructor
    · rintro ⟨⟨a,⟨ha,_⟩,rfl⟩,hd⟩
      refine ⟨?_,hd⟩
      rcases ha with rfl|⟨y,hy,rfl⟩
      · simp
      · exact Or.inr ⟨y,hy,rfl⟩
    · rintro ⟨rfl|⟨y,hy,rfl⟩,hd⟩
      · exact ⟨⟨0,⟨Or.inl rfl,by omega⟩,by simp⟩,hd⟩
      · exact ⟨⟨y,⟨Or.inr ⟨y,hy,rfl⟩,by omega⟩,rfl⟩,hd⟩
  change State.mk (insert 0 P) (fun d => _ + if d ∈ P then 1 else 0) = _
  unfold state
  congr 1
  · ext d
    simp [he,Marks.points]
    by_cases h : d = 0 <;> simp [h]
  · funext d
    rw [segSums,List.count_append,single hp]
    by_cases hd : d ≤ m <;> simp [he,hd,add_comm]

end LMTransfer
#print axioms LMTransfer.transition
#print axioms LMTransfer.fits_iff
