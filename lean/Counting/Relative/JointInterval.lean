import Counting.Relative.JointExact

namespace RulerInterval.Relative.Joint
open Greedy Finset LMTransfer
variable {K b m S n : ℕ}

lemma prefix_cost (b : ℕ) (g : List ℕ) (hp : ∀ x ∈ g, 0 < x) :
    (b:ℝ)*g.length ≤ g.sum + (g.map (deficit b)).sum := by
  induction g with
  | nil => simp
  | cons x g ih =>
    obtain ⟨hx,hg⟩ := List.forall_mem_cons.mp hp
    have h : (b:ℝ) ≤ x + deficit b x := by
      unfold deficit
      split
      · linarith
      · next he =>
        rw [mem_Icc] at he
        rw [add_zero]
        exact_mod_cast (show b ≤ x by omega)
    simp only [List.length_cons,List.sum_cons,List.map_cons,Nat.cast_add,Nat.cast_one]
    linarith [ih hg]

theorem length_bound (hb : 0 < b) (hs : S ≤ b^3) (hn : N m S ≠ 0) : m ≤ (2*b)^2 := by
  rw [size] at hn
  obtain ⟨g,hg⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨⟨hp,hl,hv⟩,he⟩ := mem_layer.mp hg
  have hc := prefix_cost b g hp
  rw [hl,he] at hc
  have hd := deficit_cost (K:=b) (b:=b) le_rfl (g:=g) (fun d _ => hv d)
  have ht : (b:ℝ)*m ≤ (b:ℝ)^3 + (b:ℝ)^3 :=
    hc.trans (add_le_add (by exact_mod_cast hs) hd)
  apply Nat.le_of_mul_le_mul_left _ hb
  have h : b*m ≤ b^3+b^3 := by exact_mod_cast ht
  nlinarith

def boundedSpan (K m S : ℕ) := if m ≤ K^2 then exactSpan K m S else (0:ℤ)

theorem bounded_span (hb : 0 < b) (hs : S ≤ b^3) :
    boundedSpan (2*b) m S = (N m S:ℤ) := by
  unfold boundedSpan
  split
  · next h => exact exact_span (by omega) h
  · next h =>
    have he : N m S = 0 := by_contra fun hn => h (length_bound hb hs hn)
    rw [he,Nat.cast_zero]

def interval (b n : ℕ) : ℤ :=
  1 + ∑ a ∈ range n, ∑ m ∈ range n, ∑ S ∈ range n,
    if a+S < n then boundedSpan (2*b) m S else 0

theorem interval_exact (hb : 0 < b) (hn : n ≤ b^3) :
    interval b n = ((sets n lmCap).card:ℤ) := by
  rw [LMTransfer.interval_count]
  simp only [interval,Nat.cast_add,Nat.cast_one,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun m _ => sum_congr rfl fun S hS => ?_
  rw [bounded_span hb ((mem_range.mp hS).le.trans hn)]

theorem front_bound {g : List ℕ} (hp : ∀ y ∈ g, 0 < y) (hv : legalTo (64*K) g)
    (hb : b ≤ 64*K) (D : Finset ℕ) :
    b*(thinState K m D g).front.card ≤ 64*K+m+1+b+b^3 := by
  let L := 64*K+m+1
  have h : (thinState K m D g).front.card ≤ (targets L L g).card := by
    apply card_le_card_of_injOn (fun y => L-y)
    · intro y hy
      change y ∈ (state (64*K+m) g).front at hy
      obtain ⟨hy,hl⟩ := mem_filter.mp hy
      unfold L
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      simp only [List.mem_toFinset,Marks.points,List.mem_cons,List.mem_map] at hy
      rw [prefixSums,List.mem_cons,List.mem_map]
      rcases hy with rfl|⟨z,hz,e⟩
      · left; omega
      · right; exact ⟨z,hz,by omega⟩
    · intro x hx y hy e
      have hx' : x ≤ 64*K+m := (mem_filter.mp hx).2
      have hy' : y ≤ 64*K+m := (mem_filter.mp hy).2
      dsimp [L] at e
      omega
  have ht := targets_cost hp b L L
  rw [min_self] at ht
  have he := ht.trans (add_le_add le_rfl (deficit_cost hb hv))
  apply (Nat.mul_le_mul_left b h).trans
  change _ ≤ L+b+b^3
  exact_mod_cast he

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.interval_exact
#print axioms RulerInterval.Relative.Joint.front_bound
