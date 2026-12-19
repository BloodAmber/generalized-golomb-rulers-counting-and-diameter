import Counting.Relative.SpanDifference
import Counting.Relative.SpanTotal

namespace RulerInterval.Relative
open Greedy Finset LMTransfer Real

lemma pad_count {m D S : ℕ} (hs : D+m+2 ≤ S) : N m D ≤ N (m+1) S := by
  let x := S-D
  have hx : m+1 < x := by unfold x; omega
  rw [size,size]
  apply card_le_card_of_injOn (fun g => x::g)
  · intro g hg
    obtain ⟨⟨hp,hl,hv⟩,he⟩ := mem_layer.mp hg
    have hp' : ∀ y ∈ x::g, 0 < y := List.forall_mem_cons.mpr ⟨by omega,hp⟩
    refine mem_layer.mpr ⟨⟨hp',by simp [hl],fun d => ?_⟩,by rw [List.sum_cons,he]; unfold x; omega⟩
    by_cases hd : x ≤ d
    · have hb := short_bound hp' d
      rw [List.length_cons,hl] at hb
      unfold lmCap
      omega
    have hn : d ∉ prefixSums (x::g) := by
      rw [prefixSums,List.mem_cons,List.mem_map]
      rintro (e|⟨z,_,e⟩) <;> omega
    rw [segSums,List.count_append,List.count_eq_zero_of_not_mem hn,zero_add]
    exact hv d
  · intro g _ l _ e
    exact (List.cons.inj e).2

def upperGaps (K : ℕ) := K*(K+1)/2+3*K

def band (K S : ℕ) :=
  ((K:ℝ)+2)^3/3 ≤ S ∧ (S:ℝ) ≤ ((K:ℝ)+3)^3/3

lemma band_arithmetic {K S : ℕ} (hk : 100000 ≤ K) (h : band K S) :
    greedySum lmCap (K+1) 0 + K*(K+1)/2 + 2 ≤ S ∧
    S ≤ greedySum lmCap (K+1) (3*K) ∧
    (S:ℝ) ≤ width K ∧ (upperGaps K:ℝ)+1 ≤ (K:ℝ)^2/2+4*K := by
  obtain ⟨hl,hu⟩ := h
  have hk' : (100000:ℝ) ≤ K := by exact_mod_cast hk
  have h0 : (greedySum lmCap (K+1) 0:ℝ) = K*((K:ℝ)+1)*(K+2)/3 := by
    rw [greedySum,zero_mul,add_zero]
    have he : 3*(weightedCap lmCap (K+1):ℝ) = K*((K:ℝ)+1)*(K+2) :=
      by exact_mod_cast three_mul_weightedCap_lmCap K
    linarith
  have h1 : 2*((K*(K+1)/2:ℕ):ℝ) = K*((K:ℝ)+1) := by
    rw [← cap_lmCap_eq]
    exact_mod_cast two_mul_cap_lmCap K
  have h2 : (greedySum lmCap (K+1) (3*K):ℝ) = (greedySum lmCap (K+1) 0:ℝ)+3*K*(K+2) := by
    simp [greedySum,add_assoc]
  refine ⟨?_,?_,?_,?_⟩
  · apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    nlinarith
  · apply (Nat.cast_le (α:=ℝ)).mp
    nlinarith
  · unfold width
    nlinarith
  · unfold upperGaps
    push_cast
    linarith

lemma band_covers {K S r : ℕ} {g : List ℕ} (hk : 100000 ≤ K) (h : band K S)
    (hg : g ∈ LMTransfer.layer r S) : r ≤ upperGaps K := by
  have hs := (band_arithmetic hk h).2.1
  obtain ⟨⟨hp,hl,hv⟩,he⟩ := mem_layer.mp hg
  by_contra! hh
  unfold upperGaps at hh
  let t := r-K*(K+1)/2
  have ht : 3*K < t := by unfold t; omega
  have hb := greedy_lower_bound_of_segSums lmCap (K+1) t g hp hv
    (by rw [cap_lmCap_eq]; unfold t; omega)
  rw [he] at hb
  unfold greedySum at hb hs
  have := Nat.mul_lt_mul_of_pos_right ht (by omega : 0 < K+1+1)
  omega

end RulerInterval.Relative
#print axioms RulerInterval.Relative.pad_count
#print axioms RulerInterval.Relative.band_covers
