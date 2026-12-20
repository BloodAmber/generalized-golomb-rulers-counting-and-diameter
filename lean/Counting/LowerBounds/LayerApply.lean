import Counting.LowerBounds.LayerBudgetScale

noncomputable section
namespace RulerInterval.Layers.Scale
open Finset Real Filter
open scoped Topology
variable {a b : ℝ} {N K : ℕ} {q : ℕ → ℝ}

open Greedy
def ent (N : ℕ) (q : ℕ → ℝ) := ∑ i ∈ range N, binary (q i)

set_option maxHeartbeats 1000000 in
theorem construct_both (ha : 0 < a) (hb : 0 ≤ b) (hn : 0 < N) (h : Tail N q)
    (hd : 2*a^2*spread N q < b) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, (K:ℝ)^3/3 ≤ n → (n:ℝ) ≤ ((K:ℝ)+1)^3/3 →
      mainTerm 1 K + reserve a b (spread N q) (q (N-1)) K*log K +
        profit N a b (ent N q) K ≤ log (sets n lmCap).card ∧
      ∀ m : ℕ, (m:ℝ) ≤ (K:ℝ)^2/2 + reserve a b (spread N q) (q (N-1)) K →
        mainTerm 1 K + ((m:ℝ)-(K:ℝ)^2/2)*log K + profit N a b (ent N q) K ≤ log (countAt n m) := by
  have hp := h.pos (N-1) (by omega)
  filter_upwards [positive,eventually_ge_atTop 2,geometry hn ha hb,tail_scale hp,
    expense_lt ha.le hb hd,shift_small hb,cost_limit hp,
    (reserve_coarse ha.le hb (spread N q) (q (N-1))).eventually
      (lt_mem_nhds (by norm_num : -(1/4:ℝ) < 0)),
    penalty_pos ha hb hn (ent N q)] with K hK hk hg ht he hs hc hr hd'
  intro n hx hy
  obtain ⟨hR,hT,hL,hL',hu⟩ := hg
  obtain ⟨hη,hη',htail,hlo⟩ := ht
  let k := base N a b K
  let s := width N a K
  let B := band (center b K) (radius a K) N
  let w := shell (center b K) (radius a K) N q
  have hP : Profile k s (cutoff K) B w := h.profile hn hR hT hL hL'
  have ht' : N*radius a K ≤ center b K := by omega
  have heq : k+s = center b K + N*radius a K := by unfold k s base width; omega
  have hub : K ≤ k+s := by omega
  have hkb : k ≤ K := by unfold k base center; omega
  have hu' : k+s ≤ 2*K := by
    have : center b K ≤ K := Nat.sub_le _ _
    omega
  have htop : w (k+s) = q (N-1) := by rw [heq]; exact h.top_eq hn ht' hR
  have hmix : mixingCost k s w ≤ (2*(K:ℝ))^2/(q (N-1))^2 := by
    rw [mixingCost,htop,← Nat.cast_add]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu') 2) (sq_nonneg _)
  have hz : inventory (cutoff K) B w = _ := h.inventory_eq (L:=cutoff K) ht'
  obtain ⟨hb1,hb2⟩ := budget hp hη hc hr hK.1 hs hmix hz
  obtain ⟨hlog,hsize⟩ := tail_upper hk hu' hub
  have hspan : ∑ i ∈ B, w i * Blend.moment i < n :=
    (h.span_eq ht').trans_lt (he.trans_le hx)
  have hgain : gain k s B w = 2*radius a K*ent N q := h.gain_eq ht' hR
  have hf := hP.rounded hkb hub hk (hy.trans hsize) hη hη'
    (by rw [htop]; linarith) (by rwa [htop]) hb1 hspan (by rw [hgain]; exact hd')
  rw [hgain] at hf
  have huR : ((k+s:ℕ):ℝ) ≤ 2*K := by exact_mod_cast hu'
  have hkR : 2 ≤ (K:ℝ) := by exact_mod_cast hk
  constructor
  · unfold mainTerm profit benefit
    unfold gridPenalty at hf
    unfold k s at *
    linarith only [hf,huR,hkR,mul_le_mul_of_nonneg_right hb2 hK.2.le]
  intro m hm
  have hx' := hP.by_size hkb hub hk (hy.trans hsize) hη hη'
    (by rw [htop]; linarith) (by rwa [htop]) hb1 hspan (by rw [hgain]; exact hd')
    ((hm.trans hb2).trans (sub_le_self _ zero_le_one))
  rw [hgain] at hx'
  unfold gridPenalty at hx'
  unfold mainTerm profit benefit
  unfold k s at *
  linarith only [hx',huR,hkR]

theorem construct (ha : 0 < a) (hb : 0 ≤ b) (hn : 0 < N) (h : Tail N q)
    (hd : 2*a^2*spread N q < b) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, (K:ℝ)^3/3 ≤ n → (n:ℝ) ≤ ((K:ℝ)+1)^3/3 →
      mainTerm 1 K + reserve a b (spread N q) (q (N-1)) K*log K +
        profit N a b (ent N q) K ≤ log (sets n lmCap).card := by
  filter_upwards [construct_both ha hb hn h hd] with K hK
  exact fun n hx hy => (hK n hx hy).1

end RulerInterval.Layers.Scale
#print axioms RulerInterval.Layers.Scale.construct
#print axioms RulerInterval.Layers.Scale.construct_both
