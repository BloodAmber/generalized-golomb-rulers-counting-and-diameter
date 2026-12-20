import Counting.LowerBounds.CriticalReserve

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
theorem Profile.prescribed (hf : Profile f s) (hr : r < s)
    (ha : 0 < a) (hb : 0 ≤ b) (hn : 0 < N) (h : Tail N q)
    (hd : ∀ᶠ K in atTop, factor r K * expense a b (spread N q) K <
      factor (min r 0) K*((K:ℝ)^3/3)) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, factor (min r 0) K*((K:ℝ)^3/3) ≤ n → (n:ℝ) ≤ ((K:ℝ)+1)^3/3 →
      ∀ m : ℕ, (m:ℝ) ≤ factor r K*((K:ℝ)^2/2+reserve a b (spread N q) (q (N-1)) K) →
      mainTerm 1 K + ((m:ℝ)-(K:ℝ)^2/2)*log K +
        adjusted N a b (ent N q) r K ≤ log (countFor (wide f) n m) := by
  have hp := h.pos (N-1) (by omega)
  filter_upwards [positive,eventually_ge_atTop 2,geometry hn ha hb,tail_scale hp,
    hd,shift_small hb,cost_limit hp,
    (reserve_coarse ha.le hb (spread N q) (q (N-1))).eventually
      (lt_mem_nhds (by norm_num : -(1/4:ℝ) < 0)),
    penalty_pos ha hb hn (ent N q),hf.uniform hr,
    (factor_limit r).eventually (lt_mem_nhds (by norm_num : (3:ℝ)/4 < 1))] with K hK hk hg ht he hshift hc hres hd' hfloor hfac
  intro n hx hy
  obtain ⟨hR,hT,hL,hL',hu⟩ := hg
  obtain ⟨hη,hη',htail,hlo⟩ := ht
  let k := Layers.Scale.base N a b K
  let s := Layers.Scale.width N a K
  let B := Layers.band (center b K) (radius a K) N
  let w := shell (center b K) (radius a K) N q
  have hP : Layers.Profile k s (Layers.Scale.cutoff K) B w := h.profile hn hR hT hL hL'
  have ht' : N*radius a K ≤ center b K := by omega
  have heq : k+s = center b K + N*radius a K := by unfold k s Layers.Scale.base Layers.Scale.width; omega
  have hub : K ≤ k+s := by omega
  have hkb : k ≤ K := by unfold k Layers.Scale.base center; omega
  have hu' : k+s ≤ 2*K := by
    have : center b K ≤ K := Nat.sub_le _ _
    omega
  have htop : w (k+s) = q (N-1) := by rw [heq]; exact h.top_eq hn ht' hR
  have hmix : mixingCost k s w ≤ (2*(K:ℝ))^2/(q (N-1))^2 := by
    rw [mixingCost,htop,← Nat.cast_add]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu') 2) (sq_nonneg _)
  have hz : Layers.inventory (Layers.Scale.cutoff K) B w = _ := h.inventory_eq (L:=Layers.Scale.cutoff K) ht'
  obtain ⟨hb1,hb2⟩ := Layers.Scale.budget hp hη hc hres hK.1 hshift hmix hz
  obtain ⟨hlog,hsize⟩ := tail_upper hk hu' hub
  let c := factor r K
  have hc0 : 3/4 < c := hfac
  have hspan : c*(∑ i ∈ B, w i * Blend.moment i) < n := by
    rw [h.span_eq ht']
    exact he.trans_le hx
  have hgain : Layers.gain k s B w = 2*radius a K*ent N q := h.gain_eq ht' hR
  let Z := Layers.inventory (Layers.Scale.cutoff K) B w
  let A := mixingCost k s w
  let V := (K:ℝ)^2/2 + reserve a b (spread N q) (q (N-1)) K
  intro m hm
  change (m:ℝ) ≤ c*V at hm
  have hbudget : (m:ℝ)+(2*c+4)*Layers.Scale.slack K*A ≤ c*Z := by
    have hA : 0 ≤ A := (sq_nonneg _).trans hP.upper_mass.2.2.1
    have hV : V ≤ Z-9*Layers.Scale.slack K*A-1 := hb2
    linarith only [hm,mul_le_mul_of_nonneg_left hV (show 0 ≤ c by linarith),
      mul_nonneg (show 0 ≤ 7*c-4 by linarith) (mul_nonneg hη.le hA),hc0]
  have hx' := hP.scaled_capacity (m:=m) (f:=wide f) hkb hub hk (hy.trans hsize) hη hη'
    (by rw [htop]; linarith) (by rwa [htop]) (fun i => min_le_right _ _)
    (c:=c) (by
      intro i hi
      have ht := hfloor i (mem_Icc.mp hi).1 i le_rfl (by have := (mem_Icc.mp hi).2; omega)
      push_cast
      have hz := mul_nonneg (mul_nonneg hη.le (show 0 ≤ c by linarith)) (Nat.cast_nonneg (α:=ℝ) i)
      unfold c at *
      linarith only [ht,hz]) (by
      intro i hi
      have hlo : Layers.Scale.cutoff K ≤ i := by
        have := hP.small
        have := hP.narrow
        have := (mem_Ioc.mp hi).1
        omega
      rw [Nat.cast_add,Nat.cast_one]
      exact add_lt_add_right (hfloor i hlo (min i (4*k)) (min_le_left _ _) (by omega)) _)
    (by linarith) hb1 hspan (by rw [hgain]; exact hd') hbudget
  rw [hgain] at hx'
  have hcount := hx'
  have huR : ((k+s:ℕ):ℝ) ≤ 2*K := by exact_mod_cast hu'
  have hkR : 2 ≤ (K:ℝ) := by exact_mod_cast hk
  have hcp := show 0 ≤ c by linarith
  have htop' := mul_le_mul_of_nonneg_left huR hcp
  have hbot : 1 ≤ c*K := by nlinarith
  unfold c at hcount htop' hbot
  unfold gridPenalty at hcount
  unfold mainTerm adjusted profit benefit
  unfold k s at *
  linarith only [hcount,htop',hbot]

theorem Profile.construct (hf : Profile f s) (hr : r < s)
    (ha : 0 < a) (hb : 0 ≤ b) (hn : 0 < N) (h : Tail N q)
    (hd : ∀ᶠ K in atTop, factor r K * expense a b (spread N q) K <
      factor (min r 0) K*((K:ℝ)^3/3)) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, factor (min r 0) K*((K:ℝ)^3/3) ≤ n → (n:ℝ) ≤ ((K:ℝ)+1)^3/3 →
      mainTerm 1 K + stock a b (spread N q) (q (N-1)) r K*log K +
        adjusted N a b (ent N q) r K ≤ log (sets n f).card := by
  have hp := h.pos (N-1) (by omega)
  filter_upwards [hf.prescribed hr ha hb hn h hd,positive,
    (factor_limit r).eventually (lt_mem_nhds zero_lt_one),
    (reserve_coarse ha.le hb (spread N q) (q (N-1))).eventually
      (lt_mem_nhds (by norm_num : -(1/4:ℝ) < 0))] with K hg hK hc hres
  intro n hx hy
  let c := factor r K
  let V := (K:ℝ)^2/2 + reserve a b (spread N q) (q (N-1)) K
  let m := ⌊c*V⌋₊
  have hv : 0 ≤ V := by
    have := (lt_div_iff₀ (sq_pos_of_pos hK.1)).mp hres
    unfold V
    linarith [sq_nonneg (K:ℝ)]
  have hm : (m:ℝ) ≤ c*V := Nat.floor_le (mul_nonneg hc.le hv)
  have hm' : c*V < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hx' := hg n hx hy m hm
  have hpos : 0 < (countFor (wide f) n m:ℝ) := Nat.cast_pos.mpr
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hcount := hx'.trans (log_le_log hpos (Nat.cast_le.mpr (count_le f n m)))
  have hround := mul_le_mul_of_nonneg_right hm'.le hK.2.le
  unfold c V at hround
  unfold stock
  linarith only [hround,hcount]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.Profile.construct
#print axioms RulerInterval.Critical.Profile.prescribed
