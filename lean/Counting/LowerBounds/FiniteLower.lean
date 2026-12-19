import Counting.LowerBounds.PathSets

namespace RulerInterval
open Finset RulerScaling WordMass Real
noncomputable section
variable {K L : ℕ}
local notation "D" => Icc L K
local notation "P" => transitionKernel (K+1) (stockR K L)
local notation "M" => stationaryMass K (inventory K L)
local notation "d" => degree K L

open Greedy Marks

theorem finite_lower (hl : 1 ≤ L) (hu : 2*L ≤ K+1)
    {η c : ℝ} (he : 0 < η) (hc : 0 < c) (hlow : 1 ≤ η*L)
    (hz : 2*η*(K:ℝ)^2 < ∑ j ∈ D, (d j:ℝ))
    (m : ℕ) (hbudget : ((m+1:ℕ):ℝ) + (2*c+4)*η*(K:ℝ)^2 ≤ c*(∑ j ∈ D, (d j:ℝ)))
    {n : ℕ} (hs : c*((K:ℝ)*(K+1)*(2*K+1)/6) < n)
    {f : ℕ → ℕ} (hf : ∀ i, L ≤ i → (1+η)*c*i+1 ≤ (f i:ℝ))
    (hprob : (K:ℝ)*exp (-(log (1+η)*η*L)) +
      n*exp (-(((1+η)*log (1+η)-η)*(c*K)/2)) ≤ 1/2) :
    ((m+1:ℕ):ℝ)*log K - c*((K:ℝ)*(K+1)/4+K*L) - log (2*K) ≤
      log (sets n f).card := by
  have hlu : L ≤ K := by omega
  obtain ⟨G,hg,hlen,ha,hw,hd,hm⟩ := good_mass hl hu he hc hlow hz m hbudget
    (Icc (K+1) n) (fun i hi => (mem_Icc.mp hi).1)
  have hhalf : 1/2 ≤ ∑ g ∈ G, M g := by
    have h1 : ((D).card:ℝ) ≤ K := by
      rw [Nat.card_Icc]
      exact_mod_cast (show K+1-L ≤ K by omega)
    have h2 : ((Icc (K+1) n).card:ℝ) ≤ n := by
      rw [Nat.card_Icc]
      exact_mod_cast (show n+1-(K+1) ≤ n by omega)
    linarith [mul_le_mul_of_nonneg_right h1 (exp_pos (-(log (1+η)*η*L))).le,
      mul_le_mul_of_nonneg_right h2 (exp_pos (-(((1+η)*log (1+η)-η)*(c*K)/2))).le]
  have hs' : G.image marks ⊆ sets n f := by
    intro A hA
    obtain ⟨g,h,rfl⟩ := mem_image.mp hA
    exact path_set hl hc he hs hf (hg g h) (hw g h) (ha g h) (hd g h) hlu
  have hinj : Set.InjOn marks (G : Set (List ℕ)) := by
    intro g h g' h' heq
    exact marks_injective (fun i hi => hl.trans (mem_Icc.mp (hg g h i hi)).1)
      (fun i hi => hl.trans (mem_Icc.mp (hg g' h' i hi)).1) heq
  have hcard := card_le_card hs'
  rw [card_image_of_injOn hinj] at hcard
  let E := ((m+1:ℕ):ℝ)*log K - c*((K:ℝ)*(K+1)/4+K*L)
  have hb : (1/2)*exp E ≤ (sets n f).card*(K:ℝ) := by
    apply le_trans (mul_le_mul_of_nonneg_right hhalf (exp_pos E).le)
    rw [sum_mul]
    have ht (g) (h : g ∈ G) : M g * exp E ≤ K := by
      simpa only [E,hlen g h] using path_entropy hl hlu hc.le g (hg g h) (hw g h)
    apply le_trans (sum_le_sum ht)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)
  have hk : 0 < (K:ℝ) := by exact_mod_cast hl.trans hlu
  have hpos : 0 < ((sets n f).card:ℝ) :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hb) hk.le
  rw [← exp_le_exp,exp_sub,exp_log (by positivity : 0 < 2*(K:ℝ)),exp_log hpos,
    div_le_iff₀ (by positivity : 0 < 2*(K:ℝ))]
  change exp E ≤ _
  linarith

end
end RulerInterval
#print axioms RulerInterval.finite_lower
