import Counting.LowerBounds.ShannonCount

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

open Greedy ExactRuler Adjacency Saturation Marks
local notation "D" => letters k r

lemma law (h : Size k r) : Shannon.Law D (prob k r) (walk k r) :=
  ⟨fun _ => by simp [walk],fun _ _ _ => by simp [walk],
    fun _ hi => stochastic h hi,fun _ hi j _ => nn h hi j⟩

lemma invariant_mass (h : Size k r) (j : ℕ) (hj : j ∈ D) :
    (∑ i ∈ D, mass k r i * prob k r i j) = mass k r j := by
  calc
    _ = ∑ i ∈ D, mass k r j * prob k r j i :=
      sum_congr rfl (fun i hi => balance h hi hj)
    _ = _ := by rw [← mul_sum,stochastic h hj,mul_one]

theorem shannon_lower (h : Size k r) {η c : ℝ}
    (he : 0 < η) (hc : 0 < c) (hlow : 1 ≤ η*r)
    (hz : 2*η*(4*(k:ℝ)^2) < ∑ j ∈ D, mass k r j)
    (m : ℕ) (hbudget : (m:ℝ) + (2*c+4)*η*(4*(k:ℝ)^2) ≤ c*(∑ j ∈ D, mass k r j))
    {n : ℕ} (hs : c*((moment k + moment (k+2*r))/2) < n)
    (hf : ∀ x : ℕ, 6*r ≤ x → (1+η)*c*x+1 ≤ (lmCap x:ℝ))
    {ε : ℝ} (hprob : (k:ℝ)*exp (-(log (1+η)*η*r)) +
      n*exp (-(((1+η)*log (1+η)-η)*(c*k)/2)) ≤ ε) :
    (m:ℝ) * Shannon.flowEntropy D (mass k r) (edge k r) ≤
      (∑ i ∈ D, mass k r i) * (log (sets n lmCap).card + 1 + ε*(m*log k)) := by
  have hn : 1 ≤ (sets n lmCap).card := by
    classical
    exact card_pos.mpr ⟨∅,by simp [sets,Marks.sorted,Marks.differences]⟩
  refine (law h).count (fun _ hi j _ => flux h hi j) (invariant_mass h)
    (fun _ hi => (positive h hi).le) hn (by have := h.pos; have := h.large; omega)
    (alphabet_card h) ?_
  intro i hi
  obtain ⟨G,hg,hl,ha,hw,hd,hm⟩ := good_mass h hi he hc hlow hz m hbudget
    (Icc (k+1) n) (fun a h' => (mem_Icc.mp h').1)
  have ht : 1-ε ≤ ∑ g ∈ G, walk k r i g := by
    have hh : ((Icc (k+1) n).card:ℝ) ≤ n := by
      rw [Nat.card_Icc]
      exact_mod_cast (show n+1-(k+1) ≤ n by omega)
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (alphabet_card h))
        (exp_pos (-(log (1+η)*η*r))).le,
      mul_le_mul_of_nonneg_right hh (exp_pos (-(((1+η)*log (1+η)-η)*(c*k)/2))).le]
  have hsub : G.image marks ⊆ sets n lmCap := by
    intro A hA
    obtain ⟨g,hg',rfl⟩ := mem_image.mp hA
    exact path_set h hc he hs hf (hg g hg') (hw g hg') (ha g hg') (hd g hg')
  have hp (g) (hg' : g ∈ G) (x) (hx : x ∈ g) : 0 < x := by
    have := h.pos
    have := (mem_Icc.mp (hg g hg' x hx)).1
    omega
  have hinj : Set.InjOn marks (G : Set (List ℕ)) :=
    fun a ha b hb e => marks_injective (hp _ ha) (hp _ hb) e
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj] at hcard
  exact ⟨G,fun g h' => Shannon.mem_words.mpr ⟨hg g h',hl g h'⟩,ht,hcard⟩

end RulerInterval.Blend
#print axioms RulerInterval.Blend.shannon_lower
