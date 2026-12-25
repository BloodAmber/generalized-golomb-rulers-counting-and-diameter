import Counting.Relative.JointRow

noncomputable section
namespace RulerInterval.Relative.Joint
open Greedy Saturation Finset Real
variable {K m t : ℕ} {D : Finset ℕ} {u : ℝ}

def mass (K : ℕ) (D : Finset ℕ) (u : ℝ) (g : List ℕ) :=
  price (tax K u) (g.headD (K+2)) * exp (u*load K D (segSums g)) / product (tax K u) g

lemma step (K : ℕ) (D : Finset ℕ) (u : ℝ) (x : ℕ) (g : List ℕ) :
    mass K D u (x::g) = exp (u*load K D (prefixSums (x::g))) *
      (exp (u*load K D (segSums g)) / product (tax K u) g) := by
  have he : load K D (segSums (x::g)) =
      load K D (prefixSums (x::g)) + load K D (segSums g) := by
    simp only [load,segSums,List.count_append,Nat.cast_add,add_mul,sum_add_distrib]
  rw [mass,he,mul_add,exp_add,List.headD_cons,
    show product (tax K u) (x::g) = price (tax K u) x * product (tax K u) g from rfl,
    mul_div_mul_left _ _ (price_pos _ _).ne',mul_div_assoc]

theorem tree_bound (hk : 0 < K) (hu : 0 < u)
    (hb : u*(2 + 4*log ((K:ℝ)+K^3)) ≤ 1/2)
    (hc : D.card = K) (hd : ∀ d ∈ D, 64*K ≤ d) (hm : m*(K+2) ≤ K^3) :
    ∑ g ∈ tree K m, mass K D u g ≤ price (tax K u) (K+2) := by
  induction m with
  | zero => simp [tree,mass,load,segSums,product]
  | succ m ih =>
    rw [tree,sum_biUnion]
    · apply le_trans _ (ih (by rw [Nat.succ_mul] at hm; omega))
      refine sum_le_sum fun g hg => ?_
      rw [sum_image (by intro x _ y _ h; exact (List.cons.inj h).1)]
      simp only [step,← sum_mul]
      rw [mass,mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (joint_row hk hu hb hc hd hg hm)
        (div_pos (exp_pos _) (product_pos _ _)).le
    · intro g _ h _ hne
      apply disjoint_left.mpr
      intro l hl hl'
      obtain ⟨x,_,rfl⟩ := mem_image.mp hl
      obtain ⟨y,_,e⟩ := mem_image.mp hl'
      exact hne (List.cons.inj e).2.symm

def violates (g : List ℕ) (d : ℕ) := d ≤ (segSums g).count d

lemma large_load (hk : 0 < K) (hc : D.card = K) (hd : ∀ d ∈ D, 64*K ≤ d)
    {g : List ℕ} (hg : ∀ d ∈ D, violates g d) :
    (K:ℝ)^2/2 ≤ load K D (segSums g) := by
  calc
    _ = ∑ _d ∈ D, (K:ℝ)/2 := by rw [sum_const,hc,nsmul_eq_mul]; ring
    _ ≤ _ := by
      refine sum_le_sum fun d h => ?_
      have he : (d:ℝ) ≤ (segSums g).count d := Nat.cast_le.mpr (hg d h)
      have hkd : (K:ℝ) ≤ d := Nat.cast_le.mpr (by have := hd d h; omega)
      rw [rate,← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith

theorem simultaneous (hk : 0 < K) (hu : 0 < u)
    (hb : u*(2 + 4*log ((K:ℝ)+K^3)) ≤ 1/2)
    (hc : D.card = K) (hd : ∀ d ∈ D, 64*K ≤ d) (hm : m*(K+2) ≤ K^3)
    (B : Finset (List ℕ)) (ht : B ⊆ tree K m)
    (hp : ∀ g ∈ B, g.Perm (greedyList lmCap (K+1) t))
    (hv : ∀ g ∈ B, ∀ d ∈ D, violates g d) :
    (B.card:ℝ) ≤ price (tax K u) (K+2) * product (tax K u) (greedyList lmCap (K+1) t) /
      exp (u*((K:ℝ)^2/2)) := by
  let P := product (tax K u) (greedyList lmCap (K+1) t)
  have hP : 0 < P := product_pos _ _
  rw [le_div_iff₀ (exp_pos _),← div_le_iff₀ hP,mul_div_assoc,← nsmul_eq_mul,← sum_const]
  apply le_trans _ (tree_bound hk hu hb hc hd hm)
  apply le_trans (b:=∑ g ∈ B, mass K D u g)
  · refine sum_le_sum fun g hg => ?_
    have he : product (tax K u) g = P := ((hp g hg).map (price _)).prod_eq
    rw [mass,he]
    apply div_le_div_of_nonneg_right _ hP.le
    have hlo : 1 ≤ price (tax K u) (g.headD (K+2)) := by
      unfold price
      linarith [Nat.cast_nonneg (α:=ℝ) (g.headD (K+2)),exp_pos (tax K u)]
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (large_load hk hc hd (hv g hg)) hu.le)).trans
      (le_mul_of_one_le_left (exp_pos _).le hlo)
  exact sum_le_sum_of_subset_of_nonneg ht fun g _ _ =>
    (div_pos (mul_pos (price_pos _ _) (exp_pos _)) (product_pos _ _)).le

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.simultaneous
