import Counting.LowerBounds.ShannonLoss

noncomputable section
namespace RulerInterval.Shannon
open Finset Real
variable {D : Finset ℕ} {P : ℕ → ℕ → ℝ} {d : ℕ → ℝ} {m : ℕ}

def words (D : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m+1 => (D ×ˢ words D m).image (fun p => p.1 :: p.2)

lemma cons_inj : Function.Injective (fun p : ℕ × List ℕ => p.1 :: p.2) := by
  rintro ⟨x,g⟩ ⟨y,h⟩ he
  simpa using he

lemma word_count (D : Finset ℕ) (m : ℕ) : (words D m).card = D.card^m := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    rw [words,card_image_of_injective _ cons_inj,card_product,ih,pow_succ,mul_comm]

lemma mem_words {g : List ℕ} : g ∈ words D m ↔ (∀ i ∈ g, i ∈ D) ∧ g.length = m := by
  induction m generalizing g with
  | zero => cases g <;> simp [words]
  | succ m ih =>
    cases g with
    | nil => simp [words]
    | cons x g =>
      simp [words,ih,and_assoc]

variable {W : ℕ → List ℕ → ℝ}

structure Law (D : Finset ℕ) (P : ℕ → ℕ → ℝ) (W : ℕ → List ℕ → ℝ) : Prop where
  start : ∀ i, W i [] = 1
  step : ∀ i j g, W i (j::g) = P i j * W j g
  row : ∀ i ∈ D, ∑ j ∈ D, P i j = 1
  nn : ∀ i ∈ D, ∀ j ∈ D, 0 ≤ P i j

lemma Law.total (h : Law D P W) (m : ℕ) (i : ℕ) (hi : i ∈ D) :
    ∑ g ∈ words D m, W i g = 1 := by
  induction m generalizing i with
  | zero => simp [words,h.start]
  | succ m ih =>
    rw [words,sum_image cons_inj.injOn,sum_product,← h.row i hi]
    apply sum_congr rfl
    intro j hj
    simp only [h.step,← mul_sum,ih j hj,mul_one]

lemma Law.nonneg (h : Law D P W) (i : ℕ) (hi : i ∈ D) (g : List ℕ)
    (hg : ∀ j ∈ g, j ∈ D) : 0 ≤ W i g := by
  induction g generalizing i with
  | nil => simp [h.start]
  | cons j g ih =>
    have hj := hg j (by simp)
    rw [h.step]
    exact mul_nonneg (h.nn i hi j hj) (ih j hj (fun x hx => hg x (by simp [hx])))

def entropy (D : Finset ℕ) (W : ℕ → List ℕ → ℝ) (m i : ℕ) :=
  ∑ g ∈ words D m, info (W i g)

def rate (D : Finset ℕ) (P : ℕ → ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ D, info (P i j)

lemma Law.chain (h : Law D P W) (m i : ℕ) :
    entropy D W (m+1) i = rate D P i + ∑ j ∈ D, P i j * entropy D W m j := by
  unfold entropy rate
  rw [words,sum_image cons_inj.injOn,sum_product,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  simp only [h.step,product,sum_add_distrib,← mul_sum,h.total m j hj,mul_one]

theorem Law.stationary (h : Law D P W)
    (hd : ∀ j ∈ D, (∑ i ∈ D, d i * P i j) = d j) (m : ℕ) :
    (∑ i ∈ D, d i * entropy D W m i) = m * ∑ i ∈ D, d i * rate D P i := by
  induction m with
  | zero => simp [entropy,words,h.start,info]
  | succ m ih =>
    simp_rw [h.chain,mul_add]
    rw [sum_add_distrib,Nat.cast_succ,add_mul,one_mul,add_comm,← ih]
    congr 1
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← sum_mul,hd j hj]

end RulerInterval.Shannon
#print axioms RulerInterval.Shannon.Law.stationary
