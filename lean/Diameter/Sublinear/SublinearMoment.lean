import Diameter.Sublinear.SublinearMix

noncomputable section
namespace Sublinear
open Finset RulerWindowTV RulerMixing Real

lemma expect_map {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → ℝ) (f : A → B) (g : B → ℝ) :
    ∑ x, p x * g (f x) = ∑ y, pushforward f p y * g y := by
  unfold pushforward
  rw [← sum_fiberwise_of_maps_to (fun x _ => mem_univ (f x)) (fun x => p x * g (f x))]
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

lemma event_tv {A : Type} [Fintype A] (p q : A → ℝ) (E : A → Bool) :
    pushforward E p true ≤ pushforward E q true + 2*tv p q := by
  have h := tv_pushforward_le E p q
  have h1 := single_le_sum (s:=univ) (f:=fun b => |pushforward E p b - pushforward E q b|)
    (fun _ _ => abs_nonneg _) (mem_univ true)
  unfold tv at h ⊢
  linarith [le_abs_self (pushforward E p true - pushforward E q true)]

lemma bernoulli_moment {A : Type} [Fintype A] {p : A → ℝ} (hp : IsProb p)
    (E : A → Bool) {θ : ℝ} (ht : 0 ≤ θ) {q : ℝ} (hq : pushforward E p true ≤ q) :
    ∑ x, p x * exp (θ * (if E x then 1 else 0)) ≤ exp ((exp θ-1)*q) := by
  rw [expect_map p E (fun b => exp (θ * (if b then 1 else 0)))]
  have hh := (hp.pushforward E).sum_eq_one
  rw [Fintype.sum_bool] at hh ⊢
  simp only [↓reduceIte,Bool.false_eq_true,mul_one,mul_zero,exp_zero]
  have he : 0 ≤ exp θ-1 := sub_nonneg.mpr (one_le_exp_iff.mpr ht)
  linarith [mul_le_mul_of_nonneg_left hq he,add_one_le_exp ((exp θ-1)*q)]

namespace Settings
variable (s : Settings)

def eventMass {r : ℕ} (E : (Fin r → s.Letter) → Bool) :=
  pushforward E (markovPathFromDist s.chain s.π r) true

def eventBound {r : ℕ} (E : (Fin r → s.Letter) → Bool) (gap : ℕ) :=
  s.eventMass E + 2*(21/25:ℝ)^((gap+1)/2)

theorem restart_moment {r : ℕ} (E : (Fin r → s.Letter) → Bool) (gap : ℕ)
    (start : s.Letter) {θ : ℝ} (ht : 0 ≤ θ) :
    ∑ w, markovRunFrom s.chain start (gap+r) w *
      exp (θ * (if E (lastR gap r w) then 1 else 0)) ≤
      exp ((exp θ-1)*s.eventBound E gap) := by
  rw [expect_map _ (lastR gap r) (fun z => exp (θ * (if E z then 1 else 0)))]
  apply bernoulli_moment ((isProb_markovRunFrom s.chain start (gap+r)).pushforward _) E ht
  exact (event_tv _ (markovPathFromDist s.chain s.π r) E).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (s.window_tv start gap r) (by norm_num : (0:ℝ) ≤ 2)) _)

end Settings
end Sublinear
#print axioms Sublinear.Settings.restart_moment
