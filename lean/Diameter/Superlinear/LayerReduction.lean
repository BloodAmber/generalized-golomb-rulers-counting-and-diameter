import Diameter.Superlinear.LayerSurvivors

noncomputable section
open Classical Greedy ExactRuler RulerScaling Filter Topology Real
namespace Superlinear

def Growth (f : ℕ → ℕ) (p c : ℝ) : Prop :=
  Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)

def Usable (f : ℕ → ℕ) (n v : ℕ) : Prop :=
  0 < v ∧ (n+1)*f 1 ≤ v ∧ v ≤ f (n+1)

lemma thick {f : ℕ → ℕ} {n v : ℕ} (hn : 1 ≤ n) (hv : Usable f n v) :
    ThickLayer n (fun i => (f i:ℝ)) (fun i => (stock f n v i:ℝ)) := by
  have h1 : stock f n v 1 = f 1 := if_neg (by omega)
  have h2 : stock f n v (n+1) = v := if_pos rfl
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro a _ ha
    simp [stock,show a ≠ n+1 by omega]
  · rw [h2]; exact_mod_cast hv.1
  · rw [h1,h2]; exact_mod_cast (Nat.mul_le_mul_right (f 1) (Nat.le_succ n)).trans hv.2.1
  · rw [h2]; exact_mod_cast hv.2.2
  · rw [h1,h2]; exact_mod_cast hv.2.1

lemma full_usable {f : ℕ → ℕ} {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c) : ∀ᶠ n in atTop, Usable f n (f (n+1)) := by
  have h := power_envelope hp hc hf 0 (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have hu : Tendsto (fun n : ℕ => (1-1/2)*c*(n:ℝ)^(p-1)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < p-1)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by linarith)
  filter_upwards [h,hu.eventually (eventually_gt_atTop (f 1:ℝ))] with n hn he
  have hh := hn.2 (n+1) (by omega)
  have hs := (mul_lt_mul_of_pos_right he
    (by positivity : (0:ℝ) < ((n+1:ℕ):ℝ))).trans_le hh
  rw [Nat.add_zero,mul_comm (f 1:ℝ)] at hs
  have he' : (n+1)*f 1 < f (n+1) := by exact_mod_cast hs
  exact ⟨by omega,he'.le,le_rfl⟩

def rare (f : ℕ → ℕ) (p a : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ v, Usable f n v →
    ((failed f n v).map (WordMass.stationaryMass (n+1) (stock f n v))).sum ≤
      exp (-(a*(n:ℝ)^p/log n))

def success (f : ℕ → ℕ) (n v : ℕ) : Prop :=
  (failed f n v).length < (candidates f n v).length

theorem transfer {f : ℕ → ℕ} {p c a : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c) (ha : 0 < a) (hr : rare f p a) :
    ∀ᶠ n in atTop, ∀ v, Usable f n v → success f n v ∧
    ((failed f n v).length:ℝ)/(candidates f n v).length ≤
      exp (-((a/2)*(n:ℝ)^p/log n)) := by
  filter_upwards [InventoryBridge.super_transfer hp hc hf ha,hr,
    eventually_ge_atTop 2] with n hn hh hn2
  intro v hv
  obtain ⟨hw,hb⟩ := hn _ (thick (by omega) hv) (failure f n) (hh v hv)
  refine ⟨?_,hb⟩
  have hl := log_pos (show (1:ℝ)<n by exact_mod_cast (show 1<n by omega))
  have hu : exp (-((a/2)*(n:ℝ)^p/log n)) < 1 := exp_lt_one_iff.mpr (by
    exact neg_neg_of_pos (by positivity))
  exact Nat.cast_lt.mp ((div_lt_one (Nat.cast_pos.mpr hw)).mp (hb.trans_lt hu))

#print axioms transfer
#print axioms full_usable
end Superlinear
