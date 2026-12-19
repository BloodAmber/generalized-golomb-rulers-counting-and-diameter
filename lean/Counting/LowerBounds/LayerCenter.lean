import Counting.LowerBounds.LayerScale

noncomputable section
namespace RulerInterval.Layers.Scale
open Finset Real Filter
open scoped Topology
variable {a b : ℝ} {N K : ℕ} {q : ℕ → ℝ}

lemma shift_small (hb : 0 ≤ b) : ∀ᶠ K in atTop, shift b K ≤ K := by
  have ht := coarse (wider (d:=1) (shift_limit hb))
  filter_upwards [positive,ht.eventually (gt_mem_nhds zero_lt_one)] with K hk h
  exact Nat.cast_le.mp ((div_lt_one hk.1).mp h).le

lemma center_limit (hb : 0 ≤ b) :
    Tendsto (fun K => (center b K:ℝ)/(K:ℝ)) atTop (𝓝 1) := by
  have ht := (coarse (wider (d:=1) (shift_limit hb))).const_sub 1
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [positive,shift_small hb] with K hk hs
  dsimp [center]
  rw [Nat.cast_sub hs,sub_div,div_self hk.1.ne']

lemma square_limit (ha : 0 ≤ a) :
    Tendsto (fun K => (radius a K:ℝ)^2/((K:ℝ)*unit 2 K)) atTop (𝓝 (a^2)) := by
  apply ((radius_limit ha).pow 2).congr'
  filter_upwards [positive] with K hk
  obtain ⟨h1,h2⟩ := hk
  dsimp [unit]
  field_simp
  ring

lemma cutoff_square :
    Tendsto (fun K => (cutoff K:ℝ)^2/((K:ℝ)*unit 2 K)) atTop (𝓝 0) := by
  have ht := (coarse (wider (d:=1) cutoff_limit)).mul cutoff_limit
  rw [zero_mul] at ht
  exact ht.congr fun K => by simp only [div_mul_div_comm,pow_two]

lemma geometry (hn : 0 < N) (ha : 0 < a) (hb : 0 ≤ b) :
    ∀ᶠ K in atTop, 0 < radius a K ∧ 2001*(N*radius a K) ≤ center b K ∧
      1 ≤ cutoff K ∧ cutoff K ≤ 2*(N*radius a K)+1 ∧ K ≤ center b K + N*radius a K := by
  have hx := ((coarse (radius_limit ha.le)).const_mul (2001*(N:ℝ)))
  rw [mul_zero] at hx
  have hr := radius_limit ha.le
  have hd := wider (d:=1) (shift_limit hb)
  have hl := wider (d:=1) cutoff_limit
  filter_upwards [positive,(unit_limit 1).eventually (eventually_gt_atTop 0),
    (unit_limit 2).eventually (eventually_ge_atTop 1),
    hx.eventually_lt (center_limit hb) zero_lt_one,hd.eventually_lt hr ha,hl.eventually_lt hr ha]
    with K hk hu hv ht hd' hl'
  have l : cutoff K < radius a K := Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hu).mp hl')
  have d : shift b K < radius a K := Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hu).mp hd')
  have le : radius a K ≤ N*radius a K := Nat.le_mul_of_pos_left _ hn
  have hh : 2001*(N*radius a K) < center b K := by
    rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hk.1] at ht
    rw [mul_assoc] at ht
    exact_mod_cast ht
  have hc : 1 ≤ cutoff K := (Nat.one_le_floor_iff _).mpr hv
  unfold center at *
  omega

end RulerInterval.Layers.Scale
#print axioms RulerInterval.Layers.Scale.geometry
