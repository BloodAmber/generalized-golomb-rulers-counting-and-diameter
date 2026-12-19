import Diameter.Sublinear.SublinearPairs

noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV RulerMixing Real
variable (s : Settings) {u y : ℕ}

def tripleHit (u : ℕ) (w : Fin 3 → s.Letter) :=
  decide ((w 0).val+(w 1).val+(w 2).val = s.K+u)

def triples (u : ℕ) :=
  univ.filter (fun w : Fin 3 → s.Letter => s.tripleHit u w = true ∧
    s.K < (w 0).val+(w 1).val ∧ s.K < (w 1).val+(w 2).val)

def middle (u y : ℕ) := (s.triples u).filter (fun w => (w 1).val = y)

lemma triple_spec {w : Fin 3 → s.Letter} (hw : w ∈ s.middle u y) :
    (w 1).val = y ∧ (w 0).val+y+(w 2).val = s.K+u ∧
    s.K < (w 0).val+y ∧ s.K < (w 2).val+y := by
  simp only [middle,triples,mem_filter,mem_univ,true_and,tripleHit,decide_eq_true_eq] at hw
  omega

lemma end_inj (u y : ℕ) {a : Fin 3} (ha : a = 0 ∨ a = 2) :
    Set.InjOn (fun w : Fin 3 → s.Letter => (w a).val+y-s.K) (s.middle u y) := by
  intro w hw v hv h
  have hw' := s.triple_spec hw
  have hv' := s.triple_spec hv
  change (w a).val+y-s.K = (v a).val+y-s.K at h
  funext i
  apply Subtype.ext
  rcases ha with rfl | rfl <;> fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,
    Fin.reduceFinMk] at * <;> omega

theorem middle_card (hu : 1 ≤ u) (hk : u ≤ s.K) (hy : y ∈ Icc 1 s.K) :
    ((s.middle u y).card:ℝ)*s.K ≤ (y:ℝ)*(u-1:ℝ) := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hy
  have hsub : (s.middle u y).image (fun w => (w 0).val+y-s.K) ⊆
      Icc 1 (u-1+y-s.K) := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    have := s.triple_spec hw
    exact mem_Icc.mpr (by omega)
  have hb := card_le_card hsub
  rw [card_image_of_injOn (s.end_inj u y (Or.inl rfl)),Nat.card_Icc] at hb
  have h : (s.middle u y).card*s.K ≤ y*(u-1) := by
    rcases le_total (u-1+y) s.K with h|h
    · rw [show (s.middle u y).card = 0 by omega]; simp
    · have h1 : (s.middle u y).card + s.K ≤ u-1+y := by omega
      nlinarith [Nat.mul_le_mul_right s.K h1,
        Nat.mul_le_mul_right (u-1) hr, Nat.sub_add_cancel hu,
        Nat.mul_le_mul_right (s.K-y) (show u-1 ≤ s.K by omega),
        Nat.sub_add_cancel hr]
  have hh : ((s.middle u y).card:ℝ)*s.K ≤ (y:ℝ)*((u-1:ℕ):ℝ) := by exact_mod_cast h
  rwa [Nat.cast_sub hu,Nat.cast_one] at hh

def tripleWeight (w : Fin 3 → s.Letter) :=
  s.J (w 0) (w 1) * s.J (w 1) (w 2) / s.H (w 1)

theorem triple_mass (u : ℕ) :
    s.Z * s.eventMass (s.tripleHit u) =
      ∑ y ∈ Icc 1 s.K, ∑ w ∈ s.middle u y, s.tripleWeight w := by
  have hmap : ∀ w ∈ s.triples u, (w 1).val ∈ Icc 1 s.K := fun w _ => s.index (w 1)
  unfold middle
  rw [sum_fiberwise_of_maps_to (g:=fun w : Fin 3 → s.Letter => (w 1).val) hmap s.tripleWeight]
  unfold eventMass pushforward
  rw [mul_sum]
  have he (w : Fin 3 → s.Letter) :
      s.Z * markovPathFromDist s.chain s.π 3 w = s.tripleWeight w := by
    change s.Z*(s.π (w 0)*(s.P (w 0) (w 1)*(s.P (w 1) (w 2)*1))) = _
    rw [mul_one,← mul_assoc (s.π _),pair_mass,← mul_assoc,mul_div_cancel₀ _ s.Z_pos.ne']
    unfold tripleWeight P
    ring
  simp_rw [he]
  symm
  apply sum_subset
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.1⟩
  intro w hw hn
  have h : ¬ (s.K < (w 0).val+(w 1).val ∧ s.K < (w 1).val+(w 2).val) :=
    fun h => hn (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2,h⟩)
  unfold tripleWeight J weight
  rcases not_and_or.mp h with h|h
  · rw [density_zero _ _ (le_of_not_gt h),zero_mul,zero_div]
  · rw [density_zero _ _ (le_of_not_gt h),mul_zero,zero_div]

end Sublinear.Settings
#print axioms Sublinear.Settings.middle_card
#print axioms Sublinear.Settings.triple_mass
