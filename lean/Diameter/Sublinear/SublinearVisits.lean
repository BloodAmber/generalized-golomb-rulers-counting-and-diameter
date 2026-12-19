import Diameter.SublinearBounds.SublinearAllWindows
noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV RulerMixing Real
variable (s : Settings) {m : ℕ}

def visit (i : s.Letter) (w : Fin 1 → s.Letter) := decide (w 0 = i)

theorem visit_mass (i : s.Letter) : s.eventMass (s.visit i) = s.H i / s.Z := by
  have he : univ.filter (fun w : Fin 1 → s.Letter => s.visit i w = true) =
      {fun _ => i} := by
    ext w
    simp only [mem_filter,mem_univ,true_and,visit,decide_eq_true_eq,mem_singleton]
    constructor
    · intro h
      funext j
      rw [Subsingleton.elim j 0]
      exact h
    · rintro rfl
      rfl
  unfold eventMass pushforward
  rw [he,sum_singleton]
  simp [markovPathFromDist,markovRunFrom,Sublinear.Settings.π]

def visits (i : s.Letter) (w : Fin m → s.Letter) :=
  (univ.filter (fun j => w j = i)).card

theorem visits_eq (i : s.Letter) (w : Fin m → s.Letter) :
    (s.visits i w:ℝ) = s.score (s.visit i) (range m) w := by
  unfold visits score
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  apply card_bij (fun j _ => j.val)
  · intro j hj
    have h := (mem_filter.mp hj).2
    simp [visit,readWindow,j.isLt,h]
  · intro j _ k _ h
    exact Fin.ext h
  · intro j hj
    obtain ⟨h,h'⟩ := mem_filter.mp hj
    have hj' := mem_range.mp h
    refine ⟨⟨j,hj'⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    simpa [visit,readWindow,hj'] using h'

theorem visit_tail (i : s.Letter) (gap : ℕ) (hg : 40*log s.K ≤ (gap:ℝ))
    {η : ℝ} (he : 0 < η) (t : ℝ) :
    ∑ w ∈ univ.filter (fun w : Fin m → s.Letter =>
        (gap:ℝ)+1 + m*(1+η)*(s.H i/s.Z + 2/(s.K:ℝ)^3) + t ≤ s.visits i w),
        markovPathDist s.chain m w ≤
      ((1+gap:ℕ):ℝ)*exp (-(log (1+η)*t/((1+gap:ℕ):ℝ))) := by
  simp_rw [s.visits_eq,← s.visit_mass i]
  exact s.all_windows (s.visit i) m gap le_rfl (by omega) hg he t

end Sublinear.Settings
#print axioms Sublinear.Settings.visit_tail
