import Diameter.Sublinear.SublinearMoment

noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV RulerMixing Real
variable (s : Settings) {r m a : ℕ}

def readWindow (w : Fin m → s.Letter) (j r : ℕ) : Fin r → s.Letter :=
  fun i => if h : j+i.val < m then w ⟨j+i.val,h⟩ else
    ⟨s.K,mem_Icc.mpr (by have := s.cut; have := s.size; omega)⟩

def score (E : (Fin r → s.Letter) → Bool) (S : Finset ℕ) (w : Fin m → s.Letter) : ℝ :=
  ∑ j ∈ S, if E (s.readWindow w j r) then (1:ℝ) else 0

lemma score_prefix (E : (Fin r → s.Letter) → Bool) (S : Finset ℕ)
    (hS : ∀ j ∈ S, j+r ≤ a) (h : a ≤ m) (w : Fin m → s.Letter) :
    s.score E S (prefixOf h w) = s.score E S w := by
  apply sum_congr rfl
  intro j hj
  have he : s.readWindow (prefixOf h w) j r = s.readWindow w j r := by
    funext i
    have := hS j hj
    rw [readWindow,readWindow]
    simp only [dif_pos (show j+i.val < a by omega),dif_pos (show j+i.val < m by omega)]
    rfl
  rw [he]

def moment (E : (Fin r → s.Letter) → Bool) (S : Finset ℕ) (m : ℕ) (θ : ℝ) :=
  ∑ w, markovPathDist s.chain m w * exp (θ*s.score E S w)

lemma moment_prefix (E : (Fin r → s.Letter) → Bool) (S : Finset ℕ)
    (hS : ∀ j ∈ S, j+r ≤ a) (h : a ≤ m) (θ : ℝ) :
    s.moment E S m θ = s.moment E S a θ := by
  have he := expect_map (markovPathDist s.chain m) (prefixOf h)
    (fun u => exp (θ*s.score E S u))
  rw [← show prefixDist (markovPathDist s.chain m) h =
      pushforward (prefixOf h) (markovPathDist s.chain m) from rfl,
    prefixDist_markovPathDist] at he
  simp_rw [s.score_prefix E S hS h] at he
  exact he

lemma score_append (E : (Fin r → s.Letter) → Bool) (S : Finset ℕ)
    (hS : ∀ j ∈ S, j+r ≤ a) (gap : ℕ) (hj : a+gap ∉ S)
    (u : Fin a → s.Letter) (w : Fin (gap+r) → s.Letter) :
    s.score E (insert (a+gap) S) (Fin.append u w) =
      s.score E S u + (if E (lastR gap r w) then 1 else 0) := by
  have hp : prefixOf (Nat.le_add_right a (gap+r)) (Fin.append u w) = u := by
    funext i
    exact Fin.append_left _ _ i
  have hw : s.readWindow (Fin.append u w) (a+gap) r = lastR gap r w := by
    funext i
    unfold readWindow lastR
    rw [dif_pos (by omega)]
    have he : (⟨a+gap+i.val,by omega⟩ : Fin (a+(gap+r))) =
        Fin.natAdd a (Fin.natAdd gap i) := Fin.ext (by simp [Nat.add_assoc])
    rw [he,Fin.append_right]
  have hs := s.score_prefix E S hS (Nat.le_add_right a (gap+r)) (Fin.append u w)
  rw [hp] at hs
  unfold score at *
  rw [sum_insert hj,hw,← hs,add_comm]

end Sublinear.Settings
#print axioms Sublinear.Settings.moment_prefix
#print axioms Sublinear.Settings.score_append
