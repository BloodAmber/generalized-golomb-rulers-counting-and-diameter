import Diameter.Sublinear.SublinearBlocks

noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV RulerMixing Real
variable (s : Settings) {r m a : ℕ}

lemma moment_step (E : (Fin r → s.Letter) → Bool) (S : Finset ℕ)
    (ha : 1 ≤ a) (hS : ∀ j ∈ S, j+r ≤ a) (gap : ℕ) (hj : a+gap ∉ S)
    {θ : ℝ} (ht : 0 ≤ θ) :
    s.moment E (insert (a+gap) S) (a+(gap+r)) θ ≤
      s.moment E S a θ * exp ((exp θ-1)*s.eventBound E gap) := by
  let f (x : Fin (a+(gap+r)) → s.Letter) :=
    markovPathDist s.chain (a+(gap+r)) x * exp (θ*s.score E (insert (a+gap) S) x)
  have he : s.moment E (insert (a+gap) S) (a+(gap+r)) θ =
      ∑ u : Fin a → s.Letter, ∑ w : Fin (gap+r) → s.Letter, f (Fin.append u w) := by
    rw [← Fintype.sum_prod_type' (fun u w => f (Fin.append u w))]
    exact Fintype.sum_equiv (splitEquiv a (gap+r)) f _
      (fun x => congrArg f ((splitEquiv a (gap+r)).left_inv x).symm)
  rw [he,moment,sum_mul]
  apply sum_le_sum
  intro u _
  have hm := s.restart_moment E gap (u ⟨a-1,by omega⟩) ht
  have hn := (isProb_markovPathDist s.chain a).nonneg u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro w _
  unfold f
  rw [markovPathDist_append _ ha,score_append _ _ _ hS _ hj,mul_add,exp_add]
  ring

theorem sparse_moment (E : (Fin r → s.Letter) → Bool) (S : Finset ℕ) (gap : ℕ)
    (hS : ∀ j ∈ S, gap < j ∧ j+r ≤ m)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → i+r+gap ≤ j)
    {θ : ℝ} (ht : 0 ≤ θ) :
    s.moment E S m θ ≤ exp (S.card * ((exp θ-1)*s.eventBound E gap)) := by
  induction S using Finset.induction_on_max generalizing m with
  | h0 =>
    simp [moment,score,(isProb_markovPathDist s.chain m).sum_eq_one]
  | step j S hj ih =>
    have hjs := hS j (mem_insert_self j S)
    let a := j-gap
    have ha : 1 ≤ a := by unfold a; omega
    have he : a+gap = j := by unfold a; omega
    have hnot : j ∉ S := fun h => lt_irrefl j (hj j h)
    have hb (i) (hi : i ∈ S) : i+r ≤ a := by
      have := hsep i (mem_insert_of_mem hi) j (mem_insert_self j S) (hj i hi)
      omega
    have hi := ih (m:=a) (fun i h => ⟨(hS i (mem_insert_of_mem h)).1,hb i h⟩)
      (fun i h j' h' => hsep i (mem_insert_of_mem h) j' (mem_insert_of_mem h'))
    have hs := s.moment_step E S ha hb gap (by rwa [he]) ht
    rw [he] at hs
    have hall : ∀ i ∈ insert j S, i+r ≤ a+(gap+r) := by
      intro i h
      rcases mem_insert.mp h with rfl | h
      · omega
      · have := hb i h; omega
    rw [s.moment_prefix E _ hall (by omega : a+(gap+r) ≤ m),card_insert_of_not_mem hnot,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add]
    exact hs.trans (mul_le_mul_of_nonneg_right hi (exp_pos _).le)

end Sublinear.Settings
#print axioms Sublinear.Settings.sparse_moment
