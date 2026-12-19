import Diameter.Sublinear.SublinearCompensated
import Diameter.Sublinear.SublinearGaps
import Foundations.ExactRuler

noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV Real
variable (s : Settings) {n : ℕ}

def prev (w : Fin (n+1) → s.Letter) : Fin n → s.Letter := fun j => w j.castSucc
def finalLetter (w : Fin (n+1) → s.Letter) := w (Fin.last n)

@[simp] lemma prev_snoc (x : Fin n → s.Letter) (i : s.Letter) :
    s.prev (Fin.snoc x i) = x := by funext j; simp [prev]

@[simp] lemma final_snoc (x : Fin n → s.Letter) (i : s.Letter) :
    s.finalLetter (Fin.snoc x i) = i := by simp [finalLetter]

lemma snoc_decomp (x : Fin (n+1) → s.Letter) :
    Fin.snoc (s.prev x) (s.finalLetter x) = x := (snocEquiv n).left_inv x

lemma sum_last (f : (Fin (n+1) → s.Letter) → ℝ) :
    ∑ w, f w = ∑ x : Fin n → s.Letter, ∑ i : s.Letter, f (Fin.snoc x i) := by
  rw [← Fintype.sum_prod_type' (fun x i => f (Fin.snoc x i))]
  exact Fintype.sum_equiv (snocEquiv n) f _ fun w => congrArg f (s.snoc_decomp w).symm

lemma gaps_last (x : Fin (n+1) → s.Letter) :
    s.gaps x = s.gaps (s.prev x) ++ [(s.finalLetter x).val] := by
  rw [gaps,List.ofFn_succ',List.concat_eq_append]
  rfl

lemma path_snoc (x : Fin (n+1) → s.Letter) (i : s.Letter) :
    markovPathDist s.chain (n+2) (Fin.snoc x i) =
      markovPathDist s.chain (n+1) x * s.P (s.finalLetter x) i := by
  let w : Fin 1 → s.Letter := fun _ => i
  have h : Fin.append x w = Fin.snoc x i := by
    funext t
    refine Fin.lastCases ?_ (fun j => ?_) t
    · rw [Fin.snoc_last]
      have : Fin.last (n+1) = Fin.natAdd (n+1) 0 := by ext; simp
      rw [this,Fin.append_right]
    · rw [Fin.snoc_castSucc]
      have : j.castSucc = Fin.castAdd 1 j := by ext; simp
      rw [this,Fin.append_left]
  rw [← h,markovPathDist_append s.chain (by omega) x w]
  simp only [markovRunFrom,mul_one]
  rfl

def increment (d : ℕ) (u : ℝ) (x : Fin (n+2) → s.Letter) (i k : s.Letter) :=
  u*s.hit d (s.gaps x ++ [i.val]) k -
    (exp u-1)*s.localRate d (s.finalLetter (s.prev x)) (s.finalLetter x)

lemma increment_bound {d : ℕ} (hd : 2*s.K < d) {u : ℝ} (hu : 0 ≤ u)
    (x : Fin (n+2) → s.Letter) (hx : markovPathDist s.chain (n+2) x ≠ 0) :
    ∑ i, s.P (s.finalLetter x) i * ∑ k, s.P i k * exp (s.increment d u x i k) ≤ 1 := by
  have hg := (ExactRuler.bridge _ _).mpr (s.path_adj x hx)
  have he : s.gaps x = s.gaps (s.prev (s.prev x)) ++
      [(s.finalLetter (s.prev x)).val, (s.finalLetter x).val] := by
    rw [s.gaps_last x,s.gaps_last (s.prev x),List.append_assoc]; rfl
  rw [he] at hg
  simp only [increment,he,List.append_assoc,List.cons_append,List.nil_append]
  exact s.compensated hd _ _ _ hg hu

end Sublinear.Settings
#print axioms Sublinear.Settings.increment_bound
