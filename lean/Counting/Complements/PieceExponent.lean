import Counting.Complements.PieceLower

namespace Pieces
open Adjacency ComplementPairs.Stage
noncomputable section

/-- Uniform polynomial rank bound, with the prefactor allowed to depend on h. -/
def polynomialRows (h r : ℕ) : Prop :=
  ∃ C : ℕ, ∀ {T c : ℕ} {ws : List ℕ}, h < c → 2*c ≤ T →
    ws.Pairwise (· ≤ ·) → (∀ y ∈ ws, 0 < y) → 0 < (validWords T ws).length →
    ∀ {X Y : Type} [Fintype X] [Fintype Y] (G : X → ArrayTest) (F : Y → ArrayTest),
    (Matrix.of fun x y => avg (validWords T ws)
      (fun w => F y (tailRows T c h w) * G x (earlyCells T c h w))).rank ≤ C * (ws.length+1)^r

lemma row_upper (h : ℕ) : polynomialRows h (3*(h+1)) := by
  refine ⟨2^(2*(h+1)),?_⟩
  intro T c ws hc hu hs hp _ X Y _ _ G F
  rw [Nat.mul_comm]
  exact row_rank hc hu hs hp G F

lemma row_lower {h r : ℕ} (hr : polynomialRows h r) : h ≤ r := by
  obtain ⟨C,hC⟩ := hr
  let b := h
  let n := C * (8*b+2)^r
  obtain ⟨hlen,hs,hp,hn,he⟩ := RunContacts.normalized h n
  have h1 := hC (by unfold RunContacts.c; omega : h < RunContacts.c h)
    (by unfold RunContacts.c RunContacts.T; omega) hs hp hn
    (RunContacts.prefixTest (h:=h) (n:=n)) (RunContacts.suffixTest (h:=h) (n:=n))
  rw [he,hlen] at h1
  by_contra! hlt
  have hm : 8*(b*n)+1+1 ≤ (8*b+2)*(n+1) := by nlinarith
  have bad : (n+1)^b ≤ n*(n+1)^r := calc
    _ ≤ C * (8*(b*n)+1+1)^r := h1
    _ ≤ C * ((8*b+2)*(n+1))^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ = _ := by rw [mul_pow,← mul_assoc]
  have h2 : (n+1)^(r+1) ≤ (n+1)^b := Nat.pow_le_pow_right (by omega) hlt
  rw [pow_succ',add_mul,one_mul] at h2
  have : 0 < (n+1)^r := by positivity
  omega

open scoped Classical in
def rowDegree (h : ℕ) := Nat.find (show ∃ r, polynomialRows h r from ⟨_,row_upper h⟩)

theorem row_degree (h : ℕ) :
    polynomialRows h (rowDegree h) ∧
    (∀ r, polynomialRows h r → rowDegree h ≤ r) ∧
    h ≤ rowDegree h ∧ rowDegree h ≤ 3*(h+1) := by
  classical
  unfold rowDegree
  exact ⟨Nat.find_spec _,fun _ hr => Nat.find_min' _ hr,
    row_lower (Nat.find_spec _),Nat.find_min' _ (row_upper h)⟩

end
end Pieces
#print axioms Pieces.row_degree
