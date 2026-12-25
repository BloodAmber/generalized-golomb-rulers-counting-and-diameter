import Counting.Complements.FrontCompact
import Counting.Complements.RunTests

namespace ComplementPairs.Stage
open Adjacency
noncomputable section

/-- Uniform polynomial rank bound, with the prefactor allowed to depend on h. -/
def polynomialCut (h r : ℕ) : Prop :=
  ∃ C : ℕ, ∀ {T c : ℕ} {ws : List ℕ}, h < c → 2*c ≤ T →
    ws.Pairwise (· ≤ ·) → (∀ y ∈ ws, 0 < y) → 0 < (validWords T ws).length →
    ∀ {X Y : Type} [Fintype X] [Fintype Y] (G : X → List ℕ → ℝ) (F : Y → ArrayTest),
    (Matrix.of fun x y => avg (validWords T ws)
      (fun w => F y (tailRows T c h w) * G x (early T c w))).rank ≤ C * (ws.length+2)^r

lemma cut_upper (h : ℕ) : polynomialCut h ((h+2).choose 2) := by
  refine ⟨2^((h+1).choose 2),?_⟩
  intro T c ws hc hu hs hp hn X Y _ _ G F
  refine (folded_rank hc hu hs hp hn G F).trans ?_
  have he : (h+2).choose 2 = h+1 + (h+1).choose 2 := by
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
  rw [he]
  calc
    _ ≤ (ws.length+2)^(h+1) * (2*(ws.length+2))^((h+1).choose 2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2*ws.length+3 ≤ 2*(ws.length+2)) _)
    _ = 2^((h+1).choose 2) * (ws.length+2)^(h+1+(h+1).choose 2) := by
      rw [mul_pow,pow_add]; ring

lemma cut_lower {h r : ℕ} (hr : polynomialCut h r) : h.choose 2 ≤ r := by
  obtain ⟨C,hC⟩ := hr
  let b := h.choose 2
  let n := C * (5*b+3)^r
  obtain ⟨hlen,hs,hp,hn,he⟩ := EarlyRank.test_rank h n
  have h1 := hC (by unfold EarlyRank.cut; omega : h < EarlyRank.cut h)
    (by unfold EarlyRank.cut EarlyRank.T; omega) hs hp hn
    (EarlyRank.earlyTest (d:=h) (n:=n)) (EarlyRank.lateTest (d:=h) (n:=n))
  rw [he,hlen] at h1
  by_contra! hlt
  have hm : 5*(b*n)+1+2 ≤ (5*b+3)*(n+1) := by nlinarith
  have bad : (n+1)^b ≤ n*(n+1)^r := calc
    _ ≤ C * (5*(b*n)+1+2)^r := h1
    _ ≤ C * ((5*b+3)*(n+1))^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ = _ := by rw [mul_pow,← mul_assoc]
  have h2 : (n+1)^(r+1) ≤ (n+1)^b := Nat.pow_le_pow_right (by omega) hlt
  rw [pow_succ',add_mul,one_mul] at h2
  have : 0 < (n+1)^r := by positivity
  omega

open scoped Classical in
def cutDegree (h : ℕ) := Nat.find (show ∃ r, polynomialCut h r from ⟨_,cut_upper h⟩)

theorem cut_degree (h : ℕ) :
    polynomialCut h (cutDegree h) ∧
    (∀ r, polynomialCut h r → cutDegree h ≤ r) ∧
    h.choose 2 ≤ cutDegree h ∧ cutDegree h ≤ (h+2).choose 2 := by
  classical
  unfold cutDegree
  exact ⟨Nat.find_spec _,fun _ hr => Nat.find_min' _ hr,
    cut_lower (Nat.find_spec _),Nat.find_min' _ (cut_upper h)⟩

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.cut_degree
