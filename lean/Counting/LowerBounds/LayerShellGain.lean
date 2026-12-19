import Counting.LowerBounds.LayerSteps

noncomputable section
namespace RulerInterval.Layers
open Finset Shannon
variable {T R N L : ℕ} {q : ℕ → ℝ}

local notation "B" => band T R N
local notation "W" => shell T R N q

def binary (v : ℝ) := info v + info (1-v)

private lemma cut (f : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ i ∈ Ioc a c, f i = (∑ i ∈ Ioc a b, f i) + ∑ i ∈ Ioc b c, f i := by
  have hu : Ioc a c = Ioc a b ∪ Ioc b c := by
    ext
    simp only [mem_union,mem_Ioc]
    omega
  rw [hu,sum_union]
  simp only [disjoint_left,mem_Ioc]
  omega

theorem Tail.gain_eq (h : Tail N q) (ht : N*R ≤ T) (hr : 0 < R) :
    gain (T-N*R) (2*(N*R)) B W =
      2*(R:ℝ)*∑ i ∈ range N, binary (q i) := by
  let f := fun x => binary (survival B W x)
  suffices aux : ∀ j ≤ N, ∑ x ∈ Ioc (T-j*R) (T+j*R), f x =
      2*(R:ℝ)*∑ i ∈ range j, binary (q i) by
    unfold gain
    rw [show T-N*R+2*(N*R) = T+N*R by omega]
    exact aux N le_rfl
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have ha : (j+1)*R ≤ T := le_trans (Nat.mul_le_mul_right R hj) ht
    have he : (j+1)*R = j*R + R := Nat.succ_mul j R
    have block (x y : ℕ) (hx : x ∈ Ioc (T+j*R) (T+(j+1)*R))
        (hy : y ∈ Ioc (T-(j+1)*R) (T-j*R)) :
        f x = binary (q j) ∧ f y = binary (q j) := by
      obtain ⟨u,v⟩ := h.steps hj (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2
        (mem_Ioc.mp hy).1 (mem_Ioc.mp hy).2
      simp [f,u,v,binary,add_comm]
    have left : ∑ y ∈ Ioc (T-(j+1)*R) (T-j*R), f y = R*binary (q j) := by
      rw [sum_congr rfl (fun y hy => (block (T+(j+1)*R) y (mem_Ioc.mpr ⟨by omega,le_rfl⟩) hy).2),
        sum_const,Nat.card_Ioc,show T-j*R-(T-(j+1)*R) = R by omega,nsmul_eq_mul]
    have right : ∑ x ∈ Ioc (T+j*R) (T+(j+1)*R), f x = R*binary (q j) := by
      rw [sum_congr rfl (fun x hx => (block x (T-j*R) hx (mem_Ioc.mpr ⟨by omega,le_rfl⟩)).1),
        sum_const,Nat.card_Ioc,show T+(j+1)*R-(T+j*R) = R by omega,nsmul_eq_mul]
    change (∑ x ∈ Ioc (T-(j+1)*R) (T+(j+1)*R), f x) = _
    rw [cut f (b:=T-j*R) (by omega) (by omega),left,
        cut f (b:=T+j*R) (by omega) (by omega),right,ih (by omega),sum_range_succ]
    ring

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Tail.gain_eq
