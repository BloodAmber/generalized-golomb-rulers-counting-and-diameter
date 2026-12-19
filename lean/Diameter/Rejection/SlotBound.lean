import Diameter.Rejection.SlotCount
import Diameter.Rejection.HitWalk
import Diameter.Rejection.LowOrder

open Adjacency
namespace Sharpness
noncomputable section

def Enough (T : ℕ) (q : ℝ) (active : ℕ → Bool) (ord : List Item) : Prop :=
  ∀ x ∈ ord, active x.1 → 2*x.1 < T ∧
    q*ord.length + ((ord.map Prod.fst).count x.1 : ℝ) ≤
      ((ord.map Prod.fst).count (T-x.1) : ℝ)

lemma Enough.tail {T : ℕ} {q : ℝ} {active : ℕ → Bool} {x : Item} {xs : List Item}
    (h : Enough T q active (x::xs)) (hq : 0 ≤ q)
    (hv : ValidOrder T (x::xs)) : Enough T q active xs := by
  intro y hy ha
  obtain ⟨hl,hh⟩ := h y (List.mem_cons_of_mem _ hy) ha
  have hne : x.1 ≠ T-y.1 := by have := hv.1 y hy; omega
  simp only [List.map_cons,List.count_cons,beq_iff_eq,if_neg hne,List.length_cons,
    Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero] at hh
  refine ⟨hl,?_⟩
  split at hh <;> norm_num at hh <;> linarith

def grade (T : ℕ) (p : List Item) := hits T (p.map Prod.fst)

lemma sum_bonus {α : Type} (L : List α) (P : α → Bool) (F : α → ℝ)
    (u v : ℝ) (h : ∀ x ∈ L, u ≤ F x ∧ (P x → v ≤ F x)) :
    L.length*u + (L.countP P:ℝ)*(v-u) ≤ (L.map F).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    specialize ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨ha,hb⟩ := h a (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.countP_cons,
      Nat.cast_add,Nat.cast_one]
    by_cases hp : P a
    · rw [if_pos hp,Nat.cast_one]
      linarith [hb hp]
    · rw [if_neg hp,Nat.cast_zero]
      linarith

lemma step_bound {T : ℕ} {q : ℝ} {active : ℕ → Bool} {x : Item} {xs : List Item}
    (h : Enough T q active (x::xs)) (hq : 0 ≤ q)
    (hv : ValidOrder T (x::xs))
    (ho : ∀ y ∈ xs, 2*x.1 < T → 2*y.1 < T → y.1 ≤ x.1)
    {l : List Item} (hl : l ∈ buildValid T xs) {F : ℕ → ℝ} (hf : Monotone F) :
    let L := validInsertions T x l
    (L.length:ℝ)*(if active x.1 then advance q F else F) (grade T l) ≤
      (L.map (fun p => F (grade T p))).sum := by
  intro L
  obtain ⟨hp,ha⟩ := mem_buildValid_sound T hl
  have hr (y) (hy : y ∈ l) := hv.1 y (hp.mem_iff.mp hy)
  have base := sum_bonus L (gain T l) (fun p => F (grade T p))
    (F (grade T l)) (F (grade T l+1)) (by
      intro p hpl
      exact ⟨hf (hits_mono hr hpl),fun hh => hf (of_decide_eq_true hh)⟩)
  have hdiff : 0 ≤ F (grade T l+1) - F (grade T l) := sub_nonneg.mpr (hf (by omega))
  refine le_trans ?_ base
  split
  next hact =>
    obtain ⟨hx,hc⟩ := h x (by simp) hact
    have ht := gain_count hx l ha (fun y hy => ho _ (hp.mem_iff.mp hy) hx) hr
    have he := (hp.map Prod.fst).count_eq
    have hne : x.1 ≠ T-x.1 := by omega
    simp only [List.map_cons,List.count_cons,beq_iff_eq,if_neg hne,if_true,add_zero,
      Nat.cast_add,Nat.cast_one] at hc
    have hlen : L.length ≤ (x::xs).length := by
      have hn := noAdjBad_of_adjOkItem T x ha (fun y hy hxy => by have := hr y hy; omega)
      unfold L
      rw [length_validInsertions T x l ha hn,hp.length_eq,List.length_cons]
      omega
    rw [he,he] at ht
    have hh : q*(L.length:ℝ) ≤ (L.countP (gain T l):ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlen : (L.length:ℝ) ≤ _) hq
      have h2 := (Nat.cast_le (α:=ℝ)).mpr ht
      push_cast at h2
      change _ ≤ (L.countP (gain T l):ℝ) + _ at h2
      linarith
    unfold advance
    linarith [mul_le_mul_of_nonneg_right hh hdiff]
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hdiff)

end
end Sharpness
#print axioms Sharpness.step_bound
