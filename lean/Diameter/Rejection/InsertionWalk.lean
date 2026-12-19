import Diameter.Rejection.SlotBound

open Adjacency
namespace Sharpness
noncomputable section

lemma sum_children {α β : Type} (L : List α) (children : α → List β) (m : ℕ)
    (F : β → ℝ) (G : α → ℝ)
    (h : ∀ x ∈ L, (m:ℝ)*G x ≤ ((children x).map F).sum) :
    (m:ℝ)*(L.map G).sum ≤ ((L.flatMap children).map F).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,mul_add,List.flatMap_cons,List.map_append,List.sum_append]
    exact add_le_add (h x (by simp)) (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

theorem insertion_walk {T : ℕ} {q : ℝ} {act : ℕ → Bool} {ord : List Item}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (h : Enough T q act ord)
    (hv : ValidOrder T ord)
    (ho : ord.Pairwise (fun x y => 2*x.1 < T → 2*y.1 < T → y.1 ≤ x.1))
    {F : ℕ → ℝ} (hf : Monotone F) :
    ((buildValid T ord).length:ℝ)*walk q ((ord.map Prod.fst).countP act) F 0 ≤
      ((buildValid T ord).map (fun p => F (grade T p))).sum := by
  induction ord generalizing F with
  | nil => simp [buildValid,walk,grade,hits]
  | cons x xs ih =>
    obtain ⟨ho1,ho2⟩ := List.pairwise_cons.mp ho
    let m := xs.length + 1 - 2 * xs.countP (isBad T x.1)
    let G := if act x.1 then advance q F else F
    have hg : Monotone G := by unfold G; split; exact advance_mono hq hq' hf; exact hf
    have hw : walk q (((x::xs).map Prod.fst).countP act) F =
        walk q ((xs.map Prod.fst).countP act) G := by
      unfold G
      rw [List.map_cons,List.countP_cons]
      split
      · rw [walk_advance]
      · simp
    have hl : (buildValid T (x::xs)).length = m * (buildValid T xs).length := by
      rw [length_buildValid T hv,orderProduct,length_buildValid T hv.2]
    rw [hw,hl,Nat.cast_mul,mul_assoc,buildValid]
    apply le_trans (mul_le_mul_of_nonneg_left
      (ih (h.tail hq hv) hv.2 ho2 hg) (Nat.cast_nonneg m))
    apply sum_children
    intro l hl
    obtain ⟨hp,ha⟩ := mem_buildValid_sound T hl
    have hn := noAdjBad_of_adjOkItem T x ha (fun y hy hxy => by
      have := hv.1 y (hp.mem_iff.mp hy)
      omega)
    have hm : (validInsertions T x l).length = m := by
      rw [length_validInsertions T x l ha hn,hp.length_eq,hp.countP_eq]
    rw [← hm]
    exact step_bound h hq hv ho1 hl hf

end
end Sharpness
#print axioms Sharpness.insertion_walk
