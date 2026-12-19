import Probability.Euler.LastExit
import Probability.Paths.TourHits

noncomputable section
open Classical LastExit
namespace TourFiber.Network
variable {m : ℕ} [NeZero m] {V O I C : Type}
variable [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
variable (N : Network (ZMod m) O I V C)
  (p : Maps N.row N.col) (G : BalancedDigraph V O)
  (hs : G.src = N.src) (hd : ∀ o, G.dst o = N.dst (p.val o))

def routes (hs : G.src = N.src) (hd : ∀ o, G.dst o = N.dst (p.val o)) : Maps N.dst N.src ≃ G.SuccessorPerm where
  toFun r := ⟨p.val.trans r.val, fun o => by
    rw [hs,Equiv.trans_apply,r.property,hd]⟩
  invFun σ := ⟨p.val.symm.trans σ.val, fun i => by
    rw [← hs,Equiv.trans_apply,σ.property,hd,Equiv.apply_symm_apply]⟩
  left_inv r := by apply Subtype.ext; ext i; simp
  right_inv σ := by apply Subtype.ext; ext i; simp

variable (hm : m = Fintype.card O) (hz : N.root = 0) (hn : ∀ z, N.next z = z+1)
include hs hd hm hz hn in
theorem reads_iff (r : Maps N.dst N.src) :
    (∃ w, N.Reads w (p,r)) ↔ ∀ o, ∃ n : ℕ, (N.routes p G hs hd r).val^[n] N.anchor = o := by
  let σ := N.routes p G hs hd r
  constructor
  · rintro ⟨w,e,root,_,step⟩ o
    obtain ⟨z,rfl⟩ := e.surjective o
    obtain ⟨k,rfl⟩ := N.orbit z
    refine ⟨k, ?_⟩
    induction k with
    | zero => exact root.symm
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',ih]; exact step _
  intro orbit
  have spec := G.eulerCircuit_orbit_props (e₀ := N.anchor) ⟨σ,orbit⟩
  let f (z : ZMod m) := σ.val^[z.val] N.anchor
  have sur : Function.Surjective f := by
    intro o
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp (spec.2.1 o)
    refine ⟨(i.val : ZMod m), ?_⟩
    unfold f
    rw [ZMod.val_natCast_of_lt (show i.val < m by rw [hm]; exact i.isLt)]
    exact hi
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨sur, by rw [ZMod.card,hm]⟩
  let e := Equiv.ofBijective f bij
  refine ⟨fun z => N.src (e z),e,?_,fun _ => rfl,?_⟩
  · change f N.root = _
    simp [hz,f]
  · intro z
    change σ.val (f z) = f (N.next z)
    rw [hn]
    unfold f
    rw [← Function.iterate_succ_apply' (⇑σ.val)]
    have eq : z+1 = ((z.val+1 : ℕ) : ZMod m) := by simp
    rw [eq, ZMod.val_natCast]
    by_cases h : z.val+1 < m
    · rw [Nat.mod_eq_of_lt h]
    · have k : z.val+1 = m := by have := z.val_lt; omega
      rw [k,Nat.mod_self,Function.iterate_zero_apply]
      have cyc : σ.val^[Fintype.card O] N.anchor = N.anchor := spec.2.2
      rw [← k.trans hm] at cyc
      exact cyc

#print axioms reads_iff

include hs hd hm hz hn in
theorem conditional_count [Fintype I] :
    Nat.card {r : Maps N.dst N.src // ∃ w, N.Reads w (p,r)} *
       (∏ v, G.deg v) =
    Nat.card (G.InTree (N.src N.anchor)) * Nat.card (Maps N.dst N.src) := by
  let iso : {r : Maps N.dst N.src // ∃ w, N.Reads w (p,r)} ≃ G.EulerCircuit N.anchor :=
    (N.routes p G hs hd).subtypeEquiv (fun r => N.reads_iff p G hs hd hm hz hn r)
  rw [Nat.card_congr iso, Nat.card_congr (N.routes p G hs hd), ← hs]
  simpa only [Nat.card_eq_fintype_card] using G.eulerCircuit_mul_prod_deg N.anchor

#print axioms conditional_count
end TourFiber.Network
