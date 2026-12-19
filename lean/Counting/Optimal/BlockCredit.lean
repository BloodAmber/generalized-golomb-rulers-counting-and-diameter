import Counting.Optimal.BlockInterior
import Counting.Optimal.FactorialLog

noncomputable section
open Classical Finset TourFiber LMGraph Real
namespace LMScale

variable {K : ℕ} (hK : 2 ≤ K) (t b U m : ℕ) [NeZero m]
local notation "G" => graph hK t b U
local notation "N" => Rectangles.network (graph hK t b U) m

lemma singleton_width {X Y : Type} (f : X → Y) (x : X)
    (h : ∀ y, f y = f x → y = x) : width f x = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨?_,⟨⟨x,rfl⟩⟩⟩
  exact ⟨fun y z => Subtype.ext ((h _ y.property).trans (h _ z.property).symm)⟩

lemma block_credit (e : (G).Arc) (hb : 0 < b) :
    1 - 2*(1+log b)/b - (if e ∈ exterior hK t b U then 1 else 0) ≤
      price (width (N).col e) - price (width (N).outColor e) - price (width (N).inColor e) := by
  let i := e.val.1
  let j := e.val.2
  by_cases h : square b U (idx b i) (idx b j)
  · have match_idx (f : (G).Arc) (hf : (G).color f = (G).color e) :
        idx b f.val.1 = idx b i ∧ idx b f.val.2 = idx b j := by
      change key b U f.val.1 f.val.2 = key b U i j at hf
      unfold key at hf
      rw [if_pos h] at hf
      split at hf
      · exact Prod.mk.inj (Sum.inl.inj hf)
      · contradiction
    have ho : width (N).outColor e ≤ b := by
      let f : {a // (N).outColor a = (N).outColor e} → {v // idx b v = idx b j} :=
        fun a => ⟨a.val.val.2,(match_idx _ (congrArg Prod.snd a.property)).2⟩
      have hi : Function.Injective f := by
        intro a c he
        have hx := congrArg Prod.fst (a.property.trans c.property.symm)
        exact Subtype.ext (Subtype.ext (Prod.ext hx (congrArg Subtype.val he)))
      exact (Nat.card_le_card_of_injective f hi).trans_eq h.2.1
    have hi : width (N).inColor e ≤ b := by
      let f : {a // (N).inColor a = (N).inColor e} → {v // idx b v = idx b i} :=
        fun a => ⟨a.val.val.1,(match_idx _ (congrArg Prod.snd a.property)).1⟩
      have hin : Function.Injective f := by
        intro a c he
        have hx := congrArg Prod.fst (a.property.trans c.property.symm)
        exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val he) hx))
      exact (Nat.card_le_card_of_injective f hin).trans_eq h.1
    have hc : b^2 ≤ width (N).col e := by
      let A := {v // idx b v = idx b i}
      let D := {v // idx b v = idx b j}
      let F (p : A × D) : {a // (N).col a = (N).col e} :=
        ⟨⟨(p.1.val,p.2.val),square_edge h p.1.property p.2.property⟩, by
          change key b U p.1.val p.2.val = key b U i j
          simp only [key,p.1.property,p.2.property,if_pos h]⟩
      have hin : Function.Injective F := by
        intro p z hp
        have he : (p.1.val,p.2.val) = (z.1.val,z.2.val) :=
          congrArg (fun a => a.val.val) hp
        exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Subtype.ext (Prod.mk.inj he).2)
      have hc := Nat.card_le_card_of_injective F hin
      rw [Nat.card_prod, show Nat.card A = b from h.1,show Nat.card D = b from h.2.1] at hc
      simpa only [sq,width] using hc
    have he : e ∉ exterior hK t b U := fun hm => (mem_filter.mp hm).2 h
    rw [if_neg he]
    linarith [rebate b hb,price_mono hc,price_mono ho,price_mono hi]
  · have uniq (f : (G).Arc) (hf : (G).color f = (G).color e) : f = e := by
      change key b U f.val.1 f.val.2 = key b U i j at hf
      unfold key at hf
      rw [if_neg h] at hf
      split at hf
      · contradiction
      · exact Subtype.ext (Sum.inr.inj hf)
    have he : e ∈ exterior hK t b U := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [if_pos he, singleton_width (N).col e uniq,
      singleton_width (N).outColor e (fun f hf => uniq f (congrArg Prod.snd hf)),
      singleton_width (N).inColor e (fun f hf => uniq f (congrArg Prod.snd hf))]
    have hl := log_nonneg (by exact_mod_cast hb : (1:ℝ) ≤ b)
    have h1 : price 1 = 0 := by norm_num [price]
    linarith [show 0 ≤ 2*(1+log b)/b by positivity]

#print axioms block_credit

lemma block_total (ht : t ≤ K) (hm : m = K*(K+1)/2+t) (hb : 0 < b) :
    (m : ℝ) - m * (2*(1+log b)/b) - ((K : ℝ)+1)*(U+4*b+3) ≤
    log (ways (N).col : ℝ) - log (ways (N).outColor : ℝ) - log (ways (N).inColor : ℝ) := by
  have hc : Fintype.card (G).Arc = m := by
    rw [← Nat.card_eq_fintype_card,arc_card hK ht,hm]
  have h := sum_le_sum (s:=univ) (fun e _ => block_credit hK t b U m e hb)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul,card_univ,hc,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,
    sum_sub_distrib,sum_sub_distrib,← log_ways,← log_ways,← log_ways] at h
  have he : ((exterior hK t b U).card : ℝ) ≤ ((K : ℝ)+1)*(U+4*b+3) := by
    exact_mod_cast exterior_size hK t b U hb
  linarith

#print axioms block_total
end LMScale
