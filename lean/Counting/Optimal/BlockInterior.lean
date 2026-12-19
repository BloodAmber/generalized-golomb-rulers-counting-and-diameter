import Diameter.Linear.LowerRange

noncomputable section
open Classical Finset TourFiber LMGraph
namespace LMScale
variable {K t b U : ℕ}

lemma block_close (hb : 0 < b) {i j : Vertex K t} (h : idx b i = idx b j) :
    num i < num j + b := by
  have he : i.val / b = j.val / b := congrArg Fin.val h
  have h1 := Nat.div_add_mod i.val b
  have h2 := Nat.div_add_mod j.val b
  rw [he] at h1
  unfold num
  have := Nat.mod_lt i.val hb
  omega

lemma block_full (hb : 0 < b) (v : Vertex K t) (h : num v + b ≤ K) :
    Nat.card {i // idx b i = idx b v} = b := by
  let a := b * (v.val / b)
  have ha : a ≤ v.val := Nat.mul_div_le _ _
  unfold num at h
  have he (i : Fin b) : (a+i.val)/b = v.val/b := by
    unfold a
    rw [add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt i.isLt, zero_add]
  let e : {i // idx b i = idx b v} ≃ Fin b :=
    { toFun := fun i => ⟨i.val.val % b, Nat.mod_lt _ hb⟩
      invFun := fun k => ⟨⟨a+k.val,by omega⟩, Fin.ext (he k)⟩
      left_inv := by
        intro i
        have hd : i.val.val / b = v.val / b := congrArg Fin.val i.property
        apply Subtype.ext
        apply Fin.ext
        change b*(v.val/b)+i.val.val%b = _
        rw [← hd,Nat.div_add_mod]
      right_inv := by
        intro i
        apply Fin.ext
        change (b*(v.val/b)+i.val)%b = _
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma interior (hb : 0 < b) (i j : Vertex K t)
    (hi : num i + b ≤ K) (hj : num j + b ≤ K)
    (hs : K+1+U+2*b < num i + num j) :
    square b U (idx b i) (idx b j) := by
  refine ⟨block_full hb i hi, block_full hb j hj, ?_⟩
  intro x y hx hy
  have h1 := block_close hb hx
  have h2 := block_close hb hy
  have h3 := block_close hb hx.symm
  have h4 := block_close hb hy.symm
  omega

#print axioms interior

variable (hK : 2 ≤ K) (t b U : ℕ)
local notation "G" => graph hK t b U

def exterior : Finset (G).Arc :=
  univ.filter fun e => ¬ square b U (idx b e.val.1) (idx b e.val.2)

lemma exterior_size (hb : 0 < b) :
    (exterior hK t b U).card ≤ (K+1)*(U+4*b+3) := by
  let A := univ.filter (fun e : (G).Arc => K < num e.val.1 + b)
  let B := univ.filter (fun e : (G).Arc => K < num e.val.2 + b)
  let C := univ.filter (fun e : (G).Arc => num e.val.1 + num e.val.2 ≤ K+1+U+2*b)
  have hv : Fintype.card (Vertex K t) ≤ K+1 := by
    unfold Vertex; rw [Fintype.card_fin]; split <;> omega
  have H : (univ.filter fun v : Vertex K t => K < num v + b).card ≤ b+1 := by
    have h := num_bound (univ.filter fun v : Vertex K t => K < num v + b) (K+1-b) (K+2)
      (fun v hv => by
        have h1 := (mem_filter.mp hv).2
        have h2 := weight_le v
        unfold weight at h2
        omega)
    omega
  have hA : A.card ≤ (b+1)*(K+1) := by
    refine le_trans (card_le_card_of_injOn (fun e : (G).Arc => e.val)
      (t:=(univ.filter fun v : Vertex K t => K < num v + b) ×ˢ univ)
      (fun e he => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,
        mem_univ _⟩) Subtype.val_injective.injOn) ?_
    rw [card_product, card_univ]
    exact Nat.mul_le_mul H hv
  have hB : B.card ≤ (K+1)*(b+1) := by
    refine le_trans (card_le_card_of_injOn (fun e : (G).Arc => e.val)
      (t:=univ ×ˢ (univ.filter fun v : Vertex K t => K < num v + b))
      (fun e he => mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩⟩)
      Subtype.val_injective.injOn) ?_
    rw [card_product, card_univ]
    exact Nat.mul_le_mul hv H
  have hC : C.card ≤ (K+1)*(U+2*b+1) := by
    let f (e : (G).Arc) := (e.val.1, num e.val.1 + num e.val.2)
    have hsub : C.image f ⊆ univ ×ˢ Icc (K+1) (K+1+U+2*b) := by
      intro a ha
      obtain ⟨e,he,rfl⟩ := mem_image.mp ha
      have h := edge_lb (show edge e.val.1 e.val.2 from e.property)
      unfold weight at h
      exact mem_product.mpr ⟨mem_univ _,mem_Icc.mpr
        ⟨show K+1 ≤ num e.val.1 + num e.val.2 by omega,(mem_filter.mp he).2⟩⟩
    have hi : Function.Injective f := by
      intro e g h
      obtain ⟨h1,h2⟩ := Prod.mk.inj h
      rw [h1] at h2
      exact Subtype.ext (Prod.ext h1 (Fin.ext (Nat.succ.inj (Nat.add_left_cancel h2))))
    have hc := card_le_card hsub
    rw [card_image_of_injective _ hi,card_product,card_univ,Nat.card_Icc] at hc
    exact hc.trans (Nat.mul_le_mul hv (by omega))
  have hsub : exterior hK t b U ⊆ A ∪ B ∪ C := by
    intro e he
    by_contra hn
    simp [A,B,C] at hn
    exact (mem_filter.mp he).2 (interior hb _ _ hn.1 hn.2.1 hn.2.2)
  refine ((card_le_card hsub).trans (card_union_le _ _)).trans ?_
  refine (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hA hB)) hC).trans_eq ?_
  ring

#print axioms exterior_size
end LMScale
