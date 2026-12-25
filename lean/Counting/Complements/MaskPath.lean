import Counting.Complements.MaskGraph

namespace Orientation
open LastExit Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def chain (r : V) : V → List V → List (V × V)
  | a, [] => [(a,r)]
  | a, b::w => (a,b)::chain r b w

omit [Fintype V] [DecidableEq V] in
lemma chain_source (r a : V) (w : List V) : (chain r a w).map Prod.fst = a::w := by
  induction w generalizing a <;> simp [chain, *]

def inventory (r : V) (M : Table V) : Set (List V) :=
  {w | ∀ i j, (chain r r w).count (i,j) = M i j}

variable (G : BalancedDigraph V E)

lemma trail_chain {a b : V} {es : List E} (ht : G.IsTrailFrom a b es)
    (hn : es ≠ []) : ∃ w, chain b a w = es.map (arcType G) := by
  induction ht with
  | nil => contradiction
  | @cons a b e es he ht ih =>
    by_cases h : es = []
    · subst es
      cases ht
      exact ⟨[],by simp [chain,arcType,he]⟩
    obtain ⟨w,hw⟩ := ih h
    exact ⟨G.dst e :: w,by simp [chain,hw,arcType,he]⟩

lemma chain_trail (r a : V) (w : List V) (es : List E)
    (h : chain r a w = es.map (arcType G)) :
    G.IsTrailFrom a r es ∧ ∃ e, es.head? = some e ∧ G.src e = a := by
  induction w generalizing a es with
  | nil =>
    cases es with
    | nil => simp [chain] at h
    | cons e es =>
      simp [chain,arcType] at h
      obtain ⟨⟨ha,hr⟩,rfl⟩ := h
      exact ⟨.cons ha.symm (hr ▸ .nil _),e,rfl,ha.symm⟩
  | cons b w ih =>
    cases es with
    | nil => simp [chain] at h
    | cons e es =>
      rw [chain,List.map_cons,List.cons.injEq] at h
      have ha : a = G.src e := congrArg Prod.fst h.1
      have hb : b = G.dst e := congrArg Prod.snd h.1
      exact ⟨.cons ha.symm (hb ▸ (ih b es h.2).1),e,rfl,ha.symm⟩

lemma count_list (es : List E) (hd : es.Nodup) (hm : ∀ a, a ∈ es) (i j : V) :
    (es.map (arcType G)).count (i,j) = counts G i j := by
  have h : es.toFinset = univ := by ext; simp [hm]
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hd.filter _),List.toFinset_filter,h,counts,
    Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [Function.comp_def]

lemma trace_equiv (e : E) (hu : ∀ a, G.src a = G.src e → a = e) :
    Set.BijOn (chain (G.src e) (G.src e)) (inventory (G.src e) (counts G)) (traces G e) := by
  refine ⟨?_,?_,?_⟩
  · intro w hw
    have hp : (chain (G.src e) (G.src e) w).Perm (univ.toList.map (arcType G)) := by
      apply List.perm_iff_count.mpr
      rintro ⟨i,j⟩
      have hb {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (a b : α) :
          (a == b) = decide (a = b) := by apply Bool.eq_iff_iff.mpr; simp
      simpa only [List.count_eq_countP,hb] using (hw i j).trans (count_list G univ.toList (nodup_toList univ) (by simp) i j).symm
    have hrel := congrFun (congrFun (List.eq_map_comp_perm (arcType G))
      (chain (G.src e) (G.src e) w)) univ.toList
    rw [← hrel] at hp
    obtain ⟨es,he,hs⟩ := hp
    obtain ⟨ht,a,ha,ha'⟩ := chain_trail G _ _ _ _ he
    exact ⟨⟨es,hs.nodup_iff.mpr (nodup_toList _),
      fun x => hs.mem_iff.mpr (by simp),by rw [ha,hu _ ha'],ht⟩,he.symm⟩
  · intro u _ v _ huv
    simpa only [chain_source,List.cons.injEq,true_and] using congrArg (List.map Prod.fst) huv
  · rintro _ ⟨t,rfl⟩
    obtain ⟨w,hw⟩ := trail_chain G t.trail (by intro h; simpa [h] using t.head_eq)
    exact ⟨w,fun i j => by rw [hw,count_list G _ t.nodup t.mem_all],hw⟩

theorem inventory_det (M : Table V) {r : V} (h : Admissible r M) :
    (Nat.card (inventory r M) : ℝ) = (normalized r M).det := by
  have hr := (unique_root M h).choose_spec
  have he : (graph M h).src (unique_root M h).choose = r := (hr _).mpr rfl
  have heq := trace_equiv (graph M h) (unique_root M h).choose
    (fun a ha => (hr a).mp (ha.trans he))
  rw [he,counts_graph] at heq
  rw [Nat.card_congr (heq.equiv _),← words_det M h]
  rfl

end
end Orientation
#print axioms Orientation.trace_equiv
