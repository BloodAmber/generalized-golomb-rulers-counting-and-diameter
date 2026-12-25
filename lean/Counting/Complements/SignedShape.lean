import Counting.Complements.SignedParse

namespace SignedCover
open Adjacency Finset
open scoped Classical
abbrev Shape := Gaps × Multiset Token × Gaps

def shape (p : ℕ → Bool) (w : Gaps) : Shape :=
  let c := parse p w
  (c.1, c.2.1, c.2.2)

lemma unpack_perm {u v : Gaps} {s t : List Token} (h : s.Perm t) :
    (unpack (u,s,v)).Perm (unpack (u,t,v)) :=
  ((h.flatMap_right expand).append_right v).append_left u

lemma recover (p : ℕ → Bool) (w : Gaps) :
    unpack (parse p w) = w := by
  have h := parse_spec p w
  generalize parse p w = c at *
  obtain ⟨u,t,v⟩ := c
  exact h.2.2.2

lemma split_shape {p : ℕ → Bool} {w u v : Gaps} {s : List Token}
    (he : shape p w = (u,↑s,v)) (hs : s ≠ []) :
    ∃ t, t.Perm s ∧ Path p t ∧ unpack (u,t,v) = w := by
  have h := parse_spec p w
  unfold shape at he
  generalize parse p w = c at *
  obtain ⟨a,t,b⟩ := c
  simp only [Prod.mk.injEq,Multiset.coe_eq_coe] at he
  obtain ⟨rfl,ht,rfl⟩ := he
  obtain ⟨_,_,ha,hb⟩ := h
  exact ⟨t,ht,ha.resolve_left (fun e => hs (List.Perm.nil_eq (show List.Perm [] s from e.1 ▸ ht)).symm),hb⟩

noncomputable def test (p : ℕ → Bool) (T : ℕ) (u v : Gaps) (P : Gaps → Bool)
    (t : List Token) : ℤ :=
  if Path p t ∧ AdjOk T (unpack (u,t,v)) ∧ P (unpack (u,t,v)) then 1 else 0

theorem shape_count {T : ℕ} {ws u v : Gaps} {p : ℕ → Bool} {s : List Token}
    (hs : ws.Pairwise (· ≤ ·)) (hu : early p u) (hv : early p v) (hn : s ≠ [])
    (hw : (unpack (u,s,v)).Perm ws) (P : Gaps → Bool) :
    (∑ t ∈ s.permutations.toFinset, test p T u v P t) =
      ((((validWords T ws).filter P).toFinset.filter
        (fun w => shape p w = (u,↑s,v))).card : ℤ) := by
  unfold test
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  apply card_bij (fun t _ => unpack (u,t,v))
  · intro t h
    simp only [mem_filter,List.mem_toFinset,List.mem_permutations] at h
    obtain ⟨ht,ha,hb,hc⟩ := h
    rw [mem_filter,List.mem_toFinset,List.mem_filter,mem_validWords_iff T hs]
    exact ⟨⟨⟨(unpack_perm ht).trans hw,hb⟩,hc⟩,by simp [shape,inverse hu ha hv,ht]⟩
  · intro a ha b hb he
    have eq := congrArg (parse p) he
    rw [inverse hu (mem_filter.mp ha).2.1 hv,inverse hu (mem_filter.mp hb).2.1 hv] at eq
    exact (Prod.mk.inj (Prod.mk.inj eq).2).1
  · intro w h
    rw [mem_filter,List.mem_toFinset,List.mem_filter,mem_validWords_iff T hs] at h
    obtain ⟨⟨⟨_,ha⟩,hb⟩,hc⟩ := h
    obtain ⟨t,ht,hp,rfl⟩ := split_shape hc hn
    exact ⟨t,mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr ht),hp,ha,hb⟩,rfl⟩

end SignedCover
#print axioms SignedCover.shape_count
