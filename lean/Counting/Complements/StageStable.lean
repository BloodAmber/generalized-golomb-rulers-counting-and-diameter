import Counting.Complements.StageAction
import Counting.Complements.StageBoundary

namespace ComplementPairs.Stage
open Adjacency

def Sorted (T : ℕ) (ord : List Item) :=
  ord.Pairwise (fun x y => stage T y.1 ≤ stage T x.1)

def flat (F : Test) := ∀ p q z, F p q z = F p q 0

lemma absent (u v : ℕ) (w : List ℕ) (h : u ∉ w) : edges u v w = 0 := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at h
    cases l with
    | nil => rfl
    | cons b l =>
      rw [edges,if_neg (fun hh => h.1 hh.1.symm),zero_add,ih h.2]

variable {T i : ℕ} {x : Item} {xs l : List Item}

lemma stable_low (hi : 0 < i) (hl : 2*i < T) (hne : i ≠ stage T x.1)
    (hv : ValidOrder T (x::xs)) (ho : Sorted T (x::xs))
    (hpos : ∀ y ∈ xs, 0 < y.1)
    (hw : l ∈ buildValid T xs) {F : Test} (hf : i < stage T x.1 → flat F)
    {p : List Item} (h : p ∈ validInsertions T x l) :
    read i (T-i) F p = read i (T-i) F l := by
  obtain ⟨hperm,ha,hr,_⟩ := branch_data hv hw
  obtain ⟨hin,hvalid⟩ := ((mem_validInsertions_iff _ _ _ _).mp h)
  obtain ⟨s,t,rfl,rfl⟩ := mem_insertAll_iff.mp hin
  have hp := fun y (hy : y ∈ s++t) => hpos y (hperm.mem_iff.mp hy)
  obtain ⟨h1,h2⟩ := (legal s t ha hp hr).mp hvalid
  have ha' : (s.map Prod.fst).getLast?.getD 0 ≠ i := by omega
  have hc' : (t.map Prod.fst).head?.getD 0 ≠ i := by omega
  have hx : x.1 ≠ i := by unfold stage at hne; omega
  have hy : x.1 ≠ T-i := by unfold stage at hne; omega
  have hb : 0 < T-i := by omega
  have h3 := edit hi hb s t x
  have h4 := edit hb hi s t x
  simp only [ha',hc',hx,hy,false_and,and_false,if_false,add_zero] at h3 h4
  simp only [read,h3,h4]
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · rw [hf hlt,hf hlt _ _ (edges _ _ ((s++t).map Prod.fst))]
  · have hz : T-i ∉ (s++t).map Prod.fst := by
      intro hm
      obtain ⟨y,hy',he⟩ := List.mem_map.mp hm
      have hh := (List.pairwise_cons.mp ho).1 y (hperm.mem_iff.mp hy')
      unfold stage at hh hgt
      omega
    have hz' : T-i ∉ (s++x::t).map Prod.fst := by
      simpa [List.map_append,Ne.symm hy] using hz
    rw [absent _ (T-i) _ hz,absent _ (T-i) _ hz']

lemma stable (hi : 0 < i) (hl : 2*i≤T) (hne : i ≠ stage T x.1)
    (hv : ValidOrder T (x::xs)) (ho : Sorted T (x::xs))
    (hpos : ∀ y ∈ xs, 0 < y.1)
    (hw : l ∈ buildValid T xs) {F : Test} (hf : i < stage T x.1 → flat F)
    {p : List Item} (h : p ∈ validInsertions T x l) :
    read i (T-i) F p = read i (T-i) F l := by
  rcases hl.eq_or_lt with he|hlt
  · have hn : i ∉ l.map Prod.fst := by
      intro hm
      obtain ⟨y,hy,hy'⟩ := List.mem_map.mp hm
      have hh := (List.pairwise_cons.mp ho).1 y ((branch_data hv hw).1.mem_iff.mp hy)
      unfold stage at hh hne
      omega
    have hn' : i ∉ p.map Prod.fst := by
      have hh := (perm_of_mem_insertAll ((mem_validInsertions_iff _ _ _ _).mp h).1).map Prod.fst
      rw [hh.mem_iff,List.map_cons,List.mem_cons]
      exact not_or.mpr ⟨by unfold stage at hne; omega,hn⟩
    rw [show T-i=i by omega]
    simp only [read,absent _ i _ hn,absent _ i _ hn']
  · exact stable_low hi hlt hne hv ho hpos hw hf h

end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.absent
#print axioms ComplementPairs.Stage.stable_low
#print axioms ComplementPairs.Stage.stable
