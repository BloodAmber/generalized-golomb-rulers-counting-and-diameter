import Counting.Relative.JointBudget
import Mathlib.Data.List.Sort

namespace RulerInterval.Relative.Joint
open Greedy Adjacency ExactRuler
variable {K t : ℕ} {D : Finset ℕ}

abbrev stockList (K t : ℕ) := greedyList lmCap (K+1) t

structure State (K t : ℕ) (D : Finset ℕ) where
  ws : List ℕ
  v : List ℕ
  b : ↥(tracked K D) → ℕ
  sub : ws.Sublist (stockList K t)
  len : v.length ≤ 2*K
  letters : ∀ x ∈ v, 2 ≤ x ∧ x ≤ K+2
  used : ∀ i, b i + ws.length ≤ (stockList K t).length

def start (K t : ℕ) (D : Finset ℕ) : State K t D :=
  ⟨stockList K t,[],0,List.Sublist.refl _,by simp,by simp,by simp⟩

lemma State.letter (s : State K t D) {x : ℕ} (hx : x ∈ s.ws) : 2 ≤ x ∧ x ≤ K+2 := by
  have h := List.count_pos_iff.mpr (s.sub.subset hx)
  rw [stockList,greedyList_count,greedyCount] at h
  unfold lmCap at h
  split_ifs at h <;> omega

def State.next (s : State K t D) (x : ℕ) (hx : x ∈ s.ws) : State K t D where
  ws := s.ws.erase x
  v := (x::s.v).take (2*K)
  b := fun i => (prefixSums (x::s.v)).count i.val + s.b i
  sub := List.erase_sublist.trans s.sub
  len := List.length_take_le _ _
  letters := by
    have h : ∀ y ∈ x::s.v, 2 ≤ y ∧ y ≤ K+2 :=
      List.forall_mem_cons.mpr ⟨s.letter hx,s.letters⟩
    exact fun y hy => h y (List.mem_of_mem_take hy)
  used := by
    intro i
    have h := s.used i
    have hp : ∀ a ∈ x::s.v, 0 < a :=
      List.forall_mem_cons.mpr ⟨by have := s.letter hx; omega,
        fun a ha => by have := s.letters a ha; omega⟩
    have hn := List.length_pos_of_mem hx
    rw [LMTransfer.single hp,List.length_erase_of_mem hx]
    split <;> omega

abbrev Code (K m : ℕ) (D : Finset ℕ) :=
  (Fin (K+1) → Fin (K+2)) × (Fin (2*K) → Fin (K+3)) × (↥(tracked K D) → Fin (m+1))

def encode (ht : t ≤ K) (s : State K t D) : Code K (stockList K t).length D :=
  (fun i => ⟨s.ws.count (i.val+2),by
    have h := s.sub.count_le (i.val+2)
    rw [stockList,greedyList_count,greedyCount] at h
    unfold lmCap at h
    split_ifs at h <;> omega⟩,
   fun i => ⟨s.v[i.val]?.getD 0,by
    cases he : s.v[i.val]? with
    | none => simp
    | some x => have := s.letters x (List.mem_of_getElem? he); simp; omega⟩,
   fun i => ⟨s.b i,by have := s.used i; omega⟩)

theorem encode_injective (ht : t ≤ K) : Function.Injective (encode (D:=D) ht) := by
  intro s r e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg (fun p => p.2.1) e
  have e3 := congrArg (fun p => p.2.2) e
  have hw : s.ws = r.ws := by
    have hs : (stockList K t).Pairwise (· ≤ ·) := by
      rw [stockList,← stock_list]
      exact inventoryList_sorted _ _
    apply List.eq_of_perm_of_sorted (r:=(· ≤ ·)) _ (hs.sublist s.sub) (hs.sublist r.sub)
    apply List.perm_iff_count.mpr
    intro x
    by_cases hx : 2 ≤ x ∧ x ≤ K+2
    · have h := congrArg Fin.val (congrFun e1 ⟨x-2,by omega⟩)
      simpa only [encode,show x-2+2 = x by omega] using h
    rw [List.count_eq_zero_of_not_mem (fun h => hx (s.letter h)),
      List.count_eq_zero_of_not_mem (fun h => hx (r.letter h))]
  have hv : s.v = r.v := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 2*K
    · have h : s.v[i]?.getD 0 = r.v[i]?.getD 0 := congrArg Fin.val (congrFun e2 ⟨i,hi⟩)
      cases he : s.v[i]? <;> cases hf : r.v[i]? <;> simp [he,hf] at h ⊢
      · have := r.letters _ (List.mem_of_getElem? hf); omega
      · have := s.letters _ (List.mem_of_getElem? he); omega
      · exact h
    rw [List.getElem?_eq_none (s.len.trans (Nat.le_of_not_lt hi)),
      List.getElem?_eq_none (r.len.trans (Nat.le_of_not_lt hi))]
  have hb : s.b = r.b := funext fun i => congrArg Fin.val (congrFun e3 i)
  cases s; cases r
  simp only at hw hv hb
  subst_vars
  rfl

theorem code_card (K m : ℕ) (D : Finset ℕ) :
    Fintype.card (Code K m D) = codes K m D := by
  simp [Code,codes,Fintype.card_fun,mul_assoc]

def State.value (s : State K t D) := walk K D s.ws.length s.ws s.v s.b

theorem step_value (s : State K t D) (hn : 0 < s.ws.length) :
    s.value = ∑ x ∈ s.ws.toFinset.attach,
      if K+2 ≤ x.val + s.v.headD (K+2) then
        (s.next x.val (List.mem_toFinset.mp x.property)).value else 0 := by
  unfold State.value
  conv_lhs => rw [show s.ws.length = (s.ws.length-1)+1 by omega,walk,← Finset.sum_attach]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [State.next,List.length_erase_of_mem (List.mem_toFinset.mp x.property)]

theorem state_bound (ht : t ≤ K) (D : Finset ℕ) :
    Nat.card (State K t D) ≤ codes K (K*(K+1)/2+t) D := by
  letI := Fintype.ofInjective _ (encode_injective (D:=D) ht)
  rw [Nat.card_eq_fintype_card]
  have h := Fintype.card_le_of_injective _ (encode_injective (D:=D) ht)
  rwa [code_card,stockList,greedyList_length,cap_lmCap_eq] at h

open Finset

theorem all_states (hk : 128 ≤ K) (ht : t ≤ K) :
    let m := K*(K+1)/2+t
    ((∑ j ∈ range K, ∑ D ∈ (far K m).powersetCard j, Nat.card (State K t D) : ℕ) : ℝ)
      ≤ Real.exp (142*K*Real.log (K+3)) := by
  intro m
  apply le_trans _ (budget_exp (by omega) (sizes hk ht (show m = _ from rfl)).2)
  exact Nat.cast_le.mpr (sum_le_sum fun j _ => sum_le_sum fun D _ => state_bound ht D)

theorem total_error (hk : 128 ≤ K) (hl : 12000000 ≤ Real.log K) (ht : t ≤ K) :
    |(total K t:ℝ) / (2*(Marks.rulers (K*(K+1)/2+t)).ncard) - 1| ≤
      Real.exp (-(10*LMScale.base K^222)) := by
  rw [total_eq hk ht]
  exact relative (by omega) hl ht

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.encode_injective
#print axioms RulerInterval.Relative.Joint.code_card
#print axioms RulerInterval.Relative.Joint.step_value
#print axioms RulerInterval.Relative.Joint.state_bound
#print axioms RulerInterval.Relative.Joint.all_states
#print axioms RulerInterval.Relative.Joint.total_error
