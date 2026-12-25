import Counting.Complements.SignedHistogram

namespace SignedCover.Window
open Greedy Adjacency Finset
open scoped Classical
variable {T h q : ℕ}

/-- The first 2q+1 prefixes include every hit below (q+1)T. -/
lemma truncate (q : ℕ) (w : Gaps) (ha : AdjOk T w) (a d : ℕ)
    (hd : d < a + (q+1)*T) :
    ((prefixSums w).map (a+·)).count d =
    ((prefixSums (w.take (2*q+1))).map (a+·)).count d := by
  induction q generalizing w a with
  | zero =>
    cases w with
    | nil => rfl
    | cons x w =>
      cases w with
      | nil => rfl
      | cons y w =>
        have hh : T ≤ x+y := ha.1
        simp only [zero_add,one_mul] at hd
        have hn : d ∉ ((prefixSums (y::w)).map (x+·)).map (a+·) := by
          simp only [prefixSums,List.mem_map,List.mem_cons]
          rintro ⟨_,⟨_,(rfl|⟨z,_,rfl⟩),rfl⟩,rfl⟩ <;> omega
        change ((a+x) :: ((prefixSums (y::w)).map (x+·)).map (a+·)).count d =
          [a+x].count d
        rw [List.count_cons,List.count_eq_zero_of_not_mem hn,List.count_cons]
        rfl
  | succ q ih =>
    match w with
    | [] => rfl
    | [x] => simp
    | x::y::w =>
      have hh : T ≤ x+y := ha.1
      have hw : AdjOk T w := by
        cases w with
        | nil => trivial
        | cons z w => exact ha.2.2
      rw [Nat.succ_mul] at hd
      have e := ih w hw (a+x+y) (by omega)
      rw [show 2*(q+1)+1 = 2*q+1+2 by omega]
      simp only [List.take_succ_cons,prefixSums,List.map_cons,List.count_cons,List.map_map,
        Function.comp_def,← Nat.add_assoc,e]

def hits (T h : ℕ) (x : ℕ) (v : Gaps) : Bin h :=
  fun k => (prefixSums (x::v)).count (T+k.val)

lemma update (hq : T+h < (q+1)*T) {x : ℕ} {v : Gaps} (ha : AdjOk T (x::v)) :
    band T h (x::v) = hits T h x (v.take (2*q)) + band T h v := by
  funext k
  have e := truncate q (x::v) ha 0 (T+k.val) (by omega)
  simp only [List.take_succ_cons,Nat.zero_add,List.map_id_fun',id_eq] at e
  simp only [band,segSums,List.count_append,Pi.add_apply,hits,e]

def orders (ws : Gaps) := ws.permutations.toFinset

lemma split_orders (ws : Gaps) (hn : ws ≠ []) (f : Gaps → ℕ) :
    ∑ w ∈ orders ws, f w =
      ∑ x ∈ ws.toFinset, ∑ v ∈ orders (ws.erase x), f (x::v) := by
  symm
  rw [Finset.sum_sigma']
  refine sum_bij (fun u _ => u.1 :: u.2) ?_ ?_ ?_ (by intros; rfl)
  · intro u hu
    obtain ⟨hx,hv⟩ := mem_sigma.mp hu
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr
      (((List.mem_permutations.mp (List.mem_toFinset.mp hv)).cons _).trans
        (List.perm_cons_erase (List.mem_toFinset.mp hx)).symm))
  · rintro ⟨a,u⟩ _ ⟨b,v⟩ _ e
    simp only [List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    rfl
  · intro w hw
    have e := List.mem_permutations.mp (List.mem_toFinset.mp hw)
    cases w with
    | nil => exact (hn (List.perm_nil.mp e.symm)).elim
    | cons x w =>
      have hx := e.mem_iff.mp List.mem_cons_self
      refine ⟨⟨x,w⟩,mem_sigma.mpr ⟨List.mem_toFinset.mpr hx,?_⟩,rfl⟩
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr
        ((List.perm_cons x).mp (e.trans (List.perm_cons_erase hx))))

def count (T q : ℕ) (P : Bin h → Bool) : ℕ → Gaps → Gaps → Bin h → ℕ
  | 0, _, _, b => if P b then 1 else 0
  | n+1, ws, v, b => ∑ x ∈ ws.toFinset,
      if T ≤ x + v.headD T then
        count T q P n (ws.erase x) ((x::v).take (2*q)) (hits T h x v + b)
      else 0

noncomputable def score (T : ℕ) (P : Bin h → Bool) (w : Gaps) : ℕ :=
  if AdjOk T w ∧ P (band T h w) then 1 else 0

lemma count_eq (hq : T+h < (q+1)*T) (qp : 0 < q) (P : Bin h → Bool)
    (n : ℕ) (ws v : Gaps) (hn : ws.length = n) (ha : AdjOk T v) :
    count T q P n ws (v.take (2*q)) (band T h v) =
    ∑ w ∈ orders ws, score T P (w.reverse ++ v) := by
  induction n generalizing ws v with
  | zero =>
    have he := List.length_eq_zero_iff.mp hn
    subst ws
    simp [count,orders,List.permutations]
    simp [score,ha]
  | succ n ih =>
    have hw : ws ≠ [] := by intro he; simp [he] at hn
    rw [count,split_orders ws hw]
    refine sum_congr rfl fun x hx => ?_
    have he : (v.take (2*q)).headD T = v.headD T := by
      rw [show 2*q = (2*q-1)+1 by omega]
      cases v <;> rfl
    have ok : AdjOk T (x::v) ↔ T ≤ x + v.headD T := by
      cases v with
      | nil => simp [AdjOk]
      | cons y v => simp [AdjOk,ha]
    rw [he]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    split
    · next h =>
      have hv := ok.mpr h
      have hl : (ws.erase x).length = n := by
        rw [List.length_erase_of_mem (List.mem_toFinset.mp hx),hn]; omega
      have et : (x :: v.take (2*q)).take (2*q) = (x::v).take (2*q) := by
        rw [show 2*q = (2*q-1)+1 by omega]
        simp [List.take_take]
      rw [et,← update hq hv,ih _ _ hl hv]
    · next h =>
      symm
      refine sum_eq_zero fun w _ => if_neg fun hg => ?_
      exact h (ok.mp ((Pieces.adj_join _ _ _).mp hg.1).2.1)

theorem histogram (hq : T+h < (q+1)*T) (qp : 0 < q) (P : Bin h → Bool)
    {ws : Gaps} (hs : ws.Pairwise (· ≤ ·)) :
    count T q P ws.length ws [] 0 =
      ((validWords T ws).filter (P ∘ band T h)).length := by
  have z : band T h [] = 0 := by funext k; simp [band,segSums]
  have e := count_eq hq qp P ws.length ws [] rfl (by trivial)
  simp only [List.take_nil,z,List.append_nil] at e
  rw [e]
  trans ∑ w ∈ orders ws, score T P w
  · refine sum_bij (fun w _ => w.reverse) ?_ (fun _ _ _ _ h => List.reverse_injective h) ?_
      (by intros; rfl)
    · intro w hw
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr ((List.reverse_perm w).trans
        (List.mem_permutations.mp (List.mem_toFinset.mp hw))))
    · intro w hw
      exact ⟨w.reverse,List.mem_toFinset.mpr (List.mem_permutations.mpr ((List.reverse_perm w).trans
        (List.mem_permutations.mp (List.mem_toFinset.mp hw)))),List.reverse_reverse _⟩
  · unfold score
    rw [← sum_filter, sum_const_nat (m := 1) (by simp),Nat.mul_one,
      ← List.toFinset_card_of_nodup ((nodup_validWords T ws).filter _)]
    congr 1
    ext w
    simp [orders,mem_validWords_iff T hs,and_assoc]

end SignedCover.Window
#print axioms SignedCover.Window.histogram
