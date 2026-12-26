import Counting.Complements.MatchMoving

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


def primary (i : ℕ) (w : Population K t) := boundary (K+3) i w.val

def lead (i : ℕ) (w : Population K t) : Board :=
  (flags (K+3) i (ports (K+2) i (K+4) (anchors i w)) (parts i w)
    (ports_length (spec i w))).board

def other (K i : ℕ) : Fee := rest (K+3) i

lemma primary_trail (hi : 2 ≤ i) (hu : 2*i ≤ K+2) (w : Population K t) :
    primary i w = trail (contact (K+3) i) (K+4) (w.val++[K+4]) := by
  have e := contact_count (show 2*i ≤ K+3 by omega) w.val
  rw [padded _ (fun y => by unfold contact; split_ifs <;> omega)
    (fun x => by unfold contact; split_ifs <;> omega)] at e
  rw [padded _ (fun y => by unfold contact; split_ifs <;> omega)
    (fun x => by unfold contact; split_ifs <;> omega)]
  exact e.symm

lemma lead_zero {a : ℕ} {A : Word} (hu : 2*i ≤ T) (ha : ¬late T i a)
    (h : Layout T i a A L ws) :
    fixed (contact (T+1) i) T i a A +
      (L.map (inside (contact (T+1) i))).sum = 0 := by
  induction h with
  | nil => simp [fixed]
  | gap hb hr hl _ ih =>
    have he := inside_zero (T:=T+1) (i:=i) (fun x hx => show late (T+1) i x from
      ⟨(hl.1 x hx).1, (hl.1 x hx).2.trans (by omega)⟩)
    rw [fixed,if_pos hr,List.map_cons,List.sum_cons,he,zero_add,zero_add]
    exact ih hb
  | @shut a b A w C hb hr _ _ ih =>
    have hz : contact (T+1) i a b = 0 := by
      unfold late at ha hb
      unfold contact
      split_ifs <;> omega
    rw [fixed,if_neg hr,hz,zero_add]
    exact ih hb

lemma lead_cell (hu : 2*i ≤ K+2) (w : Population K t) (x y : Fin (matrix i w).n) :
    rimMatrix (contact (K+3) i) i w x y = (lead i w).A x y := by
  let a := portAt i w x
  have hr : room (K+2) i a.1 a.2 :=
    (port_facts (spec i w)).1 a (List.get_mem _ _)
  unfold room at hr
  change rim (contact (K+3) i) a.1 a.2 ((parts i w).get y) =
    mark (K+3) i a ((parts i w).get y)
  generalize (parts i w).get y = l
  have ha : a.1 ≠ i := by omega
  have hb : a.2 ≠ i := by omega
  cases l with
  | nil => simp [rim,contact,mark,bit,ha,hb]
  | cons x l =>
    simp only [rim,contact,mark,bit,List.head?_cons,
      List.getLast?_eq_getLast (show x::l ≠ [] by simp),Option.some.injEq,decide_eq_true_eq,
      ha,hb,false_and,if_false,zero_add,add_zero]
    split_ifs <;> first | decide | omega

lemma lead_watch (hi : 2 ≤ i) (hu : 2*i ≤ K+2) (w : Population K t)
    (σ : Shuffle (matrix i w).n) :
    watch (primary i) i w σ = score (lead i w).A σ := by
  have hp : primary (K:=K) (t:=t) i =
      fun v => trail (contact (K+3) i) (K+4) (v.val++[K+4]) :=
    funext (primary_trail hi hu)
  have hz : core (contact (K+3) i) i w = 0 :=
    lead_zero hu (by unfold late; omega) (spec i w)
  rw [hp,watch_trail hu,hz,zero_add]
  exact sum_congr rfl fun x _ => lead_cell hu w x (σ x)

def movingRecord (i : ℕ) (w : Population K t) (σ : Shuffle (lead i w).n) :
    History K × ℕ :=
  (history w, core (other K i) i w + score (rimMatrix (other K i) i w) σ)

theorem third_moving (hi : 2 ≤ i) (hu : 2*i ≤ K+2) :
    moving (third (K:=K) (t:=t)) (primary i) history (lead i) (movingRecord i) := by
  intro H
  let Z := fun v : Population K t => H (history v) (primary i v) (third v)
  have h := watch_law Z hu (fun z _ _ => z)
  refine h.trans ?_
  apply expect_congr rfl
  intro w _
  apply expect_congr rfl
  intro σ _
  have hh : watch third i w σ =
      watch (fun v : Population K t => trail (other K i) (K+4) (v.val++[K+4])) i w σ +
      watch (primary i) i w σ := by
    simp only [watch,dif_pos hu,third_trail (by omega : 2 ≤ K),primary_trail hi hu,other]
    exact split_trail (show 2*i ≤ K+3 by omega) _ _
  change watch Z i w σ = _
  have he : watch Z i w σ =
      H (watch history i w σ) (watch (primary i) i w σ) (watch third i w σ) := by
    simp [watch,hu,Z]
  rw [he,hh,watch_history,lead_watch hi hu,watch_trail hu]
  rfl

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.primary_trail
#print axioms SlotMatch.Cut.lead_zero
#print axioms SlotMatch.Cut.lead_cell
#print axioms SlotMatch.Cut.lead_watch
#print axioms SlotMatch.Cut.third_moving
