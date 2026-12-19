import Probability.Euler.LMBEST

noncomputable section
open Classical Finset
namespace LMGraph
variable {K t : ℕ}

def prior (v : Vertex K t) := univ.filter (fun u => edge u v)

lemma prior_card (hK : 2 ≤ K) (ht : t ≤ K) (v : Vertex K t) :
    (prior v).card = count v := by
  let G := graph hK t 1 0
  let e : {a : G.Arc // a.val.2 = v} ≃ {u : Vertex K t // edge u v} :=
    { toFun := fun a => ⟨a.val.val.1, by simpa [G, graph, a.property] using a.val.property⟩
      invFun := fun u => ⟨⟨(u.val, v), u.property⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨u, w⟩, he⟩, h⟩
        change w = v at h
        subst w
        rfl
      right_inv := fun _ => rfl }
  have h := in_degree hK ht 1 0 v
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  exact h

/-- Start with v and expose n predecessors in reverse time. -/
def past : ℕ → Vertex K t → (List (Vertex K t) → ℝ) → ℝ
  | 0, v, f => f [v]
  | n+1, v, f => (count v : ℝ)⁻¹ * ∑ u ∈ prior v, past n u (fun l => f (v :: l))

lemma past_mono (n : ℕ) (v : Vertex K t) (f g : List (Vertex K t) → ℝ)
    (h : ∀ l, f l ≤ g l) : past n v f ≤ past n v g := by
  induction n generalizing v f g with
  | zero => exact h _
  | succ n ih =>
    rw [past, past]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => ih _ _ _ (fun _ => h _))
      (by positivity)

lemma past_sum {α : Type} (s : Finset α) (n : ℕ) (v : Vertex K t)
    (f : α → List (Vertex K t) → ℝ) :
    past n v (fun l => ∑ a ∈ s, f a l) = ∑ a ∈ s, past n v (f a) := by
  induction n generalizing v f with
  | zero => simp [past]
  | succ n ih =>
    simp only [past]
    rw [← mul_sum, sum_comm (s := s)]
    exact congrArg _ (sum_congr rfl fun u _ => ih u (fun a l => f a (v :: l)))

lemma past_const (hK : 2 ≤ K) (ht : t ≤ K) (n : ℕ) (v : Vertex K t) (a : ℝ) :
    past n v (fun _ => a) = a := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have h : (0 : ℝ) < count v := by exact_mod_cast count_pos v
    simp only [past, ih, sum_const, nsmul_eq_mul, prior_card hK ht]
    rw [inv_mul_cancel_left₀ h.ne']

def prefixCost : List (Vertex K t) → ℝ
  | [] => 1
  | [_] => 1
  | i :: j :: l => (count i : ℝ)⁻¹ * prefixCost (j :: l)

lemma past_prefix (hK : 2 ≤ K) (ht : t ≤ K) (n : ℕ) (i v : Vertex K t)
    (l : List (Vertex K t)) (hl : l.length ≤ n)
    (he : (i :: l).Chain' (fun x y => edge y x)) (a : ℝ) :
    past n v (fun p => if (i :: l) <+: p then a else 0) =
      if v = i then prefixCost (i :: l) * a else 0 := by
  induction n generalizing i v l with
  | zero =>
    have hz : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp [past, prefixCost, eq_comm]
  | succ n ih =>
    rw [past]
    by_cases hv : v = i
    · subst v
      cases l with
      | nil =>
        simpa [past, prefixCost] using past_const hK ht (n+1) i a
      | cons j l =>
        have hej := (List.chain'_cons.mp he).1
        have htail := (List.chain'_cons.mp he).2
        have hj : j ∈ prior i := mem_filter.mpr ⟨mem_univ _,hej⟩
        simp only [List.cons_prefix_cons, true_and, ↓reduceIte, prefixCost]
        simp_rw [ih j _ l (by simpa using hl) htail]
        rw [sum_ite_eq' _ j, if_pos hj, mul_assoc]
    · simp [List.cons_prefix_cons, Ne.symm hv, hv, past_const hK ht]

#print axioms past_prefix
#print axioms past_sum

end LMGraph
