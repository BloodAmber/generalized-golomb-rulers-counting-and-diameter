/-
  Greedy lower bound and equality characterization for positive gap sequences
  under general multiplicity constraints `count d ≤ f d`, derived from
  contiguous segment distance constraints.

  Pure Lean 4 (Std/Init only), no `sorry`, no `axiom`, no `native_decide`.
-/

namespace Greedy

/-! ## Finite sums `∑_{d=1}^n h d` -/

/-- Sum of `h d` for `1 ≤ d ≤ n`. -/
def sumUpTo (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpTo h n + h (n + 1)

theorem sumUpTo_add (h₁ h₂ : Nat → Nat) :
    ∀ n, sumUpTo (fun d => h₁ d + h₂ d) n = sumUpTo h₁ n + sumUpTo h₂ n
  | 0 => rfl
  | n + 1 => by
    simp only [sumUpTo, sumUpTo_add h₁ h₂ n]
    omega

theorem sumUpTo_mul_left (c : Nat) (h : Nat → Nat) :
    ∀ n, sumUpTo (fun d => c * h d) n = c * sumUpTo h n
  | 0 => by simp [sumUpTo]
  | n + 1 => by
    simp only [sumUpTo, sumUpTo_mul_left c h n, Nat.mul_add]

theorem sumUpTo_congr {h₁ h₂ : Nat → Nat} :
    ∀ {n}, (∀ d, 1 ≤ d → d ≤ n → h₁ d = h₂ d) → sumUpTo h₁ n = sumUpTo h₂ n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumUpTo]
    have hprev : sumUpTo h₁ n = sumUpTo h₂ n :=
      sumUpTo_congr (fun d hd1 hdn => h d hd1 (Nat.le_succ_of_le hdn))
    have hlast : h₁ (n + 1) = h₂ (n + 1) :=
      h (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_refl _)
    omega

theorem sumUpTo_zero : ∀ n, sumUpTo (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp [sumUpTo, sumUpTo_zero n]

theorem sumUpTo_ite_eq (x : Nat) (v : Nat) :
    ∀ n, sumUpTo (fun d => if x == d then v else 0) n =
      if 1 ≤ x ∧ x ≤ n then v else 0
  | 0 => by
    simp only [sumUpTo]
    split <;> omega
  | n + 1 => by
    simp only [sumUpTo, sumUpTo_ite_eq x v n]
    by_cases hx : x = n + 1
    · subst hx
      have hlt : ¬ (n + 1 ≤ n) := by omega
      simp [hlt]
    · have hbeq : (x == n + 1) = false := beq_false_of_ne hx
      simp only [hbeq]
      by_cases hle : 1 ≤ x ∧ x ≤ n
      · have hle' : 1 ≤ x ∧ x ≤ n + 1 := ⟨hle.1, Nat.le_succ_of_le hle.2⟩
        simp [hle, hle']
      · have hle' : ¬ (1 ≤ x ∧ x ≤ n + 1) := by omega
        simp [hle, hle']

theorem sumUpTo_eq_zero_iff {h : Nat → Nat} :
    ∀ {n}, sumUpTo h n = 0 ↔ ∀ d, 1 ≤ d → d ≤ n → h d = 0
  | 0 => by
    constructor
    · intro _ d hd1 hd0; omega
    · intro _; rfl
  | n + 1 => by
    simp only [sumUpTo]
    constructor
    · intro hsum d hd1 hdn
      have h1 : sumUpTo h n = 0 := by omega
      have h2 : h (n + 1) = 0 := by omega
      by_cases hd : d = n + 1
      · subst hd; exact h2
      · exact (sumUpTo_eq_zero_iff.mp h1) d hd1 (by omega)
    · intro hall
      have h1 : sumUpTo h n = 0 :=
        sumUpTo_eq_zero_iff.mpr (fun d hd1 hdn => hall d hd1 (Nat.le_succ_of_le hdn))
      have h2 : h (n + 1) = 0 :=
        hall (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_refl _)
      omega

theorem sumUpTo_le_sumUpTo {h₁ h₂ : Nat → Nat} :
    ∀ {n}, (∀ d, 1 ≤ d → d ≤ n → h₁ d ≤ h₂ d) → sumUpTo h₁ n ≤ sumUpTo h₂ n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    simp only [sumUpTo]
    have h1 := sumUpTo_le_sumUpTo (n := n) (fun d hd1 hdn => h d hd1 (Nat.le_succ_of_le hdn))
    have h2 := h (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_refl _)
    omega

/-! ## Greedy capacity, cost, inventory, and canonical list -/

/-- Cumulative capacity `∑_{d=1}^K f d`. -/
def cap (f : Nat → Nat) (K : Nat) : Nat :=
  sumUpTo f K

/-- Weighted cumulative capacity `∑_{d=1}^K d * f d`. -/
def weightedCap (f : Nat → Nat) (K : Nat) : Nat :=
  sumUpTo (fun d => d * f d) K

/-- Greedy minimum sum for `m = cap f K + t` gaps. -/
def greedySum (f : Nat → Nat) (K t : Nat) : Nat :=
  weightedCap f K + t * (K + 1)

/-- Greedy multiplicity of value `d` for parameters `(K, t)`. -/
def greedyCount (f : Nat → Nat) (K t : Nat) (d : Nat) : Nat :=
  if d = 0 then 0
  else if d ≤ K then f d
  else if d = K + 1 then t
  else 0

/-- Canonical sorted list containing `f d` copies of `d` for `1 ≤ d ≤ K`. -/
def greedyPrefix (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => greedyPrefix f k ++ List.replicate (f (k + 1)) (k + 1)

/-- Canonical sorted greedy list for parameters `(K, t)`. -/
def greedyList (f : Nat → Nat) (K t : Nat) : List Nat :=
  greedyPrefix f K ++ List.replicate t (K + 1)

theorem greedyPrefix_length (f : Nat → Nat) :
    ∀ K, (greedyPrefix f K).length = cap f K
  | 0 => rfl
  | k + 1 => by
    simp [greedyPrefix, cap, sumUpTo, greedyPrefix_length f k]

theorem greedyList_length (f : Nat → Nat) (K t : Nat) :
    (greedyList f K t).length = cap f K + t := by
  simp [greedyList, greedyPrefix_length]

theorem sum_replicate (n a : Nat) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ, ih, Nat.succ_mul]
    omega

private theorem list_sum_append (l₁ l₂ : List Nat) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    simp [ih]
    omega

private theorem perm_sum_eq {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp; omega
  | trans _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂

theorem greedyPrefix_sum (f : Nat → Nat) :
    ∀ K, (greedyPrefix f K).sum = weightedCap f K
  | 0 => rfl
  | k + 1 => by
    simp only [greedyPrefix, list_sum_append, sum_replicate, weightedCap, sumUpTo,
      greedyPrefix_sum f k]
    rw [Nat.mul_comm]

theorem greedyList_sum (f : Nat → Nat) (K t : Nat) :
    (greedyList f K t).sum = greedySum f K t := by
  simp [greedyList, list_sum_append, greedyPrefix_sum, sum_replicate, greedySum]

theorem greedyPrefix_count (f : Nat → Nat) (d : Nat) :
    ∀ K, (greedyPrefix f K).count d = if 1 ≤ d ∧ d ≤ K then f d else 0
  | 0 => by
    simp only [greedyPrefix, List.count_nil]
    split <;> omega
  | k + 1 => by
    simp only [greedyPrefix, List.count_append, List.count_replicate, greedyPrefix_count f d k]
    by_cases hd : d = k + 1
    · subst hd
      have hlt : ¬ (k + 1 ≤ k) := by omega
      simp [hlt]
    · have hne : (k + 1 == d) = false := beq_false_of_ne (Ne.symm hd)
      simp only [hne]
      by_cases hle : 1 ≤ d ∧ d ≤ k
      · have hle' : 1 ≤ d ∧ d ≤ k + 1 := ⟨hle.1, Nat.le_succ_of_le hle.2⟩
        simp [hle, hle']
      · have hle' : ¬ (1 ≤ d ∧ d ≤ k + 1) := by omega
        simp [hle, hle']

theorem greedyList_count (f : Nat → Nat) (K t d : Nat) :
    (greedyList f K t).count d = greedyCount f K t d := by
  simp only [greedyList, List.count_append, greedyPrefix_count, List.count_replicate, greedyCount]
  by_cases h0 : d = 0
  · subst h0; simp
  · by_cases hle : d ≤ K
    · have h1 : 1 ≤ d ∧ d ≤ K := ⟨by omega, hle⟩
      have hne : (K + 1 == d) = false := beq_false_of_ne (by omega)
      simp [h0, hle, h1, hne]
    · by_cases heq : d = K + 1
      · subst heq
        have h1 : ¬ (1 ≤ K + 1 ∧ K + 1 ≤ K) := by omega
        simp [h0, hle, h1]
      · have h1 : ¬ (1 ≤ d ∧ d ≤ K) := by omega
        have hne : (K + 1 == d) = false := beq_false_of_ne (Ne.symm heq)
        simp [h0, hle, heq, h1, hne]

theorem greedyList_pos (f : Nat → Nat) (K t : Nat) :
    ∀ d ∈ greedyList f K t, 0 < d := by
  intro d hd
  have hc : 0 < (greedyList f K t).count d := List.count_pos_iff.mpr hd
  rw [greedyList_count] at hc
  cases d with
  | zero => simp [greedyCount] at hc
  | succ _ => exact Nat.succ_pos _

theorem greedyList_count_le (f : Nat → Nat) (K t : Nat) (ht : t ≤ f (K + 1)) :
    ∀ d, (greedyList f K t).count d ≤ f d := by
  intro d
  rw [greedyList_count]
  unfold greedyCount
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.le_refl _
    · split
      · rename_i _ _ heq
        subst heq
        exact ht
      · exact Nat.zero_le _

/-! ## Core excess identity and greedy optimality -/

private theorem sum_add_deficit (K : Nat) (g : List Nat) (hpos : ∀ d ∈ g, 0 < d) :
    g.sum + sumUpTo (fun d => (K + 1 - d) * g.count d) K
      = (K + 1) * g.length + (g.map (fun d => d - (K + 1))).sum := by
  induction g with
  | nil =>
    simp [sumUpTo_zero]
  | cons x xs ih =>
    have hxpos : 0 < x := hpos x (List.mem_cons_self ..)
    have hxspos : ∀ d ∈ xs, 0 < d := fun d hd => hpos d (List.mem_cons_of_mem x hd)
    have ih' := ih hxspos
    have hsplit :
        sumUpTo (fun d => (K + 1 - d) * (x :: xs).count d) K =
          sumUpTo (fun d => (K + 1 - d) * xs.count d) K +
          sumUpTo (fun d => if x == d then K + 1 - x else 0) K := by
      rw [← sumUpTo_add]
      apply sumUpTo_congr
      intro d _ _
      simp only [List.count_cons]
      by_cases hxd : x = d
      · subst hxd
        simp [Nat.mul_add]
      · have hbeq : (x == d) = false := beq_false_of_ne hxd
        simp [hbeq]
    rw [hsplit, sumUpTo_ite_eq]
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.mul_succ]
    by_cases hle : x ≤ K
    · have hcond : 1 ≤ x ∧ x ≤ K := ⟨hxpos, hle⟩
      simp only [hcond, and_self, ↓reduceIte]
      omega
    · have hcond : ¬ (1 ≤ x ∧ x ≤ K) := by omega
      simp only [hcond, ↓reduceIte]
      omega

private theorem weightedCap_add_deficit (f : Nat → Nat) (K : Nat) :
    weightedCap f K + sumUpTo (fun d => (K + 1 - d) * f d) K = (K + 1) * cap f K := by
  unfold weightedCap cap
  rw [← sumUpTo_add, ← sumUpTo_mul_left]
  apply sumUpTo_congr
  intro d _ hdK
  have h1 : d + (K + 1 - d) = K + 1 := by omega
  calc
    d * f d + (K + 1 - d) * f d = (d + (K + 1 - d)) * f d := by rw [Nat.add_mul]
    _ = (K + 1) * f d := by rw [h1]

private theorem deficit_split (f : Nat → Nat) (K : Nat) (g : List Nat)
    (hcap : ∀ d, g.count d ≤ f d) :
    sumUpTo (fun d => (K + 1 - d) * g.count d) K
      + sumUpTo (fun d => (K + 1 - d) * (f d - g.count d)) K
      = sumUpTo (fun d => (K + 1 - d) * f d) K := by
  rw [← sumUpTo_add]
  apply sumUpTo_congr
  intro d _ _
  have hle := hcap d
  rw [← Nat.mul_add]
  have hadd : g.count d + (f d - g.count d) = f d := Nat.add_sub_of_le hle
  rw [hadd]

/-- Exact non-negative excess identity comparing `g.sum` with `greedySum f K t`. -/
theorem sum_eq_greedySum_add_excess
    (f : Nat → Nat) (K t : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hcap : ∀ d, g.count d ≤ f d)
    (hlen : g.length = cap f K + t) :
    g.sum =
      greedySum f K t
      + sumUpTo (fun d => (K + 1 - d) * (f d - g.count d)) K
      + (g.map (fun d => d - (K + 1))).sum := by
  have h1 := sum_add_deficit K g hpos
  have h2 := weightedCap_add_deficit f K
  have h3 := deficit_split f K g hcap
  have hmul : (K + 1) * g.length = (K + 1) * cap f K + t * (K + 1) := by
    rw [hlen, Nat.mul_add, Nat.mul_comm (K + 1) t]
  unfold greedySum
  omega

/-- General greedy lower bound: any positive gap sequence of length `cap f K + t`
    respecting `g.count d ≤ f d` has diameter `g.sum ≥ greedySum f K t`. -/
theorem greedy_lower_bound
    (f : Nat → Nat) (K t : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hcap : ∀ d, g.count d ≤ f d)
    (hlen : g.length = cap f K + t) :
    greedySum f K t ≤ g.sum := by
  have h := sum_eq_greedySum_add_excess f K t g hpos hcap hlen
  omega

private theorem map_sub_sum_eq_zero_iff (c : Nat) (g : List Nat) :
    (g.map (fun d => d - c)).sum = 0 ↔ ∀ d ∈ g, d ≤ c := by
  induction g with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    constructor
    · intro hsum d hd
      have hx : x - c = 0 := by omega
      have hxs : (xs.map (fun d => d - c)).sum = 0 := by omega
      rcases hd with rfl | hmem
      · omega
      · exact ih.mp hxs d hmem
    · intro hall
      have hx : x ≤ c := hall x (Or.inl rfl)
      have hxs : (xs.map (fun d => d - c)).sum = 0 :=
        ih.mpr (fun d hd => hall d (Or.inr hd))
      omega

private theorem length_eq_sumUpTo_count (N : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d) (hle : ∀ d ∈ g, d ≤ N) :
    g.length = sumUpTo (fun d => g.count d) N := by
  induction g with
  | nil => simp [sumUpTo_zero]
  | cons x xs ih =>
    have hxpos : 0 < x := hpos x (List.mem_cons_self ..)
    have hxle : x ≤ N := hle x (List.mem_cons_self ..)
    have ih' := ih (fun d hd => hpos d (List.mem_cons_of_mem x hd))
                   (fun d hd => hle d (List.mem_cons_of_mem x hd))
    have hsplit :
        sumUpTo (fun d => (x :: xs).count d) N =
          sumUpTo (fun d => xs.count d) N +
          sumUpTo (fun d => if x == d then 1 else 0) N := by
      rw [← sumUpTo_add]
      apply sumUpTo_congr
      intro d _ _
      simp only [List.count_cons]
    rw [hsplit, sumUpTo_ite_eq]
    have hcond : 1 ≤ x ∧ x ≤ N := ⟨hxpos, hxle⟩
    simp only [hcond, and_self, ↓reduceIte, List.length_cons]
    omega

/-- Equality characterization in terms of multiplicities:
    `g.sum = greedySum f K t` iff `g` has the exact greedy multiset `greedyCount f K t`. -/
theorem greedy_eq_iff_count
    (f : Nat → Nat) (K t : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hcap : ∀ d, g.count d ≤ f d)
    (hlen : g.length = cap f K + t) :
    g.sum = greedySum f K t ↔ ∀ d, g.count d = greedyCount f K t d := by
  constructor
  · intro heq
    have hexcess := sum_eq_greedySum_add_excess f K t g hpos hcap hlen
    have hE1 : sumUpTo (fun d => (K + 1 - d) * (f d - g.count d)) K = 0 := by omega
    have hE2 : (g.map (fun d => d - (K + 1))).sum = 0 := by omega
    have hlow : ∀ d, 1 ≤ d → d ≤ K → g.count d = f d := by
      intro d hd1 hdK
      have hterm := (sumUpTo_eq_zero_iff.mp hE1) d hd1 hdK
      have hposCoeff : 0 < K + 1 - d := by omega
      have hsub : f d - g.count d = 0 := by
        rcases Nat.mul_eq_zero.mp hterm with h0 | h0
        · omega
        · exact h0
      have hle := hcap d
      omega
    have hbound : ∀ d ∈ g, d ≤ K + 1 := (map_sub_sum_eq_zero_iff (K + 1) g).mp hE2
    have hK1 : g.count (K + 1) = t := by
      have hlen' := length_eq_sumUpTo_count (K + 1) g hpos hbound
      simp only [sumUpTo] at hlen'
      have hsumEq : sumUpTo (fun d => g.count d) K = cap f K := by
        unfold cap
        exact sumUpTo_congr hlow
      omega
    intro d
    unfold greedyCount
    by_cases h0 : d = 0
    · subst h0
      simp only [↓reduceIte]
      exact List.count_eq_zero.mpr (fun hmem => Nat.lt_irrefl 0 (hpos 0 hmem))
    · simp only [h0, ↓reduceIte]
      by_cases hdK : d ≤ K
      · simp only [hdK, ↓reduceIte]
        exact hlow d (by omega) hdK
      · simp only [hdK, ↓reduceIte]
        by_cases hdK1 : d = K + 1
        · subst hdK1
          simp only [↓reduceIte]
          exact hK1
        · simp only [hdK1, ↓reduceIte]
          exact List.count_eq_zero.mpr (fun hmem => by
            have hle := hbound d hmem
            omega)
  · intro hcnt
    have hperm : g.Perm (greedyList f K t) := by
      rw [List.perm_iff_count]
      intro d
      rw [hcnt d, greedyList_count]
    rw [perm_sum_eq hperm, greedyList_sum]

/-- Equality characterization in terms of list permutation:
    `g.sum = greedySum f K t` iff `g` is a permutation of `greedyList f K t`. -/
theorem greedy_eq_iff_perm
    (f : Nat → Nat) (K t : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hcap : ∀ d, g.count d ≤ f d)
    (hlen : g.length = cap f K + t) :
    g.sum = greedySum f K t ↔ g.Perm (greedyList f K t) := by
  rw [greedy_eq_iff_count f K t g hpos hcap hlen, List.perm_iff_count]
  constructor
  · intro h d; rw [h d, greedyList_count]
  · intro h d; rw [h d, greedyList_count]

/-! ## Existence and uniqueness of greedy parameters `(K, t)` -/

private def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

private theorem le_listMax : ∀ {g : List Nat} {d : Nat}, d ∈ g → d ≤ listMax g
  | [], _, h => nomatch h
  | x :: xs, d, h => by
    simp only [listMax, List.mem_cons] at h ⊢
    rcases h with rfl | hmem
    · exact Nat.le_max_left d (listMax xs)
    · exact Nat.le_trans (le_listMax hmem) (Nat.le_max_right x (listMax xs))

theorem exists_greedy_params_of_le_cap (f : Nat → Nat) (m : Nat) :
    ∀ M, m ≤ cap f M → ∃ K t, m = cap f K + t ∧ t ≤ f (K + 1)
  | 0, hm => by
    simp only [cap, sumUpTo] at hm
    exact ⟨0, 0, by simp [cap, sumUpTo]; omega, Nat.zero_le _⟩
  | M + 1, hm => by
    by_cases hle : m ≤ cap f M
    · exact exists_greedy_params_of_le_cap f m M hle
    · refine ⟨M, m - cap f M, by omega, ?_⟩
      have hstep : cap f (M + 1) = cap f M + f (M + 1) := rfl
      omega

/-- Every feasible positive gap sequence automatically admits greedy parameters `(K, t)`. -/
theorem exists_greedy_params (f : Nat → Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d) (hcap : ∀ d, g.count d ≤ f d) :
    ∃ K t, g.length = cap f K + t ∧ t ≤ f (K + 1) := by
  have hle : g.length ≤ cap f (listMax g) := by
    rw [length_eq_sumUpTo_count (listMax g) g hpos (fun _ hd => le_listMax hd)]
    exact sumUpTo_le_sumUpTo (fun d _ _ => hcap d)
  exact exists_greedy_params_of_le_cap f g.length (listMax g) hle

private theorem cap_mono (f : Nat → Nat) {a b : Nat} (h : a ≤ b) : cap f a ≤ cap f b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [cap, sumUpTo] at ih ⊢
    omega

private theorem cap_eq_implies_zero (f : Nat → Nat) {a b : Nat} (hab : a ≤ b)
    (heq : cap f a = cap f b) : ∀ d, a < d → d ≤ b → f d = 0 := by
  induction hab with
  | refl =>
    intro d h1 h2; omega
  | @step m hm ih =>
    have hle1 : cap f a ≤ cap f m := cap_mono f hm
    have hstep : cap f (m + 1) = cap f m + f (m + 1) := rfl
    rw [Nat.succ_eq_add_one] at heq
    have heq' : cap f a = cap f m := by omega
    have hfm : f (m + 1) = 0 := by omega
    intro d hd1 hd2
    by_cases hdm : d = m + 1
    · subst hdm; exact hfm
    · exact ih heq' d hd1 (by omega)

/-- The greedy multiset and greedy sum depend only on `f` and `m = cap f K + t`,
    not on the particular representation `(K, t)` with `t ≤ f (K + 1)`. -/
theorem greedy_params_unique (f : Nat → Nat) {K₁ t₁ K₂ t₂ : Nat}
    (hm : cap f K₁ + t₁ = cap f K₂ + t₂)
    (ht₁ : t₁ ≤ f (K₁ + 1)) (ht₂ : t₂ ≤ f (K₂ + 1)) :
    (∀ d, greedyCount f K₁ t₁ d = greedyCount f K₂ t₂ d) ∧
      greedySum f K₁ t₁ = greedySum f K₂ t₂ := by
  have hcount : ∀ d, greedyCount f K₁ t₁ d = greedyCount f K₂ t₂ d := by
    suffices hle : ∀ (a ta b tb : Nat),
        a ≤ b → cap f a + ta = cap f b + tb → ta ≤ f (a + 1) → tb ≤ f (b + 1) →
        ∀ d, greedyCount f a ta d = greedyCount f b tb d by
      by_cases hK : K₁ ≤ K₂
      · exact hle K₁ t₁ K₂ t₂ hK hm ht₁ ht₂
      · intro d; exact (hle K₂ t₂ K₁ t₁ (by omega) hm.symm ht₂ ht₁ d).symm
    intro a ta b tb hab hsum hta _ d
    by_cases heq : a = b
    · subst heq
      have hteq : ta = tb := by omega
      subst hteq; rfl
    · have ha1 : a + 1 ≤ b := by omega
      have hcap_le : cap f (a + 1) ≤ cap f b := cap_mono f ha1
      have hcap_succ : cap f (a + 1) = cap f a + f (a + 1) := rfl
      have hta_eq : ta = f (a + 1) := by omega
      have htb_eq : tb = 0 := by omega
      have hcap_eq : cap f (a + 1) = cap f b := by omega
      have hzero := cap_eq_implies_zero f ha1 hcap_eq
      unfold greedyCount
      by_cases h0 : d = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases hda : d ≤ a
        · have hdb : d ≤ b := by omega
          simp [hda, hdb]
        · by_cases hda1 : d = a + 1
          · subst hda1
            simp [hda, ha1, hta_eq]
          · by_cases hdb : d ≤ b
            · have hfz : f d = 0 := hzero d (by omega) hdb
              simp [hda, hda1, hdb, hfz]
            · by_cases hdb1 : d = b + 1
              · simp only [hda, hda1, hdb, ↓reduceIte]
                simp only [hdb1, ↓reduceIte, htb_eq]
              · simp only [hda, hda1, hdb, hdb1, ↓reduceIte]
  refine ⟨hcount, ?_⟩
  have hperm : (greedyList f K₁ t₁).Perm (greedyList f K₂ t₂) := by
    rw [List.perm_iff_count]
    intro d
    rw [greedyList_count, greedyList_count, hcount d]
  rw [← greedyList_sum, ← greedyList_sum]
  exact perm_sum_eq hperm

/-! ## Derivation from contiguous segment distance constraints -/

/-- All non-empty prefix sums of `g`. -/
def prefixSums : List Nat → List Nat
  | [] => []
  | x :: xs => x :: (prefixSums xs).map (x + ·)

/-- All non-empty contiguous segment sums of `g` (i.e., all pairwise mark distances
    `mark j - mark i` for `0 ≤ i < j ≤ g.length`). -/
def segSums : List Nat → List Nat
  | [] => []
  | x :: xs => prefixSums (x :: xs) ++ segSums xs

theorem prefixSums_length : ∀ g : List Nat, (prefixSums g).length = g.length
  | [] => rfl
  | x :: xs => by simp [prefixSums, prefixSums_length xs]

/-- Every length-1 gap occurs in `segSums g`, so `g.count d ≤ (segSums g).count d`. -/
theorem count_le_count_segSums (g : List Nat) (d : Nat) :
    g.count d ≤ (segSums g).count d := by
  induction g with
  | nil => simp [segSums]
  | cons x xs ih =>
    simp only [segSums, prefixSums, List.cons_append, List.count_cons, List.count_append]
    omega

/-- Greedy lower bound derived directly from the contiguous-segment distance constraint
    `∀ d, (segSums g).count d ≤ f d`. -/
theorem greedy_lower_bound_of_segSums
    (f : Nat → Nat) (K t : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hseg : ∀ d, (segSums g).count d ≤ f d)
    (hlen : g.length = cap f K + t) :
    greedySum f K t ≤ g.sum :=
  greedy_lower_bound f K t g hpos
    (fun d => Nat.le_trans (count_le_count_segSums g d) (hseg d)) hlen

/-- Equality characterization (multiplicity form) under the contiguous-segment distance constraint. -/
theorem greedy_eq_iff_count_of_segSums
    (f : Nat → Nat) (K t : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hseg : ∀ d, (segSums g).count d ≤ f d)
    (hlen : g.length = cap f K + t) :
    g.sum = greedySum f K t ↔ ∀ d, g.count d = greedyCount f K t d :=
  greedy_eq_iff_count f K t g hpos
    (fun d => Nat.le_trans (count_le_count_segSums g d) (hseg d)) hlen

/-- Equality characterization (permutation form) under the contiguous-segment distance constraint. -/
theorem greedy_eq_iff_perm_of_segSums
    (f : Nat → Nat) (K t : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hseg : ∀ d, (segSums g).count d ≤ f d)
    (hlen : g.length = cap f K + t) :
    g.sum = greedySum f K t ↔ g.Perm (greedyList f K t) :=
  greedy_eq_iff_perm f K t g hpos
    (fun d => Nat.le_trans (count_le_count_segSums g d) (hseg d)) hlen

/-! ## Corollary: Linear-Multiplicity (LM) rulers (`f d = d - 1`) -/

/-- Multiplicity bound for linear-multiplicity rulers: distance `d` appears at most `d - 1` times. -/
def lmCap (d : Nat) : Nat := d - 1

theorem two_mul_cap_lmCap : ∀ K, 2 * cap lmCap (K + 1) = K * (K + 1)
  | 0 => rfl
  | K + 1 => by
    have ih := two_mul_cap_lmCap K
    have hstep : cap lmCap (K + 2) = cap lmCap (K + 1) + (K + 1) := by
      simp [cap, sumUpTo, lmCap]
    rw [hstep, Nat.mul_add, ih]
    have h1 : K * (K + 1) + 2 * (K + 1) = (K + 2) * (K + 1) := by
      rw [← Nat.add_mul]
    rw [h1, Nat.mul_comm]

theorem cap_lmCap_eq (K : Nat) : cap lmCap (K + 1) = K * (K + 1) / 2 := by
  have h := two_mul_cap_lmCap K
  omega

theorem three_mul_weightedCap_lmCap :
    ∀ K, 3 * weightedCap lmCap (K + 1) = K * (K + 1) * (K + 2)
  | 0 => rfl
  | K + 1 => by
    have ih := three_mul_weightedCap_lmCap K
    have hstep : weightedCap lmCap (K + 2) = weightedCap lmCap (K + 1) + (K + 2) * (K + 1) := by
      simp [weightedCap, sumUpTo, lmCap]
    rw [hstep, Nat.mul_add, ih]
    have h1 : K * (K + 1) * (K + 2) + 3 * ((K + 2) * (K + 1)) =
        (K + 1) * (K + 2) * (K + 3) := by
      have ha : K * (K + 1) * (K + 2) = K * ((K + 1) * (K + 2)) := by
        rw [Nat.mul_assoc]
      have hb : 3 * ((K + 2) * (K + 1)) = 3 * ((K + 1) * (K + 2)) := by
        rw [Nat.mul_comm (K + 2) (K + 1)]
      rw [ha, hb, ← Nat.add_mul, Nat.mul_comm (K + 3)]
    exact h1

theorem weightedCap_lmCap_eq (K : Nat) :
    weightedCap lmCap (K + 1) = K * (K + 1) * (K + 2) / 3 := by
  have h := three_mul_weightedCap_lmCap K
  omega

theorem greedySum_lmCap_eq (K t : Nat) :
    greedySum lmCap (K + 1) t = K * (K + 1) * (K + 2) / 3 + t * (K + 2) := by
  unfold greedySum
  rw [weightedCap_lmCap_eq]

/-- LM-ruler specialization: for `m = K(K+1)/2 + t` positive gaps whose contiguous segment sums
    satisfy `(segSums g).count d ≤ d - 1`, the diameter satisfies
    `g.sum ≥ K(K+1)(K+2)/3 + t(K+2)`, with equality iff `g` is a permutation of the
    greedy LM inventory (`i` copies of `i+1` for `1 ≤ i ≤ K`, and `t` copies of `K+2`). -/
theorem lm_ruler_lower_bound (K t : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hseg : ∀ d, (segSums g).count d ≤ d - 1)
    (hlen : g.length = K * (K + 1) / 2 + t) :
    K * (K + 1) * (K + 2) / 3 + t * (K + 2) ≤ g.sum := by
  rw [← greedySum_lmCap_eq]
  apply greedy_lower_bound_of_segSums lmCap (K + 1) t g hpos hseg
  rw [cap_lmCap_eq]
  exact hlen

theorem lm_ruler_eq_iff_perm (K t : Nat) (g : List Nat)
    (hpos : ∀ d ∈ g, 0 < d)
    (hseg : ∀ d, (segSums g).count d ≤ d - 1)
    (hlen : g.length = K * (K + 1) / 2 + t) :
    g.sum = K * (K + 1) * (K + 2) / 3 + t * (K + 2) ↔
      g.Perm (greedyList lmCap (K + 1) t) := by
  rw [← greedySum_lmCap_eq]
  apply greedy_eq_iff_perm_of_segSums lmCap (K + 1) t g hpos hseg
  rw [cap_lmCap_eq]
  exact hlen

end Greedy

#print axioms Greedy.sum_eq_greedySum_add_excess
#print axioms Greedy.greedy_lower_bound
#print axioms Greedy.greedy_eq_iff_count
#print axioms Greedy.greedy_eq_iff_perm
#print axioms Greedy.exists_greedy_params
#print axioms Greedy.greedy_params_unique
#print axioms Greedy.greedy_lower_bound_of_segSums
#print axioms Greedy.greedy_eq_iff_count_of_segSums
#print axioms Greedy.greedy_eq_iff_perm_of_segSums
#print axioms Greedy.lm_ruler_lower_bound
#print axioms Greedy.lm_ruler_eq_iff_perm
