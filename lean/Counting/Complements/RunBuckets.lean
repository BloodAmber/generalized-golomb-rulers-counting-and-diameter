import Counting.Complements.RunJoin

namespace Orientation

section

variable {K D : Type} [BEq K] [LawfulBEq K]

def buckets (w : List (K × D)) (k : K) : List D :=
  ((w.filter fun t => t.1 == k).map Prod.snd)

omit [LawfulBEq K] in
private lemma buckets_nil (k : K) : buckets ([] : List (K × D)) k = [] := rfl

private lemma buckets_cons_eq (a : K) (d : D) (w : List (K × D)) :
    buckets ((a, d) :: w) a = d :: buckets w a := by
  simp [buckets]

private lemma buckets_cons_ne {a k : K} (h : a ≠ k) (d : D) (w : List (K × D)) :
    buckets ((a, d) :: w) k = buckets w k := by
  simp [buckets, beq_false_of_ne h]

omit [LawfulBEq K] in
private lemma buckets_append (u v : List (K × D)) (k : K) :
    buckets (u ++ v) k = buckets u k ++ buckets v k := by
  simp [buckets, List.filter_append, List.map_append]

private lemma buckets_eq_nil_of_forall_ne {u : List (K × D)} {k : K}
    (h : ∀ t ∈ u, t.1 ≠ k) : buckets u k = [] := by
  induction u with
  | nil => rfl
  | cons t tl ih =>
    rcases t with ⟨a, d⟩
    rw [buckets_cons_ne (h (a, d) (by simp))]
    exact ih fun s hs => h s (by simp [hs])

private lemma split_first_bucket (a : K) :
    ∀ (v : List (K × D)) {d : D} {ds : List D}, buckets v a = d :: ds →
      ∃ v1 v2 : List (K × D), v = v1 ++ (a, d) :: v2 ∧ ∀ t ∈ v1, t.1 ≠ a
  | [], _, _, h => by simp [buckets] at h
  | (k, y) :: tl, d, ds, h => by
    by_cases hka : k = a
    · subst hka
      rw [buckets_cons_eq] at h
      injection h with h1 _
      subst h1
      exact ⟨[], tl, rfl, by simp⟩
    · rw [buckets_cons_ne hka] at h
      rcases split_first_bucket a tl h with ⟨v1, v2, rfl, hv1⟩
      refine ⟨(k, y) :: v1, v2, rfl, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hka
      · exact hv1 t ht'

theorem bucket_length (w : List (K × D)) (k : K) :
    (buckets w k).length = (w.map Prod.fst).count k := by
  induction w with
  | nil => simp [buckets]
  | cons t tl ih =>
    rcases t with ⟨a, d⟩
    by_cases h : a = k
    · subst h
      simp [buckets_cons_eq, List.count_cons, ih]
    · simp [buckets_cons_ne h, List.count_cons, beq_false_of_ne h, ih]

theorem bucket_replay (ks : List K) (b : K → List D)
    (h : ∀ k, (b k).length = ks.count k) :
    ∃! w : List (K × D), w.map Prod.fst = ks ∧ buckets w = b := by
  classical
  induction ks generalizing b with
  | nil =>
    refine ⟨[], ⟨rfl, ?_⟩, ?_⟩
    · funext k
      have hk : (b k).length = 0 := by simpa using h k
      exact (List.length_eq_zero_iff.mp hk).symm
    · intro w ⟨hw, _⟩
      exact List.map_eq_nil_iff.mp hw
  | cons a tl ih =>
    cases hba : b a with
    | nil =>
      have ha := h a
      rw [hba] at ha
      simp [List.count_cons] at ha
    | cons d ds =>
      let b' : K → List D := fun k => if k = a then ds else b k
      have h' : ∀ k, (b' k).length = tl.count k := by
        intro k
        by_cases hka : k = a
        · subst hka
          have ha := h k
          rw [hba, List.count_cons_self] at ha
          simpa [b'] using ha
        · have hk := h k
          rw [List.count_cons_of_ne (Ne.symm hka)] at hk
          simpa [b', hka] using hk
      rcases ih b' h' with ⟨w_tl, ⟨hw_tl_map, hw_tl_b⟩, hw_tl_uniq⟩
      refine ⟨(a, d) :: w_tl, ⟨by simp [hw_tl_map], ?_⟩, ?_⟩
      · funext k
        by_cases hka : k = a
        · subst hka
          rw [buckets_cons_eq, hw_tl_b]
          simp [b', hba]
        · rw [buckets_cons_ne (Ne.symm hka), hw_tl_b]
          simp [b', hka]
      · intro w ⟨hw_map, hw_b⟩
        cases w with
        | nil => simp at hw_map
        | cons t tl' =>
          rcases t with ⟨a', d'⟩
          simp only [List.map_cons, List.cons.injEq] at hw_map
          rcases hw_map with ⟨rfl, htl'_map⟩
          have ha_eq : d' :: buckets tl' a' = d :: ds := by
            have := congrFun hw_b a'
            rw [buckets_cons_eq, hba] at this
            exact this
          injection ha_eq with hd' htl'_a
          subst hd'
          have htl'_b : buckets tl' = b' := by
            funext k
            by_cases hka : k = a'
            · subst hka
              simpa [b'] using htl'_a
            · have := congrFun hw_b k
              rw [buckets_cons_ne (Ne.symm hka)] at this
              simpa [b', hka] using this
          have htl'_eq : tl' = w_tl := hw_tl_uniq tl' ⟨htl'_map, htl'_b⟩
          rw [htl'_eq]

theorem bucket_perm {w v : List (K × D)} (h : buckets w = buckets v) :
    w.Perm v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact List.Perm.refl []
    | cons t tl =>
      rcases t with ⟨a, d⟩
      have ha := congrFun h a
      rw [buckets_nil, buckets_cons_eq] at ha
      cases ha
  | cons t w' ih =>
    rcases t with ⟨a, d⟩
    have ha : buckets v a = d :: buckets w' a := by
      have := congrFun h a
      rw [buckets_cons_eq] at this
      exact this.symm
    rcases split_first_bucket a v ha with ⟨v1, v2, rfl, hv1⟩
    have hrest : buckets w' = buckets (v1 ++ v2) := by
      funext k
      by_cases hka : k = a
      · subst hka
        have := congrFun h k
        rw [buckets_cons_eq, buckets_append, buckets_eq_nil_of_forall_ne hv1,
          List.nil_append, buckets_cons_eq] at this
        injection this with _ h2
        rw [buckets_append, buckets_eq_nil_of_forall_ne hv1, List.nil_append]
        exact h2
      · have := congrFun h k
        rw [buckets_cons_ne (Ne.symm hka), buckets_append,
          buckets_cons_ne (Ne.symm hka)] at this
        rw [buckets_append]
        exact this
    exact ((ih hrest).cons (a, d)).trans List.perm_middle.symm

end

end Orientation

#print axioms Orientation.bucket_length
#print axioms Orientation.bucket_replay
#print axioms Orientation.bucket_perm
