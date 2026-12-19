import Diameter.Linear.RecordPacking

noncomputable section
open Classical Finset TourFiber
namespace LMGraph
variable {K t d q : ℕ}

lemma record_average (hK : 2 ≤ K) (ht : t ≤ K) (n : ℕ) (hn : q ≤ n)
    (a : Record K t) (ha : a.valid d q) :
    ∑ i : Vertex K t, past n i (fun l => if a.hist <+: l then unitCost a.last else 0) =
      a.cost := by
  have he := record_prior ha
  have hl := ha.2.1.trans hn
  unfold Record.cost
  cases hh : a.hist with
  | nil => exact (ha.1 hh).elim
  | cons j p =>
    rw [hh] at he hl
    simp_rw [past_prefix hK ht n j _ p (by simp at hl; omega) he]
    simp

lemma score_average (hK : 2 ≤ K) (ht : t ≤ K) (n : ℕ) (hn : q ≤ n)
    (S : Finset (Record K t)) (hv : ∀ a ∈ S, a.valid d q) :
    ∑ a ∈ S, a.cost = ∑ i : Vertex K t, past n i (score S) := by
  calc
    _ = ∑ a ∈ S, ∑ i : Vertex K t, past n i
          (fun l => if a.hist <+: l then unitCost a.last else 0) :=
      sum_congr rfl fun a ha => (record_average hK ht n hn a (hv a ha)).symm
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => (past_sum S n i (fun a l =>
        if a.hist <+: l then unitCost a.last else 0)).symm

lemma mass_two (hK : 2 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m] (hd : K+2 < d) (q : ℕ) (B : ℝ) :
    ((graph hK t b U).network m).mass weight d q B ≤ 2 * (Fintype.card (Vertex K t) : ℝ) := by
  obtain ⟨S,hv,he⟩ := path_data hK ht b U m q d B hd
  rw [he, score_average hK ht q le_rfl S hv]
  calc
    _ ≤ ∑ _i : Vertex K t, (2 : ℝ) := sum_le_sum fun i _ =>
      (past_mono q i _ (fun _ => 2) (score_two hK ht S hv)).trans_eq (past_const hK ht q i 2)
    _ = _ := by simp [mul_comm]

#print axioms mass_two

def highBand (K t : ℕ) : Finset (Vertex K t) :=
  univ.filter fun i => 4*K ≤ 5 * num i ∧ num i < K

lemma band_size (hK : 30 ≤ K) : (K : ℝ) / 6 ≤ (highBand K t).card := by
  let f : Fin (K/5) → Vertex K t := fun i => ⟨K - K/5 - 1 + i.val,by omega⟩
  have hf : Function.Injective f := fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  have hm : univ.image f ⊆ highBand K t := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    simp only [highBand, mem_filter, mem_univ, true_and, f, num]
    omega
  have h := card_le_card hm
  rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin] at h
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
  exact_mod_cast (show K ≤ (highBand K t).card * 6 by omega)

lemma band_prior {v : Vertex K t} (hv : v ∈ highBand K t) :
    highBand K t ⊆ prior v := by
  intro u hu
  obtain ⟨a,b⟩ := (mem_filter.mp hv).2
  obtain ⟨c,d⟩ := (mem_filter.mp hu).2
  exact mem_filter.mpr ⟨mem_univ _,Or.inl ⟨d.le,b.le,by omega,Or.inl (by omega)⟩⟩

lemma band_length (hd : 2*K+4 ≤ d) (hd' : 10*d ≤ 21*K)
    {i j k : Vertex K t} (hi : i ∈ highBand K t) (hj : j ∈ highBand K t)
    (hk : k ∈ highBand K t) {a : Record K t} (ha : a.valid d q)
    {l : List (Vertex K t)} (hp : a.hist <+: i::j::k::l) : a.hist.length = 2 := by
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hj).2
  have h3 := (mem_filter.mp hk).2
  have h4 := weight_le a.last
  have h5 := ha.2.2.2
  have h6 := ha.1
  generalize a.hist = p at *
  match p with
  | [] => contradiction
  | [x] =>
    simp at hp
    subst x
    simp [weight] at h5
    unfold weight at h4
    omega
  | [_,_] => rfl
  | x::y::z::xs =>
    simp only [List.cons_prefix_cons] at hp
    obtain ⟨rfl,rfl,rfl,_⟩ := hp
    simp only [List.map_cons, List.sum_cons, weight] at h5
    omega

#print axioms band_length
end LMGraph
