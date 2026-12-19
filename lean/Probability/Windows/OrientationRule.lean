import Counting.Optimal.ReverseMinima
import Probability.Windows.WindowScale

noncomputable section
open Classical Greedy ExactRuler LMScale RulerEntropy Finset
namespace Marks

abbrev Rule := Finset (Finset ℕ) → Finset ℕ

def selected (K t m : ℕ) (pick : Rule) :=
  univ.filter (fun x : Fin m → Fin (K+1) =>
    gaps x ∈ good lmCap (K+1) t ∧
    marks (gaps x) = pick (toSets (unoriented (gaps x))))

def codeClass {m K : ℕ} (x : Fin m → Fin (K+1)) := unoriented (gaps x)

variable {K t m : ℕ} {pick : Rule}

lemma chosen_attain (hl : layer m K t) (x : Fin m → Fin (K+1))
    (hx : x ∈ selected K t m pick) : Attains K t x := by
  obtain ⟨_,ha,_⟩ := mem_filter.mp hx
  exact (LMScale.encode hl.2 _ ha).elim (fun y hy => gaps_inj hy.2 ▸ hy.1)

lemma chosen_bij (hl : layer m K t) (hk : 30 ≤ K) (hlog : 12000000 ≤ Real.log K)
    (hp : ∀ C ∈ rulers m, pick C ∈ C) :
    Set.BijOn (@codeClass m K) (↑(selected K t m pick)) (minima m) := by
  have hne : 0 < (good lmCap (K+1) t).length := by
    have h := (entropy_gap hl.1 hk hlog).1
    by_contra! hn
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    simp [classes,he] at h
  have hg (g : List ℕ) : g ∈ good lmCap (K+1) t ↔ Minimal lmCap m g := by
    rw [mem_minimal _ _ _ hne,cap_lmCap_eq,← hl.2]
  constructor
  · intro x hx
    exact ⟨gaps x,(hg _).mp (mem_filter.mp hx).2.1,rfl⟩
  constructor
  · intro x hx y hy he
    obtain ⟨_,hx1,hx2⟩ := mem_filter.mp hx
    obtain ⟨_,hy1,hy2⟩ := mem_filter.mp hy
    apply gaps_inj
    apply marks_injective ((hg _).mp hx1).1.1 ((hg _).mp hy1).1.1
    rw [hx2,hy2,show unoriented (gaps x) = unoriented (gaps y) from he]
  · intro C hC
    have hh : toSets C ∈ rulers m := by rw [all_sets]; exact ⟨C,hC,rfl⟩
    obtain ⟨g,hm,he,hg'⟩ := from_orbit hC (hp _ hh)
    obtain ⟨x,_,hx⟩ := LMScale.encode hl.2 g ((hg _).mpr hm)
    refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [hx,hg']
      exact ⟨(hg _).mpr hm,he⟩
    · rw [codeClass,hx,hg']

lemma chosen_covers (hl : layer m K t) (hk : 30 ≤ K) (hlog : 12000000 ≤ Real.log K)
    (hp : ∀ C ∈ rulers m, pick C ∈ C) :
    classes K t ⊆ (selected K t m pick).image (fun x => unoriented (gaps x)) := by
  intro C hc
  have hh : C ∈ minima m := by rw [identify hl.1 hk hlog hl.2]; exact hc
  exact mem_image.mpr ((chosen_bij hl hk hlog hp).surjOn hh)

#print axioms chosen_attain
#print axioms chosen_bij
#print axioms chosen_covers

lemma ruler_bij (hl : layer m K t) (hk : 30 ≤ K) (hlog : 12000000 ≤ Real.log K)
    (hp : ∀ C ∈ rulers m, pick C ∈ C) :
    Set.BijOn (toSets ∘ @codeClass m K) (↑(selected K t m pick)) (rulers m) := by
  rw [all_sets]
  have hb : Set.BijOn toSets (minima m) (toSets '' minima m) :=
    ⟨Set.mapsTo_image _ _,no_collision m,fun _ h => h⟩
  exact hb.comp (chosen_bij hl hk hlog hp)

#print axioms ruler_bij

open Filter Topology RulerMixing RulerWindowTV Rounding

def index (m : ℕ) := (layer_exists m).choose
def extra (m : ℕ) := (layer_exists m).choose_spec.choose

lemma decomposition (m : ℕ) : layer m (index m) (extra m) :=
  (layer_exists m).choose_spec.choose_spec

def sample (m : ℕ) (pick : Rule) := selected (index m) (extra m) m pick

theorem uniform_ruler_windows {C : ℝ} (hc : 0 < C)
    (pick : ℕ → Rule) (hp : ∀ m, ∀ A ∈ rulers m, pick m A ∈ A)
    (r : ℕ → ℕ) (hrm : ∀ m, r m ≤ m)
    (hr : Tendsto (fun m => (r m:ℝ)/(m:ℝ)^((3:ℝ)/40)) atTop (𝓝 0)) :
    (∀ᶠ m in atTop, Set.BijOn (toSets ∘ @codeClass m (index m))
      (↑(sample m (pick m))) (rulers m)) ∧
    Tendsto (fun m => continuousError (r m) (separation C m) (sample m (pick m))) atTop (𝓝 0) ∧
    Tendsto (fun m => tv (jointRandWindow (hrm m) (uniformWords (sample m (pick m))))
      (indepRandWindow m (r m) (target (index m) (r m)))) atTop (𝓝 0) := by
  have hk : Tendsto index atTop atTop :=
    layer_limit (t:=extra) tendsto_id (Eventually.of_forall decomposition)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)
  have hlarge := (hk.eventually (eventually_ge_atTop 30)).and
    (hlog.eventually (eventually_ge_atTop 12000000))
  constructor
  · filter_upwards [hlarge] with m h
    exact ruler_bij (decomposition m) h.1 h.2 (hp m)
  · refine theorem_four (K:=index) (t:=extra) (m:=id) (r:=r) hc
      (fun m => sample m (pick m)) tendsto_id hr hrm ?_
    filter_upwards [hlarge] with m h
    exact ⟨decomposition m,chosen_attain (decomposition m),
      chosen_covers (decomposition m) h.1 h.2 (hp m)⟩

#print axioms uniform_ruler_windows
end Marks
