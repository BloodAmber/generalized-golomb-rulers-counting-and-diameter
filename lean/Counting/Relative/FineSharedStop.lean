import Counting.Relative.FineCellTables

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open LMScale (base base_large base_pow)
open Layers Marks MarkTilt
variable {K n H m S R : ℕ} {c d ε v : ℝ} {E : Set ℝ}

variable {r : ℕ}

variable {f : Reading}

def requested (E : Set ℝ) (n : ℕ) :=
  ((range n) ×ˢ (range n)).filter fun p => depthAt n p.1 ∈ E ∧ nearEnd n p.2

def sharedStop (E : Set ℝ) (f : Reading) (n : ℕ) :=
  (requested E n).sup fun p => cellStop f n p.1 p.2

lemma short_anti {J : ℕ} (h : J ≤ H) (m S : ℕ) : short H m S ≤ short J m S := by
  rw [short,short,LMTransfer.count_eq,LMTransfer.count_eq]
  apply card_le_card
  intro g hg
  obtain ⟨h1,h2,h3,h4⟩ := (short_words _ _ _ _).mp hg
  exact (short_words _ _ _ _).mpr ⟨h1,h2,fun d hd => h3 d (hd.trans h),h4⟩

lemma shared_stop (hc : IsCompact E) (hp : ∀ d ∈ E, 0 < d)
    (hf : precise f) (he : 0 < ε) :
    ∀ᶠ n in atTop, (sharedStop E f n:ℝ)+1 ≤ ε*scale (layer 1 n) := by
  filter_upwards [cell_stop hc hp hf he,
    (large_scale.comp (layer_limit one_pos)).eventually (eventually_ge_atTop (1/ε))] with n ht hw
  unfold sharedStop
  by_cases hx : (requested E n).Nonempty
  · obtain ⟨p,hp,heq⟩ := exists_mem_eq_sup _ hx (fun p => cellStop f n p.1 p.2)
    obtain ⟨_,hr,hs⟩ := mem_filter.mp hp
    rw [heq]
    exact (ht _ hr _ hs).2
  rw [not_nonempty_iff_eq_empty.mp hx]
  change 1/ε ≤ scale (layer 1 n) at hw
  simpa [mul_comm] using (div_le_iff₀ he).mp hw

lemma shared_tables (hc : IsCompact E) (hp : ∀ d ∈ E, 0 < d)
    (hf : precise f) (he : 0 < ε) :
    ∀ᶠ n in atTop, (tables n (sharedStop E f n):ℝ) ≤ exp (ε*loss (layer 1 n)) := by
  filter_upwards [shared_stop hc hp hf one_pos,shared_stop hc hp hf (show 0 < ε/2/3 by positivity),
    small_tables he] with n h1 h2 ht
  exact ht _ h1 h2

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.shared_tables
