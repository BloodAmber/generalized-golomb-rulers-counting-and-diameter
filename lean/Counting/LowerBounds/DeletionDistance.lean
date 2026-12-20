import Counting.LowerBounds.DeletionBudget

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}

open Layers.Scale
variable {K : ℕ} {ε : ℝ}

open scoped Classical

lemma possible (f g : ℕ → ℕ) (n : ℕ) : ∃ j, repair f g n j := by
  refine ⟨n,fun A ha => ⟨∅,valid.mpr ⟨empty_subset _,by simp [hits,starts]⟩,empty_subset _,?_⟩⟩
  simpa using card_le_card (valid.mp ha).1

def distance (f g : ℕ → ℕ) (n : ℕ) := Nat.find (possible f g n)

lemma minimal (f g : ℕ → ℕ) (n : ℕ) : repair f g n (distance f g n) :=
  Nat.find_spec (possible f g n)

def widthAt (n : ℕ) := (layer 1 n:ℝ)*unit 2 (layer 1 n)

lemma width_pos : ∀ᶠ n in atTop, 0 < widthAt n := by
  filter_upwards [(layer_limit one_pos).eventually positive] with n hn
  obtain ⟨hp,hl⟩ := hn
  unfold widthAt unit
  positivity

lemma distance_bound (hf : Near f) (hg : Near g) (he : 0 < ε) :
    ∀ᶠ n in atTop, (distance f g n:ℝ) ≤ 16*ε*widthAt n := by
  have hh := layer_limit one_pos
  filter_upwards [hh.eventually (size_bounds hf),hh.eventually (long_control hf hg he),
    hh.eventually positive,hh.eventually (budget he),hh.eventually (eventually_ge_atTop 4)]
    with n hs hl hk hb hk'
  let K := layer 1 n
  have hn := (layer_bracket one_pos n).2
  rw [one_mul] at hn
  have hp : 0 < (K:ℝ) := hk.1
  have hy : 0 < log K := hk.2
  have hx : 0 < unit 2 K := by unfold unit; positivity
  have hu := log_size (Nat.ofNat_le_cast.mpr hk') hn
  have ht := repairs (by positivity) (hs.2 n hn) (by positivity : 0 < unit 2 K/4)
    (fun d hd => (hl d hd).1) (fun d hd => (hl d hd).2)
    ((add_le_add_right hu _).trans hb.1)
  have hm := (Nat.cast_le (α:=ℝ)).mpr (Nat.find_min' (possible f g n) ht)
  rw [Nat.cast_add,Nat.cast_sum] at hm
  have hc := (add_le_add_right hs.1 (rounds ε K:ℝ)).trans hb.2
  unfold widthAt
  rw [← mul_assoc]
  exact hm.trans hc

theorem distance_limit (hf : Near f) (hg : Near g) :
    Tendsto (fun n => (distance f g n:ℝ)/widthAt n) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro t ht
    filter_upwards [width_pos] with n hn using
      ht.trans_le (div_nonneg (Nat.cast_nonneg _) hn.le)
  intro t ht
  filter_upwards [distance_bound hf hg (show 0 < t/32 by positivity),width_pos] with n h hn
  rw [div_lt_iff₀ hn]
  linarith [mul_pos ht hn]

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.distance_limit
