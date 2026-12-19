import Diameter.SublinearBounds.SublinearUpper
import Diameter.Superlinear.PowerMarks

noncomputable section
namespace Sublinear
open Real Filter Topology ExactRuler

def spans (f : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {D | ∃ A, Superlinear.admissible f (n-1) A ∧ Marks.diameter A = D}

def minimumSpan (f : ℕ → ℕ) (n : ℕ) := sInf (spans f n)

lemma span_mem {f : ℕ → ℕ} {n : ℕ} {g : List ℕ} (hg : Valid f (n-1) g) :
    g.sum ∈ spans f n := ⟨Marks.marks g,Superlinear.encode hg,Marks.diam hg.1⟩

variable {p c : ℝ} {f : ℕ → ℕ}

theorem attained (hp : 1-1/1000000000 ≤ p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℕ, A.card = n ∧ Superlinear.optimal f (n-1) A ∧
      Marks.diameter A = minimumSpan f n := by
  filter_upwards [upper_witness hp hp' hc hf (by norm_num : (1:ℝ) < 2),
    eventually_ge_atTop 1] with n hw hn
  obtain ⟨g,hg,_⟩ := hw
  have hm : minimumSpan f n ∈ spans f n := Nat.sInf_mem ⟨_,span_mem hg⟩
  obtain ⟨A,ha,he⟩ := hm
  refine ⟨A,ha.1.trans (Nat.sub_add_cancel hn),⟨ha,fun B hb => ?_⟩,he⟩
  rw [he]
  exact Nat.sInf_le (s:=spans f n) ⟨B,hb,rfl⟩

def scaledSpan (f : ℕ → ℕ) (q c : ℝ) (n : ℕ) :=
  (minimumSpan f n:ℝ)/(radius q c n)^(q+1)

theorem lower_eventually (hp : 1-1/1000000000 ≤ p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) {b : ℝ} (hb : c < b) :
    ∃ E : ℝ, ∀ᶠ n in atTop, lowerRatio (p+1) c b E n ≤ scaledSpan f (p+1) c n := by
  have hq : 0 < p+1 := by linarith
  obtain ⟨E,hE⟩ := lower_price (by linarith : 0 < p) hc hb hf
  refine ⟨E,?_⟩
  filter_upwards [attained hp hp' hc hf,eventually_ge_atTop 1,
    (mesh_top hq hc one_pos).eventually (eventually_gt_atTop 0)] with n hw hn hk
  obtain ⟨A,_,ha,he⟩ := hw
  obtain ⟨g,hg,rfl⟩ := Superlinear.decode ha.1
  rw [Marks.diam hg.1] at he
  have h := hE _ hk _ _ hg
  rw [Nat.cast_sub hn,Nat.cast_one,he] at h
  exact div_le_div_of_nonneg_right h (rpow_pos_of_pos (radius_pos hq hc hn) _).le

end Sublinear
#print axioms Sublinear.attained
#print axioms Sublinear.lower_eventually
