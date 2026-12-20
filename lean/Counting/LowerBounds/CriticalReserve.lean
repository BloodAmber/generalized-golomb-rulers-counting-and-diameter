import Counting.LowerBounds.CriticalWide
import Counting.LowerBounds.CriticalSpan

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}

def stock (a b D p r : ℝ) (K : ℕ) :=
  factor r K*((K:ℝ)^2/2+reserve a b D p K)-1-(K:ℝ)^2/2

lemma stock_limit (ha : 0 ≤ a) (hb : 0 ≤ b) (D p r : ℝ) :
    Tendsto (fun K => stock a b D p r K/((K:ℝ)*unit 2 K)) atTop (𝓝 (a^2*D-b+r/2)) := by
  have he := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.mul
    (unit_limit 2).inv_tendsto_atTop
  have ht := (((factor_limit r).mul (reserve_limit ha hb D p)).add_const (r/2)).sub he
  rw [one_mul,zero_mul,sub_zero] at ht
  apply ht.congr'
  filter_upwards [positive] with K hk
  obtain ⟨hp,hl⟩ := hk
  simp only [Pi.inv_apply,stock,factor,unit]
  field_simp
  ring

lemma count_le (f : ℕ → ℕ) (n m : ℕ) :
    countFor (wide f) n m ≤ (sets n f).card := by
  classical
  apply max_le
  · exact card_pos.mpr ⟨∅,by simp [sets,Marks.sorted,Marks.differences]⟩
  apply card_le_card
  intro A ha
  obtain ⟨hs,hh⟩ := mem_filter.mp (mem_filter.mp ha).1
  exact mem_filter.mpr ⟨hs,fun i => (hh i).trans (min_le_left _ _)⟩

def adjusted (N : ℕ) (a b H r : ℝ) (K : ℕ) :=
  factor r K*profit N a b H K - (factor r K-1)*(K:ℝ)^2/4

lemma adjusted_limit (ha : 0 < a) (hb : 0 ≤ b) (hn : 0 < N) (H r : ℝ) :
    Tendsto (fun K => adjusted N a b H r K/((K:ℝ)*unit 1 K)) atTop (𝓝 (2*a*H)) := by
  have ht := ((factor_limit r).mul (profit_limit ha hb hn H)).sub
    (log_limit.inv_tendsto_atTop.const_mul (r/4))
  rw [one_mul,mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [positive] with K hk
  obtain ⟨hp,hl⟩ := hk
  simp only [adjusted,Pi.inv_apply,sub_div,mul_div_assoc]
  congr 1
  unfold factor unit
  rw [add_sub_cancel_left]
  field_simp
  ring

end RulerInterval.Critical
#print axioms RulerInterval.Critical.stock_limit
