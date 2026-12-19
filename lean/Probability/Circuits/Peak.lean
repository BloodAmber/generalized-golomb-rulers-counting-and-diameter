import Probability.Circuits.CircuitEstimate

open Real FullLayer PartialTrees
noncomputable section
namespace AllLayers
variable {K t : ℕ}

lemma log_increment {a : ℝ} (ha : 0 < a) :
    1/(a+1) ≤ log (a+1) - log a ∧ log (a+1) - log a ≤ 1/a := by
  have h := log_le_sub_one_of_pos (show 0 < a/(a+1) by positivity)
  have h' := log_le_sub_one_of_pos (show 0 < (a+1)/a by positivity)
  rw [log_div ha.ne' (by positivity)] at h
  rw [log_div (by positivity) ha.ne'] at h'
  have e : a/(a+1) + 1/(a+1) = 1 := by field_simp
  have f : (a+1)/a = 1 + 1/a := by field_simp
  constructor <;> linarith

lemma small_increment {a : ℝ} (ha : 0 < a) :
    1/(a+1) ≤ log (1+1/a) ∧ log (1+1/a) ≤ 1/a := by
  have h := log_increment ha
  rw [← log_div (by positivity) ha.ne',show (a+1)/a = 1+1/a by field_simp] at h
  exact h

lemma log_early (hK : 2 ≤ K) (ht : 1 ≤ t) (he : 2*t ≤ K) :
    log ((t:ℝ)+2) - log 3 ≤ K * log (scaled K t) ∧
      K * log (scaled K t) ≤ log t + 1 + 2*t/(K:ℝ) := by
  obtain ⟨kp,rp,ru,rq⟩ := initial_range hK
  induction t with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      rw [scaled_one hK]
      have a := log_nonneg rp
      have b := log_le_sub_one_of_pos (show 0 < ratio K by linarith)
      have f : (K:ℝ) * log (ratio K) ≤ 1 := by
        rw [mul_comm,← le_div_iff₀ kp]
        linarith
      norm_num
      constructor <;> linarith [mul_nonneg kp.le a,show (0:ℝ) < 2/K by positivity]
    obtain ⟨lo,hi⟩ := ih (by omega) (by omega)
    let l : ℝ := ((K+1-(n+1):ℕ):ℝ)
    have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have lp : 0 < l := Nat.cast_pos.mpr (by omega)
    have lk : l + (n:ℝ) = K := by unfold l; exact_mod_cast (show K+1-(n+1)+n=K by omega)
    have kl : (K:ℝ) ≤ 2*l := by unfold l; exact_mod_cast (show K ≤ 2*(K+1-(n+1)) by omega)
    have sp : 0 < scaled K n := lt_of_lt_of_le (by linarith) (before hK (by omega))
    have lf : 1/((n:ℝ)+2) ≤ (K:ℝ) * (1/(((n:ℝ)+1)*l+1)) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have p : (2:ℝ) ≤ K := by exact_mod_cast hK
      nlinarith [mul_le_mul_of_nonneg_left (show l ≤ (K:ℝ) by linarith) np.le]
    have uf : (K:ℝ) * (1/(((n:ℝ)+1)*l)) ≤ 1/((n:ℝ)+1)+2/K := by
      rw [← mul_div_assoc,div_add_div _ _ (by positivity) (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have aux : (K:ℝ)*K ≤ K*l + 2*((n:ℝ)+1)*l := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right aux (show 0 ≤ (n:ℝ)+1 by positivity)]
    obtain ⟨lb,ub⟩ := small_increment (show 0 < ((n:ℝ)+1)*l by positivity)
    have f := lf.trans (mul_le_mul_of_nonneg_left lb kp.le)
    have g := (mul_le_mul_of_nonneg_left ub kp.le).trans uf
    have v := (log_increment (show 0 < (n:ℝ)+2 by positivity)).2
    have u := (log_increment np).1
    rw [early_step (by omega) he,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    rw [log_mul sp.ne' (by positivity),mul_add]
    unfold l at f g
    rw [show (n:ℝ)+1+2 = (n:ℝ)+2+1 by ring, mul_add (2:ℝ) (n:ℝ),add_div]
    constructor <;> linarith

#print axioms log_early

lemma scaled_pos (hK : 2 ≤ K) (ht : t ≤ K) : 0 < scaled K t := by
  have k : (2:ℝ) ≤ K := by exact_mod_cast hK
  have h : 1/(K:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) k
  linarith [(scaled_bounds hK ht).1]

theorem peak (hK : 2 ≤ K) (ht : t ≤ K) :
    scaled K t ≤ scaled K ((K+1)/2) := by
  have monotone (i : ℕ) (hi : i < (K+1)/2) : scaled K i ≤ scaled K (i+1) := by
    by_cases hz : i = 0
    · subst i; rw [Nat.zero_add,scaled_one hK];simp [scaled]
    rw [scaled_step (show 2 ≤ i+1 by omega) (by omega),Nat.add_sub_cancel]
    apply le_mul_of_one_le_right (scaled_pos hK (by omega)).le
    simp only [multiplier]
    split_ifs <;> first | exact le_add_of_nonneg_right (by positivity) | omega
  have anti (i : ℕ) (hi : (K+1)/2 ≤ i) (hk : i < K) :
      scaled K (i+1) ≤ scaled K i := by
    rw [scaled_step (show 2 ≤ i+1 by omega) (by omega),Nat.add_sub_cancel]
    apply mul_le_of_le_one_right (scaled_pos hK hk.le).le
    simp only [multiplier,if_neg (show ¬i+1 < K+1-(i+1) by omega),
      if_neg (show ¬i+1 = K+1-(i+1) by omega)]
    rw [div_le_one (by positivity)]
    exact (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  rcases le_total t ((K+1)/2) with h|h
  · exact monotoneOn_of_le_succ (s:=Set.Iic ((K+1)/2)) (Set.ordConnected_Iic)
      (fun i _ _ hi => monotone i hi) (Set.mem_Iic.mpr h) (Set.mem_Iic.mpr le_rfl) h
  · exact antitoneOn_of_succ_le (s:=Set.Icc ((K+1)/2) K) (Set.ordConnected_Icc)
      (fun i _ hi hj => anti i hi.1 hj.2) ⟨le_rfl,by omega⟩ ⟨h,ht⟩ h

#print axioms peak

theorem peak_error (hK : 2 ≤ K) :
    |(K:ℝ) * log (scaled K ((K+1)/2)) - log K| ≤ 4 := by
  let a := (K+1)/2
  let b := K-a
  have ha : K ≤ 2*a := by unfold a; omega
  have hb : 2*b ≤ K := by unfold b; omega
  have hk : a < K := by unfold a; omega
  have n : 1 ≤ b := by unfold b; omega
  have ap : 0 < (a:ℝ) := Nat.cast_pos.mpr (by omega)
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr (by omega)
  have kp : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  have p := scaled_pos hK (show b ≤ K by omega)
  obtain ⟨l,u⟩ := log_early hK n hb
  have q := log_le_log p (peak (t:=b) hK (by omega))
  have lo : log K ≤ log 2 + log ((b:ℝ)+2) := by
    rw [← log_mul (by norm_num) (by positivity)]
    apply log_le_log kp
    exact_mod_cast (show K ≤ 2*(b+2) by unfold b a; omega)
  change |(K:ℝ)*log (scaled K a)-log K| ≤ 4
  rw [abs_le]
  constructor
  · linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),mul_le_mul_of_nonneg_left q kp.le]
  · have c : 0 < correction K := by unfold correction; split <;> positivity
    have hc : correction K ≤ 1 := by
      unfold correction; split
      · rw [div_le_one (by positivity)]; linarith
      · exact le_rfl
    have l1 := log_le_sub_one_of_pos c
    have l2 := (small_increment ap).2
    have ua : (K:ℝ) * (1/(a:ℝ)) ≤ 2 := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ ap]
      exact_mod_cast ha
    have ub : 2*(b:ℝ)/K ≤ 1 := (div_le_one kp).mpr (by exact_mod_cast hb)
    have le := log_le_log bp (by exact_mod_cast (show b ≤ K by omega) : (b:ℝ) ≤ K)
    rw [mirror hK ha hk,log_mul (mul_pos p c).ne' (by positivity),log_mul p.ne' c.ne']
    change (K:ℝ) * (log (scaled K b) + log (correction K) + _) - _ ≤ _
    linarith [mul_le_mul_of_nonneg_left l2 kp.le,
      mul_nonpos_of_nonneg_of_nonpos kp.le (show log (correction K) ≤ 0 by linarith)]

#print axioms peak_error
end AllLayers
