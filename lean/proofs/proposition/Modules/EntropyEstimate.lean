import Target

open Finset Real

theorem choose_le_exp_entropy {k s : ℕ} (hs : 0 < s) (hsk : s < k) :
    (Nat.choose k s : ℝ) ≤ exp ((k : ℝ)*entropyTerm ((s : ℝ)/k)) := by
  let u : ℝ := (s : ℝ)/k
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (hs.trans hsk)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hskR : (s : ℝ) < k := by exact_mod_cast hsk
  have hu : 0 < u := div_pos hsR hkR
  have hu1 : u < 1 := (div_lt_one hkR).mpr hskR
  have hv : 0 < 1-u := sub_pos.mpr hu1
  have hchoose : (Nat.choose k s : ℝ)*u^s*(1-u)^(k-s) ≤ 1 := by
    have hbound := single_le_sum
      (f := fun i => u^i*(1-u)^(k-i)*(Nat.choose k i : ℝ))
      (fun i hi => by positivity) (mem_range.mpr (show s < k+1 by omega))
    rw [← add_pow, show u+(1-u)=1 by ring, one_pow] at hbound
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hbound
  have hsEq : (k : ℝ)*u = s := by dsimp [u]; field_simp
  have hnEq : (k : ℝ)*(1-u) = (↑(k-s) : ℝ) := by
    rw [Nat.cast_sub hsk.le]
    linarith
  have hratio : exp ((k : ℝ)*entropyTerm u) = (u^s*(1-u)^(k-s))⁻¹ := by
    have he : (k : ℝ)*entropyTerm u =
        -((s : ℝ)*log u + ((k-s : ℕ) : ℝ)*log (1-u)) := by
      unfold entropyTerm
      linear_combination -(log u)*hsEq - log (1-u)*hnEq
    rw [he, exp_neg, exp_add, exp_nat_mul, exp_nat_mul, exp_log hu, exp_log hv]
  rw [hratio, ← one_div]
  apply (le_div_iff₀ (by positivity)).2
  simpa only [mul_assoc] using hchoose

theorem split_weight_log_identity {k s : ℕ} (hs : 0 < s) (hsk : s < k) (d : ℕ) :
    (d : ℝ)*s*log s + (d : ℝ)*(k-s : ℕ)*log (k-s : ℕ) =
      (d : ℝ)*k*log k - (d : ℝ)*k*entropyTerm ((s : ℝ)/k) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (hs.trans hsk)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hnR : 0 < (↑(k-s) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hsk)
  have he : 1-(s : ℝ)/k = (↑(k-s) : ℝ)/k := by
    rw [Nat.cast_sub hsk.le]
    field_simp
  unfold entropyTerm
  rw [he, log_div hsR.ne' hkR.ne', log_div hnR.ne' hkR.ne']
  have hsum : (s : ℝ) + (↑(k-s) : ℝ) = (k : ℝ) := by rw [Nat.cast_sub hsk.le]; ring
  field_simp
  linear_combination (d : ℝ)*log (k : ℝ)*hsum
