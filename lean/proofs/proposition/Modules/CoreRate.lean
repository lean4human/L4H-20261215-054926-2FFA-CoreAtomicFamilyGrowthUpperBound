import CoreRecurrence

open Finset Real

noncomputable def AtomicCounting.coreRemainderRate (d : ℕ) (x : ℝ) : ℝ :=
  ((d : ℝ)+1)*log (d+1) - d + log (exp x - 1 - x) - ((d : ℝ)+1)*log x

theorem AtomicCounting.log_factorial_upper {m : ℕ} (hm : 0 < m) :
    log (m.factorial : ℝ) ≤ (m : ℝ)*log m - m + log m + 1 := by
  have h := sum_log_le (x := (m : ℝ)) (by exact_mod_cast hm)
  simpa only [Nat.floor_natCast, sum_log_eq_log_factorial] using h

theorem AtomicCounting.core_remainder_rate_bound (d : ℕ) {k s : ℕ} (hsk : s < k)
    {x : ℝ} (hx : 0 < x) :
    let n : ℝ := ↑(k - s : ℕ)
    AtomicCounting.remainder_bound d k s x ≤
      (exp 1 * ((d : ℝ)+1) * (k : ℝ)) *
        exp ((d : ℝ)*n*log n + n*(AtomicCounting.coreRemainderRate d x -
          log (Nat.factorial (d+1))) + s*x) := by
  dsimp only
  let n := k - s
  let m := n * (d+1)
  let f : ℝ := Nat.factorial (d+1)
  let g : ℝ := exp x - 1 - x
  have hn : 0 < n := Nat.sub_pos_of_lt hsk
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 0 < m := Nat.mul_pos hn (by omega)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hf : 0 < f := by dsimp [f]; positivity
  have hg : 0 < g := by dsimp [g]; linarith [add_one_lt_exp hx.ne']
  have hr : 0 < (d : ℝ)+1 := by positivity
  have hm_eq : (m : ℝ) = (n : ℝ)*((d : ℝ)+1) := by dsimp [m]; push_cast; ring
  have hlogm : log m = log n + log (d+1) := by rw [hm_eq, log_mul hnR.ne' hr.ne']
  have hlogn : (n : ℝ)*log n - n ≤ log (n.factorial : ℝ) := by
    simpa only [sum_log_eq_log_factorial] using le_sum_log_nat n
  have hlogM := AtomicCounting.log_factorial_upper hm
  have hpoly : exp (log m+1) ≤ exp 1 * ((d : ℝ)+1) * (k : ℝ) := by
    rw [add_comm, exp_add, exp_log hmR, hm_eq]
    have hnk : (n : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k s
    calc
      _ ≤ exp 1 * ((k : ℝ)*((d : ℝ)+1)) := by gcongr
      _ = _ := by ring
  change (m.factorial : ℝ) * (exp ((s : ℝ)*x) * g^n / x^m) /
      ((n.factorial : ℝ) * f^n) ≤ _
  have heq :
      (m.factorial : ℝ) * (exp ((s : ℝ)*x) * g^n / x^m) /
        ((n.factorial : ℝ) * f^n) =
      exp (log (m.factorial : ℝ) + s*x + (n : ℝ)*log g - (m : ℝ)*log x -
        log (n.factorial : ℝ) - (n : ℝ)*log f) := by
    simp only [exp_sub, exp_add, exp_nat_mul,
      exp_log (show 0 < (m.factorial : ℝ) by positivity),
      exp_log (show 0 < (n.factorial : ℝ) by positivity), exp_log hf, exp_log hg, exp_log hx]
    ring
  rw [heq]
  calc
    _ ≤ exp (log m+1) * exp ((d : ℝ)*(n : ℝ)*log n +
        (n : ℝ)*(AtomicCounting.coreRemainderRate d x - log f) + s*x) := by
      rw [← exp_add, exp_le_exp]
      unfold AtomicCounting.coreRemainderRate
      change log (m.factorial : ℝ) + (s : ℝ)*x + (n : ℝ)*log g - (m : ℝ)*log x -
          log (n.factorial : ℝ) - (n : ℝ)*log f ≤
        log m+1+((d : ℝ)*(n : ℝ)*log n +
          (n : ℝ)*(((d : ℝ)+1)*log (d+1) - d + log g - ((d : ℝ)+1)*log x - log f) + s*x)
      calc
        _ ≤ (m : ℝ)*log m - m + log m + 1 + (s : ℝ)*x + (n : ℝ)*log g -
            (m : ℝ)*log x - ((n : ℝ)*log n - n) - (n : ℝ)*log f := by linarith
        _ = _ := by rw [hlogm, hm_eq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpoly (exp_nonneg _)

theorem AtomicCounting.psi_le_endpoint (d : ℕ) (hd : 1 ≤ d) (x η : ℝ)
    {a u : ℝ} (ha : 0 < a) (ha2 : a < 1/2) (hlo : a ≤ u) (hhi : u ≤ 2*a) :
    psiBound d x η u ≤ max (psiBound d x η a) (psiBound d x η (2*a)) := by
  let p := (2*a-u)/a
  let q := (u-a)/a
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hhi) ha.le
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hlo) ha.le
  have hpq : p+q=1 := by dsimp [p,q]; field_simp; ring
  have hmean : p*a+q*(2*a)=u := by dsimp [p,q]; field_simp; ring
  have hmean' : p*(1-a)+q*(1-2*a)=1-u := by linarith
  have h₁ := convexOn_mul_log.2
    (show a ∈ Set.Ici (0 : ℝ) from ha.le)
    (show 2*a ∈ Set.Ici (0 : ℝ) by change 0 ≤ 2*a; positivity) hp hq hpq
  have h₂ := convexOn_mul_log.2
    (show 1-a ∈ Set.Ici (0 : ℝ) by change 0 ≤ 1-a; linarith)
    (show 1-2*a ∈ Set.Ici (0 : ℝ) by change 0 ≤ 1-2*a; linarith) hp hq hpq
  simp only [smul_eq_mul, hmean] at h₁
  simp only [smul_eq_mul, hmean'] at h₂
  have hdR : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have hc := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hdR
  calc
    _ ≤ p*psiBound d x η a + q*psiBound d x η (2*a) := by
      unfold psiBound entropyTerm
      nlinarith only [hc, congrArg (fun z => z * (1+x+η)) hmean,
        (show _ from congrArg (fun z => z * AtomicCounting.coreRemainderRate d x) hmean' :
          (p*(1-a)+q*(1-2*a))*(((d : ℝ)+1)*log (d+1)-d+log (exp x-1-x)-((d : ℝ)+1)*log x) =
          (1-u)*(((d : ℝ)+1)*log (d+1)-d+log (exp x-1-x)-((d : ℝ)+1)*log x)),
        congrArg (fun z => z * log (Nat.factorial (d+1))) hpq,
        show (1-(2*a)) = 1-2*a by ring]
    _ ≤ p*max (psiBound d x η a) (psiBound d x η (2*a)) +
        q*max (psiBound d x η a) (psiBound d x η (2*a)) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hq)
    _ = _ := by rw [← add_mul, hpq, one_mul]
