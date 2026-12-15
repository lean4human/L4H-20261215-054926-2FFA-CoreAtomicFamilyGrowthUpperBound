import Target
import CoreRate
import EntropyEstimate

open Finset Real
theorem AtomicCounting.core_rate_identity (d : ℕ) {k s : ℕ}
    (hs : 0 < s) (hsk : s < k) (x η τ : ℝ) :
    let u := (s : ℝ)/k
    let n : ℝ := ↑(k-s : ℕ)
    let f : ℝ := Nat.factorial (d+1)
    (k : ℝ)*entropyTerm u +
      ((d : ℝ)*s*log s + (1-log f+η+τ)*s) +
      ((d : ℝ)*n*log n + n*(AtomicCounting.coreRemainderRate d x-log f)+s*x) =
      (d : ℝ)*k*log k + (k : ℝ)*psiBound d x η u + τ*s := by
  dsimp only
  let u := (s : ℝ)/k
  let n : ℝ := ↑(k-s : ℕ)
  let f : ℝ := Nat.factorial (d+1)
  let r := AtomicCounting.coreRemainderRate d x
  have hk : 0 < (k : ℝ) := by exact_mod_cast hs.trans hsk
  have hsum : (s : ℝ)+n=k := by dsimp [n]; rw [Nat.cast_sub hsk.le]; ring
  have hsu : (k : ℝ)*u=s := by dsimp [u]; field_simp
  have hnu : (k : ℝ)*(1-u)=n := by linarith
  have he := split_weight_log_identity hs hsk d
  change (d : ℝ)*s*log s + (d : ℝ)*n*log n =
    (d : ℝ)*k*log k - (d : ℝ)*k*entropyTerm u at he
  unfold psiBound
  change (k : ℝ)*entropyTerm u + ((d : ℝ)*s*log s+(1-log f+η+τ)*s)+
      ((d : ℝ)*n*log n+n*(r-log f)+s*x) =
    (d : ℝ)*k*log k + (k : ℝ)*(-((d : ℝ)-1)*entropyTerm u-log f+u*(1+x+η)+(1-u)*r)+τ*s
  linear_combination he - (log f)*hsum - (1+x+η)*hsu - r*hnu

theorem AtomicCounting.core_term_bound (d : ℕ) (hd : 1 ≤ d) {k s : ℕ}
    (hs : 0 < s) (hsk : s < k) {a x η τ : ℝ}
    (ha : 0 < a) (ha2 : a < 1/2) (hx : 0 < x) (hτ : 0 ≤ τ)
    (hlo : a*(k : ℝ) ≤ (s : ℝ)) (hhi : (s : ℝ) ≤ 2*(a*k))
    (htotal : (totalCount d s : ℝ) ≤
        (s : ℝ)^(d*s) * exp ((1-log (Nat.factorial (d+1))+η+τ)*s)) :
    (k.choose s : ℝ) * (totalCount d s : ℝ) * AtomicCounting.remainder_bound d k s x ≤
      (exp 1 * ((d : ℝ)+1) * (k : ℝ)) *
        exp ((d : ℝ)*k*log k +
          (max (psiBound d x η a) (psiBound d x η (2*a))+τ)*k) := by
  let u := (s : ℝ)/k
  let n : ℝ := ↑(k-s : ℕ)
  let f : ℝ := Nat.factorial (d+1)
  let C := exp 1 * ((d : ℝ)+1) * (k : ℝ)
  have hk : 0 < (k : ℝ) := by exact_mod_cast hs.trans hsk
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hskR : (s : ℝ) ≤ k := by exact_mod_cast hsk.le
  have hlo' : a ≤ u := (le_div_iff₀ hk).2 hlo
  have hhi' : u ≤ 2*a := (div_le_iff₀ hk).2 (by nlinarith)
  have hpsi := AtomicCounting.psi_le_endpoint d hd x η ha ha2 hlo' hhi'
  have hchoose := choose_le_exp_entropy hs hsk
  have hR := AtomicCounting.core_remainder_rate_bound d hsk hx
  have hpow : (s : ℝ)^(d*s) = exp ((d : ℝ)*s*log s) := by
    rw [← Nat.cast_mul, exp_nat_mul, exp_log hsR]
  rw [hpow, ← exp_add] at htotal
  change _ ≤ C * exp _
  calc
    _ ≤ exp ((k : ℝ)*entropyTerm u) * exp ((d : ℝ)*s*log s+(1-log f+η+τ)*s) *
        (C * exp ((d : ℝ)*n*log n+n*(AtomicCounting.coreRemainderRate d x-log f)+s*x)) := by
      gcongr
      unfold AtomicCounting.remainder_bound
      have hg : 0 ≤ exp x - 1 - x := by linarith [add_one_lt_exp hx.ne']
      positivity
    _ = C * exp ((d : ℝ)*k*log k + (k : ℝ)*psiBound d x η u + τ*s) := by
      rw [← exp_add, mul_left_comm (exp _) C, ← exp_add,
        AtomicCounting.core_rate_identity d hs hsk x η τ]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by dsimp [C]; positivity)
      have h1 := mul_le_mul_of_nonneg_left hpsi hk.le
      have h2 := mul_le_mul_of_nonneg_left hskR hτ
      linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd a b x ha ha2 hb hb2 hx
  dsimp only
  intro ε hε
  let η := etaBound d b
  let τ := ε/2
  let Ψ := max (psiBound d x η a) (psiBound d x η (2*a))
  let C := exp 1 * ((d : ℝ)+1)
  have hd1 : 1 ≤ d := by omega
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hq : 0 < ε/4 := by positivity
  obtain ⟨N, hN⟩ := AtomicCounting.total_growth d hd b hb hb2 τ hτ
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (max (((d : ℝ)+1)/(2*a)) ((N : ℝ)/a))
  obtain ⟨N₂, hN₂⟩ := AtomicCounting.exp_scale_eventually (ε/4) C hq
  obtain ⟨N₃, hN₃⟩ := AtomicCounting.exp_scale_eventually (ε/4) 1 hq
  refine ⟨max N₁ (max N₂ N₃), fun k hk => ?_⟩
  have hk1 : N₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : N₂ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk3 : N₃ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hcut : max (((d : ℝ)+1)/(2*a)) ((N : ℝ)/a) ≤ (k : ℝ) :=
    hN₁.trans (by exact_mod_cast hk1)
  have ha' : 0 < 2*a := by positivity
  have hbase : (d : ℝ) + 1 ≤ 2 * (a*k) := by
    have h := (div_le_iff₀ ha').mp ((le_max_left _ _).trans hcut)
    linarith
  have hsmall : (N : ℝ) ≤ a*(k : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp ((le_max_right _ _).trans hcut)
  have hkR : 0 < (k : ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos ha.le h, Nat.cast_nonneg (α := ℝ) d]
  let sizes := (range k).filter (fun s : ℕ => a*(k : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2*(a*k))
  let U := (C*(k : ℝ))*exp ((d : ℝ)*k*log k+(Ψ+τ)*k)
  have hterm (s : ℕ) (hs : s ∈ sizes) :
      (k.choose s : ℝ) * (totalCount d s : ℝ) * AtomicCounting.remainder_bound d k s x ≤ U := by
    obtain ⟨hrange, hlo, hhi⟩ := mem_filter.mp hs
    have hsk := mem_range.mp hrange
    have hspos : 0 < s := by exact_mod_cast (mul_pos ha hkR).trans_le hlo
    have hsN : N ≤ s := by exact_mod_cast hsmall.trans hlo
    exact AtomicCounting.core_term_bound d hd1 hspos hsk ha ha2 hx hτ.le hlo hhi (hN s hsN)
  have hcard : (sizes.card : ℝ) ≤ k := by
    exact_mod_cast ((card_filter_le _ _).trans (by simp : (range k).card ≤ k))
  have hpoly : (k : ℝ) * (C*k) ≤ exp (τ*k) := by
    have h₂ := hN₂ k hk2
    have h₃ := hN₃ k hk3
    rw [one_mul] at h₃
    calc
      _ ≤ exp (ε/4*k) * exp (ε/4*k) := by gcongr
      _ = _ := by rw [← exp_add]; congr 1; dsimp [τ]; ring
  change (coreCount d k : ℝ) ≤ (k : ℝ)^(d*k) * exp ((Ψ+ε)*k)
  calc
    _ ≤ _ := AtomicCounting.core_recurrence d k ha ha2 hx hbase
    _ ≤ ∑ _ ∈ sizes, U := sum_le_sum hterm
    _ = (sizes.card : ℝ)*U := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ)*U := mul_le_mul_of_nonneg_right hcard (by dsimp [U,C]; positivity)
    _ ≤ exp (τ*k) * exp ((d : ℝ)*k*log k+(Ψ+τ)*k) := by
      dsimp only [U]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hpoly (exp_nonneg _)
    _ = _ := by
      have hpow : (k : ℝ)^(d*k) = exp ((d : ℝ)*k*log k) := by
        rw [← Nat.cast_mul, exp_nat_mul, exp_log hkR]
      rw [hpow, ← exp_add, ← exp_add]
      congr 1
      dsimp [τ]
      ring
