import Mathlib

open Finset Real

private noncomputable def factorialWeight (x : ℝ) (i : ℕ) : ℝ :=
  x^i / (Nat.factorial i : ℝ)

private theorem factorialWeight_sum_le_exp {x : ℝ} (hx : 0 ≤ x) (s : Finset ℕ) :
    ∑ j ∈ s, factorialWeight x j ≤ exp x := by
  have h : HasSum (factorialWeight x) (exp x) := by
    change HasSum (fun i => x^i / (Nat.factorial i : ℝ)) (exp x)
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  exact sum_le_hasSum _ (fun i _ => by unfold factorialWeight; positivity) h

private theorem factorialWeight_tail_le {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    ∑ j ∈ range r \ range 2, factorialWeight x j ≤ exp x - 1 - x := by
  have h : Disjoint (range r \ range 2) (range 2) :=
    Finset.disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 hj
  have hs := factorialWeight_sum_le_exp hx ((range r \ range 2) ∪ range 2)
  rw [sum_union h] at hs
  have h2 : (∑ j ∈ range 2, factorialWeight x j) = 1+x := by
    norm_num [factorialWeight, sum_range_succ]
  linarith

noncomputable def constrainedFrequencyVectors (s N m : ℕ) :
    Finset ((Fin s ⊕ Fin N) → ℕ) :=
  ((Fintype.piFinset fun (_ : Fin s ⊕ Fin N) => range (m+1)).filter fun μ =>
    (∑ i, μ i) = m ∧ ∀ j : Fin N, 2 ≤ μ (Sum.inr j))

theorem constrainedCoefficientBound (s N m : ℕ) {x : ℝ} (hx : 0 < x) :
    (∑ μ ∈ constrainedFrequencyVectors s N m,
      ∏ i : Fin s ⊕ Fin N, (1 / (Nat.factorial (μ i) : ℝ))) ≤
      exp ((s : ℝ)*x) * (exp x - 1 - x)^N / x^m := by
  classical
  let R : Fin s ⊕ Fin N → Finset ℕ :=
    Sum.elim (fun _ => range (m+1)) (fun _ => range (m+1) \ range 2)
  have hsub : constrainedFrequencyVectors s N m ⊆ Fintype.piFinset R := by
    intro μ hμ
    obtain ⟨hbound, _, hmin⟩ := mem_filter.mp hμ
    rw [Fintype.mem_piFinset] at hbound ⊢
    intro i
    cases i with
    | inl j => exact hbound (.inl j)
    | inr j =>
      exact mem_sdiff.mpr ⟨hbound (.inr j), fun hij => (not_lt_of_ge (hmin j)) (mem_range.mp hij)⟩
  have hsum :
      ∑ μ ∈ constrainedFrequencyVectors s N m,
        ∏ i : Fin s ⊕ Fin N, factorialWeight x (μ i) ≤
      ∏ i : Fin s ⊕ Fin N, ∑ j ∈ R i, factorialWeight x j := by
    rw [prod_univ_sum]
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro μ _ _
    unfold factorialWeight
    positivity
  have hp :
      (∏ i : Fin s ⊕ Fin N, ∑ j ∈ R i, factorialWeight x j) ≤
      exp ((s : ℝ)*x) * (exp x - 1 - x)^N := by
    rw [exp_nat_mul]
    rw [Fintype.prod_sum_type]
    dsimp [R]
    simp only [prod_const, card_univ, Fintype.card_fin]
    apply mul_le_mul
    · exact pow_le_pow_left₀ (by unfold factorialWeight; positivity)
        (factorialWeight_sum_le_exp hx.le _) s
    · exact pow_le_pow_left₀ (by unfold factorialWeight; positivity)
        (factorialWeight_tail_le hx.le (m+1)) N
    · unfold factorialWeight
      positivity
    · positivity
  apply (le_div_iff₀ (pow_pos hx m)).mpr
  rw [sum_mul]
  apply le_trans _ (hsum.trans hp)
  apply sum_le_sum
  intro μ hμ
  have htotal : (∑ i, μ i) = m := (mem_filter.mp hμ).2.1
  have hpow : (∏ i, x^(μ i)) = x^m := by rw [prod_pow_eq_pow_sum, htotal]
  unfold factorialWeight
  rw [show (∏ i : Fin s ⊕ Fin N, x^μ i / (Nat.factorial (μ i) : ℝ)) =
      ∏ i : Fin s ⊕ Fin N, (1 / (Nat.factorial (μ i) : ℝ)) * x^μ i by
    congr with i
    ring]
  rw [prod_mul_distrib, hpow]
