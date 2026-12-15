import WordFrequency
import CoefficientBound

open Finset Real

theorem AtomicCounting.word_coefficient_bound {ι : Type} [Fintype ι]
    (s N : ℕ) {x : ℝ} (hx : 0 < x) :
    (Nat.card {w : ι → Fin s ⊕ Fin N // ∀ j : Fin N, 2 ≤ AtomicCounting.frequency w (.inr j)} : ℝ) ≤
      (Nat.factorial (Fintype.card ι) : ℝ) *
        (exp ((s : ℝ)*x) * (exp x - 1 - x)^N / x^(Fintype.card ι)) := by
  classical
  let m := Fintype.card ι
  let α := Fin s ⊕ Fin N
  let good := fun w : ι → α => ∀ j : Fin N, 2 ≤ AtomicCounting.frequency w (.inr j)
  let W := (univ : Finset (ι → α)).filter good
  let μs := constrainedFrequencyVectors s N m
  let freq := fun w : ι → α => AtomicCounting.frequency w
  have hmap : (W : Set (ι → α)).MapsTo freq μs := by
    intro w hw
    have hgood : good w := (mem_filter.mp hw).2
    have hsum : ∑ a : α, freq w a = m := AtomicCounting.frequency_total w
    apply mem_filter.mpr
    refine ⟨?_, hsum, hgood⟩
    rw [Fintype.mem_piFinset]
    intro a
    have hle : freq w a ≤ m := by
      rw [← hsum]
      exact single_le_sum (fun i _ => Nat.zero_le (freq w i)) (mem_univ a)
    exact mem_range.mpr (by omega)
  have hfib (μ : α → ℕ) (hμ : μ ∈ μs) :
      (((W.filter fun w => freq w = μ).card : ℕ) : ℝ) ≤
        (m.factorial : ℝ) * ∏ a : α, (1 / ((μ a).factorial : ℝ)) := by
    let A := {w : ι → α // ∀ a, freq w a = μ a}
    let D := W.filter fun w => freq w = μ
    let lift (w : D) : A := ⟨w.val, fun a => congrFun (mem_filter.mp w.prop).2 a⟩
    have hinj : Function.Injective lift := fun _ _ h => Subtype.ext (congrArg (fun v : A => v.val) h)
    have hle := Nat.card_le_card_of_injective lift hinj
    rw [Nat.card_eq_fintype_card (α := ↥D), Fintype.card_coe] at hle
    have hsum : ∑ a : α, μ a = m := (mem_filter.mp hμ).2.1
    have hf := AtomicCounting.frequency_fiber_bound (ι := ι) μ hsum
    have hh : D.card * (∏ a, (μ a).factorial) ≤ m.factorial :=
      (Nat.mul_le_mul_right _ hle).trans hf
    have hhr : (D.card : ℝ) * (∏ a, ((μ a).factorial : ℝ)) ≤ (m.factorial : ℝ) := by
      exact_mod_cast hh
    have hp : 0 < ∏ a : α, ((μ a).factorial : ℝ) := by positivity
    have hdiv := (le_div_iff₀ hp).2 hhr
    rw [div_eq_mul_inv, ← prod_inv_distrib] at hdiv
    simpa only [one_div] using hdiv
  change (Nat.card {w : ι → α // good w} : ℝ) ≤ _
  have hw : Nat.card {w : ι → α // good w} = W.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hw, card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  calc
    _ ≤ ∑ μ ∈ μs, (m.factorial : ℝ) * ∏ a : α, (1 / ((μ a).factorial : ℝ)) :=
      sum_le_sum hfib
    _ = (m.factorial : ℝ) * (∑ μ ∈ μs, ∏ a : α, (1 / ((μ a).factorial : ℝ))) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (constrainedCoefficientBound s N m hx) (by positivity)
