import Mathlib

open Finset

noncomputable def AtomicCounting.frequency {ι α : Type} [Fintype ι]
    (word : ι → α) (a : α) : ℕ := Nat.card {i : ι // word i = a}

theorem AtomicCounting.frequency_total {ι α : Type} [Fintype ι] [Fintype α]
    (word : ι → α) : (∑ a, AtomicCounting.frequency word a) = Fintype.card ι := by
  simp only [AtomicCounting.frequency]
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv word),
    Nat.card_eq_fintype_card]

theorem AtomicCounting.equiv_count {α β : Type} [Finite α] [Finite β]
    (e : α ≃ β) : Nat.card (α ≃ β) = (Nat.card α).factorial := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let : Fintype β := Fintype.ofFinite β
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_equiv e

theorem AtomicCounting.frequency_fiber_bound {ι α : Type} [Fintype ι] [Fintype α]
    (μ : α → ℕ) (hm : (∑ a, μ a) = Fintype.card ι) :
    Nat.card {w : ι → α // ∀ a, AtomicCounting.frequency w a = μ a} *
      (∏ a, (μ a).factorial) ≤ (Fintype.card ι).factorial := by
  classical
  let Words := {w : ι → α // ∀ a, AtomicCounting.frequency w a = μ a}
  let Labels := Σ a : α, Fin (μ a)
  let Orders (w : Words) := ∀ a : α, Fin (μ a) ≃ {i : ι // w.val i = a}
  have hFiber (w : Words) (a : α) : Nat.card {i : ι // w.val i = a} = μ a := w.prop a
  have hOrders (w : Words) : Nat.card (Orders w) = ∏ a, (μ a).factorial := by
    rw [Nat.card_pi]
    refine prod_congr rfl fun a _ => ?_
    have e := Fintype.equivFinOfCardEq
      (show Fintype.card {i : ι // w.val i = a} = μ a from
        (Nat.card_eq_fintype_card).symm.trans (hFiber w a))
    simpa only [Nat.card_fin] using AtomicCounting.equiv_count e.symm
  let encode (p : Σ w, Orders w) : Labels ≃ ι :=
    (Equiv.sigmaCongrRight p.2).trans (Equiv.sigmaFiberEquiv p.1.val)
  have htag (p : Σ w, Orders w) (a : α) (j : Fin (μ a)) :
      p.1.val (encode p ⟨a,j⟩) = a :=
    (p.2 a j).prop
  have hinj : Function.Injective encode := by
    rintro ⟨w, e⟩ ⟨v, f⟩ h
    have hwv : w = v := by
      apply Subtype.ext
      funext i
      obtain ⟨⟨a,j⟩, rfl⟩ := (encode ⟨w,e⟩).surjective i
      calc
        _ = a := htag ⟨w,e⟩ a j
        _ = v.val (encode ⟨v,f⟩ ⟨a,j⟩) := (htag ⟨v,f⟩ a j).symm
        _ = _ := by rw [← h]
    subst v
    have hef : e = f := by
      funext a
      ext j
      exact congrArg (fun e' : Labels ≃ ι => e' ⟨a,j⟩) h
    subst f
    rfl
  have hLabels : Fintype.card Labels = Fintype.card ι := by
    simp only [Labels, Fintype.card_sigma, Fintype.card_fin, hm]
  have htotal : Nat.card (Labels ≃ ι) = (Fintype.card ι).factorial := by
    rw [AtomicCounting.equiv_count (Fintype.equivOfCardEq hLabels),
      Nat.card_eq_fintype_card, hLabels]
  have hbound := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_sigma, htotal] at hbound
  change Nat.card Words * (∏ a, (μ a).factorial) ≤ (Fintype.card ι).factorial
  simp only [hOrders, sum_const, card_univ, nsmul_eq_mul] at hbound
  have hwords : Fintype.card Words = Nat.card Words := (Nat.card_eq_fintype_card).symm
  rw [hwords] at hbound
  exact hbound
