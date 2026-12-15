import FamilyWords
import WordCoefficient

open Finset Real

noncomputable def AtomicCounting.remainders (d k : ℕ) (S : Finset (Fin k)) :
    Finset (Finset (Finset (Fin k))) := by
  classical
  exact (((univ : Finset (Fin k)).powersetCard (d+1)).powersetCard (k-S.card)).filter
    (fun F => ∀ a : Fin k, a ∉ S → 2 ≤ (F.filter (a ∈ ·)).card)

theorem AtomicCounting.remainder_count_bound (d k : ℕ) (S : Finset (Fin k))
    {x : ℝ} (hx : 0 < x) :
    let N := k-S.card
    ((AtomicCounting.remainders d k S).card : ℝ) ≤
      ((N*(d+1)).factorial : ℝ) *
        (exp ((S.card : ℝ)*x) * (exp x - 1 - x)^N / x^(N*(d+1))) /
        ((N.factorial : ℝ) * (Nat.factorial (d+1) : ℝ)^N) := by
  classical
  dsimp only
  let N := k-S.card
  let r := d+1
  let F := AtomicCounting.remainders d k S
  have hF (G : Finset (Finset (Fin k))) (hG : G ∈ F) :
      G ⊆ (univ : Finset (Fin k)).powersetCard r ∧
      G.card = N ∧ ∀ a : Fin k, a ∉ S → 2 ≤ (G.filter (a ∈ ·)).card := by
    have h := mem_filter.mp hG
    exact ⟨(mem_powersetCard.mp h.1).1, (mem_powersetCard.mp h.1).2, h.2⟩
  have hbound := AtomicCounting.family_words_bound F N r {a : Fin k | a ∉ S}
    (fun G hG => (hF G hG).2.1)
    (fun G hG E hE => (mem_powersetCard.mp ((hF G hG).1 hE)).2)
    (fun G hG => (hF G hG).2.2)
  let e₁ : Fin S.card ≃ {a : Fin k // a ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hcard : Fintype.card {a : Fin k // a ∉ S} = N := by
    rw [Fintype.card_subtype]
    have hf : ((univ : Finset (Fin k)).filter (· ∉ S)) = univ \ S := by
      ext a
      simp
    rw [hf, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
  let e₂ : Fin N ≃ {a : Fin k // a ∉ S} := (Fintype.equivFinOfCardEq hcard).symm
  let e : Fin S.card ⊕ Fin N ≃ Fin k :=
    (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (fun a : Fin k => a ∈ S))
  have houtside (j : Fin N) : e (.inr j) ∉ S := (e₂ j).prop
  let relabel (w : {w : Fin N × Fin r → Fin k //
      ∀ a ∈ ({a : Fin k | a ∉ S} : Set (Fin k)), 2 ≤ AtomicCounting.frequency w a}) :
      {w : Fin N × Fin r → Fin S.card ⊕ Fin N //
        ∀ j : Fin N, 2 ≤ AtomicCounting.frequency w (.inr j)} := by
    refine ⟨fun i => e.symm (w.val i), fun j => ?_⟩
    have he : AtomicCounting.frequency (fun i => e.symm (w.val i)) (.inr j) =
        AtomicCounting.frequency w.val (e (.inr j)) := by
      unfold AtomicCounting.frequency
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight (fun i => e.symm_apply_eq)
    rw [he]
    exact w.prop _ (houtside j)
  have hrel : Function.Injective relabel := by
    intro u v h
    apply Subtype.ext
    funext i
    exact e.symm.injective (congrArg (fun w => w.val i) h)
  have hle := hbound.trans (Nat.card_le_card_of_injective relabel hrel)
  have hleR :
      (F.card : ℝ) * ((N.factorial : ℝ) * (r.factorial : ℝ)^N) ≤
        (Nat.card {w : Fin N × Fin r → Fin S.card ⊕ Fin N //
          ∀ j : Fin N, 2 ≤ AtomicCounting.frequency w (.inr j)} : ℝ) := by
    exact_mod_cast hle
  have hword := AtomicCounting.word_coefficient_bound (ι := Fin N × Fin r) S.card N hx
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hword
  exact (le_div_iff₀ (by positivity)).2 (hleR.trans hword)
