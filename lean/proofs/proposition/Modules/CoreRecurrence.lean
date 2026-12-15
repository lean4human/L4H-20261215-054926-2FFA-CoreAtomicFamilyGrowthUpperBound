import TotalGrowth
import CoreRemainder

open Finset Real

noncomputable def AtomicCounting.remainder_bound (d k s : ℕ) (x : ℝ) : ℝ :=
  let n := k-s
  ((n*(d+1)).factorial : ℝ) *
    (exp ((s : ℝ)*x) * (exp x - 1 - x)^n / x^(n*(d+1))) /
    ((n.factorial : ℝ) * (Nat.factorial (d+1) : ℝ)^n)

theorem AtomicCounting.core_recurrence (d k : ℕ) {a x : ℝ}
    (ha : 0 < a) (ha2 : a < 1/2) (hx : 0 < x) (hbase : (d : ℝ) + 1 ≤ 2 * (a * k)) :
    (coreCount d k : ℝ) ≤
      ∑ s ∈ (range k).filter (fun s : ℕ => a * (k : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * (a*k)),
        (k.choose s : ℝ) * (totalCount d s : ℝ) * AtomicCounting.remainder_bound d k s x := by
  classical
  let V : Finset (Fin k) := univ
  let good := fun F : Finset (Finset (Fin k)) => ∀ v : Fin k, 2 ≤ (F.filter (v ∈ ·)).card
  let core := (AtomicCounting.families d V).filter good
  let sizes := (range k).filter (fun s : ℕ => a * (k : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * (a*k))
  let weight := fun s => (totalCount d s : ℝ) * AtomicCounting.remainder_bound d k s x
  let choices := fun S : Finset (Fin k) =>
    (AtomicCounting.families d S ×ˢ AtomicCounting.remainders d k S).image (fun p => p.1 ∪ p.2)
  have hc : core.card = coreCount d k := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext F
    exact mem_filter.trans (and_congr_left' AtomicCounting.mem_families)
  have hcardV : V.card = k := by simp [V]
  have hchoices (S : Finset (Fin k)) : ((choices S).card : ℝ) ≤ weight S.card := by
    have hle : (choices S).card ≤
        (AtomicCounting.families d S).card * (AtomicCounting.remainders d k S).card :=
      card_image_le.trans_eq (card_product _ _)
    have hleR : ((choices S).card : ℝ) ≤
        ((AtomicCounting.families d S).card : ℝ) * ((AtomicCounting.remainders d k S).card : ℝ) := by
      exact_mod_cast hle
    apply hleR.trans
    unfold weight
    gcongr
    · exact_mod_cast AtomicCounting.card_families_le d S
    · exact AtomicCounting.remainder_count_bound d k S hx
  have hcover : core ⊆ sizes.biUnion (fun s => (V.powersetCard s).biUnion choices) := by
    intro F hF
    obtain ⟨hFa, hFc⟩ := mem_filter.mp hF
    have hA := AtomicCounting.mem_families.mp hFa
    have hstart : a * k ≤ (V.card : ℝ) := by rw [hcardV]; nlinarith
    obtain ⟨S, hS, G, hG, hA', hlow, hhigh⟩ :=
      AtomicCounting.medium_subfamily hA hbase hstart
    have hk : 0 < (k : ℝ) := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos ha.le h, Nat.cast_nonneg (α := ℝ) d]
    have hstrict : 2 * (a * (k : ℝ)) < (k : ℝ) := by
      nlinarith [mul_pos (show 0 < 1-2*a by linarith) hk]
    have hslt : S.card < k := by exact_mod_cast hhigh.trans_lt hstrict
    apply mem_biUnion.mpr
    refine ⟨S.card, mem_filter.mpr ⟨mem_range.mpr hslt, hlow, hhigh⟩, ?_⟩
    apply mem_biUnion.mpr
    refine ⟨S, mem_powersetCard.mpr ⟨hS, rfl⟩, mem_image.mpr ?_⟩
    refine ⟨(G, F \ G), mem_product.mpr ⟨AtomicCounting.mem_families.mpr hA', ?_⟩,
      union_sdiff_of_subset hG⟩
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨fun E he => ?_, ?_⟩, ?_⟩
    · exact mem_powersetCard.mpr (AtomicCounting.member_data hA (mem_sdiff.mp he).1)
    · rw [AtomicCounting.remainder_card hA hA' hG, hcardV]
    · intro v hv
      have heq : (F \ G).filter (v ∈ ·) = F.filter (v ∈ ·) := by
        ext E
        simp only [mem_filter, mem_sdiff]
        constructor
        · exact fun ⟨⟨he, _⟩, hve⟩ => ⟨he, hve⟩
        · rintro ⟨he, hve⟩
          exact ⟨⟨he, fun hEg => hv ((AtomicCounting.member_data hA' hEg).1 hve)⟩, hve⟩
      rw [heq]
      exact hFc v
  have hle : core.card ≤ ∑ s ∈ sizes, ∑ S ∈ V.powersetCard s, (choices S).card := by
    calc
      _ ≤ _ := card_le_card hcover
      _ ≤ ∑ s ∈ sizes, ((V.powersetCard s).biUnion choices).card := card_biUnion_le
      _ ≤ _ := sum_le_sum fun _ _ => card_biUnion_le
  rw [← hc]
  calc
    _ ≤ ∑ s ∈ sizes, ∑ S ∈ V.powersetCard s, ((choices S).card : ℝ) := by exact_mod_cast hle
    _ ≤ ∑ s ∈ sizes, (k.choose s : ℝ) * weight s := by
      refine sum_le_sum fun s _ => ?_
      calc
        _ ≤ ∑ S ∈ V.powersetCard s, weight s :=
          sum_le_sum fun S hS => by simpa only [(mem_powersetCard.mp hS).2] using hchoices S
        _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, hcardV]
    _ = _ := by simp only [sizes, weight, mul_assoc]
