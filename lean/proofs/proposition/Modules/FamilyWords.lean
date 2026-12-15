import WordFrequency

open Finset

theorem AtomicCounting.family_words_bound {α : Type} [DecidableEq α] [Fintype α]
    (families : Finset (Finset (Finset α))) (n r : ℕ) (outside : Set α)
    (hF : ∀ F ∈ families, F.card = n)
    (hE : ∀ F ∈ families, ∀ E ∈ F, E.card = r)
    (hOcc : ∀ F ∈ families, ∀ a ∈ outside, 2 ≤ (F.filter (a ∈ ·)).card) :
    families.card * (n.factorial * r.factorial^n) ≤
      Nat.card {w : Fin n × Fin r → α // ∀ a ∈ outside, 2 ≤ AtomicCounting.frequency w a} := by
  classical
  let Orders (F : families) := (Fin n ≃ F.val) × (∀ E : F.val, Fin r ≃ E.val)
  have hOrders (F : families) : Nat.card (Orders F) = n.factorial * r.factorial^n := by
    have hfirst : Nat.card (Fin n ≃ F.val) = n.factorial := by
      have hc : Fintype.card F.val = n := by rw [Fintype.card_coe]; exact hF F.val F.prop
      simpa only [Nat.card_fin] using
        AtomicCounting.equiv_count (Fintype.equivFinOfCardEq hc).symm
    have hsecond (E : F.val) : Nat.card (Fin r ≃ E.val) = r.factorial := by
      have hc : Fintype.card E.val = r := by
        rw [Fintype.card_coe]
        exact hE F.val F.prop E.val E.prop
      simpa only [Nat.card_fin] using
        AtomicCounting.equiv_count (Fintype.equivFinOfCardEq hc).symm
    simp only [Orders, Nat.card_prod, Nat.card_pi, hfirst, hsecond, prod_const, card_univ,
      Fintype.card_coe, hF F.val F.prop]
  let encode (p : Σ F, Orders F) (i : Fin n × Fin r) : α :=
    (p.2.2 (p.2.1 i.1) i.2).val
  let row (w : Fin n × Fin r → α) (i : Fin n) := univ.image (fun j => w (i,j))
  have hrow (p : Σ F, Orders F) (i : Fin n) : row (encode p) i = (p.2.1 i).val := by
    ext a
    simp only [row, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact (p.2.2 (p.2.1 i) j).prop
    · intro ha
      obtain ⟨j, hj⟩ := (p.2.2 (p.2.1 i)).surjective ⟨a,ha⟩
      exact ⟨j, congrArg Subtype.val hj⟩
  have hfamily (p : Σ F, Orders F) :
      (univ : Finset (Fin n)).image (row (encode p)) = p.1.val := by
    ext E
    simp only [mem_image, mem_univ, true_and, hrow]
    constructor
    · rintro ⟨i, rfl⟩
      exact (p.2.1 i).prop
    · intro h
      obtain ⟨i, hi⟩ := p.2.1.surjective ⟨E,h⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have hinj : Function.Injective encode := by
    rintro ⟨F, e, f⟩ ⟨G, e', f'⟩ h
    have hFG : F = G := by
      apply Subtype.ext
      rw [← hfamily ⟨F,e,f⟩, ← hfamily ⟨G,e',f'⟩, h]
    subst G
    have he : e = e' := by
      ext i
      rw [← hrow ⟨F,e,f⟩ i, ← hrow ⟨F,e',f'⟩ i, h]
    subst e'
    have hf : f = f' := by
      funext E
      obtain ⟨i, rfl⟩ := e.surjective E
      ext j
      exact congrFun h (i,j)
    subst f'
    rfl
  have hqual (p : Σ F, Orders F) (a : α) (ha : a ∈ outside) :
      2 ≤ AtomicCounting.frequency (encode p) a := by
    let locate (E : p.1.val.filter (a ∈ ·)) : {i : Fin n × Fin r // encode p i = a} :=
      let E' : p.1.val := ⟨E.val, (mem_filter.mp E.prop).1⟩
      let i := p.2.1.symm E'
      have ha' : a ∈ row (encode p) i := by
        rw [hrow]
        change a ∈ (p.2.1 (p.2.1.symm E')).val
        rw [Equiv.apply_symm_apply]
        exact (mem_filter.mp E.prop).2
      have hj : ∃ j : Fin r, encode p (i,j) = a := by
        simpa only [row, mem_image, mem_univ, true_and] using ha'
      ⟨(i, Classical.choose hj), Classical.choose_spec hj⟩
    have hlocate : Function.Injective locate := by
      intro E G he
      apply Subtype.ext
      have hrow := congrArg (fun i : {i : Fin n × Fin r // encode p i = a} => i.val.1) he
      exact congrArg (fun T : p.1.val => T.val) (p.2.1.symm.injective hrow)
    exact (hOcc p.1.val p.1.prop a ha).trans (by
      have hcard := Nat.card_le_card_of_injective locate hlocate
      rwa [Nat.card_eq_fintype_card (α := ↥(p.1.val.filter (a ∈ ·))), Fintype.card_coe] at hcard)
  let encode' (p : Σ F, Orders F) :
      {w : Fin n × Fin r → α // ∀ a ∈ outside, 2 ≤ AtomicCounting.frequency w a} :=
    ⟨encode p, hqual p⟩
  have h := Nat.card_le_card_of_injective encode' (fun _ _ he => hinj (congrArg Subtype.val he))
  rw [Nat.card_sigma] at h
  simpa only [hOrders, sum_const, card_univ, nsmul_eq_mul, Fintype.card_coe, Nat.cast_id] using h
