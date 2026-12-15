import Target
import EntropyEstimate

noncomputable def totalCount (d k : ℕ) : ℕ :=
  ({F : Finset (Finset (Fin k)) | DubinPeled.Atomic d Finset.univ F} : Set _).ncard

open Finset

variable {α : Type} [DecidableEq α] {d : ℕ}

theorem AtomicCounting.lower_ambient {V : Finset α} {F : Finset (Finset α)}
    (h : DubinPeled.Atomic d V F) : d + 1 ≤ V.card := by
  induction h with
  | leaf _ hsize => omega
  | @split U V F H _ _ _ hu hv =>
    exact hu.trans (card_le_card subset_union_left)

theorem AtomicCounting.member_data {V : Finset α} {F : Finset (Finset α)}
    (h : DubinPeled.Atomic d V F) {E : Finset α} (he : E ∈ F) :
    E ⊆ V ∧ E.card = d + 1 := by
  induction h with
  | leaf T hsize =>
    obtain rfl := mem_singleton.mp he
    exact ⟨Subset.rfl, hsize⟩
  | @split U V F H _ _ _ hu hv =>
    rcases mem_union.mp he with hF | hH
    · obtain ⟨hEU, hcard⟩ := hu hF
      exact ⟨hEU.trans subset_union_left, hcard⟩
    · obtain ⟨hEV, hcard⟩ := hv hH
      exact ⟨hEV.trans subset_union_right, hcard⟩

theorem AtomicCounting.family_card {V : Finset α} {F : Finset (Finset α)}
    (h : DubinPeled.Atomic d V F) : F.card = V.card - d := by
  induction h with
  | leaf T size =>
    rw [card_singleton]
    omega
  | @split U V F H hl hr hover ihl ihr =>
    have hdisj : Disjoint F H := by
      apply disjoint_left.mpr
      intro E hF hH
      obtain ⟨hEU, hE⟩ := AtomicCounting.member_data hl hF
      obtain ⟨hEV, _⟩ := AtomicCounting.member_data hr hH
      have hsub : E ⊆ U ∩ V := fun _ hx => mem_inter.mpr ⟨hEU hx, hEV hx⟩
      have hle := card_le_card hsub
      omega
    rw [card_union_of_disjoint hdisj, ihl, ihr]
    have hU := AtomicCounting.lower_ambient hl
    have hV := AtomicCounting.lower_ambient hr
    have hUV := card_union_add_card_inter U V
    omega

theorem AtomicCounting.medium_subfamily {V : Finset α} {F : Finset (Finset α)}
    (h : DubinPeled.Atomic d V F) {threshold : ℝ}
    (hbase : (d : ℝ) + 1 ≤ 2 * threshold) (hstart : threshold ≤ (V.card : ℝ)) :
    ∃ S ⊆ V, ∃ H ⊆ F, DubinPeled.Atomic d S H ∧
      threshold ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ 2 * threshold := by
  induction h with
  | leaf V hsize =>
    refine ⟨V, Subset.rfl, {V}, Subset.rfl, .leaf V hsize, hstart, ?_⟩
    rw [hsize, Nat.cast_add, Nat.cast_one]
    exact hbase
  | @split U V F H hU hV hover ihU ihV =>
    by_cases hsmall : ((U ∪ V).card : ℝ) ≤ 2 * threshold
    · exact ⟨U ∪ V, Subset.rfl, F ∪ H, Subset.rfl, .split hU hV hover, hstart, hsmall⟩
    · have hsum : ((U ∪ V).card : ℝ) ≤ (U.card : ℝ) + V.card := by
        exact_mod_cast card_union_le (s := U) (t := V)
      by_cases hu : threshold ≤ (U.card : ℝ)
      · obtain ⟨S, hS, G, hG, hSG, hlo, hhi⟩ := ihU hu
        exact ⟨S, hS.trans subset_union_left, G, hG.trans subset_union_left, hSG, hlo, hhi⟩
      · have hv : threshold ≤ (V.card : ℝ) := by linarith
        obtain ⟨S, hS, G, hG, hSG, hlo, hhi⟩ := ihV hv
        exact ⟨S, hS.trans subset_union_right, G, hG.trans subset_union_right, hSG, hlo, hhi⟩

theorem AtomicCounting.remainder_card {V S : Finset α} {F H : Finset (Finset α)}
    (hF : DubinPeled.Atomic d V F) (hH : DubinPeled.Atomic d S H) (hsub : H ⊆ F) :
    (F \ H).card = V.card - S.card := by
  rw [card_sdiff_of_subset hsub, AtomicCounting.family_card hF, AtomicCounting.family_card hH]
  have hS := AtomicCounting.lower_ambient hH
  omega

open Finset

variable {α γ : Type} [DecidableEq α] [DecidableEq γ]

omit [DecidableEq α] [DecidableEq γ] in
theorem AtomicCounting.map_finset_preimage (e : γ ↪ α) {V : Finset α}
    (hV : (V : Set α) ⊆ Set.range e) : (V.preimage e e.injective.injOn).map e = V := by
  ext x
  constructor
  · intro hx
    rcases mem_map.mp hx with ⟨y, hy, rfl⟩
    exact mem_preimage.mp hy
  · intro hx
    obtain ⟨y, rfl⟩ := hV hx
    exact mem_map.mpr ⟨y, mem_preimage.mpr hx, rfl⟩

theorem AtomicCounting.preimage {d : ℕ} {V : Finset α} {F : Finset (Finset α)}
    (h : DubinPeled.Atomic d V F) (e : γ ↪ α)
    (hV : (V : Set α) ⊆ Set.range e) :
    ∃ G : Finset (Finset γ), DubinPeled.Atomic d (V.preimage e e.injective.injOn) G ∧
      G.map (Finset.mapEmbedding e).toEmbedding = F := by
  induction h with
  | leaf V hsize =>
    have hmap := AtomicCounting.map_finset_preimage e hV
    have hcard : (V.preimage e e.injective.injOn).card = d + 1 := by
      rw [← card_map e, hmap, hsize]
    refine ⟨{_}, .leaf _ hcard, ?_⟩
    rw [map_singleton]
    exact congrArg (fun T : Finset α => ({T} : Finset (Finset α))) hmap
  | @split U V F H hU hR hover ihU ihV =>
    have hUr : (U : Set α) ⊆ Set.range e := fun _ hx => hV (mem_union_left V hx)
    have hVr : (V : Set α) ⊆ Set.range e := fun _ hx => hV (mem_union_right U hx)
    obtain ⟨G, hG, hmapG⟩ := ihU hUr
    obtain ⟨J, hJ, hmapJ⟩ := ihV hVr
    have hPr := AtomicCounting.map_finset_preimage e
      (V := U ∩ V) (fun _ hx => hUr (mem_inter.mp hx).1)
    have hI : (U.preimage e e.injective.injOn ∩ V.preimage e e.injective.injOn).card = d := by
      rw [← preimage_inter, ← card_map e, hPr]
      exact hover
    refine ⟨G ∪ J, ?_, by rw [map_union, hmapG, hmapJ]⟩
    rw [preimage_union]
    exact .split hG hJ hI

noncomputable def AtomicCounting.families (d : ℕ) (S : Finset α) :
    Finset (Finset (Finset α)) :=
  by
    classical
    exact (S.powerset.powerset).filter (fun F => DubinPeled.Atomic d S F)

theorem AtomicCounting.mem_families {d : ℕ} {S : Finset α} {F : Finset (Finset α)} :
    F ∈ AtomicCounting.families d S ↔ DubinPeled.Atomic d S F := by
  classical
  unfold AtomicCounting.families
  rw [mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨mem_powerset.mpr ?_, h⟩⟩
  exact fun _ hE => mem_powerset.mpr (AtomicCounting.member_data h hE).1

theorem AtomicCounting.card_families_univ (d k : ℕ) :
    (AtomicCounting.families d (univ : Finset (Fin k))).card = totalCount d k := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext F
  exact AtomicCounting.mem_families

theorem AtomicCounting.card_families_le (d : ℕ) (S : Finset α) :
    (AtomicCounting.families d S).card ≤ totalCount d S.card := by
  classical
  let f : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let e : Fin S.card ↪ α := f.toEmbedding.trans (Function.Embedding.subtype _)
  have hS : (S : Set α) ⊆ Set.range e := fun x hx =>
    ⟨f.symm ⟨x, hx⟩, by simp [e]⟩
  have hfull : S.preimage e e.injective.injOn = univ := by
    ext x
    simp [e]
  rw [← AtomicCounting.card_families_univ]
  let g := (Finset.mapEmbedding e).toEmbedding
  apply card_le_card_of_surjOn (fun F : Finset (Finset (Fin S.card)) => F.map g)
  intro F hF
  obtain ⟨G, hG, hmap⟩ := AtomicCounting.preimage (AtomicCounting.mem_families.mp hF) e hS
  rw [hfull] at hG
  exact ⟨G, AtomicCounting.mem_families.mpr hG, hmap⟩

theorem AtomicCounting.recurrence (d k : ℕ) (b : ℝ)
    (hb : 0 < b) (hb2 : b < 1/2) (hbase : (d : ℝ) + 1 ≤ 2 * (b * k)) :
    totalCount d k ≤
      ∑ s ∈ (range k).filter (fun s : ℕ => b * (k : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * (b * k)),
        k.choose s * totalCount d s * (k.choose (d + 1)).choose (k - s) := by
  classical
  let V : Finset (Fin k) := univ
  let sizes := (range k).filter (fun s : ℕ => b * (k : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * (b * k))
  let countRemainder := fun s => (k.choose (d + 1)).choose (k - s)
  let remainder := fun s => (V.powersetCard (d+1)).powersetCard (k - s)
  let choices := fun S : Finset (Fin k) =>
    (AtomicCounting.families d S ×ˢ remainder S.card).image (fun p => p.1 ∪ p.2)
  have hcardV : V.card = k := by simp [V]
  have hchoices (S : Finset (Fin k)) : (choices S).card ≤ totalCount d S.card * countRemainder S.card := by
    apply card_image_le.trans
    rw [card_product, card_powersetCard, card_powersetCard, hcardV]
    exact Nat.mul_le_mul_right _ (AtomicCounting.card_families_le d S)
  have hcover : AtomicCounting.families d V ⊆ sizes.biUnion
      (fun s => (V.powersetCard s).biUnion choices) := by
    intro F hF
    have hA := AtomicCounting.mem_families.mp hF
    have hstart : b * k ≤ (V.card : ℝ) := by rw [hcardV]; nlinarith
    obtain ⟨S, hS, G, hG, hA', hlow, hhigh⟩ :=
      AtomicCounting.medium_subfamily hA hbase hstart
    have hk : 0 < (k : ℝ) := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos hb.le h
      linarith [Nat.cast_nonneg (α := ℝ) d]
    have hstrict : 2 * (b * (k : ℝ)) < (k : ℝ) := by
      nlinarith [mul_pos (show 0 < 1-2*b by linarith) hk]
    have hslt : S.card < k := by exact_mod_cast hhigh.trans_lt hstrict
    apply mem_biUnion.mpr
    refine ⟨S.card, mem_filter.mpr ⟨mem_range.mpr hslt, hlow, hhigh⟩, ?_⟩
    apply mem_biUnion.mpr
    refine ⟨S, mem_powersetCard.mpr ⟨hS, rfl⟩, mem_image.mpr ?_⟩
    refine ⟨(G, F \ G), mem_product.mpr ⟨AtomicCounting.mem_families.mpr hA', ?_⟩, ?_⟩
    · apply mem_powersetCard.mpr
      refine ⟨fun E he => ?_, ?_⟩
      · exact mem_powersetCard.mpr (AtomicCounting.member_data hA (mem_sdiff.mp he).1)
      · rw [AtomicCounting.remainder_card hA hA' hG, hcardV]
    · exact union_sdiff_of_subset hG
  rw [← AtomicCounting.card_families_univ]
  change (AtomicCounting.families d V).card ≤ _
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ ∑ s ∈ sizes, ((V.powersetCard s).biUnion choices).card := card_biUnion_le
    _ ≤ ∑ s ∈ sizes, ∑ S ∈ V.powersetCard s, (choices S).card :=
      sum_le_sum (fun _ _ => card_biUnion_le)
    _ ≤ ∑ s ∈ sizes, k.choose s * totalCount d s * countRemainder s := by
      refine sum_le_sum fun s _ => ?_
      calc
        _ ≤ ∑ S ∈ V.powersetCard s, totalCount d s * countRemainder s :=
          sum_le_sum (fun S hS => by simpa only [(mem_powersetCard.mp hS).2] using hchoices S)
        _ = _ := by simp [card_powersetCard, hcardV, Nat.mul_assoc]

open Real

theorem AtomicCounting.correction_derivative (d : ℕ) {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    HasDerivAt (correction d)
      ((((d : ℝ) - 1) * log u + ((d : ℝ) + 1) * (1-u)) / (1-u)^2) u := by
  have hne : 1 - u ≠ 0 := by linarith
  have hf := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  have hlog := hasDerivAt_log hu.ne'
  have hlog' := hf.log hne
  have hq := ((hasDerivAt_id u).const_mul ((d : ℝ) - 1)).div hf hne
  have h := (hq.mul hlog).sub (hlog'.const_mul 2)
  convert h using 1
  · funext x
    rfl
  · simp only [Pi.div_apply, Pi.sub_apply, id_eq, zero_sub]
    field_simp [hne, hu.ne']
    ring

theorem AtomicCounting.deriv_numerator_nonneg (d : ℕ) (hd : 1 ≤ d)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1)
    (h : 0 ≤ ((d : ℝ) - 1) * log x + ((d : ℝ) + 1) * (1-x)) :
    0 ≤ ((d : ℝ) - 1) * log y + ((d : ℝ) + 1) * (1-y) := by
  let a := (1-y)/(1-x)
  let b := (y-x)/(1-x)
  have hden : 0 < 1-x := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxy) hden.le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
  have hcomb : a * x + b * 1 = y := by dsimp [a,b]; field_simp; ring
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (show x ∈ Set.Ioi (0 : ℝ) from hx) (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) ha hb hab
  simp only [smul_eq_mul, hcomb, log_one, mul_zero, add_zero] at hlog
  have hdR : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have hleft := mul_le_mul_of_nonneg_left hlog hdR
  have hscale : a * (1-x) = 1-y := div_mul_cancel₀ _ hden.ne'
  have hscale' : ((d : ℝ) + 1) * (1-y) =
      a * (((d : ℝ) + 1) * (1-x)) := by rw [← hscale]; ring
  rw [hscale']
  nlinarith [mul_nonneg ha h]

theorem AtomicCounting.correction_le_eta (d : ℕ) (hd : 1 ≤ d)
    {b u : ℝ} (hb : 0 < b) (hb2 : b < 1/2) (hlo : b ≤ u) (hhi : u ≤ 2*b) :
    correction d u ≤ etaBound d b := by
  have hu : 0 < u := hb.trans_le hlo
  have htop : 2*b < 1 := by linarith
  let g := fun x : ℝ => ((d : ℝ)-1) * log x + ((d : ℝ)+1) * (1-x)
  unfold etaBound
  by_cases hs : 0 ≤ g u
  · have hsub : Set.Icc u (2*b) ⊆ Set.Ioo 0 1 := fun x hx =>
      ⟨hu.trans_le hx.1, hx.2.trans_lt htop⟩
    have hderiv (x) (hx : x ∈ Set.Icc u (2*b)) :=
      AtomicCounting.correction_derivative d (hsub hx).1 (hsub hx).2
    have hmono : MonotoneOn (correction d) (Set.Icc u (2*b)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxu : x ∈ Set.Icc u (2*b) := interior_subset hx
        rw [(hderiv x hxu).deriv]
        exact div_nonneg (AtomicCounting.deriv_numerator_nonneg d hd hu hxu.1
          (hsub hxu).2 hs) (sq_nonneg _)
    exact (hmono ⟨le_rfl, hhi⟩ ⟨hhi, le_rfl⟩ hhi).trans (le_max_right _ _)
  · have hsub : Set.Icc b u ⊆ Set.Ioo 0 1 := fun x hx =>
      ⟨hb.trans_le hx.1, (hx.2.trans hhi).trans_lt htop⟩
    have hderiv (x) (hx : x ∈ Set.Icc b u) :=
      AtomicCounting.correction_derivative d (hsub hx).1 (hsub hx).2
    have hanti : AntitoneOn (correction d) (Set.Icc b u) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxu : x ∈ Set.Icc b u := interior_subset hx
        rw [(hderiv x hxu).deriv]
        refine div_nonpos_of_nonpos_of_nonneg (le_of_not_ge ?_) (sq_nonneg _)
        exact fun hg => hs (AtomicCounting.deriv_numerator_nonneg d hd (hsub hxu).1
          hxu.2 (hhi.trans_lt htop) hg)
    exact (hanti ⟨le_rfl, hlo⟩ ⟨hlo, le_rfl⟩ hlo).trans (le_max_left _ _)

open Finset Real

theorem AtomicCounting.factorial_lower (n : ℕ) :
    exp ((n : ℝ) * log n - n) ≤ (n.factorial : ℝ) := by
  rw [← exp_log (show (0 : ℝ) < n.factorial by positivity), exp_le_exp,
    ← sum_log_eq_log_factorial]
  exact le_sum_log_nat n

theorem AtomicCounting.choose_remainder_bound {k s : ℕ} (hs : 0 < s) (hsk : s < k) (d : ℕ) :
    ((k.choose (d+1)).choose (k-s) : ℝ) ≤
      exp ((k-s : ℕ) * ((d : ℝ)*log k + 1 - log (Nat.factorial (d+1)) - log (1-(s : ℝ)/k))) := by
  let n := k-s
  let m := k.choose (d+1)
  let f : ℝ := Nat.factorial (d+1)
  let u := (s : ℝ)/k
  have hk : 0 < (k : ℝ) := by exact_mod_cast hs.trans hsk
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hsk
  have hf : 0 < f := by dsimp [f]; positivity
  have hv : 0 < 1-u := sub_pos.mpr ((div_lt_one hk).mpr (by exact_mod_cast hsk))
  have hn' : (n : ℝ) = (k : ℝ) * (1-u) := by
    dsimp [n,u]
    rw [Nat.cast_sub hsk.le]
    field_simp
  have hlogn : log n = log k + log (1-u) := by rw [hn', log_mul hk.ne' hv.ne']
  have hm : (m : ℝ) ≤ exp (((d : ℝ)+1)*log k - log f) := by
    calc
      _ ≤ (k : ℝ)^(d+1) / f := Nat.choose_le_pow_div (d+1) k
      _ = _ := by
        rw [exp_sub, exp_log hf, ← Nat.cast_succ,
          exp_nat_mul, exp_log hk]
  change (m.choose n : ℝ) ≤ exp ((n : ℝ) * ((d : ℝ)*log k + 1 - log f - log (1-u)))
  calc
    _ ≤ (m : ℝ)^n / (n.factorial : ℝ) := Nat.choose_le_pow_div n m
    _ ≤ exp (((d : ℝ)+1)*log k - log f)^n / exp ((n : ℝ)*log n - n) := by
      gcongr
      · exact AtomicCounting.factorial_lower n
    _ = _ := by
      rw [← exp_nat_mul, ← exp_sub, hlogn]
      congr 1
      ring

theorem AtomicCounting.combine_rates {k s : ℕ} (hs : 0 < s) (hsk : s < k) (d : ℕ) (c : ℝ) :
    let u := (s : ℝ)/k
    let n := (↑(k-s) : ℝ)
    (d : ℝ)*s*log s + c*s + k*entropyTerm u +
        n*((d : ℝ)*log k + 1 - log (Nat.factorial (d+1)) - log (1-u)) =
      (d : ℝ)*k*log k + c*k + n*(1-log (Nat.factorial (d+1)) + correction d u - c) := by
  dsimp only
  let u := (s : ℝ)/k
  let n := (↑(k-s) : ℝ)
  change (d : ℝ)*s*log s + c*s + k*entropyTerm u +
        n*((d : ℝ)*log k + 1 - log (Nat.factorial (d+1)) - log (1-u)) =
      (d : ℝ)*k*log k + c*k + n*(1-log (Nat.factorial (d+1)) + correction d u - c)
  have hk : 0 < (k : ℝ) := by exact_mod_cast hs.trans hsk
  have hu : 0 < u := div_pos (by exact_mod_cast hs) hk
  have hu1 : u < 1 := (div_lt_one hk).mpr (by exact_mod_cast hsk)
  have hsum : n + (s : ℝ) = k := by dsimp [n]; rw [Nat.cast_sub hsk.le]; ring
  have hs' : (k : ℝ)*u = s := by dsimp [u]; field_simp
  have hn' : (k : ℝ)*(1-u) = n := by linarith
  have hsu : (s : ℝ) = (k : ℝ)*u := hs'.symm
  have hlogs : log s = log k + log u := by
    rw [hsu, log_mul hk.ne' hu.ne']
  have hentropy : (k : ℝ)*entropyTerm u = -(s : ℝ)*log u - n*log (1-u) := by
    unfold entropyTerm
    linear_combination -(log u)*hs' - (log (1-u))*hn'
  have hcorrection : n*correction d u = ((d : ℝ)-1)*s*log u - 2*n*log (1-u) := by
    unfold correction
    have hquot : n * u / (1-u) = (s : ℝ) := by
      rw [← hn', mul_right_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr (ne_of_gt hu1))]
      exact hs'
    calc
      _ = ((d : ℝ)-1) * (n*u/(1-u)) * log u - 2*n*log (1-u) := by ring
      _ = _ := by rw [hquot]
  rw [hlogs, hentropy]
  linear_combination ((d : ℝ)*log k + c)*hsum - hcorrection

open Finset Real

theorem AtomicCounting.exp_scale_eventually (a M : ℝ) (ha : 0 < a) :
    ∃ N : ℕ, ∀ k ≥ N, M * (k : ℝ) ≤ exp (a*k) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2*M/a^2)
  refine ⟨N, fun k hk => ?_⟩
  have hkR : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hmain := (div_le_iff₀ (sq_pos_of_pos ha)).mp (hN.trans hkR)
  have hquad := Real.pow_div_factorial_le_exp (x := a*k) (by positivity) 2
  norm_num [Nat.factorial] at hquad
  have hmul := mul_nonneg (sub_nonneg.mpr hmain) (Nat.cast_nonneg (α := ℝ) k)
  nlinarith

theorem AtomicCounting.term_bound (d : ℕ) (hd : 1 ≤ d) {k s : ℕ}
    (hs : 0 < s) (hsk : s < k) {b c M : ℝ} (hb : 0 < b) (hb2 : b < 1/2)
    (hlo : b * (k : ℝ) ≤ s) (hhi : (s : ℝ) ≤ 2 * (b*k))
    (hM : 0 ≤ M)
    (hind : (totalCount d s : ℝ) ≤ M * exp ((d : ℝ)*s*log s + c*s)) :
    ((k.choose s * totalCount d s * (k.choose (d+1)).choose (k-s) : ℕ) : ℝ) ≤
      M * exp ((d : ℝ)*k*log k + c*k +
        ((k-s : ℕ) : ℝ)*(1-log (Nat.factorial (d+1)) + etaBound d b - c)) := by
  let u := (s : ℝ)/k
  let n : ℝ := ↑(k-s : ℕ)
  have hk : 0 < (k : ℝ) := by exact_mod_cast hs.trans hsk
  have hlu : b ≤ u := (le_div_iff₀ hk).2 hlo
  have huu : u ≤ 2*b := (div_le_iff₀ hk).2 (by nlinarith)
  have heta := AtomicCounting.correction_le_eta d hd hb hb2 hlu huu
  have hchoose := choose_le_exp_entropy hs hsk
  have hrest := AtomicCounting.choose_remainder_bound hs hsk d
  push_cast
  calc
    _ ≤ exp ((k : ℝ)*entropyTerm u) * (M * exp ((d : ℝ)*s*log s + c*s)) *
        exp (n*((d : ℝ)*log k + 1 - log (Nat.factorial (d+1)) - log (1-u))) := by
      gcongr
    _ = M * exp ((d : ℝ)*k*log k + c*k +
        n*(1-log (Nat.factorial (d+1)) + correction d u - c)) := by
      rw [mul_left_comm (exp _) M, mul_assoc M, ← exp_add, ← exp_add]
      congr 2
      have heq := AtomicCounting.combine_rates hs hsk d c
      dsimp only at heq
      linear_combination heq
    _ ≤ _ := by
      gcongr

theorem AtomicCounting.total_growth :
    ∀ (d : ℕ), 2 ≤ d → ∀ (b : ℝ), 0 < b → b < 1/2 →
      ∀ (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
        (totalCount d k : ℝ) ≤ (k : ℝ)^(d*k) *
          Real.exp ((1 - Real.log (Nat.factorial (d+1)) + etaBound d b + ε)*k) := by
  intro d hd b hb hb2 ε hε
  let L : ℝ := 1 - log (Nat.factorial (d+1)) + etaBound d b
  let c := L + ε/2
  let δ := (1-2*b)*(ε/2)
  have hd1 : 1 ≤ d := by omega
  have hbpos : 0 < 2*b := by positivity
  have hδ : 0 < δ := mul_pos (by linarith) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (((d : ℝ)+1)/(2*b))
  obtain ⟨N₂, hN₂⟩ := AtomicCounting.exp_scale_eventually δ 1 hδ
  let N := max N₁ N₂
  let B := fun k : ℕ => exp ((d : ℝ)*k*log k + c*k)
  let M := 1 + ∑ i ∈ range N, (totalCount d i : ℝ) / B i
  have hB (k : ℕ) : 0 < B k := exp_pos _
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  have hbound (k : ℕ) : (totalCount d k : ℝ) ≤ M * B k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hkN : k < N
      · apply (div_le_iff₀ (hB k)).mp
        have hsum := single_le_sum (f := fun i => (totalCount d i : ℝ)/B i)
          (fun i _ => by positivity) (mem_range.mpr hkN)
        dsimp [M]
        linarith
      · have hkN' : N ≤ k := le_of_not_gt hkN
        have hk1 : (N₁ : ℝ) ≤ k := by exact_mod_cast (le_max_left N₁ N₂).trans hkN'
        have hk2 := hN₂ k ((le_max_right N₁ N₂).trans hkN')
        have hbase : (d : ℝ) + 1 ≤ 2 * (b*k) := by
          have hh := (div_le_iff₀ hbpos).mp (hN₁.trans hk1)
          linarith
        have hk : 0 < (k : ℝ) := by
          by_contra! h
          linarith [mul_nonpos_of_nonneg_of_nonpos hb.le h, Nat.cast_nonneg (α := ℝ) d]
        let sizes := (range k).filter (fun s : ℕ => b*(k : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2*(b*k))
        let U := M * exp ((d : ℝ)*k*log k+c*k-δ*k)
        have hterm (s : ℕ) (hs : s ∈ sizes) :
            ((k.choose s * totalCount d s * (k.choose (d+1)).choose (k-s) : ℕ) : ℝ) ≤ U := by
          obtain ⟨hrange, hlo, hhi⟩ := mem_filter.mp hs
          have hsk := mem_range.mp hrange
          have hspos : 0 < s := by
            exact_mod_cast (mul_pos hb hk).trans_le hlo
          apply (AtomicCounting.term_bound d hd1 hspos hsk hb hb2 hlo hhi hM (ih s hsk)).trans
          dsimp [U]
          gcongr
          change (d : ℝ)*k*log k+c*k+((k-s : ℕ) : ℝ)*(L-c) ≤
            (d : ℝ)*k*log k+c*k-δ*k
          have hn : (1-2*b)*(k : ℝ) ≤ ((k-s : ℕ) : ℝ) := by
            rw [Nat.cast_sub hsk.le]
            linarith
          have hmul := mul_le_mul_of_nonneg_right hn (show 0 ≤ ε/2 by positivity)
          dsimp [c, δ]
          nlinarith
        have hrec := AtomicCounting.recurrence d k b hb hb2 hbase
        have hrecR : (totalCount d k : ℝ) ≤
            (↑(∑ s ∈ sizes, k.choose s * totalCount d s * (k.choose (d+1)).choose (k-s)) : ℝ) := by
          exact_mod_cast hrec
        rw [Nat.cast_sum] at hrecR
        have hcard : (sizes.card : ℝ) ≤ k := by
          exact_mod_cast ((card_filter_le _ _).trans (by simp : (range k).card ≤ k))
        have hU : 0 ≤ U := mul_nonneg hM (exp_nonneg _)
        calc
          _ ≤ _ := hrecR
          _ ≤ ∑ _ ∈ sizes, U := sum_le_sum hterm
          _ = (sizes.card : ℝ) * U := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (k : ℝ)*U := mul_le_mul_of_nonneg_right hcard hU
          _ ≤ M * B k := by
            dsimp [U, B]
            rw [one_mul] at hk2
            calc
              _ ≤ exp (δ*k) * (M * exp ((d : ℝ)*k*log k+c*k-δ*k)) := by gcongr
              _ = _ := by rw [mul_left_comm, mul_assoc, ← exp_add]; ring_nf
  obtain ⟨N₃, hN₃⟩ := AtomicCounting.exp_scale_eventually (ε/2) M (by positivity)
  refine ⟨max 1 N₃, fun k hk => ?_⟩
  have hk1 := (le_max_left 1 N₃).trans hk
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hMexp : M ≤ exp (ε/2*k) := by
    have hmul : M ≤ M*(k : ℝ) := le_mul_of_one_le_right hM (by exact_mod_cast hk1)
    exact hmul.trans (hN₃ k ((le_max_right 1 N₃).trans hk))
  apply (hbound k).trans
  change M * B k ≤ (k : ℝ)^(d*k) * exp ((L+ε)*k)
  calc
    _ ≤ exp (ε/2*k) * B k := by gcongr
    _ = _ := by
      dsimp [B, c]
      have hpow : (k : ℝ)^(d*k) = exp ((d : ℝ)*k*log k) := by
        rw [← Nat.cast_mul, exp_nat_mul, exp_log hkR]
      rw [hpow, ← exp_add, ← exp_add]
      congr 1
      ring
