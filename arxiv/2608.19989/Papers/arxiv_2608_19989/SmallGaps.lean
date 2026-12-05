module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, "On facet gaps of
   order and chain polytopes", arXiv:2608.19989 (v1), https://arxiv.org/abs/2608.19989v1.
   Original paper copyright (c) 2026 Ghislain Fourier, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19989.DualFacetGap

/-!
# Small Facet Gaps, $X$-Avoiding Posets, and Gap-One Stalk Localization

This module formalizes the star-element classification of finite posets with
$\mathrm{gap}(P) \in \{0, 1, 2\}$, the characterization of $X$-avoiding posets (answering the
gap-zero case and Question 16 equality), and intrinsic stalk localization for posets with
$\mathrm{gap}(P) = 1$ (Sections 3–4 and Remark 2.2 of Ghislain Fourier, *On facet gaps of order
and chain polytopes*, `arXiv:2608.19989v1`), in `namespace Papers.arxiv_2608_19989`.

## Main declarations

- `Papers.arxiv_2608_19989.card_maxChain_eq_of_orderIso`,
  `Papers.arxiv_2608_19989.downMaxChainCount_eq_card_maxChain_of_forall_le`,
  `Papers.arxiv_2608_19989.downMaxChainCount_covBy_sum`: order-isomorphism invariance of
  maximal-chain counts, top-element simplification, and filtered lower-cover sum for $d(x)$.
- `Papers.arxiv_2608_19989.starWeight_eq_one_iff`,
  `Papers.arxiv_2608_19989.starWeight_eq_two_iff`,
  `Papers.arxiv_2608_19989.card_starElements_le_posetFacetGap`,
  `Papers.arxiv_2608_19989.posetFacetGap_eq_zero_iff`,
  `Papers.arxiv_2608_19989.posetFacetGap_eq_one_iff`,
  `Papers.arxiv_2608_19989.posetFacetGap_eq_one_iff_existsUnique`,
  `Papers.arxiv_2608_19989.not_and_gap_two_branches`,
  `Papers.arxiv_2608_19989.posetFacetGap_eq_two_iff`,
  `Papers.arxiv_2608_19989.posetFacetGap_eq_two_iff_xor`,
  `Papers.arxiv_2608_19989.posetFacetGap_eq_two_iff_exists_pair`: classification of
  $\mathrm{gap}(P) \in \{0, 1, 2\}$.
- `Papers.arxiv_2608_19989.exists_isStarElement_iff_containsPosetX`,
  `Papers.arxiv_2608_19989.starElements_eq_empty_iff_not_containsPosetX`,
  `Papers.arxiv_2608_19989.posetFacetGap_eq_zero_iff_not_containsPosetX`,
  `Papers.arxiv_2608_19989.isDualStarElement_iff_isStarElement_orderDual`,
  `Papers.arxiv_2608_19989.dualStarWeight_eq_starWeight_orderDual`,
  `Papers.arxiv_2608_19989.gap_one_stalk_of_singleton`,
  `Papers.arxiv_2608_19989.gap_one_stalk_structure`: $X$-avoiding characterization and linear
  stalk localization for $\mathrm{gap}(P) = 1$.

## Source correspondence

From `main__1_.tex` (`arXiv:2608.19989v1`):
- Corollary 3.1:
  `Papers.arxiv_2608_19989.starWeight_eq_one_iff` through
  `Papers.arxiv_2608_19989.posetFacetGap_eq_two_iff_exists_pair`.
- Remark 2.2 and Sections 3–4:
  `Papers.arxiv_2608_19989.exists_isStarElement_iff_containsPosetX` through
  `Papers.arxiv_2608_19989.gap_one_stalk_structure`.

## Formalization Notes

None. -/

public section

namespace Papers.arxiv_2608_19989

open Order Set Finset

section Helpers

/-- Order-isomorphic partial orders have the same number of finite maximal chains. -/
theorem card_maxChain_eq_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) :
    Nat.card {C : Finset α // IsMaxChain (· ≤ ·) (C : Set α)} =
      Nat.card {C : Finset β // IsMaxChain (· ≤ ·) (C : Set β)} :=
  Nat.card_congr
    { toFun := fun C ↦ ⟨C.1.map e.toEquiv.toEmbedding,
        by simpa [Finset.coe_map] using C.2.image e⟩
      invFun := fun D ↦ ⟨D.1.map e.symm.toEquiv.toEmbedding,
        by simpa [Finset.coe_map] using D.2.image e.symm⟩
      left_inv := fun _ ↦ Subtype.ext (by ext; simp)
      right_inv := fun _ ↦ Subtype.ext (by ext; simp) }

/-- When `t` is the maximum element of a finite poset `Q`, `downMaxChainCount Q t` equals the
total number of maximal chains of `Q`. -/
theorem downMaxChainCount_eq_card_maxChain_of_forall_le {Q : Type*} [PartialOrder Q]
    [Finite Q] {t : Q} (ht : ∀ x : Q, x ≤ t) :
    downMaxChainCount Q t = Nat.card {K : Finset Q // IsMaxChain (· ≤ ·) (K : Set Q)} := by
  rw [downMaxChainCount_eq_card_maxChain_Iic]
  exact card_maxChain_eq_of_orderIso
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, ht x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

/-- Filtered lower-cover recursion: for a non-minimal element `x` of a finite poset `Q`,
`downMaxChainCount Q x` equals the sum of `downMaxChainCount Q q` over `q ∈ univ.filter (· ⋖ x)`.
-/
theorem downMaxChainCount_covBy_sum {Q : Type*} [PartialOrder Q] [Fintype Q]
    [DecidableRel (· ⋖ · : Q → Q → Prop)] {x : Q} (hx : ¬ IsMin x) :
    downMaxChainCount Q x = ∑ q ∈ Finset.univ.filter (· ⋖ x), downMaxChainCount Q q := by
  rw [downMaxChainCount_eq_sum_covBy_of_not_isMin hx, finsum_eq_sum_of_fintype]
  exact Finset.sum_bij (fun (q : {q : Q // q ⋖ x}) _ ↦ q.1)
    (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl

private lemma exists_covBy_le_of_lt {P : Type*} [PartialOrder P] [Finite P] {q x : P}
    (hqx : q < x) : ∃ v : P, q ⋖ v ∧ v ≤ x := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨v, hv, hmin⟩ := (Finset.univ.filter fun w : P ↦ q < w ∧ w ≤ x).exists_minimal
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqx, le_rfl⟩⟩
  rcases (Finset.mem_filter.mp hv).2 with ⟨hqv, hvx⟩
  exact ⟨v, ⟨hqv, fun z hqz hzv ↦ hzv.not_ge <|
    hmin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqz, hzv.le.trans hvx⟩) hzv.le⟩, hvx⟩

end Helpers

/-! ### Part 1: Classification of Small Gaps $\mathrm{gap}(P) \in \{0, 1, 2\}$ -/

section SmallGapWeights

variable {P : Type*} [PartialOrder P] [Finite P]

/-- An element `q` has star weight `1` if and only if `(d(q), r(q)) = (2, 2)`. -/
theorem starWeight_eq_one_iff {q : P} :
    starWeight P q = 1 ↔ downMaxChainCount P q = 2 ∧ upCoverCount P q = 2 := by
  rw [starWeight_def, mul_eq_one]
  have := one_le_downMaxChainCount q
  have := one_le_upCoverCount q
  omega

/-- An element `q` has star weight `2` if and only if `(d(q), r(q))` is `(2, 3)` or `(3, 2)`. -/
theorem starWeight_eq_two_iff {q : P} :
    starWeight P q = 2 ↔
      (downMaxChainCount P q = 2 ∧ upCoverCount P q = 3) ∨
        (downMaxChainCount P q = 3 ∧ upCoverCount P q = 2) := by
  rw [starWeight_def]
  have hd := one_le_downMaxChainCount q
  have hr := one_le_upCoverCount q
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have han : downMaxChainCount P q - 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h; omega
    have hbn : upCoverCount P q - 1 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h; omega
    have hle : downMaxChainCount P q - 1 ≤ 2 :=
      h ▸ Nat.le_mul_of_pos_right (downMaxChainCount P q - 1) (Nat.pos_of_ne_zero hbn)
    rcases (by omega : downMaxChainCount P q = 2 ∨ downMaxChainCount P q = 3) with hd2 | hd3
    · rw [hd2] at h
      simp only [Nat.reduceSub, one_mul] at h
      exact Or.inl ⟨hd2, by omega⟩
    · rw [hd3] at h
      exact Or.inr ⟨hd3, by omega⟩
  · rcases h with ⟨hd2, hr3⟩ | ⟨hd3, hr2⟩ <;> [rw [hd2, hr3]; rw [hd3, hr2]]

end SmallGapWeights

section SmallGapClassification

private lemma posetFacetGap_eq_natCast_sum {P : Type*} [PartialOrder P] [Fintype P] :
    posetFacetGap P = ((∑ q ∈ starElements P, starWeight P q : ℕ) : ℤ) := by
  rw [posetFacetGap_eq_sum_starElements, Nat.cast_sum]

private lemma card_starElements_le_sum {P : Type*} [PartialOrder P] [Fintype P] :
    (starElements P).card ≤ ∑ q ∈ starElements P, starWeight P q := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun q hq ↦ starWeight_pos_iff.mpr (mem_starElements.mp hq)

variable (P : Type*) [PartialOrder P] [Fintype P]

/-- The number of star elements of `P` is bounded above by
`Papers.arxiv_2608_19989.posetFacetGap P`. -/
theorem card_starElements_le_posetFacetGap : ((starElements P).card : ℤ) ≤ posetFacetGap P := by
  rw [posetFacetGap_eq_natCast_sum]
  exact_mod_cast card_starElements_le_sum

/-- `Papers.arxiv_2608_19989.posetFacetGap P = 0` holds if and only if `P` has no star
elements. -/
theorem posetFacetGap_eq_zero_iff : posetFacetGap P = 0 ↔ starElements P = ∅ := by
  rw [posetFacetGap_eq_natCast_sum, Nat.cast_eq_zero, Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦
    (starWeight_pos_iff.mpr (mem_starElements.mp hq)).ne' (h q hq), fun h ↦ by simp [h]⟩

/-- `Papers.arxiv_2608_19989.posetFacetGap P = 1` holds if and only if
`Papers.arxiv_2608_19989.starElements P = {q}` for an element `q` with `d(q) = 2` and
`r(q) = 2`. -/
theorem posetFacetGap_eq_one_iff : posetFacetGap P = 1 ↔
    ∃ q : P, starElements P = {q} ∧ downMaxChainCount P q = 2 ∧ upCoverCount P q = 2 := by
  rw [posetFacetGap_eq_natCast_sum, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Nat.cast_inj]
  refine ⟨fun hsum ↦ ?_, fun ⟨q, hq, hd, hr⟩ ↦ by
    rw [hq, Finset.sum_singleton, starWeight_eq_one_iff.mpr ⟨hd, hr⟩]⟩
  have hle := card_starElements_le_sum (P := P)
  have hne : (starElements P).card ≠ 0 := fun h0 ↦ by
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum
    omega
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (by omega : (starElements P).card = 1)
  rw [hq, Finset.sum_singleton, starWeight_eq_one_iff] at hsum
  exact ⟨q, hq, hsum⟩

/-- Unique-existence form of the gap-one characterization:
`Papers.arxiv_2608_19989.posetFacetGap P = 1` holds if and only if `P` has a unique star
element and every star element has `(d(q), r(q)) = (2, 2)`. -/
theorem posetFacetGap_eq_one_iff_existsUnique : posetFacetGap P = 1 ↔
    (∃! q : P, IsStarElement P q) ∧
      ∀ q ∈ starElements P, downMaxChainCount P q = 2 ∧ upCoverCount P q = 2 := by
  rw [posetFacetGap_eq_one_iff]
  refine ⟨fun ⟨q, hS, hd, hr⟩ ↦ ?_, fun ⟨⟨q, hq, huniq⟩, hall⟩ ↦ ?_⟩
  · have hmem : ∀ x : P, IsStarElement P x ↔ x = q := fun x ↦ by
      rw [← mem_starElements, hS, Finset.mem_singleton]
    exact ⟨⟨q, (hmem q).mpr rfl, fun x hx ↦ (hmem x).mp hx⟩,
      fun x hx ↦ by rw [hS, Finset.mem_singleton] at hx; exact hx ▸ ⟨hd, hr⟩⟩
  · have hS : starElements P = {q} := by
      ext x
      rw [mem_starElements, Finset.mem_singleton]
      exact ⟨huniq x, fun h ↦ h ▸ hq⟩
    exact ⟨q, hS, hall q (hS ▸ Finset.mem_singleton_self q)⟩

/-- The two branches of the gap-two classification are mutually exclusive. -/
theorem not_and_gap_two_branches :
    ¬ (((starElements P).card = 2 ∧
          ∀ q ∈ starElements P, downMaxChainCount P q = 2 ∧ upCoverCount P q = 2) ∧
        (∃ q : P, starElements P = {q} ∧
          ((downMaxChainCount P q = 2 ∧ upCoverCount P q = 3) ∨
            (downMaxChainCount P q = 3 ∧ upCoverCount P q = 2)))) := by
  rintro ⟨⟨hcard, _⟩, ⟨q, hS, _⟩⟩
  rw [hS, Finset.card_singleton] at hcard
  omega

/-- `Papers.arxiv_2608_19989.posetFacetGap P = 2` holds if and only if either `P` has two star
elements both of type `(2, 2)`, or `P` has a single star element of type `(2, 3)` or `(3, 2)`. -/
theorem posetFacetGap_eq_two_iff : posetFacetGap P = 2 ↔
    ((starElements P).card = 2 ∧
      ∀ q ∈ starElements P, downMaxChainCount P q = 2 ∧ upCoverCount P q = 2) ∨
    (∃ q : P, starElements P = {q} ∧
      ((downMaxChainCount P q = 2 ∧ upCoverCount P q = 3) ∨
        (downMaxChainCount P q = 3 ∧ upCoverCount P q = 2))) := by
  rw [posetFacetGap_eq_natCast_sum, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Nat.cast_inj]
  constructor
  · intro hsum
    have hle := card_starElements_le_sum (P := P)
    have hne : (starElements P).card ≠ 0 := fun h0 ↦ by
      rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum
      omega
    rcases (by omega : (starElements P).card = 2 ∨ (starElements P).card = 1) with hc2 | hc1
    · refine Or.inl ⟨hc2, fun q hq ↦ starWeight_eq_one_iff.mp ?_⟩
      have hzero : ∑ x ∈ starElements P, ((starWeight P x : ℤ) - 1) = 0 := by
        rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hsum, Finset.sum_const, hc2]
        norm_num
      have hnonneg : ∀ x ∈ starElements P, (0 : ℤ) ≤ (starWeight P x : ℤ) - 1 := fun x hx ↦ by
        have := starWeight_pos_iff.mpr (mem_starElements.mp hx)
        omega
      have hq1 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero q hq
      omega
    · obtain ⟨q, hS⟩ := Finset.card_eq_one.mp hc1
      rw [hS, Finset.sum_singleton, starWeight_eq_two_iff] at hsum
      exact Or.inr ⟨q, hS, hsum⟩
  · rintro (⟨hc2, hall⟩ | ⟨q, hS, htype⟩)
    · rw [Finset.sum_congr rfl fun q hq ↦ starWeight_eq_one_iff.mpr (hall q hq), Finset.sum_const,
        hc2, smul_eq_mul]
    · rw [hS, Finset.sum_singleton, starWeight_eq_two_iff.mpr htype]

/-- Exclusive-or form of the gap-two classification:
`Papers.arxiv_2608_19989.posetFacetGap P = 2` holds iff exactly one of the two star-element
configurations occurs. -/
theorem posetFacetGap_eq_two_iff_xor : posetFacetGap P = 2 ↔
    Xor ((starElements P).card = 2 ∧
          ∀ q ∈ starElements P, downMaxChainCount P q = 2 ∧ upCoverCount P q = 2)
        (∃ q : P, starElements P = {q} ∧
          ((downMaxChainCount P q = 2 ∧ upCoverCount P q = 3) ∨
            (downMaxChainCount P q = 3 ∧ upCoverCount P q = 2))) := by
  rw [posetFacetGap_eq_two_iff, xor_iff_or_and_not_and]
  exact ⟨fun h ↦ ⟨h, not_and_gap_two_branches P⟩, And.left⟩

/-- Explicit two-element witness form of the gap-two classification without decidable-equality
assumptions on `P`. -/
theorem posetFacetGap_eq_two_iff_exists_pair : posetFacetGap P = 2 ↔
    (∃ q₁ q₂ : P, q₁ ≠ q₂ ∧ (starElements P : Set P) = {q₁, q₂} ∧
      downMaxChainCount P q₁ = 2 ∧ upCoverCount P q₁ = 2 ∧
      downMaxChainCount P q₂ = 2 ∧ upCoverCount P q₂ = 2) ∨
    (∃ q : P, starElements P = {q} ∧
      ((downMaxChainCount P q = 2 ∧ upCoverCount P q = 3) ∨
        (downMaxChainCount P q = 3 ∧ upCoverCount P q = 2))) := by
  classical
  rw [posetFacetGap_eq_two_iff]
  refine or_congr_left ⟨fun ⟨hc2, hall⟩ ↦ ?_, fun ⟨q₁, q₂, hne, hset, h1d, h1r, h2d, h2r⟩ ↦ ?_⟩
  · obtain ⟨q₁, q₂, hne, hS⟩ := Finset.card_eq_two.mp hc2
    have hq₁ := hall q₁ (hS ▸ Finset.mem_insert_self q₁ {q₂})
    have hq₂ := hall q₂ (hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂))
    exact ⟨q₁, q₂, hne, by simp [hS], hq₁.1, hq₁.2, hq₂.1, hq₂.2⟩
  · have hS : starElements P = {q₁, q₂} := Finset.coe_inj.mp (by simpa using hset)
    refine ⟨hS ▸ Finset.card_pair hne, fun q hq ↦ ?_⟩
    rw [hS, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    exacts [⟨h1d, h1r⟩, ⟨h2d, h2r⟩]

end SmallGapClassification

/-! ### Part 2: $X$-Avoiding Posets and Gap-One Stalk Localization -/

section PosetXAndStalk

private lemma exists_posetX_witness_of_isStarElement {P : Type*} [PartialOrder P] [Finite P]
    {q : P} (hq : IsStarElement P q) :
    ∃ a b g h : P, a < q ∧ b < q ∧ q < g ∧ q < h ∧ ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ g ≤ h ∧ ¬ h ≤ g := by
  classical
  have := Fintype.ofFinite P
  rcases isStarElement_iff.mp hq with ⟨hd, hr⟩
  have hnot_ch := two_le_downMaxChainCount_iff.mp hd
  rw [IsChain, Set.Pairwise] at hnot_ch
  push Not at hnot_ch
  obtain ⟨a, haq, b, hbq, _, hab, hba⟩ := hnot_ch
  have hnot_max : ¬ IsMax q := fun hm ↦ by rw [upCoverCount_eq_one_of_isMax hm] at hr; omega
  rw [upCoverCount_eq_card_covBy_of_not_isMax hnot_max, Nat.card_eq_fintype_card] at hr
  obtain ⟨⟨g, hqg⟩, ⟨h, hqh⟩, hgh_ne⟩ :=
    (Fintype.one_lt_card_iff (α := {x : P // q ⋖ x})).mp (by omega)
  have hg_ne_h : g ≠ h := fun heq ↦ hgh_ne (Subtype.ext heq)
  exact ⟨a, b, g, h, haq, hbq, hqg.lt, hqh.lt, hab, hba,
    fun hle ↦ hqh.2 hqg.lt (lt_of_le_of_ne hle hg_ne_h),
    fun hle ↦ hqg.2 hqh.lt (lt_of_le_of_ne hle hg_ne_h.symm)⟩

private lemma exists_isStarElement_ge_of_posetX_at {P : Type*} [PartialOrder P] [Finite P]
    {a b c g₀ h₀ : P} (hac : a < c) (hbc : b < c) (hcg₀ : c < g₀) (hch₀ : c < h₀)
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) (hg₀ : ¬ g₀ ≤ h₀) (hh₀ : ¬ h₀ ≤ g₀) :
    ∃ q : P, c ≤ q ∧ IsStarElement P q := by
  classical
  have := Fintype.ofFinite P
  let S : Finset P := Finset.univ.filter fun s : P ↦
    c ≤ s ∧ ∃ g h : P, s < g ∧ s < h ∧ ¬ g ≤ h ∧ ¬ h ≤ g
  obtain ⟨q, hqS, hqmax⟩ := S.exists_maximal
    ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, g₀, h₀, hcg₀, hch₀, hg₀, hh₀⟩⟩
  rcases (Finset.mem_filter.mp hqS).2 with ⟨hcq, g, h, hqg, hqh, hgh, hhg⟩
  refine ⟨q, hcq, isStarElement_iff.mpr ⟨?_, ?_⟩⟩
  · rw [two_le_downMaxChainCount_iff]
    intro hch
    exact (hch (hac.trans_le hcq) (hbc.trans_le hcq) fun heq ↦ hab heq.le).elim hab hba
  · have := one_le_upCoverCount q
    by_contra hlt2
    rcases upCoverCount_eq_one_iff.mp (by omega : upCoverCount P q = 1) with
      hmax | ⟨u, hqu, huniq⟩
    · exact hqg.not_ge (hmax hqg.le)
    · obtain ⟨v₁, hqv₁, hv₁g⟩ := exists_covBy_le_of_lt hqg
      obtain ⟨v₂, hqv₂, hv₂h⟩ := exists_covBy_le_of_lt hqh
      have hug : u ≤ g := huniq v₁ hqv₁ ▸ hv₁g
      have huh : u ≤ h := huniq v₂ hqv₂ ▸ hv₂h
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcq.trans hqu.le, g, h,
        lt_of_le_of_ne hug fun heq ↦ hgh (heq ▸ huh),
        lt_of_le_of_ne huh fun heq ↦ hhg (heq ▸ hug), hgh, hhg⟩
      exact hqu.lt.not_ge (hqmax huS hqu.le)

/-- A finite poset `P` admits a star element iff `P` contains `Order.PosetX`. -/
theorem exists_isStarElement_iff_containsPosetX {P : Type*} [PartialOrder P] [Finite P] :
    (∃ q : P, IsStarElement P q) ↔ ContainsPosetX P := by
  rw [containsPosetX_iff_exists]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨a, b, c, g, h, hac, hbc, hcg, hch, hab, hba, hgh, hhg⟩ ↦ ?_⟩
  · obtain ⟨a, b, g, h, ha, hb, hg, hh, hab, hba, hgh, hhg⟩ :=
      exists_posetX_witness_of_isStarElement hq
    exact ⟨a, b, q, g, h, ha, hb, hg, hh, hab, hba, hgh, hhg⟩
  · obtain ⟨q, _, hq⟩ := exists_isStarElement_ge_of_posetX_at hac hbc hcg hch hab hba hgh hhg
    exact ⟨q, hq⟩

/-- A finite poset `P` satisfies `Papers.arxiv_2608_19989.starElements P = ∅` iff `P` avoids
`Order.PosetX`. -/
theorem starElements_eq_empty_iff_not_containsPosetX (P : Type*) [PartialOrder P] [Fintype P] :
    starElements P = ∅ ↔ ¬ ContainsPosetX P := by
  rw [← exists_isStarElement_iff_containsPosetX, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_starElements, not_exists]

/-- `Papers.arxiv_2608_19989.posetFacetGap P = 0` holds iff `P` does not contain
`Order.PosetX`. -/
theorem posetFacetGap_eq_zero_iff_not_containsPosetX (P : Type*) [PartialOrder P] [Fintype P] :
    posetFacetGap P = 0 ↔ ¬ ContainsPosetX P := by
  rw [posetFacetGap_eq_zero_iff, starElements_eq_empty_iff_not_containsPosetX]

/-- `q : P` is a dual star element of `P` iff `OrderDual.toDual q` is a star element of `Pᵒᵈ`. -/
theorem isDualStarElement_iff_isStarElement_orderDual {P : Type*} [PartialOrder P]
    {q : P} : IsDualStarElement P q ↔ IsStarElement Pᵒᵈ (OrderDual.toDual q) := by
  rw [isDualStarElement_iff, isStarElement_iff, upMaxChainCount_eq_downMaxChainCount_orderDual,
    downCoverCount_eq_upCoverCount_orderDual]

/-- The dual star weight of `q : P` equals the star weight of `OrderDual.toDual q` in `Pᵒᵈ`. -/
theorem dualStarWeight_eq_starWeight_orderDual {P : Type*} [PartialOrder P] (q : P) :
    dualStarWeight P q = starWeight Pᵒᵈ (OrderDual.toDual q) := by
  rw [dualStarWeight_def, starWeight_def, upMaxChainCount_eq_downMaxChainCount_orderDual,
    downCoverCount_eq_upCoverCount_orderDual]

/-- When `Papers.arxiv_2608_19989.posetFacetGap P = 1`, the unique dual star `q_bot` and unique
star `q_top` satisfy `q_bot ≤ q_top`, `Set.Icc q_bot q_top` is a linear chain, and every lower set
`I : LowerSet P` satisfies `q_top ∈ I ↔ Set.Icc q_bot q_top ⊆ I`. -/
theorem gap_one_stalk_of_singleton {P : Type*} [PartialOrder P] [Fintype P]
    (hgap : posetFacetGap P = 1) {q_bot q_top : P}
    (hbot : dualStarElements P = {q_bot}) (htop : starElements P = {q_top}) :
    q_bot ≤ q_top ∧ IsChain (· ≤ ·) (Set.Icc q_bot q_top) ∧
      ∀ I : LowerSet P, q_top ∈ I ↔ Set.Icc q_bot q_top ⊆ (I : Set P) := by
  obtain ⟨g', h', a', b', hg', hh', ha', hb', hgh', hhg', hab', hba'⟩ :=
    exists_posetX_witness_of_isStarElement <| isDualStarElement_iff_isStarElement_orderDual.mp <|
      mem_dualStarElements.mp (hbot ▸ Finset.mem_singleton_self q_bot)
  obtain ⟨q, hle_q, hq_star⟩ := exists_isStarElement_ge_of_posetX_at
    (a := OrderDual.ofDual a') (b := OrderDual.ofDual b') (c := q_bot)
    (g₀ := OrderDual.ofDual g') (h₀ := OrderDual.ofDual h') ha' hb' hg' hh' hba' hab' hhg' hgh'
  have hle : q_bot ≤ q_top :=
    (Finset.mem_singleton.mp (htop ▸ mem_starElements.mpr hq_star)) ▸ hle_q
  obtain ⟨q_t, hS_t, hd_top, _⟩ := (posetFacetGap_eq_one_iff P).mp hgap
  have hqt : q_t = q_top :=
    Finset.mem_singleton.mp (by rw [← htop, hS_t]; exact Finset.mem_singleton_self q_t)
  rw [hqt] at hd_top
  have hd_bot : 2 ≤ downMaxChainCount P q_bot := two_le_downMaxChainCount_iff.mpr fun hch ↦
    (hch (ha' : OrderDual.ofDual a' < q_bot) (hb' : OrderDual.ofDual b' < q_bot)
      fun heq ↦ hba' heq.le).elim hba' hab'
  have hmul := downMaxChainCount_mul_interval_le hle
  let J := Set.Icc q_bot q_top
  let topJ : J := ⟨q_top, hle, le_rfl⟩
  have hJ_one : downMaxChainCount J topJ = 1 := by
    have := one_le_downMaxChainCount topJ
    have hJ_eq := downMaxChainCount_eq_card_maxChain_of_forall_le
      (Q := Set.Icc q_bot q_top) (t := topJ) fun z ↦ z.2.2
    rw [← hJ_eq, hd_top] at hmul
    nlinarith
  have hIio_ch := downMaxChainCount_eq_one_iff_isChain_Iio.mp hJ_one
  refine ⟨hle, fun x hx y hy hxy ↦ ?_,
    fun I ↦ ⟨fun hqI _ hz ↦ I.lower hz.2 hqI, fun hsub ↦ hsub ⟨hle, le_rfl⟩⟩⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · exact Or.inr hy.2
  · rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
    · exact Or.inl hx_lt.le
    · let ux : J := ⟨x, hx⟩
      let uy : J := ⟨y, hy⟩
      have hux : ux ∈ {p : J | p < topJ} := hx_lt
      have huy : uy ∈ {p : J | p < topJ} := hy_lt
      exact hIio_ch hux huy fun hEq ↦ hxy (congrArg Subtype.val hEq)

/-- Intrinsic gap-one stalk localization: every finite poset `P` with
`Papers.arxiv_2608_19989.posetFacetGap P = 1` possesses a unique dual star `q_bot` and a unique
star `q_top` with `q_bot ≤ q_top`, linear chain interval `Set.Icc q_bot q_top`, and
`q_top ∈ I ↔ Set.Icc q_bot q_top ⊆ I` for all `I : LowerSet P`. -/
theorem gap_one_stalk_structure {P : Type*} [PartialOrder P] [Fintype P]
    (hgap : posetFacetGap P = 1) :
    ∃ q_bot q_top : P, dualStarElements P = {q_bot} ∧ starElements P = {q_top} ∧
      q_bot ≤ q_top ∧ IsChain (· ≤ ·) (Set.Icc q_bot q_top) ∧
      ∀ I : LowerSet P, q_top ∈ I ↔ Set.Icc q_bot q_top ⊆ (I : Set P) := by
  obtain ⟨q_top, htop, _, _⟩ := (posetFacetGap_eq_one_iff P).mp hgap
  obtain ⟨q_d, hdual, _, _⟩ :=
    (posetFacetGap_eq_one_iff Pᵒᵈ).mp ((posetFacetGap_orderDual P).trans hgap)
  let q_bot : P := OrderDual.ofDual q_d
  have hbot : dualStarElements P = {q_bot} := by
    ext x
    rw [mem_dualStarElements, isDualStarElement_iff_isStarElement_orderDual,
      ← mem_starElements, hdual, Finset.mem_singleton, Finset.mem_singleton]
    exact ⟨fun h ↦ congrArg OrderDual.ofDual h, fun h ↦ h ▸ rfl⟩
  obtain ⟨hle, hch, hId⟩ := gap_one_stalk_of_singleton hgap hbot htop
  exact ⟨q_bot, q_top, hbot, htop, hle, hch, hId⟩

end PosetXAndStalk

end Papers.arxiv_2608_19989
