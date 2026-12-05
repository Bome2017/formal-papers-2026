module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Karthik, Peter J. Cameron, Krishnan
   Paramasivam, "On modular balanced partition designs", arXiv:2607.18087,
   https://arxiv.org/abs/2607.18087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18087.Defs
public import Papers.arxiv_2607_18087.SMRConstructionDiv4

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Constructions of Modular Balanced Partition Designs via Subgroup Magic Rectangles

This module formalizes Section 4 of S. Karthik, P. J. Cameron, and K. Paramasivam, *On modular
balanced partition designs* (`arXiv:2607.18087`), building on the `4 ∣ n` square construction in
`Papers.arxiv_2607_18087.SMRConstructionDiv4`.

## Main declarations

- `Papers.arxiv_2607_18087.IsZModMBPD.toSMR`, `Papers.arxiv_2607_18087.IsZModMBPD.ofSMR`,
  `Papers.arxiv_2607_18087.exists_isZModMBPD_iff_exists_isSubgroupMagicRectangle`:
  Lemma 4.1, establishing the equivalence between `(ν, κ, λ)`-MBPDs over
  `ZMod ν` (`ν = κ * λ`) and `κ × λ` subgroup magic rectangles over `ZMod ν`.
- `Papers.arxiv_2607_18087.oddZModMBPD`, `Papers.arxiv_2607_18087.exists_isZModMBPD_of_odd`:
  Theorem 4.2, existence of `(ν, κ, λ)`-MBPDs over `ZMod ν` for odd `ν`.
- `Papers.arxiv_2607_18087.karthikFourMBPD`,
  `Papers.arxiv_2607_18087.exists_isZModMBPD_sq_of_four_dvd`,
  `Papers.arxiv_2607_18087.example44_isZModMBPD`: MBPD corollaries of Theorem 4.3 and
  Example 4.4 (`4 ∣ n → 0 < n`).
- `Papers.arxiv_2607_18087.uniformLiftGrid`, `Papers.arxiv_2607_18087.rowPairedLiftGrid`,
  `Papers.arxiv_2607_18087.isSubgroupMagicRectangle_uniformLiftGrid`,
  `Papers.arxiv_2607_18087.isSubgroupMagicRectangle_karthikLiftGrid`,
  `Papers.arxiv_2607_18087.example46Grid`,
  `Papers.arxiv_2607_18087.erratum_ex46_printed_cell_fails`,
  `Papers.arxiv_2607_18087.example46_isZModMBPD`,
  `Papers.arxiv_2607_18087.exists_isZModMBPD_mul_sq_of_four_dvd_of_odd`:
  Lemma 4.5, Example 4.6, and Theorem 4.7 (uniform `m^2 J` lift when
  `Nat.Coprime m k`, row-paired lift in full generality `4 ∣ m → 0 < m → Odd k`, and errata
  witnesses for `m^2 I`, `(m, k) = (12, 3)`, and printed cell `(7, 24)`).
- `Papers.arxiv_2607_18087.crtZModGrid`, `Papers.arxiv_2607_18087.isZModMBPD_crtZMod_iff`,
  `Papers.arxiv_2607_18087.crtMBPD`,
  `Papers.arxiv_2607_18087.not_exists_isZModMBPD_six_two_three`,
  `Papers.arxiv_2607_18087.not_isZModMBPD_crt_three_four`: Theorem 4.8 and sharp parity repair
  (`Odd κ ∧ Odd lam`) with concrete `(2, 3)` and `(3, 4)` counterexamples.

## Source correspondence

- `main.tex` (`arXiv:2607.18087`, Section 4):
  - Lemma 4.1 (`\label{lemmamain}`, lines 520–598): `IsZModMBPD.toSMR`, `IsZModMBPD.ofSMR`,
    `exists_isZModMBPD_iff_exists_isSubgroupMagicRectangle`.
  - Theorem 4.2 (`\label{thmfre}`, lines 600–605): `oddZModMBPD`, `exists_isZModMBPD_of_odd`.
  - Theorem 4.3 (`\label{thmkar}`, lines 606–825) and Example 4.4 (`\label{ex}`, lines 826–986):
    `karthikFourMBPD`, `exists_isZModMBPD_sq_of_four_dvd`, `example44_isZModMBPD`.
  - Lemma 4.5 (`\label{karlem}`, lines 988–1080), Example 4.6 (lines 1081–1131), and Theorem 4.7
    (lines 1132–1137): `isSubgroupMagicRectangle_uniformLiftGrid`,
    `isSubgroupMagicRectangle_karthikLiftGrid`, `erratum_ex46_printed_cell_fails`,
    `example46_isZModMBPD`, `exists_isZModMBPD_mul_sq_of_four_dvd_of_odd`.
  - Theorem 4.8 (lines 1138–1171): `isZModMBPD_crtZMod_iff`, `crtMBPD`,
    `not_exists_isZModMBPD_six_two_three`, `not_isZModMBPD_crt_three_four`.

## Formalization Notes

- Lemma 4.5 (`main.tex` line 1004) & Figure 5 brace labels (`L1126–1127`): write `m^2 I + A_{i-1}`
  (`64 I + A_i`) using `I` rather than the all-ones matrix `J` applied entrywise in Example 4.6
  (`main.tex` lines 1091–1098); `m^2 I` repeats entries (`proseIdentityLiftGrid_not_injective`).
- Lemma 4.5 (`main.tex` lines 1019–1079): the uniform `m^2 J` lift covers all `k * m` elements of
  `⟨m⟩` in `ZMod (k * m^2)` if and only if `Nat.Coprime m k` (for `(m, k) = (12, 3)`, `12^3 ≡ 0`
  mod `432`, collapsing column sums: `not_exists_smr_uniformLiftGrid_twelve_three`). The theorem
  statement remains valid for all `4 ∣ m` and `Odd k` via the row-paired lift `rowPairedLiftGrid`.
- Example 4.6 (`main.tex` line 1097): cell `(7, 24)` (`(6, 23)` 0-indexed) prints `176` instead
  of `58 + 128 = 186`, duplicating `(0, 21) = 176` (`erratum_ex46_printed_cell_fails`); `186`
  matches `64 J + A_2`, row sum `72`, and column sum `80`.
- Theorem 4.8 (`main.tex` lines 1138–1171): the Chinese remainder map `φ(s, t) = s λ + t κ`
  produces an MBPD if and only if both `κ` and `λ` are odd (`isZModMBPD_crtZMod_iff`); when `κ` or
  `λ` is even (such as `(2, 3)` or `(3, 4)`), the block-sum sets fail
  (`not_isZModMBPD_crt_two_three`, `not_isZModMBPD_crt_three_four`), and the proof's congruence
  `λ^2 i ≡ i λ (mod κλ)` holds as an equality of sets rather than pointwise when `λ ≢ 1 (mod κ)`.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2607_18087

/-! ### Lemma 4.1: Equivalence of Modular MBPDs and Subgroup Magic Rectangles -/

/-- Row-block family `𝒜` extracted from a `κ × λ` array `S` over `ZMod ν`. -/
@[expose] def rowBlocksOfGrid {ν κ lam : ℕ} (S : Fin κ → Fin lam → ZMod ν) :
    Finset (Finset (ZMod ν)) :=
  Finset.univ.image fun i : Fin κ ↦ Finset.univ.image fun j : Fin lam ↦ S i j

/-- Definitional unfolding of `rowBlocksOfGrid`. -/
lemma rowBlocksOfGrid_def {ν κ lam : ℕ} (S : Fin κ → Fin lam → ZMod ν) :
    rowBlocksOfGrid S =
      Finset.univ.image fun i : Fin κ ↦ Finset.univ.image fun j : Fin lam ↦ S i j :=
  rfl

/-- Column-block family `ℬ` extracted from a `κ × λ` array `S` over `ZMod ν`. -/
@[expose] def colBlocksOfGrid {ν κ lam : ℕ} (S : Fin κ → Fin lam → ZMod ν) :
    Finset (Finset (ZMod ν)) :=
  Finset.univ.image fun j : Fin lam ↦ Finset.univ.image fun i : Fin κ ↦ S i j

/-- Definitional unfolding of `colBlocksOfGrid`. -/
lemma colBlocksOfGrid_def {ν κ lam : ℕ} (S : Fin κ → Fin lam → ZMod ν) :
    colBlocksOfGrid S =
      Finset.univ.image fun j : Fin lam ↦ Finset.univ.image fun i : Fin κ ↦ S i j :=
  rfl

/-- Transposing `(𝒜, ℬ)` swaps the dimensions `(κ, λ)` of a modular MBPD over `ZMod ν`. -/
theorem IsZModMBPD.transpose {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) : IsZModMBPD ν lam κ ℬ 𝒜 := by
  rw [isZModMBPD_def]
  exact ⟨h.pos_lambda, h.pos_kappa, h.nu_eq.trans (Nat.mul_comm κ lam),
    h.card_colBlocks, fun _ hB ↦ h.card_block_of_mem_colBlocks hB,
    h.pairwiseDisjoint_colBlocks, h.exists_mem_colBlocks, h.image_sum_colBlocks,
    h.card_rowBlocks, fun _ hA ↦ h.card_block_of_mem_rowBlocks hA,
    h.pairwiseDisjoint_rowBlocks, h.exists_mem_rowBlocks, h.image_sum_rowBlocks,
    fun B hB A hA ↦ by rw [Finset.inter_comm]; exact h.card_inter_eq_one hA hB⟩

private lemma coe_image_range_mul_eq_zmultiples {κ lam : ℕ} (hκ : 0 < κ) (hlam : 0 < lam) :
    (((Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ZMod (κ * lam))) :
      Finset (ZMod (κ * lam))) : Set (ZMod (κ * lam))) =
      (AddSubgroup.zmultiples (lam : ZMod (κ * lam)) : Set (ZMod (κ * lam))) := by
  have : NeZero (κ * lam) := ⟨(Nat.mul_pos hκ hlam).ne'⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_range, SetLike.mem_coe,
    AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨i, _, rfl⟩
    refine ⟨((i + 1 : ℕ) : ℤ), ?_⟩
    rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]
  · rintro ⟨z, rfl⟩
    have hκlam : (κ : ℤ) • (lam : ZMod (κ * lam)) = 0 := by
      rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]
    have hκ_int : (0 : ℤ) < (κ : ℤ) := Nat.cast_pos.mpr hκ
    set r : ℕ := (z % (κ : ℤ)).toNat
    have hr_nonneg : 0 ≤ z % (κ : ℤ) := Int.emod_nonneg z hκ_int.ne'
    have hr_lt : r < κ := by
      have hlt : z % (κ : ℤ) < (κ : ℤ) := Int.emod_lt_of_pos z hκ_int
      omega
    have hz_eq : z • (lam : ZMod (κ * lam)) = ((r * lam : ℕ) : ZMod (κ * lam)) := by
      have hdiv := (Int.mul_ediv_add_emod z (κ : ℤ)).symm
      have hr_cast : (r : ℤ) = z % (κ : ℤ) := Int.toNat_of_nonneg hr_nonneg
      calc z • (lam : ZMod (κ * lam))
          = ((κ : ℤ) * (z / (κ : ℤ)) + (r : ℤ)) • (lam : ZMod (κ * lam)) := by
            rw [hr_cast, ← hdiv]
        _ = (z / (κ : ℤ)) • ((κ : ℤ) • (lam : ZMod (κ * lam))) +
              (r : ℤ) • (lam : ZMod (κ * lam)) := by
            rw [add_zsmul, mul_comm (κ : ℤ), mul_zsmul]
        _ = ((r * lam : ℕ) : ZMod (κ * lam)) := by
            rw [hκlam, smul_zero, zero_add, zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]
    by_cases hr0 : r = 0
    · refine ⟨κ - 1, by omega, ?_⟩
      have hsub : κ - 1 + 1 = κ := by omega
      rw [hsub, ZMod.natCast_self, hz_eq, hr0, Nat.zero_mul, Nat.cast_zero]
    · refine ⟨r - 1, by omega, ?_⟩
      have hsub : r - 1 + 1 = r := by omega
      rw [hsub, hz_eq]

private lemma coe_image_range_mul_eq_zmultiples_right {κ lam : ℕ} (hκ : 0 < κ) (hlam : 0 < lam) :
    (((Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ZMod (κ * lam))) :
      Finset (ZMod (κ * lam))) : Set (ZMod (κ * lam))) =
      (AddSubgroup.zmultiples (κ : ZMod (κ * lam)) : Set (ZMod (κ * lam))) := by
  have : NeZero (κ * lam) := ⟨(Nat.mul_pos hκ hlam).ne'⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_range, SetLike.mem_coe,
    AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨j, _, rfl⟩
    refine ⟨((j + 1 : ℕ) : ℤ), ?_⟩
    rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]
  · rintro ⟨z, rfl⟩
    have hlamκ : (lam : ℤ) • (κ : ZMod (κ * lam)) = 0 := by
      rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, Nat.mul_comm lam κ, ZMod.natCast_self]
    have hlam_int : (0 : ℤ) < (lam : ℤ) := Nat.cast_pos.mpr hlam
    set r : ℕ := (z % (lam : ℤ)).toNat
    have hr_nonneg : 0 ≤ z % (lam : ℤ) := Int.emod_nonneg z hlam_int.ne'
    have hr_lt : r < lam := by
      have hlt : z % (lam : ℤ) < (lam : ℤ) := Int.emod_lt_of_pos z hlam_int
      omega
    have hz_eq : z • (κ : ZMod (κ * lam)) = ((r * κ : ℕ) : ZMod (κ * lam)) := by
      have hdiv := (Int.mul_ediv_add_emod z (lam : ℤ)).symm
      have hr_cast : (r : ℤ) = z % (lam : ℤ) := Int.toNat_of_nonneg hr_nonneg
      calc z • (κ : ZMod (κ * lam))
          = ((lam : ℤ) * (z / (lam : ℤ)) + (r : ℤ)) • (κ : ZMod (κ * lam)) := by
            rw [hr_cast, ← hdiv]
        _ = (z / (lam : ℤ)) • ((lam : ℤ) • (κ : ZMod (κ * lam))) +
              (r : ℤ) • (κ : ZMod (κ * lam)) := by
            rw [add_zsmul, mul_comm (lam : ℤ), mul_zsmul]
        _ = ((r * κ : ℕ) : ZMod (κ * lam)) := by
            rw [hlamκ, smul_zero, zero_add, zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]
    by_cases hr0 : r = 0
    · refine ⟨lam - 1, by omega, ?_⟩
      have hsub : lam - 1 + 1 = lam := by omega
      rw [hsub, Nat.mul_comm lam κ, ZMod.natCast_self, hz_eq, hr0, Nat.zero_mul, Nat.cast_zero]
    · refine ⟨r - 1, by omega, ?_⟩
      have hsub : r - 1 + 1 = r := by omega
      rw [hsub, hz_eq]

/-- **Lemma 4.1 (`\label{lemmamain}`, forward direction)**: every `(ν, κ, λ)`-MBPD over `ZMod ν`
yields a `κ × λ` subgroup magic rectangle over `ZMod ν` with row-sum subgroup
`AddSubgroup.zmultiples (lam : ZMod ν)` and column-sum subgroup
`AddSubgroup.zmultiples (κ : ZMod ν)`. -/
theorem IsZModMBPD.toSMR {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    ∃ S : Fin κ → Fin lam → ZMod ν,
      Additive.IsSubgroupMagicRectangle κ lam
        (AddSubgroup.zmultiples (lam : ZMod ν))
        (AddSubgroup.zmultiples (κ : ZMod ν)) S := by
  have hν := h.nu_eq
  have hκ := h.pos_kappa
  have hlam := h.pos_lambda
  subst hν
  have : NeZero (κ * lam) := ⟨(Nat.mul_pos hκ hlam).ne'⟩
  let eA : Fin κ ≃ {A : Finset (ZMod (κ * lam)) // A ∈ 𝒜} :=
    (Finset.equivFinOfCardEq h.card_rowBlocks).symm
  let eB : Fin lam ≃ {B : Finset (ZMod (κ * lam)) // B ∈ ℬ} :=
    (Finset.equivFinOfCardEq h.card_colBlocks).symm
  have hinter : ∀ (i : Fin κ) (j : Fin lam), ∃ x : ZMod (κ * lam), (eA i).1 ∩ (eB j).1 = {x} :=
    fun i j ↦ Finset.card_eq_one.mp (h.card_inter_eq_one (eA i).2 (eB j).2)
  let S : Fin κ → Fin lam → ZMod (κ * lam) := fun i j ↦ Classical.choose (hinter i j)
  have hS_spec : ∀ i j, (eA i).1 ∩ (eB j).1 = {S i j} :=
    fun i j ↦ Classical.choose_spec (hinter i j)
  have hS_memA : ∀ i j, S i j ∈ (eA i).1 := fun i j ↦
    (Finset.mem_inter.mp ((hS_spec i j) ▸ Finset.mem_singleton_self (S i j))).1
  have hS_memB : ∀ i j, S i j ∈ (eB j).1 := fun i j ↦
    (Finset.mem_inter.mp ((hS_spec i j) ▸ Finset.mem_singleton_self (S i j))).2
  have hinj : Function.Injective (Function.uncurry S) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    change S i₁ j₁ = S i₂ j₂ at heq
    have hiA : (eA i₁).1 = (eA i₂).1 := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (h.pairwiseDisjoint_rowBlocks (eA i₁).2 (eA i₂).2 hne) (hS_memA i₁ j₁)
        (heq ▸ hS_memA i₂ j₂)
    have hjB : (eB j₁).1 = (eB j₂).1 := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (h.pairwiseDisjoint_colBlocks (eB j₁).2 (eB j₂).2 hne) (hS_memB i₁ j₁)
        (heq ▸ hS_memB i₂ j₂)
    exact Prod.ext (eA.injective (Subtype.ext hiA)) (eB.injective (Subtype.ext hjB))
  have hbij : Function.Bijective (Function.uncurry S) := by
    refine (Fintype.bijective_iff_injective_and_card (Function.uncurry S)).mpr ⟨hinj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card]
  have hrow_eq : ∀ i : Fin κ, (eA i).1 = Finset.univ.image (fun j : Fin lam ↦ S i j) := by
    intro i
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hxA
      obtain ⟨B, hB, hxB⟩ := h.exists_mem_colBlocks x
      let j := eB.symm ⟨B, hB⟩
      have hx_inter : x ∈ (eA i).1 ∩ (eB j).1 := by
        rw [Finset.mem_inter]
        refine ⟨hxA, ?_⟩
        simpa [j] using hxB
      rw [hS_spec i j, Finset.mem_singleton] at hx_inter
      exact ⟨j, hx_inter.symm⟩
    · rintro ⟨j, rfl⟩
      exact hS_memA i j
  have hcol_eq : ∀ j : Fin lam, (eB j).1 = Finset.univ.image (fun i : Fin κ ↦ S i j) := by
    intro j
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hxB
      obtain ⟨A, hA, hxA⟩ := h.exists_mem_rowBlocks x
      let i := eA.symm ⟨A, hA⟩
      have hx_inter : x ∈ (eA i).1 ∩ (eB j).1 := by
        rw [Finset.mem_inter]
        refine ⟨?_, hxB⟩
        simpa [i] using hxA
      rw [hS_spec i j, Finset.mem_singleton] at hx_inter
      exact ⟨i, hx_inter.symm⟩
    · rintro ⟨i, rfl⟩
      exact hS_memB i j
  have hrow_sum : ∀ i : Fin κ, ∑ j : Fin lam, S i j = ∑ a ∈ (eA i).1, a := by
    intro i
    rw [hrow_eq i, Finset.sum_image]
    intro j₁ _ j₂ _ hj
    exact (Prod.mk.inj (@hinj (i, j₁) (i, j₂) hj)).2
  have hcol_sum : ∀ j : Fin lam, ∑ i : Fin κ, S i j = ∑ b ∈ (eB j).1, b := by
    intro j
    rw [hcol_eq j, Finset.sum_image]
    intro i₁ _ i₂ _ hi
    exact (Prod.mk.inj (@hinj (i₁, j) (i₂, j) hi)).1
  refine ⟨S, ?_⟩
  rw [Additive.isSubgroupMagicRectangle_iff]
  refine ⟨hbij, ?_, Additive.natCard_zmultiples_zmod_mul_right hκ hlam, ?_,
    Additive.natCard_zmultiples_zmod_mul_left hκ hlam⟩
  · have hrange : Set.range (fun i : Fin κ ↦ ∑ j : Fin lam, S i j) =
        ((𝒜.image (fun A ↦ ∑ a ∈ A, a) : Finset (ZMod (κ * lam))) : Set (ZMod (κ * lam))) := by
      ext z
      simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨(eA i).1, (eA i).2, (hrow_sum i).symm⟩
      · rintro ⟨A, hA, rfl⟩
        refine ⟨eA.symm ⟨A, hA⟩, ?_⟩
        rw [hrow_sum]
        simp
    rw [hrange, h.image_sum_rowBlocks, coe_image_range_mul_eq_zmultiples hκ hlam]
  · have hrange : Set.range (fun j : Fin lam ↦ ∑ i : Fin κ, S i j) =
        ((ℬ.image (fun B ↦ ∑ b ∈ B, b) : Finset (ZMod (κ * lam))) : Set (ZMod (κ * lam))) := by
      ext z
      simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨(eB j).1, (eB j).2, (hcol_sum j).symm⟩
      · rintro ⟨B, hB, rfl⟩
        refine ⟨eB.symm ⟨B, hB⟩, ?_⟩
        rw [hcol_sum]
        simp
    rw [hrange, h.image_sum_colBlocks, coe_image_range_mul_eq_zmultiples_right hκ hlam]

private lemma setRange_eq_coe_image_univ {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) : Set.range f = ((Finset.univ.image f : Finset β) : Set β) := by
  ext x; simp

/-- **Lemma 4.1 (`\label{lemmamain}`, converse direction)**: every `κ × λ` subgroup magic
rectangle `S` over `ZMod ν` (`ν = κ * λ`) induces a `(ν, κ, λ)`-MBPD whose blocks are the rows
and columns of `S`. -/
theorem IsZModMBPD.ofSMR {ν κ lam : ℕ} {H₁ H₂ : AddSubgroup (ZMod ν)}
    {S : Fin κ → Fin lam → ZMod ν} (hκ : 0 < κ) (hlam : 0 < lam) (hν : ν = κ * lam)
    (hS : Additive.IsSubgroupMagicRectangle κ lam H₁ H₂ S) :
    IsZModMBPD ν κ lam (rowBlocksOfGrid S) (colBlocksOfGrid S) := by
  subst hν
  have hH₁ : H₁ = AddSubgroup.zmultiples (lam : ZMod (κ * lam)) :=
    Additive.addSubgroup_zmod_eq_zmultiples_of_natCard_eq hκ hlam H₁ hS.card_rowSubgroup
  have hH₂ : H₂ = AddSubgroup.zmultiples (κ : ZMod (κ * lam)) :=
    Additive.addSubgroup_zmod_eq_zmultiples_of_natCard_eq_right hκ hlam H₂ hS.card_colSubgroup
  refine IsZModMBPD.of_grid hκ hlam rfl S hS.bijective.injective ?_ ?_
  · apply Finset.coe_injective
    rw [← setRange_eq_coe_image_univ, hS.range_rowSum, hH₁,
      coe_image_range_mul_eq_zmultiples hκ hlam]
  · apply Finset.coe_injective
    rw [← setRange_eq_coe_image_univ, hS.range_colSum, hH₂,
      coe_image_range_mul_eq_zmultiples_right hκ hlam]

/-- **Lemma 4.1**: a `(ν, κ, λ)`-MBPD over `ZMod ν` exists if and only if
`ν = κ * λ` and a `κ × λ` subgroup magic rectangle over `ZMod ν` exists. -/
theorem exists_isZModMBPD_iff_exists_isSubgroupMagicRectangle (ν κ lam : ℕ) :
    (∃ 𝒜 ℬ, IsZModMBPD ν κ lam 𝒜 ℬ) ↔
      ν = κ * lam ∧
        ∃ (H₁ H₂ : AddSubgroup (ZMod ν)) (S : Fin κ → Fin lam → ZMod ν),
          Additive.IsSubgroupMagicRectangle κ lam H₁ H₂ S := by
  constructor
  · rintro ⟨𝒜, ℬ, h⟩
    obtain ⟨S, hS⟩ := h.toSMR
    exact ⟨h.nu_eq, _, _, S, hS⟩
  · rintro ⟨hν, H₁, H₂, S, hS⟩
    exact ⟨rowBlocksOfGrid S, colBlocksOfGrid S,
      IsZModMBPD.ofSMR hS.pos_left hS.pos_right hν hS⟩

/-! ### Theorem 4.2 & Theorem 4.3 / Example 4.4 MBPD Corollaries -/

/-- Row blocks of the odd-order `(κ * λ, κ, λ)`-MBPD over `ZMod (κ * λ)`. -/
@[expose] def oddZModRowBlocks (κ lam : ℕ) : Finset (Finset (ZMod (κ * lam))) :=
  rowBlocksOfGrid (Additive.oddZModSMR κ lam)

/-- Column blocks of the odd-order `(κ * λ, κ, λ)`-MBPD over `ZMod (κ * λ)`. -/
@[expose] def oddZModColBlocks (κ lam : ℕ) : Finset (Finset (ZMod (κ * lam))) :=
  colBlocksOfGrid (Additive.oddZModSMR κ lam)

/-- For odd `κ` and `λ`, `(oddZModRowBlocks κ lam, oddZModColBlocks κ lam)` is a
`(κ * λ, κ, λ)`-MBPD over `ZMod (κ * λ)`. -/
theorem isZModMBPD_oddZMod {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam) :
    IsZModMBPD (κ * lam) κ lam (oddZModRowBlocks κ lam) (oddZModColBlocks κ lam) :=
  IsZModMBPD.ofSMR hκ.pos hlam.pos rfl (Additive.isSubgroupMagicRectangle_oddZModSMR hκ hlam)

/-- Bundled `(κ * λ, κ, λ)`-MBPD over `ZMod (κ * λ)` for odd `κ` and `λ`. -/
@[expose] def oddZModMBPD {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam) :
    ZModMBPD (κ * lam) κ lam where
  rowBlocks := oddZModRowBlocks κ lam
  colBlocks := oddZModColBlocks κ lam
  isZModMBPD := isZModMBPD_oddZMod hκ hlam

@[simp]
lemma oddZModMBPD_rowBlocks {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam) :
    (oddZModMBPD hκ hlam).rowBlocks =
      Finset.univ.image fun i : Fin κ ↦ Finset.univ.image fun j : Fin lam ↦
        Additive.oddZModSMR κ lam i j :=
  rfl

@[simp]
lemma oddZModMBPD_colBlocks {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam) :
    (oddZModMBPD hκ hlam).colBlocks =
      Finset.univ.image fun j : Fin lam ↦ Finset.univ.image fun i : Fin κ ↦
        Additive.oddZModSMR κ lam i j :=
  rfl

/-- **Theorem 4.2**: if `ν = κ * λ` is odd, then there exists a
`(ν, κ, λ)`-modular balanced partition design over `ZMod ν`. -/
theorem exists_isZModMBPD_of_odd {ν κ lam : ℕ} (hν : ν = κ * lam) (hodd : Odd ν) :
    ∃ 𝒜 ℬ, IsZModMBPD ν κ lam 𝒜 ℬ := by
  subst hν
  obtain ⟨hκ, hlam⟩ := Nat.odd_mul.mp hodd
  exact ⟨oddZModRowBlocks κ lam, oddZModColBlocks κ lam, isZModMBPD_oddZMod hκ hlam⟩

/-- Row blocks of the `(n^2, n, n)`-MBPD constructed from `karthikFourGrid n` (`4 ∣ n`). -/
def karthikFourRowBlocks (n : ℕ) : Finset (Finset (ZMod (n * n))) :=
  rowBlocksOfGrid (karthikFourGrid n)

/-- Column blocks of the `(n^2, n, n)`-MBPD constructed from `karthikFourGrid n` (`4 ∣ n`). -/
def karthikFourColBlocks (n : ℕ) : Finset (Finset (ZMod (n * n))) :=
  colBlocksOfGrid (karthikFourGrid n)

/-- For `4 ∣ n` and `0 < n`, `(karthikFourRowBlocks n, karthikFourColBlocks n)` is an
`(n * n, n, n)`-MBPD over `ZMod (n * n)`. -/
theorem isZModMBPD_karthikFour {n : ℕ} (h4 : 4 ∣ n) (hn : 0 < n) :
    IsZModMBPD (n * n) n n (karthikFourRowBlocks n) (karthikFourColBlocks n) :=
  IsZModMBPD.ofSMR hn hn rfl (isSubgroupMagicRectangle_karthikFourGrid h4 hn)

/-- Bundled `(n * n, n, n)`-MBPD over `ZMod (n * n)` for `4 ∣ n` and `0 < n`. -/
def karthikFourMBPD {n : ℕ} (h4 : 4 ∣ n) (hn : 0 < n) : ZModMBPD (n * n) n n where
  rowBlocks := karthikFourRowBlocks n
  colBlocks := karthikFourColBlocks n
  isZModMBPD := isZModMBPD_karthikFour h4 hn

/-- **Theorem 4.3**: if `4 ∣ n` and `0 < n`, there exists an `(n^2, n, n)`-MBPD
over `ZMod (n^2)`. -/
theorem exists_isZModMBPD_sq_of_four_dvd {n : ℕ} (h4 : 4 ∣ n) (hn : 0 < n) :
    ∃ 𝒜 ℬ, IsZModMBPD (n ^ 2) n n 𝒜 ℬ := by
  rw [sq n]
  exact ⟨karthikFourRowBlocks n, karthikFourColBlocks n, isZModMBPD_karthikFour h4 hn⟩

/-- Example 4.4: `example44Step3` induces a `(64, 8, 8)`-MBPD over `ZMod 64`. -/
theorem example44_isZModMBPD :
    IsZModMBPD 64 8 8 (rowBlocksOfGrid example44Step3) (colBlocksOfGrid example44Step3) :=
  IsZModMBPD.ofSMR (by omega) (by omega) rfl example44_isSMR

/-! ### Lemma 4.5, Example 4.6, and Theorem 4.7: Block-Concatenation Lift -/

/-- Canonical column-block equivalence `Fin k × Fin m ≃ Fin (k * m)` sending `(t, j)` to
`t * m + j`. -/
@[expose] def colBlockEquiv {k m : ℕ} (hm : 0 < m) : Fin k × Fin m ≃ Fin (k * m) where
  toFun p := ⟨p.1.1 * m + p.2.1, by
    have h1 : p.1.1 + 1 ≤ k := p.1.isLt
    calc p.1.1 * m + p.2.1 < p.1.1 * m + m := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.1 + 1) * m := (Nat.add_one_mul p.1.1 m).symm
      _ ≤ k * m := Nat.mul_le_mul_right m h1⟩
  invFun c :=
    (⟨c.1 / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq c.isLt (Nat.mul_comm k m))⟩,
     ⟨c.1 % m, Nat.mod_lt c.1 hm⟩)
  left_inv := fun ⟨⟨t, ht⟩, ⟨j, hj⟩⟩ ↦ by
    ext <;> dsimp
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  right_inv := fun ⟨c, hc⟩ ↦ by
    ext; dsimp
    rw [Nat.mul_comm (c / m) m]
    exact Nat.div_add_mod c m

/-- General `m × (k * m)` block-concatenation lift of an `m × m` grid `M` over `ZMod (m * m)` to
`ZMod (k * (m * m))` parameterized by row permutations `π : Fin m → Equiv.Perm (Fin k)`. -/
@[expose] def blockLiftGrid {m k : ℕ} (hm : 0 < m) (M : Fin m → Fin m → ZMod (m * m))
    (π : Fin m → Equiv.Perm (Fin k)) (i : Fin m) (c : Fin (k * m)) :
    ZMod (k * (m * m)) :=
  let p := (colBlockEquiv hm).symm c
  ((M i p.2).val : ZMod (k * (m * m))) +
    ((π i p.1).1 : ZMod (k * (m * m))) * ((m * m : ℕ) : ZMod (k * (m * m)))

/-- Uniform `m^2 J` block lift (`π i = id` for all `i`), corresponding to `A_t = M + t m^2 J`. -/
@[expose] def uniformLiftGrid {m k : ℕ} (hm : 0 < m) (M : Fin m → Fin m → ZMod (m * m))
    (i : Fin m) (c : Fin (k * m)) : ZMod (k * (m * m)) :=
  blockLiftGrid hm M (fun _ ↦ Equiv.refl (Fin k)) i c

/-- Negation involution on `Fin k` sending `0 ↦ 0` and `t ↦ k - t` for `0 < t`. -/
@[expose] def negFinEquiv (k : ℕ) : Equiv.Perm (Fin k) where
  toFun t := if h : t.1 = 0 then t else ⟨k - t.1, by omega⟩
  invFun t := if h : t.1 = 0 then t else ⟨k - t.1, by omega⟩
  left_inv t := by
    by_cases h : t.1 = 0
    · simp [h]
    · have hk : k - t.1 ≠ 0 := by omega
      ext; simp [h, hk]; omega
  right_inv t := by
    by_cases h : t.1 = 0
    · simp [h]
    · have hk : k - t.1 ≠ 0 := by omega
      ext; simp [h, hk]; omega

/-- Row-paired permutation family on `Fin k`: identity on rows `0`, `1`, and even rows `2r`, and
`negFinEquiv k` on odd rows `2r + 1` (`r ≥ 1`). -/
@[expose] def rowPairedPerm {m : ℕ} (k : ℕ) (i : Fin m) : Equiv.Perm (Fin k) :=
  if i.1 < 2 ∨ i.1 % 2 = 0 then Equiv.refl (Fin k) else negFinEquiv k

/-- Row-paired `m × (k * m)` block lift of `M` over `ZMod (k * (m * m))`. -/
@[expose] def rowPairedLiftGrid {m k : ℕ} (hm : 0 < m) (M : Fin m → Fin m → ZMod (m * m))
    (i : Fin m) (c : Fin (k * m)) : ZMod (k * (m * m)) :=
  blockLiftGrid hm M (rowPairedPerm k) i c

private lemma blockLiftGrid_apply_colBlock {m k : ℕ} (hm : 0 < m)
    (M : Fin m → Fin m → ZMod (m * m)) (π : Fin m → Equiv.Perm (Fin k))
    (i : Fin m) (t : Fin k) (j : Fin m) :
    blockLiftGrid hm M π i (colBlockEquiv hm (t, j)) =
      ((M i j).val : ZMod (k * (m * m))) +
        ((π i t).1 : ZMod (k * (m * m))) * ((m * m : ℕ) : ZMod (k * (m * m))) := by
  simp [blockLiftGrid]

private lemma bijective_blockLiftGrid {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    {M : Fin m → Fin m → ZMod (m * m)} (hM : Function.Bijective (Function.uncurry M))
    (π : Fin m → Equiv.Perm (Fin k)) :
    Function.Bijective (Function.uncurry (blockLiftGrid hm M π)) := by
  have hm2 : 0 < m * m := Nat.mul_pos hm hm
  have : NeZero (m * m) := ⟨hm2.ne'⟩
  have : NeZero (k * (m * m)) := ⟨(Nat.mul_pos hk hm2).ne'⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ heq
    obtain ⟨⟨t₁, j₁⟩, rfl⟩ := (colBlockEquiv hm).surjective c₁
    obtain ⟨⟨t₂, j₂⟩, rfl⟩ := (colBlockEquiv hm).surjective c₂
    change blockLiftGrid hm M π i₁ (colBlockEquiv hm (t₁, j₁)) =
      blockLiftGrid hm M π i₂ (colBlockEquiv hm (t₂, j₂)) at heq
    rw [blockLiftGrid_apply_colBlock, blockLiftGrid_apply_colBlock] at heq
    have hlt₁ : (M i₁ j₁).val + (π i₁ t₁).1 * (m * m) < k * (m * m) := by
      have h1 : (π i₁ t₁).1 + 1 ≤ k := (π i₁ t₁).isLt
      calc (M i₁ j₁).val + (π i₁ t₁).1 * (m * m)
          < m * m + (π i₁ t₁).1 * (m * m) := Nat.add_lt_add_right (ZMod.val_lt _) _
        _ = (π i₁ t₁).1 * (m * m) + m * m := Nat.add_comm _ _
        _ = ((π i₁ t₁).1 + 1) * (m * m) := (Nat.add_one_mul _ _).symm
        _ ≤ k * (m * m) := Nat.mul_le_mul_right _ h1
    have hlt₂ : (M i₂ j₂).val + (π i₂ t₂).1 * (m * m) < k * (m * m) := by
      have h2 : (π i₂ t₂).1 + 1 ≤ k := (π i₂ t₂).isLt
      calc (M i₂ j₂).val + (π i₂ t₂).1 * (m * m)
          < m * m + (π i₂ t₂).1 * (m * m) := Nat.add_lt_add_right (ZMod.val_lt _) _
        _ = (π i₂ t₂).1 * (m * m) + m * m := Nat.add_comm _ _
        _ = ((π i₂ t₂).1 + 1) * (m * m) := (Nat.add_one_mul _ _).symm
        _ ≤ k * (m * m) := Nat.mul_le_mul_right _ h2
    have hnat : ((M i₁ j₁).val + (π i₁ t₁).1 * (m * m) : ℕ) =
        (M i₂ j₂).val + (π i₂ t₂).1 * (m * m) := by
      have hcast : (((M i₁ j₁).val + (π i₁ t₁).1 * (m * m) : ℕ) : ZMod (k * (m * m))) =
          (((M i₂ j₂).val + (π i₂ t₂).1 * (m * m) : ℕ) : ZMod (k * (m * m))) := by
        simpa [Nat.cast_add, Nat.cast_mul] using heq
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    have hm_val : (M i₁ j₁).val = (M i₂ j₂).val := by
      have hmod := congrArg (· % (m * m)) hnat
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
    have hij : (i₁, j₁) = (i₂, j₂) := hM.injective (ZMod.val_injective (m * m) hm_val)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
    have ht_eq : (π i₁ t₁).1 = (π i₁ t₂).1 :=
      Nat.eq_of_mul_eq_mul_right hm2 (Nat.add_left_cancel hnat)
    exact Prod.ext rfl
      (congrArg (colBlockEquiv hm) (Prod.ext ((π i₁).injective (Fin.ext ht_eq)) rfl))
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card]
    ring

private lemma sum_fin_mul_sq_eq_zero_of_odd {m k : ℕ} (hk : Odd k) :
    (∑ s : Fin k, (s.1 : ZMod (k * (m * m)))) * ((m * m : ℕ) : ZMod (k * (m * m))) = 0 := by
  have : NeZero k := ⟨hk.pos.ne'⟩
  rw [Finset.sum_mul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k))]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_involution
    (fun s hs ↦ ⟨k - s.1, by
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      have : 0 < s.1 := Nat.pos_of_ne_zero (fun h ↦ hs0 (Fin.ext h))
      omega⟩)
    ?_ ?_ ?_ ?_
  · intro s hs
    have hs_le : s.1 ≤ k := s.isLt.le
    calc (s.1 : ZMod (k * (m * m))) * ((m * m : ℕ) : ZMod (k * (m * m))) +
          ((k - s.1 : ℕ) : ZMod (k * (m * m))) * ((m * m : ℕ) : ZMod (k * (m * m)))
        = ((s.1 : ZMod (k * (m * m))) + ((k - s.1 : ℕ) : ZMod (k * (m * m)))) *
            ((m * m : ℕ) : ZMod (k * (m * m))) := (add_mul _ _ _).symm
      _ = (k : ZMod (k * (m * m))) * ((m * m : ℕ) : ZMod (k * (m * m))) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le hs_le]
      _ = ((k * (m * m) : ℕ) : ZMod (k * (m * m))) := by rw [← Nat.cast_mul]
      _ = 0 := ZMod.natCast_self (k * (m * m))
  · intro s _ _ heq
    have hval : k - s.1 = s.1 := congrArg Fin.val heq
    obtain ⟨u, rfl⟩ := hk
    omega
  · intro s hs
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h0
    have : k - s.1 = 0 := congrArg Fin.val h0
    have := s.isLt
    omega
  · intro s hs
    apply Fin.ext
    have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
    have hs_pos : 0 < s.1 := Nat.pos_of_ne_zero (fun h ↦ hs0 (Fin.ext h))
    have hs_lt : s.1 < k := s.isLt
    change k - (k - s.1) = s.1
    omega

private lemma natCard_zmultiples_km {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    Nat.card (AddSubgroup.zmultiples ((k * m : ℕ) : ZMod (k * (m * m)))) = m := by
  have hm2 : 0 < m * m := Nat.mul_pos hm hm
  have hne : k * (m * m) ≠ 0 := (Nat.mul_pos hk hm2).ne'
  have : NeZero (k * (m * m)) := ⟨hne⟩
  have hdvd : k * m ∣ k * (m * m) := ⟨m, by ring⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_zmultiples, ZMod.addOrderOf_coe (k * m) hne,
    Nat.gcd_eq_right hdvd]
  exact Nat.mul_div_cancel_left m (Nat.mul_pos hk hm) |> fun h ↦ by
    simpa [Nat.mul_assoc] using h

private lemma natCard_zmultiples_m {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    Nat.card (AddSubgroup.zmultiples (m : ZMod (k * (m * m)))) = k * m := by
  have hm2 : 0 < m * m := Nat.mul_pos hm hm
  have hne : k * (m * m) ≠ 0 := (Nat.mul_pos hk hm2).ne'
  have : NeZero (k * (m * m)) := ⟨hne⟩
  have hdvd : m ∣ k * (m * m) := ⟨k * m, by ring⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_zmultiples, ZMod.addOrderOf_coe m hne,
    Nat.gcd_eq_right hdvd, ← Nat.mul_assoc]
  exact Nat.mul_div_cancel (k * m) hm

private lemma range_rowSum_blockLiftGrid {m k : ℕ} (hm : 0 < m) (hk : Odd k)
    {H₁ H₂ : AddSubgroup (ZMod (m * m))} {M : Fin m → Fin m → ZMod (m * m)}
    (hM : Additive.IsSubgroupMagicRectangle m m H₁ H₂ M)
    (π : Fin m → Equiv.Perm (Fin k)) :
    Set.range (fun i : Fin m ↦ ∑ c : Fin (k * m), blockLiftGrid hm M π i c) =
      (AddSubgroup.zmultiples ((k * m : ℕ) : ZMod (k * (m * m))) : Set (ZMod (k * (m * m)))) := by
  have hm2 : 0 < m * m := Nat.mul_pos hm hm
  have hne : k * (m * m) ≠ 0 := (Nat.mul_pos hk.pos hm2).ne'
  have : NeZero (m * m) := ⟨hm2.ne'⟩
  have : NeZero (k * (m * m)) := ⟨hne⟩
  have hH₁ : H₁ = AddSubgroup.zmultiples (m : ZMod (m * m)) :=
    Additive.addSubgroup_zmod_eq_zmultiples_of_natCard_eq hm hm H₁ hM.card_rowSubgroup
  have hrow_formula : ∀ i : Fin m,
      (∑ c : Fin (k * m), blockLiftGrid hm M π i c) =
        (k : ZMod (k * (m * m))) * ∑ j : Fin m, ((M i j).val : ZMod (k * (m * m))) := by
    intro i
    rw [← Fintype.sum_bijective (colBlockEquiv hm) (colBlockEquiv hm).bijective _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp_rw [blockLiftGrid_apply_colBlock, Finset.sum_add_distrib]
    have h1 : (∑ _t : Fin k, ∑ j : Fin m, ((M i j).val : ZMod (k * (m * m)))) =
        (k : ZMod (k * (m * m))) * ∑ j : Fin m, ((M i j).val : ZMod (k * (m * m))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (∑ t : Fin k, ∑ _j : Fin m,
        ((π i t).1 : ZMod (k * (m * m))) * ((m * m : ℕ) : ZMod (k * (m * m)))) = 0 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hperm : (∑ t : Fin k, ((π i t).1 : ZMod (k * (m * m)))) =
          ∑ s : Fin k, (s.1 : ZMod (k * (m * m))) :=
        Fintype.sum_bijective (π i) (π i).bijective _ _ (fun _ ↦ rfl)
      rw [hperm, sum_fin_mul_sq_eq_zero_of_odd hk, mul_zero]
    rw [h1, h2, add_zero]
  have hrow_mem : ∀ i : Fin m,
      (∑ c : Fin (k * m), blockLiftGrid hm M π i c) ∈
        AddSubgroup.zmultiples ((k * m : ℕ) : ZMod (k * (m * m))) := by
    intro i
    have hiH₁ : (∑ j : Fin m, M i j) ∈ AddSubgroup.zmultiples (m : ZMod (m * m)) := by
      rw [← hH₁]; exact hM.rowSum_mem i
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hiH₁
    have hdvd_m : ((m * m : ℕ) : ℤ) ∣ (∑ j : Fin m, ((M i j).val : ℤ)) - z * (m : ℤ) := by
      rw [← CharP.intCast_eq_zero_iff (ZMod (m * m)) (m * m), Int.cast_sub, Int.cast_sum,
        Int.cast_mul, Int.cast_natCast]
      have hsum_val : (∑ j : Fin m, (((M i j).val : ℤ) : ZMod (m * m))) = ∑ j : Fin m, M i j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hsum_val, ← hz, zsmul_eq_mul, sub_self]
    have hdvd_km : ((k * (m * m) : ℕ) : ℤ) ∣
        (k : ℤ) * (∑ j : Fin m, ((M i j).val : ℤ)) - z * ((k * m : ℕ) : ℤ) := by
      obtain ⟨q, hq⟩ := hdvd_m
      refine ⟨q, ?_⟩
      push_cast at hq ⊢
      linear_combination (k : ℤ) * hq
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨z, ?_⟩
    rw [hrow_formula i, eq_comm, ← sub_eq_zero]
    have hzero : (((k : ℤ) * (∑ j : Fin m, ((M i j).val : ℤ)) - z * ((k * m : ℕ) : ℤ) : ℤ) :
        ZMod (k * (m * m))) = 0 :=
      (CharP.intCast_eq_zero_iff (ZMod (k * (m * m))) (k * (m * m)) _).mpr hdvd_km
    simpa [zsmul_eq_mul, Int.cast_sum] using hzero
  have hrow_inj :
      Function.Injective (fun i : Fin m ↦ ∑ c : Fin (k * m), blockLiftGrid hm M π i c) := by
    intro i₁ i₂ heq
    dsimp only at heq
    rw [hrow_formula i₁, hrow_formula i₂] at heq
    have hsub_zero : (((k : ℤ) * ((∑ j : Fin m, ((M i₁ j).val : ℤ)) -
        (∑ j : Fin m, ((M i₂ j).val : ℤ))) : ℤ) : ZMod (k * (m * m))) = 0 := by
      simpa [mul_sub, Int.cast_sum] using sub_eq_zero.mpr heq
    have hdvd := (CharP.intCast_eq_zero_iff (ZMod (k * (m * m))) (k * (m * m)) _).mp hsub_zero
    have hk_pos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk.pos
    have hdvd_m : ((m * m : ℕ) : ℤ) ∣
        (∑ j : Fin m, ((M i₁ j).val : ℤ)) - (∑ j : Fin m, ((M i₂ j).val : ℤ)) := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ hk_pos.ne'
      calc (k : ℤ) * ((∑ j : Fin m, ((M i₁ j).val : ℤ)) - (∑ j : Fin m, ((M i₂ j).val : ℤ)))
          = ((k * (m * m) : ℕ) : ℤ) * q := hq
        _ = (k : ℤ) * (((m * m : ℕ) : ℤ) * q) := by push_cast; ring
    have hsum_eq : (∑ j : Fin m, M i₁ j) = ∑ j : Fin m, M i₂ j := by
      rw [← sub_eq_zero]
      have hz := (CharP.intCast_eq_zero_iff (ZMod (m * m)) (m * m) _).mpr hdvd_m
      have hcast : ∀ i : Fin m, (((∑ j : Fin m, ((M i j).val : ℤ)) : ℤ) : ZMod (m * m)) =
          ∑ j : Fin m, M i j := fun i ↦ by
        rw [Int.cast_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      simpa [hcast] using hz
    exact hM.injective_rowSum hsum_eq
  let H := AddSubgroup.zmultiples ((k * m : ℕ) : ZMod (k * (m * m)))
  let f : Fin m → H := fun i ↦ ⟨∑ c : Fin (k * m), blockLiftGrid hm M π i c, hrow_mem i⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ hrow_inj (congrArg Subtype.val h)
  have hcard : Fintype.card (Fin m) = Fintype.card H := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, natCard_zmultiples_km hm hk.pos]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  ext x
  simp only [Set.mem_range, SetLike.mem_coe]
  constructor
  · rintro ⟨i, rfl⟩
    exact hrow_mem i
  · intro hx
    obtain ⟨i, hi⟩ := hf_bij.surjective ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩

private lemma colSum_blockLiftGrid_mod {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (M : Fin m → Fin m → ZMod (m * m)) (π : Fin m → Equiv.Perm (Fin k))
    (t : Fin k) (j : Fin m) :
    ZMod.castHom (dvd_mul_left (m * m) k) (ZMod (m * m))
      (∑ i : Fin m, blockLiftGrid hm M π i (colBlockEquiv hm (t, j))) =
      ∑ i : Fin m, M i j := by
  have hm2 : 0 < m * m := Nat.mul_pos hm hm
  have : NeZero (m * m) := ⟨hm2.ne'⟩
  have : NeZero (k * (m * m)) := ⟨(Nat.mul_pos hk hm2).ne'⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockLiftGrid_apply_colBlock]
  simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, mul_zero, add_zero,
    ZMod.natCast_zmod_val]

private lemma colSum_blockLiftGrid_mem {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    {H₁ H₂ : AddSubgroup (ZMod (m * m))} {M : Fin m → Fin m → ZMod (m * m)}
    (hM : Additive.IsSubgroupMagicRectangle m m H₁ H₂ M)
    (π : Fin m → Equiv.Perm (Fin k)) (c : Fin (k * m)) :
    (∑ i : Fin m, blockLiftGrid hm M π i c) ∈
      AddSubgroup.zmultiples (m : ZMod (k * (m * m))) := by
  have hm2 : 0 < m * m := Nat.mul_pos hm hm
  have : NeZero (m * m) := ⟨hm2.ne'⟩
  have : NeZero (k * (m * m)) := ⟨(Nat.mul_pos hk hm2).ne'⟩
  have hH₂ : H₂ = AddSubgroup.zmultiples (m : ZMod (m * m)) :=
    Additive.addSubgroup_zmod_eq_zmultiples_of_natCard_eq_right hm hm H₂ hM.card_colSubgroup
  obtain ⟨⟨t, j⟩, rfl⟩ := (colBlockEquiv hm).surjective c
  have hjH₂ : (∑ i : Fin m, M i j) ∈ AddSubgroup.zmultiples (m : ZMod (m * m)) := by
    rw [← hH₂]; exact hM.colSum_mem j
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hjH₂
  have hdvd_m : ((m * m : ℕ) : ℤ) ∣ (∑ i : Fin m, ((M i j).val : ℤ)) - z * (m : ℤ) := by
    rw [← CharP.intCast_eq_zero_iff (ZMod (m * m)) (m * m), Int.cast_sub, Int.cast_sum,
      Int.cast_mul, Int.cast_natCast]
    have hsum_val : (∑ i : Fin m, (((M i j).val : ℤ) : ZMod (m * m))) = ∑ i : Fin m, M i j :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hsum_val, ← hz, zsmul_eq_mul, sub_self]
  obtain ⟨q, hq⟩ := hdvd_m
  have hsum_int : (∑ i : Fin m, ((M i j).val : ℤ)) = (z + q * (m : ℤ)) * (m : ℤ) := by
    calc (∑ i : Fin m, ((M i j).val : ℤ))
        = z * (m : ℤ) + ((m * m : ℕ) : ℤ) * q := by linear_combination hq
      _ = (z + q * (m : ℤ)) * (m : ℤ) := by push_cast; ring
  have hsum_cast : (∑ i : Fin m, ((M i j).val : ZMod (k * (m * m)))) =
      (z + q * (m : ℤ)) • (m : ZMod (k * (m * m))) := by
    have h := congrArg (Int.cast (R := ZMod (k * (m * m)))) hsum_int
    simpa [Int.cast_sum, zsmul_eq_mul] using h
  simp_rw [blockLiftGrid_apply_colBlock, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_cast]
  refine AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem_zmultiples _ _) ?_
  have h2 : (∑ i : Fin m, ((π i t).1 : ZMod (k * (m * m)))) *
      ((m * m : ℕ) : ZMod (k * (m * m))) =
      ((∑ i : Fin m, ((π i t).1 : ℤ)) * (m : ℤ)) • (m : ZMod (k * (m * m))) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [h2]
  exact AddSubgroup.zsmul_mem_zmultiples _ _

private lemma range_colSum_of_injective {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    {H₁ H₂ : AddSubgroup (ZMod (m * m))} {M : Fin m → Fin m → ZMod (m * m)}
    (hM : Additive.IsSubgroupMagicRectangle m m H₁ H₂ M)
    (π : Fin m → Equiv.Perm (Fin k))
    (hinj : Function.Injective (fun c : Fin (k * m) ↦ ∑ i : Fin m, blockLiftGrid hm M π i c)) :
    Set.range (fun c : Fin (k * m) ↦ ∑ i : Fin m, blockLiftGrid hm M π i c) =
      (AddSubgroup.zmultiples (m : ZMod (k * (m * m))) : Set (ZMod (k * (m * m)))) := by
  have hm2 : 0 < m * m := Nat.mul_pos hm hm
  have : NeZero (k * (m * m)) := ⟨(Nat.mul_pos hk hm2).ne'⟩
  let H := AddSubgroup.zmultiples (m : ZMod (k * (m * m)))
  let f : Fin (k * m) → H :=
    fun c ↦ ⟨∑ i : Fin m, blockLiftGrid hm M π i c, colSum_blockLiftGrid_mem hm hk hM π c⟩
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦ hinj (congrArg Subtype.val h)
  have hcard : Fintype.card (Fin (k * m)) = Fintype.card H := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, natCard_zmultiples_m hm hk]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  ext x
  simp only [Set.mem_range, SetLike.mem_coe]
  constructor
  · rintro ⟨c, rfl⟩
    exact colSum_blockLiftGrid_mem hm hk hM π c
  · intro hx
    obtain ⟨c, hc⟩ := hf_bij.surjective ⟨x, hx⟩
    exact ⟨c, congrArg Subtype.val hc⟩

private lemma fin_val_eq_of_dvd_sub {n : ℕ} {a b : Fin n} (h : (n : ℤ) ∣ (a.1 : ℤ) - b.1) :
    a.1 = b.1 := by
  obtain ⟨q, hq⟩ := h
  have ha := a.isLt
  have hb := b.isLt
  rcases lt_trichotomy q 0 with hneg | rfl | hpos
  · have : (n : ℤ) * q ≤ (n : ℤ) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · omega
  · have : (n : ℤ) * 1 ≤ (n : ℤ) * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- **Lemma 4.5 (uniform `m^2 J` lift when `Nat.Coprime m k`)**: if `M` is an `m × m` subgroup
magic rectangle over `ZMod (m * m)` (`0 < m`), `Odd k`, and `Nat.Coprime m k`, then
`uniformLiftGrid hm M` is an `m × (k * m)` subgroup magic rectangle over `ZMod (k * (m * m))`. -/
theorem isSubgroupMagicRectangle_uniformLiftGrid {m k : ℕ} (hm : 0 < m) (hk : Odd k)
    (hcop : Nat.Coprime m k) {H₁ H₂ : AddSubgroup (ZMod (m * m))}
    {M : Fin m → Fin m → ZMod (m * m)} (hM : Additive.IsSubgroupMagicRectangle m m H₁ H₂ M) :
    Additive.IsSubgroupMagicRectangle m (k * m)
      (AddSubgroup.zmultiples ((k * m : ℕ) : ZMod (k * (m * m))))
      (AddSubgroup.zmultiples (m : ZMod (k * (m * m))))
      (uniformLiftGrid hm M) := by
  have hm2 : 0 < m * m := Nat.mul_pos hm hm
  have : NeZero (m * m) := ⟨hm2.ne'⟩
  have : NeZero (k * (m * m)) := ⟨(Nat.mul_pos hk.pos hm2).ne'⟩
  rw [Additive.isSubgroupMagicRectangle_iff]
  refine ⟨bijective_blockLiftGrid hm hk.pos hM.bijective _,
    range_rowSum_blockLiftGrid hm hk hM _, natCard_zmultiples_km hm hk.pos,
    range_colSum_of_injective hm hk.pos hM _ ?_, natCard_zmultiples_m hm hk.pos⟩
  intro c₁ c₂ heq
  obtain ⟨⟨t₁, j₁⟩, rfl⟩ := (colBlockEquiv hm).surjective c₁
  obtain ⟨⟨t₂, j₂⟩, rfl⟩ := (colBlockEquiv hm).surjective c₂
  have hj : j₁ = j₂ := hM.injective_colSum (by
    dsimp only at heq ⊢
    rw [← colSum_blockLiftGrid_mod hm hk.pos M _ t₁ j₁,
      ← colSum_blockLiftGrid_mod hm hk.pos M _ t₂ j₂, heq])
  subst hj
  change (∑ i : Fin m, blockLiftGrid hm M (fun _ ↦ Equiv.refl (Fin k)) i
    (colBlockEquiv hm (t₁, j₁))) =
    (∑ i : Fin m, blockLiftGrid hm M (fun _ ↦ Equiv.refl (Fin k)) i
      (colBlockEquiv hm (t₂, j₁))) at heq
  simp_rw [blockLiftGrid_apply_colBlock, Equiv.refl_apply, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at heq
  have hdiff : ((m : ZMod (k * (m * m))) *
      ((t₁.1 : ZMod (k * (m * m))) * ((m * m : ℕ) : ZMod (k * (m * m))) -
        (t₂.1 : ZMod (k * (m * m))) * ((m * m : ℕ) : ZMod (k * (m * m))))) = 0 := by
    linear_combination heq
  have hcast : (((((t₁.1 : ℤ) - (t₂.1 : ℤ)) * (m : ℤ)) * ((m * m : ℕ) : ℤ) : ℤ) :
      ZMod (k * (m * m))) = 0 := by
    push_cast at hdiff ⊢
    linear_combination hdiff
  have hdvd := (CharP.intCast_eq_zero_iff (ZMod (k * (m * m))) (k * (m * m)) _).mp hcast
  have hdvd_k : (k : ℤ) ∣ ((t₁.1 : ℤ) - (t₂.1 : ℤ)) * (m : ℤ) := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, ?_⟩
    apply mul_left_cancel₀ (Nat.cast_pos.mpr hm2).ne'
    calc ((m * m : ℕ) : ℤ) * (((t₁.1 : ℤ) - (t₂.1 : ℤ)) * (m : ℤ))
        = (((t₁.1 : ℤ) - (t₂.1 : ℤ)) * (m : ℤ)) * ((m * m : ℕ) : ℤ) := mul_comm _ _
      _ = ((k * (m * m) : ℕ) : ℤ) * q := hq
      _ = ((m * m : ℕ) : ℤ) * ((k : ℤ) * q) := by push_cast; ring
  have hdvd_t : (k : ℤ) ∣ (t₁.1 : ℤ) - (t₂.1 : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_right hdvd_k
  exact congrArg (colBlockEquiv hm) (Prod.ext (Fin.ext (fin_val_eq_of_dvd_sub hdvd_t)) rfl)

private lemma sum_rowPairedPerm_mul_sq {m k : ℕ} (hm_even : Even m) (hm : 0 < m) (t : Fin k) :
    (∑ i : Fin m, ((rowPairedPerm k i t).1 : ZMod (k * (m * m))) *
      ((m * m : ℕ) : ZMod (k * (m * m)))) =
      2 * ((t.1 : ZMod (k * (m * m))) * ((m * m : ℕ) : ZMod (k * (m * m)))) := by
  obtain ⟨q, rfl⟩ := hm_even
  have hq : 0 < q := by omega
  let N := k * ((q + q) * (q + q))
  let x : ZMod N := (t.1 : ZMod N) * (((q + q) * (q + q) : ℕ) : ZMod N)
  let y : ZMod N := ((negFinEquiv k t).1 : ZMod N) * (((q + q) * (q + q) : ℕ) : ZMod N)
  have hxy : x + y = 0 := by
    dsimp [x, y, negFinEquiv]
    split_ifs with ht0
    · simp [ht0]
    · have hle : t.1 ≤ k := t.isLt.le
      calc (t.1 : ZMod N) * (((q + q) * (q + q) : ℕ) : ZMod N) +
            ((k - t.1 : ℕ) : ZMod N) * (((q + q) * (q + q) : ℕ) : ZMod N)
          = ((t.1 : ZMod N) + ((k - t.1 : ℕ) : ZMod N)) *
              (((q + q) * (q + q) : ℕ) : ZMod N) := (add_mul _ _ _).symm
        _ = (k : ZMod N) * (((q + q) * (q + q) : ℕ) : ZMod N) := by
            rw [← Nat.cast_add, Nat.add_sub_of_le hle]
        _ = (N : ZMod N) := by dsimp [N]; rw [← Nat.cast_mul]
        _ = 0 := ZMod.natCast_self N
  let g : ℕ → ZMod N := fun n ↦ if n < 2 ∨ n % 2 = 0 then x else y
  have hg_sum : ∀ r : ℕ, 0 < r → (∑ n ∈ Finset.range (2 * r), g n) = 2 * x := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
      · have h0 : g 0 = x := by simp [g]
        have h1 : g 1 = x := by simp [g]
        rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, two_mul]
      · have h2r : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
        have hev : g (2 * r) = x := by simp [g]
        have hod : g (2 * r + 1) = y := by
          dsimp [g]
          split_ifs with h <;> first | omega | rfl
        rw [h2r, Finset.sum_range_succ, Finset.sum_range_succ, ih hr_pos, hev, hod, add_assoc,
          hxy, add_zero]
  have hfin : (∑ i : Fin (q + q), ((rowPairedPerm k i t).1 : ZMod N) *
      (((q + q) * (q + q) : ℕ) : ZMod N)) = ∑ n ∈ Finset.range (2 * q), g n := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr (by rw [two_mul]) fun n hn ↦ ?_
    have hn_lt : n < q + q := by have := Finset.mem_range.mp hn; omega
    simp only [hn_lt, ↓reduceDIte, g, rowPairedPerm, x, y]
    split_ifs <;> rfl
  exact hfin.trans (hg_sum q hq)

/-- **Lemma 4.5 (general row-paired lift)**: for any `Even m` (`0 < m`), `Odd k`, and any `m × m`
subgroup magic rectangle `M` over `ZMod (m * m)`, `rowPairedLiftGrid hm M` is an `m × (k * m)`
subgroup magic rectangle over `ZMod (k * (m * m))`. -/
theorem isSubgroupMagicRectangle_rowPairedLiftGrid {m k : ℕ} (hm_even : Even m) (hm : 0 < m)
    (hk : Odd k) {H₁ H₂ : AddSubgroup (ZMod (m * m))}
    {M : Fin m → Fin m → ZMod (m * m)} (hM : Additive.IsSubgroupMagicRectangle m m H₁ H₂ M) :
    Additive.IsSubgroupMagicRectangle m (k * m)
      (AddSubgroup.zmultiples ((k * m : ℕ) : ZMod (k * (m * m))))
      (AddSubgroup.zmultiples (m : ZMod (k * (m * m))))
      (rowPairedLiftGrid hm M) := by
  have hm2 : 0 < m * m := Nat.mul_pos hm hm
  have : NeZero (m * m) := ⟨hm2.ne'⟩
  have : NeZero (k * (m * m)) := ⟨(Nat.mul_pos hk.pos hm2).ne'⟩
  rw [Additive.isSubgroupMagicRectangle_iff]
  refine ⟨bijective_blockLiftGrid hm hk.pos hM.bijective _,
    range_rowSum_blockLiftGrid hm hk hM _, natCard_zmultiples_km hm hk.pos,
    range_colSum_of_injective hm hk.pos hM _ ?_, natCard_zmultiples_m hm hk.pos⟩
  intro c₁ c₂ heq
  obtain ⟨⟨t₁, j₁⟩, rfl⟩ := (colBlockEquiv hm).surjective c₁
  obtain ⟨⟨t₂, j₂⟩, rfl⟩ := (colBlockEquiv hm).surjective c₂
  have hj : j₁ = j₂ := hM.injective_colSum (by
    dsimp only at heq ⊢
    rw [← colSum_blockLiftGrid_mod hm hk.pos M _ t₁ j₁,
      ← colSum_blockLiftGrid_mod hm hk.pos M _ t₂ j₂, heq])
  subst hj
  change (∑ i : Fin m, blockLiftGrid hm M (rowPairedPerm k) i (colBlockEquiv hm (t₁, j₁))) =
    (∑ i : Fin m, blockLiftGrid hm M (rowPairedPerm k) i (colBlockEquiv hm (t₂, j₁))) at heq
  simp_rw [blockLiftGrid_apply_colBlock, Finset.sum_add_distrib,
    sum_rowPairedPerm_mul_sq hm_even hm] at heq
  have hdiff : (2 : ZMod (k * (m * m))) *
      ((t₁.1 : ZMod (k * (m * m))) * ((m * m : ℕ) : ZMod (k * (m * m))) -
        (t₂.1 : ZMod (k * (m * m))) * ((m * m : ℕ) : ZMod (k * (m * m)))) = 0 := by
    linear_combination heq
  have hcast : (((2 * ((t₁.1 : ℤ) - (t₂.1 : ℤ))) * ((m * m : ℕ) : ℤ) : ℤ) :
      ZMod (k * (m * m))) = 0 := by
    push_cast at hdiff ⊢
    linear_combination hdiff
  have hdvd := (CharP.intCast_eq_zero_iff (ZMod (k * (m * m))) (k * (m * m)) _).mp hcast
  have hdvd_k : (k : ℤ) ∣ ((t₁.1 : ℤ) - (t₂.1 : ℤ)) * 2 := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, ?_⟩
    apply mul_left_cancel₀ (Nat.cast_pos.mpr hm2).ne'
    calc ((m * m : ℕ) : ℤ) * (((t₁.1 : ℤ) - (t₂.1 : ℤ)) * 2)
        = (2 * ((t₁.1 : ℤ) - (t₂.1 : ℤ))) * ((m * m : ℕ) : ℤ) := by ring
      _ = ((k * (m * m) : ℕ) : ℤ) * q := hq
      _ = ((m * m : ℕ) : ℤ) * ((k : ℤ) * q) := by push_cast; ring
  have hcop2 : Nat.Coprime k 2 := Nat.coprime_two_right.mpr hk
  have hdvd_t : (k : ℤ) ∣ (t₁.1 : ℤ) - (t₂.1 : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr hcop2).dvd_of_dvd_mul_right hdvd_k
  exact congrArg (colBlockEquiv hm) (Prod.ext (Fin.ext (fin_val_eq_of_dvd_sub hdvd_t)) rfl)

/-- **Lemma 4.5**: for every `4 ∣ m` (`0 < m`) and odd `k`,
`rowPairedLiftGrid hm (karthikFourGrid m)` is an `m × (k * m)` subgroup magic rectangle over
`ZMod (k * (m * m))`. -/
theorem isSubgroupMagicRectangle_karthikLiftGrid {m k : ℕ} (h4 : 4 ∣ m) (hm : 0 < m)
    (hk : Odd k) :
    Additive.IsSubgroupMagicRectangle m (k * m)
      (AddSubgroup.zmultiples ((k * m : ℕ) : ZMod (k * (m * m))))
      (AddSubgroup.zmultiples (m : ZMod (k * (m * m))))
      (rowPairedLiftGrid hm (karthikFourGrid m)) := by
  have hm_even : Even m := by
    obtain ⟨q, rfl⟩ := h4
    exact ⟨2 * q, by ring⟩
  exact isSubgroupMagicRectangle_rowPairedLiftGrid hm_even hm hk
    (isSubgroupMagicRectangle_karthikFourGrid h4 hm)

/-- **Theorem 4.7**: if `4 ∣ m` (`0 < m`) and `k` is odd, then there exists a `(k * m^2, m, k * m)`
modular balanced partition design over `ZMod (k * m^2)`. -/
theorem exists_isZModMBPD_mul_sq_of_four_dvd_of_odd {m k : ℕ} (h4 : 4 ∣ m) (hm : 0 < m)
    (hk : Odd k) :
    ∃ 𝒜 ℬ, IsZModMBPD (k * m ^ 2) m (k * m) 𝒜 ℬ := by
  have hnu : k * m ^ 2 = k * (m * m) := by ring
  rw [hnu]
  exact ⟨rowBlocksOfGrid (rowPairedLiftGrid hm (karthikFourGrid m)),
    colBlocksOfGrid (rowPairedLiftGrid hm (karthikFourGrid m)),
    IsZModMBPD.ofSMR hm (Nat.mul_pos hk.pos hm) (by ring)
      (isSubgroupMagicRectangle_karthikLiftGrid h4 hm hk)⟩

/-- Bundled `(k * (m * m), m, k * m)`-MBPD over `ZMod (k * (m * m))` for `4 ∣ m`, `0 < m`, and
`Odd k`. -/
def karthikLiftMBPD {m k : ℕ} (h4 : 4 ∣ m) (hm : 0 < m) (hk : Odd k) :
    ZModMBPD (k * (m * m)) m (k * m) where
  rowBlocks := rowBlocksOfGrid (rowPairedLiftGrid hm (karthikFourGrid m))
  colBlocks := colBlocksOfGrid (rowPairedLiftGrid hm (karthikFourGrid m))
  isZModMBPD := IsZModMBPD.ofSMR hm (Nat.mul_pos hk.pos hm) (by ring)
    (isSubgroupMagicRectangle_karthikLiftGrid h4 hm hk)

/-! #### Errata Witnesses for Lemma 4.5 -/

/-- Literal `A_t = M + t * 64 * I` grid from the prose typo in `main.tex` line 1004 for
`(m, k) = (8, 3)` with `M = example44Step3`. -/
@[expose] def proseIdentityLiftGrid (i : Fin 8) (c : Fin 24) : ZMod 192 :=
  let p := (@colBlockEquiv 3 8 (by omega)).symm c
  ((example44Step3 i p.2).val : ZMod 192) +
    if i = p.2 then (p.1.1 : ZMod 192) * 64 else 0

/-- The prose `m^2 I + A_{i-1}` formula duplicates entry `16` at `(0, 1)` and `(0, 9)`, failing
injectivity and therefore failing `IsSubgroupMagicRectangle`. -/
theorem proseIdentityLiftGrid_not_injective :
    ¬ Function.Injective (Function.uncurry proseIdentityLiftGrid) := by
  intro hinj
  have h01 : proseIdentityLiftGrid 0 1 = 16 := by
    simp only [proseIdentityLiftGrid, colBlockEquiv, Equiv.coe_fn_symm_mk]
    decide
  have h09 : proseIdentityLiftGrid 0 9 = 16 := by
    simp only [proseIdentityLiftGrid, colBlockEquiv, Equiv.coe_fn_symm_mk]
    decide
  have hpair := @hinj (0, 1) (0, 9) (h01.trans h09.symm)
  exact absurd (Prod.mk.inj hpair).2 (by decide)

theorem not_isSubgroupMagicRectangle_proseIdentityLiftGrid
    (H₁ H₂ : AddSubgroup (ZMod 192)) :
    ¬ Additive.IsSubgroupMagicRectangle 8 24 H₁ H₂ proseIdentityLiftGrid :=
  fun h ↦ proseIdentityLiftGrid_not_injective h.bijective.injective

/-- For `(m, k) = (12, 3)` (`gcd(12, 3) = 3 > 1`), `12^3 = 1728 ≡ 0 (mod 432)`, so the uniform
`m^2 J` lift `uniformLiftGrid` has equal column sums at columns `0` and `12` and fails
`IsSubgroupMagicRectangle`. -/
theorem not_exists_smr_uniformLiftGrid_twelve_three :
    ¬ ∃ H₁ H₂ : AddSubgroup (ZMod (3 * (12 * 12))),
      Additive.IsSubgroupMagicRectangle 12 (3 * 12) H₁ H₂
        (uniformLiftGrid (by omega : 0 < 12) (karthikFourGrid 12)) := by
  rintro ⟨H₁, H₂, h⟩
  have hcol :
      (∑ i : Fin 12, uniformLiftGrid (by omega : 0 < 12) (karthikFourGrid 12) i
        (⟨0, by omega⟩ : Fin (3 * 12))) =
      (∑ i : Fin 12, uniformLiftGrid (by omega : 0 < 12) (karthikFourGrid 12) i
        (⟨12, by omega⟩ : Fin (3 * 12))) := by
    have hc0 : (⟨0, by omega⟩ : Fin (3 * 12)) =
        colBlockEquiv (by omega : 0 < 12) (⟨0, by omega⟩, ⟨0, by omega⟩) := by
      ext; dsimp [colBlockEquiv]
    have hc12 : (⟨12, by omega⟩ : Fin (3 * 12)) =
        colBlockEquiv (by omega : 0 < 12) (⟨1, by omega⟩, ⟨0, by omega⟩) := by
      ext; dsimp [colBlockEquiv]
    rw [hc0, hc12]
    simp_rw [uniformLiftGrid, blockLiftGrid_apply_colBlock, Equiv.refl_apply,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h12 : (12 : ZMod (3 * (12 * 12))) * 144 = 0 := by decide
    simp [h12]
  have h12_eq := h.injective_colSum hcol
  exact absurd (congrArg Fin.val h12_eq) (by decide)

/-! #### Example 4.6: Explicit `8 × 24` Construction over `ZMod 192` -/

/-- Explicit `8 × 24` subgroup magic rectangle over `ZMod 192` displayed in Example 4.6
(`main.tex` lines 1091–1098, with cell `(6, 23)` corrected from the typographical `176` to
`58 + 128 = 186`). -/
@[expose] def example46Grid (i : Fin 8) (j : Fin 24) : ZMod 192 :=
  let row : List ℕ := match i.1 with
    | 0 => [33, 16, 17, 32, 61, 48, 49, 64, 97, 80, 81, 96, 125, 112, 113, 128,
        161, 144, 145, 160, 189, 176, 177, 192]
    | 1 => [2, 47, 18, 31, 34, 51, 50, 63, 66, 111, 82, 95, 98, 115, 114, 127,
        130, 175, 146, 159, 162, 179, 178, 191]
    | 2 => [3, 14, 15, 30, 35, 46, 19, 62, 67, 78, 79, 94, 99, 110, 83, 126,
        131, 142, 143, 158, 163, 174, 147, 190]
    | 3 => [4, 13, 20, 1, 36, 45, 52, 29, 68, 77, 84, 65, 100, 109, 116, 93,
        132, 141, 148, 129, 164, 173, 180, 157]
    | 4 => [57, 12, 21, 28, 37, 44, 53, 60, 121, 76, 85, 92, 101, 108, 117, 124,
        185, 140, 149, 156, 165, 172, 181, 188]
    | 5 => [6, 55, 22, 27, 38, 43, 54, 59, 70, 119, 86, 91, 102, 107, 118, 123,
        134, 183, 150, 155, 166, 171, 182, 187]
    | 6 => [7, 10, 23, 26, 39, 42, 11, 58, 71, 74, 87, 90, 103, 106, 75, 122,
        135, 138, 151, 154, 167, 170, 139, 186]
    | _ => [8, 9, 24, 25, 40, 41, 56, 5, 72, 73, 88, 89, 104, 105, 120, 69,
        136, 137, 152, 153, 168, 169, 184, 133]
  (row.getD j.1 0 : ZMod 192)

/-- `example46Grid` agrees entrywise with the `{1, ..., 64}` block-shift lift of
`example44Step3`. -/
theorem example46Grid_eq_lift (i : Fin 8) (c : Fin 24) :
    example46Grid i c =
      (((if (example44Step3 i ⟨c.1 % 8, Nat.mod_lt c.1 (by omega)⟩).val = 0 then 64
        else (example44Step3 i ⟨c.1 % 8, Nat.mod_lt c.1 (by omega)⟩).val) +
        64 * (c.1 / 8) : ℕ) : ZMod 192) := by
  fin_cases i <;> fin_cases c <;> decide

/-- Example 4.6 (`main.tex` line 1097): leaving printed `176` at `(6, 23)` duplicates `(0, 21)`,
failing bijectivity and `IsSubgroupMagicRectangle`. -/
theorem erratum_ex46_printed_cell_fails (H₁ H₂ : AddSubgroup (ZMod 192)) :
    let printed : Fin 8 → Fin 24 → ZMod 192 :=
      fun i j ↦ if i = 6 ∧ j = 23 then 176 else example46Grid i j
    printed 0 21 = 176 ∧ printed 6 23 = 176 ∧
      ¬ Additive.IsSubgroupMagicRectangle 8 24 H₁ H₂ printed := by
  intro printed
  refine ⟨by decide, by decide, fun h ↦ ?_⟩
  have heq : ((0, 21) : Fin 8 × Fin 24) = (6, 23) :=
    h.bijective.1 (by decide : printed 0 21 = printed 6 23)
  revert heq; decide

private lemma setRange_fin_mul_eq_zmultiples {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Set.range (fun i : Fin a ↦ (i.1 : ZMod (a * b)) * (b : ZMod (a * b))) =
      (AddSubgroup.zmultiples (b : ZMod (a * b)) : Set (ZMod (a * b))) := by
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  ext x; simp only [Set.mem_range, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨(i.1 : ℤ), by simpa [zsmul_eq_mul] using hi⟩, ?_⟩
  rintro ⟨z, rfl⟩
  have ha_int : (0 : ℤ) < (a : ℤ) := Nat.cast_pos.mpr ha
  refine ⟨⟨(z % (a : ℤ)).toNat, by have := Int.emod_lt_of_pos z ha_int; omega⟩, ?_⟩
  have hcast : (((z % (a : ℤ)).toNat : ℕ) : ℤ) = z % (a : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z ha_int.ne')
  have hab : (a : ℤ) • (b : ZMod (a * b)) = 0 := by
    rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]
  calc ((((z % (a : ℤ)).toNat : ℕ) : ZMod (a * b)) * (b : ZMod (a * b)))
      = ((a : ℤ) * (z / (a : ℤ)) + z % (a : ℤ)) • (b : ZMod (a * b)) := by
        rw [add_zsmul, mul_comm (a : ℤ), mul_zsmul, hab, smul_zero, zero_add,
          ← Int.cast_natCast, hcast, zsmul_eq_mul]
    _ = z • (b : ZMod (a * b)) := by rw [Int.mul_ediv_add_emod]

/-- Verification of Example 4.6: `example46Grid` is an `8 × 24` subgroup magic rectangle over
`ZMod 192` with row subgroup `AddSubgroup.zmultiples (24 : ZMod 192)` and column subgroup
`AddSubgroup.zmultiples (8 : ZMod 192)`. -/
theorem example46_isSMR :
    Additive.IsSubgroupMagicRectangle 8 24
      (AddSubgroup.zmultiples (24 : ZMod 192))
      (AddSubgroup.zmultiples (8 : ZMod 192))
      example46Grid := by
  have hinj : Function.Injective (Function.uncurry example46Grid) := by
    rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ heq
    change example46Grid i₁ c₁ = example46Grid i₂ c₂ at heq
    rw [example46Grid_eq_lift i₁ c₁, example46Grid_eq_lift i₂ c₂] at heq
    set j₁ : Fin 8 := ⟨c₁.1 % 8, Nat.mod_lt c₁.1 (by omega)⟩
    set j₂ : Fin 8 := ⟨c₂.1 % 8, Nat.mod_lt c₂.1 (by omega)⟩
    set v₁ := (example44Step3 i₁ j₁).val
    set v₂ := (example44Step3 i₂ j₂).val
    set a₁ := if v₁ = 0 then 64 else v₁
    set a₂ := if v₂ = 0 then 64 else v₂
    have hv1 : v₁ < 64 := (example44Step3 i₁ j₁).val_lt
    have hv2 : v₂ < 64 := (example44Step3 i₂ j₂).val_lt
    have ha₁ : 1 ≤ a₁ ∧ a₁ ≤ 64 := by dsimp [a₁]; split_ifs <;> omega
    have ha₂ : 1 ≤ a₂ ∧ a₂ ≤ 64 := by dsimp [a₂]; split_ifs <;> omega
    have hc₁ : c₁.1 / 8 < 3 := by omega
    have hc₂ : c₂.1 / 8 < 3 := by omega
    have h1 : ∀ a q : ℕ, 1 ≤ a → ((a - 1 + 64 * q : ℕ) : ZMod 192) + ((1 : ℕ) : ZMod 192) =
        ((a + 64 * q : ℕ) : ZMod 192) := fun a q ha ↦ by rw [← Nat.cast_add]; congr 1; omega
    have hsub_eq : ((a₁ - 1 + 64 * (c₁.1 / 8) : ℕ) : ZMod 192) =
        ((a₂ - 1 + 64 * (c₂.1 / 8) : ℕ) : ZMod 192) :=
      add_right_cancel (((h1 a₁ (c₁.1 / 8) ha₁.1).trans heq).trans (h1 a₂ (c₂.1 / 8) ha₂.1).symm)
    have hval := congrArg ZMod.val hsub_eq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have ha_eq : a₁ = a₂ := by omega
    have hq_eq : c₁.1 / 8 = c₂.1 / 8 := by omega
    have hv_eq : v₁ = v₂ := by dsimp [a₁, a₂] at ha_eq; split_ifs at ha_eq <;> omega
    have h44 : example44Step3 i₁ j₁ = example44Step3 i₂ j₂ := ZMod.val_injective 64 hv_eq
    have hij :=
      @Function.Bijective.injective _ _ _ example44_isSMR.bijective (i₁, j₁) (i₂, j₂) h44
    obtain ⟨rfl, hj⟩ := Prod.mk.inj hij
    have hmod : c₁.1 % 8 = c₂.1 % 8 := congrArg Fin.val hj
    exact Prod.ext rfl
      (Fin.ext (by rw [← Nat.div_add_mod c₁.1 8, ← Nat.div_add_mod c₂.1 8, hq_eq, hmod]))
  have hbij : Function.Bijective (Function.uncurry example46Grid) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card]
  have hrow_fin : (Finset.univ.image (fun i : Fin 8 ↦ ∑ c : Fin 24, example46Grid i c)) =
      Finset.univ.image (fun i : Fin 8 ↦ (i.1 : ZMod 192) * 24) := by decide
  have hcol_fin : (Finset.univ.image (fun c : Fin 24 ↦ ∑ i : Fin 8, example46Grid i c)) =
      Finset.univ.image (fun c : Fin 24 ↦ (c.1 : ZMod 192) * 8) := by decide
  rw [Additive.isSubgroupMagicRectangle_iff]
  refine ⟨hbij, ?_, ?_, ?_, ?_⟩
  · rw [setRange_eq_coe_image_univ, hrow_fin, ← setRange_eq_coe_image_univ]
    simpa using setRange_fin_mul_eq_zmultiples (a := 8) (b := 24) (by omega) (by omega)
  · rw [Nat.card_eq_fintype_card, Fintype.card_zmultiples]
    change addOrderOf ((24 : ℕ) : ZMod 192) = 8
    rw [ZMod.addOrderOf_coe 24 (by decide)]; decide
  · rw [setRange_eq_coe_image_univ, hcol_fin, ← setRange_eq_coe_image_univ]
    simpa using setRange_fin_mul_eq_zmultiples (a := 24) (b := 8) (by omega) (by omega)
  · rw [Nat.card_eq_fintype_card, Fintype.card_zmultiples]
    change addOrderOf ((8 : ℕ) : ZMod 192) = 24
    rw [ZMod.addOrderOf_coe 8 (by decide)]; decide

/-- Example 4.6 induces a `(192, 8, 24)`-MBPD over `ZMod 192`. -/
theorem example46_isZModMBPD :
    IsZModMBPD 192 8 24 (rowBlocksOfGrid example46Grid) (colBlocksOfGrid example46Grid) :=
  IsZModMBPD.ofSMR (by omega) (by omega) rfl example46_isSMR

/-! ### Theorem 4.8 & Erratum E3: Chinese Remainder Construction -/

/-- Chinese remainder array `φ(i, j) = i * lam + j * κ` in `ZMod ν` (`main.tex` line 1139). -/
@[expose] def crtZModGrid (ν κ lam : ℕ) (i : Fin κ) (j : Fin lam) : ZMod ν :=
  (i.1 : ZMod ν) * (lam : ZMod ν) + (j.1 : ZMod ν) * (κ : ZMod ν)

/-- Row-block family `𝒜` of `crtZModGrid ν κ lam`. -/
@[expose] def crtRowBlocks (ν κ lam : ℕ) : Finset (Finset (ZMod ν)) :=
  rowBlocksOfGrid (crtZModGrid ν κ lam)

/-- Column-block family `ℬ` of `crtZModGrid ν κ lam`. -/
@[expose] def crtColBlocks (ν κ lam : ℕ) : Finset (Finset (ZMod ν)) :=
  colBlocksOfGrid (crtZModGrid ν κ lam)

private lemma injective_crtZModGrid {κ lam : ℕ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hcop : Nat.Coprime κ lam) :
    Function.Injective (Function.uncurry (crtZModGrid (κ * lam) κ lam)) := by
  have : NeZero (κ * lam) := ⟨(Nat.mul_pos hκ hlam).ne'⟩
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  change (i₁.1 : ZMod (κ * lam)) * (lam : ZMod (κ * lam)) +
      (j₁.1 : ZMod (κ * lam)) * (κ : ZMod (κ * lam)) =
    (i₂.1 : ZMod (κ * lam)) * (lam : ZMod (κ * lam)) +
      (j₂.1 : ZMod (κ * lam)) * (κ : ZMod (κ * lam)) at heq
  have hcast : (((((i₁.1 : ℤ) - i₂.1) * lam + ((j₁.1 : ℤ) - j₂.1) * κ) : ℤ) :
      ZMod (κ * lam)) = 0 := by
    push_cast at heq ⊢
    linear_combination heq
  have hdvd := (CharP.intCast_eq_zero_iff (ZMod (κ * lam)) (κ * lam) _).mp hcast
  have hdvd_i_mul : (κ : ℤ) ∣ ((i₁.1 : ℤ) - i₂.1) * lam := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q * lam - ((j₁.1 : ℤ) - j₂.1), ?_⟩
    push_cast at hq
    linear_combination hq
  have hdvd_i : (κ : ℤ) ∣ (i₁.1 : ℤ) - i₂.1 :=
    (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_right hdvd_i_mul
  have hi_val : i₁.1 = i₂.1 := fin_val_eq_of_dvd_sub hdvd_i
  have hdvd_j_mul : (lam : ℤ) ∣ ((j₁.1 : ℤ) - j₂.1) * κ := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q * κ - ((i₁.1 : ℤ) - i₂.1), ?_⟩
    push_cast at hq
    linear_combination hq
  have hdvd_j : (lam : ℤ) ∣ (j₁.1 : ℤ) - j₂.1 :=
    (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_right hdvd_j_mul
  have hj_val : j₁.1 = j₂.1 := fin_val_eq_of_dvd_sub hdvd_j
  exact Prod.ext (Fin.ext hi_val) (Fin.ext hj_val)

private lemma two_mul_sum_fin (n : ℕ) : 2 * (∑ j : Fin n, j.1) = n * (n - 1) := by
  have hpair : (∑ j : Fin n, j.1) + ∑ j : Fin n, (n - 1 - j.1) = ∑ _j : Fin n, (n - 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by have := j.isLt; omega
  let rev : Fin n ≃ Fin n :=
    ⟨fun j ↦ ⟨n - 1 - j.1, by have := j.isLt; omega⟩,
     fun j ↦ ⟨n - 1 - j.1, by have := j.isLt; omega⟩,
     fun j ↦ by ext; dsimp; have := j.isLt; omega,
     fun j ↦ by ext; dsimp; have := j.isLt; omega⟩
  have hrev : (∑ j : Fin n, (n - 1 - j.1)) = ∑ j : Fin n, j.1 :=
    Fintype.sum_bijective rev rev.bijective _ _ (fun _ ↦ rfl)
  rwa [hrev, ← two_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hpair

private lemma sum_fin_mul_eq_zero_of_odd_zmod {κ lam : ℕ} (hlam : Odd lam) :
    (∑ j : Fin lam, (j.1 : ZMod (κ * lam))) * (κ : ZMod (κ * lam)) = 0 := by
  have : NeZero lam := ⟨hlam.pos.ne'⟩
  rw [Finset.sum_mul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin lam))]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_involution
    (fun j hj ↦ ⟨lam - j.1, by
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have : 0 < j.1 := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
      omega⟩)
    ?_ ?_ ?_ ?_
  · intro j hj
    have hj_le : j.1 ≤ lam := j.isLt.le
    calc (j.1 : ZMod (κ * lam)) * (κ : ZMod (κ * lam)) +
          ((lam - j.1 : ℕ) : ZMod (κ * lam)) * (κ : ZMod (κ * lam))
        = ((j.1 : ZMod (κ * lam)) + ((lam - j.1 : ℕ) : ZMod (κ * lam))) *
            (κ : ZMod (κ * lam)) := (add_mul _ _ _).symm
      _ = (lam : ZMod (κ * lam)) * (κ : ZMod (κ * lam)) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le hj_le]
      _ = ((κ * lam : ℕ) : ZMod (κ * lam)) := by rw [← Nat.cast_mul, Nat.mul_comm]
      _ = 0 := ZMod.natCast_self (κ * lam)
  · intro j _ _ heq
    have hval : lam - j.1 = j.1 := congrArg Fin.val heq
    obtain ⟨u, rfl⟩ := hlam
    omega
  · intro j hj
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h0
    have : lam - j.1 = 0 := congrArg Fin.val h0
    have := j.isLt
    omega
  · intro j hj
    apply Fin.ext
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
    have hj_lt : j.1 < lam := j.isLt
    change lam - (lam - j.1) = j.1
    omega

private lemma crt_row_cond_iff {κ lam : ℕ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hcop : Nat.Coprime κ lam) :
    ((Finset.univ.image (fun i : Fin κ ↦ ∑ j : Fin lam, crtZModGrid (κ * lam) κ lam i j)) =
      (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ZMod (κ * lam)))) ↔ Odd lam := by
  have : NeZero (κ * lam) := ⟨(Nat.mul_pos hκ hlam).ne'⟩
  constructor
  · intro hrow
    by_contra hnot_odd
    have hlam_even : Even lam := Nat.not_odd_iff_even.mp hnot_odd
    obtain ⟨q, rfl⟩ := hlam_even
    have hq : 0 < q := by omega
    have hκ_odd : Odd κ := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨u, rfl⟩
      have hdvd : 2 ∣ Nat.gcd (u + u) (q + q) := Nat.dvd_gcd ⟨u, by ring⟩ ⟨q, by ring⟩
      rw [hcop.gcd_eq_one] at hdvd
      omega
    have hsum0 : (∑ j : Fin (q + q), crtZModGrid (κ * (q + q)) κ (q + q) ⟨0, hκ⟩ j) =
        ((q * (q + q - 1) * κ : ℕ) : ZMod (κ * (q + q))) := by
      simp_rw [crtZModGrid]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      rw [← Finset.sum_mul, ← Nat.cast_sum, ← Nat.cast_mul]
      have hsum_nat : (∑ j : Fin (q + q), j.1) = q * (q + q - 1) := by
        have h2 : 2 * (∑ j : Fin (q + q), j.1) = 2 * (q * (q + q - 1)) := by
          rw [two_mul_sum_fin]; ring
        exact Nat.eq_of_mul_eq_mul_left (by omega) h2
      rw [hsum_nat]
    have hmem : (∑ j : Fin (q + q), crtZModGrid (κ * (q + q)) κ (q + q) ⟨0, hκ⟩ j) ∈
        (Finset.range κ).image (fun i ↦ (((i + 1) * (q + q) : ℕ) : ZMod (κ * (q + q)))) := by
      rw [← hrow]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    rw [hsum0] at hi
    have hcast : (((((q * (q + q - 1) * κ : ℕ) : ℤ) -
        (((i + 1) * (q + q) : ℕ) : ℤ) : ℤ) : ZMod (κ * (q + q)))) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero, hi]
    have hdvd := (CharP.intCast_eq_zero_iff (ZMod (κ * (q + q))) (κ * (q + q)) _).mp hcast
    obtain ⟨w, hw⟩ := hdvd
    have hq_pos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
    have hdiv_q : ((q + q - 1 : ℕ) : ℤ) * (κ : ℤ) - 2 * ((i + 1 : ℕ) : ℤ) =
        2 * (κ : ℤ) * w := by
      apply mul_left_cancel₀ hq_pos.ne'
      calc (q : ℤ) * (((q + q - 1 : ℕ) : ℤ) * (κ : ℤ) - 2 * ((i + 1 : ℕ) : ℤ))
          = ((q * (q + q - 1) * κ : ℕ) : ℤ) - (((i + 1) * (q + q) : ℕ) : ℤ) := by
            push_cast; ring
        _ = ((κ * (q + q) : ℕ) : ℤ) * w := hw
        _ = (q : ℤ) * (2 * (κ : ℤ) * w) := by push_cast; ring
    obtain ⟨u, rfl⟩ := hκ_odd
    have hq1 : ((q + q - 1 : ℕ) : ℤ) = 2 * (q : ℤ) - 1 := by omega
    push_cast at hdiv_q
    rw [hq1] at hdiv_q
    have : 2 * (2 * (q : ℤ) * (u : ℤ) + (q : ℤ) - (u : ℤ) - (i : ℤ) - 2 -
        (2 * (u : ℤ) + 1) * w) + 1 = 0 := by linear_combination hdiv_q
    omega
  · intro hlam_odd
    have hformula : ∀ i : Fin κ,
        (∑ j : Fin lam, crtZModGrid (κ * lam) κ lam i j) =
          (i.1 : ZMod (κ * lam)) * (lam : ZMod (κ * lam)) * (lam : ZMod (κ * lam)) := by
      intro i
      simp_rw [crtZModGrid, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
        sum_fin_mul_eq_zero_of_odd_zmod (κ := κ) hlam_odd, add_zero]
      ring
    have hinj : Function.Injective
        (fun i : Fin κ ↦ ∑ j : Fin lam, crtZModGrid (κ * lam) κ lam i j) := by
      intro i₁ i₂ heq
      dsimp only at heq
      rw [hformula i₁, hformula i₂] at heq
      have hcast : (((((i₁.1 : ℤ) - i₂.1) * (lam : ℤ)) * (lam : ℤ) : ℤ) :
          ZMod (κ * lam)) = 0 := by
        push_cast at heq ⊢
        linear_combination heq
      have hdvd := (CharP.intCast_eq_zero_iff (ZMod (κ * lam)) (κ * lam) _).mp hcast
      have hdvd_k1 : (κ : ℤ) ∣ (((i₁.1 : ℤ) - i₂.1) * (lam : ℤ)) * (lam : ℤ) :=
        dvd_trans ⟨(lam : ℤ), by push_cast; rfl⟩ hdvd
      have hdvd_k2 : (κ : ℤ) ∣ ((i₁.1 : ℤ) - i₂.1) * (lam : ℤ) :=
        (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_right hdvd_k1
      have hdvd_i : (κ : ℤ) ∣ (i₁.1 : ℤ) - i₂.1 :=
        (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_right hdvd_k2
      exact Fin.ext (fin_val_eq_of_dvd_sub hdvd_i)
    let H := AddSubgroup.zmultiples (lam : ZMod (κ * lam))
    have hmemH : ∀ i : Fin κ, (∑ j : Fin lam, crtZModGrid (κ * lam) κ lam i j) ∈ H := by
      intro i
      rw [hformula i, AddSubgroup.mem_zmultiples_iff]
      refine ⟨((i.1 * lam : ℕ) : ℤ), ?_⟩
      rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc]
    let f : Fin κ → H := fun i ↦ ⟨∑ j : Fin lam, crtZModGrid (κ * lam) κ lam i j, hmemH i⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ hinj (congrArg Subtype.val h)
    have hcard : Fintype.card (Fin κ) = Fintype.card H := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
        Additive.natCard_zmultiples_zmod_mul_right hκ hlam]
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
    apply Finset.coe_injective
    rw [coe_image_range_mul_eq_zmultiples hκ hlam]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, SetLike.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact hmemH i
    · intro hx
      obtain ⟨i, hi⟩ := hf_bij.surjective ⟨x, hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩

private lemma crt_col_image_eq_swap {N κ lam : ℕ} (h : N = lam * κ) :
    (Finset.univ.image (fun j : Fin lam ↦ ∑ i : Fin κ, crtZModGrid N κ lam i j) =
      (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ZMod N))) ↔
    (Finset.univ.image (fun j : Fin lam ↦ ∑ i : Fin κ, crtZModGrid (lam * κ) lam κ j i) =
      (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ZMod (lam * κ)))) := by
  subst h
  have heq : (fun j : Fin lam ↦ ∑ i : Fin κ, crtZModGrid (lam * κ) κ lam i j) =
      fun j : Fin lam ↦ ∑ i : Fin κ, crtZModGrid (lam * κ) lam κ j i := by
    ext j
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [crtZModGrid, add_comm]
  rw [heq]

/-- **Theorem 4.8 (sharp characterization & Erratum E3 repair)**: when `0 < κ`, `0 < λ`,
`ν = κ * λ`, and `Nat.Coprime κ λ`, the Chinese remainder partition
`(crtRowBlocks ν κ lam, crtColBlocks ν κ lam)` is a `(ν, κ, λ)`-MBPD over `ZMod ν` if and only
if both `κ` and `λ` are odd. -/
theorem isZModMBPD_crtZMod_iff {ν κ lam : ℕ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hν : ν = κ * lam) (hcop : Nat.Coprime κ lam) :
    IsZModMBPD ν κ lam (crtRowBlocks ν κ lam) (crtColBlocks ν κ lam) ↔ Odd κ ∧ Odd lam := by
  subst hν
  have hinj := injective_crtZModGrid hκ hlam hcop
  have hrow_elt_inj :
      ∀ i : Fin κ, Function.Injective (fun j : Fin lam ↦ crtZModGrid (κ * lam) κ lam i j) :=
    fun i j₁ j₂ hj ↦ (Prod.mk.inj (@hinj (i, j₁) (i, j₂) hj)).2
  have hcol_elt_inj :
      ∀ j : Fin lam, Function.Injective (fun i : Fin κ ↦ crtZModGrid (κ * lam) κ lam i j) :=
    fun j i₁ i₂ hi ↦ (Prod.mk.inj (@hinj (i₁, j) (i₂, j) hi)).1
  have hrow_sum_eq : (crtRowBlocks (κ * lam) κ lam).image (fun A ↦ ∑ a ∈ A, a) =
      Finset.univ.image (fun i : Fin κ ↦ ∑ j : Fin lam, crtZModGrid (κ * lam) κ lam i j) := by
    dsimp [crtRowBlocks, rowBlocksOfGrid]
    rw [Finset.image_image]
    refine Finset.image_congr fun i _ ↦ ?_
    exact Finset.sum_image (fun j₁ _ j₂ _ hj ↦ hrow_elt_inj i hj)
  have hcol_sum_eq : (crtColBlocks (κ * lam) κ lam).image (fun B ↦ ∑ b ∈ B, b) =
      Finset.univ.image (fun j : Fin lam ↦ ∑ i : Fin κ, crtZModGrid (κ * lam) κ lam i j) := by
    dsimp [crtColBlocks, colBlocksOfGrid]
    rw [Finset.image_image]
    refine Finset.image_congr fun j _ ↦ ?_
    exact Finset.sum_image (fun i₁ _ i₂ _ hi ↦ hcol_elt_inj j hi)
  constructor
  · intro hmbpd
    refine ⟨?_, ?_⟩
    · have hcol := hmbpd.image_sum_colBlocks
      rw [hcol_sum_eq, crt_col_image_eq_swap (Nat.mul_comm κ lam)] at hcol
      exact (crt_row_cond_iff hlam hκ hcop.symm).mp hcol
    · have hrow := hmbpd.image_sum_rowBlocks
      rw [hrow_sum_eq] at hrow
      exact (crt_row_cond_iff hκ hlam hcop).mp hrow
  · rintro ⟨hκ_odd, hlam_odd⟩
    refine IsZModMBPD.of_grid hκ hlam rfl (crtZModGrid (κ * lam) κ lam) hinj
      ((crt_row_cond_iff hκ hlam hcop).mpr hlam_odd) ?_
    rw [crt_col_image_eq_swap (Nat.mul_comm κ lam)]
    exact (crt_row_cond_iff hlam hκ hcop.symm).mpr hκ_odd

/-- Bundled Chinese remainder `(κ * λ, κ, λ)`-MBPD over `ZMod (κ * λ)` when `Nat.Coprime κ λ`
and both `κ` and `λ` are odd. -/
def crtMBPD {κ lam : ℕ} (hcop : Nat.Coprime κ lam) (hκ : Odd κ) (hlam : Odd lam) :
    ZModMBPD (κ * lam) κ lam where
  rowBlocks := crtRowBlocks (κ * lam) κ lam
  colBlocks := crtColBlocks (κ * lam) κ lam
  isZModMBPD := (isZModMBPD_crtZMod_iff hκ.pos hlam.pos rfl hcop).mpr ⟨hκ, hlam⟩

/-! #### Erratum E3 Concrete Counterexamples for Theorem 4.8 -/

/-- For `(κ, λ) = (2, 3)` (`gcd(2, 3) = 1`), the column-block sums of `crtColBlocks 6 2 3` form
`{1, 3, 5}` instead of `{0, 2, 4}` in `ZMod 6`. -/
theorem crt_two_three_colSums :
    zmodColSums (crtColBlocks 6 2 3) = {1, 3, 5} := by
  decide

/-- The Chinese remainder construction fails on `(κ, λ) = (2, 3)` (`ν = 6`). -/
theorem not_isZModMBPD_crt_two_three :
    ¬ IsZModMBPD 6 2 3 (crtRowBlocks 6 2 3) (crtColBlocks 6 2 3) := by
  rw [isZModMBPD_crtZMod_iff (ν := 6) (κ := 2) (lam := 3) (by omega) (by omega) rfl (by decide)]
  decide

/-- No `(6, 2, 3)`-MBPD exists over `ZMod 6` by any construction (via Lemma 4.1 and the Combe–Nelson
parity obstruction). -/
theorem not_exists_isZModMBPD_six_two_three :
    ¬ ∃ 𝒜 ℬ, IsZModMBPD 6 2 3 𝒜 ℬ := by
  rintro ⟨𝒜, ℬ, h⟩
  obtain ⟨S, hS⟩ := h.toSMR
  exact Additive.not_exists_isSubgroupMagicRectangle_two_three_zmod_six ⟨_, _, S, hS⟩

/-- For `(κ, λ) = (3, 4)` (`gcd(3, 4) = 1`), the row-block sums of `crtRowBlocks 12 3 4` form
`{2, 6, 10}` instead of `{0, 4, 8}` in `ZMod 12`. -/
theorem crt_three_four_rowSums :
    zmodRowSums (crtRowBlocks 12 3 4) = {2, 6, 10} := by
  decide

/-- The Chinese remainder construction fails on `(κ, λ) = (3, 4)` (`ν = 12`). -/
theorem not_isZModMBPD_crt_three_four :
    ¬ IsZModMBPD 12 3 4 (crtRowBlocks 12 3 4) (crtColBlocks 12 3 4) := by
  rw [isZModMBPD_crtZMod_iff (ν := 12) (κ := 3) (lam := 4) (by omega) (by omega) rfl (by decide)]
  decide

end Papers.arxiv_2607_18087
