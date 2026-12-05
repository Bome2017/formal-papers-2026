module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Wu and Hengyun Yang, "Local Derivations
   on a Block-type Lie Algebra", arXiv:2607.23102, https://arxiv.org/abs/2607.23102. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23102.Basic

/-!
# Derivations of the Block-Type Lie Algebra

This module classifies all Lie derivations of the Block-type Lie algebra
`Papers.arxiv_2607_23102.BlockTypeLie K` over any field `K` of characteristic zero: the center is
trivial, the adjoint map `ad` is injective, and every derivation decomposes uniquely as the sum of
an inner derivation and a scalar multiple of the canonical outer grading derivation `outerDerD0 K`,
yielding the direct-sum decomposition `Der(B) = ad(B) ⊕ K D₀` (specialized also to `ℂ`), together
with a local-derivation unpacking lemma.

## Main declarations

* `Papers.arxiv_2607_23102.BlockTypeLie.center_eq_bot`: triviality of the center of
  `BlockTypeLie R` over any integral domain `R` of characteristic zero.
* `Papers.arxiv_2607_23102.BlockTypeLie.ad_injective`: injectivity of
  `LieDerivation.ad R (BlockTypeLie R)`.
* `Papers.arxiv_2607_23102.BlockTypeLie.ad_add_smul_outerDerD0_inj`: injectivity of
  `(v, d) ↦ ad v + d • D₀`.
* `Papers.arxiv_2607_23102.BlockTypeLie.exists_der_decomp`: every derivation of `BlockTypeLie K`
  over a field `K` of characteristic zero has the form `ad v + d • outerDerD0 K`.
* `Papers.arxiv_2607_23102.BlockTypeLie.existsUnique_der_decomp`: uniqueness of the pair `(v, d)`.
* `Papers.arxiv_2607_23102.BlockTypeLie.isCompl_innerIdeal_span_outerDerD0`: complementarity
  `IsCompl (LieDerivation.innerIdeal K (BlockTypeLie K)).toSubmodule`
  `(Submodule.span K {outerDerD0 K})`.
* `Papers.arxiv_2607_23102.BlockTypeLie.exists_der_decomp_complex`,
  `Papers.arxiv_2607_23102.BlockTypeLie.isCompl_innerIdeal_span_outerDerD0_complex`:
  specializations to `ℂ`.
* `Papers.arxiv_2607_23102.BlockTypeLie.exists_ad_add_smul_outerDerD0`: unpacking of a local
  derivation at any element of `BlockTypeLie K` as `⁅v, u⁆ + d • outerDerD0 K u`.

## Source correspondence

In `local_derivations_on_a_Block-type_Lie_algebra.tex`:
* `lem-der`: `Papers.arxiv_2607_23102.BlockTypeLie.center_eq_bot`,
  `Papers.arxiv_2607_23102.BlockTypeLie.ad_injective`,
  `Papers.arxiv_2607_23102.BlockTypeLie.exists_der_decomp`,
  `Papers.arxiv_2607_23102.BlockTypeLie.existsUnique_der_decomp`,
  `Papers.arxiv_2607_23102.BlockTypeLie.isCompl_innerIdeal_span_outerDerD0`,
  `Papers.arxiv_2607_23102.BlockTypeLie.exists_der_decomp_complex`,
  `Papers.arxiv_2607_23102.BlockTypeLie.isCompl_innerIdeal_span_outerDerD0_complex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23102

namespace BlockTypeLie

private lemma cast_add_one_ne_zero {R : Type*} [Ring R] [CharZero R] (k : ℕ) :
    (k : R) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero k

section CenterAndInner

/-- Over any integral domain `R` of characteristic zero, `BlockTypeLie R` has trivial
center. -/
@[simp] theorem center_eq_bot (R : Type*) [CommRing R] [IsDomain R] [CharZero R] :
    LieAlgebra.center R (BlockTypeLie R) = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]
  intro v hv
  rw [LieModule.mem_maxTrivSubmodule] at hv
  apply ext_coeff
  intro α i
  rw [coeff_zero]
  by_cases hα : α = 0
  · subst hα
    have h0 : (⁅(basisElem 1 0 : BlockTypeLie R), v⁆).coeff 1 i = 0 := by
      rw [hv (basisElem 1 0), coeff_zero]
    rw [coeff_basisElem_lie] at h0
    simp only [Nat.zero_le, ↓reduceIte, sub_self, Nat.sub_zero, mul_zero, zero_sub, mul_one,
      Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one] at h0
    have hne : -((i : R) + 1) ≠ 0 := neg_ne_zero.mpr (cast_add_one_ne_zero i)
    exact (mul_eq_zero.mp h0).resolve_left hne
  · have h0 : (⁅(basisElem 0 0 : BlockTypeLie R), v⁆).coeff α i = 0 := by
      rw [hv (basisElem 0 0), coeff_zero]
    rw [coeff_basisElem_zero_zero_lie] at h0
    have hne : (α : R) ≠ 0 := Int.cast_ne_zero.mpr hα
    exact (mul_eq_zero.mp h0).resolve_left hne

/-- Over any integral domain `R` of characteristic zero, the adjoint derivation map
`LieDerivation.ad R (BlockTypeLie R)` is injective. -/
theorem ad_injective (R : Type*) [CommRing R] [IsDomain R] [CharZero R] :
    Function.Injective (LieDerivation.ad R (BlockTypeLie R)) :=
  LieDerivation.injective_ad_of_center_eq_bot (center_eq_bot R)

/-- Over any integral domain `R` of characteristic zero, the decomposition map
`(v, d) ↦ LieDerivation.ad R (BlockTypeLie R) v + d • outerDerD0 R` is injective. -/
theorem ad_add_smul_outerDerD0_inj {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {v₁ v₂ : BlockTypeLie R} {d₁ d₂ : R}
    (h : LieDerivation.ad R (BlockTypeLie R) v₁ + d₁ • outerDerD0 R =
      LieDerivation.ad R (BlockTypeLie R) v₂ + d₂ • outerDerD0 R) :
    v₁ = v₂ ∧ d₁ = d₂ := by
  have hsub : LieDerivation.ad R (BlockTypeLie R) (v₁ - v₂) + (d₁ - d₂) • outerDerD0 R = 0 := by
    rw [map_sub, sub_smul, sub_add_sub_comm, h, sub_self]
  have hd : d₁ - d₂ = 0 := by
    have h01 := congrArg (fun D : LieDerivation R (BlockTypeLie R) (BlockTypeLie R) ↦
      (D (basisElem 0 1)).coeff 0 1) hsub
    simp only [LieDerivation.add_apply, LieDerivation.smul_apply, LieDerivation.zero_apply,
      LieDerivation.ad_apply_apply, outerDerD0_basisElem, coeff_add, coeff_smul,
      coeff_basisElem_self, Nat.cast_one, mul_one, coeff_lie_basisElem_zero_left,
      coeff_zero] at h01
    simpa using h01
  have hd_eq : d₁ = d₂ := sub_eq_zero.mp hd
  have had : LieDerivation.ad R (BlockTypeLie R) v₁ = LieDerivation.ad R (BlockTypeLie R) v₂ := by
    rw [hd_eq] at h
    exact add_right_cancel h
  exact ⟨ad_injective R had, hd_eq⟩

end CenterAndInner

section DerivationClassification

private lemma coeff_sum_smul_basisElem {R : Type*} [CommRing R] (s : Finset (ℤ × ℕ))
    (g : ℤ × ℕ → R) (α : ℤ) (i : ℕ) :
    (∑ p ∈ s, g p • (basisElem p.1 p.2 : BlockTypeLie R)).coeff α i =
      if (α, i) ∈ s then g (α, i) else 0 := by
  classical
  rw [coeff_sum]
  split_ifs with hmem
  · rw [Finset.sum_eq_single (α, i)]
    · rw [coeff_smul, coeff_basisElem_self, mul_one]
    · intro p _ hp
      rw [coeff_smul, coeff_basisElem]
      have hne : ¬ (p.1 = α ∧ p.2 = i) := by
        rintro ⟨h1, h2⟩
        exact hp (Prod.ext h1 h2)
      simp [hne]
    · intro hnot; exact False.elim (hnot hmem)
  · apply Finset.sum_eq_zero
    intro p hp
    rw [coeff_smul, coeff_basisElem]
    have hne : ¬ (p.1 = α ∧ p.2 = i) := by
      rintro ⟨h1, h2⟩
      have hpeq : p = (α, i) := Prod.ext h1 h2
      exact hmem (hpeq ▸ hp)
    simp [hne]

private lemma coeff_sum_range_smul_basisElem_zero {R : Type*} [CommRing R] (N : ℕ)
    (g : ℕ → R) (α : ℤ) (i : ℕ) :
    (∑ k ∈ Finset.range N, g k • (basisElem 0 k : BlockTypeLie R)).coeff α i =
      if α = 0 ∧ i < N then g i else 0 := by
  classical
  rw [coeff_sum]
  split_ifs with h
  · rcases h with ⟨rfl, hi⟩
    rw [Finset.sum_eq_single i]
    · rw [coeff_smul, coeff_basisElem_self, mul_one]
    · intro k _ hk
      rw [coeff_smul, coeff_basisElem]
      simp [hk]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hi))
  · apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [coeff_smul, coeff_basisElem]
    have hne : ¬ ((0 : ℤ) = α ∧ k = i) := by
      rintro ⟨h1, h2⟩
      exact h ⟨h1.symm, h2 ▸ hk⟩
    simp [hne]

private lemma der_master_coeff_eq {K : Type*} [Field K]
    (D : LieDerivation K (BlockTypeLie K) (BlockTypeLie K))
    (α β : ℤ) (i j r : ℕ) :
    ((β * ((i : ℤ) + 1) - α * ((j : ℤ) + 1) : ℤ) : K) *
        (D (basisElem (α + β) (i + j))).coeff (α + β) r =
      (if i ≤ r then
        ((((i : ℤ) + 1) * β - (((r - i : ℕ) : ℤ) + 1) * α : ℤ) : K) *
          (D (basisElem β j)).coeff β (r - i)
      else 0) +
      (if j ≤ r then
        (((((r - j : ℕ) : ℤ) + 1) * β - ((j : ℤ) + 1) * α : ℤ) : K) *
          (D (basisElem α i)).coeff α (r - j)
      else 0) := by
  have hleib := congrArg (fun x : BlockTypeLie K ↦ x.coeff (α + β) r)
    (D.apply_lie_eq_add (basisElem α i) (basisElem β j))
  rw [lie_basisElem, map_smul, coeff_smul] at hleib
  rw [coeff_add, coeff_basisElem_lie, coeff_lie_basisElem] at hleib
  simp only [add_sub_cancel_left, add_sub_cancel_right] at hleib
  exact hleib

private lemma exists_sub_ad_preserves_weight_and_zero_zero {K : Type*} [Field K] [CharZero K]
    (D : LieDerivation K (BlockTypeLie K) (BlockTypeLie K)) :
    ∃ v₁ : BlockTypeLie K,
      let D₁ := D - LieDerivation.ad K (BlockTypeLie K) v₁
      D₁ (basisElem 0 0) = 0 ∧
        ∀ α i β r, β ≠ α → (D₁ (basisElem α i)).coeff β r = 0 := by
  let y₀ : BlockTypeLie K := D (basisElem 0 0)
  let g₁ : ℤ × ℕ → K := fun p ↦ if p.1 = 0 then 0 else -(p.1 : K)⁻¹ * y₀.coeff p.1 p.2
  let v₁ : BlockTypeLie K := ∑ p ∈ y₀.support, g₁ p • basisElem p.1 p.2
  refine ⟨v₁, ?_⟩
  let D₁ : LieDerivation K (BlockTypeLie K) (BlockTypeLie K) :=
    D - LieDerivation.ad K (BlockTypeLie K) v₁
  have hv₁ : ∀ α i, α ≠ 0 → v₁.coeff α i = -(α : K)⁻¹ * y₀.coeff α i := by
    intro α i hα
    dsimp only [v₁]
    rw [coeff_sum_smul_basisElem]
    split_ifs with hmem
    · simp [g₁, hα]
    · have hy0 : y₀.coeff α i = 0 := by
        by_contra hne
        exact hmem ((mem_support_iff y₀ α i).mpr hne)
      rw [hy0, mul_zero]
  have hD₁_nz : ∀ α i, α ≠ 0 → (D₁ (basisElem 0 0)).coeff α i = 0 := by
    intro α i hα
    dsimp only [D₁]
    rw [LieDerivation.sub_apply, LieDerivation.ad_apply_apply, coeff_sub,
      coeff_lie_basisElem_zero_zero, hv₁ α i hα]
    have hαK : (α : K) ≠ 0 := Int.cast_ne_zero.mpr hα
    change y₀.coeff α i - -(α : K) * (-(α : K)⁻¹ * y₀.coeff α i) = 0
    field_simp [hαK]
    ring
  have hD₁_eq : ∀ α : ℤ, ∀ i : ℕ, ∀ β : ℤ, ∀ r : ℕ,
      (α : K) * (D₁ (basisElem α i)).coeff β r =
        (β : K) * (D₁ (basisElem α i)).coeff β r +
          (⁅D₁ (basisElem 0 0), (basisElem α i : BlockTypeLie K)⁆).coeff β r := by
    intro α i β r
    have hleib := congrArg (fun x : BlockTypeLie K ↦ x.coeff β r)
      (D₁.apply_lie_eq_add (basisElem 0 0) (basisElem α i))
    have hl0 : ⁅(basisElem 0 0 : BlockTypeLie K), (basisElem α i : BlockTypeLie K)⁆ =
        (α : K) • basisElem α i := by
      rw [lie_basisElem]
      simp
    rw [hl0, map_smul, coeff_smul, coeff_add, coeff_basisElem_zero_zero_lie] at hleib
    exact hleib
  have hgrade : ∀ α i β r, β ≠ α → (D₁ (basisElem α i)).coeff β r = 0 := by
    intro α i β r hβα
    have heq := hD₁_eq α i β r
    have hbr0 : (⁅D₁ (basisElem 0 0), (basisElem α i : BlockTypeLie K)⁆).coeff β r = 0 := by
      rw [coeff_lie_basisElem]
      split_ifs with hir
      · rw [hD₁_nz (β - α) (r - i) (sub_ne_zero.mpr hβα), mul_zero]
      · rfl
    rw [hbr0, add_zero] at heq
    have hsub : ((α - β : ℤ) : K) * (D₁ (basisElem α i)).coeff β r = 0 := by
      rw [Int.cast_sub, sub_mul, heq, sub_self]
    have hne : ((α - β : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hβα.symm)
    exact (mul_eq_zero.mp hsub).resolve_left hne
  have h00 : D₁ (basisElem 0 0) = 0 := by
    apply ext_coeff
    intro α r
    rw [coeff_zero]
    by_cases hα : α = 0
    · subst hα
      have heq := hD₁_eq 1 0 1 r
      have hbr0 : (⁅D₁ (basisElem 0 0), (basisElem 1 0 : BlockTypeLie K)⁆).coeff 1 r = 0 := by
        linear_combination -heq
      rw [coeff_lie_basisElem_zero_right] at hbr0
      simp only [sub_self, mul_one, sub_zero, Int.cast_add, Int.cast_natCast,
        Int.cast_one] at hbr0
      exact (mul_eq_zero.mp hbr0).resolve_left (cast_add_one_ne_zero r)
    · exact hD₁_nz α r hα
  exact ⟨h00, hgrade⟩

private lemma exists_sub_ad_weight_zero_kills_one_zero {K : Type*} [Field K] [CharZero K]
    (D₁ : LieDerivation K (BlockTypeLie K) (BlockTypeLie K))
    (h00 : D₁ (basisElem 0 0) = 0)
    (hgrade : ∀ α i β r, β ≠ α → (D₁ (basisElem α i)).coeff β r = 0) :
    ∃ v₂ : BlockTypeLie K,
      let D₂ := D₁ - LieDerivation.ad K (BlockTypeLie K) v₂
      D₂ (basisElem 0 0) = 0 ∧
        D₂ (basisElem 1 0) = 0 ∧
        ∀ α i β r, β ≠ α → (D₂ (basisElem α i)).coeff β r = 0 := by
  let y₁ : BlockTypeLie K := D₁ (basisElem 1 0)
  let N : ℕ := y₁.support.sup Prod.snd + 1
  let v₂ : BlockTypeLie K :=
    ∑ k ∈ Finset.range N, (((k : K) + 1)⁻¹ * y₁.coeff 1 k) • basisElem 0 k
  refine ⟨v₂, ?_⟩
  let D₂ : LieDerivation K (BlockTypeLie K) (BlockTypeLie K) :=
    D₁ - LieDerivation.ad K (BlockTypeLie K) v₂
  have hv₂_nz : ∀ α i, α ≠ 0 → v₂.coeff α i = 0 := by
    intro α i hα
    dsimp only [v₂]
    rw [coeff_sum_range_smul_basisElem_zero]
    simp [hα]
  have hv₂_zero : ∀ i, v₂.coeff 0 i = ((i : K) + 1)⁻¹ * y₁.coeff 1 i := by
    intro i
    dsimp only [v₂]
    rw [coeff_sum_range_smul_basisElem_zero]
    split_ifs with h
    · rfl
    · have hiN : y₁.support.sup Prod.snd < i := by
        have h' : ¬ i < N := fun hi ↦ h ⟨rfl, hi⟩
        dsimp only [N] at h'
        omega
      have hy1 : y₁.coeff 1 i = 0 := by
        by_contra hne
        have hle : i ≤ y₁.support.sup Prod.snd :=
          Finset.le_sup (f := Prod.snd) ((mem_support_iff y₁ 1 i).mpr hne)
        omega
      rw [hy1, mul_zero]
  have hD₂_00 : D₂ (basisElem 0 0) = 0 := by
    apply ext_coeff
    intro β r
    dsimp only [D₂]
    rw [LieDerivation.sub_apply, LieDerivation.ad_apply_apply, coeff_sub, h00, coeff_zero,
      zero_sub, coeff_lie_basisElem_zero_zero]
    by_cases hβ : β = 0
    · subst hβ; simp
    · rw [hv₂_nz β r hβ, mul_zero, neg_zero]
  have hD₂_grade : ∀ α i β r, β ≠ α → (D₂ (basisElem α i)).coeff β r = 0 := by
    intro α i β r hβα
    dsimp only [D₂]
    rw [LieDerivation.sub_apply, LieDerivation.ad_apply_apply, coeff_sub, hgrade α i β r hβα,
      zero_sub, coeff_lie_basisElem]
    split_ifs with hir
    · rw [hv₂_nz (β - α) (r - i) (sub_ne_zero.mpr hβα), mul_zero, neg_zero]
    · simp
  have hD₂_10 : D₂ (basisElem 1 0) = 0 := by
    apply ext_coeff
    intro β r
    rw [coeff_zero]
    by_cases hβ : β = 1
    · subst hβ
      dsimp only [D₂]
      rw [LieDerivation.sub_apply, LieDerivation.ad_apply_apply, coeff_sub,
        coeff_lie_basisElem_zero_right]
      simp only [sub_self, mul_one, sub_zero, Int.cast_add, Int.cast_natCast, Int.cast_one]
      rw [hv₂_zero r]
      have hrK : (r : K) + 1 ≠ 0 := cast_add_one_ne_zero r
      change y₁.coeff 1 r - ((r : K) + 1) * (((r : K) + 1)⁻¹ * y₁.coeff 1 r) = 0
      field_simp [hrK]
      ring
    · exact hD₂_grade 1 0 β r hβ
  exact ⟨hD₂_00, hD₂_10, hD₂_grade⟩

private lemma normalized_der_vanish_horiz {K : Type*} [Field K] [CharZero K]
    (D₂ : LieDerivation K (BlockTypeLie K) (BlockTypeLie K))
    (h00 : D₂ (basisElem 0 0) = 0)
    (h10 : D₂ (basisElem 1 0) = 0) :
    ∀ α : ℤ, ∀ r : ℕ, (D₂ (basisElem α 0)).coeff α r = 0 := by
  let f : ℤ → ℕ → ℕ → K := fun α i r ↦ (D₂ (basisElem α i)).coeff α r
  have hf00 : ∀ r, f 0 0 r = 0 := fun r ↦ by simp [f, h00]
  have hf10 : ∀ r, f 1 0 r = 0 := fun r ↦ by simp [f, h10]
  have hf_step : ∀ β : ℤ, ∀ r : ℕ,
      ((β - 1 : ℤ) : K) * f (β + 1) 0 r = ((β - ((r : ℤ) + 1) : ℤ) : K) * f β 0 r := by
    intro β r
    have hm := der_master_coeff_eq D₂ 1 β 0 0 r
    change ((β * ((0 : ℤ) + 1) - 1 * ((0 : ℤ) + 1) : ℤ) : K) * f (1 + β) (0 + 0) r =
      (if 0 ≤ r then
        ((((0 : ℤ) + 1) * β - (((r - 0 : ℕ) : ℤ) + 1) * 1 : ℤ) : K) * f β 0 (r - 0)
      else 0) +
      (if 0 ≤ r then
        (((((r - 0 : ℕ) : ℤ) + 1) * β - ((0 : ℤ) + 1) * 1 : ℤ) : K) * f 1 0 (r - 0)
      else 0) at hm
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, zero_add, add_zero,
      mul_one, one_mul, hf10, mul_zero, add_comm 1 β] at hm
    exact hm
  have hf_neg : ∀ m r : ℕ, f (-(m : ℤ)) 0 r = 0 := by
    intro m r
    induction m with
    | zero => simpa using hf00 r
    | succ m ih =>
      have hs := hf_step (-((m + 1 : ℕ) : ℤ)) r
      have hadd : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
      rw [hadd, ih, mul_zero] at hs
      have hne : ((-((m + 1 : ℕ) : ℤ) - ((r : ℤ) + 1) : ℤ) : K) ≠ 0 :=
        Int.cast_ne_zero.mpr (by omega)
      exact (mul_eq_zero.mp hs.symm).resolve_left hne
  have hf20 : ∀ r : ℕ, f 2 0 r = 0 := by
    intro r
    have hm := der_master_coeff_eq D₂ (-1) 2 0 0 r
    change ((2 * ((0 : ℤ) + 1) - (-1) * ((0 : ℤ) + 1) : ℤ) : K) * f ((-1) + 2) (0 + 0) r =
      (if 0 ≤ r then
        ((((0 : ℤ) + 1) * 2 - (((r - 0 : ℕ) : ℤ) + 1) * (-1) : ℤ) : K) * f 2 0 (r - 0)
      else 0) +
      (if 0 ≤ r then
        (((((r - 0 : ℕ) : ℤ) + 1) * 2 - ((0 : ℤ) + 1) * (-1) : ℤ) : K) * f (-1) 0 (r - 0)
      else 0) at hm
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, zero_add, add_zero, mul_one, one_mul] at hm
    have h12 : (-1 : ℤ) + 2 = 1 := by omega
    have hm1 : (-1 : ℤ) = -((1 : ℕ) : ℤ) := by omega
    rw [h12, hf10 r, hm1, hf_neg 1 r, mul_zero, mul_zero, add_zero] at hm
    have hne : (((2 : ℤ) - ((r : ℤ) + 1) * (-1) : ℤ) : K) ≠ 0 :=
      Int.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp hm.symm).resolve_left hne
  have hf_ge2 : ∀ m r : ℕ, f ((m + 2 : ℕ) : ℤ) 0 r = 0 := by
    intro m r
    induction m with
    | zero => simpa using hf20 r
    | succ m ih =>
      have hs := hf_step ((m + 2 : ℕ) : ℤ) r
      rw [ih, mul_zero] at hs
      have hadd : ((m + 2 : ℕ) : ℤ) + 1 = ((m + 3 : ℕ) : ℤ) := by omega
      rw [hadd] at hs
      have hne : ((((m + 2 : ℕ) : ℤ) - 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      exact (mul_eq_zero.mp hs).resolve_left hne
  intro α r
  rcases Int.natAbs_eq α with h | h
  · rw [h]
    match α.natAbs with
    | 0 => simpa using hf00 r
    | 1 => simpa using hf10 r
    | m + 2 => exact hf_ge2 m r
  · rw [h]; exact hf_neg α.natAbs r

private lemma normalized_der_basis_diag {K : Type*} [Field K] [CharZero K]
    (D₂ : LieDerivation K (BlockTypeLie K) (BlockTypeLie K))
    (h00 : D₂ (basisElem 0 0) = 0)
    (h10 : D₂ (basisElem 1 0) = 0)
    (hgrade : ∀ α i β r, β ≠ α → (D₂ (basisElem α i)).coeff β r = 0) :
    ∃ c : ℕ → K, c 0 = 0 ∧ ∀ α : ℤ, ∀ i : ℕ, D₂ (basisElem α i) = c i • basisElem α i := by
  let f : ℤ → ℕ → ℕ → K := fun α i r ↦ (D₂ (basisElem α i)).coeff α r
  have hf10 : ∀ r, f 1 0 r = 0 := fun r ↦ by simp [f, h10]
  have hf_alpha_zero : ∀ α : ℤ, ∀ r : ℕ, f α 0 r = 0 :=
    normalized_der_vanish_horiz D₂ h00 h10
  have hf_rel : ∀ β : ℤ, ∀ i r : ℕ,
      (β : K) * ((i : K) + 1) * f β i r = (β : K) * ((r : K) + 1) * f 0 i r := by
    intro β i r
    have hm := der_master_coeff_eq D₂ 0 β i 0 r
    change ((β * ((i : ℤ) + 1) - 0 * ((0 : ℤ) + 1) : ℤ) : K) * f (0 + β) (i + 0) r =
      (if i ≤ r then
        ((((i : ℤ) + 1) * β - (((r - i : ℕ) : ℤ) + 1) * 0 : ℤ) : K) * f β 0 (r - i)
      else 0) +
      (if 0 ≤ r then
        (((((r - 0 : ℕ) : ℤ) + 1) * β - ((0 : ℤ) + 1) * 0 : ℤ) : K) * f 0 i (r - 0)
      else 0) at hm
    have hkill : (if i ≤ r then
        ((((i : ℤ) + 1) * β - (((r - i : ℕ) : ℤ) + 1) * 0 : ℤ) : K) * f β 0 (r - i)
      else 0) = 0 := by
      split_ifs <;> simp [hf_alpha_zero]
    rw [hkill, zero_add] at hm
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, zero_add, add_zero, mul_zero, sub_zero] at hm
    push_cast at hm
    linear_combination hm
  have hf_zero_rel : ∀ i r : ℕ, ((r : K) + 1) * f 0 i r = ((i : K) + 1) * f 1 i r := fun i r ↦ by
    have h1 := hf_rel 1 i r; simp only [Int.cast_one, one_mul] at h1; exact h1.symm
  have hf_eq_one : ∀ β : ℤ, β ≠ 0 → ∀ i r : ℕ, f β i r = f 1 i r := fun β hβ i r ↦ by
    have hb' : (β : K) * (((i : K) + 1) * f β i r) = (β : K) * (((r : K) + 1) * f 0 i r) := by
      linear_combination hf_rel β i r
    have hcancel1 := mul_left_cancel₀ (Int.cast_ne_zero.mpr hβ) hb'
    rw [hf_zero_rel i r] at hcancel1
    exact mul_left_cancel₀ (cast_add_one_ne_zero i) hcancel1
  have hf_off_diag : ∀ i r : ℕ, r ≠ i → f 1 i r = 0 := by
    intro i r hri
    have hm := der_master_coeff_eq D₂ 1 1 i 0 r
    change ((1 * ((i : ℤ) + 1) - 1 * ((0 : ℤ) + 1) : ℤ) : K) * f (1 + 1) (i + 0) r =
      (if i ≤ r then
        ((((i : ℤ) + 1) * 1 - (((r - i : ℕ) : ℤ) + 1) * 1 : ℤ) : K) * f 1 0 (r - i)
      else 0) +
      (if 0 ≤ r then
        (((((r - 0 : ℕ) : ℤ) + 1) * 1 - ((0 : ℤ) + 1) * 1 : ℤ) : K) * f 1 i (r - 0)
      else 0) at hm
    have hkill : (if i ≤ r then
        ((((i : ℤ) + 1) * 1 - (((r - i : ℕ) : ℤ) + 1) * 1 : ℤ) : K) * f 1 0 (r - i)
      else 0) = 0 := by split_ifs <;> simp [hf10]
    rw [hkill, zero_add] at hm
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, add_zero, zero_add,
      one_mul, mul_one, show (1 : ℤ) + 1 = 2 by decide, hf_eq_one 2 (by decide) i r] at hm
    push_cast at hm
    have hdiff : ((i : K) - (r : K)) * f 1 i r = 0 := by linear_combination hm
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (Nat.cast_injective.ne hri.symm))
  refine ⟨fun i ↦ f 1 i i, hf10 0, fun α i ↦ ?_⟩
  apply ext_coeff; intro β r; rw [coeff_smul, coeff_basisElem]
  by_cases hβα : β = α
  · subst hβα
    by_cases hri : r = i
    · subst hri; simp only [and_self, ↓reduceIte, mul_one]
      by_cases hβ0 : β = 0
      · subst hβ0; exact mul_left_cancel₀ (cast_add_one_ne_zero r) (hf_zero_rel r r)
      · exact hf_eq_one β hβ0 r r
    · simp only [Ne.symm hri, and_false, ↓reduceIte, mul_zero]
      by_cases hβ0 : β = 0
      · subst hβ0; have hz := hf_zero_rel i r; rw [hf_off_diag i r hri, mul_zero] at hz
        exact (mul_eq_zero.mp hz).resolve_left (cast_add_one_ne_zero r)
      · rw [show (D₂ (basisElem β i)).coeff β r = f β i r from rfl,
          hf_eq_one β hβ0 i r, hf_off_diag i r hri]
  · simp only [Ne.symm hβα, false_and, ↓reduceIte, mul_zero]
    exact hgrade α i β r hβα

private lemma eq_smul_outerDerD0_of_normalized {K : Type*} [Field K] [CharZero K]
    (D₂ : LieDerivation K (BlockTypeLie K) (BlockTypeLie K))
    (h00 : D₂ (basisElem 0 0) = 0)
    (h10 : D₂ (basisElem 1 0) = 0)
    (hgrade : ∀ α i β r, β ≠ α → (D₂ (basisElem α i)).coeff β r = 0) :
    ∃ d : K, D₂ = d • outerDerD0 K := by
  obtain ⟨c, hc_zero, hD₂_basis⟩ := normalized_der_basis_diag D₂ h00 h10 hgrade
  have hc_add : ∀ i j : ℕ, c (i + j) = c i + c j := by
    intro i j
    have hleib := congrArg (fun x : BlockTypeLie K ↦ x.coeff 1 (i + j))
      (D₂.apply_lie_eq_add (basisElem 0 i) (basisElem 1 j))
    rw [lie_basisElem, zero_add, map_smul, hD₂_basis 1 (i + j), hD₂_basis 1 j,
      hD₂_basis 0 i] at hleib
    rw [lie_smul, smul_lie, lie_basisElem] at hleib
    simp only [zero_add, one_mul, zero_mul, sub_zero, Int.cast_add, Int.cast_natCast,
      Int.cast_one, coeff_add, coeff_smul, coeff_basisElem_self, mul_one] at hleib
    have heq : ((i : K) + 1) * c (i + j) = ((i : K) + 1) * (c j + c i) := by
      linear_combination hleib
    rw [mul_left_cancel₀ (cast_add_one_ne_zero i) heq, add_comm]
  have hc_mul : ∀ i : ℕ, c i = (i : K) * c 1 := fun i ↦ by
    induction i with
    | zero => simp [hc_zero]
    | succ i ih => rw [hc_add i 1, ih]; push_cast; ring
  refine ⟨c 1, ?_⟩
  apply LieDerivation.ext; intro x
  conv_lhs => rw [eq_sum_coeff_smul_basisElem x]
  conv_rhs => rw [eq_sum_coeff_smul_basisElem x]
  simp only [map_sum, map_smul, LieDerivation.smul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hD₂_basis p.1 p.2, outerDerD0_basisElem, hc_mul p.2, smul_smul, smul_smul, smul_smul]
  congr 1; ring

/-- **Derivation classification** over any field `K` of characteristic zero: every Lie derivation
of `BlockTypeLie K` decomposes as
`LieDerivation.ad K (BlockTypeLie K) v + d • outerDerD0 K` for some `v : BlockTypeLie K` and
`d : K`. -/
theorem exists_der_decomp {K : Type*} [Field K] [CharZero K]
    (D : LieDerivation K (BlockTypeLie K) (BlockTypeLie K)) :
    ∃ (v : BlockTypeLie K) (d : K),
      D = LieDerivation.ad K (BlockTypeLie K) v + d • outerDerD0 K := by
  obtain ⟨v₁, h00₁, hgrade₁⟩ := exists_sub_ad_preserves_weight_and_zero_zero D
  obtain ⟨v₂, h00₂, h10₂, hgrade₂⟩ :=
    exists_sub_ad_weight_zero_kills_one_zero (D - LieDerivation.ad K (BlockTypeLie K) v₁)
      h00₁ hgrade₁
  obtain ⟨d, hd⟩ := eq_smul_outerDerD0_of_normalized
    ((D - LieDerivation.ad K (BlockTypeLie K) v₁) - LieDerivation.ad K (BlockTypeLie K) v₂)
    h00₂ h10₂ hgrade₂
  refine ⟨v₁ + v₂, d, ?_⟩
  rw [map_add, ← hd]
  abel

/-- Over any field `K` of characteristic zero, every Lie derivation of `BlockTypeLie K`
decomposes uniquely as `LieDerivation.ad K (BlockTypeLie K) v + d • outerDerD0 K`. -/
theorem existsUnique_der_decomp {K : Type*} [Field K] [CharZero K]
    (D : LieDerivation K (BlockTypeLie K) (BlockTypeLie K)) :
    ∃! p : BlockTypeLie K × K,
      D = LieDerivation.ad K (BlockTypeLie K) p.1 + p.2 • outerDerD0 K := by
  obtain ⟨v, d, hvd⟩ := exists_der_decomp D
  refine ⟨(v, d), hvd, ?_⟩
  rintro ⟨v', d'⟩ hvd'
  have heq : LieDerivation.ad K (BlockTypeLie K) v' + d' • outerDerD0 K =
      LieDerivation.ad K (BlockTypeLie K) v + d • outerDerD0 K := by
    rw [← hvd', ← hvd]
  obtain ⟨hv, hd⟩ := ad_add_smul_outerDerD0_inj heq
  exact Prod.ext hv hd

/-- **Direct-sum decomposition of derivations**: over any field `K` of characteristic zero,
`Der(B) = ad(B) ⊕ K D₀` as complementary `K`-submodules of
`LieDerivation K (BlockTypeLie K) (BlockTypeLie K)`. -/
theorem isCompl_innerIdeal_span_outerDerD0 (K : Type*) [Field K] [CharZero K] :
    IsCompl (LieDerivation.innerIdeal K (BlockTypeLie K)).toSubmodule
      (Submodule.span K {outerDerD0 K}) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [Submodule.eq_bot_iff]
    intro D hD
    rw [Submodule.mem_inf, LieSubmodule.mem_toSubmodule, LieDerivation.mem_innerIdeal_iff,
      Submodule.mem_span_singleton] at hD
    rcases hD with ⟨⟨v, rfl⟩, ⟨d, hd⟩⟩
    have heq : LieDerivation.ad K (BlockTypeLie K) v + (-d) • outerDerD0 K =
        LieDerivation.ad K (BlockTypeLie K) 0 + (0 : K) • outerDerD0 K := by
      rw [map_zero, zero_smul, add_zero, neg_smul, hd, add_neg_cancel]
    have ⟨hv, _⟩ := ad_add_smul_outerDerD0_inj heq
    rw [hv, map_zero]
  · rw [eq_top_iff]
    intro D _
    obtain ⟨v, d, rfl⟩ := exists_der_decomp D
    refine Submodule.add_mem_sup ?_ ?_
    · rw [LieSubmodule.mem_toSubmodule]
      exact LieDerivation.ad_mem_innerIdeal v
    · exact Submodule.mem_span_singleton.mpr ⟨d, rfl⟩

/-- Specialization of `exists_der_decomp` to the complex field `ℂ`. -/
theorem exists_der_decomp_complex
    (D : LieDerivation ℂ (BlockTypeLie ℂ) (BlockTypeLie ℂ)) :
    ∃ (v : BlockTypeLie ℂ) (d : ℂ),
      D = LieDerivation.ad ℂ (BlockTypeLie ℂ) v + d • outerDerD0 ℂ :=
  exists_der_decomp D

/-- Specialization of `isCompl_innerIdeal_span_outerDerD0` to the complex field `ℂ`. -/
theorem isCompl_innerIdeal_span_outerDerD0_complex :
    IsCompl (LieDerivation.innerIdeal ℂ (BlockTypeLie ℂ)).toSubmodule
      (Submodule.span ℂ {outerDerD0 ℂ}) :=
  isCompl_innerIdeal_span_outerDerD0 ℂ

end DerivationClassification

section LocalUnpacking

/-- Unpacking a local derivation `Δ` of `BlockTypeLie K` at an element `u`: over any field `K` of
characteristic zero, there exist `v : BlockTypeLie K` and `d : K` such that
`Δ u = ⁅v, u⁆ + d • outerDerD0 K u`. -/
theorem exists_ad_add_smul_outerDerD0 {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (u : BlockTypeLie K) :
    ∃ (v : BlockTypeLie K) (d : K), Δ u = ⁅v, u⁆ + d • outerDerD0 K u := by
  obtain ⟨D, hD⟩ := LieDerivation.isLocalDerivation_iff.mp hΔ u
  obtain ⟨v, d, rfl⟩ := exists_der_decomp D
  refine ⟨v, d, ?_⟩
  rw [hD, LieDerivation.add_apply, LieDerivation.smul_apply, LieDerivation.ad_apply_apply]

end LocalUnpacking

end BlockTypeLie

end Papers.arxiv_2607_23102

end
