module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alen Andrašek, Matija Kazalicki, Domagoj
   Vlah, "Quartic Rational Diophantine Quadruples and the Euler Surface", arXiv:2604.19140v1,
   https://arxiv.org/abs/2604.19140v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19140.Defs

/-!
# Higher-Exponent Rational Diophantine Quadruples and Fermat–Euler Surfaces

General-exponent parametrization and compatibility reduction for $k$-th power rational Diophantine
quadruples, projective constructions of $k$-th power rational Diophantine quadruples from the
degree-$k$ Fermat–Euler surface $\mathcal{E}_k : X^k + Y^k = Z^k + W^k$ in both even degree
($k = 2m$) and the square-ratio locus ($W / Z = \lambda^2$), and recovery of the infinite cubic
($k = 3$) family of Batta, Szikszai, and Tengely.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- **General-exponent parametrization and compatibility reduction**:
  - `DiophantineTuple.generalParam_identities_of_pow`,
    `DiophantineTuple.generalParam_reconstruct_of_identities`.
  - `DiophantineTuple.generalReduction_third_iff`,
    `DiophantineTuple.generalReduction_second_sub`,
    `DiophantineTuple.generalReduction_second_iff_of_ne_diagonal`,
    `DiophantineTuple.generalReduction_square_eq`.
  - `DiophantineTuple.mem_fermatEulerSurface_iff_affineEq`,
    `DiophantineTuple.fermatEulerSurface_projRatio_relations`.
- **Fermat–Euler surface to $k$-th power Diophantine quadruples**:
  - Even exponent ($k = 2m$):
    `DiophantineTuple.fermatEulerEvenA`, `DiophantineTuple.fermatEulerEvenB`,
    `DiophantineTuple.fermatEulerEvenC`, `DiophantineTuple.fermatEulerEvenD`,
    `DiophantineTuple.fermatEulerEvenQuadruple`,
    `DiophantineTuple.fermatEulerEven_pairwise_identities`,
    `DiophantineTuple.isPowerDiophantineTuple_fermatEulerEven_iff`,
    `DiophantineTuple.isPowerDiophantineTuple_fermatEulerEven`,
    `DiophantineTuple.isPowerDiophantineTuple_fermatEulerEven_coords`,
    `DiophantineTuple.fermatEulerEvenBenchmarkPoint`,
    `DiophantineTuple.isPowerDiophantineTuple_fermatEulerEvenBenchmark`.
  - Square-ratio / odd-exponent locus ($W / Z = \lambda^2$):
    `DiophantineTuple.fermatEulerOddA`, `DiophantineTuple.fermatEulerOddB`,
    `DiophantineTuple.fermatEulerOddC`, `DiophantineTuple.fermatEulerOddD`,
    `DiophantineTuple.fermatEulerOddQuadruple`,
    `DiophantineTuple.fermatEulerOdd_pairwise_identities`,
    `DiophantineTuple.isPowerDiophantineTuple_fermatEulerOdd_iff`,
    `DiophantineTuple.isPowerDiophantineTuple_fermatEulerOdd`,
    `DiophantineTuple.isPowerDiophantineTuple_fermatEulerOdd_coords`.
- **Batta–Szikszai–Tengely cubic ($k = 3$) family**:
  - `DiophantineTuple.bstCubicVec`, `DiophantineTuple.bstCubicVec_ne_zero`,
    `DiophantineTuple.bstCubicPoint`,
    `DiophantineTuple.bstCubicPoint_mem_fermatEulerSurface_three`,
    `DiophantineTuple.isZWNonzero_bstCubicPoint`,
    `DiophantineTuple.projRatio_bstCubicPoint`,
    `DiophantineTuple.isFermatEulerNondeg_bstCubicPoint_iff`.
  - `DiophantineTuple.fermatEulerOddA_bstCubicPoint`,
    `DiophantineTuple.fermatEulerOddB_bstCubicPoint`,
    `DiophantineTuple.fermatEulerOddC_bstCubicPoint`,
    `DiophantineTuple.fermatEulerOddD_bstCubicPoint`,
    `DiophantineTuple.bstCubicQuadruple`, `DiophantineTuple.bstCubicQuadruple_eq`,
    `DiophantineTuple.bstCubicParamQuadruple`,
    `DiophantineTuple.bstCubicQuadruple_eq_bstCubicParamQuadruple`,
    `DiophantineTuple.isPowerDiophantineTuple_bstCubicQuadruple`,
    `DiophantineTuple.isPowerDiophantineTuple_bstCubicParamQuadruple`,
    `DiophantineTuple.isPowerDiophantineTuple_bstCubicQuadruple_two`,
    `DiophantineTuple.infinite_cubic_rational_diophantine_quadruples`.

## Source correspondence

- Andrašek, Kazalicki, and Vlah, *Quartic Rational Diophantine Quadruples and the Euler Surface*
  (`arXiv:2604.19140v1`, `main.tex`, Section 3, lines 465–656):
  - General-$k$ parametrization (`\label{eq:rstuvw-def-general}`–`\label{eq:square-general}`,
    lines 474–499): `generalParam_identities_of_pow`, `generalParam_reconstruct_of_identities`.
  - Special-locus reduction and affine homogenization (`\label{eq:general-special-ferm}`,
    `\label{eq:general-square-special}`, lines 501–539): `generalReduction_third_iff`,
    `generalReduction_second_sub`, `generalReduction_second_iff_of_ne_diagonal`,
    `generalReduction_square_eq`, `mem_fermatEulerSurface_iff_affineEq`,
    `fermatEulerSurface_projRatio_relations`.
  - Theorem 3.1 (`\label{thm:general-euler-to-quadruple}`, `\label{eq:general-euler-map-even}`,
    `\label{eq:general-euler-map-odd}`, `\label{eq:general-nondeg}`, lines 542–622):
    `fermatEulerEvenA`–`fermatEulerEvenQuadruple`, `fermatEulerEven_pairwise_identities`,
    `isPowerDiophantineTuple_fermatEulerEven_iff`, `isPowerDiophantineTuple_fermatEulerEven`,
    `isPowerDiophantineTuple_fermatEulerEven_coords`,
    `fermatEulerOddA`–`fermatEulerOddQuadruple`, `fermatEulerOdd_pairwise_identities`,
    `isPowerDiophantineTuple_fermatEulerOdd_iff`, `isPowerDiophantineTuple_fermatEulerOdd`,
    `isPowerDiophantineTuple_fermatEulerOdd_coords`.
  - Remark 3.2 (Batta–Szikszai–Tengely cubic family, lines 624–656):
    `bstCubicVec`, `bstCubicPoint`, `bstCubicPoint_mem_fermatEulerSurface_three`,
    `isZWNonzero_bstCubicPoint`, `projRatio_bstCubicPoint`,
    `isFermatEulerNondeg_bstCubicPoint_iff`, `bstCubicQuadruple`, `bstCubicQuadruple_eq`,
    `bstCubicParamQuadruple`, `bstCubicQuadruple_eq_bstCubicParamQuadruple`,
    `isPowerDiophantineTuple_bstCubicQuadruple`,
    `isPowerDiophantineTuple_bstCubicParamQuadruple`,
    `infinite_cubic_rational_diophantine_quadruples`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2604_19140.DiophantineTuple

/-! ### Part 1: General-exponent parametrization and special-locus compatibility reduction -/

section GeneralParametrization

/-- Forward parametrization identities for `k`-th power shifted products: if `a, b, d ∈ ℚ` are
nonzero and the six pairwise shifted products of `a, b, c, d` equal `r^k, s^k, t^k, u^k, v^k, w^k`,
then `a^2`, `b`, `c`, `d` are determined by `(r, s, u, v)`, the two compatibility equations hold,
and `(r^k - 1) * (u^k - 1) * (v^k - 1)` is the square of a unit in `ℚˣ`. -/
theorem generalParam_identities_of_pow {k : ℕ} {a b c d r s t u v w : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hr : a * b + 1 = r ^ k) (hs : a * c + 1 = s ^ k) (ht : b * c + 1 = t ^ k)
    (hu : a * d + 1 = u ^ k) (hv : b * d + 1 = v ^ k) (hw : c * d + 1 = w ^ k) :
    a ^ 2 = (r ^ k - 1) * (u ^ k - 1) / (v ^ k - 1) ∧
      b = (r ^ k - 1) / a ∧
      c = (s ^ k - 1) / a ∧
      d = (u ^ k - 1) / a ∧
      (r ^ k - 1) * (w ^ k - 1) = (t ^ k - 1) * (u ^ k - 1) ∧
      (r ^ k - 1) * (w ^ k - 1) = (s ^ k - 1) * (v ^ k - 1) ∧
      ∃ q : ℚˣ, (r ^ k - 1) * (u ^ k - 1) * (v ^ k - 1) = (q : ℚ) ^ 2 := by
  have hab : a * b = r ^ k - 1 := by linear_combination hr
  have hac : a * c = s ^ k - 1 := by linear_combination hs
  have hbc : b * c = t ^ k - 1 := by linear_combination ht
  have had : a * d = u ^ k - 1 := by linear_combination hu
  have hbd : b * d = v ^ k - 1 := by linear_combination hv
  have hcd : c * d = w ^ k - 1 := by linear_combination hw
  have hv_ne : v ^ k - 1 ≠ 0 := hbd ▸ mul_ne_zero hb hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff hv_ne, ← hab, ← had, ← hbd]; ring
  · rw [eq_div_iff ha, ← hab]; ring
  · rw [eq_div_iff ha, ← hac]; ring
  · rw [eq_div_iff ha, ← had]; ring
  · rw [← hab, ← hcd, ← hbc, ← had]; ring
  · rw [← hab, ← hcd, ← hac, ← hbd]; ring
  · refine ⟨Units.mk0 (a * (v ^ k - 1)) (mul_ne_zero ha hv_ne), ?_⟩
    simp only [Units.val_mk0]
    rw [← hab, ← had, ← hbd]; ring

/-- Converse reconstruction of the six `k`-th power shifted-product equations from parameters
`r, s, t, u, v, w ∈ ℚ` satisfying the two compatibility equations and unit-square condition
`(r^k - 1) * (u^k - 1) * (v^k - 1) = q^2` for `q ∈ ℚˣ`. -/
theorem generalParam_reconstruct_of_identities {k : ℕ} {r s t u v w : ℚ} (q : ℚˣ)
    (h2 : (r ^ k - 1) * (w ^ k - 1) = (t ^ k - 1) * (u ^ k - 1))
    (h3 : (r ^ k - 1) * (w ^ k - 1) = (s ^ k - 1) * (v ^ k - 1))
    (hsq : (r ^ k - 1) * (u ^ k - 1) * (v ^ k - 1) = (q : ℚ) ^ 2) :
    let a := (q : ℚ) / (v ^ k - 1)
    let b := (r ^ k - 1) / a
    let c := (s ^ k - 1) / a
    let d := (u ^ k - 1) / a
    a * b + 1 = r ^ k ∧ a * c + 1 = s ^ k ∧ b * c + 1 = t ^ k ∧
      a * d + 1 = u ^ k ∧ b * d + 1 = v ^ k ∧ c * d + 1 = w ^ k := by
  intro a b c d
  have hprod_ne : (r ^ k - 1) * (u ^ k - 1) * (v ^ k - 1) ≠ 0 := hsq ▸ pow_ne_zero 2 q.ne_zero
  have hv_ne : v ^ k - 1 ≠ 0 := right_ne_zero_of_mul hprod_ne
  have ha_ne : a ≠ 0 := div_ne_zero q.ne_zero hv_ne
  have ha_sq : a ^ 2 * (v ^ k - 1) = (r ^ k - 1) * (u ^ k - 1) := by
    dsimp [a]; rw [div_pow, ← hsq]; field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [b]; rw [mul_div_cancel₀ _ ha_ne, sub_add_cancel]
  · dsimp [c]; rw [mul_div_cancel₀ _ ha_ne, sub_add_cancel]
  · dsimp [b, c]
    have hbc : (r ^ k - 1) / a * ((s ^ k - 1) / a) = t ^ k - 1 := by
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero ha_ne ha_ne)]
      refine mul_right_cancel₀ hv_ne ?_
      calc
        (r ^ k - 1) * (s ^ k - 1) * (v ^ k - 1)
          = (r ^ k - 1) * ((s ^ k - 1) * (v ^ k - 1)) := by ring
        _ = (r ^ k - 1) * ((t ^ k - 1) * (u ^ k - 1)) := by rw [← h3, h2]
        _ = (t ^ k - 1) * ((r ^ k - 1) * (u ^ k - 1)) := by ring
        _ = (t ^ k - 1) * (a * a) * (v ^ k - 1) := by rw [← ha_sq]; ring
    rw [hbc, sub_add_cancel]
  · dsimp [d]; rw [mul_div_cancel₀ _ ha_ne, sub_add_cancel]
  · dsimp [b, d]
    have hbd : (r ^ k - 1) / a * ((u ^ k - 1) / a) = v ^ k - 1 := by
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero ha_ne ha_ne), ← ha_sq]; ring
    rw [hbd, sub_add_cancel]
  · dsimp [c, d]
    have hcd : (s ^ k - 1) / a * ((u ^ k - 1) / a) = w ^ k - 1 := by
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero ha_ne ha_ne)]
      refine mul_right_cancel₀ hv_ne ?_
      calc
        (s ^ k - 1) * (u ^ k - 1) * (v ^ k - 1)
          = (u ^ k - 1) * ((s ^ k - 1) * (v ^ k - 1)) := by ring
        _ = (w ^ k - 1) * ((r ^ k - 1) * (u ^ k - 1)) := by rw [← h3]; ring
        _ = (w ^ k - 1) * (a * a) * (v ^ k - 1) := by rw [← ha_sq]; ring
    rw [hcd, sub_add_cancel]

/-- On the general-`k` special locus `v = 0, r = κ * w, s = κ * u * w` (`k ≠ 0`, `κ, u, w ∈ ℚˣ`),
the third compatibility condition `(r^k - 1) * (w^k - 1) = (s^k - 1) * (v^k - 1)` is equivalent to
the affine Fermat–Euler equation `u^k + w^k = 1 + 1 / κ^k`. -/
theorem generalReduction_third_iff {k : ℕ} (hk : k ≠ 0) (κ u w : ℚˣ) :
    (((κ * w : ℚ) ^ k - 1) * ((w : ℚ) ^ k - 1) =
        ((κ * u * w : ℚ) ^ k - 1) * ((0 : ℚ) ^ k - 1)) ↔
      (u : ℚ) ^ k + (w : ℚ) ^ k = 1 + 1 / (κ : ℚ) ^ k := by
  have hκ : (κ : ℚ) ^ k ≠ 0 := pow_ne_zero k κ.ne_zero
  have hw : (w : ℚ) ^ k ≠ 0 := pow_ne_zero k w.ne_zero
  rw [zero_pow hk, mul_pow, mul_pow, mul_pow]
  have hfac :
      (((κ : ℚ) ^ k * (w : ℚ) ^ k - 1) * ((w : ℚ) ^ k - 1) -
          ((κ : ℚ) ^ k * (u : ℚ) ^ k * (w : ℚ) ^ k - 1) * (0 - 1)) =
        (w : ℚ) ^ k * ((κ : ℚ) ^ k * ((u : ℚ) ^ k + (w : ℚ) ^ k) - ((κ : ℚ) ^ k + 1)) := by
    ring
  rw [← sub_eq_zero, hfac, mul_eq_zero, or_iff_right hw, sub_eq_zero, one_add_div hκ, eq_div_iff hκ]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- On the general-`k` special locus `r = κ * w, t = κ * u`, the difference between the two sides
of the second compatibility equation factors into the diagonal factor `w^k - u^k` times
`κ^k * (u^k + w^k) - (κ^k + 1)`. -/
theorem generalReduction_second_sub (k : ℕ) (κ u w : ℚˣ) :
    (((κ * w : ℚ) ^ k - 1) * ((w : ℚ) ^ k - 1) -
        (((κ * u : ℚ) ^ k - 1) * ((u : ℚ) ^ k - 1))) =
      ((w : ℚ) ^ k - (u : ℚ) ^ k) *
        ((κ : ℚ) ^ k * ((u : ℚ) ^ k + (w : ℚ) ^ k) - ((κ : ℚ) ^ k + 1)) := by
  simp only [mul_pow]; ring

/-- Away from the diagonal locus `u^k = w^k`, the second compatibility condition on `r = κ * w`,
`t = κ * u` is equivalent to `u^k + w^k = 1 + 1 / κ^k`. -/
theorem generalReduction_second_iff_of_ne_diagonal (k : ℕ) (κ u w : ℚˣ)
    (hdiag : (u : ℚ) ^ k ≠ (w : ℚ) ^ k) :
    (((κ * w : ℚ) ^ k - 1) * ((w : ℚ) ^ k - 1) =
        ((κ * u : ℚ) ^ k - 1) * ((u : ℚ) ^ k - 1)) ↔
      (u : ℚ) ^ k + (w : ℚ) ^ k = 1 + 1 / (κ : ℚ) ^ k := by
  have hκ : (κ : ℚ) ^ k ≠ 0 := pow_ne_zero k κ.ne_zero
  rw [← sub_eq_zero, generalReduction_second_sub, mul_eq_zero,
    or_iff_right (sub_ne_zero.mpr hdiag.symm), sub_eq_zero, one_add_div hκ, eq_div_iff hκ]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- On the general-`k` special locus `v = 0, r = κ * w` (`k ≠ 0`), whenever
`u^k + w^k = 1 + 1 / κ^k` holds, the product `(r^k - 1) * (u^k - 1) * (v^k - 1)` simplifies to
`(r^k - 1)^2 / κ^k`. -/
theorem generalReduction_square_eq {k : ℕ} (hk : k ≠ 0) (κ u w : ℚˣ)
    (h : (u : ℚ) ^ k + (w : ℚ) ^ k = 1 + 1 / (κ : ℚ) ^ k) :
    ((κ * w : ℚ) ^ k - 1) * ((u : ℚ) ^ k - 1) * ((0 : ℚ) ^ k - 1) =
      ((κ * w : ℚ) ^ k - 1) ^ 2 / (κ : ℚ) ^ k := by
  have hκ : (κ : ℚ) ^ k ≠ 0 := pow_ne_zero k κ.ne_zero
  have hu : (u : ℚ) ^ k - 1 = -(((κ * w : ℚ) ^ k - 1) / (κ : ℚ) ^ k) := by
    have hu' : (u : ℚ) ^ k - 1 = 1 / (κ : ℚ) ^ k - (w : ℚ) ^ k := by linear_combination h
    rw [hu', mul_pow]; field_simp; ring
  rw [zero_pow hk, hu]; ring

/-- Affine homogenization of the degree-`k` Fermat–Euler surface: for `p ∈ ℙ ℚ (Fin 4 → ℚ)` with
`Z * W ≠ 0` (`IsZWNonzero p`), `p` lies on `fermatEulerSurface ℚ k` if and only if the homogeneous
coordinate ratios `u = X / W`, `w = Y / W`, and `κ = W / Z` satisfy
`u^k + w^k = 1 + 1 / κ^k`. -/
theorem mem_fermatEulerSurface_iff_affineEq {k : ℕ} {p : ℙ ℚ (Fin 4 → ℚ)}
    (hZW : IsZWNonzero p) :
    p ∈ fermatEulerSurface ℚ k ↔
      projRatio 0 3 p ^ k + projRatio 1 3 p ^ k = 1 + 1 / projRatio 3 2 p ^ k := by
  induction p using Projectivization.ind with
  | h v hv =>
    have hv3 : v 3 ≠ 0 := right_ne_zero_of_mul ((isZWNonzero_mk_iff v hv).mp hZW)
    have hv3k : v 3 ^ k ≠ 0 := pow_ne_zero k hv3
    rw [mem_fermatEulerSurface_mk_iff, projRatio_mk, projRatio_mk, projRatio_mk,
      div_pow, div_pow, div_pow, one_div_div, ← add_div, one_add_div hv3k]
    refine ⟨fun h ↦ by rw [h, add_comm (v 2 ^ k)], fun h ↦ ?_⟩
    have hm := congrArg (· * v 3 ^ k) h
    rw [div_mul_cancel₀ _ hv3k, div_mul_cancel₀ _ hv3k] at hm
    linear_combination hm

/-- Projective specialization relations on the open locus `IsZWNonzero p`: setting
`κ = projRatio 3 2 p` (`W / Z`), `u = projRatio 0 3 p` (`X / W`), and `w = projRatio 1 3 p`
(`Y / W`), one has `κ * w = Y / Z`, `κ * u = X / Z`, and `κ * u * w = (X / Z) * (Y / W)`. -/
theorem fermatEulerSurface_projRatio_relations {K : Type*} [Field K] {p : ℙ K (Fin 4 → K)}
    (hZW : IsZWNonzero p) :
    projRatio 3 2 p * projRatio 1 3 p = projRatio 1 2 p ∧
      projRatio 3 2 p * projRatio 0 3 p = projRatio 0 2 p ∧
      projRatio 3 2 p * projRatio 0 3 p * projRatio 1 3 p =
        projRatio 0 2 p * projRatio 1 3 p := by
  induction p using Projectivization.ind with
  | h v hv =>
    have hv3 : v 3 ≠ 0 := right_ne_zero_of_mul ((isZWNonzero_mk_iff v hv).mp hZW)
    simp only [projRatio_mk]
    have h0 : v 3 / v 2 * (v 0 / v 3) = v 0 / v 2 := div_mul_div_cancel₀' hv3 _ _
    have h1 : v 3 / v 2 * (v 1 / v 3) = v 1 / v 2 := div_mul_div_cancel₀' hv3 _ _
    exact ⟨h1, h0, congrArg (· * (v 1 / v 3)) h0⟩

end GeneralParametrization

/-! ### Part 2: Fermat–Euler maps and Theorem 3.1 (even and square-ratio cases) -/

section FermatEulerMaps

private lemma exists_unit_mk_rep_apply {K : Type*} [Field K] (v : Fin 4 → K) (hv : v ≠ 0) :
    ∃ c : Kˣ, ∀ idx : Fin 4, (Projectivization.mk K v hv).rep idx = (c : K) * v idx := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  exact ⟨c, fun idx ↦ by simpa [Units.smul_def] using (congrFun hc idx).symm⟩

private lemma unpack_surface_zw {K : Type*} [Field K] {k : ℕ} {v : Fin 4 → K} (hv : v ≠ 0)
    (hp : Projectivization.mk K v hv ∈ fermatEulerSurface K k)
    (hZW : IsZWNonzero (Projectivization.mk K v hv)) :
    (v 0 ^ k + v 1 ^ k = v 2 ^ k + v 3 ^ k) ∧ v 2 ≠ 0 ∧ v 3 ≠ 0 := by
  have hv23 := (isZWNonzero_mk_iff v hv).mp hZW
  exact ⟨(mem_fermatEulerSurface_mk_iff v hv).mp hp,
    left_ne_zero_of_mul hv23, right_ne_zero_of_mul hv23⟩

private lemma master_pairwise_identities {K : Type*} [Field K] {k : ℕ} {X Y Z W D B0 : K}
    (hsurf : X ^ k + Y ^ k = Z ^ k + W ^ k) (hZ : Z ≠ 0) (hW : W ≠ 0)
    (hB0 : B0 ≠ 0) (hDB : D * B0 = W ^ k) (hDBinv : D * B0⁻¹ = Z ^ k) :
    ((X ^ k - W ^ k) / D) * (-B0) + 1 = (Y / Z) ^ k ∧
      ((X ^ k - W ^ k) / D) * ((Y ^ k - W ^ k) / D) + 1 = (X / Z * (Y / W)) ^ k ∧
      ((X ^ k - W ^ k) / D) * B0⁻¹ + 1 = (X / W) ^ k ∧
      (-B0) * ((Y ^ k - W ^ k) / D) + 1 = (X / Z) ^ k ∧
      (-B0) * B0⁻¹ + 1 = 0 ∧
      ((Y ^ k - W ^ k) / D) * B0⁻¹ + 1 = (Y / W) ^ k := by
  have hZk : Z ^ k ≠ 0 := pow_ne_zero k hZ
  have hWk : W ^ k ≠ 0 := pow_ne_zero k hW
  have hZWk : Z ^ k * W ^ k ≠ 0 := mul_ne_zero hZk hWk
  have hD_Z : D = Z ^ k * B0 := by
    rw [← hDBinv, mul_assoc, inv_mul_cancel₀ hB0, mul_one]
  have hD_W : D = W ^ k * B0⁻¹ := by
    rw [← hDB, mul_assoc, mul_inv_cancel₀ hB0, mul_one]
  have hD2 : D * D = Z ^ k * W ^ k := by
    calc
      D * D = (D * B0⁻¹) * (D * B0) := by rw [mul_mul_mul_comm, inv_mul_cancel₀ hB0, mul_one]
      _ = Z ^ k * W ^ k := by rw [hDBinv, hDB]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, hD_Z]; field_simp; linear_combination -hsurf
  · rw [mul_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm, hD2, div_add_one hZWk]
    exact congrArg (· / (Z ^ k * W ^ k)) (by linear_combination -W ^ k * hsurf)
  · rw [div_pow, hD_W]; field_simp; ring
  · rw [div_pow, hD_Z]; field_simp; linear_combination -hsurf
  · rw [neg_mul, mul_inv_cancel₀ hB0, neg_add_cancel]
  · rw [div_pow, hD_W]; field_simp; ring

private lemma master_quadruple_iff {k : ℕ} (hk : 2 ≤ k) {X Y Z W D B0 : ℚ}
    (hsurf : X ^ k + Y ^ k = Z ^ k + W ^ k) (hZ : Z ≠ 0) (hW : W ≠ 0)
    (hD : D ≠ 0) (hB0 : B0 ≠ 0) (hDB : D * B0 = W ^ k) (hDBinv : D * B0⁻¹ = Z ^ k) :
    IsPowerDiophantineTuple k 4
        ({(X ^ k - W ^ k) / D, -B0, (Y ^ k - W ^ k) / D, B0⁻¹} : Finset ℚ) ↔
      X * Y * Z * W * (X ^ k - Y ^ k) * (X ^ k - W ^ k) * (Y ^ k - W ^ k) ≠ 0 := by
  have hk0 : k ≠ 0 := by omega
  have ha0 : (X ^ k - W ^ k) / D ≠ 0 ↔ X ^ k - W ^ k ≠ 0 := div_ne_zero_iff.trans (and_iff_left hD)
  have hb0 : -B0 ≠ 0 := neg_ne_zero.mpr hB0
  have hc0 : (Y ^ k - W ^ k) / D ≠ 0 ↔ Y ^ k - W ^ k ≠ 0 := div_ne_zero_iff.trans (and_iff_left hD)
  have hd0 : B0⁻¹ ≠ 0 := inv_ne_zero hB0
  have hab : (X ^ k - W ^ k) / D ≠ -B0 ↔ X ≠ 0 := by
    have hsub : (X ^ k - W ^ k) / D - (-B0) = X ^ k / D := by
      rw [sub_neg_eq_add, div_add' _ _ _ hD, mul_comm B0 D, hDB, sub_add_cancel]
    rw [← sub_ne_zero, hsub, div_ne_zero_iff, and_iff_left hD, pow_ne_zero_iff hk0]
  have hac : (X ^ k - W ^ k) / D ≠ (Y ^ k - W ^ k) / D ↔ X ^ k - Y ^ k ≠ 0 := by
    have hsub : (X ^ k - W ^ k) / D - (Y ^ k - W ^ k) / D = (X ^ k - Y ^ k) / D := by
      rw [← sub_div, sub_sub_sub_cancel_right]
    rw [← sub_ne_zero, hsub, div_ne_zero_iff, and_iff_left hD]
  have had : (X ^ k - W ^ k) / D ≠ B0⁻¹ ↔ Y ≠ 0 := by
    have hsub : (X ^ k - W ^ k) / D - B0⁻¹ = -Y ^ k / D := by
      rw [div_sub' hD, hDBinv]
      exact congrArg (· / D) (by linear_combination hsurf)
    rw [← sub_ne_zero, hsub, div_ne_zero_iff, and_iff_left hD, neg_ne_zero, pow_ne_zero_iff hk0]
  have hbc : -B0 ≠ (Y ^ k - W ^ k) / D ↔ Y ≠ 0 := by
    have hsub : -B0 - (Y ^ k - W ^ k) / D = -Y ^ k / D := by
      rw [sub_div' hD, neg_mul, mul_comm B0 D, hDB]
      exact congrArg (· / D) (by ring)
    rw [← sub_ne_zero, hsub, div_ne_zero_iff, and_iff_left hD, neg_ne_zero, pow_ne_zero_iff hk0]
  have hbd : -B0 ≠ B0⁻¹ := fun heq ↦ by
    have hm := congrArg (· * B0) heq; rw [neg_mul, inv_mul_cancel₀ hB0] at hm
    nlinarith [sq_nonneg B0]
  have hcd : (Y ^ k - W ^ k) / D ≠ B0⁻¹ ↔ X ≠ 0 := by
    have hsub : (Y ^ k - W ^ k) / D - B0⁻¹ = -X ^ k / D := by
      rw [div_sub' hD, hDBinv]; exact congrArg (· / D) (by linear_combination hsurf)
    rw [← sub_ne_zero, hsub, div_ne_zero_iff, and_iff_left hD, neg_ne_zero, pow_ne_zero_iff hk0]
  constructor
  · intro htuple
    obtain ⟨ha_ne, -, hc_ne, -, hab_ne, hac_ne, had_ne, -, -, -⟩ :=
      isPowerDiophantineTuple_four_iff.mp htuple
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (hab.mp hab_ne) (had.mp had_ne)) hZ) hW) (hac.mp hac_ne)) (ha0.mp ha_ne))
      (hc0.mp hc_ne)
  · intro hnd
    simp only [ne_eq, mul_eq_zero, not_or] at hnd
    obtain ⟨⟨⟨⟨⟨⟨hX, hY⟩, -⟩, -⟩, hXY⟩, hXW⟩, hYW⟩ := hnd
    obtain ⟨hid1, hid2, hid3, hid4, hid5, hid6⟩ :=
      master_pairwise_identities hsurf hZ hW hB0 hDB hDBinv
    exact isPowerDiophantineTuple_four_of_pow
      (ha0.mpr hXW) hb0 (hc0.mpr hYW) hd0
      (hab.mpr hX) (hac.mpr hXY) (had.mpr hY) (hbc.mpr hY) hbd (hcd.mpr hX)
      hid1 hid2 hid4 hid3 (by rw [hid5, zero_pow hk0]) hid6

/-! #### Even exponent `k = 2 * m` -/

section EvenCase

/-- First coordinate `(X^(2m) - W^(2m)) / (Z^m W^m)` of the even-exponent Fermat–Euler quadruple
map on `ℙ K (Fin 4 → K)`. -/
noncomputable def fermatEulerEvenA {K : Type*} [Field K] (m : ℕ) (p : ℙ K (Fin 4 → K)) : K :=
  (p.rep 0 ^ (2 * m) - p.rep 3 ^ (2 * m)) / (p.rep 2 ^ m * p.rep 3 ^ m)
/-- Definitional unfolding of `DiophantineTuple.fermatEulerEvenA`. -/
theorem fermatEulerEvenA_def {K : Type*} [Field K] (m : ℕ) (p : ℙ K (Fin 4 → K)) :
    fermatEulerEvenA m p =
      (p.rep 0 ^ (2 * m) - p.rep 3 ^ (2 * m)) / (p.rep 2 ^ m * p.rep 3 ^ m) := by rfl

/-- Second coordinate `-(W / Z)^m` of the even-exponent Fermat–Euler quadruple map on
`ℙ K (Fin 4 → K)`. -/
noncomputable def fermatEulerEvenB {K : Type*} [Field K] (m : ℕ) (p : ℙ K (Fin 4 → K)) : K :=
  -((p.rep 3 / p.rep 2) ^ m)
/-- Definitional unfolding of `DiophantineTuple.fermatEulerEvenB`. -/
theorem fermatEulerEvenB_def {K : Type*} [Field K] (m : ℕ) (p : ℙ K (Fin 4 → K)) :
    fermatEulerEvenB m p = -((p.rep 3 / p.rep 2) ^ m) := by rfl

/-- Third coordinate `(Y^(2m) - W^(2m)) / (Z^m W^m)` of the even-exponent Fermat–Euler quadruple
map on `ℙ K (Fin 4 → K)`. -/
noncomputable def fermatEulerEvenC {K : Type*} [Field K] (m : ℕ) (p : ℙ K (Fin 4 → K)) : K :=
  (p.rep 1 ^ (2 * m) - p.rep 3 ^ (2 * m)) / (p.rep 2 ^ m * p.rep 3 ^ m)
/-- Definitional unfolding of `DiophantineTuple.fermatEulerEvenC`. -/
theorem fermatEulerEvenC_def {K : Type*} [Field K] (m : ℕ) (p : ℙ K (Fin 4 → K)) :
    fermatEulerEvenC m p =
      (p.rep 1 ^ (2 * m) - p.rep 3 ^ (2 * m)) / (p.rep 2 ^ m * p.rep 3 ^ m) := by rfl

/-- Fourth coordinate `(Z / W)^m` of the even-exponent Fermat–Euler quadruple map on
`ℙ K (Fin 4 → K)`. -/
noncomputable def fermatEulerEvenD {K : Type*} [Field K] (m : ℕ) (p : ℙ K (Fin 4 → K)) : K :=
  (p.rep 2 / p.rep 3) ^ m
/-- Definitional unfolding of `DiophantineTuple.fermatEulerEvenD`. -/
theorem fermatEulerEvenD_def {K : Type*} [Field K] (m : ℕ) (p : ℙ K (Fin 4 → K)) :
    fermatEulerEvenD m p = (p.rep 2 / p.rep 3) ^ m := by rfl

private lemma fermatEulerEvenCoord_mk {K : Type*} [Field K] (m : ℕ) (i : Fin 4)
    (v : Fin 4 → K) (hv : v ≠ 0) :
    ((Projectivization.mk K v hv).rep i ^ (2 * m) -
        (Projectivization.mk K v hv).rep 3 ^ (2 * m)) /
      ((Projectivization.mk K v hv).rep 2 ^ m * (Projectivization.mk K v hv).rep 3 ^ m) =
      (v i ^ (2 * m) - v 3 ^ (2 * m)) / (v 2 ^ m * v 3 ^ m) := by
  obtain ⟨c, hrep⟩ := exists_unit_mk_rep_apply v hv
  rw [hrep i, hrep 2, hrep 3]
  have hcm : (c : K) ^ m * (c : K) ^ m ≠ 0 :=
    mul_ne_zero (pow_ne_zero m c.ne_zero) (pow_ne_zero m c.ne_zero)
  have hnum : ((c : K) * v i) ^ (2 * m) - ((c : K) * v 3) ^ (2 * m) =
      ((c : K) ^ m * (c : K) ^ m) * (v i ^ (2 * m) - v 3 ^ (2 * m)) := by
    rw [mul_pow, mul_pow, two_mul, pow_add]; ring
  have hden : ((c : K) * v 2) ^ m * ((c : K) * v 3) ^ m =
      ((c : K) ^ m * (c : K) ^ m) * (v 2 ^ m * v 3 ^ m) := by rw [mul_pow, mul_pow]; ring
  rw [hnum, hden, mul_div_mul_left _ _ hcm]

@[simp, grind =]
theorem fermatEulerEvenA_mk {K : Type*} [Field K] (m : ℕ) (v : Fin 4 → K) (hv : v ≠ 0) :
    fermatEulerEvenA m (Projectivization.mk K v hv) =
      (v 0 ^ (2 * m) - v 3 ^ (2 * m)) / (v 2 ^ m * v 3 ^ m) :=
  fermatEulerEvenCoord_mk m 0 v hv
@[simp, grind =]
theorem fermatEulerEvenB_mk {K : Type*} [Field K] (m : ℕ) (v : Fin 4 → K) (hv : v ≠ 0) :
    fermatEulerEvenB m (Projectivization.mk K v hv) = -((v 3 / v 2) ^ m) := by
  rw [fermatEulerEvenB_def]
  obtain ⟨c, hrep⟩ := exists_unit_mk_rep_apply v hv
  rw [hrep 2, hrep 3, mul_div_mul_left _ _ c.ne_zero]
@[simp, grind =]
theorem fermatEulerEvenC_mk {K : Type*} [Field K] (m : ℕ) (v : Fin 4 → K) (hv : v ≠ 0) :
    fermatEulerEvenC m (Projectivization.mk K v hv) =
      (v 1 ^ (2 * m) - v 3 ^ (2 * m)) / (v 2 ^ m * v 3 ^ m) :=
  fermatEulerEvenCoord_mk m 1 v hv
@[simp, grind =]
theorem fermatEulerEvenD_mk {K : Type*} [Field K] (m : ℕ) (v : Fin 4 → K) (hv : v ≠ 0) :
    fermatEulerEvenD m (Projectivization.mk K v hv) = (v 2 / v 3) ^ m := by
  rw [fermatEulerEvenD_def]
  obtain ⟨c, hrep⟩ := exists_unit_mk_rep_apply v hv
  rw [hrep 2, hrep 3, mul_div_mul_left _ _ c.ne_zero]

/-- The candidate rational `(2 * m)`-th power Diophantine quadruple
`{a, b, c, d} ⊆ ℚ` attached to a point `p ∈ ℙ ℚ (Fin 4 → ℚ)`. -/
noncomputable def fermatEulerEvenQuadruple (m : ℕ) (p : ℙ ℚ (Fin 4 → ℚ)) : Finset ℚ :=
  {fermatEulerEvenA m p, fermatEulerEvenB m p, fermatEulerEvenC m p, fermatEulerEvenD m p}
/-- Definitional unfolding of `DiophantineTuple.fermatEulerEvenQuadruple`. -/
theorem fermatEulerEvenQuadruple_def (m : ℕ) (p : ℙ ℚ (Fin 4 → ℚ)) :
    fermatEulerEvenQuadruple m p =
      {fermatEulerEvenA m p, fermatEulerEvenB m p,
       fermatEulerEvenC m p, fermatEulerEvenD m p} := by rfl
@[simp, grind =]
theorem fermatEulerEvenQuadruple_mk (m : ℕ) (v : Fin 4 → ℚ) (hv : v ≠ 0) :
    fermatEulerEvenQuadruple m (Projectivization.mk ℚ v hv) =
      {(v 0 ^ (2 * m) - v 3 ^ (2 * m)) / (v 2 ^ m * v 3 ^ m),
       -((v 3 / v 2) ^ m),
       (v 1 ^ (2 * m) - v 3 ^ (2 * m)) / (v 2 ^ m * v 3 ^ m),
       (v 2 / v 3) ^ m} := by
  simp [fermatEulerEvenQuadruple_def]

/-- For every point `p` on the even-degree Fermat–Euler surface `fermatEulerSurface K (2 * m)` with
`Z * W ≠ 0` (`IsZWNonzero p`), the four quantities `fermatEulerEvenA/B/C/D m p` satisfy the six
pairwise `(2 * m)`-th power shifted-product identities. -/
theorem fermatEulerEven_pairwise_identities {K : Type*} [Field K] {m : ℕ} {p : ℙ K (Fin 4 → K)}
    (hp : p ∈ fermatEulerSurface K (2 * m)) (hZW : IsZWNonzero p) :
    fermatEulerEvenA m p * fermatEulerEvenB m p + 1 = projRatio 1 2 p ^ (2 * m) ∧
      fermatEulerEvenA m p * fermatEulerEvenC m p + 1 =
        (projRatio 0 2 p * projRatio 1 3 p) ^ (2 * m) ∧
      fermatEulerEvenA m p * fermatEulerEvenD m p + 1 = projRatio 0 3 p ^ (2 * m) ∧
      fermatEulerEvenB m p * fermatEulerEvenC m p + 1 = projRatio 0 2 p ^ (2 * m) ∧
      fermatEulerEvenB m p * fermatEulerEvenD m p + 1 = 0 ∧
      fermatEulerEvenC m p * fermatEulerEvenD m p + 1 = projRatio 1 3 p ^ (2 * m) := by
  induction p using Projectivization.ind with
  | h v hv =>
    obtain ⟨hsurf, hv2, hv3⟩ := unpack_surface_zw hv hp hZW
    have hv2m : v 2 ^ m ≠ 0 := pow_ne_zero m hv2
    have hv3m : v 3 ^ m ≠ 0 := pow_ne_zero m hv3
    simp only [fermatEulerEvenA_mk, fermatEulerEvenB_mk, fermatEulerEvenC_mk, fermatEulerEvenD_mk,
      projRatio_mk]
    have hd_inv : (v 2 / v 3) ^ m = ((v 3 / v 2) ^ m)⁻¹ := by rw [← inv_pow, inv_div]
    rw [hd_inv]
    refine master_pairwise_identities hsurf hv2 hv3 (pow_ne_zero m (div_ne_zero hv3 hv2)) ?_ ?_
    · rw [div_pow, two_mul, pow_add]; field_simp
    · rw [← hd_inv, div_pow, mul_assoc, mul_div_cancel₀ _ hv3m, two_mul, pow_add]

/-- Sharp characterization in even degree `k = 2 * m` (`2 ≤ k`): for `p ∈ fermatEulerSurface ℚ k`
with `IsZWNonzero p`, `fermatEulerEvenQuadruple m p` is a `k`-th power rational Diophantine
quadruple if and only if `IsFermatEulerNondeg k p` holds. -/
theorem isPowerDiophantineTuple_fermatEulerEven_iff {k m : ℕ} (hk : 2 ≤ k) (hm : k = 2 * m)
    {p : ℙ ℚ (Fin 4 → ℚ)} (hp : p ∈ fermatEulerSurface ℚ k) (hZW : IsZWNonzero p) :
    IsPowerDiophantineTuple k 4 (fermatEulerEvenQuadruple m p) ↔ IsFermatEulerNondeg k p := by
  subst hm
  induction p using Projectivization.ind with
  | h v hv =>
    obtain ⟨hsurf, hv2, hv3⟩ := unpack_surface_zw hv hp hZW
    have hv2m : v 2 ^ m ≠ 0 := pow_ne_zero m hv2
    have hv3m : v 3 ^ m ≠ 0 := pow_ne_zero m hv3
    rw [fermatEulerEvenQuadruple_mk, isFermatEulerNondeg_mk_iff]
    have hd_inv : (v 2 / v 3) ^ m = ((v 3 / v 2) ^ m)⁻¹ := by rw [← inv_pow, inv_div]
    rw [hd_inv]
    refine master_quadruple_iff hk hsurf hv2 hv3 (mul_ne_zero hv2m hv3m)
      (pow_ne_zero m (div_ne_zero hv3 hv2)) ?_ ?_
    · rw [div_pow, two_mul, pow_add]; field_simp
    · rw [← hd_inv, div_pow, mul_assoc, mul_div_cancel₀ _ hv3m, two_mul, pow_add]

/-- Every nondegenerate rational point `p ∈ fermatEulerSurface ℚ k` of even degree `k = 2 * m`
(`2 ≤ k`) produces a `k`-th power rational Diophantine quadruple `fermatEulerEvenQuadruple m p`. -/
theorem isPowerDiophantineTuple_fermatEulerEven {k m : ℕ} (hk : 2 ≤ k) (hm : k = 2 * m)
    {p : ℙ ℚ (Fin 4 → ℚ)} (hp : p ∈ fermatEulerSurface ℚ k) (hnd : IsFermatEulerNondeg k p) :
    IsPowerDiophantineTuple k 4 (fermatEulerEvenQuadruple m p) :=
  (isPowerDiophantineTuple_fermatEulerEven_iff hk hm hp hnd.isZWNonzero).mpr hnd

/-- Explicit homogeneous-coordinate form of the even-degree Fermat–Euler quadruple construction:
if `X^k + Y^k = Z^k + W^k` in `ℚ` with `k = 2 * m`, `2 ≤ k`, and
`X * Y * Z * W * (X^k - Y^k) * (X^k - W^k) * (Y^k - W^k) ≠ 0`, then
`{(X^k - W^k) / (Z^m W^m), -(W / Z)^m, (Y^k - W^k) / (Z^m W^m), (Z / W)^m}` is a `k`-th power
rational Diophantine quadruple. -/
theorem isPowerDiophantineTuple_fermatEulerEven_coords {k m : ℕ} (hk : 2 ≤ k) (hm : k = 2 * m)
    {X Y Z W : ℚ} (hsurf : X ^ k + Y ^ k = Z ^ k + W ^ k)
    (hnd : X * Y * Z * W * (X ^ k - Y ^ k) * (X ^ k - W ^ k) * (Y ^ k - W ^ k) ≠ 0) :
    IsPowerDiophantineTuple k 4
      ({(X ^ k - W ^ k) / (Z ^ m * W ^ m), -((W / Z) ^ m),
        (Y ^ k - W ^ k) / (Z ^ m * W ^ m), (Z / W) ^ m} : Finset ℚ) := by
  have hv : (![X, Y, Z, W] : Fin 4 → ℚ) ≠ 0 := fun h0 ↦ by
    have hZ0 : Z = 0 := congrFun h0 2; exact hnd (by simp [hZ0])
  have hres := isPowerDiophantineTuple_fermatEulerEven hk hm
    (p := Projectivization.mk ℚ ![X, Y, Z, W] hv)
    (by rwa [mem_fermatEulerSurface_mk_iff]) (by rwa [isFermatEulerNondeg_mk_iff])
  rw [fermatEulerEvenQuadruple_mk] at hres
  simpa [hm] using hres

/-- Concrete nondegenerate point `[1 : 8 : 4 : 7]` on the quadratic Fermat–Euler surface
`X^2 + Y^2 = Z^2 + W^2` (`1^2 + 8^2 = 65 = 4^2 + 7^2`). -/
noncomputable def fermatEulerEvenBenchmarkPoint : ℙ ℚ (Fin 4 → ℚ) :=
  Projectivization.mk ℚ ![1, 8, 4, 7] (by
    intro h0; have h1 : (1 : ℚ) = 0 := congrFun h0 0; norm_num at h1)

/-- Definitional unfolding of `DiophantineTuple.fermatEulerEvenBenchmarkPoint`. -/
theorem fermatEulerEvenBenchmarkPoint_def :
    fermatEulerEvenBenchmarkPoint =
      Projectivization.mk ℚ ![1, 8, 4, 7] (by
        intro h0; have h1 : (1 : ℚ) = 0 := congrFun h0 0; norm_num at h1) := by rfl

/-- Intended-domain sanity check for the even-degree construction: evaluating
`fermatEulerEvenQuadruple 1` at `fermatEulerEvenBenchmarkPoint` (`[1 : 8 : 4 : 7]`) produces a
genuine rational Diophantine quadruple (`{-12 / 7, -7 / 4, 15 / 28, 4 / 7}`). -/
theorem isPowerDiophantineTuple_fermatEulerEvenBenchmark :
    IsPowerDiophantineTuple 2 4 (fermatEulerEvenQuadruple 1 fermatEulerEvenBenchmarkPoint) := by
  refine isPowerDiophantineTuple_fermatEulerEven (k := 2) (m := 1) (by decide) rfl ?_ ?_
  · rw [fermatEulerEvenBenchmarkPoint_def, mem_fermatEulerSurface_mk_iff]; norm_num
  · rw [fermatEulerEvenBenchmarkPoint_def, isFermatEulerNondeg_mk_iff]; norm_num

end EvenCase

/-! #### Square-ratio / odd-exponent case (`W / Z = λ^2`) -/

section OddSquareRatioCase

/-- First coordinate `(X^k - W^k) / (λ^k Z^k)` of the square-ratio Fermat–Euler quadruple map on
`ℙ K (Fin 4 → K)`. -/
noncomputable def fermatEulerOddA {K : Type*} [Field K] (k : ℕ) (lam : K)
    (p : ℙ K (Fin 4 → K)) : K :=
  (p.rep 0 ^ k - p.rep 3 ^ k) / (lam ^ k * p.rep 2 ^ k)
/-- Definitional unfolding of `DiophantineTuple.fermatEulerOddA`. -/
theorem fermatEulerOddA_def {K : Type*} [Field K] (k : ℕ) (lam : K) (p : ℙ K (Fin 4 → K)) :
    fermatEulerOddA k lam p = (p.rep 0 ^ k - p.rep 3 ^ k) / (lam ^ k * p.rep 2 ^ k) := by rfl

/-- Second coordinate `-λ^k` of the square-ratio Fermat–Euler quadruple map. -/
def fermatEulerOddB {K : Type*} [Field K] (k : ℕ) (lam : K) : K :=
  -(lam ^ k)
/-- Definitional unfolding of `DiophantineTuple.fermatEulerOddB`. -/
theorem fermatEulerOddB_def {K : Type*} [Field K] (k : ℕ) (lam : K) :
    fermatEulerOddB k lam = -(lam ^ k) := by rfl

/-- Third coordinate `(Y^k - W^k) / (λ^k Z^k)` of the square-ratio Fermat–Euler quadruple map on
`ℙ K (Fin 4 → K)`. -/
noncomputable def fermatEulerOddC {K : Type*} [Field K] (k : ℕ) (lam : K)
    (p : ℙ K (Fin 4 → K)) : K :=
  (p.rep 1 ^ k - p.rep 3 ^ k) / (lam ^ k * p.rep 2 ^ k)
/-- Definitional unfolding of `DiophantineTuple.fermatEulerOddC`. -/
theorem fermatEulerOddC_def {K : Type*} [Field K] (k : ℕ) (lam : K) (p : ℙ K (Fin 4 → K)) :
    fermatEulerOddC k lam p = (p.rep 1 ^ k - p.rep 3 ^ k) / (lam ^ k * p.rep 2 ^ k) := by rfl

/-- Fourth coordinate `(λ^k)⁻¹` (`= λ^(-k)`) of the square-ratio Fermat–Euler quadruple map. -/
def fermatEulerOddD {K : Type*} [Field K] (k : ℕ) (lam : K) : K :=
  (lam ^ k)⁻¹
/-- Definitional unfolding of `DiophantineTuple.fermatEulerOddD`. -/
theorem fermatEulerOddD_def {K : Type*} [Field K] (k : ℕ) (lam : K) :
    fermatEulerOddD k lam = (lam ^ k)⁻¹ := by rfl

private lemma fermatEulerOddCoord_mk {K : Type*} [Field K] (k : ℕ) (lam : K) (i : Fin 4)
    (v : Fin 4 → K) (hv : v ≠ 0) :
    ((Projectivization.mk K v hv).rep i ^ k - (Projectivization.mk K v hv).rep 3 ^ k) /
      (lam ^ k * (Projectivization.mk K v hv).rep 2 ^ k) =
      (v i ^ k - v 3 ^ k) / (lam ^ k * v 2 ^ k) := by
  obtain ⟨c, hrep⟩ := exists_unit_mk_rep_apply v hv
  rw [hrep i, hrep 2, hrep 3]
  have hck : (c : K) ^ k ≠ 0 := pow_ne_zero k c.ne_zero
  have hnum : ((c : K) * v i) ^ k - ((c : K) * v 3) ^ k = (c : K) ^ k * (v i ^ k - v 3 ^ k) := by
    rw [mul_pow, mul_pow, ← mul_sub]
  have hden : lam ^ k * ((c : K) * v 2) ^ k = (c : K) ^ k * (lam ^ k * v 2 ^ k) := by
    rw [mul_pow]; ring
  rw [hnum, hden, mul_div_mul_left _ _ hck]

@[simp, grind =]
theorem fermatEulerOddA_mk {K : Type*} [Field K] (k : ℕ) (lam : K) (v : Fin 4 → K)
    (hv : v ≠ 0) :
    fermatEulerOddA k lam (Projectivization.mk K v hv) =
      (v 0 ^ k - v 3 ^ k) / (lam ^ k * v 2 ^ k) :=
  fermatEulerOddCoord_mk k lam 0 v hv
@[simp, grind =]
theorem fermatEulerOddB_apply {K : Type*} [Field K] (k : ℕ) (lam : K) :
    fermatEulerOddB k lam = -(lam ^ k) := by rfl
@[simp, grind =]
theorem fermatEulerOddC_mk {K : Type*} [Field K] (k : ℕ) (lam : K) (v : Fin 4 → K)
    (hv : v ≠ 0) :
    fermatEulerOddC k lam (Projectivization.mk K v hv) =
      (v 1 ^ k - v 3 ^ k) / (lam ^ k * v 2 ^ k) :=
  fermatEulerOddCoord_mk k lam 1 v hv
@[simp, grind =]
theorem fermatEulerOddD_apply {K : Type*} [Field K] (k : ℕ) (lam : K) :
    fermatEulerOddD k lam = (lam ^ k)⁻¹ := by rfl

/-- The candidate rational `k`-th power Diophantine quadruple `{a, b, c, d} ⊆ ℚ` attached to a
point `p ∈ ℙ ℚ (Fin 4 → ℚ)` with square ratio `W / Z = lam^2`. -/
noncomputable def fermatEulerOddQuadruple (k : ℕ) (lam : ℚ) (p : ℙ ℚ (Fin 4 → ℚ)) : Finset ℚ :=
  {fermatEulerOddA k lam p, fermatEulerOddB k lam, fermatEulerOddC k lam p, fermatEulerOddD k lam}
/-- Definitional unfolding of `DiophantineTuple.fermatEulerOddQuadruple`. -/
theorem fermatEulerOddQuadruple_def (k : ℕ) (lam : ℚ) (p : ℙ ℚ (Fin 4 → ℚ)) :
    fermatEulerOddQuadruple k lam p =
      {fermatEulerOddA k lam p, fermatEulerOddB k lam,
       fermatEulerOddC k lam p, fermatEulerOddD k lam} := by rfl
@[simp, grind =]
theorem fermatEulerOddQuadruple_mk (k : ℕ) (lam : ℚ) (v : Fin 4 → ℚ) (hv : v ≠ 0) :
    fermatEulerOddQuadruple k lam (Projectivization.mk ℚ v hv) =
      {(v 0 ^ k - v 3 ^ k) / (lam ^ k * v 2 ^ k),
       -(lam ^ k),
       (v 1 ^ k - v 3 ^ k) / (lam ^ k * v 2 ^ k),
       (lam ^ k)⁻¹} := by
  simp [fermatEulerOddQuadruple_def]

private lemma unpack_square_ratio {K : Type*} [Field K] {lam : K} {v : Fin 4 → K}
    (hv : v ≠ 0) (hv2 : v 2 ≠ 0) (hv3 : v 3 ≠ 0)
    (hratio : projRatio 3 2 (Projectivization.mk K v hv) = lam ^ 2) :
    v 3 = lam ^ 2 * v 2 ∧ lam ≠ 0 := by
  rw [projRatio_mk] at hratio
  have hW_eq : v 3 = lam ^ 2 * v 2 := (div_eq_iff hv2).mp hratio
  refine ⟨hW_eq, fun h0 ↦ hv3 ?_⟩
  rw [hW_eq, h0]; ring

/-- For every degree `k : ℕ` (in particular every odd `k`), every point
`p ∈ fermatEulerSurface K k` with `Z * W ≠ 0` (`IsZWNonzero p`), and every `lam : K` satisfying
`projRatio 3 2 p = lam^2`, the four quantities `fermatEulerOddA/B/C/D k lam p` satisfy the six
pairwise `k`-th power shifted-product identities (with `lam ≠ 0` forced automatically by
`IsZWNonzero p`). -/
theorem fermatEulerOdd_pairwise_identities {K : Type*} [Field K] {k : ℕ} {lam : K}
    {p : ℙ K (Fin 4 → K)} (hp : p ∈ fermatEulerSurface K k) (hZW : IsZWNonzero p)
    (hratio : projRatio 3 2 p = lam ^ 2) :
    fermatEulerOddA k lam p * fermatEulerOddB k lam + 1 = projRatio 1 2 p ^ k ∧
      fermatEulerOddA k lam p * fermatEulerOddC k lam p + 1 =
        (projRatio 0 2 p * projRatio 1 3 p) ^ k ∧
      fermatEulerOddA k lam p * fermatEulerOddD k lam + 1 = projRatio 0 3 p ^ k ∧
      fermatEulerOddB k lam * fermatEulerOddC k lam p + 1 = projRatio 0 2 p ^ k ∧
      fermatEulerOddB k lam * fermatEulerOddD k lam + 1 = 0 ∧
      fermatEulerOddC k lam p * fermatEulerOddD k lam + 1 = projRatio 1 3 p ^ k := by
  induction p using Projectivization.ind with
  | h v hv =>
    obtain ⟨hsurf, hv2, hv3⟩ := unpack_surface_zw hv hp hZW
    obtain ⟨hW_eq, hlam⟩ := unpack_square_ratio hv hv2 hv3 hratio
    have hlamk : lam ^ k ≠ 0 := pow_ne_zero k hlam
    simp only [fermatEulerOddA_mk, fermatEulerOddB_apply, fermatEulerOddC_mk, fermatEulerOddD_apply,
      projRatio_mk]
    refine master_pairwise_identities hsurf hv2 hv3 hlamk ?_ ?_
    · rw [hW_eq, mul_pow, ← pow_mul, mul_comm 2 k, pow_mul]; ring
    · rw [mul_right_comm, mul_inv_cancel₀ hlamk, one_mul]

/-- Sharp characterization on the square-ratio locus `W / Z = lam^2` for all exponents `2 ≤ k`
(covering in particular every odd `k ≥ 3`): for `p ∈ fermatEulerSurface ℚ k` with `IsZWNonzero p`
and `projRatio 3 2 p = lam^2`, `fermatEulerOddQuadruple k lam p` is a `k`-th power rational
Diophantine quadruple if and only if `IsFermatEulerNondeg k p` holds. -/
theorem isPowerDiophantineTuple_fermatEulerOdd_iff {k : ℕ} (hk : 2 ≤ k) {lam : ℚ}
    {p : ℙ ℚ (Fin 4 → ℚ)} (hp : p ∈ fermatEulerSurface ℚ k) (hZW : IsZWNonzero p)
    (hratio : projRatio 3 2 p = lam ^ 2) :
    IsPowerDiophantineTuple k 4 (fermatEulerOddQuadruple k lam p) ↔ IsFermatEulerNondeg k p := by
  induction p using Projectivization.ind with
  | h v hv =>
    obtain ⟨hsurf, hv2, hv3⟩ := unpack_surface_zw hv hp hZW
    obtain ⟨hW_eq, hlam⟩ := unpack_square_ratio hv hv2 hv3 hratio
    have hlamk : lam ^ k ≠ 0 := pow_ne_zero k hlam
    rw [fermatEulerOddQuadruple_mk, isFermatEulerNondeg_mk_iff]
    refine master_quadruple_iff hk hsurf hv2 hv3 (mul_ne_zero hlamk (pow_ne_zero k hv2)) hlamk ?_ ?_
    · rw [hW_eq, mul_pow, ← pow_mul, mul_comm 2 k, pow_mul]; ring
    · rw [mul_right_comm, mul_inv_cancel₀ hlamk, one_mul]

/-- Every nondegenerate rational point `p ∈ fermatEulerSurface ℚ k` (`2 ≤ k`, covering in
particular every odd `k ≥ 3`) whose coordinate ratio `W / Z` (`projRatio 3 2 p`) equals `lam^2` for
`lam ∈ ℚˣ` produces a `k`-th power rational Diophantine quadruple
`fermatEulerOddQuadruple k (lam : ℚ) p`. -/
theorem isPowerDiophantineTuple_fermatEulerOdd {k : ℕ} (hk : 2 ≤ k)
    {p : ℙ ℚ (Fin 4 → ℚ)} (hp : p ∈ fermatEulerSurface ℚ k) (lam : ℚˣ)
    (hratio : projRatio 3 2 p = (lam : ℚ) ^ 2) (hnd : IsFermatEulerNondeg k p) :
    IsPowerDiophantineTuple k 4 (fermatEulerOddQuadruple k (lam : ℚ) p) :=
  (isPowerDiophantineTuple_fermatEulerOdd_iff hk hp hnd.isZWNonzero hratio).mpr hnd

/-- Explicit homogeneous-coordinate form of the square-ratio Fermat–Euler quadruple construction
for all `2 ≤ k` (covering in particular every odd `k ≥ 3`): if `X^k + Y^k = Z^k + W^k` in `ℚ`,
`W / Z = lam^2` for `lam ∈ ℚˣ`, and
`X * Y * Z * W * (X^k - Y^k) * (X^k - W^k) * (Y^k - W^k) ≠ 0`, then
`{(X^k - W^k) / (lam^k Z^k), -lam^k, (Y^k - W^k) / (lam^k Z^k), (lam^k)⁻¹}` is a `k`-th power
rational Diophantine quadruple. -/
theorem isPowerDiophantineTuple_fermatEulerOdd_coords {k : ℕ} (hk : 2 ≤ k) {X Y Z W : ℚ}
    (hsurf : X ^ k + Y ^ k = Z ^ k + W ^ k) (lam : ℚˣ) (hratio : W / Z = (lam : ℚ) ^ 2)
    (hnd : X * Y * Z * W * (X ^ k - Y ^ k) * (X ^ k - W ^ k) * (Y ^ k - W ^ k) ≠ 0) :
    IsPowerDiophantineTuple k 4
      ({(X ^ k - W ^ k) / ((lam : ℚ) ^ k * Z ^ k), -((lam : ℚ) ^ k),
        (Y ^ k - W ^ k) / ((lam : ℚ) ^ k * Z ^ k), ((lam : ℚ) ^ k)⁻¹} : Finset ℚ) := by
  have hv : (![X, Y, Z, W] : Fin 4 → ℚ) ≠ 0 := fun h0 ↦ by
    have hZ0 : Z = 0 := congrFun h0 2; exact hnd (by simp [hZ0])
  have hres := isPowerDiophantineTuple_fermatEulerOdd hk
    (p := Projectivization.mk ℚ ![X, Y, Z, W] hv)
    (by rwa [mem_fermatEulerSurface_mk_iff]) lam (by rwa [projRatio_mk])
    (by rwa [isFermatEulerNondeg_mk_iff])
  rwa [fermatEulerOddQuadruple_mk] at hres

end OddSquareRatioCase

end FermatEulerMaps

/-! ### Part 3: Batta–Szikszai–Tengely cubic family and infinitude of cubic quadruples -/

section BattaSzikszaiTengelyCubic

/-- Homogeneous coordinate vector
`[K^2 (K^6 + 2), -(2 K^6 + 1), K^6 - 1, K^2 (K^6 - 1)]` parametrizing a rational curve on the
cubic Fermat–Euler surface `X^3 + Y^3 = Z^3 + W^3`. -/
def bstCubicVec (K : ℚ) : Fin 4 → ℚ :=
  ![K ^ 2 * (K ^ 6 + 2), -(2 * K ^ 6 + 1), K ^ 6 - 1, K ^ 2 * (K ^ 6 - 1)]
/-- Definitional unfolding of `DiophantineTuple.bstCubicVec`. -/
theorem bstCubicVec_def (K : ℚ) :
    bstCubicVec K =
      ![K ^ 2 * (K ^ 6 + 2), -(2 * K ^ 6 + 1), K ^ 6 - 1, K ^ 2 * (K ^ 6 - 1)] := by rfl
/-- For every `K : ℚ`, `bstCubicVec K` is nonzero because its second coordinate `-(2 K^6 + 1)` is
strictly negative. -/
theorem bstCubicVec_ne_zero (K : ℚ) : bstCubicVec K ≠ 0 := by
  intro h0
  have h1 : bstCubicVec K 1 = 0 := congrFun h0 1
  rw [bstCubicVec_def] at h1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  nlinarith [sq_nonneg (K ^ 3)]

/-- Projective point `[K^2 (K^6 + 2) : -(2 K^6 + 1) : K^6 - 1 : K^2 (K^6 - 1)] ∈ ℙ ℚ (Fin 4 → ℚ)`
attached to any rational parameter `K : ℚ`. -/
noncomputable def bstCubicPoint (K : ℚ) : ℙ ℚ (Fin 4 → ℚ) :=
  Projectivization.mk ℚ (bstCubicVec K) (bstCubicVec_ne_zero K)
/-- Definitional unfolding of `DiophantineTuple.bstCubicPoint`. -/
theorem bstCubicPoint_def (K : ℚ) :
    bstCubicPoint K = Projectivization.mk ℚ (bstCubicVec K) (bstCubicVec_ne_zero K) := by rfl
/-- For every `K : ℚ`, `bstCubicPoint K` lies on the cubic Fermat–Euler surface
`fermatEulerSurface ℚ 3` (`X^3 + Y^3 = Z^3 + W^3`). -/
theorem bstCubicPoint_mem_fermatEulerSurface_three (K : ℚ) :
    bstCubicPoint K ∈ fermatEulerSurface ℚ 3 := by
  rw [bstCubicPoint_def, mem_fermatEulerSurface_mk_iff, bstCubicVec_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma k_pow_six_sub_one_ne_zero {K : ℚ} (hK1 : K ≠ 1) (hKn1 : K ≠ -1) :
    K ^ 6 - 1 ≠ 0 := by
  have hfac : K ^ 6 - 1 = (K - 1) * (K + 1) * (K ^ 4 + K ^ 2 + 1) := by ring
  rw [hfac]
  have hpos : K ^ 4 + K ^ 2 + 1 ≠ 0 := by nlinarith [sq_nonneg (K ^ 2), sq_nonneg K]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hK1)
    (fun h ↦ hKn1 (by linear_combination h))) hpos

/-- For `K ∈ ℚ` with `K ≠ 0`, `K ≠ 1`, and `K ≠ -1`, `bstCubicPoint K` has nonzero `Z` and `W`
coordinates (`IsZWNonzero (bstCubicPoint K)`). -/
theorem isZWNonzero_bstCubicPoint {K : ℚ} (hK0 : K ≠ 0) (hK1 : K ≠ 1) (hKn1 : K ≠ -1) :
    IsZWNonzero (bstCubicPoint K) := by
  rw [bstCubicPoint_def, isZWNonzero_mk_iff, bstCubicVec_def]
  simp only [Matrix.cons_val]
  have hZ : K ^ 6 - 1 ≠ 0 := k_pow_six_sub_one_ne_zero hK1 hKn1
  exact mul_ne_zero hZ (mul_ne_zero (pow_ne_zero 2 hK0) hZ)

/-- For `K ∈ ℚ` with `K ≠ 1` and `K ≠ -1`, the coordinate ratio `W / Z` (`projRatio 3 2`) of
`bstCubicPoint K` equals `K^2`. -/
theorem projRatio_bstCubicPoint {K : ℚ} (hK1 : K ≠ 1) (hKn1 : K ≠ -1) :
    projRatio 3 2 (bstCubicPoint K) = K ^ 2 := by
  rw [bstCubicPoint_def, projRatio_mk, bstCubicVec_def]
  simp only [Matrix.cons_val]
  exact mul_div_cancel_right₀ (K ^ 2) (k_pow_six_sub_one_ne_zero hK1 hKn1)

private lemma rat_cube_sub_ne_zero_of_ne {x y : ℚ} (hxy : x ≠ y) : x ^ 3 - y ^ 3 ≠ 0 := by
  intro h0
  have hfac : (x - y) * ((x + y / 2) ^ 2 + 3 / 4 * y ^ 2) = 0 := by linear_combination h0
  rcases mul_eq_zero.mp hfac with hsub | hsum
  · exact hxy (sub_eq_zero.mp hsub)
  · have hy0 : y = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x + y / 2), sq_nonneg y])
    have hx0 : x = 0 := sq_eq_zero_iff.mp (by rw [hy0] at hsum; nlinarith)
    exact hxy (hx0.trans hy0.symm)

/-- `bstCubicPoint K` satisfies the cubic Fermat–Euler nondegeneracy condition
`IsFermatEulerNondeg 3 (bstCubicPoint K)` if and only if `K ≠ 0`, `K ≠ 1`, and `K ≠ -1`. -/
theorem isFermatEulerNondeg_bstCubicPoint_iff (K : ℚ) :
    IsFermatEulerNondeg 3 (bstCubicPoint K) ↔ K ≠ 0 ∧ K ≠ 1 ∧ K ≠ -1 := by
  rw [bstCubicPoint_def, isFermatEulerNondeg_mk_iff, bstCubicVec_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · intro hnd
    have h4 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hnd))
    have hW : K ^ 2 * (K ^ 6 - 1) ≠ 0 := right_ne_zero_of_mul h4
    exact ⟨fun h0 ↦ hW (by simp [h0]), fun h1 ↦ hW (by norm_num [h1]),
      fun hn1 ↦ hW (by norm_num [hn1])⟩
  · rintro ⟨hK0, hK1, hKn1⟩
    have hK2 : K ^ 2 ≠ 0 := pow_ne_zero 2 hK0
    have hZ : K ^ 6 - 1 ≠ 0 := k_pow_six_sub_one_ne_zero hK1 hKn1
    have hX : K ^ 2 * (K ^ 6 + 2) ≠ 0 := mul_ne_zero hK2 (by nlinarith [sq_nonneg (K ^ 3)])
    have hY : -(2 * K ^ 6 + 1) ≠ 0 := by nlinarith [sq_nonneg (K ^ 3)]
    have hW : K ^ 2 * (K ^ 6 - 1) ≠ 0 := mul_ne_zero hK2 hZ
    have hXY : (K ^ 2 * (K ^ 6 + 2)) ^ 3 - (-(2 * K ^ 6 + 1)) ^ 3 ≠ 0 :=
      rat_cube_sub_ne_zero_of_ne fun heq ↦ by
        have : (K ^ 4) ^ 2 + 2 * (K ^ 3) ^ 2 + 2 * K ^ 2 + 1 = 0 := by linear_combination heq
        nlinarith [sq_nonneg (K ^ 4), sq_nonneg (K ^ 3), sq_nonneg K]
    have hXW : (K ^ 2 * (K ^ 6 + 2)) ^ 3 - (K ^ 2 * (K ^ 6 - 1)) ^ 3 ≠ 0 :=
      rat_cube_sub_ne_zero_of_ne fun heq ↦ hK2 (by linear_combination (1 / 3 : ℚ) * heq)
    have hYW : (-(2 * K ^ 6 + 1)) ^ 3 - (K ^ 2 * (K ^ 6 - 1)) ^ 3 ≠ 0 :=
      rat_cube_sub_ne_zero_of_ne fun heq ↦ by
        have : (K ^ 4 - 1 / 2) ^ 2 + 2 * (K ^ 3) ^ 2 + (K ^ 2 - 1 / 2) ^ 2 + 1 / 2 = 0 := by
          linear_combination -heq
        nlinarith [sq_nonneg (K ^ 4 - 1 / 2), sq_nonneg (K ^ 3), sq_nonneg (K ^ 2 - 1 / 2)]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hX hY) hZ) hW) hXY) hXW) hYW

/-- Explicit rational formula for `a = fermatEulerOddA 3 K (bstCubicPoint K)` when `K ≠ 0`,
`K ≠ 1`, and `K ≠ -1`. -/
theorem fermatEulerOddA_bstCubicPoint {K : ℚ} (hK0 : K ≠ 0) (hK1 : K ≠ 1) (hKn1 : K ≠ -1) :
    fermatEulerOddA 3 K (bstCubicPoint K) =
      9 * K ^ 3 * (K ^ 12 + K ^ 6 + 1) / (K ^ 6 - 1) ^ 3 := by
  rw [bstCubicPoint_def, fermatEulerOddA_mk, bstCubicVec_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val]
  have hZ3 : (K ^ 6 - 1) ^ 3 ≠ 0 := pow_ne_zero 3 (k_pow_six_sub_one_ne_zero hK1 hKn1)
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hK0) hZ3) hZ3]
  ring
/-- Explicit rational formula for `b = fermatEulerOddB 3 K = -K^3`. -/
theorem fermatEulerOddB_bstCubicPoint (K : ℚ) :
    fermatEulerOddB 3 K = -K ^ 3 := by rfl
/-- Explicit rational formula for `c = fermatEulerOddC 3 K (bstCubicPoint K)` when `K ≠ 0`,
`K ≠ 1`, and `K ≠ -1`. -/
theorem fermatEulerOddC_bstCubicPoint {K : ℚ} (hK0 : K ≠ 0) (hK1 : K ≠ 1) (hKn1 : K ≠ -1) :
    fermatEulerOddC 3 K (bstCubicPoint K) =
      -(K ^ 24 + 5 * K ^ 18 + 15 * K ^ 12 + 5 * K ^ 6 + 1) / (K ^ 3 * (K ^ 6 - 1) ^ 3) := by
  rw [bstCubicPoint_def, fermatEulerOddC_mk, bstCubicVec_def]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
  have hden : K ^ 3 * (K ^ 6 - 1) ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hK0) (pow_ne_zero 3 (k_pow_six_sub_one_ne_zero hK1 hKn1))
  rw [div_eq_div_iff hden hden]
  ring
/-- Explicit rational formula for `d = fermatEulerOddD 3 K = 1 / K^3` when `K ≠ 0`. -/
theorem fermatEulerOddD_bstCubicPoint {K : ℚ} (hK0 : K ≠ 0) :
    fermatEulerOddD 3 K = 1 / K ^ 3 := by
  rw [fermatEulerOddD_def, eq_div_iff (pow_ne_zero 3 hK0), inv_mul_cancel₀ (pow_ne_zero 3 hK0)]

/-- The Batta–Szikszai–Tengely candidate cubic quadruple attached to `K : ℚ` via the odd-exponent
Fermat–Euler construction with `λ = K` at `bstCubicPoint K`. -/
noncomputable def bstCubicQuadruple (K : ℚ) : Finset ℚ :=
  fermatEulerOddQuadruple 3 K (bstCubicPoint K)
/-- Definitional unfolding of `DiophantineTuple.bstCubicQuadruple`. -/
theorem bstCubicQuadruple_def (K : ℚ) :
    bstCubicQuadruple K = fermatEulerOddQuadruple 3 K (bstCubicPoint K) := by rfl
/-- For `K ∈ ℚ` with `K ≠ 0`, `K ≠ 1`, and `K ≠ -1`, `bstCubicQuadruple K` equals the explicit
four-element rational set in `K`. -/
theorem bstCubicQuadruple_eq {K : ℚ} (hK0 : K ≠ 0) (hK1 : K ≠ 1) (hKn1 : K ≠ -1) :
    bstCubicQuadruple K =
      {9 * K ^ 3 * (K ^ 12 + K ^ 6 + 1) / (K ^ 6 - 1) ^ 3, -K ^ 3,
       -(K ^ 24 + 5 * K ^ 18 + 15 * K ^ 12 + 5 * K ^ 6 + 1) / (K ^ 3 * (K ^ 6 - 1) ^ 3),
       1 / K ^ 3} := by
  rw [bstCubicQuadruple_def, fermatEulerOddQuadruple_def,
    fermatEulerOddA_bstCubicPoint hK0 hK1 hKn1, fermatEulerOddB_bstCubicPoint,
    fermatEulerOddC_bstCubicPoint hK0 hK1 hKn1, fermatEulerOddD_bstCubicPoint hK0]

/-- Reparametrized Batta–Szikszai–Tengely cubic quadruple family in terms of `t = K^(-3)`. -/
def bstCubicParamQuadruple (t : ℚ) : Finset ℚ :=
  {-9 * (t ^ 5 + t ^ 3 + t) / (t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1), -(1 / t),
   (t ^ 8 + 5 * t ^ 6 + 15 * t ^ 4 + 5 * t ^ 2 + 1) / (t ^ 7 - 3 * t ^ 5 + 3 * t ^ 3 - t), t}
/-- Definitional unfolding of `DiophantineTuple.bstCubicParamQuadruple`. -/
theorem bstCubicParamQuadruple_def (t : ℚ) :
    bstCubicParamQuadruple t =
      {-9 * (t ^ 5 + t ^ 3 + t) / (t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1), -(1 / t),
       (t ^ 8 + 5 * t ^ 6 + 15 * t ^ 4 + 5 * t ^ 2 + 1) / (t ^ 7 - 3 * t ^ 5 + 3 * t ^ 3 - t),
       t} := by rfl

/-- Under `t = (K^3)⁻¹` (`K ≠ 0`, `K ≠ 1`, `K ≠ -1`), `bstCubicQuadruple K` coincides with the
Batta–Szikszai–Tengely rational cubic quadruple `bstCubicParamQuadruple (K^3)⁻¹`. -/
theorem bstCubicQuadruple_eq_bstCubicParamQuadruple {K : ℚ} (hK0 : K ≠ 0) (hK1 : K ≠ 1)
    (hKn1 : K ≠ -1) :
    bstCubicQuadruple K = bstCubicParamQuadruple (K ^ 3)⁻¹ := by
  let t : ℚ := (K ^ 3)⁻¹
  change bstCubicQuadruple K = bstCubicParamQuadruple t
  rw [bstCubicQuadruple_eq hK0 hK1 hKn1, bstCubicParamQuadruple_def]
  have hK3 : K ^ 3 ≠ 0 := pow_ne_zero 3 hK0
  have hZ : K ^ 6 - 1 ≠ 0 := k_pow_six_sub_one_ne_zero hK1 hKn1
  have hZ3 : (K ^ 6 - 1) ^ 3 ≠ 0 := pow_ne_zero 3 hZ
  have ht2 : t ^ 2 - 1 ≠ 0 := by
    have heq : t ^ 2 - 1 = -(K ^ 6 - 1) / K ^ 6 := by dsimp [t]; field_simp [hK0]; ring
    exact heq ▸ div_ne_zero (neg_ne_zero.mpr hZ) (pow_ne_zero 6 hK0)
  have hd1 : t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1 ≠ 0 :=
    (show t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1 = (t ^ 2 - 1) ^ 3 by ring) ▸ pow_ne_zero 3 ht2
  have hd2 : t ^ 7 - 3 * t ^ 5 + 3 * t ^ 3 - t ≠ 0 :=
    (show t ^ 7 - 3 * t ^ 5 + 3 * t ^ 3 - t = t * (t ^ 2 - 1) ^ 3 by ring) ▸
      mul_ne_zero (inv_ne_zero hK3) (pow_ne_zero 3 ht2)
  have ha : 9 * K ^ 3 * (K ^ 12 + K ^ 6 + 1) / (K ^ 6 - 1) ^ 3 =
      -9 * (t ^ 5 + t ^ 3 + t) / (t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1) := by
    rw [div_eq_div_iff hZ3 hd1]; dsimp [t]; field_simp [hK0]; ring
  have hb : -K ^ 3 = -(1 / t) :=
    congrArg Neg.neg ((eq_div_iff (inv_ne_zero hK3)).mpr (mul_inv_cancel₀ hK3))
  have hc : -(K ^ 24 + 5 * K ^ 18 + 15 * K ^ 12 + 5 * K ^ 6 + 1) / (K ^ 3 * (K ^ 6 - 1) ^ 3) =
      (t ^ 8 + 5 * t ^ 6 + 15 * t ^ 4 + 5 * t ^ 2 + 1) / (t ^ 7 - 3 * t ^ 5 + 3 * t ^ 3 - t) := by
    rw [div_eq_div_iff (mul_ne_zero hK3 hZ3) hd2]; dsimp [t]; field_simp [hK0]; ring
  have hd : 1 / K ^ 3 = t := (div_eq_iff hK3).mpr (inv_mul_cancel₀ hK3).symm
  rw [ha, hb, hc, hd]

/-- For every `K ∈ ℚ` with `K ≠ 0`, `K ≠ 1`, and `K ≠ -1`, `bstCubicQuadruple K` is a cubic
rational Diophantine quadruple (`k = 3`, `m = 4`). -/
theorem isPowerDiophantineTuple_bstCubicQuadruple {K : ℚ} (hK0 : K ≠ 0) (hK1 : K ≠ 1)
    (hKn1 : K ≠ -1) :
    IsPowerDiophantineTuple 3 4 (bstCubicQuadruple K) :=
  isPowerDiophantineTuple_fermatEulerOdd (by decide)
    (bstCubicPoint_mem_fermatEulerSurface_three K) (Units.mk0 K hK0)
    (projRatio_bstCubicPoint hK1 hKn1)
    ((isFermatEulerNondeg_bstCubicPoint_iff K).mpr ⟨hK0, hK1, hKn1⟩)
/-- For every `K ∈ ℚ` with `K ≠ 0`, `K ≠ 1`, and `K ≠ -1`, the `t = (K^3)⁻¹` reparametrization
`bstCubicParamQuadruple (K^3)⁻¹` is a cubic rational Diophantine quadruple. -/
theorem isPowerDiophantineTuple_bstCubicParamQuadruple {K : ℚ} (hK0 : K ≠ 0) (hK1 : K ≠ 1)
    (hKn1 : K ≠ -1) :
    IsPowerDiophantineTuple 3 4 (bstCubicParamQuadruple (K ^ 3)⁻¹) := by
  rw [← bstCubicQuadruple_eq_bstCubicParamQuadruple hK0 hK1 hKn1]
  exact isPowerDiophantineTuple_bstCubicQuadruple hK0 hK1 hKn1
/-- Concrete intended-domain sanity check for the cubic square-ratio construction at `K = 2`. -/
theorem isPowerDiophantineTuple_bstCubicQuadruple_two :
    IsPowerDiophantineTuple 3 4 (bstCubicQuadruple 2) :=
  isPowerDiophantineTuple_bstCubicQuadruple (by norm_num) (by norm_num) (by norm_num)

/-- There exist infinitely many cubic rational Diophantine quadruples (`k = 3`, `m = 4`). -/
theorem infinite_cubic_rational_diophantine_quadruples :
    {S : Finset ℚ | IsPowerDiophantineTuple 3 4 S}.Infinite := by
  intro hfin
  have hU_fin : (⋃ S ∈ {S : Finset ℚ | IsPowerDiophantineTuple 3 4 S}, (S : Set ℚ)).Finite :=
    hfin.biUnion fun S _ ↦ S.finite_toSet
  let f : ℕ → ℚ := fun n ↦ -(((n : ℚ) + 2) ^ 3)
  have hf_inj : Function.Injective f := StrictAnti.injective fun a b hab ↦
    neg_lt_neg (pow_lt_pow_left₀ (by exact_mod_cast Nat.add_lt_add_right hab 2)
      (by positivity) (by decide))
  have hrange_sub :
      Set.range f ⊆ ⋃ S ∈ {S : Finset ℚ | IsPowerDiophantineTuple 3 4 S}, (S : Set ℚ) := by
    rintro _ ⟨n, rfl⟩
    let K : ℚ := (n : ℚ) + 2
    have hK_ge : (2 : ℚ) ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℚ) n]
    have hK0 : K ≠ 0 := by linarith
    have hK1 : K ≠ 1 := by linarith
    have hKn1 : K ≠ -1 := by linarith
    refine Set.mem_biUnion (isPowerDiophantineTuple_bstCubicQuadruple hK0 hK1 hKn1) ?_
    change -K ^ 3 ∈ (bstCubicQuadruple K : Set ℚ)
    rw [Finset.mem_coe, bstCubicQuadruple_eq hK0 hK1 hKn1]
    simp
  exact (Set.infinite_range_of_injective hf_inj) (hU_fin.subset hrange_sub)

end BattaSzikszaiTengelyCubic

end Papers.arxiv_2604_19140.DiophantineTuple
