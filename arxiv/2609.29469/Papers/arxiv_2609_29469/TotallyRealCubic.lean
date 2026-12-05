module

/- Source paper attribution (adapted work):
   Title: A geometric proof of Peck's theorem
   Authors: Kavita Dhanda, Josh Flynn, Alan Haynes
   Source: https://arxiv.org/abs/2609.29469 (arXiv:2609.29469, 2026-09-24, math.NT)
   Copyright: Copyright (c) 2026 Kavita Dhanda, Josh Flynn, Alan Haynes
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Prepared without endorsement by the original authors or arXiv. -/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2609_29469.RealBasis

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.RingTheory.Polynomial.RationalRoot
import Papers.arxiv_2609_29469.LambdaCoords
import Papers.arxiv_2609_29469.PadicLittlewood
import Papers.arxiv_2609_29469.PeckTheorem
import Papers.arxiv_2609_29469.WeightedPeck

/-!
# Totally Real Cubic Witness: `ℚ(2 cos(2π/7))`

Concrete intended-domain non-vacuity witness on the totally real cubic field `ℚ(2 cos(2π/7))`
(`fig-totally-real-cubic.tex`, `r = 2, z = 0`) from Dhanda, Flynn, and Haynes, *A geometric proof
of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.totallyRealCubicAlpha`: the canonical totally real cubic tuple
  `(ρ, ρ²)` with `ρ = 2 cos(2π/7)`.
* `Papers.arxiv_2609_29469.irreducible_totallyRealCubicPoly`,
  `Papers.arxiv_2609_29469.isRealNumberFieldBasis_totallyRealCubic`: irreducibility of
  `X^3 + X^2 - 2 X - 1` over `ℚ` and proof that `(1, ρ, ρ²)` is a `ℚ`-basis of `ℚ(ρ)`.
* `Papers.arxiv_2609_29469.isTotallyReal_totallyRealCubic`,
  `Papers.arxiv_2609_29469.totallyRealCubic_nrRealPlaces_eq_three`,
  `Papers.arxiv_2609_29469.totallyRealCubic_nrComplexPlaces_eq_zero`,
  `Papers.arxiv_2609_29469.totallyRealCubic_units_rank_eq_two`: totally real signature
  `(3, 0)` and unit rank `2`.
* `Papers.arxiv_2609_29469.totallyRealCubic_traceDual_one`: explicit trace-dual basis element
  `α₁* = (-1 + 2 ρ + ρ²) / 7`.
* `Papers.arxiv_2609_29469.totallyRealCubic_peck_theorem`,
  `Papers.arxiv_2609_29469.totallyRealCubic_weighted_peck`,
  `Papers.arxiv_2609_29469.totallyRealCubic_peck_littlewood`,
  `Papers.arxiv_2609_29469.totallyRealCubic_peck_littlewood_liminf`,
  `Papers.arxiv_2609_29469.totallyRealCubic_padic_littlewood_liminf`,
  `Papers.arxiv_2609_29469.totallyRealCubic_padic_littlewood_eq_zero`: instantiations of the
  main approximation theorems on `ℚ(2 cos(2π/7))`.

## Source correspondence

* `fig-totally-real-cubic.tex` (arXiv:2609.29469), lines 1–3 (`ℚ(2 cos(2π/7))`):
  `totallyRealCubicAlpha`, `isRealNumberFieldBasis_totallyRealCubic`,
  `isTotallyReal_totallyRealCubic`, `totallyRealCubic_nrRealPlaces_eq_three`,
  `totallyRealCubic_nrComplexPlaces_eq_zero`, `totallyRealCubic_units_rank_eq_two`,
  `totallyRealCubic_traceDual_one`, `totallyRealCubic_peck_theorem`,
  `totallyRealCubic_weighted_peck`, `totallyRealCubic_peck_littlewood`,
  `totallyRealCubic_peck_littlewood_liminf`, `totallyRealCubic_padic_littlewood_liminf`,
  `totallyRealCubic_padic_littlewood_eq_zero`.

## Formalization Notes

None.
-/

public section

open Module NumberField NumberField.InfinitePlace
open scoped Polynomial

namespace Papers.arxiv_2609_29469

section TotallyRealCubicWitness

/-- The canonical totally real cubic tuple `(ρ, ρ²)` with `ρ = 2 cos(2π/7)` of the totally
real cubic field `ℚ(2 cos(2π/7))` (`fig-totally-real-cubic.tex`, `r = 2, z = 0`). -/
noncomputable def totallyRealCubicAlpha : Fin 2 → ℝ :=
  ![2 * Real.cos (2 * Real.pi / 7), (2 * Real.cos (2 * Real.pi / 7)) ^ 2]

/-- Definitional expansion of `totallyRealCubicAlpha`. -/
theorem totallyRealCubicAlpha_def :
    totallyRealCubicAlpha =
      ![2 * Real.cos (2 * Real.pi / 7), (2 * Real.cos (2 * Real.pi / 7)) ^ 2] := by
  rw [totallyRealCubicAlpha]

@[simp, grind =]
theorem totallyRealCubicAlpha_zero :
    totallyRealCubicAlpha 0 = 2 * Real.cos (2 * Real.pi / 7) := by
  rw [totallyRealCubicAlpha]; rfl

@[simp, grind =]
theorem totallyRealCubicAlpha_one :
    totallyRealCubicAlpha 1 = (2 * Real.cos (2 * Real.pi / 7)) ^ 2 := by
  rw [totallyRealCubicAlpha]; rfl

private lemma totallyRealCubic_root :
    (2 * Real.cos (2 * Real.pi / 7)) ^ 3 + (2 * Real.cos (2 * Real.pi / 7)) ^ 2 -
      2 * (2 * Real.cos (2 * Real.pi / 7)) - 1 = 0 := by
  let θ : ℝ := 2 * Real.pi / 7
  let ρ : ℝ := 2 * Real.cos θ
  have hθ_pos : 0 < θ / 2 := by dsimp [θ]; linarith [Real.pi_pos]
  have hθ_lt : θ / 2 < Real.pi := by dsimp [θ]; linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have h1 : 2 * Real.sin (θ / 2) * Real.cos θ = Real.sin (3 * θ / 2) - Real.sin (θ / 2) := by
    rw [Real.two_mul_sin_mul_cos, show θ / 2 - θ = -(θ / 2) by ring, Real.sin_neg,
      show θ / 2 + θ = 3 * θ / 2 by ring]
    ring
  have h2 : 2 * Real.sin (θ / 2) * Real.cos (2 * θ) =
      Real.sin (5 * θ / 2) - Real.sin (3 * θ / 2) := by
    rw [Real.two_mul_sin_mul_cos, show θ / 2 - 2 * θ = -(3 * θ / 2) by ring, Real.sin_neg,
      show θ / 2 + 2 * θ = 5 * θ / 2 by ring]
    ring
  have h3 : 2 * Real.sin (θ / 2) * Real.cos (3 * θ) = -Real.sin (5 * θ / 2) := by
    rw [Real.two_mul_sin_mul_cos, show θ / 2 - 3 * θ = -(5 * θ / 2) by ring, Real.sin_neg,
      show θ / 2 + 3 * θ = Real.pi by dsimp [θ]; ring, Real.sin_pi]
    ring
  have hsum_mul : Real.sin (θ / 2) *
      (1 + 2 * Real.cos θ + 2 * Real.cos (2 * θ) + 2 * Real.cos (3 * θ)) = 0 := by
    linear_combination h1 + h2 + h3
  have hsum : 1 + 2 * Real.cos θ + 2 * Real.cos (2 * θ) + 2 * Real.cos (3 * θ) = 0 :=
    (mul_eq_zero.mp hsum_mul).resolve_left hsin_pos.ne'
  have hcos2 : 2 * Real.cos (2 * θ) = ρ ^ 2 - 2 := by
    rw [Real.cos_two_mul]
    dsimp [ρ]
    ring
  have hcos3 : 2 * Real.cos (3 * θ) = ρ ^ 3 - 3 * ρ := by
    rw [Real.cos_three_mul]
    dsimp [ρ]
    ring
  have hρ_eq : 2 * Real.cos θ = ρ := rfl
  change ρ ^ 3 + ρ ^ 2 - 2 * ρ - 1 = 0
  linarith [hsum, hcos2, hcos3, hρ_eq]

private lemma cubic_poly_natDegree_and_monic :
    (Polynomial.X ^ 3 + Polynomial.X ^ 2 - 2 * Polynomial.X - 1 : ℚ[X]).natDegree = 3 ∧
      (Polynomial.X ^ 3 + Polynomial.X ^ 2 - 2 * Polynomial.X - 1 : ℚ[X]).Monic ∧
      (Polynomial.X ^ 3 + Polynomial.X ^ 2 - 2 * Polynomial.X - 1 : ℤ[X]).Monic := by
  have hQ_eq : (Polynomial.X ^ 3 + Polynomial.X ^ 2 - 2 * Polynomial.X - 1 : ℚ[X]) =
      Polynomial.X ^ 3 + (Polynomial.X ^ 2 - 2 * Polynomial.X - 1) := by ring
  have hZ_eq : (Polynomial.X ^ 3 + Polynomial.X ^ 2 - 2 * Polynomial.X - 1 : ℤ[X]) =
      Polynomial.X ^ 3 + (Polynomial.X ^ 2 - 2 * Polynomial.X - 1) := by ring
  have hQ_lt : (Polynomial.X ^ 2 - 2 * Polynomial.X - 1 : ℚ[X]).natDegree <
      (Polynomial.X ^ 3 : ℚ[X]).natDegree := by
    have h1 : (Polynomial.X ^ 2 - 2 * Polynomial.X - 1 : ℚ[X]).natDegree ≤ 2 := by compute_degree!
    have h2 : (Polynomial.X ^ 3 : ℚ[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
    omega
  have hZ_lt : (Polynomial.X ^ 2 - 2 * Polynomial.X - 1 : ℤ[X]).natDegree <
      (Polynomial.X ^ 3 : ℤ[X]).natDegree := by
    have h1 : (Polynomial.X ^ 2 - 2 * Polynomial.X - 1 : ℤ[X]).natDegree ≤ 2 := by compute_degree!
    have h2 : (Polynomial.X ^ 3 : ℤ[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
    omega
  have hQ_deg_lt : (Polynomial.X ^ 2 - 2 * Polynomial.X - 1 : ℚ[X]).degree < 3 := by
    calc (Polynomial.X ^ 2 - 2 * Polynomial.X - 1 : ℚ[X]).degree
        ≤ 2 := by compute_degree!
      _ < 3 := by norm_num
  have hZ_deg_lt : (Polynomial.X ^ 2 - 2 * Polynomial.X - 1 : ℤ[X]).degree < 3 := by
    calc (Polynomial.X ^ 2 - 2 * Polynomial.X - 1 : ℤ[X]).degree
        ≤ 2 := by compute_degree!
      _ < 3 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hQ_lt, Polynomial.natDegree_X_pow]
  · rw [hQ_eq]
    exact Polynomial.monic_X_pow_add hQ_deg_lt
  · rw [hZ_eq]
    exact Polynomial.monic_X_pow_add hZ_deg_lt

/-- Irreducibility of `X^3 + X^2 - 2 X - 1` over `ℚ` via the rational root theorem. -/
theorem irreducible_totallyRealCubicPoly :
    Irreducible (Polynomial.X ^ 3 + Polynomial.X ^ 2 - 2 * Polynomial.X - 1 : ℚ[X]) := by
  let P : Polynomial ℚ := Polynomial.X ^ 3 + Polynomial.X ^ 2 - 2 * Polynomial.X - 1
  let Pz : Polynomial ℤ := Polynomial.X ^ 3 + Polynomial.X ^ 2 - 2 * Polynomial.X - 1
  have hPz_map : Pz.map (algebraMap ℤ ℚ) = P := by
    dsimp [Pz, P]
    simp
  have ⟨hnatDeg, _, hPz_monic⟩ := cubic_poly_natDegree_and_monic
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr ↦ ?_
  · simp [hnatDeg]
  · have haeval : Polynomial.aeval r Pz = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hPz_map]
      exact hr
    obtain ⟨z, rfl, hz_dvd⟩ := exists_integer_of_is_root_of_monic hPz_monic haeval
    have hc0 : Pz.coeff 0 = -1 := by
      dsimp [Pz]
      simp [Polynomial.coeff_X_pow]
    have hz_dvd' : z ∣ 1 := by
      rw [hc0] at hz_dvd
      exact hz_dvd.trans (by norm_num)
    have h1_or_neg1 : z = 1 ∨ z = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hz_dvd')
    have hval : ((z : ℚ)) ^ 3 + ((z : ℚ)) ^ 2 - 2 * ((z : ℚ)) - 1 = 0 := by
      simpa [P] using hr
    have hvalZ : z ^ 3 + z ^ 2 - 2 * z - 1 = 0 := by exact_mod_cast hval
    rcases h1_or_neg1 with rfl | rfl <;> norm_num at hvalZ

/-- Concrete non-vacuity check: `(1, 2 cos(2π/7), (2 cos(2π/7))²)` is a `ℚ`-basis of the
totally real cubic field `ℚ(2 cos(2π/7))` (`fig-totally-real-cubic.tex`). -/
theorem isRealNumberFieldBasis_totallyRealCubic :
    IsRealNumberFieldBasis totallyRealCubicAlpha := by
  let ρ : ℝ := 2 * Real.cos (2 * Real.pi / 7)
  let P : Polynomial ℚ := Polynomial.X ^ 3 + Polynomial.X ^ 2 - 2 * Polynomial.X - 1
  have ⟨hnatDeg, hP_monic, _⟩ := cubic_poly_natDegree_and_monic
  have hP_root : Polynomial.aeval ρ P = 0 := by
    simp only [P, map_sub, map_add, map_pow, map_mul, map_ofNat, map_one, Polynomial.aeval_X]
    exact totallyRealCubic_root
  have hint : IsIntegral ℚ ρ := ⟨P, hP_monic, hP_root⟩
  have hmin : minpoly ℚ ρ = P :=
    (minpoly.eq_of_irreducible_of_monic irreducible_totallyRealCubicPoly hP_root hP_monic).symm
  let pb := IntermediateField.adjoin.powerBasis hint
  have hdim : pb.dim = 2 + 1 := by
    rw [IntermediateField.adjoin.powerBasis_dim, hmin]
    exact hnatDeg
  let b : Module.Basis (Fin 3) ℚ (IntermediateField.adjoin ℚ {ρ}) :=
    pb.basis.reindex (finCongr hdim)
  have hb0 : b 0 = 1 := by
    dsimp [b]
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
    simp
  have hsucc0 : (b (0 : Fin 2).succ : ℝ) = totallyRealCubicAlpha 0 := by
    dsimp [b]
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
    simp [pb, ρ]
  have hsucc1 : (b (1 : Fin 2).succ : ℝ) = totallyRealCubicAlpha 1 := by
    dsimp [b]
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
    have hval : ((finCongr hdim).symm 2 : ℕ) = 2 := rfl
    have hgen : (pb.gen : ℝ) = ρ := rfl
    rw [hval, SubmonoidClass.coe_pow, hgen, totallyRealCubicAlpha_one]
  have hbasis : IsRealNumberFieldBasis (fun i : Fin 2 ↦ (b i.succ : ℝ)) :=
    IsRealNumberFieldBasis.of_intermediateField b hb0
  have hfun : (fun i : Fin 2 ↦ (b i.succ : ℝ)) = totallyRealCubicAlpha := by
    ext i
    fin_cases i
    · exact hsucc0
    · exact hsucc1
  rwa [hfun] at hbasis

private lemma totallyRealCubic_adjoin_eq_top :
    let hα := isRealNumberFieldBasis_totallyRealCubic
    let K := IntermediateField.adjoin ℚ (Set.range totallyRealCubicAlpha)
    have : NumberField K := hα.numberField
    let ϑ : K := hα.basis 1
    Algebra.adjoin ℚ ({ϑ} : Set K) = ⊤ ∧
      hα.basis 0 = 1 ∧ hα.basis 2 = ϑ ^ 2 ∧
      ϑ ^ 3 + ϑ ^ 2 - 2 * ϑ - 1 = 0 := by
  intro hα K _ ϑ
  let bas := hα.basis
  have hϑ_coe : (ϑ : ℝ) = 2 * Real.cos (2 * Real.pi / 7) :=
    (hα.basis_succ 0).trans totallyRealCubicAlpha_zero
  have hϑ2 : bas 2 = ϑ ^ 2 := by
    apply Subtype.ext
    have h2 : (bas 2 : ℝ) = (2 * Real.cos (2 * Real.pi / 7)) ^ 2 :=
      (hα.basis_succ 1).trans totallyRealCubicAlpha_one
    rw [h2, SubmonoidClass.coe_pow, hϑ_coe]
  have hϑ_eq : ϑ ^ 3 + ϑ ^ 2 - 2 * ϑ - 1 = 0 := by
    apply Subtype.ext
    change (ϑ : ℝ) ^ 3 + (ϑ : ℝ) ^ 2 - 2 * (ϑ : ℝ) - 1 = 0
    rw [hϑ_coe]
    exact totallyRealCubic_root
  have hadj_top : Algebra.adjoin ℚ ({ϑ} : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hspan : x ∈ Submodule.span ℚ (Set.range bas) := by
      rw [bas.span_eq]; trivial
    have hsub : Submodule.span ℚ (Set.range bas) ≤
        (Algebra.adjoin ℚ ({ϑ} : Set K)).toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · change bas 0 ∈ _; rw [hα.basis_zero]; exact Subalgebra.one_mem _
      · exact Algebra.subset_adjoin rfl
      · change bas 2 ∈ _; rw [hϑ2]; exact Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) 2
    exact hsub hspan
  exact ⟨hadj_top, hα.basis_zero, hϑ2, hϑ_eq⟩

/-- The cubic field `ℚ(2 cos(2π/7))` is totally real. -/
theorem isTotallyReal_totallyRealCubic :
    NumberField.IsTotallyReal (IntermediateField.adjoin ℚ (Set.range totallyRealCubicAlpha)) := by
  have : NumberField (IntermediateField.adjoin ℚ (Set.range totallyRealCubicAlpha)) :=
    isRealNumberFieldBasis_totallyRealCubic.numberField
  let K := IntermediateField.adjoin ℚ (Set.range totallyRealCubicAlpha)
  let ϑ : K := isRealNumberFieldBasis_totallyRealCubic.basis 1
  obtain ⟨hadj_top, -, -, hϑ_eq⟩ := totallyRealCubic_adjoin_eq_top
  let a₀ : ℝ := (ϑ : ℝ)
  let a₁ : ℝ := a₀ ^ 2 - 2
  let a₂ : ℝ := 1 - a₀ - a₀ ^ 2
  have ha0_coe : a₀ = 2 * Real.cos (2 * Real.pi / 7) :=
    (isRealNumberFieldBasis_totallyRealCubic.basis_succ 0).trans totallyRealCubicAlpha_zero
  have ha0_eq : a₀ ^ 3 + a₀ ^ 2 - 2 * a₀ - 1 = 0 := by
    rw [ha0_coe]
    exact totallyRealCubic_root
  have hsum_roots : a₀ + a₁ + a₂ = -1 := by dsimp [a₁, a₂]; ring
  have hpair_roots : a₀ * a₁ + a₀ * a₂ + a₁ * a₂ = -2 := by
    dsimp [a₁, a₂]
    linear_combination -a₀ * ha0_eq
  have hprod_roots : a₀ * a₁ * a₂ = 1 := by
    dsimp [a₁, a₂]
    linear_combination (-a₀ ^ 2 + 1) * ha0_eq
  rw [NumberField.isTotallyReal_iff]
  intro w
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  apply RingHom.ext
  have halg : (ComplexEmbedding.conjugate w.embedding).toRatAlgHom =
      w.embedding.toRatAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top hadj_top
    rintro x rfl
    let z : ℂ := w.embedding ϑ
    have hz_eq : z ^ 3 + z ^ 2 - 2 * z - 1 = 0 := by
      have h := congrArg w.embedding hϑ_eq
      simpa [z, map_sub, map_add, map_pow, map_mul, map_ofNat, map_one] using h
    have hfac : (z - (a₀ : ℂ)) * (z - (a₁ : ℂ)) * (z - (a₂ : ℂ)) = 0 := by
      have h1 : ((a₀ + a₁ + a₂ : ℝ) : ℂ) = -1 := by rw [hsum_roots]; simp
      have h2 : ((a₀ * a₁ + a₀ * a₂ + a₁ * a₂ : ℝ) : ℂ) = -2 := by rw [hpair_roots]; simp
      have h3 : ((a₀ * a₁ * a₂ : ℝ) : ℂ) = 1 := by rw [hprod_roots]; simp
      calc (z - (a₀ : ℂ)) * (z - (a₁ : ℂ)) * (z - (a₂ : ℂ))
          = z ^ 3 - ((a₀ + a₁ + a₂ : ℝ) : ℂ) * z ^ 2 +
              ((a₀ * a₁ + a₀ * a₂ + a₁ * a₂ : ℝ) : ℂ) * z -
              ((a₀ * a₁ * a₂ : ℝ) : ℂ) := by push_cast; ring
        _ = z ^ 3 + z ^ 2 - 2 * z - 1 := by rw [h1, h2, h3]; ring
        _ = 0 := hz_eq
    have hmem : z = (a₀ : ℂ) ∨ z = (a₁ : ℂ) ∨ z = (a₂ : ℂ) := by
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
    simp only [RingHom.toRatAlgHom_apply, ComplexEmbedding.conjugate_coe_eq]
    change starRingEnd ℂ z = z
    rcases hmem with hz | hz | hz <;> rw [hz, Complex.conj_ofReal]
  intro x
  exact AlgHom.congr_fun halg x

/-- The totally real cubic field `ℚ(2 cos(2π/7))` has zero complex infinite places (`z = 0`). -/
theorem totallyRealCubic_nrComplexPlaces_eq_zero :
    have : NumberField (IntermediateField.adjoin ℚ (Set.range totallyRealCubicAlpha)) :=
      isRealNumberFieldBasis_totallyRealCubic.numberField
    nrComplexPlaces (IntermediateField.adjoin ℚ (Set.range totallyRealCubicAlpha)) = 0 := by
  intro _
  have : NumberField.IsTotallyReal
      (IntermediateField.adjoin ℚ (Set.range totallyRealCubicAlpha)) :=
    isTotallyReal_totallyRealCubic
  exact NumberField.IsTotallyReal.nrComplexPlaces_eq_zero _

/-- The totally real cubic field `ℚ(2 cos(2π/7))` has three real infinite places (`r = 2`). -/
theorem totallyRealCubic_nrRealPlaces_eq_three :
    have : NumberField (IntermediateField.adjoin ℚ (Set.range totallyRealCubicAlpha)) :=
      isRealNumberFieldBasis_totallyRealCubic.numberField
    nrRealPlaces (IntermediateField.adjoin ℚ (Set.range totallyRealCubicAlpha)) = 3 := by
  intro _
  have hα := isRealNumberFieldBasis_totallyRealCubic
  have : NumberField.IsTotallyReal
      (IntermediateField.adjoin ℚ (Set.range totallyRealCubicAlpha)) :=
    isTotallyReal_totallyRealCubic
  rw [← NumberField.IsTotallyReal.finrank, hα.finrank_eq]

/-- The totally real cubic field `ℚ(2 cos(2π/7))` has unit rank `2` (`r = 2, z = 0`). -/
theorem totallyRealCubic_units_rank_eq_two :
    have : NumberField (IntermediateField.adjoin ℚ (Set.range totallyRealCubicAlpha)) :=
      isRealNumberFieldBasis_totallyRealCubic.numberField
    NumberField.Units.rank (IntermediateField.adjoin ℚ (Set.range totallyRealCubicAlpha)) = 2 := by
  intro _
  rw [units_rank_eq, totallyRealCubic_nrRealPlaces_eq_three,
    totallyRealCubic_nrComplexPlaces_eq_zero]

/-- Explicit trace-dual basis element `α₁* = (-1 + 2 ρ + ρ²) / 7` in `ℚ(2 cos(2π/7))`
(`fig-totally-real-cubic.tex`). -/
theorem totallyRealCubic_traceDual_one :
    let hα := isRealNumberFieldBasis_totallyRealCubic
    have : NumberField (IntermediateField.adjoin ℚ (Set.range totallyRealCubicAlpha)) :=
      hα.numberField
    hα.basis.traceDual 1 = (-1 + 2 * hα.basis 1 + hα.basis 2) / 7 := by
  classical
  intro hα _
  let K := IntermediateField.adjoin ℚ (Set.range totallyRealCubicAlpha)
  let bas := hα.basis
  let ϑ : K := bas 1
  obtain ⟨-, hb0, hb2, hϑ_eq⟩ := totallyRealCubic_adjoin_eq_top
  have hϑ3 : ϑ ^ 3 = bas 0 + (2 : ℚ) • bas 1 - bas 2 := by
    rw [hb0, hb2]
    change ϑ ^ 3 = 1 + (2 : ℚ) • ϑ - ϑ ^ 2
    rw [Algebra.smul_def, map_ofNat]
    linear_combination hϑ_eq
  have hϑ4 : ϑ ^ 4 = -bas 0 - bas 1 + (3 : ℚ) • bas 2 := by
    have h3 : ϑ ^ 3 = 1 + 2 * ϑ - ϑ ^ 2 := by linear_combination hϑ_eq
    rw [hb0, hb2]
    change ϑ ^ 4 = -1 - ϑ + (3 : ℚ) • ϑ ^ 2
    rw [Algebra.smul_def, map_ofNat]
    linear_combination (ϑ - 1) * hϑ_eq
  have htr1 : Algebra.trace ℚ K (1 : K) = 3 := by
    rw [← map_one (algebraMap ℚ K), Algebra.trace_algebraMap, hα.finrank_eq]
    norm_num
  have htrϑ : Algebra.trace ℚ K ϑ = -1 := by
    have hdiag : ∀ i : Fin 3, Algebra.leftMulMatrix bas ϑ i i =
        if i = 2 then (-1 : ℚ) else 0 := fun i ↦ by
      rw [Algebra.leftMulMatrix_eq_repr_mul]
      fin_cases i
      · change bas.repr (ϑ * bas 0) 0 = 0
        rw [hb0, mul_one]; exact bas.repr_self_apply 1 0
      · change bas.repr (ϑ * bas 1) 1 = 0
        rw [show ϑ * bas 1 = bas 2 from by rw [hb2]; ring]
        exact bas.repr_self_apply 2 1
      · change bas.repr (ϑ * bas 2) 2 = -1
        rw [show ϑ * bas 2 = ϑ ^ 3 from by rw [hb2]; ring, hϑ3]
        simp
    rw [Algebra.trace_eq_matrix_trace bas, Matrix.trace]
    simp only [Matrix.diag_apply, hdiag]
    rw [Fin.sum_univ_three]
    norm_num
  have htrϑ2 : Algebra.trace ℚ K (ϑ ^ 2) = 5 := by
    have hdiag : ∀ i : Fin 3, Algebra.leftMulMatrix bas (ϑ ^ 2) i i =
        if i = 0 then (0 : ℚ) else if i = 1 then 2 else 3 := fun i ↦ by
      rw [Algebra.leftMulMatrix_eq_repr_mul]
      fin_cases i
      · change bas.repr (ϑ ^ 2 * bas 0) 0 = 0
        rw [hb0, mul_one, ← hb2]; exact bas.repr_self_apply 2 0
      · change bas.repr (ϑ ^ 2 * bas 1) 1 = 2
        rw [show ϑ ^ 2 * bas 1 = ϑ ^ 3 from by ring, hϑ3]
        simp
      · change bas.repr (ϑ ^ 2 * bas 2) 2 = 3
        rw [show ϑ ^ 2 * bas 2 = ϑ ^ 4 from by rw [hb2]; ring, hϑ4]
        simp
    rw [Algebra.trace_eq_matrix_trace bas, Matrix.trace]
    simp only [Matrix.diag_apply, hdiag]
    rw [Fin.sum_univ_three]
    norm_num
  have htrϑ3 : Algebra.trace ℚ K (ϑ ^ 3) = -4 := by
    have h : ϑ ^ 3 = (1 : K) + (2 : ℚ) • ϑ - ϑ ^ 2 := by
      rw [Algebra.smul_def, map_ofNat]
      linear_combination hϑ_eq
    rw [h, map_sub, map_add, map_smul, htr1, htrϑ, htrϑ2, smul_eq_mul]
    norm_num
  have htrϑ4 : Algebra.trace ℚ K (ϑ ^ 4) = 13 := by
    have h : ϑ ^ 4 = -(1 : K) - ϑ + (3 : ℚ) • ϑ ^ 2 := by
      rw [Algebra.smul_def, map_ofNat]
      linear_combination (ϑ - 1) * hϑ_eq
    rw [h, map_add, map_sub, map_neg, map_smul, htr1, htrϑ, htrϑ2, smul_eq_mul]
    norm_num
  let α₁star : K := (-1 + 2 * ϑ + ϑ ^ 2) / 7
  have htr_α₁ : ∀ j : Fin 3, Algebra.trace ℚ K (bas j * α₁star) = if j = 1 then 1 else 0 := by
    intro j
    have hlin : ∀ x : K, Algebra.trace ℚ K (x / 7) = Algebra.trace ℚ K x / 7 := fun x ↦ by
      have hsmul : x / 7 = ((1 / 7 : ℚ) • x) := by
        rw [Algebra.smul_def, map_div₀, map_one, map_ofNat, div_eq_mul_inv]
        ring
      rw [hsmul, map_smul, smul_eq_mul]
      ring
    fin_cases j
    · change Algebra.trace ℚ K (bas 0 * α₁star) = _
      rw [hb0, one_mul]
      dsimp [α₁star]
      rw [hlin, map_add, map_add, map_neg, htr1,
        show 2 * ϑ = (2 : ℚ) • ϑ by rw [Algebra.smul_def, map_ofNat],
        map_smul, htrϑ, htrϑ2, smul_eq_mul]
      norm_num
    · change Algebra.trace ℚ K (bas 1 * α₁star) = _
      have hm : bas 1 * (-1 + 2 * ϑ + ϑ ^ 2) = -ϑ + (2 : ℚ) • ϑ ^ 2 + ϑ ^ 3 := by
        rw [Algebra.smul_def, map_ofNat]
        change ϑ * (-1 + 2 * ϑ + ϑ ^ 2) = -ϑ + 2 * ϑ ^ 2 + ϑ ^ 3
        ring
      dsimp [α₁star]
      rw [mul_div_assoc', hlin, hm, map_add, map_add, map_neg, map_smul,
        htrϑ, htrϑ2, htrϑ3, smul_eq_mul]
      norm_num
    · change Algebra.trace ℚ K (bas 2 * α₁star) = _
      have hm : bas 2 * (-1 + 2 * ϑ + ϑ ^ 2) = -(ϑ ^ 2) + (2 : ℚ) • ϑ ^ 3 + ϑ ^ 4 := by
        rw [hb2, Algebra.smul_def, map_ofNat]
        ring
      dsimp [α₁star]
      rw [mul_div_assoc', hlin, hm, map_add, map_add, map_neg, map_smul,
        htrϑ2, htrϑ3, htrϑ4, smul_eq_mul]
      norm_num
  let y : K := bas.traceDual 1 - α₁star
  have hy0 : ∀ j : Fin 3, bas.traceDual.repr y j = 0 := fun j ↦ by
    have hrepr : y = ∑ i : Fin 3, bas.traceDual.repr y i • bas.traceDual i :=
      (bas.traceDual.sum_repr y).symm
    have htr_y : Algebra.trace ℚ K (bas j * y) = 0 := by
      rw [show bas j * y = bas j * bas.traceDual 1 - bas j * α₁star by dsimp [y]; ring,
        map_sub, Module.Basis.trace_mul_traceDual, htr_α₁ j]
      fin_cases j <;> simp
    have htr_sum : Algebra.trace ℚ K (bas j * y) = bas.traceDual.repr y j := by
      conv_lhs => rw [hrepr, Finset.mul_sum]
      rw [map_sum, Finset.sum_eq_single j]
      · rw [mul_smul_comm, map_smul, Module.Basis.trace_mul_traceDual]
        simp
      · intro i _ hij
        rw [mul_smul_comm, map_smul, Module.Basis.trace_mul_traceDual]
        simp [hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact htr_sum.symm.trans htr_y
  have hy_zero : y = 0 := by
    rw [← bas.traceDual.sum_repr y]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hy0 j, zero_smul]
  have hα_eq : α₁star = (-1 + 2 * hα.basis 1 + hα.basis 2) / 7 := by
    dsimp [α₁star, ϑ, bas]
    rw [hb2]
  exact sub_eq_zero.mp (by rw [← hα_eq]; exact hy_zero)

/-- Concrete non-vacuity check: Peck's theorem (`thm.Main`) instantiated on the totally real cubic
field `ℚ(2 cos(2π/7))` (`fig-totally-real-cubic.tex`). -/
theorem totallyRealCubic_peck_theorem :
    ∃ C > (0 : ℝ), ∀ T ≥ (2 : ℝ), ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ T ∧
      Real.distInt ((n : ℝ) * totallyRealCubicAlpha 0) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 2) ∧
      Real.distInt ((n : ℝ) * totallyRealCubicAlpha 1) ≤
        C * (n : ℝ) ^ (-(1 : ℝ) / 2) * (Real.log T) ^ (-(1 : ℝ) / ((2 : ℝ) - 1)) := by
  obtain ⟨C, hC, h⟩ := peck_theorem (d := 2) (by omega) isRealNumberFieldBasis_totallyRealCubic
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  obtain ⟨n, hn, hnT, h0, h1⟩ := h T hT
  exact ⟨n, hn, hnT, h0, h1 1 (by decide)⟩

/-- Concrete non-vacuity check: the weighted Peck theorem (`thm.Weighted`) instantiated on the
totally real cubic field `ℚ(2 cos(2π/7))` (`c = 1`). -/
theorem totallyRealCubic_weighted_peck :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (3 : ℝ), ∀ T ≥ T₀,
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ T ∧
        Real.distInt ((n : ℝ) * totallyRealCubicAlpha 0) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 2) ∧
        Real.distInt ((n : ℝ) * totallyRealCubicAlpha 1) ≤
          C * (n : ℝ) ^ (-(1 : ℝ) / 2) / Real.log T := by
  obtain ⟨C, hC, T₀, hT₀, hwp⟩ :=
    weighted_peck (d := 2) (by omega) isRealNumberFieldBasis_totallyRealCubic one_pos
  let f : Fin (2 - 1) → ℝ → ℝ := fun _ T ↦ (Real.log T) ^ ((1 : ℝ) / ((2 : ℝ) - 1))
  have hf : IsAdmissible f := isAdmissible_equal_rpow (d := 2) (by omega)
  refine ⟨C, hC, T₀, hT₀, fun T hT ↦ ?_⟩
  have hT3 : 3 ≤ T := hT₀.trans hT
  obtain ⟨hf1, -⟩ := (isAdmissible_iff f).mp hf T hT3
  have hne : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hsup : Finset.univ.sup' hne (fun i : Fin 1 ↦ f i T) = f 0 T :=
    le_antisymm (Finset.sup'_le hne _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun i : Fin 1 ↦ f i T) (Finset.mem_univ 0))
  have hinf : Finset.univ.inf' hne (fun i : Fin 1 ↦ f i T) = f 0 T :=
    le_antisymm (Finset.inf'_le (fun i : Fin 1 ↦ f i T) (Finset.mem_univ 0))
      (Finset.le_inf' hne _ fun _ _ ↦ le_rfl)
  have hcond : Finset.univ.sup' hne (fun i : Fin 1 ↦ f i T) ≤
      1 * (Finset.univ.inf' hne (fun i : Fin 1 ↦ f i T)) ^ 2 := by
    rw [hsup, hinf]
    nlinarith [hf1 0]
  obtain ⟨n, hn_pos, hn_T, h0, htail⟩ := hwp f hf T hT hcond
  refine ⟨n, hn_pos, hn_T, by simpa using h0, ?_⟩
  have h1 := htail 0
  have hf_eq : f 0 T = Real.log T := by
    dsimp [f]
    norm_num
  rw [hf_eq] at h1
  simpa using h1

/-- Concrete non-vacuity check: Littlewood's inequality instantiated on `ℚ(2 cos(2π/7))`. -/
theorem totallyRealCubic_peck_littlewood :
    ∀ ε > (0 : ℝ), ∃ y : ℕ, 0 < y ∧
      (y : ℝ) * |(y : ℝ) * totallyRealCubicAlpha 0 - round ((y : ℝ) * totallyRealCubicAlpha 0)| *
        |(y : ℝ) * totallyRealCubicAlpha 1 - round ((y : ℝ) * totallyRealCubicAlpha 1)| < ε :=
  peck_littlewood isRealNumberFieldBasis_totallyRealCubic

/-- Concrete non-vacuity check: Littlewood limit infimum (`\eqref{eqn.LC}`) instantiated on
`ℚ(2 cos(2π/7))`. -/
theorem totallyRealCubic_peck_littlewood_liminf :
    Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * Real.distInt ((n : ℝ) * totallyRealCubicAlpha 0) *
        Real.distInt ((n : ℝ) * totallyRealCubicAlpha 1)))
      Filter.atTop = 0 :=
  peck_littlewood_liminf isRealNumberFieldBasis_totallyRealCubic

/-- Concrete non-vacuity check: the quantitative `p`-adic Littlewood bound (`thm.Padic`,
`\eqref{eqn.Padic2}`) instantiated on `ℚ(2 cos(2π/7))`, where `rank K = 2`. -/
theorem totallyRealCubic_padic_littlewood_liminf {p : ℕ} (hp : Nat.Prime p) :
    Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal
        ((n : ℝ) ^ ((1 : ℝ) / 2) *
          (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) *
          (padicNorm p (n : ℚ) : ℝ) *
          Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
            (fun i : Fin 2 ↦ Real.distInt ((n : ℝ) * totallyRealCubicAlpha i))))
      Filter.atTop < ⊤ := by
  have : NumberField (IntermediateField.adjoin ℚ (Set.range totallyRealCubicAlpha)) :=
    isRealNumberFieldBasis_totallyRealCubic.numberField
  have h := padic_littlewood_liminf (d := 2) (by omega) isRealNumberFieldBasis_totallyRealCubic hp
  dsimp only at h
  simpa [totallyRealCubic_units_rank_eq_two] using h

/-- Concrete non-vacuity check: the `p`-adic Littlewood limit infimum vanishes for
`ℚ(2 cos(2π/7))`. -/
theorem totallyRealCubic_padic_littlewood_eq_zero {p : ℕ} (hp : Nat.Prime p) :
    Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal
        ((n : ℝ) ^ ((1 : ℝ) / 2) * (padicNorm p (n : ℚ) : ℝ) *
          Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
            (fun i : Fin 2 ↦ Real.distInt ((n : ℝ) * totallyRealCubicAlpha i))))
      Filter.atTop = 0 :=
  padic_littlewood_eq_zero (d := 2) (by omega) isRealNumberFieldBasis_totallyRealCubic hp

end TotallyRealCubicWitness

end Papers.arxiv_2609_29469
