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
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2609_29469.BiquadField

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Papers.arxiv_2609_29469.Biquadratic
import Papers.arxiv_2609_29469.PadicLittlewood
import Papers.arxiv_2609_29469.PeckTheorem
import Papers.arxiv_2609_29469.WeightedPeck
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Concrete Field Specializations and Intended-Domain Witnesses

Formalization of Corollary `cor.TwoFive` (`ℚ(√2, √5)`) and concrete intended-domain non-vacuity
witnesses on the totally real biquadratic field `ℚ(√2, √5)` (`r = 3, z = 0`), the mixed-signature
complex cubic field `ℚ(2^(1/3))` (`fig-complex-cubic.tex`, `r = 0, z = 1`), and the totally real
cubic field `ℚ(2 cos(2π/7))` (`fig-totally-real-cubic.tex`, `r = 2, z = 0`) from Dhanda, Flynn,
and Haynes, *A geometric proof of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.biquad_two_five_peck`: Corollary `cor.TwoFive` for `(√10, √2, √5)`
  with extreme weights `(log T, 1)`.
* `Papers.arxiv_2609_29469.isRealNumberFieldBasis_biquad_two_five`,
  `Papers.arxiv_2609_29469.biquad_two_five_peck_theorem`,
  `Papers.arxiv_2609_29469.biquad_two_five_weighted_peck`,
  `Papers.arxiv_2609_29469.biquad_two_five_padic_littlewood_eq_zero`: intended-domain
  non-vacuity checks for `ℚ(√2, √5)`.
* `Papers.arxiv_2609_29469.complexCubicAlpha`,
  `Papers.arxiv_2609_29469.irreducible_X_cube_sub_two`,
  `Papers.arxiv_2609_29469.isRealNumberFieldBasis_complexCubic`,
  `Papers.arxiv_2609_29469.complexCubic_nrRealPlaces_eq_one`,
  `Papers.arxiv_2609_29469.complexCubic_nrComplexPlaces_eq_one`,
  `Papers.arxiv_2609_29469.complexCubic_units_rank_eq_one`,
  `Papers.arxiv_2609_29469.complexCubic_peck_theorem`,
  `Papers.arxiv_2609_29469.complexCubic_weighted_peck`,
  `Papers.arxiv_2609_29469.complexCubic_peck_littlewood`,
  `Papers.arxiv_2609_29469.complexCubic_padic_littlewood_liminf`,
  `Papers.arxiv_2609_29469.complexCubic_padic_littlewood_eq_zero`: intended-domain non-vacuity
  checks for the mixed-signature cubic field `ℚ(2^(1/3))` (`r = 0, z = 1`).
* `Papers.arxiv_2609_29469.totallyRealCubicAlpha`,
  `Papers.arxiv_2609_29469.irreducible_totallyRealCubicPoly`,
  `Papers.arxiv_2609_29469.isRealNumberFieldBasis_totallyRealCubic`,
  `Papers.arxiv_2609_29469.isTotallyReal_totallyRealCubic`,
  `Papers.arxiv_2609_29469.totallyRealCubic_nrRealPlaces_eq_three`,
  `Papers.arxiv_2609_29469.totallyRealCubic_nrComplexPlaces_eq_zero`,
  `Papers.arxiv_2609_29469.totallyRealCubic_units_rank_eq_two`,
  `Papers.arxiv_2609_29469.totallyRealCubic_traceDual_one`,
  `Papers.arxiv_2609_29469.totallyRealCubic_peck_theorem`,
  `Papers.arxiv_2609_29469.totallyRealCubic_weighted_peck`,
  `Papers.arxiv_2609_29469.totallyRealCubic_peck_littlewood`,
  `Papers.arxiv_2609_29469.totallyRealCubic_peck_littlewood_liminf`,
  `Papers.arxiv_2609_29469.totallyRealCubic_padic_littlewood_liminf`,
  `Papers.arxiv_2609_29469.totallyRealCubic_padic_littlewood_eq_zero`: intended-domain
  non-vacuity checks for the totally real cubic field `ℚ(2 cos(2π/7))` (`r = 2, z = 0`).

## Source correspondence

* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 1 (`cor.TwoFive`, lines 125–129):
  `biquad_two_five_peck`, `isRealNumberFieldBasis_biquad_two_five`,
  `biquad_two_five_peck_theorem`, `biquad_two_five_weighted_peck`,
  `biquad_two_five_padic_littlewood_eq_zero`.
* `fig-complex-cubic.tex` (arXiv:2609.29469), lines 1–3 (`ℚ(2^(1/3))`): `complexCubicAlpha`,
  `isRealNumberFieldBasis_complexCubic`, `complexCubic_nrRealPlaces_eq_one`,
  `complexCubic_nrComplexPlaces_eq_one`, `complexCubic_units_rank_eq_one`,
  `complexCubic_peck_theorem`, `complexCubic_weighted_peck`, `complexCubic_peck_littlewood`,
  `complexCubic_padic_littlewood_liminf`, `complexCubic_padic_littlewood_eq_zero`.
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

namespace Papers.arxiv_2609_29469

section NonVacuityWitnesses

private lemma not_isSquare_of_between {n k : ℕ} (h1 : k ^ 2 < n) (h2 : n < (k + 1) ^ 2) :
    ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  have hk : k < r := by nlinarith
  have hr : r < k + 1 := by nlinarith
  omega

/-- Concrete non-vacuity check: `(1, √10, √2, √5)` is a `ℚ`-basis for the real biquadratic
field `ℚ(√2, √5)`. -/
theorem isRealNumberFieldBasis_biquad_two_five :
    IsRealNumberFieldBasis (biquadAlpha 2 5) :=
  isRealNumberFieldBasis_biquad (by norm_num) (by norm_num)
    (not_isSquare_of_between (k := 1) (by norm_num) (by norm_num))
    (not_isSquare_of_between (k := 2) (by norm_num) (by norm_num))
    (not_isSquare_of_between (k := 3) (by norm_num) (by norm_num))

/-- **Corollary (`cor.TwoFive`)**: there exist `C > 0` and `T₀ ≥ 3` such that for every `T ≥ T₀`,
there is a positive integer `n ≤ T` with `‖n √10‖ ≤ C n^{-1/3}`,
`‖n √2‖ ≤ C n^{-1/3} / log T`, and `‖n √5‖ ≤ C n^{-1/3}`. -/
theorem biquad_two_five_peck :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (3 : ℝ), ∀ T ≥ T₀, ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ T ∧
      Real.distInt ((n : ℝ) * Real.sqrt 10) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 3) ∧
      Real.distInt ((n : ℝ) * Real.sqrt 2) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 3) / Real.log T ∧
      Real.distInt ((n : ℝ) * Real.sqrt 5) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  obtain ⟨C, hC, T₀, hT₀, hbiq⟩ := biquad_weighted_peck (a := 2) (b := 5)
    (by norm_num) (by norm_num)
    (not_isSquare_of_between (k := 1) (by norm_num) (by norm_num))
    (not_isSquare_of_between (k := 2) (by norm_num) (by norm_num))
    (not_isSquare_of_between (k := 3) (by norm_num) (by norm_num))
  let f : Fin (3 - 1) → ℝ → ℝ := ![Real.log, fun _ ↦ 1]
  have hf : IsAdmissible f := by
    rw [isAdmissible_iff]
    intro T hT
    have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hlog1 : 1 ≤ Real.log T := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (hexp3.le.trans hT)
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact hlog1
      · exact le_rfl
    · simp [f, Fin.prod_univ_two]
  refine ⟨C, hC, T₀, hT₀, fun T hT ↦ ?_⟩
  obtain ⟨n, hn_pos, hn_T, h0, htail⟩ := hbiq f hf T hT
  have h1 := htail 0
  have h2 := htail 1
  rw [biquadAlpha_zero, show ((2 * 5 : ℕ) : ℝ) = 10 by norm_num] at h0
  rw [show (0 : Fin 2).succ = 1 from rfl, biquadAlpha_one,
    show ((2 : ℕ) : ℝ) = 2 by norm_num, show f 0 T = Real.log T from rfl] at h1
  rw [show (1 : Fin 2).succ = 2 from rfl, biquadAlpha_two,
    show ((5 : ℕ) : ℝ) = 5 by norm_num, show f 1 T = 1 from rfl, div_one] at h2
  exact ⟨n, hn_pos, hn_T, h0, h1, h2⟩

/-- Concrete non-vacuity check: Peck's theorem (`thm.Main`) instantiated on `ℚ(√2, √5)`. -/
theorem biquad_two_five_peck_theorem :
    ∃ C > (0 : ℝ), ∀ T ≥ (2 : ℝ), ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ T ∧
      Real.distInt ((n : ℝ) * biquadAlpha 2 5 0) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 3) ∧
      ∀ i : Fin 3, i ≠ 0 →
        Real.distInt ((n : ℝ) * biquadAlpha 2 5 i) ≤
          C * (n : ℝ) ^ (-(1 : ℝ) / 3) * (Real.log T) ^ (-(1 : ℝ) / ((3 : ℝ) - 1)) :=
  peck_theorem (d := 3) (by omega) isRealNumberFieldBasis_biquad_two_five

/-- Concrete non-vacuity check: the weighted Peck theorem (`thm.Weighted`) instantiated on
`ℚ(√2, √5)` with equal logarithmic savings `(log T)^{1/2}` (`c = 1`). -/
theorem biquad_two_five_weighted_peck :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (3 : ℝ), ∀ T ≥ T₀,
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ T ∧
        Real.distInt ((n : ℝ) * biquadAlpha 2 5 0) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 3) ∧
        ∀ i : Fin 2,
          Real.distInt ((n : ℝ) * biquadAlpha 2 5 i.succ) ≤
            C * (n : ℝ) ^ (-(1 : ℝ) / 3) / (Real.log T) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC, T₀, hT₀, hwp⟩ :=
    weighted_peck (d := 3) (by omega) isRealNumberFieldBasis_biquad_two_five one_pos
  let f : Fin (3 - 1) → ℝ → ℝ := fun _ T ↦ (Real.log T) ^ ((1 : ℝ) / ((3 : ℝ) - 1))
  have hf : IsAdmissible f := isAdmissible_equal_rpow (d := 3) (by omega)
  refine ⟨C, hC, T₀, hT₀, fun T hT ↦ ?_⟩
  have hT3 : 3 ≤ T := hT₀.trans hT
  obtain ⟨hf1, -⟩ := (isAdmissible_iff f).mp hf T hT3
  have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hsup : Finset.univ.sup' hne (fun i : Fin 2 ↦ f i T) = f 0 T :=
    le_antisymm (Finset.sup'_le hne _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun i : Fin 2 ↦ f i T) (Finset.mem_univ 0))
  have hinf : Finset.univ.inf' hne (fun i : Fin 2 ↦ f i T) = f 0 T :=
    le_antisymm (Finset.inf'_le (fun i : Fin 2 ↦ f i T) (Finset.mem_univ 0))
      (Finset.le_inf' hne _ fun _ _ ↦ le_rfl)
  have hcond : Finset.univ.sup' hne (fun i : Fin 2 ↦ f i T) ≤
      1 * (Finset.univ.inf' hne (fun i : Fin 2 ↦ f i T)) ^ 2 := by
    rw [hsup, hinf]
    nlinarith [hf1 0]
  obtain ⟨n, hn_pos, hn_T, h0, htail⟩ := hwp f hf T hT hcond
  refine ⟨n, hn_pos, hn_T, by simpa using h0, fun i ↦ ?_⟩
  have hi := htail i
  have hf_eq : f i T = (Real.log T) ^ ((1 : ℝ) / 2) := by
    dsimp [f]
    norm_num
  rw [hf_eq] at hi
  exact hi

/-- Concrete non-vacuity check: the `p`-adic Littlewood theorem instantiated on `ℚ(√2, √5)`. -/
theorem biquad_two_five_padic_littlewood_eq_zero {p : ℕ} (hp : Nat.Prime p) :
    Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal
        ((n : ℝ) ^ ((1 : ℝ) / 3) * (padicNorm p (n : ℚ) : ℝ) *
          Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
            (fun i : Fin 3 ↦ Real.distInt ((n : ℝ) * biquadAlpha 2 5 i))))
      Filter.atTop = 0 :=
  padic_littlewood_eq_zero (d := 3) (by omega) isRealNumberFieldBasis_biquad_two_five hp

/-- The canonical real cubic tuple `(2^(1/3), 2^(2/3))` of the mixed-signature field `ℚ(2^(1/3))`
(`fig-complex-cubic.tex`). -/
noncomputable def complexCubicAlpha : Fin 2 → ℝ :=
  ![(2 : ℝ) ^ ((1 : ℝ) / 3), (2 : ℝ) ^ ((2 : ℝ) / 3)]

/-- Definitional expansion of `complexCubicAlpha`. -/
theorem complexCubicAlpha_def :
    complexCubicAlpha = ![(2 : ℝ) ^ ((1 : ℝ) / 3), (2 : ℝ) ^ ((2 : ℝ) / 3)] := by
  rw [complexCubicAlpha]

@[simp, grind =]
theorem complexCubicAlpha_zero : complexCubicAlpha 0 = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [complexCubicAlpha]; rfl

@[simp, grind =]
theorem complexCubicAlpha_one : complexCubicAlpha 1 = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [complexCubicAlpha]; rfl

private lemma complexCubic_pow_two :
    ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  norm_num

private lemma complexCubic_pow_three :
    ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  norm_num

/-- Irreducibility of `X^3 - 2` over `ℚ` via Eisenstein's criterion at `2` and Gauss's lemma. -/
theorem irreducible_X_cube_sub_two :
    Irreducible (Polynomial.X ^ 3 - Polynomial.C (2 : ℚ)) := by
  let p : Polynomial ℤ := Polynomial.X ^ 3 - Polynomial.C (2 : ℤ)
  let 𝓟 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hmem : (2 : ℤ) ∈ 𝓟 := Ideal.subset_span rfl
  have hnotmem : (2 : ℤ) ∉ 𝓟 ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num
  have hprime : 𝓟.IsPrime := (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  have hmonic : p.Monic := Polynomial.monic_X_pow_sub_C 2 (by norm_num)
  have heis : p.IsEisensteinAt 𝓟 := TauCeti.isEisensteinAt_X_pow_sub_C hmem hnotmem (by norm_num)
  have hdeg : 0 < p.natDegree := by
    dsimp [p]
    rw [Polynomial.natDegree_X_pow_sub_C]
    norm_num
  have hirrZ : Irreducible p := heis.irreducible hprime hmonic.isPrimitive hdeg
  have hirrQ := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    hmonic.isPrimitive).mp hirrZ
  have hmap : p.map (Int.castRingHom ℚ) = Polynomial.X ^ 3 - Polynomial.C (2 : ℚ) := by
    dsimp [p]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp
  exact hmap ▸ hirrQ

/-- Concrete non-vacuity check: `(1, 2^(1/3), 2^(2/3))` is a `ℚ`-basis of the mixed-signature
cubic field `ℚ(2^(1/3))`. -/
theorem isRealNumberFieldBasis_complexCubic : IsRealNumberFieldBasis complexCubicAlpha := by
  let θ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  let P : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.C (2 : ℚ)
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C 2 (by norm_num)
  have hP_root : Polynomial.aeval θ P = 0 := by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast,
      Rat.cast_ofNat]
    rw [show θ ^ 3 = 2 from complexCubic_pow_three, sub_self]
  have hint : IsIntegral ℚ θ := ⟨P, hP_monic, hP_root⟩
  have hmin : minpoly ℚ θ = P :=
    (minpoly.eq_of_irreducible_of_monic irreducible_X_cube_sub_two hP_root hP_monic).symm
  let pb := IntermediateField.adjoin.powerBasis hint
  have hdim : pb.dim = 2 + 1 := by
    rw [IntermediateField.adjoin.powerBasis_dim, hmin]
    dsimp [P]
    rw [Polynomial.natDegree_X_pow_sub_C]
  let b : Module.Basis (Fin 3) ℚ (IntermediateField.adjoin ℚ {θ}) :=
    pb.basis.reindex (finCongr hdim)
  have hb0 : b 0 = 1 := by
    dsimp [b]
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
    simp
  have hsucc0 : (b (0 : Fin 2).succ : ℝ) = complexCubicAlpha 0 := by
    dsimp [b]
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
    simp [pb, θ]
  have hsucc1 : (b (1 : Fin 2).succ : ℝ) = complexCubicAlpha 1 := by
    dsimp [b]
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
    have hval : ((finCongr hdim).symm 2 : ℕ) = 2 := rfl
    have hgen : (pb.gen : ℝ) = θ := rfl
    rw [hval, SubmonoidClass.coe_pow, hgen, complexCubicAlpha_one]
    exact complexCubic_pow_two
  have hbasis : IsRealNumberFieldBasis (fun i : Fin 2 ↦ (b i.succ : ℝ)) :=
    IsRealNumberFieldBasis.of_intermediateField b hb0
  have hfun : (fun i : Fin 2 ↦ (b i.succ : ℝ)) = complexCubicAlpha := by
    ext i
    fin_cases i
    · exact hsucc0
    · exact hsucc1
  rwa [hfun] at hbasis

/-- The mixed-signature cubic field `ℚ(2^(1/3))` has exactly one real infinite place (`r = 0`). -/
theorem complexCubic_nrRealPlaces_eq_one :
    have : NumberField (IntermediateField.adjoin ℚ (Set.range complexCubicAlpha)) :=
      isRealNumberFieldBasis_complexCubic.numberField
    nrRealPlaces (IntermediateField.adjoin ℚ (Set.range complexCubicAlpha)) = 1 := by
  classical
  intro _
  let hα := isRealNumberFieldBasis_complexCubic
  let K := IntermediateField.adjoin ℚ (Set.range complexCubicAlpha)
  let bas := hα.basis
  let ϑ : K := bas 1
  have hϑ_coe : (ϑ : ℝ) = (2 : ℝ) ^ ((1 : ℝ) / 3) :=
    (hα.basis_succ 0).trans complexCubicAlpha_zero
  have hϑ2 : bas 2 = ϑ ^ 2 := by
    apply Subtype.ext
    have h2 : (bas 2 : ℝ) = (2 : ℝ) ^ ((2 : ℝ) / 3) :=
      (hα.basis_succ 1).trans complexCubicAlpha_one
    rw [h2, SubmonoidClass.coe_pow, hϑ_coe, complexCubic_pow_two]
  have hϑ3 : ϑ ^ 3 = (2 : K) := by
    apply Subtype.ext
    change (ϑ : ℝ) ^ 3 = (2 : ℝ)
    rw [hϑ_coe, complexCubic_pow_three]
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
  rw [nrRealPlaces, Fintype.card_eq_one_iff]
  refine ⟨⟨realPlace K, isReal_realPlace K⟩, fun ⟨w, hw⟩ ↦ Subtype.ext ?_⟩
  let f : K →+* ℝ := embedding_of_isReal hw
  have hf3 : (f ϑ) ^ 3 = (ϑ : ℝ) ^ 3 := by
    rw [← map_pow, hϑ3, map_ofNat, hϑ_coe, complexCubic_pow_three]
  have hfϑ : f ϑ = (ϑ : ℝ) := (Odd.strictMono_pow (by decide : Odd 3)).injective hf3
  have halg : f.toRatAlgHom = K.val.toRatAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top hadj_top
    rintro x rfl
    exact hfϑ
  have hw_emb : w.embedding = (realPlace K).embedding := by
    rw [embedding_realPlace]
    ext x
    have h1 := embedding_of_isReal_apply hw x
    have h2 := congrArg (fun g : K →ₐ[ℚ] ℝ ↦ (g x : ℂ)) halg
    simpa [f] using h1.symm.trans h2
  calc w = InfinitePlace.mk w.embedding := (mk_embedding w).symm
    _ = InfinitePlace.mk (realPlace K).embedding := by rw [hw_emb]
    _ = realPlace K := mk_embedding (realPlace K)

/-- The mixed-signature cubic field `ℚ(2^(1/3))` has exactly one complex infinite place
(`z = 1`). -/
theorem complexCubic_nrComplexPlaces_eq_one :
    have : NumberField (IntermediateField.adjoin ℚ (Set.range complexCubicAlpha)) :=
      isRealNumberFieldBasis_complexCubic.numberField
    nrComplexPlaces (IntermediateField.adjoin ℚ (Set.range complexCubicAlpha)) = 1 := by
  intro _
  have hα := isRealNumberFieldBasis_complexCubic
  have h := card_add_two_mul_card_eq_rank
    (IntermediateField.adjoin ℚ (Set.range complexCubicAlpha))
  rw [hα.finrank_eq, complexCubic_nrRealPlaces_eq_one] at h
  omega

/-- The mixed-signature cubic field `ℚ(2^(1/3))` has unit rank `1` (`r = 0, z = 1`). -/
theorem complexCubic_units_rank_eq_one :
    have : NumberField (IntermediateField.adjoin ℚ (Set.range complexCubicAlpha)) :=
      isRealNumberFieldBasis_complexCubic.numberField
    NumberField.Units.rank (IntermediateField.adjoin ℚ (Set.range complexCubicAlpha)) = 1 := by
  intro _
  rw [units_rank_eq, complexCubic_nrRealPlaces_eq_one, complexCubic_nrComplexPlaces_eq_one]

/-- Concrete non-vacuity check: Peck's theorem (`thm.Main`) instantiated on `ℚ(2^(1/3))`. -/
theorem complexCubic_peck_theorem :
    ∃ C > (0 : ℝ), ∀ T ≥ (2 : ℝ), ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ T ∧
      Real.distInt ((n : ℝ) * complexCubicAlpha 0) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 2) ∧
      Real.distInt ((n : ℝ) * complexCubicAlpha 1) ≤
        C * (n : ℝ) ^ (-(1 : ℝ) / 2) * (Real.log T) ^ (-(1 : ℝ) / ((2 : ℝ) - 1)) := by
  obtain ⟨C, hC, h⟩ := peck_theorem (d := 2) (by omega) isRealNumberFieldBasis_complexCubic
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  obtain ⟨n, hn, hnT, h0, h1⟩ := h T hT
  exact ⟨n, hn, hnT, h0, h1 1 (by decide)⟩

/-- Concrete non-vacuity check: the weighted Peck theorem (`thm.Weighted`) instantiated on the
mixed-signature cubic field `ℚ(2^(1/3))` (`c = 1`). -/
theorem complexCubic_weighted_peck :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (3 : ℝ), ∀ T ≥ T₀,
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ T ∧
        Real.distInt ((n : ℝ) * complexCubicAlpha 0) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 2) ∧
        Real.distInt ((n : ℝ) * complexCubicAlpha 1) ≤
          C * (n : ℝ) ^ (-(1 : ℝ) / 2) / Real.log T := by
  obtain ⟨C, hC, T₀, hT₀, hwp⟩ :=
    weighted_peck (d := 2) (by omega) isRealNumberFieldBasis_complexCubic one_pos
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

/-- Concrete non-vacuity check: Littlewood's inequality (`\eqref{eqn.LC}`) instantiated on
`ℚ(2^(1/3))`. -/
theorem complexCubic_peck_littlewood :
    ∀ ε > (0 : ℝ), ∃ y : ℕ, 0 < y ∧
      (y : ℝ) * |(y : ℝ) * complexCubicAlpha 0 - round ((y : ℝ) * complexCubicAlpha 0)| *
        |(y : ℝ) * complexCubicAlpha 1 - round ((y : ℝ) * complexCubicAlpha 1)| < ε :=
  peck_littlewood isRealNumberFieldBasis_complexCubic

/-- Concrete non-vacuity check: the quantitative `p`-adic Littlewood bound (`thm.Padic`,
`\eqref{eqn.Padic2}`) instantiated on `ℚ(2^(1/3))`, where `rank K = 1`. -/
theorem complexCubic_padic_littlewood_liminf {p : ℕ} (hp : Nat.Prime p) :
    Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal
        ((n : ℝ) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) *
          Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
            (fun i : Fin 2 ↦ Real.distInt ((n : ℝ) * complexCubicAlpha i))))
      Filter.atTop < ⊤ := by
  have : NumberField (IntermediateField.adjoin ℚ (Set.range complexCubicAlpha)) :=
    isRealNumberFieldBasis_complexCubic.numberField
  have h := padic_littlewood_liminf (d := 2) (by omega) isRealNumberFieldBasis_complexCubic hp
  dsimp only at h
  simpa [complexCubic_units_rank_eq_one] using h

/-- Concrete non-vacuity check: the `p`-adic Littlewood limit infimum vanishes for
`ℚ(2^(1/3))`. -/
theorem complexCubic_padic_littlewood_eq_zero {p : ℕ} (hp : Nat.Prime p) :
    Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal
        ((n : ℝ) ^ ((1 : ℝ) / 2) * (padicNorm p (n : ℚ) : ℝ) *
          Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
            (fun i : Fin 2 ↦ Real.distInt ((n : ℝ) * complexCubicAlpha i))))
      Filter.atTop = 0 :=
  padic_littlewood_eq_zero (d := 2) (by omega) isRealNumberFieldBasis_complexCubic hp

end NonVacuityWitnesses

end Papers.arxiv_2609_29469
