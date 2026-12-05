module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.ConeFourierRepresentation
public import Papers.arxiv_2605_05839.ConePartition

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Littlewood-Paley Cone Decomposition and Differentiated Test-Function Pairing

This module formalizes Section 4 (`\label{sum-chi}`..`\label{ajbe}`) of `arXiv:2605.05839`:
construction of a dyadic cutoff $\tilde{\chi} \in C_0^\infty(\mathbb{R}_+)$, the lifted
Littlewood-Paley partition of unity $\{\chi_j\}_{j \in \mathbb{Z}}$ on
$\mathbb{R}^{N+2} \setminus \{0\}$, the generalized Fourier decomposition
$\langle \widehat{\partial^\beta u}, \varphi \rangle = \sum_{j \in \mathbb{Z}}
\int_{\mathcal{C}} \chi_j a^\beta \varphi\,dS_{\xi,\eta}$, cone surface-measure rescaling
by $2^j$, and Fubini + dominated series interchange against compactly supported test functions
outside $\{x_0 + y_0 = 0\}$.

## Main declarations

- `Papers.arxiv_2605_05839.exists_isDyadicCutoff`: existence of `χTil` satisfying
  `IsDyadicCutoff`.
- `Papers.arxiv_2605_05839.coneCutoffDyadic_hasSum`,
  `Papers.arxiv_2605_05839.exists_tsum_abs_coneCutoffDyadic_le`: pointwise partition of unity
  and uniform $\ell^1$ bound for `coneCutoffDyadic`.
- `Papers.arxiv_2605_05839.generalizedFourier_distMultiPartialDeriv`,
  `Papers.arxiv_2605_05839.generalizedFourier_distMultiPartialDeriv_charSolTemperedDist`:
  differentiated generalized Fourier Littlewood-Paley expansion.
- `Papers.arxiv_2605_05839.integral_coneMeasure_comp_zpow_smul`,
  `Papers.arxiv_2605_05839.dyadicConeSeries`,
  `Papers.arxiv_2605_05839.distMultiPartialDeriv_charSolTemperedDist_eq_integral`: dyadic
  rescaling and spatial representation.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`), Section 4
  (`\label{sum-chi}`, lines 354–455).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform LineDeriv NNReal
  RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Existence of a Smooth Dyadic Cutoff and Lifted Cone Partition -/

/-- Existence of a dyadic partition-of-unity function $\tilde{\chi} \in C_0^\infty(\mathbb{R}_+)$
(`IsDyadicCutoff`). -/
theorem exists_isDyadicCutoff : ∃ χTil : ℝ → ℝ, IsDyadicCutoff χTil := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let χTil : ℝ → ℝ := fun r ↦ if 0 < r then φ.littlewoodPaley (0 : ℤ) r else 0
  have hvanish_lt : ∀ r : ℝ, r < 1 / 2 → χTil r = 0 := fun r hr ↦ by
    dsimp [χTil]
    split_ifs with hrpos
    · refine φ.littlewoodPaley_eq_zero_of_norm_le ?_
      rw [Real.norm_eq_abs, abs_of_pos hrpos]
      change r ≤ (2 : ℝ) ^ ((0 : ℤ) - 1) * (1 : ℝ)
      norm_num; exact hr.le
    · rfl
  have hsupp_Icc : ∀ r : ℝ, χTil r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 2 := fun r hr ↦ by
    dsimp [χTil] at hr
    split_ifs at hr with hrpos
    · have hmem := φ.tsupport_littlewoodPaley_subset 0 (subset_tsupport _ hr)
      dsimp only [φ] at hmem
      rw [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos hrpos] at hmem
      norm_num at hmem
      exact hmem
    · exact False.elim (hr rfl)
  refine ⟨χTil, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro r₀
    rcases lt_or_ge r₀ (1 / 2) with hr₀ | hr₀
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hr₀] with r hr
      exact hvanish_lt r hr
    · refine (φ.contDiff_littlewoodPaley 0).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (by linarith : 0 < r₀)] with r hr
      simp [χTil, hr]
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2))
      fun r hr ↦ hsupp_Icc r hr
  · refine closure_minimal (fun r hr ↦ ?_) (isClosed_Icc (a := (1 / 2 : ℝ)) (b := 2))
      |>.trans fun r hr ↦ ?_
    · exact hsupp_Icc r hr
    · exact mem_Ioi.mpr (by linarith [hr.1])
  · intro ρ hρ
    have hEq : (fun j : ℤ ↦ χTil ((2 : ℝ) ^ (-j) * ρ)) = fun j : ℤ ↦ φ.littlewoodPaley j ρ := by
      ext j
      have hpos : 0 < (2 : ℝ) ^ (-j) * ρ := mul_pos (by positivity) hρ
      simp only [χTil, hpos, ↓reduceIte, ContDiffBump.littlewoodPaley_apply, zpow_zero, inv_one,
        one_mul, zero_sub, zpow_neg_one, inv_inv, smul_eq_mul]
      rw [show (2 : ℝ) ^ (-j) * ρ = ((2 : ℝ) ^ j)⁻¹ * ρ by rw [zpow_neg],
        show (2 : ℝ) * (((2 : ℝ) ^ j)⁻¹ * ρ) = ((2 : ℝ) ^ (j - 1))⁻¹ * ρ by
          rw [zpow_sub₀ two_ne_zero, zpow_one]; field_simp]
    rw [hEq]
    exact φ.hasSum_littlewoodPaley hρ.ne'

private lemma coneCutoffDyadic_eq_cutoff_rho {d n : ℕ} (χTil : ℝ → ℝ) (j : ℤ)
    (z : Spacetime d n) :
    coneCutoffDyadic χTil j z =
      χTil ((2 : ℝ) ^ (-j) * Real.sqrt ((‖fstX z‖ ^ 2 + ‖sndY z‖ ^ 2) / 2)) := by
  rw [coneCutoffDyadic_def, coneCutoff_def, fstX_smul, sndY_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  congr 1
  rw [show (((2 : ℝ) ^ (-j) * ‖fstX z‖) ^ 2 + ((2 : ℝ) ^ (-j) * ‖sndY z‖) ^ 2) / 2 =
      ((2 : ℝ) ^ (-j)) ^ 2 * ((‖fstX z‖ ^ 2 + ‖sndY z‖ ^ 2) / 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Pointwise dyadic partition of unity $\sum_{j \in \mathbb{Z}} \chi_j(\xi, \eta) = 1$ on
$\mathbb{R}^{N+2} \setminus \{0\}$. -/
theorem coneCutoffDyadic_hasSum {d n : ℕ} {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    {z : Spacetime d n} (hz : z ≠ 0) :
    HasSum (fun j : ℤ ↦ coneCutoffDyadic χTil j z) 1 := by
  have hρ : 0 < Real.sqrt ((‖fstX z‖ ^ 2 + ‖sndY z‖ ^ 2) / 2) := by
    rw [← norm_sq_spacetime_eq]
    exact Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hz)) two_pos)
  simpa only [← coneCutoffDyadic_eq_cutoff_rho] using hχ.hasSum_dyadic hρ

/-- Uniform $\ell^1$ bound $\sum_{j \in \mathbb{Z}} |\chi_j(\xi, \eta)| \le M_\chi$ across all
points $(\xi, \eta) \in \mathbb{R}^{N+2}$. -/
theorem exists_tsum_abs_coneCutoffDyadic_le {d n : ℕ} {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) :
    ∃ Mχ : ℝ, 0 ≤ Mχ ∧ ∀ z : Spacetime d n,
      Summable (fun j : ℤ ↦ |coneCutoffDyadic χTil j z|) ∧
      ∑' j : ℤ, |coneCutoffDyadic χTil j z| ≤ Mχ := by
  obtain ⟨Mχ, hMχ_nn, hMχ⟩ := exists_tsum_abs_isDyadicCutoff_le hχ
  refine ⟨Mχ, hMχ_nn, fun z ↦ ?_⟩
  simp_rw [coneCutoffDyadic_eq_cutoff_rho]
  by_cases hz : z = 0
  · subst hz
    have h0 : χTil 0 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ (hχ.tsupport_subset_Ioi hm).false
    simp [h0, hMχ_nn]
  · have hρ : 0 < Real.sqrt ((‖fstX z‖ ^ 2 + ‖sndY z‖ ^ 2) / 2) := by
      rw [← norm_sq_spacetime_eq]
      exact Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hz)) two_pos)
    exact hMχ hρ

/-! ### 2. Differentiated Generalized Fourier Representation and Littlewood-Paley Expansion -/

private def coordMultiplier {d n : ℕ} (i : Fin ((d + 1) + (n + 1))) (z : Spacetime d n) : ℂ :=
  (if i.1 < d + 1 then Complex.I else -Complex.I) * (z i : ℂ)

private lemma hasTemperateGrowth_coordMultiplier {d n : ℕ} (i : Fin ((d + 1) + (n + 1))) :
    (coordMultiplier (d := d) (n := n) i).HasTemperateGrowth := by
  have hproj : (fun z : Spacetime d n ↦ (z i : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (EuclideanSpace.proj i).hasTemperateGrowth
  exact (Function.HasTemperateGrowth.const _).mul hproj

/-- Temperate growth of the symbol polynomial $P^\beta(\xi, \eta)$ on `Spacetime d n`. -/
theorem hasTemperateGrowth_symbolPoly {d n : ℕ} (β : MultiIndex ((d + 1) + (n + 1))) :
    (fun z : Spacetime d n ↦ symbolPoly β (fstX z) (sndY z)).HasTemperateGrowth := by
  have heq : (fun z : Spacetime d n ↦ symbolPoly β (fstX z) (sndY z)) =
      fun z ↦ (∏ a : Fin (d + 1), (Complex.I * (z (Fin.castAdd (n + 1) a) : ℂ)) ^
          β (Fin.castAdd (n + 1) a)) *
        (∏ b : Fin (n + 1), (-Complex.I * (z (Fin.natAdd (d + 1) b) : ℂ)) ^
          β (Fin.natAdd (d + 1) b)) := by
    ext z; simp [symbolPoly_def, fstX_def, sndY_def]
  rw [heq]
  have hprod1 : (fun z : Spacetime d n ↦ ∏ a : Fin (d + 1),
      (Complex.I * (z (Fin.castAdd (n + 1) a) : ℂ)) ^
        β (Fin.castAdd (n + 1) a)).HasTemperateGrowth := by
    induction Finset.univ (α := Fin (d + 1)) using Finset.induction_on with
    | empty => simp [Function.HasTemperateGrowth.const]
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (((Function.HasTemperateGrowth.const _).mul
        (Complex.hasTemperateGrowth_ofReal.comp
          (EuclideanSpace.proj (Fin.castAdd (n + 1) a)).hasTemperateGrowth)).pow _).mul ih
  have hprod2 : (fun z : Spacetime d n ↦ ∏ b : Fin (n + 1),
      (-Complex.I * (z (Fin.natAdd (d + 1) b) : ℂ)) ^
        β (Fin.natAdd (d + 1) b)).HasTemperateGrowth := by
    induction Finset.univ (α := Fin (n + 1)) using Finset.induction_on with
    | empty => simp [Function.HasTemperateGrowth.const]
    | @insert b s hb ih =>
      simp only [Finset.prod_insert hb]
      exact (((Function.HasTemperateGrowth.const _).mul
        (Complex.hasTemperateGrowth_ofReal.comp
          (EuclideanSpace.proj (Fin.natAdd (d + 1) b)).hasTemperateGrowth)).pow _).mul ih
  exact hprod1.mul hprod2

private lemma coordMultiplier_eq_lorentzInner {d n : ℕ} (i : Fin ((d + 1) + (n + 1)))
    (z : Spacetime d n) :
    coordMultiplier i z =
      (2 * Real.pi * Complex.I) *
        ((⟪z, lorentzFreqEquiv d n (EuclideanSpace.single i (1 : ℝ))⟫_ℝ : ℝ) : ℂ) := by
  have hinner : ∀ e : Spacetime d n,
      2 * Real.pi * ⟪z, lorentzFreqEquiv d n e⟫_ℝ =
        ⟪fstX z, fstX e⟫_ℝ - ⟪sndY z, sndY e⟫_ℝ := fun e ↦ by
    rw [lorentzFreqEquiv_apply, inner_smul_right, inner_spacetime_eq, fstX_mkXY, sndY_mkXY,
      inner_neg_right]
    have h2pi : 2 * Real.pi * (2 * Real.pi)⁻¹ = 1 := mul_inv_cancel₀ Real.two_pi_pos.ne'
    calc 2 * Real.pi * ((2 * Real.pi)⁻¹ * (⟪fstX z, fstX e⟫_ℝ + -⟪sndY z, sndY e⟫_ℝ))
        = (2 * Real.pi * (2 * Real.pi)⁻¹) * (⟪fstX z, fstX e⟫_ℝ - ⟪sndY z, sndY e⟫_ℝ) := by ring
      _ = ⟪fstX z, fstX e⟫_ℝ - ⟪sndY z, sndY e⟫_ℝ := by rw [h2pi, one_mul]
  have hmul : ∀ e : Spacetime d n,
      (2 * Real.pi * Complex.I) * ((⟪z, lorentzFreqEquiv d n e⟫_ℝ : ℝ) : ℂ) =
        Complex.I * ((⟪fstX z, fstX e⟫_ℝ - ⟪sndY z, sndY e⟫_ℝ : ℝ) : ℂ) := fun e ↦ by
    rw [← hinner e]; push_cast; ring
  rw [hmul]
  refine Fin.addCases (motive := fun k ↦ coordMultiplier k z =
      Complex.I * ((⟪fstX z, fstX (EuclideanSpace.single k (1 : ℝ))⟫_ℝ -
        ⟪sndY z, sndY (EuclideanSpace.single k (1 : ℝ))⟫_ℝ : ℝ) : ℂ))
    (fun a ↦ ?_) (fun b ↦ ?_) i
  · have hfe : fstX (EuclideanSpace.single (Fin.castAdd (n + 1) a) (1 : ℝ)) =
        EuclideanSpace.single a (1 : ℝ) := by
      ext a'; simp [fstX_def, PiLp.single_apply, Fin.ext_iff]
    have hse : sndY (EuclideanSpace.single (Fin.castAdd (n + 1) a) (1 : ℝ)) = 0 := by
      ext b'
      simp only [sndY_def, PiLp.toLp_apply, PiLp.zero_apply, PiLp.single_apply]
      split_ifs with h
      · exact absurd (congrArg Fin.val h) (by simp; omega)
      · rfl
    rw [coordMultiplier]
    simp [a.isLt, hfe, hse, EuclideanSpace.inner_single_right, fstX_def]
  · have hi : ¬ d + 1 + b.1 < d + 1 := by omega
    have hfe : fstX (EuclideanSpace.single (Fin.natAdd (d + 1) b) (1 : ℝ)) = 0 := by
      ext a'
      simp only [fstX_def, PiLp.toLp_apply, PiLp.zero_apply, PiLp.single_apply]
      split_ifs with h
      · exact absurd (congrArg Fin.val h) (by simp; omega)
      · rfl
    have hse : sndY (EuclideanSpace.single (Fin.natAdd (d + 1) b) (1 : ℝ)) =
        EuclideanSpace.single b (1 : ℝ) := by
      ext b'; simp [sndY_def, PiLp.single_apply, Fin.ext_iff]
    rw [coordMultiplier]
    simp [hi, hfe, hse, EuclideanSpace.inner_single_right, sndY_def]

private lemma generalizedFourier_lineDerivOp {d n : ℕ} (U : 𝓢'(Spacetime d n, ℂ))
    (i : Fin ((d + 1) + (n + 1))) (φ : 𝓢(Spacetime d n, ℂ)) :
    generalizedFourier (∂_{EuclideanSpace.single i (1 : ℝ)} U) φ =
      generalizedFourier U (SchwartzMap.smulLeftCLM ℂ (coordMultiplier i) φ) := by
  let e : Spacetime d n := EuclideanSpace.single i (1 : ℝ)
  let m : Spacetime d n := lorentzFreqEquiv d n e
  have hclm (ψ : 𝓢(Spacetime d n, ℂ)) :
      lorentzFourierSchwartzCLM d n ψ =
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lorentzFreqEquiv d n)) (𝓕 ψ) := by
    ext x
    simp [lorentzFourierSchwartzCLM_apply]
  rw [generalizedFourier_apply, TemperedDistribution.lineDerivOp_apply_apply,
    generalizedFourier_apply]
  congr 1
  rw [hclm φ, hclm _, SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
    SchwartzMap.lineDerivOp_fourier_eq]
  change -((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lorentzFreqEquiv d n))
      (𝓕 (-(2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · m) φ))) =
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lorentzFreqEquiv d n))
      (𝓕 (SchwartzMap.smulLeftCLM ℂ (coordMultiplier i) φ))
  have hlin : -((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lorentzFreqEquiv d n))
      (𝓕 (-(2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · m) φ))) =
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lorentzFreqEquiv d n))
        (𝓕 ((2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · m) φ)) := by
    rw [neg_smul, FourierTransform.fourier_neg, map_neg, neg_neg]
  rw [hlin]
  congr 2
  ext z
  have hm_tg : (fun x : Spacetime d n ↦ ⟪x, m⟫_ℝ).HasTemperateGrowth :=
    Function.hasTemperateGrowth_inner_left m
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hm_tg,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coordMultiplier i),
    coordMultiplier_eq_lorentzInner i z]
  simp only [m, e, smul_eq_mul, Complex.real_smul]
  ring

private lemma prod_coordMultiplier_eq_symbolPoly {d n : ℕ}
    (β : MultiIndex ((d + 1) + (n + 1))) (z : Spacetime d n) :
    (∏ i : Fin ((d + 1) + (n + 1)), (coordMultiplier i z) ^ β i) =
      symbolPoly β (fstX z) (sndY z) := by
  rw [Fin.prod_univ_add, symbolPoly_def]
  congr 1
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [coordMultiplier, a.isLt, fstX_def]
  · refine Finset.prod_congr rfl fun b _ ↦ ?_
    have hi : ¬ d + 1 + b.1 < d + 1 := by omega
    simp [coordMultiplier, hi, sndY_def]

/-- Generalized Fourier transform of a distributional multi-index partial derivative
$\widehat{\partial^\beta U} = P^\beta \widehat{U}$. -/
theorem generalizedFourier_distMultiPartialDeriv {d n : ℕ} (U : 𝓢'(Spacetime d n, ℂ))
    (β : MultiIndex ((d + 1) + (n + 1))) (φ : 𝓢(Spacetime d n, ℂ)) :
    generalizedFourier (distMultiPartialDeriv β U) φ =
      generalizedFourier U
        (SchwartzMap.smulLeftCLM ℂ (fun z : Spacetime d n ↦ symbolPoly β (fstX z) (sndY z)) φ) := by
  have hstep : ∀ (c : ℕ) (i : Fin ((d + 1) + (n + 1))) (W : 𝓢'(Spacetime d n, ℂ))
      (ψ : 𝓢(Spacetime d n, ℂ)),
      generalizedFourier ((LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)))^[c] W) ψ =
        generalizedFourier W
          (SchwartzMap.smulLeftCLM ℂ (fun z ↦ (coordMultiplier i z) ^ c) ψ) := by
    intro c i
    induction c with
    | zero =>
      intro W ψ
      simp only [Function.iterate_zero, id_eq, pow_zero]
      rw [SchwartzMap.smulLeftCLM_const, smul_apply, ContinuousLinearMap.id_apply, one_smul]
    | succ c ih =>
      intro W ψ
      rw [Function.iterate_succ_apply', generalizedFourier_lineDerivOp, ih]
      congr 1
      ext z
      have htc : (fun z : Spacetime d n ↦ coordMultiplier i z ^ c).HasTemperateGrowth :=
        (hasTemperateGrowth_coordMultiplier i).pow c
      have htc1 : (fun z : Spacetime d n ↦ coordMultiplier i z ^ (c + 1)).HasTemperateGrowth :=
        (hasTemperateGrowth_coordMultiplier i).pow (c + 1)
      rw [SchwartzMap.smulLeftCLM_apply_apply htc,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coordMultiplier i),
        SchwartzMap.smulLeftCLM_apply_apply htc1]
      simp [smul_eq_mul, pow_succ]
      ring
  have hfold : ∀ (r : ℕ) (emb : Fin r → Fin ((d + 1) + (n + 1)))
      (W : 𝓢'(Spacetime d n, ℂ)) (ψ : 𝓢(Spacetime d n, ℂ)),
      (fun z : Spacetime d n ↦
          ∏ i : Fin r, (coordMultiplier (emb i) z) ^ β (emb i)).HasTemperateGrowth ∧
      generalizedFourier
          (Fin.foldr r (fun i S ↦
            (LineDeriv.lineDerivOp (EuclideanSpace.single (emb i) (1 : ℝ)))^[β (emb i)] S) W) ψ =
        generalizedFourier W
          (SchwartzMap.smulLeftCLM ℂ
            (fun z ↦ ∏ i : Fin r, (coordMultiplier (emb i) z) ^ β (emb i)) ψ) := by
    intro r
    induction r with
    | zero =>
      intro emb W ψ
      refine ⟨by simp [Function.HasTemperateGrowth.const], ?_⟩
      simp only [Fin.foldr_zero, Finset.univ_eq_empty, Finset.prod_empty]
      rw [SchwartzMap.smulLeftCLM_const, smul_apply, ContinuousLinearMap.id_apply, one_smul]
    | succ r ih =>
      intro emb W ψ
      obtain ⟨htg_tail, hfold_tail⟩ := ih (fun x ↦ emb x.succ) W
        (SchwartzMap.smulLeftCLM ℂ (fun z ↦ (coordMultiplier (emb 0) z) ^ β (emb 0)) ψ)
      have htg_head : (fun z : Spacetime d n ↦
          (coordMultiplier (emb 0) z) ^ β (emb 0)).HasTemperateGrowth :=
        (hasTemperateGrowth_coordMultiplier (emb 0)).pow _
      have htg_prod : (fun z : Spacetime d n ↦
          ∏ i : Fin (r + 1), (coordMultiplier (emb i) z) ^ β (emb i)).HasTemperateGrowth := by
        simp only [Fin.prod_univ_succ]
        exact htg_head.mul htg_tail
      refine ⟨htg_prod, ?_⟩
      simp only [Fin.foldr_succ]
      rw [hstep, hfold_tail]
      congr 1
      ext z
      rw [SchwartzMap.smulLeftCLM_apply_apply htg_tail,
        SchwartzMap.smulLeftCLM_apply_apply htg_head,
        SchwartzMap.smulLeftCLM_apply_apply htg_prod]
      simp [Fin.prod_univ_succ, smul_eq_mul]
      ring
  have hfinal := hfold ((d + 1) + (n + 1)) id U φ
  have hfinal_eq := hfinal.2
  dsimp only [id] at hfinal_eq
  rw [distMultiPartialDeriv_def, hfinal_eq]
  congr 1
  ext z
  have htg_all : (fun z : Spacetime d n ↦
      ∏ i : Fin ((d + 1) + (n + 1)), coordMultiplier i z ^ β i).HasTemperateGrowth := hfinal.1
  rw [SchwartzMap.smulLeftCLM_apply_apply htg_all,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_symbolPoly β),
    prod_coordMultiplier_eq_symbolPoly]

/-- Surface-measure integrability of `coneAmpDeriv v₀ β * φ` on `coneMeasure d n`. -/
theorem coneAmpDeriv_integrable_coneMeasure {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    (β : MultiIndex ((d + 1) + (n + 1))) (φ : 𝓢(Spacetime d n, ℂ)) :
    Integrable (fun z : Spacetime d n ↦ coneAmpDeriv v₀ β z * φ z) (coneMeasure d n) := by
  let ψ : 𝓢(Spacetime d n, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun z : Spacetime d n ↦ symbolPoly β (fstX z) (sndY z)) φ
  have heq : (fun z : Spacetime d n ↦ coneAmpDeriv v₀ β z * φ z) =
      fun z ↦ coneAmp v₀ z * ψ z := by
    ext z
    rw [coneAmpDeriv_def,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_symbolPoly β) φ z, smul_eq_mul]
    ring
  rw [heq]
  exact coneAmp_integrable_coneMeasure v₀ ψ

/-- Generalized Fourier transform of $\partial^\beta U_{v_0}$ evaluated on a Schwartz test
function via the Littlewood-Paley cone decomposition. -/
theorem generalizedFourier_distMultiPartialDeriv_charSolTemperedDist {d n : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ}
    (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1))) (φ : 𝓢(Spacetime d n, ℂ)) :
    HasSum (fun j : ℤ ↦ ∫ z : Spacetime d n,
        (coneCutoffDyadic χTil j z : ℂ) * coneAmpDeriv v₀ β z * φ z ∂(coneMeasure d n))
      (generalizedFourier (distMultiPartialDeriv β (charSolTemperedDist (v₀.toLp 2))) φ) := by
  let ψ : 𝓢(Spacetime d n, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun z : Spacetime d n ↦ symbolPoly β (fstX z) (sndY z)) φ
  have hlhs : generalizedFourier (distMultiPartialDeriv β (charSolTemperedDist (v₀.toLp 2))) φ =
      ∫ z : Spacetime d n, coneAmpDeriv v₀ β z * φ z ∂(coneMeasure d n) := by
    rw [generalizedFourier_distMultiPartialDeriv,
      generalizedFourier_charSolTemperedDist hd hn v₀ ψ]
    congr 1 with z
    rw [coneAmpDeriv_def,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_symbolPoly β) φ z, smul_eq_mul]
    ring
  rw [hlhs]
  let F : ℤ → Spacetime d n → ℂ := fun j z ↦
    (coneCutoffDyadic χTil j z : ℂ) * coneAmpDeriv v₀ β z * φ z
  obtain ⟨Mχ, hMχ_nn, hMχ⟩ := exists_tsum_abs_coneCutoffDyadic_le hχ
  have hint_full : Integrable (fun z : Spacetime d n ↦ coneAmpDeriv v₀ β z * φ z)
      (coneMeasure d n) := coneAmpDeriv_integrable_coneMeasure v₀ β φ
  have hF_meas : ∀ j : ℤ, AEStronglyMeasurable (F j) (coneMeasure d n) := fun j ↦ by
    have hcont_c : Continuous (fun z : Spacetime d n ↦ (coneCutoffDyadic χTil j z : ℂ)) := by
      have heq : (fun z : Spacetime d n ↦ (coneCutoffDyadic χTil j z : ℂ)) =
          fun z ↦ (coneCutoff χTil (((2 : ℝ) ^ (-j)) • z) : ℂ) :=
        funext fun z ↦ by rw [coneCutoffDyadic_def]
      rw [heq]
      exact Complex.continuous_ofReal.comp
        ((contDiff_coneCutoff hχ).continuous.comp (continuous_const_smul _))
    exact hcont_c.aestronglyMeasurable.mul hint_full.aestronglyMeasurable |>.congr
      (Eventually.of_forall fun z ↦ by dsimp [F]; ring)
  have hF_int : ∀ j : ℤ, Integrable (F j) (coneMeasure d n) := fun j ↦ by
    refine (hint_full.norm.const_mul Mχ).mono' (hF_meas j) (Eventually.of_forall fun z ↦ ?_)
    have hle : |coneCutoffDyadic χTil j z| ≤ Mχ := by
      obtain ⟨hsum_χ, hle_χ⟩ := hMχ z
      exact (le_hasSum hsum_χ.hasSum j fun k _ ↦ abs_nonneg _).trans hle_χ
    rw [show F j z = (coneCutoffDyadic χTil j z : ℂ) * (coneAmpDeriv v₀ β z * φ z) by
        dsimp [F]; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hF_enorm : ∑' j : ℤ, ∫⁻ z : Spacetime d n, ‖F j z‖ₑ ∂(coneMeasure d n) ≠ ⊤ := by
    rw [← lintegral_tsum fun j ↦ (hF_meas j).eNorm]
    have hpt : ∀ z : Spacetime d n,
        ∑' j : ℤ, ‖F j z‖ₑ ≤ ENNReal.ofReal Mχ * ‖coneAmpDeriv v₀ β z * φ z‖ₑ := fun z ↦ by
      obtain ⟨hsum_χ, hle_χ⟩ := hMχ z
      have hmul : ∀ j : ℤ, ‖F j z‖ₑ =
          ENNReal.ofReal |coneCutoffDyadic χTil j z| * ‖coneAmpDeriv v₀ β z * φ z‖ₑ := fun j ↦ by
        rw [show F j z = (coneCutoffDyadic χTil j z : ℂ) * (coneAmpDeriv v₀ β z * φ z) by
            dsimp [F]; ring,
          eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
      simp_rw [hmul, ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ abs_nonneg _) hsum_χ]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle_χ) zero_le
    have hlt_top : ∫⁻ z : Spacetime d n,
        ENNReal.ofReal Mχ * ‖coneAmpDeriv v₀ β z * φ z‖ₑ ∂(coneMeasure d n) < ⊤ := by
      rw [lintegral_const_mul'' _ hint_full.aestronglyMeasurable.eNorm]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_full.2
    exact ((lintegral_mono hpt).trans_lt hlt_top).ne
  have hF_sum : Summable fun j : ℤ ↦ ∫ z : Spacetime d n, ‖F j z‖ ∂(coneMeasure d n) := by
    refine (ENNReal.summable_toReal hF_enorm).congr fun j ↦ ?_
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int j),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hae_sum : (fun z : Spacetime d n ↦ ∑' j : ℤ, F j z) =ᵐ[coneMeasure d n]
      fun z ↦ coneAmpDeriv v₀ β z * φ z := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) (coneMeasure_compl_coneC_eq_zero d n)
    intro hzC
    apply hz
    have hhz : z ≠ 0 := (mem_coneC_iff.mp hzC).1
    have hhas : HasSum (fun j : ℤ ↦ F j z) (coneAmpDeriv v₀ β z * φ z) := by
      simpa only [F, mul_assoc, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        ((Complex.ofRealCLM.hasSum (coneCutoffDyadic_hasSum hχ hhz)).mul_right
          (coneAmpDeriv v₀ β z * φ z))
    exact hhas.tsum_eq
  rw [← integral_congr_ae hae_sum]
  exact hasSum_integral_of_summable_integral_norm hF_int hF_sum

/-! ### 3. Cone Measure Dyadic Rescaling and Spatial Representation -/

private lemma sfinite_coneMeasure (d n : ℕ) : SFinite (coneMeasure d n) := by
  rw [coneMeasure_def]
  infer_instance

private lemma integrable_coneMeasure_of_continuous_hasCompactSupport {d n : ℕ}
    {F : Spacetime d n → ℂ} (hcont : Continuous F) (hcpt : HasCompactSupport F) :
    Integrable F (coneMeasure d n) := by
  obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hcpt
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall 0
  exact integrable_coneMeasure_of_continuousOn_bounded_support hcont.continuousOn
    (B := max B 0) (R := max R 0) (le_max_right _ _) (le_max_right _ _)
    (fun z _ ↦ (hB z).trans (le_max_left _ _)) fun z _ hz ↦ image_eq_zero_of_notMem_tsupport
      fun hm ↦ hz.not_ge ((mem_closedBall_zero_iff.mp (hR hm)).trans (le_max_left _ _))

private lemma map_coneMeasure_zpow_smul {d n : ℕ} (hdn : 1 ≤ d + n) (j : ℤ) :
    Measure.map (fun w : Spacetime d n ↦ ((2 : ℝ) ^ j) • w) (coneMeasure d n) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(((d + n : ℕ) : ℤ) * j))) • coneMeasure d n := by
  let μSig := ((volume : Measure (SpaceX d)).toSphere).prod
    ((volume : Measure (SpaceY n)).toSphere)
  let w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal ((1 / 2 : ℝ) * r ^ (d + n - 1))
  let μR := (volume.restrict (Ioi (0 : ℝ))).withDensity w
  let Φ : SigmaManifold d n × ℝ → Spacetime d n := fun q ↦ coneParam q.1.1 q.1.2 q.2
  have hΦ_meas : Measurable Φ := by
    have heq : Φ = fun q ↦ mkXY (q.2 • (q.1.1 : SpaceX d)) (q.2 • (q.1.2 : SpaceY n)) :=
      funext fun q ↦ by simp [Φ, coneParam_def]
    let L : SpaceX d × SpaceY n →ₗ[ℝ] Spacetime d n :=
      { toFun := fun p ↦ mkXY p.1 p.2
        map_add' := fun p₁ p₂ ↦ mkXY_add p₁.1 p₂.1 p₁.2 p₂.2
        map_smul' := fun r p ↦ mkXY_smul r p.1 p.2 }
    have hcont : Continuous Φ := heq ▸ L.continuous_of_finiteDimensional.comp
      ((continuous_snd.smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
        (continuous_snd.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
    exact hcont.measurable
  have hw_meas : Measurable w := by fun_prop
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  let eR : ℝ ≃ᵐ ℝ := (Homeomorph.smul (Units.mk0 ((2 : ℝ) ^ j) h2j_pos.ne')).toMeasurableEquiv
  have heR_apply : ∀ r : ℝ, eR r = (2 : ℝ) ^ j * r := fun _ ↦ rfl
  have hmap_μR : Measure.map (eR : ℝ → ℝ) μR =
      ENNReal.ofReal ((2 : ℝ) ^ (-(((d + n : ℕ) : ℤ) * j))) • μR := by
    ext s hs
    rw [Measure.map_apply eR.measurable hs, smul_apply, smul_eq_mul]
    have hpre : MeasurableSet ((eR : ℝ → ℝ) ⁻¹' s) := eR.measurable hs
    rw [withDensity_apply _ hpre, withDensity_apply _ hs,
      Measure.restrict_restrict hpre, Measure.restrict_restrict hs,
      ← lintegral_indicator (hpre.inter measurableSet_Ioi),
      ← lintegral_indicator (hs.inter measurableSet_Ioi)]
    let g : ℝ → ℝ≥0∞ := (s ∩ Ioi (0 : ℝ)).indicator (fun u ↦ w (((2 : ℝ) ^ j)⁻¹ * u))
    have hg_meas : Measurable g :=
      (hw_meas.comp (measurable_const.mul measurable_id)).indicator (hs.inter measurableSet_Ioi)
    have hcomp : ((eR : ℝ → ℝ) ⁻¹' s ∩ Ioi (0 : ℝ)).indicator w = fun r ↦ g (eR r) := by
      ext r
      have hr_mem : r ∈ (eR : ℝ → ℝ) ⁻¹' s ∩ Ioi (0 : ℝ) ↔ eR r ∈ s ∩ Ioi (0 : ℝ) := by
        simp [heR_apply, mul_pos_iff_of_pos_left h2j_pos]
      by_cases hr : eR r ∈ s ∩ Ioi (0 : ℝ)
      · have hr' := hr_mem.mpr hr
        dsimp only [g]
        rw [Set.indicator_of_mem hr', Set.indicator_of_mem hr]
        simp [heR_apply, ← mul_assoc, inv_mul_cancel₀ h2j_pos.ne']
      · have hr' : r ∉ (eR : ℝ → ℝ) ⁻¹' s ∩ Ioi (0 : ℝ) := fun h ↦ hr (hr_mem.mp h)
        dsimp only [g]
        rw [Set.indicator_of_notMem hr', Set.indicator_of_notMem hr]
    rw [hcomp, ← lintegral_map hg_meas eR.measurable]
    have hmap_vol : Measure.map (eR : ℝ → ℝ) volume = ENNReal.ofReal ((2 : ℝ) ^ (-j)) • volume := by
      change Measure.map (fun x : ℝ ↦ (2 : ℝ) ^ j * x) volume = _
      rw [Real.map_volume_mul_left h2j_pos.ne', abs_of_pos (inv_pos.mpr h2j_pos), zpow_neg]
    rw [hmap_vol, lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hg_meas,
      ← lintegral_const_mul _ (hw_meas.indicator (hs.inter measurableSet_Ioi))]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ s ∩ Ioi (0 : ℝ)
    · have hu_pos : 0 < u := hu.2
      simp only [g, Set.indicator_of_mem hu]
      have h1 : 0 ≤ (2 : ℝ) ^ (-j) := by positivity
      have h2 : 0 ≤ (1 / 2 : ℝ) * (((2 : ℝ) ^ j)⁻¹ * u) ^ (d + n - 1) := by positivity
      have h3 : 0 ≤ (2 : ℝ) ^ (-(((d + n : ℕ) : ℤ) * j)) := by positivity
      have h4 : 0 ≤ (1 / 2 : ℝ) * u ^ (d + n - 1) := by positivity
      dsimp only [w]
      rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h3]
      congr 1
      rw [mul_pow, ← zpow_neg, ← zpow_natCast ((2 : ℝ) ^ (-j)) (d + n - 1), ← zpow_mul]
      have hexp : (2 : ℝ) ^ (-j) * (2 : ℝ) ^ (-j * ((d + n - 1 : ℕ) : ℤ)) =
          (2 : ℝ) ^ (-(((d + n : ℕ) : ℤ) * j)) := by
        rw [← zpow_add₀ two_ne_zero]
        congr 1
        have hdn' : ((1 + (d + n - 1) : ℕ) : ℤ) = (d + n : ℕ) := by
          congr 1; omega
        push_cast at hdn' ⊢
        rw [← hdn']
        ring
      calc (2 : ℝ) ^ (-j) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-j * ↑(d + n - 1)) * u ^ (d + n - 1)))
          = ((2 : ℝ) ^ (-j) * (2 : ℝ) ^ (-j * ↑(d + n - 1))) *
              ((1 / 2 : ℝ) * u ^ (d + n - 1)) := by ring
        _ = (2 : ℝ) ^ (-(((d + n : ℕ) : ℤ) * j)) * ((1 / 2 : ℝ) * u ^ (d + n - 1)) := by
              rw [hexp]
    · simp [g, Set.indicator_of_notMem hu]
  have hcomp_eq : (fun w : Spacetime d n ↦ ((2 : ℝ) ^ j) • w) ∘ Φ =
      Φ ∘ Prod.map id (eR : ℝ → ℝ) := by
    ext ⟨⟨ζ, σ⟩, r⟩ k
    simp [Φ, coneParam_def, heR_apply, ← mkXY_smul, smul_smul]
  have hT_meas : Measurable (fun w : Spacetime d n ↦ ((2 : ℝ) ^ j) • w) :=
    (continuous_const_smul ((2 : ℝ) ^ j)).measurable
  rw [coneMeasure_def, Measure.map_map hT_meas hΦ_meas, hcomp_eq,
    ← Measure.map_map hΦ_meas (measurable_id.prodMap eR.measurable),
    ← Measure.map_prod_map μSig μR measurable_id eR.measurable, Measure.map_id, hmap_μR,
    Measure.prod_smul_right, Measure.map_smul]
  exact hΦ_meas.aemeasurable

/-- Dyadic rescaling of the characteristic cone surface measure: for
$d + n \ge 1$ and $j \in \mathbb{Z}$, substituting $w \mapsto 2^j w$ yields the Jacobian factor
$2^{(d+n)j}$. -/
theorem integral_coneMeasure_comp_zpow_smul {d n : ℕ} (hdn : 1 ≤ d + n)
    {F : Spacetime d n → ℂ} (hF : Integrable F (coneMeasure d n)) (j : ℤ) :
    Integrable (fun w ↦ F (((2 : ℝ) ^ j) • w)) (coneMeasure d n) ∧
    ∫ w, F w ∂(coneMeasure d n) =
      ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
        ∫ w, F (((2 : ℝ) ^ j) • w) ∂(coneMeasure d n) := by
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  let eT : Spacetime d n ≃ᵐ Spacetime d n :=
    (Homeomorph.smul (Units.mk0 ((2 : ℝ) ^ j) h2j_pos.ne')).toMeasurableEquiv
  have heT_apply : ∀ w : Spacetime d n, eT w = ((2 : ℝ) ^ j) • w := fun _ ↦ rfl
  have hmap := map_coneMeasure_zpow_smul (d := d) (n := n) hdn j
  change Measure.map (eT : Spacetime d n → Spacetime d n) (coneMeasure d n) = _ at hmap
  have hF_map : Integrable F (Measure.map eT (coneMeasure d n)) := by
    rw [hmap]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  have hcomp_int : Integrable (fun w ↦ F (((2 : ℝ) ^ j) • w)) (coneMeasure d n) :=
    (integrable_map_measure hF_map.aestronglyMeasurable eT.measurable.aemeasurable).mp hF_map
  refine ⟨hcomp_int, ?_⟩
  have hint_eq := MeasureTheory.integral_map eT.measurable.aemeasurable hF_map.aestronglyMeasurable
  rw [hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (zpow_nonneg zero_le_two _), Complex.real_smul] at hint_eq
  have hint_eq' :
      (((2 : ℝ) ^ (-(((d + n : ℕ) : ℤ) * j)) : ℝ) : ℂ) * ∫ w, F w ∂(coneMeasure d n) =
        ∫ w, F (((2 : ℝ) ^ j) • w) ∂(coneMeasure d n) := by
    simp_rw [heT_apply] at hint_eq
    exact hint_eq
  calc ∫ w, F w ∂(coneMeasure d n)
      = ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
          ((((2 : ℝ) ^ (-(((d + n : ℕ) : ℤ) * j)) : ℝ) : ℂ) *
            ∫ w, F w ∂(coneMeasure d n)) := by
          rw [← mul_assoc, Complex.ofReal_zpow, Complex.ofReal_ofNat,
            ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), add_neg_cancel, zpow_zero, one_mul]
    _ = ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
          ∫ w, F (((2 : ℝ) ^ j) • w) ∂(coneMeasure d n) := by rw [hint_eq']

private lemma continuous_fstX {d n : ℕ} : Continuous (fstX (d := d) (n := n)) :=
  (show fstX (d := d) (n := n) = fstXCLM d n from funext fun w ↦ (fstXCLM_apply w).symm) ▸
    (fstXCLM d n).continuous

private lemma continuous_sndY {d n : ℕ} : Continuous (sndY (d := d) (n := n)) :=
  (show sndY (d := d) (n := n) = sndYCLM d n from funext fun w ↦ (sndYCLM_apply w).symm) ▸
    (sndYCLM d n).continuous

private lemma continuous_coneAmpDeriv {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    (β : MultiIndex ((d + 1) + (n + 1))) : Continuous (coneAmpDeriv (d := d) (n := n) v₀ β) := by
  have hfst : Continuous (fstX (d := d) (n := n)) := continuous_fstX
  have hsnd : Continuous (sndY (d := d) (n := n)) := continuous_sndY
  have hups : Continuous (upsilon0 (d := d) (n := n)) := by
    rw [show (upsilon0 (d := d) (n := n)) = fun z ↦
        headCoordCLM d (fstX z) + headCoordCLM n (sndY z) from
      funext fun z ↦ by simp [upsilon0_def]]
    exact ((headCoordCLM d).continuous.comp hfst).add ((headCoordCLM n).continuous.comp hsnd)
  have htx : Continuous (fun z : Spacetime d n ↦ tailCoords (fstX z)) :=
    (show (fun z : Spacetime d n ↦ tailCoords (fstX z)) =
        fun z ↦ tailCoordsCLM d (fstX z) from funext fun z ↦ (tailCoordsCLM_apply _).symm) ▸
      (tailCoordsCLM d).continuous.comp hfst
  have hty : Continuous (fun z : Spacetime d n ↦ tailCoords (sndY z)) :=
    (show (fun z : Spacetime d n ↦ tailCoords (sndY z)) =
        fun z ↦ tailCoordsCLM n (sndY z) from funext fun z ↦ (tailCoordsCLM_apply _).symm) ▸
      (tailCoordsCLM n).continuous.comp hsnd
  have hmk : Continuous (fun z : Spacetime d n ↦
      mkInit (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) := by
    have heq : (fun z : Spacetime d n ↦
          mkInit (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) =
        fun z ↦ (mkInitLIE d n) (WithLp.toLp 2 (upsilon0 z, WithLp.toLp 2
          (tailCoords (fstX z), tailCoords (sndY z)))) := by
      ext z i; simp [mkInitLIE_apply]
    rw [heq]
    exact (mkInitLIE d n).continuous.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (WithLp 2 (BarX d × BarY n))).symm.continuous.comp
        (hups.prodMk ((WithLp.prodContinuousLinearEquiv 2 ℝ (BarX d)
          (BarY n)).symm.continuous.comp (htx.prodMk hty))))
  have hfou : Continuous (fun z : Spacetime d n ↦
      initFourier v₀ (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) := by
    have heq : (fun z : Spacetime d n ↦
          initFourier v₀ (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) =
        fun z ↦ initFourierSchwartz v₀
          (mkInit (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) :=
      funext fun z ↦ by rw [initFourier_eq_initFourierSchwartz]
    rw [heq]; exact (initFourierSchwartz v₀).continuous.comp hmk
  have hca : Continuous (coneAmp (d := d) (n := n) v₀) := by
    rw [show (coneAmp (d := d) (n := n) v₀) = fun z ↦
        ((2 * Real.pi * |upsilon0 z| : ℝ) : ℂ) *
          initFourier v₀ (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z)) from
      funext (coneAmp_def v₀)]
    exact (Complex.continuous_ofReal.comp (continuous_const.mul hups.abs)).mul hfou
  have hsym : Continuous (fun z : Spacetime d n ↦ symbolPoly β (fstX z) (sndY z)) :=
    (hasTemperateGrowth_symbolPoly β).1.continuous
  rw [show coneAmpDeriv (d := d) (n := n) v₀ β =
      fun z ↦ symbolPoly β (fstX z) (sndY z) * coneAmp v₀ z from funext (coneAmpDeriv_def v₀ β)]
  exact hsym.mul hca

private lemma continuous_coneCutoffDyadic {d n : ℕ} {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (j : ℤ) : Continuous (coneCutoffDyadic (d := d) (n := n) χTil j) := by
  have heq : coneCutoffDyadic (d := d) (n := n) χTil j =
      fun z ↦ coneCutoff χTil (((2 : ℝ) ^ (-j)) • z) := funext fun z ↦ coneCutoffDyadic_def _ _ _
  rw [heq]
  exact (contDiff_coneCutoff hχ).continuous.comp (continuous_const_smul _)

private lemma hasCompactSupport_coneCutoffDyadic {d n : ℕ} {χTil : ℝ → ℝ}
    (hχ : IsDyadicCutoff χTil) (j : ℤ) :
    HasCompactSupport (coneCutoffDyadic (d := d) (n := n) χTil j) := by
  have heq : coneCutoffDyadic (d := d) (n := n) χTil j =
      fun z ↦ coneCutoff χTil (((2 : ℝ) ^ (-j)) • z) := funext fun z ↦ coneCutoffDyadic_def _ _ _
  rw [heq]
  exact (hasCompactSupport_coneCutoff hχ).comp_homeomorph
    (Homeomorph.smul (Units.mk0 ((2 : ℝ) ^ (-j)) (by positivity)))

/-- Dyadic substitution $w \mapsto 2^j w$ turning a $\chi_j$-localized cone integral into
$2^{(d+n)j} I^\beta_j(z)$. -/
theorem integral_coneCutoffDyadic_coneAmpDeriv_exp_eq {d n : ℕ} (hdn : 1 ≤ d + n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ) (z : Spacetime d n) :
    ∫ w : Spacetime d n, (coneCutoffDyadic χTil j w : ℂ) * coneAmpDeriv v₀ β w *
        Complex.exp (Complex.I * ((⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ : ℝ) : ℂ))
        ∂(coneMeasure d n) =
      ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) * dyadicConeIntegral v₀ χTil β j z := by
  have hfst : Continuous (fstX (d := d) (n := n)) := continuous_fstX
  have hsnd : Continuous (sndY (d := d) (n := n)) := continuous_sndY
  let F : Spacetime d n → ℂ := fun w ↦
    (coneCutoffDyadic χTil j w : ℂ) * coneAmpDeriv v₀ β w *
      Complex.exp (Complex.I * ((⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ : ℝ) : ℂ))
  have hF_cont : Continuous F :=
    ((Complex.continuous_ofReal.comp (continuous_coneCutoffDyadic hχ j)).mul
      (continuous_coneAmpDeriv v₀ β)).mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          ((continuous_const.inner hfst).sub (continuous_const.inner hsnd)))))
  have hF_cpt : HasCompactSupport F :=
    (((hasCompactSupport_coneCutoffDyadic hχ j).comp_left Complex.ofReal_zero).mul_right).mul_right
  have hF_int : Integrable F (coneMeasure d n) :=
    integrable_coneMeasure_of_continuous_hasCompactSupport hF_cont hF_cpt
  change ∫ w, F w ∂(coneMeasure d n) = _
  rw [(integral_coneMeasure_comp_zpow_smul hdn hF_int j).2]
  congr 1
  rw [dyadicConeIntegral_def]
  congr 1 with w
  have hcut : coneCutoffDyadic χTil j (((2 : ℝ) ^ j) • w) = coneCutoff χTil w := by
    rw [coneCutoffDyadic_def, smul_smul, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero,
      one_smul]
  dsimp only [F]
  rw [hcut, dyadicAmp_def, fstX_smul, sndY_smul, inner_smul_right, inner_smul_right]
  congr 1
  push_cast
  ring_nf

/-- Integrability of the oscillatory integrand of `dyadicConeIntegral`. -/
theorem integrable_dyadicAmp_mul_exp {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ}
    (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ)
    (z : Spacetime d n) :
    Integrable (fun w : Spacetime d n ↦ dyadicAmp v₀ χTil β j w *
      Complex.exp (Complex.I *
        (((2 : ℝ) ^ j * (⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ) : ℝ) : ℂ)))
      (coneMeasure d n) := by
  have hfst : Continuous (fstX (d := d) (n := n)) := continuous_fstX
  have hsnd : Continuous (sndY (d := d) (n := n)) := continuous_sndY
  have hcont : Continuous (fun w : Spacetime d n ↦ dyadicAmp v₀ χTil β j w *
      Complex.exp (Complex.I *
        (((2 : ℝ) ^ j * (⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ) : ℝ) : ℂ))) :=
    (continuous_dyadicAmp v₀ hχ β j).mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul
        ((continuous_const.inner hfst).sub (continuous_const.inner hsnd))))))
  exact integrable_coneMeasure_of_continuous_hasCompactSupport hcont
    (hasCompactSupport_dyadicAmp v₀ hχ β j).mul_right

/-- Continuity of the dyadic cone oscillatory integral $I^\beta_j(z)$ on `Spacetime d n`. -/
theorem continuous_dyadicConeIntegral {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ}
    (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ) :
    Continuous (dyadicConeIntegral v₀ χTil β j) := by
  have hfst : Continuous (fstX (d := d) (n := n)) := continuous_fstX
  have hsnd : Continuous (sndY (d := d) (n := n)) := continuous_sndY
  have hdom : Integrable (fun w : Spacetime d n ↦ ‖dyadicAmp v₀ χTil β j w‖) (coneMeasure d n) :=
    (integrable_coneMeasure_of_continuous_hasCompactSupport
      (continuous_dyadicAmp v₀ hχ β j) (hasCompactSupport_dyadicAmp v₀ hχ β j)).norm
  rw [continuous_iff_continuousAt]
  intro z₀
  change ContinuousAt (fun z ↦ dyadicConeIntegral v₀ χTil β j z) z₀
  simp_rw [dyadicConeIntegral_def]
  refine continuousAt_of_dominated (bound := fun w ↦ ‖dyadicAmp v₀ χTil β j w‖) ?_ ?_ hdom ?_
  · exact Eventually.of_forall fun z ↦
      (integrable_dyadicAmp_mul_exp v₀ hχ β j z).aestronglyMeasurable
  · refine Eventually.of_forall fun z ↦ Eventually.of_forall fun w ↦ ?_
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  · refine Eventually.of_forall fun w ↦ ?_
    exact (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul
        ((hfst.inner continuous_const).sub (hsnd.inner continuous_const))))))).continuousAt

private def flipSpacetimeLIE (d n : ℕ) : Spacetime d n ≃ₗᵢ[ℝ] Spacetime d n where
  toFun z := mkXY (fstX z) (-sndY z)
  invFun z := mkXY (fstX z) (-sndY z)
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by
    have hneg : -(sndY z + sndY w) = -sndY z + -sndY w := neg_add (sndY z) (sndY w)
    rw [fstX_add, sndY_add, hneg, mkXY_add]
  map_smul' r z := by
    simp only [RingHom.id_apply, fstX_smul, sndY_smul, smul_neg, ← mkXY_smul]
  norm_map' z := by
    change ‖mkXY (fstX z) (-sndY z)‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_mkXY, norm_neg,
      ← norm_sq_spacetime_eq]

/-- Inverse Lorentzian Fourier Schwartz lift $\varphi \in \mathcal{S}(\mathbb{R}^{N+2}, \mathbb{C})$
satisfying `lorentzFourierSchwartzCLM d n φ = Ψ`. -/
def lorentzFourierInvSchwartz {d n : ℕ} (Ψ : 𝓢(Spacetime d n, ℂ)) : 𝓢(Spacetime d n, ℂ) :=
  𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lorentzFreqEquiv d n).symm Ψ)

theorem lorentzFourierSchwartzCLM_lorentzFourierInvSchwartz {d n : ℕ}
    (Ψ : 𝓢(Spacetime d n, ℂ)) :
    lorentzFourierSchwartzCLM d n (lorentzFourierInvSchwartz Ψ) = Ψ := by
  ext z
  rw [lorentzFourierSchwartzCLM_apply, lorentzFourierInvSchwartz,
    FourierTransform.fourier_fourierInv_eq, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem lorentzFourierInvSchwartz_apply {d n : ℕ} (Ψ : 𝓢(Spacetime d n, ℂ))
    (w : Spacetime d n) :
    lorentzFourierInvSchwartz Ψ w =
      ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
        ∫ z : Spacetime d n, Ψ z *
          Complex.exp (Complex.I * ((⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ : ℝ) : ℂ)) := by
  rw [lorentzFourierInvSchwartz, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  have hΦ : ∀ u : Spacetime d n,
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lorentzFreqEquiv d n).symm Ψ) u =
        Ψ ((2 * Real.pi : ℝ) • flipSpacetimeLIE d n u) := fun u ↦ by
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      lorentzFreqEquiv_symm_apply]
    rfl
  simp only [smul_eq_mul]
  simp_rw [hΦ]
  have hflip : ∀ u : Spacetime d n,
      Complex.exp ((2 * Real.pi * ⟪u, w⟫_ℝ : ℝ) * Complex.I) *
          Ψ ((2 * Real.pi : ℝ) • flipSpacetimeLIE d n u) =
        (fun z : Spacetime d n ↦
          Complex.exp ((2 * Real.pi * (⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ) : ℝ) *
            Complex.I) * Ψ ((2 * Real.pi : ℝ) • z)) (flipSpacetimeLIE d n u) := fun u ↦ by
    congr 2
    have hinner : ⟪u, w⟫_ℝ = ⟪fstX (flipSpacetimeLIE d n u), fstX w⟫_ℝ -
        ⟪sndY (flipSpacetimeLIE d n u), sndY w⟫_ℝ := by
      rw [inner_spacetime_eq]
      dsimp only [flipSpacetimeLIE, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [fstX_mkXY, sndY_mkXY, inner_neg_left]
      ring
    rw [hinner]
  have hme : MeasurableEmbedding (flipSpacetimeLIE d n) :=
    (flipSpacetimeLIE d n).toHomeomorph.measurableEmbedding
  have hmp := (flipSpacetimeLIE d n).measurePreserving.integral_comp hme
    (fun z : Spacetime d n ↦
      Complex.exp ((2 * Real.pi * (⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ) : ℝ) *
        Complex.I) * Ψ ((2 * Real.pi : ℝ) • z))
  rw [integral_congr_ae (Eventually.of_forall hflip), hmp]
  let f : Spacetime d n → ℂ := fun y ↦
    Ψ y * Complex.exp (Complex.I * ((⟪fstX y, fstX w⟫_ℝ - ⟪sndY y, sndY w⟫_ℝ : ℝ) : ℂ))
  have hsmul_eq : (fun z : Spacetime d n ↦
        Complex.exp ((2 * Real.pi * (⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ) : ℝ) *
          Complex.I) * Ψ ((2 * Real.pi : ℝ) • z)) =
      fun z ↦ f ((2 * Real.pi : ℝ) • z) := by
    ext z
    dsimp only [f]
    rw [fstX_smul, sndY_smul, inner_smul_left, inner_smul_left, mul_comm]
    congr 2
    simp only [starRingEnd_apply, star_trivial]
    push_cast
    ring
  rw [hsmul_eq, Measure.integral_comp_smul (volume : Measure (Spacetime d n)) f (2 * Real.pi),
    finrank_euclideanSpace_fin,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg Real.two_pi_pos.le _)), Complex.real_smul]
  have hpref : ((((2 * Real.pi : ℝ) ^ ((d + 1) + (n + 1)))⁻¹ : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ)) := by
    rw [show (d + 1) + (n + 1) = d + n + 2 by omega, zpow_neg,
      show (d + n + 2 : ℤ) = ((d + n + 2 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    push_cast; rfl
  rw [hpref]

/-- Rescaled Littlewood-Paley dyadic cone series
$\sum_{j \in \mathbb{Z}} (2\pi)^{-(d+n+2)} 2^{(d+n)j} I^\beta_j(x, y)$. -/
def dyadicConeSeries {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (z : Spacetime d n) : ℂ :=
  ∑' j : ℤ, ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
    ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) * dyadicConeIntegral v₀ χTil β j z

theorem dyadicConeSeries_def {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (z : Spacetime d n) :
    dyadicConeSeries v₀ χTil β z =
      ∑' j : ℤ, ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
        ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) * dyadicConeIntegral v₀ χTil β j z := by rfl

/-- Spatial pairing representation of $\partial^\beta U_{v_0}$ against any test function
$\psi \in C_c^\infty(\mathbb{R}^{N+2} \setminus \{x_0 + y_0 = 0\})$. -/
theorem distMultiPartialDeriv_charSolTemperedDist_eq_integral {d n : ℕ} (hd : 1 ≤ d)
    (hn : 1 ≤ n) (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) (ψ : 𝓓((⊤ : Opens (Spacetime d n)), ℝ))
    (hψ_supp : tsupport (ψ : Spacetime d n → ℝ) ⊆ (charHyperplane d n)ᶜ) :
    distMultiPartialDeriv β (charSolTemperedDist (v₀.toLp 2)) (toSchwartzComplexCLM ψ) =
      ∫ z : Spacetime d n, (ψ z : ℂ) * dyadicConeSeries v₀ χTil β z := by
  have : SFinite (coneMeasure d n) := sfinite_coneMeasure d n
  let φ := lorentzFourierInvSchwartz (toSchwartzComplexCLM ψ)
  have hlhs : distMultiPartialDeriv β (charSolTemperedDist (v₀.toLp 2)) (toSchwartzComplexCLM ψ) =
      generalizedFourier (distMultiPartialDeriv β (charSolTemperedDist (v₀.toLp 2))) φ := by
    rw [generalizedFourier_apply, lorentzFourierSchwartzCLM_lorentzFourierInvSchwartz]
  have hhas := generalizedFourier_distMultiPartialDeriv_charSolTemperedDist hd hn v₀ hχ β φ
  rw [hlhs, ← hhas.tsum_eq]
  have hfst : Continuous (fstX (d := d) (n := n)) := continuous_fstX
  have hsnd : Continuous (sndY (d := d) (n := n)) := continuous_sndY
  have hψ_int : Integrable (fun z : Spacetime d n ↦ (ψ z : ℂ)) volume :=
    (Complex.continuous_ofReal.comp ψ.continuous).integrable_of_hasCompactSupport
      (ψ.hasCompactSupport.comp_left Complex.ofReal_zero)
  let c₀ : ℂ := (2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))
  have hterm : ∀ j : ℤ,
      ∫ w : Spacetime d n, (coneCutoffDyadic χTil j w : ℂ) * coneAmpDeriv v₀ β w * φ w
        ∂(coneMeasure d n) =
      ∫ z : Spacetime d n, (ψ z : ℂ) *
        (c₀ * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) * dyadicConeIntegral v₀ χTil β j z) :=
    fun j ↦ by
      let a_j : Spacetime d n → ℂ := fun w ↦
        (coneCutoffDyadic χTil j w : ℂ) * coneAmpDeriv v₀ β w
      have ha_cont : Continuous a_j :=
        (Complex.continuous_ofReal.comp (continuous_coneCutoffDyadic hχ j)).mul
          (continuous_coneAmpDeriv v₀ β)
      have ha_cpt : HasCompactSupport a_j :=
        ((hasCompactSupport_coneCutoffDyadic hχ j).comp_left Complex.ofReal_zero).mul_right
      have ha_int : Integrable a_j (coneMeasure d n) :=
        integrable_coneMeasure_of_continuous_hasCompactSupport ha_cont ha_cpt
      let G : Spacetime d n → Spacetime d n → ℂ := fun w z ↦
        a_j w * ((ψ z : ℂ) *
          Complex.exp (Complex.I * ((⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ : ℝ) : ℂ)))
      have hG_meas : AEStronglyMeasurable (Function.uncurry G) ((coneMeasure d n).prod volume) := by
        have hcont_G : Continuous (Function.uncurry G) := by
          dsimp [Function.uncurry, G]
          refine (ha_cont.comp continuous_fst).mul
            (((Complex.continuous_ofReal.comp ψ.continuous).comp continuous_snd).mul ?_)
          exact Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp
              (((hfst.comp continuous_snd).inner (hfst.comp continuous_fst)).sub
                ((hsnd.comp continuous_snd).inner (hsnd.comp continuous_fst)))))
        exact hcont_G.aestronglyMeasurable
      have hG_int : Integrable (Function.uncurry G) ((coneMeasure d n).prod volume) := by
        refine (ha_int.norm.mul_prod hψ_int.norm).mono' hG_meas (Eventually.of_forall fun p ↦ ?_)
        dsimp [Function.uncurry, G]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      have hphi_eq : ∀ w : Spacetime d n, a_j w * φ w =
          c₀ * ∫ z : Spacetime d n, G w z ∂volume := fun w ↦ by
        dsimp [φ, G]
        rw [lorentzFourierInvSchwartz_apply]
        simp_rw [toSchwartzComplexCLM_apply]
        rw [mul_left_comm]
        congr 1
        rw [← integral_const_mul]
      have hswap : ∫ w : Spacetime d n, (∫ z : Spacetime d n, G w z ∂volume) ∂(coneMeasure d n) =
          ∫ z : Spacetime d n, (∫ w : Spacetime d n, G w z ∂(coneMeasure d n)) ∂volume :=
        integral_integral_swap hG_int
      calc ∫ w : Spacetime d n, a_j w * φ w ∂(coneMeasure d n)
          = ∫ w : Spacetime d n, c₀ * (∫ z : Spacetime d n, G w z ∂volume) ∂(coneMeasure d n) :=
              integral_congr_ae (Eventually.of_forall hphi_eq)
        _ = c₀ * ∫ w : Spacetime d n, (∫ z : Spacetime d n, G w z ∂volume) ∂(coneMeasure d n) :=
              integral_const_mul c₀ _
        _ = c₀ * ∫ z : Spacetime d n, (∫ w : Spacetime d n, G w z ∂(coneMeasure d n)) ∂volume := by
              rw [hswap]
        _ = ∫ z : Spacetime d n, c₀ * (∫ w : Spacetime d n, G w z ∂(coneMeasure d n)) ∂volume :=
              (integral_const_mul c₀ _).symm
        _ = ∫ z : Spacetime d n, (ψ z : ℂ) *
              (c₀ * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
                dyadicConeIntegral v₀ χTil β j z) ∂volume := by
              refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
              have hinner : ∫ w : Spacetime d n, G w z ∂(coneMeasure d n) =
                  (ψ z : ℂ) * ∫ w : Spacetime d n, a_j w *
                    Complex.exp (Complex.I *
                      ((⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ : ℝ) : ℂ)) ∂(coneMeasure d n) := by
                rw [← integral_const_mul]
                refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
                dsimp [G]; ring
              dsimp only
              rw [hinner, integral_coneCutoffDyadic_coneAmpDeriv_exp_eq (by omega) v₀ hχ β j z]
              ring
  simp_rw [hterm]
  let T : ℤ → Spacetime d n → ℂ := fun j z ↦
    (ψ z : ℂ) * (c₀ * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
      dyadicConeIntegral v₀ χTil β j z)
  have hT_int : ∀ j : ℤ, Integrable (T j) volume := fun j ↦ by
    have hcont : Continuous (T j) := (Complex.continuous_ofReal.comp ψ.continuous).mul
      (continuous_const.mul (continuous_dyadicConeIntegral v₀ hχ β j))
    have hcpt : HasCompactSupport (T j) :=
      (ψ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
    exact hcont.integrable_of_hasCompactSupport hcpt
  obtain ⟨w, hw_sum, hw_nn, hw_bd⟩ :=
    dyadicConeIntegral_series_uniform_bound_on_compact hd hn v₀ hχ β
      ψ.hasCompactSupport.isCompact hψ_supp
  have hT_norm_sum : Summable fun j : ℤ ↦ ∫ z : Spacetime d n, ‖T j z‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (hw_sum.mul_right (∫ z : Spacetime d n, ‖(ψ z : ℂ)‖))
    rw [← integral_const_mul (w j)]
    refine integral_mono (hT_int j).norm (hψ_int.norm.const_mul (w j)) fun z ↦ ?_
    by_cases hz : z ∈ tsupport (ψ : Spacetime d n → ℝ)
    · dsimp [T, c₀]
      rw [norm_mul, mul_comm (w j)]
      exact mul_le_mul_of_nonneg_left (hw_bd z hz j) (norm_nonneg _)
    · have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [T, hψ0]
  rw [integral_tsum_of_summable_integral_norm hT_int hT_norm_sum]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp [T, dyadicConeSeries, c₀]
  rw [tsum_mul_left]

end Papers.arxiv_2605_05839

end
