module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff A. Bilmes, Gantavya Bhatt, Arnav M.
   Das, "How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix Spectral
   Functions", arXiv:2605.29448 (v2), https://arxiv.org/abs/2605.29448v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2605_29448.Defs

import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Submodularity, Analytical Families, and the Vendi Score

Formalization of Section 3 (`\label{sec:matrix_spectral_functions}`, L802–878), Section 3.1
(`\label{sec:vendi}`, L882–969), and Appendix E (`\label{sec:general-vendi-score}`, L2277–2358) of
*How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix Spectral Functions*
(`arXiv:2605.29448v2`), proved unconditionally under standard Lean axioms.

## Main declarations

- `posSemidef_rpow_le_rpow_of_mem_Icc_zero_one` (Loewner–Heinz `q ∈ [0, 1]`).
- `isSubmodular_matrixSpectralFun`,
  `isMatrixMonotoneOn_neg_deriv_of_isSubmodular_matrixSpectralFun`,
  `matrix_spectral_submodular_iff`, `matrixSpectralSubmodular_literal_disproof`.
- `isMatrixMonotoneOn_neg_deriv_{xi1,xi2,xi3,xi4,affineComb}`,
  `isSubmodular_matrixSpectralFun_{xi1,xi2,xi2_zero,xi3,xi4,affineComb}`,
  `det_principalSubmatrix_union_le_mul_of_disjoint`, `matrixSpectralFun_xi2_zero_eq_log_det`.
- `logVendiScore_isSubmodular`, `renyiVendiScore_{one,zero,two}_*`,
  `eigenvalues_principalSubmatrix_mem_Icc_zero_one_of_trace_le_one`,
  `{kernel,row}Normalized_densityMatrix_vendi_nonneg`,
  `scaledRowNormalized_densityMatrix_vendi_nonneg`,
  `logVendiScore_{mono,isPolymatroidFn}_of_eigenvalues_le_exp_neg_one`,
  `logVendiScore_normalized_isPolymatroidFn`.

## Formalization note (`neurips_2026_flat.tex` L805–807)

The gloss `0 ⪯ -ϕ'(A) ⪯ -ϕ'(B)` falsely asserts `0 ⪯ -ϕ'(A)`; refuted by
`matrixSpectralSubmodular_literal_disproof` (`xi2 1` on `1 : Matrix (Fin 1) (Fin 1) ℝ`) and
repaired by dropping `0 ⪯`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set Real
open scoped BigOperators MatrixOrder NNReal Topology

namespace Papers.arxiv_2605_29448

/-! ### Positive Fractional Power Loewner Monotonicity (`q ∈ [0, 1]`) -/

section PowerMonotonicity

open scoped ComplexOrder Matrix.Norms.L2Operator

private lemma cfc_inv_of_spectrum_ne_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {g : ℝ → ℝ} (hg : ∀ r ∈ spectrum ℝ A, g r ≠ 0) :
    (cfc g A)⁻¹ = cfc (fun r ↦ (g r)⁻¹) A := by
  have hfin := A.finite_real_spectrum; apply Matrix.inv_eq_right_inv
  rw [← cfc_mul g (fun r ↦ (g r)⁻¹) A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_congr (g := fun _ : ℝ ↦ (1 : ℝ)) fun r hr ↦ mul_inv_cancel₀ (hg r hr),
    cfc_const (1 : ℝ) A, Algebra.algebraMap_eq_smul_one, one_smul]

private lemma cfcₙ_rpowIntegrand₀₁_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {p t : ℝ} (hp : p ∈ Ioo 0 1) (ht : 0 < t) :
    cfcₙ (rpowIntegrand₀₁ p t) A =
      t ^ (p - 1) • (1 : Matrix n n 𝕜) - t ^ p • (t • (1 : Matrix n n 𝕜) + A)⁻¹ := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  have hfin := A.finite_real_spectrum
  have hqfin := quasispectrum_eq_spectrum_union_zero ℝ A ▸ hfin.union (finite_singleton 0)
  have hinv : cfc (fun r : ℝ ↦ (t + r)⁻¹) A = (t • (1 : Matrix n n 𝕜) + A)⁻¹ := by
    rw [show t • (1 : Matrix n n 𝕜) + A = cfc (fun r : ℝ ↦ t + r) A by
      rw [cfc_const_add (R := ℝ) t (fun r : ℝ ↦ r) A, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one]]
    exact (cfc_inv_of_spectrum_ne_zero hA.isHermitian fun r hr ↦ by
      linarith [spectrum_nonneg_of_nonneg hA.nonneg hr]).symm
  rw [cfcₙ_eq_cfc (hf := hqfin.continuousOn _) (hf0 := rpowIntegrand₀₁_zero_right),
    rpowIntegrand₀₁_eq_sub hp.2.ne ht, cfc_sub _ _ A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_const (t ^ (p - 1)) A, cfc_const_mul (t ^ p) _ A (hfin.continuousOn _),
    Algebra.algebraMap_eq_smul_one, hinv]

/-- **Loewner-Heinz inequality for `q ∈ [0, 1]`**: on positive semidefinite matrices over `𝕜`
(`ℝ` or `ℂ`), `A ≤ B` implies `A ^ q ≤ B ^ q`. -/
theorem posSemidef_rpow_le_rpow_of_mem_Icc_zero_one {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hab : A ≤ B) : A ^ q ≤ B ^ q := by
  have hA0 : 0 ≤ A := hA.nonneg; have hB0 : 0 ≤ B := hA0.trans hab
  rcases eq_or_lt_of_le hq.1 with rfl | hq0; · rw [CFC.rpow_zero A hA0, CFC.rpow_zero B hB0]
  rcases eq_or_lt_of_le hq.2 with rfl | hq1; · rwa [CFC.rpow_one A hA0, CFC.rpow_one B hB0]
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  let qnn : ℝ≥0 := ⟨q, hq0.le⟩
  obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁ (Matrix n n 𝕜)
    (⟨hq0, hq1⟩ : qnn ∈ Ioo (0 : ℝ≥0) 1)
  have hrep : ∀ {M : Matrix n n 𝕜}, 0 ≤ M →
      M ^ q = ∫ t in Ioi 0, cfcₙ (rpowIntegrand₀₁ (qnn : ℝ) t) M ∂μ := fun {M} hM ↦ by
    change M ^ (qnn : ℝ) = _; rw [← CFC.nnrpow_eq_rpow (hq0 : 0 < qnn)]; exact (hμ M hM).2
  rw [hrep hA0, hrep hB0]; refine integral_mono_ae (hμ A hA0).1 (hμ B hB0).1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht_pos : 0 < t)
  rw [show (qnn : ℝ) = q from rfl, cfcₙ_rpowIntegrand₀₁_eq hA ⟨hq0, hq1⟩ ht_pos,
    cfcₙ_rpowIntegrand₀₁_eq (Matrix.nonneg_iff_posSemidef.mp hB0) ⟨hq0, hq1⟩ ht_pos]
  exact sub_le_sub_left (smul_le_smul_of_nonneg_left
    (((Matrix.PosDef.one.smul ht_pos).add_posSemidef hA).inv_le_inv
      (add_le_add_right hab (t • (1 : Matrix n n 𝕜)))) (Real.rpow_nonneg ht_pos.le q)) _

end PowerMonotonicity

/-! ### Matrix Spectral Submodular Functions (`thm:matrix-spectral-submodular`) -/

section SpectralSubmodularity

private lemma trace_mul_vecMulVec {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (r : ι → ℝ) : (M * Matrix.vecMulVec r r).trace = r ⬝ᵥ (M *ᵥ r) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show M j i = M i j by simpa only [star_trivial] using (hM.apply j i).symm]; ring

private lemma spectrum_posSemidef_subset_Ici {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : spectrum ℝ M ⊆ Set.Ici 0 := by
  rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩; exact hM.eigenvalues_nonneg i

private lemma spectrum_posDef_subset_Ioi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : spectrum ℝ M ⊆ Set.Ioi 0 := by
  rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩; exact hM.eigenvalues_pos i

private lemma posDef_of_isSymm_spectrum_Ioi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (hs : spectrum ℝ M ⊆ Set.Ioi 0) : M.PosDef :=
  hM.posDef_iff_eigenvalues_pos.mpr fun i ↦ hs (hM.eigenvalues_mem_spectrum_real i)

private lemma posSemidef_of_isSymm_spectrum_Ici {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (hs : spectrum ℝ M ⊆ Set.Ici 0) : M.PosSemidef :=
  hM.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hs (hM.eigenvalues_mem_spectrum_real i)

private lemma cfc_sqrt_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) : cfc Real.sqrt B * (cfc Real.sqrt B)ᵀ = B := by
  have hS : (cfc Real.sqrt B).IsSymm := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  rw [hS.eq, ← cfc_mul Real.sqrt Real.sqrt B (B.finite_real_spectrum.continuousOn _)
      (B.finite_real_spectrum.continuousOn _), cfc_congr (g := fun x : ℝ ↦ x) fun x hx ↦
      Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hB.nonneg hx),
    cfc_id' ℝ B hB.isHermitian.isSelfAdjoint]

private lemma trace_cfc_sub_const_diff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ϕ : ℝ → ℝ) (c : ℝ) {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (cfc (fun x ↦ ϕ x - c) B).trace - (cfc (fun x ↦ ϕ x - c) A).trace =
      (cfc ϕ B).trace - (cfc ϕ A).trace := by
  rw [hB.trace_cfc, hA.trace_cfc, hB.trace_cfc, hA.trace_cfc]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]; ring

private lemma isHermitian_add_smul_real {ι : Type*} {A P : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hP : P.IsHermitian) (u : ℝ) : (A + u • P).IsHermitian :=
  hA.add (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hP.eq])

private lemma smul_one_add_eq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℝ)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    t • (1 : Matrix ι ι ℝ) + A = cfc (fun x : ℝ ↦ t + x) A := by
  rw [cfc_const_add (R := ℝ) t (fun x : ℝ ↦ x) A, cfc_id' ℝ A hA.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one]

private lemma hasDerivAt_trace_cfc_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ϕ : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hc1 : ContDiffOn ℝ 1 ϕ s) (A P : selfAdjoint (Matrix ι ι ℝ)) (u : ℝ)
    (hu : spectrum ℝ ((A + u • P : selfAdjoint (Matrix ι ι ℝ)) : Matrix ι ι ℝ) ⊆ s) :
    HasDerivAt (fun t : ℝ ↦ (cfc ϕ ((A : Matrix ι ι ℝ) + t • (P : Matrix ι ι ℝ))).trace)
      ((cfc (deriv ϕ) ((A : Matrix ι ι ℝ) + u • (P : Matrix ι ι ℝ)) *
        (P : Matrix ι ι ℝ)).trace) u := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  have hc := (Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn hs_open hs_conv hc1 hu
    ).comp_hasDerivAt u (((hasDerivAt_id u).smul_const P).const_add A)
  change HasDerivAt (fun t : ℝ ↦ Matrix.traceSpectralFun ϕ (A + t • P)) _ u at hc
  rw [show (fun t : ℝ ↦ Matrix.traceSpectralFun ϕ (A + t • P)) =
      fun t : ℝ ↦ (cfc ϕ ((A : Matrix ι ι ℝ) + t • (P : Matrix ι ι ℝ))).trace from
    funext fun t ↦ by rw [Matrix.traceSpectralFun_def]; rfl] at hc
  simpa [Matrix.traceSpectralGradCLM_apply] using hc

private lemma continuousOn_deriv_cfc_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ϕ : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀) (hc1 : ContDiffOn ℝ 1 ϕ (Set.Ioi (-t₀)))
    {A P : Matrix ι ι ℝ} (hA : A.PosSemidef) (hP : P.PosSemidef) (r : ι → ℝ) :
    ContinuousOn (fun u : ℝ ↦ r ⬝ᵥ (cfc (deriv ϕ) (A + u • P) *ᵥ r)) (Set.Icc 0 1) := by
  let ψ : ℝ → ℝ := fun x ↦ deriv ϕ (max x (-t₀ / 2))
  have hψ_cont : Continuous ψ :=
    (hc1.deriv_of_isOpen isOpen_Ioi (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
      |>.comp_continuous (continuous_id.max continuous_const)
        fun _ ↦ lt_max_iff.mpr (Or.inr (by linarith))
  have hM : ContinuousOn (fun u : ℝ ↦ cfc ψ (A + u • P)) (Set.Icc 0 1) :=
    (TauCeti.continuousOn_matrix_cfc hψ_cont).comp (by fun_prop)
      fun u _ ↦ isHermitian_add_smul_real hA.isHermitian hP.isHermitian u
  have hcont : ContinuousOn (fun u : ℝ ↦ r ⬝ᵥ (cfc ψ (A + u • P) *ᵥ r)) (Set.Icc 0 1) := by
    simp only [dotProduct, Matrix.mulVec]
    exact continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul
      (continuousOn_finsetSum Finset.univ fun j _ ↦ ((continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hM)).mul continuousOn_const)
  refine hcont.congr fun u hu ↦ ?_
  rw [cfc_congr (g := ψ) fun x hx ↦ by
    have hx0 := spectrum_nonneg_of_nonneg (hA.add (hP.smul hu.1)).nonneg hx
    simp [ψ, max_eq_left (by linarith : -t₀ / 2 ≤ x)]]

private lemma marginalReturn_outerMatrixSpectralFun_eq_integral
    {E ι : Type*} [DecidableEq E] [Fintype ι] [DecidableEq ι]
    {ϕ : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀) (hc1 : ContDiffOn ℝ 1 ϕ (Set.Ioi (-t₀)))
    (D : Matrix E ι ℝ) {S : Finset E} {s : E} (hs : s ∉ S) :
    marginalReturn (outerMatrixSpectralFun ϕ D) s S =
      ∫ u in (0 : ℝ)..1,
        D s ⬝ᵥ (cfc (deriv ϕ) (outerGram D S + u • Matrix.vecMulVec (D s) (D s)) *ᵥ D s) := by
  rw [marginalReturn_def, outerMatrixSpectralFun_def, outerMatrixSpectralFun_def,
    outerGram_insert D hs]
  let A₀ := outerGram D S; let P₀ := Matrix.vecMulVec (D s) (D s)
  have hA₀ := outerGram_posSemidef D S
  have hP₀ : P₀.PosSemidef := by
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (D s)
  let Asa : selfAdjoint (Matrix ι ι ℝ) := ⟨A₀, hA₀.isHermitian.isSelfAdjoint⟩
  let Psa : selfAdjoint (Matrix ι ι ℝ) := ⟨P₀, hP₀.isHermitian.isSelfAdjoint⟩
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ (cfc ϕ (A₀ + t • P₀)).trace)
      (D s ⬝ᵥ (cfc (deriv ϕ) (A₀ + u • P₀) *ᵥ D s)) u := fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu
    have hd := hasDerivAt_trace_cfc_add_smul isOpen_Ioi (convex_Ioi (-t₀)) hc1 Asa Psa u
      fun x hx ↦ Set.mem_Ioi.mpr (by
        linarith [spectrum_nonneg_of_nonneg (hA₀.add (hP₀.smul hu.1)).nonneg hx])
    rw [trace_mul_vecMulVec (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))] at hd
    simpa [Asa, Psa, P₀] using hd
  simpa [A₀, P₀] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_deriv_cfc_add_smul ht₀ hc1 hA₀ hP₀ (D s)).intervalIntegrable_of_Icc
      zero_le_one)).symm

private lemma isSubmodular_outerMatrixSpectralFun_of_contDiffOn
    {E ι : Type*} [DecidableEq E] [Fintype ι] [DecidableEq ι]
    {ϕ : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀) (hc1 : ContDiffOn ℝ 1 ϕ (Set.Ioi (-t₀)))
    (hmono : IsMatrixMonotoneOn (fun x ↦ -deriv ϕ x) (Set.Ici 0)) (D : Matrix E ι ℝ) :
    TauCeti.IsSubmodular (outerMatrixSpectralFun ϕ D) := by
  rw [isSubmodular_iff_marginalReturn_antitone]; intro X Y hXY s hsY
  rw [marginalReturn_outerMatrixSpectralFun_eq_integral ht₀ hc1 D hsY,
    marginalReturn_outerMatrixSpectralFun_eq_integral ht₀ hc1 D (fun h ↦ hsY (hXY h))]
  let P₀ := Matrix.vecMulVec (D s) (D s)
  have hP₀ : P₀.PosSemidef := by
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (D s)
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuousOn_deriv_cfc_add_smul ht₀ hc1 (outerGram_posSemidef D Y) hP₀ (D s))
      |>.intervalIntegrable_of_Icc zero_le_one)
    ((continuousOn_deriv_cfc_add_smul ht₀ hc1 (outerGram_posSemidef D X) hP₀ (D s))
      |>.intervalIntegrable_of_Icc zero_le_one) fun u hu ↦ ?_
  have hAX := (outerGram_posSemidef D X).add (hP₀.smul hu.1)
  have hAY := (outerGram_posSemidef D Y).add (hP₀.smul hu.1)
  have hAXs : (outerGram D X + u • P₀).IsSymm := hAX.isHermitian
  have hAYs : (outerGram D Y + u • P₀).IsSymm := hAY.isHermitian
  have hcfc_neg := hmono.cfc_le_cfc hAXs hAYs
    (spectrum_posSemidef_subset_Ici hAX) (spectrum_posSemidef_subset_Ici hAY)
    (add_le_add_left (outerGram_mono D hXY) (u • P₀))
  rw [cfc_neg, cfc_neg, neg_le_neg_iff, Matrix.le_iff] at hcfc_neg
  simpa only [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_nonneg] using
    hcfc_neg.dotProduct_mulVec_nonneg (D s)

private lemma isSubmodular_matrixSpectralFun_of_contDiffOn_Ioi_neg
    {E : Type*} [Finite E] [DecidableEq E] {ϕ : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hc1 : ContDiffOn ℝ 1 ϕ (Set.Ioi (-t₀)))
    (hmono : IsMatrixMonotoneOn (fun x ↦ -deriv ϕ x) (Set.Ici 0))
    {B : Matrix E E ℝ} (hB : B.PosSemidef) :
    TauCeti.IsSubmodular (matrixSpectralFun ϕ B) := by
  have := Fintype.ofFinite E
  let D : Matrix E E ℝ := cfc Real.sqrt B; let ϕ0 : ℝ → ℝ := fun x ↦ ϕ x - ϕ 0
  have hmono' : IsMatrixMonotoneOn (fun x ↦ -deriv ϕ0 x) (Set.Ici 0) := by
    simpa only [show ∀ x, deriv ϕ0 x = deriv ϕ x from fun _ ↦ deriv_sub_const (ϕ 0)] using hmono
  have hsub_outer := isSubmodular_outerMatrixSpectralFun_of_contDiffOn ht₀
    (hc1.sub contDiffOn_const) hmono' D
  have hBs : B.IsSymm := hB.isHermitian
  rw [show matrixSpectralFun ϕ B = fun X ↦ outerMatrixSpectralFun ϕ0 D X + ∑ _ ∈ X, ϕ 0 from by
    ext X; rw [outerMatrixSpectralFun_eq_matrixSpectralFun (sub_self (ϕ 0)) D X,
      cfc_sqrt_mul_transpose_self hB, Finset.sum_const, nsmul_eq_mul,
      ← matrixSpectralFun_add_const ϕ0 (ϕ 0) hBs X]; congr 1; ext x; dsimp [ϕ0]; ring]
  exact hsub_outer.add (TauCeti.isSubmodular_finsetSum (fun _ ↦ ϕ 0))

/-- **Forward direction of `thm:matrix-spectral-submodular` (repaired, L802–812)**: if `ϕ` is
continuous on `[0, ∞)`, `C¹` on `(0, ∞)`, and `-deriv ϕ` is matrix monotone on `(0, ∞)`, then
`matrixSpectralFun ϕ B` is submodular for every positive semidefinite matrix `B`. -/
theorem isSubmodular_matrixSpectralFun {E : Type*} [Finite E] [DecidableEq E]
    {ϕ : ℝ → ℝ} (hcont : ContinuousOn ϕ (Set.Ici 0)) (hc1 : ContDiffOn ℝ 1 ϕ (Set.Ioi 0))
    (hmono : IsMatrixMonotoneOn (fun x ↦ -deriv ϕ x) (Set.Ioi 0))
    {B : Matrix E E ℝ} (hB : B.PosSemidef) :
    TauCeti.IsSubmodular (matrixSpectralFun ϕ B) := by
  have := Fintype.ofFinite E
  have hshift_sub : ∀ t : ℝ, 0 < t →
      TauCeti.IsSubmodular (matrixSpectralFun (fun x ↦ ϕ (x + t)) B) := fun t ht ↦ by
    let ϕt : ℝ → ℝ := fun x ↦ ϕ (x + t)
    have hc1t : ContDiffOn ℝ 1 ϕt (Set.Ioi (-t)) := hc1.comp (contDiffOn_id.add contDiffOn_const)
      fun x hx ↦ Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hx])
    have hderivt : ∀ x ∈ Set.Ici (0 : ℝ), deriv ϕt x = deriv ϕ (x + t) := fun x hx ↦ by
      have hxt : x + t ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx])
      have hc : HasDerivAt ϕt (deriv ϕ (x + t) * 1) x :=
        ((hc1.differentiableOn (by simp)).differentiableAt
          (isOpen_Ioi.mem_nhds hxt)).hasDerivAt.comp x ((hasDerivAt_id x).add_const t)
      simpa using hc.deriv
    have hmonot : IsMatrixMonotoneOn (fun x ↦ -deriv ϕt x) (Set.Ici 0) := by
      rw [isMatrixMonotoneOn_def]; intro m A₁ A₂ hA₁ hA₂ hs₁ hs₂ h12
      have hAt : ∀ {M : Matrix (Fin m) (Fin m) ℝ}, M.IsHermitian → spectrum ℝ M ⊆ Set.Ici 0 →
          (t • (1 : Matrix (Fin m) (Fin m) ℝ) + M).PosDef := fun hM hsM ↦
        (Matrix.PosDef.one.smul ht).add_posSemidef (posSemidef_of_isSymm_spectrum_Ici hM hsM)
      have hA₁t := hAt hA₁ hs₁; have hA₂t := hAt hA₂ hs₂
      have hcfc_shift : ∀ {M : Matrix (Fin m) (Fin m) ℝ}, M.PosSemidef →
          cfc (fun x ↦ -deriv ϕt x) M =
            cfc (fun y ↦ -deriv ϕ y) (t • (1 : Matrix (Fin m) (Fin m) ℝ) + M) := fun {M} hM ↦ by
        rw [cfc_congr fun x hx ↦ by
            rw [hderivt x (spectrum_posSemidef_subset_Ici hM hx), add_comm x t],
          smul_one_add_eq_cfc t hM.isHermitian, ← cfc_comp (fun y ↦ -deriv ϕ y)
            (fun x ↦ t + x) M hM.isHermitian.isSelfAdjoint
            ((M.finite_real_spectrum.image _).continuousOn _)
            (M.finite_real_spectrum.continuousOn _)]; rfl
      rw [hcfc_shift (posSemidef_of_isSymm_spectrum_Ici hA₁ hs₁),
        hcfc_shift (posSemidef_of_isSymm_spectrum_Ici hA₂ hs₂)]
      exact (isMatrixMonotoneOn_def _ _ ▸ hmono) m _ _ hA₁t.isHermitian hA₂t.isHermitian
        (spectrum_posDef_subset_Ioi hA₁t) (spectrum_posDef_subset_Ioi hA₂t) (add_le_add_right h12 _)
    exact isSubmodular_matrixSpectralFun_of_contDiffOn_Ioi_neg ht hc1t hmonot hB
  have htend : ∀ S : Finset E, Tendsto (fun t : ℝ ↦ matrixSpectralFun (fun x ↦ ϕ (x + t)) B S)
      (𝓝[>] (0 : ℝ)) (𝓝 (matrixSpectralFun ϕ B S)) := fun S ↦ by
    have hBS := posSemidef_principalSubmatrix hB S; have hBSh := hBS.isHermitian
    simp_rw [matrixSpectralFun_def, hBSh.trace_cfc, RCLike.ofReal_real_eq_id, id_eq]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hi : hBSh.eigenvalues i ∈ Set.Ici (0 : ℝ) := hBS.eigenvalues_nonneg i
    have hcont₀ : ContinuousAt (fun t : ℝ ↦ hBSh.eigenvalues i + t) 0 := by fun_prop
    exact (hcont _ hi).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hcont₀.tendsto.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hi])⟩)
  rw [TauCeti.isSubmodular_def]; intro X Y
  refine le_of_tendsto_of_tendsto ((htend (X ∪ Y)).add (htend (X ∩ Y))) ((htend X).add (htend Y))
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hshift_sub t ht).apply X Y)

private lemma isSubmodular_matrixSpectralFun_of_fin {E : Type*} [Finite E] [DecidableEq E]
    {ϕ : ℝ → ℝ} (hsub : ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      B.PosSemidef → TauCeti.IsSubmodular (matrixSpectralFun ϕ B))
    {B : Matrix E E ℝ} (hB : B.PosSemidef) : TauCeti.IsSubmodular (matrixSpectralFun ϕ B) := by
  have := Fintype.ofFinite E
  let e : E ≃ Fin (Fintype.card E) := Fintype.equivFin E; let B' := B.reindex e e
  have hB' : B'.PosSemidef := by simpa [B', Matrix.reindex_apply] using hB.submatrix e.symm
  have hsub' := hsub (Fintype.card E) B' hB'
  have hcongr : ∀ S : Finset E,
      matrixSpectralFun ϕ B S = matrixSpectralFun ϕ B' (S.map e.toEmbedding) := fun S ↦ by
    rw [matrixSpectralFun_def, matrixSpectralFun_def]
    let eS : S ≃ (S.map e.toEmbedding : Finset (Fin (Fintype.card E))) :=
      { toFun := fun x ↦ ⟨e x.1, Finset.mem_map_of_mem e.toEmbedding x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx⟩
        left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _) }
    have hM₁ := (posSemidef_principalSubmatrix hB S).isHermitian
    have hM₂ := (posSemidef_principalSubmatrix hB' (S.map e.toEmbedding)).isHermitian
    have heq : (principalSubmatrix B' (S.map e.toEmbedding)).charpoly =
        Polynomial.X ^ 0 * (principalSubmatrix B S).charpoly := by
      rw [pow_zero, one_mul, show principalSubmatrix B' (S.map e.toEmbedding) =
          (principalSubmatrix B S).reindex eS eS from by
        ext i j; simp [B', principalSubmatrix_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, eS], Matrix.charpoly_reindex]
    rw [hM₁.trace_cfc, hM₂.trace_cfc]
    simpa using (hM₂.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hM₁ heq ϕ).symm
  rw [TauCeti.isSubmodular_def]; intro X Y
  rw [hcongr (X ∪ Y), hcongr (X ∩ Y), hcongr X, hcongr Y, Finset.map_union, Finset.map_inter]
  exact hsub'.apply (X.map e.toEmbedding) (Y.map e.toEmbedding)

/-- **Converse direction of `thm:matrix-spectral-submodular` (Lewin block-Gram proof)**: if `ϕ`
is `C¹` on `(0, ∞)` and `matrixSpectralFun ϕ B` is submodular for every positive semidefinite
matrix `B`, then `-deriv ϕ` is matrix monotone on `(0, ∞)`. -/
theorem isMatrixMonotoneOn_neg_deriv_of_isSubmodular_matrixSpectralFun {ϕ : ℝ → ℝ}
    (hc1 : ContDiffOn ℝ 1 ϕ (Set.Ioi 0))
    (hsub : ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      B.PosSemidef → TauCeti.IsSubmodular (matrixSpectralFun ϕ B)) :
    IsMatrixMonotoneOn (fun x ↦ -deriv ϕ x) (Set.Ioi 0) := by
  rw [isMatrixMonotoneOn_def]; intro m A B hA hB hsA hsB hAB
  have hAh : A.IsHermitian := hA; have hBh : B.IsHermitian := hB
  rw [cfc_neg, cfc_neg, neg_le_neg_iff, Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)).sub
    (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)), fun u ↦ ?_⟩
  simp only [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_nonneg]
  let S₁ := cfc Real.sqrt A; let S₂ := cfc Real.sqrt (B - A)
  have hsq : ∀ {M : Matrix (Fin m) (Fin m) ℝ}, M.PosSemidef →
      (cfc Real.sqrt M)ᵀ * cfc Real.sqrt M = M := fun {M} hM ↦ by
    have hs : (cfc Real.sqrt M).IsSymm := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
    have h := cfc_sqrt_mul_transpose_self hM; rw [hs.eq] at h ⊢; exact h
  have hS₁ : S₁ᵀ * S₁ = A := hsq (posDef_of_isSymm_spectrum_Ioi hA hsA).posSemidef
  have hS₂ : S₂ᵀ * S₂ = B - A := hsq (Matrix.le_iff.mp hAB)
  let E := Fin m ⊕ Fin m ⊕ Unit; let X : Finset E := Finset.univ.image Sum.inl
  let Z : Finset E := Finset.univ.image (fun i ↦ Sum.inr (Sum.inl i))
  let s : E := Sum.inr (Sum.inr ())
  have hsXZ : s ∉ X ∪ Z := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, s, X, Z]
    rintro (⟨_, ⟨⟩⟩ | ⟨_, h⟩); cases Sum.inr.inj h
  have hdisj : Disjoint X Z := Finset.disjoint_left.mpr <| by simp [X, Z]
  have hP_psd : (Matrix.vecMulVec u u).PosSemidef := by
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
  have hineq : ∀ ε : ℝ, 0 < ε →
      ε⁻¹ • ((cfc ϕ (B + ε • Matrix.vecMulVec u u)).trace - (cfc ϕ B).trace) ≤
        ε⁻¹ • ((cfc ϕ (A + ε • Matrix.vecMulVec u u)).trace - (cfc ϕ A).trace) := fun ε hε ↦ by
    let D : Matrix E (Fin m) ℝ := Matrix.of fun row j ↦ match row with
      | Sum.inl i => S₁ i j | Sum.inr (Sum.inl i) => S₂ i j
      | Sum.inr (Sum.inr ()) => Real.sqrt ε * u j
    let K := D * Dᵀ; have hK_psd : K.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose D
    have hKs : K.IsSymm := hK_psd.isHermitian; let ϕ0 : ℝ → ℝ := fun x ↦ ϕ x - ϕ 0
    have houter_sub : TauCeti.IsSubmodular (outerMatrixSpectralFun ϕ0 D) := by
      rw [show outerMatrixSpectralFun ϕ0 D =
          fun S : Finset E ↦ matrixSpectralFun ϕ K S + ∑ _ ∈ S, (-ϕ 0) from funext fun S ↦ by
        have hadd := matrixSpectralFun_add_const ϕ (-ϕ 0) hKs S
        rw [show (fun x ↦ ϕ x + (-ϕ 0)) = ϕ0 from funext fun x ↦ (sub_eq_add_neg _ _).symm]
          at hadd
        exact (outerMatrixSpectralFun_eq_matrixSpectralFun (sub_self (ϕ 0)) D S).trans <| by
          simpa only [K, Finset.sum_const, nsmul_eq_mul] using hadd]
      exact (isSubmodular_matrixSpectralFun_of_fin hsub hK_psd).add
        (TauCeti.isSubmodular_finsetSum (fun _ ↦ -ϕ 0))
    have hGX : outerGram D X = A := by
      rw [outerGram_eq_sum_vecMulVec, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
      ext i j; simpa only [Matrix.sum_apply, Matrix.vecMulVec_apply, D, Matrix.of_apply,
        Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hS₁ i) j
    have hGZ : outerGram D Z = B - A := by
      rw [outerGram_eq_sum_vecMulVec,
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))]
      ext i j; simpa only [Matrix.sum_apply, Matrix.vecMulVec_apply, D, Matrix.of_apply,
        Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hS₂ i) j
    have hGXZ : outerGram D (X ∪ Z) = B := by
      rw [outerGram_eq_sum_vecMulVec, Finset.sum_union hdisj, ← outerGram_eq_sum_vecMulVec,
        ← outerGram_eq_sum_vecMulVec, hGX, hGZ, add_sub_cancel]
    have hGs : Matrix.vecMulVec (D s) (D s) = ε • Matrix.vecMulVec u u := by
      ext i j; simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, D, s,
        Matrix.of_apply]
      rw [show Real.sqrt ε * u i * (Real.sqrt ε * u j) = Real.sqrt ε * Real.sqrt ε * (u i * u j)
        by ring, Real.mul_self_sqrt hε.le]
    have hmr := houter_sub.marginalReturn_le_of_subset Finset.subset_union_left hsXZ
    simp only [marginalReturn_def, outerMatrixSpectralFun_def, outerGram_insert D hsXZ,
      outerGram_insert D (fun h ↦ hsXZ (Finset.subset_union_left h)), hGXZ, hGX, hGs, ϕ0,
      trace_cfc_sub_const_diff ϕ (ϕ 0) hBh (isHermitian_add_smul_real hBh hP_psd.isHermitian ε),
      trace_cfc_sub_const_diff ϕ (ϕ 0) hAh (isHermitian_add_smul_real hAh hP_psd.isHermitian ε)]
      at hmr
    exact smul_le_smul_of_nonneg_left hmr (inv_nonneg.mpr hε.le)
  let P₀ := Matrix.vecMulVec u u
  let Psa : selfAdjoint (Matrix (Fin m) (Fin m) ℝ) := ⟨P₀, hP_psd.isHermitian.isSelfAdjoint⟩
  have hlim : ∀ {M : Matrix (Fin m) (Fin m) ℝ}, M.IsHermitian → spectrum ℝ M ⊆ Set.Ioi 0 →
      Tendsto (fun ε : ℝ ↦ ε⁻¹ • ((cfc ϕ (M + ε • P₀)).trace - (cfc ϕ M).trace))
        (𝓝[>] 0) (𝓝 (u ⬝ᵥ (cfc (deriv ϕ) M *ᵥ u))) := fun {M} hMh hsM ↦ by
    have hd := hasDerivAt_trace_cfc_add_smul isOpen_Ioi (convex_Ioi 0) hc1
      ⟨M, hMh.isSelfAdjoint⟩ Psa 0 (by simpa using hsM)
    rw [trace_mul_vecMulVec (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))] at hd
    simpa [Psa, P₀] using hd.tendsto_slope_zero_right
  exact le_of_tendsto_of_tendsto (hlim hBh hsB) (hlim hAh hsA)
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hineq ε hε)

/-- **Full characterization (`thm:matrix-spectral-submodular`, L802–812)**: for `ϕ` continuous on
`[0, ∞)` and `C¹` on `(0, ∞)`, `matrixSpectralFun ϕ B` is submodular for all PSD matrices `B` if
and only if `-deriv ϕ` is matrix monotone on `(0, ∞)`. -/
theorem matrix_spectral_submodular_iff {ϕ : ℝ → ℝ}
    (hcont : ContinuousOn ϕ (Set.Ici 0)) (hc1 : ContDiffOn ℝ 1 ϕ (Set.Ioi 0)) :
    (∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      B.PosSemidef → TauCeti.IsSubmodular (matrixSpectralFun ϕ B)) ↔
      IsMatrixMonotoneOn (fun x ↦ -deriv ϕ x) (Set.Ioi 0) :=
  ⟨fun h ↦ isMatrixMonotoneOn_neg_deriv_of_isSubmodular_matrixSpectralFun hc1 h,
    fun h _ _ hB ↦ isSubmodular_matrixSpectralFun hcont hc1 h hB⟩

end SpectralSubmodularity

/-! ### Analytical Families (`thm:simple-analytical-matrix-monotone-functions`) & L805–807 Note -/

section AnalyticalFamilies

private lemma isMatrixMonotoneOn_congr {ψ₁ ψ₂ : ℝ → ℝ} {s : Set ℝ}
    (h : ∀ x ∈ s, ψ₁ x = ψ₂ x) (hmono : IsMatrixMonotoneOn ψ₁ s) : IsMatrixMonotoneOn ψ₂ s := by
  rw [isMatrixMonotoneOn_def] at hmono ⊢; intro m A B hA hB hsA hsB hAB
  rw [cfc_congr fun x hx ↦ (h x (hsA hx)).symm, cfc_congr fun x hx ↦ (h x (hsB hx)).symm]
  exact hmono m A B hA hB hsA hsB hAB

private lemma isMatrixMonotoneOn_const {c : ℝ} {s : Set ℝ} : IsMatrixMonotoneOn (fun _ ↦ c) s := by
  rw [isMatrixMonotoneOn_def]; intro m A B hA hB _ _ _
  have hAh : A.IsHermitian := hA; have hBh : B.IsHermitian := hB
  rw [cfc_const c A hAh.isSelfAdjoint, cfc_const c B hBh.isSelfAdjoint]

private lemma IsMatrixMonotoneOn.add {ψ₁ ψ₂ : ℝ → ℝ} {s : Set ℝ}
    (h₁ : IsMatrixMonotoneOn ψ₁ s) (h₂ : IsMatrixMonotoneOn ψ₂ s) :
    IsMatrixMonotoneOn (fun x ↦ ψ₁ x + ψ₂ x) s := by
  rw [isMatrixMonotoneOn_def] at h₁ h₂ ⊢; intro m A B hA hB hsA hsB hAB
  rw [cfc_add A _ _ (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    cfc_add B _ _ (B.finite_real_spectrum.continuousOn _)
      (B.finite_real_spectrum.continuousOn _)]
  exact add_le_add (h₁ m A B hA hB hsA hsB hAB) (h₂ m A B hA hB hsA hsB hAB)

private lemma isMatrixMonotoneOn_const_mul {c : ℝ} (hc : 0 ≤ c) {ψ : ℝ → ℝ} {s : Set ℝ}
    (h : IsMatrixMonotoneOn ψ s) : IsMatrixMonotoneOn (fun x ↦ c * ψ x) s := by
  rw [isMatrixMonotoneOn_def] at h ⊢; intro m A B hA hB hsA hsB hAB
  rw [cfc_const_mul c _ A (A.finite_real_spectrum.continuousOn _),
    cfc_const_mul c _ B (B.finite_real_spectrum.continuousOn _)]
  exact smul_le_smul_of_nonneg_left (h m A B hA hB hsA hsB hAB) hc

private lemma xi1_eq (t : ℝ) : xi1 t = fun x ↦ -((t + x) * Real.log (t + x)) :=
  funext (xi1_apply t)
private lemma xi2_eq (t : ℝ) : xi2 t = fun x ↦ Real.log (t + x) := funext (xi2_apply t)
private lemma xi3_eq (η : ℝ) : xi3 η = fun x ↦ x ^ η := funext (xi3_apply η)
private lemma xi4_eq (η : ℝ) : xi4 η = fun x ↦ -(x ^ η) := funext (xi4_apply η)

private lemma hasDerivAt_xi1 {t x : ℝ} (htx : 0 < t + x) :
    HasDerivAt (xi1 t) (-(Real.log (t + x) + 1)) x := by
  rw [xi1_eq]; have h1 : HasDerivAt (fun y ↦ t + y) 1 x := (hasDerivAt_id x).const_add t
  have hm := h1.mul (h1.log htx.ne'); rw [one_mul, mul_div_cancel₀ _ htx.ne'] at hm; exact hm.neg

private lemma hasDerivAt_xi2 {t x : ℝ} (htx : 0 < t + x) : HasDerivAt (xi2 t) (t + x)⁻¹ x := by
  rw [xi2_eq]; simpa [one_div] using ((hasDerivAt_id x).const_add t).log htx.ne'

private lemma hasDerivAt_xi3 {η x : ℝ} (hx : 0 < x) : HasDerivAt (xi3 η) (η * x ^ (η - 1)) x := by
  rw [xi3_eq]; exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')

private lemma hasDerivAt_xi4 {η x : ℝ} (hx : 0 < x) :
    HasDerivAt (xi4 η) (-(η * x ^ (η - 1))) x := by
  rw [xi4_eq]; exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).neg

private lemma posDef_smul_one_add_of_spectrum {m : ℕ} {t : ℝ} {s : Set ℝ}
    (hs : ∀ x ∈ s, 0 < t + x) {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) (hsA : spectrum ℝ A ⊆ s) : (t • (1 : Matrix (Fin m) (Fin m) ℝ) + A).PosDef := by
  have hAh : A.IsHermitian := hA
  refine posDef_of_isSymm_spectrum_Ioi
    (Matrix.IsSymm.add (by simp [Matrix.IsSymm, Matrix.transpose_smul]) hA) ?_
  rw [smul_one_add_eq_cfc t hAh, cfc_map_spectrum (fun x : ℝ ↦ t + x) A hAh.isSelfAdjoint
    (A.finite_real_spectrum.continuousOn _)]
  rintro _ ⟨x, hx, rfl⟩; exact hs x (hsA hx)

private lemma isMatrixMonotoneOn_neg_deriv_xi1_aux {t : ℝ} {s : Set ℝ} (hs : ∀ x ∈ s, 0 < t + x) :
    IsMatrixMonotoneOn (fun x ↦ -deriv (xi1 t) x) s := by
  rw [isMatrixMonotoneOn_def]; intro m A B hA hB hsA hsB hAB
  have hlog := Matrix.cfc_log_le_cfc_log_of_le (posDef_smul_one_add_of_spectrum hs hA hsA)
    (add_le_add_right hAB _)
  have hcfc_eq : ∀ {M : Matrix (Fin m) (Fin m) ℝ}, M.IsSymm → spectrum ℝ M ⊆ s →
      cfc (fun x ↦ -deriv (xi1 t) x) M =
        cfc Real.log (t • (1 : Matrix (Fin m) (Fin m) ℝ) + M) + 1 := fun {M} hM hsM ↦ by
    have hMh : M.IsHermitian := hM
    rw [cfc_congr (g := fun x ↦ Real.log (t + x) + 1) fun x hx ↦ by
        rw [(hasDerivAt_xi1 (hs x (hsM hx))).deriv]; ring,
      cfc_add M _ _ (M.finite_real_spectrum.continuousOn _) (M.finite_real_spectrum.continuousOn _),
      cfc_const (1 : ℝ) M, map_one, smul_one_add_eq_cfc t hMh,
      ← cfc_comp Real.log (fun x ↦ t + x) M hMh.isSelfAdjoint
        ((M.finite_real_spectrum.image _).continuousOn _) (M.finite_real_spectrum.continuousOn _)]
    rfl
  rw [hcfc_eq hA hsA, hcfc_eq hB hsB]; exact add_le_add_left hlog 1

/-- **`ξ₁` has matrix monotone negative derivative on `(0, ∞)`** for every `t ≥ 0`
(`\label{thm:simple-analytical-matrix-monotone-functions}`, L830). -/
theorem isMatrixMonotoneOn_neg_deriv_xi1 {t : ℝ} (ht : 0 ≤ t) :
    IsMatrixMonotoneOn (fun x ↦ -deriv (xi1 t) x) (Set.Ioi 0) :=
  isMatrixMonotoneOn_neg_deriv_xi1_aux fun _ hx ↦ by linarith [Set.mem_Ioi.mp hx]

/-- **`ξ₁` has matrix monotone negative derivative on `[0, ∞)`** for every `t > 0`. -/
theorem isMatrixMonotoneOn_neg_deriv_xi1_Ici {t : ℝ} (ht : 0 < t) :
    IsMatrixMonotoneOn (fun x ↦ -deriv (xi1 t) x) (Set.Ici 0) :=
  isMatrixMonotoneOn_neg_deriv_xi1_aux fun _ hx ↦ by linarith [Set.mem_Ici.mp hx]

private lemma isMatrixMonotoneOn_neg_deriv_xi2_aux {t : ℝ} {s : Set ℝ} (hs : ∀ x ∈ s, 0 < t + x) :
    IsMatrixMonotoneOn (fun x ↦ -deriv (xi2 t) x) s := by
  rw [isMatrixMonotoneOn_def]; intro m A B hA hB hsA hsB hAB
  have hinv := (posDef_smul_one_add_of_spectrum hs hA hsA).inv_le_inv (add_le_add_right hAB _)
  have hcfc_eq : ∀ {M : Matrix (Fin m) (Fin m) ℝ}, M.IsSymm → spectrum ℝ M ⊆ s →
      cfc (fun x ↦ -deriv (xi2 t) x) M =
        -(t • (1 : Matrix (Fin m) (Fin m) ℝ) + M)⁻¹ := fun {M} hM hsM ↦ by
    have hMh : M.IsHermitian := hM
    rw [cfc_congr (g := fun x ↦ -(t + x)⁻¹) fun x hx ↦ by
        rw [(hasDerivAt_xi2 (hs x (hsM hx))).deriv], cfc_neg, smul_one_add_eq_cfc t hMh]
    exact congrArg Neg.neg (cfc_inv_of_spectrum_ne_zero hMh fun x hx ↦ (hs x (hsM hx)).ne').symm
  rw [hcfc_eq hA hsA, hcfc_eq hB hsB]; exact neg_le_neg hinv

/-- **`ξ₂` has matrix monotone negative derivative on `(0, ∞)`** for every `t ≥ 0`
(`\label{thm:simple-analytical-matrix-monotone-functions}`, L831). -/
theorem isMatrixMonotoneOn_neg_deriv_xi2 {t : ℝ} (ht : 0 ≤ t) :
    IsMatrixMonotoneOn (fun x ↦ -deriv (xi2 t) x) (Set.Ioi 0) :=
  isMatrixMonotoneOn_neg_deriv_xi2_aux fun _ hx ↦ by linarith [Set.mem_Ioi.mp hx]

/-- **`ξ₂` has matrix monotone negative derivative on `[0, ∞)`** for every `t > 0`. -/
theorem isMatrixMonotoneOn_neg_deriv_xi2_Ici {t : ℝ} (ht : 0 < t) :
    IsMatrixMonotoneOn (fun x ↦ -deriv (xi2 t) x) (Set.Ici 0) :=
  isMatrixMonotoneOn_neg_deriv_xi2_aux fun _ hx ↦ by linarith [Set.mem_Ici.mp hx]

/-- **`ξ₃` has matrix monotone negative derivative on `(0, ∞)`** for `0 < η ≤ 1`
(`\label{thm:simple-analytical-matrix-monotone-functions}`, L832). -/
theorem isMatrixMonotoneOn_neg_deriv_xi3 {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    IsMatrixMonotoneOn (fun x ↦ -deriv (xi3 η) x) (Set.Ioi 0) := by
  rw [isMatrixMonotoneOn_def]; intro m A B hA hB hsA hsB hAB
  have hAp := posDef_of_isSymm_spectrum_Ioi hA hsA; have hBp := posDef_of_isSymm_spectrum_Ioi hB hsB
  have hp : η - 1 ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
  have hpow := Matrix.PosDef.rpow_le_rpow_of_mem_Icc_neg_one_zero hp hAp hAB
  have hcfc : ∀ {M : Matrix (Fin m) (Fin m) ℝ}, M.PosSemidef → spectrum ℝ M ⊆ Set.Ioi 0 →
      cfc (fun x ↦ -deriv (xi3 η) x) M = -(η • (M ^ (η - 1))) := fun {M} hM hsM ↦ by
    rw [cfc_congr (g := fun x ↦ -(η * x ^ (η - 1))) fun x hx ↦ by
        rw [(hasDerivAt_xi3 (Set.mem_Ioi.mp (hsM hx))).deriv],
      cfc_neg, cfc_const_mul η _ M (M.finite_real_spectrum.continuousOn _),
      CFC.rpow_eq_cfc_real hM.nonneg]
  rw [hcfc hAp.posSemidef hsA, hcfc hBp.posSemidef hsB]
  exact neg_le_neg (smul_le_smul_of_nonneg_left hpow hη0.le)

/-- **`ξ₃` at `η = 1` has matrix monotone negative derivative on `[0, ∞)`**. -/
theorem isMatrixMonotoneOn_neg_deriv_xi3_one_Ici :
    IsMatrixMonotoneOn (fun x ↦ -deriv (xi3 1) x) (Set.Ici 0) := by
  simpa [show xi3 1 = id from funext fun _ ↦ by simp] using
    (isMatrixMonotoneOn_const (c := (-1 : ℝ)) (s := Set.Ici 0))

/-- **`ξ₄` has matrix monotone negative derivative on `(0, ∞)`** for `1 ≤ η ≤ 2`
(`\label{thm:simple-analytical-matrix-monotone-functions}`, L833). -/
theorem isMatrixMonotoneOn_neg_deriv_xi4 {η : ℝ} (hη1 : 1 ≤ η) (hη2 : η ≤ 2) :
    IsMatrixMonotoneOn (fun x ↦ -deriv (xi4 η) x) (Set.Ioi 0) := by
  rw [isMatrixMonotoneOn_def]; intro m A B hA hB hsA hsB hAB
  have hAp := (posDef_of_isSymm_spectrum_Ioi hA hsA).posSemidef
  have hBp := (posDef_of_isSymm_spectrum_Ioi hB hsB).posSemidef
  have hq : η - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hpow := posSemidef_rpow_le_rpow_of_mem_Icc_zero_one hq hAp hAB
  have hcfc : ∀ {M : Matrix (Fin m) (Fin m) ℝ}, M.PosSemidef → spectrum ℝ M ⊆ Set.Ioi 0 →
      cfc (fun x ↦ -deriv (xi4 η) x) M = η • (M ^ (η - 1)) := fun {M} hM hsM ↦ by
    rw [cfc_congr (g := fun x ↦ η * x ^ (η - 1)) fun x hx ↦ by
        rw [(hasDerivAt_xi4 (Set.mem_Ioi.mp (hsM hx))).deriv]; ring,
      cfc_const_mul η _ M (M.finite_real_spectrum.continuousOn _),
      CFC.rpow_eq_cfc_real hM.nonneg]
  rw [hcfc hAp hsA, hcfc hBp hsB]; exact smul_le_smul_of_nonneg_left hpow (by linarith)

/-- **`ξ₄` at `η = 1` has matrix monotone negative derivative on `[0, ∞)`**. -/
theorem isMatrixMonotoneOn_neg_deriv_xi4_one_Ici :
    IsMatrixMonotoneOn (fun x ↦ -deriv (xi4 1) x) (Set.Ici 0) := by
  simpa [show xi4 1 = fun y : ℝ ↦ -y from funext fun _ ↦ by simp] using
    (isMatrixMonotoneOn_const (c := (1 : ℝ)) (s := Set.Ici 0))

/-- **Non-negative weighted affine combinations
(`\label{thm:simple-analytical-matrix-monotone-functions}`, L838–842)**: any
`w₀ + w₁ ξ₁ + w₂ ξ₂ + w₃ ξ₃ + w₄ ξ₄` with `w₁, w₂, w₃, w₄ ≥ 0`, `t₁, t₂ ≥ 0`, `0 < η₃ ≤ 1`, and
`1 ≤ η₄ ≤ 2` has matrix monotone negative derivative on `(0, ∞)` (for arbitrary `w₀ : ℝ`). -/
theorem isMatrixMonotoneOn_neg_deriv_affineComb (w₀ : ℝ) {w₁ w₂ w₃ w₄ t₁ t₂ η₃ η₄ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hη₃₀ : 0 < η₃) (hη₃₁ : η₃ ≤ 1)
    (hη₄₁ : 1 ≤ η₄) (hη₄₂ : η₄ ≤ 2) :
    IsMatrixMonotoneOn (fun x ↦ -deriv (fun y ↦
        w₀ + w₁ * xi1 t₁ y + w₂ * xi2 t₂ y + w₃ * xi3 η₃ y + w₄ * xi4 η₄ y) x)
      (Set.Ioi 0) := by
  have h1 := isMatrixMonotoneOn_const_mul hw₁ (isMatrixMonotoneOn_neg_deriv_xi1 ht₁)
  have h2 := isMatrixMonotoneOn_const_mul hw₂ (isMatrixMonotoneOn_neg_deriv_xi2 ht₂)
  have h3 := isMatrixMonotoneOn_const_mul hw₃ (isMatrixMonotoneOn_neg_deriv_xi3 hη₃₀ hη₃₁)
  have h4 := isMatrixMonotoneOn_const_mul hw₄ (isMatrixMonotoneOn_neg_deriv_xi4 hη₄₁ hη₄₂)
  refine isMatrixMonotoneOn_congr (fun x hx ↦ ?_) (((h1.add h2).add h3).add h4)
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hd : HasDerivAt (fun y ↦ w₀ + w₁ * xi1 t₁ y + w₂ * xi2 t₂ y + w₃ * xi3 η₃ y +
      w₄ * xi4 η₄ y) (w₁ * deriv (xi1 t₁) x + w₂ * deriv (xi2 t₂) x + w₃ * deriv (xi3 η₃) x +
      w₄ * deriv (xi4 η₄) x) x := by
    convert ((((hasDerivAt_const x w₀).add
      ((hasDerivAt_xi1 (t := t₁) (by linarith)).differentiableAt.hasDerivAt.const_mul w₁)).add
      ((hasDerivAt_xi2 (t := t₂) (by linarith)).differentiableAt.hasDerivAt.const_mul w₂)).add
      ((hasDerivAt_xi3 (η := η₃) hx0).differentiableAt.hasDerivAt.const_mul w₃)).add
      ((hasDerivAt_xi4 (η := η₄) hx0).differentiableAt.hasDerivAt.const_mul w₄) using 1
    ring
  rw [hd.deriv]; ring

private lemma contDiffOn_xi1_Ioi {t : ℝ} (ht : 0 ≤ t) : ContDiffOn ℝ 1 (xi1 t) (Set.Ioi 0) := by
  rw [xi1_eq]
  exact ((contDiffOn_const.add contDiffOn_id).mul ((Real.contDiffOn_log (n := 1)).comp
    (contDiffOn_const.add contDiffOn_id) fun y hy ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, id_eq]
      linarith [Set.mem_Ioi.mp hy, ht])).neg

private lemma continuousOn_xi1_Ici (t : ℝ) : ContinuousOn (xi1 t) (Set.Ici 0) := by
  rw [show xi1 t = fun x ↦ Real.negMulLog (t + x) from funext fun x ↦ by simp [Real.negMulLog_def]]
  exact Real.continuous_negMulLog.continuousOn.comp (continuousOn_const.add continuousOn_id)
    fun _ _ ↦ Set.mem_univ _

private lemma contDiffOn_xi2_Ioi {t : ℝ} (ht : 0 ≤ t) : ContDiffOn ℝ 1 (xi2 t) (Set.Ioi 0) := by
  rw [xi2_eq]
  exact (Real.contDiffOn_log (n := 1)).comp (contDiffOn_const.add contDiffOn_id) fun y hy ↦ by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [Set.mem_Ioi.mp hy, ht]

private lemma contDiffOn_xi2_Ici {t : ℝ} (ht : 0 < t) : ContDiffOn ℝ 1 (xi2 t) (Set.Ici 0) := by
  rw [xi2_eq]
  exact (Real.contDiffOn_log (n := 1)).comp (contDiffOn_const.add contDiffOn_id) fun y hy ↦ by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [Set.mem_Ici.mp hy]

private lemma contDiffOn_xi3_Ioi (η : ℝ) : ContDiffOn ℝ 1 (xi3 η) (Set.Ioi 0) := by
  rw [xi3_eq]
  exact fun _ hx ↦ (Real.contDiffAt_rpow_const (Or.inl (Set.mem_Ioi.mp hx).ne')).contDiffWithinAt

private lemma continuousOn_xi3_Ici {η : ℝ} (hη : 0 < η) : ContinuousOn (xi3 η) (Set.Ici 0) := by
  rw [xi3_eq]; exact (continuous_id.rpow_const fun _ ↦ Or.inr hη.le).continuousOn

/-- **Literal-statement disproof (`neurips_2026_flat.tex` L805–807, `arXiv:2605.29448v2`)**:
the paper's gloss `0 ⪯ -ϕ'(A) ⪯ -ϕ'(B)` is false even for `ϕ = xi2 1` (`log(1 + x)`), whose
negative derivative is matrix monotone on `[0, ∞)` and whose spectral function is submodular for
every PSD matrix, yet `-deriv (xi2 1) 1 = -1/2 < 0` on `1 : Matrix (Fin 1) (Fin 1) ℝ`. -/
theorem matrixSpectralSubmodular_literal_disproof :
    ∃ ϕ : ℝ → ℝ, ContDiffOn ℝ 1 ϕ (Set.Ici 0) ∧
      IsMatrixMonotoneOn (fun x ↦ -deriv ϕ x) (Set.Ici 0) ∧
      (∀ (E : Type) [Fintype E] [DecidableEq E] (B : Matrix E E ℝ),
        B.PosSemidef → TauCeti.IsSubmodular (matrixSpectralFun ϕ B)) ∧
      ¬ (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
        A.PosSemidef → 0 ≤ cfc (fun x ↦ -deriv ϕ x) A) := by
  refine ⟨xi2 1, contDiffOn_xi2_Ici zero_lt_one, isMatrixMonotoneOn_neg_deriv_xi2_Ici zero_lt_one,
    fun E _ _ B hB ↦ isSubmodular_matrixSpectralFun (contDiffOn_xi2_Ici zero_lt_one).continuousOn
      (contDiffOn_xi2_Ioi zero_le_one) (isMatrixMonotoneOn_neg_deriv_xi2 zero_le_one) hB, ?_⟩
  intro hnonneg
  have h1 := hnonneg 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosSemidef.one
  have hcfc : cfc (fun x ↦ -deriv (xi2 1) x) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (-deriv (xi2 1) 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [← map_one (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ)), cfc_algebraMap,
      Algebra.algebraMap_eq_smul_one, map_one]
  rw [hcfc, show -deriv (xi2 1) 1 = -(1 / 2 : ℝ) by
      rw [(hasDerivAt_xi2 (by norm_num : (0 : ℝ) < 1 + 1)).deriv]; norm_num,
    Matrix.nonneg_iff_posSemidef] at h1
  have hdiag := h1.diag_nonneg (i := 0)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag; linarith

/-- Submodularity of `matrixSpectralFun (xi1 t) B` for all `t ≥ 0` and PSD `B`. -/
theorem isSubmodular_matrixSpectralFun_xi1 {E : Type*} [Finite E] [DecidableEq E]
    {t : ℝ} (ht : 0 ≤ t) {B : Matrix E E ℝ} (hB : B.PosSemidef) :
    TauCeti.IsSubmodular (matrixSpectralFun (xi1 t) B) :=
  isSubmodular_matrixSpectralFun (continuousOn_xi1_Ici t) (contDiffOn_xi1_Ioi ht)
    (isMatrixMonotoneOn_neg_deriv_xi1 ht) hB

/-- Submodularity of `matrixSpectralFun (xi2 t) B` for all `t > 0` and PSD `B`. -/
theorem isSubmodular_matrixSpectralFun_xi2 {E : Type*} [Finite E] [DecidableEq E]
    {t : ℝ} (ht : 0 < t) {B : Matrix E E ℝ} (hB : B.PosSemidef) :
    TauCeti.IsSubmodular (matrixSpectralFun (xi2 t) B) :=
  isSubmodular_matrixSpectralFun (contDiffOn_xi2_Ici ht).continuousOn (contDiffOn_xi2_Ioi ht.le)
    (isMatrixMonotoneOn_neg_deriv_xi2 ht.le) hB

/-- For positive definite `B`, `matrixSpectralFun (xi2 0) B X` equals `log det (B_X)`. -/
theorem matrixSpectralFun_xi2_zero_eq_log_det {E : Type*} [DecidableEq E]
    {B : Matrix E E ℝ} (hB : B.PosDef) (X : Finset E) :
    matrixSpectralFun (xi2 0) B X = Real.log (principalSubmatrix B X).det := by
  have hBX := posDef_principalSubmatrix hB X; have hBXh := hBX.isHermitian
  rw [matrixSpectralFun_def, hBXh.trace_cfc, hBXh.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  simpa [xi2_apply] using (Real.log_prod fun i _ ↦ (hBX.eigenvalues_pos i).ne').symm

/-- **Schur complement / Fischer determinant inequality (`X ∩ Y = ∅`)**: for disjoint `X, Y` in
a positive definite matrix `B`, `det B_{X ∪ Y} ≤ det B_X * det B_Y`. -/
theorem det_principalSubmatrix_union_le_mul_of_disjoint {E : Type*} [DecidableEq E]
    {B : Matrix E E ℝ} (hB : B.PosDef) {X Y : Finset E} (hXY : Disjoint X Y) :
    (principalSubmatrix B (X ∪ Y)).det ≤
      (principalSubmatrix B X).det * (principalSubmatrix B Y).det := by
  let e : (X ∪ Y : Finset E) ≃ X ⊕ Y :=
    { toFun := fun z ↦ if hz : z.1 ∈ X then Sum.inl ⟨z.1, hz⟩
        else Sum.inr ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hz⟩
      invFun := Sum.elim (fun x ↦ ⟨x.1, Finset.mem_union_left Y x.2⟩)
        (fun y ↦ ⟨y.1, Finset.mem_union_right X y.2⟩)
      left_inv := fun z ↦ by by_cases hz : z.1 ∈ X <;> simp [hz]
      right_inv := fun z ↦ match z with
        | Sum.inl x => by simp [x.2]
        | Sum.inr y => by simp [Finset.disjoint_right.mp hXY y.2] }
  let M := (principalSubmatrix B (X ∪ Y)).reindex e e
  let A₁₁ := principalSubmatrix B X; let A₂₂ := principalSubmatrix B Y
  let A₁₂ : Matrix X Y ℝ := Matrix.of fun i j ↦ B i.1 j.1
  have hM_eq : M = Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ A₂₂ := by
    ext (i | i) (j | j) <;>
      simp [M, A₁₁, A₁₂, A₂₂, Matrix.reindex_apply, principalSubmatrix_apply, e]
    simpa only [star_trivial] using hB.isHermitian.apply j.1 i.1
  have hM_pd : M.PosDef := by simpa [M, Matrix.reindex_apply] using
    (posDef_principalSubmatrix hB (X ∪ Y)).submatrix e.symm.injective
  have hA₁₁_pd := posDef_principalSubmatrix hB X; have hA₂₂_pd := posDef_principalSubmatrix hB Y
  let _ : Invertible A₁₁ := hA₁₁_pd.isUnit.invertible
  have hschur_psd : (A₂₂ - A₁₂ᵀ * A₁₁⁻¹ * A₁₂).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.fromBlocks₁₁ A₁₂ A₂₂ hA₁₁_pd).mp (hM_eq ▸ hM_pd.posSemidef)
  have hschur_pd : (A₂₂ - A₁₂ᵀ * A₁₁⁻¹ * A₁₂).PosDef := by
    rw [hschur_psd.posDef_iff_det_ne_zero]; have hdet := hM_pd.det_pos
    rw [hM_eq, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv] at hdet
    exact fun hd0 ↦ by rw [hd0, mul_zero] at hdet; exact lt_irrefl 0 hdet
  have hle : A₂₂ - A₁₂ᵀ * A₁₁⁻¹ * A₁₂ ≤ A₂₂ := by
    rw [Matrix.le_iff, sub_sub_cancel]; simpa [conjTranspose_eq_transpose_of_trivial] using
      hA₁₁_pd.inv.posSemidef.conjTranspose_mul_mul_same A₁₂
  have hlog_det : ∀ {N : Matrix Y Y ℝ} (hN : N.PosDef), Real.log N.det = (cfc Real.log N).trace :=
    fun {N} hN ↦ by
      rw [hN.isHermitian.det_eq_prod_eigenvalues, hN.isHermitian.trace_cfc]
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using
        Real.log_prod fun i _ ↦ (hN.eigenvalues_pos i).ne'
  have hdet_le : (A₂₂ - A₁₂ᵀ * A₁₁⁻¹ * A₁₂).det ≤ A₂₂.det := by
    refine (Real.log_le_log_iff hschur_pd.det_pos hA₂₂_pd.det_pos).mp ?_
    rw [hlog_det hschur_pd, hlog_det hA₂₂_pd, ← sub_nonneg, ← Matrix.trace_sub]
    exact (Matrix.le_iff.mp (Matrix.cfc_log_le_cfc_log_of_le hschur_pd hle)).trace_nonneg
  rw [← (by simp [M] : M.det = (principalSubmatrix B (X ∪ Y)).det),
    hM_eq, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  exact mul_le_mul_of_nonneg_left hdet_le hA₁₁_pd.det_pos.le

/-- **Submodularity of `log det(B_X)` (`ξ₂` at `t = 0`)** for every positive definite matrix `B`. -/
theorem isSubmodular_matrixSpectralFun_xi2_zero {E : Type*} [Finite E] [DecidableEq E]
    {B : Matrix E E ℝ} (hB : B.PosDef) :
    TauCeti.IsSubmodular (matrixSpectralFun (xi2 0) B) := by
  have htend : ∀ S : Finset E, Tendsto (fun t : ℝ ↦ matrixSpectralFun (xi2 t) B S)
      (𝓝[>] (0 : ℝ)) (𝓝 (matrixSpectralFun (xi2 0) B S)) := fun S ↦ by
    have hBS := posDef_principalSubmatrix hB S; have hBSh := hBS.isHermitian
    simp_rw [matrixSpectralFun_def, hBSh.trace_cfc, RCLike.ofReal_real_eq_id, id_eq]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hcont : ContinuousAt (fun t : ℝ ↦ Real.log (t + hBSh.eigenvalues i)) 0 :=
      (Real.continuousAt_log (by linarith [hBS.eigenvalues_pos i])).comp
        (continuous_id.add continuous_const).continuousAt
    simpa [xi2_apply] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [TauCeti.isSubmodular_def]; intro X Y
  refine le_of_tendsto_of_tendsto ((htend (X ∪ Y)).add (htend (X ∩ Y))) ((htend X).add (htend Y))
    (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact (isSubmodular_matrixSpectralFun_xi2 ht hB.posSemidef).apply X Y)

/-- Submodularity of `matrixSpectralFun (xi3 η) B` for `0 < η ≤ 1` and PSD `B`. -/
theorem isSubmodular_matrixSpectralFun_xi3 {E : Type*} [Finite E] [DecidableEq E]
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {B : Matrix E E ℝ} (hB : B.PosSemidef) :
    TauCeti.IsSubmodular (matrixSpectralFun (xi3 η) B) :=
  isSubmodular_matrixSpectralFun (continuousOn_xi3_Ici hη0) (contDiffOn_xi3_Ioi η)
    (isMatrixMonotoneOn_neg_deriv_xi3 hη0 hη1) hB

/-- Submodularity of `matrixSpectralFun (xi4 η) B` for `1 ≤ η ≤ 2` and PSD `B`. -/
theorem isSubmodular_matrixSpectralFun_xi4 {E : Type*} [Finite E] [DecidableEq E]
    {η : ℝ} (hη1 : 1 ≤ η) (hη2 : η ≤ 2) {B : Matrix E E ℝ} (hB : B.PosSemidef) :
    TauCeti.IsSubmodular (matrixSpectralFun (xi4 η) B) :=
  isSubmodular_matrixSpectralFun
    (xi4_eq η ▸ (xi3_eq η ▸ continuousOn_xi3_Ici (by linarith)).neg)
    (xi4_eq η ▸ (xi3_eq η ▸ contDiffOn_xi3_Ioi η).neg)
    (isMatrixMonotoneOn_neg_deriv_xi4 hη1 hη2) hB

/-- Submodularity of `matrixSpectralFun` for any non-negative weighted affine combination
`w₀ + w₁ ξ₁ + w₂ ξ₂ + w₃ ξ₃ + w₄ ξ₄` with `t₁ ≥ 0`, `t₂ > 0`, `0 < η₃ ≤ 1`, `1 ≤ η₄ ≤ 2`,
and PSD `B`. -/
theorem isSubmodular_matrixSpectralFun_affineComb {E : Type*} [Finite E] [DecidableEq E]
    (w₀ : ℝ) {w₁ w₂ w₃ w₄ t₁ t₂ η₃ η₄ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 < t₂) (hη₃₀ : 0 < η₃) (hη₃₁ : η₃ ≤ 1)
    (hη₄₁ : 1 ≤ η₄) (hη₄₂ : η₄ ≤ 2) {B : Matrix E E ℝ} (hB : B.PosSemidef) :
    TauCeti.IsSubmodular (matrixSpectralFun (fun y ↦
      w₀ + w₁ * xi1 t₁ y + w₂ * xi2 t₂ y + w₃ * xi3 η₃ y + w₄ * xi4 η₄ y) B) :=
  isSubmodular_matrixSpectralFun
    ((((continuousOn_const.add (continuousOn_const.mul (continuousOn_xi1_Ici t₁))).add
        (continuousOn_const.mul (contDiffOn_xi2_Ici ht₂).continuousOn)).add
      (continuousOn_const.mul (continuousOn_xi3_Ici hη₃₀))).add
      (continuousOn_const.mul
        (xi4_eq η₄ ▸ (xi3_eq η₄ ▸ continuousOn_xi3_Ici (by linarith)).neg)))
    ((((contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_xi1_Ioi ht₁))).add
        (contDiffOn_const.mul (contDiffOn_xi2_Ioi ht₂.le))).add
      (contDiffOn_const.mul (contDiffOn_xi3_Ioi η₃))).add
      (contDiffOn_const.mul (xi4_eq η₄ ▸ (xi3_eq η₄ ▸ contDiffOn_xi3_Ioi η₄).neg)))
    (isMatrixMonotoneOn_neg_deriv_affineComb w₀ hw₁ hw₂ hw₃ hw₄ ht₁ ht₂.le hη₃₀ hη₃₁ hη₄₁ hη₄₂) hB

end AnalyticalFamilies

/-! ### Vendi Score Submodularity, Rényi Cases, and Normalization (`cor:log-vendi-submodular`) -/

section VendiScore

/-- **`cor:log-vendi-submodular` (L904–910)**: for every positive semidefinite matrix `B`,
`logVendiScore B` is submodular. -/
theorem logVendiScore_isSubmodular {E : Type*} [Finite E] [DecidableEq E]
    {B : Matrix E E ℝ} (hB : B.PosSemidef) : TauCeti.IsSubmodular (logVendiScore B) := by
  rw [show logVendiScore B = matrixSpectralFun (xi1 0) B from by
    ext X; rw [logVendiScore_def]; congr 1; ext x
    rw [xi1_apply, Real.negMulLog_def, zero_add]; ring]
  exact isSubmodular_matrixSpectralFun_xi1 le_rfl hB

/-- At `α = 1`, `renyiVendiScore 1 B X` equals `exp (logVendiScore B X)` (L2288–2291). -/
theorem renyiVendiScore_one_eq_exp_logVendiScore {E : Type*} (B : Matrix E E ℝ) (X : Finset E) :
    renyiVendiScore 1 B X = Real.exp (logVendiScore B X) := by
  rw [renyiVendiScore_one, vendiScore_def]

/-- At `α = 0`, for PSD `B`, `renyiVendiScore 0 B X` counts the strictly positive eigenvalues of
`principalSubmatrix B X` (L2295–2298). -/
theorem renyiVendiScore_zero_eq_card_pos_eigenvalues {E : Type*} [DecidableEq E]
    {B : Matrix E E ℝ} (hB : B.PosSemidef) (X : Finset E) :
    renyiVendiScore 0 B X =
      (Fintype.card
        {i : X // 0 < (isHermitian_principalSubmatrix hB.isHermitian X).eigenvalues i} : ℝ) := by
  have hBX := posSemidef_principalSubmatrix hB X; have hBSh := hBX.isHermitian
  rw [renyiVendiScore_zero, hBSh.rank_eq_card_non_zero_eigs]; congr 1
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦
    ⟨fun hne ↦ lt_of_le_of_ne (hBX.eigenvalues_nonneg i) hne.symm, ne_of_gt⟩)

/-- At `α = 2` (collision entropy), when `(principalSubmatrix B X ^ 2).trace ≠ 0`,
`renyiVendiScore 2 B X = ((principalSubmatrix B X ^ 2).trace)⁻¹` (L2291–2295). -/
theorem renyiVendiScore_two_eq_inv_trace_sq {E : Type*} [DecidableEq E]
    {B : Matrix E E ℝ} (hB : B.IsSymm) (X : Finset E)
    (htr : (principalSubmatrix B X ^ 2).trace ≠ 0) :
    renyiVendiScore 2 B X = ((principalSubmatrix B X ^ 2).trace)⁻¹ := by
  have hBSh := isHermitian_principalSubmatrix hB X
  have htr_pos : 0 < (principalSubmatrix B X ^ 2).trace := by
    rw [hBSh.trace_pow_eq_sum_eigenvalues_pow 2] at htr ⊢
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) htr.symm
  have hcfc : cfc (fun x : ℝ ↦ x ^ (2 : ℝ)) (principalSubmatrix B X) =
      principalSubmatrix B X ^ 2 := by
    rw [cfc_congr (g := fun x : ℝ ↦ x ^ (2 : ℕ)) (fun _ _ ↦ Real.rpow_two _),
      cfc_pow_id _ 2 hBSh.isSelfAdjoint]
  simp only [renyiVendiScore_def, show (2 : ℝ) ≠ 1 by norm_num, show (2 : ℝ) ≠ 0 by norm_num,
    ↓reduceIte, hcfc]
  rw [show (1 : ℝ) / (1 - 2) = -1 by norm_num, neg_one_mul, Real.exp_neg, Real.exp_log htr_pos]

/-- Density-matrix normalization bound (`L2338–2350`): if `B` is PSD with `B.trace ≤ 1`, then
every principal submatrix `principalSubmatrix B X` has eigenvalues in `[0, 1]`,
`0 ≤ logVendiScore B X`, and `1 ≤ vendiScore B X`. -/
theorem eigenvalues_principalSubmatrix_mem_Icc_zero_one_of_trace_le_one {E : Type*}
    [Fintype E] [DecidableEq E] {B : Matrix E E ℝ} (hB : B.PosSemidef) (htr : B.trace ≤ 1)
    (X : Finset E) :
    (principalSubmatrix B X).PosSemidef ∧ (principalSubmatrix B X).trace ≤ 1 ∧
      (∀ i : X, (isHermitian_principalSubmatrix hB.isHermitian X).eigenvalues i ∈ Set.Icc 0 1) ∧
      0 ≤ logVendiScore B X ∧ 1 ≤ vendiScore B X := by
  have hBX := posSemidef_principalSubmatrix hB X; have hBSh := hBX.isHermitian
  have htr_X : (principalSubmatrix B X).trace ≤ 1 := by
    rw [show (principalSubmatrix B X).trace = ∑ i ∈ X, B i i from by
      simpa [Matrix.trace, principalSubmatrix_apply] using Finset.sum_coe_sort X fun i ↦ B i i]
    exact (Finset.sum_le_univ_sum_of_nonneg fun i ↦ hB.diag_nonneg).trans htr
  have heig : ∀ i : X, hBSh.eigenvalues i ∈ Set.Icc 0 1 := fun i ↦
    ⟨hBX.eigenvalues_nonneg i, by
      have htr_eig : ∑ j : X, hBSh.eigenvalues j = (principalSubmatrix B X).trace := by
        rw [hBSh.trace_eq_sum_eigenvalues]; simp only [RCLike.ofReal_real_eq_id, id_eq]
      exact ((Finset.single_le_sum (fun j _ ↦ hBX.eigenvalues_nonneg j)
        (Finset.mem_univ i)).trans_eq htr_eig).trans htr_X⟩
  have hlog : 0 ≤ logVendiScore B X := by
    rw [logVendiScore_def, matrixSpectralFun_def, hBSh.trace_cfc]
    exact Finset.sum_nonneg fun i _ ↦ Real.negMulLog_nonneg (heig i).1 (heig i).2
  exact ⟨hBX, htr_X, heig, hlog,
    by rw [vendiScore_def, ← Real.exp_zero]; exact Real.exp_le_exp.mpr hlog⟩

/-- Kernel-normalized density matrix (`L2343–2346`): if `K.PosSemidef` has unit diagonal
(`∀ i, K i i = 1`, `0 < Fintype.card E`), then `B := (1 / Fintype.card E : ℝ) • K` is a density
matrix with `0 ≤ logVendiScore B X` and `1 ≤ vendiScore B X`. -/
theorem kernelNormalized_densityMatrix_vendi_nonneg {E : Type*} [Fintype E] [Nonempty E]
    {K : Matrix E E ℝ} (hK : K.PosSemidef) (hdiag : ∀ i : E, K i i = 1) :
    let B : Matrix E E ℝ := (1 / Fintype.card E : ℝ) • K
    B.PosSemidef ∧ B.trace = 1 ∧
      (∀ X : Finset E, 0 ≤ logVendiScore B X ∧ 1 ≤ vendiScore B X) := by
  classical
  intro B
  have hB_psd := hK.smul (by positivity : (0 : ℝ) ≤ 1 / Fintype.card E)
  have hB_tr : B.trace = 1 := by
    rw [show B = (1 / Fintype.card E : ℝ) • K from rfl, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace]
    simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp [show (Fintype.card E : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  have hv := eigenvalues_principalSubmatrix_mem_Icc_zero_one_of_trace_le_one hB_psd hB_tr.le
  exact ⟨hB_psd, hB_tr, fun X ↦ ⟨(hv X).2.2.2.1, (hv X).2.2.2.2⟩⟩

/-- Row-normalized design matrix (`L2332–2341`): if every row of `D : Matrix E ι ℝ` has unit
Euclidean norm (`0 < Fintype.card E`), then `B := (1 / Fintype.card E : ℝ) • (D * Dᵀ)` is PSD
with `B.trace = 1`, eigenvalues of `principalSubmatrix B X` in `[0, 1]`, `0 ≤ logVendiScore B X`,
and `1 ≤ vendiScore B X`. -/
theorem rowNormalized_densityMatrix_vendi_nonneg {E ι : Type*} [Fintype E] [Nonempty E]
    [DecidableEq E] [Fintype ι] (D : Matrix E ι ℝ) (hD : ∀ i : E, ‖WithLp.toLp 2 (D i)‖ = 1) :
    let B : Matrix E E ℝ := (1 / Fintype.card E : ℝ) • (D * Dᵀ)
    B.PosSemidef ∧ B.trace = 1 ∧
      (∀ (X : Finset E) (hBSh : (principalSubmatrix B X).IsHermitian) (i : X),
        hBSh.eigenvalues i ∈ Set.Icc 0 1) ∧
      (∀ X : Finset E, 0 ≤ logVendiScore B X ∧ 1 ≤ vendiScore B X) := by
  intro B
  have hdiag : ∀ i : E, (D * Dᵀ) i i = 1 := fun i ↦ by
    have hnorm := congrArg (· ^ 2) (hD i); rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [Matrix.mul_apply, sq] using hnorm
  obtain ⟨hB_psd, hB_tr, hv⟩ := kernelNormalized_densityMatrix_vendi_nonneg
    (Matrix.posSemidef_self_mul_conjTranspose D) hdiag
  exact ⟨hB_psd, hB_tr, fun X _ i ↦
    (eigenvalues_principalSubmatrix_mem_Icc_zero_one_of_trace_le_one hB_psd hB_tr.le X).2.2.1 i, hv⟩

/-- Scaled row-normalized design matrix (`L2332–2341`, specifically L2336): setting
`Dscaled := (1 / Real.sqrt (Fintype.card E)) • D` when every row of `D : Matrix E ι ℝ` has unit
Euclidean norm yields `B := Dscaled * Dscaledᵀ = (1 / Fintype.card E : ℝ) • (D * Dᵀ)`, which is
PSD with `B.trace = 1`, eigenvalues of `principalSubmatrix B X` in `[0, 1]`,
`0 ≤ logVendiScore B X`, and `1 ≤ vendiScore B X`. -/
theorem scaledRowNormalized_densityMatrix_vendi_nonneg {E ι : Type*} [Fintype E] [Nonempty E]
    [DecidableEq E] [Fintype ι] (D : Matrix E ι ℝ) (hD : ∀ i : E, ‖WithLp.toLp 2 (D i)‖ = 1) :
    let Dscaled : Matrix E ι ℝ := (1 / Real.sqrt (Fintype.card E)) • D
    let B : Matrix E E ℝ := Dscaled * Dscaledᵀ
    B = (1 / Fintype.card E : ℝ) • (D * Dᵀ) ∧
      B.PosSemidef ∧ B.trace = 1 ∧
      (∀ (X : Finset E) (hBSh : (principalSubmatrix B X).IsHermitian) (i : X),
        hBSh.eigenvalues i ∈ Set.Icc 0 1) ∧
      (∀ X : Finset E, 0 ≤ logVendiScore B X ∧ 1 ≤ vendiScore B X) := by
  intro Dscaled B
  have hB_eq : B = (1 / Fintype.card E : ℝ) • (D * Dᵀ) := by
    dsimp only [B, Dscaled]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  obtain ⟨hB_psd, hB_tr, _, hv⟩ := rowNormalized_densityMatrix_vendi_nonneg D hD
  rw [← hB_eq] at hB_psd hB_tr hv
  exact ⟨hB_eq, hB_psd, hB_tr, fun X _ i ↦
    (eigenvalues_principalSubmatrix_mem_Icc_zero_one_of_trace_le_one hB_psd hB_tr.le X).2.2.1 i,
    hv⟩

private lemma monotoneOn_negMulLog_Icc_exp_neg_one :
    MonotoneOn Real.negMulLog (Set.Icc 0 (Real.exp (-1))) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.exp (-1)))
    Real.continuous_negMulLog.continuousOn (Real.differentiableOn_negMulLog.mono fun x hx ↦
      ne_of_gt (by rw [interior_Icc] at hx; exact hx.1)) fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [Real.deriv_negMulLog hx.1.ne']
  linarith [show Real.log x < -1 by simpa only [Real.log_exp] using Real.log_lt_log hx.1 hx.2]

private lemma sum_comp_eigenvalues_eq_sum_comp_eigenvaluesInc {S : Type*} [Fintype S]
    [DecidableEq S] {M : Matrix S S ℝ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    ∑ i : S, f (hM.eigenvalues i) = ∑ j : Fin (Fintype.card S), f (hM.eigenvaluesInc j) := by
  have h1 : ∑ i : S, f (hM.eigenvalues i) = ∑ k : Fin (Fintype.card S), f (hM.eigenvalues₀ k) :=
    Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl
  have h2 : ∑ j : Fin (Fintype.card S), f (hM.eigenvaluesInc j) =
      ∑ k : Fin (Fintype.card S), f (hM.eigenvalues₀ k) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ by simp [Matrix.IsHermitian.eigenvaluesInc_def]
  exact h1.trans h2.symm

private lemma interlaces_congr_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M₁ M₂ : Matrix m m ℝ} {A : Matrix n n ℝ} (heq : M₁ = M₂)
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) (hA : A.IsHermitian)
    (h : Interlaces hM₁ hA) : Interlaces hM₂ hA := by subst heq; exact h

/-- **Monotonicity of `logVendiScore B` under `exp(-1)` eigenvalue cap (`L2352–2358`)**: if `B`
is PSD and all eigenvalues of `B` are at most `Real.exp (-1)`, then `logVendiScore B` is monotone
under subset inclusion (proved via Cauchy interlacing `Matrix.Interlaces.submatrix`). -/
theorem logVendiScore_mono_of_eigenvalues_le_exp_neg_one {E : Type*} [Fintype E] [DecidableEq E]
    {B : Matrix E E ℝ} (hB : B.PosSemidef)
    (hmax : ∀ i : E, hB.isHermitian.eigenvalues i ≤ Real.exp (-1)) :
    Monotone (logVendiScore B) := by
  intro X Y hXY
  have hBX := posSemidef_principalSubmatrix hB X; have hBY := posSemidef_principalSubmatrix hB Y
  have hBXh := isHermitian_principalSubmatrix hB.isHermitian X
  have hBYh := isHermitian_principalSubmatrix hB.isHermitian Y
  have heig_B_inc : ∀ k, hB.isHermitian.eigenvaluesInc k ≤ Real.exp (-1) := fun k ↦ by
    simpa [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvaluesInc_def] using
      hmax (Fintype.equivOfCardEq (Fintype.card_fin _) k.rev)
  have hint_BE : Matrix.Interlaces hBYh hB.isHermitian := interlaces_congr_left
    (principalSubmatrix_def B Y).symm _ hBYh hB.isHermitian
    (Matrix.Interlaces.submatrix hB.isHermitian (Function.Embedding.subtype (· ∈ Y)))
  have heig_BY_mem : ∀ j, hBYh.eigenvaluesInc j ∈ Set.Icc 0 (Real.exp (-1)) := fun j ↦
    ⟨hBY.eigenvaluesInc_nonneg j, (hint_BE.eigenvaluesInc_le j).trans (heig_B_inc _)⟩
  let f : X ↪ Y := ⟨fun x ↦ ⟨x.1, hXY x.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h⟩
  have hint_XY : Matrix.Interlaces hBXh hBYh := interlaces_congr_left
    (by rw [principalSubmatrix_def, principalSubmatrix_def]; rfl) _ hBXh hBYh
    (Matrix.Interlaces.submatrix hBYh f)
  have hcard : Fintype.card X ≤ Fintype.card Y := hint_XY.card_le
  let g : Fin (Fintype.card X) → Fin (Fintype.card Y) := fun i ↦
    ⟨i.1 + (Fintype.card Y - Fintype.card X), by have := i.2; omega⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp [g] at hv; omega)
  have hexp_le_one : Real.exp (-1) ≤ 1 := (Real.exp_lt_one_iff.mpr (by norm_num)).le
  simp only [logVendiScore_def, matrixSpectralFun_def, hBXh.trace_cfc, hBYh.trace_cfc,
    RCLike.ofReal_real_eq_id, id_eq]
  rw [sum_comp_eigenvalues_eq_sum_comp_eigenvaluesInc hBXh Real.negMulLog,
    sum_comp_eigenvalues_eq_sum_comp_eigenvaluesInc hBYh Real.negMulLog]
  calc ∑ i : Fin (Fintype.card X), Real.negMulLog (hBXh.eigenvaluesInc i)
      ≤ ∑ i : Fin (Fintype.card X), Real.negMulLog (hBYh.eigenvaluesInc (g i)) :=
        Finset.sum_le_sum fun i _ ↦ monotoneOn_negMulLog_Icc_exp_neg_one
          ⟨hBX.eigenvaluesInc_nonneg i, (hint_XY.eigenvaluesInc_le i).trans (heig_BY_mem _).2⟩
          (heig_BY_mem (g i)) (hint_XY.eigenvaluesInc_le i)
    _ = ∑ j ∈ Finset.univ.image g, Real.negMulLog (hBYh.eigenvaluesInc j) := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ hg_inj h]
    _ ≤ ∑ j : Fin (Fintype.card Y), Real.negMulLog (hBYh.eigenvaluesInc j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
          Real.negMulLog_nonneg (heig_BY_mem j).1 ((heig_BY_mem j).2.trans hexp_le_one)

/-- **`logVendiScore B` is a polymatroid rank function** when `B` is PSD and all its eigenvalues
are at most `Real.exp (-1)`. -/
theorem logVendiScore_isPolymatroidFn_of_eigenvalues_le_exp_neg_one {E : Type*} [Fintype E]
    [DecidableEq E] {B : Matrix E E ℝ} (hB : B.PosSemidef)
    (hmax : ∀ i : E, hB.isHermitian.eigenvalues i ≤ Real.exp (-1)) :
    IsPolymatroidFn (logVendiScore B) :=
  ⟨logVendiScore_empty B, logVendiScore_mono_of_eigenvalues_le_exp_neg_one hB hmax,
    logVendiScore_isSubmodular hB⟩

/-- **Eigenvalue normalization to `1 / e` (`L2354–2358`)**: for any nonzero PSD matrix `B` on a
nonempty finite ground set `E`, scaling by `(Real.exp 1 * λ_max)⁻¹` yields a PSD matrix whose
eigenvalues are at most `Real.exp (-1)`, making `logVendiScore` a polymatroid rank function and
`vendiScore` monotone. -/
theorem logVendiScore_normalized_isPolymatroidFn {E : Type*} [Fintype E] [Nonempty E]
    [DecidableEq E] {B : Matrix E E ℝ} (hB : B.PosSemidef) (hB0 : B ≠ 0) :
    let lamMax : ℝ := hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let Bnorm : Matrix E E ℝ := (Real.exp 1 * lamMax)⁻¹ • B
    0 < lamMax ∧ Bnorm.PosSemidef ∧
      (∀ (hBn : Bnorm.IsHermitian) (i : E), hBn.eigenvalues i ≤ Real.exp (-1)) ∧
      IsPolymatroidFn (logVendiScore Bnorm) ∧ Monotone (vendiScore Bnorm) := by
  intro lamMax Bnorm
  have heig_le : ∀ i : E, hB.isHermitian.eigenvalues i ≤ lamMax := fun i ↦
    hB.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
  have hlamMax_pos : 0 < lamMax := lt_of_le_of_ne
    (Matrix.PosSemidef.eigenvalues₀_nonneg hB ⟨0, Fintype.card_pos⟩) fun h0 ↦ hB0 <| by
      rw [← hB.isHermitian.eigenvalues_eq_zero_iff]; ext i; dsimp only [Pi.zero_apply]
      linarith [heig_le i, hB.eigenvalues_nonneg i]
  have hc_pos : 0 < (Real.exp 1 * lamMax)⁻¹ := inv_pos.mpr (mul_pos (Real.exp_pos 1) hlamMax_pos)
  have hBnorm_psd : Bnorm.PosSemidef := hB.smul hc_pos.le
  have hB_le : B ≤ lamMax • (1 : Matrix E E ℝ) := by
    rw [Matrix.le_iff, show lamMax • (1 : Matrix E E ℝ) - B = cfc (fun x : ℝ ↦ lamMax - x) B by
      rw [cfc_sub _ _ B (B.finite_real_spectrum.continuousOn _)
          (B.finite_real_spectrum.continuousOn _), cfc_const lamMax B hB.isHermitian.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one, cfc_id' ℝ B hB.isHermitian.isSelfAdjoint],
      Matrix.nonneg_iff_posSemidef.symm]
    refine cfc_nonneg fun x hx ↦ ?_
    rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨i, rfl⟩; linarith [heig_le i]
  have hBnorm_le : Bnorm ≤ Real.exp (-1) • (1 : Matrix E E ℝ) := by
    have h1 := smul_le_smul_of_nonneg_left hB_le hc_pos.le
    rwa [smul_smul, show (Real.exp 1 * lamMax)⁻¹ * lamMax = Real.exp (-1) by
      rw [Real.exp_neg]; field_simp [hlamMax_pos.ne']] at h1
  have heig : ∀ (hBn : Bnorm.IsHermitian) (i : E), hBn.eigenvalues i ≤ Real.exp (-1) := by
    intro hBn i; let v : E → ℝ := ⇑(hBn.eigenvectorBasis i)
    have hv_norm : v ⬝ᵥ v = 1 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
        hBn.eigenvectorBasis.inner_eq_one i
    have hv_mul : Bnorm *ᵥ v = hBn.eigenvalues i • v := hBn.mulVec_eigenvectorBasis i
    simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_trivial, hv_mul, hv_norm,
      mul_one, sub_nonneg] using (Matrix.le_iff.mp hBnorm_le).dotProduct_mulVec_nonneg v
  have hpoly := logVendiScore_isPolymatroidFn_of_eigenvalues_le_exp_neg_one hBnorm_psd
    (heig hBnorm_psd.isHermitian)
  exact ⟨hlamMax_pos, hBnorm_psd, heig, hpoly, fun X Y hXY ↦ by
    rw [vendiScore_def, vendiScore_def]; exact Real.exp_le_exp.mpr (hpoly.monotone hXY)⟩

end VendiScore

end Papers.arxiv_2605_29448
