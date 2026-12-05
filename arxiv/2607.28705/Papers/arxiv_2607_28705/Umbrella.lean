module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxing Wu and Guting Wang,
   "Shadowing and metric expansivity on Fréchet spaces", arXiv:2607.28705 (staged 2026-07-30),
   https://arxiv.org/abs/2607.28705. Original paper copyright (c) 2026 Xinxing Wu and Guting Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, lemmas, theorems, and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28705.HolomorphicShadowing
public import Papers.arxiv_2607_28705.ProductNonExpansivity
public import Papers.arxiv_2607_28705.WeightedShiftShadowing

import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Shadowing and Metric Expansivity on Fréchet Spaces (`arXiv:2607.28705`)

Complete, `sorry`-free Lean 4 formalization proved strictly with standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Xinxing Wu and Guting Wang, *Shadowing and metric expansivity
on Fréchet spaces*, `arXiv:2607.28705` (staged `2026-07-30`,
`JFA-2026-01R1-AMS-submission.tex`, lines 1–1866 ending at
`\end{document}`). All declarations reside in `namespace Papers.arxiv_2607_28705`.

The paper investigates shadowing (`Dynamics.HasLinearShadowing`) and metric expansivity
(`MetricallyPositivelyExpansive`, `MetricallyExpansive`) for continuous linear operators on Fréchet
spaces, answering the $H(\mathbb{C})$-part of Problem A and the $\mathbb{K}^{\mathbb{Z}}$-part of
Problem B of Bernardes, Caraballo, Darji, Fávaro, and Peris:

1. **Holomorphic shadowing (`Papers.arxiv_2607_28705.HolomorphicShadowing`)**: proves the
   summability shadowing criterion on Fréchet spaces (`shadowing_sufficient_condition`), its
   compact-open weighted-composition specialization on `Complex.holomorphicFunctionsOn V Ω`
   (`hasLinearShadowing_weightedCompositionCLE`), linear shadowing for $T f(z) = c f(B z)$ on
   entire functions over `EuclideanSpace ℂ (Fin d)` when $0 < \|c\| < 1$ and
   `spectralRadius ℂ B < 1` (`hasLinearShadowing_matrixWeightedCompositionCLE`), and the univariate
   and $d$-dimensional entire dilation corollaries answering Problem A on $H(\mathbb{C})$
   (`hasLinearShadowing_univariateDilation`, `hasLinearShadowing_scalarDilation`).
2. **Weighted shift shadowing on $\mathbb{K}^{\mathbb{Z}}$
   (`Papers.arxiv_2607_28705.WeightedShiftShadowing`)**: constructs the bilateral weighted forward
   shift `weightedForwardShift w hw : (ℤ → 𝕜) ≃L[𝕜] (ℤ → 𝕜)` for arbitrary nonzero weights without
   boundedness assumptions and proves it always satisfies `Dynamics.HasLinearShadowing`
   (`hasLinearShadowing_weightedForwardShift`).
3. **Metric non-expansivity on countable products
   (`Papers.arxiv_2607_28705.ProductNonExpansivity`)**: establishes the PID structure theorem
   (`pid_finite_module_structure`), the PID property of `LaurentPolynomial 𝕜`
   (`laurentPolynomial_isDomain_isPrincipalIdealRing`), boundedness of nonzero dual functionals
   along forward and two-sided orbits on infinite-dimensional spaces, representation of duals of
   algebraic direct sums, and the impossibility of metrically positively expansive operators and
   metrically expansive automorphisms on countably infinite products of nontrivial
   finite-dimensional normed spaces under any compatible metric
   (`not_metricallyPositivelyExpansive_of_countable_product`,
   `not_metricallyExpansive_of_countable_product`), answering Problem B negatively on
   $\mathbb{K}^{\mathbb{Z}}$.
4. **Combined Problem A vs. Problem B contrast on $\mathbb{K}^{\mathbb{Z}}$**:
   `omega_shadowing_vs_no_metric_expansivity` joins the positive shadowing theorem of Section 3 with
   the negative metric expansivity theorem of Section 4 on `ℤ → 𝕜`.

## Main declarations

- `Papers.arxiv_2607_28705.scalarDilationGL`,
  `Papers.arxiv_2607_28705.scalarDilationCLE`,
  `Papers.arxiv_2607_28705.scalarDilationCLE_def`,
  `Papers.arxiv_2607_28705.scalarDilationCLE_apply`,
  `Papers.arxiv_2607_28705.scalarDilationCLE_symm_apply`,
  `Papers.arxiv_2607_28705.scalarDilationCLE_pow_apply`,
  `Papers.arxiv_2607_28705.hasLinearShadowing_scalarDilation`: scalar dilation operator
  $T f(z) = c f(\lambda z)$ on entire functions over `EuclideanSpace ℂ (Fin d)` and its linear
  shadowing property for $0 < \|c\| < 1$ and $0 < \|\lambda\| < 1$.
- `Papers.arxiv_2607_28705.omega_shadowing_vs_no_metric_expansivity`: combined contrast on the
  Fréchet space `ℤ → 𝕜` showing that every nonzero-weight bilateral forward shift has the linear
  shadowing property, whereas no continuous linear operator is metrically positively expansive and
  no continuous linear automorphism (in particular, no nonzero-weight bilateral forward shift) is
  metrically expansive under any compatible metric.

## Source correspondence

Complete coverage of `JFA-2026-01R1-AMS-submission.tex`
(`arXiv:2607.28705`, staged `2026-07-30`):

- **Section 2 (`Sec:2`, lines 212–634)** — `Papers.arxiv_2607_28705.HolomorphicShadowing` and
  umbrella scalar-dilation corollary:
  - `prop:shadowing-sufficient-condition`:
    `Papers.arxiv_2607_28705.shadowing_sufficient_condition`
  - `eq:weighted-composition-operator`, `eq:Iterated-weighted-composition-operator`:
    `Papers.arxiv_2607_28705.weightedCompositionCLE`,
    `Papers.arxiv_2607_28705.weightedCompositionCLE_apply`,
    `Papers.arxiv_2607_28705.weightedCompositionCLE_symm_apply`,
    `Papers.arxiv_2607_28705.weightedCompositionCLE_pow_apply`
  - `prop:compact-open-shadowing`:
    `Papers.arxiv_2607_28705.hasLinearShadowing_weightedCompositionCLE`
  - `thm:HCd-shadowing`:
    `Papers.arxiv_2607_28705.matrixWeightedCompositionCLE`,
    `Papers.arxiv_2607_28705.hasLinearShadowing_matrixWeightedCompositionCLE`
  - Section 2, Remark 1 (lines 623–634):
    `Papers.arxiv_2607_28705.univariateDilationCLE`,
    `Papers.arxiv_2607_28705.hasLinearShadowing_univariateDilation`,
    `Papers.arxiv_2607_28705.scalarDilationCLE`,
    `Papers.arxiv_2607_28705.hasLinearShadowing_scalarDilation`
- **Section 3 (`Sec:omega-shadowing`, lines 636–859)** —
  `Papers.arxiv_2607_28705.WeightedShiftShadowing`:
  - `eq:local_base_0`: `Papers.arxiv_2607_28705.shiftSeminorm`,
    `Papers.arxiv_2607_28705.withSeminorms_shiftSeminorm`,
    `Papers.arxiv_2607_28705.mem_nhds_zero_int_pi_iff`
  - `eq:Def-bilateral_weighted_forward_shift`, `eq:Iteration_Formula`:
    `Papers.arxiv_2607_28705.weightedForwardShift`,
    `Papers.arxiv_2607_28705.weightProd`,
    `Papers.arxiv_2607_28705.weightedForwardShift_pow_apply`,
    `Papers.arxiv_2607_28705.weightedForwardShift_neg_zpow_apply`
  - `thm:omega-weighted-shift-shadowing`:
    `Papers.arxiv_2607_28705.hasLinearShadowing_weightedForwardShift`
- **Section 4 (`Sec:3`, lines 861–1705)** — `Papers.arxiv_2607_28705.ProductNonExpansivity` and
  umbrella contrast theorem:
  - Metric expansivity definitions (lines 863–875):
    `Papers.arxiv_2607_28705.MetricallyPositivelyExpansive`,
    `Papers.arxiv_2607_28705.MetricallyExpansive`,
    `Papers.arxiv_2607_28705.metricallyPositivelyExpansive_iff_isPositivelyExpansive`,
    `Papers.arxiv_2607_28705.metricallyExpansive_iff_isTwoSidedExpansive`
  - `thm:PID-module-structure`: `Papers.arxiv_2607_28705.pid_finite_module_structure`
  - `lem:laurent-polynomial-PID`:
    `Papers.arxiv_2607_28705.laurentPolynomial_isDomain_isPrincipalIdealRing`
  - `lem:bounded-orbit-functionals`:
    `Papers.arxiv_2607_28705.exists_nonzero_dual_bddAbove_nat_iterates`
  - `lem:bounded-two-sided-orbit-functionals`:
    `Papers.arxiv_2607_28705.exists_nonzero_dual_bddAbove_int_iterates`
  - `lem:dual-of-algebraic-direct-sum`:
    `Papers.arxiv_2607_28705.exists_forall_eq_sum_support_dual`,
    `Papers.arxiv_2607_28705.exists_forall_eq_finsum_dual`
  - `thm:countable-products-no-metric-expansive`:
    `Papers.arxiv_2607_28705.not_metricallyPositivelyExpansive_of_countable_product`,
    `Papers.arxiv_2607_28705.not_metricallyExpansive_of_countable_product`
  - `rem:finite-dimensional-product-scope`:
    `Papers.arxiv_2607_28705.supportedDualSubmodule`,
    `Papers.arxiv_2607_28705.finite_supportedDualSubmodule`,
    `Papers.arxiv_2607_28705.surjective_dual_eval_of_finiteDimensional`,
    `Papers.arxiv_2607_28705.exists_pi_apply_eq_finsum_of_dual_directSum`,
    `Papers.arxiv_2607_28705.exists_dual_coord_norm_bound_pi_finset`
  - `rem:omega-A-positive-B-negative`:
    `Papers.arxiv_2607_28705.not_metricallyPositivelyExpansive_int_pi`,
    `Papers.arxiv_2607_28705.not_metricallyExpansive_int_pi`,
    `Papers.arxiv_2607_28705.omega_shadowing_vs_no_metric_expansivity`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_28705

open Complex Complex.HolomorphicFunctionsOn Dynamics

/-- Invertible complex scalar matrix `lam • 1` in `Matrix.GeneralLinearGroup (Fin d) ℂ` for
nonzero `lam : ℂ`. -/
noncomputable def scalarDilationGL (d : ℕ) (lam : ℂ) (hlam : lam ≠ 0) :
    Matrix.GeneralLinearGroup (Fin d) ℂ where
  val := lam • (1 : Matrix (Fin d) (Fin d) ℂ)
  inv := lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)
  val_inv := by rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hlam, one_smul]
  inv_val := by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hlam, one_smul]

@[simp, grind =]
theorem scalarDilationGL_val (d : ℕ) (lam : ℂ) (hlam : lam ≠ 0) :
    (scalarDilationGL d lam hlam : Matrix (Fin d) (Fin d) ℂ) =
      lam • (1 : Matrix (Fin d) (Fin d) ℂ) :=
  rfl

@[simp, grind =]
theorem scalarDilationGL_inv_val (d : ℕ) (lam : ℂ) (hlam : lam ≠ 0) :
    (↑(scalarDilationGL d lam hlam)⁻¹ : Matrix (Fin d) (Fin d) ℂ) =
      lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) :=
  rfl

private lemma spectralRadius_scalarDilationGL_lt_one (d : ℕ) {lam : ℂ} (hlam : lam ≠ 0)
    (hlam1 : ‖lam‖ < 1) :
    spectralRadius ℂ (scalarDilationGL d lam hlam : Matrix (Fin d) (Fin d) ℂ) < 1 := by
  open scoped Matrix.Norms.L2Operator in
  have : CompleteSpace (Matrix (Fin d) (Fin d) ℂ) := FiniteDimensional.completeSpace ℂ _
  rw [_root_.spectrum.spectralRadius_eq_gelfandRadius]
  refine ENNReal.ofReal_lt_one.mpr ?_
  have hdiag :
      (scalarDilationGL d lam hlam : Matrix (Fin d) (Fin d) ℂ) =
        Matrix.diagonal (fun _ : Fin d ↦ lam) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  calc gelfandRadius (scalarDilationGL d lam hlam : Matrix (Fin d) (Fin d) ℂ)
      ≤ ‖(scalarDilationGL d lam hlam : Matrix (Fin d) (Fin d) ℂ)‖ := gelfandRadius_le_norm _
    _ = ‖Matrix.diagonal (fun _ : Fin d ↦ lam)‖ := by rw [hdiag]
    _ = ‖fun _ : Fin d ↦ lam‖ := Matrix.l2_opNorm_diagonal _
    _ ≤ ‖lam‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg lam)).mpr fun _ ↦ le_rfl
    _ < 1 := hlam1

/-- Scalar weighted dilation automorphism $T f(z) = c f(\lambda z)$ on entire functions over
`EuclideanSpace ℂ (Fin d)` for nonzero `c, lam : ℂ`. -/
noncomputable def scalarDilationCLE (d : ℕ) (c lam : ℂ) (hc : c ≠ 0) (hlam : lam ≠ 0) :
    holomorphicFunctionsOn (EuclideanSpace ℂ (Fin d)) Set.univ ≃L[ℂ]
      holomorphicFunctionsOn (EuclideanSpace ℂ (Fin d)) Set.univ :=
  matrixWeightedCompositionCLE d c hc (scalarDilationGL d lam hlam)

/-- Definitional realization of `scalarDilationCLE` via `matrixWeightedCompositionCLE`. -/
theorem scalarDilationCLE_def (d : ℕ) (c lam : ℂ) (hc : c ≠ 0) (hlam : lam ≠ 0) :
    scalarDilationCLE d c lam hc hlam =
      matrixWeightedCompositionCLE d c hc (scalarDilationGL d lam hlam) :=
  rfl

@[simp, grind =]
theorem scalarDilationCLE_apply (d : ℕ) (c lam : ℂ) (hc : c ≠ 0) (hlam : lam ≠ 0)
    (f : holomorphicFunctionsOn (EuclideanSpace ℂ (Fin d)) Set.univ)
    (z : (Set.univ : Set (EuclideanSpace ℂ (Fin d)))) :
    (scalarDilationCLE d c lam hc hlam f).1 z = c * f.1 ⟨lam • z.1, trivial⟩ := by
  rw [scalarDilationCLE_def, matrixWeightedCompositionCLE_apply]
  congr 2
  refine Subtype.ext ?_
  change Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (lam • 1) z.1 = lam • z.1
  simp [map_smul, map_one]

@[simp, grind =]
theorem scalarDilationCLE_symm_apply (d : ℕ) (c lam : ℂ) (hc : c ≠ 0) (hlam : lam ≠ 0)
    (f : holomorphicFunctionsOn (EuclideanSpace ℂ (Fin d)) Set.univ)
    (z : (Set.univ : Set (EuclideanSpace ℂ (Fin d)))) :
    ((scalarDilationCLE d c lam hc hlam).symm f).1 z = c⁻¹ * f.1 ⟨lam⁻¹ • z.1, trivial⟩ := by
  rw [scalarDilationCLE_def, matrixWeightedCompositionCLE_symm_apply]
  congr 2
  refine Subtype.ext ?_
  change Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (lam⁻¹ • 1) z.1 = lam⁻¹ • z.1
  simp [map_smul, map_one]

/-- Iterate formula for `scalarDilationCLE`: $(T^k f)(z) = c^k f(\lambda^k z)$ for all `k : ℕ`.
-/
theorem scalarDilationCLE_pow_apply (d : ℕ) (c lam : ℂ) (hc : c ≠ 0) (hlam : lam ≠ 0) (k : ℕ)
    (f : holomorphicFunctionsOn (EuclideanSpace ℂ (Fin d)) Set.univ)
    (z : (Set.univ : Set (EuclideanSpace ℂ (Fin d)))) :
    ((scalarDilationCLE d c lam hc hlam ^ k) f).1 z =
      c ^ k * f.1 ⟨lam ^ k • z.1, trivial⟩ := by
  rw [scalarDilationCLE_def, matrixWeightedCompositionCLE_pow_apply]
  congr 2
  refine Subtype.ext ?_
  have hpow : (lam • (1 : Matrix (Fin d) (Fin d) ℂ)) ^ k = lam ^ k • 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, smul_mul_smul_comm, one_mul, pow_succ]
  change Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
    ((lam • (1 : Matrix (Fin d) (Fin d) ℂ)) ^ k) z.1 = lam ^ k • z.1
  rw [hpow]
  simp [map_smul, map_one]

/-- Scalar entire dilation $T f(z) = c f(\lambda z)$ on $H(\mathbb{C}^d)$ has the linear shadowing
property whenever $0 < \|c\| < 1$ and $0 < \|\lambda\| < 1$. -/
theorem hasLinearShadowing_scalarDilation (d : ℕ) {c lam : ℂ} (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1)
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) :
    Dynamics.HasLinearShadowing
      (scalarDilationCLE d c lam (norm_pos_iff.mp hc0) (norm_pos_iff.mp hlam0)) := by
  have hlam : lam ≠ 0 := norm_pos_iff.mp hlam0
  rw [scalarDilationCLE_def]
  exact hasLinearShadowing_matrixWeightedCompositionCLE hc0 hc1 (scalarDilationGL d lam hlam)
    (spectralRadius_scalarDilationGL_lt_one d hlam hlam1)

/-- Combined contrast on `ℤ → 𝕜` (for any complete nontrivially normed field `𝕜`): `ℤ → 𝕜` is a
nontrivial Fréchet space on which every bilateral weighted forward shift with nonzero weights has
the linear shadowing property, whereas for every metric compatible with `Pi.topologicalSpace`, no
continuous linear operator is metrically positively expansive and no continuous linear automorphism
(in particular, no nonzero-weight bilateral weighted forward shift) is metrically expansive. -/
theorem omega_shadowing_vs_no_metric_expansivity (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] :
    IsFrechetSpace 𝕜 (ℤ → 𝕜) ∧ Nontrivial (ℤ → 𝕜) ∧
      (∀ (w : ℤ → 𝕜) (hw : ∀ i : ℤ, w i ≠ 0), HasLinearShadowing (weightedForwardShift w hw)) ∧
      (∀ (m : MetricSpace (ℤ → 𝕜)),
        m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace →
          (∀ S : (ℤ → 𝕜) →L[𝕜] (ℤ → 𝕜), ¬ MetricallyPositivelyExpansive m S) ∧
          (∀ T : (ℤ → 𝕜) ≃L[𝕜] (ℤ → 𝕜), ¬ MetricallyExpansive m T.toEquiv) ∧
          (∀ (w : ℤ → 𝕜) (hw : ∀ i : ℤ, w i ≠ 0),
            HasLinearShadowing (weightedForwardShift w hw) ∧
              ¬ MetricallyExpansive m (weightedForwardShift w hw).toEquiv)) := by
  refine ⟨isFrechetSpace_int_fun 𝕜, inferInstance, hasLinearShadowing_weightedForwardShift,
    fun m hm ↦ ⟨not_metricallyPositivelyExpansive_int_pi m hm,
      not_metricallyExpansive_int_pi m hm, fun w hw ↦
        ⟨hasLinearShadowing_weightedForwardShift w hw,
          not_metricallyExpansive_int_pi m hm (weightedForwardShift w hw)⟩⟩⟩

end Papers.arxiv_2607_28705
