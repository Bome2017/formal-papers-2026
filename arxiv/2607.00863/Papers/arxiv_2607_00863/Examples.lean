module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Lee, "A generalized Liouville theorem via
division", arXiv:2607.00863 (v1), https://arxiv.org/abs/2607.00863v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_00863.DivisionProof
public import Papers.arxiv_2607_00863.SymbolExamples

/-!
# Generalized Liouville Theorem via Division: Concrete Nonlocal Equations and Sharpness

This module connects the division-based generalized Liouville classification in
`Papers/arxiv_2607_00863/DivisionProof.lean` with the concrete nonlocal symbol families in
`Papers/arxiv_2607_00863/SymbolExamples.lean`, establishing solution classifications, local
poly-Helmholtz equivalences, explicit multi-layer wave witnesses, and strict order-sharpness
separations for the concrete nonlocal equations in David Lee, *"A generalized Liouville theorem via
division"* (`arXiv:2607.00863v1`):

1. **Fractional poly-Helmholtz equations** `(1 - (-Δ)^σ)^(N + 1) u = 0` (`σ > 0`), including the
   motivating second-order equivalence `(1 - (-Δ)^σ)^2 u = 0 ⟺ (1 + Δ)^2 u = 0` and first-order
   single-layer rigidity `(1 - (-Δ)^σ) u = 0 ⟺ (1 + Δ) u = 0`.
2. **Higher-order logarithmic Laplacians** `((log(-Δ))^(N + 1)) u = 0` on `𝒵'(E, ℂ)` and on
   zero-frequency-avoiding tempered distributions in `𝓢'(E, ℂ)`, together with first-order
   single-layer rigidity for `log(-Δ) u = 0` and sharpness of the zero-frequency support condition.
3. **Non-constant Bernstein poly-Helmholtz equations** `(f(-Δ) - f(1))^(N + 1) u = 0`, normalized
   powers `(f(-Δ) - 1)^(N + 1) u = 0` (`f 1 = 1`), and first-order single-layer localization.
4. **Explicit multi-layer wave hierarchy and strict order sharpness** via
   `multiLayerWaveSol E N e = 𝓕_phys⁻¹ ((∂_r)^N δ_e)` on finite-dimensional real inner product
   spaces `E` and on `Euc d = EuclideanSpace ℝ (Fin d)` (`d ≥ 1`).

## Main declarations

* Fractional poly-Helmholtz classification and localization:
  `isCanonicalSolution_fractionalHelmholtz_iff_isMultiLayer`,
  `isCanonicalSolution_fractionalHelmholtz_iff_one_add_laplacian_iterate_eq_zero`,
  `isCanonicalSolution_fractionalHelmholtz_sq_iff_one_add_laplacian_sq`,
  `isCanonicalSolution_fractionalHelmholtz_one_iff_isSingleLayer`,
  `isCanonicalSolution_fractionalHelmholtz_one_iff_one_add_laplacian`,
  `isLizorkinSolution_fractionalHelmholtz_iff_existsUnique_isMultiLayer`.
* Higher-order logarithmic Laplacian classification:
  `logLaplacianLizorkin_pow_toLizorkin_eq_zero_iff_isMultiLayer`,
  `logLaplacianLizorkin_pow_toLizorkin_eq_zero_iff_one_add_laplacian_iterate_eq_zero`,
  `logLaplacianLizorkin_pow_eq_zero_iff_existsUnique_isMultiLayer`,
  `logLaplacianLizorkin_toLizorkin_eq_zero_iff_isSingleLayer`,
  `logLaplacianLizorkin_toLizorkin_eq_zero_iff_one_add_laplacian`,
  `exists_logLaplacianLizorkin_pow_eq_zero_and_one_add_laplacian_ne_zero`.
* Bernstein poly-Helmholtz classification:
  `isCanonicalSolution_bernsteinHelmholtz_iff_isMultiLayer`,
  `isCanonicalSolution_bernsteinHelmholtz_iff_one_add_laplacian_iterate_eq_zero`,
  `isLizorkinSolution_bernsteinHelmholtz_iff_existsUnique_isMultiLayer`,
  `isCanonicalSolution_bernstein_sub_one_pow_iff_isMultiLayer`,
  `isCanonicalSolution_bernstein_sub_one_pow_iff_one_add_laplacian_iterate_eq_zero`,
  `isCanonicalSolution_bernsteinHelmholtz_one_iff_isSingleLayer`,
  `isCanonicalSolution_bernsteinHelmholtz_one_iff_one_add_laplacian`.
* Explicit multi-layer wave hierarchy and strict order sharpness:
  `multiLayerWaveSol`, `isCanonicalSolution_fractionalHelmholtz_multiLayerWaveSol`,
  `logLaplacianLizorkin_pow_multiLayerWaveSol_eq_zero`,
  `isCanonicalSolution_bernsteinHelmholtz_multiLayerWaveSol`,
  `one_add_laplacian_iterate_multiLayerWaveSol_eq_zero`,
  `not_isCanonicalSolution_fractionalHelmholtz_succ_multiLayerWaveSol`,
  `logLaplacianLizorkin_pow_succ_multiLayerWaveSol_ne_zero`,
  `not_isCanonicalSolution_bernsteinHelmholtz_succ_multiLayerWaveSol`,
  `one_add_laplacian_iterate_succ_multiLayerWaveSol_ne_zero`,
  `exists_strict_multiLayer_solution_hierarchy_euclidean`.

## Source correspondence

* `main.tex` (`arXiv:2607.00863v1`):
  * Section 1 (`main.tex:56–60, 79–84`), fractional Helmholtz rigidity and `(1 - (-Δ)^σ)^2 u = 0
    ⟺ (1 + Δ)^2 u = 0`: `isCanonicalSolution_fractionalHelmholtz_iff_isMultiLayer`,
    `isCanonicalSolution_fractionalHelmholtz_iff_one_add_laplacian_iterate_eq_zero`,
    `isCanonicalSolution_fractionalHelmholtz_sq_iff_one_add_laplacian_sq`,
    `isCanonicalSolution_fractionalHelmholtz_one_iff_isSingleLayer`,
    `isCanonicalSolution_fractionalHelmholtz_one_iff_one_add_laplacian`,
    `isLizorkinSolution_fractionalHelmholtz_iff_existsUnique_isMultiLayer`.
  * Section 1 (`main.tex:170–184`), Remark 2 (`main.tex:240–242`), and Remark 4
    (`main.tex:248–250`), `m`-th logarithmic Laplacian `(log(-Δ))^m`:
    `logLaplacianLizorkin_pow_toLizorkin_eq_zero_iff_isMultiLayer`,
    `logLaplacianLizorkin_pow_toLizorkin_eq_zero_iff_one_add_laplacian_iterate_eq_zero`,
    `logLaplacianLizorkin_pow_eq_zero_iff_existsUnique_isMultiLayer`,
    `logLaplacianLizorkin_toLizorkin_eq_zero_iff_isSingleLayer`,
    `logLaplacianLizorkin_toLizorkin_eq_zero_iff_one_add_laplacian`,
    `exists_logLaplacianLizorkin_pow_eq_zero_and_one_add_laplacian_ne_zero`.
  * Section 1 (`main.tex:64–73`) and Remark 4 (`main.tex:249–250`), Bernstein poly-Helmholtz
    operators `(f(-Δ) - f(1))^m` and `(f(-Δ) - 1)^m`:
    `isCanonicalSolution_bernsteinHelmholtz_iff_isMultiLayer`,
    `isCanonicalSolution_bernsteinHelmholtz_iff_one_add_laplacian_iterate_eq_zero`,
    `isLizorkinSolution_bernsteinHelmholtz_iff_existsUnique_isMultiLayer`,
    `isCanonicalSolution_bernstein_sub_one_pow_iff_isMultiLayer`,
    `isCanonicalSolution_bernstein_sub_one_pow_iff_one_add_laplacian_iterate_eq_zero`,
    `isCanonicalSolution_bernsteinHelmholtz_one_iff_isSingleLayer`,
    `isCanonicalSolution_bernsteinHelmholtz_one_iff_one_add_laplacian`.
  * `\label{thm:main-intro}` (`main.tex:223–238`) order-sharpness and multi-layer hierarchy:
    `multiLayerWaveSol` and its positive and negative order-separation theorems on `E` and `Euc d`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Laplacian NNReal RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2607_00863

/-! ### 1. Fractional Poly-Helmholtz Rigidity and Motivating Equivalence -/

section FractionalHelmholtzRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Fractional Poly-Helmholtz Multi-Layer Classification**: for `σ > 0` and `N : ℕ`, a tempered
distribution `v : 𝓢'(E, ℂ)` is a canonical solution of `(1 - (-Δ)^σ)^(N + 1) v = 0` if and only if
its physics Fourier transform `fourierPhysCLM E ℂ v` is a multi-layer distribution on
`Metric.sphere (0 : E) 1` of order at most `N`. -/
theorem isCanonicalSolution_fractionalHelmholtz_iff_isMultiLayer {σ : ℝ} (hσ : 0 < σ) (N : ℕ)
    (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution (isAdmissibleSymbol_fractionalHelmholtzSymbol σ (N + 1)) v ↔
      (TemperedDistribution.fourierPhysCLM E ℂ v).IsMultiLayer N :=
  isCanonicalSolution_iff_isMultiLayer
    (isAdmissibleSymbol_fractionalHelmholtzSymbol σ (N + 1))
    (hasSphereZeroSet_fractionalHelmholtzSymbol hσ (Nat.succ_ne_zero N))
    (hasUniformFlatnessOrder_fractionalHelmholtzSymbol hσ N) v

/-- **Fractional-to-Local Poly-Helmholtz Localization**: for `σ > 0` and `N : ℕ`, a tempered
distribution `v : 𝓢'(E, ℂ)` is a canonical solution of `(1 - (-Δ)^σ)^(N + 1) v = 0` if and only if
`v` solves the classical local poly-Helmholtz equation `((1 + Δ)^(N + 1)) v = 0` in `𝓢'(E, ℂ)`. -/
theorem isCanonicalSolution_fractionalHelmholtz_iff_one_add_laplacian_iterate_eq_zero {σ : ℝ}
    (hσ : 0 < σ) (N : ℕ) (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution (isAdmissibleSymbol_fractionalHelmholtzSymbol σ (N + 1)) v ↔
      ((ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) + LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ))^[N + 1]) v = 0 :=
  isCanonicalSolution_iff_one_add_laplacian_iterate_eq_zero
    (isAdmissibleSymbol_fractionalHelmholtzSymbol σ (N + 1))
    (hasSphereZeroSet_fractionalHelmholtzSymbol hσ (Nat.succ_ne_zero N))
    (hasUniformFlatnessOrder_fractionalHelmholtzSymbol hσ N) v

/-- **Second-Order Fractional Helmholtz Rigidity**: for `σ > 0`, a tempered distribution
`v : 𝓢'(E, ℂ)` is a canonical solution of `(1 - (-Δ)^σ)^2 v = 0` if and only if `v` solves the
second-order local Helmholtz equation `((1 + Δ)^2) v = 0` in `𝓢'(E, ℂ)`. -/
theorem isCanonicalSolution_fractionalHelmholtz_sq_iff_one_add_laplacian_sq {σ : ℝ} (hσ : 0 < σ)
    (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution (isAdmissibleSymbol_fractionalHelmholtzSymbol σ 2) v ↔
      ((ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) + LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ))^[2]) v = 0 :=
  isCanonicalSolution_fractionalHelmholtz_iff_one_add_laplacian_iterate_eq_zero hσ 1 v

/-- **First-Order Fractional Helmholtz Single-Layer Rigidity**: for `σ > 0`, a tempered distribution
`v : 𝓢'(E, ℂ)` is a canonical solution of `(1 - (-Δ)^σ) v = 0` if and only if its physics Fourier
transform `fourierPhysCLM E ℂ v` is a single-layer distribution on `Metric.sphere (0 : E) 1`,
extending fractional Helmholtz rigidity to arbitrary unbounded canonical tempered distributions. -/
theorem isCanonicalSolution_fractionalHelmholtz_one_iff_isSingleLayer {σ : ℝ} (hσ : 0 < σ)
    (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution (isAdmissibleSymbol_fractionalHelmholtzSymbol σ 1) v ↔
      (TemperedDistribution.fourierPhysCLM E ℂ v).IsSingleLayer :=
  (isCanonicalSolution_fractionalHelmholtz_iff_isMultiLayer hσ 0 v).trans
    (TemperedDistribution.isMultiLayer_zero_iff_isSingleLayer _)

/-- **First-Order Fractional-to-Classical Helmholtz Equivalence**: for `σ > 0`, a tempered
distribution `v : 𝓢'(E, ℂ)` is a canonical solution of `(1 - (-Δ)^σ) v = 0` if and only if `v`
solves `(1 + Δ) v = 0` in `𝓢'(E, ℂ)`. -/
theorem isCanonicalSolution_fractionalHelmholtz_one_iff_one_add_laplacian {σ : ℝ} (hσ : 0 < σ)
    (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution (isAdmissibleSymbol_fractionalHelmholtzSymbol σ 1) v ↔
      (ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) + LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ)) v = 0 := by
  simpa only [Nat.zero_add, Function.iterate_one] using
    isCanonicalSolution_fractionalHelmholtz_iff_one_add_laplacian_iterate_eq_zero hσ 0 v

/-- **Lizorkin Classification for Fractional Poly-Helmholtz Equations**: for `σ > 0` and `N : ℕ`,
a Lizorkin distribution `u : 𝒵'(E, ℂ)` solves `(1 - (-Δ)^σ)^(N + 1) u = 0` if and only if there
exists a unique multi-layer distribution `T : 𝓢'(E, ℂ)` of order at most `N` on
`Metric.sphere (0 : E) 1` whose inverse physics Fourier transform restricts to `u` on `𝒵(E)`. -/
theorem isLizorkinSolution_fractionalHelmholtz_iff_existsUnique_isMultiLayer {σ : ℝ} (hσ : 0 < σ)
    (N : ℕ) (u : TemperedDistribution.LizorkinDistribution E ℂ) :
    IsLizorkinSolution (isAdmissibleSymbol_fractionalHelmholtzSymbol σ (N + 1)) u ↔
      ∃! T : 𝓢'(E, ℂ), T.IsMultiLayer N ∧
        TemperedDistribution.toLizorkin (TemperedDistribution.fourierPhysInvCLM E ℂ T) = u :=
  isLizorkinSolution_iff_existsUnique_isMultiLayer
    (isAdmissibleSymbol_fractionalHelmholtzSymbol σ (N + 1))
    (hasSphereZeroSet_fractionalHelmholtzSymbol hσ (Nat.succ_ne_zero N))
    (hasUniformFlatnessOrder_fractionalHelmholtzSymbol hσ N) u

end FractionalHelmholtzRigidity

/-! ### 2. Higher-Order Logarithmic Laplacian Liouville Classification -/

section LogLaplacianClassification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Higher-Order Logarithmic Laplacian Multi-Layer Classification**: for `N : ℕ` and any tempered
distribution `v : 𝓢'(E, ℂ)` avoiding `0` in its frequency support, the Lizorkin restriction
`toLizorkin v` is annihilated by `(logLaplacianLizorkin E) ^ (N + 1)` if and only if
`fourierPhysCLM E ℂ v` is a multi-layer distribution on `Metric.sphere (0 : E) 1` of order at
most `N`. -/
theorem logLaplacianLizorkin_pow_toLizorkin_eq_zero_iff_isMultiLayer (N : ℕ) {v : 𝓢'(E, ℂ)}
    (h0 : (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v)) :
    ((TemperedDistribution.logLaplacianLizorkin E) ^ (N + 1))
        (TemperedDistribution.toLizorkin v) = 0 ↔
      (TemperedDistribution.fourierPhysCLM E ℂ v).IsMultiLayer N := by
  rw [← admissibleOpLizorkin_logLaplacianSymbol_eq_pow, ← isLizorkinSolution_iff,
    ← isCanonicalSolution_iff_isMultiLayer (isAdmissibleSymbol_logLaplacianSymbol (E := E) (N + 1))
      (hasSphereZeroSet_logLaplacianSymbol (Nat.succ_ne_zero N))
      (hasUniformFlatnessOrder_logLaplacianSymbol N) v,
    isCanonicalSolution_iff]
  exact ⟨fun hliz ↦ ⟨h0, hliz⟩, And.right⟩

/-- **Higher-Order Logarithmic Laplacian to Poly-Helmholtz Equivalence**: for `N : ℕ` and any
tempered distribution `v : 𝓢'(E, ℂ)` with `0 ∉ dsupport (fourierPhysCLM E ℂ v)`,
`((logLaplacianLizorkin E) ^ (N + 1)) (toLizorkin v) = 0` in `𝒵'(E, ℂ)` if and only if `v` solves
the local poly-Helmholtz equation `((1 + Δ)^(N + 1)) v = 0` in `𝓢'(E, ℂ)`. -/
theorem logLaplacianLizorkin_pow_toLizorkin_eq_zero_iff_one_add_laplacian_iterate_eq_zero (N : ℕ)
    {v : 𝓢'(E, ℂ)}
    (h0 : (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v)) :
    ((TemperedDistribution.logLaplacianLizorkin E) ^ (N + 1))
        (TemperedDistribution.toLizorkin v) = 0 ↔
      ((ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) +
        LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ))^[N + 1]) v = 0 := by
  rw [logLaplacianLizorkin_pow_toLizorkin_eq_zero_iff_isMultiLayer N h0,
    ← TemperedDistribution.isMultiLayer_fourierPhysCLM_iff_one_add_laplacian_iterate_eq_zero]

/-- **Intrinsic Lizorkin Classification for `(log(-Δ))^(N + 1) u = 0`**: for `N : ℕ` and any
Lizorkin distribution `u : 𝒵'(E, ℂ)` (with no support assumption), `((logLaplacianLizorkin E) ^
(N + 1)) u = 0` if and only if there exists a unique multi-layer distribution `T : 𝓢'(E, ℂ)` of
order at most `N` on `Metric.sphere (0 : E) 1` whose inverse physics Fourier transform restricts to
`u` on `𝒵(E)`. -/
theorem logLaplacianLizorkin_pow_eq_zero_iff_existsUnique_isMultiLayer (N : ℕ)
    (u : TemperedDistribution.LizorkinDistribution E ℂ) :
    ((TemperedDistribution.logLaplacianLizorkin E) ^ (N + 1)) u = 0 ↔
      ∃! T : 𝓢'(E, ℂ), T.IsMultiLayer N ∧
        TemperedDistribution.toLizorkin (TemperedDistribution.fourierPhysInvCLM E ℂ T) = u := by
  rw [← admissibleOpLizorkin_logLaplacianSymbol_eq_pow, ← isLizorkinSolution_iff]
  exact isLizorkinSolution_iff_existsUnique_isMultiLayer
    (isAdmissibleSymbol_logLaplacianSymbol (E := E) (N + 1))
    (hasSphereZeroSet_logLaplacianSymbol (Nat.succ_ne_zero N))
    (hasUniformFlatnessOrder_logLaplacianSymbol N) u

/-- **First-Order Logarithmic Laplacian Single-Layer Classification**: for `v : 𝓢'(E, ℂ)` avoiding
`0` in its frequency support, `logLaplacianLizorkin E (toLizorkin v) = 0` if and only if
`fourierPhysCLM E ℂ v` is a single-layer distribution on `Metric.sphere (0 : E) 1`. -/
theorem logLaplacianLizorkin_toLizorkin_eq_zero_iff_isSingleLayer {v : 𝓢'(E, ℂ)}
    (h0 : (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v)) :
    TemperedDistribution.logLaplacianLizorkin E (TemperedDistribution.toLizorkin v) = 0 ↔
      (TemperedDistribution.fourierPhysCLM E ℂ v).IsSingleLayer := by
  simpa only [Nat.zero_add, pow_one, TemperedDistribution.isMultiLayer_zero_iff_isSingleLayer]
    using logLaplacianLizorkin_pow_toLizorkin_eq_zero_iff_isMultiLayer 0 h0

/-- **First-Order Logarithmic Laplacian to Classical Helmholtz Equivalence**: for `v : 𝓢'(E, ℂ)`
avoiding `0` in its frequency support, `logLaplacianLizorkin E (toLizorkin v) = 0` in `𝒵'(E, ℂ)` if
and only if `(1 + Δ) v = 0` in `𝓢'(E, ℂ)`. -/
theorem logLaplacianLizorkin_toLizorkin_eq_zero_iff_one_add_laplacian {v : 𝓢'(E, ℂ)}
    (h0 : (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v)) :
    TemperedDistribution.logLaplacianLizorkin E (TemperedDistribution.toLizorkin v) = 0 ↔
      (ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) + LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ)) v = 0 := by
  simpa only [Nat.zero_add, pow_one, Function.iterate_one] using
    logLaplacianLizorkin_pow_toLizorkin_eq_zero_iff_one_add_laplacian_iterate_eq_zero 0 h0

/-- **Sharpness of the zero-frequency support hypothesis**: without `0 ∉ dsupport (𝓕_phys v)`,
the constant tempered distribution `v = fourierPhysInvCLM E ℂ (delta 0)` satisfies
`((logLaplacianLizorkin E) ^ (N + 1)) (toLizorkin v) = 0` in `𝒵'(E, ℂ)` (since `toLizorkin v = 0`),
yet `fourierPhysCLM E ℂ v` is not a multi-layer distribution on `Metric.sphere (0 : E) 1` and
`((1 + Δ)^(N + 1)) v ≠ 0` in `𝓢'(E, ℂ)`. -/
theorem exists_logLaplacianLizorkin_pow_eq_zero_and_one_add_laplacian_ne_zero (N : ℕ) :
    ∃ v : 𝓢'(E, ℂ),
      ((TemperedDistribution.logLaplacianLizorkin E) ^ (N + 1))
          (TemperedDistribution.toLizorkin v) = 0 ∧
        ¬ (TemperedDistribution.fourierPhysCLM E ℂ v).IsMultiLayer N ∧
        ((ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) +
          LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ))^[N + 1]) v ≠ 0 := by
  let v : 𝓢'(E, ℂ) := TemperedDistribution.fourierPhysInvCLM E ℂ (TemperedDistribution.delta 0)
  have hfour : TemperedDistribution.fourierPhysCLM E ℂ v = TemperedDistribution.delta 0 :=
    TemperedDistribution.fourierPhysCLM_fourierPhysInvCLM E ℂ (TemperedDistribution.delta 0)
  have hsupp : Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v) = {0} := by
    rw [hfour]
    exact Distribution.TemperedDistribution.dsupport_delta (0 : E)
  have hliz0 : TemperedDistribution.toLizorkin v = 0 :=
    TemperedDistribution.toLizorkin_eq_zero_iff_dsupport_fourierPhysCLM_subset_zero.mpr hsupp.subset
  have hnot_ml : ¬ (TemperedDistribution.fourierPhysCLM E ℂ v).IsMultiLayer N := fun hml ↦
    hml.zero_notMem_dsupport (hsupp ▸ Set.mem_singleton (0 : E))
  refine ⟨v, by rw [hliz0, map_zero], hnot_ml, ?_⟩
  rwa [Ne, TemperedDistribution.isMultiLayer_fourierPhysCLM_iff_one_add_laplacian_iterate_eq_zero]

end LogLaplacianClassification

/-! ### 3. Bernstein Poly-Helmholtz Liouville Classification -/

section BernsteinHelmholtzClassification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Bernstein Poly-Helmholtz Multi-Layer Classification**: for any non-constant Bernstein
function `f : ℝ → ℝ` on `[0, ∞)` and `N : ℕ`, a tempered distribution `v : 𝓢'(E, ℂ)` is a canonical
solution of `(f(-Δ) - f(1))^(N + 1) v = 0` if and only if `fourierPhysCLM E ℂ v` is a multi-layer
distribution on `Metric.sphere (0 : E) 1` of order at most `N`. -/
theorem isCanonicalSolution_bernsteinHelmholtz_iff_isMultiLayer {f : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0) (N : ℕ) (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution (isAdmissibleSymbol_bernsteinHelmholtzSymbol hf (N + 1)) v ↔
      (TemperedDistribution.fourierPhysCLM E ℂ v).IsMultiLayer N :=
  isCanonicalSolution_iff_isMultiLayer
    (isAdmissibleSymbol_bernsteinHelmholtzSymbol hf (N + 1))
    (hasSphereZeroSet_bernsteinHelmholtzSymbol hf hnc (Nat.succ_ne_zero N))
    (hasUniformFlatnessOrder_bernsteinHelmholtzSymbol hf hnc N) v

/-- **Bernstein-to-Local Poly-Helmholtz Localization**: for any non-constant Bernstein function
`f : ℝ → ℝ` on `[0, ∞)` and `N : ℕ`, a tempered distribution `v : 𝓢'(E, ℂ)` is a canonical solution
of `(f(-Δ) - f(1))^(N + 1) v = 0` if and only if `((1 + Δ)^(N + 1)) v = 0` in `𝓢'(E, ℂ)`. -/
theorem isCanonicalSolution_bernsteinHelmholtz_iff_one_add_laplacian_iterate_eq_zero {f : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0) (N : ℕ) (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution (isAdmissibleSymbol_bernsteinHelmholtzSymbol hf (N + 1)) v ↔
      ((ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) + LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ))^[N + 1]) v = 0 :=
  isCanonicalSolution_iff_one_add_laplacian_iterate_eq_zero
    (isAdmissibleSymbol_bernsteinHelmholtzSymbol hf (N + 1))
    (hasSphereZeroSet_bernsteinHelmholtzSymbol hf hnc (Nat.succ_ne_zero N))
    (hasUniformFlatnessOrder_bernsteinHelmholtzSymbol hf hnc N) v

/-- **Lizorkin Classification for Bernstein Poly-Helmholtz Equations**: for any non-constant
Bernstein function `f : ℝ → ℝ` on `[0, ∞)` and `N : ℕ`, a Lizorkin distribution `u : 𝒵'(E, ℂ)`
solves `(f(-Δ) - f(1))^(N + 1) u = 0` if and only if there exists a unique multi-layer distribution
`T : 𝓢'(E, ℂ)` of order at most `N` on `Metric.sphere (0 : E) 1` whose inverse physics Fourier
transform restricts to `u` on `𝒵(E)`. -/
theorem isLizorkinSolution_bernsteinHelmholtz_iff_existsUnique_isMultiLayer {f : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0) (N : ℕ)
    (u : TemperedDistribution.LizorkinDistribution E ℂ) :
    IsLizorkinSolution (isAdmissibleSymbol_bernsteinHelmholtzSymbol hf (N + 1)) u ↔
      ∃! T : 𝓢'(E, ℂ), T.IsMultiLayer N ∧
        TemperedDistribution.toLizorkin (TemperedDistribution.fourierPhysInvCLM E ℂ T) = u :=
  isLizorkinSolution_iff_existsUnique_isMultiLayer
    (isAdmissibleSymbol_bernsteinHelmholtzSymbol hf (N + 1))
    (hasSphereZeroSet_bernsteinHelmholtzSymbol hf hnc (Nat.succ_ne_zero N))
    (hasUniformFlatnessOrder_bernsteinHelmholtzSymbol hf hnc N) u

/-- **Normalized Bernstein Poly-Helmholtz Multi-Layer Classification**: for any non-constant
Bernstein function `f : ℝ → ℝ` satisfying `f 1 = 1` and `N : ℕ`, canonical tempered solutions of
`(f(-Δ) - 1)^(N + 1) v = 0` are characterized by `(fourierPhysCLM E ℂ v).IsMultiLayer N`. -/
theorem isCanonicalSolution_bernstein_sub_one_pow_iff_isMultiLayer {f : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0) (hf1 : f 1 = 1) (N : ℕ)
    (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution (isAdmissibleSymbol_bernstein_sub_one_pow hf (N + 1)) v ↔
      (TemperedDistribution.fourierPhysCLM E ℂ v).IsMultiLayer N :=
  isCanonicalSolution_iff_isMultiLayer
    (isAdmissibleSymbol_bernstein_sub_one_pow hf (N + 1))
    (hasSphereZeroSet_bernstein_sub_one_pow hf hnc hf1 (Nat.succ_ne_zero N))
    (hasUniformFlatnessOrder_bernstein_sub_one_pow hf hnc hf1 N) v

/-- **Normalized Bernstein-to-Local Poly-Helmholtz Equivalence**: for any non-constant Bernstein
function `f : ℝ → ℝ` satisfying `f 1 = 1` and `N : ℕ`, `v : 𝓢'(E, ℂ)` is a canonical solution of
`(f(-Δ) - 1)^(N + 1) v = 0` if and only if `((1 + Δ)^(N + 1)) v = 0` in `𝓢'(E, ℂ)`. -/
theorem isCanonicalSolution_bernstein_sub_one_pow_iff_one_add_laplacian_iterate_eq_zero
    {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0)
    (hf1 : f 1 = 1) (N : ℕ) (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution (isAdmissibleSymbol_bernstein_sub_one_pow hf (N + 1)) v ↔
      ((ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) + LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ))^[N + 1]) v = 0 :=
  isCanonicalSolution_iff_one_add_laplacian_iterate_eq_zero
    (isAdmissibleSymbol_bernstein_sub_one_pow hf (N + 1))
    (hasSphereZeroSet_bernstein_sub_one_pow hf hnc hf1 (Nat.succ_ne_zero N))
    (hasUniformFlatnessOrder_bernstein_sub_one_pow hf hnc hf1 N) v

/-- **First-Order Bernstein Helmholtz Single-Layer Rigidity**: for any non-constant Bernstein
function `f : ℝ → ℝ` on `[0, ∞)`, `v : 𝓢'(E, ℂ)` is a canonical solution of `(f(-Δ) - f(1)) v = 0`
if and only if `fourierPhysCLM E ℂ v` is a single-layer distribution on `Metric.sphere (0 : E) 1`,
removing boundedness assumptions from general Bernstein Helmholtz localization. -/
theorem isCanonicalSolution_bernsteinHelmholtz_one_iff_isSingleLayer {f : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0) (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution (isAdmissibleSymbol_bernsteinHelmholtzSymbol hf 1) v ↔
      (TemperedDistribution.fourierPhysCLM E ℂ v).IsSingleLayer :=
  (isCanonicalSolution_bernsteinHelmholtz_iff_isMultiLayer hf hnc 0 v).trans
    (TemperedDistribution.isMultiLayer_zero_iff_isSingleLayer _)

/-- **First-Order Bernstein-to-Classical Helmholtz Equivalence**: for any non-constant Bernstein
function `f : ℝ → ℝ` on `[0, ∞)`, `v : 𝓢'(E, ℂ)` is a canonical solution of `(f(-Δ) - f(1)) v = 0`
if and only if `(1 + Δ) v = 0` in `𝓢'(E, ℂ)`. -/
theorem isCanonicalSolution_bernsteinHelmholtz_one_iff_one_add_laplacian {f : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0) (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution (isAdmissibleSymbol_bernsteinHelmholtzSymbol hf 1) v ↔
      (ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) + LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ)) v = 0 := by
  simpa only [Nat.zero_add, Function.iterate_one] using
    isCanonicalSolution_bernsteinHelmholtz_iff_one_add_laplacian_iterate_eq_zero hf hnc 0 v

end BernsteinHelmholtzClassification

/-! ### 4. Explicit Multi-Layer Wave Hierarchy and Strict Order Sharpness -/

/-- Explicit physical-space multi-layer wave distribution of radial jet order `N` in direction
`e : E`, defined as the inverse physics Fourier transform of `(∂_r)^N δ_e`. -/
def multiLayerWaveSol (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (N : ℕ) (e : E) : 𝓢'(E, ℂ) :=
  TemperedDistribution.fourierPhysInvCLM E ℂ
    ((TemperedDistribution.sphereRadialDerivCLM E)^[N] (TemperedDistribution.delta e))

/-- Definitional unfolding of `multiLayerWaveSol`. -/
theorem multiLayerWaveSol_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (N : ℕ) (e : E) :
    multiLayerWaveSol E N e =
      TemperedDistribution.fourierPhysInvCLM E ℂ
        ((TemperedDistribution.sphereRadialDerivCLM E)^[N] (TemperedDistribution.delta e)) := rfl

section MultiLayerWaveHierarchy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

@[simp, grind =]
theorem fourierPhysCLM_multiLayerWaveSol (N : ℕ) (e : E) :
    TemperedDistribution.fourierPhysCLM E ℂ (multiLayerWaveSol E N e) =
      (TemperedDistribution.sphereRadialDerivCLM E)^[N] (TemperedDistribution.delta e) := by
  rw [multiLayerWaveSol_def, TemperedDistribution.fourierPhysCLM_fourierPhysInvCLM]

/-- For `e ∈ Metric.sphere (0 : E) 1` and `N : ℕ`, the physics Fourier transform of
`multiLayerWaveSol E N e` belongs to `IsMultiLayer N`. -/
theorem isMultiLayer_fourierPhysCLM_multiLayerWaveSol {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    (TemperedDistribution.fourierPhysCLM E ℂ (multiLayerWaveSol E N e)).IsMultiLayer N := by
  rw [fourierPhysCLM_multiLayerWaveSol]
  exact TemperedDistribution.isMultiLayer_iterate_sphereRadialDerivCLM_delta he N

/-- For `e ∈ Metric.sphere (0 : E) 1` and `N : ℕ`, `0` does not belong to the frequency support of
`multiLayerWaveSol E N e`. -/
theorem zero_notMem_dsupport_fourierPhysCLM_multiLayerWaveSol {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    (0 : E) ∉ Distribution.dsupport
      (TemperedDistribution.fourierPhysCLM E ℂ (multiLayerWaveSol E N e)) :=
  (isMultiLayer_fourierPhysCLM_multiLayerWaveSol he N).zero_notMem_dsupport

/-- For `e ∈ Metric.sphere (0 : E) 1` and `N : ℕ`, the physics Fourier transform of
`multiLayerWaveSol E (N + 1) e` does not belong to `IsMultiLayer N`. -/
theorem not_isMultiLayer_fourierPhysCLM_succ_multiLayerWaveSol {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    ¬ (TemperedDistribution.fourierPhysCLM E ℂ (multiLayerWaveSol E (N + 1) e)).IsMultiLayer N := by
  rw [fourierPhysCLM_multiLayerWaveSol]
  exact TemperedDistribution.not_isMultiLayer_succ_iterate_sphereRadialDerivCLM_delta he N

/-- For `e ∈ Metric.sphere (0 : E) 1` and `N : ℕ`, `multiLayerWaveSol E N e` has nonzero Lizorkin
restriction in `𝒵'(E, ℂ)`. -/
theorem toLizorkin_multiLayerWaveSol_ne_zero {e : E} (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    TemperedDistribution.toLizorkin (multiLayerWaveSol E N e) ≠ 0 := by
  intro h0
  have hzero_supp : (0 : E) ∉
      Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ (0 : 𝓢'(E, ℂ))) := by
    rw [map_zero, Distribution.notMem_dsupport_iff]
    exact ⟨Set.univ, fun _ _ ↦ rfl, isOpen_univ, mem_univ 0⟩
  have hv0 : multiLayerWaveSol E N e = 0 :=
    TemperedDistribution.eq_of_toLizorkin_eq_of_zero_notMem_dsupport_fourierPhysCLM
      (by rwa [map_zero]) (zero_notMem_dsupport_fourierPhysCLM_multiLayerWaveSol he N) hzero_supp
  cases N with
  | zero =>
    have hdelta0 : (TemperedDistribution.delta e : 𝓢'(E, ℂ)) = 0 := by
      simpa [fourierPhysCLM_multiLayerWaveSol] using
        congrArg (TemperedDistribution.fourierPhysCLM E ℂ) hv0
    have hmem : e ∈ Distribution.dsupport (TemperedDistribution.delta e : 𝓢'(E, ℂ)) := by
      rw [Distribution.TemperedDistribution.dsupport_delta]
      exact Set.mem_singleton e
    rw [hdelta0, (TemperedDistribution.dsupport_eq_empty_iff (0 : 𝓢'(E, ℂ))).mpr rfl] at hmem
    exact hmem
  | succ k =>
    refine not_isMultiLayer_fourierPhysCLM_succ_multiLayerWaveSol he k ?_
    rw [hv0, map_zero]
    exact (TemperedDistribution.multiLayerSubmodule E k).zero_mem

/-- For `σ > 0`, `e ∈ Metric.sphere (0 : E) 1`, and `N : ℕ`, `multiLayerWaveSol E N e` is a
canonical solution of `(1 - (-Δ)^σ)^(N + 1) v = 0`. -/
theorem isCanonicalSolution_fractionalHelmholtz_multiLayerWaveSol {σ : ℝ} (hσ : 0 < σ) {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    IsCanonicalSolution (isAdmissibleSymbol_fractionalHelmholtzSymbol σ (N + 1))
      (multiLayerWaveSol E N e) :=
  (isCanonicalSolution_fractionalHelmholtz_iff_isMultiLayer hσ N _).mpr
    (isMultiLayer_fourierPhysCLM_multiLayerWaveSol he N)

/-- For `e ∈ Metric.sphere (0 : E) 1` and `N : ℕ`, `toLizorkin (multiLayerWaveSol E N e)` solves
`((logLaplacianLizorkin E) ^ (N + 1)) u = 0` in `𝒵'(E, ℂ)`. -/
theorem logLaplacianLizorkin_pow_multiLayerWaveSol_eq_zero {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    ((TemperedDistribution.logLaplacianLizorkin E) ^ (N + 1))
      (TemperedDistribution.toLizorkin (multiLayerWaveSol E N e)) = 0 :=
  (logLaplacianLizorkin_pow_toLizorkin_eq_zero_iff_isMultiLayer N
    (zero_notMem_dsupport_fourierPhysCLM_multiLayerWaveSol he N)).mpr
    (isMultiLayer_fourierPhysCLM_multiLayerWaveSol he N)

/-- For any non-constant Bernstein function `f : ℝ → ℝ`, `e ∈ Metric.sphere (0 : E) 1`, and
`N : ℕ`, `multiLayerWaveSol E N e` is a canonical solution of `(f(-Δ) - f(1))^(N + 1) v = 0`. -/
theorem isCanonicalSolution_bernsteinHelmholtz_multiLayerWaveSol {f : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0) {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    IsCanonicalSolution (isAdmissibleSymbol_bernsteinHelmholtzSymbol hf (N + 1))
      (multiLayerWaveSol E N e) :=
  (isCanonicalSolution_bernsteinHelmholtz_iff_isMultiLayer hf hnc N _).mpr
    (isMultiLayer_fourierPhysCLM_multiLayerWaveSol he N)

/-- For any non-constant Bernstein function `f : ℝ → ℝ` with `f 1 = 1`,
`e ∈ Metric.sphere (0 : E) 1`, and `N : ℕ`, `multiLayerWaveSol E N e` is a canonical solution of
`(f(-Δ) - 1)^(N + 1) v = 0`. -/
theorem isCanonicalSolution_bernstein_sub_one_pow_multiLayerWaveSol {f : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0) (hf1 : f 1 = 1) {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    IsCanonicalSolution (isAdmissibleSymbol_bernstein_sub_one_pow hf (N + 1))
      (multiLayerWaveSol E N e) :=
  (isCanonicalSolution_bernstein_sub_one_pow_iff_isMultiLayer hf hnc hf1 N _).mpr
    (isMultiLayer_fourierPhysCLM_multiLayerWaveSol he N)

/-- For `e ∈ Metric.sphere (0 : E) 1` and `N : ℕ`, `multiLayerWaveSol E N e` solves the local
poly-Helmholtz equation `((1 + Δ)^(N + 1)) v = 0` in `𝓢'(E, ℂ)`. -/
theorem one_add_laplacian_iterate_multiLayerWaveSol_eq_zero {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    ((ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) + LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ))^[N + 1])
      (multiLayerWaveSol E N e) = 0 :=
  (TemperedDistribution.isMultiLayer_fourierPhysCLM_iff_one_add_laplacian_iterate_eq_zero N _).mpr
    (isMultiLayer_fourierPhysCLM_multiLayerWaveSol he N)

/-- **Strict Order Sharpness for Fractional Poly-Helmholtz Equations**: for `σ > 0`,
`e ∈ Metric.sphere (0 : E) 1`, and `N : ℕ`, `multiLayerWaveSol E (N + 1) e` solves
`(1 - (-Δ)^σ)^(N + 2) v = 0` but is NOT a canonical solution of `(1 - (-Δ)^σ)^(N + 1) v = 0`. -/
theorem not_isCanonicalSolution_fractionalHelmholtz_succ_multiLayerWaveSol {σ : ℝ} (hσ : 0 < σ)
    {e : E} (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    ¬ IsCanonicalSolution (isAdmissibleSymbol_fractionalHelmholtzSymbol σ (N + 1))
      (multiLayerWaveSol E (N + 1) e) := by
  rw [isCanonicalSolution_fractionalHelmholtz_iff_isMultiLayer hσ N]
  exact not_isMultiLayer_fourierPhysCLM_succ_multiLayerWaveSol he N

/-- **Strict Order Sharpness for Higher-Order Logarithmic Laplacians**: for
`e ∈ Metric.sphere (0 : E) 1` and `N : ℕ`, `toLizorkin (multiLayerWaveSol E (N + 1) e)` is
annihilated by `(logLaplacianLizorkin E) ^ (N + 2)` but NOT by
`(logLaplacianLizorkin E) ^ (N + 1)`. -/
theorem logLaplacianLizorkin_pow_succ_multiLayerWaveSol_ne_zero {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    ((TemperedDistribution.logLaplacianLizorkin E) ^ (N + 1))
      (TemperedDistribution.toLizorkin (multiLayerWaveSol E (N + 1) e)) ≠ 0 := by
  rw [Ne, logLaplacianLizorkin_pow_toLizorkin_eq_zero_iff_isMultiLayer N
    (zero_notMem_dsupport_fourierPhysCLM_multiLayerWaveSol he (N + 1))]
  exact not_isMultiLayer_fourierPhysCLM_succ_multiLayerWaveSol he N

/-- **Strict Order Sharpness for Bernstein Poly-Helmholtz Equations**: for any non-constant
Bernstein function `f : ℝ → ℝ`, `e ∈ Metric.sphere (0 : E) 1`, and `N : ℕ`,
`multiLayerWaveSol E (N + 1) e` solves `(f(-Δ) - f(1))^(N + 2) v = 0` but is NOT a canonical
solution of `(f(-Δ) - f(1))^(N + 1) v = 0`. -/
theorem not_isCanonicalSolution_bernsteinHelmholtz_succ_multiLayerWaveSol {f : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0) {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    ¬ IsCanonicalSolution (isAdmissibleSymbol_bernsteinHelmholtzSymbol hf (N + 1))
      (multiLayerWaveSol E (N + 1) e) := by
  rw [isCanonicalSolution_bernsteinHelmholtz_iff_isMultiLayer hf hnc N]
  exact not_isMultiLayer_fourierPhysCLM_succ_multiLayerWaveSol he N

/-- **Strict Order Sharpness for Normalized Bernstein Poly-Helmholtz Equations**: for any
non-constant Bernstein function `f : ℝ → ℝ` with `f 1 = 1`, `e ∈ Metric.sphere (0 : E) 1`, and
`N : ℕ`, `multiLayerWaveSol E (N + 1) e` solves `(f(-Δ) - 1)^(N + 2) v = 0` but is NOT a canonical
solution of `(f(-Δ) - 1)^(N + 1) v = 0`. -/
theorem not_isCanonicalSolution_bernstein_sub_one_pow_succ_multiLayerWaveSol {f : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0) (hf1 : f 1 = 1) {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    ¬ IsCanonicalSolution (isAdmissibleSymbol_bernstein_sub_one_pow hf (N + 1))
      (multiLayerWaveSol E (N + 1) e) := by
  rw [isCanonicalSolution_bernstein_sub_one_pow_iff_isMultiLayer hf hnc hf1 N]
  exact not_isMultiLayer_fourierPhysCLM_succ_multiLayerWaveSol he N

/-- **Strict Order Sharpness for Local Poly-Helmholtz Operators**: for
`e ∈ Metric.sphere (0 : E) 1` and `N : ℕ`, `multiLayerWaveSol E (N + 1) e` is annihilated by
`(1 + Δ)^(N + 2)` in `𝓢'(E, ℂ)` but NOT by `(1 + Δ)^(N + 1)`. -/
theorem one_add_laplacian_iterate_succ_multiLayerWaveSol_ne_zero {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    ((ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) + LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ))^[N + 1])
      (multiLayerWaveSol E (N + 1) e) ≠ 0 := by
  rw [Ne, TemperedDistribution.isMultiLayer_fourierPhysCLM_iff_one_add_laplacian_iterate_eq_zero]
  exact not_isMultiLayer_fourierPhysCLM_succ_multiLayerWaveSol he N

end MultiLayerWaveHierarchy

/-- **Euclidean Strict Multi-Layer Solution Hierarchy (`Euc d`, `d ≥ 1`)**: for every positive
dimension `d` and order `N : ℕ`, the explicit wave distribution
`v = multiLayerWaveSol (Euc d) (N + 1) (EuclideanSpace.basisFun (Fin d) ℝ 0)` defines a nonzero
Lizorkin distribution on `Euc d` that simultaneously solves the half-Laplacian poly-Helmholtz
equation `(1 - (-Δ)^(1/2))^(N + 2) v = 0`, the `(N + 2)`-nd logarithmic Laplacian equation
`((log(-Δ))^(N + 2)) (toLizorkin v) = 0`, the normalized exponential Bernstein equation
`(normalizedExpBernstein(-Δ) - 1)^(N + 2) v = 0`, and the local poly-Helmholtz equation
`((1 + Δ)^(N + 2)) v = 0`, while strictly failing each of the corresponding order-`(N + 1)`
equations. -/
theorem exists_strict_multiLayer_solution_hierarchy_euclidean (d : ℕ) [NeZero d] (N : ℕ) :
    ∃ v : 𝓢'(Euc d, ℂ),
      v = multiLayerWaveSol (Euc d) (N + 1) (EuclideanSpace.basisFun (Fin d) ℝ 0) ∧
      TemperedDistribution.toLizorkin v ≠ 0 ∧
      (IsCanonicalSolution (isAdmissibleSymbol_fractionalHelmholtzSymbol (1 / 2) (N + 2)) v ∧
        ¬ IsCanonicalSolution (isAdmissibleSymbol_fractionalHelmholtzSymbol (1 / 2) (N + 1)) v) ∧
      (((TemperedDistribution.logLaplacianLizorkin (Euc d)) ^ (N + 2))
          (TemperedDistribution.toLizorkin v) = 0 ∧
        ((TemperedDistribution.logLaplacianLizorkin (Euc d)) ^ (N + 1))
          (TemperedDistribution.toLizorkin v) ≠ 0) ∧
      (IsCanonicalSolution
          (isAdmissibleSymbol_bernstein_sub_one_pow isBernsteinFunction_normalizedExpBernstein
            (N + 2)) v ∧
        ¬ IsCanonicalSolution
          (isAdmissibleSymbol_bernstein_sub_one_pow isBernsteinFunction_normalizedExpBernstein
            (N + 1)) v) ∧
      (((ContinuousLinearMap.id ℂ 𝓢'(Euc d, ℂ) +
          LineDeriv.laplacianCLM ℂ (Euc d) 𝓢'(Euc d, ℂ))^[N + 2]) v = 0 ∧
        ((ContinuousLinearMap.id ℂ 𝓢'(Euc d, ℂ) +
          LineDeriv.laplacianCLM ℂ (Euc d) 𝓢'(Euc d, ℂ))^[N + 1]) v ≠ 0) := by
  let e₀ : Euc d := EuclideanSpace.basisFun (Fin d) ℝ 0
  have he₀ : e₀ ∈ Metric.sphere (0 : Euc d) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 0
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  exact ⟨multiLayerWaveSol (Euc d) (N + 1) e₀, rfl,
    toLizorkin_multiLayerWaveSol_ne_zero he₀ (N + 1),
    ⟨isCanonicalSolution_fractionalHelmholtz_multiLayerWaveSol hhalf he₀ (N + 1),
      not_isCanonicalSolution_fractionalHelmholtz_succ_multiLayerWaveSol hhalf he₀ N⟩,
    ⟨logLaplacianLizorkin_pow_multiLayerWaveSol_eq_zero he₀ (N + 1),
      logLaplacianLizorkin_pow_succ_multiLayerWaveSol_ne_zero he₀ N⟩,
    ⟨isCanonicalSolution_bernstein_sub_one_pow_multiLayerWaveSol
        isBernsteinFunction_normalizedExpBernstein exists_ne_normalizedExpBernstein
        normalizedExpBernstein_one he₀ (N + 1),
      not_isCanonicalSolution_bernstein_sub_one_pow_succ_multiLayerWaveSol
        isBernsteinFunction_normalizedExpBernstein exists_ne_normalizedExpBernstein
        normalizedExpBernstein_one he₀ N⟩,
    ⟨one_add_laplacian_iterate_multiLayerWaveSol_eq_zero he₀ (N + 1),
      one_add_laplacian_iterate_succ_multiLayerWaveSol_ne_zero he₀ N⟩⟩

end Papers.arxiv_2607_00863
