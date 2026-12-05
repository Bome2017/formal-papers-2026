module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Dynamics.Semigroup.Koopman
public import Papers.arxiv_2603_06872.MercerProjection

import PaperLib.Analysis.IntegralEquation.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2603_06872.KernelGallery
import Papers.arxiv_2603_06872.KernelUnification
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Repaired Mercer Spectral Convergence, Unit-Interval Witness, and Counterexamples

Formalization of repaired Mercer spectral convergence, 1D Koopman eigenspace scalar convergence,
unit-interval Legendre witnesses, and finite-rank and Green's-convolution single-mode
counterexamples for Section 3.2 of Hamzi, Owhadi, and Vaidya (`arXiv:2603.06872v1`, lines 598–679)
under standard Lean axioms:
1. **Repaired Mercer spectral convergence**: orthonormal eigenbasis of `Lp ℝ 2 μ` (`ν i ≥ 0`),
   orthogonality to `ker T_K`, positive-mode `HasSum`, and 1D Koopman eigenspace scalar convergence.
2. **Unit-interval witness & finite-rank counterexample**: `unitIccLebesgue` on `[0, 1]`,
   `unitIccRankTwoKernel`, and `unitIccDistinctKernel` (`ker T_K ≠ ⊥`, single-mode failure).
3. **Green's-convolution counterexample**: `unitIccGreenKernel` (`(1 / 2) exp(-|x - y|)` for
   `L φ = φ' - φ`) contains `φExp(x) = exp x` in its RKHS (`φExpRKHS`), satisfies
   `T_K φExpLp ≠ μ • φExpLp`, and admits no scaled `T_K`-eigenvectors converging to `φExpLp`.

## Main declarations

- `Papers.arxiv_2603_06872.mercer_hasSum_of_hilbertBasis`,
  `Papers.arxiv_2603_06872.mercer_spectral_convergence`,
  `Papers.arxiv_2603_06872.mercer_spectral_convergence_koopmanGenEigenfunction`,
  `Papers.arxiv_2603_06872.scalar_convergence_of_tendsto_in_oneDim_eigenspace`,
  `Papers.arxiv_2603_06872.scalar_convergence_of_koopman_eigenspace`.
- `Papers.arxiv_2603_06872.unitIccLebesgue`, `Papers.arxiv_2603_06872.unitIccRankTwoKernel`,
  `Papers.arxiv_2603_06872.orthonormal_unitIccModeLp`,
  `Papers.arxiv_2603_06872.mercer_koopman_unitIcc_rankTwo_witness`,
  `Papers.arxiv_2603_06872.ker_hilbertSchmidtIntegralCLM_unitIccDistinctKernel_ne_bot`,
  `Papers.arxiv_2603_06872.spectral_convergence_single_mode_counterexample`.
- `Papers.arxiv_2603_06872.unitIccGreenKernel`, `Papers.arxiv_2603_06872.φExp`,
  `Papers.arxiv_2603_06872.φExpLp`, `Papers.arxiv_2603_06872.φExpRKHS`,
  `Papers.arxiv_2603_06872.unitIccGreenKernel_eq_greenIntegral`,
  `Papers.arxiv_2603_06872.posSemidef_unitIccGreenKernel`,
  `Papers.arxiv_2603_06872.hilbertSchmidtIntegralCLM_unitIccGreenKernel_φExpLp`,
  `Papers.arxiv_2603_06872.spectral_convergence_greenKernel_single_mode_counterexample`.

## Source correspondence
Corresponds to `main_koopman.tex` (`arXiv:2603.06872v1`), Section 3.2
(`\label{lem:MercerKoopman}`, lines 598–615; `\label{thm:spectral-convergence}`, lines 619–679):
`mercer_hasSum_of_hilbertBasis`, `mercer_spectral_convergence`,
`mercer_spectral_convergence_koopmanGenEigenfunction`, `scalar_convergence_of_koopman_eigenspace`,
`mercer_koopman_unitIcc_rankTwo_witness`, `spectral_convergence_single_mode_counterexample`,
`unitIccGreenKernel`, `spectral_convergence_greenKernel_single_mode_counterexample`.

## Formalization Notes
In `main_koopman.tex` (`arXiv:2603.06872v1`),
`\label{thm:spectral-convergence}` (lines 633–636, 646, 667–676) asserts `μ_n > 0` for all Mercer
modes on `L²(Ω, μ)` and single-mode convergence `c_k ψ_{n_k} → φ_λ` in `L²(Ω, μ)` for every
`φ_λ ∈ H_K`. On `[0, 1]` with `unitIccLebesgue`, `unitIccDistinctKernel` has `ker T_K ≠ ⊥`
(`ker_hilbertSchmidtIntegralCLM_unitIccDistinctKernel_ne_bot`) and refutes single-mode convergence
(`spectral_convergence_single_mode_counterexample`), while `unitIccGreenKernel`
(`(1 / 2) exp(-|x - y|)` for `L φ = φ' - φ`) contains `φExp(x) = exp x` in its RKHS and admits no
scaled `T_K`-eigenvectors converging in `L²` to `φExpLp`
(`spectral_convergence_greenKernel_single_mode_counterexample`). The repaired theorem
(`mercer_spectral_convergence`) proves orthogonality to `ker T_K` and positive-mode `HasSum`.
-/

public section
noncomputable section
namespace Papers.arxiv_2603_06872
open MeasureTheory Filter Finset Function Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Matrix

/-! ### 1. Repaired Mercer Spectral Convergence and Koopman Eigenspace Scalar Convergence -/
section SpectralConvergence
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]
/-- For any Hilbert basis `e` of `Lp ℝ 2 μ` consisting of eigenvectors of
`T_K := hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)` with eigenvalues `ν`, every eigenvalue
is nonnegative, every zero-eigenvalue coefficient of `rkhsToLp μ hK_mat f` vanishes, and the
positive-eigenvalue Mercer series converges unconditionally to `rkhsToLp μ hK_mat f`. -/
theorem mercer_hasSum_of_hilbertBasis [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y))
    {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (ν : ι → ℝ)
    (heig : ∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) = ν i • e i) :
    (∀ i, 0 ≤ ν i) ∧ (∀ (f : Matrix.PosSemidef.KolmogorovSpace hK_mat) (i : ι),
        ν i = 0 → ⟪e i, rkhsToLp μ hK_mat f⟫_ℝ = 0) ∧
      (∀ f : Matrix.PosSemidef.KolmogorovSpace hK_mat, HasSum
        (fun i : {i : ι // 0 < ν i} ↦ ⟪e i.1, rkhsToLp μ hK_mat f⟫_ℝ • e i.1)
        (rkhsToLp μ hK_mat f)) := by
  have hν_nn (i : ι) : 0 ≤ ν i := by
    have h0 :=
      (isPositive_hilbertSchmidtIntegralCLM_of_posSemidef (μ := μ) hK_psd).inner_nonneg_right (e i)
    rwa [heig i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
      mul_one] at h0
  have hzero (f : Matrix.PosSemidef.KolmogorovSpace hK_mat) (i : ι) (hν : ν i = 0) :
      ⟪e i, rkhsToLp μ hK_mat f⟫_ℝ = 0 := by
    have hker : e i ∈ LinearMap.ker ((hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) :
        Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) := by
      change hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) = 0; rw [heig i, hν, zero_smul]
    exact (Submodule.mem_orthogonal _ _).mp
      (rkhsToLp_mem_orthogonal_ker_hilbertSchmidtIntegralCLM μ hK_mat f) (e i) hker
  refine ⟨hν_nn, hzero, fun f ↦ ?_⟩
  have hrepr : HasSum (fun i : ι ↦ ⟪e i, rkhsToLp μ hK_mat f⟫_ℝ • e i) (rkhsToLp μ hK_mat f) := by
    simpa only [e.repr_apply_apply] using e.hasSum_repr (rkhsToLp μ hK_mat f)
  refine (hasSum_subtype_iff_of_support_subset (s := {i : ι | 0 < ν i}) ?_).2 hrepr
  intro i hi; rw [Function.mem_support] at hi; rw [Set.mem_ofPred_eq]
  exact lt_of_le_of_ne (hν_nn i) fun h0 ↦ hi (by rw [hzero f i h0.symm, zero_smul])
/-- **Repaired Mercer spectral convergence**: `T_K` admits an orthonormal Mercer eigenbasis `{e i}`
of `Lp ℝ 2 μ` (`ν i ≥ 0`) such that every `f : KolmogorovSpace hK_mat` satisfies
`ν i = 0 → ⟪e i, rkhsToLp μ hK_mat f⟫_ℝ = 0` and unconditional `L²` convergence of the
strictly-positive-eigenvalue Mercer series to `rkhsToLp μ hK_mat f`. -/
theorem mercer_spectral_convergence [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    let hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y) :=
      posSemidef_of_forall_matrix_posSemidef hK_psd
    let T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)
    ∃ (s : Set (Lp ℝ 2 μ)) (e : HilbertBasis s ℝ (Lp ℝ 2 μ)) (ν : s → ℝ),
      ⇑e = ((↑) : s → Lp ℝ 2 μ) ∧ (∀ i : s, 0 ≤ ν i) ∧ (∀ i : s, T_K (e i) = ν i • e i) ∧
      (∀ (f : Matrix.PosSemidef.KolmogorovSpace hK_mat) (i : s),
        ν i = 0 → ⟪e i, rkhsToLp μ hK_mat f⟫_ℝ = 0) ∧
      (∀ f : Matrix.PosSemidef.KolmogorovSpace hK_mat, HasSum
        (fun i : {i : s // 0 < ν i} ↦ ⟪e i.1, rkhsToLp μ hK_mat f⟫_ℝ • e i.1)
        (rkhsToLp μ hK_mat f)) := by
  intro hK_mat T_K
  have hcomp : IsCompactOperator T_K := isCompactOperator_hilbertSchmidtIntegralCLM _
  have hsymm : (T_K : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ).IsSymmetric :=
    (isPositive_hilbertSchmidtIntegralCLM_of_posSemidef (μ := μ) hK_psd).isSymmetric
  obtain ⟨s, e, ν, he_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hcomp hsymm
  have heig (i : s) : T_K (e i) = ν i • e i := by rw [he_coe]; exact (hev i).apply_eq_smul
  obtain ⟨hν_nn, hzero, hhasSum⟩ := mercer_hasSum_of_hilbertBasis μ hK_psd hK_mat e ν heig
  exact ⟨s, e, ν, he_coe, hν_nn, heig, hzero, hhasSum⟩
/-- **Koopman generator eigenfunction specialization of repaired Mercer spectral convergence**:
for a semiflow `Φ : ℝ → X → X`, any `f : KolmogorovSpace hK_mat` representing a Koopman generator
eigenfunction with continuous forward orbits and eigenvalue `c : ℝ` evolves exponentially along
`Φ_t` and admits unconditional positive-eigenvalue Mercer series convergence in `L²`. -/
theorem mercer_spectral_convergence_koopmanGenEigenfunction [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {Φ : ℝ → X → X} (hΦ : Dynamics.Semigroup.IsSemiflow Φ) :
    let hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y) :=
      posSemidef_of_forall_matrix_posSemidef hK_psd
    ∃ (s : Set (Lp ℝ 2 μ)) (e : HilbertBasis s ℝ (Lp ℝ 2 μ)) (ν : s → ℝ),
      ⇑e = ((↑) : s → Lp ℝ 2 μ) ∧ (∀ i : s, 0 ≤ ν i) ∧
      (∀ i : s, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) = ν i • e i) ∧
      ∀ (f : Matrix.PosSemidef.KolmogorovSpace hK_mat) (c : ℝ),
        Dynamics.Semigroup.HasContinuousKoopmanOrbit Φ (kolmogorovToContinuousMap hK_mat f) →
        Dynamics.Semigroup.IsKoopmanGenEigenfunction Φ (kolmogorovToContinuousMap hK_mat f) c →
        (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : X, kolmogorovToContinuousMap hK_mat f (Φ t x) =
          Real.exp (c * t) * kolmogorovToContinuousMap hK_mat f x) ∧
        (∀ i : s, ν i = 0 → ⟪e i, rkhsToLp μ hK_mat f⟫_ℝ = 0) ∧
        HasSum (fun i : {i : s // 0 < ν i} ↦ ⟪e i.1, rkhsToLp μ hK_mat f⟫_ℝ • e i.1)
          (rkhsToLp μ hK_mat f) := by
  intro hK_mat
  obtain ⟨s, e, ν, he_coe, hν_nn, heig, hzero, hhasSum⟩ := mercer_spectral_convergence μ hK_psd
  exact ⟨s, e, ν, he_coe, hν_nn, heig, fun f c hcont hgen ↦
    ⟨fun _ ht x ↦ hΦ.apply_eq_realExp_of_isKoopmanGenEigenfunction hcont hgen ht x,
      hzero f, hhasSum f⟩⟩
/-- **One-dimensional eigenspace scalar convergence**: if `φ_lam ≠ 0`, `Module.finrank ℝ E = 1`,
`rkhsToLp μ hK_mat φ_lam ∈ E`, and `rkhsToLp μ hK_mat (u n) → rkhsToLp μ hK_mat φ_lam`, then
`E.starProjection (rkhsToLp μ hK_mat (u n)) = c n • v₀` with `c n → 1` and `c n • φ_lam → φ_lam`. -/
theorem scalar_convergence_of_tendsto_in_oneDim_eigenspace [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)} (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y))
    {φ_lam : Matrix.PosSemidef.KolmogorovSpace hK_mat} (hφ_ne : φ_lam ≠ 0)
    (E : Submodule ℝ (Lp ℝ 2 μ)) (hE_dim : Module.finrank ℝ E = 1)
    (hE_mem : rkhsToLp μ hK_mat φ_lam ∈ E) {u : ℕ → Matrix.PosSemidef.KolmogorovSpace hK_mat}
    (hu : Tendsto (fun n ↦ rkhsToLp μ hK_mat (u n)) atTop (𝓝 (rkhsToLp μ hK_mat φ_lam))) :
    let v₀ : Lp ℝ 2 μ := rkhsToLp μ hK_mat φ_lam
    let c : ℕ → ℝ := fun n ↦ ⟪v₀, rkhsToLp μ hK_mat (u n)⟫_ℝ / ‖v₀‖ ^ 2
    have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE_dim
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    (∀ n, E.starProjection (rkhsToLp μ hK_mat (u n)) = c n • v₀) ∧ Tendsto c atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun n ↦ E.starProjection (rkhsToLp μ hK_mat (u n))) atTop (𝓝 v₀) ∧
      Tendsto (fun n ↦ c n • φ_lam) atTop (𝓝 φ_lam) := by
  intro v₀ c _ _
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hφ_ne (rkhsToLp_injective μ hK_mat (h0.trans (map_zero _).symm))
  have hv₀_norm : ‖v₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀_ne)
  have hspan_eq : Submodule.span ℝ {v₀} = E := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hE_mem))
    (by rw [finrank_span_singleton hv₀_ne, hE_dim])
  have hproj (n : ℕ) : E.starProjection (rkhsToLp μ hK_mat (u n)) = c n • v₀ := by
    have hmem : E.starProjection (rkhsToLp μ hK_mat (u n)) ∈ Submodule.span ℝ {v₀} := by
      rw [hspan_eq]; exact E.starProjection_apply_mem _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have horth :
        ⟪v₀, rkhsToLp μ hK_mat (u n) - E.starProjection (rkhsToLp μ hK_mat (u n))⟫_ℝ = 0 := by
      rw [← real_inner_comm]; exact E.starProjection_inner_eq_zero _ v₀ hE_mem
    rw [← ha, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, sub_eq_zero] at horth
    rw [← ha, show a = c n by dsimp only [c]; rw [horth, mul_div_cancel_right₀ a hv₀_norm]]
  have hc_tend : Tendsto c atTop (𝓝 (1 : ℝ)) := by
    have hdiv := ((tendsto_const_nhds (x := v₀)).inner hu).div_const (‖v₀‖ ^ 2)
    change Tendsto c atTop (𝓝 (⟪v₀, v₀⟫_ℝ / ‖v₀‖ ^ 2)) at hdiv
    rwa [real_inner_self_eq_norm_sq, div_self hv₀_norm] at hdiv
  have hproj_tend : Tendsto (fun n ↦ E.starProjection (rkhsToLp μ hK_mat (u n))) atTop (𝓝 v₀) := by
    have hcomp := (E.starProjection.continuous.continuousAt (x := v₀)).tendsto.comp hu
    rwa [E.starProjection_eq_self_iff.mpr hE_mem] at hcomp
  exact ⟨hproj, hc_tend, hproj_tend,
    by simpa only [one_smul] using hc_tend.smul (tendsto_const_nhds (x := φ_lam))⟩
/-- **Koopman eigenspace scalar convergence**: specialization of
`scalar_convergence_of_tendsto_in_oneDim_eigenspace` to a 1D Koopman eigenspace of `T`. -/
theorem scalar_convergence_of_koopman_eigenspace [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)} (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y))
    {T : X → X} (hT : MeasurePreserving T μ μ) (eig : ℝ)
    {φ_lam : Matrix.PosSemidef.KolmogorovSpace hK_mat} (hφ_ne : φ_lam ≠ 0)
    (hdim : Module.finrank ℝ (Module.End.eigenspace
      (Lp.compMeasurePreservingₗᵢ ℝ T hT).toLinearMap eig) = 1)
    (heig : Lp.compMeasurePreservingₗᵢ ℝ T hT (rkhsToLp μ hK_mat φ_lam) =
      eig • rkhsToLp μ hK_mat φ_lam) {u : ℕ → Matrix.PosSemidef.KolmogorovSpace hK_mat}
    (hu : Tendsto (fun n ↦ rkhsToLp μ hK_mat (u n)) atTop (𝓝 (rkhsToLp μ hK_mat φ_lam))) :
    let E := Module.End.eigenspace (Lp.compMeasurePreservingₗᵢ ℝ T hT).toLinearMap eig
    let v₀ : Lp ℝ 2 μ := rkhsToLp μ hK_mat φ_lam
    let c : ℕ → ℝ := fun n ↦ ⟪v₀, rkhsToLp μ hK_mat (u n)⟫_ℝ / ‖v₀‖ ^ 2
    have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hdim
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    (∀ n, E.starProjection (rkhsToLp μ hK_mat (u n)) = c n • v₀) ∧ Tendsto c atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun n ↦ E.starProjection (rkhsToLp μ hK_mat (u n))) atTop (𝓝 v₀) ∧
      Tendsto (fun n ↦ c n • φ_lam) atTop (𝓝 φ_lam) :=
  scalar_convergence_of_tendsto_in_oneDim_eigenspace μ hK_mat hφ_ne _ hdim
    (Module.End.mem_eigenspace_iff.mpr heig) hu
end SpectralConvergence

/-! ### 2. Unit-Interval Legendre Witness and Probability Measure -/
section UnitIntervalWitness
/-- Canonical Lebesgue subtype measure on `Set.Icc (0 : ℝ) 1`. -/
def unitIccLebesgue : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
theorem unitIccLebesgue_def :
    unitIccLebesgue = Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume := by rfl
/-- Total mass identity `unitIccLebesgue Set.univ = 1` on `Set.Icc (0 : ℝ) 1`. -/
theorem unitIccLebesgue_univ : unitIccLebesgue Set.univ = 1 := by
  rw [unitIccLebesgue_def, comap_subtype_coe_apply measurableSet_Icc, Subtype.coe_image_univ,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
/-- The canonical Lebesgue subtype measure on `Set.Icc (0 : ℝ) 1` is finite. -/
instance instIsFiniteMeasureUnitIccLebesgue : IsFiniteMeasure unitIccLebesgue := by
  rw [unitIccLebesgue_def]; infer_instance
/-- The canonical Lebesgue subtype measure on `Set.Icc (0 : ℝ) 1` is a probability measure. -/
instance instIsProbabilityMeasureUnitIccLebesgue : IsProbabilityMeasure unitIccLebesgue :=
  ⟨unitIccLebesgue_univ⟩
/-- The canonical Lebesgue subtype measure on `Set.Icc (0 : ℝ) 1` is open-positive. -/
instance instIsOpenPosMeasureUnitIccLebesgue : unitIccLebesgue.IsOpenPosMeasure := by
  rw [unitIccLebesgue_def]; exact isOpenPosMeasure_comap_subtype_Icc zero_lt_one
/-- First orthonormal Legendre mode `x ↦ 1` on `Set.Icc (0 : ℝ) 1`. -/
def unitIccModeZero : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1
@[simp, grind =] theorem unitIccModeZero_apply (x : Set.Icc (0 : ℝ) 1) :
    unitIccModeZero x = 1 := by rfl
/-- Second orthonormal Legendre mode `x ↦ Real.sqrt 3 * (2 * x - 1)` on `Set.Icc (0 : ℝ) 1`. -/
def unitIccModeOne : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ Real.sqrt 3 * (2 * (x : ℝ) - 1), by fun_prop⟩
@[simp, grind =] theorem unitIccModeOne_apply (x : Set.Icc (0 : ℝ) 1) :
    unitIccModeOne x = Real.sqrt 3 * (2 * (x : ℝ) - 1) := by rfl
/-- Two-element orthonormal family in `Lp ℝ 2 unitIccLebesgue`. -/
def unitIccModeLp : Fin 2 → Lp ℝ 2 unitIccLebesgue
  | 0 => unitIccModeZero.toLp 2 unitIccLebesgue ℝ
  | 1 => unitIccModeOne.toLp 2 unitIccLebesgue ℝ
@[simp, grind =] theorem unitIccModeLp_zero :
    unitIccModeLp 0 = unitIccModeZero.toLp 2 unitIccLebesgue ℝ := by rfl
@[simp, grind =] theorem unitIccModeLp_one :
    unitIccModeLp 1 = unitIccModeOne.toLp 2 unitIccLebesgue ℝ := by rfl
private theorem intervalIntegral_cubic_unitIcc (a b c d : ℝ) :
    ∫ x in (0 : ℝ)..1, (a * x ^ 3 + b * x ^ 2 + c * x + d) = a / 4 + b / 3 + c / 2 + d := by
  let F : ℝ → ℝ := fun x ↦ a / 4 * x ^ 4 + b / 3 * x ^ 3 + c / 2 * x ^ 2 + d * x
  have hderiv (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt F (a * x ^ 3 + b * x ^ 2 + c * x + d) x :=
    (((((hasDerivAt_pow 4 x).const_mul (a / 4)).add ((hasDerivAt_pow 3 x).const_mul (b / 3))).add
      ((hasDerivAt_pow 2 x).const_mul (c / 2))).add ((hasDerivAt_id' x).const_mul d)).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ a * x ^ 3 + b * x ^ 2 + c * x + d).intervalIntegrable
      0 1)]; simp only [F]; ring
private theorem inner_unitIccMode_toLp (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (u : Lp ℝ 2 unitIccLebesgue) :
    ⟪g.toLp 2 unitIccLebesgue ℝ, u⟫_ℝ = ∫ y, g y * u y ∂unitIccLebesgue := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [g.coeFn_toLp (p := 2) (μ := unitIccLebesgue) (𝕜 := ℝ)] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
private theorem inner_unitIcc_toLp_eq_intervalIntegral {f g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    {f' g' : ℝ → ℝ} (hf : ∀ x : Set.Icc (0 : ℝ) 1, f x = f' x)
    (hg : ∀ x : Set.Icc (0 : ℝ) 1, g x = g' x) :
    ⟪f.toLp 2 unitIccLebesgue ℝ, g.toLp 2 unitIccLebesgue ℝ⟫_ℝ =
      ∫ x in (0 : ℝ)..1, f' x * g' x := by
  have hint : (∫ y, f y * (g.toLp 2 unitIccLebesgue ℝ) y ∂unitIccLebesgue) =
      ∫ y, f y * g y ∂unitIccLebesgue := integral_congr_ae ((g.coeFn_toLp (p := 2)
    (μ := unitIccLebesgue) (𝕜 := ℝ)).mono fun y hy ↦ by dsimp only; rw [hy])
  rw [inner_unitIccMode_toLp, hint, unitIccLebesgue_def]
  exact integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one fun x ↦ by rw [hf x, hg x]
/-- `unitIccModeLp` is an orthonormal family in `Lp ℝ 2 unitIccLebesgue`. -/
theorem orthonormal_unitIccModeLp : Orthonormal ℝ unitIccModeLp := by
  rw [orthonormal_iff_ite]
  have h00 : ⟪unitIccModeLp 0, unitIccModeLp 0⟫_ℝ = 1 := by
    rw [unitIccModeLp_zero, inner_unitIcc_toLp_eq_intervalIntegral
      (f' := fun _ ↦ (1 : ℝ)) (g' := fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl) (fun _ ↦ rfl)]; simp
  have h01 : ⟪unitIccModeLp 0, unitIccModeLp 1⟫_ℝ = 0 := by
    rw [unitIccModeLp_zero, unitIccModeLp_one, inner_unitIcc_toLp_eq_intervalIntegral
      (f' := fun _ ↦ (1 : ℝ)) (g' := fun x ↦ Real.sqrt 3 * (2 * x - 1))
      (fun _ ↦ rfl) unitIccModeOne_apply, show (fun x : ℝ ↦ 1 * (Real.sqrt 3 * (2 * x - 1))) =
        fun x ↦ 0 * x ^ 3 + 0 * x ^ 2 + (2 * Real.sqrt 3) * x + (-Real.sqrt 3) by ext x; ring,
      intervalIntegral_cubic_unitIcc]; ring
  have h11 : ⟪unitIccModeLp 1, unitIccModeLp 1⟫_ℝ = 1 := by
    rw [unitIccModeLp_one, inner_unitIcc_toLp_eq_intervalIntegral
      (f' := fun x ↦ Real.sqrt 3 * (2 * x - 1)) (g' := fun x ↦ Real.sqrt 3 * (2 * x - 1))
      unitIccModeOne_apply unitIccModeOne_apply, show (fun x : ℝ ↦ (Real.sqrt 3 * (2 * x - 1)) *
        (Real.sqrt 3 * (2 * x - 1))) = fun x ↦ 0 * x ^ 3 + 12 * x ^ 2 + (-12) * x + 3 by
          ext x; rw [show Real.sqrt 3 * (2 * x - 1) * (Real.sqrt 3 * (2 * x - 1)) =
            (Real.sqrt 3 * Real.sqrt 3) * (2 * x - 1) ^ 2 by ring,
            Real.mul_self_sqrt (by norm_num)]; ring,
      intervalIntegral_cubic_unitIcc]; norm_num
  intro i j; fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]
private theorem weightedTwoMode_poly {a b : ℝ} (x y : Set.Icc (0 : ℝ) 1) :
    a * unitIccModeZero x * unitIccModeZero y + b * unitIccModeOne x * unitIccModeOne y =
      a + 3 * b * (2 * (x : ℝ) - 1) * (2 * (y : ℝ) - 1) := by
  rw [unitIccModeZero_apply, unitIccModeZero_apply, unitIccModeOne_apply, unitIccModeOne_apply,
    show a * 1 * 1 + b * (Real.sqrt 3 * (2 * (x : ℝ) - 1)) * (Real.sqrt 3 * (2 * (y : ℝ) - 1)) =
      a + b * (Real.sqrt 3 * Real.sqrt 3) * (2 * (x : ℝ) - 1) * (2 * (y : ℝ) - 1) by ring,
    Real.mul_self_sqrt (by norm_num)]; ring
private theorem posSemidef_of_weightedTwoMode {K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hK : ∀ x y, K (x, y) = a * unitIccModeZero x * unitIccModeZero y +
      b * unitIccModeOne x * unitIccModeOne y) (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1) :
    (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef := by
  refine TauCeti.posSemidef_of_inner_eq (Φ₀ := fun i ↦ (!₂[Real.sqrt a * unitIccModeZero (x i),
    Real.sqrt b * unitIccModeOne (x i)] : EuclideanSpace ℝ (Fin 2))) fun i j ↦ ?_
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial, Matrix.of_apply, hK]
  rw [show Real.sqrt a * unitIccModeZero (x j) * (Real.sqrt a * unitIccModeZero (x i)) +
    Real.sqrt b * unitIccModeOne (x j) * (Real.sqrt b * unitIccModeOne (x i)) =
    (Real.sqrt a * Real.sqrt a) * unitIccModeZero (x i) * unitIccModeZero (x j) +
      (Real.sqrt b * Real.sqrt b) * unitIccModeOne (x i) * unitIccModeOne (x j) by ring,
    Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
private theorem hilbertSchmidtIntegralCLM_weightedTwoMode_apply
    {K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)} {a b : ℝ}
    (hK : ∀ x y, K (x, y) = a * unitIccModeZero x * unitIccModeZero y +
      b * unitIccModeOne x * unitIccModeOne y) (u : Lp ℝ 2 unitIccLebesgue) :
    hilbertSchmidtIntegralCLM (K.toLp 2 (unitIccLebesgue.prod unitIccLebesgue) ℝ) u =
      (a * ⟪unitIccModeLp 0, u⟫_ℝ) • unitIccModeLp 0 +
        (b * ⟪unitIccModeLp 1, u⟫_ℝ) • unitIccModeLp 1 := by
  rw [hilbertSchmidtIntegralCLM_eq_iff]
  have hint (c : ℝ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : Set.Icc (0 : ℝ) 1) :
      Integrable (fun y ↦ c * g x * g y * u y) unitIccLebesgue := by
    rw [show (fun y ↦ c * g x * g y * u y) = fun y ↦ (c * g x) * (g y * u y) by ext y; ring]
    exact (memLp_one_iff_integrable.1
      ((g.memLp (p := 2) (μ := unitIccLebesgue) ℝ).mul (Lp.memLp u))).const_mul _
  filter_upwards [Measure.ae_ae_of_ae_prod
      (K.coeFn_toLp (p := 2) (μ := unitIccLebesgue.prod unitIccLebesgue) (𝕜 := ℝ)),
    Lp.coeFn_add ((a * ⟪unitIccModeLp 0, u⟫_ℝ) • unitIccModeLp 0)
      ((b * ⟪unitIccModeLp 1, u⟫_ℝ) • unitIccModeLp 1),
    Lp.coeFn_smul (a * ⟪unitIccModeLp 0, u⟫_ℝ) (unitIccModeLp 0),
    Lp.coeFn_smul (b * ⟪unitIccModeLp 1, u⟫_ℝ) (unitIccModeLp 1),
    unitIccModeZero.coeFn_toLp (p := 2) (μ := unitIccLebesgue) (𝕜 := ℝ),
    unitIccModeOne.coeFn_toLp (p := 2) (μ := unitIccLebesgue) (𝕜 := ℝ)] with x hxK hadd hsm0 hsm1
    hm0 hm1
  have hlhs : (∫ y, (K.toLp 2 (unitIccLebesgue.prod unitIccLebesgue) ℝ) (x, y) *
      u y ∂unitIccLebesgue) = ∫ y, K (x, y) * u y ∂unitIccLebesgue :=
    integral_congr_ae (hxK.mono fun y hy ↦ by dsimp only; rw [hy])
  have hker_eq : (fun y ↦ K (x, y) * u y) = fun y ↦ a * unitIccModeZero x * unitIccModeZero y *
      u y + b * unitIccModeOne x * unitIccModeOne y * u y := by ext y; rw [hK x y]; ring
  rw [hlhs, hker_eq, integral_add (hint a unitIccModeZero x) (hint b unitIccModeOne x), hadd,
    Pi.add_apply, hsm0, hsm1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    unitIccModeLp_zero, unitIccModeLp_one, hm0, hm1,
    inner_unitIccMode_toLp, inner_unitIccMode_toLp]
  have hconst (c : ℝ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
      ∫ y, c * g x * g y * u y ∂unitIccLebesgue = (c * ∫ y, g y * u y ∂unitIccLebesgue) * g x := by
    rw [show (fun y ↦ c * g x * g y * u y) = fun y ↦ (c * g x) * (g y * u y) by ext y; ring,
      integral_const_mul]; ring
  rw [hconst a unitIccModeZero, hconst b unitIccModeOne]
private theorem ker_ne_bot_of_weightedTwoMode
    {T : Lp ℝ 2 unitIccLebesgue →L[ℝ] Lp ℝ 2 unitIccLebesgue} {a b : ℝ}
    (hT : ∀ u, T u = (a * ⟪unitIccModeLp 0, u⟫_ℝ) • unitIccModeLp 0 +
      (b * ⟪unitIccModeLp 1, u⟫_ℝ) • unitIccModeLp 1) :
    LinearMap.ker (T : Lp ℝ 2 unitIccLebesgue →ₗ[ℝ] Lp ℝ 2 unitIccLebesgue) ≠ ⊥ := by
  let p2 : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ 6 * (x : ℝ) ^ 2 - 6 * (x : ℝ) + 1, by fun_prop⟩
  let u2 : Lp ℝ 2 unitIccLebesgue := p2.toLp 2 unitIccLebesgue ℝ
  have hu2_ne : u2 ≠ 0 := fun hu0 ↦ by
    have hp0 := ContinuousMap.toLp_injective unitIccLebesgue
      (hu0.trans (map_zero (ContinuousMap.toLp 2 unitIccLebesgue ℝ)).symm)
    have h0 := DFunLike.congr_fun hp0 ⟨0, le_rfl, zero_le_one⟩
    dsimp only [p2, ContinuousMap.coe_mk, ContinuousMap.zero_apply] at h0; norm_num at h0
  have hint_p0 : ⟪unitIccModeLp 0, u2⟫_ℝ = 0 := by
    rw [unitIccModeLp_zero, inner_unitIcc_toLp_eq_intervalIntegral (f' := fun _ ↦ (1 : ℝ))
      (g' := fun x ↦ 6 * x ^ 2 - 6 * x + 1) (fun _ ↦ rfl) (fun _ ↦ rfl),
      show (fun x : ℝ ↦ 1 * (6 * x ^ 2 - 6 * x + 1)) =
        fun x ↦ 0 * x ^ 3 + 6 * x ^ 2 + (-6) * x + 1 by ext x; ring,
      intervalIntegral_cubic_unitIcc]; norm_num
  have hint_p1 : ⟪unitIccModeLp 1, u2⟫_ℝ = 0 := by
    rw [unitIccModeLp_one, inner_unitIcc_toLp_eq_intervalIntegral
      (f' := fun x ↦ Real.sqrt 3 * (2 * x - 1)) (g' := fun x ↦ 6 * x ^ 2 - 6 * x + 1)
      unitIccModeOne_apply (fun _ ↦ rfl),
      show (fun x : ℝ ↦ Real.sqrt 3 * (2 * x - 1) * (6 * x ^ 2 - 6 * x + 1)) =
        fun x ↦ (12 * Real.sqrt 3) * x ^ 3 + (-18 * Real.sqrt 3) * x ^ 2 +
          (8 * Real.sqrt 3) * x + (-Real.sqrt 3) by ext x; ring,
      intervalIntegral_cubic_unitIcc]; ring
  intro hbot
  have hmem : u2 ∈ LinearMap.ker (T : Lp ℝ 2 unitIccLebesgue →ₗ[ℝ] Lp ℝ 2 unitIccLebesgue) :=
    LinearMap.mem_ker.mpr (by change T u2 = 0; rw [hT u2, hint_p0, hint_p1]; simp)
  rw [hbot, Submodule.mem_bot] at hmem; exact hu2_ne hmem
private theorem exists_kolmogorov_twoMode
    {K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)}
    (hK_mat : Matrix.PosSemidef fun x y : Set.Icc (0 : ℝ) 1 ↦ K (x, y)) {a : ℝ} (ha : a ≠ 0)
    (hK : ∀ x y : Set.Icc (0 : ℝ) 1,
      K (x, y) = a + 3 * (2 * (x : ℝ) - 1) * (2 * (y : ℝ) - 1)) :
    ∃ f : Matrix.PosSemidef.KolmogorovSpace hK_mat,
      kolmogorovToContinuousMap hK_mat f = unitIccModeZero + unitIccModeOne ∧
        rkhsToLp unitIccLebesgue hK_mat f = unitIccModeLp 0 + unitIccModeLp 1 := by
  let x0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let x1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let f0 := (1 / (2 * a)) • (Matrix.PosSemidef.kolmogorovFeature hK_mat x0 +
    Matrix.PosSemidef.kolmogorovFeature hK_mat x1)
  let f1 := (1 / (2 * Real.sqrt 3)) • (Matrix.PosSemidef.kolmogorovFeature hK_mat x1 -
    Matrix.PosSemidef.kolmogorovFeature hK_mat x0)
  have hf0 : kolmogorovToContinuousMap hK_mat f0 = unitIccModeZero := by
    ext y; simp only [f0, map_smul, map_add, ContinuousMap.smul_apply, ContinuousMap.add_apply,
      kolmogorovToContinuousMap_feature, smul_eq_mul, unitIccModeZero_apply, hK, x0, x1]
    field_simp; ring
  have hf1 : kolmogorovToContinuousMap hK_mat f1 = unitIccModeOne := by
    ext y; simp only [f1, map_smul, map_sub, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      kolmogorovToContinuousMap_feature, smul_eq_mul, unitIccModeOne_apply, hK, x0, x1]
    have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
  refine ⟨f0 + f1, by rw [map_add, hf0, hf1], ?_⟩
  rw [rkhsToLp_apply, map_add, hf0, hf1, map_add, unitIccModeLp_zero, unitIccModeLp_one]
/-- Explicit rank-`2` continuous PSD kernel `K(x, y) = 1 + 3 * (2 * x - 1) * (2 * y - 1)` on
`Set.Icc (0 : ℝ) 1` formed from the orthonormal Legendre modes `1` and `√3 * (2 * x - 1)`. -/
def unitIccRankTwoKernel : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun p ↦ unitIccModeZero p.1 * unitIccModeZero p.2 + unitIccModeOne p.1 * unitIccModeOne p.2,
    by fun_prop⟩
@[simp, grind =] theorem unitIccRankTwoKernel_apply (x y : Set.Icc (0 : ℝ) 1) :
    unitIccRankTwoKernel (x, y) = 1 + 3 * (2 * (x : ℝ) - 1) * (2 * (y : ℝ) - 1) := by
  change unitIccModeZero x * unitIccModeZero y + unitIccModeOne x * unitIccModeOne y = _
  simpa only [one_mul, mul_one] using weightedTwoMode_poly (a := 1) (b := 1) x y
/-- Finite-matrix positive semidefiniteness of `unitIccRankTwoKernel`. -/
theorem posSemidef_unitIccRankTwoKernel : ∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1),
    (Matrix.of fun i j ↦ unitIccRankTwoKernel (x i, x j)).PosSemidef :=
  posSemidef_of_weightedTwoMode zero_le_one zero_le_one
    fun _ _ ↦ by change unitIccModeZero _ * _ + _ = _; ring
/-- The Hilbert–Schmidt integral operator of `unitIccRankTwoKernel` coincides with the finite-rank
pairing operator `ContinuousLinearMap.finiteRankPairingCLM (𝕜 := ℝ) unitIccModeLp unitIccModeLp`. -/
theorem hilbertSchmidtIntegralCLM_unitIccRankTwoKernel_eq :
    hilbertSchmidtIntegralCLM
        (unitIccRankTwoKernel.toLp 2 (unitIccLebesgue.prod unitIccLebesgue) ℝ) =
      ContinuousLinearMap.finiteRankPairingCLM (𝕜 := ℝ) unitIccModeLp unitIccModeLp := by
  ext1 u; rw [hilbertSchmidtIntegralCLM_weightedTwoMode_apply (a := 1) (b := 1)
      (fun _ _ ↦ by change unitIccModeZero _ * _ + _ = _; ring) u,
    ContinuousLinearMap.finiteRankPairingCLM_apply, Fin.sum_univ_two, one_mul, one_mul]
/-- **Concrete rank-2 witness on `Set.Icc (0 : ℝ) 1`**:
combines the finite-rank Mercer–Koopman projection (`rank = 2`, eigenvalue `1`), repaired Mercer
spectral convergence (`‖rkhsToLp‖ ≤ Real.sqrt 2`, injectivity, preimage of
`unitIccModeLp 0 + unitIccModeLp 1`, unconditional positive-mode `HasSum`), and `ker T_K ≠ ⊥`. -/
theorem mercer_koopman_unitIcc_rankTwo_witness :
    let hK_mat : Matrix.PosSemidef fun x y : Set.Icc (0 : ℝ) 1 ↦ unitIccRankTwoKernel (x, y) :=
      posSemidef_of_forall_matrix_posSemidef posSemidef_unitIccRankTwoKernel
    let T_K : Lp ℝ 2 unitIccLebesgue →L[ℝ] Lp ℝ 2 unitIccLebesgue := hilbertSchmidtIntegralCLM
      (unitIccRankTwoKernel.toLp 2 (unitIccLebesgue.prod unitIccLebesgue) ℝ)
    T_K (unitIccModeLp 0) = unitIccModeLp 0 ∧ T_K (unitIccModeLp 1) = unitIccModeLp 1 ∧
      Module.finrank ℝ (LinearMap.range (T_K : Lp ℝ 2 unitIccLebesgue →ₗ[ℝ]
        Lp ℝ 2 unitIccLebesgue)) = 2 ∧
      LinearMap.ker (T_K : Lp ℝ 2 unitIccLebesgue →ₗ[ℝ] Lp ℝ 2 unitIccLebesgue) ≠ ⊥ ∧
      ‖rkhsToLp unitIccLebesgue hK_mat‖ ≤ Real.sqrt 2 ∧
      Function.Injective (rkhsToLp unitIccLebesgue hK_mat) ∧
      (∃ f : Matrix.PosSemidef.KolmogorovSpace hK_mat,
        rkhsToLp unitIccLebesgue hK_mat f = unitIccModeLp 0 + unitIccModeLp 1) ∧
      ∃ (s : Set (Lp ℝ 2 unitIccLebesgue)) (e : HilbertBasis s ℝ (Lp ℝ 2 unitIccLebesgue))
        (ν : s → ℝ), (∀ i : s, 0 ≤ ν i) ∧ (∀ i : s, T_K (e i) = ν i • e i) ∧
        (∀ (f : Matrix.PosSemidef.KolmogorovSpace hK_mat) (i : s),
          ν i = 0 → ⟪e i, rkhsToLp unitIccLebesgue hK_mat f⟫_ℝ = 0) ∧
        (∀ f : Matrix.PosSemidef.KolmogorovSpace hK_mat, HasSum
          (fun i : {i : s // 0 < ν i} ↦ ⟪e i.1, rkhsToLp unitIccLebesgue hK_mat f⟫_ℝ • e i.1)
          (rkhsToLp unitIccLebesgue hK_mat f)) := by
  intro hK_mat T_K
  have hTeq : T_K = ContinuousLinearMap.finiteRankPairingCLM (𝕜 := ℝ)
      unitIccModeLp unitIccModeLp := hilbertSchmidtIntegralCLM_unitIccRankTwoKernel_eq
  have hspec := mercer_koopman_finiteRank_spectral (μ := unitIccLebesgue) orthonormal_unitIccModeLp
  have hdiag_int : ∫ x : Set.Icc (0 : ℝ) 1, unitIccRankTwoKernel (x, x) ∂unitIccLebesgue = 2 := by
    rw [unitIccLebesgue_def, integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
        (g' := fun x : ℝ ↦ 0 * x ^ 3 + 12 * x ^ 2 + (-12) * x + 4)
        fun x ↦ by rw [unitIccRankTwoKernel_apply]; ring, intervalIntegral_cubic_unitIcc]; norm_num
  have hker : LinearMap.ker (T_K : Lp ℝ 2 unitIccLebesgue →ₗ[ℝ] Lp ℝ 2 unitIccLebesgue) ≠ ⊥ :=
    ker_ne_bot_of_weightedTwoMode (a := 1) (b := 1) fun u ↦ by
      rw [hTeq, ContinuousLinearMap.finiteRankPairingCLM_apply, Fin.sum_univ_two, one_mul, one_mul]
  obtain ⟨f, -, hf_lp⟩ := exists_kolmogorov_twoMode hK_mat one_ne_zero unitIccRankTwoKernel_apply
  obtain ⟨s, e, ν, _, hν_nn, heig, hzero, hhasSum⟩ :=
    mercer_spectral_convergence unitIccLebesgue posSemidef_unitIccRankTwoKernel
  exact ⟨by rw [hTeq]; exact hspec.2.1 0, by rw [hTeq]; exact hspec.2.1 1,
    by rw [hTeq]; exact hspec.2.2.2.1, hker,
    by simpa only [hdiag_int] using norm_rkhsToLp_le unitIccLebesgue hK_mat,
    rkhsToLp_injective unitIccLebesgue hK_mat, ⟨f, hf_lp⟩, s, e, ν, hν_nn, heig, hzero, hhasSum⟩
end UnitIntervalWitness

/-! ### 3. Single-Mode Approximation and Zero-Eigenvalue Counterexample -/
section SingleModeCounterexample
/-- Distinct-eigenvalue continuous PSD kernel `2 + 3 * (2 * x - 1) * (2 * y - 1)` on `[0, 1]` with
Mercer eigenvalues `2` and `1`. -/
def unitIccDistinctKernel : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun p ↦ 2 * unitIccModeZero p.1 * unitIccModeZero p.2 + unitIccModeOne p.1 * unitIccModeOne p.2,
    by fun_prop⟩
theorem unitIccDistinctKernel_def (x y : Set.Icc (0 : ℝ) 1) : unitIccDistinctKernel (x, y) =
    2 * unitIccModeZero x * unitIccModeZero y + unitIccModeOne x * unitIccModeOne y := by rfl
@[simp, grind =] theorem unitIccDistinctKernel_apply (x y : Set.Icc (0 : ℝ) 1) :
    unitIccDistinctKernel (x, y) = 2 + 3 * (2 * (x : ℝ) - 1) * (2 * (y : ℝ) - 1) := by
  rw [unitIccDistinctKernel_def]
  simpa only [one_mul, mul_one] using weightedTwoMode_poly (a := 2) (b := 1) x y
/-- Finite-matrix positive semidefiniteness of `unitIccDistinctKernel`. -/
theorem posSemidef_unitIccDistinctKernel : ∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1),
    (Matrix.of fun i j ↦ unitIccDistinctKernel (x i, x j)).PosSemidef :=
  posSemidef_of_weightedTwoMode zero_le_two zero_le_one
    fun x y ↦ by rw [unitIccDistinctKernel_def]; ring
/-- The Hilbert–Schmidt integral operator of `unitIccDistinctKernel` acts on
`Lp ℝ 2 unitIccLebesgue` with distinct positive eigenvalues `2` on `unitIccModeLp 0` and `1` on
`unitIccModeLp 1`. -/
theorem hilbertSchmidtIntegralCLM_unitIccDistinctKernel_apply (u : Lp ℝ 2 unitIccLebesgue) :
    hilbertSchmidtIntegralCLM
        (unitIccDistinctKernel.toLp 2 (unitIccLebesgue.prod unitIccLebesgue) ℝ) u =
      (2 * ⟪unitIccModeLp 0, u⟫_ℝ) • unitIccModeLp 0 +
        ⟪unitIccModeLp 1, u⟫_ℝ • unitIccModeLp 1 := by
  simpa only [one_mul] using hilbertSchmidtIntegralCLM_weightedTwoMode_apply
    (a := 2) (b := 1) (fun x y ↦ by rw [unitIccDistinctKernel_def]; ring) u
/-- The integral operator of `unitIccDistinctKernel` on `Lp ℝ 2 unitIccLebesgue` has nontrivial
kernel (`LinearMap.ker T_K ≠ ⊥`), refuting strict positivity `μ_n > 0` for all Mercer modes. -/
theorem ker_hilbertSchmidtIntegralCLM_unitIccDistinctKernel_ne_bot :
    LinearMap.ker ((hilbertSchmidtIntegralCLM
        (unitIccDistinctKernel.toLp 2 (unitIccLebesgue.prod unitIccLebesgue) ℝ) :
      Lp ℝ 2 unitIccLebesgue →L[ℝ] Lp ℝ 2 unitIccLebesgue) :
      Lp ℝ 2 unitIccLebesgue →ₗ[ℝ] Lp ℝ 2 unitIccLebesgue) ≠ ⊥ :=
  ker_ne_bot_of_weightedTwoMode (a := 2) (b := 1) fun u ↦ by
    simpa only [one_mul] using hilbertSchmidtIntegralCLM_unitIccDistinctKernel_apply u
/-- The two-mode element `φ_two := unitIccModeLp 0 + unitIccModeLp 1` belongs to
`Set.range (rkhsToLp unitIccLebesgue hK_mat)` and arises from an RKHS element whose continuous
evaluation `x ↦ 1 + √3 * (2 * x - 1)` is a Koopman generator eigenfunction (`λ = 0`) of the
stationary semiflow (`f = 0`) on `Set.Icc (0 : ℝ) 1`. -/
theorem unitIccTwoMode_mem_range_rkhsToLp :
    let hK_mat : Matrix.PosSemidef fun x y : Set.Icc (0 : ℝ) 1 ↦ unitIccDistinctKernel (x, y) :=
      posSemidef_of_forall_matrix_posSemidef posSemidef_unitIccDistinctKernel
    let φ_two : Lp ℝ 2 unitIccLebesgue := unitIccModeLp 0 + unitIccModeLp 1
    φ_two ∈ Set.range (rkhsToLp unitIccLebesgue hK_mat) ∧
      ∃ f : Matrix.PosSemidef.KolmogorovSpace hK_mat,
        rkhsToLp unitIccLebesgue hK_mat f = φ_two ∧
        (∀ x : Set.Icc (0 : ℝ) 1,
          kolmogorovToContinuousMap hK_mat f x = 1 + Real.sqrt 3 * (2 * (x : ℝ) - 1)) ∧
        Dynamics.Semigroup.HasContinuousKoopmanOrbit (fun (_ : ℝ) x ↦ x)
          (kolmogorovToContinuousMap hK_mat f) ∧
        Dynamics.Semigroup.IsKoopmanGenEigenfunction (fun (_ : ℝ) x ↦ x)
          (kolmogorovToContinuousMap hK_mat f) (0 : ℝ) := by
  intro hK_mat φ_two
  obtain ⟨f, hf_cm, hf_lp⟩ :=
    exists_kolmogorov_twoMode hK_mat two_ne_zero unitIccDistinctKernel_apply
  refine ⟨⟨f, hf_lp⟩, f, hf_lp, fun x ↦ ?_,
    Dynamics.Semigroup.hasContinuousKoopmanOrbit_iff.mpr fun _ ↦ continuousOn_const,
    Dynamics.Semigroup.isKoopmanGenEigenfunction_iff_forall.mpr fun x ↦ ?_⟩
  · rw [hf_cm, ContinuousMap.add_apply, unitIccModeZero_apply, unitIccModeOne_apply]
  · simpa only [zero_mul] using
      hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (kolmogorovToContinuousMap hK_mat f x)
/-- Every eigenvector `ψ` of `T_K` (`T_K ψ = μ • ψ`) for `unitIccDistinctKernel` is orthogonal to
`unitIccModeLp 0` when `μ = 1` and orthogonal to `unitIccModeLp 1` when `μ ≠ 1`. -/
theorem inner_eq_zero_of_eigenvector_unitIccDistinctKernel
    {ψ : Lp ℝ 2 unitIccLebesgue} {μ : ℝ} (hψ : hilbertSchmidtIntegralCLM
      (unitIccDistinctKernel.toLp 2 (unitIccLebesgue.prod unitIccLebesgue) ℝ) ψ = μ • ψ) :
    (μ = 1 → ⟪unitIccModeLp 0, ψ⟫_ℝ = 0) ∧ (μ ≠ 1 → ⟪unitIccModeLp 1, ψ⟫_ℝ = 0) := by
  have horth := orthonormal_iff_ite.mp orthonormal_unitIccModeLp
  have h0_eq : 2 * ⟪unitIccModeLp 0, ψ⟫_ℝ = μ * ⟪unitIccModeLp 0, ψ⟫_ℝ := by
    have h := congrArg (⟪unitIccModeLp 0, ·⟫_ℝ) hψ
    rw [hilbertSchmidtIntegralCLM_unitIccDistinctKernel_apply, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, horth 0 0, horth 0 1]
      at h; simpa using h
  have h1_eq : ⟪unitIccModeLp 1, ψ⟫_ℝ = μ * ⟪unitIccModeLp 1, ψ⟫_ℝ := by
    have h := congrArg (⟪unitIccModeLp 1, ·⟫_ℝ) hψ
    rw [hilbertSchmidtIntegralCLM_unitIccDistinctKernel_apply, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, horth 1 0, horth 1 1]
      at h; simpa using h
  refine ⟨fun hμ1 ↦ by subst hμ1; linarith, fun hμ1 ↦ ?_⟩
  exact (mul_eq_zero.mp (show (1 - μ) * ⟪unitIccModeLp 1, ψ⟫_ℝ = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hμ1.symm)
/-- Uniform `L²` distance lower bound `1 ≤ ‖c • ψ - (unitIccModeLp 0 + unitIccModeLp 1)‖` for all
scalars `c : ℝ` and eigenvectors `ψ` of the integral operator of `unitIccDistinctKernel`. -/
theorem one_le_norm_smul_sub_unitIccTwoMode_of_eigenvector
    {ψ : Lp ℝ 2 unitIccLebesgue} {μ : ℝ} (hψ : hilbertSchmidtIntegralCLM
      (unitIccDistinctKernel.toLp 2 (unitIccLebesgue.prod unitIccLebesgue) ℝ) ψ = μ • ψ) (c : ℝ) :
    1 ≤ ‖c • ψ - (unitIccModeLp 0 + unitIccModeLp 1)‖ := by
  obtain ⟨h0, h1⟩ := inner_eq_zero_of_eigenvector_unitIccDistinctKernel hψ
  have horth := orthonormal_iff_ite.mp orthonormal_unitIccModeLp
  have hbound (j : Fin 2) (hj : ⟪unitIccModeLp j, ψ⟫_ℝ = 0) :
      1 ≤ ‖c • ψ - (unitIccModeLp 0 + unitIccModeLp 1)‖ := by
    have hφj : ⟪unitIccModeLp j, unitIccModeLp 0 + unitIccModeLp 1⟫_ℝ = 1 := by
      rw [inner_add_right, horth j 0, horth j 1]; fin_cases j <;> simp
    have hin : ⟪unitIccModeLp j, c • ψ - (unitIccModeLp 0 + unitIccModeLp 1)⟫_ℝ = -1 := by
      rw [inner_sub_right, real_inner_smul_right, hj, hφj]; ring
    have hcs := abs_real_inner_le_norm (unitIccModeLp j)
      (c • ψ - (unitIccModeLp 0 + unitIccModeLp 1))
    rw [hin, orthonormal_unitIccModeLp.1 j, one_mul] at hcs; norm_num at hcs; exact hcs
  exact if hμ : μ = 1 then hbound 0 (h0 hμ) else hbound 1 (h1 hμ)
/-- **Counterexample to single-mode Mercer approximation**: on `Set.Icc (0 : ℝ) 1` with
`unitIccLebesgue` and `unitIccDistinctKernel`, no sequence of scalars `c` and unit-norm Mercer
eigenvectors `ψ` of `T_K` satisfies `‖c k • ψ k - φ_two‖ → 0`, even though
`φ_two := unitIccModeLp 0 + unitIccModeLp 1` lies in the RKHS and solves `f = 0, λ = 0`. -/
theorem spectral_convergence_single_mode_counterexample :
    let T_K : Lp ℝ 2 unitIccLebesgue →L[ℝ] Lp ℝ 2 unitIccLebesgue :=
      hilbertSchmidtIntegralCLM
        (unitIccDistinctKernel.toLp 2 (unitIccLebesgue.prod unitIccLebesgue) ℝ)
    let φ_two : Lp ℝ 2 unitIccLebesgue := unitIccModeLp 0 + unitIccModeLp 1
    ¬ ∃ (c : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 unitIccLebesgue),
      (∀ k, ‖ψ k‖ = 1) ∧ (∀ k, ∃ μ : ℝ, T_K (ψ k) = μ • ψ k) ∧
        Tendsto (fun k ↦ ‖c k • ψ k - φ_two‖) atTop (𝓝 0) := by
  intro T_K φ_two; rintro ⟨c, ψ, -, hψ_eig, htend⟩
  linarith [ge_of_tendsto' htend fun k ↦
    let ⟨_, hμ⟩ := hψ_eig k; one_le_norm_smul_sub_unitIccTwoMode_of_eigenvector hμ (c k)]
end SingleModeCounterexample

/-! ### 4. Green's-Convolution / Resolvent Kernel Single-Mode Counterexample -/
section GreenKernelCounterexample
/-- Symmetrized Green's-convolution kernel `K(x, y) = (1 / 2) * exp(-|x - y|)` on `[0, 1]`. -/
def unitIccGreenKernel : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun p ↦ (1 / 2 : ℝ) * Real.exp (-|(p.1 : ℝ) - (p.2 : ℝ)|), by fun_prop⟩
@[simp, grind =] theorem unitIccGreenKernel_apply (x y : Set.Icc (0 : ℝ) 1) :
    unitIccGreenKernel (x, y) = (1 / 2 : ℝ) * Real.exp (-|(x : ℝ) - (y : ℝ)|) := by rfl
/-- Exact Green's-function convolution identity on `ℝ` for `L φ = φ' - φ` (`f = 1, λ = 1`):
`unitIccGreenKernel (x, y) = ∫ ξ, G(x, ξ) G(y, ξ) dξ` where `G(x, ξ) = 1_{x ≤ ξ} exp(-(ξ - x))`. -/
theorem unitIccGreenKernel_eq_greenIntegral (x y : Set.Icc (0 : ℝ) 1) :
    unitIccGreenKernel (x, y) = ∫ ξ : ℝ,
      (if (x : ℝ) ≤ ξ then Real.exp (-(ξ - x)) else 0) *
        (if (y : ℝ) ≤ ξ then Real.exp (-(ξ - y)) else 0) := by
  have h := (integral_constSpeedGreenSection_mul (c := 1) (lam := 1) zero_lt_one zero_lt_one
    (x : ℝ) (y : ℝ)).symm
  simp only [constSpeedGreenSection_apply, inv_one, one_mul, mul_one, div_one, neg_one_mul] at h
  simpa only [unitIccGreenKernel_apply, one_div] using h
/-- Positive semidefiniteness of `unitIccGreenKernel` on `Set.Icc (0 : ℝ) 1`. -/
theorem posSemidef_unitIccGreenKernel :
    Matrix.PosSemidef fun x y : Set.Icc (0 : ℝ) 1 ↦ unitIccGreenKernel (x, y) := by
  have h := ((posSemidef_laplaceKernel (E := ℝ) 1).submatrix
    (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have heq : ((1 / 2 : ℝ) • Matrix.submatrix (laplaceKernel (E := ℝ) 1)
      (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) Subtype.val) =
      fun x y ↦ unitIccGreenKernel (x, y) := by
    ext x y; change (1 / 2 : ℝ) * laplaceKernel 1 (x : ℝ) (y : ℝ) = unitIccGreenKernel (x, y)
    rw [laplaceKernel_def, Real.norm_eq_abs, one_pow, div_one, unitIccGreenKernel_apply]
  exact heq ▸ h
/-- Smooth Koopman eigenfunction `φExp x = Real.exp x` solving `1 * deriv φExp x = 1 * φExp x`. -/
def φExp (x : ℝ) : ℝ := Real.exp x
@[simp, grind =] theorem φExp_apply (x : ℝ) : φExp x = Real.exp x := by rfl
/-- Exact Koopman PDE `1 * deriv φExp x = 1 * φExp x` for all `x : ℝ`. -/
theorem φExp_koopmanPDE (x : ℝ) : 1 * deriv φExp x = 1 * φExp x := by
  change 1 * deriv Real.exp x = 1 * Real.exp x; rw [Real.deriv_exp]
private def φExpCM : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ Real.exp x, by fun_prop⟩
/-- Restriction of `φExp` to `Lp ℝ 2 unitIccLebesgue`. -/
def φExpLp : Lp ℝ 2 unitIccLebesgue := φExpCM.toLp 2 unitIccLebesgue ℝ
/-- Explicit RKHS preimage `(2 * exp 1) • kolmogorovFeature _ 1` of `φExp`. -/
def φExpRKHS : Matrix.PosSemidef.KolmogorovSpace posSemidef_unitIccGreenKernel :=
  (2 * Real.exp 1) •
    Matrix.PosSemidef.kolmogorovFeature posSemidef_unitIccGreenKernel ⟨1, zero_le_one, le_rfl⟩
/-- `φExpRKHS` evaluates pointwise on `Set.Icc (0 : ℝ) 1` to `x ↦ Real.exp x`. -/
theorem kolmogorovToContinuousMap_φExpRKHS (x : Set.Icc (0 : ℝ) 1) :
    kolmogorovToContinuousMap posSemidef_unitIccGreenKernel φExpRKHS x = Real.exp x := by
  rw [φExpRKHS, map_smul, ContinuousMap.smul_apply, kolmogorovToContinuousMap_feature,
    smul_eq_mul, unitIccGreenKernel_apply]
  have habs : -|(1 : ℝ) - (x : ℝ)| = (x : ℝ) - 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr x.2.2)]; ring
  rw [habs, sub_eq_add_neg, Real.exp_add, Real.exp_neg]; field_simp [Real.exp_ne_zero 1]
/-- `rkhsToLp` maps `φExpRKHS` to `φExpLp`. -/
theorem rkhsToLp_φExpRKHS :
    rkhsToLp unitIccLebesgue posSemidef_unitIccGreenKernel φExpRKHS = φExpLp := by
  rw [rkhsToLp_apply, φExpLp]; congr 1; ext x; exact kolmogorovToContinuousMap_φExpRKHS x
private def greenImageCM : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ ((3 - 2 * (x : ℝ)) / 4) * Real.exp x - (1 / 4) * Real.exp (-(x : ℝ)), by fun_prop⟩
private theorem integral_unitIccGreenKernel_φExp (x : Set.Icc (0 : ℝ) 1) :
    (∫ y : Set.Icc (0 : ℝ) 1, unitIccGreenKernel (x, y) * Real.exp y ∂unitIccLebesgue) =
      greenImageCM x := by
  let h : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * Real.exp (-|(x : ℝ) - y|) * Real.exp y
  have hcont : Continuous h := by fun_prop
  rw [unitIccLebesgue_def, integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
    (g' := h) (fun y ↦ by simp [h, unitIccGreenKernel_apply]),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 x.1)
      (hcont.intervalIntegrable x.1 1)]
  have hleft : (∫ y in (0 : ℝ)..(x : ℝ), h y) =
      (1 / 4 : ℝ) * Real.exp (x : ℝ) - (1 / 4 : ℝ) * Real.exp (-(x : ℝ)) := by
    have hcongr : Set.EqOn h (fun y ↦ (1 / 2 : ℝ) * Real.exp (2 * y - (x : ℝ)))
        (Set.uIcc 0 (x : ℝ)) := fun y hy ↦ by
      have hyx : y ≤ (x : ℝ) := (Set.uIcc_of_le x.2.1 ▸ hy).2
      dsimp only [h]; rw [abs_of_nonneg (sub_nonneg.mpr hyx), mul_assoc, ← Real.exp_add]
      congr 2; ring
    let F : ℝ → ℝ := fun y ↦ (1 / 4 : ℝ) * Real.exp (2 * y - (x : ℝ))
    have hd (y : ℝ) (_ : y ∈ Set.uIcc (0 : ℝ) (x : ℝ)) :
        HasDerivAt F ((1 / 2 : ℝ) * Real.exp (2 * y - (x : ℝ))) y :=
      ((((hasDerivAt_id' y).const_mul 2).sub_const (x : ℝ)).exp.const_mul (1 / 4)).congr_deriv
        (by ring)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp only [F]; congr 2 <;> congr 1 <;> ring
  have hright : (∫ y in (x : ℝ)..1, h y) = (1 - (x : ℝ)) * ((1 / 2 : ℝ) * Real.exp (x : ℝ)) := by
    have hcongr : Set.EqOn h (fun _ ↦ (1 / 2 : ℝ) * Real.exp (x : ℝ))
        (Set.uIcc (x : ℝ) 1) := fun y hy ↦ by
      have hxy : (x : ℝ) ≤ y := (Set.uIcc_of_le x.2.2 ▸ hy).1
      dsimp only [h]; rw [abs_of_nonpos (sub_nonpos.mpr hxy), mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  rw [hleft, hright]; simp only [greenImageCM, ContinuousMap.coe_mk]; ring
private theorem hilbertSchmidtIntegralCLM_unitIccGreenKernel_φExpLp_eq :
    hilbertSchmidtIntegralCLM
        (unitIccGreenKernel.toLp 2 (unitIccLebesgue.prod unitIccLebesgue) ℝ) φExpLp =
      greenImageCM.toLp 2 unitIccLebesgue ℝ := by
  rw [hilbertSchmidtIntegralCLM_eq_iff]
  filter_upwards [Measure.ae_ae_of_ae_prod
      (unitIccGreenKernel.coeFn_toLp (p := 2) (μ := unitIccLebesgue.prod unitIccLebesgue) (𝕜 := ℝ)),
    greenImageCM.coeFn_toLp (p := 2) (μ := unitIccLebesgue) (𝕜 := ℝ)] with x hxK hxg
  have hint : (∫ y, (unitIccGreenKernel.toLp 2 (unitIccLebesgue.prod unitIccLebesgue) ℝ) (x, y) *
      φExpLp y ∂unitIccLebesgue) =
      ∫ y, unitIccGreenKernel (x, y) * Real.exp y ∂unitIccLebesgue := by
    refine integral_congr_ae ?_
    filter_upwards [hxK, φExpCM.coeFn_toLp (p := 2) (μ := unitIccLebesgue) (𝕜 := ℝ)]
      with y hyK hyφ
    dsimp only [φExpLp] at *; rw [hyK, hyφ]; rfl
  rw [hint, integral_unitIccGreenKernel_φExp x, hxg]
/-- Explicit `unitIccLebesgue`-a.e. evaluation of `T_K φExpLp` as
`((3 - 2x) / 4) * exp x - (1 / 4) * exp(-x)`, and proof that `φExpLp` is not an eigenvector of
`T_K` for any eigenvalue `μ : ℝ`. -/
theorem hilbertSchmidtIntegralCLM_unitIccGreenKernel_φExpLp :
    let T_K : Lp ℝ 2 unitIccLebesgue →L[ℝ] Lp ℝ 2 unitIccLebesgue :=
      hilbertSchmidtIntegralCLM
        (unitIccGreenKernel.toLp 2 (unitIccLebesgue.prod unitIccLebesgue) ℝ)
    (⇑(T_K φExpLp) =ᵐ[unitIccLebesgue] fun x : Set.Icc (0 : ℝ) 1 ↦
      ((3 - 2 * (x : ℝ)) / 4) * Real.exp x - (1 / 4) * Real.exp (-(x : ℝ))) ∧
      ∀ μ : ℝ, T_K φExpLp ≠ μ • φExpLp := by
  intro T_K
  have heq : T_K φExpLp = greenImageCM.toLp 2 unitIccLebesgue ℝ :=
    hilbertSchmidtIntegralCLM_unitIccGreenKernel_φExpLp_eq
  refine ⟨heq ▸ greenImageCM.coeFn_toLp (p := 2) (μ := unitIccLebesgue) (𝕜 := ℝ), fun μ hμ ↦ ?_⟩
  rw [heq, φExpLp, ← (ContinuousMap.toLp 2 unitIccLebesgue ℝ).map_smul] at hμ
  have hcm := ContinuousMap.toLp_injective unitIccLebesgue hμ
  have h0 := DFunLike.congr_fun hcm ⟨0, le_rfl, zero_le_one⟩
  have h1 := DFunLike.congr_fun hcm ⟨1, zero_le_one, le_rfl⟩
  simp only [greenImageCM, φExpCM, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
    Real.exp_zero, neg_zero] at h0 h1
  have hμ_eq : μ = 1 / 2 := by linarith
  rw [hμ_eq] at h1; linarith [Real.exp_pos 1, Real.exp_pos (-1)]
/-- **Green's-convolution / resolvent kernel counterexample to single-mode Mercer approximation**:
on `Set.Icc (0 : ℝ) 1` with `unitIccLebesgue`, `unitIccGreenKernel` equals the exact Green's
convolution for `L φ = φ' - φ`, contains the smooth Koopman eigenfunction `φExp(x) = exp x` in its
RKHS (`φExpRKHS`), satisfies `T_K φExpLp ≠ μ • φExpLp` for all `μ : ℝ`, and admits no sequence of
scaled `T_K`-eigenvectors converging in `Lp ℝ 2 unitIccLebesgue` to `rkhsToLp ... φExpRKHS`. -/
theorem spectral_convergence_greenKernel_single_mode_counterexample :
    let T_K : Lp ℝ 2 unitIccLebesgue →L[ℝ] Lp ℝ 2 unitIccLebesgue :=
      hilbertSchmidtIntegralCLM
        (unitIccGreenKernel.toLp 2 (unitIccLebesgue.prod unitIccLebesgue) ℝ)
    (∀ x y : Set.Icc (0 : ℝ) 1, unitIccGreenKernel (x, y) = ∫ ξ : ℝ,
      (if (x : ℝ) ≤ ξ then Real.exp (-(ξ - x)) else 0) *
        (if (y : ℝ) ≤ ξ then Real.exp (-(ξ - y)) else 0)) ∧
      (∀ x : ℝ, 1 * deriv φExp x = 1 * φExp x) ∧
      (∀ x : Set.Icc (0 : ℝ) 1,
        kolmogorovToContinuousMap posSemidef_unitIccGreenKernel φExpRKHS x = Real.exp x) ∧
      rkhsToLp unitIccLebesgue posSemidef_unitIccGreenKernel φExpRKHS = φExpLp ∧
      (∀ μ : ℝ, T_K φExpLp ≠ μ • φExpLp) ∧
      ¬ ∃ (c μ : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 unitIccLebesgue),
        (∀ k, T_K (ψ k) = μ k • ψ k) ∧ Tendsto (fun k ↦ c k • ψ k) atTop
          (𝓝 (rkhsToLp unitIccLebesgue posSemidef_unitIccGreenKernel φExpRKHS)) := by
  intro T_K
  have hnot_eig := hilbertSchmidtIntegralCLM_unitIccGreenKernel_φExpLp.2
  refine ⟨unitIccGreenKernel_eq_greenIntegral, φExp_koopmanPDE, kolmogorovToContinuousMap_φExpRKHS,
    rkhsToLp_φExpRKHS, hnot_eig, ?_⟩
  rw [rkhsToLp_φExpRKHS]; rintro ⟨c, μ, ψ, hψ, hu⟩
  let u : ℕ → Lp ℝ 2 unitIccLebesgue := fun k ↦ c k • ψ k
  have hTu_eq (k : ℕ) : T_K (u k) = μ k • u k := by dsimp only [u]; rw [map_smul, hψ k, smul_comm]
  have hTu : Tendsto (fun k ↦ T_K (u k)) atTop (𝓝 (T_K φExpLp)) :=
    (T_K.continuous.tendsto _).comp hu
  have hφ_ne : φExpLp ≠ 0 := fun h0 ↦ by
    have hpt := DFunLike.congr_fun (ContinuousMap.toLp_injective unitIccLebesgue
      (h0.trans (map_zero _).symm)) ⟨0, le_rfl, zero_le_one⟩
    simp [φExpCM] at hpt
  have hnorm_ne : ‖φExpLp‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hφ_ne)
  have hin_u : Tendsto (fun k ↦ ⟪φExpLp, u k⟫_ℝ) atTop (𝓝 (‖φExpLp‖ ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq]; exact (tendsto_const_nhds (x := φExpLp)).inner hu
  have hin_Tu : Tendsto (fun k ↦ μ k * ⟪φExpLp, u k⟫_ℝ) atTop (𝓝 ⟪φExpLp, T_K φExpLp⟫_ℝ) :=
    ((tendsto_const_nhds (x := φExpLp)).inner hTu).congr fun k ↦ by rw [hTu_eq k, inner_smul_right]
  have hμ : Tendsto μ atTop (𝓝 (⟪φExpLp, T_K φExpLp⟫_ℝ / ‖φExpLp‖ ^ 2)) :=
    (hin_Tu.div hin_u hnorm_ne).congr'
      ((hin_u.eventually_ne hnorm_ne).mono fun k hk ↦ mul_div_cancel_right₀ (μ k) hk)
  exact hnot_eig (⟪φExpLp, T_K φExpLp⟫_ℝ / ‖φExpLp‖ ^ 2)
    (tendsto_nhds_unique hTu ((hμ.smul hu).congr fun k ↦ (hTu_eq k).symm))
end GreenKernelCounterexample

end Papers.arxiv_2603_06872
end
