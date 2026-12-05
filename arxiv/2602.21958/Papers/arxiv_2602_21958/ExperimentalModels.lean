module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pietro Benedusi, Simone Riva, Luca Belluzzi,
and Stefano Serra-Capizzano, "Analysis of eigenvalue clustering leads to optimal scaling in
numerical radiative transfer", arXiv:2602.21958 (v1), https://arxiv.org/abs/2602.21958.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import Papers.arxiv_2602_21958.GlobalClustering

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Photon-Conserving Scattering Kernels and Experimental Radiative Transfer Models

This module formalizes the physical kernel normalizations and concrete benchmark radiative transfer
models of `arXiv:2602.21958v1` (Section 2, Equation `\label{eq:emissivity}`, and Section 5
`\label{sec:exp}`):

1. **Photon conservation normalization (Section 2)**:
   - `IsPhotonConservingKernel`: exact 4-fold integral normalization over angle × angle ×
     frequency × frequency `(1 / s_d ^ 2) * ∫_Ω ∫_{Ω'} ∫_F ∫_{F'} Φ = 1`.
   - Exact characterization for finite Legendre expansions `∑_{ℓ=0}^{L} d_ℓ P_ℓ(μ) P_ℓ(μ')` on
     `[-1, 1]` with unit frequency interval `[0, 1]` (`integral_legendreScatteringKernel_eq`,
     `isPhotonConservingKernel_legendre_iff`, `isPhotonConservingKernel_pontazaReddy`: normalized
     iff `d 0 = 1`) and photon conservation for the isotropic Lorentzian complete-redistribution
     kernel on `[-1, 1] × ℝ` (`isPhotonConservingKernel_crd_lorentzian`).
2. **Monochromatic Legendre benchmark (Section 5.1)**:
   - `legendreScatteringKernel`, `pontazaReddyCoeffs` (`L = 7` coefficients from Pontaza–Reddy),
     symmetry, uniform bound `|Φ(μ, μ')| ≤ ∑ |d_ℓ|` on `[-1, 1]²`, upper rank bound
     `rank ≤ L + 1` (`rank_scatteringKernelBlock_legendre_le`), and exact rank `= L + 1` for
     `N_r ≥ L + 1` distinct angular nodes and nonzero coefficients
     (`rank_scatteringKernelBlock_legendre_eq`, `rank_scatteringKernelBlock_pontazaReddy_eq`).
   - Strong clustering at `1` in both singular values and eigenvalues
     (`isStrongCluster_monochromaticGlobalOperator_one`) for the discrete monochromatic system with
     `γ(t) = (1 - t) / 2`.
3. **Isotropic Lorentzian CRD and coherent scattering benchmarks (Section 5.2)**:
   - `lorentzianProfile ν = (1 / π) * (1 + ν ^ 2)⁻¹`: strict positivity, uniform upper bound
     `≤ 1 / π`, integrability, and exact `L¹(ℝ)` normalization `∫ ν, lorentzianProfile ν = 1`.
   - `crdScatteringKernel φ ν ν' = φ ν * φ ν'`: symmetry, photon conservation
     (`isPhotonConservingKernel_crd_lorentzian`), rank-`≤ 1` bound
     (`rank_scatteringKernelBlock_crd_le_one`), strong clustering at `1` with bounded coefficient
     `γ(t) = (1 - t) / 2` (`isStrongCluster_crdGlobalOperator_one`), and exact profile cancellation
     for the physical parameterization `γ(t, ν) = (1 - t) / (2 * lorentzianProfile ν)` (which is
     unbounded as `|ν| → ∞` yet satisfies `γ(t, ν) * lorentzianProfile ν = (1 - t) / 2`), yielding
     `sigmaScattering_crd_physical_eq` and `isStrongCluster_crdGlobalOperator_physical_one`.
   - `coherentScatteringKernel N_Ω N_ν`: discrete coherent redistribution (`S_COH`) on a
     tensor-product ray grid `Fin (N_Ω * N_ν)` (`r = finProdFinEquiv (k_Ω, k_ν)`), taking value
     `N_ν` when `k_ν = k_ν'` and `0` otherwise so that multiplying by the global ray-quadrature
     factor `1 / (N_Ω * N_ν)` reproduces the exact `1 / N_Ω` angular quadrature at fixed frequency
     `k_ν`; symmetry (`coherentScatteringKernel_symm`), rank-`≤ N_ν` bound
     (`rank_scatteringKernelBlock_coherent_le`), and strong clustering at `1` when `N_ν N ≤ F_max`
     is bounded (`isStrongCluster_coherentGlobalOperator_one`).
4. **Realistic 3D solar atmosphere benchmark (Section 5.3)**:
   - Tensor-product spatial-ray refinement `N_s = N_x * N_y * N_z`, `N_r = N_Ω * N_ν` with
     Schur-bounded ray-Cartesian interpolation and bounded ray-averaged Schatten `2`-norm
     (`isStrongCluster_realistic3DGlobalOperator_one`).

## Main declarations

- `IsPhotonConservingKernel`, `legendreScatteringKernel`, `legendreScatteringKernel_symm`,
  `abs_legendreScatteringKernel_le`, `integral_legendreScatteringKernel_eq`,
  `isPhotonConservingKernel_legendre_of_prob`, `isPhotonConservingKernel_legendre_iff`,
  `rank_scatteringKernelBlock_legendre_le`, `rank_scatteringKernelBlock_legendre_eq`,
  `pontazaReddyCoeffs`, `isPhotonConservingKernel_pontazaReddy`,
  `rank_scatteringKernelBlock_pontazaReddy_eq`, `isStrongCluster_monochromaticGlobalOperator_one`.
- `lorentzianProfile`, `lorentzianProfile_pos`, `lorentzianProfile_le_inv_pi`,
  `integrable_lorentzianProfile`, `integral_lorentzianProfile_eq_one`, `crdScatteringKernel`,
  `crdScatteringKernel_symm`, `isPhotonConservingKernel_crd_lorentzian`,
  `rank_scatteringKernelBlock_crd_le_one`, `isStrongCluster_crdGlobalOperator_one`,
  `sigmaScattering_crd_physical_eq`, `isStrongCluster_crdGlobalOperator_physical_one`.
- `coherentScatteringKernel`, `coherentScatteringKernel_symm`, `abs_coherentScatteringKernel_le`,
  `rank_scatteringKernelBlock_coherent_le`, `isStrongCluster_coherentGlobalOperator_one`.
- `isStrongCluster_realistic3DGlobalOperator_one`.

## Source correspondence

- `main.tex` (`arXiv:2602.21958v1`):
  - Section 2 (`\label{eq:emissivity}`, lines 200–204): `IsPhotonConservingKernel`,
    `isPhotonConservingKernel_legendre_of_prob`, `isPhotonConservingKernel_legendre_iff`,
    `isPhotonConservingKernel_pontazaReddy`, `isPhotonConservingKernel_crd_lorentzian`.
  - Section 5.1 (`\label{eq:mono_sol}`, lines 1160–1189): `legendreScatteringKernel`,
    `pontazaReddyCoeffs`, `rank_scatteringKernelBlock_legendre_le`,
    `rank_scatteringKernelBlock_legendre_eq`, `rank_scatteringKernelBlock_pontazaReddy_eq`,
    `isStrongCluster_monochromaticGlobalOperator_one`.
  - Section 5.2 (lines 1223–1262): `lorentzianProfile`, `crdScatteringKernel`,
    `rank_scatteringKernelBlock_crd_le_one`, `isStrongCluster_crdGlobalOperator_one`,
    `sigmaScattering_crd_physical_eq`, `isStrongCluster_crdGlobalOperator_physical_one`,
    `coherentScatteringKernel`, `rank_scatteringKernelBlock_coherent_le`,
    `isStrongCluster_coherentGlobalOperator_one`.
  - Section 5.3 (`\label{sec:3d}`, lines 1294–1362):
    `isStrongCluster_realistic3DGlobalOperator_one`.

## Formalization Notes

- None in Section 2 or Section 5 formulas (note line 1239 of the source writes
  `γ(τ, μ, ν) φ(ν) = (1 - t) / 2` with `t = τ μ / φ(ν)` along the vertical optical depth scale, so
  the outgoing profile factor `φ(ν)` cancels `γ(t, ν) = (1 - t) / (2 φ(ν))` inside `Σ_N`, as
  formalized in `sigmaScattering_crd_physical_eq` and
  `isStrongCluster_crdGlobalOperator_physical_one`; see `GlobalClustering` and `README.md` for
  the formalization notes on Sections 3–4).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2602_21958

private lemma abs_one_sub_div_two_le_half {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |(1 - t) / 2| ≤ 1 / 2 := by
  rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    two_pos.le

/-! ### 1. Photon Conservation Normalization -/

section PhotonConservation

/-- Photon conservation normalization for a redistribution kernel
`Φ : Ω_dir → Ω_dir → Ω_freq → Ω_freq → ℝ` over angular measure `(μ_Ω, S_Ω)` of total surface
`s_d` and frequency measure `(μ_F, F)`:
`(1 / s_d ^ 2) * ∫_{S_Ω} ∫_{S_Ω} ∫_F ∫_F Φ(Ω, Ω', ν, ν') dν' dν dΩ' dΩ = 1`. -/
def IsPhotonConservingKernel {Ω_dir Ω_freq : Type*} [MeasurableSpace Ω_dir]
    [MeasurableSpace Ω_freq] (μ_Ω : Measure Ω_dir) (μ_F : Measure Ω_freq)
    (S_Ω : Set Ω_dir) (F : Set Ω_freq) (s_d : ℝ)
    (Φ : Ω_dir → Ω_dir → Ω_freq → Ω_freq → ℝ) : Prop :=
  (1 / s_d ^ 2) *
      ∫ Ω in S_Ω, ∫ Ω' in S_Ω, ∫ ν in F, ∫ ν' in F, Φ Ω Ω' ν ν' ∂μ_F ∂μ_F ∂μ_Ω ∂μ_Ω = 1

/-- Definitional expansion of `IsPhotonConservingKernel`. -/
theorem isPhotonConservingKernel_def {Ω_dir Ω_freq : Type*} [MeasurableSpace Ω_dir]
    [MeasurableSpace Ω_freq] (μ_Ω : Measure Ω_dir) (μ_F : Measure Ω_freq)
    (S_Ω : Set Ω_dir) (F : Set Ω_freq) (s_d : ℝ)
    (Φ : Ω_dir → Ω_dir → Ω_freq → Ω_freq → ℝ) :
    IsPhotonConservingKernel μ_Ω μ_F S_Ω F s_d Φ ↔
      (1 / s_d ^ 2) *
        ∫ Ω in S_Ω, ∫ Ω' in S_Ω, ∫ ν in F, ∫ ν' in F, Φ Ω Ω' ν ν' ∂μ_F ∂μ_F ∂μ_Ω ∂μ_Ω = 1 :=
  Iff.rfl

end PhotonConservation

/-! ### 2. Monochromatic Legendre Kernel Model (Section 5.1) -/

section Monochromatic

/-- Finite Legendre expansion scattering kernel
`Φ(μ, μ') = ∑_{ℓ=0}^{L} d_ℓ P_ℓ(μ) P_ℓ(μ')`. -/
def legendreScatteringKernel (d : ℕ → ℝ) (L : ℕ) (μ μ' : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range (L + 1), d ℓ * (Polynomial.legendre ℓ).eval μ * (Polynomial.legendre ℓ).eval μ'

/-- Definitional expansion of `legendreScatteringKernel`. -/
theorem legendreScatteringKernel_def (d : ℕ → ℝ) (L : ℕ) (μ μ' : ℝ) :
    legendreScatteringKernel d L μ μ' =
      ∑ ℓ ∈ Finset.range (L + 1),
        d ℓ * (Polynomial.legendre ℓ).eval μ * (Polynomial.legendre ℓ).eval μ' := rfl

@[simp, grind =]
theorem legendreScatteringKernel_apply (d : ℕ → ℝ) (L : ℕ) (μ μ' : ℝ) :
    legendreScatteringKernel d L μ μ' =
      ∑ ℓ ∈ Finset.range (L + 1),
        d ℓ * (Polynomial.legendre ℓ).eval μ * (Polynomial.legendre ℓ).eval μ' := rfl

/-- Symmetry of `legendreScatteringKernel`. -/
theorem legendreScatteringKernel_symm (d : ℕ → ℝ) (L : ℕ) (μ μ' : ℝ) :
    legendreScatteringKernel d L μ μ' = legendreScatteringKernel d L μ' μ := by
  simp only [legendreScatteringKernel_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Uniform bound `|Φ(μ, μ')| ≤ ∑_{ℓ=0}^{L} |d_ℓ|` for `μ, μ' ∈ [-1, 1]`, using `|P_ℓ(t)| ≤ 1`.
-/
theorem abs_legendreScatteringKernel_le (d : ℕ → ℝ) (L : ℕ) {μ μ' : ℝ}
    (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) (hμ' : μ' ∈ Set.Icc (-1 : ℝ) 1) :
    |legendreScatteringKernel d L μ μ'| ≤ ∑ ℓ ∈ Finset.range (L + 1), |d ℓ| := by
  rw [legendreScatteringKernel_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have h1 := Polynomial.abs_legendre_eval_le_one ℓ hμ
  have h2 := Polynomial.abs_legendre_eval_le_one ℓ hμ'
  calc |d ℓ| * |(Polynomial.legendre ℓ).eval μ| * |(Polynomial.legendre ℓ).eval μ'|
      ≤ |d ℓ| * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) zero_le_one)
    _ = |d ℓ| := by ring

/-- Exact angular integral of `legendreScatteringKernel`:
`∫_{-1}^1 ∫_{-1}^1 (∑_{ℓ=0}^{L} d_ℓ P_ℓ(μ) P_ℓ(μ')) dμ' dμ = 4 d_0`. -/
theorem integral_legendreScatteringKernel_eq (d : ℕ → ℝ) (L : ℕ) :
    ∫ μ in (-1 : ℝ)..1, ∫ μ' in (-1 : ℝ)..1, legendreScatteringKernel d L μ μ' = 4 * d 0 := by
  have hint_orth (ℓ : ℕ) :
      ∫ t in (-1 : ℝ)..1, (Polynomial.legendre ℓ).eval t = if ℓ = 0 then 2 else 0 := by
    have h := Polynomial.integral_legendre_mul_legendre ℓ 0
    simp only [Polynomial.legendre_zero, Polynomial.eval_one, mul_one] at h
    rw [h]; split_ifs with h0
    · subst h0; norm_num
    · rfl
  have hint_in (μ : ℝ) :
      ∫ μ' in (-1 : ℝ)..1, legendreScatteringKernel d L μ μ' = 2 * d 0 := by
    simp only [legendreScatteringKernel_apply]
    have hi : ∀ ℓ ∈ Finset.range (L + 1), IntervalIntegrable
        (fun μ' ↦ d ℓ * (Polynomial.legendre ℓ).eval μ * (Polynomial.legendre ℓ).eval μ')
        volume (-1) 1 := fun ℓ _ ↦ (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
    rw [intervalIntegral.integral_finsetSum hi]
    have hterm (ℓ : ℕ) :
        ∫ μ' in (-1 : ℝ)..1,
          d ℓ * (Polynomial.legendre ℓ).eval μ * (Polynomial.legendre ℓ).eval μ' =
          if ℓ = 0 then 2 * d 0 else 0 := by
      rw [intervalIntegral.integral_const_mul, hint_orth]
      split_ifs with h0
      · subst h0; simp [Polynomial.legendre_zero, Polynomial.eval_one]; ring
      · simp
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' (Finset.range (L + 1)) 0 (fun _ ↦ 2 * d 0)]
    simp [Finset.mem_range]
  simp_rw [hint_in, intervalIntegral.integral_const, sub_neg_eq_add]
  ring

/-- On the angular interval `[-1, 1]` of total measure `s_d = 2` and any frequency domain `(μ_F, F)`
with unit total mass `μ_F.real F = 1` (covering both a single-frequency Dirac measure `F = {ν₀}` and
the unit interval `[0, 1]`), the monochromatic Legendre kernel `legendreScatteringKernel d L`
satisfies photon conservation if and only if `d 0 = 1`. -/
theorem isPhotonConservingKernel_legendre_of_prob {Ω_freq : Type*} [MeasurableSpace Ω_freq]
    (μ_F : Measure Ω_freq) (F : Set Ω_freq) (hF_mass : μ_F.real F = 1) (d : ℕ → ℝ) (L : ℕ) :
    IsPhotonConservingKernel volume μ_F (Set.Icc (-1 : ℝ) 1) F 2
      (fun μ μ' _ _ ↦ legendreScatteringKernel d L μ μ') ↔ d 0 = 1 := by
  rw [isPhotonConservingKernel_def]
  have hF (c : ℝ) : ∫ _x in F, c ∂μ_F = c := by simp [hF_mass]
  have hΩ (f : ℝ → ℝ) : ∫ x in Set.Icc (-1 : ℝ) 1, f x = ∫ x in (-1 : ℝ)..1, f x := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp_rw [hF, hΩ]
  rw [integral_legendreScatteringKernel_eq]
  constructor <;> intro h <;> linarith

/-- On the angular interval `[-1, 1]` of total measure `s_d = 2` and normalized frequency interval
`[0, 1]`, the frequency-independent Legendre kernel `legendreScatteringKernel d L` satisfies photon
conservation if and only if `d 0 = 1`. -/
theorem isPhotonConservingKernel_legendre_iff (d : ℕ → ℝ) (L : ℕ) :
    IsPhotonConservingKernel volume volume (Set.Icc (-1 : ℝ) 1) (Set.Icc (0 : ℝ) 1) 2
      (fun μ μ' _ _ ↦ legendreScatteringKernel d L μ μ') ↔ d 0 = 1 :=
  isPhotonConservingKernel_legendre_of_prob volume (Set.Icc 0 1) (by simp [Real.volume_real_Icc])
    d L

/-- The discrete Legendre scattering kernel block
`scatteringKernelBlock (fun k₁ k₂ ↦ legendreScatteringKernel d L (μ k₁) (μ k₂))` has rank at most
`L + 1`. -/
theorem rank_scatteringKernelBlock_legendre_le {N_r : ℕ} (d : ℕ → ℝ) (L : ℕ)
    (μ : Fin N_r → ℝ) :
    (scatteringKernelBlock fun k₁ k₂ ↦
      legendreScatteringKernel d L (μ k₁) (μ k₂)).rank ≤ L + 1 := by
  let U : Matrix (Fin N_r) (Fin (L + 1)) ℝ :=
    Matrix.of fun k₁ ℓ ↦ d ℓ * (Polynomial.legendre ℓ).eval (μ k₁)
  let V : Matrix (Fin (L + 1)) (Fin N_r) ℝ :=
    Matrix.of fun ℓ k₂ ↦ (Polynomial.legendre ℓ).eval (μ k₂)
  have hfac : scatteringKernelBlock (fun k₁ k₂ ↦ legendreScatteringKernel d L (μ k₁) (μ k₂)) =
      U * V := by
    ext k₁ k₂
    simp only [scatteringKernelBlock_apply, legendreScatteringKernel_apply, Matrix.mul_apply, U, V,
      Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun ℓ ↦ d ℓ * (Polynomial.legendre ℓ).eval (μ k₁) *
      (Polynomial.legendre ℓ).eval (μ k₂))]
  rw [hfac]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa using Matrix.rank_le_width U)

private lemma eq_zero_of_sum_legendre_eval_eq_zero {N_r L : ℕ} {μ : Fin N_r → ℝ}
    (hNr : L + 1 ≤ N_r) (hμ : Function.Injective μ) {c : Fin (L + 1) → ℝ}
    (hc : ∀ k : Fin N_r,
      ∑ ℓ : Fin (L + 1), c ℓ * (Polynomial.legendre (ℓ : ℕ)).eval (μ k) = 0) :
    c = 0 := by
  let P : Polynomial ℝ :=
    ∑ ℓ : Fin (L + 1), Polynomial.C (c ℓ) * Polynomial.legendre (ℓ : ℕ)
  have hP_eval (x : ℝ) :
      P.eval x = ∑ ℓ : Fin (L + 1), c ℓ * (Polynomial.legendre (ℓ : ℕ)).eval x := by
    simpa only [P, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
      map_sum (Polynomial.evalRingHom x)
        (fun ℓ : Fin (L + 1) ↦ Polynomial.C (c ℓ) * Polynomial.legendre (ℓ : ℕ)) Finset.univ
  have hP_deg : P.natDegree ≤ L := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le L, fun ℓ _ ↦ ?_⟩
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_legendre]
    exact Nat.lt_succ_iff.mp ℓ.isLt
  have hP_zero : P = 0 := by
    by_contra hP_ne
    let S : Finset ℝ := Finset.univ.image μ
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot, hP_eval]
      exact hc k
    have hcard1 : N_r = S.card := by
      rw [Finset.card_image_of_injective _ hμ, Finset.card_univ, Fintype.card_fin]
    have hcard2 : S.card ≤ P.natDegree :=
      (Finset.card_le_card hS_sub).trans
        ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))
    omega
  ext m
  have hint : ∫ t in (-1 : ℝ)..1, P.eval t * (Polynomial.legendre (m : ℕ)).eval t = 0 := by
    simp [hP_zero]
  have hint_eq :
      ∫ t in (-1 : ℝ)..1, P.eval t * (Polynomial.legendre (m : ℕ)).eval t =
        c m * (2 / (2 * ((m : ℕ) : ℝ) + 1)) := by
    simp_rw [hP_eval, Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum (fun ℓ _ ↦
      (Continuous.intervalIntegrable (by fun_prop) (-1) 1))]
    simp_rw [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
    rw [Finset.sum_eq_single m (fun ℓ _ hℓm ↦ by simp [Fin.val_ne_of_ne hℓm])
      (fun hm ↦ absurd (Finset.mem_univ m) hm)]
    simp
  rw [hint_eq, mul_eq_zero] at hint
  have hpos : (0 : ℝ) < 2 / (2 * ((m : ℕ) : ℝ) + 1) := by positivity
  exact hint.resolve_right hpos.ne'

/-- For `N_r ≥ L + 1` pairwise distinct angular nodes `μ` and nonzero Legendre expansion
coefficients `d 0, ..., d L`, the discrete scattering kernel block has exact rank `L + 1`. -/
theorem rank_scatteringKernelBlock_legendre_eq {N_r : ℕ} {d : ℕ → ℝ} {L : ℕ}
    {μ : Fin N_r → ℝ} (hNr : L + 1 ≤ N_r) (hμ : Function.Injective μ)
    (hd : ∀ ℓ ≤ L, d ℓ ≠ 0) :
    (scatteringKernelBlock fun k₁ k₂ ↦
      legendreScatteringKernel d L (μ k₁) (μ k₂)).rank = L + 1 := by
  let D : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
    Matrix.diagonal fun ℓ : Fin (L + 1) ↦ d (ℓ : ℕ)
  let V : Matrix (Fin (L + 1)) (Fin N_r) ℝ :=
    Matrix.of fun ℓ k₂ ↦ (Polynomial.legendre (ℓ : ℕ)).eval (μ k₂)
  let U : Matrix (Fin N_r) (Fin (L + 1)) ℝ := Vᵀ * D
  have hU_entry (k₁ : Fin N_r) (ℓ : Fin (L + 1)) :
      U k₁ ℓ = V ℓ k₁ * d (ℓ : ℕ) := by
    simp [U, D, Matrix.mul_diagonal]
  have hfac : scatteringKernelBlock (fun k₁ k₂ ↦ legendreScatteringKernel d L (μ k₁) (μ k₂)) =
      U * V := by
    ext k₁ k₂
    simp only [scatteringKernelBlock_apply, legendreScatteringKernel_apply, Matrix.mul_apply,
      hU_entry, V, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun ℓ ↦
      (Polynomial.legendre ℓ).eval (μ k₁) * d ℓ * (Polynomial.legendre ℓ).eval (μ k₂))]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hVT_inj : Function.Injective Vᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    refine eq_zero_of_sum_legendre_eval_eq_zero hNr hμ fun k ↦ ?_
    have hck := congrFun hc k
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, V,
      Matrix.of_apply, Pi.zero_apply] at hck
    simpa only [mul_comm] using hck
  have hU_inj : Function.Injective U.mulVecLin := by
    intro c₁ c₂ h
    have hD : D.mulVecLin c₁ = D.mulVecLin c₂ := by
      apply hVT_inj
      simpa only [U, Matrix.mulVecLin_mul, LinearMap.comp_apply] using h
    ext ℓ
    have hℓ := congrFun hD ℓ
    simp only [D, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal] at hℓ
    exact mul_left_cancel₀ (hd (ℓ : ℕ) (Nat.lt_succ_iff.mp ℓ.isLt)) hℓ
  have hG_inj : Function.Injective (V * Vᵀ).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    have hdot : dotProduct (Vᵀ *ᵥ c) (Vᵀ *ᵥ c) = 0 := by
      calc dotProduct (Vᵀ *ᵥ c) (Vᵀ *ᵥ c)
          = dotProduct (V *ᵥ (Vᵀ *ᵥ c)) c := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = dotProduct ((V * Vᵀ) *ᵥ c) c := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hc, zero_dotProduct]
    have hv0 : Vᵀ.mulVecLin c = 0 := by
      ext k
      have hsum : ∑ j : Fin N_r, (Vᵀ *ᵥ c) j * (Vᵀ *ᵥ c) j = 0 := hdot
      have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg _)).mp hsum
        k (Finset.mem_univ k)
      exact mul_self_eq_zero.mp hk
    exact hVT_inj (by simpa using hv0)
  have hV_surj : Function.Surjective V.mulVecLin := by
    intro y
    obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp hG_inj y
    exact ⟨Vᵀ.mulVecLin c, by simpa [Matrix.mulVecLin_mul] using hc⟩
  rw [hfac, Matrix.rank, Matrix.mulVecLin_mul,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hV_surj),
    ← (LinearEquiv.ofInjective U.mulVecLin hU_inj).finrank_eq, Module.finrank_fin_fun]

/-- Eight-term (`L = 7`) Legendre phase-function coefficients `{d_0, ..., d_7}` of Pontaza and
Reddy (2005), extended by zero for `ℓ > 7`. -/
def pontazaReddyCoeffs : ℕ → ℝ
  | 0 => 1
  | 1 => 1.98398
  | 2 => 1.50823
  | 3 => 0.70075
  | 4 => 0.23489
  | 5 => 0.05133
  | 6 => 0.00760
  | 7 => 0.00048
  | _ => 0

/-- Zeroth Pontaza–Reddy coefficient `pontazaReddyCoeffs 0 = 1`. -/
@[simp, grind =]
theorem pontazaReddyCoeffs_zero : pontazaReddyCoeffs 0 = 1 := rfl

/-- Photon conservation for the eight-term (`L = 7`) Pontaza–Reddy Legendre scattering kernel on
`[-1, 1]` with unit frequency interval `[0, 1]`. -/
theorem isPhotonConservingKernel_pontazaReddy :
    IsPhotonConservingKernel volume volume (Set.Icc (-1 : ℝ) 1) (Set.Icc (0 : ℝ) 1) 2
      (fun μ μ' _ _ ↦ legendreScatteringKernel pontazaReddyCoeffs 7 μ μ') :=
  (isPhotonConservingKernel_legendre_iff pontazaReddyCoeffs 7).mpr pontazaReddyCoeffs_zero

/-- For `N_r ≥ 8` pairwise distinct angular nodes `μ`, the discrete scattering block for the
eight-term (`L = 7`) Pontaza–Reddy Legendre kernel has exact rank `8`. -/
theorem rank_scatteringKernelBlock_pontazaReddy_eq {N_r : ℕ} {μ : Fin N_r → ℝ}
    (hNr : 8 ≤ N_r) (hμ : Function.Injective μ) :
    (scatteringKernelBlock fun k₁ k₂ ↦
      legendreScatteringKernel pontazaReddyCoeffs 7 (μ k₁) (μ k₂)).rank = 8 :=
  rank_scatteringKernelBlock_legendre_eq hNr hμ fun ℓ hℓ ↦ by
    interval_cases ℓ <;> norm_num [pontazaReddyCoeffs]

/-- Exact sum of the `L = 7` Pontaza–Reddy coefficients (which are all nonnegative). -/
theorem pontazaReddyCoeffs_sum_abs_eq :
    ∑ ℓ ∈ Finset.range 8, |pontazaReddyCoeffs ℓ| = 5.48726 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pontazaReddyCoeffs]
  norm_num

/-- **Monochromatic Legendre Global Operator**: under `γ(t) = (1 - t) / 2` on `t ∈ [0, 1]`,
Legendre kernel `Φ(μ, μ') = legendreScatteringKernel d L μ μ'` with nodes `μ_k ∈ [-1, 1]`,
bounded quadrature weights `|w_k| ≤ M_w`, and bounded optical-depth steps `0 ≤ δ N k l` with
`N_s N * δ N k l ≤ T_max`, the monochromatic global radiative transfer operator is strongly
clustered at `1` in both singular values and eigenvalues. -/
theorem isStrongCluster_monochromaticGlobalOperator_one {N_s N_r : ℕ → ℕ}
    {δ : ∀ N, Fin (N_r N) → Fin (N_s N - 1) → ℝ}
    {t_grid : ∀ N, Fin (N_s N) → ℝ} {μ : ∀ N, Fin (N_r N) → ℝ} {w : ∀ N, Fin (N_r N) → ℝ}
    (d : ℕ → ℝ) (L : ℕ) {T_max M_w : ℝ} (hT : 0 ≤ T_max) (hM_w : 0 ≤ M_w)
    (ht : ∀ N i, t_grid N i ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ N k, μ N k ∈ Set.Icc (-1 : ℝ) 1)
    (hw : ∀ N k, |w N k| ≤ M_w)
    (hδ : ∀ N k l, 0 ≤ δ N k l ∧ (N_s N : ℝ) * δ N k l ≤ T_max) :
    let γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ := fun N i _ ↦ (1 - t_grid N i) / 2
    let Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ :=
      fun N _ k k' ↦ legendreScatteringKernel d L (μ N k) (μ N k')
    let A : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ := fun N ↦
      globalRTOperator (lambdaTransfer (lambdaRayBlock (N_s N) (N_r N) (δ N)))
        (sigmaScattering (γ N) (Φ N) (w N))
    (∀ N, Matrix.schattenNorm 2 (A N - 1) ≤
        (1 / 2) * (∑ ℓ ∈ Finset.range (L + 1), |d ℓ|) * M_w * Real.sqrt T_max) ∧
      Matrix.IsStrongSingularValueCluster (fun N ↦ N_s N * N_r N) A 1 ∧
      Matrix.IsStrongEigenvalueCluster (fun N ↦ N_s N * N_r N) A 1 :=
  isStrongCluster_globalRTOperator_lambdaTransfer_one hT (by norm_num)
    (Finset.sum_nonneg fun ℓ _ ↦ abs_nonneg _) hM_w hδ
    (fun N i _ ↦ abs_one_sub_div_two_le_half (ht N i))
    (fun N _ k k' ↦ abs_legendreScatteringKernel_le d L (hμ N k) (hμ N k')) hw

end Monochromatic

/-! ### 3. Isotropic Lorentzian CRD and Coherent Scattering Models (Section 5.2)

In the isotropic regime of Section 5.2 (`main.tex` lines 1223–1244):
- For **complete redistribution (CRD)** (`Φ_CRD(ν, ν') = φ(ν) φ(ν')`), the physical extinction
  coefficient `χ(t, ν) = (κ(t) + σ(t)) φ(ν)` with `σ(t) / (κ(t) + σ(t)) = 1 - t` yields
  `γ(t, ν) = (1 - t) / (2 φ(ν))` (line 1239), which diverges as `|ν| → ∞` for the Lorentzian
  profile `φ(ν) = (1 / π)(1 + ν²)⁻¹`, yet cancels `φ(ν)` in `γ(t, ν) Φ_CRD(ν, ν') = ((1 - t) / 2)
  φ(ν')` (`sigmaScattering_crd_physical_eq`).
- For **coherent scattering** (`S_COH`, lines 1228–1231), photons scatter isotropically in angle
  without changing frequency (`Φ(ν, ν') = φ(ν') δ(ν - ν')` and `γ(t, ν) φ(ν) = (1 - t) / 2`). On a
  tensor-product ray grid `Fin (N_Ω * N_ν)` (`r = finProdFinEquiv (k_Ω, k_ν)`), the global
  quadrature weight matrix `weightMatrix` scales by `1 / (N_Ω * N_ν)`; defining
  `coherentScatteringKernel N_Ω N_ν r r'` to equal `N_ν` when `k_ν = k_ν'` and `0` otherwise cancels
  `1 / N_ν` so that `(1 / (N_Ω * N_ν)) * coherentScatteringKernel N_Ω N_ν r r'` reproduces the exact
  `1 / N_Ω` angular quadrature at fixed frequency `k_ν`. -/

section Isotropic

/-- Normalized Lorentzian absorption profile `φ(ν) = (1 / π) * (1 + ν ^ 2)⁻¹`. -/
def lorentzianProfile (ν : ℝ) : ℝ :=
  (1 / Real.pi) * (1 + ν ^ 2)⁻¹

/-- Definitional expansion of `lorentzianProfile`. -/
theorem lorentzianProfile_def (ν : ℝ) :
    lorentzianProfile ν = (1 / Real.pi) * (1 + ν ^ 2)⁻¹ := rfl

@[simp, grind =]
theorem lorentzianProfile_apply (ν : ℝ) :
    lorentzianProfile ν = (1 / Real.pi) * (1 + ν ^ 2)⁻¹ := rfl

/-- Strict positivity of `lorentzianProfile`. -/
theorem lorentzianProfile_pos (ν : ℝ) : 0 < lorentzianProfile ν := by
  rw [lorentzianProfile_apply]
  exact mul_pos (one_div_pos.mpr Real.pi_pos) (inv_pos.mpr (by positivity))

/-- Uniform bound `lorentzianProfile ν ≤ 1 / π` for every `ν : ℝ`. -/
theorem lorentzianProfile_le_inv_pi (ν : ℝ) : lorentzianProfile ν ≤ 1 / Real.pi := by
  rw [lorentzianProfile_apply]
  have hle : (1 + ν ^ 2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ν])
  exact mul_le_of_le_one_right (one_div_nonneg.mpr Real.pi_pos.le) hle

/-- Integrability of `lorentzianProfile` on `ℝ`. -/
theorem integrable_lorentzianProfile : Integrable lorentzianProfile := by
  rw [show lorentzianProfile = fun ν ↦ (1 / Real.pi) * (1 + ν ^ 2)⁻¹ from rfl]
  exact integrable_inv_one_add_sq.const_mul (1 / Real.pi)

/-- Exact normalization `∫ ν : ℝ, lorentzianProfile ν = 1`. -/
theorem integral_lorentzianProfile_eq_one : ∫ ν : ℝ, lorentzianProfile ν = 1 := by
  rw [show lorentzianProfile = fun ν ↦ (1 / Real.pi) * (1 + ν ^ 2)⁻¹ from rfl,
    integral_const_mul, integral_univ_inv_one_add_sq, one_div_mul_cancel Real.pi_ne_zero]

/-- Separable Complete Redistribution (CRD) kernel `Φ_CRD(ν, ν') = φ(ν) * φ(ν')`. -/
def crdScatteringKernel (φ : ℝ → ℝ) (ν ν' : ℝ) : ℝ :=
  φ ν * φ ν'

/-- Definitional expansion of `crdScatteringKernel`. -/
theorem crdScatteringKernel_def (φ : ℝ → ℝ) (ν ν' : ℝ) :
    crdScatteringKernel φ ν ν' = φ ν * φ ν' := rfl

@[simp, grind =]
theorem crdScatteringKernel_apply (φ : ℝ → ℝ) (ν ν' : ℝ) :
    crdScatteringKernel φ ν ν' = φ ν * φ ν' := rfl

/-- Symmetry of `crdScatteringKernel`. -/
theorem crdScatteringKernel_symm (φ : ℝ → ℝ) (ν ν' : ℝ) :
    crdScatteringKernel φ ν ν' = crdScatteringKernel φ ν' ν :=
  mul_comm (φ ν) (φ ν')

/-- Photon conservation on angular interval `[-1, 1]` (`s_d = 2`) and full reduced-frequency line
`ℝ` (`Set.univ`) for the isotropic Lorentzian complete-redistribution kernel
`crdScatteringKernel lorentzianProfile`. -/
theorem isPhotonConservingKernel_crd_lorentzian :
    IsPhotonConservingKernel volume volume (Set.Icc (-1 : ℝ) 1) Set.univ 2
      (fun _ _ ν ν' ↦ crdScatteringKernel lorentzianProfile ν ν') := by
  rw [isPhotonConservingKernel_def]
  have hν' (ν : ℝ) :
      ∫ ν' in Set.univ, crdScatteringKernel lorentzianProfile ν ν' = lorentzianProfile ν := by
    rw [Measure.restrict_univ]
    simp_rw [crdScatteringKernel_apply]
    rw [integral_const_mul, integral_lorentzianProfile_eq_one, mul_one]
  have hν : ∫ ν in Set.univ, lorentzianProfile ν = 1 := by
    rw [Measure.restrict_univ, integral_lorentzianProfile_eq_one]
  have hΩ (c : ℝ) : ∫ _x in Set.Icc (-1 : ℝ) 1, c = 2 * c := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp_rw [hν', hν, hΩ]
  norm_num

/-- Rank bound `≤ 1` for any separable complete-redistribution block
`scatteringKernelBlock (fun k₁ k₂ ↦ crdScatteringKernel φ (ν k₁) (ν k₂))`. -/
theorem rank_scatteringKernelBlock_crd_le_one {N_r : ℕ} (φ : ℝ → ℝ) (ν : Fin N_r → ℝ) :
    (scatteringKernelBlock fun k₁ k₂ ↦ crdScatteringKernel φ (ν k₁) (ν k₂)).rank ≤ 1 := by
  have hfac : scatteringKernelBlock (fun k₁ k₂ ↦ crdScatteringKernel φ (ν k₁) (ν k₂)) =
      Matrix.vecMulVec (fun k ↦ φ (ν k)) (fun k ↦ φ (ν k)) := by
    ext k₁ k₂; rfl
  rw [hfac]
  exact Matrix.rank_vecMulVec_le _ _

/-- **Isotropic Lorentzian CRD Global Operator** (bounded-coefficient form): with
`γ(t) = (1 - t) / 2` on `t ∈ [0, 1]`, separable Lorentzian kernel
`Φ_CRD(ν, ν') = crdScatteringKernel lorentzianProfile ν ν'`, bounded quadrature weights
`|w_k| ≤ M_w`, and bounded optical-depth steps `0 ≤ δ N k l` with `N_s N * δ N k l ≤ T_max`, the
CRD global operator is strongly clustered at `1` in both singular values and eigenvalues. -/
theorem isStrongCluster_crdGlobalOperator_one {N_s N_r : ℕ → ℕ}
    {δ : ∀ N, Fin (N_r N) → Fin (N_s N - 1) → ℝ}
    {t_grid : ∀ N, Fin (N_s N) → ℝ} {ν : ∀ N, Fin (N_r N) → ℝ} {w : ∀ N, Fin (N_r N) → ℝ}
    {T_max M_w : ℝ} (hT : 0 ≤ T_max) (hM_w : 0 ≤ M_w)
    (ht : ∀ N i, t_grid N i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ N k, |w N k| ≤ M_w)
    (hδ : ∀ N k l, 0 ≤ δ N k l ∧ (N_s N : ℝ) * δ N k l ≤ T_max) :
    let γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ := fun N i _ ↦ (1 - t_grid N i) / 2
    let Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ :=
      fun N _ k k' ↦ crdScatteringKernel lorentzianProfile (ν N k) (ν N k')
    let A : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ := fun N ↦
      globalRTOperator (lambdaTransfer (lambdaRayBlock (N_s N) (N_r N) (δ N)))
        (sigmaScattering (γ N) (Φ N) (w N))
    (∀ N, Matrix.schattenNorm 2 (A N - 1) ≤
        (1 / 2) * (1 / Real.pi) ^ 2 * M_w * Real.sqrt T_max) ∧
      Matrix.IsStrongSingularValueCluster (fun N ↦ N_s N * N_r N) A 1 ∧
      Matrix.IsStrongEigenvalueCluster (fun N ↦ N_s N * N_r N) A 1 := by
  refine isStrongCluster_globalRTOperator_lambdaTransfer_one hT (by norm_num)
    (sq_nonneg _) hM_w hδ (fun N i _ ↦ abs_one_sub_div_two_le_half (ht N i))
    (fun N _ k k' ↦ ?_) hw
  rw [crdScatteringKernel_apply, abs_mul,
    abs_of_pos (lorentzianProfile_pos _), abs_of_pos (lorentzianProfile_pos _), sq]
  exact mul_le_mul (lorentzianProfile_le_inv_pi _) (lorentzianProfile_le_inv_pi _)
    (lorentzianProfile_pos _).le (one_div_nonneg.mpr Real.pi_pos.le)

/-- Exact cancellation of the outgoing Lorentzian profile in `sigmaScattering` under the physical
scattering-to-extinction coefficient `γ(t, ν) = (1 - t) / (2 * lorentzianProfile ν)` (which is
unbounded as `|ν| → ∞` yet satisfies `γ(t, ν) * crdScatteringKernel lorentzianProfile ν ν' =
((1 - t) / 2) * lorentzianProfile ν'`). -/
theorem sigmaScattering_crd_physical_eq {N_s N_r : ℕ}
    (t_grid : Fin N_s → ℝ) (ν : Fin N_r → ℝ) (w : Fin N_r → ℝ) :
    sigmaScattering (fun i k ↦ (1 - t_grid i) / (2 * lorentzianProfile (ν k)))
        (fun _ k k' ↦ crdScatteringKernel lorentzianProfile (ν k) (ν k')) w =
      sigmaScattering (fun i _ ↦ (1 - t_grid i) / 2)
        (fun _ _ k' ↦ lorentzianProfile (ν k')) w := by
  ext p q
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, k'⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [sigmaScattering_apply, crdScatteringKernel_apply]
  split_ifs with hij
  · have hne : lorentzianProfile (ν k) ≠ 0 := (lorentzianProfile_pos (ν k)).ne'
    field_simp [hne]
  · rfl

/-- **Isotropic Lorentzian CRD Global Operator** (physical parameterization): for the unbounded
frequency-dependent coefficient `γ(t, ν) = (1 - t) / (2 * lorentzianProfile ν)` with `t ∈ [0, 1]`,
`Φ_CRD(ν, ν') = crdScatteringKernel lorentzianProfile ν ν'`, bounded quadrature weights
`|w_k| ≤ M_w`, and bounded optical-depth steps `0 ≤ δ N k l` with `N_s N * δ N k l ≤ T_max`, the
global CRD operator satisfies `‖A_N - 1‖_{S,2} ≤ (1 / (2 π)) M_w √T_max` and is strongly clustered
at `1` in both singular values and eigenvalues. -/
theorem isStrongCluster_crdGlobalOperator_physical_one {N_s N_r : ℕ → ℕ}
    {δ : ∀ N, Fin (N_r N) → Fin (N_s N - 1) → ℝ}
    {t_grid : ∀ N, Fin (N_s N) → ℝ} {ν : ∀ N, Fin (N_r N) → ℝ} {w : ∀ N, Fin (N_r N) → ℝ}
    {T_max M_w : ℝ} (hT : 0 ≤ T_max) (hM_w : 0 ≤ M_w)
    (ht : ∀ N i, t_grid N i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ N k, |w N k| ≤ M_w)
    (hδ : ∀ N k l, 0 ≤ δ N k l ∧ (N_s N : ℝ) * δ N k l ≤ T_max) :
    let γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ :=
      fun N i k ↦ (1 - t_grid N i) / (2 * lorentzianProfile (ν N k))
    let Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ :=
      fun N _ k k' ↦ crdScatteringKernel lorentzianProfile (ν N k) (ν N k')
    let A : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ := fun N ↦
      globalRTOperator (lambdaTransfer (lambdaRayBlock (N_s N) (N_r N) (δ N)))
        (sigmaScattering (γ N) (Φ N) (w N))
    (∀ N, Matrix.schattenNorm 2 (A N - 1) ≤
        (1 / (2 * Real.pi)) * M_w * Real.sqrt T_max) ∧
      Matrix.IsStrongSingularValueCluster (fun N ↦ N_s N * N_r N) A 1 ∧
      Matrix.IsStrongEigenvalueCluster (fun N ↦ N_s N * N_r N) A 1 := by
  intro γ Φ A
  let γ₀ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ := fun N i _ ↦ (1 - t_grid N i) / 2
  let Φ₀ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ :=
    fun N _ _ k' ↦ lorentzianProfile (ν N k')
  let A₀ : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ := fun N ↦
    globalRTOperator (lambdaTransfer (lambdaRayBlock (N_s N) (N_r N) (δ N)))
      (sigmaScattering (γ₀ N) (Φ₀ N) (w N))
  have hA_eq : A = A₀ := funext fun N ↦ by
    dsimp only [A, A₀, γ, Φ, γ₀, Φ₀]
    rw [sigmaScattering_crd_physical_eq]
  have hcl := isStrongCluster_globalRTOperator_lambdaTransfer_one
    (γ := γ₀) (Φ := Φ₀) hT (by norm_num) (one_div_nonneg.mpr Real.pi_pos.le) hM_w hδ
    (fun N i _ ↦ abs_one_sub_div_two_le_half (ht N i))
    (fun N _ _ k' ↦ by
      rw [abs_of_pos (lorentzianProfile_pos _)]
      exact lorentzianProfile_le_inv_pi _) hw
  rw [hA_eq]
  refine ⟨fun N ↦ (hcl.1 N).trans_eq (by ring), hcl.2.1, hcl.2.2⟩

/-- Discrete coherent-scattering kernel on a tensor-product angular-frequency ray grid
`Fin (N_Ω * N_ν)` (`r = finProdFinEquiv (k_Ω, k_ν)`), equal to `N_ν` when the incoming and outgoing
rays share the same frequency index and `0` otherwise. -/
def coherentScatteringKernel (N_Ω N_ν : ℕ) (r r' : Fin (N_Ω * N_ν)) : ℝ :=
  if (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm r').2 then (N_ν : ℝ) else 0

/-- Definitional expansion of `coherentScatteringKernel`. -/
theorem coherentScatteringKernel_def (N_Ω N_ν : ℕ) (r r' : Fin (N_Ω * N_ν)) :
    coherentScatteringKernel N_Ω N_ν r r' =
      if (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm r').2 then (N_ν : ℝ) else 0 := rfl

@[simp, grind =]
theorem coherentScatteringKernel_apply (N_Ω N_ν : ℕ) (r r' : Fin (N_Ω * N_ν)) :
    coherentScatteringKernel N_Ω N_ν r r' =
      if (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm r').2 then (N_ν : ℝ) else 0 := rfl

/-- Symmetry of `coherentScatteringKernel`. -/
theorem coherentScatteringKernel_symm (N_Ω N_ν : ℕ) (r r' : Fin (N_Ω * N_ν)) :
    coherentScatteringKernel N_Ω N_ν r r' = coherentScatteringKernel N_Ω N_ν r' r := by
  simp only [coherentScatteringKernel_apply, eq_comm]

/-- Entrywise bound `|coherentScatteringKernel N_Ω N_ν r r'| ≤ N_ν`. -/
theorem abs_coherentScatteringKernel_le (N_Ω N_ν : ℕ) (r r' : Fin (N_Ω * N_ν)) :
    |coherentScatteringKernel N_Ω N_ν r r'| ≤ (N_ν : ℝ) := by
  rw [coherentScatteringKernel_apply]
  split_ifs <;> simp

/-- The discrete coherent-scattering kernel block on `Fin (N_Ω * N_ν)` has rank at most `N_ν`. -/
theorem rank_scatteringKernelBlock_coherent_le (N_Ω N_ν : ℕ) :
    (scatteringKernelBlock (coherentScatteringKernel N_Ω N_ν)).rank ≤ N_ν := by
  let U : Matrix (Fin (N_Ω * N_ν)) (Fin N_ν) ℝ :=
    Matrix.of fun r m ↦ if (finProdFinEquiv.symm r).2 = m then (N_ν : ℝ) else 0
  let V : Matrix (Fin N_ν) (Fin (N_Ω * N_ν)) ℝ :=
    Matrix.of fun m r' ↦ if m = (finProdFinEquiv.symm r').2 then (1 : ℝ) else 0
  have hfac : scatteringKernelBlock (coherentScatteringKernel N_Ω N_ν) = U * V := by
    ext r r'
    simp only [scatteringKernelBlock_apply, coherentScatteringKernel_apply, Matrix.mul_apply, U, V,
      Matrix.of_apply]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm r).2
      (fun m _ hm ↦ by simp only [hm.symm, ↓reduceIte, zero_mul])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [↓reduceIte]
    split_ifs <;> ring
  rw [hfac]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa using Matrix.rank_le_width U)

/-- **Isotropic Coherent-Scattering Global Operator**: on a tensor-product ray grid
`Fin (N_Ω N * N_ν N)` with bounded frequency node count `N_ν N ≤ F_max` (including fixed `N_ν`
under spatial-angular refinement), `γ(t) = (1 - t) / 2` on `t ∈ [0, 1]`, bounded quadrature weights
`|w_r| ≤ M_w`, and bounded optical-depth steps `0 ≤ δ N r l` with `N_s N * δ N r l ≤ T_max`, the
coherent global radiative transfer operator is strongly clustered at `1` in both singular values and
eigenvalues. -/
theorem isStrongCluster_coherentGlobalOperator_one {N_s N_Ω N_ν : ℕ → ℕ}
    {δ : ∀ N, Fin (N_Ω N * N_ν N) → Fin (N_s N - 1) → ℝ}
    {t_grid : ∀ N, Fin (N_s N) → ℝ} {w : ∀ N, Fin (N_Ω N * N_ν N) → ℝ}
    {F_max : ℕ} {T_max M_w : ℝ} (hT : 0 ≤ T_max) (hM_w : 0 ≤ M_w)
    (hNν : ∀ N, N_ν N ≤ F_max)
    (ht : ∀ N i, t_grid N i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ N r, |w N r| ≤ M_w)
    (hδ : ∀ N r l, 0 ≤ δ N r l ∧ (N_s N : ℝ) * δ N r l ≤ T_max) :
    let γ : ∀ N, Fin (N_s N) → Fin (N_Ω N * N_ν N) → ℝ := fun N i _ ↦ (1 - t_grid N i) / 2
    let Φ : ∀ N, Fin (N_s N) → Fin (N_Ω N * N_ν N) → Fin (N_Ω N * N_ν N) → ℝ :=
      fun N _ ↦ coherentScatteringKernel (N_Ω N) (N_ν N)
    let A : ∀ N, Matrix (Fin (N_s N * (N_Ω N * N_ν N)))
        (Fin (N_s N * (N_Ω N * N_ν N))) ℝ := fun N ↦
      globalRTOperator
        (lambdaTransfer (lambdaRayBlock (N_s N) (N_Ω N * N_ν N) (δ N)))
        (sigmaScattering (γ N) (Φ N) (w N))
    (∀ N, Matrix.schattenNorm 2 (A N - 1) ≤
        (1 / 2) * (F_max : ℝ) * M_w * Real.sqrt T_max) ∧
      Matrix.IsStrongSingularValueCluster (fun N ↦ N_s N * (N_Ω N * N_ν N)) A 1 ∧
      Matrix.IsStrongEigenvalueCluster (fun N ↦ N_s N * (N_Ω N * N_ν N)) A 1 :=
  isStrongCluster_globalRTOperator_lambdaTransfer_one hT (by norm_num) (Nat.cast_nonneg F_max)
    hM_w hδ (fun N i _ ↦ abs_one_sub_div_two_le_half (ht N i))
    (fun N _ r r' ↦ (abs_coherentScatteringKernel_le _ _ r r').trans (Nat.cast_le.mpr (hNν N))) hw

end Isotropic

/-! ### 4. Realistic 3D Tensor-Product Radiative Transfer Model (Section 5.3) -/

section Realistic3D

/-- **3D Tensor-Product Radiative Transfer Global Operator**: for tensor-product spatial grids of
size `N_s = N_x * N_y * N_z` and tensor-product angular-frequency ray grids of size
`N_r = N_Ω * N_ν`, with Schur-bounded interpolation operators `‖T_{RC,k}‖ ≤ C_RC`,
`‖T_{CR,k}‖ ≤ C_CR`, bounded ray-averaged Schatten `2`-norm `(1 / N_r) ∑_k ‖Λ_{R,k}‖_{S,2}² ≤ C_R`,
and uniformly bounded `γ, Φ, w`, the 3D global operator `A_N = I_N - Λ_N Σ_N` is strongly clustered
at `1` in both singular values and eigenvalues under refinement along any combination of
`(N_x, N_y, N_z, N_Ω, N_ν)`. -/
theorem isStrongCluster_realistic3DGlobalOperator_one
    {N_x N_y N_z N_Ω N_ν : ℕ → ℕ}
    {ι : ∀ N, Fin (N_Ω N * N_ν N) → Type*}
    [∀ N k, Fintype (ι N k)] [∀ N k, DecidableEq (ι N k)]
    (T_RC : ∀ N k, Matrix (Fin (N_x N * N_y N * N_z N)) (ι N k) ℝ)
    (Λ_R : ∀ N k, Matrix (ι N k) (ι N k) ℝ)
    (T_CR : ∀ N k, Matrix (ι N k) (Fin (N_x N * N_y N * N_z N)) ℝ)
    {γ : ∀ N, Fin (N_x N * N_y N * N_z N) → Fin (N_Ω N * N_ν N) → ℝ}
    {Φ : ∀ N, Fin (N_x N * N_y N * N_z N) →
      Fin (N_Ω N * N_ν N) → Fin (N_Ω N * N_ν N) → ℝ}
    {w : ∀ N, Fin (N_Ω N * N_ν N) → ℝ} {C_RC C_CR C_R M_γ M_Φ M_w : ℝ}
    (hCR_bd : 0 ≤ C_R) (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hTRC : ∀ N k, ‖T_RC N k‖ ≤ C_RC) (hTCR : ∀ N k, ‖T_CR N k‖ ≤ C_CR)
    (havg : ∀ᶠ N in atTop,
      (1 / ((N_Ω N * N_ν N : ℕ) : ℝ)) *
        ∑ k : Fin (N_Ω N * N_ν N), Matrix.schattenNorm 2 (Λ_R N k) ^ 2 ≤ C_R)
    (hγ : ∀ N j k, |γ N j k| ≤ M_γ) (hΦ : ∀ N j k k', |Φ N j k k'| ≤ M_Φ)
    (hw : ∀ N k', |w N k'| ≤ M_w) :
    let N_s : ℕ → ℕ := fun N ↦ N_x N * N_y N * N_z N
    let N_r : ℕ → ℕ := fun N ↦ N_Ω N * N_ν N
    let A : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ := fun N ↦
      globalRTOperator (multiDimTransfer (T_RC N) (Λ_R N) (T_CR N))
        (sigmaScattering (γ N) (Φ N) (w N))
    Matrix.IsStrongSingularValueCluster (fun N ↦ N_s N * N_r N) A 1 ∧
      Matrix.IsStrongEigenvalueCluster (fun N ↦ N_s N * N_r N) A 1 :=
  isStrongCluster_globalRTOperator_multiDimTransfer_one T_RC Λ_R T_CR
    hCR_bd hM_γ hM_Φ hM_w hTRC hTCR havg hγ hΦ hw

end Realistic3D

end Papers.arxiv_2602_21958

end
