module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "Formalization of the Galerkin
   Construction for the Two-Dimensional Navier--Stokes Equations in Lean", arXiv:2609.33033,
   https://arxiv.org/abs/2609.33033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33033.BoundedDomainSpaces

/-!
# Spectral Galerkin Approximations and Horizon Consistency on Bounded Open Planar Domains

This module formalizes in Lean with standard Lean axioms the singular-value spectral
decomposition of $J_\Omega : V_\Omega \to H_\Omega$, the finite-dimensional spectral Galerkin spaces
$H_{\Omega, m} \subset H_\Omega$, the continuous lifts $E_{\Omega, m}$ and test projections
$Q_{\Omega, m}$, the global unforced Galerkin trajectories $U_m^N$ on integer horizons $[0, N]$,
and horizon restriction consistency $U_m^N(t) = U_m^M(t)$ for $N \le M$.

## Main declarations

- `Papers.arxiv_2609_33033.openDomainSpectralIndex`,
  `Papers.arxiv_2609_33033.openDomainEnergyBasis`,
  `Papers.arxiv_2609_33033.openDomainVelocityBasis`,
  `Papers.arxiv_2609_33033.openDomainSingularVal`,
  `Papers.arxiv_2609_33033.openDomainSpectralFinset`: paired singular-value Hilbert bases for
  $J_\Omega : V_\Omega \to H_\Omega$.
- `Papers.arxiv_2609_33033.openDomainGalerkinSpace`,
  `Papers.arxiv_2609_33033.openDomainGalerkinLift`,
  `Papers.arxiv_2609_33033.openDomainGalerkinTestProj`,
  `Papers.arxiv_2609_33033.openDomainGalerkinSol`,
  `Papers.arxiv_2609_33033.openDomainGalerkinSol_eq_of_le`: singular-value spectral Galerkin
  spaces on $\Omega$, global unforced Galerkin approximations on integer horizons $[0, N]$, and
  horizon restriction consistency.

## Source correspondence

- `main.tex` (`arXiv:2609.33033`, Section 8 lines 1898--1913):
  spectral Galerkin approximations and horizon consistency for Theorem 2.1
  (`thm:open-domain-global`).

## Formalization Notes

None.
-/

public section

open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2609_33033

/-! ### 3. Spectral Galerkin Approximations and Horizon Consistency on $\Omega$ -/

private theorem exists_compact_embedding_spectralData
    {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : V →L[ℝ] H) (hJ_cpt : IsCompactOperator J) (hJ_inj : Function.Injective J)
    (hJ_norm : ‖J‖ ≤ 1) (hJ_dense : DenseRange J) :
    ∃ data :
      Σ' (K : Type) (_ : Countable K)
        (_ : HilbertBasis K ℝ V)
        (_ : HilbertBasis K ℝ H)
        (_ : K → ℝ), ℕ → Finset K,
      (∀ i : data.1, 0 < data.2.2.2.2.1 i ∧ data.2.2.2.2.1 i ≤ 1) ∧
      Monotone data.2.2.2.2.2 ∧
      (⋃ m, (data.2.2.2.2.2 m : Set data.1)) = Set.univ ∧
      (∀ i : data.1, J (data.2.2.1 i) = data.2.2.2.2.1 i • data.2.2.2.1 i) ∧
      (∀ (v : V) (i : data.1),
        ⟪J v, data.2.2.2.1 i⟫_ℝ = data.2.2.2.2.1 i * ⟪v, data.2.2.1 i⟫_ℝ) ∧
      (∀ v : V,
        Tendsto (fun m ↦ hilbertBasisProj data.2.2.1 data.2.2.2.2.2 m v) atTop (𝓝 v)) ∧
      (∀ h : H,
        Tendsto (fun m ↦ hilbertBasisProj data.2.2.2.1 data.2.2.2.2.2 m h) atTop (𝓝 h)) ∧
      Tendsto
        (fun m ↦
          ‖J - (hilbertBasisProj data.2.2.2.1 data.2.2.2.2.2 m).comp J‖)
        atTop (𝓝 0) := by
  obtain ⟨K, hK, e, f, σ, K_seq, hprop⟩ :=
    exists_singularValue_hilbertBases J hJ_cpt hJ_inj hJ_norm hJ_dense
  exact ⟨⟨K, hK, e, f, σ, K_seq⟩, hprop⟩

/-- Existence of paired singular-value Hilbert bases for $J_\Omega : V_\Omega \to H_\Omega$. -/
theorem exists_openDomainSpectralData (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    ∃ data :
      Σ' (K : Type) (_ : Countable K)
        (_ : HilbertBasis K ℝ (openDomainEnergySpace Ω a b))
        (_ : HilbertBasis K ℝ (openDomainVelocitySpace Ω a b))
        (_ : K → ℝ), ℕ → Finset K,
      (∀ i : data.1, 0 < data.2.2.2.2.1 i ∧ data.2.2.2.2.1 i ≤ 1) ∧
      Monotone data.2.2.2.2.2 ∧
      (⋃ m, (data.2.2.2.2.2 m : Set data.1)) = Set.univ ∧
      (∀ i : data.1,
        openDomainVelocityProj Ω a b (data.2.2.1 i) =
          data.2.2.2.2.1 i • data.2.2.2.1 i) ∧
      (∀ (v : openDomainEnergySpace Ω a b) (i : data.1),
        ⟪openDomainVelocityProj Ω a b v, data.2.2.2.1 i⟫_ℝ =
          data.2.2.2.2.1 i * ⟪v, data.2.2.1 i⟫_ℝ) ∧
      (∀ v : openDomainEnergySpace Ω a b,
        Tendsto (fun m ↦ hilbertBasisProj data.2.2.1 data.2.2.2.2.2 m v) atTop (𝓝 v)) ∧
      (∀ h : openDomainVelocitySpace Ω a b,
        Tendsto (fun m ↦ hilbertBasisProj data.2.2.2.1 data.2.2.2.2.2 m h) atTop (𝓝 h)) ∧
      Tendsto
        (fun m ↦
          ‖openDomainVelocityProj Ω a b -
            (hilbertBasisProj data.2.2.2.1 data.2.2.2.2.2 m).comp
              (openDomainVelocityProj Ω a b)‖)
        atTop (𝓝 0) :=
  exists_compact_embedding_spectralData (openDomainVelocityProj Ω a b)
    (isCompactOperator_openDomainVelocityProj Ω a b)
    (injective_openDomainVelocityProj Ω a b)
    (norm_openDomainVelocityProj_le Ω a b)
    (denseRange_openDomainVelocityProj Ω a b)

/-- Canonical countable spectral index set $K_\Omega$ for $J_\Omega : V_\Omega \to H_\Omega$. -/
noncomputable def openDomainSpectralIndex (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) : Type :=
  (Classical.choose (exists_openDomainSpectralData Ω a b)).1

/-- Countability of `openDomainSpectralIndex Ω a b`. -/
noncomputable instance instCountableOpenDomainSpectralIndex
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    Countable (openDomainSpectralIndex Ω a b) :=
  (Classical.choose (exists_openDomainSpectralData Ω a b)).2.1

/-- Canonical orthonormal Hilbert basis $(e_{\Omega, i})_{i \in K_\Omega}$ of $V_\Omega$. -/
noncomputable def openDomainEnergyBasis (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    HilbertBasis (openDomainSpectralIndex Ω a b) ℝ (openDomainEnergySpace Ω a b) :=
  (Classical.choose (exists_openDomainSpectralData Ω a b)).2.2.1

/-- Canonical orthonormal Hilbert basis $(f_{\Omega, i})_{i \in K_\Omega}$ of $H_\Omega$. -/
noncomputable def openDomainVelocityBasis (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    HilbertBasis (openDomainSpectralIndex Ω a b) ℝ (openDomainVelocitySpace Ω a b) :=
  (Classical.choose (exists_openDomainSpectralData Ω a b)).2.2.2.1

/-- Singular values $(\sigma_{\Omega, i})_{i \in K_\Omega} \subset (0, 1]$ of $J_\Omega$. -/
noncomputable def openDomainSingularVal (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    openDomainSpectralIndex Ω a b → ℝ :=
  (Classical.choose (exists_openDomainSpectralData Ω a b)).2.2.2.2.1

/-- Nested exhausting finite spectral index sets $(K_{\Omega, m})_{m \ge 0}$. -/
noncomputable def openDomainSpectralFinset (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    ℕ → Finset (openDomainSpectralIndex Ω a b) :=
  (Classical.choose (exists_openDomainSpectralData Ω a b)).2.2.2.2.2

/-- Positivity $\sigma_{\Omega, i} > 0$. -/
theorem openDomainSingularVal_pos (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (i : openDomainSpectralIndex Ω a b) :
    0 < openDomainSingularVal Ω a b i :=
  ((Classical.choose_spec (exists_openDomainSpectralData Ω a b)).1 i).1

/-- Monotonicity $K_{\Omega, 0} \subseteq K_{\Omega, 1} \subseteq \cdots$. -/
theorem openDomainSpectralFinset_mono (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    Monotone (openDomainSpectralFinset Ω a b) :=
  (Classical.choose_spec (exists_openDomainSpectralData Ω a b)).2.1

/-- Exhaustion $\bigcup_{m \ge 0} K_{\Omega, m} = K_\Omega$. -/
theorem iUnion_openDomainSpectralFinset (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    (⋃ m, (openDomainSpectralFinset Ω a b m : Set (openDomainSpectralIndex Ω a b))) = Set.univ :=
  (Classical.choose_spec (exists_openDomainSpectralData Ω a b)).2.2.1

/-- Singular-value relation $J_\Omega e_{\Omega, i} = \sigma_{\Omega, i} f_{\Omega, i}$. -/
theorem openDomainVelocityProj_openDomainEnergyBasis (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (i : openDomainSpectralIndex Ω a b) :
    openDomainVelocityProj Ω a b (openDomainEnergyBasis Ω a b i) =
      openDomainSingularVal Ω a b i • openDomainVelocityBasis Ω a b i :=
  (Classical.choose_spec (exists_openDomainSpectralData Ω a b)).2.2.2.1 i

/-- Adjoint singular-value pairing $\langle J_\Omega v, f_{\Omega, i} \rangle_{H_\Omega} =
\sigma_{\Omega, i} \langle v, e_{\Omega, i} \rangle_{V_\Omega}$. -/
theorem inner_openDomainVelocityProj_openDomainVelocityBasis
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (v : openDomainEnergySpace Ω a b) (i : openDomainSpectralIndex Ω a b) :
    ⟪openDomainVelocityProj Ω a b v, openDomainVelocityBasis Ω a b i⟫_ℝ =
      openDomainSingularVal Ω a b i * ⟪v, openDomainEnergyBasis Ω a b i⟫_ℝ :=
  (Classical.choose_spec (exists_openDomainSpectralData Ω a b)).2.2.2.2.1 v i

/-- Strong convergence $P_{\Omega, m}^V v \to v$ in $V_\Omega$. -/
theorem tendsto_hilbertBasisProj_openDomainEnergyBasis
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (v : openDomainEnergySpace Ω a b) :
    Tendsto
      (fun m ↦ hilbertBasisProj (openDomainEnergyBasis Ω a b)
        (openDomainSpectralFinset Ω a b) m v)
      atTop (𝓝 v) :=
  (Classical.choose_spec (exists_openDomainSpectralData Ω a b)).2.2.2.2.2.1 v

/-- Strong convergence $P_{\Omega, m}^H h \to h$ in $H_\Omega$. -/
theorem tendsto_hilbertBasisProj_openDomainVelocityBasis
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (h : openDomainVelocitySpace Ω a b) :
    Tendsto
      (fun m ↦ hilbertBasisProj (openDomainVelocityBasis Ω a b)
        (openDomainSpectralFinset Ω a b) m h)
      atTop (𝓝 h) :=
  (Classical.choose_spec (exists_openDomainSpectralData Ω a b)).2.2.2.2.2.2.1 h

/-- Scaled energy mode $g_{\Omega, i} := \sigma_{\Omega, i}^{-1} e_{\Omega, i} \in V_\Omega$. -/
noncomputable def openDomainScaledEnergyMode (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (i : openDomainSpectralIndex Ω a b) : openDomainEnergySpace Ω a b :=
  (openDomainSingularVal Ω a b i)⁻¹ • openDomainEnergyBasis Ω a b i

/-- Applying $J_\Omega$ to $g_{\Omega, i}$ recovers $f_{\Omega, i}$. -/
@[simp, grind =]
theorem openDomainVelocityProj_openDomainScaledEnergyMode
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (i : openDomainSpectralIndex Ω a b) :
    openDomainVelocityProj Ω a b (openDomainScaledEnergyMode Ω a b i) =
      openDomainVelocityBasis Ω a b i := by
  rw [openDomainScaledEnergyMode, map_smul, openDomainVelocityProj_openDomainEnergyBasis,
    smul_smul, inv_mul_cancel₀ (openDomainSingularVal_pos Ω a b i).ne', one_smul]

/-- Finite-dimensional spectral Galerkin subspace $H_{\Omega, m} \subset H_\Omega$. -/
@[expose] noncomputable def openDomainGalerkinSpace
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ) :
    Submodule ℝ (openDomainVelocitySpace Ω a b) :=
  hilbertBasisSubspace (openDomainVelocityBasis Ω a b) (openDomainSpectralFinset Ω a b) m

/-- Each spectral Galerkin subspace $H_{\Omega, m}$ is finite-dimensional. -/
instance instFiniteDimensionalOpenDomainGalerkinSpace
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ) :
    FiniteDimensional ℝ (openDomainGalerkinSpace Ω a b m) :=
  instFiniteDimensionalHilbertBasisSubspace
    (openDomainVelocityBasis Ω a b) (openDomainSpectralFinset Ω a b) m

/-- Continuous linear Galerkin lift $E_{\Omega, m} : H_{\Omega, m} \to V_\Omega$. -/
noncomputable def openDomainGalerkinLift
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ) :
    openDomainGalerkinSpace Ω a b m →L[ℝ] openDomainEnergySpace Ω a b :=
  ∑ i ∈ openDomainSpectralFinset Ω a b m,
    (ContinuousLinearMap.toSpanSingleton ℝ (openDomainScaledEnergyMode Ω a b i)).comp
      ((innerSL ℝ (openDomainVelocityBasis Ω a b i)).comp
        (openDomainGalerkinSpace Ω a b m).subtypeL)

/-- Coordinate expansion of `openDomainGalerkinLift`. -/
theorem openDomainGalerkinLift_apply (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ)
    (x : openDomainGalerkinSpace Ω a b m) :
    openDomainGalerkinLift Ω a b m x =
      ∑ i ∈ openDomainSpectralFinset Ω a b m,
        ⟪(x : openDomainVelocitySpace Ω a b), openDomainVelocityBasis Ω a b i⟫_ℝ •
          openDomainScaledEnergyMode Ω a b i := by
  dsimp only [openDomainGalerkinLift]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
  rw [real_inner_comm]

/-- Left-inverse property $J_\Omega (E_{\Omega, m} x) = x$ in $H_\Omega$. -/
@[simp, grind =]
theorem openDomainVelocityProj_openDomainGalerkinLift
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ)
    (x : openDomainGalerkinSpace Ω a b m) :
    openDomainVelocityProj Ω a b (openDomainGalerkinLift Ω a b m x) =
      (x : openDomainVelocitySpace Ω a b) := by
  rw [openDomainGalerkinLift_apply, map_sum]
  simp_rw [map_smul, openDomainVelocityProj_openDomainScaledEnergyMode]
  rw [← hilbertBasisProj_apply_eq_sum' (openDomainVelocityBasis Ω a b)
    (openDomainSpectralFinset Ω a b) m (x : openDomainVelocitySpace Ω a b),
    hilbertBasisProj_def]
  exact (hilbertBasisSubspace (openDomainVelocityBasis Ω a b)
    (openDomainSpectralFinset Ω a b) m).starProjection_eq_self_iff.mpr x.2

/-- Galerkin test projection $Q_{\Omega, m} : V_\Omega \to H_{\Omega, m}$. -/
noncomputable def openDomainGalerkinTestProj
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ) :
    openDomainEnergySpace Ω a b →L[ℝ] openDomainGalerkinSpace Ω a b m :=
  (hilbertBasisProjOnto (openDomainVelocityBasis Ω a b) (openDomainSpectralFinset Ω a b) m).comp
    (openDomainVelocityProj Ω a b)

/-- Coercing $Q_{\Omega, m} v$ to $H_\Omega$ equals $P_{\Omega, m}^H (J_\Omega v)$. -/
@[simp, grind =]
theorem coe_openDomainGalerkinTestProj_apply (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ)
    (v : openDomainEnergySpace Ω a b) :
    (openDomainGalerkinTestProj Ω a b m v : openDomainVelocitySpace Ω a b) =
      hilbertBasisProj (openDomainVelocityBasis Ω a b) (openDomainSpectralFinset Ω a b) m
        (openDomainVelocityProj Ω a b v) := by
  exact coe_hilbertBasisProjOnto_apply (openDomainVelocityBasis Ω a b)
    (openDomainSpectralFinset Ω a b) m (openDomainVelocityProj Ω a b v)

/-- Energy test-projection identity $E_{\Omega, m} \circ Q_{\Omega, m} = P_{\Omega, m}^V$. -/
theorem openDomainGalerkinLift_comp_openDomainGalerkinTestProj
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ) :
    (openDomainGalerkinLift Ω a b m).comp (openDomainGalerkinTestProj Ω a b m) =
      hilbertBasisProj (openDomainEnergyBasis Ω a b) (openDomainSpectralFinset Ω a b) m := by
  ext1 v
  rw [ContinuousLinearMap.comp_apply, openDomainGalerkinLift_apply,
    coe_openDomainGalerkinTestProj_apply,
    hilbertBasisProj_apply_eq_sum' (openDomainEnergyBasis Ω a b)
      (openDomainSpectralFinset Ω a b) m v]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h_inner :
      ⟪hilbertBasisProj (openDomainVelocityBasis Ω a b) (openDomainSpectralFinset Ω a b) m
          (openDomainVelocityProj Ω a b v),
        openDomainVelocityBasis Ω a b i⟫_ℝ =
        openDomainSingularVal Ω a b i * ⟪v, openDomainEnergyBasis Ω a b i⟫_ℝ := by
    rw [inner_hilbertBasisProj_left_eq_right,
      hilbertBasisProj_basis_of_mem (openDomainVelocityBasis Ω a b)
        (openDomainSpectralFinset Ω a b) hi,
      inner_openDomainVelocityProj_openDomainVelocityBasis]
  rw [h_inner, openDomainScaledEnergyMode, smul_smul]
  have hscalar :
      (openDomainSingularVal Ω a b i * ⟪v, openDomainEnergyBasis Ω a b i⟫_ℝ) *
          (openDomainSingularVal Ω a b i)⁻¹ =
        ⟪v, openDomainEnergyBasis Ω a b i⟫_ℝ := by
    field_simp [(openDomainSingularVal_pos Ω a b i).ne']
  rw [hscalar]

/-- Strong convergence $E_{\Omega, m}(Q_{\Omega, m} \varphi) \to \varphi$ in $V_\Omega$. -/
theorem tendsto_openDomainGalerkinLift_testProj
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (φ : openDomainEnergySpace Ω a b) :
    Tendsto
      (fun m ↦ openDomainGalerkinLift Ω a b m (openDomainGalerkinTestProj Ω a b m φ))
      atTop (𝓝 φ) := by
  have heq : (fun m ↦ openDomainGalerkinLift Ω a b m (openDomainGalerkinTestProj Ω a b m φ)) =
      fun m ↦ hilbertBasisProj (openDomainEnergyBasis Ω a b)
        (openDomainSpectralFinset Ω a b) m φ :=
    funext fun m ↦
      DFunLike.congr_fun
        (openDomainGalerkinLift_comp_openDomainGalerkinTestProj Ω a b m) φ
  rw [heq]
  exact tendsto_hilbertBasisProj_openDomainEnergyBasis Ω a b φ

/-- Contractivity
$\|E_{\Omega, m}(Q_{\Omega, m} \varphi)\|_{V_\Omega} \le \|\varphi\|_{V_\Omega}$. -/
theorem norm_openDomainGalerkinLift_testProj_le
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ) (φ : openDomainEnergySpace Ω a b) :
    ‖openDomainGalerkinLift Ω a b m (openDomainGalerkinTestProj Ω a b m φ)‖ ≤ ‖φ‖ := by
  have heq : openDomainGalerkinLift Ω a b m (openDomainGalerkinTestProj Ω a b m φ) =
      hilbertBasisProj (openDomainEnergyBasis Ω a b) (openDomainSpectralFinset Ω a b) m φ :=
    DFunLike.congr_fun (openDomainGalerkinLift_comp_openDomainGalerkinTestProj Ω a b m) φ
  rw [heq]
  exact norm_hilbertBasisProj_apply_le
    (openDomainEnergyBasis Ω a b) (openDomainSpectralFinset Ω a b) m φ

/-- Spectral coordinate pairing identity
$\langle x, Q_{\Omega, m} g_{\Omega, i} \rangle_{H_{\Omega, m}} =
\langle J_\Omega(E_{\Omega, m} x), f_{\Omega, i} \rangle_{H_\Omega}$. -/
theorem inner_openDomainGalerkinTestProj_scaledMode
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ)
    (x : openDomainGalerkinSpace Ω a b m) (i : openDomainSpectralIndex Ω a b) :
    ⟪x, openDomainGalerkinTestProj Ω a b m (openDomainScaledEnergyMode Ω a b i)⟫_ℝ =
      ⟪openDomainVelocityProj Ω a b (openDomainGalerkinLift Ω a b m x),
        openDomainVelocityBasis Ω a b i⟫_ℝ := by
  change ⟪(x : openDomainVelocitySpace Ω a b),
      (openDomainGalerkinTestProj Ω a b m (openDomainScaledEnergyMode Ω a b i) :
        openDomainVelocitySpace Ω a b)⟫_ℝ = _
  rw [coe_openDomainGalerkinTestProj_apply,
    openDomainVelocityProj_openDomainScaledEnergyMode,
    ← inner_hilbertBasisProj_left_eq_right, hilbertBasisProj_def]
  have hx_proj :
      (hilbertBasisSubspace (openDomainVelocityBasis Ω a b)
        (openDomainSpectralFinset Ω a b) m).starProjection
        (x : openDomainVelocitySpace Ω a b) = (x : openDomainVelocitySpace Ω a b) :=
    (hilbertBasisSubspace (openDomainVelocityBasis Ω a b)
      (openDomainSpectralFinset Ω a b) m).starProjection_eq_self_iff.mpr x.2
  rw [hx_proj, openDomainVelocityProj_openDomainGalerkinLift]

/-- Pairing $x \in H_{\Omega, m}$ with $Q_{\Omega, m} \varphi$ equals
$\langle x, J_\Omega \varphi \rangle_{H_\Omega}$. -/
theorem inner_openDomainGalerkinTestProj_eq
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ)
    (x : openDomainGalerkinSpace Ω a b m) (φ : openDomainEnergySpace Ω a b) :
    ⟪x, openDomainGalerkinTestProj Ω a b m φ⟫_ℝ =
      ⟪(x : openDomainVelocitySpace Ω a b), openDomainVelocityProj Ω a b φ⟫_ℝ := by
  change ⟪(x : openDomainVelocitySpace Ω a b),
      (openDomainGalerkinTestProj Ω a b m φ : openDomainVelocitySpace Ω a b)⟫_ℝ = _
  rw [coe_openDomainGalerkinTestProj_apply, ← inner_hilbertBasisProj_left_eq_right,
    hilbertBasisProj_def]
  have hx_proj :
      (hilbertBasisSubspace (openDomainVelocityBasis Ω a b)
        (openDomainSpectralFinset Ω a b) m).starProjection
        (x : openDomainVelocitySpace Ω a b) = (x : openDomainVelocitySpace Ω a b) :=
    (hilbertBasisSubspace (openDomainVelocityBasis Ω a b)
      (openDomainSpectralFinset Ω a b) m).starProjection_eq_self_iff.mpr x.2
  rw [hx_proj]

/-- Restricted diffusion form $A_{\Omega, m}(x, y) := A_\Omega(E_{\Omega, m} x, E_{\Omega, m} y)$
on $H_{\Omega, m}$. -/
noncomputable def openDomainGalerkinDiffusionForm
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ) :
    openDomainGalerkinSpace Ω a b m →L[ℝ] openDomainGalerkinSpace Ω a b m →L[ℝ] ℝ :=
  (openDomainDiffusionForm Ω a b).bilinearComp
    (openDomainGalerkinLift Ω a b m) (openDomainGalerkinLift Ω a b m)

/-- Evaluation of `openDomainGalerkinDiffusionForm`. -/
@[simp, grind =]
theorem openDomainGalerkinDiffusionForm_apply
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ)
    (x y : openDomainGalerkinSpace Ω a b m) :
    openDomainGalerkinDiffusionForm Ω a b m x y =
      openDomainDiffusionForm Ω a b
        (openDomainGalerkinLift Ω a b m x) (openDomainGalerkinLift Ω a b m y) := by
  dsimp only [openDomainGalerkinDiffusionForm]
  rfl

/-- Restricted convection form
$b_{\Omega, m}(x, y, z) := b_\Omega(E_{\Omega, m} x, E_{\Omega, m} y, E_{\Omega, m} z)$
on $H_{\Omega, m}$. -/
noncomputable def openDomainGalerkinConvectionForm
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ) :
    openDomainGalerkinSpace Ω a b m →L[ℝ] openDomainGalerkinSpace Ω a b m →L[ℝ]
      openDomainGalerkinSpace Ω a b m →L[ℝ] ℝ :=
  let L := openDomainGalerkinLift Ω a b m
  LinearMap.mkContinuous
    { toFun := fun x ↦ (openDomainConvectionForm Ω a b (L x)).bilinearComp L L
      map_add' := fun x₁ x₂ ↦ by ext y z; simp
      map_smul' := fun c x ↦ by ext y z; simp }
    (‖openDomainConvectionForm Ω a b‖ * ‖L‖ ^ 3)
    fun x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
      change ‖openDomainConvectionForm Ω a b (L x) (L y) (L z)‖ ≤
        ‖openDomainConvectionForm Ω a b‖ * ‖L‖ ^ 3 * ‖x‖ * ‖y‖ * ‖z‖
      calc
        ‖openDomainConvectionForm Ω a b (L x) (L y) (L z)‖
            ≤ ‖openDomainConvectionForm Ω a b (L x) (L y)‖ * ‖L z‖ :=
              (openDomainConvectionForm Ω a b (L x) (L y)).le_opNorm (L z)
        _ ≤ (‖openDomainConvectionForm Ω a b (L x)‖ * ‖L y‖) * ‖L z‖ :=
              mul_le_mul_of_nonneg_right
                ((openDomainConvectionForm Ω a b (L x)).le_opNorm (L y)) (norm_nonneg _)
        _ ≤ ((‖openDomainConvectionForm Ω a b‖ * ‖L x‖) * ‖L y‖) * ‖L z‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right ((openDomainConvectionForm Ω a b).le_opNorm (L x))
                  (norm_nonneg _))
                (norm_nonneg _)
        _ ≤ ((‖openDomainConvectionForm Ω a b‖ * (‖L‖ * ‖x‖)) * (‖L‖ * ‖y‖)) *
              (‖L‖ * ‖z‖) := by
              gcongr
              · exact L.le_opNorm x
              · exact L.le_opNorm y
              · exact L.le_opNorm z
        _ = ‖openDomainConvectionForm Ω a b‖ * ‖L‖ ^ 3 * ‖x‖ * ‖y‖ * ‖z‖ := by ring

/-- Evaluation of `openDomainGalerkinConvectionForm`. -/
@[simp, grind =]
theorem openDomainGalerkinConvectionForm_apply
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ)
    (x y z : openDomainGalerkinSpace Ω a b m) :
    openDomainGalerkinConvectionForm Ω a b m x y z =
      openDomainConvectionForm Ω a b
        (openDomainGalerkinLift Ω a b m x)
        (openDomainGalerkinLift Ω a b m y)
        (openDomainGalerkinLift Ω a b m z) := by
  dsimp only [openDomainGalerkinConvectionForm]
  rfl

private theorem isVariationalGalerkin_openDomainGalerkin
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (m : ℕ) :
    (∀ x : openDomainGalerkinSpace Ω a b m,
      0 ≤ openDomainGalerkinDiffusionForm Ω a b m x x) ∧
    (∀ x y z : openDomainGalerkinSpace Ω a b m,
      openDomainGalerkinConvectionForm Ω a b m x y z =
        -openDomainGalerkinConvectionForm Ω a b m x z y) :=
  ⟨fun x ↦ by
      rw [openDomainGalerkinDiffusionForm_apply, openDomainDiffusionForm_apply,
        real_inner_self_eq_norm_sq]
      exact sq_nonneg _,
    fun x y z ↦ by
      rw [openDomainGalerkinConvectionForm_apply, openDomainGalerkinConvectionForm_apply]
      exact openDomainConvectionForm_skew Ω a b _ _ _⟩

/-- Existence of the unforced Galerkin trajectory $U_m^N$ on $[0, N]$ starting from
$P_{\Omega, m}^H u_0$. -/
theorem exists_openDomainGalerkinSol
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) :
    ∃ U : ℝ → openDomainGalerkinSpace Ω a b m,
      U 0 = hilbertBasisProjOnto (openDomainVelocityBasis Ω a b)
        (openDomainSpectralFinset Ω a b) m u₀ ∧
      IsVariationalSolution
        (openDomainGalerkinDiffusionForm Ω a b m)
        (openDomainGalerkinConvectionForm Ω a b m)
        0 0 (N : ℝ) U ∧
      (∀ t ∈ Icc (0 : ℝ) (N : ℝ), ‖U t‖ ≤ ‖u₀‖) ∧
      (∫ t in Icc (0 : ℝ) (N : ℝ),
        ‖openDomainGradProj Ω a b (openDomainGalerkinLift Ω a b m (U t))‖ ^ 2) ≤ ‖u₀‖ ^ 2 ∧
      ∀ t ∈ Icc (0 : ℝ) (N : ℝ),
        ‖(U t : openDomainVelocitySpace Ω a b)‖ ^ 2 +
          2 * (∫ s in Icc (0 : ℝ) t,
            ‖openDomainGradProj Ω a b (openDomainGalerkinLift Ω a b m (U s))‖ ^ 2) ≤ ‖u₀‖ ^ 2 := by
  let u₀_m : openDomainGalerkinSpace Ω a b m :=
    hilbertBasisProjOnto (openDomainVelocityBasis Ω a b) (openDomainSpectralFinset Ω a b) m u₀
  have hu₀_le : ‖u₀_m‖ ≤ ‖u₀‖ := by
    change ‖(u₀_m : openDomainVelocitySpace Ω a b)‖ ≤ ‖u₀‖
    rw [coe_hilbertBasisProjOnto_apply]
    exact norm_hilbertBasisProj_apply_le
      (openDomainVelocityBasis Ω a b) (openDomainSpectralFinset Ω a b) m u₀
  have hinit : ‖u₀_m‖ ^ 2 + (∫ _ in Icc (0 : ℝ) (N : ℝ), (0 : ℝ)) ≤ ‖u₀‖ ^ 2 := by
    simp only [integral_zero, add_zero]
    nlinarith [norm_nonneg u₀_m]
  have hvg := isVariationalGalerkin_openDomainGalerkin Ω a b m
  obtain ⟨U, hU0, hU_sol, hU_norm, hU_diss, hU_en⟩ :=
    exists_variationalSolution_global_with_energy
      (openDomainGalerkinDiffusionForm Ω a b m)
      (openDomainGalerkinConvectionForm Ω a b m)
      0 u₀_m (Nat.cast_nonneg N)
      hvg.1 hvg.2
      continuousOn_const
      integrableOn_zero
      (fun _ _ ↦ le_rfl)
      (fun _ _ x ↦ by simp)
      (norm_nonneg u₀)
      hinit
  refine ⟨U, hU0, hU_sol, hU_norm, ?_, fun t ht_mem ↦ ?_⟩
  · simpa [openDomainGalerkinDiffusionForm_apply, openDomainDiffusionForm_apply,
      real_inner_self_eq_norm_sq] using hU_diss
  · have het := hU_en t ht_mem
    simp only [openDomainGalerkinDiffusionForm_apply, openDomainDiffusionForm_apply,
      real_inner_self_eq_norm_sq, Pi.zero_apply, zero_apply,
      integral_zero, mul_zero, add_zero] at het
    have hu₀_sq : ‖u₀_m‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by nlinarith [norm_nonneg u₀_m]
    change ‖U t‖ ^ 2 +
      2 * (∫ s in Icc (0 : ℝ) t,
        ‖openDomainGradProj Ω a b (openDomainGalerkinLift Ω a b m (U s))‖ ^ 2) ≤ ‖u₀‖ ^ 2
    linarith

/-- Canonical unforced Galerkin solution $U_m^N : \mathbb{R} \to H_{\Omega, m}$ on $[0, N]$. -/
noncomputable def openDomainGalerkinSol
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) :
    ℝ → openDomainGalerkinSpace Ω a b m :=
  Classical.choose (exists_openDomainGalerkinSol Ω a b u₀ m N)

/-- Initial projection condition $U_m^N(0) = P_{\Omega, m}^H u_0$. -/
theorem openDomainGalerkinSol_zero
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) :
    openDomainGalerkinSol Ω a b u₀ m N 0 =
      hilbertBasisProjOnto (openDomainVelocityBasis Ω a b)
        (openDomainSpectralFinset Ω a b) m u₀ :=
  (Classical.choose_spec (exists_openDomainGalerkinSol Ω a b u₀ m N)).1

/-- Variational ODE property of `openDomainGalerkinSol` on $[0, N]$. -/
theorem isVariationalSolution_openDomainGalerkinSol
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) :
    IsVariationalSolution
      (openDomainGalerkinDiffusionForm Ω a b m)
      (openDomainGalerkinConvectionForm Ω a b m)
      0 0 (N : ℝ) (openDomainGalerkinSol Ω a b u₀ m N) :=
  (Classical.choose_spec (exists_openDomainGalerkinSol Ω a b u₀ m N)).2.1

/-- Uniform $H_\Omega$ bound
$\sup_{t \in [0, N]} \|U_m^N(t)\|_{H_\Omega} \le \|u_0\|_{H_\Omega}$. -/
theorem norm_openDomainGalerkinSol_le
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (N : ℝ)) :
    ‖openDomainGalerkinSol Ω a b u₀ m N t‖ ≤ ‖u₀‖ :=
  (Classical.choose_spec (exists_openDomainGalerkinSol Ω a b u₀ m N)).2.2.1 t ht

/-- Uniform gradient dissipation bound on $[0, N]$. -/
theorem integral_norm_grad_openDomainGalerkinSol_le
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) :
    (∫ t in Icc (0 : ℝ) (N : ℝ),
      ‖openDomainGradProj Ω a b
        (openDomainGalerkinLift Ω a b m (openDomainGalerkinSol Ω a b u₀ m N t))‖ ^ 2) ≤
      ‖u₀‖ ^ 2 :=
  (Classical.choose_spec (exists_openDomainGalerkinSol Ω a b u₀ m N)).2.2.2.1

/-- Pointwise Galerkin energy bound at every $t \in [0, N]$. -/
theorem norm_sq_add_two_integral_grad_openDomainGalerkinSol_le
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (N : ℝ)) :
    ‖(openDomainGalerkinSol Ω a b u₀ m N t : openDomainVelocitySpace Ω a b)‖ ^ 2 +
      2 * (∫ s in Icc (0 : ℝ) t,
        ‖openDomainGradProj Ω a b
          (openDomainGalerkinLift Ω a b m (openDomainGalerkinSol Ω a b u₀ m N s))‖ ^ 2) ≤
      ‖u₀‖ ^ 2 :=
  (Classical.choose_spec (exists_openDomainGalerkinSol Ω a b u₀ m N)).2.2.2.2 t ht

/-- Horizon restriction consistency: for $N \le M$ and $t \in [0, N]$,
$U_m^N(t) = U_m^M(t)$. -/
theorem openDomainGalerkinSol_eq_of_le
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m : ℕ) {N M : ℕ} (hNM : N ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (N : ℝ)) :
    openDomainGalerkinSol Ω a b u₀ m N t = openDomainGalerkinSol Ω a b u₀ m M t :=
  variationalSolution_eq_on_subinterval
    (Nat.cast_nonneg N) (Nat.cast_le.mpr hNM)
    (isVariationalSolution_openDomainGalerkinSol Ω a b u₀ m N)
    (isVariationalSolution_openDomainGalerkinSol Ω a b u₀ m M)
    ((openDomainGalerkinSol_zero Ω a b u₀ m N).trans
      (openDomainGalerkinSol_zero Ω a b u₀ m M).symm) t ht

end Papers.arxiv_2609_33033
