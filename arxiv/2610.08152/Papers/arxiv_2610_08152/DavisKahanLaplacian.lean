module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Yin, Laura P. Schaposnik,
   "Movement Stability of D-Optimal Sensor Placement Under Projector Perturbations",
   arXiv:2610.08152, https://arxiv.org/abs/2610.08152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08152.MainStability
public import Papers.arxiv_2610_08152.LaplacianDefs
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap
public import TauCeti.Analysis.InnerProductSpace.Projection.SinTheta
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Davis-Kahan Projector Drift and Stability for Graph Laplacians

Formalizes Section 4.1 (`\label{sec:laplacian}`) of the paper: the spectral eigengap and
Laplacian perturbation assumption (`Assumption 4.1`), Weyl eigengap preservation at step `t + 1`,
uniqueness of the rank-`K` low-frequency spectral projector under positive eigengap, the
Davis-Kahan projector drift bound (`Lemma 4.2`), the Laplacian movement stability bound
(`Corollary 4.3`), and a concrete non-vacuity witness on the `3`-vertex path graph.

## Main declarations

- `spectralEigengap`, `IsLaplacianPerturbation`: spectral gap `δ = λ_{K+1}(L) - λ_K(L)` and
  Assumption 4.1 (`\label{ass:spectral}`).
- `laplacian_eigengap_next_pos`: Weyl perturbation bound showing `λ_{K+1}(L_{t+1}) - λ_K(L_{t+1})
  ≥ δ - 2 ε > 0`.
- `unique_lowFreqSpectralProj_of_eigengap_pos`: uniqueness of the rank-`K` low-frequency
  spectral projector when `λ_{K+1}(L) - λ_K(L) > 0`.
- `davis_kahan_proj_drift`: Lemma 4.2 (`\label{lem:dk}`), uniqueness of `Π_{t+1}` and
  `‖Π_t - Π_{t+1}‖_2 ≤ ε / (δ - ε) ≤ 4 ε / (3 δ) ≤ 4 ε / δ`.
- `laplacian_movement_bound`: Corollary 4.3 (`\label{cor:laplacian}`), Laplacian movement
  stability threshold `24 m ε / (d_t^★ δ)`.
- `exists_isLaplacianPerturbation_witness`: concrete non-vacuity witness on
  `SimpleGraph.pathGraph 3` with `K = 1`.

## Source correspondence

`ArXivPaper1_Final.tex`, Section 4.1 (`\label{sec:laplacian}`,
L575–645):
- Assumption 4.1 (`\label{ass:spectral}`): `spectralEigengap`, `IsLaplacianPerturbation`.
- Lemma 4.2 (`\label{lem:dk}`): `laplacian_eigengap_next_pos`,
  `unique_lowFreqSpectralProj_of_eigengap_pos`, `davis_kahan_proj_drift`.
- Corollary 4.3 (`\label{cor:laplacian}`): `laplacian_movement_bound`.
-/

public section

noncomputable section

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2610_08152

section Assumption41

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spectral eigengap `δ = λ_{K+1}(L) - λ_K(L)` between the `K`-th and `(K + 1)`-th ascending
eigenvalues of a real symmetric matrix `L` (`0` outside the valid range `1 ≤ K < |V|` or when `L`
is not symmetric). -/
def spectralEigengap (L : Matrix V V ℝ) (K : ℕ) : ℝ :=
  if h : L.IsHermitian ∧ 1 ≤ K ∧ K < Fintype.card V then
    h.1.eigenvaluesInc ⟨K, h.2.2⟩ -
      h.1.eigenvaluesInc ⟨K - 1, Nat.lt_of_le_of_lt (Nat.sub_le K 1) h.2.2⟩
  else 0

theorem spectralEigengap_def (L : Matrix V V ℝ) (K : ℕ) :
    spectralEigengap L K =
      if h : L.IsHermitian ∧ 1 ≤ K ∧ K < Fintype.card V then
        h.1.eigenvaluesInc ⟨K, h.2.2⟩ -
          h.1.eigenvaluesInc ⟨K - 1, Nat.lt_of_le_of_lt (Nat.sub_le K 1) h.2.2⟩
      else 0 := by
  unfold spectralEigengap; rfl

theorem spectralEigengap_of_isHermitian {L : Matrix V V ℝ} (hL : L.IsHermitian)
    {K : ℕ} (hK1 : 1 ≤ K) (hKn : K < Fintype.card V) :
    spectralEigengap L K =
      hL.eigenvaluesInc ⟨K, hKn⟩ -
        hL.eigenvaluesInc ⟨K - 1, Nat.lt_of_le_of_lt (Nat.sub_le K 1) hKn⟩ := by
  simp only [spectralEigengap, hL, hK1, hKn, and_self, ↓reduceDIte]

/-- Assumption 4.1 (`\label{ass:spectral}`): Connected support graph `G_mv`, bandwidth
`1 ≤ K < |V|`, symmetric edge-positive weights `w_t, w_next`, positive baseline eigengap
`δ > 0`, and small perturbation `ε = ‖L_t - L_next‖ < δ / 4`. -/
def IsLaplacianPerturbation (G_mv : SimpleGraph V) (w_t w_next : V → V → ℝ) (K : ℕ) : Prop :=
  G_mv.Connected ∧
  1 ≤ K ∧
  K < Fintype.card V ∧
  (∀ i j, w_t i j = w_t j i) ∧
  (∀ i j, G_mv.Adj i j → 0 < w_t i j) ∧
  (∀ i j, w_next i j = w_next j i) ∧
  (∀ i j, G_mv.Adj i j → 0 < w_next i j) ∧
  0 < spectralEigengap (SimpleGraph.weightedLapMatrix G_mv w_t) K ∧
  ‖SimpleGraph.weightedLapMatrix G_mv w_t - SimpleGraph.weightedLapMatrix G_mv w_next‖ <
    spectralEigengap (SimpleGraph.weightedLapMatrix G_mv w_t) K / 4

theorem isLaplacianPerturbation_def (G_mv : SimpleGraph V) (w_t w_next : V → V → ℝ) (K : ℕ) :
    IsLaplacianPerturbation G_mv w_t w_next K ↔
      G_mv.Connected ∧
      1 ≤ K ∧
      K < Fintype.card V ∧
      (∀ i j, w_t i j = w_t j i) ∧
      (∀ i j, G_mv.Adj i j → 0 < w_t i j) ∧
      (∀ i j, w_next i j = w_next j i) ∧
      (∀ i j, G_mv.Adj i j → 0 < w_next i j) ∧
      0 < spectralEigengap (SimpleGraph.weightedLapMatrix G_mv w_t) K ∧
      ‖SimpleGraph.weightedLapMatrix G_mv w_t - SimpleGraph.weightedLapMatrix G_mv w_next‖ <
        spectralEigengap (SimpleGraph.weightedLapMatrix G_mv w_t) K / 4 :=
  Iff.rfl

theorem IsLaplacianPerturbation.connected {G_mv : SimpleGraph V} {w_t w_next : V → V → ℝ} {K : ℕ}
    (h : IsLaplacianPerturbation G_mv w_t w_next K) : G_mv.Connected :=
  h.1

theorem IsLaplacianPerturbation.one_le_K {G_mv : SimpleGraph V} {w_t w_next : V → V → ℝ} {K : ℕ}
    (h : IsLaplacianPerturbation G_mv w_t w_next K) : 1 ≤ K :=
  h.2.1

theorem IsLaplacianPerturbation.K_lt_card {G_mv : SimpleGraph V} {w_t w_next : V → V → ℝ} {K : ℕ}
    (h : IsLaplacianPerturbation G_mv w_t w_next K) : K < Fintype.card V :=
  h.2.2.1

theorem IsLaplacianPerturbation.isHermitian_t {G_mv : SimpleGraph V} {w_t w_next : V → V → ℝ}
    {K : ℕ} (h : IsLaplacianPerturbation G_mv w_t w_next K) :
    (SimpleGraph.weightedLapMatrix G_mv w_t).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (SimpleGraph.isSymm_weightedLapMatrix G_mv h.2.2.2.1).eq

theorem IsLaplacianPerturbation.isHermitian_next {G_mv : SimpleGraph V} {w_t w_next : V → V → ℝ}
    {K : ℕ} (h : IsLaplacianPerturbation G_mv w_t w_next K) :
    (SimpleGraph.weightedLapMatrix G_mv w_next).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (SimpleGraph.isSymm_weightedLapMatrix G_mv h.2.2.2.2.2.1).eq

theorem IsLaplacianPerturbation.eigengap_pos {G_mv : SimpleGraph V} {w_t w_next : V → V → ℝ}
    {K : ℕ} (h : IsLaplacianPerturbation G_mv w_t w_next K) :
    0 < spectralEigengap (SimpleGraph.weightedLapMatrix G_mv w_t) K :=
  h.2.2.2.2.2.2.2.1

theorem IsLaplacianPerturbation.norm_sub_lt {G_mv : SimpleGraph V} {w_t w_next : V → V → ℝ}
    {K : ℕ} (h : IsLaplacianPerturbation G_mv w_t w_next K) :
    ‖SimpleGraph.weightedLapMatrix G_mv w_t - SimpleGraph.weightedLapMatrix G_mv w_next‖ <
      spectralEigengap (SimpleGraph.weightedLapMatrix G_mv w_t) K / 4 :=
  h.2.2.2.2.2.2.2.2

end Assumption41

section WeylAndUniqueness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weyl's inequality under Assumption 4.1: every ascending eigenvalue shifts by at most `ε`,
and `λ_{K+1}(L_{t+1}) - λ_K(L_{t+1}) ≥ δ - 2 ε > 0`. -/
theorem laplacian_eigengap_next_pos {G_mv : SimpleGraph V}
    {w_t w_next : V → V → ℝ} {K : ℕ} (hPert : IsLaplacianPerturbation G_mv w_t w_next K) :
    let L_t := SimpleGraph.weightedLapMatrix G_mv w_t
    let L_next := SimpleGraph.weightedLapMatrix G_mv w_next
    let ε := ‖L_t - L_next‖
    let δ := spectralEigengap L_t K
    have hL_t : L_t.IsHermitian := hPert.isHermitian_t
    have hL_next : L_next.IsHermitian := hPert.isHermitian_next
    (∀ j : Fin (Fintype.card V), |hL_next.eigenvaluesInc j - hL_t.eigenvaluesInc j| ≤ ε) ∧
    δ - 2 * ε ≤ hL_next.eigenvaluesInc ⟨K, hPert.K_lt_card⟩ -
      hL_next.eigenvaluesInc ⟨K - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le K 1) hPert.K_lt_card⟩ ∧
    0 < δ - 2 * ε := by
  intro L_t L_next ε δ hL_t hL_next
  have heig : ∀ j : Fin (Fintype.card V),
      |hL_next.eigenvaluesInc j - hL_t.eigenvaluesInc j| ≤ ε := fun j ↦ by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
    simpa only [ε, norm_sub_rev] using hL_next.abs_eigenvalues₀_sub_le_norm hL_t j.rev
  have hK1 := hPert.one_le_K
  have hKn := hPert.K_lt_card
  have hKm1 : K - 1 < Fintype.card V := Nat.lt_of_le_of_lt (Nat.sub_le K 1) hKn
  have hδ : δ = hL_t.eigenvaluesInc ⟨K, hKn⟩ - hL_t.eigenvaluesInc ⟨K - 1, hKm1⟩ :=
    spectralEigengap_of_isHermitian hL_t hK1 hKn
  have h1 := (abs_le.mp (heig ⟨K, hKn⟩)).1
  have h2 := (abs_le.mp (heig ⟨K - 1, hKm1⟩)).2
  have hδ_pos : 0 < δ := hPert.eigengap_pos
  have hε_lt : ε < δ / 4 := hPert.norm_sub_lt
  refine ⟨heig, ?_, by linarith⟩
  rw [hδ]
  linarith

/-- Helper: range of `Proj.toEuclideanLin`, its orthogonal projection characterization, dimension,
`L`-invariance, and Rayleigh-quotient separation on `S` and `Sᗮ`. -/
private lemma lowFreqSpectralProj_subspace_properties
    {L : Matrix V V ℝ} (hL : L.IsHermitian) {K : ℕ} (hKn : K < Fintype.card V)
    (hgap : hL.eigenvaluesInc ⟨K - 1, Nat.lt_of_le_of_lt (Nat.sub_le K 1) hKn⟩ <
      hL.eigenvaluesInc ⟨K, hKn⟩)
    {Proj : Matrix V V ℝ} (hProj : IsLowFreqSpectralProj hL K Proj) :
    let S : Submodule ℝ (EuclideanSpace ℝ V) := LinearMap.range Proj.toEuclideanLin
    let A : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanCLM (𝕜 := ℝ) L
    Matrix.toEuclideanCLM (𝕜 := ℝ) Proj = S.starProjection ∧
    Module.finrank ℝ S = K ∧
    (∀ x ∈ S, A x ∈ S) ∧
    (∀ x ∈ S, ⟪A x, x⟫_ℝ ≤
      hL.eigenvaluesInc ⟨K - 1, Nat.lt_of_le_of_lt (Nat.sub_le K 1) hKn⟩ * ‖x‖ ^ 2) ∧
    (∀ y ∈ Sᗮ, hL.eigenvaluesInc ⟨K, hKn⟩ * ‖y‖ ^ 2 ≤ ⟪A y, y⟫_ℝ) := by
  intro S A
  rcases (IsLowFreqSpectralProj_def hL K Proj).mp hProj with ⟨_, U, hU, hUeig⟩
  have hRankK : IsRankKOrthProj Proj K := isRankKOrthProj_of_isOrthonormalBasisFor hU
  have hSymm : Proj.IsSymm := hRankK.1
  have hIdem : Proj * Proj = Proj := hRankK.2.1
  have hRank : Proj.rank = K := hRankK.2.2
  -- 1. `toEuclideanCLM Proj = S.starProjection`.
  have hProj_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) Proj = S.starProjection := by
    let P := Matrix.toEuclideanCLM (𝕜 := ℝ) Proj
    have hP_symm : P.adjoint = P := by
      rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hSymm.eq]
    ext x
    have hx_mem : P x ∈ S := by
      rw [Matrix.toEuclideanCLM_apply]
      exact LinearMap.mem_range_self _ x
    have hx_orth : x - P x ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      rcases hy with ⟨z, rfl⟩
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) Proj z]
      change ⟪P z, x - P x⟫_ℝ = 0
      have hPPx : P (P x) = P x := by
        change (P * P) x = P x
        rw [← map_mul, hIdem]
      rw [← ContinuousLinearMap.adjoint_inner_right, hP_symm, map_sub, hPPx, sub_self,
        inner_zero_right]
    have hproj_sum : S.starProjection x = S.starProjection (P x + (x - P x)) := by
      rw [add_sub_cancel]
    rw [hproj_sum, map_add, Submodule.starProjection_eq_self_iff.mpr hx_mem,
      (S.starProjection_apply_eq_zero_iff).mpr hx_orth, add_zero]
  -- 2. `finrank S = K`.
  have hfinrank : Module.finrank ℝ S = K := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin (𝕜 := ℝ) Proj, hRank]
  -- 3. Orthonormal column basis `u : Fin K → EuclideanSpace ℝ V` spanning `S`.
  let u : Fin K → EuclideanSpace ℝ V := fun j ↦ WithLp.toLp 2 (U.col j)
  have hu_orth : ∀ j₁ j₂ : Fin K, ⟪u j₁, u j₂⟫_ℝ = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hdot : (u j₂).ofLp ⬝ᵥ (u j₁).ofLp = (Uᵀ * U) j₁ j₂ := by
      simp [u, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, mul_comm]
    rw [hdot, hU.1, Matrix.one_apply]
  have hu_mem : ∀ j : Fin K, u j ∈ S := by
    intro j
    refine ⟨u j, ?_⟩
    ext v
    have hmul : Proj *ᵥ (u j).ofLp = (u j).ofLp := by
      have hucol : (u j).ofLp = U *ᵥ Pi.single j (1 : ℝ) := by
        ext i; simp [u, Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
      calc Proj *ᵥ (u j).ofLp = (U * Uᵀ) *ᵥ (U *ᵥ Pi.single j 1) := by rw [hU.2, hucol]
        _ = U *ᵥ (Uᵀ *ᵥ (U *ᵥ Pi.single j 1)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = U *ᵥ ((Uᵀ * U) *ᵥ Pi.single j 1) := by congr 1; exact Matrix.mulVec_mulVec _ _ _
        _ = U *ᵥ Pi.single j 1 := by rw [hU.1, Matrix.one_mulVec]
        _ = (u j).ofLp := hucol.symm
    exact congrFun hmul v
  have hS_span : S = Submodule.span ℝ (Set.range u) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      let c : Fin K → ℝ := Uᵀ *ᵥ x.ofLp
      have hy_eq : Proj.toEuclideanLin x = ∑ j : Fin K, c j • u j := by
        ext v
        have hmul : Proj *ᵥ x.ofLp = U *ᵥ (Uᵀ *ᵥ x.ofLp) := by
          rw [← hU.2, Matrix.mulVec_mulVec]
        have hx_sum : (Proj.toEuclideanLin x).ofLp v = ∑ j : Fin K, U v j * c j := by
          change (Proj *ᵥ x.ofLp) v = _
          rw [hmul]; rfl
        rw [hx_sum]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, u, Matrix.col_apply]
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hy_eq]
      exact Submodule.sum_smul_mem _ _ fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩
    · rw [Submodule.span_le]
      rintro y ⟨j, rfl⟩
      exact hu_mem j
  have hAu : ∀ j : Fin K,
      A (u j) = hL.eigenvaluesInc ⟨j.1, lt_trans j.2 hKn⟩ • u j := fun j ↦ by
    ext v
    have h1 : (A (u j)).ofLp = L *ᵥ U.col j := rfl
    rw [h1, hUeig j]
    rfl
  have hinv : ∀ x ∈ S, A x ∈ S := by
    intro x hx
    rw [hS_span, Submodule.mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨c, rfl⟩
    rw [map_sum]
    refine Submodule.sum_mem S fun j _ ↦ ?_
    rw [map_smul, hAu j]
    exact S.smul_mem _ (S.smul_mem _ (hu_mem j))
  have hupper : ∀ x ∈ S, ⟪A x, x⟫_ℝ ≤
      hL.eigenvaluesInc ⟨K - 1, Nat.lt_of_le_of_lt (Nat.sub_le K 1) hKn⟩ * ‖x‖ ^ 2 := by
    intro x hx
    rw [hS_span, Submodule.mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨c, rfl⟩
    have hnorm_sq : ‖∑ j : Fin K, c j • u j‖ ^ 2 = ∑ j : Fin K, (c j) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_left, real_inner_smul_right, hu_orth j j]
        simp; ring
      · intro k _ hkj
        rw [real_inner_smul_left, real_inner_smul_right, hu_orth j k]
        simp [hkj.symm]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    have hinner : ⟪A (∑ j : Fin K, c j • u j), ∑ k : Fin K, c k • u k⟫_ℝ =
        ∑ j : Fin K, hL.eigenvaluesInc ⟨j.1, lt_trans j.2 hKn⟩ * (c j) ^ 2 := by
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hAu j, smul_smul, inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_left, real_inner_smul_right, hu_orth j j]
        simp; ring
      · intro k _ hkj
        rw [real_inner_smul_left, real_inner_smul_right, hu_orth j k]
        simp [hkj.symm]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    rw [hinner, hnorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact hL.eigenvaluesInc_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.2))
  -- 4. Identify `Sᗮ` with the span of high-frequency eigenvectors of `L`.
  have hlower : ∀ y ∈ Sᗮ, hL.eigenvaluesInc ⟨K, hKn⟩ * ‖y‖ ^ 2 ≤ ⟪A y, y⟫_ℝ := by
    let e : Fin (Fintype.card V) ≃ V :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b := hL.eigenvectorBasis
    let idx : Fin (Fintype.card V) → V := fun k ↦ e k.rev
    have hidx_inj : Function.Injective idx := fun k₁ k₂ h ↦
      Fin.rev_inj.mp (e.injective h)
    let m : ℕ := Fintype.card V - K
    have hadd : ∀ r : Fin m, K + r.1 < Fintype.card V := fun r ↦ by omega
    let w : Fin m → EuclideanSpace ℝ V := fun r ↦
      b (idx ⟨K + r.1, hadd r⟩)
    have hw_orth : Orthonormal ℝ w := by
      refine ⟨fun r ↦ b.orthonormal.1 _, fun r₁ r₂ hr ↦ b.orthonormal.2 fun h ↦ hr ?_⟩
      have h1 : (⟨K + r₁.1, hadd r₁⟩ : Fin (Fintype.card V)) =
          ⟨K + r₂.1, hadd r₂⟩ := hidx_inj h
      exact Fin.ext (Nat.add_left_cancel (Fin.mk.inj h1))
    have hAw : ∀ r : Fin m,
        A (w r) = hL.eigenvaluesInc ⟨K + r.1, hadd r⟩ • w r := fun r ↦ by
      let k : Fin (Fintype.card V) := ⟨K + r.1, hadd r⟩
      have heig : hL.eigenvalues (idx k) = hL.eigenvaluesInc k := by
        rw [Matrix.IsHermitian.eigenvaluesInc_def,
          ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hL]
      ext v
      have h1 : (A (w r)).ofLp = L *ᵥ (b (idx k)).ofLp := rfl
      rw [h1, hL.mulVec_eigenvectorBasis (idx k), heig]
      rfl
    let W : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ (Set.range w)
    have hW_dim : Module.finrank ℝ W = m := by
      rw [finrank_span_eq_card hw_orth.linearIndependent, Fintype.card_fin]
    have hA_symm : (A : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V).IsSymmetric := by
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hL
    have hw_orth_S : ∀ r : Fin m, w r ∈ Sᗮ := fun r ↦ by
      rw [hS_span, Submodule.mem_orthogonal]
      intro x hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨c, rfl⟩
      rw [sum_inner]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_left]
      suffices hzero : ⟪u j, w r⟫_ℝ = 0 by rw [hzero, mul_zero]
      set μ := hL.eigenvaluesInc ⟨j.1, lt_trans j.2 hKn⟩
      set ν := hL.eigenvaluesInc ⟨K + r.1, hadd r⟩
      have hμ_le : μ ≤ hL.eigenvaluesInc ⟨K - 1, Nat.lt_of_le_of_lt (Nat.sub_le K 1) hKn⟩ :=
        hL.eigenvaluesInc_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.2))
      have hν_ge : hL.eigenvaluesInc ⟨K, hKn⟩ ≤ ν :=
        hL.eigenvaluesInc_mono (Fin.mk_le_mk.mpr (Nat.le_add_right K r.1))
      have hdiff_ne : ν - μ ≠ 0 := by linarith
      have hsymm_eq : μ * ⟪u j, w r⟫_ℝ = ν * ⟪u j, w r⟫_ℝ := by
        calc μ * ⟪u j, w r⟫_ℝ = ⟪μ • u j, w r⟫_ℝ := by rw [real_inner_smul_left]
          _ = ⟪A (u j), w r⟫_ℝ := by rw [hAu j]
          _ = ⟪u j, A (w r)⟫_ℝ := hA_symm (u j) (w r)
          _ = ⟪u j, ν • w r⟫_ℝ := by rw [hAw r]
          _ = ν * ⟪u j, w r⟫_ℝ := by rw [real_inner_smul_right]
      have hmul0 : (ν - μ) * ⟪u j, w r⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hdiff_ne
    have hW_le : W ≤ Sᗮ := Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact hw_orth_S r)
    have hSorth_dim : Module.finrank ℝ Sᗮ = m := by
      have htot := Submodule.finrank_add_finrank_orthogonal S
      rw [hfinrank, finrank_euclideanSpace] at htot
      omega
    have hW_eq : W = Sᗮ := Submodule.eq_of_le_of_finrank_eq hW_le (hW_dim.trans hSorth_dim.symm)
    intro y hy
    rw [← hW_eq, Submodule.mem_span_range_iff_exists_fun] at hy
    rcases hy with ⟨c, rfl⟩
    have hnorm_sq : ‖∑ r : Fin m, c r • w r‖ ^ 2 = ∑ r : Fin m, (c r) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single r₁]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hw_orth.1 r₁]
        ring
      · intro r₂ _ hr
        rw [real_inner_smul_left, real_inner_smul_right, hw_orth.2 hr.symm, mul_zero, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ r₁)).elim
    have hinner : ⟪A (∑ r : Fin m, c r • w r), ∑ s : Fin m, c s • w s⟫_ℝ =
        ∑ r : Fin m, hL.eigenvaluesInc ⟨K + r.1, hadd r⟩ * (c r) ^ 2 := by
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [map_smul, hAw r₁, smul_smul, inner_sum, Finset.sum_eq_single r₁]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hw_orth.1 r₁]
        ring
      · intro r₂ _ hr
        rw [real_inner_smul_left, real_inner_smul_right, hw_orth.2 hr.symm, mul_zero, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ r₁)).elim
    rw [hinner, hnorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact hL.eigenvaluesInc_mono (Fin.mk_le_mk.mpr (Nat.le_add_right K r.1))
  exact ⟨hProj_eq, hfinrank, hinv, hupper, hlower⟩

/-- Uniqueness of the rank-`K` low-frequency spectral projector when the eigengap
`λ_{K+1}(L) - λ_K(L)` is strictly positive. -/
theorem unique_lowFreqSpectralProj_of_eigengap_pos {L : Matrix V V ℝ} (hL : L.IsHermitian)
    {K : ℕ} (hK1 : 1 ≤ K) (hKn : K < Fintype.card V)
    (hgap : 0 < hL.eigenvaluesInc ⟨K, hKn⟩ -
      hL.eigenvaluesInc ⟨K - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hK1 Nat.one_pos) hKn.le⟩)
    {Proj_1 Proj_2 : Matrix V V ℝ} (h1 : IsLowFreqSpectralProj hL K Proj_1)
    (h2 : IsLowFreqSpectralProj hL K Proj_2) :
    Proj_1 = Proj_2 := by
  have hgap' : hL.eigenvaluesInc ⟨K - 1, Nat.lt_of_le_of_lt (Nat.sub_le K 1) hKn⟩ <
      hL.eigenvaluesInc ⟨K, hKn⟩ := by linarith
  obtain ⟨hP1, hdim1, hinv1, hup1, _⟩ :=
    lowFreqSpectralProj_subspace_properties hL hKn hgap' h1
  obtain ⟨hP2, hdim2, hinv2, _, hlo2⟩ :=
    lowFreqSpectralProj_subspace_properties hL hKn hgap' h2
  set S₁ := LinearMap.range Proj_1.toEuclideanLin
  set S₂ := LinearMap.range Proj_2.toEuclideanLin
  set A : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V := -Matrix.toEuclideanCLM (𝕜 := ℝ) L
  have hA_symm : (A : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V).IsSymmetric := fun x y ↦ by
    have hL_symm : (Matrix.toEuclideanCLM (𝕜 := ℝ) L :
        EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V).IsSymmetric := by
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hL
    change ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ
    simp only [A, neg_apply, inner_neg_left, inner_neg_right]
    congr 1
    exact hL_symm x y
  have hS1_inv : ∀ x ∈ S₁, A x ∈ S₁ := fun x hx ↦ S₁.neg_mem (hinv1 x hx)
  have hS2_inv : ∀ x ∈ S₂, A x ∈ S₂ := fun x hx ↦ S₂.neg_mem (hinv2 x hx)
  set c : ℝ := -hL.eigenvaluesInc ⟨K, hKn⟩
  set g : ℝ := hL.eigenvaluesInc ⟨K, hKn⟩ -
    hL.eigenvaluesInc ⟨K - 1, Nat.lt_of_le_of_lt (Nat.sub_le K 1) hKn⟩
  have hAS1 : ∀ x ∈ S₁, (c + g) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℝ := fun x hx ↦ by
    rw [RCLike.re_to_real]
    have hle := hup1 x hx
    simp only [A, neg_apply, inner_neg_left, c, g]
    linarith
  have hAS2 : ∀ y ∈ S₂ᗮ, RCLike.re ⟪A y, y⟫_ℝ ≤ c * ‖y‖ ^ 2 := fun y hy ↦ by
    rw [RCLike.re_to_real]
    have hge := hlo2 y hy
    simp only [A, neg_apply, inner_neg_left, c]
    linarith
  have hdir := Submodule.directedProjectionGap_le_norm_sub_div S₁ S₂ hA_symm hS1_inv hS2_inv
    hgap hAS1 hAS2
  rw [sub_self, norm_zero, zero_div] at hdir
  have hdir0 : Submodule.directedProjectionGap S₁ S₂ = 0 :=
    le_antisymm hdir (Submodule.directedProjectionGap_nonneg S₁ S₂)
  have hpg0 : Submodule.projectionGap S₁ S₂ = 0 := by
    rw [Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq S₁ S₂
      (hdim1.trans hdim2.symm), hdir0]
  rw [Submodule.projectionGap_def, norm_eq_zero, sub_eq_zero, ← hP1, ← hP2] at hpg0
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective hpg0

end WeylAndUniqueness

section DavisKahanAndCorollary

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lemma 4.2 (`\label{lem:dk}`): Under Assumption 4.1, `Π_{t+1}` is uniquely determined and
`‖Π_t - Π_{t+1}‖_2 ≤ ε / (δ - ε) ≤ 4 ε / (3 δ) ≤ 4 ε / δ`. -/
theorem davis_kahan_proj_drift {G_mv : SimpleGraph V}
    {w_t w_next : V → V → ℝ} {K : ℕ} (hPert : IsLaplacianPerturbation G_mv w_t w_next K) :
    let L_t := SimpleGraph.weightedLapMatrix G_mv w_t
    let L_next := SimpleGraph.weightedLapMatrix G_mv w_next
    let ε := ‖L_t - L_next‖
    let δ := spectralEigengap L_t K
    have hL_t : L_t.IsHermitian := hPert.isHermitian_t
    have hL_next : L_next.IsHermitian := hPert.isHermitian_next
    (∃! Proj_next : Matrix V V ℝ, IsLowFreqSpectralProj hL_next K Proj_next) ∧
    ∀ {Proj_t Proj_next : Matrix V V ℝ},
      IsLowFreqSpectralProj hL_t K Proj_t →
      IsLowFreqSpectralProj hL_next K Proj_next →
      ‖Proj_t - Proj_next‖ ≤ ε / (δ - ε) ∧
        ε / (δ - ε) ≤ 4 * ε / (3 * δ) ∧
        4 * ε / (3 * δ) ≤ 4 * ε / δ := by
  intro L_t L_next ε δ hL_t hL_next
  have hK1 := hPert.one_le_K
  have hKn := hPert.K_lt_card
  have hKm1 : K - 1 < Fintype.card V := Nat.lt_of_le_of_lt (Nat.sub_le K 1) hKn
  have hδ : δ = hL_t.eigenvaluesInc ⟨K, hKn⟩ - hL_t.eigenvaluesInc ⟨K - 1, hKm1⟩ :=
    spectralEigengap_of_isHermitian hL_t hK1 hKn
  have hδ_pos : 0 < δ := hPert.eigengap_pos
  have hε_lt : ε < δ / 4 := hPert.norm_sub_lt
  have hε_nonneg : 0 ≤ ε := norm_nonneg _
  obtain ⟨heig, hgap_next_ge, hgap_next_pos⟩ := laplacian_eigengap_next_pos hPert
  have hgap_next : 0 < hL_next.eigenvaluesInc ⟨K, hKn⟩ -
      hL_next.eigenvaluesInc ⟨K - 1, hKm1⟩ := lt_of_lt_of_le hgap_next_pos hgap_next_ge
  have hex_uniq : ∃! Proj_next : Matrix V V ℝ, IsLowFreqSpectralProj hL_next K Proj_next := by
    obtain ⟨Proj₀, hProj₀⟩ := exists_isLowFreqSpectralProj hL_next hKn
    exact ⟨Proj₀, hProj₀, fun Proj' hProj' ↦
      unique_lowFreqSpectralProj_of_eigengap_pos hL_next hK1 hKn hgap_next hProj' hProj₀⟩
  refine ⟨hex_uniq, fun {Proj_t Proj_next} hProj_t hProj_next ↦ ?_⟩
  have hgap_t' : hL_t.eigenvaluesInc ⟨K - 1, hKm1⟩ < hL_t.eigenvaluesInc ⟨K, hKn⟩ := by linarith
  have hgap_next' : hL_next.eigenvaluesInc ⟨K - 1, hKm1⟩ <
      hL_next.eigenvaluesInc ⟨K, hKn⟩ := by linarith
  obtain ⟨hPt, hdim_t, hinv_t, _, hlo_t⟩ :=
    lowFreqSpectralProj_subspace_properties hL_t hKn hgap_t' hProj_t
  obtain ⟨hPn, hdim_next, hinv_next, hup_next, _⟩ :=
    lowFreqSpectralProj_subspace_properties hL_next hKn hgap_next' hProj_next
  set U := LinearMap.range Proj_t.toEuclideanLin
  set W := LinearMap.range Proj_next.toEuclideanLin
  set A : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V := -Matrix.toEuclideanCLM (𝕜 := ℝ) L_next
  set B : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V := -Matrix.toEuclideanCLM (𝕜 := ℝ) L_t
  have hB_symm : (B : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V).IsSymmetric := fun x y ↦ by
    have hL_symm : (Matrix.toEuclideanCLM (𝕜 := ℝ) L_t :
        EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V).IsSymmetric := by
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hL_t
    change ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ
    simp only [B, neg_apply, inner_neg_left, inner_neg_right]
    congr 1
    exact hL_symm x y
  have hW_inv : ∀ x ∈ W, A x ∈ W := fun x hx ↦ W.neg_mem (hinv_next x hx)
  have hU_inv : ∀ x ∈ U, B x ∈ U := fun x hx ↦ U.neg_mem (hinv_t x hx)
  set c : ℝ := -hL_t.eigenvaluesInc ⟨K, hKn⟩
  set g : ℝ := δ - ε
  have hg_pos : 0 < g := by dsimp [g]; linarith
  have hAW : ∀ x ∈ W, (c + g) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℝ := fun x hx ↦ by
    rw [RCLike.re_to_real]
    have hle := hup_next x hx
    have heig_km1 : hL_next.eigenvaluesInc ⟨K - 1, hKm1⟩ ≤
        hL_t.eigenvaluesInc ⟨K - 1, hKm1⟩ + ε := by
      linarith [(abs_le.mp (heig ⟨K - 1, hKm1⟩)).2]
    have hle' : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) L_next x, x⟫_ℝ ≤
        (hL_t.eigenvaluesInc ⟨K - 1, hKm1⟩ + ε) * ‖x‖ ^ 2 :=
      hle.trans (mul_le_mul_of_nonneg_right heig_km1 (sq_nonneg _))
    simp only [A, neg_apply, inner_neg_left, c, g, hδ]
    linarith
  have hBU : ∀ y ∈ Uᗮ, RCLike.re ⟪B y, y⟫_ℝ ≤ c * ‖y‖ ^ 2 := fun y hy ↦ by
    rw [RCLike.re_to_real]
    have hge := hlo_t y hy
    simp only [B, neg_apply, inner_neg_left, c]
    linarith
  have hdir := Submodule.directedProjectionGap_le_norm_sub_div W U hB_symm hW_inv hU_inv
    hg_pos hAW hBU
  have hnorm_BA : ‖B - A‖ = ε := by
    have hBA : B - A = Matrix.toEuclideanCLM (𝕜 := ℝ) (L_next - L_t) := by
      simp only [B, A, neg_sub_neg, map_sub]
    rw [hBA, Matrix.l2_opNorm_toEuclideanCLM, norm_sub_rev]
  have hnorm_proj : ‖Proj_t - Proj_next‖ = Submodule.directedProjectionGap W U := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_sub, hPt, hPn, ← Submodule.projectionGap_def U W]
    rw [Submodule.projectionGap_comm,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq W U
        (hdim_next.trans hdim_t.symm)]
  rw [hnorm_BA] at hdir
  rw [hnorm_proj]
  refine ⟨hdir, ?_, ?_⟩
  · have h34 : 3 * δ / 4 < δ - ε := by linarith
    have h34_pos : 0 < 3 * δ / 4 := by linarith
    calc ε / (δ - ε) ≤ ε / (3 * δ / 4) :=
          div_le_div_of_nonneg_left hε_nonneg h34_pos h34.le
      _ = 4 * ε / (3 * δ) := by ring
  · have h4ε : 0 ≤ 4 * ε := by linarith
    have h3δ : δ ≤ 3 * δ := by linarith
    exact div_le_div_of_nonneg_left h4ε hδ_pos h3δ

/-- Corollary 4.3 (`\label{cor:laplacian}`): Movement stability for graph Laplacian spectral
projectors under Assumption 4.1 (`m ≤ K`). If `4 ε / δ ≤ d_t^★ / 4` and
`8 m ε / (d_t^★ δ) ≤ log 2`, then `M_t(P) > 24 m ε / (d_t^★ δ)` guarantees
`d_match(S_star, S) ≤ P` for every `S ∈ argmax F_{t+1}`. -/
theorem laplacian_movement_bound
    {G_mv : SimpleGraph V} {w_t w_next : V → V → ℝ} {K m : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ K) (hPert : IsLaplacianPerturbation G_mv w_t w_next K)
    {Proj_t Proj_next : Matrix V V ℝ}
    {hL_t : (SimpleGraph.weightedLapMatrix G_mv w_t).IsHermitian}
    {hL_next : (SimpleGraph.weightedLapMatrix G_mv w_next).IsHermitian}
    (hProj_t : IsLowFreqSpectralProj hL_t K Proj_t)
    (hProj_next : IsLowFreqSpectralProj hL_next K Proj_next)
    {S_star : Finset V} (hS_star : S_star ∈ argmaxConfig (undersampledObj Proj_t) m)
    (hdet1 : 4 * ‖SimpleGraph.weightedLapMatrix G_mv w_t -
        SimpleGraph.weightedLapMatrix G_mv w_next‖ /
        spectralEigengap (SimpleGraph.weightedLapMatrix G_mv w_t) K ≤
      (compressedProj Proj_t S_star).det / 4)
    (hdet2 : 8 * (m : ℝ) * ‖SimpleGraph.weightedLapMatrix G_mv w_t -
        SimpleGraph.weightedLapMatrix G_mv w_next‖ /
        ((compressedProj Proj_t S_star).det *
          spectralEigengap (SimpleGraph.weightedLapMatrix G_mv w_t) K) ≤ Real.log 2) :
    let ε := ‖SimpleGraph.weightedLapMatrix G_mv w_t - SimpleGraph.weightedLapMatrix G_mv w_next‖
    let δ := spectralEigengap (SimpleGraph.weightedLapMatrix G_mv w_t) K
    let dStar := (compressedProj Proj_t S_star).det
    ∀ P : ℕ, ((24 * (m : ℝ) * ε / (dStar * δ) : ℝ) : EReal) <
        distanceMargin G_mv (undersampledObj Proj_t) m S_star P →
      ∀ S ∈ argmaxConfig (undersampledObj Proj_next) m,
        bottleneckDist G_mv S_star S ≤ P := by
  intro ε δ dStar P hmargin S hS
  obtain ⟨_, hdk⟩ := davis_kahan_proj_drift hPert
  obtain ⟨hdk1, hdk2, hdk3⟩ := hdk hProj_t hProj_next
  have hr_norm : ‖Proj_t - Proj_next‖ ≤ 4 * ε / δ := hdk1.trans (hdk2.trans hdk3)
  rcases (IsLowFreqSpectralProj_def hL_t K Proj_t).mp hProj_t with ⟨_, U_t, hU_t, _⟩
  rcases (IsLowFreqSpectralProj_def hL_next K Proj_next).mp hProj_next with ⟨_, U_next, hU_next, _⟩
  have hProj_t_rank : IsRankKOrthProj Proj_t K := isRankKOrthProj_of_isOrthonormalBasisFor hU_t
  have hProj_next_rank : IsRankKOrthProj Proj_next K :=
    isRankKOrthProj_of_isOrthonormalBasisFor hU_next
  have hdet2' : 2 * (m : ℝ) * (4 * ε / δ) / dStar ≤ Real.log 2 := by
    have heq : 2 * (m : ℝ) * (4 * ε / δ) / dStar = 8 * (m : ℝ) * ε / (dStar * δ) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rwa [heq]
  have h6 : 6 * (m : ℝ) * (4 * ε / δ) / dStar = 24 * (m : ℝ) * ε / (dStar * δ) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  obtain ⟨_, _, _, hmov⟩ := determinant_movement_bound (G_mv := G_mv) hm hmk
    hProj_t_rank hProj_next_rank hS_star hr_norm hdet1 hdet2'
  rw [h6] at hmov
  exact hmov P hmargin S hS

end DavisKahanAndCorollary

section Witness

private lemma mono_fin_three {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Monotone (![a, b, c] : Fin 3 → ℝ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; linarith

/-- Concrete non-vacuity witness for Assumption 4.1 on `SimpleGraph.pathGraph 3` with
bandwidth `K = 1` and a nontrivial weight perturbation `w_t ≠ w_next`. -/
theorem exists_isLaplacianPerturbation_witness :
    ∃ (w_t w_next : Fin 3 → Fin 3 → ℝ),
      w_t ≠ w_next ∧
      IsLaplacianPerturbation (SimpleGraph.pathGraph 3) w_t w_next 1 := by
  let G := SimpleGraph.pathGraph 3
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let w_t : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
  let w_next : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 17 / 16
  have hw_ne : w_t ≠ w_next := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    norm_num [w_t, w_next] at h00
  have hconn : G.Connected := SimpleGraph.connected_pathGraph_add_one 2
  let L_t : Matrix (Fin 3) (Fin 3) ℝ := SimpleGraph.weightedLapMatrix G w_t
  let L_next : Matrix (Fin 3) (Fin 3) ℝ := SimpleGraph.weightedLapMatrix G w_next
  have hL_t : L_t.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (SimpleGraph.isSymm_weightedLapMatrix G fun _ _ ↦ rfl).eq
  have hLt_mat : L_t = Matrix.of ![![1, -1, 0], ![-1, 2, -1], ![0, -1, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [L_t, SimpleGraph.weightedLapMatrix_def, G, SimpleGraph.pathGraph_adj, w_t,
         Fin.sum_univ_three, Matrix.of_apply]
       norm_num)
  let s3 : ℝ := (Real.sqrt 3)⁻¹
  let s2 : ℝ := (Real.sqrt 2)⁻¹
  let s6 : ℝ := (Real.sqrt 6)⁻¹
  have hs3 : s3 * s3 = 1 / 3 := by
    simp only [s3, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]
  have hs2 : s2 * s2 = 1 / 2 := by
    simp only [s2, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hs6 : s6 * s6 = 1 / 6 := by
    simp only [s6, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6), one_div]
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (![0, 1, 3] : Fin 3 → ℝ)
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal _
  let Vm : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![s3, s3, s3], ![s2, 0, -s2], ![s6, -2 * s6, s6]]
  have hVm : Vmᴴ * Vm = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      (simp only [Vm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
        Fin.sum_univ_three]
       norm_num
       linarith [hs3, hs2, hs6])
  have hVm_conj : Vmᴴ * D * Vm = L_t := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hLt_mat]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_diagonal, Matrix.mul_diagonal,
      Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      (simp only [Vm, Matrix.transpose_apply, Matrix.of_apply]
       norm_num
       linarith [hs3, hs2, hs6])
  have heig_eq : hL_t.eigenvaluesInc = hD.eigenvaluesInc := by
    rw [Matrix.IsHermitian.eigenvaluesInc_congr hVm_conj.symm hL_t
      (Matrix.isHermitian_conjTranspose_mul_mul Vm hD)]
    ext k
    exact hD.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hVm k
  have hlam0 : hL_t.eigenvaluesInc 0 = 0 := by
    rw [heig_eq, hD.eigenvaluesInc_diagonal (𝕜 := ℝ)
      (mono_fin_three (by norm_num) (by norm_num)) 0]
    rfl
  have hlam1 : hL_t.eigenvaluesInc 1 = 1 := by
    rw [heig_eq, hD.eigenvaluesInc_diagonal (𝕜 := ℝ)
      (mono_fin_three (by norm_num) (by norm_num)) 1]
    rfl
  have hδ : spectralEigengap L_t 1 = 1 := by
    rw [spectralEigengap_of_isHermitian hL_t le_rfl (by decide)]
    have hidx0 : (⟨1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le 1 1) (by decide)⟩ :
        Fin (Fintype.card (Fin 3))) = 0 := by decide
    have hidx1 : (⟨1, (by decide : 1 < Fintype.card (Fin 3))⟩ :
        Fin (Fintype.card (Fin 3))) = 1 := by decide
    rw [hidx0, hidx1, hlam0, hlam1]
    norm_num
  have hLnext_eq : L_next = (17 / 16 : ℝ) • L_t := by
    ext i j
    simp only [L_t, L_next, SimpleGraph.weightedLapMatrix_def, Matrix.smul_apply, smul_eq_mul,
      w_t, w_next, Matrix.of_apply]
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    · ring
    · ring
  have hLnext_diff : L_t - L_next = (-1 / 16 : ℝ) • L_t := by
    rw [hLnext_eq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hLt_norm_le : ‖L_t‖ ≤ 3 := by
    rw [hL_t.l2_opNorm_eq_norm_eigenvalues]
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    intro i
    let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
    have hi_rev : hL_t.eigenvalues i = hL_t.eigenvaluesInc (e.symm i).rev := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev,
        ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hL_t, Equiv.apply_symm_apply]
    rw [hi_rev, heig_eq]
    have hD_diag := hD.eigenvaluesInc_diagonal (𝕜 := ℝ)
      (mono_fin_three (by norm_num) (by norm_num))
    rw [hD_diag]
    generalize (Fin.cast (Fintype.card_fin 3) (e.symm i).rev : Fin 3) = j
    fin_cases j <;> norm_num
  have hnorm_lt : ‖L_t - L_next‖ < spectralEigengap L_t 1 / 4 := by
    rw [hδ, hLnext_diff, norm_smul, Real.norm_eq_abs]
    nlinarith [show |(-1 / 16 : ℝ)| = 1 / 16 by norm_num]
  refine ⟨w_t, w_next, hw_ne, hconn, le_rfl, by decide, fun _ _ ↦ rfl, ?_, fun _ _ ↦ rfl, ?_,
    ?_, hnorm_lt⟩
  · intro _ _ _; norm_num [w_t]
  · intro _ _ _; norm_num [w_next]
  · rw [hδ]; norm_num

end Witness

end Papers.arxiv_2610_08152
