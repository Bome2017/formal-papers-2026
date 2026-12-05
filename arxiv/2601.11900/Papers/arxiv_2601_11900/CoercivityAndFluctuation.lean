module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shiheng Zhang and Jingwei Hu, "A Separable and Asymptotic-Preserving Dynamical Low-Rank Method
for the Vlasov-Poisson-Fokker-Planck System", arXiv:2601.11900, DOI 10.1051/m2an/2026047,
https://arxiv.org/abs/2601.11900. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2601_11900.DiscreteGrid
public import Papers.arxiv_2601_11900.DiscreteFokkerPlanck
public import PaperLib.NumericalAnalysis.FiniteDifference.DiscretePoincare

/-!
# Discrete Coercivity and Fluctuation-Based Projection Bounds for VPFP

This module formalizes the micro–macro decomposition and key operator estimates for the
1D1V discrete Fokker–Planck operator `fpOp` from Section 5.1–5.2 of Zhang and Hu (2026),
*A Separable and Asymptotic-Preserving Dynamical Low-Rank Method for the
Vlasov--Poisson--Fokker--Planck System* (`arXiv:2601.11900v2`,
`revised.tex`, lines 571–706):

1. **Discrete norm helpers**: nonnegativity, squared-norm identities, Cauchy–Schwarz inequalities,
   triangle inequalities, scalar scaling, and Fubini norm expansions bridging `normX`, `normV`,
   `normXV`, and `innerXV` to `Matrix.qNorm` and `Matrix.weightedFrobeniusNorm`.
2. **Micro–macro decomposition and Maxwellian extrema**: nodal maximum `maxwellianNodalMax`,
   half-grid minimum `maxwellianHalfMin`, kinetic fluctuation `microMacroFluct` with exact zero
   density `densityVec_microMacroFluct_eq_zero`, relative fluctuation `relativeFluct`, and
   equilibrium invariance `fpOp_microMacro_eq`.
3. **Discrete coercivity**: spectral gap `neumannGap > 0`, coercivity
   constant `coercivityConst > 0`, global summation-by-parts dissipation identity
   `innerXV_fpOp_relativeFluct`, pointwise discrete Neumann Poincaré bound via
   `Matrix.four_div_sq_mul_sin_sq_le_weighted_neumann_energy`, unconditional mean-vs-full-norm
   bound for every `L_v > 0`, and global coercivity `neg_innerXV_fpOp_ge_coercivity`.
4. **Fluctuation-based projection bound**: spatial weight
   fluctuation quantities `betaMean`, `deltaBeta`, `deltaBetaInf`, `invBetaAmpConst`, velocity
   weight bounds `alphaMax` and `alphaMin`, induced velocity operator norm bounds for `velAlphaOp`
   and `velInvAlphaOp`, range-of-`projX` orthogonal residual bound `normXV_one_sub_projX_fpOp_le`,
   and exact vanishing `fluctuationBoundConst_eq_zero_of_const_field` for spatially constant fields.
5. **Non-vacuity witnesses**: explicit verification on `smallTestGrid` with a non-constant
   electric field demonstrating joint satisfiability and strict positivity of `coercivityConst`
   and `fluctuationBoundConst`.

## Main declarations

* `normX_nonneg`, `normX_sq`, `normV_nonneg`, `normV_sq`, `normV_smul`, `normV_add_le`,
  `abs_innerV_le_normV_mul_normV`, `normSqV_const`, `normV_const`, `normXV_nonneg`, `normXV_sq`,
  `normXV_smul`, `abs_innerXV_le_normXV_mul_normXV`, `normXV_add_le`, `normSqXV_eq_sum_normSqV`.
* `maxwellianHalfMin`, `maxwellianHalfMin_le`, `maxwellianHalfMin_pos`, `maxwellianNodalMax`,
  `le_maxwellianNodalMax`, `maxwellianNodalMax_pos`,
  `halfMaxwellian_discreteMaxwellian_le_maxwellianNodalMax`, `microMacroFluct`,
  `densityVec_microMacroFluct_eq_zero`, `eq_densityVec_mul_discreteMaxwellian_add_microMacroFluct`,
  `relativeFluct`, `innerV_relativeFluct_maxwellian`,
  `innerV_relativeFluct_maxwellian_eq_zero`, `fpOp_microMacro_eq`.
* `neumannGap`, `neumannGap_pos`, `coercivityConst`, `coercivityConst_pos`,
  `innerXV_fpOp_relativeFluct`, `neumannGap_mul_normSqV_sub_mean_le`,
  `normSqV_discreteMaxwellian_le`, `normSqV_le_of_innerV_maxwellian_eq_zero`,
  `neg_innerXV_fpOp_ge_coercivity`.
* `betaMean`, `betaMean_pos`, `deltaBeta`, `deltaBetaInf`, `abs_deltaBeta_le_deltaBetaInf`,
  `deltaBetaInf_nonneg`, `invBetaAmpConst`, `le_invBetaAmpConst`, `invBetaAmpConst_pos`,
  `alphaMax`, `le_alphaMax`, `alphaMax_pos`, `alphaMin`, `alphaMin_le`, `alphaMin_pos`,
  `fluctuationBoundConst`, `fluctuationBoundConst_nonneg`, `normV_velAlphaOp_mulVec_le`,
  `normV_velInvAlphaOp_mulVec_le`, `normXV_one_sub_projX_fpOp_le`,
  `fluctuationBoundConst_eq_zero_of_const_field`, `fluctuationBoundConst_pos_of_ne`.
* `coercivity_smallTestGrid_witness`, `fluctuation_smallTestGrid_witness`.

## Source correspondence

* `revised.tex` (`arXiv:2601.11900v2`, lines 571–706):
  * Section 5.1 (`lines 571–598`, , ):
    `maxwellianHalfMin`, `maxwellianNodalMax`, `microMacroFluct`,
    `densityVec_microMacroFluct_eq_zero`, `relativeFluct`, `fpOp_microMacro_eq`, `betaMean`,
    `deltaBeta`, `deltaBetaInf`.
  *  (`lines 604–659`, ):
    `halfMaxwellian_discreteMaxwellian_le_maxwellianNodalMax`, `neumannGap`, `neumannGap_pos`,
    `coercivityConst`, `coercivityConst_pos`, `innerXV_fpOp_relativeFluct`,
    `innerV_relativeFluct_maxwellian_eq_zero`, `normSqV_le_of_innerV_maxwellian_eq_zero`,
    `neg_innerXV_fpOp_ge_coercivity`.
  *  (`lines 661–706`, ):
    `invBetaAmpConst`, `alphaMax`, `alphaMin`, `fluctuationBoundConst`,
    `fluctuationBoundConst_nonneg`, `normV_velAlphaOp_mulVec_le`,
    `normV_velInvAlphaOp_mulVec_le`, `normXV_one_sub_projX_fpOp_le`,
    `fluctuationBoundConst_eq_zero_of_const_field`.
  * Non-vacuity witnesses: `coercivity_smallTestGrid_witness`, `fluctuation_smallTestGrid_witness`.
-/

public section

namespace Papers.arxiv_2601_11900

open scoped BigOperators Matrix Papers.arxiv_2601_11900
open PaperLib

/-! ### 1. Discrete Norm Helpers -/

section DiscreteNorms

private lemma isSymm_smul_one_mat {N : ℕ} (c : ℝ) :
    (c • (1 : Matrix (Fin N) (Fin N) ℝ)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]

section NormHelpers

variable {Nx Nv : ℕ}

/-- Nonnegativity of the discrete spatial norm `normX dx u`. -/
theorem normX_nonneg (dx : ℝ) (u : Fin Nx → ℝ) : 0 ≤ normX dx u := by
  rw [normX_def]
  exact Matrix.qNorm_nonneg _ u

/-- Squared-norm identity `normX dx u ^ 2 = normSqX dx u` for `0 ≤ dx`. -/
theorem normX_sq {dx : ℝ} (hdx : 0 ≤ dx) (u : Fin Nx → ℝ) :
    normX dx u ^ 2 = normSqX dx u := by
  rw [normX_def, normSqX_def]
  exact Matrix.qNorm_sq (posSemidef_smul_one hdx) u

/-- Nonnegativity of the discrete velocity norm `normV dv u`. -/
theorem normV_nonneg (dv : ℝ) (u : Fin Nv → ℝ) : 0 ≤ normV dv u := by
  rw [normV_def]
  exact Matrix.qNorm_nonneg _ u

/-- Squared-norm identity `normV dv u ^ 2 = normSqV dv u` for `0 ≤ dv`. -/
theorem normV_sq {dv : ℝ} (hdv : 0 ≤ dv) (u : Fin Nv → ℝ) :
    normV dv u ^ 2 = normSqV dv u := by
  rw [normV_def, normSqV_def]
  exact Matrix.qNorm_sq (posSemidef_smul_one hdv) u

/-- Scalar homogeneity `normV dv (c • u) = |c| * normV dv u`. -/
theorem normV_smul (dv c : ℝ) (u : Fin Nv → ℝ) :
    normV dv (c • u) = |c| * normV dv u := by
  rw [normV_def, Matrix.qNorm_smul, ← normV_def]

/-- Triangle inequality `normV dv (u + w) ≤ normV dv u + normV dv w` for `0 ≤ dv`. -/
theorem normV_add_le {dv : ℝ} (hdv : 0 ≤ dv) (u w : Fin Nv → ℝ) :
    normV dv (u + w) ≤ normV dv u + normV dv w := by
  rw [normV_def, normV_def, normV_def]
  exact Matrix.qNorm_add_le (posSemidef_smul_one hdv) u w

/-- Cauchy–Schwarz inequality `|innerV dv u w| ≤ normV dv u * normV dv w` for `0 ≤ dv`. -/
theorem abs_innerV_le_normV_mul_normV {dv : ℝ} (hdv : 0 ≤ dv) (u w : Fin Nv → ℝ) :
    |innerV dv u w| ≤ normV dv u * normV dv w := by
  rw [innerV_def, normV_def, normV_def]
  exact Matrix.abs_qInner_le_qNorm_mul_qNorm (posSemidef_smul_one hdv) u w

/-- Squared velocity norm of a constant vector `c` on `G`:
`normSqV dv (fun _ ↦ c) = velLength G * c ^ 2`. -/
theorem normSqV_const (G : PhaseGrid1D1V) (c : ℝ) :
    normSqV (gridStepV G) (Function.const (Fin G.Nv) c) = velLength G * c ^ 2 := by
  rw [normSqV_eq_innerV, innerV_apply, velLength_eq_nv_mul_dv]
  simp only [Function.const_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Velocity norm of a constant vector `c` on `G`:
`normV dv (fun _ ↦ c) = √(velLength G) * |c|`. -/
theorem normV_const (G : PhaseGrid1D1V) (c : ℝ) :
    normV (gridStepV G) (Function.const (Fin G.Nv) c) = Real.sqrt (velLength G) * |c| := by
  rw [normV_def, Matrix.qNorm_def, ← normSqV_def, normSqV_const,
    Real.sqrt_mul (velLength_pos G).le, Real.sqrt_sq_eq_abs]

/-- Nonnegativity of the discrete phase-space norm `normXV dx dv F`. -/
theorem normXV_nonneg (dx dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) :
    0 ≤ normXV dx dv F := by
  rw [normXV_def]
  exact Matrix.weightedFrobeniusNorm_nonneg _ _ F

/-- Squared-norm identity `normXV dx dv F ^ 2 = normSqXV dx dv F` for `0 ≤ dx`, `0 ≤ dv`. -/
theorem normXV_sq {dx dv : ℝ} (hdx : 0 ≤ dx) (hdv : 0 ≤ dv)
    (F : Matrix (Fin Nx) (Fin Nv) ℝ) :
    normXV dx dv F ^ 2 = normSqXV dx dv F := by
  rw [normXV_def, normSqXV_def]
  exact Matrix.weightedFrobeniusNorm_sq (posSemidef_smul_one hdx) (posSemidef_smul_one hdv) F

/-- Scalar homogeneity `normXV dx dv (c • F) = |c| * normXV dx dv F`. -/
theorem normXV_smul (dx dv c : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) :
    normXV dx dv (c • F) = |c| * normXV dx dv F := by
  rw [normXV_def, Matrix.weightedFrobeniusNorm_smul, ← normXV_def]

/-- Cauchy–Schwarz inequality `|innerXV dx dv F G| ≤ normXV dx dv F * normXV dx dv G`
for `0 ≤ dx` and `0 ≤ dv`. -/
theorem abs_innerXV_le_normXV_mul_normXV {dx dv : ℝ} (hdx : 0 ≤ dx) (hdv : 0 ≤ dv)
    (F G : Matrix (Fin Nx) (Fin Nv) ℝ) :
    |innerXV dx dv F G| ≤ normXV dx dv F * normXV dx dv G := by
  have hd : 0 ≤ dx * dv := mul_nonneg hdx hdv
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin Nx × Fin Nv))
    (fun pq ↦ F pq.1 pq.2 * Real.sqrt (dx * dv))
    (fun pq ↦ G pq.1 pq.2 * Real.sqrt (dx * dv))
  have hinner :
      ∑ pq : Fin Nx × Fin Nv,
          (F pq.1 pq.2 * Real.sqrt (dx * dv)) * (G pq.1 pq.2 * Real.sqrt (dx * dv)) =
        innerXV dx dv F G := by
    rw [Fintype.sum_prod_type, innerXV_apply]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    calc (F p q * Real.sqrt (dx * dv)) * (G p q * Real.sqrt (dx * dv))
        = F p q * G p q * Real.sqrt (dx * dv) ^ 2 := by ring
      _ = F p q * G p q * (dx * dv) := by rw [Real.sq_sqrt hd]
      _ = F p q * G p q * dx * dv := by ring
  have hsqF :
      ∑ pq : Fin Nx × Fin Nv, (F pq.1 pq.2 * Real.sqrt (dx * dv)) ^ 2 = normSqXV dx dv F := by
    rw [Fintype.sum_prod_type, normSqXV_eq_innerXV, innerXV_apply]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    calc (F p q * Real.sqrt (dx * dv)) ^ 2
        = F p q * F p q * Real.sqrt (dx * dv) ^ 2 := by ring
      _ = F p q * F p q * (dx * dv) := by rw [Real.sq_sqrt hd]
      _ = F p q * F p q * dx * dv := by ring
  have hsqG :
      ∑ pq : Fin Nx × Fin Nv, (G pq.1 pq.2 * Real.sqrt (dx * dv)) ^ 2 = normSqXV dx dv G := by
    rw [Fintype.sum_prod_type, normSqXV_eq_innerXV, innerXV_apply]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    calc (G p q * Real.sqrt (dx * dv)) ^ 2
        = G p q * G p q * Real.sqrt (dx * dv) ^ 2 := by ring
      _ = G p q * G p q * (dx * dv) := by rw [Real.sq_sqrt hd]
      _ = G p q * G p q * dx * dv := by ring
  rw [hinner, hsqF, hsqG] at hcs
  have hsq : |innerXV dx dv F G| ^ 2 ≤ (normXV dx dv F * normXV dx dv G) ^ 2 := by
    rw [sq_abs, mul_pow, normXV_sq hdx hdv F, normXV_sq hdx hdv G]
    exact hcs
  exact (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (normXV_nonneg dx dv F) (normXV_nonneg dx dv G))).mp hsq

/-- Triangle inequality `normXV dx dv (F + G) ≤ normXV dx dv F + normXV dx dv G`
for `0 ≤ dx` and `0 ≤ dv`. -/
theorem normXV_add_le {dx dv : ℝ} (hdx : 0 ≤ dx) (hdv : 0 ≤ dv)
    (F G : Matrix (Fin Nx) (Fin Nv) ℝ) :
    normXV dx dv (F + G) ≤ normXV dx dv F + normXV dx dv G := by
  have hcs := le_trans (le_abs_self _) (abs_innerXV_le_normXV_mul_normXV hdx hdv F G)
  refine (sq_le_sq₀ (normXV_nonneg dx dv _)
    (add_nonneg (normXV_nonneg dx dv F) (normXV_nonneg dx dv G))).mp ?_
  rw [normXV_sq hdx hdv, normSqXV_def,
    Matrix.weightedFrobeniusNormSq_add (isSymm_smul_one_mat dx) (isSymm_smul_one_mat dv),
    ← normSqXV_def, ← normSqXV_def, ← innerXV_def, add_sq,
    normXV_sq hdx hdv F, normXV_sq hdx hdv G]
  linarith

/-- Fubini expansion `‖F‖_{xv}^{h,2} = ∑ p, ‖F_p‖_v^{h,2} Δx`. -/
theorem normSqXV_eq_sum_normSqV (dx dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) :
    normSqXV dx dv F = ∑ p : Fin Nx, normSqV dv (F p) * dx := by
  rw [normSqXV_eq_innerXV, innerXV_eq_sum_innerV]
  simp_rw [normSqV_eq_innerV]

end NormHelpers

end DiscreteNorms

/-! ### 2. Micro–Macro Decomposition and Maxwellian Extrema -/

section MicroMacro

/-- Minimum half-grid discrete Maxwellian `M_{min} = min_{p,q} M_{p, q+1/2}`. -/
noncomputable def maxwellianHalfMin (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) : ℝ :=
  Finset.univ.inf'
    ⟨(⟨0, by have := G.hNx; omega⟩, ⟨0, by have := G.hNv; omega⟩), Finset.mem_univ _⟩
    (fun pq : Fin G.Nx × Fin (G.Nv - 1) ↦
      halfMaxwellian (discreteMaxwellian G E) pq.1 pq.2)

theorem maxwellianHalfMin_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) :
    maxwellianHalfMin G E =
      Finset.univ.inf'
        ⟨(⟨0, by have := G.hNx; omega⟩, ⟨0, by have := G.hNv; omega⟩), Finset.mem_univ _⟩
        (fun pq : Fin G.Nx × Fin (G.Nv - 1) ↦
          halfMaxwellian (discreteMaxwellian G E) pq.1 pq.2) := by rw [maxwellianHalfMin]

/-- Pointwise lower bound `maxwellianHalfMin G E ≤ M_{p, q+1/2}`. -/
theorem maxwellianHalfMin_le (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (p : Fin G.Nx) (q : Fin (G.Nv - 1)) :
    maxwellianHalfMin G E ≤ halfMaxwellian (discreteMaxwellian G E) p q := by
  rw [maxwellianHalfMin_def]
  exact Finset.inf'_le _ (Finset.mem_univ (p, q))

/-- Strict positivity `0 < maxwellianHalfMin G E`. -/
theorem maxwellianHalfMin_pos (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) :
    0 < maxwellianHalfMin G E := by
  rw [maxwellianHalfMin_def]
  exact (Finset.lt_inf'_iff _).mpr fun pq _ ↦
    halfMaxwellian_pos (discreteMaxwellian_pos G E) pq.1 pq.2

/-- Maximum nodal discrete Maxwellian `M_{max} = max_{p,q} M_{p,q}`. -/
noncomputable def maxwellianNodalMax (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun pq : Fin G.Nx × Fin G.Nv ↦ discreteMaxwellian G E pq.1 pq.2)

theorem maxwellianNodalMax_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) :
    maxwellianNodalMax G E =
      Finset.univ.sup' Finset.univ_nonempty
        (fun pq : Fin G.Nx × Fin G.Nv ↦ discreteMaxwellian G E pq.1 pq.2) := by
  rw [maxwellianNodalMax]

/-- Pointwise upper bound `M_{p,q} ≤ maxwellianNodalMax G E`. -/
theorem le_maxwellianNodalMax (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (p : Fin G.Nx) (q : Fin G.Nv) :
    discreteMaxwellian G E p q ≤ maxwellianNodalMax G E := by
  rw [maxwellianNodalMax_def]
  exact Finset.le_sup' (fun pq : Fin G.Nx × Fin G.Nv ↦ discreteMaxwellian G E pq.1 pq.2)
    (Finset.mem_univ (p, q))

/-- Strict positivity `0 < maxwellianNodalMax G E`. -/
theorem maxwellianNodalMax_pos (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) :
    0 < maxwellianNodalMax G E :=
  lt_of_lt_of_le (discreteMaxwellian_pos G E 0 0) (le_maxwellianNodalMax G E 0 0)

/-- Every geometric-mean half-grid Maxwellian value `M_{p, q+1/2}` is bounded above by the
nodal maximum `maxwellianNodalMax G E`, so `max {max_{p,q} M_{p,q}, max_{p,q} M_{p,q+1/2}}`
in  (`revised.tex`, line 618) equals `maxwellianNodalMax G E`. -/
theorem halfMaxwellian_discreteMaxwellian_le_maxwellianNodalMax (G : PhaseGrid1D1V)
    (E : Fin G.Nx → ℝ) (p : Fin G.Nx) (q : Fin (G.Nv - 1)) :
    halfMaxwellian (discreteMaxwellian G E) p q ≤ maxwellianNodalMax G E := by
  rw [halfMaxwellian_def]
  have h0 := le_maxwellianNodalMax G E p ⟨q.1, by omega⟩
  have h1 := le_maxwellianNodalMax G E p ⟨q.1 + 1, by omega⟩
  have hMmax := (maxwellianNodalMax_pos G E).le
  rw [← Real.sqrt_mul_self hMmax]
  exact Real.sqrt_le_sqrt (mul_le_mul h0 h1 (discreteMaxwellian_pos _ _ _ _).le hMmax)

/-- Kinetic fluctuation `g_{p,q} = f_{p,q} - ρ_p M_{p,q}` in the micro–macro decomposition
`\eqref{eq:micro_macro_def}`. -/
noncomputable def microMacroFluct (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) : Matrix (Fin G.Nx) (Fin G.Nv) ℝ :=
  Matrix.of fun p q ↦ f p q - densityVec (gridStepV G) f p * discreteMaxwellian G E p q

theorem microMacroFluct_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    microMacroFluct G E f = Matrix.of fun p q ↦
      f p q - densityVec (gridStepV G) f p * discreteMaxwellian G E p q := by
  rw [microMacroFluct]

@[simp, grind =]
theorem microMacroFluct_apply (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (p : Fin G.Nx) (q : Fin G.Nv) :
    microMacroFluct G E f p q =
      f p q - densityVec (gridStepV G) f p * discreteMaxwellian G E p q := by
  rw [microMacroFluct]; rfl

/-- Orthogonality of the kinetic fluctuation: `⟨g, 1⟩_v^h = 0`, i.e.,
`densityVec dv (microMacroFluct G E f) = 0`. -/
theorem densityVec_microMacroFluct_eq_zero (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    densityVec (gridStepV G) (microMacroFluct G E f) = 0 := by
  ext p
  rw [densityVec_apply, Pi.zero_apply]
  simp_rw [microMacroFluct_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ q : Fin G.Nv, f p q * gridStepV G = densityVec (gridStepV G) f p := by
    rw [densityVec_apply]
  have h2 :
      ∑ q : Fin G.Nv,
          densityVec (gridStepV G) f p * discreteMaxwellian G E p q * gridStepV G =
        densityVec (gridStepV G) f p := by
    have hnorm := innerV_discreteMaxwellian_one G E p
    rw [innerV_apply] at hnorm
    calc ∑ q : Fin G.Nv,
            densityVec (gridStepV G) f p * discreteMaxwellian G E p q * gridStepV G
        = densityVec (gridStepV G) f p *
            ∑ q : Fin G.Nv, discreteMaxwellian G E p q * 1 * gridStepV G := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          ring
      _ = densityVec (gridStepV G) f p * 1 := by rw [hnorm]
      _ = densityVec (gridStepV G) f p := mul_one _
  rw [h1, h2, sub_self]

/-- Exact micro–macro identity `f_{p,q} = ρ_p M_{p,q} + g_{p,q}` for `g = microMacroFluct G E f`. -/
theorem eq_densityVec_mul_discreteMaxwellian_add_microMacroFluct (G : PhaseGrid1D1V)
    (E : Fin G.Nx → ℝ) (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (p : Fin G.Nx) (q : Fin G.Nv) :
    f p q =
      densityVec (gridStepV G) f p * discreteMaxwellian G E p q + microMacroFluct G E f p q := by
  rw [microMacroFluct_apply]
  ring

/-- Relative fluctuation grid function `(g/M)_{p,q} = g_{p,q} / M_{p,q}`. -/
noncomputable def relativeFluct (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (g : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) : Matrix (Fin G.Nx) (Fin G.Nv) ℝ :=
  Matrix.of fun p q ↦ g p q / discreteMaxwellian G E p q

theorem relativeFluct_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (g : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    relativeFluct G E g = Matrix.of fun p q ↦ g p q / discreteMaxwellian G E p q := by
  rw [relativeFluct]

@[simp, grind =]
theorem relativeFluct_apply (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (g : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (p : Fin G.Nx) (q : Fin G.Nv) :
    relativeFluct G E g p q = g p q / discreteMaxwellian G E p q := by
  rw [relativeFluct]; rfl

/-- Weighted velocity pairing identity `⟨g/M, M⟩_v^h = ⟨g, 1⟩_v^h`
(`\eqref{eq:zero_weighted_mean}`). -/
theorem innerV_relativeFluct_maxwellian (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (g : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (p : Fin G.Nx) :
    innerV (gridStepV G) (relativeFluct G E g p) (discreteMaxwellian G E p) =
      densityVec (gridStepV G) g p := by
  rw [innerV_apply, densityVec_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [relativeFluct_apply, div_mul_cancel₀ _ (discreteMaxwellian_pos G E p q).ne']

/-- Zero weighted mean of the relative fluctuation when `densityVec (gridStepV G) g = 0`
(`\eqref{eq:zero_weighted_mean}`). -/
theorem innerV_relativeFluct_maxwellian_eq_zero (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    {g : Matrix (Fin G.Nx) (Fin G.Nv) ℝ} (hg : densityVec (gridStepV G) g = 0) (p : Fin G.Nx) :
    innerV (gridStepV G) (relativeFluct G E g p) (discreteMaxwellian G E p) = 0 := by
  rw [innerV_relativeFluct_maxwellian, hg, Pi.zero_apply]

/-- Equilibrium invariance of `fpOp`: whenever `f_{p,q} = ρ_p M_{p,q} + g_{p,q}`,
`fpOp G E f = fpOp G E g`. -/
theorem fpOp_microMacro_eq (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (ρ : Fin G.Nx → ℝ) (f g : Matrix (Fin G.Nx) (Fin G.Nv) ℝ)
    (hf : ∀ p q, f p q = ρ p * discreteMaxwellian G E p q + g p q) :
    fpOp G E f = fpOp G E g := by
  have hflux : ∀ p q, fpFlux (gridStepV G) (discreteMaxwellian G E) f p q =
      fpFlux (gridStepV G) (discreteMaxwellian G E) g p q := fun p q ↦ by
    rw [fpFlux_def, fpFlux_def]
    have h0 : discreteMaxwellian G E p ⟨q.1, by omega⟩ ≠ 0 :=
      (discreteMaxwellian_pos G E p _).ne'
    have h1 : discreteMaxwellian G E p ⟨q.1 + 1, by omega⟩ ≠ 0 :=
      (discreteMaxwellian_pos G E p _).ne'
    rw [hf, hf, add_div, add_div, mul_div_cancel_right₀ _ h1, mul_div_cancel_right₀ _ h0]
    ring_nf
  ext p q
  rw [fpOp_def, fpOp_def, fpOpOfProfile_apply, fpOpOfProfile_apply]
  simp only [hflux]

end MicroMacro

/-! ### 3. Discrete Coercivity -/

section Coercivity

/-- Sharp discrete Neumann spectral gap `λ_N = (4 / Δv²) sin²(π / (2 N_v))`. -/
noncomputable def neumannGap (G : PhaseGrid1D1V) : ℝ :=
  4 / gridStepV G ^ 2 * Real.sin (Real.pi / (2 * (G.Nv : ℝ))) ^ 2

theorem neumannGap_def (G : PhaseGrid1D1V) :
    neumannGap G = 4 / gridStepV G ^ 2 * Real.sin (Real.pi / (2 * (G.Nv : ℝ))) ^ 2 := by
  rw [neumannGap]

/-- Strict positivity `0 < neumannGap G`. -/
theorem neumannGap_pos (G : PhaseGrid1D1V) : 0 < neumannGap G := by
  rw [neumannGap_def]
  have hdv : 0 < gridStepV G := dv_pos G
  have hNv : (2 : ℝ) ≤ (G.Nv : ℝ) := by exact_mod_cast G.hNv
  have harg_pos : 0 < Real.pi / (2 * (G.Nv : ℝ)) := by positivity
  have harg_lt : Real.pi / (2 * (G.Nv : ℝ)) < Real.pi :=
    div_lt_self Real.pi_pos (by linarith)
  have hsin : 0 < Real.sin (Real.pi / (2 * (G.Nv : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  positivity

/-- Discrete coercivity constant `γ_h = M_{min} λ_N / (1 + √(L_v M_{max}))²`. -/
noncomputable def coercivityConst (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) : ℝ :=
  maxwellianHalfMin G E * neumannGap G /
    (1 + Real.sqrt (velLength G * maxwellianNodalMax G E)) ^ 2

theorem coercivityConst_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) :
    coercivityConst G E = maxwellianHalfMin G E * neumannGap G /
      (1 + Real.sqrt (velLength G * maxwellianNodalMax G E)) ^ 2 := by
  rw [coercivityConst]

/-- Strict positivity `0 < coercivityConst G E`. -/
theorem coercivityConst_pos (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) :
    0 < coercivityConst G E := by
  rw [coercivityConst_def]
  have hMmin := maxwellianHalfMin_pos G E
  have hgap := neumannGap_pos G
  have hden : 0 < 1 + Real.sqrt (velLength G * maxwellianNodalMax G E) := by positivity
  positivity

/-- Global summation-by-parts dissipation identity:
for `f_{p,q} = ρ_p M_{p,q} + g_{p,q}` and `u = g / M`,
`⟨ℒ_h(f), u⟩_{xv}^h = -(Δx / Δv) ∑ p, ∑ q, M_{p, q+1/2} (u_{p, q+1} - u_{p, q})²`. -/
theorem innerXV_fpOp_relativeFluct (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (ρ : Fin G.Nx → ℝ) (f g : Matrix (Fin G.Nx) (Fin G.Nv) ℝ)
    (hf : ∀ p q, f p q = ρ p * discreteMaxwellian G E p q + g p q) :
    innerXV (gridStepX G) (gridStepV G) (fpOp G E f) (relativeFluct G E g) =
      -(gridStepX G / gridStepV G) *
        ∑ p : Fin G.Nx, ∑ q : Fin (G.Nv - 1),
          halfMaxwellian (discreteMaxwellian G E) p q *
            (relativeFluct G E g p ⟨q.1 + 1, by omega⟩ -
              relativeFluct G E g p ⟨q.1, by omega⟩) ^ 2 := by
  rw [fpOp_microMacro_eq G E ρ f g hf, innerXV_eq_sum_innerV]
  have hdv : gridStepV G ≠ 0 := (dv_pos G).ne'
  have hrow (p : Fin G.Nx) :
      innerV (gridStepV G) (fpOp G E g p) (relativeFluct G E g p) * gridStepX G =
        -(gridStepX G / gridStepV G) *
          ∑ q : Fin (G.Nv - 1),
            halfMaxwellian (discreteMaxwellian G E) p q *
              (relativeFluct G E g p ⟨q.1 + 1, by omega⟩ -
                relativeFluct G E g p ⟨q.1, by omega⟩) ^ 2 := by
    rw [innerV_apply]
    have hmul :
        ∑ q : Fin G.Nv, fpOp G E g p q * relativeFluct G E g p q * gridStepV G =
          (∑ q : Fin G.Nv, fpOp G E g p q * relativeFluct G E g p q) * gridStepV G := by
      rw [Finset.sum_mul]
    rw [hmul, fpOp_def, sum_fpOpOfProfile_mul]
    have hterm (q : Fin (G.Nv - 1)) :
        fpFlux (gridStepV G) (discreteMaxwellian G E) g p q *
            (relativeFluct G E g p ⟨q.1 + 1, by omega⟩ -
              relativeFluct G E g p ⟨q.1, by omega⟩) =
          halfMaxwellian (discreteMaxwellian G E) p q *
            (relativeFluct G E g p ⟨q.1 + 1, by omega⟩ -
              relativeFluct G E g p ⟨q.1, by omega⟩) ^ 2 / gridStepV G := by
      rw [fpFlux_def, relativeFluct_apply, relativeFluct_apply]
      ring
    simp_rw [hterm, ← Finset.sum_div]
    field_simp [hdv]
  simp_rw [hrow, ← Finset.mul_sum]

/-- Pointwise weighted discrete Neumann Poincaré inequality on the velocity grid. -/
theorem neumannGap_mul_normSqV_sub_mean_le (G : PhaseGrid1D1V) (w : Fin G.Nv → ℝ) :
    neumannGap G *
        normSqV (gridStepV G) (w - Function.const (Fin G.Nv) (Matrix.discreteMean G.Nv w)) ≤
      (1 / gridStepV G) *
        ∑ q : Fin (G.Nv - 1), (w ⟨q.1 + 1, by omega⟩ - w ⟨q.1, by omega⟩) ^ 2 := by
  have hpoinc := Matrix.four_div_sq_mul_sin_sq_le_weighted_neumann_energy G.Nv (dv_pos G) w
  rw [← neumannGap_def] at hpoinc
  have hnorm :
      normSqV (gridStepV G) (w - Function.const (Fin G.Nv) (Matrix.discreteMean G.Nv w)) =
        ∑ j : Fin G.Nv, (w j - Matrix.discreteMean G.Nv w) ^ 2 * gridStepV G := by
    rw [normSqV_eq_innerV, innerV_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.sub_apply, Function.const_apply]
    ring
  rwa [hnorm]

/-- Unconditional squared-norm bound `‖M_p‖_v^{h,2} ≤ M_{max}` from `⟨M_p, 1⟩_v^h = 1`. -/
theorem normSqV_discreteMaxwellian_le (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) (p : Fin G.Nx) :
    normSqV (gridStepV G) (discreteMaxwellian G E p) ≤ maxwellianNodalMax G E := by
  have hdv := dv_pos G
  have h1 := innerV_discreteMaxwellian_one G E p
  rw [normSqV_eq_innerV, innerV_apply]
  rw [innerV_apply] at h1
  calc ∑ q : Fin G.Nv, discreteMaxwellian G E p q * discreteMaxwellian G E p q * gridStepV G
      ≤ ∑ q : Fin G.Nv, maxwellianNodalMax G E * discreteMaxwellian G E p q * gridStepV G := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        have hMpos := (discreteMaxwellian_pos G E p q).le
        have hMmax := le_maxwellianNodalMax G E p q
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMmax hMpos) hdv.le
    _ = maxwellianNodalMax G E *
          ∑ q : Fin G.Nv, discreteMaxwellian G E p q * 1 * gridStepV G := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        ring
    _ = maxwellianNodalMax G E := by rw [h1, mul_one]

/-- Unconditional mean-vs-full-norm bound: if `⟨w, M_p⟩_v^h = 0`, then
`‖w‖_v^{h,2} ≤ (1 + √(L_v M_{max}))² ‖w - w̄‖_v^{h,2}` for every `L_v > 0`. -/
theorem normSqV_le_of_innerV_maxwellian_eq_zero (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (p : Fin G.Nx) (w : Fin G.Nv → ℝ)
    (hw : innerV (gridStepV G) w (discreteMaxwellian G E p) = 0) :
    normSqV (gridStepV G) w ≤
      (1 + Real.sqrt (velLength G * maxwellianNodalMax G E)) ^ 2 *
        normSqV (gridStepV G) (w - Function.const (Fin G.Nv) (Matrix.discreteMean G.Nv w)) := by
  have hdv := dv_pos G
  let wbar : ℝ := Matrix.discreteMean G.Nv w
  let wc : Fin G.Nv → ℝ := w - Function.const (Fin G.Nv) wbar
  have hdecomp : w = wc + Function.const (Fin G.Nv) wbar := by
    ext q
    simp [wc]
  have hconst_inner :
      innerV (gridStepV G) (Function.const (Fin G.Nv) wbar) (discreteMaxwellian G E p) = wbar := by
    have h1 := innerV_discreteMaxwellian_one G E p
    rw [innerV_apply] at h1 ⊢
    calc ∑ q : Fin G.Nv, wbar * discreteMaxwellian G E p q * gridStepV G
        = wbar * ∑ q : Fin G.Nv, discreteMaxwellian G E p q * 1 * gridStepV G := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          ring
      _ = wbar := by rw [h1, mul_one]
  have hsum_inner :
      innerV (gridStepV G) w (discreteMaxwellian G E p) =
        innerV (gridStepV G) wc (discreteMaxwellian G E p) + wbar := by
    conv_lhs => rw [hdecomp, innerV_def, Matrix.qInner_add_left, ← innerV_def, ← innerV_def]
    rw [hconst_inner]
  have hwbar : |wbar| = |innerV (gridStepV G) wc (discreteMaxwellian G E p)| := by
    have hneg : wbar = -innerV (gridStepV G) wc (discreteMaxwellian G E p) := by linarith
    rw [hneg, abs_neg]
  have hcs : |wbar| ≤ normV (gridStepV G) wc * Real.sqrt (maxwellianNodalMax G E) := by
    rw [hwbar]
    refine (abs_innerV_le_normV_mul_normV hdv.le wc (discreteMaxwellian G E p)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (normV_nonneg _ _)
    rw [normV_def, Matrix.qNorm_def, ← normSqV_def]
    exact Real.sqrt_le_sqrt (normSqV_discreteMaxwellian_le G E p)
  have hnorm_tri :
      normV (gridStepV G) w ≤
        (1 + Real.sqrt (velLength G * maxwellianNodalMax G E)) * normV (gridStepV G) wc := by
    calc normV (gridStepV G) w
        = normV (gridStepV G) (wc + Function.const (Fin G.Nv) wbar) := by rw [← hdecomp]
      _ ≤ normV (gridStepV G) wc + normV (gridStepV G) (Function.const (Fin G.Nv) wbar) :=
          normV_add_le hdv.le wc _
      _ = normV (gridStepV G) wc + Real.sqrt (velLength G) * |wbar| := by rw [normV_const]
      _ ≤ normV (gridStepV G) wc +
            Real.sqrt (velLength G) *
              (normV (gridStepV G) wc * Real.sqrt (maxwellianNodalMax G E)) := by
          gcongr
      _ = (1 + Real.sqrt (velLength G) * Real.sqrt (maxwellianNodalMax G E)) *
            normV (gridStepV G) wc := by ring
      _ = (1 + Real.sqrt (velLength G * maxwellianNodalMax G E)) * normV (gridStepV G) wc := by
          rw [Real.sqrt_mul (velLength_pos G).le]
  have hsq := (sq_le_sq₀ (normV_nonneg _ _)
    (mul_nonneg (by positivity) (normV_nonneg _ _))).mpr hnorm_tri
  rw [normV_sq hdv.le w, mul_pow, normV_sq hdv.le wc] at hsq
  exact hsq

/-- **Discrete coercivity of the Fokker–Planck operator**:
for `f_{p,q} = ρ_p M_{p,q} + g_{p,q}` with `densityVec dv g = 0`,
`coercivityConst G E * ‖g / M‖_{xv}^{h,2} ≤ -⟨ℒ_h(f), g / M⟩_{xv}^h`. -/
theorem neg_innerXV_fpOp_ge_coercivity (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (ρ : Fin G.Nx → ℝ) (f g : Matrix (Fin G.Nx) (Fin G.Nv) ℝ)
    (hf : ∀ p q, f p q = ρ p * discreteMaxwellian G E p q + g p q)
    (hg : densityVec (gridStepV G) g = 0) :
    coercivityConst G E * normSqXV (gridStepX G) (gridStepV G) (relativeFluct G E g) ≤
      -innerXV (gridStepX G) (gridStepV G) (fpOp G E f) (relativeFluct G E g) := by
  have hdx := dx_pos G
  have hdv := dv_pos G
  have hMmin := (maxwellianHalfMin_pos G E).le
  let C : ℝ := (1 + Real.sqrt (velLength G * maxwellianNodalMax G E)) ^ 2
  have hC : 0 < C := by positivity
  let u := relativeFluct G E g
  have hpt (p : Fin G.Nx) :
      maxwellianHalfMin G E * neumannGap G * normSqV (gridStepV G) (u p) * gridStepX G ≤
        C * ((gridStepX G / gridStepV G) *
          ∑ q : Fin (G.Nv - 1),
            halfMaxwellian (discreteMaxwellian G E) p q *
              (u p ⟨q.1 + 1, by omega⟩ - u p ⟨q.1, by omega⟩) ^ 2) := by
    have hmean0 : innerV (gridStepV G) (u p) (discreteMaxwellian G E p) = 0 :=
      innerV_relativeFluct_maxwellian_eq_zero G E hg p
    have h1 := normSqV_le_of_innerV_maxwellian_eq_zero G E p (u p) hmean0
    have h2 := neumannGap_mul_normSqV_sub_mean_le G (u p)
    have h3 :
        maxwellianHalfMin G E *
            ((1 / gridStepV G) *
              ∑ q : Fin (G.Nv - 1), (u p ⟨q.1 + 1, by omega⟩ - u p ⟨q.1, by omega⟩) ^ 2) ≤
          (1 / gridStepV G) *
            ∑ q : Fin (G.Nv - 1),
              halfMaxwellian (discreteMaxwellian G E) p q *
                (u p ⟨q.1 + 1, by omega⟩ - u p ⟨q.1, by omega⟩) ^ 2 := by
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (maxwellianHalfMin_le G E p q) (sq_nonneg _)
    have hgap_nn : 0 ≤ neumannGap G := (neumannGap_pos G).le
    have hcomb :
        maxwellianHalfMin G E * neumannGap G * normSqV (gridStepV G) (u p) ≤
          C * ((1 / gridStepV G) *
            ∑ q : Fin (G.Nv - 1),
              halfMaxwellian (discreteMaxwellian G E) p q *
                (u p ⟨q.1 + 1, by omega⟩ - u p ⟨q.1, by omega⟩) ^ 2) := by
      calc maxwellianHalfMin G E * neumannGap G * normSqV (gridStepV G) (u p)
          ≤ maxwellianHalfMin G E * neumannGap G *
              (C * normSqV (gridStepV G)
                (u p - Function.const (Fin G.Nv) (Matrix.discreteMean G.Nv (u p)))) := by
            gcongr
        _ = C * (maxwellianHalfMin G E *
              (neumannGap G * normSqV (gridStepV G)
                (u p - Function.const (Fin G.Nv) (Matrix.discreteMean G.Nv (u p))))) := by
            ring
        _ ≤ C * (maxwellianHalfMin G E *
              ((1 / gridStepV G) *
                ∑ q : Fin (G.Nv - 1),
                  (u p ⟨q.1 + 1, by omega⟩ - u p ⟨q.1, by omega⟩) ^ 2)) := by
            gcongr
        _ ≤ C * ((1 / gridStepV G) *
              ∑ q : Fin (G.Nv - 1),
                halfMaxwellian (discreteMaxwellian G E) p q *
                  (u p ⟨q.1 + 1, by omega⟩ - u p ⟨q.1, by omega⟩) ^ 2) := by
            gcongr
    have hscaled := mul_le_mul_of_nonneg_right hcomb hdx.le
    calc maxwellianHalfMin G E * neumannGap G * normSqV (gridStepV G) (u p) * gridStepX G
        ≤ C * ((1 / gridStepV G) *
            ∑ q : Fin (G.Nv - 1),
              halfMaxwellian (discreteMaxwellian G E) p q *
                (u p ⟨q.1 + 1, by omega⟩ - u p ⟨q.1, by omega⟩) ^ 2) * gridStepX G := hscaled
      _ = C * ((gridStepX G / gridStepV G) *
            ∑ q : Fin (G.Nv - 1),
              halfMaxwellian (discreteMaxwellian G E) p q *
                (u p ⟨q.1 + 1, by omega⟩ - u p ⟨q.1, by omega⟩) ^ 2) := by ring
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hpt p
  have hlhs :
      ∑ p : Fin G.Nx,
          maxwellianHalfMin G E * neumannGap G * normSqV (gridStepV G) (u p) * gridStepX G =
        maxwellianHalfMin G E * neumannGap G *
          normSqXV (gridStepX G) (gridStepV G) u := by
    rw [normSqXV_eq_sum_normSqV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hrhs :
      ∑ p : Fin G.Nx,
          C * ((gridStepX G / gridStepV G) *
            ∑ q : Fin (G.Nv - 1),
              halfMaxwellian (discreteMaxwellian G E) p q *
                (u p ⟨q.1 + 1, by omega⟩ - u p ⟨q.1, by omega⟩) ^ 2) =
        C * (-innerXV (gridStepX G) (gridStepV G) (fpOp G E f) u) := by
    rw [innerXV_fpOp_relativeFluct G E ρ f g hf]
    simp_rw [← Finset.mul_sum]
    ring
  rw [hlhs, hrhs] at hsum
  rw [coercivityConst_def, div_mul_eq_mul_div, div_le_iff₀ hC]
  linarith

end Coercivity

/-! ### 4. Fluctuation-Based Projection Bound -/

section FluctuationBound

/-- Spatial arithmetic mean `β̄ = (1 / N_x) ∑ p, β_p`. -/
noncomputable def betaMean (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) : ℝ :=
  Matrix.discreteMean G.Nx (betaWeight G E)

theorem betaMean_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) :
    betaMean G E = Matrix.discreteMean G.Nx (betaWeight G E) := by rw [betaMean]

/-- Strict positivity `0 < betaMean G E`. -/
theorem betaMean_pos (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) : 0 < betaMean G E := by
  rw [betaMean_def, Matrix.discreteMean_def]
  have hsum : 0 < ∑ p : Fin G.Nx, betaWeight G E p :=
    Finset.sum_pos (fun p _ ↦ betaWeight_pos G E p) Finset.univ_nonempty
  have hNx : (0 : ℝ) < (G.Nx : ℝ) := Nat.cast_pos.mpr (by have := G.hNx; omega)
  exact div_pos hsum hNx

/-- Spatial weight fluctuation `δβ_p = β_p - β̄`. -/
noncomputable def deltaBeta (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) (p : Fin G.Nx) : ℝ :=
  betaWeight G E p - betaMean G E

theorem deltaBeta_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) (p : Fin G.Nx) :
    deltaBeta G E p = betaWeight G E p - betaMean G E := by rw [deltaBeta]

@[simp, grind =]
theorem deltaBeta_apply (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) (p : Fin G.Nx) :
    deltaBeta G E p = betaWeight G E p - betaMean G E := by rw [deltaBeta]

/-- Uniform fluctuation amplitude `‖δβ‖_∞ = max_p |β_p - β̄|`. -/
noncomputable def deltaBetaInf (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |deltaBeta G E p|)

theorem deltaBetaInf_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) :
    deltaBetaInf G E = Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |deltaBeta G E p|) := by
  rw [deltaBetaInf]

/-- Pointwise bound `|δβ_p| ≤ ‖δβ‖_∞`. -/
theorem abs_deltaBeta_le_deltaBetaInf (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) (p : Fin G.Nx) :
    |deltaBeta G E p| ≤ deltaBetaInf G E := by
  rw [deltaBetaInf_def]
  exact Finset.le_sup' (fun p ↦ |deltaBeta G E p|) (Finset.mem_univ p)

/-- Nonnegativity `0 ≤ deltaBetaInf G E`. -/
theorem deltaBetaInf_nonneg (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) : 0 ≤ deltaBetaInf G E :=
  le_trans (abs_nonneg _) (abs_deltaBeta_le_deltaBetaInf G E 0)

/-- Inverse relative amplitude `C_β = max_p (β_p β̄)⁻¹`. -/
noncomputable def invBetaAmpConst (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p ↦ (betaWeight G E p * betaMean G E)⁻¹)

theorem invBetaAmpConst_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) :
    invBetaAmpConst G E =
      Finset.univ.sup' Finset.univ_nonempty (fun p ↦ (betaWeight G E p * betaMean G E)⁻¹) := by
  rw [invBetaAmpConst]

/-- Pointwise bound `(β_p β̄)⁻¹ ≤ invBetaAmpConst G E`. -/
theorem le_invBetaAmpConst (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) (p : Fin G.Nx) :
    (betaWeight G E p * betaMean G E)⁻¹ ≤ invBetaAmpConst G E := by
  rw [invBetaAmpConst_def]
  exact Finset.le_sup' (fun p ↦ (betaWeight G E p * betaMean G E)⁻¹) (Finset.mem_univ p)

/-- Strict positivity `0 < invBetaAmpConst G E`. -/
theorem invBetaAmpConst_pos (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) :
    0 < invBetaAmpConst G E :=
  lt_of_lt_of_le (inv_pos.mpr (mul_pos (betaWeight_pos G E 0) (betaMean_pos G E)))
    (le_invBetaAmpConst G E 0)

/-- Maximum half-grid velocity weight `α_{max} = max_q α_{q+1/2}`. -/
noncomputable def alphaMax (G : PhaseGrid1D1V) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by have := G.hNv; omega⟩, Finset.mem_univ _⟩ (alphaWeight G)

theorem alphaMax_def (G : PhaseGrid1D1V) :
    alphaMax G =
      Finset.univ.sup' ⟨⟨0, by have := G.hNv; omega⟩, Finset.mem_univ _⟩ (alphaWeight G) := by
  rw [alphaMax]

/-- Pointwise upper bound `α_{q+1/2} ≤ alphaMax G`. -/
theorem le_alphaMax (G : PhaseGrid1D1V) (q : Fin (G.Nv - 1)) :
    alphaWeight G q ≤ alphaMax G := by
  rw [alphaMax_def]
  exact Finset.le_sup' (alphaWeight G) (Finset.mem_univ q)

/-- Strict positivity `0 < alphaMax G`. -/
theorem alphaMax_pos (G : PhaseGrid1D1V) : 0 < alphaMax G :=
  lt_of_lt_of_le (alphaWeight_pos G ⟨0, by have := G.hNv; omega⟩)
    (le_alphaMax G ⟨0, by have := G.hNv; omega⟩)

/-- Minimum half-grid velocity weight `α_{min} = min_q α_{q+1/2}`. -/
noncomputable def alphaMin (G : PhaseGrid1D1V) : ℝ :=
  Finset.univ.inf' ⟨⟨0, by have := G.hNv; omega⟩, Finset.mem_univ _⟩ (alphaWeight G)

theorem alphaMin_def (G : PhaseGrid1D1V) :
    alphaMin G =
      Finset.univ.inf' ⟨⟨0, by have := G.hNv; omega⟩, Finset.mem_univ _⟩ (alphaWeight G) := by
  rw [alphaMin]

/-- Pointwise lower bound `alphaMin G ≤ α_{q+1/2}`. -/
theorem alphaMin_le (G : PhaseGrid1D1V) (q : Fin (G.Nv - 1)) :
    alphaMin G ≤ alphaWeight G q := by
  rw [alphaMin_def]
  exact Finset.inf'_le (alphaWeight G) (Finset.mem_univ q)

/-- Strict positivity `0 < alphaMin G`. -/
theorem alphaMin_pos (G : PhaseGrid1D1V) : 0 < alphaMin G := by
  rw [alphaMin_def]
  exact (Finset.lt_inf'_iff _).mpr fun q _ ↦ alphaWeight_pos G q

/-- Fluctuation projection bound constant
`κ_h = ‖δβ‖_∞ (2 α_{max} / Δv² + C_β · 2 / (α_{min} Δv²))` (`\eqref{eq:kappa_h_def}`). -/
noncomputable def fluctuationBoundConst (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) : ℝ :=
  deltaBetaInf G E *
    (2 * alphaMax G / gridStepV G ^ 2 + invBetaAmpConst G E * (2 / (alphaMin G * gridStepV G ^ 2)))

theorem fluctuationBoundConst_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) :
    fluctuationBoundConst G E =
      deltaBetaInf G E *
        (2 * alphaMax G / gridStepV G ^ 2 +
          invBetaAmpConst G E * (2 / (alphaMin G * gridStepV G ^ 2))) := by
  rw [fluctuationBoundConst]

/-- Nonnegativity `0 ≤ fluctuationBoundConst G E`. -/
theorem fluctuationBoundConst_nonneg (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) :
    0 ≤ fluctuationBoundConst G E := by
  rw [fluctuationBoundConst_def]
  have h1 := deltaBetaInf_nonneg G E
  have h2 := alphaMax_pos G
  have h3 := invBetaAmpConst_pos G E
  have h4 := alphaMin_pos G
  have h5 := dv_pos G
  positivity

private lemma sq_sub_le_two_mul_sq_add (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

private lemma sum_ite_lt_succ_eq (N : ℕ) (a : Fin (N - 1) → ℝ) :
    (∑ q : Fin N, if h : q.1 + 1 < N then a ⟨q.1, by omega⟩ else 0) = ∑ k : Fin (N - 1), a k := by
  cases N with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬((Fin.last m).1 + 1 < m + 1) := by simp
    rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hlast), add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.castSucc.1 + 1 < m + 1 := by simp [k.isLt]
    split_ifs
    rfl

private lemma sum_ite_pos_pred_eq (N : ℕ) (a : Fin (N - 1) → ℝ) :
    (∑ q : Fin N, if h : 0 < q.1 then a ⟨q.1 - 1, by omega⟩ else 0) = ∑ k : Fin (N - 1), a k := by
  cases N with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    rfl

private lemma sum_succ_le_sum (N : ℕ) {b : Fin N → ℝ} (hb : ∀ q, 0 ≤ b q) :
    (∑ k : Fin (N - 1), b ⟨k.1 + 1, by omega⟩) ≤ ∑ q : Fin N, b q := by
  cases N with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ]
    have heq : (∑ k : Fin (m + 1 - 1), b ⟨k.1 + 1, by omega⟩) = ∑ k : Fin m, b k.succ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rfl
    rw [heq]
    linarith [hb 0]

private lemma sum_castSucc_le_sum (N : ℕ) {b : Fin N → ℝ} (hb : ∀ q, 0 ≤ b q) :
    (∑ k : Fin (N - 1), b ⟨k.1, by omega⟩) ≤ ∑ q : Fin N, b q := by
  cases N with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    have heq : (∑ k : Fin (m + 1 - 1), b ⟨k.1, by omega⟩) = ∑ k : Fin m, b k.castSucc := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rfl
    rw [heq]
    linarith [hb (Fin.last m)]

private lemma normV_le_of_sub_div_sq {G : PhaseGrid1D1V} {v w a b : Fin G.Nv → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ q, v q = (a q - b q) / gridStepV G ^ 2)
    (ha : ∑ q : Fin G.Nv, a q ^ 2 ≤ C ^ 2 * ∑ q : Fin G.Nv, w q ^ 2)
    (hb : ∑ q : Fin G.Nv, b q ^ 2 ≤ C ^ 2 * ∑ q : Fin G.Nv, w q ^ 2) :
    normV (gridStepV G) v ≤ (2 * C / gridStepV G ^ 2) * normV (gridStepV G) w := by
  have hdv := dv_pos G
  have hsq :
      normSqV (gridStepV G) v ≤ ((2 * C / gridStepV G ^ 2) * normV (gridStepV G) w) ^ 2 := by
    rw [normSqV_eq_innerV, innerV_apply, mul_pow, normV_sq hdv.le w, normSqV_eq_innerV,
      innerV_apply]
    have hpt (q : Fin G.Nv) :
        v q * v q * gridStepV G ≤
          ((2 * a q ^ 2 + 2 * b q ^ 2) / gridStepV G ^ 4) * gridStepV G := by
      rw [hv q, ← sq, div_pow, show (gridStepV G ^ 2) ^ 2 = gridStepV G ^ 4 by ring]
      refine mul_le_mul_of_nonneg_right ?_ hdv.le
      exact div_le_div_of_nonneg_right (sq_sub_le_two_mul_sq_add (a q) (b q)) (by positivity)
    refine (Finset.sum_le_sum fun q _ ↦ hpt q).trans ?_
    calc ∑ q : Fin G.Nv, ((2 * a q ^ 2 + 2 * b q ^ 2) / gridStepV G ^ 4) * gridStepV G
        = ((∑ q : Fin G.Nv, (2 * a q ^ 2 + 2 * b q ^ 2)) * gridStepV G) / gridStepV G ^ 4 := by
          simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← Finset.sum_mul]
      _ = (2 * ∑ q : Fin G.Nv, a q ^ 2 + 2 * ∑ q : Fin G.Nv, b q ^ 2) *
            (gridStepV G / gridStepV G ^ 4) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ ≤ (2 * (C ^ 2 * ∑ q : Fin G.Nv, w q ^ 2) + 2 * (C ^ 2 * ∑ q : Fin G.Nv, w q ^ 2)) *
            (gridStepV G / gridStepV G ^ 4) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [ha, hb]
      _ = (2 * C / gridStepV G ^ 2) ^ 2 * ∑ q : Fin G.Nv, w q * w q * gridStepV G := by
          simp_rw [← sq, ← Finset.sum_mul]
          ring
  refine (sq_le_sq₀ (normV_nonneg _ _) (mul_nonneg (by positivity) (normV_nonneg _ _))).mp ?_
  rwa [normV_sq hdv.le]

/-- Induced discrete velocity operator norm bound for `velAlphaOp G`:
`‖𝓣^{(α)} w‖_v^h ≤ (2 α_{max} / Δv²) ‖w‖_v^h`. -/
theorem normV_velAlphaOp_mulVec_le (G : PhaseGrid1D1V) (w : Fin G.Nv → ℝ) :
    normV (gridStepV G) (velAlphaOp G *ᵥ w) ≤
      (2 * alphaMax G / gridStepV G ^ 2) * normV (gridStepV G) w := by
  have haMax := alphaMax_pos G
  let a : Fin G.Nv → ℝ := fun q ↦
    if h1 : q.1 + 1 < G.Nv then alphaWeight G ⟨q.1, by omega⟩ * w ⟨q.1 + 1, h1⟩ else 0
  let b : Fin G.Nv → ℝ := fun q ↦
    if h0 : 0 < q.1 then alphaWeight G ⟨q.1 - 1, by omega⟩ * w q else 0
  have ha_sq : ∑ q : Fin G.Nv, a q ^ 2 ≤ alphaMax G ^ 2 * ∑ q : Fin G.Nv, w q ^ 2 := by
    have hpt :
        (∑ q : Fin G.Nv, a q ^ 2) =
          ∑ k : Fin (G.Nv - 1), (alphaWeight G k * w ⟨k.1 + 1, by omega⟩) ^ 2 := by
      rw [← sum_ite_lt_succ_eq G.Nv]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp [a]
      split_ifs <;> simp
    rw [hpt]
    calc ∑ k : Fin (G.Nv - 1), (alphaWeight G k * w ⟨k.1 + 1, by omega⟩) ^ 2
        ≤ ∑ k : Fin (G.Nv - 1), alphaMax G ^ 2 * w ⟨k.1 + 1, by omega⟩ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [mul_pow]
          have hle : alphaWeight G k ^ 2 ≤ alphaMax G ^ 2 :=
            (sq_le_sq₀ (alphaWeight_pos G k).le haMax.le).mpr (le_alphaMax G k)
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = alphaMax G ^ 2 * ∑ k : Fin (G.Nv - 1), w ⟨k.1 + 1, by omega⟩ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ alphaMax G ^ 2 * ∑ q : Fin G.Nv, w q ^ 2 := by
          refine mul_le_mul_of_nonneg_left (sum_succ_le_sum G.Nv fun _ ↦ sq_nonneg _)
            (sq_nonneg _)
  have hb_sq : ∑ q : Fin G.Nv, b q ^ 2 ≤ alphaMax G ^ 2 * ∑ q : Fin G.Nv, w q ^ 2 := by
    calc ∑ q : Fin G.Nv, b q ^ 2
        ≤ ∑ q : Fin G.Nv, alphaMax G ^ 2 * w q ^ 2 := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          dsimp [b]
          split_ifs with h0
          · rw [mul_pow]
            have hle : alphaWeight G ⟨q.1 - 1, by omega⟩ ^ 2 ≤ alphaMax G ^ 2 :=
              (sq_le_sq₀ (alphaWeight_pos G _).le haMax.le).mpr (le_alphaMax G _)
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          · rw [zero_pow (by decide)]
            exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = alphaMax G ^ 2 * ∑ q : Fin G.Nv, w q ^ 2 := by rw [Finset.mul_sum]
  exact normV_le_of_sub_div_sq haMax.le (velAlphaOp_mulVec G w) ha_sq hb_sq

/-- Induced discrete velocity operator norm bound for `velInvAlphaOp G`:
`‖𝓣^{(1/α)} w‖_v^h ≤ (2 / (α_{min} Δv²)) ‖w‖_v^h`. -/
theorem normV_velInvAlphaOp_mulVec_le (G : PhaseGrid1D1V) (w : Fin G.Nv → ℝ) :
    normV (gridStepV G) (velInvAlphaOp G *ᵥ w) ≤
      (2 / (alphaMin G * gridStepV G ^ 2)) * normV (gridStepV G) w := by
  have haMin := alphaMin_pos G
  let a : Fin G.Nv → ℝ := fun q ↦
    if h0 : 0 < q.1 then w ⟨q.1 - 1, by omega⟩ / alphaWeight G ⟨q.1 - 1, by omega⟩ else 0
  let b : Fin G.Nv → ℝ := fun q ↦
    if h1 : q.1 + 1 < G.Nv then w q / alphaWeight G ⟨q.1, by omega⟩ else 0
  have ha_sq : ∑ q : Fin G.Nv, a q ^ 2 ≤ (alphaMin G)⁻¹ ^ 2 * ∑ q : Fin G.Nv, w q ^ 2 := by
    have hpt :
        (∑ q : Fin G.Nv, a q ^ 2) =
          ∑ k : Fin (G.Nv - 1), (w ⟨k.1, by omega⟩ / alphaWeight G k) ^ 2 := by
      rw [← sum_ite_pos_pred_eq G.Nv]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp [a]
      split_ifs <;> simp
    rw [hpt]
    calc ∑ k : Fin (G.Nv - 1), (w ⟨k.1, by omega⟩ / alphaWeight G k) ^ 2
        ≤ ∑ k : Fin (G.Nv - 1), (alphaMin G)⁻¹ ^ 2 * w ⟨k.1, by omega⟩ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [div_eq_inv_mul, mul_pow]
          have hinv : (alphaWeight G k)⁻¹ ≤ (alphaMin G)⁻¹ :=
            inv_anti₀ haMin (alphaMin_le G k)
          have hle : (alphaWeight G k)⁻¹ ^ 2 ≤ (alphaMin G)⁻¹ ^ 2 :=
            (sq_le_sq₀ (inv_nonneg.mpr (alphaWeight_pos G k).le)
              (inv_nonneg.mpr haMin.le)).mpr hinv
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = (alphaMin G)⁻¹ ^ 2 * ∑ k : Fin (G.Nv - 1), w ⟨k.1, by omega⟩ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (alphaMin G)⁻¹ ^ 2 * ∑ q : Fin G.Nv, w q ^ 2 := by
          refine mul_le_mul_of_nonneg_left (sum_castSucc_le_sum G.Nv fun _ ↦ sq_nonneg _)
            (sq_nonneg _)
  have hb_sq : ∑ q : Fin G.Nv, b q ^ 2 ≤ (alphaMin G)⁻¹ ^ 2 * ∑ q : Fin G.Nv, w q ^ 2 := by
    calc ∑ q : Fin G.Nv, b q ^ 2
        ≤ ∑ q : Fin G.Nv, (alphaMin G)⁻¹ ^ 2 * w q ^ 2 := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          dsimp [b]
          split_ifs with h1
          · rw [div_eq_inv_mul, mul_pow]
            have hinv : (alphaWeight G ⟨q.1, by omega⟩)⁻¹ ≤ (alphaMin G)⁻¹ :=
              inv_anti₀ haMin (alphaMin_le G _)
            have hle : (alphaWeight G ⟨q.1, by omega⟩)⁻¹ ^ 2 ≤ (alphaMin G)⁻¹ ^ 2 :=
              (sq_le_sq₀ (inv_nonneg.mpr (alphaWeight_pos G _).le)
                (inv_nonneg.mpr haMin.le)).mpr hinv
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          · rw [zero_pow (by decide)]
            exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = (alphaMin G)⁻¹ ^ 2 * ∑ q : Fin G.Nv, w q ^ 2 := by rw [Finset.mul_sum]
  have hle := normV_le_of_sub_div_sq (inv_pos.mpr haMin).le (velInvAlphaOp_mulVec G w) ha_sq hb_sq
  rwa [show 2 * (alphaMin G)⁻¹ / gridStepV G ^ 2 = 2 / (alphaMin G * gridStepV G ^ 2) by ring_nf]
    at hle

private lemma normXV_one_sub_projX_diagonal_mul_mul_transpose_le {r : ℕ}
    (G : PhaseGrid1D1V) {X : Matrix (Fin G.Nx) (Fin r) ℝ}
    (hX : IsXOrthonormal (gridStepX G) X)
    {f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ} (hf : projX (gridStepX G) X * f = f)
    (b : Fin G.Nx → ℝ) (c B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ p, |b p - c| ≤ B) (T : Matrix (Fin G.Nv) (Fin G.Nv) ℝ)
    (hT : ∀ w : Fin G.Nv → ℝ, normV (gridStepV G) (T *ᵥ w) ≤ C * normV (gridStepV G) w) :
    normXV (gridStepX G) (gridStepV G)
        ((1 - projX (gridStepX G) X) * (Matrix.diagonal b * f * Tᵀ)) ≤
      (B * C) * normXV (gridStepX G) (gridStepV G) f := by
  have hdx := dx_pos G
  have hdv := dv_pos G
  let d : Fin G.Nx → ℝ := fun p ↦ b p - c
  have heq :
      (1 - projX (gridStepX G) X) * (Matrix.diagonal b * f * Tᵀ) =
        (1 - projX (gridStepX G) X) * (Matrix.diagonal d * f * Tᵀ) := by
    have hmat :
        Matrix.diagonal b * f * Tᵀ - Matrix.diagonal d * f * Tᵀ = c • (f * Tᵀ) := by
      ext p q
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.transpose_apply]
      have hrow (p' : Fin G.Nx) :
          (∑ x : Fin G.Nv, (∑ y : Fin G.Nx, (if p = y then b p else 0) * f y x) * T q x) -
            (∑ x : Fin G.Nv, (∑ y : Fin G.Nx, (if p = y then d p else 0) * f y x) * T q x) =
          c * ∑ x : Fin G.Nv, f p x * T q x := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          ← Finset.sum_sub_distrib, ← sub_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp [d]
        ring
      exact hrow p
    have hkill : (1 - projX (gridStepX G) X) * (c • (f * Tᵀ)) = 0 := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hf, sub_self,
        Matrix.zero_mul, smul_zero]
    rw [← sub_eq_zero, ← Matrix.mul_sub, hmat, hkill]
  rw [heq]
  refine (normXV_one_sub_projX_mul_le hdx.le hdv.le hX _).trans ?_
  have hrow_eq (p : Fin G.Nx) : (Matrix.diagonal d * f * Tᵀ) p = d p • (T *ᵥ f p) := by
    ext q
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    ring
  have hsq :
      normSqXV (gridStepX G) (gridStepV G) (Matrix.diagonal d * f * Tᵀ) ≤
        ((B * C) * normXV (gridStepX G) (gridStepV G) f) ^ 2 := by
    rw [normSqXV_eq_sum_normSqV, mul_pow, normXV_sq hdx.le hdv.le, normSqXV_eq_sum_normSqV,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hnorm_p :
        normV (gridStepV G) ((Matrix.diagonal d * f * Tᵀ) p) ≤
          (B * C) * normV (gridStepV G) (f p) := by
      rw [hrow_eq p, normV_smul]
      calc |d p| * normV (gridStepV G) (T *ᵥ f p)
          ≤ B * (C * normV (gridStepV G) (f p)) :=
            mul_le_mul (hb p) (hT (f p)) (normV_nonneg _ _) hB
        _ = (B * C) * normV (gridStepV G) (f p) := by ring
    have hsq_p := (sq_le_sq₀ (normV_nonneg _ _)
      (mul_nonneg (mul_nonneg hB hC) (normV_nonneg _ _))).mpr hnorm_p
    rw [normV_sq hdv.le, mul_pow, normV_sq hdv.le] at hsq_p
    calc normSqV (gridStepV G) ((Matrix.diagonal d * f * Tᵀ) p) * gridStepX G
        ≤ ((B * C) ^ 2 * normSqV (gridStepV G) (f p)) * gridStepX G :=
          mul_le_mul_of_nonneg_right hsq_p hdx.le
      _ = (B * C) ^ 2 * (normSqV (gridStepV G) (f p) * gridStepX G) := by ring
  refine (sq_le_sq₀ (normXV_nonneg _ _ _)
    (mul_nonneg (mul_nonneg hB hC) (normXV_nonneg _ _ _))).mp ?_
  rwa [normXV_sq hdx.le hdv.le]

/-- **Fluctuation-based projection bound**:
for any `X` with `IsXOrthonormal dx X` and `f ∈ ran(projX dx X)` (i.e. `projX dx X * f = f`),
`‖(I - P_X) ℒ_h(f)‖_{xv}^h ≤ κ_h ‖f‖_{xv}^h`. -/
theorem normXV_one_sub_projX_fpOp_le {r : ℕ} (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (X : Matrix (Fin G.Nx) (Fin r) ℝ) (hX : IsXOrthonormal (gridStepX G) X)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (hf : projX (gridStepX G) X * f = f) :
    normXV (gridStepX G) (gridStepV G) ((1 - projX (gridStepX G) X) * fpOp G E f) ≤
      fluctuationBoundConst G E * normXV (gridStepX G) (gridStepV G) f := by
  have hdx := dx_pos G
  have hdv := dv_pos G
  rw [fpOp_eq_separable, Matrix.mul_add]
  refine (normXV_add_le hdx.le hdv.le _ _).trans ?_
  have h1 := normXV_one_sub_projX_diagonal_mul_mul_transpose_le G hX hf
    (betaWeight G E) (betaMean G E) (deltaBetaInf G E) (2 * alphaMax G / gridStepV G ^ 2)
    (deltaBetaInf_nonneg G E) (by have := alphaMax_pos G; positivity)
    (fun p ↦ abs_deltaBeta_le_deltaBetaInf G E p) (velAlphaOp G)
    (normV_velAlphaOp_mulVec_le G)
  have hinv_diff (p : Fin G.Nx) :
      |(betaWeight G E p)⁻¹ - (betaMean G E)⁻¹| ≤ deltaBetaInf G E * invBetaAmpConst G E := by
    have hb_pos := betaWeight_pos G E p
    have hm_pos := betaMean_pos G E
    have heq : (betaWeight G E p)⁻¹ - (betaMean G E)⁻¹ =
        -(deltaBeta G E p) * (betaWeight G E p * betaMean G E)⁻¹ := by
      rw [deltaBeta_apply]
      field_simp [hb_pos.ne', hm_pos.ne']
      ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (mul_pos hb_pos hm_pos))]
    exact mul_le_mul (abs_deltaBeta_le_deltaBetaInf G E p) (le_invBetaAmpConst G E p)
      (inv_nonneg.mpr (mul_pos hb_pos hm_pos).le) (deltaBetaInf_nonneg G E)
  have h2 := normXV_one_sub_projX_diagonal_mul_mul_transpose_le G hX hf
    (fun p ↦ (betaWeight G E p)⁻¹) (betaMean G E)⁻¹
    (deltaBetaInf G E * invBetaAmpConst G E) (2 / (alphaMin G * gridStepV G ^ 2))
    (mul_nonneg (deltaBetaInf_nonneg G E) (invBetaAmpConst_pos G E).le)
    (by have := alphaMin_pos G; positivity) hinv_diff (velInvAlphaOp G)
    (normV_velInvAlphaOp_mulVec_le G)
  calc normXV (gridStepX G) (gridStepV G)
          ((1 - projX (gridStepX G) X) * (Matrix.diagonal (betaWeight G E) * f * (velAlphaOp G)ᵀ)) +
        normXV (gridStepX G) (gridStepV G)
          ((1 - projX (gridStepX G) X) *
            (Matrix.diagonal (fun p ↦ (betaWeight G E p)⁻¹) * f * (velInvAlphaOp G)ᵀ))
      ≤ deltaBetaInf G E * (2 * alphaMax G / gridStepV G ^ 2) *
          normXV (gridStepX G) (gridStepV G) f +
        deltaBetaInf G E * invBetaAmpConst G E * (2 / (alphaMin G * gridStepV G ^ 2)) *
          normXV (gridStepX G) (gridStepV G) f := add_le_add h1 h2
    _ = fluctuationBoundConst G E * normXV (gridStepX G) (gridStepV G) f := by
        rw [fluctuationBoundConst_def]
        ring

/-- Exact vanishing of `fluctuationBoundConst G E` for a spatially constant electric field
(, Section 5.3 remark). -/
theorem fluctuationBoundConst_eq_zero_of_const_field (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    {E₀ : ℝ} (hE : ∀ p, E p = E₀) :
    fluctuationBoundConst G E = 0 := by
  have hb : betaWeight G E = Function.const (Fin G.Nx) (Real.exp (-(gridStepV G / 2 * E₀))) := by
    ext p
    rw [betaWeight_def, hE p, Function.const_apply]
  have hmean : betaMean G E = Real.exp (-(gridStepV G / 2 * E₀)) := by
    rw [betaMean_def, hb, Matrix.discreteMean_const]
  have hdelta : ∀ p : Fin G.Nx, |deltaBeta G E p| = 0 := fun p ↦ by
    rw [deltaBeta_apply, betaWeight_def, hE p, hmean, sub_self, abs_zero]
  have hinf : deltaBetaInf G E = 0 := by
    rw [deltaBetaInf_def]
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun p _ ↦ (hdelta p).le
    · exact le_trans (hdelta 0).ge (Finset.le_sup' (fun p ↦ |deltaBeta G E p|) (Finset.mem_univ 0))
  rw [fluctuationBoundConst_def, hinf, zero_mul]

/-- Strict positivity of `fluctuationBoundConst G E` whenever the electric field `E` takes two
distinct values. -/
theorem fluctuationBoundConst_pos_of_ne (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    {p₀ p₁ : Fin G.Nx} (hE : E p₀ ≠ E p₁) :
    0 < fluctuationBoundConst G E := by
  have hdv := dv_pos G
  have hbeta_ne : betaWeight G E p₀ ≠ betaWeight G E p₁ := by
    intro h
    rw [betaWeight_def, betaWeight_def] at h
    have hinj := Real.exp_injective h
    have hdv2 : gridStepV G / 2 ≠ 0 := (by positivity : 0 < gridStepV G / 2).ne'
    apply hE
    nlinarith
  have hinf_pos : 0 < deltaBetaInf G E := by
    by_cases h0 : deltaBeta G E p₀ = 0
    · have h1 : deltaBeta G E p₁ ≠ 0 := by
        intro h1
        apply hbeta_ne
        rw [deltaBeta_apply, sub_eq_zero] at h0 h1
        rw [h0, h1]
      exact lt_of_lt_of_le (abs_pos.mpr h1) (abs_deltaBeta_le_deltaBetaInf G E p₁)
    · exact lt_of_lt_of_le (abs_pos.mpr h0) (abs_deltaBeta_le_deltaBetaInf G E p₀)
  have halphaMax := alphaMax_pos G
  have halphaMin := alphaMin_pos G
  have hinvBeta := invBetaAmpConst_pos G E
  rw [fluctuationBoundConst_def]
  positivity

end FluctuationBound

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `smallTestGrid` with non-constant electric field
`E = ![1, -1, 0, 0]`: `0 < coercivityConst`, exact micro–macro hypotheses hold, and the
coercivity inequality is non-trivial (`0 < ‖g / M‖_{xv}^{h,2}`). -/
theorem coercivity_smallTestGrid_witness :
    let E : Fin smallTestGrid.Nx → ℝ := ![1, -1, 0, 0]
    let ρ : Fin smallTestGrid.Nx → ℝ := fun _ ↦ 1
    let g : Matrix (Fin smallTestGrid.Nx) (Fin smallTestGrid.Nv) ℝ :=
      Matrix.of fun _ q ↦ if q = 0 then 1 else if q = 1 then -1 else 0
    let f : Matrix (Fin smallTestGrid.Nx) (Fin smallTestGrid.Nv) ℝ :=
      Matrix.of fun p q ↦ ρ p * discreteMaxwellian smallTestGrid E p q + g p q
    0 < coercivityConst smallTestGrid E ∧
      (∀ p q, f p q = ρ p * discreteMaxwellian smallTestGrid E p q + g p q) ∧
      densityVec (gridStepV smallTestGrid) g = 0 ∧
      0 < normSqXV (gridStepX smallTestGrid) (gridStepV smallTestGrid)
        (relativeFluct smallTestGrid E g) ∧
      coercivityConst smallTestGrid E *
          normSqXV (gridStepX smallTestGrid) (gridStepV smallTestGrid)
            (relativeFluct smallTestGrid E g) ≤
        -innerXV (gridStepX smallTestGrid) (gridStepV smallTestGrid)
          (fpOp smallTestGrid E f) (relativeFluct smallTestGrid E g) := by
  intro E ρ g f
  have hpos := coercivityConst_pos smallTestGrid E
  have hf : ∀ p q, f p q = ρ p * discreteMaxwellian smallTestGrid E p q + g p q :=
    fun p q ↦ rfl
  have hg : densityVec (gridStepV smallTestGrid) g = 0 := by
    ext p
    rw [densityVec_apply, Pi.zero_apply]
    have hsum : (∑ q : Fin smallTestGrid.Nv, g p q * gridStepV smallTestGrid) =
        (∑ q : Fin smallTestGrid.Nv, g p q) * gridStepV smallTestGrid := by
      rw [Finset.sum_mul]
    rw [hsum]
    have hzero : ∑ q : Fin smallTestGrid.Nv, g p q = 0 := by
      change ∑ q : Fin 4, (if q = 0 then (1 : ℝ) else if q = 1 then -1 else 0) = 0
      rw [Fin.sum_univ_four]
      norm_num
    rw [hzero, zero_mul]
  have hnorm_pos : 0 < normSqXV (gridStepX smallTestGrid) (gridStepV smallTestGrid)
      (relativeFluct smallTestGrid E g) := by
    rw [normSqXV_eq_innerXV, innerXV_apply]
    have hdx := dx_pos smallTestGrid
    have hdv := dv_pos smallTestGrid
    have h00 : 0 < relativeFluct smallTestGrid E g 0 0 *
        relativeFluct smallTestGrid E g 0 0 *
        gridStepX smallTestGrid * gridStepV smallTestGrid := by
      rw [relativeFluct_apply]
      have hg00 : g 0 0 = 1 := rfl
      rw [hg00]
      have hM00 := discreteMaxwellian_pos smallTestGrid E 0 0
      positivity
    have hinner :
        relativeFluct smallTestGrid E g 0 0 * relativeFluct smallTestGrid E g 0 0 *
            gridStepX smallTestGrid * gridStepV smallTestGrid ≤
          ∑ q : Fin smallTestGrid.Nv,
            relativeFluct smallTestGrid E g 0 q * relativeFluct smallTestGrid E g 0 q *
              gridStepX smallTestGrid * gridStepV smallTestGrid :=
      Finset.single_le_sum (fun q _ ↦ mul_nonneg (mul_nonneg (mul_self_nonneg _) hdx.le) hdv.le)
        (Finset.mem_univ (0 : Fin smallTestGrid.Nv))
    have houter :
        (∑ q : Fin smallTestGrid.Nv,
            relativeFluct smallTestGrid E g 0 q * relativeFluct smallTestGrid E g 0 q *
              gridStepX smallTestGrid * gridStepV smallTestGrid) ≤
          ∑ p : Fin smallTestGrid.Nx, ∑ q : Fin smallTestGrid.Nv,
            relativeFluct smallTestGrid E g p q * relativeFluct smallTestGrid E g p q *
              gridStepX smallTestGrid * gridStepV smallTestGrid :=
      Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg fun q _ ↦
        mul_nonneg (mul_nonneg (mul_self_nonneg _) hdx.le) hdv.le)
        (Finset.mem_univ (0 : Fin smallTestGrid.Nx))
    exact lt_of_lt_of_le h00 (hinner.trans houter)
  exact ⟨hpos, hf, hg, hnorm_pos, neg_innerXV_fpOp_ge_coercivity smallTestGrid E ρ f g hf hg⟩

private lemma projX_mul_eq_self {Nx Nv r : ℕ} {dx : ℝ} {X : Matrix (Fin Nx) (Fin r) ℝ}
    (hX : IsXOrthonormal dx X) (L : Matrix (Fin Nv) (Fin r) ℝ) :
    projX dx X * (X * Lᵀ) = X * Lᵀ := by
  rw [projX_def, Matrix.qOrthProj_def]
  have hgram : Xᵀ * (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) * X = 1 :=
    (Matrix.isQOrthonormal_def _ _).mp ((isXOrthonormal_def dx X).mp hX)
  calc X * Xᵀ * (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) * (X * Lᵀ)
      = X * (Xᵀ * (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) * X) * Lᵀ := by
        simp only [Matrix.mul_assoc]
    _ = X * Lᵀ := by rw [hgram, Matrix.mul_one]

/-- Concrete non-vacuity witness on `smallTestGrid` with non-constant electric field
`E = ![1, -1, 0, 0]`: `0 < coercivityConst`, `0 < fluctuationBoundConst`, `IsXOrthonormal dx X`,
`projX dx X * f = f`, `0 < ‖f‖_{xv}^h`, and the fluctuation projection bound holds. -/
theorem fluctuation_smallTestGrid_witness :
    let E : Fin smallTestGrid.Nx → ℝ := ![1, -1, 0, 0]
    let X : Matrix (Fin smallTestGrid.Nx) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let f : Matrix (Fin smallTestGrid.Nx) (Fin smallTestGrid.Nv) ℝ := Matrix.of fun _ q ↦ (q : ℝ)
    0 < coercivityConst smallTestGrid E ∧
      0 < fluctuationBoundConst smallTestGrid E ∧
      IsXOrthonormal (gridStepX smallTestGrid) X ∧
      projX (gridStepX smallTestGrid) X * f = f ∧
      0 < normXV (gridStepX smallTestGrid) (gridStepV smallTestGrid) f ∧
      normXV (gridStepX smallTestGrid) (gridStepV smallTestGrid)
          ((1 - projX (gridStepX smallTestGrid) X) * fpOp smallTestGrid E f) ≤
        fluctuationBoundConst smallTestGrid E *
          normXV (gridStepX smallTestGrid) (gridStepV smallTestGrid) f := by
  intro E X f
  have hcoerc := coercivityConst_pos smallTestGrid E
  have hEne : E 0 ≠ E 1 := by norm_num [E]
  have hfluct := fluctuationBoundConst_pos_of_ne smallTestGrid E hEne
  have hdx_val : gridStepX smallTestGrid = 1 / 4 := by
    rw [gridStepX_def]
    change (1 - 0) / (4 : ℝ) = 1 / 4
    norm_num
  have hX : IsXOrthonormal (gridStepX smallTestGrid) X := by
    rw [isXOrthonormal_iff_innerX]
    intro i i'
    have hi : i = 0 := Subsingleton.elim i 0
    have hi' : i' = 0 := Subsingleton.elim i' 0
    subst hi hi'
    rw [innerX_apply, hdx_val]
    change ∑ p : Fin 4, (1 : ℝ) * 1 * (1 / 4) = if (0 : Fin 1) = 0 then 1 else 0
    rw [Fin.sum_univ_four]
    norm_num
  have hproj : projX (gridStepX smallTestGrid) X * f = f := by
    let L : Matrix (Fin smallTestGrid.Nv) (Fin 1) ℝ := Matrix.of fun q _ ↦ (q : ℝ)
    have hf_fac : f = X * Lᵀ := by
      ext p q
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      simp [f, X, L]
    rw [hf_fac]
    exact projX_mul_eq_self hX L
  have hf_pos : 0 < normXV (gridStepX smallTestGrid) (gridStepV smallTestGrid) f := by
    have hdx := dx_pos smallTestGrid
    have hdv := dv_pos smallTestGrid
    have hsq_pos : 0 < normSqXV (gridStepX smallTestGrid) (gridStepV smallTestGrid) f := by
      rw [normSqXV_eq_innerXV, innerXV_apply]
      have h01 : 0 < f 0 ⟨1, by decide⟩ * f 0 ⟨1, by decide⟩ *
          gridStepX smallTestGrid * gridStepV smallTestGrid := by
        have hf01 : f 0 ⟨1, by decide⟩ = 1 := by
          change ((⟨1, by decide⟩ : Fin 4) : ℝ) = 1
          norm_num
        rw [hf01]
        positivity
      have hinner :
          f 0 ⟨1, by decide⟩ * f 0 ⟨1, by decide⟩ *
              gridStepX smallTestGrid * gridStepV smallTestGrid ≤
            ∑ q : Fin smallTestGrid.Nv,
              f 0 q * f 0 q * gridStepX smallTestGrid * gridStepV smallTestGrid :=
        Finset.single_le_sum (fun q _ ↦ mul_nonneg (mul_nonneg (mul_self_nonneg _) hdx.le) hdv.le)
          (Finset.mem_univ (⟨1, by decide⟩ : Fin smallTestGrid.Nv))
      have houter :
          (∑ q : Fin smallTestGrid.Nv,
              f 0 q * f 0 q * gridStepX smallTestGrid * gridStepV smallTestGrid) ≤
            ∑ p : Fin smallTestGrid.Nx, ∑ q : Fin smallTestGrid.Nv,
              f p q * f p q * gridStepX smallTestGrid * gridStepV smallTestGrid :=
        Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg fun q _ ↦
          mul_nonneg (mul_nonneg (mul_self_nonneg _) hdx.le) hdv.le)
          (Finset.mem_univ (0 : Fin smallTestGrid.Nx))
      exact lt_of_lt_of_le h01 (hinner.trans houter)
    rw [normXV_def, Matrix.weightedFrobeniusNorm_def, ← normSqXV_def]
    exact Real.sqrt_pos.mpr hsq_pos
  exact ⟨hcoerc, hfluct, hX, hproj, hf_pos,
    normXV_one_sub_projX_fpOp_le smallTestGrid E X hX f hproj⟩

end Witnesses

end Papers.arxiv_2601_11900
