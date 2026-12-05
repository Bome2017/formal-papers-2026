module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shiheng Zhang and Jingwei Hu, "A Separable and Asymptotic-Preserving Dynamical Low-Rank Method
for the Vlasov-Poisson-Fokker-Planck System", arXiv:2601.11900, DOI 10.1051/m2an/2026047,
https://arxiv.org/abs/2601.11900. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.ModelReduction.WeightedLowRank.Frobenius
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj

/-!
# 1D1V Staggered Grid, Discrete Norms, and Low-Rank Projectors

This module formalizes the 1D1V uniform staggered phase-space grid, discrete inner products,
norms, contractions, low-rank ansatz, orthogonal projectors, and `Fin N ≃ ZMod N` periodic
neighbor indexing from Section 2 of Zhang and Hu (2026),
*"A Separable and Asymptotic-Preserving Dynamical Low-Rank Method for the
Vlasov--Poisson--Fokker--Planck System"* (`arXiv:2601.11900v2`,
`revised.tex`).

## Main declarations

* `PhaseGrid1D1V`, `gridStepX`, `gridStepV`, `gridX`, `gridV`, `velLength`, `dx_pos`, `dv_pos`,
  `velLength_pos`, `velLength_eq_nv_mul_dv`, `stdTestGrid`, `smallTestGrid`.
* `innerX`, `normSqX`, `normX`, `innerV`, `normSqV`, `normV`, `innerXV`, `normSqXV`, `normXV`,
  `velInnerMatrix`, `densityVec`, `spaceInnerMatrix`, `innerXV_eq_innerX_velInner`,
  `innerXV_eq_innerV_spaceInner`, `lowRankAnsatz`, `IsXOrthonormal`, `IsVOrthonormal`, `projX`,
  `projV`, `tangentProj`, `normXV_one_sub_projX_mul_le`.
* `finToZModEquiv`, `periodicNext`, `periodicPrev`, `periodicNextEquiv`.
-/

public section

namespace Papers.arxiv_2601_11900

open scoped BigOperators Matrix ZMod

/-! ### 1. 1D1V Staggered Uniform Phase-Space Grid -/

section PhaseGrid

/-- A uniform staggered 1D1V phase-space grid on `[xMin, xMax] × [vMin, vMax]` with `Nx` spatial
cells and `Nv` velocity cells (`2 ≤ Nx`, `2 ≤ Nv`). -/
@[ext]
structure PhaseGrid1D1V where
  /-- Left endpoint of the spatial domain `[xMin, xMax]`. -/
  xMin : ℝ
  /-- Right endpoint of the spatial domain `[xMin, xMax]`. -/
  xMax : ℝ
  /-- Left endpoint of the velocity domain `[vMin, vMax]`. -/
  vMin : ℝ
  /-- Right endpoint of the velocity domain `[vMin, vMax]`. -/
  vMax : ℝ
  /-- Number of spatial grid cells. -/
  Nx : ℕ
  /-- Number of velocity grid cells. -/
  Nv : ℕ
  /-- Nondegeneracy of the spatial interval. -/
  hx : xMin < xMax
  /-- Nondegeneracy of the velocity interval. -/
  hv : vMin < vMax
  /-- At least two spatial cells. -/
  hNx : 2 ≤ Nx
  /-- At least two velocity cells. -/
  hNv : 2 ≤ Nv

scoped instance instNeZeroNx (G : PhaseGrid1D1V) : NeZero G.Nx :=
  ⟨by have := G.hNx; omega⟩

scoped instance instNeZeroNv (G : PhaseGrid1D1V) : NeZero G.Nv :=
  ⟨by have := G.hNv; omega⟩

/-- Spatial cell width `Δx = (xMax - xMin) / Nx`. -/
noncomputable def gridStepX (G : PhaseGrid1D1V) : ℝ :=
  (G.xMax - G.xMin) / (G.Nx : ℝ)

theorem gridStepX_def (G : PhaseGrid1D1V) :
    gridStepX G = (G.xMax - G.xMin) / (G.Nx : ℝ) := by rw [gridStepX]

/-- Velocity cell width `Δv = (vMax - vMin) / Nv`. -/
noncomputable def gridStepV (G : PhaseGrid1D1V) : ℝ :=
  (G.vMax - G.vMin) / (G.Nv : ℝ)

theorem gridStepV_def (G : PhaseGrid1D1V) :
    gridStepV G = (G.vMax - G.vMin) / (G.Nv : ℝ) := by rw [gridStepV]

/-- Staggered spatial cell center `x_p = xMin + (p + 1/2) Δx` (0-indexed `p : Fin G.Nx`). -/
noncomputable def gridX (G : PhaseGrid1D1V) (p : Fin G.Nx) : ℝ :=
  G.xMin + ((p : ℝ) + 1 / 2) * gridStepX G

theorem gridX_def (G : PhaseGrid1D1V) :
    gridX G = fun p : Fin G.Nx ↦ G.xMin + ((p : ℝ) + 1 / 2) * gridStepX G := by
  funext p; rw [gridX]

@[simp, grind =]
theorem gridX_apply (G : PhaseGrid1D1V) (p : Fin G.Nx) :
    gridX G p = G.xMin + ((p : ℝ) + 1 / 2) * gridStepX G := by rw [gridX]

/-- Staggered velocity cell center `v_q = vMin + (q + 1/2) Δv` (0-indexed `q : Fin G.Nv`). -/
noncomputable def gridV (G : PhaseGrid1D1V) (q : Fin G.Nv) : ℝ :=
  G.vMin + ((q : ℝ) + 1 / 2) * gridStepV G

theorem gridV_def (G : PhaseGrid1D1V) :
    gridV G = fun q : Fin G.Nv ↦ G.vMin + ((q : ℝ) + 1 / 2) * gridStepV G := by
  funext q; rw [gridV]

@[simp, grind =]
theorem gridV_apply (G : PhaseGrid1D1V) (q : Fin G.Nv) :
    gridV G q = G.vMin + ((q : ℝ) + 1 / 2) * gridStepV G := by rw [gridV]

/-- Total length `L_v = vMax - vMin` of the truncated velocity domain. -/
def velLength (G : PhaseGrid1D1V) : ℝ :=
  G.vMax - G.vMin

theorem velLength_def (G : PhaseGrid1D1V) : velLength G = G.vMax - G.vMin := by rw [velLength]

/-- Positivity of the spatial mesh size `gridStepX G`. -/
theorem dx_pos (G : PhaseGrid1D1V) : 0 < gridStepX G := by
  rw [gridStepX_def]
  have hNx : (0 : ℝ) < (G.Nx : ℝ) := Nat.cast_pos.mpr (by have := G.hNx; omega)
  exact div_pos (sub_pos.mpr G.hx) hNx

/-- Positivity of the velocity mesh size `gridStepV G`. -/
theorem dv_pos (G : PhaseGrid1D1V) : 0 < gridStepV G := by
  rw [gridStepV_def]
  have hNv : (0 : ℝ) < (G.Nv : ℝ) := Nat.cast_pos.mpr (by have := G.hNv; omega)
  exact div_pos (sub_pos.mpr G.hv) hNv

/-- Positivity of the velocity domain length `velLength G`. -/
theorem velLength_pos (G : PhaseGrid1D1V) : 0 < velLength G := by
  rw [velLength_def]
  exact sub_pos.mpr G.hv

/-- Identity `velLength G = G.Nv * gridStepV G`. -/
theorem velLength_eq_nv_mul_dv (G : PhaseGrid1D1V) :
    velLength G = (G.Nv : ℝ) * gridStepV G := by
  rw [velLength_def, gridStepV_def]
  have hNv : (G.Nv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := G.hNv; omega)
  field_simp [hNv]

/-- Adjacent velocity grid spacing `v_{q+1} - v_q = Δv`. -/
theorem gridV_succ_sub (G : PhaseGrid1D1V) (q : Fin (G.Nv - 1)) :
    gridV G ⟨q.1 + 1, by omega⟩ - gridV G ⟨q.1, by omega⟩ = gridStepV G := by
  simp only [gridV_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Standard benchmark grid from Section 6.1: `[0, 1] × [-6, 6]` with `64 × 64` cells. -/
@[expose] def stdTestGrid : PhaseGrid1D1V where
  xMin := 0
  xMax := 1
  vMin := -6
  vMax := 6
  Nx := 64
  Nv := 64
  hx := by norm_num
  hv := by norm_num
  hNx := by norm_num
  hNv := by norm_num

/-- Small `4 × 4` test grid on `[0, 1] × [-6, 6]` for concrete non-vacuity checks. -/
@[expose] def smallTestGrid : PhaseGrid1D1V where
  xMin := 0
  xMax := 1
  vMin := -6
  vMax := 6
  Nx := 4
  Nv := 4
  hx := by norm_num
  hv := by norm_num
  hNx := by norm_num
  hNv := by norm_num

end PhaseGrid

/-! ### 2. Discrete Inner Products, Norms, Contractions, and Low-Rank Projectors -/

section InnerProductsAndProjectors

private lemma isSymm_smul_one {N : ℕ} (c : ℝ) :
    (c • (1 : Matrix (Fin N) (Fin N) ℝ)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]

/-- Positive semidefiniteness of `c • (1 : Matrix (Fin N) (Fin N) ℝ)` when `0 ≤ c`. -/
theorem posSemidef_smul_one {N : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix (Fin N) (Fin N) ℝ)).PosSemidef := by
  rw [Matrix.smul_one_eq_diagonal]
  exact Matrix.PosSemidef.diagonal fun _ ↦ hc

/-- Positive definiteness of `c • (1 : Matrix (Fin N) (Fin N) ℝ)` when `0 < c`. -/
theorem posDef_smul_one {N : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by
  rw [Matrix.smul_one_eq_diagonal]
  exact Matrix.PosDef.diagonal fun _ ↦ hc

section InnerDefs

variable {Nx Nv : ℕ}

/-- Discrete spatial inner product `⟨u, w⟩_x^h = ∑ p, u p * w p * dx`. -/
def innerX (dx : ℝ) (u w : Fin Nx → ℝ) : ℝ :=
  Matrix.qInner (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) u w

theorem innerX_def (dx : ℝ) (u w : Fin Nx → ℝ) :
    innerX dx u w = Matrix.qInner (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) u w := by rw [innerX]

@[simp, grind =]
theorem innerX_apply (dx : ℝ) (u w : Fin Nx → ℝ) :
    innerX dx u w = ∑ p : Fin Nx, u p * w p * dx := by
  rw [innerX_def, Matrix.qInner_def, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Squared discrete spatial norm `‖u‖_x^{h,2} = ⟨u, u⟩_x^h`. -/
def normSqX (dx : ℝ) (u : Fin Nx → ℝ) : ℝ :=
  Matrix.qNormSq (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) u

theorem normSqX_def (dx : ℝ) (u : Fin Nx → ℝ) :
    normSqX dx u = Matrix.qNormSq (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) u := by rw [normSqX]

@[simp, grind =]
theorem normSqX_eq_innerX (dx : ℝ) (u : Fin Nx → ℝ) :
    normSqX dx u = innerX dx u u := by
  rw [normSqX_def, Matrix.qNormSq_def, innerX_def]

/-- Discrete spatial norm `‖u‖_x^h = √(‖u‖_x^{h,2})`. -/
noncomputable def normX (dx : ℝ) (u : Fin Nx → ℝ) : ℝ :=
  Matrix.qNorm (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) u

theorem normX_def (dx : ℝ) (u : Fin Nx → ℝ) :
    normX dx u = Matrix.qNorm (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) u := by rw [normX]

/-- Discrete velocity inner product `⟨u, w⟩_v^h = ∑ q, u q * w q * dv`. -/
def innerV (dv : ℝ) (u w : Fin Nv → ℝ) : ℝ :=
  Matrix.qInner (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) u w

theorem innerV_def (dv : ℝ) (u w : Fin Nv → ℝ) :
    innerV dv u w = Matrix.qInner (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) u w := by rw [innerV]

@[simp, grind =]
theorem innerV_apply (dv : ℝ) (u w : Fin Nv → ℝ) :
    innerV dv u w = ∑ q : Fin Nv, u q * w q * dv := by
  rw [innerV_def, Matrix.qInner_def, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Squared discrete velocity norm `‖u‖_v^{h,2} = ⟨u, u⟩_v^h`. -/
def normSqV (dv : ℝ) (u : Fin Nv → ℝ) : ℝ :=
  Matrix.qNormSq (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) u

theorem normSqV_def (dv : ℝ) (u : Fin Nv → ℝ) :
    normSqV dv u = Matrix.qNormSq (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) u := by rw [normSqV]

@[simp, grind =]
theorem normSqV_eq_innerV (dv : ℝ) (u : Fin Nv → ℝ) :
    normSqV dv u = innerV dv u u := by
  rw [normSqV_def, Matrix.qNormSq_def, innerV_def]

/-- Discrete velocity norm `‖u‖_v^h = √(‖u‖_v^{h,2})`. -/
noncomputable def normV (dv : ℝ) (u : Fin Nv → ℝ) : ℝ :=
  Matrix.qNorm (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) u

theorem normV_def (dv : ℝ) (u : Fin Nv → ℝ) :
    normV dv u = Matrix.qNorm (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) u := by rw [normV]

/-- Discrete phase-space inner product `⟨F, G⟩_{xv}^h = ∑ p, ∑ q, F p q * G p q * dx * dv`. -/
def innerXV (dx dv : ℝ) (F G : Matrix (Fin Nx) (Fin Nv) ℝ) : ℝ :=
  Matrix.weightedFrobeniusInner
    (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) F G

theorem innerXV_def (dx dv : ℝ) (F G : Matrix (Fin Nx) (Fin Nv) ℝ) :
    innerXV dx dv F G = Matrix.weightedFrobeniusInner
      (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) F G := by
  rw [innerXV]

@[simp, grind =]
theorem innerXV_apply (dx dv : ℝ) (F G : Matrix (Fin Nx) (Fin Nv) ℝ) :
    innerXV dx dv F G = ∑ p : Fin Nx, ∑ q : Fin Nv, F p q * G p q * dx * dv := by
  rw [innerXV_def, Matrix.weightedFrobeniusInner_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Squared discrete phase-space norm `‖F‖_{xv}^{h,2} = ⟨F, F⟩_{xv}^h`. -/
def normSqXV (dx dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) : ℝ :=
  Matrix.weightedFrobeniusNormSq
    (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) F

theorem normSqXV_def (dx dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) :
    normSqXV dx dv F = Matrix.weightedFrobeniusNormSq
      (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) F := by
  rw [normSqXV]

@[simp, grind =]
theorem normSqXV_eq_innerXV (dx dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) :
    normSqXV dx dv F = innerXV dx dv F F := by
  rw [normSqXV_def, Matrix.weightedFrobeniusNormSq_def, innerXV_def]

/-- Discrete phase-space norm `‖F‖_{xv}^h = √(‖F‖_{xv}^{h,2})`. -/
noncomputable def normXV (dx dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) : ℝ :=
  Matrix.weightedFrobeniusNorm
    (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) F

theorem normXV_def (dx dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) :
    normXV dx dv F = Matrix.weightedFrobeniusNorm
      (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) F := by
  rw [normXV]

/-- Velocity contraction `p ↦ ⟨F p, w⟩_v^h` of a phase-space matrix `F` against `w`. -/
def velInnerMatrix (dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) (w : Fin Nv → ℝ)
    (p : Fin Nx) : ℝ :=
  ∑ q : Fin Nv, F p q * w q * dv

theorem velInnerMatrix_def (dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) (w : Fin Nv → ℝ) :
    velInnerMatrix dv F w = fun p : Fin Nx ↦ ∑ q : Fin Nv, F p q * w q * dv := by
  funext p; rw [velInnerMatrix]

@[simp, grind =]
theorem velInnerMatrix_apply (dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) (w : Fin Nv → ℝ)
    (p : Fin Nx) : velInnerMatrix dv F w p = ∑ q : Fin Nv, F p q * w q * dv := by
  rw [velInnerMatrix]

/-- Pointwise identification of `velInnerMatrix` with `innerV`. -/
theorem velInnerMatrix_eq_innerV (dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) (w : Fin Nv → ℝ)
    (p : Fin Nx) : velInnerMatrix dv F w p = innerV dv (F p) w := by
  rw [velInnerMatrix_apply, innerV_apply]

/-- Discrete macroscopic density `ρ_p = ⟨f_p, 1⟩_v^h`. -/
def densityVec (dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) : Fin Nx → ℝ :=
  velInnerMatrix dv F (fun _ ↦ 1)

theorem densityVec_def (dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) :
    densityVec dv F = velInnerMatrix dv F (fun _ ↦ 1) := by rw [densityVec]

@[simp, grind =]
theorem densityVec_apply (dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) (p : Fin Nx) :
    densityVec dv F p = ∑ q : Fin Nv, F p q * dv := by
  simp [densityVec_def, velInnerMatrix_apply]

/-- Spatial contraction `q ↦ ⟨F · q, u⟩_x^h` of a phase-space matrix `F` against `u`. -/
def spaceInnerMatrix (dx : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) (u : Fin Nx → ℝ)
    (q : Fin Nv) : ℝ :=
  ∑ p : Fin Nx, F p q * u p * dx

theorem spaceInnerMatrix_def (dx : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) (u : Fin Nx → ℝ) :
    spaceInnerMatrix dx F u = fun q : Fin Nv ↦ ∑ p : Fin Nx, F p q * u p * dx := by
  funext q; rw [spaceInnerMatrix]

@[simp, grind =]
theorem spaceInnerMatrix_apply (dx : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) (u : Fin Nx → ℝ)
    (q : Fin Nv) : spaceInnerMatrix dx F u q = ∑ p : Fin Nx, F p q * u p * dx := by
  rw [spaceInnerMatrix]

/-- Pointwise identification of `spaceInnerMatrix` with `innerX`. -/
theorem spaceInnerMatrix_eq_innerX (dx : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) (u : Fin Nx → ℝ)
    (q : Fin Nv) : spaceInnerMatrix dx F u q = innerX dx (fun p ↦ F p q) u := by
  rw [spaceInnerMatrix_apply, innerX_apply]

/-- Fubini expansion of `innerXV` over space first, velocity inside. -/
theorem innerXV_eq_sum_innerV (dx dv : ℝ) (F G : Matrix (Fin Nx) (Fin Nv) ℝ) :
    innerXV dx dv F G = ∑ p : Fin Nx, innerV dv (F p) (G p) * dx := by
  rw [innerXV_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [innerV_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Fubini expansion of `innerXV` over velocity first, space inside. -/
theorem innerXV_eq_sum_innerX (dx dv : ℝ) (F G : Matrix (Fin Nx) (Fin Nv) ℝ) :
    innerXV dx dv F G = ∑ q : Fin Nv, innerX dx (fun p ↦ F p q) (fun p ↦ G p q) * dv := by
  rw [innerXV_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [innerX_apply, Finset.sum_mul]

/-- Fubini decoupling against a rank-1 tensor `u ⊗ w`: `⟨F, u ⊗ w⟩_{xv}^h = ⟨⟨F, w⟩_v^h, u⟩_x^h`. -/
theorem innerXV_eq_innerX_velInner (dx dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ)
    (u : Fin Nx → ℝ) (w : Fin Nv → ℝ) :
    innerXV dx dv F (Matrix.vecMulVec u w) = innerX dx (velInnerMatrix dv F w) u := by
  rw [innerXV_apply, innerX_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [velInnerMatrix_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.vecMulVec_apply]
  ring

/-- Fubini decoupling against a rank-1 tensor `u ⊗ w`: `⟨F, u ⊗ w⟩_{xv}^h = ⟨⟨F, u⟩_x^h, w⟩_v^h`. -/
theorem innerXV_eq_innerV_spaceInner (dx dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ)
    (u : Fin Nx → ℝ) (w : Fin Nv → ℝ) :
    innerXV dx dv F (Matrix.vecMulVec u w) = innerV dv (spaceInnerMatrix dx F u) w := by
  rw [innerXV_apply, innerV_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [spaceInnerMatrix_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.vecMulVec_apply]
  ring

end InnerDefs

section LowRankAndProjectors

variable {Nx Nv r : ℕ}

/-- Discrete low-rank ansatz `f = X * S * Vᵀ` at rank `r`. -/
def lowRankAnsatz (X : Matrix (Fin Nx) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (V : Matrix (Fin Nv) (Fin r) ℝ) : Matrix (Fin Nx) (Fin Nv) ℝ :=
  X * S * Vᵀ

theorem lowRankAnsatz_def (X : Matrix (Fin Nx) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (V : Matrix (Fin Nv) (Fin r) ℝ) : lowRankAnsatz X S V = X * S * Vᵀ := by rw [lowRankAnsatz]

@[simp, grind =]
theorem lowRankAnsatz_apply (X : Matrix (Fin Nx) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (V : Matrix (Fin Nv) (Fin r) ℝ) (p : Fin Nx) (q : Fin Nv) :
    lowRankAnsatz X S V p q = ∑ i : Fin r, ∑ j : Fin r, X p i * S i j * V q j := by
  rw [lowRankAnsatz_def, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Spatial basis orthonormality predicate `Xᵀ (dx • 1) X = 1`. -/
def IsXOrthonormal (dx : ℝ) (X : Matrix (Fin Nx) (Fin r) ℝ) : Prop :=
  Matrix.IsQOrthonormal (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) X

theorem isXOrthonormal_def (dx : ℝ) (X : Matrix (Fin Nx) (Fin r) ℝ) :
    IsXOrthonormal dx X ↔ Matrix.IsQOrthonormal (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) X := by
  rw [IsXOrthonormal]

/-- Characterization of `IsXOrthonormal` via pairwise `innerX` of columns. -/
theorem isXOrthonormal_iff_innerX (dx : ℝ) (X : Matrix (Fin Nx) (Fin r) ℝ) :
    IsXOrthonormal dx X ↔
      ∀ i i' : Fin r, innerX dx (fun p ↦ X p i) (fun p ↦ X p i') = if i = i' then 1 else 0 := by
  rw [isXOrthonormal_def, Matrix.isQOrthonormal_def]
  constructor
  · intro h i i'
    have hii' := congrFun (congrFun h i) i'
    rw [Matrix.mul_apply, Matrix.one_apply] at hii'
    rw [← hii', innerX_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  · intro h
    ext i i'
    have hii' := h i i'
    rw [innerX_apply] at hii'
    rw [Matrix.mul_apply, Matrix.one_apply, ← hii']
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring

/-- Velocity basis orthonormality predicate `Vᵀ (dv • 1) V = 1`. -/
def IsVOrthonormal (dv : ℝ) (V : Matrix (Fin Nv) (Fin r) ℝ) : Prop :=
  Matrix.IsQOrthonormal (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) V

theorem isVOrthonormal_def (dv : ℝ) (V : Matrix (Fin Nv) (Fin r) ℝ) :
    IsVOrthonormal dv V ↔ Matrix.IsQOrthonormal (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) V := by
  rw [IsVOrthonormal]

/-- Characterization of `IsVOrthonormal` via pairwise `innerV` of columns. -/
theorem isVOrthonormal_iff_innerV (dv : ℝ) (V : Matrix (Fin Nv) (Fin r) ℝ) :
    IsVOrthonormal dv V ↔
      ∀ j j' : Fin r, innerV dv (fun q ↦ V q j) (fun q ↦ V q j') = if j = j' then 1 else 0 := by
  rw [isVOrthonormal_def, Matrix.isQOrthonormal_def]
  constructor
  · intro h j j'
    have hjj' := congrFun (congrFun h j) j'
    rw [Matrix.mul_apply, Matrix.one_apply] at hjj'
    rw [← hjj', innerV_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  · intro h
    ext j j'
    have hjj' := h j j'
    rw [innerV_apply] at hjj'
    rw [Matrix.mul_apply, Matrix.one_apply, ← hjj']
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring

/-- Spatial `(dx • 1)`-orthogonal projector `P_X = X Xᵀ (dx • 1)`. -/
def projX (dx : ℝ) (X : Matrix (Fin Nx) (Fin r) ℝ) : Matrix (Fin Nx) (Fin Nx) ℝ :=
  Matrix.qOrthProj (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) X

theorem projX_def (dx : ℝ) (X : Matrix (Fin Nx) (Fin r) ℝ) :
    projX dx X = Matrix.qOrthProj (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) X := by rw [projX]

/-- Velocity `(dv • 1)`-orthogonal projector `P_V = V Vᵀ (dv • 1)`. -/
def projV (dv : ℝ) (V : Matrix (Fin Nv) (Fin r) ℝ) : Matrix (Fin Nv) (Fin Nv) ℝ :=
  Matrix.qOrthProj (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) V

theorem projV_def (dv : ℝ) (V : Matrix (Fin Nv) (Fin r) ℝ) :
    projV dv V = Matrix.qOrthProj (dv • (1 : Matrix (Fin Nv) (Fin Nv) ℝ)) V := by rw [projV]

/-- Tangent-space projector `P_f(F) = (I ⊗ P_V) F - (P_X ⊗ P_V) F + (P_X ⊗ I) F`. -/
def tangentProj (dx dv : ℝ) (X : Matrix (Fin Nx) (Fin r) ℝ) (V : Matrix (Fin Nv) (Fin r) ℝ)
    (F : Matrix (Fin Nx) (Fin Nv) ℝ) : Matrix (Fin Nx) (Fin Nv) ℝ :=
  F * (projV dv V)ᵀ - projX dx X * F * (projV dv V)ᵀ + projX dx X * F

theorem tangentProj_def (dx dv : ℝ) (X : Matrix (Fin Nx) (Fin r) ℝ) (V : Matrix (Fin Nv) (Fin r) ℝ)
    (F : Matrix (Fin Nx) (Fin Nv) ℝ) :
    tangentProj dx dv X V F =
      F * (projV dv V)ᵀ - projX dx X * F * (projV dv V)ᵀ + projX dx X * F := by
  rw [tangentProj]

/-- Idempotence of the spatial orthogonal projector `projX dx X` when `IsXOrthonormal dx X`. -/
theorem IsXOrthonormal.projX_mul_self {dx : ℝ} {X : Matrix (Fin Nx) (Fin r) ℝ}
    (hX : IsXOrthonormal dx X) : projX dx X * projX dx X = projX dx X :=
  Matrix.IsQOrthonormal.qOrthProj_mul_self hX

/-- Contraction of `(1 - projX dx X) * F` in the discrete `normXV` norm. -/
theorem normXV_one_sub_projX_mul_le {dx dv : ℝ} (hdx : 0 ≤ dx) (hdv : 0 ≤ dv)
    {X : Matrix (Fin Nx) (Fin r) ℝ} (hX : IsXOrthonormal dx X)
    (F : Matrix (Fin Nx) (Fin Nv) ℝ) :
    normXV dx dv ((1 - projX dx X) * F) ≤ normXV dx dv F := by
  rw [normXV_def, normXV_def, Matrix.weightedFrobeniusNorm_def, Matrix.weightedFrobeniusNorm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [Matrix.weightedFrobeniusNormSq_def, Matrix.weightedFrobeniusNormSq_def,
    ← innerXV_def, ← innerXV_def, innerXV_eq_sum_innerX, innerXV_eq_sum_innerX]
  have hle (q : Fin Nv) :
      innerX dx (fun p ↦ ((1 - projX dx X) * F : Matrix (Fin Nx) (Fin Nv) ℝ) p q)
          (fun p ↦ ((1 - projX dx X) * F : Matrix (Fin Nx) (Fin Nv) ℝ) p q) ≤
        innerX dx (fun p ↦ F p q) (fun p ↦ F p q) := by
    have hcol : (fun p ↦ ((1 - projX dx X) * F : Matrix (Fin Nx) (Fin Nv) ℝ) p q) =
        (fun p ↦ F p q) - projX dx X *ᵥ (fun p ↦ F p q) := by
      ext p
      rw [Pi.sub_apply, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.mulVec, dotProduct]
    rw [← normSqX_eq_innerX, ← normSqX_eq_innerX, normSqX_def, normSqX_def, hcol]
    have hpyth := hX.qNormSq_pythagorean (isSymm_smul_one dx) (fun p ↦ F p q) 0
    rw [Matrix.mulVec_zero, sub_zero, sub_zero, ← projX_def] at hpyth
    have hnn : 0 ≤ Matrix.qNormSq (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ))
        (projX dx X *ᵥ (fun p ↦ F p q)) :=
      Matrix.qNormSq_nonneg (posSemidef_smul_one hdx) _
    linarith
  exact Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (hle q) hdv

end LowRankAndProjectors

end InnerProductsAndProjectors

/-! ### 3. Periodic Grid Indexing -/

section PeriodicIndexing

/-- Equivalence between `Fin N` and `ZMod N` for `[NeZero N]`. -/
def finToZModEquiv (N : ℕ) [NeZero N] : Fin N ≃ ZMod N :=
  (ZMod.finEquiv N).toEquiv

theorem finToZModEquiv_def (N : ℕ) [NeZero N] :
    finToZModEquiv N = (ZMod.finEquiv N).toEquiv := by rw [finToZModEquiv]

@[simp, grind =]
theorem finToZModEquiv_apply (N : ℕ) [NeZero N] (p : Fin N) :
    finToZModEquiv N p = ZMod.finEquiv N p := by rw [finToZModEquiv]; rfl

@[simp, grind =]
theorem finToZModEquiv_symm_apply (N : ℕ) [NeZero N] (i : ZMod N) :
    (finToZModEquiv N).symm i = (ZMod.finEquiv N).symm i := by rw [finToZModEquiv]; rfl

/-- Periodic right-neighbor index `p + 1 (mod N)` on `Fin N`. -/
def periodicNext (N : ℕ) [NeZero N] (p : Fin N) : Fin N :=
  (finToZModEquiv N).symm (finToZModEquiv N p + 1)

theorem periodicNext_def (N : ℕ) [NeZero N] (p : Fin N) :
    periodicNext N p = (finToZModEquiv N).symm (finToZModEquiv N p + 1) := by rw [periodicNext]

/-- Periodic left-neighbor index `p - 1 (mod N)` on `Fin N`. -/
def periodicPrev (N : ℕ) [NeZero N] (p : Fin N) : Fin N :=
  (finToZModEquiv N).symm (finToZModEquiv N p - 1)

theorem periodicPrev_def (N : ℕ) [NeZero N] (p : Fin N) :
    periodicPrev N p = (finToZModEquiv N).symm (finToZModEquiv N p - 1) := by rw [periodicPrev]

/-- `periodicNext N` as an equivalence of `Fin N`. -/
def periodicNextEquiv (N : ℕ) [NeZero N] : Fin N ≃ Fin N where
  toFun := periodicNext N
  invFun := periodicPrev N
  left_inv p := by simp [periodicNext_def, periodicPrev_def]
  right_inv p := by simp [periodicNext_def, periodicPrev_def]

@[simp, grind =]
theorem periodicNextEquiv_apply (N : ℕ) [NeZero N] (p : Fin N) :
    periodicNextEquiv N p = periodicNext N p := by rw [periodicNextEquiv]; rfl

@[simp, grind =]
theorem periodicNextEquiv_symm_apply (N : ℕ) [NeZero N] (p : Fin N) :
    (periodicNextEquiv N).symm p = periodicPrev N p := by rw [periodicNextEquiv]; rfl

end PeriodicIndexing

end Papers.arxiv_2601_11900
