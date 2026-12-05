module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, Jingwei Hu, "A Reduced-Order
   Model for the High-Field Vlasov-Poisson-Fokker-Planck System Based on a Micro-Macro
   Decomposition", arXiv:2610.25569v1, https://arxiv.org/abs/2610.25569. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj

/-!
# Discrete Phase-Space Grid, Fourier Poisson Solver, and Finite-Volume Operators

Phase-space discretization infrastructure for the micro--macro reduced-order model of the
high-field Vlasov--Poisson--Fokker--Planck (VPFP) system in
Shiheng Zhang and Jingwei Hu, *A Reduced-Order Model for the High-Field
Vlasov--Poisson--Fokker--Planck System Based on a Micro--Macro Decomposition*
(`main_final.tex`, `arXiv:2610.25569v1`).

## Main declarations (`namespace Papers.arxiv_2610_25569`)

- **Phase-space grid**: `PhaseSpaceGrid`, `instNeZeroNx`, `instNeZeroNv`,
  `PhaseSpaceGrid.dx`, `PhaseSpaceGrid.dv`, `PhaseSpaceGrid.dx_pos`,
  `PhaseSpaceGrid.dv_pos`, `PhaseSpaceGrid.xNode`, `PhaseSpaceGrid.vNode`,
  `PhaseSpaceGrid.xNode_succ`, `PhaseSpaceGrid.vNode_succ`, `paperTestGrid`.
- **Discrete velocity moment, weighted inner product, and cellwise product**:
  `velMoment`, `velMomentLM`, `velMomentMat`,
  `velMoment_mulVec_eq_velMomentMat_mulVec`, `xvInner`, `xvNormSq`, `xvNorm`,
  `xNorm`, `xvWeightMatrix`, `xWeightMatrix`, `xvWeightMatrix_posDef`,
  `xWeightMatrix_posDef`, `xvInner_eq_qInner`, `xvNormSq_eq_qNormSq`,
  `xvNorm_eq_qNorm`, `xNorm_eq_qNorm`, `cellMul`.
- **Periodic discrete Fourier Poisson solver**: `centeredWaveNumber`,
  `centeredWaveNumber_neg`, `discretePoissonMult`, `discretePoissonAux`,
  `im_invDFT_discretePoissonAux_eq_zero`, `discretePoisson`,
  `sum_discretePoisson_eq_zero`, `discretePoisson_add_const`.
- **Upwind advection, sampled Maxwellian, and KFVS flux**: `vPos`, `vNeg`,
  `vPos_sub_vNeg`, `upwindMatrix`, `upwindMatrix_mulVec_apply`,
  `transpose_upwindMatrix_mulVec_apply`, `sum_upwindMatrix_mulVec_eq_zero`,
  `sum_velMoment_upwindMatrix_mulVec_eq_zero`, `sampledMaxwellian`,
  `sampledMaxwellian_pos`, `kfvsFlux`,
  `velMoment_upwindMatrix_eq_kfvsFlux_diff`.
- **Discrete Fokker--Planck flux-difference operator**: `fpInterfaceFlux`,
  `fpFluxDiff`, `fpFluxDiff_interior`, `fpFluxDiff_zero`,
  `fpFluxDiff_last`, `fpFluxDiff_self_eq_zero`, `velMoment_fpFluxDiff_eq_zero`.

## Source correspondence

- `main_final.tex`:
  -  and  (grid and periodic Fourier Poisson
    solver):
    `PhaseSpaceGrid`, `PhaseSpaceGrid.dx`, `PhaseSpaceGrid.dv`,
    `PhaseSpaceGrid.xNode`, `PhaseSpaceGrid.vNode`, `paperTestGrid`,
    `centeredWaveNumber`, `discretePoissonMult`, `discretePoissonAux`,
    `discretePoisson`, `im_invDFT_discretePoissonAux_eq_zero`,
    `sum_discretePoisson_eq_zero`, `discretePoisson_add_const`.
  -  and cellwise product:
    `velMoment`, `velMomentLM`, `velMomentMat`, `xvInner`, `xvNormSq`,
    `xvNorm`, `xNorm`, `xvWeightMatrix`, `xWeightMatrix`, `cellMul`.
  - , ,
    , , and
    :
    `vPos`, `vNeg`, `upwindMatrix`, `upwindMatrix_mulVec_apply`,
    `transpose_upwindMatrix_mulVec_apply`, `sum_upwindMatrix_mulVec_eq_zero`,
    `sum_velMoment_upwindMatrix_mulVec_eq_zero`, `sampledMaxwellian`,
    `sampledMaxwellian_pos`, `kfvsFlux`,
    `velMoment_upwindMatrix_eq_kfvsFlux_diff`.
  -  and :
    `fpInterfaceFlux`, `fpFluxDiff`, `fpFluxDiff_interior`,
    `fpFluxDiff_zero`, `fpFluxDiff_last`, `fpFluxDiff_self_eq_zero`,
    `velMoment_fpFluxDiff_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25569

open scoped BigOperators Matrix ZMod

/-! ### 1. Phase-Space Grid -/

/-- Tensor-product finite-volume phase-space grid on $[x_{\min}, x_{\max}] \times
[v_{\min}, v_{\max}]$ with $N_x > 0$ spatial cells and $N_v > 0$ velocity cells. -/
@[ext]
structure PhaseSpaceGrid where
  /-- Left endpoint of the periodic spatial domain. -/
  xmin : ℝ
  /-- Right endpoint of the periodic spatial domain. -/
  xmax : ℝ
  /-- Lower endpoint of the truncated velocity domain. -/
  vmin : ℝ
  /-- Upper endpoint of the truncated velocity domain. -/
  vmax : ℝ
  /-- Number of spatial cells. -/
  nx : ℕ
  /-- Number of velocity cells. -/
  nv : ℕ
  /-- Nondegeneracy of the spatial interval. -/
  hxmin_lt : xmin < xmax
  /-- Nondegeneracy of the velocity interval. -/
  hvmin_lt : vmin < vmax
  /-- Positivity of the spatial cell count. -/
  hnx_pos : 0 < nx
  /-- Positivity of the velocity cell count. -/
  hnv_pos : 0 < nv

/-- Nonzero instance for `G.nx` derived from `PhaseSpaceGrid.hnx_pos`. -/
instance instNeZeroNx (G : PhaseSpaceGrid) : NeZero G.nx := ⟨G.hnx_pos.ne'⟩

/-- Nonzero instance for `G.nv` derived from `PhaseSpaceGrid.hnv_pos`. -/
instance instNeZeroNv (G : PhaseSpaceGrid) : NeZero G.nv := ⟨G.hnv_pos.ne'⟩

namespace PhaseSpaceGrid

/-- Spatial cell width $\Delta x = (x_{\max} - x_{\min}) / N_x$. -/
noncomputable def dx (G : PhaseSpaceGrid) : ℝ := (G.xmax - G.xmin) / (G.nx : ℝ)
/-- Unfolded definition of `PhaseSpaceGrid.dx`. -/
theorem dx_def (G : PhaseSpaceGrid) : G.dx = (G.xmax - G.xmin) / (G.nx : ℝ) := rfl

/-- Velocity cell width $\Delta v = (v_{\max} - v_{\min}) / N_v$. -/
noncomputable def dv (G : PhaseSpaceGrid) : ℝ := (G.vmax - G.vmin) / (G.nv : ℝ)
/-- Unfolded definition of `PhaseSpaceGrid.dv`. -/
theorem dv_def (G : PhaseSpaceGrid) : G.dv = (G.vmax - G.vmin) / (G.nv : ℝ) := rfl

/-- Strict positivity of the spatial cell width $\Delta x$. -/
theorem dx_pos (G : PhaseSpaceGrid) : 0 < G.dx :=
  div_pos (sub_pos.mpr G.hxmin_lt) (Nat.cast_pos.mpr G.hnx_pos)
/-- Strict positivity of the velocity cell width $\Delta v$. -/
theorem dv_pos (G : PhaseSpaceGrid) : 0 < G.dv :=
  div_pos (sub_pos.mpr G.hvmin_lt) (Nat.cast_pos.mpr G.hnv_pos)
/-- Nonvanishing of the spatial cell width $\Delta x$. -/
theorem dx_ne_zero (G : PhaseSpaceGrid) : G.dx ≠ 0 := G.dx_pos.ne'
/-- Nonvanishing of the velocity cell width $\Delta v$. -/
theorem dv_ne_zero (G : PhaseSpaceGrid) : G.dv ≠ 0 := G.dv_pos.ne'

/-- Spatial cell center $x_p = x_{\min} + (p + \tfrac{1}{2})\Delta x$ for 0-based index
`p : Fin G.nx`. -/
noncomputable def xNode (G : PhaseSpaceGrid) (p : Fin G.nx) : ℝ :=
  G.xmin + ((p : ℝ) + 1 / 2) * G.dx
/-- Function-level definitional formula for `PhaseSpaceGrid.xNode`. -/
theorem xNode_def (G : PhaseSpaceGrid) :
    G.xNode = fun p : Fin G.nx ↦ G.xmin + ((p : ℝ) + 1 / 2) * G.dx := rfl
/-- Pointwise evaluation formula for `PhaseSpaceGrid.xNode`. -/
@[simp, grind =] theorem xNode_apply (G : PhaseSpaceGrid) (p : Fin G.nx) :
    G.xNode p = G.xmin + ((p : ℝ) + 1 / 2) * G.dx := rfl
/-- Successive spatial cell centers differ by $\Delta x$. -/
theorem xNode_succ (G : PhaseSpaceGrid) {p : Fin G.nx} (hp : p.val + 1 < G.nx) :
    G.xNode ⟨p.val + 1, hp⟩ = G.xNode p + G.dx := by
  simp only [xNode_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Velocity cell center $v_q = v_{\min} + (q + \tfrac{1}{2})\Delta v$ for 0-based index
`q : Fin G.nv`. -/
noncomputable def vNode (G : PhaseSpaceGrid) (q : Fin G.nv) : ℝ :=
  G.vmin + ((q : ℝ) + 1 / 2) * G.dv
/-- Function-level definitional formula for `PhaseSpaceGrid.vNode`. -/
theorem vNode_def (G : PhaseSpaceGrid) :
    G.vNode = fun q : Fin G.nv ↦ G.vmin + ((q : ℝ) + 1 / 2) * G.dv := rfl
/-- Pointwise evaluation formula for `PhaseSpaceGrid.vNode`. -/
@[simp, grind =] theorem vNode_apply (G : PhaseSpaceGrid) (q : Fin G.nv) :
    G.vNode q = G.vmin + ((q : ℝ) + 1 / 2) * G.dv := rfl
/-- Successive velocity cell centers differ by $\Delta v$. -/
theorem vNode_succ (G : PhaseSpaceGrid) {q : Fin G.nv} (hq : q.val + 1 < G.nv) :
    G.vNode ⟨q.val + 1, hq⟩ = G.vNode q + G.dv := by
  simp only [vNode_apply, Nat.cast_add, Nat.cast_one]
  ring

end PhaseSpaceGrid

/-- Concrete `[0, 1] × [-12, 12]` phase-space grid with $N_x = N_v = 128$ cells from the
benchmark test setup. -/
def paperTestGrid : PhaseSpaceGrid where
  xmin := 0
  xmax := 1
  vmin := -12
  vmax := 12
  nx := 128
  nv := 128
  hxmin_lt := by norm_num
  hvmin_lt := by norm_num
  hnx_pos := by omega
  hnv_pos := by omega

/-! ### 2. Discrete Velocity Moment, Weighted Inner Product, and Cellwise Product -/

section DiscreteMomentsAndInnerProducts

/-- Discrete zeroth velocity moment $(\langle \mathbf{z} \rangle_{\Delta v})_p =
\Delta v \sum_{q} z_{p,q}$. -/
noncomputable def velMoment (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) : ℝ :=
  G.dv * ∑ q : Fin G.nv, z (p, q)
/-- Function-level definitional formula for `velMoment`. -/
theorem velMoment_def (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ) :
    velMoment G z = fun p : Fin G.nx ↦ G.dv * ∑ q : Fin G.nv, z (p, q) := rfl
/-- Pointwise evaluation formula for `velMoment`. -/
@[simp, grind =] theorem velMoment_apply (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) : velMoment G z p = G.dv * ∑ q : Fin G.nv, z (p, q) := rfl

/-- Velocity moment of the zero grid function vanishes. -/
@[simp] theorem velMoment_zero (G : PhaseSpaceGrid) : velMoment G 0 = 0 := by ext p; simp

/-- Additivity of `velMoment`. -/
theorem velMoment_add (G : PhaseSpaceGrid) (z₁ z₂ : Fin G.nx × Fin G.nv → ℝ) :
    velMoment G (z₁ + z₂) = velMoment G z₁ + velMoment G z₂ := by
  ext p; simp [Finset.sum_add_distrib, mul_add]

/-- Negation equivariance of `velMoment`. -/
@[simp] theorem velMoment_neg (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ) :
    velMoment G (-z) = -velMoment G z := by ext p; simp [Finset.sum_neg_distrib]

/-- Subtractivity of `velMoment`. -/
theorem velMoment_sub (G : PhaseSpaceGrid) (z₁ z₂ : Fin G.nx × Fin G.nv → ℝ) :
    velMoment G (z₁ - z₂) = velMoment G z₁ - velMoment G z₂ := by
  ext p; simp [Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `velMoment`. -/
theorem velMoment_smul (G : PhaseSpaceGrid) (c : ℝ) (z : Fin G.nx × Fin G.nv → ℝ) :
    velMoment G (c • z) = c • velMoment G z := by
  ext p; simp only [velMoment_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- The discrete velocity moment bundled as an `ℝ`-linear map. -/
noncomputable def velMomentLM (G : PhaseSpaceGrid) :
    (Fin G.nx × Fin G.nv → ℝ) →ₗ[ℝ] (Fin G.nx → ℝ) where
  toFun := velMoment G
  map_add' := velMoment_add G
  map_smul' := velMoment_smul G
/-- Definitional formula for `velMomentLM`. -/
theorem velMomentLM_def (G : PhaseSpaceGrid) :
    (velMomentLM G : (Fin G.nx × Fin G.nv → ℝ) → (Fin G.nx → ℝ)) = velMoment G := rfl
/-- Evaluation of `velMomentLM` agrees with `velMoment`. -/
@[simp, grind =] theorem velMomentLM_apply (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ) :
    velMomentLM G z = velMoment G z := rfl

/-- Columnwise discrete velocity moment $\langle \Phi \rangle_{\Delta v} \in
\mathbb{R}^{N_x \times r}$ of a phase-space matrix $\Phi \in \mathbb{R}^{(N_x N_v) \times r}$. -/
noncomputable def velMomentMat (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) : Matrix (Fin G.nx) (Fin r) ℝ :=
  Matrix.of fun p j ↦ velMoment G (fun pq ↦ Φ pq j) p
/-- Definitional formula for `velMomentMat`. -/
theorem velMomentMat_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) :
    velMomentMat G Φ = Matrix.of fun p j ↦ velMoment G (fun pq ↦ Φ pq j) p := rfl
/-- Entrywise evaluation formula for `velMomentMat`. -/
@[simp, grind =] theorem velMomentMat_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (p : Fin G.nx) (j : Fin r) :
    velMomentMat G Φ p j = G.dv * ∑ q : Fin G.nv, Φ (p, q) j := rfl

/-- Commutation of the discrete velocity moment with matrix-vector multiplication:
$\langle \Phi \mathbf{a} \rangle_{\Delta v} = \langle \Phi \rangle_{\Delta v} \mathbf{a}$. -/
theorem velMoment_mulVec_eq_velMomentMat_mulVec (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (a : Fin r → ℝ) :
    velMoment G (Φ *ᵥ a) = (velMomentMat G Φ) *ᵥ a := by
  ext p
  simp only [velMoment_apply, Matrix.mulVec, dotProduct, velMomentMat_apply]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- Weighted phase-space inner product $\langle \mathbf{z}, \mathbf{z}' \rangle_{\Delta x\Delta v}
= \Delta x\,\Delta v\,\mathbf{z}^{\mathsf{T}} \mathbf{z}'$. -/
noncomputable def xvInner (G : PhaseSpaceGrid) (z z' : Fin G.nx × Fin G.nv → ℝ) : ℝ :=
  (G.dx * G.dv) * dotProduct z z'
/-- Function-level definitional formula for `xvInner`. -/
theorem xvInner_def (G : PhaseSpaceGrid) :
    xvInner G = fun z z' : Fin G.nx × Fin G.nv → ℝ ↦ (G.dx * G.dv) * dotProduct z z' := rfl
/-- Evaluation formula for `xvInner`. -/
@[simp, grind =] theorem xvInner_apply (G : PhaseSpaceGrid) (z z' : Fin G.nx × Fin G.nv → ℝ) :
    xvInner G z z' = (G.dx * G.dv) * dotProduct z z' := rfl

/-- Squared weighted phase-space norm $\|\mathbf{z}\|_{\Delta x\Delta v}^2 =
\langle \mathbf{z}, \mathbf{z} \rangle_{\Delta x\Delta v}$. -/
noncomputable def xvNormSq (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ) : ℝ :=
  xvInner G z z
/-- Function-level definitional formula for `xvNormSq`. -/
theorem xvNormSq_def (G : PhaseSpaceGrid) :
    xvNormSq G = fun z : Fin G.nx × Fin G.nv → ℝ ↦ xvInner G z z := rfl
/-- Evaluation formula for `xvNormSq`. -/
@[simp, grind =] theorem xvNormSq_apply (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ) :
    xvNormSq G z = (G.dx * G.dv) * dotProduct z z := rfl

/-- Weighted phase-space norm $\|\mathbf{z}\|_{\Delta x\Delta v} =
\sqrt{\langle \mathbf{z}, \mathbf{z} \rangle_{\Delta x\Delta v}}$. -/
noncomputable def xvNorm (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ) : ℝ :=
  Real.sqrt (xvNormSq G z)
/-- Function-level definitional formula for `xvNorm`. -/
theorem xvNorm_def (G : PhaseSpaceGrid) :
    xvNorm G = fun z : Fin G.nx × Fin G.nv → ℝ ↦ Real.sqrt (xvNormSq G z) := rfl
/-- Evaluation formula for `xvNorm`. -/
@[simp, grind =] theorem xvNorm_apply (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ) :
    xvNorm G z = Real.sqrt ((G.dx * G.dv) * dotProduct z z) := rfl

/-- Weighted spatial norm $\|\mathbf{u}\|_{\Delta x} = \sqrt{\Delta x\,\mathbf{u}^{\mathsf{T}}
\mathbf{u}}$. -/
noncomputable def xNorm (G : PhaseSpaceGrid) (u : Fin G.nx → ℝ) : ℝ :=
  Real.sqrt (G.dx * dotProduct u u)
/-- Function-level definitional formula for `xNorm`. -/
theorem xNorm_def (G : PhaseSpaceGrid) :
    xNorm G = fun u : Fin G.nx → ℝ ↦ Real.sqrt (G.dx * dotProduct u u) := rfl
/-- Evaluation formula for `xNorm`. -/
@[simp, grind =] theorem xNorm_apply (G : PhaseSpaceGrid) (u : Fin G.nx → ℝ) :
    xNorm G u = Real.sqrt (G.dx * dotProduct u u) := rfl

/-- Diagonal SPD weight matrix $(\Delta x\,\Delta v)\,I$ for the discrete phase-space inner
product. -/
noncomputable def xvWeightMatrix (G : PhaseSpaceGrid) :
    Matrix (Fin G.nx × Fin G.nv) (Fin G.nx × Fin G.nv) ℝ :=
  (G.dx * G.dv) • 1
/-- Definitional formula for `xvWeightMatrix`. -/
theorem xvWeightMatrix_def (G : PhaseSpaceGrid) :
    xvWeightMatrix G =
      (G.dx * G.dv) • (1 : Matrix (Fin G.nx × Fin G.nv) (Fin G.nx × Fin G.nv) ℝ) := rfl
/-- Entrywise evaluation formula for `xvWeightMatrix`. -/
@[simp, grind =] theorem xvWeightMatrix_apply (G : PhaseSpaceGrid)
    (pq pq' : Fin G.nx × Fin G.nv) :
    xvWeightMatrix G pq pq' = if pq = pq' then G.dx * G.dv else 0 := by
  simp [xvWeightMatrix_def, Matrix.one_apply]

/-- Diagonal SPD weight matrix $\Delta x\,I$ for the discrete spatial norm. -/
noncomputable def xWeightMatrix (G : PhaseSpaceGrid) : Matrix (Fin G.nx) (Fin G.nx) ℝ :=
  G.dx • 1
/-- Definitional formula for `xWeightMatrix`. -/
theorem xWeightMatrix_def (G : PhaseSpaceGrid) :
    xWeightMatrix G = G.dx • (1 : Matrix (Fin G.nx) (Fin G.nx) ℝ) := rfl
/-- Entrywise evaluation formula for `xWeightMatrix`. -/
@[simp, grind =] theorem xWeightMatrix_apply (G : PhaseSpaceGrid) (p p' : Fin G.nx) :
    xWeightMatrix G p p' = if p = p' then G.dx else 0 := by
  simp [xWeightMatrix_def, Matrix.one_apply]

/-- Positive definiteness of `xvWeightMatrix`. -/
theorem xvWeightMatrix_posDef (G : PhaseSpaceGrid) : (xvWeightMatrix G).PosDef := by
  rw [xvWeightMatrix_def]
  exact Matrix.PosDef.one.smul (mul_pos G.dx_pos G.dv_pos)

/-- Positive definiteness of `xWeightMatrix`. -/
theorem xWeightMatrix_posDef (G : PhaseSpaceGrid) : (xWeightMatrix G).PosDef := by
  rw [xWeightMatrix_def]
  exact Matrix.PosDef.one.smul G.dx_pos

/-- Identification of `xvInner` with `Matrix.qInner (xvWeightMatrix G)`. -/
theorem xvInner_eq_qInner (G : PhaseSpaceGrid) (z z' : Fin G.nx × Fin G.nv → ℝ) :
    xvInner G z z' = Matrix.qInner (xvWeightMatrix G) z z' := by
  rw [xvInner_apply, Matrix.qInner_def, xvWeightMatrix_def, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-- Identification of `xvNormSq` with `Matrix.qNormSq (xvWeightMatrix G)`. -/
theorem xvNormSq_eq_qNormSq (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ) :
    xvNormSq G z = Matrix.qNormSq (xvWeightMatrix G) z := by
  rw [Matrix.qNormSq_def, ← xvInner_eq_qInner, xvNormSq_def]

/-- Identification of `xvNorm` with `Matrix.qNorm (xvWeightMatrix G)`. -/
theorem xvNorm_eq_qNorm (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ) :
    xvNorm G z = Matrix.qNorm (xvWeightMatrix G) z := by
  rw [Matrix.qNorm_def, ← xvNormSq_eq_qNormSq, xvNorm_def]

/-- Identification of `xNorm` with `Matrix.qNorm (xWeightMatrix G)`. -/
theorem xNorm_eq_qNorm (G : PhaseSpaceGrid) (u : Fin G.nx → ℝ) :
    xNorm G u = Matrix.qNorm (xWeightMatrix G) u := by
  rw [xNorm_apply, Matrix.qNorm_def, Matrix.qNormSq_def, Matrix.qInner_def, xWeightMatrix_def,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-- Cellwise product $(\mathbf{z}\,\mathbf{u})_{p,q} = z_{p,q}\,u_p$ of a phase-space grid
function $\mathbf{z}$ and a spatial vector $\mathbf{u}$. -/
def cellMul {nx nv : ℕ} (z : Fin nx × Fin nv → ℝ) (u : Fin nx → ℝ)
    (pq : Fin nx × Fin nv) : ℝ := z pq * u pq.1
/-- Function-level definitional formula for `cellMul`. -/
theorem cellMul_def {nx nv : ℕ} (z : Fin nx × Fin nv → ℝ) (u : Fin nx → ℝ) :
    cellMul z u = fun pq : Fin nx × Fin nv ↦ z pq * u pq.1 := rfl
/-- Pointwise evaluation formula for `cellMul`. -/
@[simp, grind =] theorem cellMul_apply {nx nv : ℕ} (z : Fin nx × Fin nv → ℝ) (u : Fin nx → ℝ)
    (pq : Fin nx × Fin nv) : cellMul z u pq = z pq * u pq.1 := rfl

end DiscreteMomentsAndInnerProducts

/-! ### 3. Periodic Discrete Fourier Poisson Solver -/

section DiscretePoisson

/-- Centered discrete Fourier wave number on `ZMod nx`, equal to `0` at the zero mode and at
the Nyquist frequency `2 * k.val = nx`, positive `k.val` in the lower half, and `k.val - nx` in the
upper half. -/
def centeredWaveNumber (nx : ℕ) (k : ZMod nx) : ℝ :=
  if k.val = 0 ∨ 2 * k.val = nx then 0
  else if 2 * k.val < nx then (k.val : ℝ)
  else (k.val : ℝ) - (nx : ℝ)
/-- Function-level definitional formula for `centeredWaveNumber`. -/
theorem centeredWaveNumber_def (nx : ℕ) :
    centeredWaveNumber nx = fun k : ZMod nx ↦
      if k.val = 0 ∨ 2 * k.val = nx then 0
      else if 2 * k.val < nx then (k.val : ℝ)
      else (k.val : ℝ) - (nx : ℝ) := rfl
/-- Pointwise evaluation formula for `centeredWaveNumber`. -/
@[simp, grind =] theorem centeredWaveNumber_apply (nx : ℕ) (k : ZMod nx) :
    centeredWaveNumber nx k =
      if k.val = 0 ∨ 2 * k.val = nx then 0
      else if 2 * k.val < nx then (k.val : ℝ)
      else (k.val : ℝ) - (nx : ℝ) := rfl

/-- The centered wave number vanishes at the zero frequency. -/
theorem centeredWaveNumber_zero (nx : ℕ) : centeredWaveNumber nx 0 = 0 := by
  simp [centeredWaveNumber_apply]

/-- Oddness (Hermitian antisymmetry) of `centeredWaveNumber` under frequency negation
`k ↦ -k` when `[NeZero nx]`. -/
theorem centeredWaveNumber_neg (nx : ℕ) [NeZero nx] (k : ZMod nx) :
    centeredWaveNumber nx (-k) = -centeredWaveNumber nx k := by
  rw [centeredWaveNumber_apply, centeredWaveNumber_apply, ZMod.neg_val]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · have hkval_pos : 0 < k.val := ZMod.val_pos.mpr hk0
    have hkval_lt : k.val < nx := ZMod.val_lt k
    have hkne0 : k.val ≠ 0 := hkval_pos.ne'
    have hneg_ne0 : nx - k.val ≠ 0 := Nat.sub_ne_zero_of_lt hkval_lt
    simp only [hk0, ↓reduceIte, hkne0, hneg_ne0, false_or]
    by_cases hnyq : 2 * k.val = nx
    · have hnyq' : 2 * (nx - k.val) = nx := by omega
      simp [hnyq, hnyq']
    · have hnyq' : 2 * (nx - k.val) ≠ nx := by omega
      simp only [hnyq, hnyq', ↓reduceIte]
      split_ifs with hlt1 hlt2
      · omega
      · rw [Nat.cast_sub hkval_lt.le]
        ring
      · rw [Nat.cast_sub hkval_lt.le]
        ring
      · omega

/-- Complex Fourier multiplier $-i (x_{\max} - x_{\min}) / (2\pi k)$ for the periodic Poisson
solver, defaulting to `0` at the zero and Nyquist modes via real division by `0`. -/
noncomputable def discretePoissonMult (G : PhaseSpaceGrid) (k : ZMod G.nx) : ℂ :=
  -Complex.I * ((G.xmax - G.xmin : ℝ) : ℂ) /
    ((2 * Real.pi * centeredWaveNumber G.nx k : ℝ) : ℂ)
/-- Function-level definitional formula for `discretePoissonMult`. -/
theorem discretePoissonMult_def (G : PhaseSpaceGrid) :
    discretePoissonMult G = fun k : ZMod G.nx ↦
      -Complex.I * ((G.xmax - G.xmin : ℝ) : ℂ) /
        ((2 * Real.pi * centeredWaveNumber G.nx k : ℝ) : ℂ) := rfl
/-- Pointwise evaluation formula for `discretePoissonMult`. -/
@[simp, grind =] theorem discretePoissonMult_apply (G : PhaseSpaceGrid) (k : ZMod G.nx) :
    discretePoissonMult G k =
      -Complex.I * ((G.xmax - G.xmin : ℝ) : ℂ) /
        ((2 * Real.pi * centeredWaveNumber G.nx k : ℝ) : ℂ) := rfl

/-- The Poisson multiplier vanishes at the zero frequency. -/
theorem discretePoissonMult_zero (G : PhaseSpaceGrid) :
    discretePoissonMult G 0 = 0 := by
  simp [discretePoissonMult_apply]

/-- Hermitian conjugate symmetry of `discretePoissonMult`:
$m(-k) = \overline{m(k)}$. -/
theorem discretePoissonMult_neg (G : PhaseSpaceGrid) (k : ZMod G.nx) :
    discretePoissonMult G (-k) = star (discretePoissonMult G k) := by
  rw [discretePoissonMult_apply, discretePoissonMult_apply, centeredWaveNumber_neg]
  simp only [Complex.star_def, map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
    mul_neg, neg_neg, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

/-- Complex inverse DFT output of the periodic Fourier Poisson operator before taking the real
part. -/
noncomputable def discretePoissonAux (G : PhaseSpaceGrid) (q : Fin G.nx → ℝ) : ZMod G.nx → ℂ :=
  ZMod.dft.symm fun k ↦
    discretePoissonMult G k *
      ZMod.dft (fun j : ZMod G.nx ↦ (q ⟨j.val, ZMod.val_lt j⟩ : ℂ)) k
/-- Definitional formula for `discretePoissonAux`. -/
theorem discretePoissonAux_def (G : PhaseSpaceGrid) (q : Fin G.nx → ℝ) :
    discretePoissonAux G q =
      ZMod.dft.symm fun k ↦
        discretePoissonMult G k *
          ZMod.dft (fun j : ZMod G.nx ↦ (q ⟨j.val, ZMod.val_lt j⟩ : ℂ)) k := rfl
/-- Pointwise evaluation formula for `discretePoissonAux`. -/
theorem discretePoissonAux_apply (G : PhaseSpaceGrid) (q : Fin G.nx → ℝ) (j : ZMod G.nx) :
    discretePoissonAux G q j =
      ZMod.dft.symm (fun k ↦
        discretePoissonMult G k *
          ZMod.dft (fun m : ZMod G.nx ↦ (q ⟨m.val, ZMod.val_lt m⟩ : ℂ)) k) j := rfl

private lemma star_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj,
    Complex.star_def]

/-- For every real-valued spatial right-hand side `q`, the imaginary part of
`discretePoissonAux G q` vanishes identically on `ZMod G.nx`. -/
theorem im_invDFT_discretePoissonAux_eq_zero (G : PhaseSpaceGrid) (q : Fin G.nx → ℝ)
    (j : ZMod G.nx) : (discretePoissonAux G q j).im = 0 := by
  let f : ZMod G.nx → ℂ := fun m ↦ (q ⟨m.val, ZMod.val_lt m⟩ : ℂ)
  let F : ZMod G.nx → ℂ := fun k ↦ discretePoissonMult G k * 𝓕 f k
  have hf_conj : ∀ m : ZMod G.nx, star (f m) = f m := fun m ↦ Complex.conj_ofReal _
  have hdft_conj : ∀ k : ZMod G.nx, star (𝓕 f k) = 𝓕 f (-k) := by
    intro k
    simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul, star_stdAddChar, hf_conj,
      neg_neg, mul_neg]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_comm]
  have hF_conj : ∀ k : ZMod G.nx, star (F k) = F (-k) := by
    intro k
    simp only [F, star_mul, discretePoissonMult_neg, hdft_conj, mul_comm]
  have hconj_aux : star (discretePoissonAux G q j) = discretePoissonAux G q j := by
    rw [discretePoissonAux_apply]
    change star (𝓕⁻ F j) = 𝓕⁻ F j
    rw [ZMod.invDFT_apply, smul_eq_mul, star_mul, star_inv₀, star_natCast,
      mul_comm _ ((↑G.nx : ℂ)⁻¹), star_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg (ZMod G.nx)) _ _ fun k ↦ ?_
    simp only [Equiv.neg_apply, smul_eq_mul, star_mul, star_stdAddChar, hF_conj, mul_neg,
      mul_comm]
  exact Complex.conj_eq_iff_im.mp (by simpa only [Complex.star_def] using hconj_aux)

private lemma discretePoissonAux_add (G : PhaseSpaceGrid) (q₁ q₂ : Fin G.nx → ℝ) :
    discretePoissonAux G (q₁ + q₂) = discretePoissonAux G q₁ + discretePoissonAux G q₂ := by
  ext j
  have hdft :
      ZMod.dft (fun m : ZMod G.nx ↦ ((q₁ + q₂) ⟨m.val, ZMod.val_lt m⟩ : ℂ)) =
        ZMod.dft (fun m : ZMod G.nx ↦ (q₁ ⟨m.val, ZMod.val_lt m⟩ : ℂ)) +
          ZMod.dft (fun m : ZMod G.nx ↦ (q₂ ⟨m.val, ZMod.val_lt m⟩ : ℂ)) := by
    rw [← ZMod.dft.map_add]
    congr 1
    ext m
    simp
  rw [Pi.add_apply, discretePoissonAux_apply, discretePoissonAux_apply, discretePoissonAux_apply,
    hdft]
  have hsum :
      (fun k ↦
        discretePoissonMult G k *
          (ZMod.dft (fun m ↦ (q₁ ⟨m.val, ZMod.val_lt m⟩ : ℂ)) +
            ZMod.dft (fun m ↦ (q₂ ⟨m.val, ZMod.val_lt m⟩ : ℂ))) k) =
        (fun k ↦ discretePoissonMult G k * 𝓕 (fun m ↦ (q₁ ⟨m.val, ZMod.val_lt m⟩ : ℂ)) k) +
          (fun k ↦ discretePoissonMult G k * 𝓕 (fun m ↦ (q₂ ⟨m.val, ZMod.val_lt m⟩ : ℂ)) k) := by
    ext k
    simp only [Pi.add_apply, mul_add]
  rw [hsum, ZMod.dft.symm.map_add, Pi.add_apply]

private lemma discretePoissonAux_smul (G : PhaseSpaceGrid) (c : ℝ) (q : Fin G.nx → ℝ) :
    discretePoissonAux G (c • q) = (c : ℂ) • discretePoissonAux G q := by
  ext j
  have hdft :
      ZMod.dft (fun m : ZMod G.nx ↦ ((c • q) ⟨m.val, ZMod.val_lt m⟩ : ℂ)) =
        (c : ℂ) • ZMod.dft (fun m : ZMod G.nx ↦ (q ⟨m.val, ZMod.val_lt m⟩ : ℂ)) := by
    rw [← ZMod.dft.map_smul]
    congr 1
    ext m
    simp
  rw [Pi.smul_apply, discretePoissonAux_apply, discretePoissonAux_apply, hdft]
  have hmul :
      (fun k ↦
        discretePoissonMult G k *
          ((c : ℂ) • ZMod.dft (fun m ↦ (q ⟨m.val, ZMod.val_lt m⟩ : ℂ))) k) =
        (c : ℂ) •
          (fun k ↦ discretePoissonMult G k * 𝓕 (fun m ↦ (q ⟨m.val, ZMod.val_lt m⟩ : ℂ)) k) := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hmul, ZMod.dft.symm.map_smul, Pi.smul_apply]

/-- Discrete periodic Fourier Poisson solver $\mathcal{P} \colon \mathbb{R}^{N_x} \to
\mathbb{R}^{N_x}$ sending $\rho - \eta$ to the mean-zero electric field $E$, bundled as an
`ℝ`-linear map. -/
noncomputable def discretePoisson (G : PhaseSpaceGrid) :
    (Fin G.nx → ℝ) →ₗ[ℝ] (Fin G.nx → ℝ) where
  toFun q p := (discretePoissonAux G q (ZMod.finEquiv G.nx p)).re
  map_add' q₁ q₂ := by
    ext p
    simp [discretePoissonAux_add]
  map_smul' c q := by
    ext p
    simp [discretePoissonAux_smul]

/-- Definitional formula for `discretePoisson`. -/
theorem discretePoisson_def (G : PhaseSpaceGrid) (q : Fin G.nx → ℝ) :
    discretePoisson G q =
      fun p : Fin G.nx ↦ (discretePoissonAux G q (ZMod.finEquiv G.nx p)).re := rfl

/-- Pointwise evaluation formula for `discretePoisson`. -/
@[simp, grind =]
theorem discretePoisson_apply (G : PhaseSpaceGrid) (q : Fin G.nx → ℝ) (p : Fin G.nx) :
    discretePoisson G q p = (discretePoissonAux G q (ZMod.finEquiv G.nx p)).re := rfl

/-- The periodic Fourier Poisson output has zero spatial sum (zero mean mode). -/
theorem sum_discretePoisson_eq_zero (G : PhaseSpaceGrid) (q : Fin G.nx → ℝ) :
    ∑ p : Fin G.nx, discretePoisson G q p = 0 := by
  let F : ZMod G.nx → ℂ := fun k ↦
    discretePoissonMult G k * ZMod.dft (fun m : ZMod G.nx ↦ (q ⟨m.val, ZMod.val_lt m⟩ : ℂ)) k
  have hsum_c : ∑ p : Fin G.nx, discretePoissonAux G q (ZMod.finEquiv G.nx p) = 0 := by
    rw [Fintype.sum_equiv (ZMod.finEquiv G.nx).toEquiv
      (fun p ↦ discretePoissonAux G q (ZMod.finEquiv G.nx p)) (discretePoissonAux G q)
      fun _ ↦ rfl]
    rw [← ZMod.dft_apply_zero, discretePoissonAux_def]
    change 𝓕 (𝓕⁻ F) 0 = 0
    rw [ZMod.dft.apply_symm_apply]
    simp [F]
  have hre :
      ∑ p : Fin G.nx, discretePoisson G q p =
        (∑ p : Fin G.nx, discretePoissonAux G q (ZMod.finEquiv G.nx p)).re := by
    simp only [discretePoisson_apply, Complex.re_sum]
  rw [hre, hsum_c, Complex.zero_re]

/-- Constant spatial shifts lie in the kernel of `discretePoisson`. -/
@[simp]
theorem discretePoisson_const (G : PhaseSpaceGrid) (c : ℝ) :
    discretePoisson G (fun _ ↦ c) = 0 := by
  have hprod :
      (fun k : ZMod G.nx ↦
        discretePoissonMult G k * ZMod.dft (fun _ : ZMod G.nx ↦ (c : ℂ)) k) = 0 := by
    ext k
    by_cases hk : k = 0
    · subst hk
      simp
    · have hsum0 : ∑ j : ZMod G.nx, ZMod.stdAddChar (-(j * k)) = 0 := by
        have hprim := AddChar.sum_eq_zero_of_ne_one
          ((ZMod.isPrimitive_stdAddChar G.nx) (neg_ne_zero.mpr hk))
        simpa only [AddChar.mulShift_apply, neg_mul, mul_comm k] using hprim
      have hdft0 : ZMod.dft (fun _ : ZMod G.nx ↦ (c : ℂ)) k = 0 := by
        rw [ZMod.dft_apply]
        simp only [smul_eq_mul, ← Finset.sum_mul, hsum0, zero_mul]
      simp [hdft0]
  ext p
  rw [discretePoisson_apply, discretePoissonAux_apply, hprod, ZMod.dft.symm.map_zero,
    Pi.zero_apply, Complex.zero_re, Pi.zero_apply]

/-- Adding a spatial constant leaves `discretePoisson` unchanged. -/
theorem discretePoisson_add_const (G : PhaseSpaceGrid) (q : Fin G.nx → ℝ) (c : ℝ) :
    discretePoisson G (fun p ↦ q p + c) = discretePoisson G q := by
  have hq : (fun p ↦ q p + c) = q + fun _ ↦ c := rfl
  rw [hq, map_add, discretePoisson_const, add_zero]

end DiscretePoisson

/-! ### 4. Upwind Operator, Sampled Maxwellian, and KFVS Flux -/

section UpwindAndKFVS

/-- Positive part $v^+ = \max(v, 0)$. -/
noncomputable def vPos (v : ℝ) : ℝ := max v 0
/-- Function-level definitional formula for `vPos`. -/
theorem vPos_def : vPos = fun v : ℝ ↦ max v 0 := rfl
/-- Evaluation formula for `vPos`. -/
@[simp, grind =] theorem vPos_apply (v : ℝ) : vPos v = max v 0 := rfl

/-- Negative part $v^- = \max(-v, 0)$. -/
noncomputable def vNeg (v : ℝ) : ℝ := max (-v) 0
/-- Function-level definitional formula for `vNeg`. -/
theorem vNeg_def : vNeg = fun v : ℝ ↦ max (-v) 0 := rfl
/-- Evaluation formula for `vNeg`. -/
@[simp, grind =] theorem vNeg_apply (v : ℝ) : vNeg v = max (-v) 0 := rfl

/-- Nonnegativity of `vPos`. -/
theorem vPos_nonneg (v : ℝ) : 0 ≤ vPos v := le_max_right v 0
/-- Nonnegativity of `vNeg`. -/
theorem vNeg_nonneg (v : ℝ) : 0 ≤ vNeg v := le_max_right (-v) 0

/-- Splitting identity $v^+ - v^- = v$. -/
theorem vPos_sub_vNeg (v : ℝ) : vPos v - vNeg v = v := by
  rcases le_total v 0 with hv | hv <;> simp [vPos_apply, vNeg_apply, hv]

/-- First-order periodic upwind discretization $A$ of $v\,\partial_x$, built from three additive
stencil terms so it remains valid for all $N_x \ge 1$ including $N_x \in \{1, 2\}$. -/
noncomputable def upwindMatrix (G : PhaseSpaceGrid) :
    Matrix (Fin G.nx × Fin G.nv) (Fin G.nx × Fin G.nv) ℝ :=
  Matrix.of fun (p, q) pq' ↦
    (if pq' = (p, q) then (vPos (G.vNode q) + vNeg (G.vNode q)) / G.dx else 0) +
    (if pq' = (p - 1, q) then -(vPos (G.vNode q) / G.dx) else 0) +
    (if pq' = (p + 1, q) then -(vNeg (G.vNode q) / G.dx) else 0)
/-- Definitional formula for `upwindMatrix`. -/
theorem upwindMatrix_def (G : PhaseSpaceGrid) :
    upwindMatrix G =
      Matrix.of fun (p, q) pq' ↦
        (if pq' = (p, q) then (vPos (G.vNode q) + vNeg (G.vNode q)) / G.dx else 0) +
        (if pq' = (p - 1, q) then -(vPos (G.vNode q) / G.dx) else 0) +
        (if pq' = (p + 1, q) then -(vNeg (G.vNode q) / G.dx) else 0) := rfl
/-- Entrywise evaluation formula for `upwindMatrix`. -/
@[simp, grind =] theorem upwindMatrix_apply (G : PhaseSpaceGrid) (p : Fin G.nx) (q : Fin G.nv)
    (pq' : Fin G.nx × Fin G.nv) :
    upwindMatrix G (p, q) pq' =
      (if pq' = (p, q) then (vPos (G.vNode q) + vNeg (G.vNode q)) / G.dx else 0) +
      (if pq' = (p - 1, q) then -(vPos (G.vNode q) / G.dx) else 0) +
      (if pq' = (p + 1, q) then -(vNeg (G.vNode q) / G.dx) else 0) := rfl

/-- Action formula for the upwind matrix $A$:
$(A\mathbf{z})_{p,q} = (v_q^+(z_{p,q} - z_{p-1,q}) - v_q^-(z_{p+1,q} - z_{p,q}))/\Delta x$. -/
theorem upwindMatrix_mulVec_apply (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) (q : Fin G.nv) :
    (upwindMatrix G *ᵥ z) (p, q) =
      (vPos (G.vNode q) * (z (p, q) - z (p - 1, q)) -
        vNeg (G.vNode q) * (z (p + 1, q) - z (p, q))) / G.dx := by
  simp only [Matrix.mulVec, dotProduct, upwindMatrix_apply, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Action formula for the transposed upwind matrix $A^{\mathsf{T}}$ (approximating
$-v\,\partial_x$):
$(A^{\mathsf{T}}\mathbf{z})_{p,q} =
(v_q^-(z_{p,q} - z_{p-1,q}) - v_q^+(z_{p+1,q} - z_{p,q}))/\Delta x$. -/
theorem transpose_upwindMatrix_mulVec_apply (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) (q : Fin G.nv) :
    ((upwindMatrix G)ᵀ *ᵥ z) (p, q) =
      (vNeg (G.vNode q) * (z (p, q) - z (p - 1, q)) -
        vPos (G.vNode q) * (z (p + 1, q) - z (p, q))) / G.dx := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hterm : ∀ pq' : Fin G.nx × Fin G.nv,
      upwindMatrix G pq' (p, q) * z pq' =
        (if pq' = (p, q) then ((vPos (G.vNode q) + vNeg (G.vNode q)) / G.dx) * z (p, q)
          else 0) +
        (if pq' = (p + 1, q) then (-(vPos (G.vNode q) / G.dx)) * z (p + 1, q) else 0) +
        (if pq' = (p - 1, q) then (-(vNeg (G.vNode q) / G.dx)) * z (p - 1, q) else 0) := by
    rintro ⟨p', q'⟩
    have heq0 : ((p, q) = (p', q')) ↔ ((p', q') = (p, q)) := eq_comm
    have heq1 : ((p, q) = (p' - 1, q')) ↔ ((p', q') = (p + 1, q)) := by
      simp only [Prod.mk.injEq]
      exact and_congr
        ⟨fun h ↦ by rw [h, sub_add_cancel], fun h ↦ by rw [h, add_sub_cancel_right]⟩ eq_comm
    have heq2 : ((p, q) = (p' + 1, q')) ↔ ((p', q') = (p - 1, q)) := by
      simp only [Prod.mk.injEq]
      exact and_congr
        ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩ eq_comm
    simp only [upwindMatrix_apply, heq0, heq1, heq2, add_mul, ite_mul, zero_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> split_ifs with h <;>
      first | rfl | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl)
  rw [Finset.sum_congr rfl fun pq' _ ↦ hterm pq']
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Spatial periodicity conservation of the upwind operator at each fixed velocity level `q`. -/
theorem sum_x_upwindMatrix_mulVec_eq_zero (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ)
    (q : Fin G.nv) : ∑ p : Fin G.nx, (upwindMatrix G *ᵥ z) (p, q) = 0 := by
  simp only [upwindMatrix_mulVec_apply, ← Finset.sum_div]
  have hsum :
      ∑ p : Fin G.nx,
          (vPos (G.vNode q) * (z (p, q) - z (p - 1, q)) -
            vNeg (G.vNode q) * (z (p + 1, q) - z (p, q))) = 0 := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsub : ∑ p : Fin G.nx, z (p - 1, q) = ∑ p : Fin G.nx, z (p, q) :=
      Fintype.sum_equiv (Equiv.subRight (1 : Fin G.nx)) _ _ fun _ ↦ rfl
    have hadd : ∑ p : Fin G.nx, z (p + 1, q) = ∑ p : Fin G.nx, z (p, q) :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin G.nx)) _ _ fun _ ↦ rfl
    rw [hsub, hadd]
    ring
  rw [hsum, zero_div]

/-- Total phase-space conservation $\sum_{p,q} (A\mathbf{z})_{p,q} = 0$. -/
theorem sum_upwindMatrix_mulVec_eq_zero (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ) :
    ∑ pq : Fin G.nx × Fin G.nv, (upwindMatrix G *ᵥ z) pq = 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [sum_x_upwindMatrix_mulVec_eq_zero]

/-- Discrete macroscopic mass conservation $\sum_p (\langle A\mathbf{z} \rangle_{\Delta v})_p = 0$
for every phase-space grid function $\mathbf{z}$. -/
theorem sum_velMoment_upwindMatrix_mulVec_eq_zero (G : PhaseSpaceGrid)
    (z : Fin G.nx × Fin G.nv → ℝ) :
    ∑ p : Fin G.nx, velMoment G (upwindMatrix G *ᵥ z) p = 0 := by
  simp only [velMoment_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [sum_x_upwindMatrix_mulVec_eq_zero]

/-- Sampled Maxwellian $M_{p,q} = \frac{\rho_p}{\sqrt{2\pi}} \exp(-(v_q - E_p)^2 / 2)$ on the
phase-space grid. -/
noncomputable def sampledMaxwellian (G : PhaseSpaceGrid) (ρ E : Fin G.nx → ℝ)
    (pq : Fin G.nx × Fin G.nv) : ℝ :=
  (ρ pq.1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((G.vNode pq.2 - E pq.1) ^ 2) / 2)
/-- Function-level definitional formula for `sampledMaxwellian`. -/
theorem sampledMaxwellian_def (G : PhaseSpaceGrid) (ρ E : Fin G.nx → ℝ) :
    sampledMaxwellian G ρ E = fun pq : Fin G.nx × Fin G.nv ↦
      (ρ pq.1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((G.vNode pq.2 - E pq.1) ^ 2) / 2) := rfl
/-- Pointwise evaluation formula for `sampledMaxwellian`. -/
@[simp, grind =] theorem sampledMaxwellian_apply (G : PhaseSpaceGrid) (ρ E : Fin G.nx → ℝ)
    (pq : Fin G.nx × Fin G.nv) :
    sampledMaxwellian G ρ E pq =
      (ρ pq.1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((G.vNode pq.2 - E pq.1) ^ 2) / 2) := rfl

/-- Strict positivity of `sampledMaxwellian` whenever the local density is positive. -/
theorem sampledMaxwellian_pos (G : PhaseSpaceGrid) {ρ : Fin G.nx → ℝ} (E : Fin G.nx → ℝ)
    {pq : Fin G.nx × Fin G.nv} (hρ : 0 < ρ pq.1) : 0 < sampledMaxwellian G ρ E pq := by
  rw [sampledMaxwellian_apply]
  exact mul_pos (div_pos hρ (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos))) (Real.exp_pos _)

/-- First-order kinetic flux-vector-splitting (KFVS) interface flux
$F_{p+1/2} = \Delta v \sum_q (v_q^+ M_{p,q} - v_q^- M_{p+1,q})$. -/
noncomputable def kfvsFlux (G : PhaseSpaceGrid) (M : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) : ℝ :=
  G.dv * ∑ q : Fin G.nv, (vPos (G.vNode q) * M (p, q) - vNeg (G.vNode q) * M (p + 1, q))
/-- Function-level definitional formula for `kfvsFlux`. -/
theorem kfvsFlux_def (G : PhaseSpaceGrid) (M : Fin G.nx × Fin G.nv → ℝ) :
    kfvsFlux G M = fun p : Fin G.nx ↦
      G.dv * ∑ q : Fin G.nv, (vPos (G.vNode q) * M (p, q) - vNeg (G.vNode q) * M (p + 1, q)) :=
  rfl
/-- Pointwise evaluation formula for `kfvsFlux`. -/
@[simp, grind =] theorem kfvsFlux_apply (G : PhaseSpaceGrid) (M : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) :
    kfvsFlux G M p =
      G.dv * ∑ q : Fin G.nv, (vPos (G.vNode q) * M (p, q) - vNeg (G.vNode q) * M (p + 1, q)) :=
  rfl

/-- Flux-difference identity for the velocity moment of the upwind operator:
$(\langle A\mathbf{M} \rangle_{\Delta v})_p = (F_{p+1/2} - F_{p-1/2}) / \Delta x$. -/
theorem velMoment_upwindMatrix_eq_kfvsFlux_diff (G : PhaseSpaceGrid)
    (M : Fin G.nx × Fin G.nv → ℝ) (p : Fin G.nx) :
    velMoment G (upwindMatrix G *ᵥ M) p = (kfvsFlux G M p - kfvsFlux G M (p - 1)) / G.dx := by
  simp only [velMoment_apply, upwindMatrix_mulVec_apply, kfvsFlux_apply, sub_add_cancel]
  rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_div, mul_div_assoc]
  congr 2
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

end UpwindAndKFVS

/-! ### 5. Discrete Fokker--Planck Flux-Difference Operator -/

section FokkerPlanckFlux

/-- Geometric-mean discrete Fokker--Planck interface flux at velocity interface `i : ℕ` (between
cells `i - 1` and `i` when `1 ≤ i < G.nv`, and `0` at no-flux boundaries `i = 0` or
`i ≥ G.nv`). -/
noncomputable def fpInterfaceFlux (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i < G.nv then
    Real.sqrt (M (p, ⟨i - 1, by omega⟩) * M (p, ⟨i, h.2⟩)) *
      (z (p, ⟨i, h.2⟩) / M (p, ⟨i, h.2⟩) - z (p, ⟨i - 1, by omega⟩) / M (p, ⟨i - 1, by omega⟩))
  else 0

/-- Function-level definitional formula for `fpInterfaceFlux`. -/
theorem fpInterfaceFlux_def (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) :
    fpInterfaceFlux G M z p = fun i : ℕ ↦
      if h : 1 ≤ i ∧ i < G.nv then
        Real.sqrt (M (p, ⟨i - 1, by omega⟩) * M (p, ⟨i, h.2⟩)) *
          (z (p, ⟨i, h.2⟩) / M (p, ⟨i, h.2⟩) -
            z (p, ⟨i - 1, by omega⟩) / M (p, ⟨i - 1, by omega⟩))
      else 0 := rfl

/-- Pointwise evaluation formula for `fpInterfaceFlux`. -/
theorem fpInterfaceFlux_apply (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) (i : ℕ) :
    fpInterfaceFlux G M z p i =
      if h : 1 ≤ i ∧ i < G.nv then
        Real.sqrt (M (p, ⟨i - 1, by omega⟩) * M (p, ⟨i, h.2⟩)) *
          (z (p, ⟨i, h.2⟩) / M (p, ⟨i, h.2⟩) -
            z (p, ⟨i - 1, by omega⟩) / M (p, ⟨i - 1, by omega⟩))
      else 0 := rfl

/-- No-flux condition at the lower velocity boundary `i = 0`. -/
@[simp]
theorem fpInterfaceFlux_zero (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) : fpInterfaceFlux G M z p 0 = 0 := by
  simp [fpInterfaceFlux_apply]

/-- No-flux condition at or above the upper velocity boundary `G.nv ≤ i`. -/
@[simp]
theorem fpInterfaceFlux_of_le (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) {i : ℕ} (hi : G.nv ≤ i) : fpInterfaceFlux G M z p i = 0 := by
  have hnot : ¬(1 ≤ i ∧ i < G.nv) := by omega
  simp only [fpInterfaceFlux_apply, hnot, ↓reduceDIte]

/-- No-flux condition at the upper velocity boundary `i = G.nv`. -/
theorem fpInterfaceFlux_nv (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) : fpInterfaceFlux G M z p G.nv = 0 :=
  fpInterfaceFlux_of_le G M z p le_rfl

/-- Interior evaluation formula for `fpInterfaceFlux` when `1 ≤ i < G.nv`. -/
theorem fpInterfaceFlux_of_mem (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) {i : ℕ} (hi0 : 1 ≤ i) (hi1 : i < G.nv) :
    fpInterfaceFlux G M z p i =
      Real.sqrt (M (p, ⟨i - 1, by omega⟩) * M (p, ⟨i, hi1⟩)) *
        (z (p, ⟨i, hi1⟩) / M (p, ⟨i, hi1⟩) -
          z (p, ⟨i - 1, by omega⟩) / M (p, ⟨i - 1, by omega⟩)) := by
  rw [fpInterfaceFlux_apply]
  split_ifs with h
  · rfl
  · exact absurd ⟨hi0, hi1⟩ h

/-- The Fokker--Planck interface flux vanishes on `z = M` even without positivity hypotheses on
`M`. -/
theorem fpInterfaceFlux_self_eq_zero (G : PhaseSpaceGrid) (M : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) (i : ℕ) : fpInterfaceFlux G M M p i = 0 := by
  rw [fpInterfaceFlux_apply]
  split_ifs with h
  · set a := M (p, ⟨i - 1, by omega⟩)
    set b := M (p, ⟨i, h.2⟩)
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · simp [div_self ha, div_self hb]
  · rfl

/-- Conservative discrete Fokker--Planck flux-difference operator $(L[\mathbf{E}]\mathbf{z})_{p,q}
= (J_{p,q+1/2} - J_{p,q-1/2}) / \Delta v^2$ with geometric-mean interface Maxwellian and no-flux
velocity boundaries. -/
noncomputable def fpFluxDiff (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (pq : Fin G.nx × Fin G.nv) : ℝ :=
  (fpInterfaceFlux G M z pq.1 (pq.2.val + 1) - fpInterfaceFlux G M z pq.1 pq.2.val) / G.dv ^ 2

/-- Function-level definitional formula for `fpFluxDiff`. -/
theorem fpFluxDiff_def (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ) :
    fpFluxDiff G M z = fun pq : Fin G.nx × Fin G.nv ↦
      (fpInterfaceFlux G M z pq.1 (pq.2.val + 1) - fpInterfaceFlux G M z pq.1 pq.2.val) /
        G.dv ^ 2 := rfl

/-- Pointwise evaluation formula for `fpFluxDiff`. -/
@[simp, grind =]
theorem fpFluxDiff_apply (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (pq : Fin G.nx × Fin G.nv) :
    fpFluxDiff G M z pq =
      (fpInterfaceFlux G M z pq.1 (pq.2.val + 1) - fpInterfaceFlux G M z pq.1 pq.2.val) /
        G.dv ^ 2 := rfl

/-- Interior three-point flux-difference stencil for `fpFluxDiff` when
`1 ≤ q.val` and `q.val + 1 < G.nv`. -/
theorem fpFluxDiff_interior (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) {q : Fin G.nv} (hq0 : 1 ≤ q.val) (hq1 : q.val + 1 < G.nv) :
    fpFluxDiff G M z (p, q) =
      (Real.sqrt (M (p, q) * M (p, ⟨q.val + 1, hq1⟩)) *
          (z (p, ⟨q.val + 1, hq1⟩) / M (p, ⟨q.val + 1, hq1⟩) - z (p, q) / M (p, q)) -
        Real.sqrt (M (p, ⟨q.val - 1, by omega⟩) * M (p, q)) *
          (z (p, q) / M (p, q) -
            z (p, ⟨q.val - 1, by omega⟩) / M (p, ⟨q.val - 1, by omega⟩))) / G.dv ^ 2 := by
  have hplus : fpInterfaceFlux G M z p (q.val + 1) =
      Real.sqrt (M (p, q) * M (p, ⟨q.val + 1, hq1⟩)) *
        (z (p, ⟨q.val + 1, hq1⟩) / M (p, ⟨q.val + 1, hq1⟩) - z (p, q) / M (p, q)) := by
    rw [fpInterfaceFlux_of_mem G M z p (by omega) hq1]
    simp only [Nat.add_sub_cancel, Fin.eta]
  have hcur : fpInterfaceFlux G M z p q.val =
      Real.sqrt (M (p, ⟨q.val - 1, by omega⟩) * M (p, q)) *
        (z (p, q) / M (p, q) -
          z (p, ⟨q.val - 1, by omega⟩) / M (p, ⟨q.val - 1, by omega⟩)) :=
    fpInterfaceFlux_of_mem G M z p hq0 q.isLt
  rw [fpFluxDiff_apply, hplus, hcur]

/-- Boundary expression for `fpFluxDiff` at the first velocity cell `q.val = 0` (general for
all $N_v \ge 1$). -/
theorem fpFluxDiff_zero (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) {q : Fin G.nv} (hq0 : q.val = 0) :
    fpFluxDiff G M z (p, q) = fpInterfaceFlux G M z p 1 / G.dv ^ 2 := by
  rw [fpFluxDiff_apply, hq0, zero_add, fpInterfaceFlux_zero, sub_zero]

/-- Explicit boundary expression for `fpFluxDiff` at `q.val = 0` when $N_v > 1$. -/
theorem fpFluxDiff_zero_of_one_lt (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) {q : Fin G.nv} (hq0 : q.val = 0) (hq1 : 1 < G.nv) :
    fpFluxDiff G M z (p, q) =
      (Real.sqrt (M (p, q) * M (p, ⟨1, hq1⟩)) *
        (z (p, ⟨1, hq1⟩) / M (p, ⟨1, hq1⟩) - z (p, q) / M (p, q))) / G.dv ^ 2 := by
  rw [fpFluxDiff_zero G M z p hq0, fpInterfaceFlux_of_mem G M z p le_rfl hq1]
  have hqeq : (⟨0, G.hnv_pos⟩ : Fin G.nv) = q := Fin.ext hq0.symm
  simp only [Nat.sub_self, hqeq]

/-- Boundary expression for `fpFluxDiff` at the last velocity cell `q.val + 1 = G.nv` (general
for all $N_v \ge 1$). -/
theorem fpFluxDiff_last (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) {q : Fin G.nv} (hq1 : q.val + 1 = G.nv) :
    fpFluxDiff G M z (p, q) = -(fpInterfaceFlux G M z p q.val) / G.dv ^ 2 := by
  rw [fpFluxDiff_apply, hq1, fpInterfaceFlux_nv, zero_sub]

/-- Explicit boundary expression for `fpFluxDiff` at `q.val + 1 = G.nv` when `1 ≤ q.val`. -/
theorem fpFluxDiff_last_of_one_le (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) {q : Fin G.nv} (hq0 : 1 ≤ q.val) (hq1 : q.val + 1 = G.nv) :
    fpFluxDiff G M z (p, q) =
      -(Real.sqrt (M (p, ⟨q.val - 1, by omega⟩) * M (p, q)) *
        (z (p, q) / M (p, q) -
          z (p, ⟨q.val - 1, by omega⟩) / M (p, ⟨q.val - 1, by omega⟩))) / G.dv ^ 2 := by
  rw [fpFluxDiff_last G M z p hq1, fpInterfaceFlux_of_mem G M z p hq0 q.isLt]

/-- Equilibrium annihilation: `fpFluxDiff G M M = 0`. -/
theorem fpFluxDiff_self_eq_zero (G : PhaseSpaceGrid) (M : Fin G.nx × Fin G.nv → ℝ) :
    fpFluxDiff G M M = 0 := by
  ext ⟨p, q⟩
  simp [fpFluxDiff_apply, fpInterfaceFlux_self_eq_zero]

/-- Telescoping conservation of the discrete Fokker--Planck operator:
$\langle L[\mathbf{E}]\mathbf{z} \rangle_{\Delta v} = 0$. -/
theorem velMoment_fpFluxDiff_eq_zero (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) : velMoment G (fpFluxDiff G M z) p = 0 := by
  rw [velMoment_apply]
  simp only [fpFluxDiff_apply, ← Finset.sum_div]
  have htele :
      ∑ q : Fin G.nv,
          (fpInterfaceFlux G M z p (q.val + 1) - fpInterfaceFlux G M z p q.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ fpInterfaceFlux G M z p (i + 1) -
      fpInterfaceFlux G M z p i) G.nv, Finset.sum_range_sub (fpInterfaceFlux G M z p) G.nv]
    simp
  rw [htele, zero_div, mul_zero]

end FokkerPlanckFlux

end Papers.arxiv_2610_25569
