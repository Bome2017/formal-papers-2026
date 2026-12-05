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

public import PaperLib.NumericalAnalysis.ModelReduction.Supremizer
public import Papers.arxiv_2610_25569.ContinuousSetup
public import Papers.arxiv_2610_25569.SeparableCollision

/-!
# POD Basis Construction and Fully Discrete Micro-ROM Equations

Formalization of Section 4.3 of Shiheng Zhang and Jingwei Hu,
*A Reduced-Order Model for the High-Field Vlasov--Poisson--Fokker--Planck System Based on a
Micro--Macro Decomposition* (`main_final.tex`, `arXiv:2610.25569v1`).

## Main declarations (`namespace Papers.arxiv_2610_25569`)

- **Weighted snapshot correlation and POD basis**:
  `podWeightMatrix`, `podWeightMatrix_eq_smul_one`, `podWeightMatrix_posDef`,
  `podSnapshotMatrix`, `podCorrelationMatrix`, `podCorrelationMatrix_posSemidef`,
  `exists_podEigenSystem`, `podBasisGrid`, `IsDiscreteOrthonormal`,
  `isDiscreteOrthonormal_iff_xvInner`, `podBasisGrid_isOrthonormal`, `podProj`,
  `xvNormSq_sub_pythagorean`, `xvNorm_sub_podProj_le`,
  `xvNorm_sub_podProj_eq_sInf`, `sum_xvNormSq_snapshots_eq_sum_eigenvalues`,
  `sum_xvNormSq_snapshot_sub_podProj_eq_tail`,
  `sum_xvNormSq_snapshot_sub_podProj_le`.
- **Discrete reduced operators and fully discrete Micro-ROM**:
  `reducedAdvectionMatrix`, `velMoment_upwindMatrix_mulVec_basis`,
  `velMomentMat_upwindMatrix_apply`, `dRhoMaxwellianGrid`, `dEMaxwellianGrid`,
  `J1hGrid`, `J2hGrid`, `J3hGrid`, `J3hGrid_eq_velMoment_mulVec`,
  `IsDiscreteMicroRomMicroEq`, `IsDiscreteMicroRomMacroEq`,
  `IsDiscreteMicroRomStep`, `IsDiscreteMicroRomTrajectory`,
  `isDiscreteMicroRomTrajectory_field_eq`.
- **Domain-authentic POD witnesses**: `dipoleMode`, `dipoleMode_def`,
  `dipoleMode_apply`, `dipoleMode_normSq`, `dipoleMode_velMoment`,
  `exists_podEigenSystem_witness`, `podBasisGrid_paperTestGrid_witness`.

## Source correspondence

Coverage of `main_final.tex`:
- Section 4.3 (, lines 326–374):
  - Weighted POD snapshot matrix $S_g$, correlation eigensystem, orthonormal basis $\Phi$,
    orthogonal projector, and Eckart--Young optimality via `podWeightMatrix`,
    `podSnapshotMatrix`, `podCorrelationMatrix`, `exists_podEigenSystem`,
    `podBasisGrid`, `IsDiscreteOrthonormal`, `podBasisGrid_isOrthonormal`,
    `podProj`, `sum_xvNormSq_snapshot_sub_podProj_eq_tail`, and
    `sum_xvNormSq_snapshot_sub_podProj_le`.
  - , , and
     via `reducedAdvectionMatrix`,
    `dRhoMaxwellianGrid`, `dEMaxwellianGrid`, `J1hGrid`, `J2hGrid`,
    `J3hGrid`, `IsDiscreteMicroRomMicroEq`, `IsDiscreteMicroRomMacroEq`,
    `IsDiscreteMicroRomStep`, and `IsDiscreteMicroRomTrajectory`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25569

open scoped BigOperators InnerProductSpace Matrix
open Filter PaperLib

/-! ### 1. Weighted POD Basis, Orthonormality, and Snapshot Optimality -/

section PodBasis

variable (G : PhaseSpaceGrid)

/-- Flattened weighted inner-product matrix $\Delta x\,\Delta v\,I$ on `Fin (G.nx * G.nv)`. -/
noncomputable def podWeightMatrix : Matrix (Fin (G.nx * G.nv)) (Fin (G.nx * G.nv)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (xvWeightMatrix G)

/-- Definitional formula for `podWeightMatrix`. -/
theorem podWeightMatrix_def :
    podWeightMatrix G = Matrix.reindex finProdFinEquiv finProdFinEquiv (xvWeightMatrix G) := rfl

/-- Entrywise evaluation of `podWeightMatrix`. -/
@[simp, grind =] theorem podWeightMatrix_apply (k k' : Fin (G.nx * G.nv)) :
    podWeightMatrix G k k' =
      xvWeightMatrix G (finProdFinEquiv.symm k) (finProdFinEquiv.symm k') := rfl

/-- Scalar-multiple identity `podWeightMatrix G = (G.dx * G.dv) • 1`. -/
theorem podWeightMatrix_eq_smul_one : podWeightMatrix G =
    (G.dx * G.dv) • (1 : Matrix (Fin (G.nx * G.nv)) (Fin (G.nx * G.nv)) ℝ) := by
  ext k k'
  simp only [podWeightMatrix_apply, xvWeightMatrix_def, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, finProdFinEquiv.symm.injective.eq_iff]

/-- Positive definiteness of `podWeightMatrix`. -/
theorem podWeightMatrix_posDef : (podWeightMatrix G).PosDef := by
  rw [podWeightMatrix_eq_smul_one]; exact Matrix.PosDef.one.smul (mul_pos G.dx_pos G.dv_pos)

private lemma qInner_podWeightMatrix_eq_xvInner (z z' : Fin G.nx × Fin G.nv → ℝ) :
    Matrix.qInner (podWeightMatrix G) (fun k ↦ z (finProdFinEquiv.symm k))
        (fun k ↦ z' (finProdFinEquiv.symm k)) = xvInner G z z' := by
  rw [Matrix.qInner_def, podWeightMatrix_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct, xvInner_apply, dotProduct]
  congr 1; exact Equiv.sum_comp finProdFinEquiv.symm (fun pq ↦ z pq * z' pq)

private lemma qNormSq_podWeightMatrix_eq_xvNormSq (z : Fin G.nx × Fin G.nv → ℝ) :
    Matrix.qNormSq (podWeightMatrix G) (fun k ↦ z (finProdFinEquiv.symm k)) = xvNormSq G z := by
  rw [Matrix.qNormSq_def, qInner_podWeightMatrix_eq_xvInner, xvNormSq_def]

/-- Snapshot matrix $S_g \in \mathbb{R}^{(N_x N_v) \times (N_{\mathrm{train}}(N_T+1))}$. -/
def podSnapshotMatrix (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ) :
    Matrix (Fin (G.nx * G.nv)) (Fin (nTrain * (nT + 1))) ℝ :=
  Matrix.of fun k s ↦ g (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
    (finProdFinEquiv.symm k)

/-- Definitional formula for `podSnapshotMatrix`. -/
theorem podSnapshotMatrix_def (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ) :
    podSnapshotMatrix G nTrain nT g = Matrix.of fun k s ↦
      g (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 (finProdFinEquiv.symm k) := rfl

/-- Entrywise evaluation of `podSnapshotMatrix`. -/
@[simp, grind =] theorem podSnapshotMatrix_apply (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) (q : Fin G.nv) (j : Fin nTrain) (n : Fin (nT + 1)) :
    podSnapshotMatrix G nTrain nT g (finProdFinEquiv (p, q)) (finProdFinEquiv (j, n)) =
      g j n (p, q) := by
  rw [podSnapshotMatrix_def, Matrix.of_apply, finProdFinEquiv.symm_apply_apply,
    finProdFinEquiv.symm_apply_apply]

/-- Weighted snapshot correlation matrix $C_g = S_g^{\mathsf{T}} (\Delta x\,\Delta v\,I) S_g$. -/
noncomputable def podCorrelationMatrix (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ) :
    Matrix (Fin (nTrain * (nT + 1))) (Fin (nTrain * (nT + 1))) ℝ :=
  ReducedOrder.weightedCorrelationMatrix (podWeightMatrix G) (podSnapshotMatrix G nTrain nT g)

/-- Definitional formula for `podCorrelationMatrix`. -/
theorem podCorrelationMatrix_def (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ) :
    podCorrelationMatrix G nTrain nT g = ReducedOrder.weightedCorrelationMatrix
      (podWeightMatrix G) (podSnapshotMatrix G nTrain nT g) := rfl

/-- Entrywise evaluation of `podCorrelationMatrix` via `xvInner`. -/
@[simp, grind =] theorem podCorrelationMatrix_apply (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ)
    (j j' : Fin nTrain) (n n' : Fin (nT + 1)) :
    podCorrelationMatrix G nTrain nT g (finProdFinEquiv (j, n)) (finProdFinEquiv (j', n')) =
      xvInner G (g j n) (g j' n') := by
  rw [podCorrelationMatrix_def, ReducedOrder.weightedCorrelationMatrix_apply]
  have hcol : ∀ (j₀ : Fin nTrain) (n₀ : Fin (nT + 1)),
      (fun k ↦ podSnapshotMatrix G nTrain nT g k (finProdFinEquiv (j₀, n₀))) =
      fun k ↦ g j₀ n₀ (finProdFinEquiv.symm k) := fun j₀ n₀ ↦ by
    ext k; rw [podSnapshotMatrix_def, Matrix.of_apply, finProdFinEquiv.symm_apply_apply]
  rw [hcol j n, hcol j' n', qInner_podWeightMatrix_eq_xvInner]

/-- Positive semidefiniteness of `podCorrelationMatrix`. -/
theorem podCorrelationMatrix_posSemidef (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ) :
    (podCorrelationMatrix G nTrain nT g).PosSemidef :=
  ReducedOrder.posSemidef_weightedCorrelationMatrix (podWeightMatrix_posDef G).posSemidef _

/-- Existence of a sorted orthonormal eigensystem for `podCorrelationMatrix`. -/
theorem exists_podEigenSystem (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ) :
    ∃ (lam : Fin (nTrain * (nT + 1)) → ℝ)
      (v : Fin (nTrain * (nT + 1)) → Fin (nTrain * (nT + 1)) → ℝ),
      ReducedOrder.IsWeightedCorrelationEigenSystem (podWeightMatrix G)
        (podSnapshotMatrix G nTrain nT g) lam v :=
  ReducedOrder.exists_isWeightedCorrelationEigenSystem (podWeightMatrix_posDef G).posSemidef _

/-- Grid-indexed POD basis matrix $\Phi \in \mathbb{R}^{(N_x \times N_v) \times r}$. -/
noncomputable def podBasisGrid (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ)
    (lam : Fin (nTrain * (nT + 1)) → ℝ)
    (v : Fin (nTrain * (nT + 1)) → Fin (nTrain * (nT + 1)) → ℝ)
    (r : ℕ) (hr : r ≤ nTrain * (nT + 1)) : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ :=
  Matrix.reindex finProdFinEquiv.symm (Equiv.refl (Fin r))
    (ReducedOrder.weightedPodBasis (podSnapshotMatrix G nTrain nT g) lam v r hr)

/-- Definitional formula for `podBasisGrid`. -/
theorem podBasisGrid_def (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ)
    (lam : Fin (nTrain * (nT + 1)) → ℝ)
    (v : Fin (nTrain * (nT + 1)) → Fin (nTrain * (nT + 1)) → ℝ)
    (r : ℕ) (hr : r ≤ nTrain * (nT + 1)) :
    podBasisGrid G nTrain nT g lam v r hr = Matrix.reindex finProdFinEquiv.symm (Equiv.refl (Fin r))
      (ReducedOrder.weightedPodBasis (podSnapshotMatrix G nTrain nT g) lam v r hr) := rfl

/-- Entrywise evaluation of `podBasisGrid`. -/
@[simp, grind =] theorem podBasisGrid_apply (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ)
    (lam : Fin (nTrain * (nT + 1)) → ℝ)
    (v : Fin (nTrain * (nT + 1)) → Fin (nTrain * (nT + 1)) → ℝ)
    (r : ℕ) (hr : r ≤ nTrain * (nT + 1)) (pq : Fin G.nx × Fin G.nv) (i : Fin r) :
    podBasisGrid G nTrain nT g lam v r hr pq i =
      ReducedOrder.weightedPodBasis (podSnapshotMatrix G nTrain nT g) lam v r hr
        (finProdFinEquiv pq) i := rfl

/-- Orthonormality of `Φ` in `xvInner`: `Matrix.IsQOrthonormal (xvWeightMatrix G) Φ`. -/
def IsDiscreteOrthonormal {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) : Prop :=
  Matrix.IsQOrthonormal (xvWeightMatrix G) Φ

/-- Definitional equivalence for `IsDiscreteOrthonormal`. -/
theorem isDiscreteOrthonormal_def {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) :
    IsDiscreteOrthonormal G Φ ↔ Matrix.IsQOrthonormal (xvWeightMatrix G) Φ := Iff.rfl

/-- Entrywise `xvInner` characterization of `IsDiscreteOrthonormal`. -/
theorem isDiscreteOrthonormal_iff_xvInner {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) :
    IsDiscreteOrthonormal G Φ ↔
      ∀ i j : Fin r, xvInner G (fun pq ↦ Φ pq i) (fun pq ↦ Φ pq j) =
        if i = j then 1 else 0 := by
  rw [isDiscreteOrthonormal_def, Matrix.isQOrthonormal_def]
  have hentry : ∀ i j : Fin r,
      (Φᵀ * xvWeightMatrix G * Φ) i j = xvInner G (fun pq ↦ Φ pq i) (fun pq ↦ Φ pq j) := by
    intro i j
    rw [xvInner_eq_qInner, Matrix.qInner_def, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, dotProduct, Matrix.mulVec, Matrix.mul_apply]
  constructor
  · intro h i j; have hij := congr_fun (congr_fun h i) j; rwa [Matrix.one_apply, hentry] at hij
  · intro h; ext i j; rw [Matrix.one_apply, hentry, h i j]

/-- Orthonormality of `podBasisGrid` under strictly positive leading eigenvalues. -/
theorem podBasisGrid_isOrthonormal (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ)
    {lam : Fin (nTrain * (nT + 1)) → ℝ}
    {v : Fin (nTrain * (nT + 1)) → Fin (nTrain * (nT + 1)) → ℝ}
    (heig : ReducedOrder.IsWeightedCorrelationEigenSystem (podWeightMatrix G)
      (podSnapshotMatrix G nTrain nT g) lam v)
    {r : ℕ} (hr : r ≤ nTrain * (nT + 1)) (hpos : ∀ i : Fin r, 0 < lam (Fin.castLE hr i)) :
    IsDiscreteOrthonormal G (podBasisGrid G nTrain nT g lam v r hr) := by
  have horth := ReducedOrder.isQOrthonormal_weightedPodBasis heig hr hpos
  rw [Matrix.isQOrthonormal_def] at horth
  rw [isDiscreteOrthonormal_iff_xvInner]
  intro i j
  have hij := congr_fun (congr_fun horth i) j
  rw [Matrix.one_apply] at hij
  let B := ReducedOrder.weightedPodBasis (podSnapshotMatrix G nTrain nT g) lam v r hr
  have hentry : xvInner G (fun pq ↦ podBasisGrid G nTrain nT g lam v r hr pq i)
      (fun pq ↦ podBasisGrid G nTrain nT g lam v r hr pq j) =
      Matrix.qInner (podWeightMatrix G) (fun k ↦ B k i) (fun k ↦ B k j) := by
    rw [← qInner_podWeightMatrix_eq_xvInner]
    refine congrArg₂ (Matrix.qInner (podWeightMatrix G)) ?_ ?_
    · ext k; simp only [B, podBasisGrid_apply, finProdFinEquiv.apply_symm_apply]
    · ext k; simp only [B, podBasisGrid_apply, finProdFinEquiv.apply_symm_apply]
  rw [hentry, Matrix.qInner_def, ← hij, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [B, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Matrix.mul_apply]

/-- Weighted orthogonal projector $P_r = \Phi \Phi^{\mathsf{T}} (\Delta x\,\Delta v\,I)$. -/
noncomputable def podProj {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) :
    Matrix (Fin G.nx × Fin G.nv) (Fin G.nx × Fin G.nv) ℝ :=
  Matrix.qOrthProj (xvWeightMatrix G) Φ

/-- Definitional formula for `podProj`. -/
theorem podProj_def {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) :
    podProj G Φ = Matrix.qOrthProj (xvWeightMatrix G) Φ := rfl

private lemma isSymm_xvWeightMatrix : (xvWeightMatrix G).IsSymm := by
  change (xvWeightMatrix G)ᵀ = xvWeightMatrix G
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (xvWeightMatrix_posDef G).posSemidef.1

/-- Pythagorean identity for `podProj` in `xvNormSq`. -/
theorem xvNormSq_sub_pythagorean {r : ℕ} {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ}
    (hΦ : IsDiscreteOrthonormal G Φ) (z : Fin G.nx × Fin G.nv → ℝ) (a : Fin r → ℝ) :
    xvNormSq G (z - Φ *ᵥ a) =
      xvNormSq G (z - podProj G Φ *ᵥ z) + xvNormSq G (podProj G Φ *ᵥ z - Φ *ᵥ a) := by
  rw [xvNormSq_eq_qNormSq, xvNormSq_eq_qNormSq, xvNormSq_eq_qNormSq, podProj_def]
  exact ((isDiscreteOrthonormal_def G Φ).mp hΦ).qNormSq_pythagorean (isSymm_xvWeightMatrix G) z a

/-- Best-approximation inequality for `podProj` in `xvNorm`. -/
theorem xvNorm_sub_podProj_le {r : ℕ} {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ}
    (hΦ : IsDiscreteOrthonormal G Φ) (z : Fin G.nx × Fin G.nv → ℝ) (a : Fin r → ℝ) :
    xvNorm G (z - podProj G Φ *ᵥ z) ≤ xvNorm G (z - Φ *ᵥ a) := by
  rw [xvNorm_eq_qNorm, xvNorm_eq_qNorm, podProj_def]
  exact ((isDiscreteOrthonormal_def G Φ).mp hΦ).qNorm_sub_qOrthProj_le
    (xvWeightMatrix_posDef G).posSemidef z a

/-- Exact infimum best-approximation characterization for `podProj` in `xvNorm`. -/
theorem xvNorm_sub_podProj_eq_sInf {r : ℕ} {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ}
    (hΦ : IsDiscreteOrthonormal G Φ) (z : Fin G.nx × Fin G.nv → ℝ) :
    xvNorm G (z - podProj G Φ *ᵥ z) =
      sInf {c : ℝ | ∃ a : Fin r → ℝ, c = xvNorm G (z - Φ *ᵥ a)} := by
  rw [xvNorm_eq_qNorm, podProj_def]
  simpa only [xvNorm_eq_qNorm] using
    ((isDiscreteOrthonormal_def G Φ).mp hΦ).qNorm_sub_qOrthProj_eq_sInf
      (xvWeightMatrix_posDef G).posSemidef z

/-- Trace-energy identity for the snapshot ensemble. -/
theorem sum_xvNormSq_snapshots_eq_sum_eigenvalues (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ)
    {lam : Fin (nTrain * (nT + 1)) → ℝ}
    {v : Fin (nTrain * (nT + 1)) → Fin (nTrain * (nT + 1)) → ℝ}
    (heig : ReducedOrder.IsWeightedCorrelationEigenSystem (podWeightMatrix G)
      (podSnapshotMatrix G nTrain nT g) lam v) :
    ∑ j : Fin nTrain, ∑ n : Fin (nT + 1), xvNormSq G (g j n) =
      ∑ k : Fin (nTrain * (nT + 1)), lam k := by
  have hsum := ReducedOrder.sum_qNormSq_snapshots_eq_sum_eigenvalues heig
  rw [← hsum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← qNormSq_podWeightMatrix_eq_xvNormSq]
  refine congrArg (Matrix.qNormSq (podWeightMatrix G)) ?_
  ext k; rw [podSnapshotMatrix_def, Matrix.of_apply, finProdFinEquiv.symm_apply_apply]

private noncomputable def toGridHilbert :
    (Fin G.nx × Fin G.nv → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (G.nx * G.nv)) where
  toFun z := WithLp.toLp 2 (fun k ↦ Real.sqrt (G.dx * G.dv) * z (finProdFinEquiv.symm k))
  map_add' z₁ z₂ := by ext k; simp [mul_add]
  map_smul' c z := by ext k; simp; ring

private lemma toGridHilbert_apply (z : Fin G.nx × Fin G.nv → ℝ) (k : Fin (G.nx * G.nv)) :
    (toGridHilbert G z).ofLp k = Real.sqrt (G.dx * G.dv) * z (finProdFinEquiv.symm k) := rfl

private lemma inner_toGridHilbert (z z' : Fin G.nx × Fin G.nv → ℝ) :
    ⟪toGridHilbert G z, toGridHilbert G z'⟫_ℝ = xvInner G z z' := by
  have hpos : 0 ≤ G.dx * G.dv := (mul_pos G.dx_pos G.dv_pos).le
  rw [PiLp.inner_apply]; simp_rw [RCLike.inner_apply, conj_trivial, toGridHilbert_apply]
  have hterm : ∀ k : Fin (G.nx * G.nv),
      Real.sqrt (G.dx * G.dv) * z' (finProdFinEquiv.symm k) *
          (Real.sqrt (G.dx * G.dv) * z (finProdFinEquiv.symm k)) =
        (G.dx * G.dv) * (z (finProdFinEquiv.symm k) * z' (finProdFinEquiv.symm k)) := fun k ↦ by
    calc Real.sqrt (G.dx * G.dv) * z' (finProdFinEquiv.symm k) *
          (Real.sqrt (G.dx * G.dv) * z (finProdFinEquiv.symm k))
        = (Real.sqrt (G.dx * G.dv) * Real.sqrt (G.dx * G.dv)) *
            (z (finProdFinEquiv.symm k) * z' (finProdFinEquiv.symm k)) := by ring
      _ = (G.dx * G.dv) * (z (finProdFinEquiv.symm k) * z' (finProdFinEquiv.symm k)) := by
          rw [Real.mul_self_sqrt hpos]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun pq ↦ z pq * z' pq), xvInner_apply, dotProduct]

private lemma toGridHilbert_podProj {r : ℕ}
    (Ψ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (z : Fin G.nx × Fin G.nv → ℝ) :
    toGridHilbert G (podProj G Ψ *ᵥ z) =
      ReducedOrder.podProject (fun i : Fin r ↦ toGridHilbert G (fun pq ↦ Ψ pq i))
        (toGridHilbert G z) := by
  have hmul : Ψ *ᵥ ((Ψᵀ * xvWeightMatrix G) *ᵥ z) =
      ∑ i : Fin r, ((Ψᵀ * xvWeightMatrix G) *ᵥ z) i • fun pq ↦ Ψ pq i := by
    ext pq; rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [smul_eq_mul, mul_comm]
  have hproj : podProj G Ψ *ᵥ z =
      ∑ i : Fin r, ((Ψᵀ * xvWeightMatrix G) *ᵥ z) i • fun pq ↦ Ψ pq i := by
    rw [podProj_def, Matrix.qOrthProj_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hmul]
  rw [hproj, map_sum, ReducedOrder.podProject_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]; congr 1
  rw [inner_toGridHilbert, xvInner_eq_qInner, Matrix.qInner_def, ← Matrix.mulVec_mulVec]
  calc (Ψᵀ *ᵥ (xvWeightMatrix G *ᵥ z)) i
      = (fun pq ↦ Ψ pq i) ⬝ᵥ (xvWeightMatrix G *ᵥ z) := rfl
    _ = ((fun pq ↦ Ψ pq i) ᵥ* xvWeightMatrix G) ⬝ᵥ z := Matrix.dotProduct_mulVec _ _ _
    _ = ((xvWeightMatrix G)ᵀ *ᵥ fun pq ↦ Ψ pq i) ⬝ᵥ z := by rw [Matrix.mulVec_transpose]
    _ = (xvWeightMatrix G *ᵥ fun pq ↦ Ψ pq i) ⬝ᵥ z := by rw [(isSymm_xvWeightMatrix G).eq]
    _ = z ⬝ᵥ (xvWeightMatrix G *ᵥ fun pq ↦ Ψ pq i) := dotProduct_comm _ _

private lemma isCorrelationEigenSystem_toGridHilbert (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ)
    {lam : Fin (nTrain * (nT + 1)) → ℝ}
    {v : Fin (nTrain * (nT + 1)) → Fin (nTrain * (nT + 1)) → ℝ}
    (heig : ReducedOrder.IsWeightedCorrelationEigenSystem (podWeightMatrix G)
      (podSnapshotMatrix G nTrain nT g) lam v) :
    ReducedOrder.IsCorrelationEigenSystem
      (fun s ↦ toGridHilbert G (g (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2))
      (fun k ↦ lam k / ((nTrain * (nT + 1) : ℕ) : ℝ)) v := by
  obtain ⟨hanti, hnn, horth_v, heig_v⟩ :=
    (ReducedOrder.isWeightedCorrelationEigenSystem_iff _ _ _ _).mp heig
  let M := nTrain * (nT + 1)
  let U : Fin M → EuclideanSpace ℝ (Fin (G.nx * G.nv)) :=
    fun s ↦ toGridHilbert G (g (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2)
  have hcorr : ReducedOrder.snapshotCorrelationMatrix U =
      (M : ℝ)⁻¹ • podCorrelationMatrix G nTrain nT g := by
    ext i j
    obtain ⟨⟨j₁, n₁⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨j₂, n₂⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [ReducedOrder.snapshotCorrelationMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      podCorrelationMatrix_apply]
    simp only [U, finProdFinEquiv.symm_apply_apply, inner_toGridHilbert]
  rw [ReducedOrder.isCorrelationEigenSystem_iff]
  refine ⟨fun i j hij ↦ div_le_div_of_nonneg_right (hanti hij) (Nat.cast_nonneg M),
    fun j ↦ div_nonneg (hnn j) (Nat.cast_nonneg M), horth_v, fun j ↦ ?_⟩
  rw [hcorr, Matrix.smul_mulVec, podCorrelationMatrix_def, heig_v j, smul_smul]; congr 1; ring

private lemma snapshotPodBasis_toGridHilbert (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ)
    (lam : Fin (nTrain * (nT + 1)) → ℝ)
    (v : Fin (nTrain * (nT + 1)) → Fin (nTrain * (nT + 1)) → ℝ)
    (r : ℕ) (hr : r ≤ nTrain * (nT + 1)) (hpos : 0 < nTrain * (nT + 1)) (i : Fin r) :
    toGridHilbert G (fun pq ↦ podBasisGrid G nTrain nT g lam v r hr pq i) =
      ReducedOrder.snapshotPodBasis
        (fun s ↦ toGridHilbert G (g (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2))
        (fun k ↦ lam k / ((nTrain * (nT + 1) : ℕ) : ℝ)) v r hr i := by
  let M := nTrain * (nT + 1)
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hmul : (M : ℝ) * (lam (Fin.castLE hr i) / (M : ℝ)) = lam (Fin.castLE hr i) := by
    field_simp [hMne]
  have hbasis_eq : (fun pq ↦ podBasisGrid G nTrain nT g lam v r hr pq i) =
      (Real.sqrt (lam (Fin.castLE hr i)))⁻¹ •
        ∑ s : Fin M, v (Fin.castLE hr i) s •
          g (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 := by
    ext pq
    rw [podBasisGrid_apply, ReducedOrder.weightedPodBasis_apply,
      ReducedOrder.weightedPodMode_def, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Finset.sum_apply]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : podSnapshotMatrix G nTrain nT g (finProdFinEquiv pq) s =
        g (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 pq := by
      rw [podSnapshotMatrix_def, Matrix.of_apply, finProdFinEquiv.symm_apply_apply]
    rw [hs]; simp [smul_eq_mul, mul_comm]
  rw [hbasis_eq, map_smul, map_sum, ReducedOrder.snapshotPodBasis_apply,
    ReducedOrder.snapshotPodMode_def, hmul]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ map_smul _ _ _

private lemma sum_xvNormSq_sub_podProj_eq (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ) {r : ℕ}
    (Ψ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) :
    ∑ j : Fin nTrain, ∑ n : Fin (nT + 1), xvNormSq G (g j n - podProj G Ψ *ᵥ g j n) =
      ∑ s : Fin (nTrain * (nT + 1)),
        ‖toGridHilbert G (g (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2) -
          ReducedOrder.podProject (fun i ↦ toGridHilbert G (fun pq ↦ Ψ pq i))
            (toGridHilbert G (g (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2))‖ ^ 2 := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hsub : toGridHilbert G (g j n - podProj G Ψ *ᵥ g j n) =
      toGridHilbert G (g (finProdFinEquiv.symm (finProdFinEquiv (j, n))).1
        (finProdFinEquiv.symm (finProdFinEquiv (j, n))).2) -
      ReducedOrder.podProject (fun i ↦ toGridHilbert G (fun pq ↦ Ψ pq i))
        (toGridHilbert G (g (finProdFinEquiv.symm (finProdFinEquiv (j, n))).1
          (finProdFinEquiv.symm (finProdFinEquiv (j, n))).2)) := by
    rw [map_sub, toGridHilbert_podProj, finProdFinEquiv.symm_apply_apply]
  rw [← hsub, ← real_inner_self_eq_norm_sq, inner_toGridHilbert, xvNormSq_def]

/-- Exact tail-eigenvalue snapshot projection residual formula for `podBasisGrid`. -/
theorem sum_xvNormSq_snapshot_sub_podProj_eq_tail (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ)
    {lam : Fin (nTrain * (nT + 1)) → ℝ}
    {v : Fin (nTrain * (nT + 1)) → Fin (nTrain * (nT + 1)) → ℝ}
    (heig : ReducedOrder.IsWeightedCorrelationEigenSystem (podWeightMatrix G)
      (podSnapshotMatrix G nTrain nT g) lam v)
    {r : ℕ} (hr : r ≤ nTrain * (nT + 1)) :
    ∑ j : Fin nTrain, ∑ n : Fin (nT + 1),
        xvNormSq G (g j n - podProj G (podBasisGrid G nTrain nT g lam v r hr) *ᵥ g j n) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (nTrain * (nT + 1)) ↦ r ≤ k.val), lam k := by
  rcases Nat.eq_zero_or_pos nTrain with rfl | hnTrain
  · simp
  · have hMpos : 0 < nTrain * (nT + 1) := Nat.mul_pos hnTrain (Nat.succ_pos nT)
    have hMne : ((nTrain * (nT + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
    let U := fun s ↦ toGridHilbert G (g (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2)
    have heigU := isCorrelationEigenSystem_toGridHilbert G nTrain nT g heig
    have hbasis : (fun i : Fin r ↦
        toGridHilbert G (fun pq ↦ podBasisGrid G nTrain nT g lam v r hr pq i)) =
        ReducedOrder.snapshotPodBasis U (fun k ↦ lam k / ((nTrain * (nT + 1) : ℕ) : ℝ)) v r hr :=
      funext (snapshotPodBasis_toGridHilbert G nTrain nT g lam v r hr hMpos)
    rw [sum_xvNormSq_sub_podProj_eq, hbasis,
      ReducedOrder.sum_norm_sub_podProject_snapshotPodBasis_sq heigU hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [hMne]

/-- Eckart--Young optimality of `podBasisGrid` among `IsDiscreteOrthonormal` bases. -/
theorem sum_xvNormSq_snapshot_sub_podProj_le (nTrain nT : ℕ)
    (g : Fin nTrain → Fin (nT + 1) → Fin G.nx × Fin G.nv → ℝ)
    {lam : Fin (nTrain * (nT + 1)) → ℝ}
    {v : Fin (nTrain * (nT + 1)) → Fin (nTrain * (nT + 1)) → ℝ}
    (heig : ReducedOrder.IsWeightedCorrelationEigenSystem (podWeightMatrix G)
      (podSnapshotMatrix G nTrain nT g) lam v)
    {r : ℕ} (hr : r ≤ nTrain * (nT + 1))
    {Ψ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} (hΨ : IsDiscreteOrthonormal G Ψ) :
    ∑ j : Fin nTrain, ∑ n : Fin (nT + 1),
        xvNormSq G (g j n - podProj G (podBasisGrid G nTrain nT g lam v r hr) *ᵥ g j n) ≤
      ∑ j : Fin nTrain, ∑ n : Fin (nT + 1),
        xvNormSq G (g j n - podProj G Ψ *ᵥ g j n) := by
  rcases Nat.eq_zero_or_pos nTrain with rfl | hnTrain
  · simp
  · have hMpos : 0 < nTrain * (nT + 1) := Nat.mul_pos hnTrain (Nat.succ_pos nT)
    let U := fun s ↦ toGridHilbert G (g (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2)
    have hψ : Orthonormal ℝ (fun i : Fin r ↦ toGridHilbert G (fun pq ↦ Ψ pq i)) := by
      rw [orthonormal_iff_ite]; intro i j; rw [inner_toGridHilbert]
      exact (isDiscreteOrthonormal_iff_xvInner G Ψ).mp hΨ i j
    have heigU := isCorrelationEigenSystem_toGridHilbert G nTrain nT g heig
    have hbasis : (fun i : Fin r ↦
        toGridHilbert G (fun pq ↦ podBasisGrid G nTrain nT g lam v r hr pq i)) =
        ReducedOrder.snapshotPodBasis U (fun k ↦ lam k / ((nTrain * (nT + 1) : ℕ) : ℝ)) v r hr :=
      funext (snapshotPodBasis_toGridHilbert G nTrain nT g lam v r hr hMpos)
    rw [sum_xvNormSq_sub_podProj_eq, sum_xvNormSq_sub_podProj_eq, hbasis]
    exact ReducedOrder.sum_norm_sub_podProject_snapshotPodBasis_sq_le heigU hr hψ

end PodBasis

/-! ### 2. Reduced Operators and Fully Discrete Micro-ROM Equations -/

section DiscreteMicroRom

variable (G : PhaseSpaceGrid)

/-- Reduced advection matrix $A_r = \Phi^{\mathsf{T}} (\Delta x\,\Delta v\,I) A \Phi$. -/
noncomputable def reducedAdvectionMatrix {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Φᵀ * xvWeightMatrix G * upwindMatrix G * Φ

/-- Definitional formula for `reducedAdvectionMatrix`. -/
theorem reducedAdvectionMatrix_def {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) :
    reducedAdvectionMatrix G Φ = Φᵀ * xvWeightMatrix G * upwindMatrix G * Φ := rfl

/-- Entrywise evaluation of `reducedAdvectionMatrix`. -/
@[simp, grind =] theorem reducedAdvectionMatrix_apply {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i j : Fin r) :
    reducedAdvectionMatrix G Φ i j =
      xvInner G (fun pq ↦ Φ pq i) (upwindMatrix G *ᵥ fun pq ↦ Φ pq j) := by
  rw [reducedAdvectionMatrix_def, xvInner_eq_qInner, Matrix.qInner_def, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, dotProduct, Matrix.mulVec, Matrix.mul_apply]

/-- Factorization $\langle A(\Phi \mathbf{a}) \rangle_{\Delta v} = \langle A\Phi \rangle_{\Delta v}
\mathbf{a}$. -/
theorem velMoment_upwindMatrix_mulVec_basis {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (a : Fin r → ℝ) :
    velMoment G (upwindMatrix G *ᵥ (Φ *ᵥ a)) = velMomentMat G (upwindMatrix G * Φ) *ᵥ a := by
  rw [Matrix.mulVec_mulVec, velMoment_mulVec_eq_velMomentMat_mulVec]

/-- Columnwise evaluation of $\langle A\Phi \rangle_{\Delta v}$. -/
theorem velMomentMat_upwindMatrix_apply {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (p : Fin G.nx) (j : Fin r) :
    velMomentMat G (upwindMatrix G * Φ) p j =
      velMoment G (upwindMatrix G *ᵥ fun pq ↦ Φ pq j) p := by
  rw [velMomentMat_apply, velMoment_apply]
  refine congrArg (G.dv * ·) (Finset.sum_congr rfl fun q _ ↦ ?_)
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Discrete grid evaluation of $\partial_\rho M(E_p, v_q)$. -/
noncomputable def dRhoMaxwellianGrid (E : Fin G.nx → ℝ) (pq : Fin G.nx × Fin G.nv) : ℝ :=
  dRhoMaxwellian (E pq.1) (G.vNode pq.2)

/-- Definitional formula for `dRhoMaxwellianGrid`. -/
theorem dRhoMaxwellianGrid_def (E : Fin G.nx → ℝ) :
    dRhoMaxwellianGrid G E = fun pq ↦ dRhoMaxwellian (E pq.1) (G.vNode pq.2) := rfl

/-- Pointwise evaluation of `dRhoMaxwellianGrid`. -/
@[simp, grind =] theorem dRhoMaxwellianGrid_apply (E : Fin G.nx → ℝ) (p : Fin G.nx)
    (q : Fin G.nv) : dRhoMaxwellianGrid G E (p, q) =
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((G.vNode q - E p) ^ 2) / 2) := by
  rw [dRhoMaxwellianGrid_def]; dsimp only; rw [dRhoMaxwellian_def]

/-- Strict positivity of `dRhoMaxwellianGrid`. -/
theorem dRhoMaxwellianGrid_pos (E : Fin G.nx → ℝ) (pq : Fin G.nx × Fin G.nv) :
    0 < dRhoMaxwellianGrid G E pq := dRhoMaxwellian_pos (E pq.1) (G.vNode pq.2)

/-- Discrete grid evaluation of $\partial_E M(\rho_p, E_p, v_q)$. -/
noncomputable def dEMaxwellianGrid (ρ E : Fin G.nx → ℝ) (pq : Fin G.nx × Fin G.nv) : ℝ :=
  dEMaxwellian (ρ pq.1) (E pq.1) (G.vNode pq.2)

/-- Definitional formula for `dEMaxwellianGrid`. -/
theorem dEMaxwellianGrid_def (ρ E : Fin G.nx → ℝ) :
    dEMaxwellianGrid G ρ E = fun pq ↦ dEMaxwellian (ρ pq.1) (E pq.1) (G.vNode pq.2) := rfl

/-- Pointwise evaluation of `dEMaxwellianGrid` via `sampledMaxwellian`. -/
@[simp, grind =] theorem dEMaxwellianGrid_apply (ρ E : Fin G.nx → ℝ) (p : Fin G.nx)
    (q : Fin G.nv) : dEMaxwellianGrid G ρ E (p, q) =
      (G.vNode q - E p) * sampledMaxwellian G ρ E (p, q) := by
  rw [dEMaxwellianGrid_def]; dsimp only
  rw [dEMaxwellian_def, shiftedMaxwellian_def, sampledMaxwellian_apply]

/-- Discrete projected Maxwellian transport term $\mathcal{J}_{1,i,h}$. -/
noncomputable def J1hGrid {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ)
    (ρ E : Fin G.nx → ℝ) (i : Fin r) : ℝ :=
  xvInner G (fun pq ↦ Φ pq i) (upwindMatrix G *ᵥ sampledMaxwellian G ρ E)

/-- Definitional formula for `J1hGrid`. -/
theorem J1hGrid_def {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ)
    (ρ E : Fin G.nx → ℝ) (i : Fin r) : J1hGrid G Φ ρ E i =
      xvInner G (fun pq ↦ Φ pq i) (upwindMatrix G *ᵥ sampledMaxwellian G ρ E) := rfl

/-- Discrete projected Maxwellian tangent term $\mathcal{J}_{2,i,h}$. -/
noncomputable def J2hGrid {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ)
    (ρ E : Fin G.nx → ℝ) (i : Fin r) : ℝ :=
  let dFluxM := velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρ E)
  xvInner G (fun pq ↦ Φ pq i) (cellMul (dRhoMaxwellianGrid G E) dFluxM +
    cellMul (dEMaxwellianGrid G ρ E) (discretePoisson G dFluxM))

/-- Definitional formula for `J2hGrid`. -/
theorem J2hGrid_def {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ)
    (ρ E : Fin G.nx → ℝ) (i : Fin r) : J2hGrid G Φ ρ E i =
      let dFluxM := velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρ E)
      xvInner G (fun pq ↦ Φ pq i) (cellMul (dRhoMaxwellianGrid G E) dFluxM +
        cellMul (dEMaxwellianGrid G ρ E) (discretePoisson G dFluxM)) := rfl

/-- Discrete projected micro-tangent coupling term $\mathcal{J}_{3,i,h}$. -/
noncomputable def J3hGrid {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ)
    (ρ E : Fin G.nx → ℝ) (a : Fin r → ℝ) (i : Fin r) : ℝ :=
  let dFluxG := velMomentMat G (upwindMatrix G * Φ) *ᵥ a
  xvInner G (fun pq ↦ Φ pq i) (cellMul (dRhoMaxwellianGrid G E) dFluxG +
    cellMul (dEMaxwellianGrid G ρ E) (discretePoisson G dFluxG))

/-- Definitional formula for `J3hGrid`. -/
theorem J3hGrid_def {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ)
    (ρ E : Fin G.nx → ℝ) (a : Fin r → ℝ) (i : Fin r) : J3hGrid G Φ ρ E a i =
      let dFluxG := velMomentMat G (upwindMatrix G * Φ) *ᵥ a
      xvInner G (fun pq ↦ Φ pq i) (cellMul (dRhoMaxwellianGrid G E) dFluxG +
        cellMul (dEMaxwellianGrid G ρ E) (discretePoisson G dFluxG)) := rfl

/-- Expression of `J3hGrid` using `velMoment G (upwindMatrix G *ᵥ (Φ *ᵥ a))`. -/
theorem J3hGrid_eq_velMoment_mulVec {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ)
    (ρ E : Fin G.nx → ℝ) (a : Fin r → ℝ) (i : Fin r) : J3hGrid G Φ ρ E a i =
      let dFluxG := velMoment G (upwindMatrix G *ᵥ (Φ *ᵥ a))
      xvInner G (fun pq ↦ Φ pq i) (cellMul (dRhoMaxwellianGrid G E) dFluxG +
        cellMul (dEMaxwellianGrid G ρ E) (discretePoisson G dFluxG)) := by
  rw [J3hGrid_def, velMoment_upwindMatrix_mulVec_basis]

/-- Fully discrete Micro-ROM microscopic update equation (`eq:rom_fully_discrete_micro`). -/
def IsDiscreteMicroRomMicroEq {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ)
    (dt ε : ℝ) (ρCurr ECurr : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) : Prop :=
  ∀ i : Fin r, (aNext i - aCurr i) / dt + (reducedAdvectionMatrix G Φ *ᵥ aCurr) i +
    ε⁻¹ * (J1hGrid G Φ ρCurr ECurr i - J2hGrid G Φ ρCurr ECurr i) -
    J3hGrid G Φ ρCurr ECurr aCurr i = ε⁻¹ * (reducedCollisionMatrix G Φ ECurr *ᵥ aNext) i

/-- Equivalence characterization for `IsDiscreteMicroRomMicroEq`. -/
theorem isDiscreteMicroRomMicroEq_iff {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ)
    (dt ε : ℝ) (ρCurr ECurr : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) :
    IsDiscreteMicroRomMicroEq G Φ dt ε ρCurr ECurr aCurr aNext ↔
      ∀ i : Fin r, (aNext i - aCurr i) / dt + (reducedAdvectionMatrix G Φ *ᵥ aCurr) i +
        ε⁻¹ * (J1hGrid G Φ ρCurr ECurr i - J2hGrid G Φ ρCurr ECurr i) -
        J3hGrid G Φ ρCurr ECurr aCurr i =
        ε⁻¹ * (reducedCollisionMatrix G Φ ECurr *ᵥ aNext) i := Iff.rfl

/-- Fully discrete Micro-ROM macroscopic density update (`eq:rom_fully_discrete_macro`). -/
def IsDiscreteMicroRomMacroEq {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ)
    (dt ε : ℝ) (ρCurr ECurr ρNext : Fin G.nx → ℝ) (aNext : Fin r → ℝ) : Prop :=
  ∀ p : Fin G.nx, (ρNext p - ρCurr p) / dt +
    velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p +
    ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p = 0

/-- Equivalence characterization for `IsDiscreteMicroRomMacroEq`. -/
theorem isDiscreteMicroRomMacroEq_iff {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ)
    (dt ε : ℝ) (ρCurr ECurr ρNext : Fin G.nx → ℝ) (aNext : Fin r → ℝ) :
    IsDiscreteMicroRomMacroEq G Φ dt ε ρCurr ECurr ρNext aNext ↔
      ∀ p : Fin G.nx, (ρNext p - ρCurr p) / dt +
        velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p +
        ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p = 0 := Iff.rfl

/-- One time step of the fully discrete Micro-ROM (`eq:rom_fully_discrete`). -/
def IsDiscreteMicroRomStep {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ)
    (dt ε : ℝ) (η ρCurr ECurr ρNext ENext : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) : Prop :=
  IsDiscreteMicroRomMicroEq G Φ dt ε ρCurr ECurr aCurr aNext ∧
    IsDiscreteMicroRomMacroEq G Φ dt ε ρCurr ECurr ρNext aNext ∧
    ENext = discretePoisson G (ρNext - η)

/-- Equivalence characterization for `IsDiscreteMicroRomStep`. -/
theorem isDiscreteMicroRomStep_iff {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ)
    (dt ε : ℝ) (η ρCurr ECurr ρNext ENext : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) :
    IsDiscreteMicroRomStep G Φ dt ε η ρCurr ECurr ρNext ENext aCurr aNext ↔
      IsDiscreteMicroRomMicroEq G Φ dt ε ρCurr ECurr aCurr aNext ∧
        IsDiscreteMicroRomMacroEq G Φ dt ε ρCurr ECurr ρNext aNext ∧
        ENext = discretePoisson G (ρNext - η) := Iff.rfl

/-- Full time-stepping trajectory predicate for the discrete Micro-ROM. -/
def IsDiscreteMicroRomTrajectory {r : ℕ} (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ)
    (dt ε : ℝ) (η : Fin G.nx → ℝ) (ρ E : ℕ → Fin G.nx → ℝ) (a : ℕ → Fin r → ℝ) : Prop :=
  E 0 = discretePoisson G (ρ 0 - η) ∧ ∀ n : ℕ,
    IsDiscreteMicroRomStep G Φ dt ε η (ρ n) (E n) (ρ (n + 1)) (E (n + 1)) (a n) (a (n + 1))

/-- Every step of `IsDiscreteMicroRomTrajectory` satisfies the discrete Poisson relation. -/
theorem isDiscreteMicroRomTrajectory_field_eq {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} {dt ε : ℝ} {η : Fin G.nx → ℝ}
    {ρ E : ℕ → Fin G.nx → ℝ} {a : ℕ → Fin r → ℝ}
    (htraj : IsDiscreteMicroRomTrajectory G Φ dt ε η ρ E a) (n : ℕ) :
    E n = discretePoisson G (ρ n - η) := by
  cases n with | zero => exact htraj.1 | succ k => exact (htraj.2 k).2.2

end DiscreteMicroRom

/-! ### 3. Domain-Authentic POD Witnesses -/

section Witnesses

/-- Unit-norm, zero-velocity-moment discrete dipole mode on any grid `G` with `2 ≤ G.nv`. -/
noncomputable def dipoleMode (G : PhaseSpaceGrid) (pq : Fin G.nx × Fin G.nv)
    (_ : Fin 1) : ℝ :=
  let c := (Real.sqrt (2 * G.dx * G.dv))⁻¹
  if pq.1.val = 0 ∧ pq.2.val = 0 then c else if pq.1.val = 0 ∧ pq.2.val = 1 then -c else 0

/-- Definitional formula for `dipoleMode`. -/
theorem dipoleMode_def (G : PhaseSpaceGrid) :
    dipoleMode G = fun pq (_ : Fin 1) ↦
      let c := (Real.sqrt (2 * G.dx * G.dv))⁻¹
      if pq.1.val = 0 ∧ pq.2.val = 0 then c
      else if pq.1.val = 0 ∧ pq.2.val = 1 then -c else 0 := rfl

/-- Pointwise evaluation formula for `dipoleMode`. -/
@[simp, grind =] theorem dipoleMode_apply (G : PhaseSpaceGrid) (pq : Fin G.nx × Fin G.nv)
    (i : Fin 1) :
    dipoleMode G pq i =
      let c := (Real.sqrt (2 * G.dx * G.dv))⁻¹
      if pq.1.val = 0 ∧ pq.2.val = 0 then c
      else if pq.1.val = 0 ∧ pq.2.val = 1 then -c else 0 := rfl

private lemma sum_dipoleMode_row {G : PhaseSpaceGrid} (hnv : 2 ≤ G.nv) (p : Fin G.nx)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ q : Fin G.nv, f (dipoleMode G (p, q) 0) = if p.val = 0 then
      f (Real.sqrt (2 * G.dx * G.dv))⁻¹ + f (-(Real.sqrt (2 * G.dx * G.dv))⁻¹) else 0 := by
  by_cases hp : p.val = 0
  · let q0 : Fin G.nv := ⟨0, by omega⟩; let q1 : Fin G.nv := ⟨1, by omega⟩
    have hq01 : q0 ≠ q1 := fun h ↦ by have hval := congrArg Fin.val h; simp [q0, q1] at hval
    have hq1_mem : q1 ∈ Finset.univ.erase q0 := Finset.mem_erase.mpr ⟨hq01.symm, Finset.mem_univ _⟩
    simp only [hp, ↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q0),
      ← Finset.add_sum_erase (Finset.univ.erase q0) _ hq1_mem]
    have hzero : ∑ q ∈ (Finset.univ.erase q0).erase q1, f (dipoleMode G (p, q) 0) = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq
        have h0v : q.val ≠ 0 := fun h ↦ hq.2 (Fin.ext h)
        have h1v : q.val ≠ 1 := fun h ↦ hq.1 (Fin.ext h)
        simp [dipoleMode_apply, h0v, h1v, hf0]
    have hq0 : dipoleMode G (p, q0) 0 = (Real.sqrt (2 * G.dx * G.dv))⁻¹ := by
      simp [dipoleMode_apply, hp, q0]
    have hq1 : dipoleMode G (p, q1) 0 = -(Real.sqrt (2 * G.dx * G.dv))⁻¹ := by
      simp [dipoleMode_apply, hp, q1]
    rw [hzero, add_zero, hq0, hq1]
  · simp only [hp, ↓reduceIte]
    exact Finset.sum_eq_zero fun q _ ↦ by simp [dipoleMode_apply, hp, hf0]

/-- Exact unit discrete norm `xvNormSq G (fun pq ↦ dipoleMode G pq 0) = 1` when `2 ≤ G.nv`. -/
theorem dipoleMode_normSq (G : PhaseSpaceGrid) (hnv : 2 ≤ G.nv) :
    xvNormSq G (fun pq ↦ dipoleMode G pq 0) = 1 := by
  have hpos : 0 < 2 * G.dx * G.dv := by positivity [G.dx_pos, G.dv_pos]
  let p0 : Fin G.nx := ⟨0, G.hnx_pos⟩
  rw [xvNormSq_def]; dsimp only; rw [xvInner_apply, dotProduct, Fintype.sum_prod_type]
  have hnx : ∑ p : Fin G.nx, ∑ q : Fin G.nv, dipoleMode G (p, q) 0 * dipoleMode G (p, q) 0 =
      (Real.sqrt (2 * G.dx * G.dv))⁻¹ ^ 2 + (-(Real.sqrt (2 * G.dx * G.dv))⁻¹) ^ 2 := by
    simp_rw [← sq, sum_dipoleMode_row hnv _ (fun x ↦ x ^ 2) (by norm_num)]
    refine (Finset.sum_eq_single p0 ?_ ?_).trans (by simp [p0])
    · intro p _ hp; have hp0 : p.val ≠ 0 := fun h ↦ hp (Fin.ext h); simp [hp0]
    · intro hp0; exact absurd (Finset.mem_univ p0) hp0
  rw [hnx, show (Real.sqrt (2 * G.dx * G.dv))⁻¹ ^ 2 + (-(Real.sqrt (2 * G.dx * G.dv))⁻¹) ^ 2 =
      2 / Real.sqrt (2 * G.dx * G.dv) ^ 2 by ring, Real.sq_sqrt hpos.le]
  field_simp [G.dx_pos.ne', G.dv_pos.ne']

/-- Exact zero velocity moment `velMoment G (fun pq ↦ dipoleMode G pq 0) p = 0` when
`2 ≤ G.nv`. -/
theorem dipoleMode_velMoment (G : PhaseSpaceGrid) (hnv : 2 ≤ G.nv) (p : Fin G.nx) :
    velMoment G (fun pq ↦ dipoleMode G pq 0) p = 0 := by
  rw [velMoment_apply]; change G.dv * ∑ q : Fin G.nv, id (dipoleMode G (p, q) 0) = 0
  rw [sum_dipoleMode_row hnv p id rfl]; split_ifs <;> simp

/-- Positive non-vacuity witness for `exists_podEigenSystem` and
`podBasisGrid_isOrthonormal`: a rank-1 zero-moment unit-norm dipole snapshot on any grid with
`2 ≤ G.nv` produces eigenvalue `lam 0 = 1 > 0` and an orthonormal rank-1 `podBasisGrid`. -/
theorem exists_podEigenSystem_witness (G : PhaseSpaceGrid) (hnv : 2 ≤ G.nv) :
    ∃ (g : Fin 1 → Fin 1 → Fin G.nx × Fin G.nv → ℝ)
      (lam : Fin (1 * (0 + 1)) → ℝ) (v : Fin (1 * (0 + 1)) → Fin (1 * (0 + 1)) → ℝ),
      g 0 0 ≠ 0 ∧ ReducedOrder.IsWeightedCorrelationEigenSystem (podWeightMatrix G)
        (podSnapshotMatrix G 1 0 g) lam v ∧
      (∀ i : Fin 1, 0 < lam (Fin.castLE (le_refl 1) i)) ∧
      IsDiscreteOrthonormal G (podBasisGrid G 1 0 g lam v 1 le_rfl) ∧
      (∀ p : Fin G.nx,
        velMoment G (fun pq ↦ podBasisGrid G 1 0 g lam v 1 le_rfl pq 0) p = 0) := by
  let g : Fin 1 → Fin 1 → Fin G.nx × Fin G.nv → ℝ := fun _ _ pq ↦ dipoleMode G pq 0
  let lam : Fin (1 * (0 + 1)) → ℝ := fun _ ↦ 1
  let v : Fin (1 * (0 + 1)) → Fin (1 * (0 + 1)) → ℝ := fun _ _ ↦ 1
  have hgnz : g 0 0 ≠ 0 := fun h0 ↦ by
    have hn := dipoleMode_normSq G hnv
    have hz : xvNormSq G (fun pq ↦ dipoleMode G pq 0) = 0 := by
      have h0' : (fun pq ↦ dipoleMode G pq 0) = 0 := h0
      rw [h0', xvNormSq_def]; dsimp only; simp [xvInner_apply, dotProduct]
    linarith
  have heig : ReducedOrder.IsWeightedCorrelationEigenSystem (podWeightMatrix G)
      (podSnapshotMatrix G 1 0 g) lam v := by
    refine (ReducedOrder.isWeightedCorrelationEigenSystem_iff _ _ _ _).mpr
      ⟨fun _ _ _ ↦ by simp [lam], fun _ ↦ by simp [lam],
        fun i j ↦ by fin_cases i; fin_cases j; simp [v, dotProduct], fun j ↦ ?_⟩
    fin_cases j; ext i; fin_cases i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    change podCorrelationMatrix G 1 0 g (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)))
        (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) * v 0 0 = lam 0 * v 0 0
    rw [podCorrelationMatrix_apply]
    have hn : xvInner G (g 0 0) (g 0 0) = 1 := by
      have hn0 := dipoleMode_normSq G hnv
      rw [xvNormSq_def] at hn0
      exact hn0
    rw [hn]
  have hpos : ∀ i : Fin 1, 0 < lam (Fin.castLE (le_refl 1) i) := fun _ ↦ by norm_num [lam]
  have horth := podBasisGrid_isOrthonormal G 1 0 g heig (le_refl 1) hpos
  have hmom : ∀ p : Fin G.nx,
      velMoment G (fun pq ↦ podBasisGrid G 1 0 g lam v 1 le_rfl pq 0) p = 0 := fun p ↦ by
    have hcol : (fun pq ↦ podBasisGrid G 1 0 g lam v 1 le_rfl pq 0) =
        fun pq ↦ dipoleMode G pq 0 := by
      ext pq; rw [podBasisGrid_apply, ReducedOrder.weightedPodBasis_apply,
        ReducedOrder.weightedPodMode_def, Fin.castLE_zero, Pi.smul_apply, smul_eq_mul]
      have h1 : lam 0 = 1 := rfl
      rw [h1, Real.sqrt_one, inv_one, one_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      have h00 : (0 : Fin (1 * (0 + 1))) = finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) := by
        decide
      rw [h00, podSnapshotMatrix_apply, ← h00]; simp [g, v]
    rw [hcol]; exact dipoleMode_velMoment G hnv p
  exact ⟨g, lam, v, hgnz, heig, hpos, horth, hmom⟩

/-- Specialization of `exists_podEigenSystem_witness` to `paperTestGrid`
($N_x = N_v = 128$). -/
theorem podBasisGrid_paperTestGrid_witness :
    let G := paperTestGrid
    ∃ (g : Fin 1 → Fin 1 → Fin G.nx × Fin G.nv → ℝ)
      (lam : Fin (1 * (0 + 1)) → ℝ) (v : Fin (1 * (0 + 1)) → Fin (1 * (0 + 1)) → ℝ),
      g 0 0 ≠ 0 ∧ ReducedOrder.IsWeightedCorrelationEigenSystem (podWeightMatrix G)
        (podSnapshotMatrix G 1 0 g) lam v ∧
      (∀ i : Fin 1, 0 < lam (Fin.castLE (le_refl 1) i)) ∧
      IsDiscreteOrthonormal G (podBasisGrid G 1 0 g lam v 1 le_rfl) ∧
      (∀ p : Fin G.nx,
        velMoment G (fun pq ↦ podBasisGrid G 1 0 g lam v 1 le_rfl pq 0) p = 0) :=
  exists_podEigenSystem_witness paperTestGrid (by decide)

end Witnesses

end Papers.arxiv_2610_25569
