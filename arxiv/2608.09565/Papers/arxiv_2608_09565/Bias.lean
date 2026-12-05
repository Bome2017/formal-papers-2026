module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Faraz Ul Abrar, Nicolò Michelusi,
   Erik G. Larsson, "Distributed Optimization with Streaming Data: A Temporal Weighting
   Perspective", arXiv:2608.09565 (v1), https://arxiv.org/abs/2608.09565. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Papers.arxiv_2608_09565.Boundedness

import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Fixed-Point Bias Bounds and Network Topology Factors

Complete formalization of Proposition 1 (`\label{prop:bias_bound}`, `\label{eq:bias_bound}`,
`\label{eq:topology_factor_bias}`) and its homogeneous and complete-graph corollaries in
`arXiv:2608.09565v1` under standard Lean axioms.

## Source correspondence

- `pinv_eq_hermitianPseudoInverse`, `one_sub_mixingMatrix_pinv_mulVec_one`,
  `one_sub_mixingMatrix_pinv_mul_self`, `one_sub_mixingMatrix_mul_pinv`,
  `liftedMatrix_one_sub_pinv_eq`, `l2_opNorm_liftedMatrix_one_sub_pinv_mul_le`,
  `l2_opNorm_liftedMatrix_one_sub_pinv_mul_eq`, `l2_opNorm_liftedMatrix_one_sub_pinv_le`:
  pseudoinverse identities (`\label{subsec:bias_term}`).
- `topologyFactor_nonneg`, `l2_opNorm_one_sub_pinv_eq_inv_one_sub_secondEigenvalue`,
  `topologyFactor_one_eq_inv_one_sub_secondEigenvalue`, `topologyFactor_one_pos`:
  second-eigenvalue formula for $\Lambda_1$ (`\label{eq:topology_factor_bias}`).
- `isMixingMatrix_completeConsensus`, `one_sub_completeConsensus_pinv`,
  `topologyFactor_completeConsensus_one`, `topologyFactor_completeConsensus_self`:
  complete-graph mixing matrix and topology factors (`\label{subsec:bias_term}`).
- `norm_fixedPoint_sub_stackedGlobalMinimizer_le_of_mul_le`,
  `norm_fixedPoint_sub_stackedGlobalMinimizer_le_of_le_div`,
  `norm_fixedPoint_sub_stackedGlobalMinimizer_le`, `bias_bound_compact`,
  `gradient_stackedWeightedLoss_minimizer_eq_zero_of_identical_losses`,
  `fixedPoint_eq_stackedGlobalMinimizer_of_identical_losses`,
  `fixedPoint_eq_stackedGlobalMinimizer_completeConsensus_diffusion`:
  Proposition 1 bias bounds and zero-bias corollaries (`\label{prop:bias_bound}`).
-/

public section

namespace Papers.arxiv_2608_09565

open scoped Matrix Kronecker InnerProductSpace

variable {N d : ℕ}

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (B * A).toEuclideanLin x = B.toEuclideanLin (A.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_add_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (B + A).toEuclideanLin x = B.toEuclideanLin x + A.toEuclideanLin x := by
  ext i; simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_sub_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (B - A).toEuclideanLin x = B.toEuclideanLin x - A.toEuclideanLin x := by
  ext i; simp [Matrix.toLpLin_apply]

private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) (x y : EuclideanSpace ℝ ι) :
    ⟪S.toEuclideanLin x, y⟫_ℝ = ⟪x, S.toEuclideanLin y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq]

private lemma norm_sq_eq_sum_repr_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i : ι, ⟪b i, x⟫_ℝ ^ 2 := by
  rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]; simp [OrthonormalBasis.repr_apply_apply]

/-! ### Symmetric and Kronecker-lifted pseudoinverse identities -/

section PseudoinverseIdentities

open scoped Matrix.Norms.L2Operator

/-- For any real Hermitian matrix, the algebraic Moore–Penrose pseudoinverse `A.pinv` coincides
with the spectral pseudoinverse `A.hermitianPseudoInverse`. -/
theorem pinv_eq_hermitianPseudoInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A.pinv = A.hermitianPseudoInverse :=
  Matrix.eq_hermitianPseudoInverse_of_penrose hA A.mul_pinv_mul_self
    A.pinv_mul_self_mul_pinv A.isHermitian_mul_pinv A.isHermitian_pinv_mul

private lemma commute_pinv_of_isHermitian {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : A * A.pinv = A.pinv * A := by
  classical
  rw [pinv_eq_hermitianPseudoInverse hA]; exact (Matrix.commute_hermitianPseudoInverse A).eq

private lemma isHermitian_one_sub_mixingMatrix [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) : (1 - M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub hM.isSymm)

private lemma isSymm_one_sub_pinv [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) : (1 - M).pinv.IsSymm := by
  rw [pinv_eq_hermitianPseudoInverse (isHermitian_one_sub_mixingMatrix hM)]
  exact Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_hermitianPseudoInverse _)

private lemma one_sub_mixingMatrix_mulVec_one [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) : (1 - M) *ᵥ 1 = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hM.mulVec_one, sub_self]

/-- The Moore–Penrose pseudoinverse $(\mathbf{I}_N - \mathbf{M})^\dagger$ annihilates the
all-ones vector $\mathbf{1}_N$. -/
theorem one_sub_mixingMatrix_pinv_mulVec_one [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) :
    (1 - M).pinv *ᵥ 1 = 0 := by
  let L := 1 - M
  have hcomm := commute_pinv_of_isHermitian (isHermitian_one_sub_mixingMatrix hM)
  calc L.pinv *ᵥ 1 = (L.pinv * L * L.pinv) *ᵥ 1 := by rw [L.pinv_mul_self_mul_pinv]
    _ = (L.pinv * (L.pinv * L)) *ᵥ 1 := by rw [Matrix.mul_assoc, hcomm]
    _ = (L.pinv * L.pinv) *ᵥ (L *ᵥ 1) := by rw [← Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = 0 := by rw [one_sub_mixingMatrix_mulVec_one hM, Matrix.mulVec_zero]

private lemma toEuclideanLin_one_sub_eigenvector [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) (i : Fin N) :
    (1 - M).toEuclideanLin (hM.isHermitian.eigenvectorBasis i) =
      (1 - hM.isHermitian.eigenvalues i) • hM.isHermitian.eigenvectorBasis i := by
  ext j
  have hm := congr_fun (hM.isHermitian.mulVec_eigenvectorBasis i) j
  simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hm ⊢
  rw [hm]; ring

private lemma one_sub_mixingMatrix_eigenvector_of_eq_one [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsMixingMatrix M) (i : Fin N)
    (hμ : hM.isHermitian.eigenvalues i = 1) :
    (Matrix.consensusProjMatrix (Fin N)).toEuclideanLin (hM.isHermitian.eigenvectorBasis i) =
        0 ∧
      ((1 - M) * (1 - M).pinv).toEuclideanLin (hM.isHermitian.eigenvectorBasis i) = 0 ∧
      (1 - M).pinv.toEuclideanLin (hM.isHermitian.eigenvectorBasis i) = 0 := by
  let u := hM.isHermitian.eigenvectorBasis i
  obtain ⟨c, hc⟩ := hM.eq_const_of_mulVec_eq u.ofLp
    (by simpa [u, hμ] using hM.isHermitian.mulVec_eigenvectorBasis i)
  have hpinv_v : (1 - M).pinv *ᵥ u.ofLp = 0 := by
    have hconst : u.ofLp = c • (1 : Fin N → ℝ) := by ext j; simp [hc]
    rw [hconst, Matrix.mulVec_smul, one_sub_mixingMatrix_pinv_mulVec_one hM, smul_zero]
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;>
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_zero, Pi.zero_apply]
  · rw [hc, Matrix.consensusProjMatrix_mulVec_const, Pi.zero_apply]
  · rw [← Matrix.mulVec_mulVec, hpinv_v, Matrix.mulVec_zero, Pi.zero_apply]
  · rw [hpinv_v, Pi.zero_apply]

private lemma one_sub_mixingMatrix_eigenvector_of_ne_one [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsMixingMatrix M) (i : Fin N)
    (hμ : hM.isHermitian.eigenvalues i ≠ 1) :
    (Matrix.consensusProjMatrix (Fin N)).toEuclideanLin (hM.isHermitian.eigenvectorBasis i) =
        hM.isHermitian.eigenvectorBasis i ∧
      ((1 - M) * (1 - M).pinv).toEuclideanLin (hM.isHermitian.eigenvectorBasis i) =
        hM.isHermitian.eigenvectorBasis i ∧
      (1 - M).pinv.toEuclideanLin (hM.isHermitian.eigenvectorBasis i) =
        (1 - hM.isHermitian.eigenvalues i)⁻¹ • hM.isHermitian.eigenvectorBasis i := by
  let L := 1 - M; let u := hM.isHermitian.eigenvectorBasis i
  have h1μ : 1 - hM.isHermitian.eigenvalues i ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
  let u₁ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 1
  have hLu₁ : L.toEuclideanLin u₁ = 0 := by
    ext j; rw [Matrix.toLpLin_apply]; exact congr_fun (one_sub_mixingMatrix_mulVec_one hM) j
  have h0 : (1 - hM.isHermitian.eigenvalues i) * ⟪u₁, u⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← toEuclideanLin_one_sub_eigenvector hM i,
      ← inner_toEuclideanLin_symm (Matrix.isSymm_one.sub hM.isSymm), hLu₁, inner_zero_left]
  have hsum : ∑ k : Fin N, u.ofLp k = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, u₁] using
      (mul_eq_zero.mp h0).resolve_left h1μ
  have hP : (Matrix.consensusProjMatrix (Fin N)).toEuclideanLin u = u := by
    ext j; simp [Matrix.toLpLin_apply, Matrix.consensusProjMatrix_mulVec_apply, hsum]
  have hproj : (L * L.pinv).toEuclideanLin u = u := by
    refine (smul_right_inj h1μ).mp ?_
    rw [← map_smul, ← toEuclideanLin_one_sub_eigenvector hM i, ← toEuclideanLin_mul_apply]
    change (L * L.pinv * L).toEuclideanLin u = L.toEuclideanLin u; rw [L.mul_pinv_mul_self]
  have hpinv : L.pinv.toEuclideanLin u = (1 - hM.isHermitian.eigenvalues i)⁻¹ • u := by
    have hsmul : (1 - hM.isHermitian.eigenvalues i) • (L.pinv.toEuclideanLin u) = u := by
      rw [← map_smul, ← toEuclideanLin_one_sub_eigenvector hM i, ← toEuclideanLin_mul_apply]
      change (L.pinv * L).toEuclideanLin u = u
      rw [← commute_pinv_of_isHermitian (isHermitian_one_sub_mixingMatrix hM), hproj]
    calc L.pinv.toEuclideanLin u
        = ((1 - hM.isHermitian.eigenvalues i)⁻¹ * (1 - hM.isHermitian.eigenvalues i)) •
            L.pinv.toEuclideanLin u := by rw [inv_mul_cancel₀ h1μ, one_smul]
      _ = (1 - hM.isHermitian.eigenvalues i)⁻¹ • u := by rw [mul_smul, hsmul]
  exact ⟨hP, hproj, hpinv⟩

/-- Right range-projector identity
$(\mathbf{I}_N - \mathbf{M})(\mathbf{I}_N - \mathbf{M})^\dagger = \mathbf{\Pi}_N$
onto the consensus-orthogonal subspace. -/
theorem one_sub_mixingMatrix_mul_pinv [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) :
    (1 - M) * (1 - M).pinv = Matrix.consensusProjMatrix (Fin N) := by
  apply Matrix.toEuclideanLin.injective; ext x : 1
  let hH := hM.isHermitian; have hx := hH.eigenvectorBasis.sum_repr' x
  conv_lhs => rw [← hx, map_sum]
  conv_rhs => rw [← hx, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul]
  by_cases hμ : hH.eigenvalues i = 1
  · rw [(one_sub_mixingMatrix_eigenvector_of_eq_one hM i hμ).2.1,
      (one_sub_mixingMatrix_eigenvector_of_eq_one hM i hμ).1]
  · rw [(one_sub_mixingMatrix_eigenvector_of_ne_one hM i hμ).2.1,
      (one_sub_mixingMatrix_eigenvector_of_ne_one hM i hμ).1]

/-- Left range-projector identity
$(\mathbf{I}_N - \mathbf{M})^\dagger(\mathbf{I}_N - \mathbf{M}) = \mathbf{\Pi}_N$
onto the consensus-orthogonal subspace. -/
theorem one_sub_mixingMatrix_pinv_mul_self [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) :
    (1 - M).pinv * (1 - M) = Matrix.consensusProjMatrix (Fin N) := by
  rw [← commute_pinv_of_isHermitian (isHermitian_one_sub_mixingMatrix hM),
    one_sub_mixingMatrix_mul_pinv hM]

private lemma liftedMatrix_pinv (d : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    (liftedMatrix d A).pinv = liftedMatrix d A.pinv := by
  have hH : ∀ {B : Matrix (Fin N) (Fin N) ℝ}, B.IsHermitian → (liftedMatrix d B).IsHermitian :=
    fun hB ↦ Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_liftedMatrix d (Matrix.isHermitian_iff_isSymm.mp hB))
  symm; refine Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [← liftedMatrix_mul, A.mul_pinv_mul_self, A.pinv_mul_self_mul_pinv]
  · exact hH A.isHermitian_mul_pinv
  · exact hH A.isHermitian_pinv_mul

/-- Kronecker lifting commutes with the Moore–Penrose pseudoinverse on
$\mathbf{I}_N - \mathbf{M}$:
$(\mathbf{I}_{Nd} - \overline{\mathbf{M}})^\dagger =
(\mathbf{I}_N - \mathbf{M})^\dagger \otimes \mathbf{I}_d$. -/
theorem liftedMatrix_one_sub_pinv_eq (d : ℕ) (M : Matrix (Fin N) (Fin N) ℝ) :
    (1 - liftedMatrix d M).pinv = liftedMatrix d (1 - M).pinv := by
  rw [← liftedMatrix_one N d, ← liftedMatrix_sub, liftedMatrix_pinv]

/-- Operator-norm bound $\|(\mathbf{I}_{Nd} - \overline{\mathbf{M}})^\dagger\|_2 \le
\|(\mathbf{I}_N - \mathbf{M})^\dagger\|_2$. -/
theorem l2_opNorm_liftedMatrix_one_sub_pinv_le (d : ℕ) (M : Matrix (Fin N) (Fin N) ℝ) :
    ‖(1 - liftedMatrix d M).pinv‖ ≤ ‖(1 - M).pinv‖ := by
  rw [liftedMatrix_one_sub_pinv_eq]; exact l2_opNorm_liftedMatrix_le d (1 - M).pinv

/-- Operator-norm bound
$\|(\mathbf{I}_{Nd} - \overline{\mathbf{M}})^\dagger \overline{\mathbf{Z}}\|_2 \le
\|(\mathbf{I}_N - \mathbf{M})^\dagger \mathbf{Z}\|_2$. -/
theorem l2_opNorm_liftedMatrix_one_sub_pinv_mul_le (d : ℕ) (M Z : Matrix (Fin N) (Fin N) ℝ) :
    ‖(1 - liftedMatrix d M).pinv * liftedMatrix d Z‖ ≤ ‖(1 - M).pinv * Z‖ := by
  rw [liftedMatrix_one_sub_pinv_eq, ← liftedMatrix_mul]
  exact l2_opNorm_liftedMatrix_le d ((1 - M).pinv * Z)

/-- Exact operator-norm preservation
$\|(\mathbf{I}_{Nd} - \overline{\mathbf{M}})^\dagger \overline{\mathbf{Z}}\|_2 =
\|(\mathbf{I}_N - \mathbf{M})^\dagger \mathbf{Z}\|_2$ when $d \ge 1$. -/
theorem l2_opNorm_liftedMatrix_one_sub_pinv_mul_eq (d : ℕ) [NeZero d]
    (M Z : Matrix (Fin N) (Fin N) ℝ) :
    ‖(1 - liftedMatrix d M).pinv * liftedMatrix d Z‖ = ‖(1 - M).pinv * Z‖ := by
  rw [liftedMatrix_one_sub_pinv_eq, ← liftedMatrix_mul]
  exact l2_opNorm_liftedMatrix_eq d ((1 - M).pinv * Z)

end PseudoinverseIdentities

/-! ### Network topology factors and spectral characterization -/

section TopologyFactors

open scoped Matrix.Norms.L2Operator

/-- Nonnegativity $0 \le \Lambda_Z$ of the network topology factor. -/
theorem topologyFactor_nonneg (M Z : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ topologyFactor M Z := by
  rw [topologyFactor_def]; split_ifs <;> positivity

private lemma eigenvalue_le_secondEigenvalue_of_ne_one [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) (hN : 2 ≤ N) {i : Fin N}
    (hμ : hM.isHermitian.eigenvalues i ≠ 1) :
    hM.isHermitian.eigenvalues i ≤ secondEigenvalue M hM.isHermitian hN := by
  let hH := hM.isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let k := e.symm i
  have hik : hH.eigenvalues i = hH.eigenvalues₀ k := by
    have hek : hH.eigenvalues (e k) = hH.eigenvalues₀ k := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    simpa [k] using hek
  have hk0 : k.val ≠ 0 := fun h0 ↦
    hμ (hik.trans ((Fin.ext h0 : k = ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos N⟩) ▸
      hM.largest_eigenvalue_eq_one))
  rw [hik, secondEigenvalue_def]
  exact hH.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (by dsimp; omega))

/-- Spectral norm identity $\|(\mathbf{I}_N - \mathbf{M})^\dagger\|_2 =
1 / (1 - \lambda_2(\mathbf{M}))$ for any mixing matrix on $N \ge 2$ agents. -/
theorem l2_opNorm_one_sub_pinv_eq_inv_one_sub_secondEigenvalue [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsMixingMatrix M) (hN : 2 ≤ N) :
    ‖(1 - M).pinv‖ = 1 / (1 - secondEigenvalue M hM.isHermitian hN) := by
  let hH := hM.isHermitian; let L := 1 - M; let lam2 := secondEigenvalue M hH hN
  have hlam2_lt : lam2 < 1 := hM.secondEigenvalue_lt_one hN
  have h1lam2 : 0 < 1 - lam2 := sub_pos.mpr hlam2_lt
  rw [one_div]; refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr h1lam2.le) fun x ↦ ?_
    have hsq : ‖L.pinv.toEuclideanLin x‖ ^ 2 ≤ ((1 - lam2)⁻¹ * ‖x‖) ^ 2 := by
      rw [norm_sq_eq_sum_repr_sq hH.eigenvectorBasis, mul_pow,
        norm_sq_eq_sum_repr_sq hH.eigenvectorBasis x, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← inner_toEuclideanLin_symm (isSymm_one_sub_pinv hM)]
      by_cases hμ : hH.eigenvalues i = 1
      · rw [(one_sub_mixingMatrix_eigenvector_of_eq_one hM i hμ).2.2, inner_zero_left,
          zero_pow two_ne_zero]; positivity
      · rw [(one_sub_mixingMatrix_eigenvector_of_ne_one hM i hμ).2.2, real_inner_smul_left,
          mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hinv := inv_anti₀ h1lam2
          (sub_le_sub_left (eigenvalue_le_secondEigenvalue_of_ne_one hM hN hμ) 1)
        exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hM.eigenvalue_le_one i])) hinv 2
    simpa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr h1lam2.le) (norm_nonneg x))] using
      Real.sqrt_le_sqrt hsq
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
    let k₁ : Fin (Fintype.card (Fin N)) := ⟨1, by rw [Fintype.card_fin]; exact hN⟩
    let i₁ := e k₁; let v := hH.eigenvectorBasis i₁
    have hμ₁ : hH.eigenvalues i₁ = lam2 := by
      simp [Matrix.IsHermitian.eigenvalues, lam2, secondEigenvalue_def, e, i₁, k₁]
    obtain ⟨_, _, hlv⟩ := one_sub_mixingMatrix_eigenvector_of_ne_one hM i₁ (hμ₁ ▸ hlam2_lt.ne)
    have hnorm_v : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₁
    have hnorm_lv : ‖L.pinv.toEuclideanLin v‖ = (1 - lam2)⁻¹ := by
      rw [show L.pinv.toEuclideanLin v = (1 - lam2)⁻¹ • v by simpa [L, v, hμ₁] using hlv,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1lam2), hnorm_v, mul_one]
    have hle := norm_toEuclideanLin_le L.pinv v
    rwa [hnorm_lv, hnorm_v, mul_one] at hle

/-- Closed-form DGD topology factor $\Lambda_1 = 1 / (1 - \lambda_2(\mathbf{M}))$
for $N \ge 2$. -/
theorem topologyFactor_one_eq_inv_one_sub_secondEigenvalue [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsMixingMatrix M) (hN : 2 ≤ N) :
    topologyFactor M 1 = 1 / (1 - secondEigenvalue M hM.isHermitian hN) := by
  rw [topologyFactor_one]; exact l2_opNorm_one_sub_pinv_eq_inv_one_sub_secondEigenvalue hM hN

/-- Strict positivity $0 < \Lambda_1$ of the DGD topology factor whenever $N \ge 2$. -/
theorem topologyFactor_one_pos [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) (hN : 2 ≤ N) :
    0 < topologyFactor M 1 := by
  rw [topologyFactor_one_eq_inv_one_sub_secondEigenvalue hM hN]
  exact one_div_pos.mpr (sub_pos.mpr (hM.secondEigenvalue_lt_one hN))

/-! ### Complete-graph mixing matrix and topology factors -/

/-- The complete-graph uniform averaging matrix $\frac{1}{N}\mathbf{1}_N\mathbf{1}_N^\top$
satisfies `IsMixingMatrix`. -/
theorem isMixingMatrix_completeConsensus [NeZero N] :
    IsMixingMatrix (Matrix.completeConsensus (Fin N)) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_completeConsensus (Fin N))
  have heig : ∀ i : Fin N, hH.eigenvalues i = 1 ∨ hH.eigenvalues i = 0 := fun i ↦ by
    have hv_ne : (hH.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
      have hnorm := hH.eigenvectorBasis.orthonormal.1 i
      have hv0 : hH.eigenvectorBasis i = 0 := by ext j; exact congr_fun h0 j
      simp [hv0] at hnorm
    exact (Matrix.exists_mulVec_eq_smul_completeConsensus_iff (hH.eigenvalues i)).mp
      ⟨_, hv_ne, hH.mulVec_eigenvectorBasis i⟩ |>.imp id (fun h ↦ h.2)
  refine IsMixingMatrix.of_eigenvalues (Matrix.isSymm_completeConsensus (Fin N))
    Matrix.completeConsensus_mulVec_one (fun v hv ↦ ⟨(N : ℝ)⁻¹ * ∑ j, v j, funext fun i ↦ by
      simpa using (congr_fun hv i).symm.trans (Matrix.completeConsensus_mulVec_apply v i)⟩)
    (fun i ↦ by rcases heig i with h1 | h0 <;> linarith)
    (fun i ↦ by rcases heig i with h1 | h0 <;> linarith)

/-- The complete-graph Laplacian $\mathbf{I}_N - \frac{1}{N}\mathbf{1}_N\mathbf{1}_N^\top$ is
an orthogonal projector and equals its own Moore–Penrose pseudoinverse. -/
theorem one_sub_completeConsensus_pinv :
    (1 - Matrix.completeConsensus (Fin N)).pinv = 1 - Matrix.completeConsensus (Fin N) := by
  have heq : 1 - Matrix.completeConsensus (Fin N) = Matrix.consensusProjMatrix (Fin N) := by
    rw [Matrix.completeConsensus_eq_one_sub_consensusProjMatrix, sub_sub_cancel]
  rw [heq]; refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.consensusProjMatrix_mul_self, Matrix.isSymm_consensusProjMatrix]

/-- Complete-graph DGD topology factor $\Lambda_1 = 1$ for $N \ge 2$. -/
theorem topologyFactor_completeConsensus_one [NeZero N] (hN : 2 ≤ N) :
    topologyFactor (Matrix.completeConsensus (Fin N)) 1 = 1 := by
  rw [topologyFactor_one, one_sub_completeConsensus_pinv]
  have heq : 1 - Matrix.completeConsensus (Fin N) = Matrix.consensusProjMatrix (Fin N) := by
    rw [Matrix.completeConsensus_eq_one_sub_consensusProjMatrix, sub_sub_cancel]
  rw [heq]; let P := Matrix.consensusProjMatrix (Fin N)
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖P.toEuclideanLin x‖ ≤ 1 * ‖x‖
    have hidem : ‖P.toEuclideanLin x‖ ^ 2 = ⟪P.toEuclideanLin x, x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq,
        inner_toEuclideanLin_symm Matrix.isSymm_consensusProjMatrix,
        ← toEuclideanLin_mul_apply, Matrix.consensusProjMatrix_mul_self, real_inner_comm]
    nlinarith [norm_nonneg (P.toEuclideanLin x), norm_nonneg x,
      real_inner_le_norm (P.toEuclideanLin x) x]
  · let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, hN⟩
    have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
    let v : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 (Pi.single i₀ (1 : ℝ) - Pi.single i₁ (1 : ℝ))
    have hPv : P.toEuclideanLin v = v := by
      ext j; simp [P, Matrix.toLpLin_apply, Matrix.consensusProjMatrix_mulVec_apply,
        v, Finset.sum_sub_distrib]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ by
      have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin N) ↦ z.ofLp i₀) hv0
      simp [v, Pi.single_eq_of_ne hne] at h0
    have hle := norm_toEuclideanLin_le P v; rw [hPv] at hle
    exact le_of_mul_le_mul_right (by simpa [one_mul] using hle) hv_pos

/-- Complete-graph ATC diffusion topology factor $\Lambda_{\mathbf{M}} = 0$. -/
theorem topologyFactor_completeConsensus_self :
    topologyFactor (Matrix.completeConsensus (Fin N)) (Matrix.completeConsensus (Fin N)) = 0 := by
  rw [topologyFactor_def]; split_ifs with h1
  · rw [one_sub_completeConsensus_pinv, h1, sub_self, norm_zero]
  · rw [one_sub_completeConsensus_pinv, sub_mul, one_mul, Matrix.completeConsensus_mul_self,
      sub_self, norm_zero, mul_zero]

end TopologyFactors

/-! ### Proposition 1 fixed-point bias bounds and zero-bias corollaries -/

section BiasBounds

open scoped Matrix.Norms.L2Operator

variable {M Z : Matrix (Fin N) (Fin N) ℝ} {ℓ : Fin N → ℕ → LocalVec d → ℝ}
  {a : ℕ → ℕ → ℝ} {C μ L η : ℝ}

private noncomputable def sliceProj (j : Fin d) (z : StackedVec N d) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun n ↦ z.ofLp (n, j))

private lemma norm_sq_eq_sum_sliceProj (z : StackedVec N d) :
    ‖z‖ ^ 2 = ∑ j : Fin d, ‖sliceProj j z‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, sliceProj]; rw [Fintype.sum_prod_type_right]

private lemma sliceProj_toEuclideanLin_liftedMatrix (A : Matrix (Fin N) (Fin N) ℝ)
    (j : Fin d) (z : StackedVec N d) :
    sliceProj j ((liftedMatrix d A).toEuclideanLin z) = A.toEuclideanLin (sliceProj j z) := by
  ext n; simp [sliceProj, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    liftedMatrix_def, Matrix.kroneckerMap_apply, Matrix.one_apply]

private lemma inner_toEuclideanLin_liftedMatrix (A : Matrix (Fin N) (Fin N) ℝ)
    (z : StackedVec N d) :
    ⟪(liftedMatrix d A).toEuclideanLin z, z⟫_ℝ =
      ∑ j : Fin d, ⟪A.toEuclideanLin (sliceProj j z), sliceProj j z⟫_ℝ := by
  simp_rw [← sliceProj_toEuclideanLin_liftedMatrix, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, sliceProj]
  rw [Fintype.sum_prod_type_right]

private lemma toEuclideanLin_lifted_completeConsensus (z : StackedVec N d) :
    (liftedMatrix d (Matrix.completeConsensus (Fin N))).toEuclideanLin z =
      consensusVec N ((N : ℝ)⁻¹ • ∑ m : Fin N, blockProj m z) := by
  apply ext_blockProj; intro n
  simp [blockProj_toEuclideanLin_liftedMatrix, blockProj_consensusVec, Finset.smul_sum,
    Matrix.completeConsensus_apply]

private lemma completeConsensus_mul_of_isMixingMatrix [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) :
    Matrix.completeConsensus (Fin N) * M = Matrix.completeConsensus (Fin N) := by
  ext i j
  have hcol : ∑ k : Fin N, M k j = 1 := by
    simpa [Matrix.vecMul, dotProduct] using congr_fun hM.one_vecMul j
  simp [Matrix.mul_apply, Matrix.completeConsensus_apply, ← Finset.mul_sum, hcol]

private lemma isMixingMatrix_mul_completeConsensus [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) :
    M * Matrix.completeConsensus (Fin N) = Matrix.completeConsensus (Fin N) := by
  have ht := congrArg Matrix.transpose (completeConsensus_mul_of_isMixingMatrix hM)
  simpa only [Matrix.transpose_mul, Matrix.transpose_completeConsensus, hM.isSymm.eq] using ht

private lemma le_div_of_mul_sq_le_mul {μ a b : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : μ * a ^ 2 ≤ b * a) : a ≤ b / μ := by
  rw [le_div_iff₀' hμ]
  rcases eq_or_lt_of_le ha with h0 | hpos
  · rwa [← h0, mul_zero]
  · exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using h) hpos

private lemma meanHessian_spectral_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hA_symm : A.IsSymm)
    (hA_lo : (A - μ • 1).PosSemidef) (hA_hi : (L • 1 - A).PosSemidef)
    (z : EuclideanSpace ℝ ι) :
    μ * ‖z‖ ^ 2 ≤ ⟪z, A.toEuclideanLin z⟫_ℝ ∧
      ‖A.toEuclideanLin z‖ ≤ L * ‖z‖ ∧
      ‖A.toEuclideanLin z‖ ^ 2 ≤ L * ⟪z, A.toEuclideanLin z⟫_ℝ := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hray : ∀ y : EuclideanSpace ℝ ι,
      μ * ‖y‖ ^ 2 ≤ ⟪A.toEuclideanLin y, y⟫_ℝ ∧ ⟪A.toEuclideanLin y, y⟫_ℝ ≤ L * ‖y‖ ^ 2 := by
    intro y
    have hnorm : y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
      have h := real_inner_self_eq_norm_sq y
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    have h0_lo := hA_lo.dotProduct_mulVec_nonneg y.ofLp
    have h0_hi := hA_hi.dotProduct_mulVec_nonneg y.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hnorm, sub_nonneg] at h0_lo h0_hi
    exact ⟨by simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply] using h0_lo,
      by simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply] using h0_hi⟩
  refine ⟨by rw [← inner_toEuclideanLin_symm hA_symm]; exact (hray z).1, ?_, ?_⟩
  · have hA_op := Optimization.l2_opNorm_le_max_abs_of_rayleigh_sandwich hA_symm hray
    rw [abs_of_pos hμ, abs_of_pos hL, max_eq_right hμL] at hA_op
    exact (norm_toEuclideanLin_le A z).trans (mul_le_mul_of_nonneg_right hA_op (norm_nonneg z))
  · let hH := Matrix.isHermitian_iff_isSymm.mpr hA_symm
    let c : ι → ℝ := fun i ↦ ⟪hH.eigenvectorBasis i, z⟫_ℝ
    have heig : ∀ i, A.toEuclideanLin (hH.eigenvectorBasis i) =
        hH.eigenvalues i • hH.eigenvectorBasis i := fun i ↦ by
      ext j; simpa [Matrix.toLpLin_apply] using congr_fun (hH.mulVec_eigenvectorBasis i) j
    have hinner : ⟪z, A.toEuclideanLin z⟫_ℝ = ∑ i, hH.eigenvalues i * c i ^ 2 := by
      conv_lhs => rw [← hH.eigenvectorBasis.sum_repr' z]
      exact (hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis c).trans
        (by simp [Real.norm_eq_abs])
    have hAz_sq : ‖A.toEuclideanLin z‖ ^ 2 = ∑ i, (hH.eigenvalues i) ^ 2 * c i ^ 2 := by
      rw [norm_sq_eq_sum_repr_sq hH.eigenvectorBasis]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← inner_toEuclideanLin_symm hA_symm, heig i, real_inner_smul_left, mul_pow]
    rw [hAz_sq, hinner, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hv_n : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hrv := hray (hH.eigenvectorBasis i)
    simp only [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_n, one_pow,
      mul_one] at hrv
    calc (hH.eigenvalues i) ^ 2 * c i ^ 2 = hH.eigenvalues i * (hH.eigenvalues i * c i ^ 2) := by
          ring
      _ ≤ L * (hH.eigenvalues i * c i ^ 2) :=
          mul_le_mul_of_nonneg_right hrv.2 (mul_nonneg (hμ.le.trans hrv.1) (sq_nonneg _))

private lemma norm_sq_le_pinv_mul_inner_one_sub [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsMixingMatrix M) (x : EuclideanSpace ℝ (Fin N))
    (hxP : (Matrix.consensusProjMatrix (Fin N)).toEuclideanLin x = x) :
    ‖x‖ ^ 2 ≤ ‖(1 - M).pinv‖ * ⟪(1 - M).toEuclideanLin x, x⟫_ℝ := by
  let hH := hM.isHermitian; let L := 1 - M
  let c : Fin N → ℝ := fun i ↦ ⟪hH.eigenvectorBasis i, x⟫_ℝ
  have hnorm_x : ‖x‖ ^ 2 = ∑ i, c i ^ 2 := norm_sq_eq_sum_repr_sq hH.eigenvectorBasis x
  have hMx : ⟪M.toEuclideanLin x, x⟫_ℝ = ∑ i, hH.eigenvalues i * c i ^ 2 := by
    rw [real_inner_comm]; conv_lhs => rw [← hH.eigenvectorBasis.sum_repr' x]
    exact (hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis c).trans
      (by simp [Real.norm_eq_abs])
  have hinner : ⟪L.toEuclideanLin x, x⟫_ℝ = ∑ i, (1 - hH.eigenvalues i) * c i ^ 2 := by
    rw [toEuclideanLin_sub_apply, Matrix.toLpLin_one, LinearMap.id_apply, inner_sub_left,
      real_inner_self_eq_norm_sq, hnorm_x, hMx, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnorm_x, hinner, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hμ : hH.eigenvalues i = 1
  · obtain ⟨hP_ui, _, _⟩ := one_sub_mixingMatrix_eigenvector_of_eq_one hM i hμ
    have hci : c i = 0 := by
      dsimp only [c]; rw [← hxP, ← inner_toEuclideanLin_symm
        Matrix.isSymm_consensusProjMatrix, hP_ui, inner_zero_left]
    simp [hci]
  · obtain ⟨_, _, hpinv_ui⟩ := one_sub_mixingMatrix_eigenvector_of_ne_one hM i hμ
    have h1μ_pos : 0 < 1 - hH.eigenvalues i :=
      sub_pos.mpr (lt_of_le_of_ne (hM.eigenvalue_le_one i) hμ)
    have hinv_le : (1 - hH.eigenvalues i)⁻¹ ≤ ‖L.pinv‖ := by
      have hv_n : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have hle := norm_toEuclideanLin_le L.pinv (hH.eigenvectorBasis i)
      rwa [hpinv_ui, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1μ_pos),
        hv_n, mul_one, mul_one] at hle
    calc c i ^ 2 = (1 - hH.eigenvalues i)⁻¹ * ((1 - hH.eigenvalues i) * c i ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1μ_pos.ne', one_mul]
      _ ≤ ‖L.pinv‖ * ((1 - hH.eigenvalues i) * c i ^ 2) :=
          mul_le_mul_of_nonneg_right hinv_le (mul_nonneg h1μ_pos.le (sq_nonneg _))

private lemma lifted_completeConsensus_decomp (err : StackedVec N d) :
    (liftedMatrix d (Matrix.completeConsensus (Fin N))).toEuclideanLin err +
      (liftedMatrix d (Matrix.consensusProjMatrix (Fin N))).toEuclideanLin err = err := by
  have hCP : Matrix.completeConsensus (Fin N) + Matrix.consensusProjMatrix (Fin N) = 1 := by
    rw [Matrix.completeConsensus_eq_one_sub_consensusProjMatrix]; abel
  rw [← toEuclideanLin_add_apply, ← liftedMatrix_add, hCP, liftedMatrix_one,
    Matrix.toLpLin_one, LinearMap.id_apply]

private lemma bias_meanHessian_setup [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) {t : ℕ} (ht : 1 ≤ t)
    (hZ : Z = 1 ∨ Z = M) :
    let wTilde := fixedPoint M Z ℓ a η t; let wStar := stackedGlobalMinimizer ℓ a t
    let err := wTilde - wStar; let gTilde := gradient (stackedWeightedLoss ℓ a t) wTilde
    let gStar := gradient (stackedWeightedLoss ℓ a t) wStar
    let errPerp := (liftedMatrix d (Matrix.consensusProjMatrix (Fin N))).toEuclideanLin err
    ∃ A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ,
      A.IsSymm ∧ (A - μ • 1).PosSemidef ∧ (L • 1 - A).PosSemidef ∧
      gTilde - gStar = A.toEuclideanLin err ∧
      (1 - liftedMatrix d M).toEuclideanLin err =
        -(η • (liftedMatrix d Z).toEuclideanLin gTilde) ∧
      (liftedMatrix d (Matrix.completeConsensus (Fin N))).toEuclideanLin gStar = 0 ∧
      ⟪err, A.toEuclideanLin err⟫_ℝ = ⟪errPerp, A.toEuclideanLin err⟫_ℝ ∧
      ‖err‖ ≤ condNumber μ L * ‖errPerp‖ := by
  let wTilde := fixedPoint M Z ℓ a η t; let wStar := stackedGlobalMinimizer ℓ a t
  let err := wTilde - wStar; let gTilde := gradient (stackedWeightedLoss ℓ a t) wTilde
  let gStar := gradient (stackedWeightedLoss ℓ a t) wStar
  let CBar := liftedMatrix d (Matrix.completeConsensus (Fin N)); let LBar := 1 - liftedMatrix d M
  let errPar := CBar.toEuclideanLin err
  let errPerp := (liftedMatrix d (Matrix.consensusProjMatrix (Fin N))).toEuclideanLin err
  have hη_pos : 0 < η := (isContractiveStepsize_iff.mp hη).1
  have hCM := completeConsensus_mul_of_isMixingMatrix hM
  have hCZ : Matrix.completeConsensus (Fin N) * Z = Matrix.completeConsensus (Fin N) := by
    rcases hZ with rfl | rfl; exacts [Matrix.mul_one _, hCM]
  have hCBar_gStar : CBar.toEuclideanLin gStar = 0 := by
    rw [toEuclideanLin_lifted_completeConsensus,
      sum_blockProj_gradient_stackedGlobalMinimizer hℓ ha ht, smul_zero, consensusVec_zero]
  have hCBar_gTilde : CBar.toEuclideanLin gTilde = 0 := by
    have h1 : CBar * LBar = 0 := by
      dsimp only [CBar, LBar]; rw [← liftedMatrix_one N d, ← liftedMatrix_sub, ← liftedMatrix_mul,
        mul_sub, mul_one, hCM, sub_self, liftedMatrix_zero]
    have h2 : CBar * liftedMatrix d Z = CBar := by dsimp only [CBar]; rw [← liftedMatrix_mul, hCZ]
    have h0 := congr_arg CBar.toEuclideanLin (fixedPoint_linear_relation hM hℓ ha hη ht)
    rw [map_add, map_smul, map_zero, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      h1, h2, map_zero Matrix.toEuclideanLin, LinearMap.zero_apply, zero_add] at h0
    exact (smul_eq_zero.mp h0).resolve_left hη_pos.ne'
  obtain ⟨A, hA_symm, hA_lo, hA_hi, hA_sec⟩ := exists_meanHessian_stackedVec
    (differentiable_stackedWeightedLoss hℓ a t) (strongConvexOn_stackedWeightedLoss hℓ ha ht)
    (lipschitz_gradient_stackedWeightedLoss hℓ ha ht) hℓ.mu_le_L wStar wTilde
  have hinner_par : ⟪errPar, A.toEuclideanLin err⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_symm (isSymm_liftedMatrix d (Matrix.isSymm_completeConsensus _)),
      hA_sec, map_sub, hCBar_gTilde, hCBar_gStar, sub_zero, inner_zero_right]
  have hinner_eq : ⟪err, A.toEuclideanLin err⟫_ℝ = ⟪errPerp, A.toEuclideanLin err⟫_ℝ := by
    calc ⟪err, A.toEuclideanLin err⟫_ℝ
        = ⟪errPar + errPerp, A.toEuclideanLin err⟫_ℝ := by rw [lifted_completeConsensus_decomp]
      _ = ⟪errPerp, A.toEuclideanLin err⟫_ℝ := by rw [inner_add_left, hinner_par, zero_add]
  obtain ⟨hA_lo_err, _, _⟩ :=
    meanHessian_spectral_bounds hℓ.mu_pos hℓ.mu_le_L hA_symm hA_lo hA_hi err
  obtain ⟨_, hA_norm_p, _⟩ :=
    meanHessian_spectral_bounds hℓ.mu_pos hℓ.mu_le_L hA_symm hA_lo hA_hi errPerp
  have hprod : μ * ‖err‖ ^ 2 ≤ (L * ‖errPerp‖) * ‖err‖ :=
    hA_lo_err.trans (by rw [hinner_eq, ← inner_toEuclideanLin_symm hA_symm]; exact
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hA_norm_p (norm_nonneg _)))
  have herr_le_κ : ‖err‖ ≤ condNumber μ L * ‖errPerp‖ :=
    (le_div_of_mul_sq_le_mul hℓ.mu_pos (norm_nonneg _)
      (mul_nonneg (hℓ.mu_pos.le.trans hℓ.mu_le_L) (norm_nonneg _)) hprod).trans_eq
      (by rw [condNumber_def, div_mul_eq_mul_div])
  have hLBar_wStar : LBar.toEuclideanLin wStar = 0 := by
    rw [toEuclideanLin_sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]; dsimp only [wStar]
    rw [stackedGlobalMinimizer_def, toEuclideanLin_liftedMatrix_consensusVec hM.mulVec_one,
      sub_self]
  have hLBar_err : LBar.toEuclideanLin err = -(η • (liftedMatrix d Z).toEuclideanLin gTilde) := by
    dsimp only [err]; rw [map_sub, hLBar_wStar, sub_zero]
    exact eq_neg_of_add_eq_zero_left (fixedPoint_linear_relation hM hℓ ha hη ht)
  exact ⟨A, hA_symm, hA_lo, hA_hi, hA_sec.symm, hLBar_err, hCBar_gStar, hinner_eq, herr_le_κ⟩

private lemma bias_bound_dgd [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M 1 hM.isHermitian μ L η) {t : ℕ} (ht : 1 ≤ t) :
    ‖fixedPoint M 1 ℓ a η t - stackedGlobalMinimizer ℓ a t‖ ≤
      η * condNumber μ L * topologyFactor M 1 *
        ‖gradient (stackedWeightedLoss ℓ a t) (stackedGlobalMinimizer ℓ a t)‖ := by
  let wTilde := fixedPoint M 1 ℓ a η t; let wStar := stackedGlobalMinimizer ℓ a t
  let err := wTilde - wStar; let gStar := gradient (stackedWeightedLoss ℓ a t) wStar
  let CBar := liftedMatrix d (Matrix.completeConsensus (Fin N))
  let PBar := liftedMatrix d (Matrix.consensusProjMatrix (Fin N))
  let LBar := 1 - liftedMatrix d M
  let errPar := CBar.toEuclideanLin err; let errPerp := PBar.toEuclideanLin err
  have hη_pos : 0 < η := (isContractiveStepsize_iff.mp hη).1
  obtain ⟨A, hA_symm, hA_lo, hA_hi, hA_sec, hLBar_err, hCBar_gStar, _, herr_le_κ⟩ :=
    bias_meanHessian_setup hM hℓ ha hη ht (Or.inl rfl)
  rw [liftedMatrix_one, Matrix.toLpLin_one, LinearMap.id_apply] at hLBar_err
  have hLBar_errPar : LBar.toEuclideanLin errPar = 0 := by
    have hLBar_CBar : LBar * CBar = 0 := by
      dsimp only [LBar, CBar]; rw [← liftedMatrix_one N d, ← liftedMatrix_sub, ← liftedMatrix_mul,
        sub_mul, one_mul, isMixingMatrix_mul_completeConsensus hM, sub_self, liftedMatrix_zero]
    dsimp only [errPar]; rw [← toEuclideanLin_mul_apply, hLBar_CBar,
      map_zero Matrix.toEuclideanLin, LinearMap.zero_apply]
  have hLBar_inner_eq : ⟪LBar.toEuclideanLin err, err⟫_ℝ =
      ⟪LBar.toEuclideanLin errPerp, errPerp⟫_ℝ := by
    have h1 : LBar.toEuclideanLin err = LBar.toEuclideanLin errPerp := by
      rw [← lifted_completeConsensus_decomp err, map_add, hLBar_errPar, zero_add]
    rw [h1]; conv_lhs => rw [← lifted_completeConsensus_decomp err]
    rw [inner_add_right, inner_toEuclideanLin_symm (Matrix.isSymm_one.sub
      (isSymm_liftedMatrix d hM.isSymm)), hLBar_errPar, inner_zero_right, zero_add]
  have hgStar_err : ⟪gStar, err⟫_ℝ = ⟪gStar, errPerp⟫_ℝ := by
    have hpar : ⟪gStar, errPar⟫_ℝ = 0 := by
      dsimp only [errPar]; rw [← inner_toEuclideanLin_symm (isSymm_liftedMatrix d
        (Matrix.isSymm_completeConsensus (Fin N))), hCBar_gStar, inner_zero_left]
    conv_lhs => rw [← lifted_completeConsensus_decomp err]; rw [inner_add_right, hpar, zero_add]
  obtain ⟨hA_lo_err, _, _⟩ :=
    meanHessian_spectral_bounds hℓ.mu_pos hℓ.mu_le_L hA_symm hA_lo hA_hi err
  have hLBar_upper : ⟪LBar.toEuclideanLin errPerp, errPerp⟫_ℝ ≤ η * (‖gStar‖ * ‖errPerp‖) := by
    have hA_nn : 0 ≤ ⟪A.toEuclideanLin err, err⟫_ℝ := by
      rw [inner_toEuclideanLin_symm hA_symm]
      exact (mul_nonneg hℓ.mu_pos.le (sq_nonneg _)).trans hA_lo_err
    have hid : ⟪LBar.toEuclideanLin err, err⟫_ℝ + η * ⟪A.toEuclideanLin err, err⟫_ℝ =
        -(η * ⟪gStar, errPerp⟫_ℝ) := by
      rw [hLBar_err, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
        eq_add_of_sub_eq' hA_sec, inner_add_left, hgStar_err]; ring
    have hneg : -(η * ⟪gStar, errPerp⟫_ℝ) ≤ η * (‖gStar‖ * ‖errPerp‖) := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans (abs_real_inner_le_norm gStar errPerp)) hη_pos.le
    rw [← hLBar_inner_eq]; nlinarith
  have hperp_sq : 1 * ‖errPerp‖ ^ 2 ≤ (η * ‖(1 - M).pinv‖ * ‖gStar‖) * ‖errPerp‖ := by
    have h1 : ‖errPerp‖ ^ 2 ≤ ‖(1 - M).pinv‖ * ⟪LBar.toEuclideanLin errPerp, errPerp⟫_ℝ := by
      dsimp only [LBar]; rw [← liftedMatrix_one N d, ← liftedMatrix_sub, norm_sq_eq_sum_sliceProj,
        inner_toEuclideanLin_liftedMatrix, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ norm_sq_le_pinv_mul_inner_one_sub hM _ ?_
      rw [← sliceProj_toEuclideanLin_liftedMatrix]; dsimp only [errPerp, PBar]
      rw [← toEuclideanLin_mul_apply, ← liftedMatrix_mul, Matrix.consensusProjMatrix_mul_self]
    rw [one_mul]; exact h1.trans ((mul_le_mul_of_nonneg_left hLBar_upper
      (norm_nonneg _)).trans_eq (by ring))
  have hperp_le : ‖errPerp‖ ≤ η * ‖(1 - M).pinv‖ * ‖gStar‖ :=
    (le_div_of_mul_sq_le_mul one_pos (norm_nonneg _)
      (by positivity) hperp_sq).trans_eq (div_one _)
  rw [topologyFactor_one]
  exact herr_le_κ.trans ((mul_le_mul_of_nonneg_left hperp_le
    (condNumber_pos hℓ.mu_pos hℓ.mu_le_L).le).trans_eq (by ring))

private lemma bias_bound_diffusion [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M M hM.isHermitian μ L η) {t : ℕ} (ht : 1 ≤ t)
    (hηLΛ : η * L * topologyFactor M M ≤ 1) :
    ‖fixedPoint M M ℓ a η t - stackedGlobalMinimizer ℓ a t‖ ≤
      η * condNumber μ L * topologyFactor M M *
        ‖gradient (stackedWeightedLoss ℓ a t) (stackedGlobalMinimizer ℓ a t)‖ := by
  let wTilde := fixedPoint M M ℓ a η t; let wStar := stackedGlobalMinimizer ℓ a t
  let err := wTilde - wStar; let gTilde := gradient (stackedWeightedLoss ℓ a t) wTilde
  let gStar := gradient (stackedWeightedLoss ℓ a t) wStar
  let PBar := liftedMatrix d (Matrix.consensusProjMatrix (Fin N))
  let MBar := liftedMatrix d M; let LBar := 1 - MBar
  let LInvBar := liftedMatrix d (1 - M).pinv; let errPerp := PBar.toEuclideanLin err
  have hη_pos : 0 < η := (isContractiveStepsize_iff.mp hη).1
  have hΛ_nn : 0 ≤ topologyFactor M M := topologyFactor_nonneg M M
  obtain ⟨A, hA_symm, hA_lo, hA_hi, hA_sec, hLBar_err, _, hinner_eq, _⟩ :=
    bias_meanHessian_setup hM hℓ ha hη ht (Or.inr rfl)
  have herrPerp_eq : errPerp = -(η • (LInvBar * MBar).toEuclideanLin gTilde) := by
    have hLInv_L : LInvBar * LBar = PBar := by
      dsimp only [LInvBar, LBar, PBar]
      rw [← liftedMatrix_one N d, ← liftedMatrix_sub, ← liftedMatrix_mul,
        one_sub_mixingMatrix_pinv_mul_self hM]
    have h1 := congr_arg LInvBar.toEuclideanLin hLBar_err
    rwa [← toEuclideanLin_mul_apply, hLInv_L, map_neg, map_smul, ← toEuclideanLin_mul_apply] at h1
  have hLM_op : ‖LInvBar * MBar‖ ≤ (1 / 2 : ℝ) * topologyFactor M M := by
    dsimp only [LInvBar, MBar]; rw [← liftedMatrix_one_sub_pinv_eq d M]
    refine (l2_opNorm_liftedMatrix_one_sub_pinv_mul_le d M M).trans_eq ?_
    by_cases hM1 : M = 1
    · subst hM1; simp [topologyFactor_one]
    · rw [topologyFactor_of_ne_one hM1]; ring
  have hgTilde_norm : ‖gTilde‖ ≤ ‖A.toEuclideanLin err‖ + ‖gStar‖ := by
    dsimp only [gTilde]; rw [eq_add_of_sub_eq hA_sec]; exact norm_add_le _ _
  have herrPerp_norm : ‖errPerp‖ ≤
      (1 / 2 : ℝ) * (η * topologyFactor M M) * (‖A.toEuclideanLin err‖ + ‖gStar‖) := by
    rw [herrPerp_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
    calc η * ‖(LInvBar * MBar).toEuclideanLin gTilde‖
        ≤ η * (‖LInvBar * MBar‖ * ‖gTilde‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ _) hη_pos.le
      _ ≤ η * ((1 / 2 : ℝ) * topologyFactor M M * (‖A.toEuclideanLin err‖ + ‖gStar‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hLM_op hgTilde_norm (norm_nonneg _) (by positivity)) hη_pos.le
      _ = _ := by ring
  obtain ⟨hA_lo_err, hA_norm_err, hA_sq_err⟩ :=
    meanHessian_spectral_bounds hℓ.mu_pos hℓ.mu_le_L hA_symm hA_lo hA_hi err
  have hinner_nn : 0 ≤ ⟪err, A.toEuclideanLin err⟫_ℝ :=
    (mul_nonneg hℓ.mu_pos.le (sq_nonneg _)).trans hA_lo_err
  have hquad_step : (1 / 2 : ℝ) * (η * topologyFactor M M) * ‖A.toEuclideanLin err‖ ^ 2 ≤
      (1 / 2 : ℝ) * ⟪err, A.toEuclideanLin err⟫_ℝ := by
    have h1 : (1 / 2 : ℝ) * (η * topologyFactor M M) * (L * ⟪err, A.toEuclideanLin err⟫_ℝ) ≤
        (1 / 2 : ℝ) * 1 * ⟪err, A.toEuclideanLin err⟫_ℝ := by
      nlinarith [mul_le_mul_of_nonneg_right hηLΛ hinner_nn]
    exact (mul_le_mul_of_nonneg_left hA_sq_err (by positivity)).trans (h1.trans_eq (by ring))
  have h1 : ⟪err, A.toEuclideanLin err⟫_ℝ ≤
      (1 / 2 : ℝ) * (η * topologyFactor M M) * ‖A.toEuclideanLin err‖ ^ 2 +
        (1 / 2 : ℝ) * (η * topologyFactor M M) * ‖gStar‖ * ‖A.toEuclideanLin err‖ := by
    calc ⟪err, A.toEuclideanLin err⟫_ℝ = ⟪errPerp, A.toEuclideanLin err⟫_ℝ := hinner_eq
      _ ≤ ‖errPerp‖ * ‖A.toEuclideanLin err‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right herrPerp_norm (norm_nonneg _)
      _ = _ := by ring
  have hμ_sq : μ * ‖err‖ ^ 2 ≤ (η * L * topologyFactor M M * ‖gStar‖) * ‖err‖ :=
    hA_lo_err.trans ((show ⟪err, A.toEuclideanLin err⟫_ℝ ≤
      η * topologyFactor M M * ‖gStar‖ * ‖A.toEuclideanLin err‖ by linarith).trans
      ((mul_le_mul_of_nonneg_left hA_norm_err (by positivity)).trans_eq (by ring)))
  have hL_pos : 0 < L := lt_of_lt_of_le hℓ.mu_pos hℓ.mu_le_L
  exact (le_div_of_mul_sq_le_mul hℓ.mu_pos (norm_nonneg _) (by positivity) hμ_sq).trans_eq
    (by rw [condNumber_def]; ring)

/-- Proposition 1 (`\label{prop:bias_bound}`, first inequality): fixed-point bias bound
$\|\widetilde{\bm{\mathsf{w}}}_t - \overline{\bm{\mathsf{w}}}_t^*\| \le
\eta \kappa \Lambda_Z \|\nabla \overline{f}_t(\overline{\bm{\mathsf{w}}}_t^*)\|$
under the product step-size condition $\eta L \Lambda_{\mathbf{M}} \le 1$ for diffusion. -/
theorem norm_fixedPoint_sub_stackedGlobalMinimizer_le_of_mul_le [NeZero N]
    (hM : IsMixingMatrix M) (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1)) :
    ‖fixedPoint M Z ℓ a η t - stackedGlobalMinimizer ℓ a t‖ ≤
      η * condNumber μ L * topologyFactor M Z *
        ‖gradient (stackedWeightedLoss ℓ a t) (stackedGlobalMinimizer ℓ a t)‖ := by
  rcases hstep with rfl | ⟨rfl, hηLΛ⟩
  · exact bias_bound_dgd hM hℓ ha hη ht
  · exact bias_bound_diffusion hM hℓ ha hη ht hηLΛ

/-- Proposition 1 (`\label{prop:bias_bound}`) for ATC diffusion under the explicit division
step-size condition $\eta \le 1 / (L \Lambda_{\mathbf{M}})$. -/
theorem norm_fixedPoint_sub_stackedGlobalMinimizer_le_of_le_div [NeZero N]
    (hM : IsMixingMatrix M) (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M M hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t) (hΛ : 0 < topologyFactor M M)
    (hη_div : η ≤ 1 / (L * topologyFactor M M)) :
    ‖fixedPoint M M ℓ a η t - stackedGlobalMinimizer ℓ a t‖ ≤
      η * condNumber μ L * topologyFactor M M *
        ‖gradient (stackedWeightedLoss ℓ a t) (stackedGlobalMinimizer ℓ a t)‖ := by
  have hL_pos : 0 < L := lt_of_lt_of_le hℓ.mu_pos hℓ.mu_le_L
  have h1 := (le_div_iff₀ (mul_pos hL_pos hΛ)).mp hη_div
  exact norm_fixedPoint_sub_stackedGlobalMinimizer_le_of_mul_le hM hℓ ha hη ht
    (Or.inr ⟨rfl, by linarith⟩)

/-- Complete two-step chain of Proposition 1 (`\label{eq:bias_bound}`):
$\|\widetilde{\bm{\mathsf{w}}}_t - \overline{\bm{\mathsf{w}}}_t^*\| \le
\eta \kappa \Lambda_Z \|\nabla \overline{f}_t(\overline{\bm{\mathsf{w}}}_t^*)\| \le
\eta \kappa \Lambda_Z G_Z$. -/
theorem bias_bound_compact [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t) (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1)) :
    ‖fixedPoint M Z ℓ a η t - stackedGlobalMinimizer ℓ a t‖ ≤
        η * condNumber μ L * topologyFactor M Z *
          ‖gradient (stackedWeightedLoss ℓ a t) (stackedGlobalMinimizer ℓ a t)‖ ∧
      η * condNumber μ L * topologyFactor M Z *
          ‖gradient (stackedWeightedLoss ℓ a t) (stackedGlobalMinimizer ℓ a t)‖ ≤
        η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L := by
  have hη_pos : 0 < η := (isContractiveStepsize_iff.mp hη).1
  have hκ_pos : 0 < condNumber μ L := condNumber_pos hℓ.mu_pos hℓ.mu_le_L
  have hΛ_nn : 0 ≤ topologyFactor M Z := topologyFactor_nonneg M Z
  exact ⟨norm_fixedPoint_sub_stackedGlobalMinimizer_le_of_mul_le hM hℓ ha hη ht hstep,
    mul_le_mul_of_nonneg_left
      (norm_gradient_stackedWeightedLoss_minimizer_le M Z hℓ hC ha ht) (by positivity)⟩

/-- Proposition 1 (`\label{prop:bias_bound}`, `\label{eq:bias_bound}`): uniform fixed-point bias
bound $\|\widetilde{\bm{\mathsf{w}}}_t - \overline{\bm{\mathsf{w}}}_t^*\| \le
\eta \kappa \Lambda_Z G_Z$. -/
theorem norm_fixedPoint_sub_stackedGlobalMinimizer_le [NeZero N]
    (hM : IsMixingMatrix M) (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (hC : HasBoundedSampleMinimizers ℓ C) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) {t : ℕ} (ht : 1 ≤ t)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1)) :
    ‖fixedPoint M Z ℓ a η t - stackedGlobalMinimizer ℓ a t‖ ≤
      η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L :=
  (bias_bound_compact hM hℓ hC ha hη ht hstep).1.trans
    (bias_bound_compact hM hℓ hC ha hη ht hstep).2

/-- Homogeneous-data vanishing of the stacked gradient at the consensus global minimizer:
when all agents observe identical sample losses,
$\nabla \overline{f}_t(\overline{\bm{\mathsf{w}}}_t^*) = \mathbf{0}$. -/
theorem gradient_stackedWeightedLoss_minimizer_eq_zero_of_identical_losses [NeZero N]
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t)
    (hid : ∀ n m : Fin N, ∀ i : ℕ, 1 ≤ i → ℓ n i = ℓ m i) :
    gradient (stackedWeightedLoss ℓ a t) (stackedGlobalMinimizer ℓ a t) = 0 := by
  let n₀ : Fin N := ⟨0, NeZero.pos N⟩
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcent : ∀ i : ℕ, 1 ≤ i → centralizedLoss ℓ i = ℓ n₀ i := fun i hi ↦ by
    ext w; rw [centralizedLoss_apply]
    have hsum : ∑ n : Fin N, ℓ n i w = (N : ℝ) * ℓ n₀ i w :=
      (Finset.sum_congr rfl fun n _ ↦ congr_fun (hid n n₀ i hi) w).trans (by simp)
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  apply ext_blockProj; intro n
  rw [map_zero, blockProj_gradient_stackedWeightedLoss hℓ, blockProj_stackedGlobalMinimizer,
    ← gradient_weightedGlobalLoss_globalMinimizer hℓ ha ht, gradient_weightedGlobalLoss hℓ]
  exact Finset.sum_congr rfl fun i hi ↦ by
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1; rw [hcent i hi1, hid n n₀ i hi1]

/-- Homogeneous-data zero-bias guarantee: when all agents observe identical sample losses,
the decentralized fixed point coincides with the consensus global minimizer
$\widetilde{\bm{\mathsf{w}}}_t = \overline{\bm{\mathsf{w}}}_t^*$. -/
theorem fixedPoint_eq_stackedGlobalMinimizer_of_identical_losses [NeZero N]
    (hM : IsMixingMatrix M) (hℓ : IsSmoothStronglyConvexLoss ℓ μ L)
    (ha : IsSimplexWeight a) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t)
    (hid : ∀ n m : Fin N, ∀ i : ℕ, 1 ≤ i → ℓ n i = ℓ m i) :
    fixedPoint M Z ℓ a η t = stackedGlobalMinimizer ℓ a t := by
  refine (fixedPoint_unique hM hℓ ha hη ht ?_).symm
  rw [updateOp_apply,
    gradient_stackedWeightedLoss_minimizer_eq_zero_of_identical_losses hℓ ha ht hid,
    map_zero, smul_zero, sub_zero, stackedGlobalMinimizer_def,
    toEuclideanLin_liftedMatrix_consensusVec hM.mulVec_one]

/-- Zero-bias guarantee for complete-graph ATC diffusion: when
$\mathbf{M} = \mathbf{Z} = \frac{1}{N}\mathbf{1}_N\mathbf{1}_N^\top$,
$\widetilde{\bm{\mathsf{w}}}_t = \overline{\bm{\mathsf{w}}}_t^*$ for all $t \ge 1$. -/
theorem fixedPoint_eq_stackedGlobalMinimizer_completeConsensus_diffusion [NeZero N]
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (ha : IsSimplexWeight a)
    (hη : IsContractiveStepsize (Matrix.completeConsensus (Fin N))
      (Matrix.completeConsensus (Fin N)) isMixingMatrix_completeConsensus.isHermitian μ L η)
    {t : ℕ} (ht : 1 ≤ t) :
    fixedPoint (Matrix.completeConsensus (Fin N)) (Matrix.completeConsensus (Fin N)) ℓ a η t =
      stackedGlobalMinimizer ℓ a t := by
  have hle := norm_fixedPoint_sub_stackedGlobalMinimizer_le_of_mul_le
    isMixingMatrix_completeConsensus hℓ ha hη ht
    (Or.inr ⟨rfl, by simp [topologyFactor_completeConsensus_self]⟩)
  rw [topologyFactor_completeConsensus_self, mul_zero, zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end BiasBounds

end Papers.arxiv_2608_09565

end
