module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziang Liu, Zheyu Wu, Bruno Clerckx,
   "Microwave Linear Analog Computer (MiLAC)-Aided MIMO Radar Sensing: Transmit Beamforming
   Design and DoA Estimation", arXiv:2605.21020 (v1), https://arxiv.org/abs/2605.21020v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymmetricUnitaryDilation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2605_21020.MilacNetwork

/-!
# MiLAC Transmit Beamforming Optimization, PDD Algorithm, and Digital SDP Equivalence

This module formalizes the transmit beamforming optimization problems and algorithms for
MiLAC-aided and fully-digital MIMO radar sensing under standard Lean axioms:
the Schur-complement linear matrix inequality (LMI) reformulations of the Cramér–Rao bound (CRB)
epigraph constraints and MiLAC Gram constraints, automatic positive definiteness of the Fisher
information matrix from the epigraph LMIs, exact `sInf` equivalences between the direct CRB
problems and their SDP reformulations, the variable-splitting and Penalty Dual Decomposition (PDD)
augmented Lagrangian formulations, the inner-loop SDP block updates and unconditional closed-form
singular value decomposition (SVD) global minimizer of the unitary Procrustes subproblem over all
$\mathbf{X}\mathbf{X}^H = \mathbf{R}_x$, the outer-loop dual and penalty updates, monotonic
descent and interior-point complexity analysis, and the exact equivalence between the MiLAC and
digital transmit beamforming SDPs when $M = N$.

## Main declarations

* `Papers.arxiv_2605_21020.crbEpigraphBlock`,
  `Papers.arxiv_2605_21020.posSemidef_crbEpigraphBlock_iff`,
  `Papers.arxiv_2605_21020.posDef_of_forall_posSemidef_crbEpigraphBlock`: the
  $(|\pi|+1) \times (|\pi|+1)$ epigraph block matrix, its Schur-complement LMI equivalence with
  $[\mathbf{J}^{-1}]_{k,k} \le t_k$, and automatic positive definiteness of $\mathbf{J}$ from the
  family of epigraph LMIs.
* `Papers.arxiv_2605_21020.milacLmiBlock`,
  `Papers.arxiv_2605_21020.posSemidef_milacLmiBlock_iff`: the $(N+M) \times (N+M)$ block matrix
  and its Schur-complement LMI equivalence with
  $\mathrm{diag}(\mathbf{p}) - \mathbf{W}^H \mathbf{W} \succeq \mathbf{0}$.
* `Papers.arxiv_2605_21020.weightedCrbObj`, `Papers.arxiv_2605_21020.weightedAuxObj`,
  `Papers.arxiv_2605_21020.IsFeasibleP1`, `Papers.arxiv_2605_21020.IsFeasibleP2`,
  `Papers.arxiv_2605_21020.IsFeasibleP2.fim_posDef`,
  `Papers.arxiv_2605_21020.sInf_weightedAuxObj_isFeasibleP2_eq_sInf_weightedCrbObj_isFeasibleP1`,
  `Papers.arxiv_2605_21020.IsFeasibleP3`: weighted CRB and epigraph objectives, feasibility
  predicates, exact `sInf` equivalence between $\mathcal{P}1$ and $\mathcal{P}2$, and
  variable-splitting equivalence.
* `Papers.arxiv_2605_21020.pddAugLagObj`, `Papers.arxiv_2605_21020.IsFeasibleP4`,
  `Papers.arxiv_2605_21020.IsFeasibleP5`, `Papers.arxiv_2605_21020.IsFeasibleP6`,
  `Papers.arxiv_2605_21020.isFeasibleP5_scale_of_homogeneous`,
  `Papers.arxiv_2605_21020.isFeasibleP5_unbounded_trace_and_obj_lt_eps`: the PDD augmented
  Lagrangian objective, inner-loop SDP subproblems, and scaling unboundedness witness for
  $\mathcal{P}5$.
* `Papers.arxiv_2605_21020.procrustesPsi`, `Papers.arxiv_2605_21020.procrustesOptQ`,
  `Papers.arxiv_2605_21020.procrustesOptX`,
  `Papers.arxiv_2605_21020.frobeniusNormSq_procrustesOptX_sub_le`,
  `Papers.arxiv_2605_21020.frobeniusNormSq_procrustesOptX_sub_le_of_mul_conjTranspose_eq`,
  `Papers.arxiv_2605_21020.exists_procrustesOptX_globalMin_P7`,
  `Papers.arxiv_2605_21020.not_convex_procrustesFeasibleSet`: global optimality and unconditional
  SVD existence for $\mathbf{X}^\star = \mathbf{R}_x^{1/2}\mathbf{U}\mathbf{V}^H$ over all
  $\mathbf{X}$ with $\mathbf{X}\mathbf{X}^H = \mathbf{R}_x$, together with non-convexity of the
  $\mathcal{P}7$ feasible set.
* `Papers.arxiv_2605_21020.pddDualUpdate`, `Papers.arxiv_2605_21020.pddPenaltyUpdate`,
  `Papers.arxiv_2605_21020.pddAugLagObj_innerLoop_descent`,
  `Papers.arxiv_2605_21020.pddAugLagObj_threeBlock_descent_of_mul_conjTranspose_eq`,
  `Papers.arxiv_2605_21020.sdpInteriorPointComplexity`: outer-loop updates, three-block monotonic
  descent over arbitrary $\mathbf{X}\mathbf{X}^H = \mathbf{R}_x'$, and interior-point complexity
  $\mathcal{O}(N^{6.5})$.
* `Papers.arxiv_2605_21020.IsFeasibleP10`, `Papers.arxiv_2605_21020.IsFeasibleDigitalSdp`,
  `Papers.arxiv_2605_21020.IsFeasibleDigitalSdp.fim_posDef`,
  `sInf_weightedAuxObj_isFeasibleDigitalSdp_eq_sInf_weightedCrbObj_isFeasibleP10`,
  `Papers.arxiv_2605_21020.sInf_weightedAuxObj_isFeasibleP2_eq_isFeasibleDigitalSdp`: exact
  `sInf` equivalence between $\mathcal{P}10$ and $\mathcal{P}11$, and between the MiLAC and
  digital SDPs for $M = N$.

## Source correspondence

* Section III-C (`\label{eq:opt}`, equations (24)–(27)):
  `crbEpigraphBlock`, `posSemidef_crbEpigraphBlock_iff`,
  `posDef_of_forall_posSemidef_crbEpigraphBlock`, `milacLmiBlock`,
  `posSemidef_milacLmiBlock_iff`, `weightedCrbObj`, `weightedAuxObj`, `IsFeasibleP1`,
  `IsFeasibleP2`, `sInf_weightedAuxObj_isFeasibleP2_eq_sInf_weightedCrbObj_isFeasibleP1`,
  `IsFeasibleP3`, `IsFeasibleP4`, `pddAugLagObj`.
* Section III-C1 (`\label{eq:optrxt}`, equations (28)–(35)): `IsFeasibleP5`,
  `isFeasibleP5_scale_of_homogeneous`, `isFeasibleP5_unbounded_trace_and_obj_lt_eps`,
  `IsFeasibleP6`, `pddTargetDelta`, `frobeniusNormSq_sub`, `procrustesPsi`, `procrustesOptQ`,
  `procrustesOptX`, `re_trace_conjTranspose_mul_le_of_svd`,
  `frobeniusNormSq_procrustesOptX_sub_le`,
  `frobeniusNormSq_procrustesOptX_sub_le_of_mul_conjTranspose_eq`,
  `exists_procrustesOptX_globalMin_P7`.
* Section III-C2 (equation (36) and Algorithm 1 `\label{alg:milac_beamforming}`):
  `pddDualUpdate`, `pddPenaltyUpdate`, `pddPenalty_pos`, `pddPenalty_strictAnti`,
  `tendsto_pddPenalty_zero`.
* Section III-D (`\label{eq:opt5}`, equations (37)–(38) and Algorithm 2
  `\label{alg:digital_beamforming}`): `IsFeasibleP10`, `IsFeasibleDigitalSdp`,
  `exists_isFeasibleP2_iff_exists_isFeasibleDigitalSdp`,
  `sInf_weightedAuxObj_isFeasibleDigitalSdp_eq_sInf_weightedCrbObj_isFeasibleP10`,
  `sInf_weightedAuxObj_isFeasibleP2_eq_isFeasibleDigitalSdp`.
* Section III-E (Inner-loop convergence analysis) and Section III-F (Complexity analysis):
  `not_convex_procrustesFeasibleSet`, `pddAugLagObj_innerLoop_descent`,
  `pddAugLagObj_threeBlock_descent`,
  `pddAugLagObj_threeBlock_descent_of_mul_conjTranspose_eq`,
  `sdpInteriorPointComplexity`, `sdpInteriorPointComplexity_milacSubproblem`.

## Formalization Notes

* Section III-C1, Problems $\mathcal{P}8$ (`\label{eq:optxequ}`, equation (32)) and $\mathcal{P}9$
  (`\label{eq:optq}`, equation (33)): dropping the constant trace terms and factor $-2$ in
  equation (31) flips the optimization sense to $\min \mathfrak{R}(\mathrm{tr}(\cdot))$ instead
  of $\max \mathfrak{R}(\mathrm{tr}(\cdot))$. The closed-form SVD solution
  $\mathbf{Q} = \mathbf{U}\mathbf{V}^H$ in equations (34)–(35) maximizes
  the trace inner product and globally minimizes $\mathcal{P}7$
  (`frobeniusNormSq_procrustesOptX_sub_le_of_mul_conjTranspose_eq`,
  `exists_procrustesOptX_globalMin_P7`), whereas minimizing the trace inner product maximizes the
  Frobenius error (`procrustes_min_trace_maximizes_frobeniusNormSq_witness`).
* Section III-C1, Problem $\mathcal{P}5$ (`\label{eq:optrxt}`, equation (28)): omits the transmit
  power trace bound $\mathrm{tr}(\mathbf{R}_x) \le P_T$. For any positively homogeneous FIM
  $\mathbf{J}$ with a feasible $(\mathbf{R}_{x,0}, \mathbf{t}_0)$ having
  $\mathrm{tr}(\mathbf{R}_{x,0}) > 0$, positive rescaling $(c\mathbf{R}_{x,0}, c^{-1}\mathbf{t}_0)$
  remains feasible (`isFeasibleP5_scale_of_homogeneous`), driving $\mathrm{tr}(\mathbf{R}_x)$
  arbitrarily large and the weighted objective arbitrarily close to $0$
  (`isFeasibleP5_unbounded_trace_and_obj_lt_eps`).
* Section III-E (Inner-loop convergence analysis): states that all three subproblems
  $\mathcal{P}5$, $\mathcal{P}6$, and $\mathcal{P}7$ are convex. The quadratic equality feasible
  set $\{\mathbf{X} \mid \mathbf{X}\mathbf{X}^H = \mathbf{R}_x\}$ of $\mathcal{P}7$ is non-convex
  (`not_convex_procrustesFeasibleSet`), though $\mathcal{P}7$ still admits a closed-form global
  minimizer via SVD (`exists_procrustesOptX_globalMin_P7`), preserving inner-loop monotonic descent
  (`pddAugLagObj_threeBlock_descent_of_mul_conjTranspose_eq`).
* Section III-F (Complexity analysis): attributes the dominating $(N+M)$-size LMI constraint to
  subproblem $\mathcal{P}7$, whereas that LMI constraint belongs to subproblem $\mathcal{P}6$
  (`\label{eq:optw}`, equation (29)); $\mathcal{P}7$ is the closed-form SVD Procrustes update.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2605_21020

variable {ι μ π : Type*}

/-! ### Section III-C: Schur-Complement LMI Reformulations -/

/-- The $(|\pi| + 1) \times (|\pi| + 1)$ block matrix
$\begin{bmatrix} \mathbf{J} & \mathbf{e}_k \\ \mathbf{e}_k^\top & t_k \end{bmatrix}$ representing
the Schur-complement linear matrix inequality for the $k$-th Cramér–Rao bound epigraph variable
$t_k \ge [\mathbf{J}^{-1}]_{k,k}$. -/
def crbEpigraphBlock [DecidableEq π] (Jmat : Matrix π π ℝ) (k : π) (tk : ℝ) :
    Matrix (π ⊕ Unit) (π ⊕ Unit) ℝ :=
  Matrix.fromBlocks Jmat (Matrix.replicateCol Unit (Pi.single k 1))
    (Matrix.replicateRow Unit (Pi.single k 1)) (Matrix.diagonal fun _ : Unit ↦ tk)

theorem crbEpigraphBlock_def [DecidableEq π] (Jmat : Matrix π π ℝ) (k : π) (tk : ℝ) :
    crbEpigraphBlock Jmat k tk =
      Matrix.fromBlocks Jmat (Matrix.replicateCol Unit (Pi.single k 1))
        (Matrix.replicateRow Unit (Pi.single k 1)) (Matrix.diagonal fun _ : Unit ↦ tk) :=
  rfl

@[simp, grind =]
theorem toBlocks₁₁_crbEpigraphBlock [DecidableEq π] (Jmat : Matrix π π ℝ) (k : π) (tk : ℝ) :
    (crbEpigraphBlock Jmat k tk).toBlocks₁₁ = Jmat :=
  rfl

@[simp, grind =]
theorem toBlocks₁₂_crbEpigraphBlock [DecidableEq π] (Jmat : Matrix π π ℝ) (k : π) (tk : ℝ) :
    (crbEpigraphBlock Jmat k tk).toBlocks₁₂ = Matrix.replicateCol Unit (Pi.single k 1) :=
  rfl

@[simp, grind =]
theorem toBlocks₂₁_crbEpigraphBlock [DecidableEq π] (Jmat : Matrix π π ℝ) (k : π) (tk : ℝ) :
    (crbEpigraphBlock Jmat k tk).toBlocks₂₁ = Matrix.replicateRow Unit (Pi.single k 1) :=
  rfl

@[simp, grind =]
theorem toBlocks₂₂_crbEpigraphBlock [DecidableEq π] (Jmat : Matrix π π ℝ) (k : π) (tk : ℝ) :
    (crbEpigraphBlock Jmat k tk).toBlocks₂₂ = Matrix.diagonal fun _ : Unit ↦ tk :=
  rfl

private theorem replicateRow_single_mul_replicateCol_single [Fintype π] [DecidableEq π]
    (A : Matrix π π ℝ) (k : π) :
    Matrix.replicateRow Unit (Pi.single k (1 : ℝ)) * A *
        Matrix.replicateCol Unit (Pi.single k (1 : ℝ)) =
      Matrix.diagonal fun _ : Unit ↦ A k k := by
  ext ⟨⟩ ⟨⟩
  simp [Matrix.mul_apply, Pi.single_apply]

/-- Schur-complement equivalence for the Cramér–Rao bound epigraph constraint: when the Fisher
information matrix $\mathbf{J}$ is positive definite, the block matrix
$\begin{bmatrix} \mathbf{J} & \mathbf{e}_k \\ \mathbf{e}_k^\top & t_k \end{bmatrix}$ is positive
semidefinite if and only if $[\mathbf{J}^{-1}]_{k,k} \le t_k$. -/
theorem posSemidef_crbEpigraphBlock_iff [Fintype π] [DecidableEq π]
    {Jmat : Matrix π π ℝ} (hJ : Jmat.PosDef) (k : π) (tk : ℝ) :
    (crbEpigraphBlock Jmat k tk).PosSemidef ↔ Jmat⁻¹ k k ≤ tk := by
  let _ : Invertible Jmat := hJ.isUnit.invertible
  have hcol : (Matrix.replicateCol Unit (Pi.single k (1 : ℝ)))ᴴ =
      Matrix.replicateRow Unit (Pi.single k (1 : ℝ)) := by
    ext ⟨⟩ j
    simp
  rw [crbEpigraphBlock, ← hcol, hJ.fromBlocks₁₁, hcol,
    replicateRow_single_mul_replicateCol_single Jmat⁻¹ k]
  have hsub : (Matrix.diagonal fun _ : Unit ↦ tk) -
      (Matrix.diagonal fun _ : Unit ↦ Jmat⁻¹ k k) =
      Matrix.diagonal fun _ : Unit ↦ tk - Jmat⁻¹ k k := by
    ext ⟨⟩ ⟨⟩
    simp
  rw [hsub, posSemidef_diagonal_iff]
  simp [sub_nonneg]

/-- Automatic positive definiteness from the CRB epigraph LMIs: if the block matrix
$\begin{bmatrix} \mathbf{J} & \mathbf{e}_k \\ \mathbf{e}_k^\top & t_k \end{bmatrix}$ is positive
semidefinite for every coordinate $k \in \pi$, then $\mathbf{J}$ is positive definite. -/
theorem posDef_of_forall_posSemidef_crbEpigraphBlock [Finite π] [DecidableEq π]
    {Jmat : Matrix π π ℝ} {t : π → ℝ}
    (ht : ∀ k : π, (crbEpigraphBlock Jmat k (t k)).PosSemidef) :
    Jmat.PosDef := by
  let _ : Fintype π := Fintype.ofFinite π
  rw [posDef_iff_dotProduct_mulVec]
  rcases isEmpty_or_nonempty π with hEmpty | hNe
  · exact ⟨by ext i; exact hEmpty.elim i, fun v hv ↦ absurd (Subsingleton.elim v 0) hv⟩
  obtain ⟨k₀⟩ := hNe
  have hJ_psd : Jmat.PosSemidef := by
    have hsub := (ht k₀).submatrix (Sum.inl : π → π ⊕ Unit)
    rwa [show (crbEpigraphBlock Jmat k₀ (t k₀)).submatrix Sum.inl Sum.inl = Jmat by
      ext i j; simp [crbEpigraphBlock]] at hsub
  refine ⟨hJ_psd.isHermitian, fun v hv ↦ lt_of_le_of_ne
    ((posSemidef_iff_dotProduct_mulVec.mp hJ_psd).2 v) fun hzero ↦ ?_⟩
  obtain ⟨k, hvk⟩ := Function.ne_iff.mp hv
  change v k ≠ 0 at hvk
  let c : ℝ := -(t k + 1) / (2 * v k)
  let w : π ⊕ Unit → ℝ := Sum.elim (c • v) (fun _ ↦ 1)
  have hw := (posSemidef_iff_dotProduct_mulVec.mp (ht k)).2 w
  have hquad : star w ⬝ᵥ crbEpigraphBlock Jmat k (t k) *ᵥ w =
      c * (c * (star v ⬝ᵥ Jmat *ᵥ v)) + 2 * c * v k + t k := by
    have hmul : crbEpigraphBlock Jmat k (t k) *ᵥ w =
        Sum.elim (Jmat *ᵥ (c • v) + Pi.single k 1) (fun _ ↦ c * v k + t k) := by
      ext x; cases x <;> simp [crbEpigraphBlock, w, mulVec, dotProduct, Pi.single_apply]
    have hstar : star w = Sum.elim (c • star v) (fun _ ↦ 1) := by ext x; cases x <;> simp [w]
    rw [hmul, hstar, dotProduct, Fintype.sum_sum_type]
    change (c • star v) ⬝ᵥ (Jmat *ᵥ (c • v) + Pi.single k 1) +
        (∑ _ : Unit, (1 : ℝ) * (c * v k + t k)) = _
    simp [dotProduct_add, mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_single]
    ring
  rw [hquad, ← hzero] at hw
  have hval : 2 * c * v k + t k = -1 := by dsimp [c]; field_simp [hvk]; ring
  linarith

/-- The $(N + M) \times (N + M)$ block matrix
$\begin{bmatrix} \mathbf{I} & \mathbf{W} \\ \mathbf{W}^H & \mathrm{diag}(\mathbf{p})
\end{bmatrix}$ representing the Schur-complement linear matrix inequality for the MiLAC Gram
constraint $\mathbf{W}^H \mathbf{W} \preceq \mathrm{diag}(\mathbf{p})$. -/
def milacLmiBlock [DecidableEq ι] [DecidableEq μ]
    (W : Matrix ι μ ℂ) (p : μ → ℝ) : Matrix (ι ⊕ μ) (ι ⊕ μ) ℂ :=
  Matrix.fromBlocks 1 W Wᴴ (powerDiag p)

theorem milacLmiBlock_def [DecidableEq ι] [DecidableEq μ]
    (W : Matrix ι μ ℂ) (p : μ → ℝ) :
    milacLmiBlock W p = Matrix.fromBlocks 1 W Wᴴ (powerDiag p) :=
  rfl

@[simp, grind =]
theorem toBlocks₁₁_milacLmiBlock [DecidableEq ι] [DecidableEq μ]
    (W : Matrix ι μ ℂ) (p : μ → ℝ) :
    (milacLmiBlock W p).toBlocks₁₁ = 1 :=
  rfl

@[simp, grind =]
theorem toBlocks₁₂_milacLmiBlock [DecidableEq ι] [DecidableEq μ]
    (W : Matrix ι μ ℂ) (p : μ → ℝ) :
    (milacLmiBlock W p).toBlocks₁₂ = W :=
  rfl

@[simp, grind =]
theorem toBlocks₂₁_milacLmiBlock [DecidableEq ι] [DecidableEq μ]
    (W : Matrix ι μ ℂ) (p : μ → ℝ) :
    (milacLmiBlock W p).toBlocks₂₁ = Wᴴ :=
  rfl

@[simp, grind =]
theorem toBlocks₂₂_milacLmiBlock [DecidableEq ι] [DecidableEq μ]
    (W : Matrix ι μ ℂ) (p : μ → ℝ) :
    (milacLmiBlock W p).toBlocks₂₂ = powerDiag p :=
  rfl

/-- Schur-complement equivalence for the MiLAC Gram constraint: the block matrix
$\begin{bmatrix} \mathbf{I} & \mathbf{W} \\ \mathbf{W}^H & \mathrm{diag}(\mathbf{p})
\end{bmatrix}$ is positive semidefinite if and only if
$\mathrm{diag}(\mathbf{p}) - \mathbf{W}^H \mathbf{W} \succeq \mathbf{0}$. -/
theorem posSemidef_milacLmiBlock_iff [Fintype ι] [DecidableEq ι] [Finite μ] [DecidableEq μ]
    (W : Matrix ι μ ℂ) (p : μ → ℝ) :
    (milacLmiBlock W p).PosSemidef ↔ (powerDiag p - Wᴴ * W).PosSemidef := by
  let _ : Invertible (1 : Matrix ι ι ℂ) := invertibleOne
  rw [milacLmiBlock, (Matrix.PosDef.one : (1 : Matrix ι ι ℂ).PosDef).fromBlocks₁₁, inv_one,
    Matrix.mul_one]

/-- If $\mathrm{diag}(\mathbf{p}) - \mathbf{W}^H \mathbf{W} \succeq \mathbf{0}$, then every entry
$p_m$ of the power vector $\mathbf{p}$ is automatically nonnegative. -/
theorem nonneg_of_posSemidef_powerDiag_sub [Fintype ι] [DecidableEq μ]
    {W : Matrix ι μ ℂ} {p : μ → ℝ}
    (hPSD : (powerDiag p - Wᴴ * W).PosSemidef) (m : μ) :
    0 ≤ p m := by
  have hre : 0 ≤ Complex.re ((powerDiag p - Wᴴ * W) m m) :=
    (Complex.nonneg_iff.mp hPSD.diag_nonneg).1
  have hval : Complex.re ((powerDiag p - Wᴴ * W) m m) = p m - ∑ i : ι, ‖W i m‖ ^ 2 := by
    rw [Matrix.sub_apply, powerDiag_apply_same, Complex.sub_re, Complex.ofReal_re,
      Matrix.mul_apply, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hsum_nonneg : 0 ≤ ∑ i : ι, ‖W i m‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖W i m‖
  linarith

/-! ### Weighted CRB Objective, Auxiliary Epigraph Attainment, and Variable Splitting -/

/-- The weighted Cramér–Rao bound objective $\sum_{k \in \pi} \mu_k [\mathbf{J}^{-1}]_{k,k}$
associated with weight vector $\boldsymbol{\mu}$ and Fisher information matrix $\mathbf{J}$. -/
noncomputable def weightedCrbObj [Fintype π] [DecidableEq π]
    (w : π → ℝ) (Jmat : Matrix π π ℝ) : ℝ :=
  ∑ k : π, w k * Jmat⁻¹ k k

theorem weightedCrbObj_def [Fintype π] [DecidableEq π]
    (w : π → ℝ) (Jmat : Matrix π π ℝ) :
    weightedCrbObj w Jmat = ∑ k : π, w k * Jmat⁻¹ k k :=
  rfl

/-- With uniform unit weights $\mu_k = 1$, the weighted CRB objective equals the trace of the
inverse Fisher information matrix $\mathrm{tr}(\mathbf{J}^{-1})$. -/
@[simp, grind =]
theorem weightedCrbObj_one_eq_trace_inv [Fintype π] [DecidableEq π]
    (Jmat : Matrix π π ℝ) :
    weightedCrbObj (fun _ ↦ 1) Jmat = Jmat⁻¹.trace := by
  simp [weightedCrbObj, Matrix.trace]

/-- The linear auxiliary epigraph objective $\sum_{k \in \pi} \mu_k t_k$. -/
def weightedAuxObj [Fintype π] (w t : π → ℝ) : ℝ :=
  ∑ k : π, w k * t k

theorem weightedAuxObj_def [Fintype π] (w t : π → ℝ) :
    weightedAuxObj w t = ∑ k : π, w k * t k :=
  rfl

/-- Evaluating the auxiliary objective at the exact diagonal entries
$t_k = [\mathbf{J}^{-1}]_{k,k}$ recovers the weighted CRB objective. -/
@[simp]
theorem weightedAuxObj_inv_diag_eq_weightedCrbObj [Fintype π] [DecidableEq π]
    (w : π → ℝ) (Jmat : Matrix π π ℝ) :
    weightedAuxObj w (fun k ↦ Jmat⁻¹ k k) = weightedCrbObj w Jmat :=
  rfl

/-- For any positive definite Fisher information matrix $\mathbf{J}$, setting
$t_k = [\mathbf{J}^{-1}]_{k,k}$ satisfies all CRB epigraph LMI constraints. -/
theorem posSemidef_crbEpigraphBlock_inv_diag [Fintype π] [DecidableEq π]
    {Jmat : Matrix π π ℝ} (hJ : Jmat.PosDef) (k : π) :
    (crbEpigraphBlock Jmat k (Jmat⁻¹ k k)).PosSemidef :=
  (posSemidef_crbEpigraphBlock_iff hJ k (Jmat⁻¹ k k)).mpr le_rfl

/-- Under nonnegative weights $\mu_k \ge 0$ and positive definite Fisher information matrix
$\mathbf{J}$, any auxiliary vector $\mathbf{t}$ satisfying the CRB epigraph LMI constraints bounds
the weighted CRB objective from above:
$\sum_k \mu_k [\mathbf{J}^{-1}]_{k,k} \le \sum_k \mu_k t_k$. -/
theorem weightedCrbObj_le_weightedAuxObj_of_posSemidef_crbEpigraphBlock
    [Fintype π] [DecidableEq π]
    {w t : π → ℝ} {Jmat : Matrix π π ℝ}
    (hw : ∀ k, 0 ≤ w k) (hJ : Jmat.PosDef)
    (ht : ∀ k, (crbEpigraphBlock Jmat k (t k)).PosSemidef) :
    weightedCrbObj w Jmat ≤ weightedAuxObj w t := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_left ((posSemidef_crbEpigraphBlock_iff hJ k (t k)).mp (ht k)) (hw k)

/-- Feasibility predicate for the direct MiLAC CRB minimization problem:
$\mathrm{diag}(\mathbf{p}) - \mathbf{W}^H \mathbf{W} \succeq \mathbf{0}$ and
$\mathbf{1}^\top \mathbf{p} \le P_T$. -/
def IsFeasibleP1 [Fintype ι] [Fintype μ] [DecidableEq μ]
    (PT : ℝ) (W : Matrix ι μ ℂ) (p : μ → ℝ) : Prop :=
  (powerDiag p - Wᴴ * W).PosSemidef ∧ ∑ m : μ, p m ≤ PT

@[simp, grind =]
theorem isFeasibleP1_iff [Fintype ι] [Fintype μ] [DecidableEq μ]
    (PT : ℝ) (W : Matrix ι μ ℂ) (p : μ → ℝ) :
    IsFeasibleP1 PT W p ↔ (powerDiag p - Wᴴ * W).PosSemidef ∧ ∑ m : μ, p m ≤ PT :=
  Iff.rfl

/-- A transmit beamforming matrix $\mathbf{W}$ admits a power allocation vector $\mathbf{p}$
satisfying `IsFeasibleP1 PT W p` if and only if $\mathbf{W} \in \mathcal{W}_{\mathsf{MiLAC}}(P_T)$.
-/
theorem exists_isFeasibleP1_iff_mem_milacBeamformingSet
    [Fintype ι] [Fintype μ] [DecidableEq μ]
    (PT : ℝ) (W : Matrix ι μ ℂ) :
    (∃ p : μ → ℝ, IsFeasibleP1 PT W p) ↔ W ∈ milacBeamformingSet PT := by
  constructor
  · rintro ⟨p, hPSD, hsum⟩
    exact ⟨p, nonneg_of_posSemidef_powerDiag_sub hPSD, hPSD, hsum⟩
  · rintro ⟨p, _, hPSD, hsum⟩
    exact ⟨p, hPSD, hsum⟩

/-- Feasibility predicate for the Schur-complement LMI reformulation of MiLAC transmit beamforming
design over $(\mathbf{W}, \mathbf{p}, \mathbf{t})$. -/
def IsFeasibleP2 [DecidableEq ι] [Fintype μ] [DecidableEq μ] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (PT : ℝ)
    (W : Matrix ι μ ℂ) (p : μ → ℝ) (t : π → ℝ) : Prop :=
  (∀ k : π, (crbEpigraphBlock (J (W * Wᴴ)) k (t k)).PosSemidef) ∧
    (milacLmiBlock W p).PosSemidef ∧ ∑ m : μ, p m ≤ PT

@[simp, grind =]
theorem isFeasibleP2_iff [DecidableEq ι] [Fintype μ] [DecidableEq μ] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (PT : ℝ)
    (W : Matrix ι μ ℂ) (p : μ → ℝ) (t : π → ℝ) :
    IsFeasibleP2 J PT W p t ↔
      (∀ k : π, (crbEpigraphBlock (J (W * Wᴴ)) k (t k)).PosSemidef) ∧
        (milacLmiBlock W p).PosSemidef ∧ ∑ m : μ, p m ≤ PT :=
  Iff.rfl

/-- When the Fisher information matrix $\mathbf{J}(\mathbf{W}\mathbf{W}^H)$ is positive definite,
feasibility in the LMI formulation is equivalent to feasibility of $(\mathbf{W}, \mathbf{p})$ in
the direct MiLAC formulation together with the componentwise CRB epigraph bounds
$[\mathbf{J}(\mathbf{W}\mathbf{W}^H)^{-1}]_{k,k} \le t_k$. -/
theorem isFeasibleP2_iff_isFeasibleP1_and_inv_le
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    [Fintype π] [DecidableEq π]
    {J : Matrix ι ι ℂ → Matrix π π ℝ} {PT : ℝ}
    {W : Matrix ι μ ℂ} {p : μ → ℝ} {t : π → ℝ}
    (hJ : (J (W * Wᴴ)).PosDef) :
    IsFeasibleP2 J PT W p t ↔
      IsFeasibleP1 PT W p ∧ ∀ k : π, (J (W * Wᴴ))⁻¹ k k ≤ t k := by
  simp only [IsFeasibleP2, IsFeasibleP1, posSemidef_crbEpigraphBlock_iff hJ,
    posSemidef_milacLmiBlock_iff]
  tauto

/-- Every feasible tuple of the MiLAC epigraph SDP automatically yields a positive definite
Fisher information matrix $\mathbf{J}(\mathbf{W}\mathbf{W}^H)$. -/
theorem IsFeasibleP2.fim_posDef [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    [Finite π] [DecidableEq π]
    {J : Matrix ι ι ℂ → Matrix π π ℝ} {PT : ℝ}
    {W : Matrix ι μ ℂ} {p : μ → ℝ} {t : π → ℝ}
    (h : IsFeasibleP2 J PT W p t) :
    (J (W * Wᴴ)).PosDef :=
  posDef_of_forall_posSemidef_crbEpigraphBlock h.1

private theorem weightedCrbObj_nonneg [Fintype π] [DecidableEq π]
    {w : π → ℝ} (hw : ∀ k, 0 ≤ w k) {Jmat : Matrix π π ℝ} (hJ : Jmat.PosDef) :
    0 ≤ weightedCrbObj w Jmat :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) hJ.inv.diag_pos.le

private theorem sInf_eq_of_subset_of_exists_le {S₁ S₂ : Set ℝ}
    (hsub : S₂ ⊆ S₁) (hle : ∀ x ∈ S₁, ∃ y ∈ S₂, y ≤ x) (hnn : ∀ y ∈ S₂, 0 ≤ y) :
    sInf S₁ = sInf S₂ := by
  by_cases hne : S₂.Nonempty
  · have hne₁ : S₁.Nonempty := hne.mono hsub
    have hbdd₂ : BddBelow S₂ := ⟨0, fun y hy ↦ hnn y hy⟩
    have hbdd₁ : BddBelow S₁ := ⟨0, fun x hx ↦ by
      rcases hle x hx with ⟨y, hy, hyx⟩
      exact (hnn y hy).trans hyx⟩
    refine le_antisymm (csInf_le_csInf hbdd₁ hne hsub) (le_csInf hne₁ fun x hx ↦ ?_)
    rcases hle x hx with ⟨y, hy, hyx⟩
    exact (csInf_le hbdd₂ hy).trans hyx
  · have h2 : S₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have h1 : S₁ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      rcases hle x hx with ⟨y, hy, _⟩
      exact hne ⟨y, hy⟩
    rw [h1, h2]

/-- Exact equivalence of optimal objective values (`sInf`) between the MiLAC epigraph SDP
formulation and the direct weighted CRB minimization problem under nonnegative weights. -/
theorem sInf_weightedAuxObj_isFeasibleP2_eq_sInf_weightedCrbObj_isFeasibleP1
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] [Fintype π] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) {w : π → ℝ} (hw : ∀ k, 0 ≤ w k) (PT : ℝ) :
    sInf {v : ℝ | ∃ (W : Matrix ι μ ℂ) (p : μ → ℝ) (t : π → ℝ),
      IsFeasibleP2 J PT W p t ∧ v = weightedAuxObj w t} =
    sInf {v : ℝ | ∃ (W : Matrix ι μ ℂ) (p : μ → ℝ),
      IsFeasibleP1 PT W p ∧ (J (W * Wᴴ)).PosDef ∧ v = weightedCrbObj w (J (W * Wᴴ))} := by
  refine sInf_eq_of_subset_of_exists_le ?_ ?_ ?_
  · rintro v ⟨W, p, hP1, hJ, rfl⟩
    refine ⟨W, p, fun k ↦ (J (W * Wᴴ))⁻¹ k k, ?_, rfl⟩
    exact (isFeasibleP2_iff_isFeasibleP1_and_inv_le hJ).mpr ⟨hP1, fun _ ↦ le_rfl⟩
  · rintro v ⟨W, p, t, hP2, rfl⟩
    have hJ : (J (W * Wᴴ)).PosDef := hP2.fim_posDef
    have hP1 : IsFeasibleP1 PT W p := ((isFeasibleP2_iff_isFeasibleP1_and_inv_le hJ).mp hP2).1
    exact ⟨weightedCrbObj w (J (W * Wᴴ)), ⟨W, p, hP1, hJ, rfl⟩,
      weightedCrbObj_le_weightedAuxObj_of_posSemidef_crbEpigraphBlock hw hJ hP2.1⟩
  · rintro v ⟨W, p, _, hJ, rfl⟩
    exact weightedCrbObj_nonneg hw hJ

/-- Feasibility predicate for the variable-splitting MiLAC transmit beamforming formulation with
auxiliary matrix $\mathbf{X} = \mathbf{W}$ and covariance $\mathbf{R}_x = \mathbf{X}\mathbf{X}^H$.
-/
def IsFeasibleP3 [DecidableEq ι] [Fintype μ] [DecidableEq μ] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (PT : ℝ)
    (W X : Matrix ι μ ℂ) (Rx : Matrix ι ι ℂ) (p : μ → ℝ) (t : π → ℝ) : Prop :=
  (∀ k : π, (crbEpigraphBlock (J Rx) k (t k)).PosSemidef) ∧
    (milacLmiBlock W p).PosSemidef ∧ ∑ m : μ, p m ≤ PT ∧ W = X ∧ X * Xᴴ = Rx

@[simp, grind =]
theorem isFeasibleP3_iff [DecidableEq ι] [Fintype μ] [DecidableEq μ] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (PT : ℝ)
    (W X : Matrix ι μ ℂ) (Rx : Matrix ι ι ℂ) (p : μ → ℝ) (t : π → ℝ) :
    IsFeasibleP3 J PT W X Rx p t ↔
      (∀ k : π, (crbEpigraphBlock (J Rx) k (t k)).PosSemidef) ∧
        (milacLmiBlock W p).PosSemidef ∧ ∑ m : μ, p m ≤ PT ∧ W = X ∧ X * Xᴴ = Rx :=
  Iff.rfl

/-- Equivalence between the variable-splitting constraints and the direct LMI formulation coupled
with $\mathbf{W} = \mathbf{X}$ and $\mathbf{X}\mathbf{X}^H = \mathbf{R}_x$. -/
theorem isFeasibleP3_iff_isFeasibleP2
    [DecidableEq ι] [Fintype μ] [DecidableEq μ] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (PT : ℝ)
    (W X : Matrix ι μ ℂ) (Rx : Matrix ι ι ℂ) (p : μ → ℝ) (t : π → ℝ) :
    IsFeasibleP3 J PT W X Rx p t ↔
      IsFeasibleP2 J PT W p t ∧ W = X ∧ X * Xᴴ = Rx := by
  constructor
  · rintro ⟨hCRB, hLMI, hsum, rfl, rfl⟩
    exact ⟨⟨hCRB, hLMI, hsum⟩, rfl, rfl⟩
  · rintro ⟨⟨hCRB, hLMI, hsum⟩, rfl, rfl⟩
    exact ⟨hCRB, hLMI, hsum, rfl, rfl⟩

/-- Eliminating the auxiliary variables $(\mathbf{X}, \mathbf{R}_x)$ from the variable-splitting
formulation recovers the exact feasible set of the LMI formulation. -/
theorem exists_isFeasibleP3_iff_isFeasibleP2
    [DecidableEq ι] [Fintype μ] [DecidableEq μ] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (PT : ℝ)
    (W : Matrix ι μ ℂ) (p : μ → ℝ) (t : π → ℝ) :
    (∃ (X : Matrix ι μ ℂ) (Rx : Matrix ι ι ℂ), IsFeasibleP3 J PT W X Rx p t) ↔
      IsFeasibleP2 J PT W p t := by
  constructor
  · rintro ⟨X, Rx, h⟩
    exact ((isFeasibleP3_iff_isFeasibleP2 J PT W X Rx p t).mp h).1
  · intro h
    exact ⟨W, W * Wᴴ, (isFeasibleP3_iff_isFeasibleP2 J PT W W (W * Wᴴ) p t).mpr ⟨h, rfl, rfl⟩⟩

/-! ### Augmented Lagrangian Formulation and Inner-Loop Subproblems -/

/-- Feasibility predicate for the Penalty Dual Decomposition (PDD) augmented Lagrangian problem
obtained by dualizing the coupling equality $\mathbf{W} = \mathbf{X}$. -/
def IsFeasibleP4 [DecidableEq ι] [Fintype μ] [DecidableEq μ] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (PT : ℝ)
    (W X : Matrix ι μ ℂ) (Rx : Matrix ι ι ℂ) (p : μ → ℝ) (t : π → ℝ) : Prop :=
  (∀ k : π, (crbEpigraphBlock (J Rx) k (t k)).PosSemidef) ∧
    (milacLmiBlock W p).PosSemidef ∧ ∑ m : μ, p m ≤ PT ∧ X * Xᴴ = Rx

@[simp, grind =]
theorem isFeasibleP4_iff [DecidableEq ι] [Fintype μ] [DecidableEq μ] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (PT : ℝ)
    (W X : Matrix ι μ ℂ) (Rx : Matrix ι ι ℂ) (p : μ → ℝ) (t : π → ℝ) :
    IsFeasibleP4 J PT W X Rx p t ↔
      (∀ k : π, (crbEpigraphBlock (J Rx) k (t k)).PosSemidef) ∧
        (milacLmiBlock W p).PosSemidef ∧ ∑ m : μ, p m ≤ PT ∧ X * Xᴴ = Rx :=
  Iff.rfl

/-- Feasibility in the variable-splitting problem is equivalent to feasibility in the PDD relaxed
problem together with the primal consensus constraint $\mathbf{W} = \mathbf{X}$. -/
theorem isFeasibleP3_iff_isFeasibleP4_and_eq
    [DecidableEq ι] [Fintype μ] [DecidableEq μ] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (PT : ℝ)
    (W X : Matrix ι μ ℂ) (Rx : Matrix ι ι ℂ) (p : μ → ℝ) (t : π → ℝ) :
    IsFeasibleP3 J PT W X Rx p t ↔ IsFeasibleP4 J PT W X Rx p t ∧ W = X := by
  simp only [IsFeasibleP3, IsFeasibleP4]
  tauto

/-- The PDD augmented Lagrangian objective function
$\sum_{k \in \pi} \mu_k t_k + \frac{1}{2\rho} \|\mathbf{W} - \mathbf{X} + \rho \boldsymbol{\Gamma}
\|_F^2$. -/
noncomputable def pddAugLagObj [Fintype ι] [Fintype μ] [Fintype π]
    (w : π → ℝ) (ρ : ℝ) (Γ W X : Matrix ι μ ℂ) (t : π → ℝ) : ℝ :=
  weightedAuxObj w t + (1 / (2 * ρ)) * frobeniusNormSq (W - X + (ρ : ℂ) • Γ)

theorem pddAugLagObj_def [Fintype ι] [Fintype μ] [Fintype π]
    (w : π → ℝ) (ρ : ℝ) (Γ W X : Matrix ι μ ℂ) (t : π → ℝ) :
    pddAugLagObj w ρ Γ W X t =
      weightedAuxObj w t + (1 / (2 * ρ)) * frobeniusNormSq (W - X + (ρ : ℂ) • Γ) :=
  rfl

/-- Scaling a complex matrix by a real scalar $c$ scales its squared Frobenius norm by $c^2$. -/
theorem frobeniusNormSq_real_smul [Fintype ι] [Fintype μ]
    (c : ℝ) (A : Matrix ι μ ℂ) :
    frobeniusNormSq ((c : ℂ) • A) = c ^ 2 * frobeniusNormSq A := by
  rw [frobeniusNormSq_eq_sum_norm_sq, frobeniusNormSq_eq_sum_norm_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Complex.norm_real, mul_pow, sq_abs]

@[simp, grind =]
theorem frobeniusNormSq_zero [Fintype ι] [Fintype μ] :
    frobeniusNormSq (0 : Matrix ι μ ℂ) = 0 := by
  simp [frobeniusNormSq_def]

@[simp, grind =]
theorem frobeniusNormSq_neg [Fintype ι] [Fintype μ] (A : Matrix ι μ ℂ) :
    frobeniusNormSq (-A) = frobeniusNormSq A := by
  simp [frobeniusNormSq_def]

theorem frobeniusNormSq_sub_comm [Fintype ι] [Fintype μ] (A B : Matrix ι μ ℂ) :
    frobeniusNormSq (A - B) = frobeniusNormSq (B - A) := by
  rw [← neg_sub B A, frobeniusNormSq_neg]

/-- When primal consensus $\mathbf{W} = \mathbf{X}$ holds, the augmented Lagrangian objective
reduces to $\sum_k \mu_k t_k + \frac{\rho}{2} \|\boldsymbol{\Gamma}\|_F^2$. -/
theorem pddAugLagObj_self [Fintype ι] [Fintype μ] [Fintype π]
    (w : π → ℝ) (ρ : ℝ) (Γ W : Matrix ι μ ℂ) (t : π → ℝ) :
    pddAugLagObj w ρ Γ W W t = weightedAuxObj w t + (ρ / 2) * frobeniusNormSq Γ := by
  rw [pddAugLagObj, sub_self, zero_add, frobeniusNormSq_real_smul]
  by_cases hρ : ρ = 0
  · simp [hρ]
  · congr 1
    field_simp [hρ]

/-- When primal consensus $\mathbf{W} = \mathbf{X}$ holds and the dual multiplier vanishes
($\boldsymbol{\Gamma} = \mathbf{0}$), the augmented Lagrangian objective coincides with the
original weighted auxiliary objective $\sum_k \mu_k t_k$. -/
@[simp, grind =]
theorem pddAugLagObj_zero_dual_self [Fintype ι] [Fintype μ] [Fintype π]
    (w : π → ℝ) (ρ : ℝ) (W : Matrix ι μ ℂ) (t : π → ℝ) :
    pddAugLagObj w ρ 0 W W t = weightedAuxObj w t := by
  simp [pddAugLagObj_self]

/-- Feasibility predicate for the first inner-loop SDP block update over
$(\mathbf{R}_x, \mathbf{t})$. -/
def IsFeasibleP5 [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (Rx : Matrix ι ι ℂ) (t : π → ℝ) : Prop :=
  (∀ k : π, (crbEpigraphBlock (J Rx) k (t k)).PosSemidef) ∧ Rx.PosSemidef

@[simp, grind =]
theorem isFeasibleP5_iff [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (Rx : Matrix ι ι ℂ) (t : π → ℝ) :
    IsFeasibleP5 J Rx t ↔
      (∀ k : π, (crbEpigraphBlock (J Rx) k (t k)).PosSemidef) ∧ Rx.PosSemidef :=
  Iff.rfl

/-- For any positively homogeneous Fisher information map $\mathbf{J}$, the feasible set of the
$(\mathbf{R}_x, \mathbf{t})$ SDP subproblem is invariant under positive rescaling
$(\mathbf{R}_x, \mathbf{t}) \mapsto (c \mathbf{R}_x, c^{-1} \mathbf{t})$ for all $c > 0$. -/
theorem isFeasibleP5_scale_of_homogeneous [Finite π] [DecidableEq π]
    {J : Matrix ι ι ℂ → Matrix π π ℝ}
    (hJ : ∀ c : ℝ, 0 < c → ∀ Rx, J ((c : ℂ) • Rx) = c • J Rx)
    {Rx : Matrix ι ι ℂ} {t : π → ℝ}
    (h : IsFeasibleP5 J Rx t) {c : ℝ} (hc : 0 < c) :
    IsFeasibleP5 J ((c : ℂ) • Rx) (fun k ↦ c⁻¹ * t k) := by
  let _ : Fintype π := Fintype.ofFinite π
  have hJ_pd := posDef_of_forall_posSemidef_crbEpigraphBlock h.1
  have hinv : (c • J Rx)⁻¹ = c⁻¹ • (J Rx)⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ_pd.det_pos.ne')]
  have hRx_c : ((c : ℂ) • Rx).PosSemidef := by
    rw [show (c : ℂ) • Rx = c • Rx by ext i j; simp [Complex.real_smul]]
    exact h.2.smul hc.le
  refine ⟨fun k ↦ ?_, hRx_c⟩
  rw [hJ c hc Rx, posSemidef_crbEpigraphBlock_iff (hJ_pd.smul hc), hinv, Matrix.smul_apply,
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    ((posSemidef_crbEpigraphBlock_iff hJ_pd k (t k)).mp (h.1 k)) (inv_nonneg.mpr hc.le)

/-- Without an upper bound on $\mathrm{tr}(\mathbf{R}_x)$, any positively homogeneous Fisher
information map admitting a feasible pair $(\mathbf{R}_{x,0}, \mathbf{t}_0)$ with
$\mathfrak{R}(\mathrm{tr}(\mathbf{R}_{x,0})) > 0$ has feasible points with trace exceeding any
$P_T \in \mathbb{R}$ and weighted objective strictly below any $\varepsilon > 0$. -/
theorem isFeasibleP5_unbounded_trace_and_obj_lt_eps [Fintype ι] [Fintype π] [DecidableEq π]
    {J : Matrix ι ι ℂ → Matrix π π ℝ}
    (hJ : ∀ c : ℝ, 0 < c → ∀ Rx, J ((c : ℂ) • Rx) = c • J Rx)
    {Rx₀ : Matrix ι ι ℂ} {t₀ : π → ℝ}
    (hfeas₀ : IsFeasibleP5 J Rx₀ t₀) (htr₀ : 0 < Complex.re Rx₀.trace)
    {w : π → ℝ} (hw : ∀ k, 0 ≤ w k) (PT : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Rx : Matrix ι ι ℂ) (t : π → ℝ),
      IsFeasibleP5 J Rx t ∧ PT < Complex.re Rx.trace ∧
        0 ≤ weightedAuxObj w t ∧ weightedAuxObj w t < ε := by
  let c : ℝ := max 1 (max ((PT + 1) / Complex.re Rx₀.trace) ((weightedAuxObj w t₀ + 1) / ε))
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hfeas := isFeasibleP5_scale_of_homogeneous hJ hfeas₀ hc
  refine ⟨(c : ℂ) • Rx₀, fun k ↦ c⁻¹ * t₀ k, hfeas, ?_, ?_, ?_⟩
  · have hmul : PT + 1 ≤ c * Complex.re Rx₀.trace :=
      (div_le_iff₀ htr₀).mp ((le_max_left _ _).trans (le_max_right _ _))
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  · have hJ_pd := posDef_of_forall_posSemidef_crbEpigraphBlock hfeas.1
    exact (weightedCrbObj_nonneg hw hJ_pd).trans
      (weightedCrbObj_le_weightedAuxObj_of_posSemidef_crbEpigraphBlock hw hJ_pd hfeas.1)
  · have hobj_eq : weightedAuxObj w (fun k ↦ c⁻¹ * t₀ k) = c⁻¹ * weightedAuxObj w t₀ := by
      simp only [weightedAuxObj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hmul : weightedAuxObj w t₀ + 1 ≤ c * ε :=
      (div_le_iff₀ hε).mp ((le_max_right _ _).trans (le_max_right _ _))
    rw [hobj_eq, inv_mul_lt_iff₀ hc]
    linarith

/-- Feasibility predicate for the second inner-loop SDP block update over
$(\mathbf{W}, \mathbf{p})$. -/
def IsFeasibleP6 [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (PT : ℝ) (W : Matrix ι μ ℂ) (p : μ → ℝ) : Prop :=
  (milacLmiBlock W p).PosSemidef ∧ ∑ m : μ, p m ≤ PT

@[simp, grind =]
theorem isFeasibleP6_iff [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (PT : ℝ) (W : Matrix ι μ ℂ) (p : μ → ℝ) :
    IsFeasibleP6 PT W p ↔ (milacLmiBlock W p).PosSemidef ∧ ∑ m : μ, p m ≤ PT :=
  Iff.rfl

/-- By the Schur complement, the feasible set of the $(\mathbf{W}, \mathbf{p})$ subproblem coincides
with the feasible set of the direct MiLAC beamforming problem. -/
theorem isFeasibleP6_iff_isFeasibleP1 [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (PT : ℝ) (W : Matrix ι μ ℂ) (p : μ → ℝ) :
    IsFeasibleP6 PT W p ↔ IsFeasibleP1 PT W p := by
  simp [IsFeasibleP6, IsFeasibleP1, posSemidef_milacLmiBlock_iff]

/-- Every feasible tuple of the PDD augmented Lagrangian problem projects onto feasible points of
the $(\mathbf{R}_x, \mathbf{t})$ and $(\mathbf{W}, \mathbf{p})$ inner-loop subproblems. -/
theorem isFeasibleP4_imp_isFeasibleP5_and_isFeasibleP6
    [Finite ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] [DecidableEq π]
    {J : Matrix ι ι ℂ → Matrix π π ℝ} {PT : ℝ}
    {W X : Matrix ι μ ℂ} {Rx : Matrix ι ι ℂ} {p : μ → ℝ} {t : π → ℝ}
    (h : IsFeasibleP4 J PT W X Rx p t) :
    IsFeasibleP5 J Rx t ∧ IsFeasibleP6 PT W p := by
  rcases h with ⟨hCRB, hLMI, hsum, rfl⟩
  exact ⟨⟨hCRB, posSemidef_self_mul_conjTranspose X⟩, ⟨hLMI, hsum⟩⟩

/-- With $(\mathbf{W}, \mathbf{X}, \boldsymbol{\Gamma}, \rho)$ fixed, comparing the augmented
Lagrangian objective across candidate vectors $\mathbf{t}_1, \mathbf{t}_2$ reduces to comparing
the linear auxiliary objective `weightedAuxObj w`. -/
theorem pddAugLagObj_le_iff_weightedAuxObj_le [Fintype ι] [Fintype μ] [Fintype π]
    (w : π → ℝ) (ρ : ℝ) (Γ W X : Matrix ι μ ℂ) (t₁ t₂ : π → ℝ) :
    pddAugLagObj w ρ Γ W X t₁ ≤ pddAugLagObj w ρ Γ W X t₂ ↔
      weightedAuxObj w t₁ ≤ weightedAuxObj w t₂ :=
  add_le_add_iff_right _

/-- With $(\mathbf{X}, \mathbf{t}, \boldsymbol{\Gamma})$ fixed and $\rho > 0$, comparing the
augmented Lagrangian objective across candidate beamforming matrices $\mathbf{W}_1, \mathbf{W}_2$
reduces to comparing the squared Frobenius penalty
$\|\mathbf{W} - \mathbf{X} + \rho \boldsymbol{\Gamma}\|_F^2$. -/
theorem pddAugLagObj_le_iff_frobeniusNormSq_le [Fintype ι] [Fintype μ] [Fintype π]
    (w : π → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (Γ W₁ W₂ X : Matrix ι μ ℂ) (t : π → ℝ) :
    pddAugLagObj w ρ Γ W₁ X t ≤ pddAugLagObj w ρ Γ W₂ X t ↔
      frobeniusNormSq (W₁ - X + (ρ : ℂ) • Γ) ≤ frobeniusNormSq (W₂ - X + (ρ : ℂ) • Γ) := by
  have hpos : 0 < 1 / (2 * ρ) := by positivity
  rw [pddAugLagObj, pddAugLagObj, add_le_add_iff_left, mul_le_mul_iff_right₀ hpos]

/-! ### Unitary Procrustes Subproblem and Closed-Form SVD Solution -/

/-- The target matrix $\boldsymbol{\Delta} \triangleq \rho \boldsymbol{\Gamma} + \mathbf{W}$ in the
$\mathbf{X}$-update subproblem. -/
def pddTargetDelta (ρ : ℝ) (Γ W : Matrix ι μ ℂ) : Matrix ι μ ℂ :=
  (ρ : ℂ) • Γ + W

theorem pddTargetDelta_def (ρ : ℝ) (Γ W : Matrix ι μ ℂ) :
    pddTargetDelta ρ Γ W = (ρ : ℂ) • Γ + W :=
  rfl

/-- The augmented Lagrangian penalty $\|\mathbf{W} - \mathbf{X} + \rho \boldsymbol{\Gamma}\|_F^2$
equals $\|\mathbf{X} - \boldsymbol{\Delta}\|_F^2$ with
$\boldsymbol{\Delta} = \rho \boldsymbol{\Gamma} + \mathbf{W}$. -/
theorem frobeniusNormSq_pdd_eq_sub_pddTargetDelta [Fintype ι] [Fintype μ]
    (ρ : ℝ) (Γ W X : Matrix ι μ ℂ) :
    frobeniusNormSq (W - X + (ρ : ℂ) • Γ) = frobeniusNormSq (X - pddTargetDelta ρ Γ W) := by
  have hEq : W - X + (ρ : ℂ) • Γ = -(X - pddTargetDelta ρ Γ W) := by
    rw [pddTargetDelta]
    abel
  rw [hEq, frobeniusNormSq_neg]

private theorem re_trace_conjTranspose (A : Matrix ι ι ℂ) [Fintype ι] :
    Complex.re Aᴴ.trace = Complex.re A.trace := by
  rw [trace_conjTranspose, RCLike.star_def, Complex.conj_re]

/-- Expansion of the squared Frobenius distance between two matrices:
$\|\mathbf{X} - \boldsymbol{\Delta}\|_F^2 = \mathfrak{R}(\mathrm{tr}(\mathbf{X}\mathbf{X}^H))
- 2 \mathfrak{R}(\mathrm{tr}(\boldsymbol{\Delta}^H \mathbf{X}))
+ \mathfrak{R}(\mathrm{tr}(\boldsymbol{\Delta}\boldsymbol{\Delta}^H))$. -/
theorem frobeniusNormSq_sub [Fintype ι] [Fintype μ] (X Δ : Matrix ι μ ℂ) :
    frobeniusNormSq (X - Δ) =
      Complex.re (X * Xᴴ).trace - 2 * Complex.re (Δᴴ * X).trace +
        Complex.re (Δ * Δᴴ).trace := by
  have hexp : (X - Δ) * (X - Δ)ᴴ = X * Xᴴ - X * Δᴴ - Δ * Xᴴ + Δ * Δᴴ := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  have htr1 : Complex.re (X * Δᴴ).trace = Complex.re (Δᴴ * X).trace := by
    rw [trace_mul_comm]
  have htr2 : Complex.re (Δ * Xᴴ).trace = Complex.re (Δᴴ * X).trace := by
    have hconj : (Δ * Xᴴ)ᴴ = X * Δᴴ := by simp [conjTranspose_mul]
    rw [← re_trace_conjTranspose (Δ * Xᴴ), hconj, htr1]
  rw [frobeniusNormSq_def, hexp, trace_add, trace_sub, trace_sub, Complex.add_re,
    Complex.sub_re, Complex.sub_re, htr1, htr2]
  ring

/-- When $\mathbf{X} \mathbf{X}^H = \mathbf{R}_x$, the squared Frobenius distance expands as
$\|\mathbf{X} - \boldsymbol{\Delta}\|_F^2 = \mathfrak{R}(\mathrm{tr}(\mathbf{R}_x))
- 2 \mathfrak{R}(\mathrm{tr}(\boldsymbol{\Delta}^H \mathbf{X}))
+ \mathfrak{R}(\mathrm{tr}(\boldsymbol{\Delta}\boldsymbol{\Delta}^H))$. -/
theorem frobeniusNormSq_sub_of_mul_conjTranspose_eq [Fintype ι]
    {X Δ Rx : Matrix ι ι ℂ} (hX : X * Xᴴ = Rx) :
    frobeniusNormSq (X - Δ) =
      Complex.re Rx.trace - 2 * Complex.re (Δᴴ * X).trace + Complex.re (Δ * Δᴴ).trace := by
  rw [frobeniusNormSq_sub, hX]

/-- The Procrustes product matrix $\boldsymbol{\Psi} \triangleq \mathbf{R}_x^{1/2}
\boldsymbol{\Delta}$. -/
def procrustesPsi [Fintype ι] (RxSqrt Δ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  RxSqrt * Δ

theorem procrustesPsi_def [Fintype ι] (RxSqrt Δ : Matrix ι ι ℂ) :
    procrustesPsi RxSqrt Δ = RxSqrt * Δ :=
  rfl

/-- Parameterizing $\mathbf{X} = \mathbf{R}_x^{1/2} \mathbf{Q}$ with Hermitian square root
$\mathbf{R}_x^{1/2}$ ($\mathbf{R}_x^{1/2} \mathbf{R}_x^{1/2} = \mathbf{R}_x$) and unitary
$\mathbf{Q}$ ($\mathbf{Q}\mathbf{Q}^H = \mathbf{I}$) automatically satisfies the covariance
constraint $\mathbf{X}\mathbf{X}^H = \mathbf{R}_x$. -/
theorem mul_conjTranspose_of_isHermitian_sq_of_unitary [Fintype ι] [DecidableEq ι]
    {RxSqrt Rx Q : Matrix ι ι ℂ}
    (hHerm : RxSqrt.IsHermitian) (hSq : RxSqrt * RxSqrt = Rx) (hQ : Q * Qᴴ = 1) :
    (RxSqrt * Q) * (RxSqrt * Q)ᴴ = Rx := by
  calc (RxSqrt * Q) * (RxSqrt * Q)ᴴ
    _ = RxSqrt * (Q * Qᴴ) * RxSqrtᴴ := by
        rw [conjTranspose_mul]
        noncomm_ring
    _ = RxSqrt * RxSqrt := by rw [hQ, mul_one, hHerm.eq]
    _ = Rx := hSq

/-- For any Hermitian matrix $\mathbf{R}_x^{1/2}$,
$\boldsymbol{\Delta}^H (\mathbf{R}_x^{1/2} \mathbf{Q}) =
(\mathbf{R}_x^{1/2} \boldsymbol{\Delta})^H \mathbf{Q}$. -/
theorem conjTranspose_mul_rxSqrt_mul [Fintype ι]
    {RxSqrt : Matrix ι ι ℂ} (hHerm : RxSqrt.IsHermitian) (Δ Q : Matrix ι ι ℂ) :
    Δᴴ * (RxSqrt * Q) = (procrustesPsi RxSqrt Δ)ᴴ * Q := by
  rw [procrustesPsi, conjTranspose_mul, hHerm.eq, Matrix.mul_assoc]

/-- Under the substitution $\mathbf{X} = \mathbf{R}_x^{1/2} \mathbf{Q}$ with Hermitian
$\mathbf{R}_x^{1/2}$, the inner product $\mathfrak{R}(\mathrm{tr}(\boldsymbol{\Delta}^H
\mathbf{X}))$ equals $\mathfrak{R}(\mathrm{tr}(\boldsymbol{\Psi}^H \mathbf{Q}))$ where
$\boldsymbol{\Psi} = \mathbf{R}_x^{1/2} \boldsymbol{\Delta}$. -/
theorem re_trace_conjTranspose_mul_rxSqrt_mul [Fintype ι]
    {RxSqrt : Matrix ι ι ℂ} (hHerm : RxSqrt.IsHermitian) (Δ Q : Matrix ι ι ℂ) :
    Complex.re (Δᴴ * (RxSqrt * Q)).trace =
      Complex.re ((procrustesPsi RxSqrt Δ)ᴴ * Q).trace := by
  rw [conjTranspose_mul_rxSqrt_mul hHerm]

/-- The closed-form optimal unitary factor $\mathbf{Q}^\star = \mathbf{U} \mathbf{V}^H$ from a
singular value decomposition $\boldsymbol{\Psi} = \mathbf{U} \boldsymbol{\Sigma} \mathbf{V}^H$. -/
def procrustesOptQ [Fintype ι] (U V : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  U * Vᴴ

theorem procrustesOptQ_def [Fintype ι] (U V : Matrix ι ι ℂ) :
    procrustesOptQ U V = U * Vᴴ :=
  rfl

/-- The closed-form optimal auxiliary matrix
$\mathbf{X}^\star = \mathbf{R}_x^{1/2} \mathbf{U} \mathbf{V}^H$. -/
def procrustesOptX [Fintype ι] (RxSqrt U V : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  RxSqrt * procrustesOptQ U V

theorem procrustesOptX_def [Fintype ι] (RxSqrt U V : Matrix ι ι ℂ) :
    procrustesOptX RxSqrt U V = RxSqrt * (U * Vᴴ) :=
  rfl

/-- If $\mathbf{U}$ and $\mathbf{V}$ are unitary ($\mathbf{U}^H \mathbf{U} = \mathbf{I}$ and
$\mathbf{V}^H \mathbf{V} = \mathbf{I}$), then $\mathbf{Q}^\star = \mathbf{U}\mathbf{V}^H$ satisfies
$\mathbf{Q}^\star (\mathbf{Q}^\star)^H = \mathbf{I}$. -/
theorem procrustesOptQ_mul_conjTranspose [Fintype ι] [DecidableEq ι]
    {U V : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    procrustesOptQ U V * (procrustesOptQ U V)ᴴ = 1 := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  calc (U * Vᴴ) * (U * Vᴴ)ᴴ
    _ = U * (Vᴴ * V) * Uᴴ := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
        noncomm_ring
    _ = 1 := by rw [hV, mul_one, hUU]

/-- If $\mathbf{U}$ and $\mathbf{V}$ are unitary ($\mathbf{U}^H \mathbf{U} = \mathbf{I}$ and
$\mathbf{V}^H \mathbf{V} = \mathbf{I}$), then $\mathbf{Q}^\star = \mathbf{U}\mathbf{V}^H$ satisfies
$(\mathbf{Q}^\star)^H \mathbf{Q}^\star = \mathbf{I}$. -/
theorem conjTranspose_mul_procrustesOptQ [Fintype ι] [DecidableEq ι]
    {U V : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (procrustesOptQ U V)ᴴ * procrustesOptQ U V = 1 :=
  mul_eq_one_comm.mp (procrustesOptQ_mul_conjTranspose hU hV)

/-- The closed-form SVD solution $\mathbf{X}^\star = \mathbf{R}_x^{1/2} \mathbf{U}\mathbf{V}^H$
satisfies the transmit covariance constraint $\mathbf{X}^\star (\mathbf{X}^\star)^H = \mathbf{R}_x$.
-/
theorem procrustesOptX_mul_conjTranspose [Fintype ι] [DecidableEq ι]
    {RxSqrt Rx U V : Matrix ι ι ℂ}
    (hHerm : RxSqrt.IsHermitian) (hSq : RxSqrt * RxSqrt = Rx)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    procrustesOptX RxSqrt U V * (procrustesOptX RxSqrt U V)ᴴ = Rx :=
  mul_conjTranspose_of_isHermitian_sq_of_unitary hHerm hSq (procrustesOptQ_mul_conjTranspose hU hV)

/-- Every diagonal entry of a unitary matrix $\mathbf{W}$ ($\mathbf{W}^H \mathbf{W} = \mathbf{I}$)
has real part bounded above by $1$. -/
theorem re_diag_le_one_of_conjTranspose_mul_self_eq_one [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : Wᴴ * W = 1) (i : ι) :
    Complex.re (W i i) ≤ 1 := by
  have h1 : Complex.re ((Wᴴ * W) i i) = 1 := by
    rw [hW]
    simp
  have hsum : Complex.re ((Wᴴ * W) i i) = ∑ j : ι, ‖W j i‖ ^ 2 := by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hle_sum : ‖W i i‖ ^ 2 ≤ ∑ j : ι, ‖W j i‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖W j i‖) (Finset.mem_univ i)
  have hnorm_sq : ‖W i i‖ ^ 2 ≤ 1 := by linarith
  have hre_norm : Complex.re (W i i) ≤ ‖W i i‖ := Complex.re_le_norm (W i i)
  have hnorm_nonneg : 0 ≤ ‖W i i‖ := norm_nonneg (W i i)
  nlinarith

private theorem conjTranspose_diagonal_ofReal [DecidableEq ι] (σ : ι → ℝ) :
    (Matrix.diagonal fun i : ι ↦ (σ i : ℂ))ᴴ = Matrix.diagonal fun i : ι ↦ (σ i : ℂ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [diagonal_apply_ne, h, Ne.symm h]

/-- At the closed-form SVD solution $\mathbf{Q}^\star = \mathbf{U}\mathbf{V}^H$ of
$\boldsymbol{\Psi} = \mathbf{U} \boldsymbol{\Sigma} \mathbf{V}^H$, the trace inner product equals
the sum of the singular values:
$\mathfrak{R}(\mathrm{tr}(\boldsymbol{\Psi}^H \mathbf{Q}^\star)) = \sum_i \sigma_i$. -/
theorem re_trace_conjTranspose_mul_procrustesOptQ_of_svd [Fintype ι] [DecidableEq ι]
    {Ψ U V : Matrix ι ι ℂ} {σ : ι → ℝ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hΨ : Ψ = U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ) :
    Complex.re (Ψᴴ * procrustesOptQ U V).trace = ∑ i : ι, σ i := by
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (σ i : ℂ)
  have hD : Dᴴ = D := conjTranspose_diagonal_ofReal σ
  have hΨH : Ψᴴ = V * D * Uᴴ := by
    rw [hΨ]
    change (U * D * Vᴴ)ᴴ = V * D * Uᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD, Matrix.mul_assoc]
  have hprod : Ψᴴ * procrustesOptQ U V = V * D * Vᴴ := by
    calc Ψᴴ * (U * Vᴴ)
      _ = V * D * (Uᴴ * U) * Vᴴ := by
          rw [hΨH]
          noncomm_ring
      _ = V * D * Vᴴ := by rw [hU, mul_one]
  have htr : (Ψᴴ * procrustesOptQ U V).trace = D.trace := by
    rw [hprod, trace_mul_comm, ← Matrix.mul_assoc, hV, one_mul]
  rw [htr]
  simp [D, trace_diagonal]

/-- Von Neumann–Procrustes trace inequality: for any matrix with singular value decomposition
$\boldsymbol{\Psi} = \mathbf{U} \boldsymbol{\Sigma} \mathbf{V}^H$ ($\sigma_i \ge 0$) and any
unitary matrix $\mathbf{Q}$ ($\mathbf{Q}\mathbf{Q}^H = \mathbf{I}$),
$\mathfrak{R}(\mathrm{tr}(\boldsymbol{\Psi}^H \mathbf{Q})) \le \sum_i \sigma_i =
\mathfrak{R}(\mathrm{tr}(\boldsymbol{\Psi}^H \mathbf{U}\mathbf{V}^H))$. -/
theorem re_trace_conjTranspose_mul_le_of_svd [Fintype ι] [DecidableEq ι]
    {Ψ U V Q : Matrix ι ι ℂ} {σ : ι → ℝ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hΨ : Ψ = U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ)
    (hQ : Q * Qᴴ = 1) :
    Complex.re (Ψᴴ * Q).trace ≤
      Complex.re (Ψᴴ * procrustesOptQ U V).trace := by
  rw [re_trace_conjTranspose_mul_procrustesOptQ_of_svd hU hV hΨ]
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (σ i : ℂ)
  let W : Matrix ι ι ℂ := Uᴴ * Q * V
  have hD : Dᴴ = D := conjTranspose_diagonal_ofReal σ
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hQQ : Qᴴ * Q = 1 := mul_eq_one_comm.mp hQ
  have hW_unitary : Wᴴ * W = 1 := by
    calc (Uᴴ * Q * V)ᴴ * (Uᴴ * Q * V)
      _ = Vᴴ * Qᴴ * (U * Uᴴ) * Q * V := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose]
          noncomm_ring
      _ = Vᴴ * (Qᴴ * Q) * V := by
          rw [hUU]
          noncomm_ring
      _ = 1 := by rw [hQQ, mul_one, hV]
  have hΨH : Ψᴴ = V * D * Uᴴ := by
    rw [hΨ]
    change (U * D * Vᴴ)ᴴ = V * D * Uᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD, Matrix.mul_assoc]
  have htr : (Ψᴴ * Q).trace = (D * W).trace := by
    calc (Ψᴴ * Q).trace
      _ = (V * (D * Uᴴ * Q)).trace := by
          rw [hΨH]
          congr 1
          noncomm_ring
      _ = (D * W).trace := by
          rw [trace_mul_comm]
          congr 1
          dsimp [W]
          noncomm_ring
  have hre : Complex.re (D * W).trace = ∑ i : ι, σ i * Complex.re (W i i) := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [D]
  rw [htr, hre]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hWi : Complex.re (W i i) ≤ 1 := re_diag_le_one_of_conjTranspose_mul_self_eq_one hW_unitary i
  linarith [mul_le_mul_of_nonneg_left hWi (hσ i)]

/-- Global optimality of the closed-form SVD solution for the $\mathbf{X}$-update subproblem:
given a Hermitian square root $\mathbf{R}_x^{1/2}$ ($\mathbf{R}_x^{1/2} \mathbf{R}_x^{1/2} =
\mathbf{R}_x$) and a singular value decomposition
$\mathbf{R}_x^{1/2} \boldsymbol{\Delta} = \mathbf{U} \boldsymbol{\Sigma} \mathbf{V}^H$, the matrix
$\mathbf{X}^\star = \mathbf{R}_x^{1/2} \mathbf{U}\mathbf{V}^H$ minimizes
$\|\mathbf{X} - \boldsymbol{\Delta}\|_F^2$ over all $\mathbf{X} = \mathbf{R}_x^{1/2} \mathbf{Q}$
with unitary $\mathbf{Q}$ ($\mathbf{Q}\mathbf{Q}^H = \mathbf{I}$). -/
theorem frobeniusNormSq_procrustesOptX_sub_le [Fintype ι] [DecidableEq ι]
    {RxSqrt Rx Δ U V Q : Matrix ι ι ℂ} {σ : ι → ℝ}
    (hHerm : RxSqrt.IsHermitian) (hSq : RxSqrt * RxSqrt = Rx)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hΨ : procrustesPsi RxSqrt Δ = U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ)
    (hQ : Q * Qᴴ = 1) :
    frobeniusNormSq (procrustesOptX RxSqrt U V - Δ) ≤ frobeniusNormSq (RxSqrt * Q - Δ) := by
  have hX_opt : procrustesOptX RxSqrt U V * (procrustesOptX RxSqrt U V)ᴴ = Rx :=
    procrustesOptX_mul_conjTranspose hHerm hSq hU hV
  have hX_Q : (RxSqrt * Q) * (RxSqrt * Q)ᴴ = Rx :=
    mul_conjTranspose_of_isHermitian_sq_of_unitary hHerm hSq hQ
  rw [frobeniusNormSq_sub_of_mul_conjTranspose_eq hX_opt,
    frobeniusNormSq_sub_of_mul_conjTranspose_eq hX_Q,
    procrustesOptX, re_trace_conjTranspose_mul_rxSqrt_mul hHerm Δ (procrustesOptQ U V),
    re_trace_conjTranspose_mul_rxSqrt_mul hHerm Δ Q]
  have htr_le := re_trace_conjTranspose_mul_le_of_svd hU hV hσ hΨ hQ
  linarith

/-- Global optimality of the closed-form SVD solution over all matrices $\mathbf{X}$ satisfying
the quadratic covariance constraint $\mathbf{X}\mathbf{X}^H = \mathbf{R}_x$. -/
theorem frobeniusNormSq_procrustesOptX_sub_le_of_mul_conjTranspose_eq [Fintype ι] [DecidableEq ι]
    {RxSqrt Rx Δ U V X : Matrix ι ι ℂ} {σ : ι → ℝ}
    (hHerm : RxSqrt.IsHermitian) (hSq : RxSqrt * RxSqrt = Rx)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hΨ : procrustesPsi RxSqrt Δ = U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ)
    (hX : X * Xᴴ = Rx) :
    frobeniusNormSq (procrustesOptX RxSqrt U V - Δ) ≤ frobeniusNormSq (X - Δ) := by
  have hgram : X * Xᴴ = RxSqrt * RxSqrtᴴ := by rw [hX, hHerm.eq, hSq]
  obtain ⟨Q, rfl⟩ := Matrix.exists_unitary_mul_right_of_mul_conjTranspose_eq hgram
  have hQ : (Q : Matrix ι ι ℂ) * (Q : Matrix ι ι ℂ)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Q.2
  exact frobeniusNormSq_procrustesOptX_sub_le hHerm hSq hU hV hσ hΨ hQ

/-- Unconditional existence and global optimality of the closed-form SVD Procrustes solution:
for every positive semidefinite $\mathbf{R}_x \succeq \mathbf{0}$ and target $\boldsymbol{\Delta}$,
there exist unitary matrices $\mathbf{U}, \mathbf{V}$ and nonnegative singular values $\sigma_i$
giving an SVD of $\mathbf{R}_x^{1/2}\boldsymbol{\Delta}$ such that
$\mathbf{X}^\star = \mathbf{R}_x^{1/2}\mathbf{U}\mathbf{V}^H$ satisfies
$\mathbf{X}^\star (\mathbf{X}^\star)^H = \mathbf{R}_x$ and globally minimizes
$\|\mathbf{X} - \boldsymbol{\Delta}\|_F^2$ over all $\mathbf{X}\mathbf{X}^H = \mathbf{R}_x$. -/
theorem exists_procrustesOptX_globalMin_P7 [Fintype ι] [DecidableEq ι]
    {Rx : Matrix ι ι ℂ} (hRx : Rx.PosSemidef) (Δ : Matrix ι ι ℂ) :
    ∃ (U V : Matrix ι ι ℂ) (σ : ι → ℝ),
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      procrustesPsi (CFC.sqrt Rx) Δ = U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ ∧
      procrustesOptX (CFC.sqrt Rx) U V * (procrustesOptX (CFC.sqrt Rx) U V)ᴴ = Rx ∧
      ∀ X : Matrix ι ι ℂ, X * Xᴴ = Rx →
        frobeniusNormSq (procrustesOptX (CFC.sqrt Rx) U V - Δ) ≤ frobeniusNormSq (X - Δ) := by
  have hsqrt_psd : (CFC.sqrt Rx).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Rx)
  have hHerm : (CFC.sqrt Rx).IsHermitian := hsqrt_psd.isHermitian
  have hSq : CFC.sqrt Rx * CFC.sqrt Rx = Rx := CFC.sqrt_mul_sqrt_self Rx hRx.nonneg
  obtain ⟨U₀, V₀, σ₀, e₁, e₂, hσ₀, hΨ₀⟩ :=
    Matrix.exists_unitary_rectangular_svd (procrustesPsi (CFC.sqrt Rx) Δ)
  let e : ι ≃ ι := e₁.trans e₂.symm
  let U : Matrix ι ι ℂ := (U₀ : Matrix ι ι ℂ)
  let V : Matrix ι ι ℂ := (V₀ : Matrix ι ι ℂ).submatrix id e
  let σ : ι → ℝ := fun i ↦ σ₀ (e₁ i)
  have hU : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U₀.2
  have hV₀ : (V₀ : Matrix ι ι ℂ)ᴴ * (V₀ : Matrix ι ι ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V₀.2
  have hV : Vᴴ * V = 1 := by
    ext i j
    have hij := congrFun (congrFun hV₀ (e i)) (e j)
    simpa [V, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hij
  have hσ : ∀ i, 0 ≤ σ i := fun i ↦ hσ₀ (e₁ i)
  have hΨ : procrustesPsi (CFC.sqrt Rx) Δ = U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ := by
    rw [hΨ₀, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    ext i k
    have hiff : ∀ j : ι, ((e₁ i : ℕ) = (e₂ j : ℕ)) ↔ j = e i := fun j ↦ by
      rw [Fin.val_inj]
      exact ⟨fun h ↦ by simp [e, h], fun h ↦ by simp [e, h]⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hiff, Finset.sum_ite_eq',
      Matrix.conjTranspose_apply, V, Matrix.submatrix_apply, id_eq, σ]
    rfl
  refine ⟨U, V, σ, hU, hV, hσ, hΨ, procrustesOptX_mul_conjTranspose hHerm hSq hU hV,
    fun X hX ↦ frobeniusNormSq_procrustesOptX_sub_le_of_mul_conjTranspose_eq
      hHerm hSq hU hV hσ hΨ hX⟩

/-- The quadratic equality feasible set $\{\mathbf{X} \mid \mathbf{X}\mathbf{X}^H = \mathbf{I}\}$
of the unitary Procrustes subproblem is not convex whenever the dimension is positive. -/
theorem not_convex_procrustesFeasibleSet [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ¬ Convex ℝ {X : Matrix ι ι ℂ | X * Xᴴ = 1} := by
  intro hconv
  have h1 : (1 : Matrix ι ι ℂ) ∈ {X : Matrix ι ι ℂ | X * Xᴴ = 1} := by simp
  have hm1 : (-1 : Matrix ι ι ℂ) ∈ {X : Matrix ι ι ℂ | X * Xᴴ = 1} := by simp
  have hmid := hconv h1 hm1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hzero : (1 / 2 : ℝ) • (1 : Matrix ι ι ℂ) + (1 / 2 : ℝ) • (-1 : Matrix ι ι ℂ) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [hzero] at hmid
  have h01 : (0 : Matrix ι ι ℂ) = 1 := by
    simp only [Set.mem_ofPred_eq, zero_mul] at hmid
    exact hmid
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := congrFun (congrFun h01 i) i
  simp at this

/-- Explicit witness demonstrating that the closed-form SVD solution
$\mathbf{Q}^\star = \mathbf{U}\mathbf{V}^H = \mathbf{I}$ for
$\mathbf{R}_x^{1/2} = \mathbf{I}$ and $\boldsymbol{\Delta} = \mathbf{I}$ maximizes
$\mathfrak{R}(\mathrm{tr}(\boldsymbol{\Psi}^H \mathbf{Q}))$ and achieves zero Frobenius error
$\|\mathbf{X}^\star - \boldsymbol{\Delta}\|_F^2 = 0$, whereas the unitary matrix
$\mathbf{Q} = -\mathbf{I}$ achieves a strictly smaller trace inner product
$\mathfrak{R}(\mathrm{tr}(\boldsymbol{\Psi}^H (-\mathbf{I}))) <
\mathfrak{R}(\mathrm{tr}(\boldsymbol{\Psi}^H \mathbf{Q}^\star))$ and a strictly larger Frobenius
error $\|(-\mathbf{I}) - \boldsymbol{\Delta}\|_F^2 > 0$. -/
theorem procrustes_min_trace_maximizes_frobeniusNormSq_witness
    [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    let RxSqrt : Matrix ι ι ℂ := 1
    let Δ : Matrix ι ι ℂ := 1
    let Ψ : Matrix ι ι ℂ := procrustesPsi RxSqrt Δ
    let Qopt : Matrix ι ι ℂ := procrustesOptQ 1 1
    let Qneg : Matrix ι ι ℂ := -1
    Qopt * Qoptᴴ = 1 ∧
      Qneg * Qnegᴴ = 1 ∧
      Complex.re (Ψᴴ * Qneg).trace < Complex.re (Ψᴴ * Qopt).trace ∧
      frobeniusNormSq (RxSqrt * Qopt - Δ) = 0 ∧
      0 < frobeniusNormSq (RxSqrt * Qneg - Δ) := by
  dsimp only
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨by simp [procrustesOptQ], by simp, ?_, ?_, ?_⟩
  · have hneg : Complex.re ((procrustesPsi (1 : Matrix ι ι ℂ) 1)ᴴ * (-1)).trace =
        -(Fintype.card ι : ℝ) := by
      simp [procrustesPsi]
    have hopt : Complex.re ((procrustesPsi (1 : Matrix ι ι ℂ) 1)ᴴ * procrustesOptQ 1 1).trace =
        (Fintype.card ι : ℝ) := by
      simp [procrustesPsi, procrustesOptQ]
    rw [hneg, hopt]
    linarith
  · simp [procrustesOptQ]
  · have hval : frobeniusNormSq ((1 : Matrix ι ι ℂ) * (-1) - 1) = 4 * (Fintype.card ι : ℝ) := by
      have hEq : (1 : Matrix ι ι ℂ) * (-1) - 1 = ((-2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j
        simp
        ring
      rw [hEq, frobeniusNormSq_real_smul]
      have hone : frobeniusNormSq (1 : Matrix ι ι ℂ) = (Fintype.card ι : ℝ) := by
        simp [frobeniusNormSq_def]
      rw [hone]
      ring
    rw [hval]
    positivity

/-! ### Outer-Loop Dual and Penalty Updates, Inner-Loop Descent, and Complexity -/

/-- The PDD outer-loop dual multiplier update
$\boldsymbol{\Gamma} \leftarrow \boldsymbol{\Gamma} + \rho^{-1} (\mathbf{W} - \mathbf{X})$. -/
noncomputable def pddDualUpdate (ρ : ℝ) (Γ W X : Matrix ι μ ℂ) : Matrix ι μ ℂ :=
  Γ + ((ρ⁻¹ : ℝ) : ℂ) • (W - X)

theorem pddDualUpdate_def (ρ : ℝ) (Γ W X : Matrix ι μ ℂ) :
    pddDualUpdate ρ Γ W X = Γ + ((ρ⁻¹ : ℝ) : ℂ) • (W - X) :=
  rfl

/-- At primal consensus $\mathbf{W} = \mathbf{X}$, the dual multiplier update is a fixed point. -/
@[simp, grind =]
theorem pddDualUpdate_self (ρ : ℝ) (Γ W : Matrix ι μ ℂ) :
    pddDualUpdate ρ Γ W W = Γ := by
  simp [pddDualUpdate]

/-- The PDD outer-loop penalty scaling update $\rho \leftarrow c \rho$. -/
def pddPenaltyUpdate (c ρ : ℝ) : ℝ :=
  c * ρ

theorem pddPenaltyUpdate_def (c ρ : ℝ) :
    pddPenaltyUpdate c ρ = c * ρ :=
  rfl

/-- Iterating the penalty update $n$ times from initial penalty $\rho_0$ yields
$\rho_n = c^n \rho_0$. -/
@[simp, grind =]
theorem iterate_pddPenaltyUpdate (c ρ₀ : ℝ) (n : ℕ) :
    (pddPenaltyUpdate c)^[n] ρ₀ = c ^ n * ρ₀ := by
  induction n generalizing ρ₀ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, pddPenaltyUpdate, pow_succ, mul_assoc]

/-- For $c > 0$ and $\rho_0 > 0$, the geometric penalty sequence $\rho_n = c^n \rho_0$ remains
strictly positive at every outer iteration $n$. -/
theorem pddPenalty_pos {c ρ₀ : ℝ} (hc : 0 < c) (hρ₀ : 0 < ρ₀) (n : ℕ) :
    0 < c ^ n * ρ₀ :=
  mul_pos (pow_pos hc n) hρ₀

/-- For $c \in (0, 1)$ and $\rho_0 > 0$, the geometric penalty sequence $\rho_n = c^n \rho_0$ is
strictly decreasing. -/
theorem pddPenalty_strictAnti {c ρ₀ : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) (hρ₀ : 0 < ρ₀) :
    StrictAnti fun n : ℕ ↦ c ^ n * ρ₀ :=
  StrictAnti.mul_const (fun _ _ hmn ↦ pow_lt_pow_right_of_lt_one₀ hc₀ hc₁ hmn) hρ₀

/-- For $c \in (0, 1)$, the geometric penalty sequence $\rho_n = c^n \rho_0$ converges to $0$ as
$n \to \infty$. -/
theorem tendsto_pddPenalty_zero {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) (ρ₀ : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ c ^ n * ρ₀) Filter.atTop (nhds 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁).mul_const ρ₀

/-- Monotonic non-increasing property of two-block alternating minimization of the PDD augmented
Lagrangian objective. -/
theorem pddAugLagObj_innerLoop_descent [Fintype ι] [Fintype μ] [Fintype π]
    (w : π → ℝ) (ρ : ℝ) (Γ W W' X X' : Matrix ι μ ℂ) (t t' : π → ℝ)
    (hW : pddAugLagObj w ρ Γ W' X t ≤ pddAugLagObj w ρ Γ W X t)
    (hXt : pddAugLagObj w ρ Γ W' X' t' ≤ pddAugLagObj w ρ Γ W' X t) :
    pddAugLagObj w ρ Γ W' X' t' ≤ pddAugLagObj w ρ Γ W X t :=
  hXt.trans hW

/-- Monotonic non-increasing property of a full three-block PDD inner-loop iteration updating
$(\mathbf{R}_x, \mathbf{t})$, then $(\mathbf{W}, \mathbf{p})$, and then $\mathbf{X}$ via the
closed-form SVD Procrustes solution $\mathbf{X}' = \mathbf{R}_x'^{1/2} \mathbf{U}\mathbf{V}^H$. -/
theorem pddAugLagObj_threeBlock_descent [Fintype ι] [DecidableEq ι] [Fintype π]
    {w t t' : π → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {Γ W W' RxSqrt Rx' U V Q : Matrix ι ι ℂ} {σ : ι → ℝ}
    (ht : weightedAuxObj w t' ≤ weightedAuxObj w t)
    (hW : frobeniusNormSq (W' - RxSqrt * Q + (ρ : ℂ) • Γ) ≤
      frobeniusNormSq (W - RxSqrt * Q + (ρ : ℂ) • Γ))
    (hHerm : RxSqrt.IsHermitian) (hSq : RxSqrt * RxSqrt = Rx')
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hΨ : procrustesPsi RxSqrt (pddTargetDelta ρ Γ W') =
      U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ)
    (hQ : Q * Qᴴ = 1) :
    pddAugLagObj w ρ Γ W' (procrustesOptX RxSqrt U V) t' ≤
      pddAugLagObj w ρ Γ W (RxSqrt * Q) t := by
  have hstep1 : pddAugLagObj w ρ Γ W (RxSqrt * Q) t' ≤
      pddAugLagObj w ρ Γ W (RxSqrt * Q) t :=
    (pddAugLagObj_le_iff_weightedAuxObj_le w ρ Γ W (RxSqrt * Q) t' t).mpr ht
  have hstep2 : pddAugLagObj w ρ Γ W' (RxSqrt * Q) t' ≤
      pddAugLagObj w ρ Γ W (RxSqrt * Q) t' :=
    (pddAugLagObj_le_iff_frobeniusNormSq_le w hρ Γ W' W (RxSqrt * Q) t').mpr hW
  have hstep3 : pddAugLagObj w ρ Γ W' (procrustesOptX RxSqrt U V) t' ≤
      pddAugLagObj w ρ Γ W' (RxSqrt * Q) t' := by
    have hpos : 0 ≤ 1 / (2 * ρ) := by positivity
    rw [pddAugLagObj, pddAugLagObj,
      frobeniusNormSq_pdd_eq_sub_pddTargetDelta ρ Γ W' (procrustesOptX RxSqrt U V),
      frobeniusNormSq_pdd_eq_sub_pddTargetDelta ρ Γ W' (RxSqrt * Q)]
    have hX := frobeniusNormSq_procrustesOptX_sub_le hHerm hSq hU hV hσ hΨ hQ
    linarith [mul_le_mul_of_nonneg_left hX hpos]
  exact hstep3.trans (hstep2.trans hstep1)

/-- Monotonic non-increasing property of a full three-block PDD inner-loop iteration over any
previous iterate $\mathbf{X}$ satisfying $\mathbf{X}\mathbf{X}^H = \mathbf{R}_x'$. -/
theorem pddAugLagObj_threeBlock_descent_of_mul_conjTranspose_eq
    [Fintype ι] [DecidableEq ι] [Fintype π]
    {w t t' : π → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {Γ W W' RxSqrt Rx' U V X : Matrix ι ι ℂ} {σ : ι → ℝ}
    (ht : weightedAuxObj w t' ≤ weightedAuxObj w t)
    (hW : frobeniusNormSq (W' - X + (ρ : ℂ) • Γ) ≤
      frobeniusNormSq (W - X + (ρ : ℂ) • Γ))
    (hHerm : RxSqrt.IsHermitian) (hSq : RxSqrt * RxSqrt = Rx')
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hΨ : procrustesPsi RxSqrt (pddTargetDelta ρ Γ W') =
      U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ)
    (hX : X * Xᴴ = Rx') :
    pddAugLagObj w ρ Γ W' (procrustesOptX RxSqrt U V) t' ≤
      pddAugLagObj w ρ Γ W X t := by
  have hgram : X * Xᴴ = RxSqrt * RxSqrtᴴ := by rw [hX, hHerm.eq, hSq]
  obtain ⟨Q, rfl⟩ := Matrix.exists_unitary_mul_right_of_mul_conjTranspose_eq hgram
  have hQ : (Q : Matrix ι ι ℂ) * (Q : Matrix ι ι ℂ)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Q.2
  exact pddAugLagObj_threeBlock_descent hρ ht hW hHerm hSq hU hV hσ hΨ hQ

/-- The standard interior-point complexity model $n^2 p^{2.5} + p^{3.5}$ for an SDP with $n$
decision variables and LMI constraint dimension $p$. -/
noncomputable def sdpInteriorPointComplexity (n p : ℝ) : ℝ :=
  n ^ 2 * p ^ (2.5 : ℝ) + p ^ (3.5 : ℝ)

theorem sdpInteriorPointComplexity_def (n p : ℝ) :
    sdpInteriorPointComplexity n p = n ^ 2 * p ^ (2.5 : ℝ) + p ^ (3.5 : ℝ) :=
  rfl

/-- For $M = N$ with $n = N^2$ variables and LMI size $p = 2N$, the interior-point SDP complexity
evaluates to $2^{2.5} N^{6.5} + 2^{3.5} N^{3.5} = (2^{2.5} + 2^{3.5} N^{-3}) N^{6.5}$ with dominant
scaling $2^{2.5} N^{6.5}$. -/
theorem sdpInteriorPointComplexity_milacSubproblem {N : ℝ} (hN : 0 < N) :
    sdpInteriorPointComplexity (N ^ 2) (2 * N) =
      ((2 : ℝ) ^ (2.5 : ℝ) + (2 : ℝ) ^ (3.5 : ℝ) * N ^ (-3 : ℝ)) * N ^ (6.5 : ℝ) := by
  rw [sdpInteriorPointComplexity, Real.mul_rpow zero_le_two hN.le,
    Real.mul_rpow zero_le_two hN.le]
  have hN4 : (N ^ 2) ^ 2 = N ^ (4 : ℝ) := by
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast]
    ring
  have hN65 : N ^ (4 : ℝ) * N ^ (2.5 : ℝ) = N ^ (6.5 : ℝ) := by
    rw [← Real.rpow_add hN]
    norm_num
  have hN35 : N ^ (-3 : ℝ) * N ^ (6.5 : ℝ) = N ^ (3.5 : ℝ) := by
    rw [← Real.rpow_add hN]
    norm_num
  calc (N ^ 2) ^ 2 * ((2 : ℝ) ^ (2.5 : ℝ) * N ^ (2.5 : ℝ)) +
        (2 : ℝ) ^ (3.5 : ℝ) * N ^ (3.5 : ℝ)
    _ = (2 : ℝ) ^ (2.5 : ℝ) * (N ^ (4 : ℝ) * N ^ (2.5 : ℝ)) +
        (2 : ℝ) ^ (3.5 : ℝ) * (N ^ (-3 : ℝ) * N ^ (6.5 : ℝ)) := by
        rw [hN4, hN35]
        ring
    _ = ((2 : ℝ) ^ (2.5 : ℝ) + (2 : ℝ) ^ (3.5 : ℝ) * N ^ (-3 : ℝ)) * N ^ (6.5 : ℝ) := by
        rw [hN65]
        ring

/-! ### Section III-D: Digital Beamforming Design and Equivalence with MiLAC SDP -/

/-- Feasibility predicate for the direct digital transmit beamforming problem:
$\|\mathbf{W}\|_F^2 \le P_T$. -/
def IsFeasibleP10 [Fintype ι] [Fintype μ] (PT : ℝ) (W : Matrix ι μ ℂ) : Prop :=
  frobeniusNormSq W ≤ PT

@[simp, grind =]
theorem isFeasibleP10_iff [Fintype ι] [Fintype μ] (PT : ℝ) (W : Matrix ι μ ℂ) :
    IsFeasibleP10 PT W ↔ frobeniusNormSq W ≤ PT :=
  Iff.rfl

theorem isFeasibleP10_iff_mem_digitalBeamformingSet [Fintype ι] [Fintype μ]
    (PT : ℝ) (W : Matrix ι μ ℂ) :
    IsFeasibleP10 PT W ↔ W ∈ digitalBeamformingSet PT :=
  Iff.rfl

/-- Feasibility predicate for the digital transmit beamforming SDP over
$(\mathbf{R}_x, \mathbf{t})$: the CRB epigraph LMIs hold for all $k$, $\mathrm{tr}(\mathbf{R}_x)
\le P_T$, and $\mathbf{R}_x \succeq \mathbf{0}$. -/
def IsFeasibleDigitalSdp [Fintype ι] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (PT : ℝ)
    (Rx : Matrix ι ι ℂ) (t : π → ℝ) : Prop :=
  (∀ k : π, (crbEpigraphBlock (J Rx) k (t k)).PosSemidef) ∧
    Complex.re Rx.trace ≤ PT ∧ Rx.PosSemidef

@[simp, grind =]
theorem isFeasibleDigitalSdp_iff [Fintype ι] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (PT : ℝ)
    (Rx : Matrix ι ι ℂ) (t : π → ℝ) :
    IsFeasibleDigitalSdp J PT Rx t ↔
      (∀ k : π, (crbEpigraphBlock (J Rx) k (t k)).PosSemidef) ∧
        Complex.re Rx.trace ≤ PT ∧ Rx.PosSemidef :=
  Iff.rfl

/-- Every feasible pair of the digital epigraph SDP yields a positive definite FIM. -/
theorem IsFeasibleDigitalSdp.fim_posDef [Fintype ι] [Finite π] [DecidableEq π]
    {J : Matrix ι ι ℂ → Matrix π π ℝ} {PT : ℝ} {Rx : Matrix ι ι ℂ} {t : π → ℝ}
    (h : IsFeasibleDigitalSdp J PT Rx t) : (J Rx).PosDef :=
  posDef_of_forall_posSemidef_crbEpigraphBlock h.1

/-- Digital SDP feasibility is equivalent to membership of $\mathbf{R}_x$ in
`psdTraceBoundedSet PT` together with the CRB epigraph LMI constraints. -/
theorem isFeasibleDigitalSdp_iff_mem_psdTraceBoundedSet [Fintype ι] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (PT : ℝ)
    (Rx : Matrix ι ι ℂ) (t : π → ℝ) :
    IsFeasibleDigitalSdp J PT Rx t ↔
      (∀ k : π, (crbEpigraphBlock (J Rx) k (t k)).PosSemidef) ∧ Rx ∈ psdTraceBoundedSet PT := by
  simp only [IsFeasibleDigitalSdp, mem_psdTraceBoundedSet_iff]
  tauto

/-- Digital SDP feasibility is equivalent to feasibility in the $(\mathbf{R}_x, \mathbf{t})$
subproblem together with the transmit power trace bound $\mathrm{tr}(\mathbf{R}_x) \le P_T$. -/
theorem isFeasibleDigitalSdp_iff_isFeasibleP5_and_trace_le
    [Fintype ι] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (PT : ℝ)
    (Rx : Matrix ι ι ℂ) (t : π → ℝ) :
    IsFeasibleDigitalSdp J PT Rx t ↔
      IsFeasibleP5 J Rx t ∧ Complex.re Rx.trace ≤ PT := by
  simp only [IsFeasibleDigitalSdp, IsFeasibleP5]
  tauto

/-- Exact equivalence of achievable auxiliary epigraph vectors $\mathbf{t}$ between the MiLAC
transmit beamforming SDP and the digital transmit beamforming SDP when $M = N$: an epigraph vector
$\mathbf{t}$ is feasible for the MiLAC SDP for some $(\mathbf{W}, \mathbf{p})$ if and only if
$\mathbf{t}$ is feasible for the digital SDP for some covariance matrix $\mathbf{R}_x$. -/
theorem exists_isFeasibleP2_iff_exists_isFeasibleDigitalSdp
    [Fintype ι] [DecidableEq ι] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (PT : ℝ) (t : π → ℝ) :
    (∃ (W : Matrix ι ι ℂ) (p : ι → ℝ), IsFeasibleP2 J PT W p t) ↔
      ∃ Rx : Matrix ι ι ℂ, IsFeasibleDigitalSdp J PT Rx t := by
  have hP2 : (∃ (W : Matrix ι ι ℂ) (p : ι → ℝ), IsFeasibleP2 J PT W p t) ↔
      ∃ Rx ∈ milacCovarianceSet (ι := ι) PT,
        ∀ k : π, (crbEpigraphBlock (J Rx) k (t k)).PosSemidef := by
    constructor
    · rintro ⟨W, p, hCRB, hLMI, hsum⟩
      have hPSD : (powerDiag p - Wᴴ * W).PosSemidef :=
        (posSemidef_milacLmiBlock_iff W p).mp hLMI
      have hW : W ∈ milacBeamformingSet PT :=
        ⟨p, nonneg_of_posSemidef_powerDiag_sub hPSD, hPSD, hsum⟩
      exact ⟨W * Wᴴ, ⟨W, hW, rfl⟩, hCRB⟩
    · rintro ⟨Rx, ⟨W, ⟨p, _, hPSD, hsum⟩, rfl⟩, hCRB⟩
      exact ⟨W, p, hCRB, (posSemidef_milacLmiBlock_iff W p).mpr hPSD, hsum⟩
  rw [hP2, milacCovarianceSet_eq_psdTraceBoundedSet]
  constructor
  · rintro ⟨Rx, ⟨hPSD, htr⟩, hCRB⟩
    exact ⟨Rx, hCRB, htr, hPSD⟩
  · rintro ⟨Rx, hCRB, htr, hPSD⟩
    exact ⟨Rx, ⟨hPSD, htr⟩, hCRB⟩

/-- From any feasible solution $(\mathbf{R}_x, \mathbf{t})$ of the digital transmit beamforming
SDP with $M = N$, one can reconstruct a beamforming matrix $\mathbf{W} \in
\mathcal{W}_{\mathsf{MiLAC}}(P_T) \subseteq \mathcal{W}_{\mathsf{Digital}}(P_T)$ and power vector
$\mathbf{p}$ such that $\mathbf{W}\mathbf{W}^H = \mathbf{R}_x$ and $(\mathbf{W}, \mathbf{p},
\mathbf{t})$ is feasible for the MiLAC transmit beamforming SDP. -/
theorem exists_beamformer_of_isFeasibleDigitalSdp
    [Fintype ι] [DecidableEq ι] [DecidableEq π]
    {J : Matrix ι ι ℂ → Matrix π π ℝ} {PT : ℝ}
    {Rx : Matrix ι ι ℂ} {t : π → ℝ}
    (h : IsFeasibleDigitalSdp J PT Rx t) :
    ∃ (W : Matrix ι ι ℂ) (p : ι → ℝ),
      W * Wᴴ = Rx ∧ W ∈ milacBeamformingSet PT ∧ W ∈ digitalBeamformingSet PT ∧
        IsFeasibleP2 J PT W p t := by
  rcases h with ⟨hCRB, htr, hPSD⟩
  have hmem : Rx ∈ milacCovarianceSet (ι := ι) PT := by
    rw [milacCovarianceSet_eq_psdTraceBoundedSet]
    exact ⟨hPSD, htr⟩
  rcases hmem with ⟨W, hW_milac, hRx⟩
  have hW_dig : W ∈ digitalBeamformingSet PT :=
    milacBeamformingSet_subset_digitalBeamformingSet PT hW_milac
  rcases hW_milac with ⟨p, hp, hGram, hsum⟩
  refine ⟨W, p, hRx.symm, ⟨p, hp, hGram, hsum⟩, hW_dig, ?_⟩
  rw [IsFeasibleP2, ← hRx]
  exact ⟨hCRB, (posSemidef_milacLmiBlock_iff W p).mpr hGram, hsum⟩

/-- For $M = N$, the set of achievable objective values of the MiLAC transmit beamforming SDP
equals the set of achievable objective values of the digital transmit beamforming SDP. -/
theorem achievableObjSet_isFeasibleP2_eq_isFeasibleDigitalSdp
    [Fintype ι] [DecidableEq ι] [Fintype π] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (w : π → ℝ) (PT : ℝ) :
    {v : ℝ | ∃ (W : Matrix ι ι ℂ) (p : ι → ℝ) (t : π → ℝ),
      IsFeasibleP2 J PT W p t ∧ v = weightedAuxObj w t} =
    {v : ℝ | ∃ (Rx : Matrix ι ι ℂ) (t : π → ℝ),
      IsFeasibleDigitalSdp J PT Rx t ∧ v = weightedAuxObj w t} := by
  ext v
  constructor
  · rintro ⟨W, p, t, hP2, rfl⟩
    rcases (exists_isFeasibleP2_iff_exists_isFeasibleDigitalSdp J PT t).mp ⟨W, p, hP2⟩ with
      ⟨Rx, hDig⟩
    exact ⟨Rx, t, hDig, rfl⟩
  · rintro ⟨Rx, t, hDig, rfl⟩
    rcases (exists_isFeasibleP2_iff_exists_isFeasibleDigitalSdp J PT t).mpr ⟨Rx, hDig⟩ with
      ⟨W, p, hP2⟩
    exact ⟨W, p, t, hP2, rfl⟩

/-- Consequently, when $M = N$, the MiLAC transmit beamforming SDP and the digital transmit
beamforming SDP have the exact same optimal objective value (`sInf`). -/
theorem sInf_weightedAuxObj_isFeasibleP2_eq_isFeasibleDigitalSdp
    [Fintype ι] [DecidableEq ι] [Fintype π] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) (w : π → ℝ) (PT : ℝ) :
    sInf {v : ℝ | ∃ (W : Matrix ι ι ℂ) (p : ι → ℝ) (t : π → ℝ),
      IsFeasibleP2 J PT W p t ∧ v = weightedAuxObj w t} =
    sInf {v : ℝ | ∃ (Rx : Matrix ι ι ℂ) (t : π → ℝ),
      IsFeasibleDigitalSdp J PT Rx t ∧ v = weightedAuxObj w t} := by
  rw [achievableObjSet_isFeasibleP2_eq_isFeasibleDigitalSdp]

/-- Exact equivalence of optimal objective values (`sInf`) between the digital epigraph SDP and the
direct digital weighted CRB problem over square beamformers under nonnegative weights. -/
theorem sInf_weightedAuxObj_isFeasibleDigitalSdp_eq_sInf_weightedCrbObj_isFeasibleP10
    [Fintype ι] [Fintype π] [DecidableEq π]
    (J : Matrix ι ι ℂ → Matrix π π ℝ) {w : π → ℝ} (hw : ∀ k, 0 ≤ w k) (PT : ℝ) :
    sInf {v : ℝ | ∃ (Rx : Matrix ι ι ℂ) (t : π → ℝ),
      IsFeasibleDigitalSdp J PT Rx t ∧ v = weightedAuxObj w t} =
    sInf {v : ℝ | ∃ W : Matrix ι ι ℂ,
      IsFeasibleP10 PT W ∧ (J (W * Wᴴ)).PosDef ∧ v = weightedCrbObj w (J (W * Wᴴ))} := by
  classical
  refine sInf_eq_of_subset_of_exists_le ?_ ?_ ?_
  · rintro v ⟨W, hP10, hJ, rfl⟩
    exact ⟨W * Wᴴ, fun k ↦ (J (W * Wᴴ))⁻¹ k k,
      ⟨fun k ↦ posSemidef_crbEpigraphBlock_inv_diag hJ k, hP10,
        posSemidef_self_mul_conjTranspose W⟩, rfl⟩
  · rintro v ⟨Rx, t, hDig, rfl⟩
    have hJ : (J Rx).PosDef := hDig.fim_posDef
    obtain ⟨W, _, hWW, _, hW_dig, _⟩ := exists_beamformer_of_isFeasibleDigitalSdp hDig
    rw [← hWW] at hJ
    refine ⟨weightedCrbObj w (J (W * Wᴴ)), ⟨W, hW_dig, hJ, rfl⟩, ?_⟩
    rw [hWW]
    exact weightedCrbObj_le_weightedAuxObj_of_posSemidef_crbEpigraphBlock hw hDig.fim_posDef hDig.1
  · rintro v ⟨W, _, hJ, rfl⟩
    exact weightedCrbObj_nonneg hw hJ

end Papers.arxiv_2605_21020
