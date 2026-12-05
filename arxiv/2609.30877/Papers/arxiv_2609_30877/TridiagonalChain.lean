module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihao Zhou, "Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax
Optimization", arXiv:2609.30877 (v1), https://arxiv.org/abs/2609.30877. Original paper copyright
(c) 2026 Qihao Zhou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tridiagonal Chains, Backward Fundamental Solutions, and Support Propagation

This module develops from first principles the tridiagonal linear algebra, backward fundamental
solution, spectral norm bounds, completed-square identities, and coordinate support-propagation
lemmas underlying the deterministic $\Omega(\sqrt{\kappa} L \Delta \varepsilon^{-2})$ minimax
stationarity lower bound used in `cor:combined` of `arXiv:2609.30877v1` (which cites Theorem 1 of
Li, Tian, Zhang, and Jadbabaie 2021).

## Main declarations

- **Forward difference, adjoint, discrete Neumann Laplacian, and tridiagonal operator**:
  - `Papers.arxiv_2609_30877.diffOp`: forward difference operator
    $D : \mathbb{R}^K \to \mathbb{R}^{K-1}$ mapping $y \mapsto (y_{i+1} - y_i)_{i=0}^{K-2}$.
  - `Papers.arxiv_2609_30877.diffOpAdj`, `Papers.arxiv_2609_30877.inner_diffOpAdj_left`,
    `Papers.arxiv_2609_30877.adjoint_diffOp`: explicit transpose $D^\top$ and its Hilbert
    adjointness.
  - `Papers.arxiv_2609_30877.diffGramOp`, `Papers.arxiv_2609_30877.diffGramOp_apply_zero`,
    `Papers.arxiv_2609_30877.diffGramOp_apply_interior`,
    `Papers.arxiv_2609_30877.diffGramOp_apply_last`:
    discrete Neumann Laplacian $D^\top D$ and its boundary and interior coordinate formulas.
  - `Papers.arxiv_2609_30877.tridiagOp`, `Papers.arxiv_2609_30877.tridiagOp_apply_zero`,
    `Papers.arxiv_2609_30877.tridiagOp_apply_interior`,
    `Papers.arxiv_2609_30877.tridiagOp_apply_last`:
    regularized tridiagonal operator $Q = \mu I_K + \alpha D^\top D$.
- **Quadratic form, coercivity, and spectral norm bounds**:
  - `Papers.arxiv_2609_30877.inner_tridiagOp_self`:
    $\langle y, Q y \rangle = \mu \|y\|^2 + \alpha \|D y\|^2$.
  - `Papers.arxiv_2609_30877.norm_diffOp_sq_le`, `Papers.arxiv_2609_30877.norm_diffOp_le`,
    `Papers.arxiv_2609_30877.norm_diffGramOp_le`, `Papers.arxiv_2609_30877.norm_tridiagOp_le`,
    `Papers.arxiv_2609_30877.opNorm_tridiagOp_le`:
    $\|D y\| \le 2 \|y\|$, $\|D^\top D y\| \le 4 \|y\|$, and
    $\|Q y\| \le (\mu + 4 \alpha) \|y\|$.
  - `Papers.arxiv_2609_30877.tridiagOp_injective`,
    `Papers.arxiv_2609_30877.tridiagOp_bijective`:
    coercivity and invertibility of $Q$ for $\mu > 0$, $\alpha \ge 0$.
- **Backward fundamental solution and condition-number scaling**:
  - `Papers.arxiv_2609_30877.wRev`, `Papers.arxiv_2609_30877.wRev_succ_sub`,
    `Papers.arxiv_2609_30877.one_le_wRev`, `Papers.arxiv_2609_30877.wRev_mono`,
    `Papers.arxiv_2609_30877.wRev_mul_one_sub_le_one`,
    `Papers.arxiv_2609_30877.wRev_pred_le_sixteen_div_eleven`:
    backward fundamental sequence $w_{\mathrm{rev}}(r, d)$ and its rational upper bound $16 / 11$
    whenever $K^2 r \le 5 / 8$.
  - `Papers.arxiv_2609_30877.fundDenom`, `Papers.arxiv_2609_30877.fundSol`,
    `Papers.arxiv_2609_30877.tridiagOp_fundSol`,
    `Papers.arxiv_2609_30877.fundSol_zero_div_last_le`:
    explicit solution $z$ to $(\mu I_K + \alpha D^\top D) z = e_0$ with
    $z_0 / z_{K-1} = w_{\mathrm{rev}}(\mu/\alpha, K - 1) \le 16 / 11$.
  - `Papers.arxiv_2609_30877.chainDim`, `Papers.arxiv_2609_30877.four_le_chainDim`,
    `Papers.arxiv_2609_30877.chainDim_sq_mul_le`,
    `Papers.arxiv_2609_30877.inv_fundSol_last_mul_sqrt_le`:
    block length $K = \lfloor \sqrt{\kappa} / 4 \rfloor$ satisfying $K \ge 4$,
    $K^2 (10 / \kappa) \le 5 / 8$, and $1 / (z_{K-1} \sqrt{\mu L}) \le 4 / 11$.
- **Completed-square maximization, block slicing, and `(K, T)` support propagation**:
  - `Papers.arxiv_2609_30877.revOp`, `Papers.arxiv_2609_30877.tridiagOp_revOp`:
    coordinate-reversal linear isometry commuting with $Q$.
  - `Papers.arxiv_2609_30877.quadObj`, `Papers.arxiv_2609_30877.quadObj_strongly_concave`,
    `Papers.arxiv_2609_30877.quadObj_complete_square`,
    `Papers.arxiv_2609_30877.quadObj_single_zero_complete_square`,
    `Papers.arxiv_2609_30877.twoEndVec`, `Papers.arxiv_2609_30877.twoEndSol`,
    `Papers.arxiv_2609_30877.quadObj_twoEndVec_complete_square`:
    completed-square identities and $\mu$-strong concavity for general, single-endpoint, and
    two-endpoint tridiagonal quadratic objectives.
  - `Papers.arxiv_2609_30877.blockSlice`, `Papers.arxiv_2609_30877.blockAssemble`,
    `Papers.arxiv_2609_30877.norm_sq_eq_sum_blockSlice`:
    orthogonal block decomposition of $\mathbb{R}^{m K}$ into $m$ copies of $\mathbb{R}^K$.
  - `Papers.arxiv_2609_30877.diffOp_eq_zero_of_ge`,
    `Papers.arxiv_2609_30877.diffGramOp_eq_zero_of_gt`,
    `Papers.arxiv_2609_30877.tridiagOp_eq_zero_of_gt`,
    `Papers.arxiv_2609_30877.blockTridiag_grad_eq_zero`,
    `Papers.arxiv_2609_30877.blockTridiag_output_last_eq_zero`:
    single-step support propagation across $D$, $D^\top D$, and $Q$, and the full $(K, T)$
    zero-respecting chain invariant forcing $\hat{x}^N_{T-1} = 0$ for all
    $N \le (T - 1)(K + 1)$.

## Source correspondence

Supports `\label{cor:combined}` (`\label{eq:combined}`, lines 257–268 of
`main.tex`, `arXiv:2609.30877v1`) by providing a complete,
self-contained proof of the tridiagonal zero-chain linear algebra and support-propagation invariant
underlying the deterministic $\Omega(\sqrt{\kappa} L \Delta \varepsilon^{-2})$ lower bound.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30877

/-! ### 1. Forward difference, adjoint, discrete Neumann Laplacian, and tridiagonal operator -/

/-- The forward difference operator $D : \mathbb{R}^K \to \mathbb{R}^{K-1}$ on Euclidean space,
mapping $y \mapsto (y_{i+1} - y_i)_{i=0}^{K-2}$. For $K \le 1$, the codomain has dimension $0$. -/
noncomputable def diffOp (K : ℕ) :
    EuclideanSpace ℝ (Fin K) →ₗ[ℝ] EuclideanSpace ℝ (Fin (K - 1)) where
  toFun y := WithLp.toLp 2 fun i : Fin (K - 1) ↦ y ⟨i.1 + 1, by omega⟩ - y ⟨i.1, by omega⟩
  map_add' x y := by ext i; simp only [PiLp.add_apply]; ring
  map_smul' c y := by ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma diffOp_def (K : ℕ) (y : EuclideanSpace ℝ (Fin K)) :
    diffOp K y = WithLp.toLp 2 (fun i : Fin (K - 1) ↦
      y ⟨i.1 + 1, by omega⟩ - y ⟨i.1, by omega⟩) := by rfl

@[simp]
lemma diffOp_apply (K : ℕ) (y : EuclideanSpace ℝ (Fin K)) (i : Fin (K - 1)) :
    diffOp K y i = y ⟨i.1 + 1, by omega⟩ - y ⟨i.1, by omega⟩ := by rfl

/-- On dimension $n + 1$, the forward difference operator evaluates to $y_{i+1} - y_i$ via
`Fin.succ` and `Fin.castSucc`. -/
lemma diffOp_succ_apply (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    diffOp (n + 1) y i = y i.succ - y i.castSucc := by rfl

/-- Explicit transpose $D^\top : \mathbb{R}^{K-1} \to \mathbb{R}^K$ of `diffOp K`, mapping
$u \mapsto (u_{k-1} \mathbf{1}_{k > 0} - u_k \mathbf{1}_{k < K-1})_{k=0}^{K-1}$. -/
noncomputable def diffOpAdj (K : ℕ) :
    EuclideanSpace ℝ (Fin (K - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin K) where
  toFun u := WithLp.toLp 2 fun k : Fin K ↦
    (if hk0 : 0 < k.1 then u ⟨k.1 - 1, by omega⟩ else 0) -
      (if hk1 : k.1 < K - 1 then u ⟨k.1, hk1⟩ else 0)
  map_add' u v := by ext k; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c u := by
    ext k; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

lemma diffOpAdj_def (K : ℕ) (u : EuclideanSpace ℝ (Fin (K - 1))) :
    diffOpAdj K u = WithLp.toLp 2 (fun k : Fin K ↦
      (if hk0 : 0 < k.1 then u ⟨k.1 - 1, by omega⟩ else 0) -
        (if hk1 : k.1 < K - 1 then u ⟨k.1, hk1⟩ else 0)) := by rfl

@[simp]
lemma diffOpAdj_apply (K : ℕ) (u : EuclideanSpace ℝ (Fin (K - 1))) (k : Fin K) :
    diffOpAdj K u k =
      (if hk0 : 0 < k.1 then u ⟨k.1 - 1, by omega⟩ else 0) -
        (if hk1 : k.1 < K - 1 then u ⟨k.1, hk1⟩ else 0) := by rfl

/-- `diffOpAdj K` is the Hilbert-space transpose of `diffOp K`:
$\langle D^\top u, y \rangle = \langle u, D y \rangle$. -/
theorem inner_diffOpAdj_left (K : ℕ) (u : EuclideanSpace ℝ (Fin (K - 1)))
    (y : EuclideanSpace ℝ (Fin K)) :
    inner ℝ (diffOpAdj K u) y = inner ℝ u (diffOp K y) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, diffOpAdj_apply, diffOp_apply]
  have h_left :
      ∑ k : Fin K, y k * (if hk0 : 0 < k.1 then u ⟨k.1 - 1, by omega⟩ else 0) =
        ∑ i : Fin (K - 1), y ⟨i.1 + 1, by omega⟩ * u i := by
    symm
    have h_split :
        ∑ k : Fin K, y k * (if hk0 : 0 < k.1 then u ⟨k.1 - 1, by omega⟩ else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ 0 < k.1),
            y k * (if hk0 : 0 < k.1 then u ⟨k.1 - 1, by omega⟩ else 0) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [h_split]
    refine Finset.sum_bij'
      (fun (i : Fin (K - 1)) _ ↦ (⟨i.1 + 1, by omega⟩ : Fin K))
      (fun (k : Fin K) hk ↦
        have hk0 : 0 < k.1 := (Finset.mem_filter.mp hk).2
        ⟨k.1 - 1, by omega⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Fin.ext (by dsimp))
      (fun k hk ↦ by
        have hk0 : 0 < k.1 := (Finset.mem_filter.mp hk).2
        exact Fin.ext (by dsimp; omega))
      (fun i _ ↦ by
        have hi_pos : 0 < i.1 + 1 := by omega
        simp [hi_pos])
  have h_right :
      ∑ k : Fin K, y k * (if hk1 : k.1 < K - 1 then u ⟨k.1, hk1⟩ else 0) =
        ∑ i : Fin (K - 1), y ⟨i.1, by omega⟩ * u i := by
    symm
    have h_split :
        ∑ k : Fin K, y k * (if hk1 : k.1 < K - 1 then u ⟨k.1, hk1⟩ else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 < K - 1),
            y k * (if hk1 : k.1 < K - 1 then u ⟨k.1, hk1⟩ else 0) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [h_split]
    exact Finset.sum_bij'
      (fun (i : Fin (K - 1)) _ ↦ (⟨i.1, by omega⟩ : Fin K))
      (fun (k : Fin K) hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
      (fun i _ ↦ by simp [i.2])
  have h_sub_lhs :
      ∑ x : Fin K, y x * ((if hk0 : 0 < x.1 then u ⟨x.1 - 1, by omega⟩ else 0) -
          (if hk1 : x.1 < K - 1 then u ⟨x.1, hk1⟩ else 0)) =
        (∑ k : Fin K, y k * (if hk0 : 0 < k.1 then u ⟨k.1 - 1, by omega⟩ else 0)) -
          ∑ k : Fin K, y k * (if hk1 : k.1 < K - 1 then u ⟨k.1, hk1⟩ else 0) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h_sub_rhs :
      ∑ x : Fin (K - 1), (y ⟨x.1 + 1, by omega⟩ - y ⟨x.1, by omega⟩) * u x =
        (∑ i : Fin (K - 1), y ⟨i.1 + 1, by omega⟩ * u i) -
          ∑ i : Fin (K - 1), y ⟨i.1, by omega⟩ * u i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h_sub_lhs, h_sub_rhs, h_left, h_right]

/-- Right-hand inner product form of transpose duality:
$\langle y, D^\top u \rangle = \langle D y, u \rangle$. -/
theorem inner_diffOpAdj_right (K : ℕ) (y : EuclideanSpace ℝ (Fin K))
    (u : EuclideanSpace ℝ (Fin (K - 1))) :
    inner ℝ y (diffOpAdj K u) = inner ℝ (diffOp K y) u := by
  rw [real_inner_comm, inner_diffOpAdj_left, real_inner_comm]

/-- `diffOpAdj K` coincides with the canonical Hilbert-space `LinearMap.adjoint` of `diffOp K`. -/
theorem adjoint_diffOp (K : ℕ) : LinearMap.adjoint (diffOp K) = diffOpAdj K := by
  ext u k
  have h_eq : LinearMap.adjoint (diffOp K) u = diffOpAdj K u :=
    ext_inner_right ℝ fun y ↦ by rw [LinearMap.adjoint_inner_left, inner_diffOpAdj_left]
  rw [h_eq]

/-- Discrete 1D Neumann Laplacian $D^\top D : \mathbb{R}^K \to \mathbb{R}^K$ defined as the
composition `(diffOpAdj K).comp (diffOp K)`. -/
noncomputable def diffGramOp (K : ℕ) :
    EuclideanSpace ℝ (Fin K) →ₗ[ℝ] EuclideanSpace ℝ (Fin K) :=
  (diffOpAdj K).comp (diffOp K)

lemma diffGramOp_def (K : ℕ) : diffGramOp K = (diffOpAdj K).comp (diffOp K) := by rfl

lemma diffGramOp_apply (K : ℕ) (y : EuclideanSpace ℝ (Fin K)) :
    diffGramOp K y = diffOpAdj K (diffOp K y) := by rfl

/-- Left boundary coordinate formula for $D^\top D$: for $K \ge 2$,
$(D^\top D y)_0 = y_0 - y_1$. -/
theorem diffGramOp_apply_zero {K : ℕ} (hK : 2 ≤ K) (y : EuclideanSpace ℝ (Fin K)) :
    diffGramOp K y ⟨0, by omega⟩ = y ⟨0, by omega⟩ - y ⟨1, by omega⟩ := by
  have hk1 : (0 : ℕ) < K - 1 := by omega
  simp only [diffGramOp_apply, diffOpAdj_apply, lt_self_iff_false, ↓reduceDIte, hk1, diffOp_apply]
  ring

/-- Interior coordinate formula for $D^\top D$: for $0 < k < K - 1$,
$(D^\top D y)_k = 2 y_k - y_{k-1} - y_{k+1}$. -/
theorem diffGramOp_apply_interior {K : ℕ} {k : Fin K} (hk0 : 0 < k.1) (hk1 : k.1 < K - 1)
    (y : EuclideanSpace ℝ (Fin K)) :
    diffGramOp K y k = 2 * y k - y ⟨k.1 - 1, by omega⟩ - y ⟨k.1 + 1, by omega⟩ := by
  simp only [diffGramOp_apply, diffOpAdj_apply, hk0, ↓reduceDIte, hk1, diffOp_apply]
  have hk_succ : (⟨k.1 - 1 + 1, by omega⟩ : Fin K) = k := Fin.ext (by dsimp; omega)
  rw [hk_succ]
  ring

/-- Right boundary coordinate formula for $D^\top D$: for $K \ge 2$,
$(D^\top D y)_{K-1} = y_{K-1} - y_{K-2}$. -/
theorem diffGramOp_apply_last {K : ℕ} (hK : 2 ≤ K) (y : EuclideanSpace ℝ (Fin K)) :
    diffGramOp K y ⟨K - 1, by omega⟩ = y ⟨K - 1, by omega⟩ - y ⟨K - 2, by omega⟩ := by
  have hk0 : 0 < K - 1 := by omega
  simp only [diffGramOp_apply, diffOpAdj_apply, hk0, ↓reduceDIte, lt_self_iff_false, sub_zero,
    diffOp_apply]
  have h1 : (⟨K - 1 - 1 + 1, by omega⟩ : Fin K) = ⟨K - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have h2 : (⟨K - 1 - 1, by omega⟩ : Fin K) = ⟨K - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [h1, h2]

/-- In dimension $K = 1$, the discrete Neumann Laplacian vanishes identically. -/
@[simp]
lemma diffGramOp_one_apply (y : EuclideanSpace ℝ (Fin 1)) : diffGramOp 1 y = 0 := by
  ext k
  rw [diffGramOp_apply, diffOpAdj_apply]
  simp

/-- Bilinear form identity for $D^\top D$:
$\langle x, D^\top D y \rangle = \langle D x, D y \rangle$. -/
theorem inner_diffGramOp (K : ℕ) (x y : EuclideanSpace ℝ (Fin K)) :
    inner ℝ x (diffGramOp K y) = inner ℝ (diffOp K x) (diffOp K y) :=
  inner_diffOpAdj_right K x (diffOp K y)

/-- Quadratic form identity for $D^\top D$:
$\langle y, D^\top D y \rangle = \|D y\|^2$. -/
theorem inner_diffGramOp_self (K : ℕ) (y : EuclideanSpace ℝ (Fin K)) :
    inner ℝ y (diffGramOp K y) = ‖diffOp K y‖ ^ 2 := by
  rw [inner_diffGramOp, real_inner_self_eq_norm_sq]

/-- Symmetry of $D^\top D$ with respect to the Euclidean inner product. -/
theorem inner_diffGramOp_symm (K : ℕ) (x y : EuclideanSpace ℝ (Fin K)) :
    inner ℝ (diffGramOp K x) y = inner ℝ x (diffGramOp K y) := by
  rw [real_inner_comm, inner_diffGramOp, real_inner_comm, inner_diffGramOp]

/-- The regularized tridiagonal operator
$Q = \mu I_K + \alpha D^\top D : \mathbb{R}^K \to \mathbb{R}^K$. -/
noncomputable def tridiagOp (K : ℕ) (α μ : ℝ) :
    EuclideanSpace ℝ (Fin K) →ₗ[ℝ] EuclideanSpace ℝ (Fin K) :=
  μ • LinearMap.id + α • diffGramOp K

lemma tridiagOp_def (K : ℕ) (α μ : ℝ) :
    tridiagOp K α μ = μ • LinearMap.id + α • diffGramOp K := by rfl

lemma tridiagOp_apply (K : ℕ) (α μ : ℝ) (y : EuclideanSpace ℝ (Fin K)) :
    tridiagOp K α μ y = μ • y + α • diffGramOp K y := by rfl

lemma tridiagOp_coord (K : ℕ) (α μ : ℝ) (y : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    tridiagOp K α μ y k = μ * y k + α * diffGramOp K y k := by rfl

/-- Left boundary coordinate formula for `tridiagOp`: for $K \ge 2$,
$(Q y)_0 = (\mu + \alpha) y_0 - \alpha y_1$. -/
theorem tridiagOp_apply_zero {K : ℕ} (hK : 2 ≤ K) (α μ : ℝ) (y : EuclideanSpace ℝ (Fin K)) :
    tridiagOp K α μ y ⟨0, by omega⟩ =
      (μ + α) * y ⟨0, by omega⟩ - α * y ⟨1, by omega⟩ := by
  rw [tridiagOp_coord, diffGramOp_apply_zero hK]; ring

/-- Interior coordinate formula for `tridiagOp`: for $0 < k < K - 1$,
$(Q y)_k = (\mu + 2 \alpha) y_k - \alpha y_{k-1} - \alpha y_{k+1}$. -/
theorem tridiagOp_apply_interior {K : ℕ} {k : Fin K} (hk0 : 0 < k.1) (hk1 : k.1 < K - 1)
    (α μ : ℝ) (y : EuclideanSpace ℝ (Fin K)) :
    tridiagOp K α μ y k =
      (μ + 2 * α) * y k - α * y ⟨k.1 - 1, by omega⟩ - α * y ⟨k.1 + 1, by omega⟩ := by
  rw [tridiagOp_coord, diffGramOp_apply_interior hk0 hk1]; ring

/-- Right boundary coordinate formula for `tridiagOp`: for $K \ge 2$,
$(Q y)_{K-1} = (\mu + \alpha) y_{K-1} - \alpha y_{K-2}$. -/
theorem tridiagOp_apply_last {K : ℕ} (hK : 2 ≤ K) (α μ : ℝ) (y : EuclideanSpace ℝ (Fin K)) :
    tridiagOp K α μ y ⟨K - 1, by omega⟩ =
      (μ + α) * y ⟨K - 1, by omega⟩ - α * y ⟨K - 2, by omega⟩ := by
  rw [tridiagOp_coord, diffGramOp_apply_last hK]; ring

/-- In dimension $K = 1$, `tridiagOp 1 α μ` reduces to scalar multiplication by $\mu$. -/
@[simp]
lemma tridiagOp_one_apply (α μ : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    tridiagOp 1 α μ y = μ • y := by simp [tridiagOp_apply]

/-! ### 2. Quadratic form identity, coercivity, and spectral norm bounds -/

/-- Bilinear form identity for `tridiagOp`:
$\langle x, (\mu I_K + \alpha D^\top D) y \rangle
  = \mu \langle x, y \rangle + \alpha \langle D x, D y \rangle$. -/
theorem inner_tridiagOp (K : ℕ) (α μ : ℝ) (x y : EuclideanSpace ℝ (Fin K)) :
    inner ℝ x (tridiagOp K α μ y) =
      μ * inner ℝ x y + α * inner ℝ (diffOp K x) (diffOp K y) := by
  rw [tridiagOp_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_diffGramOp]

/-- Self-adjointness of `tridiagOp` with respect to the Euclidean inner product. -/
theorem inner_tridiagOp_symm (K : ℕ) (α μ : ℝ) (x y : EuclideanSpace ℝ (Fin K)) :
    inner ℝ (tridiagOp K α μ x) y = inner ℝ x (tridiagOp K α μ y) := by
  rw [real_inner_comm, inner_tridiagOp, real_inner_comm x y,
    real_inner_comm (diffOp K x) (diffOp K y), inner_tridiagOp]

/-- `tridiagOp K α μ` equals its Hilbert-space adjoint. -/
theorem adjoint_tridiagOp (K : ℕ) (α μ : ℝ) :
    LinearMap.adjoint (tridiagOp K α μ) = tridiagOp K α μ := by
  ext x k
  have h_eq : LinearMap.adjoint (tridiagOp K α μ) x = tridiagOp K α μ x :=
    ext_inner_right ℝ fun y ↦ by
      rw [LinearMap.adjoint_inner_left, inner_tridiagOp_symm, real_inner_comm]
  rw [h_eq]

/-- Exact quadratic form identity:
$\langle y, (\mu I_K + \alpha D^\top D) y \rangle = \mu \|y\|^2 + \alpha \|D y\|^2$. -/
theorem inner_tridiagOp_self (K : ℕ) (α μ : ℝ) (y : EuclideanSpace ℝ (Fin K)) :
    inner ℝ y (tridiagOp K α μ y) = μ * ‖y‖ ^ 2 + α * ‖diffOp K y‖ ^ 2 := by
  rw [inner_tridiagOp, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Coercivity of `tridiagOp` for $\alpha \ge 0$:
$\mu \|y\|^2 \le \langle y, (\mu I_K + \alpha D^\top D) y \rangle$. -/
theorem norm_sq_le_inner_tridiagOp (K : ℕ) {α : ℝ} (hα : 0 ≤ α) (μ : ℝ)
    (y : EuclideanSpace ℝ (Fin K)) :
    μ * ‖y‖ ^ 2 ≤ inner ℝ y (tridiagOp K α μ y) := by
  rw [inner_tridiagOp_self]
  linarith [mul_nonneg hα (sq_nonneg ‖diffOp K y‖)]

/-- Lower norm bound $\mu \|y\| \le \|(\mu I_K + \alpha D^\top D) y\|$ for $\alpha \ge 0$. -/
theorem mul_norm_le_norm_tridiagOp (K : ℕ) {α : ℝ} (hα : 0 ≤ α) (μ : ℝ)
    (y : EuclideanSpace ℝ (Fin K)) :
    μ * ‖y‖ ≤ ‖tridiagOp K α μ y‖ := by
  by_cases hy : ‖y‖ = 0
  · rw [hy, mul_zero]; exact norm_nonneg _
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    have h1 := norm_sq_le_inner_tridiagOp K hα μ y
    have h2 := real_inner_le_norm y (tridiagOp K α μ y)
    nlinarith

/-- Injectivity of `tridiagOp K α μ` whenever $\alpha \ge 0$ and $\mu > 0$. -/
theorem tridiagOp_injective (K : ℕ) {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) :
    Function.Injective (tridiagOp K α μ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker] at hy
  have hle := mul_norm_le_norm_tridiagOp K hα μ y
  rw [hy, norm_zero] at hle
  exact norm_le_zero_iff.mp (by nlinarith)

/-- Bijectivity of `tridiagOp K α μ` on finite-dimensional Euclidean space whenever $\alpha \ge 0$
and $\mu > 0$. -/
theorem tridiagOp_bijective (K : ℕ) {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) :
    Function.Bijective (tridiagOp K α μ) := by
  have hinj := tridiagOp_injective K hα hμ
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Squared Euclidean norm bound for the forward difference operator:
$\|D y\|^2 \le 4 \|y\|^2$. -/
theorem norm_diffOp_sq_le (K : ℕ) (y : EuclideanSpace ℝ (Fin K)) :
    ‖diffOp K y‖ ^ 2 ≤ 4 * ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have h_pw : ∀ i : Fin (K - 1),
      (diffOp K y i) ^ 2 ≤ 2 * (y ⟨i.1 + 1, by omega⟩) ^ 2 + 2 * (y ⟨i.1, by omega⟩) ^ 2 := by
    intro i
    rw [diffOp_apply]
    linarith [sq_nonneg (y ⟨i.1 + 1, by omega⟩ + y ⟨i.1, by omega⟩)]
  have h_sum1 :
      ∑ i : Fin (K - 1), (y ⟨i.1 + 1, by omega⟩) ^ 2 ≤ ∑ k : Fin K, (y k) ^ 2 := by
    let g1 : Fin (K - 1) → Fin K := fun i ↦ ⟨i.1 + 1, by omega⟩
    have hg1 : Set.InjOn g1 ↑(Finset.univ : Finset (Fin (K - 1))) := fun i _ j _ hij ↦ by
      have hv := congr_arg Fin.val hij
      dsimp [g1] at hv
      exact Fin.ext (by omega)
    calc
      ∑ i : Fin (K - 1), (y ⟨i.1 + 1, by omega⟩) ^ 2
          = ∑ k ∈ Finset.univ.image g1, (y k) ^ 2 :=
            (Finset.sum_image (f := fun k : Fin K ↦ (y k) ^ 2) hg1).symm
      _ ≤ ∑ k : Fin K, (y k) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg (y k)
  have h_sum0 :
      ∑ i : Fin (K - 1), (y ⟨i.1, by omega⟩) ^ 2 ≤ ∑ k : Fin K, (y k) ^ 2 := by
    let g0 : Fin (K - 1) → Fin K := fun i ↦ ⟨i.1, by omega⟩
    have hg0 : Set.InjOn g0 ↑(Finset.univ : Finset (Fin (K - 1))) := fun i _ j _ hij ↦ by
      have hv : (g0 i).1 = (g0 j).1 := congr_arg Fin.val hij
      exact Fin.ext hv
    calc
      ∑ i : Fin (K - 1), (y ⟨i.1, by omega⟩) ^ 2
          = ∑ k ∈ Finset.univ.image g0, (y k) ^ 2 :=
            (Finset.sum_image (f := fun k : Fin K ↦ (y k) ^ 2) hg0).symm
      _ ≤ ∑ k : Fin K, (y k) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg (y k)
  calc
    ∑ i : Fin (K - 1), (diffOp K y i) ^ 2
        ≤ ∑ i : Fin (K - 1),
            (2 * (y ⟨i.1 + 1, by omega⟩) ^ 2 + 2 * (y ⟨i.1, by omega⟩) ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ h_pw i
    _ = 2 * (∑ i : Fin (K - 1), (y ⟨i.1 + 1, by omega⟩) ^ 2) +
          2 * (∑ i : Fin (K - 1), (y ⟨i.1, by omega⟩) ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 4 * ∑ k : Fin K, (y k) ^ 2 := by linarith

/-- Euclidean norm bound for the forward difference operator: $\|D y\| \le 2 \|y\|$. -/
theorem norm_diffOp_le (K : ℕ) (y : EuclideanSpace ℝ (Fin K)) :
    ‖diffOp K y‖ ≤ 2 * ‖y‖ := by
  have hsq : ‖diffOp K y‖ ^ 2 ≤ (2 * ‖y‖) ^ 2 := by nlinarith [norm_diffOp_sq_le K y]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Euclidean norm bound for the transpose difference operator: $\|D^\top u\| \le 2 \|u\|$. -/
theorem norm_diffOpAdj_le (K : ℕ) (u : EuclideanSpace ℝ (Fin (K - 1))) :
    ‖diffOpAdj K u‖ ≤ 2 * ‖u‖ := by
  set w := diffOpAdj K u
  by_cases hw : ‖w‖ = 0
  · rw [hw]; positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have h1 : ‖w‖ ^ 2 = inner ℝ u (diffOp K w) := by
      rw [← real_inner_self_eq_norm_sq, inner_diffOpAdj_left]
    have h2 : inner ℝ u (diffOp K w) ≤ ‖u‖ * ‖diffOp K w‖ := real_inner_le_norm u (diffOp K w)
    have h3 : ‖u‖ * ‖diffOp K w‖ ≤ ‖u‖ * (2 * ‖w‖) :=
      mul_le_mul_of_nonneg_left (norm_diffOp_le K w) (norm_nonneg u)
    nlinarith

/-- Euclidean norm bound for the discrete Neumann Laplacian: $\|D^\top D y\| \le 4 \|y\|$. -/
theorem norm_diffGramOp_le (K : ℕ) (y : EuclideanSpace ℝ (Fin K)) :
    ‖diffGramOp K y‖ ≤ 4 * ‖y‖ := by
  calc
    ‖diffGramOp K y‖ = ‖diffOpAdj K (diffOp K y)‖ := by rfl
    _ ≤ 2 * ‖diffOp K y‖ := norm_diffOpAdj_le K (diffOp K y)
    _ ≤ 2 * (2 * ‖y‖) := by linarith [norm_diffOp_le K y]
    _ = 4 * ‖y‖ := by ring

/-- Upper bound on the quadratic form of `tridiagOp` for $\alpha \ge 0$:
$\langle y, (\mu I_K + \alpha D^\top D) y \rangle \le (\mu + 4 \alpha) \|y\|^2$. -/
theorem inner_tridiagOp_self_le (K : ℕ) {α : ℝ} (hα : 0 ≤ α) (μ : ℝ)
    (y : EuclideanSpace ℝ (Fin K)) :
    inner ℝ y (tridiagOp K α μ y) ≤ (μ + 4 * α) * ‖y‖ ^ 2 := by
  rw [inner_tridiagOp_self]
  nlinarith [norm_diffOp_sq_le K y]

/-- General spectral norm bound for `tridiagOp` with arbitrary real coefficients:
$\|(\mu I_K + \alpha D^\top D) y\| \le (|\mu| + 4 |\alpha|) \|y\|$. -/
theorem norm_tridiagOp_le_abs (K : ℕ) (α μ : ℝ) (y : EuclideanSpace ℝ (Fin K)) :
    ‖tridiagOp K α μ y‖ ≤ (|μ| + 4 * |α|) * ‖y‖ := by
  rw [tridiagOp_apply]
  calc
    ‖μ • y + α • diffGramOp K y‖ ≤ ‖μ • y‖ + ‖α • diffGramOp K y‖ := norm_add_le _ _
    _ = |μ| * ‖y‖ + |α| * ‖diffGramOp K y‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ |μ| * ‖y‖ + |α| * (4 * ‖y‖) := by gcongr; exact norm_diffGramOp_le K y
    _ = (|μ| + 4 * |α|) * ‖y‖ := by ring

/-- Spectral norm bound for `tridiagOp` when $\alpha, \mu \ge 0$:
$\|(\mu I_K + \alpha D^\top D) y\| \le (\mu + 4 \alpha) \|y\|$. -/
theorem norm_tridiagOp_le (K : ℕ) {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    (y : EuclideanSpace ℝ (Fin K)) :
    ‖tridiagOp K α μ y‖ ≤ (μ + 4 * α) * ‖y‖ := by
  simpa [abs_of_nonneg hα, abs_of_nonneg hμ] using norm_tridiagOp_le_abs K α μ y

/-- Operator norm bound for `tridiagOp K α μ` bundled as a continuous linear map when
$\alpha, \mu \ge 0$. -/
theorem opNorm_tridiagOp_le (K : ℕ) {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) :
    ‖(tridiagOp K α μ).toContinuousLinearMap‖ ≤ μ + 4 * α :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_tridiagOp_le K hα hμ)

/-! ### 3. Backward fundamental solution `wRev`, `fundSol`, and condition-number scaling -/

/-- Backward fundamental sequence $w_{\mathrm{rev}}(r, d)$ for the tridiagonal recurrence
$w_{d+2} = (2 + r) w_{d+1} - w_d$ with initial values $w_0 = 1$ and $w_1 = 1 + r$. -/
def wRev (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 + r
  | d + 2 => (2 + r) * wRev r (d + 1) - wRev r d

@[simp] lemma wRev_zero (r : ℝ) : wRev r 0 = 1 := by rfl

@[simp] lemma wRev_one (r : ℝ) : wRev r 1 = 1 + r := by rfl

@[simp]
lemma wRev_add_two (r : ℝ) (d : ℕ) :
    wRev r (d + 2) = (2 + r) * wRev r (d + 1) - wRev r d := by rfl

/-- First-difference summation identity:
$w_{\mathrm{rev}}(r, d + 1) - w_{\mathrm{rev}}(r, d)
  = r \sum_{j=0}^{d} w_{\mathrm{rev}}(r, j)$. -/
theorem wRev_succ_sub (r : ℝ) (d : ℕ) :
    wRev r (d + 1) - wRev r d = r * ∑ j ∈ Finset.range (d + 1), wRev r j := by
  induction d with
  | zero => simp
  | succ d ih => rw [wRev_add_two, Finset.sum_range_succ]; linarith

/-- For $r \ge 0$, every entry of the backward fundamental sequence satisfies
$1 \le w_{\mathrm{rev}}(r, d)$. -/
theorem one_le_wRev {r : ℝ} (hr : 0 ≤ r) (d : ℕ) : 1 ≤ wRev r d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero => simp
    | succ d =>
      have hd : 1 ≤ wRev r d := ih d (Nat.lt_succ_self d)
      have hsum : 0 ≤ ∑ j ∈ Finset.range (d + 1), wRev r j :=
        Finset.sum_nonneg fun j hj ↦ by linarith [ih j (Finset.mem_range.mp hj)]
      linarith [wRev_succ_sub r d, mul_nonneg hr hsum]

/-- Strict positivity $0 < w_{\mathrm{rev}}(r, d)$ for $r \ge 0$. -/
theorem wRev_pos {r : ℝ} (hr : 0 ≤ r) (d : ℕ) : 0 < wRev r d :=
  lt_of_lt_of_le zero_lt_one (one_le_wRev hr d)

/-- Stepwise monotonicity $w_{\mathrm{rev}}(r, d) \le w_{\mathrm{rev}}(r, d + 1)$ for $r \ge 0$. -/
theorem wRev_le_wRev_succ {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    wRev r d ≤ wRev r (d + 1) := by
  have hsum : 0 ≤ ∑ j ∈ Finset.range (d + 1), wRev r j :=
    Finset.sum_nonneg fun j _ ↦ (wRev_pos hr j).le
  linarith [wRev_succ_sub r d, mul_nonneg hr hsum]

/-- Monotonicity of $d \mapsto w_{\mathrm{rev}}(r, d)$ for $r \ge 0$. -/
theorem wRev_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (wRev r) :=
  monotone_nat_of_le_succ (wRev_le_wRev_succ hr)

/-- Linear lower bound on successive differences for $r \ge 0$:
$r (d + 1) \le w_{\mathrm{rev}}(r, d + 1) - w_{\mathrm{rev}}(r, d)$. -/
theorem mul_le_wRev_succ_sub {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    r * ((d : ℝ) + 1) ≤ wRev r (d + 1) - wRev r d := by
  rw [wRev_succ_sub]
  refine mul_le_mul_of_nonneg_left ?_ hr
  calc
    ((d : ℝ) + 1) = ∑ _j ∈ Finset.range (d + 1), (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ Finset.range (d + 1), wRev r j :=
      Finset.sum_le_sum fun j _ ↦ one_le_wRev hr j

/-- Strict stepwise growth $w_{\mathrm{rev}}(r, d) < w_{\mathrm{rev}}(r, d + 1)$ for $r > 0$. -/
theorem wRev_lt_wRev_succ {r : ℝ} (hr : 0 < r) (d : ℕ) :
    wRev r d < wRev r (d + 1) := by
  have hpos : 0 < r * ((d : ℝ) + 1) := by positivity
  linarith [mul_le_wRev_succ_sub hr.le d]

/-- Strict monotonicity of $d \mapsto w_{\mathrm{rev}}(r, d)$ for $r > 0$. -/
theorem wRev_strictMono {r : ℝ} (hr : 0 < r) : StrictMono (wRev r) :=
  strictMono_nat_of_lt_succ (wRev_lt_wRev_succ hr)

private lemma wRev_sub_one_eq_sum (r : ℝ) (d : ℕ) :
    wRev r d - 1 = ∑ j ∈ Finset.range d, (wRev r (j + 1) - wRev r j) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ]; linarith

private lemma sum_range_add_one_real (d : ℕ) :
    ∑ j ∈ Finset.range d, ((j : ℝ) + 1) = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Telescoping quadratic bound for $r \ge 0$:
$w_{\mathrm{rev}}(r, d) \left(1 - \frac{d(d + 1)}{2} r\right) \le 1$. -/
theorem wRev_mul_one_sub_le_one {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    wRev r d * (1 - (d : ℝ) * ((d : ℝ) + 1) / 2 * r) ≤ 1 := by
  have h_step : ∀ j ∈ Finset.range d,
      wRev r (j + 1) - wRev r j ≤ ((j : ℝ) + 1) * (r * wRev r d) := by
    intro j hj
    have hj_lt : j < d := Finset.mem_range.mp hj
    rw [wRev_succ_sub]
    have h_inner : ∑ m ∈ Finset.range (j + 1), wRev r m ≤ ((j : ℝ) + 1) * wRev r d := by
      calc
        ∑ m ∈ Finset.range (j + 1), wRev r m
            ≤ ∑ _m ∈ Finset.range (j + 1), wRev r d :=
          Finset.sum_le_sum fun m hm ↦ by
            have hm_lt : m < j + 1 := Finset.mem_range.mp hm
            exact wRev_mono hr (by omega)
        _ = ((j : ℝ) + 1) * wRev r d := by simp
    calc
      r * ∑ m ∈ Finset.range (j + 1), wRev r m
          ≤ r * (((j : ℝ) + 1) * wRev r d) := mul_le_mul_of_nonneg_left h_inner hr
      _ = ((j : ℝ) + 1) * (r * wRev r d) := by ring
  have h_tel :
      wRev r d - 1 ≤ (∑ j ∈ Finset.range d, ((j : ℝ) + 1)) * (r * wRev r d) := by
    rw [wRev_sub_one_eq_sum, Finset.sum_mul]
    exact Finset.sum_le_sum h_step
  rw [sum_range_add_one_real] at h_tel
  nlinarith

/-- Rational upper bound $w_{\mathrm{rev}}(r, d) \le \left(1 - \frac{d(d+1)}{2} r\right)^{-1}$
whenever $r \ge 0$ and $\frac{d(d+1)}{2} r < 1$. -/
theorem wRev_le_inv_one_sub {r : ℝ} (hr : 0 ≤ r) {d : ℕ}
    (hd : (d : ℝ) * ((d : ℝ) + 1) / 2 * r < 1) :
    wRev r d ≤ 1 / (1 - (d : ℝ) * ((d : ℝ) + 1) / 2 * r) := by
  rw [le_div_iff₀ (by linarith)]
  exact wRev_mul_one_sub_le_one hr d

/-- Sharp numerical bound $w_{\mathrm{rev}}(r, K - 1) \le 16 / 11$ whenever $K \ge 1$, $r \ge 0$,
and $K^2 r \le 5 / 8$. -/
theorem wRev_pred_le_sixteen_div_eleven {K : ℕ} (hK : 1 ≤ K) {r : ℝ} (hr : 0 ≤ r)
    (hKr : (K : ℝ) ^ 2 * r ≤ 5 / 8) :
    wRev r (K - 1) ≤ 16 / 11 := by
  have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by simp [Nat.cast_sub hK]
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hquad :
      ((K - 1 : ℕ) : ℝ) * (((K - 1 : ℕ) : ℝ) + 1) / 2 ≤ (K : ℝ) ^ 2 / 2 := by
    rw [hcast]; nlinarith
  have hprod :
      ((K - 1 : ℕ) : ℝ) * (((K - 1 : ℕ) : ℝ) + 1) / 2 * r ≤ 5 / 16 := by
    calc
      ((K - 1 : ℕ) : ℝ) * (((K - 1 : ℕ) : ℝ) + 1) / 2 * r
          ≤ ((K : ℝ) ^ 2 / 2) * r := mul_le_mul_of_nonneg_right hquad hr
      _ ≤ 5 / 16 := by linarith
  nlinarith [wRev_mul_one_sub_le_one hr (K - 1), (wRev_pos hr (K - 1)).le]

/-- Upper bound on the terminal difference
$w_{\mathrm{rev}}(r, K) - w_{\mathrm{rev}}(r, K - 1) \le \frac{16}{11} r K$ whenever $K \ge 1$,
$r \ge 0$, and $K^2 r \le 5 / 8$. -/
theorem wRev_sub_pred_le {K : ℕ} (hK : 1 ≤ K) {r : ℝ} (hr : 0 ≤ r)
    (hKr : (K : ℝ) ^ 2 * r ≤ 5 / 8) :
    wRev r K - wRev r (K - 1) ≤ (16 / 11) * r * (K : ℝ) := by
  have hK_eq : (K - 1) + 1 = K := by omega
  have hsub : wRev r K - wRev r (K - 1) = r * ∑ j ∈ Finset.range K, wRev r j := by
    simpa [hK_eq] using wRev_succ_sub r (K - 1)
  rw [hsub]
  have hsum : ∑ j ∈ Finset.range K, wRev r j ≤ (K : ℝ) * (16 / 11) := by
    calc
      ∑ j ∈ Finset.range K, wRev r j
          ≤ ∑ _j ∈ Finset.range K, wRev r (K - 1) :=
        Finset.sum_le_sum fun j hj ↦ by
          have hj_lt : j < K := Finset.mem_range.mp hj
          exact wRev_mono hr (by omega)
      _ = (K : ℝ) * wRev r (K - 1) := by simp
      _ ≤ (K : ℝ) * (16 / 11) := by
        gcongr
        exact wRev_pred_le_sixteen_div_eleven hK hr hKr
  calc
    r * ∑ j ∈ Finset.range K, wRev r j
        ≤ r * ((K : ℝ) * (16 / 11)) := mul_le_mul_of_nonneg_left hsum hr
    _ = (16 / 11) * r * (K : ℝ) := by ring

/-- Normalizing denominator
$\alpha (w_{\mathrm{rev}}(\mu / \alpha, K) - w_{\mathrm{rev}}(\mu / \alpha, K - 1))$ of the
fundamental solution to $(\mu I_K + \alpha D^\top D) z = e_0$. -/
noncomputable def fundDenom (K : ℕ) (α μ : ℝ) : ℝ :=
  α * (wRev (μ / α) K - wRev (μ / α) (K - 1))

lemma fundDenom_def (K : ℕ) (α μ : ℝ) :
    fundDenom K α μ = α * (wRev (μ / α) K - wRev (μ / α) (K - 1)) := by rfl

/-- Lower bound $\mu K \le \mathrm{fundDenom}(K, \alpha, \mu)$ for $K \ge 1$, $\alpha > 0$,
$\mu \ge 0$. -/
theorem mul_le_fundDenom {K : ℕ} (hK : 1 ≤ K) {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ) :
    μ * (K : ℝ) ≤ fundDenom K α μ := by
  rw [fundDenom_def]
  have hr : 0 ≤ μ / α := div_nonneg hμ hα.le
  have hK_eq : (K - 1) + 1 = K := by omega
  have hcast : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by simp [Nat.cast_sub hK]
  have hdiff : (μ / α) * (K : ℝ) ≤ wRev (μ / α) K - wRev (μ / α) (K - 1) := by
    have h1 := mul_le_wRev_succ_sub hr (K - 1)
    rwa [hK_eq, hcast] at h1
  calc
    μ * (K : ℝ) = α * ((μ / α) * (K : ℝ)) := by field_simp [hα.ne']
    _ ≤ α * (wRev (μ / α) K - wRev (μ / α) (K - 1)) := mul_le_mul_of_nonneg_left hdiff hα.le

/-- Strict positivity of `fundDenom K α μ` for $K \ge 1$, $\alpha > 0$, $\mu > 0$. -/
theorem fundDenom_pos {K : ℕ} (hK : 1 ≤ K) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    0 < fundDenom K α μ := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hK)
  exact lt_of_lt_of_le (mul_pos hμ hK_pos) (mul_le_fundDenom hK hα hμ.le)

/-- Upper bound $\mathrm{fundDenom}(K, \alpha, \mu) \le \frac{16}{11} \mu K$ whenever $K \ge 1$,
$\alpha > 0$, $\mu \ge 0$, and $K^2 (\mu / \alpha) \le 5 / 8$. -/
theorem fundDenom_le {K : ℕ} (hK : 1 ≤ K) {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ)
    (hKr : (K : ℝ) ^ 2 * (μ / α) ≤ 5 / 8) :
    fundDenom K α μ ≤ (16 / 11) * μ * (K : ℝ) := by
  rw [fundDenom_def]
  have hdiff := wRev_sub_pred_le hK (div_nonneg hμ hα.le) hKr
  calc
    α * (wRev (μ / α) K - wRev (μ / α) (K - 1))
        ≤ α * ((16 / 11) * (μ / α) * (K : ℝ)) := mul_le_mul_of_nonneg_left hdiff hα.le
    _ = (16 / 11) * μ * (K : ℝ) := by field_simp [hα.ne']

/-- Explicit backward fundamental solution $z \in \mathbb{R}^K$ solving
$(\mu I_K + \alpha D^\top D) z = e_0$, with coordinates
$z_k = w_{\mathrm{rev}}(\mu / \alpha, K - 1 - k) / \mathrm{fundDenom}(K, \alpha, \mu)$. -/
noncomputable def fundSol (K : ℕ) (α μ : ℝ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k : Fin K ↦ wRev (μ / α) (K - 1 - k.1) / fundDenom K α μ

lemma fundSol_def (K : ℕ) (α μ : ℝ) :
    fundSol K α μ =
      WithLp.toLp 2 (fun k : Fin K ↦ wRev (μ / α) (K - 1 - k.1) / fundDenom K α μ) := by rfl

@[simp]
lemma fundSol_apply (K : ℕ) (α μ : ℝ) (k : Fin K) :
    fundSol K α μ k = wRev (μ / α) (K - 1 - k.1) / fundDenom K α μ := by rfl

/-- Initial coordinate formula $z_0 = w_{\mathrm{rev}}(\mu / \alpha, K - 1) / D$. -/
theorem fundSol_zero {K : ℕ} (hK : 1 ≤ K) (α μ : ℝ) :
    fundSol K α μ ⟨0, hK⟩ = wRev (μ / α) (K - 1) / fundDenom K α μ := by simp

/-- Terminal coordinate formula $z_{K-1} = 1 / \mathrm{fundDenom}(K, \alpha, \mu)$. -/
theorem fundSol_last {K : ℕ} (hK : 1 ≤ K) (α μ : ℝ) :
    fundSol K α μ ⟨K - 1, by omega⟩ = 1 / fundDenom K α μ := by simp

/-- Every coordinate of `fundSol K α μ` is strictly positive when $\alpha, \mu > 0$. -/
theorem fundSol_pos {K : ℕ} {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) (k : Fin K) :
    0 < fundSol K α μ k := by
  have hK : 1 ≤ K := by have := k.2; omega
  exact div_pos (wRev_pos (div_pos hμ hα).le _) (fundDenom_pos hK hα hμ)

/-- `fundSol K α μ` is antitone in the coordinate index $k \in \mathrm{Fin}\,K$ when
$\alpha, \mu > 0$. -/
theorem fundSol_antitone {K : ℕ} {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    Antitone (fun k : Fin K ↦ fundSol K α μ k) := by
  intro j k hjk
  have hK : 1 ≤ K := by have := k.2; omega
  dsimp
  rw [fundSol_apply, fundSol_apply]
  refine div_le_div_of_nonneg_right ?_ (fundDenom_pos hK hα hμ).le
  have hjk_val : j.1 ≤ k.1 := Fin.le_iff_val_le_val.mp hjk
  exact wRev_mono (div_pos hμ hα).le (by omega)

/-- Every coordinate of `fundSol` is bounded below by $z_{K-1}$ for $K \ge 1$, $\alpha, \mu > 0$. -/
theorem fundSol_last_le {K : ℕ} (hK : 1 ≤ K) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) (k : Fin K) :
    fundSol K α μ ⟨K - 1, by omega⟩ ≤ fundSol K α μ k :=
  fundSol_antitone hα hμ (Fin.le_iff_val_le_val.mpr (by dsimp; have := k.2; omega))

/-- Every coordinate of `fundSol` is bounded above by $z_0$ for $K \ge 1$, $\alpha, \mu > 0$. -/
theorem fundSol_le_zero {K : ℕ} (hK : 1 ≤ K) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) (k : Fin K) :
    fundSol K α μ k ≤ fundSol K α μ ⟨0, hK⟩ :=
  fundSol_antitone hα hμ (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))

/-- Exact fundamental-solution identity:
$(\mu I_K + \alpha D^\top D) z = e_0$ for all $K \ge 1$, $\alpha > 0$, $\mu > 0$. -/
theorem tridiagOp_fundSol {K : ℕ} (hK : 1 ≤ K) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    tridiagOp K α μ (fundSol K α μ) = EuclideanSpace.single ⟨0, hK⟩ 1 := by
  have hD_ne : fundDenom K α μ ≠ 0 := (fundDenom_pos hK hα hμ).ne'
  set r := μ / α with hr_def
  have hμ_eq : μ = α * r := by rw [hr_def, mul_div_cancel₀ μ hα.ne']
  by_cases hK2 : 2 ≤ K
  · ext k
    by_cases hk0 : k.1 = 0
    · rw [show k = ⟨0, hK⟩ from Fin.ext hk0, tridiagOp_apply_zero hK2]
      simp only [fundSol_apply, Nat.sub_zero, PiLp.single_apply, ite_true, ← hr_def]
      have hrec : wRev r K = (2 + r) * wRev r (K - 1) - wRev r (K - 2) := by
        have h1 : K = (K - 2) + 2 := by omega
        have h2 : K - 1 = (K - 2) + 1 := by omega
        conv_lhs => rw [h1]
        rw [wRev_add_two, ← h2]
      have hnum :
          (μ + α) * wRev r (K - 1) - α * wRev r (K - 1 - 1) = fundDenom K α μ := by
        have hsub : K - 1 - 1 = K - 2 := by omega
        rw [hsub, fundDenom_def, ← hr_def, hrec, hμ_eq]; ring
      rw [show (μ + α) * (wRev r (K - 1) / fundDenom K α μ) -
          α * (wRev r (K - 1 - 1) / fundDenom K α μ) =
          ((μ + α) * wRev r (K - 1) - α * wRev r (K - 1 - 1)) / fundDenom K α μ by ring,
        hnum, div_self hD_ne]
    · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      have hk_ne : k ≠ ⟨0, hK⟩ := fun h ↦ hk0 (congr_arg Fin.val h)
      by_cases hk1 : k.1 < K - 1
      · rw [tridiagOp_apply_interior hk_pos hk1]
        simp only [fundSol_apply, PiLp.single_apply, hk_ne, ite_false, ← hr_def]
        set m := K - 1 - (k.1 + 1)
        have hm1 : K - 1 - k.1 = m + 1 := by omega
        have hm2 : K - 1 - (k.1 - 1) = m + 2 := by omega
        rw [hm1, hm2, wRev_add_two]
        have hnum :
            (μ + 2 * α) * wRev r (m + 1) -
                α * ((2 + r) * wRev r (m + 1) - wRev r m) - α * wRev r m = 0 := by
          rw [hμ_eq]; ring
        rw [show (μ + 2 * α) * (wRev r (m + 1) / fundDenom K α μ) -
            α * (((2 + r) * wRev r (m + 1) - wRev r m) / fundDenom K α μ) -
            α * (wRev r m / fundDenom K α μ) =
            ((μ + 2 * α) * wRev r (m + 1) -
              α * ((2 + r) * wRev r (m + 1) - wRev r m) - α * wRev r m) /
              fundDenom K α μ by ring,
          hnum, zero_div]
      · have hk_last : k = ⟨K - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hlast_ne : (⟨K - 1, by omega⟩ : Fin K) ≠ ⟨0, hK⟩ := hk_last ▸ hk_ne
        rw [hk_last, tridiagOp_apply_last hK2]
        simp only [fundSol_apply, PiLp.single_apply, hlast_ne, ite_false, ← hr_def]
        have h0 : K - 1 - (K - 1) = 0 := Nat.sub_self _
        have h1 : K - 1 - (K - 2) = 1 := by omega
        rw [h0, h1, wRev_zero, wRev_one]
        have hnum : (μ + α) * 1 - α * (1 + r) = 0 := by rw [hμ_eq]; ring
        rw [show (μ + α) * (1 / fundDenom K α μ) - α * ((1 + r) / fundDenom K α μ) =
            ((μ + α) * 1 - α * (1 + r)) / fundDenom K α μ by ring,
          hnum, zero_div]
  · have hK1 : K = 1 := by omega
    subst hK1
    ext k
    rw [show k = ⟨0, hK⟩ from Fin.ext (by omega), tridiagOp_one_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, fundSol_apply, Nat.sub_self, wRev_zero,
      fundDenom_def, wRev_one, PiLp.single_apply, ite_true, ← hr_def]
    rw [show α * (1 + r - 1) = μ by rw [hμ_eq]; ring, mul_one_div_cancel hμ.ne']

/-- Exact endpoint ratio identity:
$z_0 / z_{K-1} = w_{\mathrm{rev}}(\mu / \alpha, K - 1)$ for $K \ge 1$, $\alpha, \mu > 0$. -/
theorem fundSol_zero_div_last {K : ℕ} (hK : 1 ≤ K) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    fundSol K α μ ⟨0, hK⟩ / fundSol K α μ ⟨K - 1, by omega⟩ = wRev (μ / α) (K - 1) := by
  have hD_ne : fundDenom K α μ ≠ 0 := (fundDenom_pos hK hα hμ).ne'
  rw [fundSol_zero hK, fundSol_last hK]
  field_simp [hD_ne]

/-- Endpoint ratio upper bound $z_0 / z_{K-1} \le 16 / 11$ whenever $K \ge 1$, $\alpha, \mu > 0$,
and $K^2 (\mu / \alpha) \le 5 / 8$. -/
theorem fundSol_zero_div_last_le {K : ℕ} (hK : 1 ≤ K) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (hKr : (K : ℝ) ^ 2 * (μ / α) ≤ 5 / 8) :
    fundSol K α μ ⟨0, hK⟩ / fundSol K α μ ⟨K - 1, by omega⟩ ≤ 16 / 11 := by
  rw [fundSol_zero_div_last hK hα hμ]
  exact wRev_pred_le_sixteen_div_eleven hK (div_pos hμ hα).le hKr

/-- Multiplicative endpoint bound $z_0 \le \frac{16}{11} z_{K-1}$ whenever $K \ge 1$,
$\alpha, \mu > 0$, and $K^2 (\mu / \alpha) \le 5 / 8$. -/
theorem fundSol_zero_le_mul_last {K : ℕ} (hK : 1 ≤ K) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (hKr : (K : ℝ) ^ 2 * (μ / α) ≤ 5 / 8) :
    fundSol K α μ ⟨0, hK⟩ ≤ (16 / 11) * fundSol K α μ ⟨K - 1, by omega⟩ :=
  (div_le_iff₀ (fundSol_pos hα hμ _)).mp (fundSol_zero_div_last_le hK hα hμ hKr)

/-- Canonical block dimension $K = \lfloor \sqrt{\kappa} / 4 \rfloor$ associated with condition
number $\kappa$. -/
noncomputable def chainDim (κ : ℝ) : ℕ :=
  Nat.floor (Real.sqrt κ / 4)

lemma chainDim_def (κ : ℝ) : chainDim κ = Nat.floor (Real.sqrt κ / 4) := by rfl

private lemma sixteen_le_sqrt {κ : ℝ} (hκ : 256 ≤ κ) : (16 : ℝ) ≤ Real.sqrt κ := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma mul_sqrt_div_eq_sqrt_mul {L μ : ℝ} (hμ : 0 < μ) :
    μ * Real.sqrt (L / μ) = Real.sqrt (μ * L) := by
  calc
    μ * Real.sqrt (L / μ)
        = Real.sqrt (μ ^ 2) * Real.sqrt (L / μ) := by rw [Real.sqrt_sq hμ.le]
    _ = Real.sqrt (μ ^ 2 * (L / μ)) := (Real.sqrt_mul (sq_nonneg μ) (L / μ)).symm
    _ = Real.sqrt (μ * L) := by congr 1; field_simp [hμ.ne']

/-- Whenever $\kappa \ge 256$ (in particular when $\kappa \ge 370$), the block dimension satisfies
$4 \le \lfloor \sqrt{\kappa} / 4 \rfloor$. -/
theorem four_le_chainDim {κ : ℝ} (hκ : 256 ≤ κ) : 4 ≤ chainDim κ := by
  rw [chainDim_def]
  exact Nat.le_floor (by linarith [sixteen_le_sqrt hκ])

/-- Specialization of `four_le_chainDim` to the regime $\kappa \ge 370$. -/
theorem four_le_chainDim_of_ge_370 {κ : ℝ} (hκ : 370 ≤ κ) : 4 ≤ chainDim κ :=
  four_le_chainDim (by linarith)

/-- Upper bound $(\mathrm{chainDim}(\kappa) : \mathbb{R}) \le \sqrt{\kappa} / 4$ whenever
$\kappa \ge 0$. -/
theorem chainDim_le_sqrt_div_four {κ : ℝ} (hκ : 0 ≤ κ) :
    (chainDim κ : ℝ) ≤ Real.sqrt κ / 4 := by
  rw [chainDim_def]
  have hsq := Real.sq_sqrt hκ
  exact Nat.floor_le (by positivity)

/-- Lower bound $\frac{3}{16} \sqrt{\kappa} \le (\mathrm{chainDim}(\kappa) : \mathbb{R})$ whenever
$\kappa \ge 256$. -/
theorem sqrt_mul_le_chainDim {κ : ℝ} (hκ : 256 ≤ κ) :
    (3 / 16) * Real.sqrt κ ≤ (chainDim κ : ℝ) := by
  rw [chainDim_def]
  linarith [Nat.sub_one_lt_floor (Real.sqrt κ / 4), sixteen_le_sqrt hκ]

/-- Key scaling bound $K^2 (10 / \kappa) \le 5 / 8$ for $K = \lfloor \sqrt{\kappa} / 4 \rfloor$
whenever $\kappa > 0$. -/
theorem chainDim_sq_mul_le {κ : ℝ} (hκ : 0 < κ) :
    (chainDim κ : ℝ) ^ 2 * (10 / κ) ≤ 5 / 8 := by
  have hsq : (chainDim κ : ℝ) ^ 2 ≤ κ / 16 := by
    calc
      (chainDim κ : ℝ) ^ 2 ≤ (Real.sqrt κ / 4) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (chainDim_le_sqrt_div_four hκ.le) 2
      _ = (Real.sqrt κ) ^ 2 / 16 := by ring
      _ = κ / 16 := by rw [Real.sq_sqrt hκ.le]
  calc
    (chainDim κ : ℝ) ^ 2 * (10 / κ)
        ≤ (κ / 16) * (10 / κ) := mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = 5 / 8 := by field_simp [hκ.ne']; norm_num

/-- Ratio scaling bound $K^2 (\mu / (L / 10)) \le 5 / 8$ for
$K = \lfloor \sqrt{L / \mu} / 4 \rfloor$ whenever $L, \mu > 0$. -/
theorem chainDim_sq_mul_ratio_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) :
    (chainDim (L / μ) : ℝ) ^ 2 * (μ / (L / 10)) ≤ 5 / 8 := by
  rw [show μ / (L / 10) = 10 / (L / μ) by field_simp [hL.ne', hμ.ne']]
  exact chainDim_sq_mul_le (div_pos hL hμ)

/-- Product upper bound $\mu K \le \sqrt{\mu L} / 4$ for $K = \lfloor \sqrt{L / \mu} / 4 \rfloor$
whenever $L \ge 0$ and $\mu > 0$. -/
theorem mul_chainDim_le_sqrt {L μ : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ) :
    μ * (chainDim (L / μ) : ℝ) ≤ Real.sqrt (μ * L) / 4 := by
  calc
    μ * (chainDim (L / μ) : ℝ)
        ≤ μ * (Real.sqrt (L / μ) / 4) :=
      mul_le_mul_of_nonneg_left (chainDim_le_sqrt_div_four (div_nonneg hL hμ.le)) hμ.le
    _ = (μ * Real.sqrt (L / μ)) / 4 := by ring
    _ = Real.sqrt (μ * L) / 4 := by rw [mul_sqrt_div_eq_sqrt_mul hμ]

/-- Product lower bound $\frac{3}{16} \sqrt{\mu L} \le \mu K$ for
$K = \lfloor \sqrt{L / \mu} / 4 \rfloor$ whenever $\mu > 0$ and $L / \mu \ge 256$. -/
theorem sqrt_le_mul_chainDim {L μ : ℝ} (hμ : 0 < μ) (hκ : 256 ≤ L / μ) :
    (3 / 16) * Real.sqrt (μ * L) ≤ μ * (chainDim (L / μ) : ℝ) := by
  calc
    (3 / 16) * Real.sqrt (μ * L)
        = μ * ((3 / 16) * Real.sqrt (L / μ)) := by rw [← mul_sqrt_div_eq_sqrt_mul hμ]; ring
    _ ≤ μ * (chainDim (L / μ) : ℝ) := mul_le_mul_of_nonneg_left (sqrt_mul_le_chainDim hκ) hμ.le

/-- Upper bound $\mathrm{fundDenom}(K, L / 10, \mu) \le \frac{4}{11} \sqrt{\mu L}$ for
$K = \lfloor \sqrt{L / \mu} / 4 \rfloor$ whenever $\mu > 0$ and $L / \mu \ge 256$. -/
theorem fundDenom_chainDim_le {L μ : ℝ} (hμ : 0 < μ) (hκ : 256 ≤ L / μ) :
    fundDenom (chainDim (L / μ)) (L / 10) μ ≤ (4 / 11) * Real.sqrt (μ * L) := by
  have hL : 0 < L := (div_pos_iff_of_pos_right hμ).mp (by linarith)
  have hK1 : 1 ≤ chainDim (L / μ) := by have := four_le_chainDim hκ; omega
  calc
    fundDenom (chainDim (L / μ)) (L / 10) μ
        ≤ (16 / 11) * μ * (chainDim (L / μ) : ℝ) :=
      fundDenom_le hK1 (by linarith) hμ.le (chainDim_sq_mul_ratio_le hL hμ)
    _ = (16 / 11) * (μ * (chainDim (L / μ) : ℝ)) := by ring
    _ ≤ (16 / 11) * (Real.sqrt (μ * L) / 4) := by gcongr; exact mul_chainDim_le_sqrt hL.le hμ
    _ = (4 / 11) * Real.sqrt (μ * L) := by ring

/-- Key cross-coupling bound $1 / (z_{K-1} \sqrt{\mu L}) \le 4 / 11$ for
$K = \lfloor \sqrt{L / \mu} / 4 \rfloor$ and $\alpha = L / 10$ whenever $\mu > 0$ and
$L / \mu \ge 256$ (in particular when $L / \mu \ge 370$). -/
theorem inv_fundSol_last_mul_sqrt_le {L μ : ℝ} (hμ : 0 < μ) (hκ : 256 ≤ L / μ) :
    1 / (fundSol (chainDim (L / μ)) (L / 10) μ
        ⟨chainDim (L / μ) - 1, by have := four_le_chainDim hκ; omega⟩ *
        Real.sqrt (μ * L)) ≤ 4 / 11 := by
  have hL : 0 < L := (div_pos_iff_of_pos_right hμ).mp (by linarith)
  have hK1 : 1 ≤ chainDim (L / μ) := by have := four_le_chainDim hκ; omega
  have hD_pos : 0 < fundDenom (chainDim (L / μ)) (L / 10) μ := fundDenom_pos hK1 (by linarith) hμ
  have hsqrt_pos : 0 < Real.sqrt (μ * L) := Real.sqrt_pos.mpr (mul_pos hμ hL)
  rw [fundSol_last hK1, show 1 / ((1 / fundDenom (chainDim (L / μ)) (L / 10) μ) * Real.sqrt (μ * L))
      = fundDenom (chainDim (L / μ)) (L / 10) μ / Real.sqrt (μ * L) by
    field_simp [hD_pos.ne', hsqrt_pos.ne'], div_le_iff₀ hsqrt_pos]
  exact fundDenom_chainDim_le hμ hκ

/-- In the regime $L / \mu \ge 370$ with $\alpha = L / 10$, the tridiagonal operator norm satisfies
$\|(\mu I_K + (L / 10) D^\top D) y\| \le \frac{149}{370} L \|y\|$. -/
theorem norm_tridiagOp_le_of_ge_370 (K : ℕ) {L μ : ℝ} (hμ : 0 < μ) (hκ : 370 ≤ L / μ)
    (y : EuclideanSpace ℝ (Fin K)) :
    ‖tridiagOp K (L / 10) μ y‖ ≤ (149 / 370) * L * ‖y‖ := by
  have hμL : 370 * μ ≤ L := (le_div_iff₀ hμ).mp hκ
  calc
    ‖tridiagOp K (L / 10) μ y‖
        ≤ (μ + 4 * (L / 10)) * ‖y‖ := norm_tridiagOp_le K (by linarith) hμ.le y
    _ ≤ (149 / 370) * L * ‖y‖ := by gcongr; linarith

/-! ### 4. Reversal symmetry, completed squares, block slicing, and support propagation -/

/-- Coordinate-reversal linear isometry $R_K : \mathbb{R}^K \simeq_{\ell_2} \mathbb{R}^K$ mapping
$y \mapsto (y_{K-1-k})_{k=0}^{K-1}$. -/
noncomputable def revOp (K : ℕ) : EuclideanSpace ℝ (Fin K) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin K) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm

lemma revOp_def (K : ℕ) :
    revOp K = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm := by rfl

@[simp]
lemma revOp_apply (K : ℕ) (y : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    revOp K y k = y k.rev := by simp [revOp_def]

@[simp]
lemma revOp_symm (K : ℕ) : (revOp K).symm = revOp K := by ext y k; simp [revOp_def]

@[simp]
lemma revOp_revOp (K : ℕ) (y : EuclideanSpace ℝ (Fin K)) : revOp K (revOp K y) = y := by
  ext k; simp

/-- Reversing a standard basis vector maps coordinate $k$ to $k.\mathrm{rev}$. -/
theorem revOp_single (K : ℕ) (k : Fin K) (c : ℝ) :
    revOp K (EuclideanSpace.single k c) = EuclideanSpace.single k.rev c := by
  simp [revOp_def]

/-- `diffOp` intertwines coordinate reversal with negation:
$D (R_K y) = - R_{K-1} (D y)$. -/
theorem diffOp_revOp (K : ℕ) (y : EuclideanSpace ℝ (Fin K)) :
    diffOp K (revOp K y) = -revOp (K - 1) (diffOp K y) := by
  ext i
  simp only [diffOp_apply, revOp_apply, PiLp.neg_apply]
  have h1 : (⟨i.1 + 1, by omega⟩ : Fin K).rev = ⟨(i.rev).1, by have := i.2; omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have h2 : (⟨i.1, by omega⟩ : Fin K).rev = ⟨(i.rev).1 + 1, by have := i.2; omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [h1, h2]; ring

/-- The discrete Neumann Laplacian $D^\top D$ commutes with coordinate reversal $R_K$. -/
theorem diffGramOp_revOp (K : ℕ) (y : EuclideanSpace ℝ (Fin K)) :
    diffGramOp K (revOp K y) = revOp K (diffGramOp K y) := by
  refine ext_inner_left ℝ fun x ↦ ?_
  have hx : diffOp K x = -revOp (K - 1) (diffOp K (revOp K x)) := by
    have h := diffOp_revOp K (revOp K x)
    rwa [revOp_revOp] at h
  calc
    inner ℝ x (diffGramOp K (revOp K y))
        = inner ℝ (diffOp K x) (diffOp K (revOp K y)) := inner_diffGramOp K x (revOp K y)
    _ = inner ℝ (-revOp (K - 1) (diffOp K (revOp K x))) (-revOp (K - 1) (diffOp K y)) := by
          rw [hx, diffOp_revOp K y]
    _ = inner ℝ (diffOp K (revOp K x)) (diffOp K y) := by
          rw [inner_neg_left, inner_neg_right, neg_neg, (revOp (K - 1)).inner_map_map]
    _ = inner ℝ (revOp K x) (diffGramOp K y) := (inner_diffGramOp K (revOp K x) y).symm
    _ = inner ℝ x (revOp K (diffGramOp K y)) := by
          rw [← (revOp K).inner_map_map (revOp K x), revOp_revOp]

/-- The regularized tridiagonal operator $Q = \mu I_K + \alpha D^\top D$ commutes with coordinate
reversal $R_K$. -/
theorem tridiagOp_revOp (K : ℕ) (α μ : ℝ) (y : EuclideanSpace ℝ (Fin K)) :
    tridiagOp K α μ (revOp K y) = revOp K (tridiagOp K α μ y) := by
  rw [tridiagOp_apply, tridiagOp_apply, map_add, map_smul, map_smul, diffGramOp_revOp]

/-- Reversing the fundamental solution solves the right-endpoint equation
$(\mu I_K + \alpha D^\top D) (R_K z) = e_{K-1}$. -/
theorem tridiagOp_revOp_fundSol {K : ℕ} (hK : 1 ≤ K) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    tridiagOp K α μ (revOp K (fundSol K α μ)) =
      EuclideanSpace.single ⟨K - 1, by omega⟩ 1 := by
  rw [tridiagOp_revOp, tridiagOp_fundSol hK hα hμ, revOp_single]
  congr 1

/-- Concave tridiagonal quadratic objective
$\mathcal{Q}_{v}(y) = \langle v, y \rangle - \frac{1}{2} \langle y, Q y \rangle$ on
$\mathbb{R}^K$. -/
noncomputable def quadObj (K : ℕ) (α μ : ℝ) (v y : EuclideanSpace ℝ (Fin K)) : ℝ :=
  inner ℝ v y - (1 / 2) * inner ℝ y (tridiagOp K α μ y)

lemma quadObj_def (K : ℕ) (α μ : ℝ) (v y : EuclideanSpace ℝ (Fin K)) :
    quadObj K α μ v y = inner ℝ v y - (1 / 2) * inner ℝ y (tridiagOp K α μ y) := by rfl

@[simp]
lemma quadObj_zero (K : ℕ) (α μ : ℝ) (v : EuclideanSpace ℝ (Fin K)) :
    quadObj K α μ v 0 = 0 := by simp [quadObj_def]

/-- Exact Taylor remainder of `quadObj` around any point $y'$:
$\mathcal{Q}_v(y) - \mathcal{Q}_v(y') - \langle v - Q y', y - y' \rangle
  = -\frac{1}{2} \langle y - y', Q(y - y') \rangle$. -/
theorem quadObj_sub_quadObj_sub_inner (K : ℕ) (α μ : ℝ)
    (v y y' : EuclideanSpace ℝ (Fin K)) :
    quadObj K α μ v y - quadObj K α μ v y' -
        inner ℝ (v - tridiagOp K α μ y') (y - y') =
      -(1 / 2) * inner ℝ (y - y') (tridiagOp K α μ (y - y')) := by
  simp only [quadObj_def, map_sub, inner_sub_left, inner_sub_right]
  have hsym : inner ℝ y (tridiagOp K α μ y') = inner ℝ y' (tridiagOp K α μ y) := by
    rw [real_inner_comm (tridiagOp K α μ y') y, inner_tridiagOp_symm]
  linarith [inner_tridiagOp_symm K α μ y' y, real_inner_comm (tridiagOp K α μ y') y']

/-- $\mu$-strong concavity of `quadObj K α μ v` for $\alpha \ge 0$:
$\mathcal{Q}_v(y) \le \mathcal{Q}_v(y') + \langle v - Q y', y - y' \rangle
  - \frac{\mu}{2} \|y - y'\|^2$. -/
theorem quadObj_strongly_concave (K : ℕ) {α : ℝ} (hα : 0 ≤ α) (μ : ℝ)
    (v y y' : EuclideanSpace ℝ (Fin K)) :
    quadObj K α μ v y ≤
      quadObj K α μ v y' + inner ℝ (v - tridiagOp K α μ y') (y - y') -
        (μ / 2) * ‖y - y'‖ ^ 2 := by
  linarith [quadObj_sub_quadObj_sub_inner K α μ v y y',
    norm_sq_le_inner_tridiagOp K hα μ (y - y')]

/-- Completed-square formula for `quadObj`: whenever $Q y^* = v$,
$\langle v, y \rangle - \frac{1}{2} \langle y, Q y \rangle
  = \frac{1}{2} \langle v, y^* \rangle - \frac{1}{2} \langle y - y^*, Q(y - y^*) \rangle$. -/
theorem quadObj_complete_square (K : ℕ) (α μ : ℝ) {v yStar : EuclideanSpace ℝ (Fin K)}
    (hStar : tridiagOp K α μ yStar = v) (y : EuclideanSpace ℝ (Fin K)) :
    quadObj K α μ v y =
      (1 / 2) * inner ℝ v yStar -
        (1 / 2) * inner ℝ (y - yStar) (tridiagOp K α μ (y - yStar)) := by
  have hrem := quadObj_sub_quadObj_sub_inner K α μ v y yStar
  rw [hStar, sub_self, inner_zero_left, sub_zero] at hrem
  have hval : quadObj K α μ v yStar = (1 / 2) * inner ℝ v yStar := by
    rw [quadObj_def, hStar, real_inner_comm v yStar]; ring
  linarith

/-- Value of `quadObj` at a solution $Q y^* = v$:
$\mathcal{Q}_v(y^*) = \frac{1}{2} \langle v, y^* \rangle$. -/
theorem quadObj_at_sol (K : ℕ) (α μ : ℝ) {v yStar : EuclideanSpace ℝ (Fin K)}
    (hStar : tridiagOp K α μ yStar = v) :
    quadObj K α μ v yStar = (1 / 2) * inner ℝ v yStar := by
  simpa using quadObj_complete_square K α μ hStar yStar

/-- Global maximization with quadratic growth: whenever $\alpha \ge 0$ and $Q y^* = v$,
$\mathcal{Q}_v(y) \le \mathcal{Q}_v(y^*) - \frac{\mu}{2} \|y - y^*\|^2$. -/
theorem quadObj_le_at_sol (K : ℕ) {α : ℝ} (hα : 0 ≤ α) (μ : ℝ)
    {v yStar : EuclideanSpace ℝ (Fin K)} (hStar : tridiagOp K α μ yStar = v)
    (y : EuclideanSpace ℝ (Fin K)) :
    quadObj K α μ v y ≤ quadObj K α μ v yStar - (μ / 2) * ‖y - yStar‖ ^ 2 := by
  rw [quadObj_complete_square K α μ hStar y, quadObj_at_sol K α μ hStar]
  linarith [norm_sq_le_inner_tridiagOp K hα μ (y - yStar)]

/-- Single-endpoint completed-square identity: for $K \ge 1$, $\alpha, \mu > 0$, and
$c \in \mathbb{R}$,
$c y_0 - \frac{1}{2} \langle y, Q y \rangle
  = \frac{1}{2} c^2 z_0 - \frac{1}{2} \langle y - c z, Q(y - c z) \rangle$. -/
theorem quadObj_single_zero_complete_square {K : ℕ} (hK : 1 ≤ K) {α μ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (c : ℝ) (y : EuclideanSpace ℝ (Fin K)) :
    c * y ⟨0, hK⟩ - (1 / 2) * inner ℝ y (tridiagOp K α μ y) =
      (1 / 2) * c ^ 2 * fundSol K α μ ⟨0, hK⟩ -
        (1 / 2) * inner ℝ (y - c • fundSol K α μ)
          (tridiagOp K α μ (y - c • fundSol K α μ)) := by
  have hStar : tridiagOp K α μ (c • fundSol K α μ) = c • EuclideanSpace.single ⟨0, hK⟩ 1 := by
    rw [map_smul, tridiagOp_fundSol hK hα hμ]
  have hcs := quadObj_complete_square K α μ hStar y
  have h_in1 : inner ℝ (c • EuclideanSpace.single ⟨0, hK⟩ (1 : ℝ)) y = c * y ⟨0, hK⟩ := by
    rw [real_inner_smul_left, ← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner]
  have h_in2 : inner ℝ (c • EuclideanSpace.single ⟨0, hK⟩ (1 : ℝ)) (c • fundSol K α μ) =
      c ^ 2 * fundSol K α μ ⟨0, hK⟩ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_inner]; ring
  rw [quadObj_def, h_in1, h_in2] at hcs
  linarith

/-- Two-endpoint forcing vector $a e_0 + b e_{K-1} \in \mathbb{R}^K$ for $K \ge 1$. -/
noncomputable def twoEndVec {K : ℕ} (hK : 1 ≤ K) (a b : ℝ) : EuclideanSpace ℝ (Fin K) :=
  a • EuclideanSpace.single ⟨0, hK⟩ 1 + b • EuclideanSpace.single ⟨K - 1, by omega⟩ 1

lemma twoEndVec_def {K : ℕ} (hK : 1 ≤ K) (a b : ℝ) :
    twoEndVec hK a b =
      a • EuclideanSpace.single ⟨0, hK⟩ 1 + b • EuclideanSpace.single ⟨K - 1, by omega⟩ 1 := by
  rfl

@[simp]
lemma inner_twoEndVec {K : ℕ} (hK : 1 ≤ K) (a b : ℝ) (y : EuclideanSpace ℝ (Fin K)) :
    inner ℝ (twoEndVec hK a b) y = a * y ⟨0, hK⟩ + b * y ⟨K - 1, by omega⟩ := by
  rw [twoEndVec_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    ← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_inner]

/-- Explicit solution $y^* = a z + b (R_K z)$ to the two-endpoint tridiagonal equation
$(\mu I_K + \alpha D^\top D) y^* = a e_0 + b e_{K-1}$. -/
noncomputable def twoEndSol (K : ℕ) (α μ a b : ℝ) : EuclideanSpace ℝ (Fin K) :=
  a • fundSol K α μ + b • revOp K (fundSol K α μ)

lemma twoEndSol_def (K : ℕ) (α μ a b : ℝ) :
    twoEndSol K α μ a b = a • fundSol K α μ + b • revOp K (fundSol K α μ) := by rfl

@[simp]
lemma twoEndSol_apply (K : ℕ) (α μ a b : ℝ) (k : Fin K) :
    twoEndSol K α μ a b k = a * fundSol K α μ k + b * fundSol K α μ k.rev := by
  simp [twoEndSol_def]

/-- Exact linear-system identity $Q (a z + b R_K z) = a e_0 + b e_{K-1}$ for $K \ge 1$,
$\alpha, \mu > 0$. -/
theorem tridiagOp_twoEndSol {K : ℕ} (hK : 1 ≤ K) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (a b : ℝ) :
    tridiagOp K α μ (twoEndSol K α μ a b) = twoEndVec hK a b := by
  rw [twoEndSol_def, twoEndVec_def, map_add, map_smul, map_smul,
    tridiagOp_fundSol hK hα hμ, tridiagOp_revOp_fundSol hK hα hμ]

/-- Two-endpoint completed-square identity: for $K \ge 1$, $\alpha, \mu > 0$, and
$a, b \in \mathbb{R}$,
$a y_0 + b y_{K-1} - \frac{1}{2} \langle y, Q y \rangle
  = \frac{1}{2} z_0 (a^2 + b^2) + z_{K-1} a b
    - \frac{1}{2} \langle y - y^*, Q(y - y^*) \rangle$,
where $y^* = a z + b R_K z$. -/
theorem quadObj_twoEndVec_complete_square {K : ℕ} (hK : 1 ≤ K) {α μ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (a b : ℝ) (y : EuclideanSpace ℝ (Fin K)) :
    a * y ⟨0, hK⟩ + b * y ⟨K - 1, by omega⟩ - (1 / 2) * inner ℝ y (tridiagOp K α μ y) =
      (1 / 2) * fundSol K α μ ⟨0, hK⟩ * (a ^ 2 + b ^ 2) +
        fundSol K α μ ⟨K - 1, by omega⟩ * a * b -
        (1 / 2) * inner ℝ (y - twoEndSol K α μ a b)
          (tridiagOp K α μ (y - twoEndSol K α μ a b)) := by
  have hcs := quadObj_complete_square K α μ (tridiagOp_twoEndSol hK hα hμ a b) y
  rw [quadObj_def, inner_twoEndVec, inner_twoEndVec] at hcs
  have hrev0 : (⟨0, hK⟩ : Fin K).rev = ⟨K - 1, by omega⟩ := Fin.ext (by simp)
  have hrev_last : (⟨K - 1, by omega⟩ : Fin K).rev = ⟨0, hK⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  simp only [twoEndSol_apply, hrev0, hrev_last] at hcs
  linarith

/-- Coordinatewise $\ell_\infty$ bound on `twoEndSol`:
$|y^*_k| \le (|a| + |b|) z_0$ for all $k \in \mathrm{Fin}\,K$. -/
theorem abs_twoEndSol_le {K : ℕ} (hK : 1 ≤ K) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (a b : ℝ) (k : Fin K) :
    |twoEndSol K α μ a b k| ≤ (|a| + |b|) * fundSol K α μ ⟨0, hK⟩ := by
  rw [twoEndSol_apply]
  calc
    |a * fundSol K α μ k + b * fundSol K α μ k.rev|
        ≤ |a * fundSol K α μ k| + |b * fundSol K α μ k.rev| := abs_add_le _ _
    _ = |a| * fundSol K α μ k + |b| * fundSol K α μ k.rev := by
      rw [abs_mul, abs_mul, abs_of_pos (fundSol_pos hα hμ k),
        abs_of_pos (fundSol_pos hα hμ k.rev)]
    _ ≤ |a| * fundSol K α μ ⟨0, hK⟩ + |b| * fundSol K α μ ⟨0, hK⟩ := by
      gcongr
      · exact fundSol_le_zero hK hα hμ k
      · exact fundSol_le_zero hK hα hμ k.rev
    _ = (|a| + |b|) * fundSol K α μ ⟨0, hK⟩ := by ring

/-! #### Orthogonal block slicing and assembly on $\mathbb{R}^{m K}$ -/

/-- Orthogonal projection extracting the $b$-th block of length $K$ from
$\mathbb{R}^{m K}$ via `finProdFinEquiv`. -/
noncomputable def blockSlice (m K : ℕ) (b : Fin m) :
    EuclideanSpace ℝ (Fin (m * K)) →ₗ[ℝ] EuclideanSpace ℝ (Fin K) where
  toFun y := WithLp.toLp 2 fun k : Fin K ↦ y (finProdFinEquiv (b, k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma blockSlice_def (m K : ℕ) (b : Fin m) (y : EuclideanSpace ℝ (Fin (m * K))) :
    blockSlice m K b y = WithLp.toLp 2 (fun k : Fin K ↦ y (finProdFinEquiv (b, k))) := by rfl

@[simp]
lemma blockSlice_apply (m K : ℕ) (b : Fin m) (y : EuclideanSpace ℝ (Fin (m * K))) (k : Fin K) :
    blockSlice m K b y k = y (finProdFinEquiv (b, k)) := by rfl

/-- Orthogonal assembly embedding $m$ blocks in $\mathbb{R}^K$ into $\mathbb{R}^{m K}$ via
`finProdFinEquiv.symm`. -/
noncomputable def blockAssemble (m K : ℕ) :
    (Fin m → EuclideanSpace ℝ (Fin K)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m * K)) where
  toFun g := WithLp.toLp 2 fun idx : Fin (m * K) ↦
    let bk := finProdFinEquiv.symm idx; g bk.1 bk.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma blockAssemble_def (m K : ℕ) (g : Fin m → EuclideanSpace ℝ (Fin K)) :
    blockAssemble m K g = WithLp.toLp 2 (fun idx : Fin (m * K) ↦
      let bk := finProdFinEquiv.symm idx; g bk.1 bk.2) := by rfl

@[simp]
lemma blockAssemble_apply_equiv (m K : ℕ) (g : Fin m → EuclideanSpace ℝ (Fin K))
    (b : Fin m) (k : Fin K) :
    blockAssemble m K g (finProdFinEquiv (b, k)) = g b k := by
  rw [blockAssemble_def]
  change (let bk := finProdFinEquiv.symm (finProdFinEquiv (b, k)); g bk.1 bk.2) = g b k
  rw [Equiv.symm_apply_apply]

@[simp]
lemma blockSlice_blockAssemble (m K : ℕ) (g : Fin m → EuclideanSpace ℝ (Fin K)) (b : Fin m) :
    blockSlice m K b (blockAssemble m K g) = g b := by ext k; simp

@[simp]
lemma blockAssemble_blockSlice (m K : ℕ) (y : EuclideanSpace ℝ (Fin (m * K))) :
    blockAssemble m K (fun b ↦ blockSlice m K b y) = y := by
  ext idx
  obtain ⟨⟨b, k⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp

/-- Inner-product decomposition across blocks in $\mathbb{R}^{m K}$. -/
theorem inner_blockSlice_sum (m K : ℕ) (x y : EuclideanSpace ℝ (Fin (m * K))) :
    inner ℝ x y = ∑ b : Fin m, inner ℝ (blockSlice m K b x) (blockSlice m K b y) := by
  rw [PiLp.inner_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [PiLp.inner_apply]; rfl

/-- Parseval identity for `blockSlice`:
$\|y\|^2 = \sum_{b=0}^{m-1} \|\mathrm{blockSlice}(b, y)\|^2$. -/
theorem norm_sq_eq_sum_blockSlice (m K : ℕ) (y : EuclideanSpace ℝ (Fin (m * K))) :
    ‖y‖ ^ 2 = ∑ b : Fin m, ‖blockSlice m K b y‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact inner_blockSlice_sum m K y y

/-- Norm squared of an assembled block vector equals the sum of squared block norms. -/
theorem norm_blockAssemble_sq (m K : ℕ) (g : Fin m → EuclideanSpace ℝ (Fin K)) :
    ‖blockAssemble m K g‖ ^ 2 = ∑ b : Fin m, ‖g b‖ ^ 2 := by
  rw [norm_sq_eq_sum_blockSlice]; simp

/-- Blockwise operator-norm bound: if $\|g_b\| \le C \|\mathrm{blockSlice}(b, y)\|$ on every block
with $C \ge 0$, then $\|\mathrm{blockAssemble}(g)\| \le C \|y\|$. -/
theorem norm_blockAssemble_le_of_blocks (m K : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (y : EuclideanSpace ℝ (Fin (m * K))) (g : Fin m → EuclideanSpace ℝ (Fin K))
    (hg : ∀ b : Fin m, ‖g b‖ ≤ C * ‖blockSlice m K b y‖) :
    ‖blockAssemble m K g‖ ≤ C * ‖y‖ := by
  have hsq : ‖blockAssemble m K g‖ ^ 2 ≤ (C * ‖y‖) ^ 2 := by
    rw [norm_blockAssemble_sq, mul_pow, norm_sq_eq_sum_blockSlice, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    linarith [pow_le_pow_left₀ (norm_nonneg _) (hg b) 2, mul_pow C ‖blockSlice m K b y‖ 2]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-! #### Coordinate support propagation and `(K, T)` zero-respecting chain invariant -/

/-- If $y \in \mathbb{R}^K$ vanishes at all indices $\ge m$, then $D y \in \mathbb{R}^{K-1}$
vanishes at all indices $\ge m$. -/
theorem diffOp_eq_zero_of_ge {K : ℕ} {y : EuclideanSpace ℝ (Fin K)} {m : ℕ}
    (hy : ∀ k : Fin K, m ≤ k.1 → y k = 0) {i : Fin (K - 1)} (hi : m ≤ i.1) :
    diffOp K y i = 0 := by
  rw [diffOp_apply, hy ⟨i.1 + 1, by omega⟩ (by dsimp; omega), hy ⟨i.1, by omega⟩ hi, sub_self]

/-- Single-step tridiagonal support propagation for $D^\top D$: if $y_k = 0$ for all $k \ge m$,
then $(D^\top D y)_k = 0$ for all $k \ge m + 1$. -/
theorem diffGramOp_eq_zero_of_gt {K : ℕ} {y : EuclideanSpace ℝ (Fin K)} {m : ℕ}
    (hy : ∀ k : Fin K, m ≤ k.1 → y k = 0) {k : Fin K} (hk : m + 1 ≤ k.1) :
    diffGramOp K y k = 0 := by
  have hk_pos : 0 < k.1 := by omega
  have hK2 : 2 ≤ K := by have := k.2; omega
  by_cases hk1 : k.1 < K - 1
  · rw [diffGramOp_apply_interior hk_pos hk1,
      hy k (by omega), hy ⟨k.1 - 1, by omega⟩ (by dsimp; omega),
      hy ⟨k.1 + 1, by omega⟩ (by dsimp; omega)]
    ring
  · have hk_val : k.1 = K - 1 := by have := k.2; omega
    rw [show k = ⟨K - 1, by omega⟩ from Fin.ext hk_val, diffGramOp_apply_last hK2,
      hy ⟨K - 1, by omega⟩ (by dsimp; omega),
      hy ⟨K - 2, by omega⟩ (by dsimp; omega), sub_self]

/-- Single-step tridiagonal support propagation for `tridiagOp K α μ`: if $y_k = 0$ for all
$k \ge m$, then $((\mu I_K + \alpha D^\top D) y)_k = 0$ for all $k \ge m + 1$. -/
theorem tridiagOp_eq_zero_of_gt {K : ℕ} (α μ : ℝ) {y : EuclideanSpace ℝ (Fin K)} {m : ℕ}
    (hy : ∀ k : Fin K, m ≤ k.1 → y k = 0) {k : Fin K} (hk : m + 1 ≤ k.1) :
    tridiagOp K α μ y k = 0 := by
  rw [tridiagOp_coord, hy k (by omega), diffGramOp_eq_zero_of_gt hy hk]; ring

/-- With right-endpoint forcing equal to $0$, the dual block gradient
$a e_0 - (\mu I_K + \alpha D^\top D) y$ vanishes at all indices $k \ge m + 1$ whenever $y$
vanishes at all indices $\ge m$. -/
theorem twoEndVec_sub_tridiagOp_eq_zero_of_gt {K : ℕ} (hK : 1 ≤ K) (α μ a : ℝ)
    {y : EuclideanSpace ℝ (Fin K)} {m : ℕ} (hy : ∀ k : Fin K, m ≤ k.1 → y k = 0)
    {k : Fin K} (hk : m + 1 ≤ k.1) :
    (twoEndVec hK a 0 - tridiagOp K α μ y) k = 0 := by
  have hk_ne : k ≠ ⟨0, hK⟩ := fun h ↦ by
    have hv := congr_arg Fin.val h; dsimp at hv; omega
  simp [twoEndVec_def, hk_ne, tridiagOp_eq_zero_of_gt α μ hy hk]

/-- Full $(K, T)$ block-tridiagonal zero-chain invariant for any deterministic or fixed-seed
zero-respecting transcript:
- primal coordinate $p \in \mathrm{Fin}\,T$ has vanishing gradient for all $t < p (K + 1)$;
- dual block $(i, c)$ coordinate $k \in \mathrm{Fin}\,K$ has vanishing gradient for all
  $t < i (K + 1) + 1 + k$. -/
theorem blockTridiag_grad_eq_zero {T K : ℕ} (hK : 1 ≤ K) {ι : Type*} (α μ : ℝ)
    (x gx : ℕ → Fin T → ℝ)
    (y gy : ℕ → Fin (T - 1) → ι → EuclideanSpace ℝ (Fin K))
    (hZx : ∀ t p, (∀ s < t, gx s p = 0) → x t p = 0)
    (hZy : ∀ t i c k, (∀ s < t, gy s i c k = 0) → y t i c k = 0)
    (hGx : ∀ t (p : Fin T), (hp : 1 ≤ p.1) → x t p = 0 →
      (∀ c, y t ⟨p.1 - 1, by have := p.2; omega⟩ c ⟨K - 1, by omega⟩ = 0) →
      (∀ h : p.1 < T - 1, ∀ c, y t ⟨p.1, h⟩ c ⟨0, hK⟩ = 0) → gx t p = 0)
    (hGy : ∀ t (i : Fin (T - 1)) c, ∃ a b : ℝ,
      (x t ⟨i.1, by have := i.2; omega⟩ = 0 → a = 0) ∧
      (x t ⟨i.1 + 1, by have := i.2; omega⟩ = 0 → b = 0) ∧
      gy t i c = twoEndVec hK a b - tridiagOp K α μ (y t i c))
    (t : ℕ) :
    (∀ p : Fin T, t < p.1 * (K + 1) → gx t p = 0) ∧
      (∀ (i : Fin (T - 1)) (c : ι) (k : Fin K),
        t < i.1 * (K + 1) + 1 + k.1 → gy t i c k = 0) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    constructor
    · intro p hp_lt
      have hp1 : 1 ≤ p.1 := by
        by_contra hp0
        have hp_zero : p.1 = 0 := by omega
        rw [hp_zero, Nat.zero_mul] at hp_lt; omega
      have hxp : x t p = 0 := hZx t p fun s hs ↦ (ih s hs).1 p (by omega)
      have hyp_prev : ∀ c, y t ⟨p.1 - 1, by have := p.2; omega⟩ c ⟨K - 1, by omega⟩ = 0 :=
        fun c ↦ hZy t _ c _ fun s hs ↦ by
          refine (ih s hs).2 _ c _ ?_
          dsimp
          have hp_eq : p.1 = (p.1 - 1) + 1 := by omega
          have hmul : p.1 * (K + 1) = (p.1 - 1) * (K + 1) + (K + 1) := by
            conv_lhs => rw [hp_eq, Nat.add_mul, Nat.one_mul]
          omega
      have hyp_curr : ∀ h : p.1 < T - 1, ∀ c, y t ⟨p.1, h⟩ c ⟨0, hK⟩ = 0 :=
        fun h c ↦ hZy t ⟨p.1, h⟩ c ⟨0, hK⟩ fun s hs ↦
          (ih s hs).2 ⟨p.1, h⟩ c ⟨0, hK⟩ (by dsimp; omega)
      exact hGx t p hp1 hxp hyp_prev hyp_curr
    · intro i c k hk_lt
      obtain ⟨a, b, ha, hb, hgy_eq⟩ := hGy t i c
      rw [hgy_eq]
      have hxi1 : x t ⟨i.1 + 1, by have := i.2; omega⟩ = 0 :=
        hZx t _ fun s hs ↦ by
          refine (ih s hs).1 _ ?_
          dsimp
          have h_upper : i.1 * (K + 1) + 1 + k.1 < (i.1 + 1) * (K + 1) := by
            rw [Nat.add_mul, Nat.one_mul]; have := k.2; omega
          omega
      rw [hb hxi1]
      by_cases ht_le : t ≤ i.1 * (K + 1) + 1
      · have hy_zero : y t i c = 0 := by
          ext k'
          exact hZy t i c k' fun s hs ↦ (ih s hs).2 i c k' (by omega)
        rw [hy_zero, map_zero, sub_zero]
        by_cases hk0 : k.1 = 0
        · have hxi0 : x t ⟨i.1, by have := i.2; omega⟩ = 0 :=
            hZx t _ fun s hs ↦ (ih s hs).1 _ (by dsimp; omega)
          rw [ha hxi0]; simp [twoEndVec_def]
        · have hk_ne : k ≠ ⟨0, hK⟩ := fun h ↦ hk0 (congr_arg Fin.val h)
          simp [twoEndVec_def, hk_ne]
      · set m := t - (i.1 * (K + 1) + 1)
        have hy_tail : ∀ k' : Fin K, m ≤ k'.1 → y t i c k' = 0 := fun k' hk' ↦
          hZy t i c k' fun s hs ↦ (ih s hs).2 i c k' (by omega)
        exact twoEndVec_sub_tridiagOp_eq_zero_of_gt hK α μ a hy_tail (by omega)

/-- Query-coordinate corollary of `blockTridiag_grad_eq_zero`: at every call $t \le p (K + 1)$,
primal coordinate $p$ of the query $x^t$ vanishes. -/
theorem blockTridiag_query_eq_zero {T K : ℕ} (hK : 1 ≤ K) {ι : Type*} (α μ : ℝ)
    (x gx : ℕ → Fin T → ℝ)
    (y gy : ℕ → Fin (T - 1) → ι → EuclideanSpace ℝ (Fin K))
    (hZx : ∀ t p, (∀ s < t, gx s p = 0) → x t p = 0)
    (hZy : ∀ t i c k, (∀ s < t, gy s i c k = 0) → y t i c k = 0)
    (hGx : ∀ t (p : Fin T), (hp : 1 ≤ p.1) → x t p = 0 →
      (∀ c, y t ⟨p.1 - 1, by have := p.2; omega⟩ c ⟨K - 1, by omega⟩ = 0) →
      (∀ h : p.1 < T - 1, ∀ c, y t ⟨p.1, h⟩ c ⟨0, hK⟩ = 0) → gx t p = 0)
    (hGy : ∀ t (i : Fin (T - 1)) c, ∃ a b : ℝ,
      (x t ⟨i.1, by have := i.2; omega⟩ = 0 → a = 0) ∧
      (x t ⟨i.1 + 1, by have := i.2; omega⟩ = 0 → b = 0) ∧
      gy t i c = twoEndVec hK a b - tridiagOp K α μ (y t i c))
    {t : ℕ} {p : Fin T} (ht : t ≤ p.1 * (K + 1)) :
    x t p = 0 :=
  hZx t p fun s hs ↦
    (blockTridiag_grad_eq_zero hK α μ x gx y gy hZx hZy hGx hGy s).1 p (by omega)

/-- Final-coordinate output corollary of `blockTridiag_grad_eq_zero`: after at most
$N \le (T - 1)(K + 1)$ oracle calls (for $T, K \ge 1$), any zero-respecting output $\hat{x}$ has
vanishing terminal coordinate $\hat{x}_{T-1} = 0$. -/
theorem blockTridiag_output_last_eq_zero {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) {ι : Type*}
    (α μ : ℝ)
    (x gx : ℕ → Fin T → ℝ)
    (y gy : ℕ → Fin (T - 1) → ι → EuclideanSpace ℝ (Fin K))
    (hZx : ∀ t p, (∀ s < t, gx s p = 0) → x t p = 0)
    (hZy : ∀ t i c k, (∀ s < t, gy s i c k = 0) → y t i c k = 0)
    (hGx : ∀ t (p : Fin T), (hp : 1 ≤ p.1) → x t p = 0 →
      (∀ c, y t ⟨p.1 - 1, by have := p.2; omega⟩ c ⟨K - 1, by omega⟩ = 0) →
      (∀ h : p.1 < T - 1, ∀ c, y t ⟨p.1, h⟩ c ⟨0, hK⟩ = 0) → gx t p = 0)
    (hGy : ∀ t (i : Fin (T - 1)) c, ∃ a b : ℝ,
      (x t ⟨i.1, by have := i.2; omega⟩ = 0 → a = 0) ∧
      (x t ⟨i.1 + 1, by have := i.2; omega⟩ = 0 → b = 0) ∧
      gy t i c = twoEndVec hK a b - tridiagOp K α μ (y t i c))
    {N : ℕ} (hN : N ≤ (T - 1) * (K + 1))
    {xHat : Fin T → ℝ}
    (hZHat : (∀ s < N, gx s ⟨T - 1, by omega⟩ = 0) → xHat ⟨T - 1, by omega⟩ = 0) :
    xHat ⟨T - 1, by omega⟩ = 0 :=
  hZHat fun s hs ↦
    (blockTridiag_grad_eq_zero hK α μ x gx y gy hZx hZy hGx hGy s).1
      ⟨T - 1, by omega⟩ (by dsimp; omega)

end Papers.arxiv_2609_30877

end
