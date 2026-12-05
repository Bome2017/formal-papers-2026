module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianchao Xiu, Shenghao Sun, Xinrong Li,
   Jiyuan Tao, "Heaviside Low-Rank Support Matrix Machine", arXiv:2603.00491 (v1),
   https://arxiv.org/abs/2603.00491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Optimization.SparseSphere.Basic

import TauCeti.LinearAlgebra.Matrix.Rank.Closed

/-!
# Core Definitions for the Heaviside Low-Rank Support Matrix Machine (`arXiv:2603.00491v1`)

This module defines the fundamental operators, loss functionals, constraint sets, singular-value
truncations, normal-cone blocks, and proximal operators introduced in Section 2 (`\label{sec2}`,
lines 264–391) of Xianchao Xiu, Shenghao Sun, Xinrong Li, and Jiyuan Tao,
*Heaviside Low-Rank Support Matrix Machine* (`arXiv:2603.00491v1`).

## Main declarations

- `Papers.«arxiv-2603.00491».posPart`, `Papers.«arxiv-2603.00491».vecPosPart`,
  `Papers.«arxiv-2603.00491».heavisideStep`, `Papers.«arxiv-2603.00491».heavisideLoss`,
  `Papers.«arxiv-2603.00491».l0Norm_vecPosPart_eq_heavisideLoss`,
  `Papers.«arxiv-2603.00491».exists_pos_forall_heavisideLoss_le`,
  `Papers.«arxiv-2603.00491».eventually_heavisideLoss_le`,
  `Papers.«arxiv-2603.00491».lowerSemicontinuous_heavisideLoss`.
- `Papers.«arxiv-2603.00491».matrixMeasurementOp`,
  `Papers.«arxiv-2603.00491».matrixMeasurementAdjoint`,
  `Papers.«arxiv-2603.00491».inner_matrixMeasurementOp_eq_frobeniusBilin_adjoint`,
  `Papers.«arxiv-2603.00491».inner_matrixMeasurementOp_eq_frobenius_inner_adjoint`,
  `Papers.«arxiv-2603.00491».allOnesVec`, `Papers.«arxiv-2603.00491».norm_allOnesVec_sq`.
- `Papers.«arxiv-2603.00491».hlSmmAffineSet`, `Papers.«arxiv-2603.00491».rankConstraintSet`,
  `Papers.«arxiv-2603.00491».hlSmmFeasibleSet`,
  `Papers.«arxiv-2603.00491».zero_mem_rankConstraintSet`,
  `Papers.«arxiv-2603.00491».isClosed_rankConstraintSet`.
- `Papers.«arxiv-2603.00491».svdTruncate`, `Papers.«arxiv-2603.00491».rankConstraintProjSet`,
  `Papers.«arxiv-2603.00491».svdNormalConeBlock`,
  `Papers.«arxiv-2603.00491».rankRegularNormalCone`, `Papers.«arxiv-2603.00491».heavisideProxObj`,
  `Papers.«arxiv-2603.00491».heavisideProxSet`, `Papers.«arxiv-2603.00491».heavisideProx`.

## Source correspondence

- `\label{sec2}` (`manuscript.tex`, lines 264–391): Definitions of
  matrix inner product, Frobenius norm, positive part, Heaviside $0$-$1$ loss, measurement operator
  $\mathscr{A}$ and adjoint $\mathscr{A}^*$, affine set $\mathcal{L}$, rank-constrained set
  $\mathcal{R}$, feasible region $\mathcal{F} = \mathcal{L} \cap \mathcal{R}$, rank-$r$ SVD
  projection $\Pi_{\mathcal{R}}$, regular normal cone $\mathrm{N}_{\mathcal{R}}$, and proximal
  mapping $\mathrm{Prox}_{\gamma\|(\cdot)_+\|_0}$.
-/

@[expose] public section

namespace Papers.arxiv_2603_00491

open Filter Set
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Positive Part, Heaviside Step Loss, and Heaviside Vector Loss -/

section HeavisideLoss

/-- Scalar positive part $[t]_+ = \max(t, 0)$ for $t \in \mathbb{R}$. -/
def posPart (t : ℝ) : ℝ := max t 0

/-- Definitional expansion of `posPart`. -/
theorem posPart_def (t : ℝ) : posPart t = max t 0 := rfl

@[simp, grind =] theorem posPart_zero : posPart 0 = 0 := max_self 0

/-- The positive part $[t]_+$ is nonnegative for all $t \in \mathbb{R}$. -/
theorem posPart_nonneg (t : ℝ) : 0 ≤ posPart t := le_max_right t 0

/-- Every real number is bounded above by its positive part: $t \le [t]_+$. -/
theorem le_posPart (t : ℝ) : t ≤ posPart t := le_max_left t 0

/-- For $0 < t$, $[t]_+ = t$. -/
theorem posPart_of_pos {t : ℝ} (ht : 0 < t) : posPart t = t := max_eq_left ht.le

/-- For $0 \le t$, $[t]_+ = t$. -/
theorem posPart_of_nonneg {t : ℝ} (ht : 0 ≤ t) : posPart t = t := max_eq_left ht

/-- For $t \le 0$, $[t]_+ = 0$. -/
theorem posPart_of_nonpos {t : ℝ} (ht : t ≤ 0) : posPart t = 0 := max_eq_right ht

/-- $[t]_+ = 0$ if and only if $t \le 0$. -/
@[simp, grind =] theorem posPart_eq_zero_iff {t : ℝ} : posPart t = 0 ↔ t ≤ 0 := by
  rw [posPart_def]
  exact ⟨fun h ↦ by linarith [le_max_left t 0], max_eq_right⟩

/-- $0 < [t]_+$ if and only if $0 < t$. -/
@[simp, grind =] theorem posPart_pos_iff {t : ℝ} : 0 < posPart t ↔ 0 < t :=
  ⟨fun h ↦ lt_of_not_ge fun hle ↦ (posPart_of_nonpos hle ▸ h).false,
    fun h ↦ by rwa [posPart_of_pos h]⟩

/-- $[t]_+ \ne 0$ if and only if $0 < t$. -/
theorem posPart_ne_zero_iff {t : ℝ} : posPart t ≠ 0 ↔ 0 < t := by
  rw [ne_eq, posPart_eq_zero_iff, not_le]

/-- Coordinatewise positive part $\mathbf{z}_+$ on `EuclideanSpace ℝ (Fin m)`. -/
def vecPosPart {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ posPart (z i))

/-- Definitional expansion of `vecPosPart`. -/
theorem vecPosPart_def {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    vecPosPart z = WithLp.toLp 2 (fun i ↦ posPart (z i)) := rfl

@[simp, grind =] theorem vecPosPart_apply {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    vecPosPart z i = posPart (z i) := rfl

@[simp, grind =] theorem vecPosPart_zero (m : ℕ) :
    vecPosPart (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  ext i; simp

/-- Scalar Heaviside $0$-$1$ step loss $\ell_{0/1}(t)$ ($1$ for $t > 0$, $0$ for $t \le 0$). -/
noncomputable def heavisideStep (t : ℝ) : ℝ := by
  classical exact if 0 < t then 1 else 0

/-- Definitional expansion of `heavisideStep`. -/
theorem heavisideStep_def (t : ℝ) :
    heavisideStep t = (by classical exact if 0 < t then 1 else 0) := rfl

/-- For $0 < t$, $\ell_{0/1}(t) = 1$. -/
theorem heavisideStep_of_pos {t : ℝ} (ht : 0 < t) : heavisideStep t = 1 := by
  classical rw [heavisideStep_def, ite_eq_left ht]

/-- For $t \le 0$, $\ell_{0/1}(t) = 0$. -/
theorem heavisideStep_of_nonpos {t : ℝ} (ht : t ≤ 0) : heavisideStep t = 0 := by
  classical rw [heavisideStep_def, ite_eq_right (not_lt.mpr ht)]

@[simp, grind =] theorem heavisideStep_zero : heavisideStep 0 = 0 :=
  heavisideStep_of_nonpos le_rfl

/-- The Heaviside step loss is nonnegative: $0 \le \ell_{0/1}(t)$. -/
theorem heavisideStep_nonneg (t : ℝ) : 0 ≤ heavisideStep t := by
  classical rw [heavisideStep_def]; split_ifs <;> norm_num

/-- The Heaviside step loss is bounded above by $1$: $\ell_{0/1}(t) \le 1$. -/
theorem heavisideStep_le_one (t : ℝ) : heavisideStep t ≤ 1 := by
  classical rw [heavisideStep_def]; split_ifs <;> norm_num

/-- Lower semicontinuity of the scalar Heaviside step function $\ell_{0/1}$. -/
theorem lowerSemicontinuous_heavisideStep : LowerSemicontinuous heavisideStep := by
  intro t y hy
  rcases lt_or_ge 0 t with ht | ht
  · filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    rwa [heavisideStep_of_pos hs, ← heavisideStep_of_pos ht]
  · rw [heavisideStep_of_nonpos ht] at hy
    exact Eventually.of_forall fun s ↦ hy.trans_le (heavisideStep_nonneg s)

/-- The Heaviside vector loss $\sum_{i=1}^m \ell_{0/1}(z_i)$ on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def heavisideLoss {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, heavisideStep (z i)

/-- Definitional expansion of `heavisideLoss`. -/
theorem heavisideLoss_def {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    heavisideLoss z = ∑ i : Fin m, heavisideStep (z i) := rfl

/-- The Heaviside vector loss is nonnegative: $0 \le \mathrm{heavisideLoss}(\mathbf{z})$. -/
theorem heavisideLoss_nonneg {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : 0 ≤ heavisideLoss z :=
  Finset.sum_nonneg fun i _ ↦ heavisideStep_nonneg (z i)

@[simp, grind =] theorem heavisideLoss_zero (m : ℕ) :
    heavisideLoss (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [heavisideLoss_def]

/-- The Heaviside vector loss equals the cardinality of $\{i \mid z_i > 0\}$. -/
theorem heavisideLoss_eq_card_pos {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    heavisideLoss z = ((Finset.univ.filter fun i : Fin m ↦ 0 < z i).card : ℝ) := by
  classical
  simp [heavisideLoss_def, heavisideStep_def]

/-- Bridge between $\|\mathbf{z}_+\|_0$ and the Heaviside loss $\sum_{i=1}^m \ell_{0/1}(z_i)$. -/
theorem l0Norm_vecPosPart_eq_heavisideLoss {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace.l0Norm (vecPosPart z) : ℝ) = heavisideLoss z := by
  classical
  rw [EuclideanSpace.l0Norm_def, heavisideLoss_eq_card_pos]
  congr 2; ext i; simp

/-- Every vector $\mathbf{z} \in \mathbb{R}^m$ admits an explicit radius $\delta > 0$ on which
$\mathrm{heavisideLoss}$ never drops below $\mathrm{heavisideLoss}(\mathbf{z})$. -/
theorem exists_pos_forall_heavisideLoss_le {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    ∃ δ > (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin m),
      ‖w - z‖ < δ → heavisideLoss z ≤ heavisideLoss w := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < z i
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨1, zero_lt_one, fun w _ ↦ ?_⟩
    rw [heavisideLoss_eq_card_pos z,
      show (Finset.univ.filter fun i : Fin m ↦ 0 < z i) = ∅ from hS,
      Finset.card_empty, Nat.cast_zero]
    exact heavisideLoss_nonneg w
  · let δ : ℝ := S.inf' hS fun i ↦ z i
    have hδ : 0 < δ := (Finset.lt_inf'_iff hS).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
    refine ⟨δ, hδ, fun w hw ↦ ?_⟩
    rw [heavisideLoss_eq_card_pos z, heavisideLoss_eq_card_pos w]
    exact Nat.cast_le.mpr <| Finset.card_le_card fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      have hle_δ : δ ≤ z i := Finset.inf'_le (fun j ↦ z j) (Finset.mem_filter.mpr hi)
      have hcoord : |w i - z i| < δ := ((EuclideanSpace.abs_apply_le_pi_norm (w - z) i).trans
        (EuclideanSpace.pi_norm_le_norm (w - z))).trans_lt hw
      exact ⟨hi.1, by linarith [(abs_lt.mp hcoord).1]⟩

/-- Filter neighborhood form of the discrete local-minimum property of `heavisideLoss`. -/
theorem eventually_heavisideLoss_le {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    ∀ᶠ w in 𝓝 z, heavisideLoss z ≤ heavisideLoss w := by
  obtain ⟨δ, hδ, hball⟩ := exists_pos_forall_heavisideLoss_le z
  filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
  exact hball w (by simpa [dist_eq_norm] using hw)

/-- Lower semicontinuity of the Heaviside vector loss on `EuclideanSpace ℝ (Fin m)`. -/
theorem lowerSemicontinuous_heavisideLoss {m : ℕ} :
    LowerSemicontinuous (heavisideLoss : EuclideanSpace ℝ (Fin m) → ℝ) := fun z _ hy ↦ by
  filter_upwards [eventually_heavisideLoss_le z] with w hw using hy.trans_le hw

end HeavisideLoss

/-! ### 2. Linear Measurement Operator, Adjoint, and Constraint Sets -/

section MeasurementAndConstraints

/-- The linear matrix measurement operator $\mathscr{A}(\mathbf{W}) = (\langle \mathbf{A}_1,
\mathbf{W} \rangle, \ldots, \langle \mathbf{A}_m, \mathbf{W} \rangle)^\top$ mapping $p \times q$
real matrices to `EuclideanSpace ℝ (Fin m)`. -/
def matrixMeasurementOp {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun W := WithLp.toLp 2 (fun i ↦ Matrix.frobeniusBilin (Fin p) (Fin q) (A i) W)
  map_add' W₁ W₂ := by ext i; exact map_add (Matrix.frobeniusBilin (Fin p) (Fin q) (A i)) W₁ W₂
  map_smul' c W := by ext i; exact map_smul (Matrix.frobeniusBilin (Fin p) (Fin q) (A i)) c W

/-- Definitional expansion of `matrixMeasurementOp`. -/
theorem matrixMeasurementOp_def {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (W : Matrix (Fin p) (Fin q) ℝ) :
    matrixMeasurementOp A W =
      WithLp.toLp 2 (fun i ↦ Matrix.frobeniusBilin (Fin p) (Fin q) (A i) W) := rfl

@[simp, grind =] theorem matrixMeasurementOp_apply {p q m : ℕ}
    (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (W : Matrix (Fin p) (Fin q) ℝ) (i : Fin m) :
    matrixMeasurementOp A W i = Matrix.frobeniusBilin (Fin p) (Fin q) (A i) W := rfl

/-- The adjoint measurement operator $\mathscr{A}^*(\bm{\lambda}) = \sum_{i=1}^m \lambda_i
\mathbf{A}_i$ mapping `EuclideanSpace ℝ (Fin m)` to $p \times q$ real matrices. -/
def matrixMeasurementAdjoint {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ where
  toFun lam := ∑ i : Fin m, lam i • A i
  map_add' lam₁ lam₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c lam := by simp [mul_smul, Finset.smul_sum]

/-- Definitional expansion of `matrixMeasurementAdjoint`. -/
theorem matrixMeasurementAdjoint_def {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) :
    matrixMeasurementAdjoint A lam = ∑ i : Fin m, lam i • A i := rfl

@[simp, grind =] theorem matrixMeasurementAdjoint_apply {p q m : ℕ}
    (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (lam : EuclideanSpace ℝ (Fin m))
    (r : Fin p) (c : Fin q) :
    matrixMeasurementAdjoint A lam r c = ∑ i : Fin m, lam i * A i r c := by
  simp [matrixMeasurementAdjoint_def, Matrix.sum_apply]

/-- Adjointness identity $\langle \mathscr{A}(\mathbf{W}), \bm{\lambda} \rangle = \langle
\mathbf{W}, \mathscr{A}^*(\bm{\lambda}) \rangle$ with respect to `Matrix.frobeniusBilin`. -/
theorem inner_matrixMeasurementOp_eq_frobeniusBilin_adjoint {p q m : ℕ}
    (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (W : Matrix (Fin p) (Fin q) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) :
    ⟪matrixMeasurementOp A W, lam⟫_ℝ =
      Matrix.frobeniusBilin (Fin p) (Fin q) W (matrixMeasurementAdjoint A lam) := by
  rw [PiLp.inner_apply, matrixMeasurementAdjoint_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, matrixMeasurementOp_apply, map_smul, smul_eq_mul,
    Matrix.frobeniusBilin_symm]

/-- Adjointness identity $\langle \mathscr{A}(\mathbf{W}), \bm{\lambda} \rangle = \langle
\mathbf{W}, \mathscr{A}^*(\bm{\lambda}) \rangle$ with respect to the Frobenius
`InnerProductSpace` instance (`Matrix.Norms.Frobenius`). -/
theorem inner_matrixMeasurementOp_eq_frobenius_inner_adjoint {p q m : ℕ}
    (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (W : Matrix (Fin p) (Fin q) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) :
    ⟪matrixMeasurementOp A W, lam⟫_ℝ =
      (open scoped Matrix.Norms.Frobenius in ⟪W, matrixMeasurementAdjoint A lam⟫_ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  rw [inner_matrixMeasurementOp_eq_frobeniusBilin_adjoint,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobeniusBilin_apply]

/-- The all-ones vector $\mathbf{1} = (1, \ldots, 1)^\top \in \mathbb{R}^m$. -/
def allOnesVec (m : ℕ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Definitional expansion of `allOnesVec`. -/
theorem allOnesVec_def (m : ℕ) : allOnesVec m = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := rfl

@[simp, grind =] theorem allOnesVec_apply (m : ℕ) (i : Fin m) : allOnesVec m i = 1 := rfl

/-- The squared Euclidean norm of $\mathbf{1} \in \mathbb{R}^m$ equals $m$. -/
@[simp, grind =] theorem norm_allOnesVec_sq (m : ℕ) : ‖allOnesVec m‖ ^ 2 = (m : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp

/-- The affine constraint set $\mathcal{L} = \{(\mathbf{W}, \mathbf{z}) \in \mathbb{R}^{p \times
q} \times \mathbb{R}^m \mid \mathbf{1} + \mathscr{A}(\mathbf{W}) = \mathbf{z}\}$. -/
def hlSmmAffineSet {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) :
    Set (Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m)) :=
  {T | allOnesVec m + matrixMeasurementOp A T.1 = T.2}

/-- Definitional expansion of `hlSmmAffineSet`. -/
theorem hlSmmAffineSet_def {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) :
    hlSmmAffineSet A = {T | allOnesVec m + matrixMeasurementOp A T.1 = T.2} := rfl

@[simp, grind =] theorem mem_hlSmmAffineSet_iff {p q m : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ}
    {T : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m)} :
    T ∈ hlSmmAffineSet A ↔ allOnesVec m + matrixMeasurementOp A T.1 = T.2 := Iff.rfl

/-- The determinantal rank constraint set $\mathcal{R} = \{\mathbf{W} \in \mathbb{R}^{p \times q}
\mid \mathrm{rank}(\mathbf{W}) \le r\}$. -/
def rankConstraintSet (p q r : ℕ) : Set (Matrix (Fin p) (Fin q) ℝ) := {W | W.rank ≤ r}

/-- Definitional expansion of `rankConstraintSet`. -/
theorem rankConstraintSet_def (p q r : ℕ) : rankConstraintSet p q r = {W | W.rank ≤ r} := rfl

@[simp, grind =] theorem mem_rankConstraintSet_iff {p q r : ℕ} {W : Matrix (Fin p) (Fin q) ℝ} :
    W ∈ rankConstraintSet p q r ↔ W.rank ≤ r := Iff.rfl

/-- The zero matrix belongs to $\mathcal{R}$ for every rank threshold $r$. -/
theorem zero_mem_rankConstraintSet (p q r : ℕ) :
    (0 : Matrix (Fin p) (Fin q) ℝ) ∈ rankConstraintSet p q r := by simp

/-- The rank constraint set $\mathcal{R}$ is closed in `Matrix (Fin p) (Fin q) ℝ`. -/
theorem isClosed_rankConstraintSet (p q r : ℕ) : IsClosed (rankConstraintSet p q r) :=
  Matrix.isClosed_setOfPred_rank_le r

/-- The HL-SMM feasible region $\mathcal{F} = \{(\mathbf{W}, \mathbf{z}) \in \mathcal{L} \mid
\mathbf{W} \in \mathcal{R}\}$. -/
def hlSmmFeasibleSet {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (r : ℕ) :
    Set (Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m)) :=
  {T ∈ hlSmmAffineSet A | T.1 ∈ rankConstraintSet p q r}

/-- Definitional expansion of `hlSmmFeasibleSet`. -/
theorem hlSmmFeasibleSet_def {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (r : ℕ) :
    hlSmmFeasibleSet A r = {T ∈ hlSmmAffineSet A | T.1 ∈ rankConstraintSet p q r} := rfl

@[simp, grind =] theorem mem_hlSmmFeasibleSet_iff {p q m r : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ}
    {T : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m)} :
    T ∈ hlSmmFeasibleSet A r ↔ T ∈ hlSmmAffineSet A ∧ T.1 ∈ rankConstraintSet p q r := Iff.rfl

end MeasurementAndConstraints

/-! ### 3. Definitions for Projection, Normal Cone, and Heaviside Proximal Operator -/

section OperatorDefs

/-- Rank-$r$ singular-value truncation of a full singular value decomposition `D : Matrix.FullSVD
p q`, retaining the first $r$ singular values and zeroing all $k \ge r$. -/
def svdTruncate {p q : ℕ} (r : ℕ) (D : Matrix.FullSVD p q) : Matrix.FullSVD p q :=
  ⟨D.U, fun k ↦ if (k : ℕ) < r then D.s k else 0, D.V⟩

/-- Definitional expansion of `svdTruncate`. -/
theorem svdTruncate_def {p q : ℕ} (r : ℕ) (D : Matrix.FullSVD p q) :
    svdTruncate r D = ⟨D.U, fun k ↦ if (k : ℕ) < r then D.s k else 0, D.V⟩ := rfl

@[simp, grind =] theorem svdTruncate_U {p q : ℕ} (r : ℕ) (D : Matrix.FullSVD p q) :
    (svdTruncate r D).U = D.U := rfl

@[simp, grind =] theorem svdTruncate_s {p q : ℕ} (r : ℕ) (D : Matrix.FullSVD p q)
    (k : Fin (min p q)) :
    (svdTruncate r D).s k = if (k : ℕ) < r then D.s k else 0 := rfl

@[simp, grind =] theorem svdTruncate_V {p q : ℕ} (r : ℕ) (D : Matrix.FullSVD p q) :
    (svdTruncate r D).V = D.V := rfl

/-- The Frobenius metric projection set $\Pi_{\mathcal{R}}(\mathbf{W})$ onto $\mathcal{R}$. -/
def rankConstraintProjSet {p q : ℕ} (r : ℕ) (W : Matrix (Fin p) (Fin q) ℝ) :
    Set (Matrix (Fin p) (Fin q) ℝ) :=
  {Y ∈ rankConstraintSet p q r | ∀ Z ∈ rankConstraintSet p q r,
    Matrix.matrixFrobNorm (Y - W) ≤ Matrix.matrixFrobNorm (Z - W)}

/-- Definitional expansion of `rankConstraintProjSet`. -/
theorem rankConstraintProjSet_def {p q : ℕ} (r : ℕ) (W : Matrix (Fin p) (Fin q) ℝ) :
    rankConstraintProjSet r W = {Y ∈ rankConstraintSet p q r | ∀ Z ∈ rankConstraintSet p q r,
      Matrix.matrixFrobNorm (Y - W) ≤ Matrix.matrixFrobNorm (Z - W)} := rfl

@[simp, grind =] theorem mem_rankConstraintProjSet_iff {p q : ℕ} {r : ℕ}
    {W Y : Matrix (Fin p) (Fin q) ℝ} :
    Y ∈ rankConstraintProjSet r W ↔ Y ∈ rankConstraintSet p q r ∧ ∀ Z ∈ rankConstraintSet p q r,
      Matrix.matrixFrobNorm (Y - W) ≤ Matrix.matrixFrobNorm (Z - W) := Iff.rfl

/-- Normal-cone block matrix $\mathbf{U}_{\Gamma_p^\perp} \mathbf{M}
\mathbf{V}_{\Gamma_q^\perp}^\top$ built from the trailing $p - s$ columns of `D.U`, an arbitrary
block `M : Matrix {i : Fin p // s ≤ (i : ℕ)} {j : Fin q // s ≤ (j : ℕ)} ℝ`, and the trailing
$q - s$ columns of `D.V` (Lemma 2, `\label{def3}`). -/
def svdNormalConeBlock {p q : ℕ} (D : Matrix.FullSVD p q) (s : ℕ)
    (M : Matrix {i : Fin p // s ≤ (i : ℕ)} {j : Fin q // s ≤ (j : ℕ)} ℝ) :
    Matrix (Fin p) (Fin q) ℝ :=
  (D.U.submatrix id Subtype.val) * M * (D.V.submatrix id Subtype.val)ᵀ

/-- Definitional expansion of `svdNormalConeBlock`. -/
theorem svdNormalConeBlock_def {p q : ℕ} (D : Matrix.FullSVD p q) (s : ℕ)
    (M : Matrix {i : Fin p // s ≤ (i : ℕ)} {j : Fin q // s ≤ (j : ℕ)} ℝ) :
    svdNormalConeBlock D s M =
      (D.U.submatrix id Subtype.val) * M * (D.V.submatrix id Subtype.val)ᵀ := rfl

/-- Explicit SVD representation of the regular normal cone $\mathrm{N}_{\mathcal{R}}(\mathbf{W})$
from Lemma 2 (`\label{def3}`): $\{\mathbf{U}_{\Gamma_p^\perp} \mathbf{M}
\mathbf{V}_{\Gamma_q^\perp}^\top\}$ when $\mathrm{rank}(\mathbf{W}) = r$, $\{\mathbf{0}\}$ when
$\mathrm{rank}(\mathbf{W}) < r$, and $\emptyset$ when $\mathrm{rank}(\mathbf{W}) > r$. -/
noncomputable def rankRegularNormalCone {p q : ℕ} (r : ℕ) (D : Matrix.FullSVD p q)
    (W : Matrix (Fin p) (Fin q) ℝ) : Set (Matrix (Fin p) (Fin q) ℝ) := by
  classical
  exact if W.rank = r then
    {G | ∃ M : Matrix {i : Fin p // r ≤ (i : ℕ)} {j : Fin q // r ≤ (j : ℕ)} ℝ,
      G = svdNormalConeBlock D r M}
  else if W.rank < r then {0} else ∅

/-- Definitional expansion of `rankRegularNormalCone`. -/
theorem rankRegularNormalCone_def {p q : ℕ} (r : ℕ) (D : Matrix.FullSVD p q)
    (W : Matrix (Fin p) (Fin q) ℝ) :
    rankRegularNormalCone r D W = (by
      classical
      exact if W.rank = r then
        {G | ∃ M : Matrix {i : Fin p // r ≤ (i : ℕ)} {j : Fin q // r ≤ (j : ℕ)} ℝ,
          G = svdNormalConeBlock D r M}
      else if W.rank < r then {0} else ∅) := rfl

/-- The proximal objective $\gamma \|\mathbf{z}_+\|_0 + \frac{1}{2} \|\mathbf{z} -
\mathbf{x}\|^2$ of the Heaviside loss at $\mathbf{x} \in \mathbb{R}^p$ with parameter $\gamma \in
\mathbb{R}$. -/
noncomputable def heavisideProxObj {p : ℕ} (γ : ℝ) (x z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  γ * heavisideLoss z + (1 / 2) * ‖z - x‖ ^ 2

/-- Definitional expansion of `heavisideProxObj`. -/
theorem heavisideProxObj_def {p : ℕ} (γ : ℝ) (x z : EuclideanSpace ℝ (Fin p)) :
    heavisideProxObj γ x z = γ * heavisideLoss z + (1 / 2) * ‖z - x‖ ^ 2 := rfl

/-- The set-valued proximal mapping $\mathrm{Prox}_{\gamma \|(\cdot)_+\|_0}(\mathbf{x}) =
\arg\min_{\mathbf{z} \in \mathbb{R}^p} \{\gamma \|\mathbf{z}_+\|_0 + \frac{1}{2} \|\mathbf{z} -
\mathbf{x}\|^2\}$. -/
def heavisideProxSet {p : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {z | ∀ w, heavisideProxObj γ x z ≤ heavisideProxObj γ x w}

/-- Definitional expansion of `heavisideProxSet`. -/
theorem heavisideProxSet_def {p : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    heavisideProxSet γ x = {z | ∀ w, heavisideProxObj γ x z ≤ heavisideProxObj γ x w} := rfl

@[simp, grind =] theorem mem_heavisideProxSet_iff {p : ℕ} {γ : ℝ}
    {x z : EuclideanSpace ℝ (Fin p)} :
    z ∈ heavisideProxSet γ x ↔ ∀ w, heavisideProxObj γ x z ≤ heavisideProxObj γ x w := Iff.rfl

/-- Closed-form hard-thresholding selector for $\mathrm{Prox}_{\gamma
\|(\cdot)_+\|_0}(\mathbf{x})$ (Lemma 3): coordinate $i$ is set to $0$ when $0 < x_i \le
\sqrt{2\gamma}$ and kept at $x_i$ otherwise. -/
noncomputable def heavisideProx {p : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) := by
  classical
  exact WithLp.toLp 2 (fun i ↦ if 0 < x i ∧ x i ≤ Real.sqrt (2 * γ) then 0 else x i)

/-- Definitional expansion of `heavisideProx`. -/
theorem heavisideProx_def {p : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    heavisideProx γ x = (by
      classical
      exact WithLp.toLp 2 (fun i ↦ if 0 < x i ∧ x i ≤ Real.sqrt (2 * γ) then 0 else x i)) := rfl

@[simp, grind =] theorem heavisideProx_apply {p : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin p))
    (i : Fin p) :
    heavisideProx γ x i = (by
      classical
      exact if 0 < x i ∧ x i ≤ Real.sqrt (2 * γ) then 0 else x i) := rfl

end OperatorDefs

end Papers.arxiv_2603_00491
