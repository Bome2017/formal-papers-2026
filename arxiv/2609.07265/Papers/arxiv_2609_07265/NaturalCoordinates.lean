module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2609_07265.PartitionsAndMatrices
public import Papers.arxiv_2609_07265.Reparameterisation
public import Papers.arxiv_2609_07265.LinearPrefactor
public import Papers.arxiv_2609_07265.CoordChange

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Natural Coordinates for Mass-Action Networks

Formalization of Section 4.3 (*Natural coordinates*,
and Proposition `\label{prop:natural}`) of Murad Banaji, *"On the computation of fold and cusp
bifurcations in mass action networks via dual equations"* (`arXiv:2609.07265`), under standard
Lean axioms inside `namespace Papers.arxiv_2609_07265`.

## Main declarations
- `augGenInvAndW`, `exists_outerMatrix_identity`, `existsUnique_outerMatrix_identity`,
  `mulVec_injective_augGenInvAndW`, `rank_augGenInvAndW`: left-inverse construction and matrix
  identity $A \widehat{G} + \mathbf{1}_{\mathcal{P}} V + U W = I$.
- `naturalCoordMap`, `naturalCoordInv`, `naturalOuterMatrix`, `naturalInnerODE`: natural
  coordinates $y = \kappa^{\widehat{G}} \circ x$, inverse $x = \kappa^{-\widehat{G}} \circ y$,
  outer transformation matrix $M(\kappa) = D_{\kappa^{\widehat{G}}} \Gamma
  D_{\mathbf{1}_{\mathcal{P}} \kappa^V} \Gamma^*$, and inner ODE
  $\hat{g}(y, \hat{\kappa}) = \Gamma(\hat{\kappa}^U \circ y^A)$.
- `stoichiometricMatrix_mul_diagonal_partMatrix_innerInverse`,
  `naturalOuterMatrix_injOn_stoichiometricSubspace`,
  `isUnit_naturalOuterMatrix_of_isFullRankNetwork`, `naturalCoordMap_mul_massActionMap`,
  `massActionMap_naturalCoordInv`: factorization identity $\Gamma D_{\mathbf{1}_{\mathcal{P}}
  \kappa^V} = \Gamma D_{\mathbf{1}_{\mathcal{P}} \kappa^V} \Gamma^* \Gamma$, nonsingularity of
  $M(\kappa)$, and exact ODE conjugacy.
- `surjective_fderiv_vecMatPow_of_isSolvabilityMatrix`: submersion property of
  $\kappa \mapsto \kappa^W$ on $\mathbb{R}^m_+$.
- `prop_natural_a`, `prop_natural_b_ker_map`, `prop_natural_b_ker_equiv`,
  `prop_natural_b_satisfiesB0`, `prop_natural_c`, `prop_natural_d_fold`, `prop_natural_d_cusp`,
  `prop_natural`: Proposition `\label{prop:natural}` parts (a)–(d).
- `ex363Network`, `ex363Partition`, `ex363W`, `ex363G`, `ex363U`, `ex363GammaStar`,
  `prop_natural_b_literal_ker_eq_counterexample`: concrete Example `\label{Ex363b}` witness
  establishing the exact kernel transport in Proposition `\label{prop:natural}`(b) and refuting
  literal set equality $\ker J^{(g)}(x_0, \kappa_0) = \ker J^{(\hat{g})}(y_0, \hat{\kappa}_0)$.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 4.3 (lines 517–608):
  `\label{secnatural}`, and Example
  `\label{Ex363b}`.

## Formalization Notes
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 4.3, Proposition
  `\label{prop:natural}`(b) (lines 558 and 567): differentiating
  $D_{\kappa_0^{\widehat{G}}} g(x, \kappa_0) = M(\kappa_0) \hat{g}(D_{\kappa_0^{\widehat{G}}} x,
  \kappa_0^W)$ with respect to $x$ at $x_0$ yields
  $D_{\kappa_0^{\widehat{G}}} J^{(g)}(x_0, \kappa_0) = M(\kappa_0) J^{(\hat{g})}(y_0,
  \hat{\kappa}_0) D_{\kappa_0^{\widehat{G}}}$; the proof on line 567 omits the right factor
  $D_{\kappa_0^{\widehat{G}}}$, and line 558 states literal set equality
  $\ker J^{(g)}(x_0, \kappa_0) = \ker J^{(\hat{g})}(y_0, \hat{\kappa}_0)$. Under the natural
  coordinate scaling $y = \kappa_0^{\widehat{G}} \circ x$, the exact relation is
  $\ker J^{(\hat{g})}(y_0, \hat{\kappa}_0) = D_{\kappa_0^{\widehat{G}}}
  (\ker J^{(g)}(x_0, \kappa_0))$ (`prop_natural_b_ker_map`), giving a linear isomorphism
  (`prop_natural_b_ker_equiv`) and equal kernel dimensions (`prop_natural_b_satisfiesB0`).
  Literal set equality fails on Example `\label{Ex363b}` at $x_0 = (1, 1, 1)$ and
  $\kappa_0 = (3, 3, 2, 1, 1, 1)$, where $(2, -1, 1) \in \ker J^{(g)}(x_0, \kappa_0) \setminus
  \ker J^{(\hat{g})}(y_0, \hat{\kappa}_0)$ (`prop_natural_b_literal_ker_eq_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Set Topology
open scoped ContDiff Matrix

private lemma mulVec_diagonal_eq {α m : Type*} [Fintype m] [DecidableEq m]
    [NonUnitalNonAssocSemiring α] (v w : m → α) : Matrix.diagonal v *ᵥ w = v * w :=
  funext (Matrix.mulVec_diagonal v w)

private lemma mulVec_diagonal_eq_zero_iff {n : ℕ} {d : Fin n → ℝ} (hd : d ∈ PosOrthant n)
    (v : Fin n → ℝ) : Matrix.diagonal d *ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩
  have hi : (Matrix.diagonal d *ᵥ v) i = 0 := congrFun h i
  rw [Matrix.mulVec_diagonal] at hi
  exact (mul_eq_zero.mp hi).resolve_left (posOrthant_ne_zero hd i)

private lemma mulVec_diagonal_injective {n : ℕ} {d : Fin n → ℝ} (hd : d ∈ PosOrthant n) :
    Function.Injective (Matrix.diagonal d).mulVec := fun u v huv ↦ by
  rw [← sub_eq_zero, ← mulVec_diagonal_eq_zero_iff hd, Matrix.mulVec_sub, huv, sub_self]

/-! ## Left-Inverse and Matrix Identity -/

section OuterIdentity

variable {n m p dW : ℕ} {κ R : Type*}

/-- Vertical block concatenation $\overline{G} = \begin{pmatrix} G \\ W \end{pmatrix} \in
\mathbb{R}^{(n + p + d_W) \times m}$. -/
def augGenInvAndW (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (W : Matrix (Fin dW) (Fin m) ℝ) :
    Matrix ((Fin n ⊕ Fin p) ⊕ Fin dW) (Fin m) ℝ := Matrix.fromRows G W

/-- Definitional unfolding of `augGenInvAndW`. -/
theorem augGenInvAndW_def (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    (W : Matrix (Fin dW) (Fin m) ℝ) : augGenInvAndW G W = Matrix.fromRows G W := by rfl

@[simp, grind =] theorem augGenInvAndW_apply_inl (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    (W : Matrix (Fin dW) (Fin m) ℝ) (i : Fin n ⊕ Fin p) (j : Fin m) :
    augGenInvAndW G W (Sum.inl i) j = G i j := by rfl

@[simp, grind =] theorem augGenInvAndW_apply_inr (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    (W : Matrix (Fin dW) (Fin m) ℝ) (i : Fin dW) (j : Fin m) :
    augGenInvAndW G W (Sum.inr i) j = W i j := by rfl

/-- Reassembling `topGenInverse G` and `botGenInverse G` recovers `G`. -/
theorem fromRows_topGenInverse_botGenInverse (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) :
    Matrix.fromRows (topGenInverse G) (botGenInverse G) = G := by ext (i | j) k <;> simp

/-- Block product `[A | 1_P] * G = A * Ĝ + 1_P * V`. -/
theorem augSourceMatrix_mul_genInverse (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (P : ReactionPartition m p) (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) :
    augSourceMatrix M P * G =
      exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G := by
  have h : Matrix.fromCols (exponentMatrixReal M) P.partMatrix *
      Matrix.fromRows (topGenInverse G) (botGenInverse G) =
      exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G :=
    Matrix.fromCols_mul_fromRows _ _ _ _
  rwa [← augSourceMatrix_def, fromRows_topGenInverse_botGenInverse] at h

/-- Existence of the outer exponent matrix $U \in \mathbb{R}^{m \times d_W}$ satisfying
`\label{eq:identity}`: $A \widehat{G} + \mathbf{1}_{\mathcal{P}} V + U W = I$. -/
theorem exists_outerMatrix_identity {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    (hW : IsSolvabilityMatrix M P W) (hG : IsAugGenInverse M P G) :
    ∃ U : Matrix (Fin m) (Fin dW) ℝ,
      exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1 := by
  let E : Matrix (Fin m) (Fin m) ℝ := 1 - augSourceMatrix M P * G
  have hEA : E * augSourceMatrix M P = 0 := by
    dsimp only [E]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (augSourceMatrix M P), (isAugGenInverse_iff M P).mp hG, sub_self]
  have hsp : Submodule.span ℝ (Set.range (W : Fin dW → Fin m → ℝ)) =
      LinearMap.ker (augSourceMatrix M P)ᵀ.mulVecLin := ((isSolvabilityMatrix_iff M P).mp hW).2
  have hcol : ∀ i : Fin m, ∃ u : Fin dW → ℝ, ∑ r : Fin dW, u r • W r = Eᵀ.col i := fun i ↦ by
    have hmem : Eᵀ.col i ∈ LinearMap.ker (augSourceMatrix M P)ᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext j
      have hij : ((augSourceMatrix M P)ᵀ * Eᵀ) j i = 0 := by
        rw [← Matrix.transpose_mul, hEA, Matrix.transpose_zero]; rfl
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij
    rw [← hsp] at hmem
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  choose u hu using hcol
  refine ⟨Matrix.of u, ?_⟩
  have hUW : Matrix.of u * W = E := by
    ext i j; simpa [Matrix.mul_apply, Finset.sum_apply, mul_comm] using congrFun (hu i) j
  rw [← augSourceMatrix_mul_genInverse, hUW]
  exact add_sub_cancel _ _

/-- Uniqueness and existence of $U$ in `\label{eq:identity}` (since `W` has linearly independent
rows). -/
theorem existsUnique_outerMatrix_identity {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    (hW : IsSolvabilityMatrix M P W) (hG : IsAugGenInverse M P G) :
    ∃! U : Matrix (Fin m) (Fin dW) ℝ,
      exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1 := by
  obtain ⟨U, hU⟩ := exists_outerMatrix_identity hW hG
  refine ⟨U, hU, fun U' hU' ↦ ?_⟩
  have hdiff : (U' - U) * W = 0 := by
    rw [Matrix.sub_mul, sub_eq_zero, ← add_right_inj (augSourceMatrix M P * G),
      augSourceMatrix_mul_genInverse, hU', hU]
  have hli := Fintype.linearIndependent_iff.mp
    (((isSolvabilityMatrix_iff M P).mp hW).1 : LinearIndependent ℝ (W : Fin dW → Fin m → ℝ))
  ext i k
  have hi : ∑ r : Fin dW, (U' i r - U i r) • W r = 0 := by
    ext j
    have hij : ((U' - U) * W) i j = 0 := by rw [hdiff]; rfl
    simpa [Matrix.mul_apply, Finset.sum_apply] using hij
  exact sub_eq_zero.mp (hli (fun r ↦ U' i r - U i r) hi k)

/-- Rearranged form $I - A \widehat{G} = \mathbf{1}_{\mathcal{P}} V + U W$ of
`\label{eq:identity}`. -/
theorem outerMatrix_identity_sub {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {U : Matrix (Fin m) (Fin dW) ℝ}
    (hId : exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1) :
    1 - exponentMatrixReal M * topGenInverse G = P.partMatrix * botGenInverse G + U * W := by
  rw [← hId, add_assoc, add_sub_cancel_left]

/-- Left-inverse identity $[A \mid \mathbf{1}_{\mathcal{P}} \mid U] \overline{G} = I_m$. -/
theorem fromCols_augSourceMatrix_mul_augGenInvAndW {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {U : Matrix (Fin m) (Fin dW) ℝ}
    (hId : exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1) :
    Matrix.fromCols (augSourceMatrix M P) U * augGenInvAndW G W = 1 := by
  rw [augGenInvAndW_def, Matrix.fromCols_mul_fromRows, augSourceMatrix_mul_genInverse, hId]

/-- $\overline{G} = \begin{pmatrix} G \\ W \end{pmatrix}$ has injective `mulVec`. -/
theorem mulVec_injective_augGenInvAndW {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {U : Matrix (Fin m) (Fin dW) ℝ}
    (hId : exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1) :
    Function.Injective (augGenInvAndW G W).mulVec := fun v₁ v₂ hv ↦ by
  have h1 := congrArg (Matrix.fromCols (augSourceMatrix M P) U).mulVec hv
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
  rwa [fromCols_augSourceMatrix_mul_augGenInvAndW hId, Matrix.one_mulVec, Matrix.one_mulVec] at h1

/-- $\overline{G} = \begin{pmatrix} G \\ W \end{pmatrix}$ has full column rank $m$. -/
theorem rank_augGenInvAndW {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {U : Matrix (Fin m) (Fin dW) ℝ}
    (hId : exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1) :
    (augGenInvAndW G W).rank = m := by
  rw [(augGenInvAndW G W).rank_eq_card_iff_mulVec_injective.mpr
    (mulVec_injective_augGenInvAndW hId), Fintype.card_fin]

end OuterIdentity

/-! ## Natural Coordinate Transformation, $M(\kappa)$, and ODE Conjugacy -/

section NaturalCoordAndODE

variable {n m p dW : ℕ} {κ R : Type*}

/-- Natural coordinate map $y = \kappa^{\widehat{G}} \circ x$ on $\mathbb{R}^n_+$. -/
def naturalCoordMap (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (k : Fin m → ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ := vecMatPow k (topGenInverse G) * x

/-- Definitional unfolding of `naturalCoordMap`. -/
theorem naturalCoordMap_def (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (k : Fin m → ℝ)
    (x : Fin n → ℝ) : naturalCoordMap G k x = vecMatPow k (topGenInverse G) * x := by rfl

@[simp, grind =] theorem naturalCoordMap_apply (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    (k : Fin m → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    naturalCoordMap G k x i = vecMatPow k (topGenInverse G) i * x i := by rfl

/-- Diagonal-matrix form $D_{\kappa^{\widehat{G}}} x$ of `naturalCoordMap`. -/
theorem naturalCoordMap_eq_mulVec (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (k : Fin m → ℝ)
    (x : Fin n → ℝ) :
    naturalCoordMap G k x = Matrix.diagonal (vecMatPow k (topGenInverse G)) *ᵥ x := by
  rw [naturalCoordMap_def, mulVec_diagonal_eq]

/-- `naturalCoordMap G k` maps `PosOrthant n` into `PosOrthant n` when `k ∈ PosOrthant m`. -/
theorem naturalCoordMap_mem_posOrthant (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) {k : Fin m → ℝ}
    (hk : k ∈ PosOrthant m) {x : Fin n → ℝ} (hx : x ∈ PosOrthant n) :
    naturalCoordMap G k x ∈ PosOrthant n :=
  mul_mem_posOrthant (vecMatPow_mem_posOrthant hk _) hx

/-- Inverse natural coordinate map $x = \kappa^{-\widehat{G}} \circ y$ on $\mathbb{R}^n_+$. -/
def naturalCoordInv (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (k : Fin m → ℝ) (y : Fin n → ℝ) :
    Fin n → ℝ := vecMatPow k (-topGenInverse G) * y

/-- Definitional unfolding of `naturalCoordInv`. -/
theorem naturalCoordInv_def (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (k : Fin m → ℝ)
    (y : Fin n → ℝ) : naturalCoordInv G k y = vecMatPow k (-topGenInverse G) * y := by rfl

@[simp, grind =] theorem naturalCoordInv_apply (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    (k : Fin m → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    naturalCoordInv G k y i = vecMatPow k (-topGenInverse G) i * y i := by rfl

/-- Diagonal-matrix form $D_{\kappa^{-\widehat{G}}} y$ of `naturalCoordInv`. -/
theorem naturalCoordInv_eq_mulVec (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (k : Fin m → ℝ)
    (y : Fin n → ℝ) :
    naturalCoordInv G k y = Matrix.diagonal (vecMatPow k (-topGenInverse G)) *ᵥ y := by
  rw [naturalCoordInv_def, mulVec_diagonal_eq]

/-- `naturalCoordInv G k` maps `PosOrthant n` into `PosOrthant n` when `k ∈ PosOrthant m`. -/
theorem naturalCoordInv_mem_posOrthant (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) {k : Fin m → ℝ}
    (hk : k ∈ PosOrthant m) {y : Fin n → ℝ} (hy : y ∈ PosOrthant n) :
    naturalCoordInv G k y ∈ PosOrthant n :=
  mul_mem_posOrthant (vecMatPow_mem_posOrthant hk _) hy

/-- Left-inverse identity `naturalCoordInv G k (naturalCoordMap G k x) = x` for
`k ∈ PosOrthant m`. -/
@[simp] theorem naturalCoordInv_naturalCoordMap (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    {k : Fin m → ℝ} (hk : k ∈ PosOrthant m) (x : Fin n → ℝ) :
    naturalCoordInv G k (naturalCoordMap G k x) = x := by
  rw [naturalCoordInv_def, naturalCoordMap_def, ← mul_assoc, ← vecMatPow_add hk, neg_add_cancel,
    vecMatPow_zero, one_mul]

/-- Right-inverse identity `naturalCoordMap G k (naturalCoordInv G k y) = y` for
`k ∈ PosOrthant m`. -/
@[simp] theorem naturalCoordMap_naturalCoordInv (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    {k : Fin m → ℝ} (hk : k ∈ PosOrthant m) (y : Fin n → ℝ) :
    naturalCoordMap G k (naturalCoordInv G k y) = y := by
  rw [naturalCoordMap_def, naturalCoordInv_def, ← mul_assoc, ← vecMatPow_add hk, add_neg_cancel,
    vecMatPow_zero, one_mul]

/-- Outer parameter-dependent matrix $M(\kappa) := D_{\kappa^{\widehat{G}}} \Gamma
D_{\mathbf{1}_{\mathcal{P}} \kappa^V} \Gamma^* \in \mathbb{R}^{n \times n}$. -/
def naturalOuterMatrix (M : MassActionNetwork (Fin n) κ (Fin m) R) (P : ReactionPartition m p)
    (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (Γstar : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (vecMatPow k (topGenInverse G)) * M.stoichiometricMatrixRing ℝ *
    Matrix.diagonal (P.partMatrix *ᵥ vecMatPow k (botGenInverse G)) * Γstar

/-- Definitional unfolding of `naturalOuterMatrix`. -/
theorem naturalOuterMatrix_def (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (P : ReactionPartition m p) (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    (Γstar : Matrix (Fin m) (Fin n) ℝ) (k : Fin m → ℝ) :
    naturalOuterMatrix M P G Γstar k =
      Matrix.diagonal (vecMatPow k (topGenInverse G)) * M.stoichiometricMatrixRing ℝ *
        Matrix.diagonal (P.partMatrix *ᵥ vecMatPow k (botGenInverse G)) * Γstar := by rfl

/-- Reduced inner ODE vector field $\hat{g}(y, \hat{\kappa}) := \Gamma(\hat{\kappa}^U \circ y^A)$
on `(Fin n → ℝ) × (Fin dW → ℝ)`. -/
def naturalInnerODE (M : MassActionNetwork (Fin n) κ (Fin m) R) (U : Matrix (Fin m) (Fin dW) ℝ)
    (p : (Fin n → ℝ) × (Fin dW → ℝ)) : Fin n → ℝ :=
  M.stoichiometricMatrixRing ℝ *ᵥ (vecMatPow p.2 U * vecMatPow p.1 (exponentMatrixReal M))

/-- Definitional unfolding of `naturalInnerODE`. -/
theorem naturalInnerODE_def (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (U : Matrix (Fin m) (Fin dW) ℝ) (p : (Fin n → ℝ) × (Fin dW → ℝ)) :
    naturalInnerODE M U p =
      M.stoichiometricMatrixRing ℝ *ᵥ
        (vecMatPow p.2 U * vecMatPow p.1 (exponentMatrixReal M)) := by rfl

@[simp, grind =] theorem naturalInnerODE_apply (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (U : Matrix (Fin m) (Fin dW) ℝ) (y : Fin n → ℝ) (kHat : Fin dW → ℝ) (i : Fin n) :
    naturalInnerODE M U (y, kHat) i =
      (M.stoichiometricMatrixRing ℝ *ᵥ
        (vecMatPow kHat U * vecMatPow y (exponentMatrixReal M))) i := by rfl

/-- Identification of `naturalInnerODE M U (y, kHat)` with `ODE.powerLawDrift`. -/
theorem naturalInnerODE_eq_powerLawDrift (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (U : Matrix (Fin m) (Fin dW) ℝ) (y : Fin n → ℝ) (kHat : Fin dW → ℝ) :
    naturalInnerODE M U (y, kHat) =
      powerLawDrift (M.stoichiometricMatrixRing ℝ)
        (exponentMatrixReal M) (vecMatPow kHat U) y := by
  ext i; simp [powerLawDrift_apply, powerLawRate_def, vecMatPow_apply, Matrix.mulVec, dotProduct]

/-- Identification of `naturalInnerODE M U (y, kHat)` with `massActionMap` at rate
`vecMatPow kHat U`. -/
theorem naturalInnerODE_eq_massActionMap_withRate (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (U : Matrix (Fin m) (Fin dW) ℝ) (y : Fin n → ℝ) (kHat : Fin dW → ℝ) :
    naturalInnerODE M U (y, kHat) =
      massActionMap (M.withRate (vecMatPow kHat U)) (y, vecMatPow kHat U) := by
  rw [massActionMap_withRate, massActionMap_eq_mulVec]; rfl

/-- Matrix-exponentiation identity $t^{\mathbf{1}_{\mathcal{P}}} = \mathbf{1}_{\mathcal{P}} t$. -/
theorem vecMatPow_partMatrix (P : ReactionPartition m p) (t : Fin p → ℝ) :
    vecMatPow t P.partMatrix = P.partMatrix *ᵥ t := by
  ext j
  rw [vecMatPow_apply, powerLawMonomial_def, P.partMatrix_mulVec_apply,
    Finset.prod_eq_single (P.blockOf j)]
  · simp [P.mem_blocks_blockOf j, Real.rpow_one]
  · intro i _ hi; simp [P.mem_blocks_iff_blockOf_eq, hi.symm]
  · intro hj; exact absurd (Finset.mem_univ _) hj

/-- Factorization identity $\Gamma D_{\mathbf{1}_{\mathcal{P}} t} =
\Gamma D_{\mathbf{1}_{\mathcal{P}} t} \Gamma^* \Gamma$ when $\ker \Gamma$ factors over
$\mathcal{P}$ and $\Gamma \Gamma^* \Gamma = \Gamma$. -/
theorem stoichiometricMatrix_mul_diagonal_partMatrix_innerInverse
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    {Γstar : Matrix (Fin m) (Fin n) ℝ} (hfac : NetworkFactorsOver M P)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar) (t : Fin p → ℝ) :
    M.stoichiometricMatrixRing ℝ * Matrix.diagonal (P.partMatrix *ᵥ t) =
      M.stoichiometricMatrixRing ℝ * Matrix.diagonal (P.partMatrix *ᵥ t) * Γstar *
        M.stoichiometricMatrixRing ℝ := by
  let Γ := M.stoichiometricMatrixRing ℝ
  let Dt := Matrix.diagonal (P.partMatrix *ᵥ t)
  change Γ * Dt = Γ * Dt * Γstar * Γ
  ext i j
  have hcol : (Γ * Dt * Γstar * Γ) *ᵥ Pi.single j 1 - (Γ * Dt) *ᵥ Pi.single j 1 = 0 := by
    let z : Fin m → ℝ := Pi.single j 1
    have hker : Γ *ᵥ ((Γstar * Γ) *ᵥ z - z) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hΓ.mul_mul_eq_self,
        sub_self]
    have hfac_z := hfac.mulVec_partMatrix_mul_eq_zero t hker
    have heq : (P.partMatrix *ᵥ t) * ((Γstar * Γ) *ᵥ z - z) =
        Dt *ᵥ ((Γstar * Γ) *ᵥ z) - Dt *ᵥ z := by
      rw [← mulVec_diagonal_eq, Matrix.mulVec_sub]
    rw [heq, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hfac_z
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, Γ, z] at hfac_z ⊢
    exact hfac_z
  have hij := congrFun hcol i
  rw [Pi.zero_apply, Pi.sub_apply, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
    sub_eq_zero] at hij
  exact hij.symm

/-- Kernel characterization on $\mathrm{im}\,\Gamma$: for `k ∈ PosOrthant m`,
$M(\kappa)(\Gamma v) = 0 \iff \Gamma v = 0$. -/
theorem naturalOuterMatrix_mulVec_stoichiometric_eq_zero_iff
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfac : NetworkFactorsOver M P)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {k : Fin m → ℝ} (hk : k ∈ PosOrthant m) (v : Fin m → ℝ) :
    naturalOuterMatrix M P G Γstar k *ᵥ (M.stoichiometricMatrixRing ℝ *ᵥ v) = 0 ↔
      M.stoichiometricMatrixRing ℝ *ᵥ v = 0 := by
  simp only [naturalOuterMatrix_def, Matrix.mul_assoc]
  rw [← Matrix.mulVec_mulVec, mulVec_diagonal_eq_zero_iff (vecMatPow_mem_posOrthant hk _),
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulVec_diagonal_eq,
    hfac.mulVec_partMatrix_mul_eq_zero_iff _ (vecMatPow_mem_posOrthant hk _),
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hΓ.mul_mul_eq_self]

/-- Nonsingularity of $M(\kappa)$ on
$\mathrm{im}\,\Gamma = M.\mathrm{stoichiometricSubspace}\,\mathbb{R}$. -/
theorem naturalOuterMatrix_injOn_stoichiometricSubspace
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfac : NetworkFactorsOver M P)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {k : Fin m → ℝ} (hk : k ∈ PosOrthant m) :
    ∀ w ∈ M.stoichiometricSubspace ℝ, naturalOuterMatrix M P G Γstar k *ᵥ w = 0 → w = 0 := by
  intro w hw h0
  rw [M.stoichiometricSubspace_eq_range_mulVecLin] at hw
  obtain ⟨v, rfl⟩ := hw
  exact (naturalOuterMatrix_mulVec_stoichiometric_eq_zero_iff hfac hΓ hk v).mp h0

/-- For a full-rank network, any inner inverse $\Gamma^*$ of $\Gamma$ satisfies
$\Gamma \Gamma^* = I_n$. -/
theorem stoichiometricMatrix_mul_innerInverse_eq_one_of_isFullRankNetwork
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfull : IsFullRankNetwork M)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar) :
    M.stoichiometricMatrixRing ℝ * Γstar = 1 := by
  have htop : LinearMap.range (M.stoichiometricMatrixRing ℝ).mulVecLin = ⊤ := by
    rw [← M.stoichiometricSubspace_eq_range_mulVecLin]
    exact (isFullRankNetwork_iff_stoichiometricSubspace_eq_top M).mp hfull
  ext i j
  have hcol : Pi.single j (1 : ℝ) ∈ LinearMap.range (M.stoichiometricMatrixRing ℝ).mulVecLin := by
    rw [htop]; trivial
  obtain ⟨v, hv⟩ := hcol
  have hmul : (M.stoichiometricMatrixRing ℝ * Γstar) *ᵥ Pi.single j 1 = Pi.single j 1 := by
    rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hΓ.mul_mul_eq_self]
  have hij := congrFun hmul i
  simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using hij

/-- When `M` has full rank, $M(\kappa)$ has injective `mulVec` for all `k ∈ PosOrthant m`. -/
theorem mulVec_injective_naturalOuterMatrix_of_isFullRankNetwork
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {k : Fin m → ℝ} (hk : k ∈ PosOrthant m) :
    Function.Injective (naturalOuterMatrix M P G Γstar k).mulVec := by
  have htop := (isFullRankNetwork_iff_stoichiometricSubspace_eq_top M).mp hfull
  intro u v huv
  rw [← sub_eq_zero]
  refine naturalOuterMatrix_injOn_stoichiometricSubspace (G := G) hfac hΓ hk (u - v)
    (by rw [htop]; trivial) ?_
  rw [Matrix.mulVec_sub, huv, sub_self]

/-- When `M` has full rank, $M(\kappa)$ is an invertible matrix (`IsUnit`) for all
`k ∈ PosOrthant m`. -/
theorem isUnit_naturalOuterMatrix_of_isFullRankNetwork
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {k : Fin m → ℝ} (hk : k ∈ PosOrthant m) :
    IsUnit (naturalOuterMatrix M P G Γstar k) :=
  Matrix.mulVec_injective_iff_isUnit.mp
    (mulVec_injective_naturalOuterMatrix_of_isFullRankNetwork hfull hfac hΓ hk)

/-- When `M` has full rank, $\det M(\kappa) \ne 0$ for all `k ∈ PosOrthant m`. -/
theorem det_naturalOuterMatrix_ne_zero_of_isFullRankNetwork
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {k : Fin m → ℝ} (hk : k ∈ PosOrthant m) :
    (naturalOuterMatrix M P G Γstar k).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_naturalOuterMatrix_of_isFullRankNetwork hfull hfac hΓ hk)).ne_zero

/-- Continuous linear equivalence induced by $M(\kappa)$ on $\mathbb{R}^n$ when `M` has full
rank. -/
def naturalOuterEquiv {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {k : Fin m → ℝ} (hk : k ∈ PosOrthant m) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  have hu := isUnit_naturalOuterMatrix_of_isFullRankNetwork hfull hfac hΓ hk
  have hdet : IsUnit (naturalOuterMatrix M P G Γstar k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  { toFun := (naturalOuterMatrix M P G Γstar k).mulVec
    invFun := (naturalOuterMatrix M P G Γstar k)⁻¹.mulVec
    left_inv := fun v ↦ by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    right_inv := fun v ↦ by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    map_add' := Matrix.mulVec_add _
    map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul]
    continuous_toFun :=
      (naturalOuterMatrix M P G Γstar k).mulVecLin.toContinuousLinearMap.continuous
    continuous_invFun :=
      (naturalOuterMatrix M P G Γstar k)⁻¹.mulVecLin.toContinuousLinearMap.continuous }

@[simp] theorem naturalOuterEquiv_toContinuousLinearMap
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {k : Fin m → ℝ} (hk : k ∈ PosOrthant m) :
    (naturalOuterEquiv G hfull hfac hΓ hk).toContinuousLinearMap =
      (naturalOuterMatrix M P G Γstar k).mulVecLin.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- Exact ODE conjugacy identity (lines 532–539): for $x \in \mathbb{R}^n_+$,
$\kappa \in \mathbb{R}^m_+$, and $y = \kappa^{\widehat{G}} \circ x$,
$\kappa^{\widehat{G}} \circ g(x, \kappa) = M(\kappa)\,\hat{g}(y, \kappa^W)$. -/
theorem naturalCoordMap_mul_massActionMap {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {U : Matrix (Fin m) (Fin dW) ℝ}
    {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfac : NetworkFactorsOver M P)
    (hId : exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {x : Fin n → ℝ} (hx : x ∈ PosOrthant n) {k : Fin m → ℝ} (hk : k ∈ PosOrthant m) :
    vecMatPow k (topGenInverse G) * massActionMap M (x, k) =
      naturalOuterMatrix M P G Γstar k *ᵥ
        naturalInnerODE M U (naturalCoordMap G k x, vecMatPow k W) := by
  let A := exponentMatrixReal M
  let Ghat := topGenInverse G
  let V := botGenInverse G
  let y := naturalCoordMap G k x
  have hyA : vecMatPow y A = vecMatPow k (A * Ghat) * vecMatPow x A := by
    dsimp only [y]
    rw [naturalCoordMap_def, vecMatPow_mul_vec (vecMatPow_mem_posOrthant hk Ghat) hx A,
      vecMatPow_vecMatPow hk Ghat A]
  have hflux : k * vecMatPow x A =
      (P.partMatrix *ᵥ vecMatPow k V) * (vecMatPow (vecMatPow k W) U * vecMatPow y A) := by
    have hk1 : k = vecMatPow k 1 := (vecMatPow_one k).symm
    have hpow : vecMatPow k 1 = (P.partMatrix *ᵥ vecMatPow k V) *
        vecMatPow (vecMatPow k W) U * vecMatPow k (A * Ghat) := by
      rw [← hId, add_assoc, vecMatPow_add hk, vecMatPow_add hk,
        ← vecMatPow_vecMatPow hk V P.partMatrix, vecMatPow_partMatrix,
        ← vecMatPow_vecMatPow hk W U]
      ring
    calc k * vecMatPow x A
        = vecMatPow k 1 * vecMatPow x A := by rw [← hk1]
      _ = ((P.partMatrix *ᵥ vecMatPow k V) * vecMatPow (vecMatPow k W) U *
            vecMatPow k (A * Ghat)) * vecMatPow x A := by rw [hpow]
      _ = (P.partMatrix *ᵥ vecMatPow k V) *
            (vecMatPow (vecMatPow k W) U * (vecMatPow k (A * Ghat) * vecMatPow x A)) := by ring
      _ = (P.partMatrix *ᵥ vecMatPow k V) * (vecMatPow (vecMatPow k W) U * vecMatPow y A) := by
            rw [← hyA]
  rw [massActionMap_eq_mulVec, ← mulVec_diagonal_eq, hflux, ← mulVec_diagonal_eq,
    Matrix.mulVec_mulVec (M := M.stoichiometricMatrixRing ℝ),
    stoichiometricMatrix_mul_diagonal_partMatrix_innerInverse hfac hΓ,
    naturalOuterMatrix_def, naturalInnerODE_def]
  simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  dsimp only [A, V, y]

/-- Inverse-coordinate ODE conjugacy: for $y \in \mathbb{R}^n_+$ and $\kappa \in \mathbb{R}^m_+$,
$g(\kappa^{-\widehat{G}} \circ y, \kappa) = D_{\kappa^{\widehat{G}}}^{-1} M(\kappa)\,
\hat{g}(y, \kappa^W)$. -/
theorem massActionMap_naturalCoordInv {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {U : Matrix (Fin m) (Fin dW) ℝ}
    {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfac : NetworkFactorsOver M P)
    (hId : exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {y : Fin n → ℝ} (hy : y ∈ PosOrthant n) {k : Fin m → ℝ} (hk : k ∈ PosOrthant m) :
    massActionMap M (naturalCoordInv G k y, k) =
      (Matrix.diagonal (vecMatPow k (topGenInverse G)))⁻¹ *ᵥ
        (naturalOuterMatrix M P G Γstar k *ᵥ naturalInnerODE M U (y, vecMatPow k W)) := by
  have hx := naturalCoordInv_mem_posOrthant G hk hy
  have hconj := naturalCoordMap_mul_massActionMap hfac hId hΓ hx hk
  rw [naturalCoordMap_naturalCoordInv G hk y, ← mulVec_diagonal_eq] at hconj
  have hdet : IsUnit (Matrix.diagonal (vecMatPow k (topGenInverse G))).det := by
    rw [Matrix.det_diagonal, IsUnit.prod_univ_iff]
    exact fun i ↦ isUnit_iff_ne_zero.mpr (vecMatPow_ne_zero hk _ i)
  rw [← hconj, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

end NaturalCoordAndODE

/-! ## Submersion of $\kappa \mapsto \kappa^W$ and Smoothness -/

section SubmersionAndSmoothness

variable {n m p dW : ℕ} {κ R : Type*}

/-- Every solvability matrix `W` has surjective `mulVec`. -/
theorem IsSolvabilityMatrix.mulVec_surjective {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} {W : Matrix (Fin dW) (Fin m) ℝ}
    (hW : IsSolvabilityMatrix M P W) : Function.Surjective W.mulVec := by
  rw [← Matrix.coe_mulVecLin, ← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq
    (hW.rank_eq.trans (Module.finrank_fin_fun ℝ).symm)

/-- Submersion of $\kappa \mapsto \kappa^W$: for any solvability matrix `W` and
$\kappa_0 \in \mathbb{R}^m_+$, the Fréchet derivative of $\kappa \mapsto \kappa^W$ at $\kappa_0$
is surjective. -/
theorem surjective_fderiv_vecMatPow_of_isSolvabilityMatrix
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    {W : Matrix (Fin dW) (Fin m) ℝ} (hW : IsSolvabilityMatrix M P W)
    {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    Function.Surjective (fderiv ℝ (fun k ↦ vecMatPow k W) k₀) := by
  intro w
  let w' : Fin dW → ℝ := w / vecMatPow k₀ W
  obtain ⟨u, hu⟩ := hW.mulVec_surjective w'
  refine ⟨k₀ * u, ?_⟩
  rw [fderiv_vecMatPow W hk₀ (k₀ * u)]
  have hdiv : (k₀ * u) / k₀ = u := by
    ext j; simp [mul_div_cancel_left₀ _ (posOrthant_ne_zero hk₀ j)]
  rw [hdiv, hu]
  ext r
  simp only [w', Pi.mul_apply, Pi.div_apply, mul_div_cancel₀ _ (vecMatPow_ne_zero hk₀ W r)]

/-- Joint smoothness (`C^∞`) of `naturalInnerODE M U` on `PosOrthant n × PosOrthant dW`. -/
theorem contDiffAt_naturalInnerODE (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (U : Matrix (Fin m) (Fin dW) ℝ) {y₀ : Fin n → ℝ} (hy₀ : y₀ ∈ PosOrthant n)
    {kHat₀ : Fin dW → ℝ} (hkHat₀ : kHat₀ ∈ PosOrthant dW) :
    ContDiffAt ℝ (⊤ : ℕ∞) (naturalInnerODE M U) (y₀, kHat₀) := by
  rw [contDiffAt_pi]
  intro i
  have hfun : (fun p : (Fin n → ℝ) × (Fin dW → ℝ) ↦ naturalInnerODE M U p i) =
      fun p ↦ ∑ j : Fin m, M.stoichiometricMatrixRing ℝ i j *
        (powerLawMonomial (U j) p.2 * powerLawMonomial (exponentMatrixReal M j) p.1) := by
    ext p
    rw [naturalInnerODE_def, Matrix.mulVec, dotProduct]
    simp only [Pi.mul_apply, vecMatPow_apply]
  rw [hfun]
  refine ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (ContDiffAt.mul ?_ ?_)
  · exact ContDiffAt.comp (g := powerLawMonomial (U j)) (f := Prod.snd) (y₀, kHat₀)
      (contDiffAt_powerLawMonomial (U j) (mem_posOrthant_iff.mp hkHat₀)) contDiffAt_snd
  · exact ContDiffAt.comp (g := powerLawMonomial (exponentMatrixReal M j)) (f := Prod.fst)
      (y₀, kHat₀) (contDiffAt_powerLawMonomial (exponentMatrixReal M j)
        (mem_posOrthant_iff.mp hy₀)) contDiffAt_fst

/-- Smoothness (`C^∞`) of `k ↦ (naturalOuterMatrix M P G Γstar k).mulVecLin.toContinuousLinearMap`
at `k₀ ∈ PosOrthant m`. -/
theorem contDiffAt_naturalOuterMatrix (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (P : ReactionPartition m p) (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    (Γstar : Matrix (Fin m) (Fin n) ℝ) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun k : Fin m → ℝ ↦ (naturalOuterMatrix M P G Γstar k).mulVecLin.toContinuousLinearMap)
      k₀ := by
  let Eij : Fin n → Fin n → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := fun i j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).smulRight (Pi.single i (1 : ℝ))
  have hdecomp : (fun k : Fin m → ℝ ↦
        (naturalOuterMatrix M P G Γstar k).mulVecLin.toContinuousLinearMap) =
      fun k ↦ ∑ i : Fin n, ∑ j : Fin n, naturalOuterMatrix M P G Γstar k i j • Eij i j := by
    ext k v r
    change (naturalOuterMatrix M P G Γstar k *ᵥ v) r =
      (∑ i : Fin n, ∑ j : Fin n, naturalOuterMatrix M P G Γstar k i j • Eij i j) v r
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Eij, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single r]
    · simp [mul_comm]
    · intro i _ hir; simp [hir.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [hdecomp]
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_
  refine ContDiffAt.smul (f := fun k ↦ naturalOuterMatrix M P G Γstar k i j)
    (g := fun _ ↦ Eij i j) ?_ contDiffAt_const
  let Γ := M.stoichiometricMatrixRing ℝ
  have hentry : (fun k : Fin m → ℝ ↦ naturalOuterMatrix M P G Γstar k i j) =
      fun k ↦ powerLawMonomial (topGenInverse G i) k * (∑ l : Fin m, Γ i l *
        (powerLawMonomial (botGenInverse G (P.blockOf l)) k * Γstar l j)) := by
    ext k
    rw [naturalOuterMatrix_def, Matrix.mul_apply]
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, vecMatPow_apply,
      P.partMatrix_mulVec_apply, Γ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hentry]
  exact (contDiffAt_powerLawMonomial (topGenInverse G i) (mem_posOrthant_iff.mp hk₀)).mul
    (ContDiffAt.sum fun l _ ↦ contDiffAt_const.mul
      ((contDiffAt_powerLawMonomial (botGenInverse G (P.blockOf l))
        (mem_posOrthant_iff.mp hk₀)).mul contDiffAt_const))

end SubmersionAndSmoothness

/-! ## Proposition `\label{prop:natural}`: Consequences for Full-Rank Networks -/

section PropNatural

variable {n m p dW : ℕ} {κ R : Type*}

/-- Closed-form state Jacobian of `naturalInnerODE M U` at `(y₀, kHat₀)` for
`y₀ ∈ PosOrthant n`. -/
theorem stateJac_naturalInnerODE (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (U : Matrix (Fin m) (Fin dW) ℝ) {y₀ : Fin n → ℝ} (hy₀ : y₀ ∈ PosOrthant n)
    (kHat₀ : Fin dW → ℝ) (dy : Fin n → ℝ) :
    stateJac (naturalInnerODE M U) (y₀, kHat₀) dy =
      M.stoichiometricMatrixRing ℝ *ᵥ
        ((vecMatPow kHat₀ U * vecMatPow y₀ (exponentMatrixReal M)) *
          (exponentMatrixReal M *ᵥ (dy / y₀))) := by
  have hfun : (fun y ↦ naturalInnerODE M U (y, kHat₀)) =
      fun y ↦ massActionMap M (y, vecMatPow kHat₀ U) :=
    funext fun y ↦ by rw [naturalInnerODE_eq_massActionMap_withRate, massActionMap_withRate]
  rw [stateJac_apply, hfun, ← stateJac_apply (p₀ := (y₀, vecMatPow kHat₀ U)),
    stateJac_massActionMap _ hy₀]

/-- **Proposition `\label{prop:natural}`(a)**: for a full-rank network,
$g(x_0, \kappa_0) = 0 \iff \hat{g}(y_0, \hat{\kappa}_0) = 0$. -/
theorem prop_natural_a {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin dW) ℝ} {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P)
    (hId : exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    massActionMap M (x₀, k₀) = 0 ↔
      naturalInnerODE M U (naturalCoordMap G k₀ x₀, vecMatPow k₀ W) = 0 := by
  have hconj := naturalCoordMap_mul_massActionMap hfac hId hΓ hx₀ hk₀
  rw [← mulVec_diagonal_eq] at hconj
  have hinj :=
    mulVec_injective_naturalOuterMatrix_of_isFullRankNetwork (G := G) hfull hfac hΓ hk₀
  rw [← mulVec_diagonal_eq_zero_iff (vecMatPow_mem_posOrthant hk₀ (topGenInverse G)), hconj]
  exact ⟨fun h ↦ hinj (h.trans (Matrix.mulVec_zero _).symm),
    fun h ↦ by rw [h, Matrix.mulVec_zero]⟩

/-- Exact state-Jacobian conjugacy at `(x₀, k₀) ∈ PosOrthant n × PosOrthant m`:
$D_{\kappa_0^{\widehat{G}}} J^{(g)}(x_0, \kappa_0) =
M(\kappa_0) J^{(\hat{g})}(y_0, \hat{\kappa}_0) D_{\kappa_0^{\widehat{G}}}$. -/
theorem stateJac_massActionMap_conj_naturalInnerODE
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin dW) ℝ} {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfac : NetworkFactorsOver M P)
    (hId : exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    (Matrix.diagonal (vecMatPow k₀ (topGenInverse G))).mulVecLin.toContinuousLinearMap.comp
        (stateJac (massActionMap M) (x₀, k₀)) =
      (naturalOuterMatrix M P G Γstar k₀).mulVecLin.toContinuousLinearMap.comp
        ((stateJac (naturalInnerODE M U) (naturalCoordMap G k₀ x₀, vecMatPow k₀ W)).comp
          (Matrix.diagonal
            (vecMatPow k₀ (topGenInverse G))).mulVecLin.toContinuousLinearMap) := by
  let D₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (Matrix.diagonal (vecMatPow k₀ (topGenInverse G))).mulVecLin.toContinuousLinearMap
  let M₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (naturalOuterMatrix M P G Γstar k₀).mulVecLin.toContinuousLinearMap
  let y₀ := naturalCoordMap G k₀ x₀
  let kHat₀ := vecMatPow k₀ W
  have hev : (fun x ↦ D₀ (massActionMap M (x, k₀))) =ᶠ[𝓝 x₀]
      fun x ↦ M₀ (naturalInnerODE M U (D₀ x, kHat₀)) := by
    filter_upwards [(isOpen_posOrthant n).mem_nhds hx₀] with x hx
    have hconj := naturalCoordMap_mul_massActionMap hfac hId hΓ hx hk₀
    rw [← mulVec_diagonal_eq] at hconj
    dsimp only [D₀, M₀, kHat₀]
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    rwa [← naturalCoordMap_eq_mulVec G k₀ x]
  have hg_diff : DifferentiableAt ℝ (fun x ↦ massActionMap M (x, k₀)) x₀ :=
    ((contDiff_massActionMap M).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) x₀
  have hghat_diff : DifferentiableAt ℝ (fun y ↦ naturalInnerODE M U (y, kHat₀)) y₀ :=
    ((contDiffAt_naturalInnerODE M U
      (naturalCoordMap_mem_posOrthant G hk₀ hx₀) (vecMatPow_mem_posOrthant hk₀ W)).comp y₀
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hlhs : HasFDerivAt (fun x ↦ D₀ (massActionMap M (x, k₀)))
      (D₀.comp (stateJac (massActionMap M) (x₀, k₀))) x₀ := by
    rw [stateJac_def]; exact D₀.hasFDerivAt.comp x₀ hg_diff.hasFDerivAt
  have hrhs : HasFDerivAt (fun x ↦ M₀ (naturalInnerODE M U (D₀ x, kHat₀)))
      (M₀.comp ((stateJac (naturalInnerODE M U) (y₀, kHat₀)).comp D₀)) x₀ := by
    have hD₀x₀ : D₀ x₀ = y₀ := (naturalCoordMap_eq_mulVec G k₀ x₀).symm
    have h1 : HasFDerivAt (fun y ↦ naturalInnerODE M U (y, kHat₀))
        (stateJac (naturalInnerODE M U) (y₀, kHat₀)) (D₀ x₀) := by
      rw [hD₀x₀, stateJac_def]; exact hghat_diff.hasFDerivAt
    exact M₀.hasFDerivAt.comp x₀ (h1.comp x₀ D₀.hasFDerivAt)
  exact hlhs.fderiv.symm.trans (hev.fderiv_eq.trans hrhs.fderiv)

/-- **Proposition `\label{prop:natural}`(b)** (sharp kernel transport):
$\ker J^{(\hat{g})}(y_0, \hat{\kappa}_0) =
D_{\kappa_0^{\widehat{G}}}(\ker J^{(g)}(x_0, \kappa_0))$. -/
theorem prop_natural_b_ker_map
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin dW) ℝ} {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P)
    (hId : exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    LinearMap.ker
        (stateJac (naturalInnerODE M U) (naturalCoordMap G k₀ x₀, vecMatPow k₀ W)).toLinearMap =
      (LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap).map
        (Matrix.diagonal (vecMatPow k₀ (topGenInverse G))).mulVecLin := by
  have hconj := stateJac_massActionMap_conj_naturalInnerODE hfac hId hΓ hx₀ hk₀
  have hDinj := mulVec_diagonal_injective (vecMatPow_mem_posOrthant hk₀ (topGenInverse G))
  have hMinj :=
    mulVec_injective_naturalOuterMatrix_of_isFullRankNetwork (G := G) hfull hfac hΓ hk₀
  ext z
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_map,
    Matrix.mulVecLin_apply]
  constructor
  · intro hz
    let q : Fin n → ℝ := naturalCoordInv G k₀ z
    have hDq : Matrix.diagonal (vecMatPow k₀ (topGenInverse G)) *ᵥ q = z := by
      rw [← naturalCoordMap_eq_mulVec]; exact naturalCoordMap_naturalCoordInv G hk₀ z
    refine ⟨q, ?_, hDq⟩
    apply hDinj
    have h0 := DFunLike.congr_fun hconj q
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, hDq, hz, map_zero] at h0
    rwa [Matrix.mulVec_zero]
  · rintro ⟨q, hq, rfl⟩
    have h0 := DFunLike.congr_fun hconj q
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, hq, map_zero] at h0
    apply hMinj
    rw [Matrix.mulVec_zero]; exact h0.symm

/-- **Proposition `\label{prop:natural}`(b)** (linear isomorphism of kernels):
$\ker J^{(g)}(x_0, \kappa_0) \simeq_{\mathbb{R}} \ker J^{(\hat{g})}(y_0, \hat{\kappa}_0)$. -/
def prop_natural_b_ker_equiv
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin dW) ℝ} {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P)
    (hId : exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap ≃ₗ[ℝ]
      LinearMap.ker
        (stateJac (naturalInnerODE M U) (naturalCoordMap G k₀ x₀, vecMatPow k₀ W)).toLinearMap :=
  (Submodule.equivMapOfInjective
    (Matrix.diagonal (vecMatPow k₀ (topGenInverse G))).mulVecLin
    (mulVec_diagonal_injective (vecMatPow_mem_posOrthant hk₀ (topGenInverse G)))
    (LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap)).trans
    (LinearEquiv.ofEq _ _ (prop_natural_b_ker_map hfull hfac hId hΓ hx₀ hk₀).symm)

/-- **Proposition `\label{prop:natural}`(b)** (Condition B0 equivalence):
$\dim \ker J^{(g)}(x_0, \kappa_0) = 1 \iff \dim \ker J^{(\hat{g})}(y_0, \hat{\kappa}_0) = 1$. -/
theorem prop_natural_b_satisfiesB0
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin dW) ℝ} {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P)
    (hId : exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    SatisfiesB0 (massActionMap M) (x₀, k₀) ↔
      SatisfiesB0 (naturalInnerODE M U) (naturalCoordMap G k₀ x₀, vecMatPow k₀ W) := by
  rw [satisfiesB0_iff, satisfiesB0_iff,
    (prop_natural_b_ker_equiv hfull hfac hId hΓ hx₀ hk₀).finrank_eq]

/-- Under Condition B0 on a finite-dimensional space, failure of Condition B2 implies failure of
Condition B5 (since shifting $h \in J^{-1}(\mathcal{D}f)$ by $c q$ spans the $1$-dimensional
cokernel of $J$ via $B(q, q)$). -/
theorem not_satisfiesB5_of_not_satisfiesB2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} {f : E × (Fin d → ℝ) → E} {p₀ : E × (Fin d → ℝ)}
    (hB0 : SatisfiesB0 f p₀) (hnotB2 : ¬ SatisfiesB2 f p₀) : ¬ SatisfiesB5 f p₀ := by
  intro hB5
  obtain ⟨i, j, hB5ij⟩ := satisfiesB5_iff.mp hB5
  obtain ⟨q, hq_ker, hq_ne⟩ := hB0.exists_ne_zero_mem_ker
  have hBqq : quadForm f p₀ q q ∉ LinearMap.range (stateJac f p₀).toLinearMap := fun hmem ↦
    hnotB2 ((satisfiesB2_iff_of_ne_zero hB0 hq_ker hq_ne).mpr hmem)
  let R := LinearMap.range (stateJac f p₀).toLinearMap
  have hcodim : Module.finrank ℝ (E ⧸ R) = 1 := hB0.finrank_quotient_range
  have hfin_q : Module.Finite ℝ (E ⧸ R) := Module.finite_of_finrank_pos (hcodim ▸ Nat.one_pos)
  let b₀ : E ⧸ R := Submodule.Quotient.mk (quadForm f p₀ q q)
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ hBqq (Submodule.Quotient.mk_eq_zero R |>.mp h0)
  let L : (ℝ × ℝ) →ₗ[ℝ] (E ⧸ R) :=
    { toFun := fun K ↦
        Submodule.Quotient.mk (K.1 • paramPartial f p₀ i + K.2 • paramPartial f p₀ j)
      map_add' := fun a b ↦ by simp [add_smul, add_add_add_comm]
      map_smul' := fun c a ↦ by simp [smul_add, mul_smul] }
  have hL_ker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrn := L.finrank_range_add_finrank_ker
    have hle : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (E ⧸ R) :=
      (Submodule.finrank_mono (le_top : LinearMap.range L ≤ ⊤)).trans_eq (finrank_top ℝ (E ⧸ R))
    rw [Module.finrank_prod, Module.finrank_self] at hrn; rw [hcodim] at hle; omega
  have : Module.Finite ℝ (LinearMap.ker L) := Module.finite_of_finrank_pos hL_ker_pos
  obtain ⟨⟨⟨K₁, K₂⟩, hK_ker⟩, hK_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hL_ker_pos
  have hK_pair : (K₁, K₂) ≠ (0, 0) := fun h0 ↦ hK_ne (Subtype.ext h0)
  have hD_mem : dirParamDeriv f p₀ i j K₁ K₂ ∈ R := by
    rw [dirParamDeriv_def, ← Submodule.Quotient.mk_eq_zero R]; exact hK_ker
  rcases satisfiesB5By_iff.mp hB5ij K₁ K₂ hK_pair with hnot | ⟨_, hfor⟩
  · exact hnot hD_mem
  · obtain ⟨h₀, hh₀⟩ := hD_mem
    let w := dirParamStateJac f p₀ i j K₁ K₂ q - quadForm f p₀ q h₀
    obtain ⟨c, hc⟩ :=
      (finrank_eq_one_iff_of_ne_zero' b₀ hb₀_ne).mp hcodim (Submodule.Quotient.mk w)
    have hdiff_mem : w - c • quadForm f p₀ q q ∈ R := by
      rw [← Submodule.Quotient.mk_eq_zero R, Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_smul, hc, sub_self]
    have hq0 : stateJac f p₀ q = 0 := hq_ker
    have hh₀' : stateJac f p₀ h₀ = dirParamDeriv f p₀ i j K₁ K₂ := hh₀
    refine hfor q hq_ker hq_ne (h₀ + c • q)
      (by rw [map_add, map_smul, hh₀', hq0, smul_zero, add_zero]) ?_
    have heq_w : dirParamStateJac f p₀ i j K₁ K₂ q - quadForm f p₀ q (h₀ + c • q) =
        w - c • quadForm f p₀ q q := by
      rw [quadForm_add_right, quadForm_smul_right]; dsimp only [w]; abel
    rwa [heq_w]

/-- **Proposition `\label{prop:natural}`(c)**: equivalence of Conditions B2–B5 and unfolded fold
and cusp bifurcations between $\dot{x} = g(x, \kappa)$ at $(x_0, \kappa_0)$ and
$\dot{y} = \hat{g}(y, \hat{\kappa})$ at $(y_0, \hat{\kappa}_0)$. -/
theorem prop_natural_c
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin dW) ℝ} {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P)
    (hW : IsSolvabilityMatrix M P W)
    (hId : exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m)
    (heq : massActionMap M (x₀, k₀) = 0)
    (hB0 : SatisfiesB0 (massActionMap M) (x₀, k₀)) :
    let y₀ := naturalCoordMap G k₀ x₀
    let kHat₀ := vecMatPow k₀ W
    (SatisfiesB2 (massActionMap M) (x₀, k₀) ↔ SatisfiesB2 (naturalInnerODE M U) (y₀, kHat₀)) ∧
    (SatisfiesB3 (massActionMap M) (x₀, k₀) ↔ SatisfiesB3 (naturalInnerODE M U) (y₀, kHat₀)) ∧
    (SatisfiesB4 (massActionMap M) (x₀, k₀) ↔ SatisfiesB4 (naturalInnerODE M U) (y₀, kHat₀)) ∧
    (SatisfiesB5 (massActionMap M) (x₀, k₀) ↔ SatisfiesB5 (naturalInnerODE M U) (y₀, kHat₀)) ∧
    (SatisfiesB1 (massActionMap M) (x₀, k₀) → SatisfiesB1 (naturalInnerODE M U) (y₀, kHat₀) →
      (HasUnfoldedFoldAt (massActionMap M) (x₀, k₀) ↔
        HasUnfoldedFoldAt (naturalInnerODE M U) (y₀, kHat₀))) ∧
    (SatisfiesB1 (massActionMap M) (x₀, k₀) → SatisfiesB1 (naturalInnerODE M U) (y₀, kHat₀) →
      (HasUnfoldedCuspAt (massActionMap M) (x₀, k₀) ↔
        HasUnfoldedCuspAt (naturalInnerODE M U) (y₀, kHat₀))) := by
  intro y₀ kHat₀
  have hy₀ : y₀ ∈ PosOrthant n := naturalCoordMap_mem_posOrthant G hk₀ hx₀
  have hkHat₀ : kHat₀ ∈ PosOrthant dW := vecMatPow_mem_posOrthant hk₀ W
  let Ψ := fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ naturalCoordInv G q.2 q.1
  let Ψ_inv := fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ naturalCoordMap G q.2 q.1
  let f_mid := fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦
    naturalOuterMatrix M P G Γstar q.2 *ᵥ naturalInnerODE M U (q.1, vecMatPow q.2 W)
  let f_sl := fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦
    naturalInnerODE M U (q.1, vecMatPow q.2 W)
  let M_clm := fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦
    (naturalOuterMatrix M P G Γstar q.2).mulVecLin.toContinuousLinearMap
  have hopen : IsOpen (PosOrthant n ×ˢ PosOrthant m) :=
    (isOpen_posOrthant n).prod (isOpen_posOrthant m)
  have hf_mid_ev : ∀ᶠ q in 𝓝 (y₀, k₀),
      f_mid q = stateJac Ψ_inv (Ψ q, q.2) (massActionMap M (Ψ q, q.2)) := by
    filter_upwards [hopen.mem_nhds ⟨hy₀, hk₀⟩] with q hq
    have hlin : (fun x ↦ Ψ_inv (x, q.2)) =
        ⇑((Matrix.diagonal (vecMatPow q.2 (topGenInverse G))).mulVecLin.toContinuousLinearMap) :=
      funext fun x ↦ naturalCoordMap_eq_mulVec G q.2 x
    rw [stateJac_def, hlin, ContinuousLinearMap.fderiv]
    dsimp only [f_mid, Ψ]
    rw [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, mulVec_diagonal_eq]
    have hconj := naturalCoordMap_mul_massActionMap hfac hId hΓ
      (naturalCoordInv_mem_posOrthant G hq.2 hq.1) hq.2
    rw [naturalCoordMap_naturalCoordInv G hq.2 q.1] at hconj
    exact hconj.symm
  have hcoord := coord_fold_cusp
    (Prod.ext (naturalCoordInv_naturalCoordMap G hk₀ x₀).symm rfl :
      (x₀, k₀) = (Ψ (y₀, k₀), (y₀, k₀).2))
    heq ((contDiff_massActionMap M).contDiffAt.of_le (by norm_num))
    ((((contDiffAt_vecMatPow (-topGenInverse G) hk₀).comp (y₀, k₀) contDiffAt_snd).mul
      contDiffAt_fst).of_le (by norm_cast))
    ((((contDiffAt_vecMatPow (topGenInverse G) hk₀).comp (x₀, k₀) contDiffAt_snd).mul
      contDiffAt_fst).of_le (by norm_cast))
    (by filter_upwards [hopen.mem_nhds ⟨hy₀, hk₀⟩] with q hq
        exact naturalCoordMap_naturalCoordInv G hq.2 q.1)
    (by filter_upwards [hopen.mem_nhds ⟨hx₀, hk₀⟩] with q hq
        exact naturalCoordInv_naturalCoordMap G hq.2 q.1)
    hf_mid_ev
  have hsl_0 : naturalInnerODE M U (y₀, kHat₀) = 0 :=
    (prop_natural_a hfull hfac hId hΓ hx₀ hk₀).mp heq
  have heM : (naturalOuterEquiv G hfull hfac hΓ hk₀).toContinuousLinearMap = M_clm (y₀, k₀) :=
    naturalOuterEquiv_toContinuousLinearMap G hfull hfac hΓ hk₀
  have hW_cd := contDiffAt_vecMatPow W hk₀
  have hsl_cd : ContDiffAt ℝ 3 f_sl (y₀, k₀) :=
    ((contDiffAt_naturalInnerODE M U hy₀ hkHat₀).comp (y₀, k₀)
      (contDiffAt_fst.prodMk (hW_cd.comp (y₀, k₀) contDiffAt_snd))).of_le (by norm_cast)
  have hM_cd : ContDiffAt ℝ 3 M_clm (y₀, k₀) :=
    ((contDiffAt_naturalOuterMatrix M P G Γstar hk₀).comp (y₀, k₀) contDiffAt_snd).of_le
      (by norm_cast)
  have heq_pre : ∀ᶠ q in 𝓝 (y₀, k₀), f_mid q = M_clm q (f_sl q) :=
    Eventually.of_forall fun _ ↦ rfl
  have hsl_0' : f_sl (y₀, k₀) = 0 := hsl_0
  have hpre_B2 := prefactorSlice_satisfiesB2 heq_pre hsl_0' heM
    (hsl_cd.of_le (by norm_num)) (hM_cd.of_le (by norm_num))
  have hpre_B3 := prefactorSlice_satisfiesB3 heq_pre hsl_0' heM
    (hsl_cd.of_le (by norm_num)) (hM_cd.of_le (by norm_num))
  have hpre_B4 := prefactorSlice_satisfiesB4 heq_pre hsl_0' heM hsl_cd hM_cd
  have hpre_B5 := prefactorSlice_satisfiesB5 heq_pre hsl_0' heM
    (hsl_cd.of_le (by norm_num)) (hM_cd.of_le (by norm_num))
  have hreparam := reparam_fold_cusp (f := f_sl) (f_hat := naturalInnerODE M U)
    (Θ := fun k ↦ vecMatPow k W) (y₀ := y₀) (β₀ := k₀) (Eventually.of_forall fun _ ↦ rfl)
    ((contDiffAt_naturalInnerODE M U hy₀ hkHat₀).of_le (by norm_cast))
    (hW_cd.of_le (by norm_cast)) (surjective_fderiv_vecMatPow_of_isSolvabilityMatrix hW hk₀)
  have hB0_sl : SatisfiesB0 f_sl (y₀, k₀) :=
    hreparam.1.mpr ((prop_natural_b_satisfiesB0 hfull hfac hId hΓ hx₀ hk₀).mp hB0)
  have hB2_iff := hcoord.2.1.trans (hpre_B2.symm.trans hreparam.2.2.1)
  have hB3_iff := hcoord.2.2.1.trans (hpre_B3.symm.trans hreparam.2.2.2.1)
  have hB4_iff := hcoord.2.2.2.1.trans (hpre_B4.symm.trans hreparam.2.2.2.2.1)
  have hB5_sl_inner : SatisfiesB5 f_sl (y₀, k₀) ↔
      SatisfiesB5 (naturalInnerODE M U) (y₀, kHat₀) := by
    by_cases hB2_sl : SatisfiesB2 f_sl (y₀, k₀)
    · exact hreparam.2.2.2.2.2.1 hB0_sl hB2_sl
    · exact iff_of_false (not_satisfiesB5_of_not_satisfiesB2 hB0_sl hB2_sl)
        (not_satisfiesB5_of_not_satisfiesB2 (hreparam.1.mp hB0_sl)
          fun h ↦ hB2_sl (hreparam.2.2.1.mpr h))
  have hB5_iff := hcoord.2.2.2.2.1.trans (hpre_B5.symm.trans hB5_sl_inner)
  refine ⟨hB2_iff, hB3_iff, hB4_iff, hB5_iff, fun hB1_g hB1_hat ↦ ?_, fun hB1_g hB1_hat ↦ ?_⟩
  · simp only [hasUnfoldedFoldAt_iff, hasNondegenerateFoldAt_iff, heq, hsl_0,
      hB1_g, hB1_hat, hB2_iff, hB3_iff]; dsimp only [kHat₀]; rfl
  · simp only [hasUnfoldedCuspAt_iff, hasNondegenerateCuspAt_iff, isPotentialCuspPointAt_iff,
      heq, hsl_0, hB1_g, hB1_hat, hB2_iff, hB4_iff, hB5_iff]; dsimp only [kHat₀]; rfl

/-- Algebraic obstruction for $\mathcal{P}$-overdetermined networks: any network factoring over
$\mathcal{P}$ with $s_{\mathcal{P}} < r$ forbids both nondegenerate fold bifurcations and
nondegenerate cusp bifurcations at every equilibrium with $x_0 \in \mathbb{R}^n_+$. -/
theorem not_hasNondegenerateFold_and_cusp_of_isPOverdetermined
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (hfac : NetworkFactorsOver M P) (hover : IsPOverdetermined M P)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) (k₀ : Fin m → ℝ) :
    ¬ HasNondegenerateFoldAt (massActionMap M) (x₀, k₀) ∧
      ¬ HasNondegenerateCuspAt (massActionMap M) (x₀, k₀) := by
  have hKdim : 0 < Module.finrank ℝ (LinearMap.ker (augSourceMatrix M P).mulVecLin) := by
    have hrn : (augSourceMatrix M P).rank +
        Module.finrank ℝ (LinearMap.ker (augSourceMatrix M P).mulVecLin) = n + p := by
      change Module.finrank ℝ (LinearMap.range (augSourceMatrix M P).mulVecLin) + _ = _
      rw [(augSourceMatrix M P).mulVecLin.finrank_range_add_finrank_ker,
        Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    rw [← sourceRank_add_eq M P] at hrn
    have hle := stoichiometricRank_le_species M
    have hover' : sourceRank M P < M.stoichiometricRank ℝ := (isPOverdetermined_iff M P).mp hover
    omega
  have : Module.Finite ℝ (LinearMap.ker (augSourceMatrix M P).mulVecLin) :=
    Module.finite_of_finrank_pos hKdim
  obtain ⟨⟨u, hu_ker⟩, hu_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hKdim
  let v₀ : Fin n → ℝ := u ∘ Sum.inl
  let t₀ : Fin p → ℝ := u ∘ Sum.inr
  have hmul : exponentMatrixReal M *ᵥ v₀ + P.partMatrix *ᵥ t₀ = 0 := by
    simpa [augSourceMatrix_mulVec, v₀, t₀] using hu_ker
  have hv₀_ne : v₀ ≠ 0 := fun hv0 ↦ by
    have hmul' := hmul
    rw [hv0, Matrix.mulVec_zero, zero_add] at hmul'
    have ht₀ := P.partMatrix_mulVec_injective (hmul'.trans (Matrix.mulVec_zero P.partMatrix).symm)
    apply hu_ne; ext (i | j); exacts [congrFun hv0 i, congrFun ht₀ j]
  have hAv₀ : exponentMatrixReal M *ᵥ v₀ = P.partMatrix *ᵥ (-t₀) := by
    rw [Matrix.mulVec_neg, eq_neg_iff_add_eq_zero]; exact hmul
  let q₀ : Fin n → ℝ := x₀ * v₀
  have hq₀_ne : q₀ ≠ 0 := fun hq0 ↦ hv₀_ne (funext fun i ↦
    (mul_eq_zero.mp (congrFun hq0 i)).resolve_left (posOrthant_ne_zero hx₀ i))
  have hq₀_div : q₀ / x₀ = v₀ := funext fun i ↦ by
    simp [q₀, mul_div_cancel_left₀ _ (posOrthant_ne_zero hx₀ i)]
  have hmul_div : ∀ w : Fin n → ℝ, (-(x₀ * w)) / x₀ = -w := fun w ↦ funext fun i ↦ by
    simp [neg_div, mul_div_cancel_left₀ _ (posOrthant_ne_zero hx₀ i)]
  have hmain : massActionMap M (x₀, k₀) = 0 → SatisfiesB1 (massActionMap M) (x₀, k₀) →
      SatisfiesB2 (massActionMap M) (x₀, k₀) ∧ ¬ SatisfiesB4 (massActionMap M) (x₀, k₀) := by
    intro heq hB1
    have hB0 := hB1.satisfiesB0
    let c₀ : Fin m → ℝ := k₀ * vecMatPow x₀ (exponentMatrixReal M)
    have hc₀ : M.stoichiometricMatrixRing ℝ *ᵥ c₀ = 0 :=
      (massActionMap_eq_mulVec M x₀ k₀).symm.trans heq
    have hq₀_ker : q₀ ∈ LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, stateJac_massActionMap M hx₀ k₀ q₀,
        hq₀_div, hAv₀, mul_comm c₀]
      exact hfac.mulVec_partMatrix_mul_eq_zero (-t₀) hc₀
    let a₁ := exponentMatrixReal M *ᵥ v₀
    let a₂ := exponentMatrixReal M *ᵥ (v₀ ^ 2)
    let a₃ := exponentMatrixReal M *ᵥ (v₀ ^ 3)
    have ha₁_sq : c₀ * (a₁ ^ 2) = (P.partMatrix *ᵥ ((-t₀) * (-t₀))) * c₀ := by
      dsimp only [a₁]; rw [hAv₀, sq, P.partMatrix_mulVec_mul_partMatrix_mulVec, mul_comm c₀]
    have ha₁_cube : c₀ * (a₁ ^ 3) = (P.partMatrix *ᵥ ((-t₀) * ((-t₀) * (-t₀)))) * c₀ := by
      dsimp only [a₁]; rw [hAv₀, pow_succ', sq, P.partMatrix_mulVec_mul_partMatrix_mulVec,
        P.partMatrix_mulVec_mul_partMatrix_mulVec, mul_comm c₀]
    let h₀ : Fin n → ℝ := -(x₀ * (v₀ ^ 2))
    have hh₀_eq : stateJac (massActionMap M) (x₀, k₀) h₀ =
        quadForm (massActionMap M) (x₀, k₀) q₀ q₀ := by
      rw [stateJac_massActionMap M hx₀ k₀ h₀, quadForm_massActionMap_diag M hx₀ k₀ q₀,
        hmul_div, Matrix.mulVec_neg, mul_neg, Matrix.mulVec_neg, hq₀_div]
      change -(M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * a₂)) =
        M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * (a₁ ^ 2 - a₂))
      rw [mul_sub, Matrix.mulVec_sub, ha₁_sq, hfac.mulVec_partMatrix_mul_eq_zero _ hc₀, zero_sub]
    have hB2 : SatisfiesB2 (massActionMap M) (x₀, k₀) :=
      (satisfiesB2_iff_of_ne_zero hB0 hq₀_ker hq₀_ne).mpr ⟨h₀, hh₀_eq⟩
    refine ⟨hB2, fun hB4 ↦ (satisfiesB4_iff_of_ne_zero hB0 hB2 hq₀_ker hq₀_ne hh₀_eq).mp hB4 ?_⟩
    refine ⟨-(x₀ * (v₀ ^ 3)), ?_⟩
    rw [ContinuousLinearMap.coe_coe, stateJac_massActionMap M hx₀ k₀, hmul_div, Matrix.mulVec_neg,
      mul_neg, Matrix.mulVec_neg, cubicForm_massActionMap_diag M hx₀ k₀ q₀,
      quadForm_massActionMap M hx₀ k₀ q₀ h₀, hq₀_div, hmul_div, Matrix.mulVec_neg]
    have hv₃ : exponentMatrixReal M *ᵥ (v₀ * -(v₀ ^ 2)) = -a₃ := by
      rw [show v₀ * -(v₀ ^ 2) = -(v₀ ^ 3) by ring, Matrix.mulVec_neg]
    rw [hv₃]
    change -(M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * a₃)) =
      M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * (a₁ ^ 3 - 3 • (a₁ * a₂) + 2 • a₃)) -
        3 • (M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * (a₁ * (-a₂) - -a₃)))
    rw [← Matrix.mulVec_smul (M.stoichiometricMatrixRing ℝ) 3, ← Matrix.mulVec_sub,
      show c₀ * (a₁ ^ 3 - 3 • (a₁ * a₂) + 2 • a₃) - 3 • (c₀ * (a₁ * (-a₂) - -a₃)) =
        c₀ * (a₁ ^ 3 - a₃) by ext l; simp [nsmul_eq_mul]; ring,
      mul_sub, Matrix.mulVec_sub, ha₁_cube, hfac.mulVec_partMatrix_mul_eq_zero _ hc₀, zero_sub]
  refine ⟨fun hfold ↦ ?_, fun hcusp ↦ ?_⟩
  · rcases hasNondegenerateFoldAt_iff.mp hfold with ⟨heq, hB1, hnotB2⟩
    exact hnotB2 (hmain heq hB1).1
  · rcases hasNondegenerateCuspAt_iff.mp hcusp with ⟨hpc, hB4⟩
    rcases isPotentialCuspPointAt_iff.mp hpc with ⟨heq, hB1, _⟩; exact (hmain heq hB1).2 hB4

private lemma exists_natural_system_of_not_isPOverdetermined
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (hfull : IsFullRankNetwork M) (hover : ¬ IsPOverdetermined M P) :
    ∃ (W : Matrix (Fin (m - p - sourceRank M P)) (Fin m) ℝ)
      (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
      (U : Matrix (Fin m) (Fin (m - p - sourceRank M P)) ℝ)
      (Γstar : Matrix (Fin m) (Fin n) ℝ),
      sourceRank M P = n ∧ IsSolvabilityMatrix M P W ∧
      exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1 ∧
      Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar := by
  have hfr : M.stoichiometricRank ℝ = n := (isFullRankNetwork_iff M).mp hfull
  have hge := not_lt.mp ((isPOverdetermined_iff M P).not.mp hover)
  have hsr : sourceRank M P = n := by have := sourceRank_le_species M P; omega
  obtain ⟨W, hW⟩ := exists_isSolvabilityMatrix M P; obtain ⟨G, hG⟩ := exists_isAugGenInverse M P
  obtain ⟨U, hId⟩ := exists_outerMatrix_identity hW hG
  obtain ⟨Γstar, hΓ⟩ := Matrix.exists_isMoorePenroseInverse (M.stoichiometricMatrixRing ℝ)
  exact ⟨W, G, U, Γstar, hsr, hW, hId, hΓ.isInnerInverse⟩

/-- **Proposition `\label{prop:natural}`(d)** (fold obstruction): a full-rank $(n, m, n)$ network
factoring over a $p$-partition $\mathcal{P}$ with $m \le n + p$ forbids unfolded fold
bifurcations. -/
theorem prop_natural_d_fold {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P)
    (hm : m ≤ n + p) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n)
    {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    ¬ HasUnfoldedFoldAt (massActionMap M) (x₀, k₀) := by
  by_cases hover : IsPOverdetermined M P
  · exact fun h ↦ (not_hasNondegenerateFold_and_cusp_of_isPOverdetermined hfac hover hx₀ k₀).1
      (hasUnfoldedFoldAt_iff.mp h).1
  · obtain ⟨W, G, U, Γstar, hsr, hW, hId, hΓ⟩ :=
      exists_natural_system_of_not_isPOverdetermined hfull hover
    have hdW0 : m - p - sourceRank M P = 0 := by omega
    intro hfold
    obtain ⟨heq, hB1_g, _⟩ := hasNondegenerateFoldAt_iff.mp (hasUnfoldedFoldAt_iff.mp hfold).1
    have hB3_in := ((prop_natural_c hfull hfac hW hId hΓ hx₀ hk₀ heq
      hB1_g.satisfiesB0).2.1).mp (hasUnfoldedFoldAt_iff.mp hfold).2
    obtain ⟨idx, -⟩ := satisfiesB3_iff.mp hB3_in
    exact (hdW0 ▸ Fin.isEmpty).false idx

/-- **Proposition `\label{prop:natural}`(d)** (cusp obstruction): a full-rank $(n, m, n)$ network
factoring over a $p$-partition $\mathcal{P}$ with $m \le n + p + 1$ forbids unfolded cusp
bifurcations. -/
theorem prop_natural_d_cusp {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P)
    (hm : m ≤ n + p + 1) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n)
    {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    ¬ HasUnfoldedCuspAt (massActionMap M) (x₀, k₀) := by
  by_cases hover : IsPOverdetermined M P
  · exact fun h ↦ (not_hasNondegenerateFold_and_cusp_of_isPOverdetermined hfac hover hx₀ k₀).2
      (hasUnfoldedCuspAt_iff.mp h).1
  · obtain ⟨W, G, U, Γstar, hsr, hW, hId, hΓ⟩ :=
      exists_natural_system_of_not_isPOverdetermined hfull hover
    have hdW1 : m - p - sourceRank M P ≤ 1 := by omega
    intro hcusp
    obtain ⟨hpc, _⟩ := hasNondegenerateCuspAt_iff.mp (hasUnfoldedCuspAt_iff.mp hcusp).1
    obtain ⟨heq, hB1_g, _⟩ := isPotentialCuspPointAt_iff.mp hpc
    have hB0_in :=
      (prop_natural_b_satisfiesB0 hfull hfac hId hΓ hx₀ hk₀).mp hB1_g.satisfiesB0
    have hB5_in := ((prop_natural_c hfull hfac hW hId hΓ hx₀ hk₀ heq
      hB1_g.satisfiesB0).2.2.2.1).mp (hasUnfoldedCuspAt_iff.mp hcusp).2
    exact not_satisfiesB5_of_le_one hdW1 hB0_in hB5_in

/-- **Proposition `\label{prop:natural}` (Consequences for full rank networks)**: combined
statement of parts (a), (b), (c), and (d) for an $(n, m, n)$ network factoring over
$\mathcal{P}$. -/
theorem prop_natural
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin dW) ℝ} {Γstar : Matrix (Fin m) (Fin n) ℝ}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P)
    (hW : IsSolvabilityMatrix M P W)
    (hId : exponentMatrixReal M * topGenInverse G + P.partMatrix * botGenInverse G + U * W = 1)
    (hΓ : Matrix.IsInnerInverse (M.stoichiometricMatrixRing ℝ) Γstar)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    let y₀ := naturalCoordMap G k₀ x₀
    let kHat₀ := vecMatPow k₀ W
    (massActionMap M (x₀, k₀) = 0 ↔ naturalInnerODE M U (y₀, kHat₀) = 0) ∧
    (LinearMap.ker (stateJac (naturalInnerODE M U) (y₀, kHat₀)).toLinearMap =
      (LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap).map
        (Matrix.diagonal (vecMatPow k₀ (topGenInverse G))).mulVecLin) ∧
    (SatisfiesB0 (massActionMap M) (x₀, k₀) ↔
      SatisfiesB0 (naturalInnerODE M U) (y₀, kHat₀)) ∧
    (massActionMap M (x₀, k₀) = 0 → SatisfiesB0 (massActionMap M) (x₀, k₀) →
      (SatisfiesB2 (massActionMap M) (x₀, k₀) ↔ SatisfiesB2 (naturalInnerODE M U) (y₀, kHat₀)) ∧
      (SatisfiesB3 (massActionMap M) (x₀, k₀) ↔ SatisfiesB3 (naturalInnerODE M U) (y₀, kHat₀)) ∧
      (SatisfiesB4 (massActionMap M) (x₀, k₀) ↔ SatisfiesB4 (naturalInnerODE M U) (y₀, kHat₀)) ∧
      (SatisfiesB5 (massActionMap M) (x₀, k₀) ↔ SatisfiesB5 (naturalInnerODE M U) (y₀, kHat₀)) ∧
      (SatisfiesB1 (massActionMap M) (x₀, k₀) → SatisfiesB1 (naturalInnerODE M U) (y₀, kHat₀) →
        (HasUnfoldedFoldAt (massActionMap M) (x₀, k₀) ↔
          HasUnfoldedFoldAt (naturalInnerODE M U) (y₀, kHat₀))) ∧
      (SatisfiesB1 (massActionMap M) (x₀, k₀) → SatisfiesB1 (naturalInnerODE M U) (y₀, kHat₀) →
        (HasUnfoldedCuspAt (massActionMap M) (x₀, k₀) ↔
          HasUnfoldedCuspAt (naturalInnerODE M U) (y₀, kHat₀)))) ∧
    (m ≤ n + p → ¬ HasUnfoldedFoldAt (massActionMap M) (x₀, k₀)) ∧
    (m ≤ n + p + 1 → ¬ HasUnfoldedCuspAt (massActionMap M) (x₀, k₀)) :=
  ⟨prop_natural_a hfull hfac hId hΓ hx₀ hk₀, prop_natural_b_ker_map hfull hfac hId hΓ hx₀ hk₀,
   prop_natural_b_satisfiesB0 hfull hfac hId hΓ hx₀ hk₀,
   fun heq hB0 ↦ prop_natural_c hfull hfac hW hId hΓ hx₀ hk₀ heq hB0,
   fun hm ↦ prop_natural_d_fold hfull hfac hm hx₀ hk₀,
   fun hm ↦ prop_natural_d_cusp hfull hfac hm hx₀ hk₀⟩

end PropNatural

/-! ## Example `\label{Ex363b}` Counterexample to Literal Kernel Equality -/

section Ex363bCounterexample

/-- The $3$-species, $6$-reaction network of Examples `\label{Ex363a}` and `\label{Ex363b}`:
$\mathfrak{X} \to 2\mathfrak{Z}$, $2\mathfrak{Z} \to \mathfrak{X} + \mathfrak{Z}$,
$\mathfrak{X} + \mathfrak{Z} \to \mathfrak{X}$, $\mathfrak{Y} + \mathfrak{Z} \to \mathfrak{Y}$,
$\mathfrak{X} + \mathfrak{Y} \to \mathfrak{Z}$, $\mathfrak{Z} \to \mathfrak{X} + \mathfrak{Y}$. -/
def ex363Network : MassActionNetwork (Fin 3) (Fin 7) (Fin 6) ℝ where
  complexMatrix :=
    Matrix.of ![![1, 0, 1, 0, 1, 0, 0], ![0, 0, 0, 1, 1, 0, 1], ![0, 2, 1, 1, 0, 1, 0]]
  sourceComplex := ![0, 1, 2, 3, 4, 5]
  targetComplex := ![1, 2, 0, 6, 5, 4]
  rate := fun _ ↦ 1

/-- Reaction $2$-partition $\mathcal{P} = \{\{1, 2, 3, 4\}, \{5, 6\}\}$ of `ex363Network`. -/
def ex363Partition : ReactionPartition 6 2 where
  blocks := ![{0, 1, 2, 3}, {4, 5}]
  pairwise_disjoint := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  nonempty := fun i ↦ by fin_cases i <;> decide
  iUnion_eq_univ := by
    ext j; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    fin_cases j <;> decide

/-- Solvability matrix $W = (1, 2, -2, -1, 1, -1)$ for `ex363Network` and `ex363Partition`. -/
def ex363W : Matrix (Fin 1) (Fin 6) ℝ := Matrix.of ![![1, 2, -2, -1, 1, -1]]

/-- Augmented generalized inverse $G$ of $[A \mid \mathbf{1}_{\mathcal{P}}]$ from
`\label{Ex363b}`. -/
def ex363G : Matrix (Fin 3 ⊕ Fin 2) (Fin 6) ℝ :=
  Matrix.fromRows
    (Matrix.of ![![-1, -1, 2, 0, 0, 0], ![-1, -1, 1, 1, 0, 0], ![-1, 0, 1, 0, 0, 0]])
    (Matrix.of ![![2, 1, -2, 0, 0, 0], ![1, 0, -1, 0, 0, 1]])

/-- Definitional unfolding of `ex363G`. -/
theorem ex363G_def :
    ex363G = Matrix.fromRows
      (Matrix.of ![![-1, -1, 2, 0, 0, 0], ![-1, -1, 1, 1, 0, 0], ![-1, 0, 1, 0, 0, 0]])
      (Matrix.of ![![2, 1, -2, 0, 0, 0], ![1, 0, -1, 0, 0, 1]]) := by rfl

@[simp, grind =] theorem ex363G_inl (i : Fin 3) (j : Fin 6) :
    ex363G (Sum.inl i) j =
      (![![-1, -1, 2, 0, 0, 0], ![-1, -1, 1, 1, 0, 0], ![-1, 0, 1, 0, 0, 0]] :
        Fin 3 → Fin 6 → ℝ) i j := by rfl

@[simp, grind =] theorem ex363G_inr (i : Fin 2) (j : Fin 6) :
    ex363G (Sum.inr i) j =
      (![![2, 1, -2, 0, 0, 0], ![1, 0, -1, 0, 0, 1]] : Fin 2 → Fin 6 → ℝ) i j := by rfl

/-- Outer exponent column $U = (0, 0, 0, 0, 1, 0)^\top$ from `\label{Ex363b}`. -/
def ex363U : Matrix (Fin 6) (Fin 1) ℝ := Matrix.of ![![0], ![0], ![0], ![0], ![1], ![0]]

/-- Generalized inverse $\Gamma^*$ of $\Gamma$ from `\label{Ex363b}`. -/
def ex363GammaStar : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![1, -1, 0], ![-1, 0, -1], ![0, 0, 0], ![0, 0, 0], ![0, 1, 0]]

/-- Definitional unfolding of `ex363GammaStar`. -/
theorem ex363GammaStar_def :
    ex363GammaStar = Matrix.of
      ![![0, 0, 0], ![1, -1, 0], ![-1, 0, -1], ![0, 0, 0], ![0, 0, 0], ![0, 1, 0]] := by rfl

@[simp, grind =] theorem ex363GammaStar_apply (i : Fin 6) (j : Fin 3) :
    ex363GammaStar i j =
      (![![0, 0, 0], ![1, -1, 0], ![-1, 0, -1], ![0, 0, 0], ![0, 0, 0], ![0, 1, 0]] :
        Fin 6 → Fin 3 → ℝ) i j := by rfl

private lemma ex363_stoich_mul_gammaStar :
    ex363Network.stoichiometricMatrixRing ℝ * ex363GammaStar = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex363Network, ex363GammaStar, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- `ex363Network` is a full-rank $(3, 6, 3)$ network. -/
theorem isFullRankNetwork_ex363 : IsFullRankNetwork ex363Network := by
  rw [isFullRankNetwork_iff_stoichiometricSubspace_eq_top, eq_top_iff]
  intro y _; rw [MassActionNetwork.stoichiometricSubspace_eq_range_mulVecLin]
  exact ⟨ex363GammaStar *ᵥ y, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ex363_stoich_mul_gammaStar,
      Matrix.one_mulVec]⟩

/-- `ex363GammaStar` is an inner generalized inverse of
`ex363Network.stoichiometricMatrixRing ℝ`. -/
theorem isInnerInverse_ex363 :
    Matrix.IsInnerInverse (ex363Network.stoichiometricMatrixRing ℝ) ex363GammaStar := by
  rw [Matrix.isInnerInverse_iff, ex363_stoich_mul_gammaStar, Matrix.one_mul]

/-- Explicit stoichiometric matrix $\Gamma$ for `ex363Network`. -/
theorem ex363Network_stoichiometricMatrixRing :
    ex363Network.stoichiometricMatrixRing ℝ =
      Matrix.of ![![-1, 1, 0, 0, -1, 1], ![0, 0, 0, 0, -1, 1], ![2, -1, -1, -1, 1, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex363Network, MassActionNetwork.stoichiometricMatrixRing_apply]; norm_num

private lemma ex363_stoich_mulVec (z : Fin 6 → ℝ) :
    ex363Network.stoichiometricMatrixRing ℝ *ᵥ z =
      ![-z 0 + z 1 - z 4 + z 5, -z 4 + z 5, 2 * z 0 - z 1 - z 2 - z 3 + z 4 - z 5] := by
  ext i; fin_cases i <;>
    simp [ex363Network, MassActionNetwork.stoichiometricMatrixRing_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- `ex363Network` factors over `ex363Partition`. -/
theorem networkFactorsOver_ex363 : NetworkFactorsOver ex363Network ex363Partition := by
  rw [networkFactorsOver_iff, subspaceFactorsOver_iff]
  intro z hz i
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ex363_stoich_mulVec] at hz ⊢
  have h0 : -z 0 + z 1 - z 4 + z 5 = 0 := congrFun hz 0
  have h1 : -z 4 + z 5 = 0 := congrFun hz 1
  have h2 : 2 * z 0 - z 1 - z 2 - z 3 + z 4 - z 5 = 0 := congrFun hz 2
  fin_cases i <;> (ext r; fin_cases r <;> simp [ex363Partition] <;> linarith)

private lemma ex363_exponentMatrixReal :
    exponentMatrixReal ex363Network =
      Matrix.of ![![1, 0, 0], ![0, 0, 2], ![1, 0, 1], ![0, 1, 1], ![1, 1, 0], ![0, 0, 1]] := by
  ext j i; fin_cases j <;> fin_cases i <;> simp [ex363Network]

/-- Explicit partition indicator matrix $\mathbf{1}_{\mathcal{P}}$ for `ex363Partition`. -/
theorem ex363Partition_partMatrix :
    ex363Partition.partMatrix =
      Matrix.of ![![1, 0], ![1, 0], ![1, 0], ![1, 0], ![0, 1], ![0, 1]] := by
  ext j i; rw [ReactionPartition.partMatrix_apply]
  fin_cases j <;> fin_cases i <;> split_ifs with h <;> first | rfl | exact absurd h (by decide)

private lemma ex363_partMatrix :
    ex363Partition.partMatrix =
      Matrix.of ![![1, 0], ![1, 0], ![1, 0], ![1, 0], ![0, 1], ![0, 1]] :=
  ex363Partition_partMatrix

private lemma ex363G_mul_augSource :
    ex363G * augSourceMatrix ex363Network ex363Partition = 1 := by
  rw [augSourceMatrix_def, ex363_exponentMatrixReal, ex363_partMatrix]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ex363G, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- `ex363G` is an augmented generalized inverse of `[A | 1_P]`. -/
theorem isAugGenInverse_ex363 : IsAugGenInverse ex363Network ex363Partition ex363G := by
  rw [isAugGenInverse_iff, Matrix.mul_assoc, ex363G_mul_augSource, Matrix.mul_one]

/-- `ex363W` is a solvability matrix for `ex363Network` and `ex363Partition`. -/
theorem isSolvabilityMatrix_ex363 : IsSolvabilityMatrix ex363Network ex363Partition ex363W := by
  rw [isSolvabilityMatrix_iff]
  let Wrows : Fin 1 → Fin 6 → ℝ := fun i j ↦ ex363W i j
  change LinearIndependent ℝ Wrows ∧ Submodule.span ℝ (Set.range Wrows) =
    LinearMap.ker (augSourceMatrix ex363Network ex363Partition)ᵀ.mulVecLin
  have hli : LinearIndependent ℝ Wrows := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    simpa [Wrows, ex363W] using congrFun hg 0
  refine ⟨hli, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      augSourceMatrix_def, ex363_exponentMatrixReal, ex363_partMatrix]
    ext (j | j) <;> fin_cases j <;>
      simp [Wrows, ex363W, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num
  · have hinj : Function.Injective (augSourceMatrix ex363Network ex363Partition).mulVec :=
      fun u v huv ↦ by
        have h1 := congrArg ex363G.mulVec huv
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
        rwa [ex363G_mul_augSource, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    have hrank : (augSourceMatrix ex363Network ex363Partition).rank = 5 := by
      simpa using (augSourceMatrix ex363Network
        ex363Partition).rank_eq_card_iff_mulVec_injective.mpr hinj
    have hrn :=
      (augSourceMatrix ex363Network ex363Partition)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Matrix.rank_transpose, hrank, Module.finrank_fin_fun] at hrn
    rw [finrank_span_eq_card hli, Fintype.card_fin]; omega

/-- Matrix identity `\label{eq:identity}` for `ex363Network`, `ex363Partition`, `ex363G`,
`ex363W`, and `ex363U`. -/
theorem outerMatrix_identity_ex363 :
    exponentMatrixReal ex363Network * topGenInverse ex363G +
      ex363Partition.partMatrix * botGenInverse ex363G + ex363U * ex363W = 1 := by
  rw [ex363_exponentMatrixReal, ex363_partMatrix]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [ex363G, ex363U, ex363W, topGenInverse_apply, botGenInverse_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ,
      Matrix.of_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Fin.isValue,
      Matrix.cons_val_zero] <;> norm_num

private lemma ex363_stateJac_g (v : Fin 3 → ℝ) :
    stateJac (massActionMap ex363Network) (![1, 1, 1], ![3, 3, 2, 1, 1, 1]) v =
      ![-4 * v 0 - v 1 + 7 * v 2, -v 0 - v 1 + v 2, 5 * v 0 - 10 * v 2] := by
  have hx₀ : (![1, 1, 1] : Fin 3 → ℝ) ∈ PosOrthant 3 :=
    mem_posOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  rw [stateJac_massActionMap _ hx₀]
  ext i; fin_cases i <;>
    simp [ex363Network, exponentMatrixReal_def, exponentMatrix_def, vecMatPow_apply,
      powerLawMonomial_def, Matrix.mulVec, dotProduct, Fin.prod_univ_succ,
      Fin.sum_univ_succ] <;> ring

/-- **Counterexample to literal set equality in Proposition `\label{prop:natural}`(b)**:
on Example `\label{Ex363b}` at $x_0 = (1, 1, 1)$ and $\kappa_0 = (3, 3, 2, 1, 1, 1)$ (a positive
equilibrium satisfying Condition B0), $(2, -1, 1) \in \ker J^{(g)}(x_0, \kappa_0)$ whereas
$(2, -1, 1) \notin \ker J^{(\hat{g})}(y_0, \hat{\kappa}_0)$, while its scaled image
$D_{\kappa_0^{\widehat{G}}}(2, -1, 1) = (8/9, -2/9, 2/3) = \frac{2}{3}(4/3, -1/3, 1)$ lies in
$\ker J^{(\hat{g})}(y_0, \hat{\kappa}_0)$. -/
theorem prop_natural_b_literal_ker_eq_counterexample :
    let x₀ : Fin 3 → ℝ := ![1, 1, 1]
    let k₀ : Fin 6 → ℝ := ![3, 3, 2, 1, 1, 1]
    let y₀ : Fin 3 → ℝ := naturalCoordMap ex363G k₀ x₀
    let kHat₀ : Fin 1 → ℝ := vecMatPow k₀ ex363W
    let q : Fin 3 → ℝ := ![2, -1, 1]
    x₀ ∈ PosOrthant 3 ∧ k₀ ∈ PosOrthant 6 ∧ massActionMap ex363Network (x₀, k₀) = 0 ∧
    SatisfiesB0 (massActionMap ex363Network) (x₀, k₀) ∧
    q ∈ LinearMap.ker (stateJac (massActionMap ex363Network) (x₀, k₀)).toLinearMap ∧
    q ∉ LinearMap.ker (stateJac (naturalInnerODE ex363Network ex363U) (y₀, kHat₀)).toLinearMap ∧
    Matrix.diagonal (vecMatPow k₀ (topGenInverse ex363G)) *ᵥ q ∈
      LinearMap.ker (stateJac (naturalInnerODE ex363Network ex363U) (y₀, kHat₀)).toLinearMap ∧
    LinearMap.ker (stateJac (massActionMap ex363Network) (x₀, k₀)).toLinearMap ≠
      LinearMap.ker (stateJac (naturalInnerODE ex363Network ex363U) (y₀, kHat₀)).toLinearMap := by
  intro x₀ k₀ y₀ kHat₀ q
  have hx₀ : x₀ ∈ PosOrthant 3 := mem_posOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hk₀ : k₀ ∈ PosOrthant 6 := mem_posOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num [k₀]
  have heq : massActionMap ex363Network (x₀, k₀) = 0 := by
    rw [massActionMap_eq_mulVec, ex363_stoich_mulVec]
    ext i; fin_cases i <;>
      simp [x₀, k₀, ex363Network, exponentMatrixReal_def, exponentMatrix_def, vecMatPow_apply,
        powerLawMonomial_def, Fin.prod_univ_succ]; norm_num
  have hq_ker :
      q ∈ LinearMap.ker (stateJac (massActionMap ex363Network) (x₀, k₀)).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ex363_stateJac_g]
    ext i; fin_cases i <;> norm_num [q]
  have hB0 : SatisfiesB0 (massActionMap ex363Network) (x₀, k₀) := by
    rw [satisfiesB0_iff]
    let J := (stateJac (massActionMap ex363Network) (x₀, k₀)).toLinearMap
    change Module.finrank ℝ (LinearMap.ker J) = 1
    have hq_ne : q ≠ 0 := fun h0 ↦ by simpa [q] using congrFun h0 0
    have hker_ge : 1 ≤ Module.finrank ℝ (LinearMap.ker J) := by
      simpa [finrank_span_singleton hq_ne] using
        Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hq_ker))
    let e₀ : Fin 3 → ℝ := ![1, 0, 0]
    let e₁ : Fin 3 → ℝ := ![0, 1, 0]
    have hJe₀ : J e₀ = ![-4, -1, 5] := by
      change stateJac (massActionMap ex363Network) (x₀, k₀) e₀ = ![-4, -1, 5]
      rw [ex363_stateJac_g]; ext i; fin_cases i <;> norm_num [e₀]
    have hJe₁ : J e₁ = ![-1, -1, 0] := by
      change stateJac (massActionMap ex363Network) (x₀, k₀) e₁ = ![-1, -1, 0]
      rw [ex363_stateJac_g]; ext i; fin_cases i <;> norm_num [e₁]
    have hli : LinearIndependent ℝ ![J e₀, J e₁] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc0 := congrFun hc 0; have hc2 := congrFun hc 2
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hJe₀, hJe₁] at hc0 hc2
      change c 0 * (-4) + c 1 * (-1) = 0 at hc0; change c 0 * 5 + c 1 * 0 = 0 at hc2
      intro idx; fin_cases idx
      · simpa using (by linarith : c 0 = 0)
      · simpa using (by linarith : c 1 = 0)
    have hran_ge : 2 ≤ Module.finrank ℝ (LinearMap.range J) := by
      have hle : Submodule.span ℝ (Set.range ![J e₀, J e₁]) ≤ LinearMap.range J := by
        rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩
        fin_cases idx; exacts [⟨e₀, rfl⟩, ⟨e₁, rfl⟩]
      simpa [finrank_span_eq_card hli] using Submodule.finrank_mono hle
    have hrn := J.finrank_range_add_finrank_ker; rw [Module.finrank_fin_fun] at hrn; omega
  have hy₀_val : naturalCoordMap ex363G k₀ x₀ = ![4 / 9, 2 / 9, 2 / 3] := by
    ext i; fin_cases i <;>
      simp [naturalCoordMap_apply, topGenInverse_apply, ex363G, k₀, x₀, vecMatPow_apply,
        powerLawMonomial_def, Fin.prod_univ_succ] <;> norm_num
  have hkHat₀_val : kHat₀ = ![27 / 4] := by
    ext i; fin_cases i
    simp [kHat₀, ex363W, k₀, vecMatPow_apply, powerLawMonomial_def, Fin.prod_univ_succ]; norm_num
  have hq_not_ker : q ∉
      LinearMap.ker (stateJac (naturalInnerODE ex363Network ex363U) (y₀, kHat₀)).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      stateJac_naturalInnerODE _ _ (naturalCoordMap_mem_posOrthant ex363G hk₀ hx₀),
      hy₀_val, hkHat₀_val, ex363_exponentMatrixReal, ex363_stoich_mulVec]
    intro h0; have h1 := congrFun h0 1
    simp [q, ex363U, vecMatPow_apply, powerLawMonomial_def, dotProduct,
      Fin.prod_univ_succ, Fin.sum_univ_succ] at h1
    norm_num at h1
  have hDq_ker : Matrix.diagonal (vecMatPow k₀ (topGenInverse ex363G)) *ᵥ q ∈
      LinearMap.ker (stateJac (naturalInnerODE ex363Network ex363U) (y₀, kHat₀)).toLinearMap := by
    rw [prop_natural_b_ker_map isFullRankNetwork_ex363 networkFactorsOver_ex363
      outerMatrix_identity_ex363 isInnerInverse_ex363 hx₀ hk₀]
    exact Submodule.mem_map_of_mem hq_ker
  exact ⟨hx₀, hk₀, heq, hB0, hq_ker, hq_not_ker, hDq_ker, fun hset ↦ hq_not_ker (hset ▸ hq_ker)⟩

end Ex363bCounterexample

end Papers.arxiv_2609_07265
