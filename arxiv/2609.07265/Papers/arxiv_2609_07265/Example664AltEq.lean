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

public import Papers.arxiv_2609_07265.ExamplesHigherDim

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Alternative Equations and Cubic Reduction for Example `\label{ex664}`

Formalization of the dual setup, parameter reparameterisation, alternative polynomial system
`\label{eq664}`, $\mu$-elimination, cubic reduction, explicit fold/cusp derivative criteria, and
automatic unfolding / simple-degeneracy lemmas for Example `\label{ex664}` in Section 2 of Murad
Banaji, *"On the computation of fold and cusp bifurcations in mass action networks via dual
equations"* (`arXiv:2609.07265`), under standard Lean axioms inside
`namespace Papers.arxiv_2609_07265`. The full bifurcation reduction to `ex664Network` and
concrete numerical witnesses are formalized in `Example664Reduction`.

## Main declarations
- `ex664Partition`, `ex664W`, `ex664Q`, `ex664G`, `ex664CS`: trivial $1$-block partition,
  associated dual matrices, and flat cross-section $h(\alpha) = (\alpha, 1, 1-\alpha, \alpha,
  1-\alpha, 1)^\top$ on $(0, 1)$.
- `ex664Theta`, `ex664ThetaInv`, `ex664AltEq`, `ex664MuPhi`, `ex664Cubic`, `ex664P0`–`ex664P3`:
  rational rate reparameterisation $\theta = \Theta(\kappa)$, alternative system `\label{eq664}`,
  explicit $\mu$-elimination map, and reduced cubic $f(\alpha, K, \theta)$.
- `ex664Cubic_stateJac_eq`, `ex664Cubic_satisfiesB0_iff`, `ex664Cubic_quad_cubic`,
  `ex664Cubic_paramPartial`, `ex664Cubic_dirParamStateJac`, `ex664Cubic_conditions_iff`,
  `ex664Cubic_auto_unfolding`, `ex664_altEq_satisfiesB1_of_satisfiesB0`: exact derivative criteria,
  automatic unfolding, and simple degeneracy of `ex664AltEq`.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 2, Example
  `\label{ex664}` and equation `\label{eq664}` (lines 191–208).

## Formalization Notes
- Minor non-falsifying prose index typo on line 203 (`p_1, \dots, p_4` referring to
  `p_0, \dots, p_3` from line 201).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Polynomial Set Topology
open scoped ContDiff Matrix

/-! ## Small-Dimension Spectral and 1D Helpers -/

section LocalHelpers

private def fin1ConstCLM : ℝ →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ

private lemma satisfiesB1_of_stateJac_eq_zero_fin1 {m : ℕ}
    {f : (Fin 1 → ℝ) × (Fin m → ℝ) → Fin 1 → ℝ} {p₀ : (Fin 1 → ℝ) × (Fin m → ℝ)}
    (hJ : stateJac f p₀ = 0) : SatisfiesB1 f p₀ := by
  rw [satisfiesB1_iff, hJ, ContinuousLinearMap.toLinearMap_zero, LinearMap.charpoly_zero,
    show Module.finrank ℝ (Fin 1 → ℝ) = 1 from by simp, pow_one,
    Polynomial.rootMultiplicity_eq_natTrailingDegree']
  exact ⟨by simp, fun w hw ↦ by simp [Complex.I_ne_zero, hw]⟩

private lemma fin2_satisfiesB1_of_ker_nontrivial_of_trace_ne_zero {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E × (Fin m → ℝ) → E} {p₀ : E × (Fin m → ℝ)} (b : Module.Basis (Fin 2) ℝ E)
    (hker : LinearMap.ker (stateJac f p₀).toLinearMap ≠ ⊥)
    (htr : (LinearMap.toMatrix b b (stateJac f p₀).toLinearMap).trace ≠ 0) :
    SatisfiesB1 f p₀ := by
  set L := (stateJac f p₀).toLinearMap
  set M := LinearMap.toMatrix b b L
  have hinj_of_det : M.det ≠ 0 → Function.Injective M.mulVec := fun hd u v huv ↦ by
    rw [← sub_eq_zero]
    have hm : M *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have h0 : M 0 0 * (u - v) 0 + M 0 1 * (u - v) 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hm 0
    have h1 : M 1 0 * (u - v) 0 + M 1 1 * (u - v) 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hm 1
    have hd0 : M.det * (u - v) 0 = 0 := by
      rw [Matrix.det_fin_two]; linear_combination M 1 1 * h0 - M 0 1 * h1
    have hd1 : M.det * (u - v) 1 = 0 := by
      rw [Matrix.det_fin_two]; linear_combination -M 1 0 * h0 + M 0 0 * h1
    ext i; fin_cases i
    · exact (mul_eq_zero.mp hd0).resolve_left hd
    · exact (mul_eq_zero.mp hd1).resolve_left hd
  have hdet : M.det = 0 := by
    by_contra hne
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hmul : M *ᵥ ⇑(b.repr v) = 0 := by
      rw [LinearMap.toMatrix_mulVec_repr b b L v, show L v = 0 from hv_ker, map_zero]; rfl
    have hbv := hinj_of_det hne (hmul.trans (Matrix.mulVec_zero M).symm)
    exact hv_ne (b.repr.injective (Finsupp.ext fun i ↦ by simpa using congrFun hbv i))
  have hcp : L.charpoly = X * (X - C M.trace) := by
    rw [← LinearMap.charpoly_toMatrix (f := L) b, Matrix.charpoly_fin_two, hdet, map_zero,
      add_zero]
    ring
  rw [satisfiesB1_iff]
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [rootMultiplicity_zero_charpoly_eq_one_iff_eval_derivative, hcp]
    refine ⟨by simp, ?_⟩
    have hderiv : (X * (X - C M.trace)).derivative = (X - C M.trace) + X := by
      simp [derivative_mul]
    rw [hderiv]; simp [htr]
  · rw [hcp, map_mul, aeval_X, map_sub, aeval_X, aeval_C]
    refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hw)) ?_
    intro h0; exact hw (by simpa using congrArg Complex.im h0)

private lemma fin1_stateJac_eq_of_hasDerivAt {m : ℕ}
    {f : (Fin 1 → ℝ) × (Fin m → ℝ) → Fin 1 → ℝ} {y₀ : Fin 1 → ℝ} {β₀ : Fin m → ℝ} {c : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (fun _ ↦ t, β₀) 0) c (y₀ 0)) :
    stateJac f (y₀, β₀) = c • ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have hdiff : DifferentiableAt ℝ (fun y : Fin 1 → ℝ ↦ f (y, β₀)) y₀ := by
    have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ f (e t, β₀)) (y₀ 0) :=
      differentiableAt_pi.mpr fun j ↦ by rw [Fin.eq_zero j]; exact hd.differentiableAt
    simpa [Function.comp_def] using h1.comp y₀ e.symm.differentiableAt
  have hfy0 : (fun _ : Fin 1 ↦ y₀ 0) = y₀ := by ext j; rw [Fin.eq_zero j]
  have hline : HasDerivAt (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) (fun _ ↦ (1 : ℝ)) (y₀ 0) :=
    fin1ConstCLM.hasFDerivAt.comp_hasDerivAt (y₀ 0) (hasDerivAt_id (y₀ 0))
  have hdiff' : HasFDerivAt (fun y : Fin 1 → ℝ ↦ f (y, β₀))
      (stateJac f (y₀, β₀)) (fun _ : Fin 1 ↦ y₀ 0) := by
    rw [hfy0, stateJac_def]; exact hdiff.hasFDerivAt
  have hd_eq := ((proj0.hasFDerivAt.comp (fun _ : Fin 1 ↦ y₀ 0) hdiff').comp_hasDerivAt
    (y₀ 0) hline).deriv
  have hd_c : stateJac f (y₀, β₀) (fun _ ↦ 1) 0 = c := by
    simpa [proj0, Function.comp_def] using hd_eq.symm.trans hd.deriv
  ext v i; rw [Fin.eq_zero i]
  have hv_eq : v = v 0 • (fun _ : Fin 1 ↦ 1) := by ext j; rw [Fin.eq_zero j]; simp
  conv_lhs => rw [hv_eq]
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hd_c]; simp [mul_comm]

private lemma fin1_iteratedDeriv_two {ψ ψ' : ℝ → ℝ} {c : ℝ}
    (h1 : ∀ t, HasDerivAt ψ (ψ' t) t) (h2 : HasDerivAt ψ' c 0) :
    iteratedDeriv 2 (fun t : ℝ ↦ (fun _ : Fin 1 ↦ ψ t)) 0 = fun _ ↦ c := by
  have hd1 : _root_.deriv (fun t : ℝ ↦ (fun _ : Fin 1 ↦ ψ t)) = fun t _ ↦ ψ' t :=
    funext fun t ↦ (fin1ConstCLM.hasFDerivAt.comp_hasDerivAt t (h1 t)).deriv
  have hd2 : _root_.deriv (fun t : ℝ ↦ (fun _ : Fin 1 ↦ ψ' t)) 0 = fun _ ↦ c :=
    (fin1ConstCLM.hasFDerivAt.comp_hasDerivAt 0 h2).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]

private lemma fin1_iteratedDeriv_three {ψ ψ' ψ'' : ℝ → ℝ} {d : ℝ}
    (h1 : ∀ t, HasDerivAt ψ (ψ' t) t) (h2 : ∀ t, HasDerivAt ψ' (ψ'' t) t)
    (h3 : HasDerivAt ψ'' d 0) :
    iteratedDeriv 3 (fun t : ℝ ↦ (fun _ : Fin 1 ↦ ψ t)) 0 = fun _ ↦ d := by
  have hd1 : _root_.deriv (fun t : ℝ ↦ (fun _ : Fin 1 ↦ ψ t)) = fun t _ ↦ ψ' t :=
    funext fun t ↦ (fin1ConstCLM.hasFDerivAt.comp_hasDerivAt t (h1 t)).deriv
  have hd2 : _root_.deriv (fun t : ℝ ↦ (fun _ : Fin 1 ↦ ψ' t)) = fun t _ ↦ ψ'' t :=
    funext fun t ↦ (fin1ConstCLM.hasFDerivAt.comp_hasDerivAt t (h2 t)).deriv
  have hd3 : _root_.deriv (fun t : ℝ ↦ (fun _ : Fin 1 ↦ ψ'' t)) 0 = fun _ ↦ d :=
    (fin1ConstCLM.hasFDerivAt.comp_hasDerivAt 0 h3).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3]

private lemma fin1_satisfiesB2_iff_quadForm_eq_zero {m : ℕ}
    {f : (Fin 1 → ℝ) × (Fin m → ℝ) → Fin 1 → ℝ} {p₀ : (Fin 1 → ℝ) × (Fin m → ℝ)}
    (hJ : stateJac f p₀ = 0) :
    SatisfiesB2 f p₀ ↔ quadForm f p₀ (fun _ ↦ 1) (fun _ ↦ 1) 0 = 0 := by
  let q : Fin 1 → ℝ := fun _ ↦ 1
  have hq_ne : q ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  rw [satisfiesB2_iff]
  refine ⟨fun hB2 ↦ ?_, fun h0 v _ _ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hB2 q (by simp [hJ]) hq_ne
    exact congrFun (by simpa [hJ] using hy : (0 : Fin 1 → ℝ) = quadForm f p₀ q q).symm 0
  · have hv : v = v 0 • q := by ext i; rw [Fin.eq_zero i]; simp [q]
    have hzero : quadForm f p₀ q q = 0 := by ext i; rw [Fin.eq_zero i]; exact h0
    rw [hv, quadForm_smul_left, quadForm_smul_right, hzero, smul_zero, smul_zero]
    exact Submodule.zero_mem _

private lemma fin1_satisfiesB4_iff_cubicForm_ne_zero {m : ℕ}
    {f : (Fin 1 → ℝ) × (Fin m → ℝ) → Fin 1 → ℝ} {p₀ : (Fin 1 → ℝ) × (Fin m → ℝ)}
    (hJ : stateJac f p₀ = 0) (hB2 : SatisfiesB2 f p₀) :
    SatisfiesB4 f p₀ ↔ cubicForm f p₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 ≠ 0 := by
  let q : Fin 1 → ℝ := fun _ ↦ 1
  have hB0 : SatisfiesB0 f p₀ := (satisfiesB1_of_stateJac_eq_zero_fin1 hJ).satisfiesB0
  have hqq : quadForm f p₀ q q = 0 := by
    ext i; rw [Fin.eq_zero i]; exact (fin1_satisfiesB2_iff_quadForm_eq_zero hJ).mp hB2
  rw [satisfiesB4_iff_of_ne_zero hB0 hB2 (by simp [hJ]) (fun h ↦ one_ne_zero (congrFun h 0))
    (by simp [hJ, hqq] : stateJac f p₀ 0 = quadForm f p₀ q q), quadForm_zero_right, smul_zero,
    sub_zero, show LinearMap.range (stateJac f p₀).toLinearMap = ⊥ from by ext y; simp [hJ],
    Submodule.mem_bot, ne_eq, funext_iff]
  simp only [Fin.forall_fin_one, Pi.zero_apply]; rfl

end LocalHelpers

/-! ## Dual Setup for Example `\label{ex664}` -/

section DualSetup

/-- Trivial $1$-block reaction partition for `ex664Network`. -/
def ex664Partition : ReactionPartition 6 1 := trivialReactionPartition 6 (by decide)

theorem ex664Partition_def :
    ex664Partition = trivialReactionPartition 6 (by decide) := by rfl

/-- `ex664Network` factors over `ex664Partition`. -/
theorem networkFactorsOver_ex664 : NetworkFactorsOver ex664Network ex664Partition :=
  networkFactorsOver_trivial ex664Network (by decide)

/-- Empty solvability matrix $W \in \mathbb{R}^{0 \times 6}$ for `ex664Network`. -/
def ex664W : Matrix (Fin 0) (Fin 6) ℝ := 0

theorem ex664W_def : ex664W = 0 := by rfl

/-- Source kernel matrix $Q \in \mathbb{R}^{(6 + 1) \times 1}$ with top block
$\widehat{Q} = (1, 1, 1, 1, 0, 1)^\top$ and bottom entry $-1$. -/
def ex664Q : Matrix (Fin 6 ⊕ Fin 1) (Fin 1) ℝ :=
  Matrix.fromRows (Matrix.of ![![1], ![1], ![1], ![1], ![0], ![1]]) (Matrix.of ![![-1]])

theorem ex664Q_def :
    ex664Q =
      Matrix.fromRows (Matrix.of ![![1], ![1], ![1], ![1], ![0], ![1]]) (Matrix.of ![![-1]]) := by
  rfl

@[simp, grind =] theorem ex664Q_inl (i : Fin 6) (l : Fin 1) :
    ex664Q (Sum.inl i) l = ![1, 1, 1, 1, 0, 1] i := by
  rw [Fin.eq_zero l]; fin_cases i <;> rfl

@[simp, grind =] theorem ex664Q_inr (i l : Fin 1) :
    ex664Q (Sum.inr i) l = -1 := by
  rw [Fin.eq_zero i, Fin.eq_zero l]; rfl

/-- Augmented generalized inverse $G \in \mathbb{R}^{(6 + 1) \times 6}$ of
$[A \mid \mathbf{1}]$ for `ex664Network`. -/
def ex664G : Matrix (Fin 6 ⊕ Fin 1) (Fin 6) ℝ :=
  Matrix.fromRows
    (Matrix.of
      ![![1, 0, 0, 0, 0, 0],
        ![0, 1, 0, 0, 0, 0],
        ![0, 0, 1, 0, 0, 0],
        ![0, 0, 1, -1, 1, 0],
        ![0, 0, -1, 1, 0, 0],
        ![0, 0, 0, 0, 0, 1]])
    0

theorem ex664G_def :
    ex664G =
      Matrix.fromRows
        (Matrix.of
          ![![1, 0, 0, 0, 0, 0],
            ![0, 1, 0, 0, 0, 0],
            ![0, 0, 1, 0, 0, 0],
            ![0, 0, 1, -1, 1, 0],
            ![0, 0, -1, 1, 0, 0],
            ![0, 0, 0, 0, 0, 1]])
        0 := by rfl

@[simp, grind =] theorem ex664G_inl (i j : Fin 6) :
    ex664G (Sum.inl i) j =
      (![![1, 0, 0, 0, 0, 0],
         ![0, 1, 0, 0, 0, 0],
         ![0, 0, 1, 0, 0, 0],
         ![0, 0, 1, -1, 1, 0],
         ![0, 0, -1, 1, 0, 0],
         ![0, 0, 0, 0, 0, 1]] : Fin 6 → Fin 6 → ℝ) i j := by
  simp [ex664G]

@[simp, grind =] theorem ex664G_inr (i : Fin 1) (j : Fin 6) :
    ex664G (Sum.inr i) j = 0 := by
  simp [ex664G]

private lemma ex664_exponentMatrixReal :
    exponentMatrixReal ex664Network =
      Matrix.of
        ![![1, 0, 0, 0, 0, 0],
          ![0, 1, 0, 0, 0, 0],
          ![0, 0, 1, 0, 0, 0],
          ![0, 0, 1, 0, 1, 0],
          ![0, 0, 0, 1, 1, 0],
          ![0, 0, 0, 0, 0, 1]] := by
  rw [exponentMatrixReal_def]
  ext j i; rw [exponentMatrix_def]
  fin_cases j <;> fin_cases i <;> simp [ex664Network_def]

private lemma ex664_partMatrix :
    ex664Partition.partMatrix = Matrix.of ![![1], ![1], ![1], ![1], ![1], ![1]] := by
  ext j i; fin_cases j <;> fin_cases i <;> simp [ex664Partition]

private lemma augSourceMatrix_ex664_mul_G :
    augSourceMatrix ex664Network ex664Partition * ex664G = 1 := by
  rw [augSourceMatrix_def, ex664_exponentMatrixReal, ex664_partMatrix]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex664G, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_six]

private lemma ex664_augSource_transpose_inj :
    Function.Injective (augSourceMatrix ex664Network ex664Partition)ᵀ.mulVec := by
  intro u v huv
  have h1 := congrArg ex664Gᵀ.mulVec huv
  have hmul : ex664Gᵀ * (augSourceMatrix ex664Network ex664Partition)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, augSourceMatrix_ex664_mul_G, Matrix.transpose_one]
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec,
    Matrix.one_mulVec] at h1

/-- `ex664G` is an augmented generalized inverse of $[A \mid \mathbf{1}]$. -/
theorem isAugGenInverse_ex664 : IsAugGenInverse ex664Network ex664Partition ex664G := by
  rw [isAugGenInverse_iff, augSourceMatrix_ex664_mul_G, Matrix.one_mul]

/-- `ex664W` is a solvability matrix for `ex664Network`. -/
theorem isSolvabilityMatrix_ex664 : IsSolvabilityMatrix ex664Network ex664Partition ex664W := by
  rw [isSolvabilityMatrix_iff]
  refine ⟨Fintype.linearIndependent_iff.mpr fun _ _ i ↦ Fin.elim0 i, ?_⟩
  rw [LinearMap.ker_eq_bot.mpr ex664_augSource_transpose_inj, Submodule.span_eq_bot]
  rintro _ ⟨i, -⟩; exact Fin.elim0 i

/-- `ex664Q` is a source kernel matrix for `ex664Network`. -/
theorem isSourceKernelMatrix_ex664 : IsSourceKernelMatrix ex664Network ex664Partition ex664Q := by
  rw [isSourceKernelMatrix_iff]
  have hli : LinearIndependent ℝ ex664Q.col := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    have h0 := congrFun hg (Sum.inl 0)
    simpa [ex664Q] using h0
  refine ⟨hli, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩; fin_cases l
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      augSourceMatrix_def, ex664_exponentMatrixReal, ex664_partMatrix]
    ext j; fin_cases j <;>
      simp [ex664Q, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_six]
  · have hrank : (augSourceMatrix ex664Network ex664Partition).rank = 6 := by
      have hr := (Matrix.rank_eq_card_iff_mulVec_injective
        (augSourceMatrix ex664Network ex664Partition)ᵀ).mpr ex664_augSource_transpose_inj
      rwa [Matrix.rank_transpose, Fintype.card_fin] at hr
    have hrn :=
      (augSourceMatrix ex664Network ex664Partition).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin] at hrn
    rw [finrank_span_eq_card hli, Fintype.card_fin]; omega

private def ex664LinPart : (Fin 1 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  ContinuousLinearMap.pi
    ![ContinuousLinearMap.proj 0, 0, -ContinuousLinearMap.proj 0,
      ContinuousLinearMap.proj 0, -ContinuousLinearMap.proj 0, 0]

private lemma ex664LinPart_apply (α : Fin 1 → ℝ) :
    ex664LinPart α = ![α 0, 0, -α 0, α 0, -α 0, 0] := by
  ext j; fin_cases j <;> simp [ex664LinPart]

private lemma ex664_stoichMatrix :
    ex664Network.stoichiometricMatrixRing ℝ =
      Matrix.of
        ![![-1, 0, 0, 1, 0, 0],
          ![1, -1, 0, 0, 1, 0],
          ![0, 1, -1, -1, 0, 0],
          ![0, 0, 1, 0, -1, 0],
          ![0, 0, 0, -1, -1, 1],
          ![0, 0, 0, 1, 1, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [MassActionNetwork.stoichiometricMatrixRing_apply, ex664Network_def]

/-- Flat cross-section $h(\alpha) = (\alpha, 1, 1 - \alpha, \alpha, 1 - \alpha, 1)^\top$ on
$\alpha \in (0, 1)$ for `ex664Network`. -/
def ex664CS : FluxCrossSection ex664Network ex664Partition 1 where
  domain := {α : Fin 1 → ℝ | 0 < α 0 ∧ α 0 < 1}
  isOpen_domain :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  domain_nonempty := ⟨fun _ ↦ 1 / 2, by norm_num⟩
  basePoint := ![0, 1, 1, 0, 1, 1]
  linPart := ex664LinPart
  mapsTo_posFluxCone := fun α ⟨h0, h1⟩ ↦ by
    rw [mem_posFluxCone_iff]
    refine ⟨mem_posOrthant_iff.mpr fun j ↦ ?_, ?_⟩
    · rw [Pi.add_apply, ex664LinPart_apply]; fin_cases j <;> simp <;> linarith
    · ext i; rw [ex664_stoichMatrix, ex664LinPart_apply]
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  linPart_injective := fun α β h ↦ by
    have h0 := congrFun h 0
    rw [ex664LinPart_apply, ex664LinPart_apply] at h0
    ext i; fin_cases i; simpa using h0
  range_linPart_le_ker := by
    rintro _ ⟨α, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ContinuousLinearMap.coe_coe,
      ex664_stoichMatrix, ex664LinPart_apply]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  factors_linPart := subspaceFactorsOver_trivial (by decide) _
  ray_decomp := fun c hc ↦ by
    rcases mem_posFluxCone_iff.mp hc with ⟨hc_pos, hc_ker⟩
    rw [mem_posOrthant_iff] at hc_pos
    rw [ex664_stoichMatrix] at hc_ker
    have he0 : -c 0 + c 3 = 0 := by
      have h := congrFun hc_ker 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h; linarith
    have he1 : c 0 - c 1 + c 4 = 0 := by
      have h := congrFun hc_ker 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h; linarith
    have he3 : c 2 - c 4 = 0 := by
      have h := congrFun hc_ker 3
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h; linarith
    have he4 : -c 3 - c 4 + c 5 = 0 := by
      have h := congrFun hc_ker 4
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h; linarith
    have hc0 : 0 < c 0 := hc_pos 0
    have hc1 : 0 < c 1 := hc_pos 1
    have hc4 : 0 < c 4 := hc_pos 4
    have hlam_j (lam : Fin 1 → ℝ) (j : Fin 6) : (ex664Partition.partMatrix *ᵥ lam) j = lam 0 := by
      rw [ReactionPartition.partMatrix_mulVec_apply, Fin.eq_zero (ex664Partition.blockOf j)]
    let α₀ : Fin 1 → ℝ := fun _ ↦ c 0 / c 1
    let lam₀ : Fin 1 → ℝ := fun _ ↦ c 1
    have hdiv : c 0 / c 1 * c 1 = c 0 := div_mul_cancel₀ _ hc1.ne'
    have hsub : c 1 * (1 - c 0 / c 1) = c 1 - c 0 := by
      rw [mul_sub, mul_one, mul_comm (c 1), hdiv]
    refine ⟨(α₀, lam₀), ⟨⟨div_pos hc0 hc1, (div_lt_one hc1).mpr (by linarith)⟩,
      mem_posOrthant_iff.mpr fun _ ↦ hc1, ?_⟩, ?_⟩
    · ext j; rw [Pi.mul_apply, hlam_j lam₀ j, Pi.add_apply, ex664LinPart_apply]
      fin_cases j <;> simp [lam₀, α₀] <;> linarith [he0, he1, he3, he4, hdiv, hsub]
    · rintro ⟨α, lam⟩ ⟨_, _, hceq⟩
      have h1 := congrFun hceq 1
      have h0 := congrFun hceq 0
      rw [Pi.mul_apply, hlam_j lam 1, Pi.add_apply, ex664LinPart_apply] at h1
      rw [Pi.mul_apply, hlam_j lam 0, Pi.add_apply, ex664LinPart_apply] at h0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, add_zero, mul_one] at h0 h1
      have hlam_eq : lam 0 = c 1 := h1.symm
      have hα_eq : α 0 = c 0 / c 1 := by
        rw [eq_div_iff hc1.ne', ← hlam_eq, mul_comm]; exact h0.symm
      exact Prod.ext (funext fun i ↦ by fin_cases i; exact hα_eq)
        (funext fun i ↦ by fin_cases i; exact hlam_eq)

/-- Domain membership characterization for `ex664CS`. -/
@[simp, grind =] theorem mem_ex664CS_domain_iff (α : Fin 1 → ℝ) :
    α ∈ ex664CS.domain ↔ 0 < α 0 ∧ α 0 < 1 := Iff.rfl

/-- Evaluation of `ex664CS.toFun`. -/
@[simp, grind =] theorem ex664CS_toFun (α : Fin 1 → ℝ) :
    ex664CS.toFun α = ![α 0, 1, 1 - α 0, α 0, 1 - α 0, 1] := by
  have hb : ex664CS.basePoint = ![0, 1, 1, 0, 1, 1] := rfl
  have hl : ex664CS.linPart = ex664LinPart := rfl
  rw [FluxCrossSection.toFun_def, hb, hl, ex664LinPart_apply]
  ext j; fin_cases j <;> simp <;> ring

/-- Coordinate formulas for `equilibriumParam ex664CS ex664G ex664Q (α, μ) k`. -/
theorem ex664_equilibriumParam_coords {α : Fin 1 → ℝ} (hα : α ∈ ex664CS.domain)
    {μ : Fin 1 → ℝ} (hμ : μ ∈ PosOrthant 1) {k : Fin 6 → ℝ} (hk : k ∈ PosOrthant 6) :
    equilibriumParam ex664CS ex664G ex664Q (α, μ) k =
      ![α 0 * μ 0 / k 0,
        μ 0 / k 1,
        (1 - α 0) * μ 0 / k 2,
        (k 3 / (k 2 * k 4)) * ((1 - α 0) ^ 2 / α 0) * μ 0,
        (k 2 / k 3) * (α 0 / (1 - α 0)),
        μ 0 / k 5] := by
  have ha0 : α 0 ≠ 0 := hα.1.ne'
  have ha1 : 1 - α 0 ≠ 0 := (sub_pos.mpr hα.2).ne'
  have hm0 : μ 0 ≠ 0 := posOrthant_ne_zero hμ 0
  have hk0 : k 0 ≠ 0 := posOrthant_ne_zero hk 0
  have hk1 : k 1 ≠ 0 := posOrthant_ne_zero hk 1
  have hk2 : k 2 ≠ 0 := posOrthant_ne_zero hk 2
  have hk3 : k 3 ≠ 0 := posOrthant_ne_zero hk 3
  have hk4 : k 4 ≠ 0 := posOrthant_ne_zero hk 4
  have hk5 : k 5 ≠ 0 := posOrthant_ne_zero hk 5
  ext i; fin_cases i <;>
    (simp only [equilibriumParam_apply, vecMatPow_apply, powerLawMonomial_def,
      topGenInverse_apply, topSourceKernel_apply, ex664G_inl, ex664Q_inl, ex664CS_toFun,
      Fin.prod_univ_six, Fin.prod_univ_one, Fin.isValue];
      norm_num [Real.rpow_zero, Real.rpow_one, Real.rpow_neg_one]; field_simp)
  exact Or.inl trivial

end DualSetup

/-! ## Parameter Reparameterisation, and Cubic Reduction -/

section AltEqAndCubic

/-- Rational parameter reparameterisation $\theta = \Theta(\kappa)$ for Example `\label{ex664}`:
$\theta = (1/\kappa_1,\, 1/\kappa_2,\, 1/\kappa_3,\, \kappa_4/(\kappa_3\kappa_5),\,
\kappa_3/\kappa_4,\, 1/\kappa_6)$. -/
def ex664Theta (k : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![1 / k 0, 1 / k 1, 1 / k 2, k 3 / (k 2 * k 4), k 2 / k 3, 1 / k 5]

theorem ex664Theta_def (k : Fin 6 → ℝ) :
    ex664Theta k = ![1 / k 0, 1 / k 1, 1 / k 2, k 3 / (k 2 * k 4), k 2 / k 3, 1 / k 5] := by rfl

@[simp, grind =] theorem ex664Theta_apply (k : Fin 6 → ℝ) (i : Fin 6) :
    ex664Theta k i =
      (![1 / k 0, 1 / k 1, 1 / k 2, k 3 / (k 2 * k 4), k 2 / k 3, 1 / k 5] : Fin 6 → ℝ) i := by rfl

/-- Explicit inverse $\Theta^{-1}(\theta)$ recovering positive reaction rates $\kappa$ from
$\theta \in \mathbb{R}^6_+$. -/
def ex664ThetaInv (θ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![1 / θ 0, 1 / θ 1, 1 / θ 2, 1 / (θ 2 * θ 4), 1 / (θ 3 * θ 4), 1 / θ 5]

theorem ex664ThetaInv_def (θ : Fin 6 → ℝ) :
    ex664ThetaInv θ =
      ![1 / θ 0, 1 / θ 1, 1 / θ 2, 1 / (θ 2 * θ 4), 1 / (θ 3 * θ 4), 1 / θ 5] := by rfl

@[simp, grind =] theorem ex664ThetaInv_apply (θ : Fin 6 → ℝ) (i : Fin 6) :
    ex664ThetaInv θ i =
      (![1 / θ 0, 1 / θ 1, 1 / θ 2, 1 / (θ 2 * θ 4), 1 / (θ 3 * θ 4), 1 / θ 5] :
        Fin 6 → ℝ) i := by rfl

theorem ex664Theta_mem_posOrthant {k : Fin 6 → ℝ} (hk : k ∈ PosOrthant 6) :
    ex664Theta k ∈ PosOrthant 6 := by
  rw [mem_posOrthant_iff] at hk ⊢
  intro i; fin_cases i <;> simp only [ex664Theta_apply]
  · exact one_div_pos.mpr (hk 0)
  · exact one_div_pos.mpr (hk 1)
  · exact one_div_pos.mpr (hk 2)
  · exact div_pos (hk 3) (mul_pos (hk 2) (hk 4))
  · exact div_pos (hk 2) (hk 3)
  · exact one_div_pos.mpr (hk 5)

theorem ex664ThetaInv_mem_posOrthant {θ : Fin 6 → ℝ} (hθ : θ ∈ PosOrthant 6) :
    ex664ThetaInv θ ∈ PosOrthant 6 := by
  rw [mem_posOrthant_iff] at hθ ⊢
  intro i; fin_cases i <;> simp only [ex664ThetaInv_apply]
  · exact one_div_pos.mpr (hθ 0)
  · exact one_div_pos.mpr (hθ 1)
  · exact one_div_pos.mpr (hθ 2)
  · exact one_div_pos.mpr (mul_pos (hθ 2) (hθ 4))
  · exact one_div_pos.mpr (mul_pos (hθ 3) (hθ 4))
  · exact one_div_pos.mpr (hθ 5)

theorem ex664Theta_right_inv {θ : Fin 6 → ℝ} (hθ : θ ∈ PosOrthant 6) :
    ex664Theta (ex664ThetaInv θ) = θ := by
  have h0 := posOrthant_ne_zero hθ 0; have h1 := posOrthant_ne_zero hθ 1
  have h2 := posOrthant_ne_zero hθ 2; have h3 := posOrthant_ne_zero hθ 3
  have h4 := posOrthant_ne_zero hθ 4; have h5 := posOrthant_ne_zero hθ 5
  ext i; fin_cases i <;> simp <;> field_simp

theorem ex664Theta_left_inv {k : Fin 6 → ℝ} (hk : k ∈ PosOrthant 6) :
    ex664ThetaInv (ex664Theta k) = k := by
  have h0 := posOrthant_ne_zero hk 0; have h1 := posOrthant_ne_zero hk 1
  have h2 := posOrthant_ne_zero hk 2; have h3 := posOrthant_ne_zero hk 3
  have h4 := posOrthant_ne_zero hk 4; have h5 := posOrthant_ne_zero hk 5
  ext i; fin_cases i <;> simp <;> field_simp

private lemma contDiffAt_ex664Theta {k₀ : Fin 6 → ℝ} (hk₀ : k₀ ∈ PosOrthant 6) :
    ContDiffAt ℝ 2 ex664Theta k₀ := by
  have hk0 := posOrthant_ne_zero hk₀ 0; have hk1 := posOrthant_ne_zero hk₀ 1
  have hk2 := posOrthant_ne_zero hk₀ 2; have hk3 := posOrthant_ne_zero hk₀ 3
  have hk4 := posOrthant_ne_zero hk₀ 4; have hk5 := posOrthant_ne_zero hk₀ 5
  have hproj : ∀ j : Fin 6, ContDiffAt ℝ 2 (fun k : Fin 6 → ℝ ↦ k j) k₀ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j).contDiff.contDiffAt
  rw [contDiffAt_pi]; intro i; fin_cases i <;> dsimp [ex664Theta]
  · exact contDiffAt_const.div (hproj 0) hk0
  · exact contDiffAt_const.div (hproj 1) hk1
  · exact contDiffAt_const.div (hproj 2) hk2
  · exact (hproj 3).div ((hproj 2).mul (hproj 4)) (mul_ne_zero hk2 hk4)
  · exact (hproj 2).div (hproj 3) hk3
  · exact contDiffAt_const.div (hproj 5) hk5

private lemma contDiffAt_ex664ThetaInv {θ₀ : Fin 6 → ℝ} (hθ₀ : θ₀ ∈ PosOrthant 6) :
    ContDiffAt ℝ 1 ex664ThetaInv θ₀ := by
  have h0 := posOrthant_ne_zero hθ₀ 0; have h1 := posOrthant_ne_zero hθ₀ 1
  have h2 := posOrthant_ne_zero hθ₀ 2; have h3 := posOrthant_ne_zero hθ₀ 3
  have h4 := posOrthant_ne_zero hθ₀ 4; have h5 := posOrthant_ne_zero hθ₀ 5
  have hproj : ∀ j : Fin 6, ContDiffAt ℝ 1 (fun θ : Fin 6 → ℝ ↦ θ j) θ₀ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j).contDiff.contDiffAt
  rw [contDiffAt_pi]; intro i; fin_cases i <;> dsimp [ex664ThetaInv]
  · exact contDiffAt_const.div (hproj 0) h0
  · exact contDiffAt_const.div (hproj 1) h1
  · exact contDiffAt_const.div (hproj 2) h2
  · exact contDiffAt_const.div ((hproj 2).mul (hproj 4)) (mul_ne_zero h2 h4)
  · exact contDiffAt_const.div ((hproj 3).mul (hproj 4)) (mul_ne_zero h3 h4)
  · exact contDiffAt_const.div (hproj 5) h5

private lemma surjective_fderiv_ex664Theta {k₀ : Fin 6 → ℝ} (hk₀ : k₀ ∈ PosOrthant 6) :
    Function.Surjective (fderiv ℝ ex664Theta k₀) := by
  have hθ₀ : ex664Theta k₀ ∈ PosOrthant 6 := ex664Theta_mem_posOrthant hk₀
  have hcomp : (ex664Theta ∘ ex664ThetaInv) =ᶠ[𝓝 (ex664Theta k₀)] id := by
    filter_upwards [(isOpen_posOrthant 6).mem_nhds hθ₀] with θ hθ
    exact ex664Theta_right_inv hθ
  have h1 : DifferentiableAt ℝ ex664Theta (ex664ThetaInv (ex664Theta k₀)) := by
    rw [ex664Theta_left_inv hk₀]
    exact (contDiffAt_ex664Theta hk₀).differentiableAt (by norm_num)
  have h2 := (contDiffAt_ex664ThetaInv hθ₀).differentiableAt one_ne_zero
  have hid := ((h1.hasFDerivAt.comp (ex664Theta k₀) h2.hasFDerivAt).congr_of_eventuallyEq
    hcomp.symm).fderiv
  rw [ex664Theta_left_inv hk₀, fderiv_id] at hid
  intro y; refine ⟨fderiv ℝ ex664ThetaInv (ex664Theta k₀) y, ?_⟩
  simpa using DFunLike.congr_fun hid.symm y

/-- Polynomial alternative equations `\label{eq664}` for Example `\label{ex664}`:
$(\theta_5 \alpha + \theta_6 (1 - \alpha)\mu - K_1(1 - \alpha),\,
(\theta_1 \alpha^2 + \theta_2 \alpha + \theta_3 \alpha(1 - \alpha) +
\theta_4(1 - \alpha)^2)\mu - K_2 \alpha)$. -/
def ex664AltEq (K : Fin 2 → ℝ) (p : (Fin 2 → ℝ) × (Fin 6 → ℝ)) : Fin 2 → ℝ :=
  let α := p.1 0
  let μ := p.1 1
  let θ := p.2
  ![θ 4 * α + θ 5 * (1 - α) * μ - K 0 * (1 - α),
    (θ 0 * α ^ 2 + θ 1 * α + θ 2 * α * (1 - α) + θ 3 * (1 - α) ^ 2) * μ - K 1 * α]

theorem ex664AltEq_def (K : Fin 2 → ℝ) (p : (Fin 2 → ℝ) × (Fin 6 → ℝ)) :
    ex664AltEq K p =
      ![p.2 4 * p.1 0 + p.2 5 * (1 - p.1 0) * p.1 1 - K 0 * (1 - p.1 0),
        (p.2 0 * p.1 0 ^ 2 + p.2 1 * p.1 0 + p.2 2 * p.1 0 * (1 - p.1 0) +
          p.2 3 * (1 - p.1 0) ^ 2) * p.1 1 - K 1 * p.1 0] := by rfl

@[simp, grind =] theorem ex664AltEq_apply (K : Fin 2 → ℝ) (p : (Fin 2 → ℝ) × (Fin 6 → ℝ))
    (i : Fin 2) :
    ex664AltEq K p i =
      (![p.2 4 * p.1 0 + p.2 5 * (1 - p.1 0) * p.1 1 - K 0 * (1 - p.1 0),
         (p.2 0 * p.1 0 ^ 2 + p.2 1 * p.1 0 + p.2 2 * p.1 0 * (1 - p.1 0) +
           p.2 3 * (1 - p.1 0) ^ 2) * p.1 1 - K 1 * p.1 0] : Fin 2 → ℝ) i := by rfl

/-- Cubic $\alpha^3$-coefficient $p_3(K, \theta) = -(K_1 + \theta_5)(\theta_1 - \theta_3 +
\theta_4)$. -/
def ex664P3 (K : Fin 2 → ℝ) (θ : Fin 6 → ℝ) : ℝ := -(K 0 + θ 4) * (θ 0 - θ 2 + θ 3)
theorem ex664P3_def (K : Fin 2 → ℝ) (θ : Fin 6 → ℝ) :
    ex664P3 K θ = -(K 0 + θ 4) * (θ 0 - θ 2 + θ 3) := by rfl

/-- Cubic $\alpha^2$-coefficient $p_2(K, \theta)$. -/
def ex664P2 (K : Fin 2 → ℝ) (θ : Fin 6 → ℝ) : ℝ :=
  K 0 * (θ 0 - θ 2 + θ 3) - (K 0 + θ 4) * (θ 1 + θ 2 - 2 * θ 3) + K 1 * θ 5
theorem ex664P2_def (K : Fin 2 → ℝ) (θ : Fin 6 → ℝ) :
    ex664P2 K θ =
      K 0 * (θ 0 - θ 2 + θ 3) - (K 0 + θ 4) * (θ 1 + θ 2 - 2 * θ 3) + K 1 * θ 5 := by rfl

/-- Cubic $\alpha^1$-coefficient $p_1(K, \theta)$. -/
def ex664P1 (K : Fin 2 → ℝ) (θ : Fin 6 → ℝ) : ℝ :=
  K 0 * (θ 1 + θ 2 - 3 * θ 3) - θ 3 * θ 4 - K 1 * θ 5
theorem ex664P1_def (K : Fin 2 → ℝ) (θ : Fin 6 → ℝ) :
    ex664P1 K θ = K 0 * (θ 1 + θ 2 - 3 * θ 3) - θ 3 * θ 4 - K 1 * θ 5 := by rfl

/-- Cubic constant coefficient $p_0(K, \theta) = K_1 \theta_4$. -/
def ex664P0 (K : Fin 2 → ℝ) (θ : Fin 6 → ℝ) : ℝ := K 0 * θ 3
theorem ex664P0_def (K : Fin 2 → ℝ) (θ : Fin 6 → ℝ) :
    ex664P0 K θ = K 0 * θ 3 := by rfl

/-- Reduced cubic bifurcation map $f(\alpha, K, \theta) = p_3(K, \theta)\alpha^3 +
p_2(K, \theta)\alpha^2 + p_1(K, \theta)\alpha + p_0(K, \theta)$ obtained from `\label{eq664}` by
eliminating $\mu$ and clearing denominators. -/
def ex664Cubic (K : Fin 2 → ℝ) (p : (Fin 1 → ℝ) × (Fin 6 → ℝ)) : Fin 1 → ℝ :=
  fun _ ↦ ex664P3 K p.2 * p.1 0 ^ 3 + ex664P2 K p.2 * p.1 0 ^ 2 + ex664P1 K p.2 * p.1 0 +
    ex664P0 K p.2

theorem ex664Cubic_def (K : Fin 2 → ℝ) (p : (Fin 1 → ℝ) × (Fin 6 → ℝ)) :
    ex664Cubic K p =
      fun _ ↦ ex664P3 K p.2 * p.1 0 ^ 3 + ex664P2 K p.2 * p.1 0 ^ 2 + ex664P1 K p.2 * p.1 0 +
        ex664P0 K p.2 := by rfl

@[simp, grind =] theorem ex664Cubic_apply (K : Fin 2 → ℝ) (p : (Fin 1 → ℝ) × (Fin 6 → ℝ))
    (i : Fin 1) :
    ex664Cubic K p i =
      ex664P3 K p.2 * p.1 0 ^ 3 + ex664P2 K p.2 * p.1 0 ^ 2 + ex664P1 K p.2 * p.1 0 +
        ex664P0 K p.2 := by rfl

/-- Factored form of `ex664Cubic`. -/
theorem ex664Cubic_eq_factored (K : Fin 2 → ℝ) (α : ℝ) (θ : Fin 6 → ℝ) :
    ex664Cubic K (fun _ ↦ α, θ) 0 =
      (θ 0 * α ^ 2 + θ 1 * α + θ 2 * α * (1 - α) + θ 3 * (1 - α) ^ 2) *
          (K 0 * (1 - α) - θ 4 * α) -
        K 1 * θ 5 * α * (1 - α) := by
  simp only [ex664Cubic_apply, ex664P3_def, ex664P2_def, ex664P1_def, ex664P0_def]; ring

/-- Explicit solution $\mu = \phi(\alpha, K, \theta) = \frac{K_1(1 - \alpha) - \theta_5 \alpha}
{\theta_6(1 - \alpha)}$ of the first equation of `\label{eq664}`. -/
def ex664MuPhi (K : Fin 2 → ℝ) (α : ℝ) (θ : Fin 6 → ℝ) : ℝ :=
  (K 0 * (1 - α) - θ 4 * α) / (θ 5 * (1 - α))

theorem ex664MuPhi_def (K : Fin 2 → ℝ) (α : ℝ) (θ : Fin 6 → ℝ) :
    ex664MuPhi K α θ = (K 0 * (1 - α) - θ 4 * α) / (θ 5 * (1 - α)) := by rfl

/-- Any zero of `ex664Cubic K` on $(0, 1) \times \mathbb{R}^2_+ \times \mathbb{R}^6_+$ yields a
strictly positive $\mu_0 = \phi(\alpha_0, K, \theta_0) > 0$ and solves `\label{eq664}`. -/
theorem ex664_mu_pos_of_cubic_eq_zero {K : Fin 2 → ℝ} (hK : K ∈ PosOrthant 2)
    {α₀ : ℝ} (hα₀_0 : 0 < α₀) (hα₀_1 : α₀ < 1) {θ₀ : Fin 6 → ℝ} (hθ₀ : θ₀ ∈ PosOrthant 6)
    (hzero : ex664Cubic K (fun _ ↦ α₀, θ₀) = 0) :
    0 < ex664MuPhi K α₀ θ₀ ∧ ex664AltEq K (![α₀, ex664MuPhi K α₀ θ₀], θ₀) = 0 := by
  have h1a : 0 < 1 - α₀ := sub_pos.mpr hα₀_1
  have hQ : 0 < θ₀ 0 * α₀ ^ 2 + θ₀ 1 * α₀ + θ₀ 2 * α₀ * (1 - α₀) + θ₀ 3 * (1 - α₀) ^ 2 := by
    have h0 := mem_posOrthant_iff.mp hθ₀ 0; have h1 := mem_posOrthant_iff.mp hθ₀ 1
    have h2 := mem_posOrthant_iff.mp hθ₀ 2; have h3 := mem_posOrthant_iff.mp hθ₀ 3
    positivity
  have hK1 : 0 < K 1 := mem_posOrthant_iff.mp hK 1
  have hθ5 : 0 < θ₀ 5 := mem_posOrthant_iff.mp hθ₀ 5
  have hf0 : ex664Cubic K (fun _ ↦ α₀, θ₀) 0 = 0 := congrFun hzero 0
  rw [ex664Cubic_eq_factored] at hf0
  have hQL : (θ₀ 0 * α₀ ^ 2 + θ₀ 1 * α₀ + θ₀ 2 * α₀ * (1 - α₀) + θ₀ 3 * (1 - α₀) ^ 2) *
      (K 0 * (1 - α₀) - θ₀ 4 * α₀) = K 1 * θ₀ 5 * α₀ * (1 - α₀) := by linarith
  have hL_pos : 0 < K 0 * (1 - α₀) - θ₀ 4 * α₀ := by
    nlinarith [mul_pos (mul_pos hK1 hθ5) (mul_pos hα₀_0 h1a)]
  have hmu_pos : 0 < ex664MuPhi K α₀ θ₀ := div_pos hL_pos (mul_pos hθ5 h1a)
  refine ⟨hmu_pos, ?_⟩
  ext i; fin_cases i
  · change θ₀ 4 * α₀ + θ₀ 5 * (1 - α₀) * ex664MuPhi K α₀ θ₀ - K 0 * (1 - α₀) = 0
    rw [ex664MuPhi_def]; field_simp [hθ5.ne', h1a.ne']; ring
  · change (θ₀ 0 * α₀ ^ 2 + θ₀ 1 * α₀ + θ₀ 2 * α₀ * (1 - α₀) + θ₀ 3 * (1 - α₀) ^ 2) *
        ex664MuPhi K α₀ θ₀ - K 1 * α₀ = 0
    rw [ex664MuPhi_def]
    field_simp [hθ5.ne', h1a.ne']
    linarith [hQL]

end AltEqAndCubic

/-! ## Explicit Derivative Formulas for `ex664Cubic` -/

section CubicDerivatives

/-- First $\alpha$-derivative $f_\alpha(\alpha, K, \theta)$ of `ex664Cubic`. -/
def ex664CubicDAlpha (K : Fin 2 → ℝ) (α : ℝ) (θ : Fin 6 → ℝ) : ℝ :=
  3 * ex664P3 K θ * α ^ 2 + 2 * ex664P2 K θ * α + ex664P1 K θ

theorem ex664CubicDAlpha_def (K : Fin 2 → ℝ) (α : ℝ) (θ : Fin 6 → ℝ) :
    ex664CubicDAlpha K α θ = 3 * ex664P3 K θ * α ^ 2 + 2 * ex664P2 K θ * α + ex664P1 K θ := by
  rfl

/-- Second $\alpha$-derivative $f_{\alpha\alpha}(\alpha, K, \theta)$ of `ex664Cubic`. -/
def ex664CubicDAlpha2 (K : Fin 2 → ℝ) (α : ℝ) (θ : Fin 6 → ℝ) : ℝ :=
  6 * ex664P3 K θ * α + 2 * ex664P2 K θ

theorem ex664CubicDAlpha2_def (K : Fin 2 → ℝ) (α : ℝ) (θ : Fin 6 → ℝ) :
    ex664CubicDAlpha2 K α θ = 6 * ex664P3 K θ * α + 2 * ex664P2 K θ := by rfl

/-- Third $\alpha$-derivative $f_{\alpha\alpha\alpha}(\alpha, K, \theta) = 6 p_3(K, \theta)$ of
`ex664Cubic`. -/
def ex664CubicDAlpha3 (K : Fin 2 → ℝ) (θ : Fin 6 → ℝ) : ℝ := 6 * ex664P3 K θ

theorem ex664CubicDAlpha3_def (K : Fin 2 → ℝ) (θ : Fin 6 → ℝ) :
    ex664CubicDAlpha3 K θ = 6 * ex664P3 K θ := by rfl

/-- Explicit $\theta$-partial derivatives $(f_{\theta_1}, \dots, f_{\theta_6})$ of
`ex664Cubic`. -/
def ex664CubicDTheta (K : Fin 2 → ℝ) (α : ℝ) (θ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let L := K 0 * (1 - α) - θ 4 * α
  let Q := θ 0 * α ^ 2 + θ 1 * α + θ 2 * α * (1 - α) + θ 3 * (1 - α) ^ 2
  ![α ^ 2 * L, α * L, α * (1 - α) * L, (1 - α) ^ 2 * L, -α * Q, -K 1 * α * (1 - α)]

@[simp, grind =] theorem ex664CubicDTheta_apply (K : Fin 2 → ℝ) (α : ℝ) (θ : Fin 6 → ℝ)
    (i : Fin 6) :
    ex664CubicDTheta K α θ i =
      (let L := K 0 * (1 - α) - θ 4 * α
       let Q := θ 0 * α ^ 2 + θ 1 * α + θ 2 * α * (1 - α) + θ 3 * (1 - α) ^ 2
       ![α ^ 2 * L, α * L, α * (1 - α) * L, (1 - α) ^ 2 * L, -α * Q,
         -K 1 * α * (1 - α)] : Fin 6 → ℝ) i := by rfl

/-- Explicit mixed partial derivatives $(f_{\alpha\theta_1}, \dots, f_{\alpha\theta_6})$ of
`ex664Cubic`. -/
def ex664CubicDAlphaTheta (K : Fin 2 → ℝ) (α : ℝ) (θ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let L := K 0 * (1 - α) - θ 4 * α
  let Q := θ 0 * α ^ 2 + θ 1 * α + θ 2 * α * (1 - α) + θ 3 * (1 - α) ^ 2
  let Qa := 2 * θ 0 * α + θ 1 + θ 2 * (1 - 2 * α) - 2 * θ 3 * (1 - α)
  ![2 * α * L - α ^ 2 * (K 0 + θ 4),
    L - α * (K 0 + θ 4),
    (1 - 2 * α) * L - α * (1 - α) * (K 0 + θ 4),
    -2 * (1 - α) * L - (1 - α) ^ 2 * (K 0 + θ 4),
    -Q - α * Qa,
    -K 1 * (1 - 2 * α)]

@[simp, grind =] theorem ex664CubicDAlphaTheta_apply (K : Fin 2 → ℝ) (α : ℝ) (θ : Fin 6 → ℝ)
    (i : Fin 6) :
    ex664CubicDAlphaTheta K α θ i =
      (let L := K 0 * (1 - α) - θ 4 * α
       let Q := θ 0 * α ^ 2 + θ 1 * α + θ 2 * α * (1 - α) + θ 3 * (1 - α) ^ 2
       let Qa := 2 * θ 0 * α + θ 1 + θ 2 * (1 - 2 * α) - 2 * θ 3 * (1 - α)
       ![2 * α * L - α ^ 2 * (K 0 + θ 4),
         L - α * (K 0 + θ 4),
         (1 - 2 * α) * L - α * (1 - α) * (K 0 + θ 4),
         -2 * (1 - α) * L - (1 - α) ^ 2 * (K 0 + θ 4),
         -Q - α * Qa,
         -K 1 * (1 - 2 * α)] : Fin 6 → ℝ) i := by rfl

private lemma contDiffAt_ex664Cubic (K : Fin 2 → ℝ) (p₀ : (Fin 1 → ℝ) × (Fin 6 → ℝ)) :
    ContDiffAt ℝ 3 (ex664Cubic K) p₀ := by
  rw [contDiffAt_pi]; intro _
  have ha : ContDiff ℝ 3 (fun p : (Fin 1 → ℝ) × (Fin 6 → ℝ) ↦ p.1 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 6 → ℝ))).contDiff
  have ht : ∀ j : Fin 6, ContDiff ℝ 3 (fun p : (Fin 1 → ℝ) × (Fin 6 → ℝ) ↦ p.2 j) := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 6 → ℝ))).contDiff
  have hQ : ContDiff ℝ 3 (fun p : (Fin 1 → ℝ) × (Fin 6 → ℝ) ↦
      p.2 0 * p.1 0 ^ 2 + p.2 1 * p.1 0 + p.2 2 * p.1 0 * (1 - p.1 0) +
        p.2 3 * (1 - p.1 0) ^ 2) :=
    ((((ht 0).mul (ha.pow 2)).add ((ht 1).mul ha)).add
      (((ht 2).mul ha).mul (contDiff_const.sub ha))).add
      ((ht 3).mul ((contDiff_const.sub ha).pow 2))
  have hL : ContDiff ℝ 3 (fun p : (Fin 1 → ℝ) × (Fin 6 → ℝ) ↦
      K 0 * (1 - p.1 0) - p.2 4 * p.1 0) :=
    (contDiff_const.mul (contDiff_const.sub ha)).sub ((ht 4).mul ha)
  have h5 : ContDiff ℝ 3 (fun p : (Fin 1 → ℝ) × (Fin 6 → ℝ) ↦
      K 1 * p.2 5 * p.1 0 * (1 - p.1 0)) :=
    (((contDiff_const.mul (ht 5)).mul ha).mul (contDiff_const.sub ha))
  have htot := ((hQ.mul hL).sub h5).contDiffAt (x := p₀)
  refine htot.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
  exact ex664Cubic_eq_factored K (p.1 0) p.2

private lemma ex664Cubic_hasDerivAt (K : Fin 2 → ℝ) (θ : Fin 6 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ex664Cubic K (fun _ ↦ s, θ) 0) (ex664CubicDAlpha K t θ) t := by
  have hid := hasDerivAt_id' t
  have h3 := (hasDerivAt_pow 3 t).const_mul (ex664P3 K θ)
  have h2 := (hasDerivAt_pow 2 t).const_mul (ex664P2 K θ)
  have h1 := hid.const_mul (ex664P1 K θ)
  have h0 := hasDerivAt_const t (ex664P0 K θ)
  have h := ((h3.fun_add h2).fun_add h1).fun_add h0
  exact h.congr_deriv (by dsimp [ex664CubicDAlpha]; ring)

/-- State Jacobian of `ex664Cubic K` equals $f_\alpha(\alpha_0, K, \theta_0) \cdot \mathrm{id}$. -/
theorem ex664Cubic_stateJac_eq (K : Fin 2 → ℝ) (α₀ : Fin 1 → ℝ) (θ₀ : Fin 6 → ℝ) :
    stateJac (ex664Cubic K) (α₀, θ₀) =
      ex664CubicDAlpha K (α₀ 0) θ₀ • ContinuousLinearMap.id ℝ (Fin 1 → ℝ) :=
  fin1_stateJac_eq_of_hasDerivAt (ex664Cubic_hasDerivAt K θ₀ (α₀ 0))

/-- Condition B0 characterization for `ex664Cubic K`: `SatisfiesB0` holds iff $f_\alpha = 0$. -/
theorem ex664Cubic_satisfiesB0_iff (K : Fin 2 → ℝ) (α₀ : Fin 1 → ℝ) (θ₀ : Fin 6 → ℝ) :
    SatisfiesB0 (ex664Cubic K) (α₀, θ₀) ↔ ex664CubicDAlpha K (α₀ 0) θ₀ = 0 := by
  have hJ : stateJac (ex664Cubic K) (α₀, θ₀) = 0 ↔ ex664CubicDAlpha K (α₀ 0) θ₀ = 0 := by
    rw [ex664Cubic_stateJac_eq]
    exact ⟨fun h ↦ by simpa using congrFun (congrArg (fun L : _ →L[ℝ] _ ↦ L 1) h) 0,
      fun h ↦ by rw [h, zero_smul]⟩
  rw [← hJ]; constructor
  · intro hB0
    have hker : LinearMap.ker (stateJac (ex664Cubic K) (α₀, θ₀)).toLinearMap = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((satisfiesB0_iff.mp hB0).trans (by simp))
    ext v i; exact congrFun (hker ▸ trivial : v ∈ LinearMap.ker _) i
  · intro h0; exact (satisfiesB1_of_stateJac_eq_zero_fin1 h0).satisfiesB0

/-- Exact diagonal quadratic and cubic Taylor forms of `ex664Cubic K`. -/
theorem ex664Cubic_quad_cubic (K : Fin 2 → ℝ) (α₀ : Fin 1 → ℝ) (θ₀ : Fin 6 → ℝ) :
    quadForm (ex664Cubic K) (α₀, θ₀) (fun _ ↦ 1) (fun _ ↦ 1) 0 =
        ex664CubicDAlpha2 K (α₀ 0) θ₀ ∧
      cubicForm (ex664Cubic K) (α₀, θ₀) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 =
        ex664CubicDAlpha3 K θ₀ := by
  let q : Fin 1 → ℝ := fun _ ↦ 1
  have hcd3 : ContDiffAt ℝ 3 (fun y : Fin 1 → ℝ ↦ ex664Cubic K (y, θ₀)) α₀ :=
    (contDiffAt_ex664Cubic K (α₀, θ₀)).comp α₀ (contDiffAt_id.prodMk contDiffAt_const)
  have hslice : (fun t : ℝ ↦ ex664Cubic K (α₀ + t • q, θ₀)) =
      fun t : ℝ ↦ fun _ : Fin 1 ↦ ex664Cubic K (fun _ ↦ α₀ 0 + t, θ₀) 0 := by
    ext t i; rw [Fin.eq_zero i]; simp [ex664Cubic_apply, q]
  let ψ : ℝ → ℝ := fun t ↦ ex664Cubic K (fun _ ↦ α₀ 0 + t, θ₀) 0
  let ψ' : ℝ → ℝ := fun t ↦ ex664CubicDAlpha K (α₀ 0 + t) θ₀
  let ψ'' : ℝ → ℝ := fun t ↦ ex664CubicDAlpha2 K (α₀ 0 + t) θ₀
  have h1 : ∀ t, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    simpa [ψ, ψ', Function.comp_def] using (ex664Cubic_hasDerivAt K θ₀ (α₀ 0 + t)).comp t
      (by simpa using (hasDerivAt_id t).const_add (α₀ 0) : HasDerivAt (fun s ↦ α₀ 0 + s) 1 t)
  have h2 : ∀ t, HasDerivAt ψ' (ψ'' t) t := fun t ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ α₀ 0 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (α₀ 0)
    exact ((((hl.pow 2).const_mul (3 * ex664P3 K θ₀)).fun_add
      (hl.const_mul (2 * ex664P2 K θ₀))).fun_add (hasDerivAt_const t (ex664P1 K θ₀))).congr_deriv
      (by dsimp [ψ'', ex664CubicDAlpha2]; ring)
  have h3 : HasDerivAt ψ'' (ex664CubicDAlpha3 K θ₀) 0 := by
    have hl : HasDerivAt (fun s : ℝ ↦ α₀ 0 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (α₀ 0)
    exact ((hl.const_mul (6 * ex664P3 K θ₀)).fun_add
      (hasDerivAt_const 0 (2 * ex664P2 K θ₀))).congr_deriv
      (by dsimp [ex664CubicDAlpha3]; ring)
  refine ⟨?_, ?_⟩
  · rw [quadForm_diag_eq_iteratedDeriv_two (hcd3.of_le (by norm_num)) q, hslice]
    exact congrFun (fin1_iteratedDeriv_two h1 (by simpa [ψ''] using h2 0)) 0
  · rw [cubicForm_diag_eq_iteratedDeriv_three hcd3 q, hslice]
    exact congrFun (fin1_iteratedDeriv_three h1 h2 h3) 0

/-- Exact $\theta$-partial derivatives of `ex664Cubic K` at `(α₀, θ₀)`. -/
theorem ex664Cubic_paramPartial (K : Fin 2 → ℝ) (α₀ : Fin 1 → ℝ) (θ₀ : Fin 6 → ℝ) (i : Fin 6) :
    paramPartial (ex664Cubic K) (α₀, θ₀) i 0 = ex664CubicDTheta K (α₀ 0) θ₀ i := by
  let a := α₀ 0
  let L := K 0 * (1 - a) - θ₀ 4 * a
  let Q := θ₀ 0 * a ^ 2 + θ₀ 1 * a + θ₀ 2 * a * (1 - a) + θ₀ 3 * (1 - a) ^ 2
  let p : Fin 6 → (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  let Φ : (Fin 6 → ℝ) →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦
    (a ^ 2 * L) • p 0 + (a * L) • p 1 + (a * (1 - a) * L) • p 2 + ((1 - a) ^ 2 * L) • p 3 +
      (-a * Q) • p 4 + (-K 1 * a * (1 - a)) • p 5
  let Lc : (Fin 6 → ℝ) →L[ℝ] ℝ := (-a) • p 4
  let Qc : (Fin 6 → ℝ) →L[ℝ] ℝ :=
    (a ^ 2) • p 0 + a • p 1 + (a * (1 - a)) • p 2 + ((1 - a) ^ 2) • p 3
  let c5 : (Fin 6 → ℝ) →L[ℝ] ℝ := (-K 1 * a * (1 - a)) • p 5
  have hQ : HasFDerivAt (fun θ : Fin 6 → ℝ ↦
      θ 0 * a ^ 2 + θ 1 * a + θ 2 * a * (1 - a) + θ 3 * (1 - a) ^ 2) Qc θ₀ :=
    Qc.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ by
      simp [Qc, p]; ring)
  have hL : HasFDerivAt (fun θ : Fin 6 → ℝ ↦ K 0 * (1 - a) - θ 4 * a) Lc θ₀ :=
    (Lc.hasFDerivAt.const_add (K 0 * (1 - a))).congr_of_eventuallyEq
      (Eventually.of_forall fun θ ↦ by simp [Lc, p]; ring)
  have hmul := (hQ.mul hL).add c5.hasFDerivAt
  have hpi : HasFDerivAt (fun θ : Fin 6 → ℝ ↦ ex664Cubic K (α₀, θ)) Φ θ₀ := by
    refine hasFDerivAt_pi.mpr fun _ ↦ hmul.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ?_)
      |>.congr_fderiv ?_
    · change ex664Cubic K (α₀, θ) 0 = _
      rw [show α₀ = fun _ ↦ a from funext fun j ↦ by rw [Fin.eq_zero j],
        ex664Cubic_eq_factored]
      simp [c5, p]; ring
    · ext v; simp [Qc, Lc, c5, Q, L, p]; ring
  rw [paramPartial_def, paramDeriv_def, hpi.fderiv]
  fin_cases i <;> simp [Φ, p, ex664CubicDTheta_apply, L, Q, a]

/-- Exact directional mixed derivative $\mathcal{D}[f_\alpha](1)$ of `ex664Cubic K`. -/
theorem ex664Cubic_dirParamStateJac (K : Fin 2 → ℝ) (α₀ : Fin 1 → ℝ) (θ₀ : Fin 6 → ℝ)
    (i j : Fin 6) (K₁ K₂ : ℝ) :
    dirParamStateJac (ex664Cubic K) (α₀, θ₀) i j K₁ K₂ (fun _ ↦ 1) 0 =
      K₁ * ex664CubicDAlphaTheta K (α₀ 0) θ₀ i +
        K₂ * ex664CubicDAlphaTheta K (α₀ 0) θ₀ j := by
  let a := α₀ 0
  let L := K 0 * (1 - a) - θ₀ 4 * a
  let Q := θ₀ 0 * a ^ 2 + θ₀ 1 * a + θ₀ 2 * a * (1 - a) + θ₀ 3 * (1 - a) ^ 2
  let Qa := 2 * θ₀ 0 * a + θ₀ 1 + θ₀ 2 * (1 - 2 * a) - 2 * θ₀ 3 * (1 - a)
  let p : Fin 6 → (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  let Ψ : (Fin 6 → ℝ) →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦
    (2 * a * L - a ^ 2 * (K 0 + θ₀ 4)) • p 0 +
      (L - a * (K 0 + θ₀ 4)) • p 1 +
      ((1 - 2 * a) * L - a * (1 - a) * (K 0 + θ₀ 4)) • p 2 +
      (-2 * (1 - a) * L - (1 - a) ^ 2 * (K 0 + θ₀ 4)) • p 3 +
      (-Q - a * Qa) • p 4 +
      (-K 1 * (1 - 2 * a)) • p 5
  let Lc : (Fin 6 → ℝ) →L[ℝ] ℝ := (-a) • p 4
  let Qc : (Fin 6 → ℝ) →L[ℝ] ℝ :=
    (a ^ 2) • p 0 + a • p 1 + (a * (1 - a)) • p 2 + ((1 - a) ^ 2) • p 3
  let Qac : (Fin 6 → ℝ) →L[ℝ] ℝ :=
    (2 * a) • p 0 + p 1 + (1 - 2 * a) • p 2 + (-2 * (1 - a)) • p 3
  let cK4 : (Fin 6 → ℝ) →L[ℝ] ℝ := p 4
  let c5a : (Fin 6 → ℝ) →L[ℝ] ℝ := (-K 1 * (1 - 2 * a)) • p 5
  have hQ : HasFDerivAt (fun θ : Fin 6 → ℝ ↦
      θ 0 * a ^ 2 + θ 1 * a + θ 2 * a * (1 - a) + θ 3 * (1 - a) ^ 2) Qc θ₀ :=
    Qc.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ by simp [Qc, p]; ring)
  have hQa : HasFDerivAt (fun θ : Fin 6 → ℝ ↦
      2 * θ 0 * a + θ 1 + θ 2 * (1 - 2 * a) - 2 * θ 3 * (1 - a)) Qac θ₀ :=
    Qac.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ by simp [Qac, p]; ring)
  have hL : HasFDerivAt (fun θ : Fin 6 → ℝ ↦ K 0 * (1 - a) - θ 4 * a) Lc θ₀ :=
    (Lc.hasFDerivAt.const_add (K 0 * (1 - a))).congr_of_eventuallyEq
      (Eventually.of_forall fun θ ↦ by simp [Lc, p]; ring)
  have hK4 : HasFDerivAt (fun θ : Fin 6 → ℝ ↦ K 0 + θ 4) cK4 θ₀ :=
    (cK4.hasFDerivAt.const_add (K 0)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have htot := ((hQa.mul hL).sub (hQ.mul hK4)).add c5a.hasFDerivAt
  have hpi : HasFDerivAt (fun θ : Fin 6 → ℝ ↦ stateJac (ex664Cubic K) (α₀, θ) (fun _ ↦ 1))
      Ψ θ₀ := by
    refine hasFDerivAt_pi.mpr fun _ ↦ htot.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ?_)
      |>.congr_fderiv ?_
    · rw [ex664Cubic_stateJac_eq]
      simp only [ex664CubicDAlpha_def, ex664P3_def, ex664P2_def, ex664P1_def]
      simp [a, c5a, p]; ring
    · ext v; simp [Qc, Lc, Qac, cK4, c5a, Q, Qa, L, p]; ring
  rw [dirParamStateJac_def, hpi.fderiv]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcomp : ∀ r : Fin 6, Ψ (Pi.single r 1) 0 = ex664CubicDAlphaTheta K a θ₀ r := fun r ↦ by
    fin_cases r <;> simp [Ψ, p, ex664CubicDAlphaTheta_apply, L, Q, Qa, a]
  rw [hcomp i, hcomp j]

/-- Exact derivative characterizations of B2, B3, B4, and B5 for `ex664Cubic K` when B0 holds. -/
theorem ex664Cubic_conditions_iff (K : Fin 2 → ℝ) (α₀ : Fin 1 → ℝ) (θ₀ : Fin 6 → ℝ)
    (hB0 : ex664CubicDAlpha K (α₀ 0) θ₀ = 0) :
    (SatisfiesB2 (ex664Cubic K) (α₀, θ₀) ↔ ex664CubicDAlpha2 K (α₀ 0) θ₀ = 0) ∧
    (∀ i : Fin 6, SatisfiesB3By (ex664Cubic K) (α₀, θ₀) i ↔
      ex664CubicDTheta K (α₀ 0) θ₀ i ≠ 0) ∧
    (ex664CubicDAlpha2 K (α₀ 0) θ₀ = 0 →
      (SatisfiesB4 (ex664Cubic K) (α₀, θ₀) ↔ ex664CubicDAlpha3 K θ₀ ≠ 0) ∧
      (∀ i j : Fin 6, SatisfiesB5By (ex664Cubic K) (α₀, θ₀) i j ↔
        ex664CubicDAlphaTheta K (α₀ 0) θ₀ i * ex664CubicDTheta K (α₀ 0) θ₀ j -
          ex664CubicDAlphaTheta K (α₀ 0) θ₀ j * ex664CubicDTheta K (α₀ 0) θ₀ i ≠ 0)) := by
  have hJ : stateJac (ex664Cubic K) (α₀, θ₀) = 0 := by
    rw [ex664Cubic_stateJac_eq, hB0, zero_smul]
  have hrg : LinearMap.range (stateJac (ex664Cubic K) (α₀, θ₀)).toLinearMap = ⊥ := by
    ext y; simp [hJ]
  have hB2_iff : SatisfiesB2 (ex664Cubic K) (α₀, θ₀) ↔ ex664CubicDAlpha2 K (α₀ 0) θ₀ = 0 := by
    rw [fin1_satisfiesB2_iff_quadForm_eq_zero hJ, (ex664Cubic_quad_cubic K α₀ θ₀).1]
  have hB3_iff : ∀ i : Fin 6, SatisfiesB3By (ex664Cubic K) (α₀, θ₀) i ↔
      ex664CubicDTheta K (α₀ 0) θ₀ i ≠ 0 := fun i ↦ by
    rw [satisfiesB3By_iff, hrg, Submodule.mem_bot, ne_eq, funext_iff, Fin.forall_fin_one,
      Pi.zero_apply, ex664Cubic_paramPartial]
  refine ⟨hB2_iff, hB3_iff, fun hB2_val ↦ ⟨?_, ?_⟩⟩
  · have hB2 : SatisfiesB2 (ex664Cubic K) (α₀, θ₀) := hB2_iff.mpr hB2_val
    rw [fin1_satisfiesB4_iff_cubicForm_ne_zero hJ hB2, (ex664Cubic_quad_cubic K α₀ θ₀).2]
  · intro i j
    have hqq0 : quadForm (ex664Cubic K) (α₀, θ₀) (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
      ext l; rw [Fin.eq_zero l, Pi.zero_apply, (ex664Cubic_quad_cubic K α₀ θ₀).1, hB2_val]
    let d1 := ex664CubicDTheta K (α₀ 0) θ₀ i
    let d2 := ex664CubicDTheta K (α₀ 0) θ₀ j
    let m1 := ex664CubicDAlphaTheta K (α₀ 0) θ₀ i
    let m2 := ex664CubicDAlphaTheta K (α₀ 0) θ₀ j
    have hquad0 : ∀ q h : Fin 1 → ℝ, quadForm (ex664Cubic K) (α₀, θ₀) q h = 0 := fun q h ↦ by
      have hq : q = q 0 • (fun _ : Fin 1 ↦ 1) := funext fun l ↦ by rw [Fin.eq_zero l]; simp
      have hh : h = h 0 • (fun _ : Fin 1 ↦ 1) := funext fun l ↦ by rw [Fin.eq_zero l]; simp
      rw [hq, hh, quadForm_smul_left, quadForm_smul_right, hqq0, smul_zero, smul_zero]
    have hdir_iff (K₁ K₂ : ℝ) :
        dirParamDeriv (ex664Cubic K) (α₀, θ₀) i j K₁ K₂ ∈
          LinearMap.range (stateJac (ex664Cubic K) (α₀, θ₀)).toLinearMap ↔
        K₁ * d1 + K₂ * d2 = 0 := by
      rw [hrg, Submodule.mem_bot, funext_iff, Fin.forall_fin_one]
      simp [dirParamDeriv_def, ex664Cubic_paramPartial, d1, d2]
    have hstep (K₁ K₂ : ℝ) :
        (dirParamDeriv (ex664Cubic K) (α₀, θ₀) i j K₁ K₂ ∉
            LinearMap.range (stateJac (ex664Cubic K) (α₀, θ₀)).toLinearMap ∨
          dirParamDeriv (ex664Cubic K) (α₀, θ₀) i j K₁ K₂ ∈
            LinearMap.range (stateJac (ex664Cubic K) (α₀, θ₀)).toLinearMap ∧
          ∀ q ∈ LinearMap.ker (stateJac (ex664Cubic K) (α₀, θ₀)).toLinearMap, q ≠ 0 →
            ∀ h : Fin 1 → ℝ,
              stateJac (ex664Cubic K) (α₀, θ₀) h =
                dirParamDeriv (ex664Cubic K) (α₀, θ₀) i j K₁ K₂ →
              dirParamStateJac (ex664Cubic K) (α₀, θ₀) i j K₁ K₂ q -
                quadForm (ex664Cubic K) (α₀, θ₀) q h ∉
                  LinearMap.range (stateJac (ex664Cubic K) (α₀, θ₀)).toLinearMap) ↔
        K₁ * d1 + K₂ * d2 ≠ 0 ∨ K₁ * m1 + K₂ * m2 ≠ 0 := by
      rw [hdir_iff]
      constructor
      · rintro (hne | ⟨heq, hfor⟩)
        · exact Or.inl hne
        · refine Or.inr ?_
          have hzero : dirParamDeriv (ex664Cubic K) (α₀, θ₀) i j K₁ K₂ = 0 := by
            rw [← Submodule.mem_bot (R := ℝ), ← hrg]; exact (hdir_iff K₁ K₂).mpr heq
          have hnot := hfor (fun _ : Fin 1 ↦ (1 : ℝ)) (by simp [hJ])
            (fun h ↦ one_ne_zero (congrFun h 0)) 0 (by rw [map_zero, hzero])
          rwa [hquad0, sub_zero, hrg, Submodule.mem_bot, funext_iff, Fin.forall_fin_one,
            Pi.zero_apply, ex664Cubic_dirParamStateJac] at hnot
      · rintro (hne | hne)
        · exact Or.inl hne
        · by_cases hd0 : K₁ * d1 + K₂ * d2 = 0
          · refine Or.inr ⟨hd0, fun q _ hq_ne h _ ↦ ?_⟩
            rw [hquad0, sub_zero, hrg, Submodule.mem_bot, funext_iff, Fin.forall_fin_one,
              Pi.zero_apply]
            have hq : q = q 0 • (fun _ : Fin 1 ↦ (1 : ℝ)) :=
              funext fun l ↦ by rw [Fin.eq_zero l]; simp
            have hq0 : q 0 ≠ 0 := fun hz ↦ hq_ne (funext fun l ↦ by rw [Fin.eq_zero l]; exact hz)
            rw [hq, dirParamStateJac_smul_right, Pi.smul_apply, smul_eq_mul,
              ex664Cubic_dirParamStateJac]
            exact mul_ne_zero hq0 hne
          · exact Or.inl hd0
    rw [satisfiesB5By_iff]
    simp only [hstep]
    constructor
    · intro hB5 hdet0
      by_cases hd : d1 = 0 ∧ d2 = 0
      · by_cases hm : m1 = 0 ∧ m2 = 0
        · obtain hne | hne := hB5 1 0 (by simp) <;> apply hne <;>
            simp [hd.1, hd.2, hm.1, hm.2]
        · have hne0 : (-m2, m1) ≠ (0, 0) := fun hp ↦
            hm ⟨by simpa using congrArg Prod.snd hp, by simpa using congrArg Prod.fst hp⟩
          obtain hne | hne := hB5 (-m2) m1 hne0 <;> apply hne
          · simp [hd.1, hd.2]
          · ring
      · have hne0 : (-d2, d1) ≠ (0, 0) := fun hp ↦
          hd ⟨by simpa using congrArg Prod.snd hp, by simpa using congrArg Prod.fst hp⟩
        obtain hne | hne := hB5 (-d2) d1 hne0 <;> apply hne
        · ring
        · linear_combination -hdet0
    · intro hdet K₁ K₂ hK; by_contra hnot; push Not at hnot
      have hk1 : (m1 * d2 - m2 * d1) * K₁ = 0 := by linear_combination d2 * hnot.2 - m2 * hnot.1
      have hk2 : (m1 * d2 - m2 * d1) * K₂ = 0 := by linear_combination -d1 * hnot.2 + m1 * hnot.1
      exact hK (Prod.ext ((mul_eq_zero.mp hk1).resolve_left hdet)
        ((mul_eq_zero.mp hk2).resolve_left hdet))

/-- Automatic parameter unfolding for `ex664Cubic K` at any zero on $(0, 1) \times \mathbb{R}^2_+
\times \mathbb{R}^6_+$: $f_{\theta_2} > 0$ (hence every nondegenerate fold is unfolded by
$\theta_2$) and $f_{\alpha\theta_1} f_{\theta_2} - f_{\alpha\theta_2} f_{\theta_1} = \alpha_0^2
L^2 > 0$ (hence every nondegenerate cusp is unfolded by $(\theta_1, \theta_2)$). -/
theorem ex664Cubic_auto_unfolding {K : Fin 2 → ℝ} (hK : K ∈ PosOrthant 2)
    {α₀ : ℝ} (hα₀_0 : 0 < α₀) (hα₀_1 : α₀ < 1) {θ₀ : Fin 6 → ℝ} (hθ₀ : θ₀ ∈ PosOrthant 6)
    (hzero : ex664Cubic K (fun _ ↦ α₀, θ₀) = 0) :
    0 < ex664CubicDTheta K α₀ θ₀ 1 ∧
      0 < ex664CubicDAlphaTheta K α₀ θ₀ 0 * ex664CubicDTheta K α₀ θ₀ 1 -
        ex664CubicDAlphaTheta K α₀ θ₀ 1 * ex664CubicDTheta K α₀ θ₀ 0 := by
  have h1a : 0 < 1 - α₀ := sub_pos.mpr hα₀_1
  have hQ : 0 < θ₀ 0 * α₀ ^ 2 + θ₀ 1 * α₀ + θ₀ 2 * α₀ * (1 - α₀) + θ₀ 3 * (1 - α₀) ^ 2 := by
    have h0 := mem_posOrthant_iff.mp hθ₀ 0; have h1 := mem_posOrthant_iff.mp hθ₀ 1
    have h2 := mem_posOrthant_iff.mp hθ₀ 2; have h3 := mem_posOrthant_iff.mp hθ₀ 3
    positivity
  have hK1 : 0 < K 1 := mem_posOrthant_iff.mp hK 1
  have hθ5 : 0 < θ₀ 5 := mem_posOrthant_iff.mp hθ₀ 5
  have hf0 : ex664Cubic K (fun _ ↦ α₀, θ₀) 0 = 0 := congrFun hzero 0
  rw [ex664Cubic_eq_factored] at hf0
  have hL_pos : 0 < K 0 * (1 - α₀) - θ₀ 4 * α₀ := by
    nlinarith [mul_pos (mul_pos hK1 hθ5) (mul_pos hα₀_0 h1a)]
  refine ⟨?_, ?_⟩
  · simp only [ex664CubicDTheta_apply]; exact mul_pos hα₀_0 hL_pos
  · have hex : ex664CubicDAlphaTheta K α₀ θ₀ 0 * ex664CubicDTheta K α₀ θ₀ 1 -
        ex664CubicDAlphaTheta K α₀ θ₀ 1 * ex664CubicDTheta K α₀ θ₀ 0 =
        α₀ ^ 2 * (K 0 * (1 - α₀) - θ₀ 4 * α₀) ^ 2 := by
      simp only [ex664CubicDTheta_apply, ex664CubicDAlphaTheta_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hex]; positivity

/-- Every degenerate zero of `ex664AltEq K` in $(0, 1) \times \mathbb{R} \times \mathbb{R}^6_+$
is automatically simply degenerate (`SatisfiesB1`), because its Jacobian trace is
$\frac{\theta_5}{1 - \alpha_0} + Q(\alpha_0, \theta_0) > 0$. -/
theorem ex664_altEq_satisfiesB1_of_satisfiesB0 {K : Fin 2 → ℝ} {z₀ : Fin 2 → ℝ}
    (hα₀_0 : 0 < z₀ 0) (hα₀_1 : z₀ 0 < 1) {θ₀ : Fin 6 → ℝ} (hθ₀ : θ₀ ∈ PosOrthant 6)
    (hzero0 : ex664AltEq K (z₀, θ₀) 0 = 0)
    (hB0 : SatisfiesB0 (ex664AltEq K) (z₀, θ₀)) :
    SatisfiesB1 (ex664AltEq K) (z₀, θ₀) := by
  let b := Pi.basisFun ℝ (Fin 2)
  set L := (stateJac (ex664AltEq K) (z₀, θ₀)).toLinearMap
  have h1a : 0 < 1 - z₀ 0 := sub_pos.mpr hα₀_1
  have hθ0 := mem_posOrthant_iff.mp hθ₀ 0; have hθ1 := mem_posOrthant_iff.mp hθ₀ 1
  have hθ2 := mem_posOrthant_iff.mp hθ₀ 2; have hθ3 := mem_posOrthant_iff.mp hθ₀ 3
  have hθ4 := mem_posOrthant_iff.mp hθ₀ 4
  have hQ_pos : 0 < θ₀ 0 * z₀ 0 ^ 2 + θ₀ 1 * z₀ 0 + θ₀ 2 * z₀ 0 * (1 - z₀ 0) +
      θ₀ 3 * (1 - z₀ 0) ^ 2 := by positivity
  have heq0 : θ₀ 4 * z₀ 0 + θ₀ 5 * (1 - z₀ 0) * z₀ 1 - K 0 * (1 - z₀ 0) = 0 := hzero0
  have hd00_pos : 0 < θ₀ 4 - θ₀ 5 * z₀ 1 + K 0 := by
    have hmul : (1 - z₀ 0) * (θ₀ 4 - θ₀ 5 * z₀ 1 + K 0) = θ₀ 4 := by linarith
    nlinarith
  have hdiff : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ ex664AltEq K (z, θ₀)) z₀ := by
    rw [differentiableAt_pi]; intro i; fin_cases i
    · change DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦
        θ₀ 4 * z 0 + θ₀ 5 * (1 - z 0) * z 1 - K 0 * (1 - z 0)) z₀
      fun_prop
    · change DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦
        (θ₀ 0 * z 0 ^ 2 + θ₀ 1 * z 0 + θ₀ 2 * z 0 * (1 - z 0) + θ₀ 3 * (1 - z 0) ^ 2) * z 1 -
          K 1 * z 0) z₀
      fun_prop
  have hline (k : Fin 2) : HasDerivAt (fun t : ℝ ↦ ex664AltEq K (z₀ + t • Pi.single k 1, θ₀))
      (L (Pi.single k 1)) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ z₀ + t • Pi.single k (1 : ℝ)) (Pi.single k 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add z₀
    have hfd : HasFDerivAt (fun z : Fin 2 → ℝ ↦ ex664AltEq K (z, θ₀))
        (stateJac (ex664AltEq K) (z₀, θ₀)) (z₀ + (0 : ℝ) • Pi.single k 1) := by
      rw [zero_smul, add_zero, stateJac_def]; exact hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hl
  have hd00 : L (Pi.single 0 1) 0 = θ₀ 4 - θ₀ 5 * z₀ 1 + K 0 := by
    have hd_ev : (fun t : ℝ ↦ ex664AltEq K (z₀ + t • Pi.single 0 1, θ₀) 0) =
        fun t ↦ (θ₀ 4 * z₀ 0 + θ₀ 5 * (1 - z₀ 0) * z₀ 1 - K 0 * (1 - z₀ 0)) +
          (θ₀ 4 - θ₀ 5 * z₀ 1 + K 0) * t := by
      ext t; change θ₀ 4 * (z₀ 0 + t * 1) + θ₀ 5 * (1 - (z₀ 0 + t * 1)) * (z₀ 1 + t * 0) -
        K 0 * (1 - (z₀ 0 + t * 1)) = _; ring
    have h0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
        0 (hline 0)).deriv
    have h1 : _root_.deriv (fun t : ℝ ↦ ex664AltEq K (z₀ + t • Pi.single 0 1, θ₀) 0) 0 =
        θ₀ 4 - θ₀ 5 * z₀ 1 + K 0 := by
      rw [hd_ev]
      exact (((hasDerivAt_id (0 : ℝ)).const_mul (θ₀ 4 - θ₀ 5 * z₀ 1 + K 0)).const_add
        _).congr_deriv (by ring) |>.deriv
    exact h0.symm.trans h1
  have hd11 : L (Pi.single 1 1) 1 = θ₀ 0 * z₀ 0 ^ 2 + θ₀ 1 * z₀ 0 +
      θ₀ 2 * z₀ 0 * (1 - z₀ 0) + θ₀ 3 * (1 - z₀ 0) ^ 2 := by
    let Q0 := θ₀ 0 * z₀ 0 ^ 2 + θ₀ 1 * z₀ 0 +
      θ₀ 2 * z₀ 0 * (1 - z₀ 0) + θ₀ 3 * (1 - z₀ 0) ^ 2
    have hd_ev : (fun t : ℝ ↦ ex664AltEq K (z₀ + t • Pi.single 1 1, θ₀) 1) =
        fun t ↦ (Q0 * z₀ 1 - K 1 * z₀ 0) + Q0 * t := by
      ext t; change (θ₀ 0 * (z₀ 0 + t * 0) ^ 2 + θ₀ 1 * (z₀ 0 + t * 0) +
        θ₀ 2 * (z₀ 0 + t * 0) * (1 - (z₀ 0 + t * 0)) +
        θ₀ 3 * (1 - (z₀ 0 + t * 0)) ^ 2) * (z₀ 1 + t * 1) - K 1 * (z₀ 0 + t * 0) = _; ring
    have h0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt
        0 (hline 1)).deriv
    have h1 : _root_.deriv (fun t : ℝ ↦ ex664AltEq K (z₀ + t • Pi.single 1 1, θ₀) 1) 0 = Q0 := by
      rw [hd_ev]
      exact (((hasDerivAt_id (0 : ℝ)).const_mul Q0).const_add _).congr_deriv
        (by ring) |>.deriv
    exact h0.symm.trans h1
  have htr : (LinearMap.toMatrix b b L).trace ≠ 0 := by
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have hm0 : b.repr (L (b 0)) 0 = L (Pi.single 0 1) 0 := by simp [b]
    have hm1 : b.repr (L (b 1)) 1 = L (Pi.single 1 1) 1 := by simp [b]
    rw [hm0, hm1, hd00, hd11]
    linarith
  obtain ⟨q, hq_ker, hq_ne⟩ := hB0.exists_ne_zero_mem_ker
  exact fin2_satisfiesB1_of_ker_nontrivial_of_trace_ne_zero b
    (fun hbot ↦ hq_ne (by simpa [hbot] using hq_ker)) htr

end CubicDerivatives

end Papers.arxiv_2609_07265
