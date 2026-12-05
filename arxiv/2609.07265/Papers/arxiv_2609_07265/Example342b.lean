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

public import Papers.arxiv_2609_07265.FullRankCorollaries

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

/-!
# Bimolecular 3-Species Cusp Example

Formalization of Example `\label{ex342b}` in Section 2 of Murad Banaji, *"On the computation of
fold and cusp bifurcations in mass action networks via dual equations"* (`arXiv:2609.07265`), under
standard Lean axioms inside `namespace Papers.arxiv_2609_07265`.

## Main declarations
- `ex342bNetwork`, `massActionMap_ex342bNetwork`, `ex342bPartition`, `ex342bZ`,
  `isConservationMatrix_ex342b`, `hasRank_ex342b`: the $(3, 4, 2)$ network and its conservation law.
- `ex342b_div_scaled_neg`, `ex342b_satisfiesB1_of_degenerate`: negative divergence of the
  $(xyz)^{-1}$-rescaled vector field and simple degeneracy (`SatisfiesB1`) on stoich. classes.
- `ex342bW`, `ex342bQ`, `ex342bG`, `ex342bCS`: dual matrices and flat cross-section
  $h(\alpha) = (2, \alpha, 1 - \alpha, 2 - \alpha)^\top$ on $(0, 1)$.
- `ex342bPoly`, `ex342bTheta`, `ex342b_cusp_iff`: alternative polynomial `\label{eqpoly2}`,
  reparameterisation, and complete cusp bifurcation characterization.
- `ex342b_printed_line164_counterexample`: counterexample at $(\alpha, \beta, \gamma) =
  (1/4, 1, 1)$ refuting the printed line 164 formula $\kappa_4 = 8\gamma / (\alpha^2 \beta^2)$.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 2, Example
  `\label{ex342b}` (lines 138–172).

## Formalization Notes
- Line 164 of `FoldCusp.tex` (`arXiv:2609.07265v1`) prints $\kappa_4 = 8\gamma/(\alpha^2\beta^2)$
  instead of $8\gamma/(\alpha^3\beta^2)$; see `ex342b_printed_line164_counterexample` and
  `ex342b_cusp_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Polynomial Set Topology
open scoped ContDiff Matrix

/-! ## Small-Dimension Spectral and 1D Helpers -/

section SpectralHelpers

private def fin1ConstCLM : ℝ →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ

private lemma satisfiesB1_of_stateJac_eq_zero_fin1 {m : ℕ}
    {f : (Fin 1 → ℝ) × (Fin m → ℝ) → Fin 1 → ℝ} {p₀ : (Fin 1 → ℝ) × (Fin m → ℝ)}
    (hJ : stateJac f p₀ = 0) : SatisfiesB1 f p₀ := by
  rw [satisfiesB1_iff, hJ, ContinuousLinearMap.toLinearMap_zero, LinearMap.charpoly_zero,
    show Module.finrank ℝ (Fin 1 → ℝ) = 1 from by simp, pow_one,
    Polynomial.rootMultiplicity_eq_natTrailingDegree']
  exact ⟨by simp, fun w hw ↦ by simp [Complex.I_ne_zero, hw]⟩

private lemma satisfiesB1_of_satisfiesB0_fin1 {m : ℕ}
    {f : (Fin 1 → ℝ) × (Fin m → ℝ) → Fin 1 → ℝ} {p₀ : (Fin 1 → ℝ) × (Fin m → ℝ)}
    (hB0 : SatisfiesB0 f p₀) : SatisfiesB1 f p₀ := by
  have hker : LinearMap.ker (stateJac f p₀).toLinearMap = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((satisfiesB0_iff.mp hB0).trans (by simp))
  exact satisfiesB1_of_stateJac_eq_zero_fin1 <| by
    ext v i; exact congrFun (hker ▸ trivial : v ∈ LinearMap.ker (stateJac f p₀).toLinearMap) i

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

private lemma fin1_stateJac_eq_zero_of_smul {m : ℕ}
    {f g : (Fin 1 → ℝ) × (Fin m → ℝ) → Fin 1 → ℝ} {c : (Fin 1 → ℝ) × (Fin m → ℝ) → ℝ}
    {y₀ : Fin 1 → ℝ} {β₀ : Fin m → ℝ}
    (heq : ∀ᶠ p in 𝓝 (y₀, β₀), g p = c p • f p) (hf0 : f (y₀, β₀) = 0)
    (hf_diff : DifferentiableAt ℝ (fun y ↦ f (y, β₀)) y₀)
    (hc_diff : DifferentiableAt ℝ (fun y ↦ c (y, β₀)) y₀)
    (hJf : stateJac f (y₀, β₀) = 0) : stateJac g (y₀, β₀) = 0 := by
  have hev : (fun y ↦ g (y, β₀)) =ᶠ[𝓝 y₀] fun y ↦ c (y, β₀) • f (y, β₀) :=
    (continuousAt_id.prodMk continuousAt_const).eventually heq
  have hf' : HasFDerivAt (fun y ↦ f (y, β₀)) (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) y₀ := by
    rw [← hJf, stateJac_def]; exact hf_diff.hasFDerivAt
  have hsmul : HasFDerivAt (fun y ↦ c (y, β₀) • f (y, β₀))
      (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) y₀ := by
    simpa [hf0] using hc_diff.hasFDerivAt.smul hf'
  rw [stateJac_def, hev.fderiv_eq, hsmul.fderiv]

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

end SpectralHelpers

/-! ## Network, Partition, Conservation Law, and Rank -/

section NetworkSetup

/-- The $3$-species, $4$-reaction bimolecular network of Example `\label{ex342b}`:
$\mathfrak{X} \to \mathfrak{Y}$, $\mathfrak{Y} \to \mathfrak{Z}$,
$2\mathfrak{X} \to 2\mathfrak{Z}$, $\mathfrak{Y} + \mathfrak{Z} \to 2\mathfrak{X}$. -/
def ex342bNetwork : MassActionNetwork (Fin 3) (Fin 6) (Fin 4) ℝ where
  complexMatrix := Matrix.of
    ![![1, 0, 0, 2, 0, 0],
      ![0, 1, 0, 0, 0, 1],
      ![0, 0, 1, 0, 2, 1]]
  sourceComplex := ![0, 1, 3, 5]
  targetComplex := ![1, 2, 4, 3]
  rate := fun _ ↦ 1

/-- Definitional unfolding of `ex342bNetwork`. -/
theorem ex342bNetwork_def : ex342bNetwork = {
    complexMatrix := Matrix.of
      ![![1, 0, 0, 2, 0, 0],
        ![0, 1, 0, 0, 0, 1],
        ![0, 0, 1, 0, 2, 1]]
    sourceComplex := ![0, 1, 3, 5]
    targetComplex := ![1, 2, 4, 3]
    rate := fun _ ↦ 1 } := by rfl

/-- Explicit mass-action ODE right-hand side for `ex342bNetwork`. -/
theorem massActionMap_ex342bNetwork (x : Fin 3 → ℝ) (k : Fin 4 → ℝ) :
    massActionMap ex342bNetwork (x, k) =
      ![-k 0 * x 0 - 2 * k 2 * x 0 ^ 2 + 2 * k 3 * x 1 * x 2,
        k 0 * x 0 - k 1 * x 1 - k 3 * x 1 * x 2,
        k 1 * x 1 + 2 * k 2 * x 0 ^ 2 - k 3 * x 1 * x 2] := by
  ext i
  fin_cases i <;>
    simp [ex342bNetwork, massActionMap_apply, MassActionNetwork.complexMonomial_def,
      Fin.sum_univ_four, Fin.prod_univ_three] <;> ring

/-- Trivial $1$-block reaction partition for `ex342bNetwork`. -/
def ex342bPartition : ReactionPartition 4 1 := trivialReactionPartition 4 (by decide)

/-- Definitional unfolding of `ex342bPartition`. -/
theorem ex342bPartition_def :
    ex342bPartition = trivialReactionPartition 4 (by decide) := by rfl

/-- `ex342bNetwork` factors over `ex342bPartition`. -/
theorem networkFactorsOver_ex342b : NetworkFactorsOver ex342bNetwork ex342bPartition :=
  networkFactorsOver_trivial ex342bNetwork (by decide)

/-- Conservation matrix $Z = (1, 1, 1)$ for `ex342bNetwork`. -/
def ex342bZ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 1]]

/-- Definitional unfolding of `ex342bZ`. -/
theorem ex342bZ_def : ex342bZ = Matrix.of ![![1, 1, 1]] := by rfl

/-- Entry evaluation of `ex342bZ`. -/
@[simp, grind =] theorem ex342bZ_apply (i : Fin 1) (j : Fin 3) : ex342bZ i j = 1 := by
  rw [Fin.eq_zero i]; fin_cases j <;> rfl

private lemma ex342b_stoichMatrix :
    ex342bNetwork.stoichiometricMatrixRing ℝ =
      Matrix.of ![![-1, 0, -2, 2], ![1, -1, 0, -1], ![0, 1, 2, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex342bNetwork]

private lemma ex342b_exponentMatrixReal :
    exponentMatrixReal ex342bNetwork =
      Matrix.of ![![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 1, 1]] := by
  ext j i; fin_cases j <;> fin_cases i <;> simp [ex342bNetwork]

private lemma ex342b_partMatrix :
    ex342bPartition.partMatrix = Matrix.of ![![1], ![1], ![1], ![1]] := by
  ext j i; fin_cases j <;> fin_cases i <;> simp [ex342bPartition]

/-- `ex342bZ` is a conservation matrix for `ex342bNetwork`. -/
theorem isConservationMatrix_ex342b : IsConservationMatrix ex342bNetwork ex342bZ := by
  rw [isConservationMatrix_iff]
  let Zrows : Fin 1 → Fin 3 → ℝ := fun i j ↦ ex342bZ i j
  have hli : LinearIndependent ℝ Zrows := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; rw [Fin.eq_zero i]
    simpa [Zrows] using congrFun hc 0
  refine ⟨hli, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [Fin.eq_zero i]
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, ex342b_stoichMatrix]
    ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ex342b_stoichMatrix] at hv
    have h0 : -v 0 + v 1 = 0 := by
      have h := congrFun hv 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h; linarith
    have h1 : -v 1 + v 2 = 0 := by
      have h := congrFun hv 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h; linarith
    rw [show v = v 0 • Zrows 0 from by ext j; fin_cases j <;> simp [Zrows] <;> linarith]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- `ex342bNetwork` has stoichiometric rank $2$. -/
theorem hasRank_ex342b : HasRank ex342bNetwork 2 := by
  have hc := isConservationMatrix_ex342b.card_eq
  have hle := stoichiometricRank_le_species ex342bNetwork
  rw [hasRank_def]; omega

end NetworkSetup

/-! ## Scaled Divergence and Simple Degeneracy (`SatisfiesB1`) -/

section DivergenceAndSimpleDegeneracy

private lemma fderiv_single_of_eq {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {i : Fin 3} {c : ℝ}
    (heq : f =ᶠ[𝓝 x] g) (hg : DifferentiableAt ℝ g x)
    (hd : HasDerivAt (fun t : ℝ ↦ g (x + t • Pi.single i 1)) c 0) :
    fderiv ℝ f x (Pi.single i 1) = c := by
  rw [heq.fderiv_eq]
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hfd : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • Pi.single i 1) := by
    rw [zero_smul, add_zero]; exact hg.hasFDerivAt
  simpa [Function.comp_def] using (hfd.comp_hasDerivAt 0 hl).unique hd

/-- On $\mathbb{R}^3_+$, multiplying the vector field of `ex342bNetwork` by $(xyz)^{-1}$ yields a
strictly negative divergence everywhere on $\mathbb{R}^3_+$. -/
theorem ex342b_div_scaled_neg {x : Fin 3 → ℝ} (hx : x ∈ PosOrthant 3)
    {k : Fin 4 → ℝ} (hk : k ∈ PosOrthant 4) :
    (∑ i : Fin 3,
      fderiv ℝ (fun y : Fin 3 → ℝ ↦
        (1 / (y 0 * y 1 * y 2)) * massActionMap ex342bNetwork (y, k) i) x
        (Pi.single i 1)) =
      -(k 0 / (x 1 ^ 2 * x 2) + k 1 / (x 0 * x 2 ^ 2) +
        2 * k 2 * x 0 / (x 1 * x 2 ^ 2) + 2 * k 2 / (x 1 * x 2) +
        2 * k 3 / x 0 ^ 2) ∧
    (∑ i : Fin 3,
      fderiv ℝ (fun y : Fin 3 → ℝ ↦
        (1 / (y 0 * y 1 * y 2)) * massActionMap ex342bNetwork (y, k) i) x
        (Pi.single i 1)) < 0 := by
  have hx0 := mem_posOrthant_iff.mp hx 0
  have hx1 := mem_posOrthant_iff.mp hx 1
  have hx2 := mem_posOrthant_iff.mp hx 2
  have hk0 := mem_posOrthant_iff.mp hk 0; have hk1 := mem_posOrthant_iff.mp hk 1
  have hk2 := mem_posOrthant_iff.mp hk 2; have hk3 := mem_posOrthant_iff.mp hk 3
  have hc : ∀ j : Fin 3, ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ ↦ y j) x := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff.contDiffAt
  let g0 : (Fin 3 → ℝ) → ℝ := fun y ↦
    -k 0 / (y 1 * y 2) - 2 * k 2 * y 0 / (y 1 * y 2) + 2 * k 3 / y 0
  let g1 : (Fin 3 → ℝ) → ℝ := fun y ↦ k 0 / (y 1 * y 2) - k 1 / (y 0 * y 2) - k 3 / y 0
  let g2 : (Fin 3 → ℝ) → ℝ := fun y ↦
    k 1 / (y 0 * y 2) + 2 * k 2 * y 0 / (y 1 * y 2) - k 3 / y 0
  have hv0 : fderiv ℝ (fun y : Fin 3 → ℝ ↦
      (1 / (y 0 * y 1 * y 2)) * massActionMap ex342bNetwork (y, k) 0) x (Pi.single 0 1) =
      -2 * k 2 / (x 1 * x 2) - 2 * k 3 / x 0 ^ 2 := by
    refine fderiv_single_of_eq (g := g0) ?_ ?_ ?_
    · filter_upwards [(isOpen_posOrthant 3).mem_nhds hx] with y hy
      have h0 := posOrthant_ne_zero hy 0
      have h1 := posOrthant_ne_zero hy 1; have h2 := posOrthant_ne_zero hy 2
      rw [massActionMap_ex342bNetwork]; simp only [g0, Matrix.cons_val_zero]; field_simp
    · exact (((contDiffAt_const.div ((hc 1).mul (hc 2)) (mul_ne_zero hx1.ne' hx2.ne')).sub
        ((contDiffAt_const.mul (hc 0)).div ((hc 1).mul (hc 2))
          (mul_ne_zero hx1.ne' hx2.ne'))).add
        (contDiffAt_const.div (hc 0) hx0.ne')).differentiableAt one_ne_zero
    · rw [show (fun t : ℝ ↦ g0 (x + t • Pi.single 0 1)) = fun t : ℝ ↦
          -k 0 / (x 1 * x 2) - 2 * k 2 * (x 0 + t) / (x 1 * x 2) + 2 * k 3 * (x 0 + t)⁻¹ by
        ext t; simp [g0, div_eq_mul_inv]]
      have hl : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
      exact (((hasDerivAt_const 0 (-k 0 / (x 1 * x 2))).fun_sub
        ((hl.const_mul (2 * k 2)).div_const (x 1 * x 2))).fun_add
        ((hl.inv (by simpa using hx0.ne')).const_mul (2 * k 3))).congr_deriv (by simp; ring)
  have hv1 : fderiv ℝ (fun y : Fin 3 → ℝ ↦
      (1 / (y 0 * y 1 * y 2)) * massActionMap ex342bNetwork (y, k) 1) x (Pi.single 1 1) =
      -k 0 / (x 1 ^ 2 * x 2) := by
    refine fderiv_single_of_eq (g := g1) ?_ ?_ ?_
    · filter_upwards [(isOpen_posOrthant 3).mem_nhds hx] with y hy
      have h0 := posOrthant_ne_zero hy 0
      have h1 := posOrthant_ne_zero hy 1; have h2 := posOrthant_ne_zero hy 2
      rw [massActionMap_ex342bNetwork]; simp [g1]; field_simp
    · exact (((contDiffAt_const.div ((hc 1).mul (hc 2)) (mul_ne_zero hx1.ne' hx2.ne')).sub
        (contDiffAt_const.div ((hc 0).mul (hc 2)) (mul_ne_zero hx0.ne' hx2.ne'))).sub
        (contDiffAt_const.div (hc 0) hx0.ne')).differentiableAt one_ne_zero
    · rw [show (fun t : ℝ ↦ g1 (x + t • Pi.single 1 1)) = fun t : ℝ ↦
          k 0 * ((x 1 + t) * x 2)⁻¹ - k 1 / (x 0 * x 2) - k 3 / x 0 by
        ext t; simp [g1, div_eq_mul_inv]]
      have hl : HasDerivAt (fun t : ℝ ↦ (x 1 + t) * x 2) (x 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 1)).mul_const (x 2)
      exact ((((hl.inv (by simpa using mul_ne_zero hx1.ne' hx2.ne')).const_mul (k 0)).sub_const
        (k 1 / (x 0 * x 2))).sub_const (k 3 / x 0)).congr_deriv (by simp; field_simp)
  have hv2 : fderiv ℝ (fun y : Fin 3 → ℝ ↦
      (1 / (y 0 * y 1 * y 2)) * massActionMap ex342bNetwork (y, k) 2) x (Pi.single 2 1) =
      -k 1 / (x 0 * x 2 ^ 2) - 2 * k 2 * x 0 / (x 1 * x 2 ^ 2) := by
    refine fderiv_single_of_eq (g := g2) ?_ ?_ ?_
    · filter_upwards [(isOpen_posOrthant 3).mem_nhds hx] with y hy
      have h0 := posOrthant_ne_zero hy 0
      have h1 := posOrthant_ne_zero hy 1; have h2 := posOrthant_ne_zero hy 2
      rw [massActionMap_ex342bNetwork]; simp [g2]; field_simp
    · exact (((contDiffAt_const.div ((hc 0).mul (hc 2)) (mul_ne_zero hx0.ne' hx2.ne')).add
        ((contDiffAt_const.mul (hc 0)).div ((hc 1).mul (hc 2))
          (mul_ne_zero hx1.ne' hx2.ne'))).sub
        (contDiffAt_const.div (hc 0) hx0.ne')).differentiableAt one_ne_zero
    · rw [show (fun t : ℝ ↦ g2 (x + t • Pi.single 2 1)) = fun t : ℝ ↦
          k 1 * (x 0 * (x 2 + t))⁻¹ + 2 * k 2 * x 0 * (x 1 * (x 2 + t))⁻¹ - k 3 / x 0 by
        ext t; simp [g2, div_eq_mul_inv]]
      have hl1 : HasDerivAt (fun t : ℝ ↦ x 0 * (x 2 + t)) (x 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 2)).const_mul (x 0)
      have hl2 : HasDerivAt (fun t : ℝ ↦ x 1 * (x 2 + t)) (x 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 2)).const_mul (x 1)
      exact ((((hl1.inv (by simpa using mul_ne_zero hx0.ne' hx2.ne')).const_mul (k 1)).fun_add
        ((hl2.inv (by simpa using mul_ne_zero hx1.ne' hx2.ne')).const_mul
          (2 * k 2 * x 0))).sub_const (k 3 / x 0)).congr_deriv (by simp; field_simp; ring)
  have hsum : (∑ i : Fin 3,
      fderiv ℝ (fun y : Fin 3 → ℝ ↦
        (1 / (y 0 * y 1 * y 2)) * massActionMap ex342bNetwork (y, k) i) x (Pi.single i 1)) =
      -(k 0 / (x 1 ^ 2 * x 2) + k 1 / (x 0 * x 2 ^ 2) +
        2 * k 2 * x 0 / (x 1 * x 2 ^ 2) + 2 * k 2 / (x 1 * x 2) + 2 * k 3 / x 0 ^ 2) := by
    rw [Fin.sum_univ_three, hv0, hv1, hv2]; ring
  exact ⟨hsum, hsum ▸ neg_neg_of_pos (by positivity)⟩

private lemma ex342b_mem_stoich_iff (v : Fin 3 → ℝ) :
    v ∈ ex342bNetwork.stoichiometricSubspace ℝ ↔ v 0 + v 1 + v 2 = 0 := by
  rw [← isConservationMatrix_ex342b.mulVec_eq_zero_iff]
  constructor
  · intro h
    have h0 := congrFun h 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0; linarith
  · intro h0
    ext i; rw [Fin.eq_zero i]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linarith

private def ex342bStoichEquiv :
    ex342bNetwork.stoichiometricSubspace ℝ ≃L[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ ![v.1 0, v.1 1]
      invFun := fun u ↦ ⟨![u 0, u 1, -u 0 - u 1], (ex342b_mem_stoich_iff _).mpr (by simp)⟩
      left_inv := fun v ↦ by
        have hv := (ex342b_mem_stoich_iff v.1).mp v.2
        ext i; fin_cases i <;> simp; linarith
      right_inv := fun u ↦ by ext i; fin_cases i <;> simp
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private lemma ex342b_stateJac_eval {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ PosOrthant 3)
    (k : Fin 4 → ℝ) (v : Fin 3 → ℝ) :
    stateJac (massActionMap ex342bNetwork) (x₀, k) v =
      ![(-k 0 - 4 * k 2 * x₀ 0) * v 0 + 2 * k 3 * x₀ 2 * v 1 + 2 * k 3 * x₀ 1 * v 2,
        k 0 * v 0 - (k 1 + k 3 * x₀ 2) * v 1 - k 3 * x₀ 1 * v 2,
        4 * k 2 * x₀ 0 * v 0 + (k 1 - k 3 * x₀ 2) * v 1 - k 3 * x₀ 1 * v 2] := by
  have hx0 := posOrthant_ne_zero hx₀ 0
  have hx1 := posOrthant_ne_zero hx₀ 1; have hx2 := posOrthant_ne_zero hx₀ 2
  rw [stateJac_massActionMap _ hx₀ k v, ex342b_stoichMatrix, ex342b_exponentMatrixReal]
  ext i; fin_cases i <;>
    (simp [vecMatPow_apply, powerLawMonomial_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_three, Fin.prod_univ_three];
      field_simp [hx0, hx1, hx2]; ring)

private def ex342bJred (x : Fin 3 → ℝ) (k : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![-k 0 - 4 * k 2 * x 0 - 2 * k 3 * x 1, 2 * k 3 * x 2 - 2 * k 3 * x 1],
      ![k 0 + k 3 * x 1, -k 1 - k 3 * x 2 + k 3 * x 1]]

private lemma ex342b_stoichRestrictedMap_toMatrix {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ PosOrthant 3)
    (k₀ : Fin 4 → ℝ) :
    let b := (Pi.basisFun ℝ (Fin 2)).map ex342bStoichEquiv.symm.toLinearEquiv
    LinearMap.toMatrix b b (stateJac (stoichRestrictedMap ex342bNetwork x₀) (0, k₀)).toLinearMap =
      ex342bJred x₀ k₀ := by
  intro b; ext i j; rw [LinearMap.toMatrix_apply]
  have hrep : ∀ v : ex342bNetwork.stoichiometricSubspace ℝ,
      b.repr v = ex342bStoichEquiv v := fun _ ↦ rfl
  have hbj : (b j : ex342bNetwork.stoichiometricSubspace ℝ) =
      ex342bStoichEquiv.symm (Pi.single j 1) := by
    simp [b, Module.Basis.map_apply, Pi.basisFun_apply]
  rw [hrep, hbj]
  change (![(stateJac (stoichRestrictedMap ex342bNetwork x₀) (0, k₀)
    (ex342bStoichEquiv.symm (Pi.single j 1))).1 0,
    (stateJac (stoichRestrictedMap ex342bNetwork x₀) (0, k₀)
    (ex342bStoichEquiv.symm (Pi.single j 1))).1 1] : Fin 2 → ℝ) i = ex342bJred x₀ k₀ i j
  rw [coe_stateJac_stoichRestrictedMap, ex342b_stateJac_eval hx₀]
  fin_cases i <;> fin_cases j <;> simp [ex342bStoichEquiv, ex342bJred] <;> ring

/-- Every degenerate equilibrium of `ex342bNetwork` is simply degenerate (`SatisfiesB1`) relative
to its stoichiometric class. -/
theorem ex342b_satisfiesB1_of_degenerate {x₀ : Fin 3 → ℝ} {k₀ : Fin 4 → ℝ}
    (hdeg : IsDegenerateEquilibrium ex342bNetwork x₀ k₀) :
    SatisfiesB1 (stoichRestrictedMap ex342bNetwork x₀) (0, k₀) := by
  rw [isDegenerateEquilibrium_iff_ker_nontrivial] at hdeg
  obtain ⟨hx₀, hk₀, -, hker⟩ := hdeg
  let b := (Pi.basisFun ℝ (Fin 2)).map ex342bStoichEquiv.symm.toLinearEquiv
  have htr : (LinearMap.toMatrix b b
      (stateJac (stoichRestrictedMap ex342bNetwork x₀) (0, k₀)).toLinearMap).trace ≠ 0 := by
    rw [ex342b_stoichRestrictedMap_toMatrix hx₀ k₀, Matrix.trace_fin_two, ex342bJred]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (-k₀ 0 - 4 * k₀ 2 * x₀ 0 - 2 * k₀ 3 * x₀ 1) +
        (-k₀ 1 - k₀ 3 * x₀ 2 + k₀ 3 * x₀ 1) =
        -(k₀ 0 + k₀ 1 + 4 * k₀ 2 * x₀ 0 + k₀ 3 * x₀ 1 + k₀ 3 * x₀ 2) by ring]
    have hx0 := mem_posOrthant_iff.mp hx₀ 0; have hx1 := mem_posOrthant_iff.mp hx₀ 1
    have hx2 := mem_posOrthant_iff.mp hx₀ 2; have hk0 := mem_posOrthant_iff.mp hk₀ 0
    have hk1 := mem_posOrthant_iff.mp hk₀ 1; have hk2 := mem_posOrthant_iff.mp hk₀ 2
    have hk3 := mem_posOrthant_iff.mp hk₀ 3
    exact (neg_neg_of_pos (by positivity)).ne
  exact fin2_satisfiesB1_of_ker_nontrivial_of_trace_ne_zero b hker htr

end DivergenceAndSimpleDegeneracy

/-! ## Dual Matrices and Flat Cross-Section -/

section DualMatricesAndCS

/-- Empty solvability matrix $W$ (`0 × 4`) for `ex342bNetwork`. -/
def ex342bW : Matrix (Fin 0) (Fin 4) ℝ := 0

/-- Definitional unfolding of `ex342bW`. -/
theorem ex342bW_def : ex342bW = 0 := by rfl

/-- Empty source kernel matrix $Q$ (`(3 + 1) × 0`) for `ex342bNetwork`. -/
def ex342bQ : Matrix (Fin 3 ⊕ Fin 1) (Fin 0) ℝ := 0

/-- Definitional unfolding of `ex342bQ`. -/
theorem ex342bQ_def : ex342bQ = 0 := by rfl

/-- Augmented generalized inverse $G$ of $[A \mid \mathbf{1}]$ for `ex342bNetwork`. -/
def ex342bG : Matrix (Fin 3 ⊕ Fin 1) (Fin 4) ℝ :=
  Matrix.fromRows
    (Matrix.of ![![-1, 0, 1, 0], ![-2, 1, 1, 0], ![0, -1, 0, 1]])
    (Matrix.of ![![2, 0, -1, 0]])

/-- Definitional unfolding of `ex342bG`. -/
theorem ex342bG_def : ex342bG =
    Matrix.fromRows
      (Matrix.of ![![-1, 0, 1, 0], ![-2, 1, 1, 0], ![0, -1, 0, 1]])
      (Matrix.of ![![2, 0, -1, 0]]) := by rfl

private lemma ex342bG_mul_augSource :
    ex342bG * augSourceMatrix ex342bNetwork ex342bPartition = 1 := by
  rw [augSourceMatrix_def, ex342b_exponentMatrixReal, ex342b_partMatrix]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ex342bG, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma ex342b_augSource_inj :
    Function.Injective (augSourceMatrix ex342bNetwork ex342bPartition).mulVec := fun u v h ↦ by
  have h1 := congrArg ex342bG.mulVec h
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ex342bG_mul_augSource, Matrix.one_mulVec,
    Matrix.one_mulVec] at h1

/-- `ex342bG` is an augmented generalized inverse of $[A \mid \mathbf{1}]$ for `ex342bNetwork`. -/
theorem isAugGenInverse_ex342b : IsAugGenInverse ex342bNetwork ex342bPartition ex342bG := by
  rw [isAugGenInverse_iff, Matrix.mul_assoc, ex342bG_mul_augSource, Matrix.mul_one]

/-- `ex342bQ` is a source kernel matrix for `ex342bNetwork`. -/
theorem isSourceKernelMatrix_ex342b :
    IsSourceKernelMatrix ex342bNetwork ex342bPartition ex342bQ := by
  rw [isSourceKernelMatrix_iff]
  refine ⟨Fintype.linearIndependent_iff.mpr fun _ _ i ↦ Fin.elim0 i, ?_⟩
  rw [LinearMap.ker_eq_bot.mpr ex342b_augSource_inj, Submodule.span_eq_bot]
  rintro _ ⟨j, -⟩; exact Fin.elim0 j

/-- `ex342bW` is a solvability matrix for `ex342bNetwork`. -/
theorem isSolvabilityMatrix_ex342b :
    IsSolvabilityMatrix ex342bNetwork ex342bPartition ex342bW := by
  rw [isSolvabilityMatrix_iff]
  refine ⟨Fintype.linearIndependent_iff.mpr fun _ _ i ↦ Fin.elim0 i, ?_⟩
  have hker_bot : LinearMap.ker (augSourceMatrix ex342bNetwork ex342bPartition).mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr ex342b_augSource_inj
  have hrank : (augSourceMatrix ex342bNetwork ex342bPartition).rank = 4 := by
    have hrn0 :=
      (augSourceMatrix ex342bNetwork ex342bPartition).mulVecLin.finrank_range_add_finrank_ker
    rw [hker_bot, finrank_bot, add_zero, ← Matrix.rank,
      Module.finrank_fintype_fun_eq_card] at hrn0
    simpa using hrn0
  have hrn :=
    (augSourceMatrix ex342bNetwork ex342bPartition)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Matrix.rank_transpose, hrank, Module.finrank_fin_fun] at hrn
  have hbot : LinearMap.ker (augSourceMatrix ex342bNetwork ex342bPartition)ᵀ.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  rw [hbot, Submodule.span_eq_bot]
  rintro _ ⟨i, -⟩; exact Fin.elim0 i

private def ex342bLinPart : (Fin 1 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi
    ![0, ContinuousLinearMap.proj 0, -ContinuousLinearMap.proj 0, -ContinuousLinearMap.proj 0]

private lemma ex342bLinPart_apply (α : Fin 1 → ℝ) :
    ex342bLinPart α = ![0, α 0, -α 0, -α 0] := by
  ext j; fin_cases j <;> simp [ex342bLinPart]

/-- Flat cross-section $h(\alpha) = (2, \alpha, 1 - \alpha, 2 - \alpha)^\top$ on $\alpha \in (0, 1)$
for `ex342bNetwork`. -/
def ex342bCS : FluxCrossSection ex342bNetwork ex342bPartition 1 where
  domain := {α : Fin 1 → ℝ | 0 < α 0 ∧ α 0 < 1}
  isOpen_domain :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  domain_nonempty := ⟨fun _ ↦ 1 / 2, by norm_num⟩
  basePoint := ![2, 0, 1, 2]
  linPart := ex342bLinPart
  mapsTo_posFluxCone := fun α ⟨h0, h1⟩ ↦ by
    rw [mem_posFluxCone_iff]
    refine ⟨mem_posOrthant_iff.mpr fun j ↦ ?_, ?_⟩
    · rw [Pi.add_apply, ex342bLinPart_apply]; fin_cases j <;> simp <;> linarith
    · ext i; rw [ex342b_stoichMatrix, ex342bLinPart_apply]
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  linPart_injective := fun α β h ↦ by
    have h1 := congrFun h 1
    rw [ex342bLinPart_apply, ex342bLinPart_apply] at h1
    ext i; fin_cases i; simpa using h1
  range_linPart_le_ker := by
    rintro _ ⟨α, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ex342b_stoichMatrix]
    change Matrix.of ![![-1, 0, -2, 2], ![1, -1, 0, -1], ![0, 1, 2, -1]] *ᵥ ex342bLinPart α = 0
    rw [ex342bLinPart_apply]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  factors_linPart := subspaceFactorsOver_trivial (by decide) _
  ray_decomp := fun c hc ↦ by
    rcases mem_posFluxCone_iff.mp hc with ⟨hc_pos, hc_ker⟩
    rw [mem_posOrthant_iff] at hc_pos; rw [ex342b_stoichMatrix] at hc_ker
    have hc0 : -c 0 - 2 * c 2 + 2 * c 3 = 0 := by
      have h := congrFun hc_ker 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h; linarith
    have hc1 : c 0 - c 1 - c 3 = 0 := by
      have h := congrFun hc_ker 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h; linarith
    have hsum_pos : 0 < c 1 + c 2 := add_pos (hc_pos 1) (hc_pos 2)
    have hlam_j (lam : Fin 1 → ℝ) (j : Fin 4) :
        (ex342bPartition.partMatrix *ᵥ lam) j = lam 0 := by
      rw [ReactionPartition.partMatrix_mulVec_apply, Fin.eq_zero (ex342bPartition.blockOf j)]
    let α₀ : Fin 1 → ℝ := fun _ ↦ c 1 / (c 1 + c 2)
    let lam₀ : Fin 1 → ℝ := fun _ ↦ c 1 + c 2
    refine ⟨(α₀, lam₀), ⟨⟨div_pos (hc_pos 1) hsum_pos,
        (div_lt_one hsum_pos).mpr (by linarith [hc_pos 2])⟩,
      mem_posOrthant_iff.mpr fun _ ↦ hsum_pos, ?_⟩, ?_⟩
    · ext j; rw [Pi.mul_apply, hlam_j lam₀ j, Pi.add_apply, ex342bLinPart_apply]
      have h0 : c 0 = 2 * c 1 + 2 * c 2 := by linarith
      have h3 : c 3 = c 1 + 2 * c 2 := by linarith
      fin_cases j <;> simp [lam₀, α₀] <;> field_simp <;> linarith
    · rintro ⟨α, lam⟩ ⟨_, _, hceq⟩
      have h1 := congrFun hceq 1; have h2 := congrFun hceq 2
      rw [Pi.mul_apply, hlam_j lam 1, Pi.add_apply, ex342bLinPart_apply] at h1
      rw [Pi.mul_apply, hlam_j lam 2, Pi.add_apply, ex342bLinPart_apply] at h2
      norm_num at h1 h2
      have hlam_eq : lam 0 = c 1 + c 2 := by linarith
      have hα_eq : α 0 = c 1 / (c 1 + c 2) := by
        rw [eq_div_iff hsum_pos.ne', ← hlam_eq]; linarith
      exact Prod.ext (funext fun i ↦ by fin_cases i; exact hα_eq)
        (funext fun i ↦ by fin_cases i; exact hlam_eq)

/-- Domain membership characterization for `ex342bCS`. -/
@[simp, grind =] theorem mem_ex342bCS_domain_iff (α : Fin 1 → ℝ) :
    α ∈ ex342bCS.domain ↔ 0 < α 0 ∧ α 0 < 1 := Iff.rfl

/-- Evaluation of `ex342bCS.toFun`. -/
@[simp, grind =] theorem ex342bCS_toFun (α : Fin 1 → ℝ) :
    ex342bCS.toFun α = ![2, α 0, 1 - α 0, 2 - α 0] := by
  rw [FluxCrossSection.toFun_def, show ex342bCS.basePoint = ![2, 0, 1, 2] from rfl,
    show ex342bCS.linPart = ex342bLinPart from rfl, ex342bLinPart_apply]
  ext j; fin_cases j <;> simp <;> ring

end DualMatricesAndCS

/-! ## Alternative Polynomial, Reparameterisation, and Cusp Characterization -/

section CuspCharacterization

/-- Alternative polynomial equation `\label{eqpoly2}` for `ex342bNetwork`:
$f(\alpha; \theta_1, \theta_2, \theta_3, K) = 2\theta_1 \alpha(1-\alpha) +
\theta_2 \alpha^2(1-\alpha) + 4\theta_3(2-\alpha) - 4K\alpha$. -/
def ex342bPoly (K : ℝ) (p : (Fin 1 → ℝ) × (Fin 3 → ℝ)) : Fin 1 → ℝ :=
  fun _ ↦ 2 * p.2 0 * p.1 0 * (1 - p.1 0) + p.2 1 * p.1 0 ^ 2 * (1 - p.1 0) +
    4 * p.2 2 * (2 - p.1 0) - 4 * K * p.1 0

/-- Definitional unfolding of `ex342bPoly`. -/
theorem ex342bPoly_def (K : ℝ) (p : (Fin 1 → ℝ) × (Fin 3 → ℝ)) :
    ex342bPoly K p = fun _ ↦ 2 * p.2 0 * p.1 0 * (1 - p.1 0) +
      p.2 1 * p.1 0 ^ 2 * (1 - p.1 0) + 4 * p.2 2 * (2 - p.1 0) - 4 * K * p.1 0 := by rfl

/-- Coordinate evaluation of `ex342bPoly`. -/
@[simp, grind =] theorem ex342bPoly_apply (K : ℝ) (p : (Fin 1 → ℝ) × (Fin 3 → ℝ)) (i : Fin 1) :
    ex342bPoly K p i = 2 * p.2 0 * p.1 0 * (1 - p.1 0) + p.2 1 * p.1 0 ^ 2 * (1 - p.1 0) +
      4 * p.2 2 * (2 - p.1 0) - 4 * K * p.1 0 := by rfl

/-- Parameter reparameterisation
$\Theta(\kappa) = (\kappa_1/\kappa_3, \kappa_1^2/(\kappa_2\kappa_3), \kappa_2/\kappa_4)$. -/
def ex342bTheta (k : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![k 0 / k 2, k 0 ^ 2 / (k 1 * k 2), k 1 / k 3]

/-- Definitional unfolding of `ex342bTheta`. -/
theorem ex342bTheta_def (k : Fin 4 → ℝ) :
    ex342bTheta k = ![k 0 / k 2, k 0 ^ 2 / (k 1 * k 2), k 1 / k 3] := by rfl

/-- Coordinate evaluation of `ex342bTheta`. -/
@[simp, grind =] theorem ex342bTheta_apply (k : Fin 4 → ℝ) (i : Fin 3) :
    ex342bTheta k i = (![k 0 / k 2, k 0 ^ 2 / (k 1 * k 2), k 1 / k 3] : Fin 3 → ℝ) i := by rfl

private lemma ex342bTheta_mem_posOrthant {k : Fin 4 → ℝ} (hk : k ∈ PosOrthant 4) :
    ex342bTheta k ∈ PosOrthant 3 := by
  have hk0 := mem_posOrthant_iff.mp hk 0; have hk1 := mem_posOrthant_iff.mp hk 1
  have hk2 := mem_posOrthant_iff.mp hk 2; have hk3 := mem_posOrthant_iff.mp hk 3
  rw [mem_posOrthant_iff, ex342bTheta_def]; intro i; fin_cases i
  · exact div_pos hk0 hk2
  · exact div_pos (sq_pos_of_pos hk0) (mul_pos hk1 hk2)
  · exact div_pos hk1 hk3

private lemma contDiffAt_ex342bTheta {k₀ : Fin 4 → ℝ} (hk₀ : k₀ ∈ PosOrthant 4) :
    ContDiffAt ℝ 1 ex342bTheta k₀ := by
  rw [contDiffAt_pi]
  have hk1 := posOrthant_ne_zero hk₀ 1
  have hk2 := posOrthant_ne_zero hk₀ 2; have hk3 := posOrthant_ne_zero hk₀ 3
  have hc : ∀ j : Fin 4, ContDiff ℝ 1 (fun k : Fin 4 → ℝ ↦ k j) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j).contDiff
  intro i; fin_cases i
  · exact (hc 0).contDiffAt.div (hc 2).contDiffAt hk2
  · exact ((hc 0).pow 2).contDiffAt.div ((hc 1).mul (hc 2)).contDiffAt (mul_ne_zero hk1 hk2)
  · exact (hc 1).contDiffAt.div (hc 3).contDiffAt hk3

private lemma surjective_fderiv_ex342bTheta {k₀ : Fin 4 → ℝ} (hk₀ : k₀ ∈ PosOrthant 4) :
    Function.Surjective (fderiv ℝ ex342bTheta k₀) := by
  have hk0 := posOrthant_ne_zero hk₀ 0; have hk1 := posOrthant_ne_zero hk₀ 1
  have hk2 := posOrthant_ne_zero hk₀ 2; have hk3 := posOrthant_ne_zero hk₀ 3
  have hdiff : DifferentiableAt ℝ ex342bTheta k₀ :=
    (contDiffAt_ex342bTheta hk₀).differentiableAt one_ne_zero
  have hd_comp (j : Fin 4) (i : Fin 3) (v : ℝ)
      (hv : HasDerivAt (fun t : ℝ ↦ ex342bTheta (k₀ + t • Pi.single j 1) i) v 0) :
      fderiv ℝ ex342bTheta k₀ (Pi.single j 1) i = v := by
    let p : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hl : HasDerivAt (fun t : ℝ ↦ k₀ + t • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add k₀
    have hfd : HasFDerivAt (p ∘ ex342bTheta) (p.comp (fderiv ℝ ex342bTheta k₀))
        (k₀ + (0 : ℝ) • Pi.single j 1) := by
      rw [zero_smul, add_zero]; exact p.hasFDerivAt.comp k₀ hdiff.hasFDerivAt
    have hd1 : _root_.deriv (fun t : ℝ ↦ ex342bTheta (k₀ + t • Pi.single j 1) i) 0 =
        fderiv ℝ ex342bTheta k₀ (Pi.single j 1) i := by
      simpa [p, Function.comp_def] using (hfd.comp_hasDerivAt 0 hl).deriv
    exact hd1.symm.trans hv.deriv
  have hL0 : fderiv ℝ ex342bTheta k₀ (Pi.single 0 1) =
      ![1 / k₀ 2, 2 * k₀ 0 / (k₀ 1 * k₀ 2), 0] := by
    have hl : HasDerivAt (fun t : ℝ ↦ k₀ 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (k₀ 0)
    ext i; fin_cases i
    · exact hd_comp 0 0 _ (by simpa [ex342bTheta] using hl.div_const (k₀ 2))
    · refine hd_comp 0 1 _ (((hl.pow 2).div_const (k₀ 1 * k₀ 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp [ex342bTheta]) |>.congr_deriv (by simp))
    · exact hd_comp 0 2 _ (by simpa [ex342bTheta] using hasDerivAt_const 0 (k₀ 1 / k₀ 3))
  have hL1 : fderiv ℝ ex342bTheta k₀ (Pi.single 1 1) =
      ![0, -k₀ 0 ^ 2 / (k₀ 1 ^ 2 * k₀ 2), 1 / k₀ 3] := by
    have hl : HasDerivAt (fun t : ℝ ↦ k₀ 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (k₀ 1)
    ext i; fin_cases i
    · exact hd_comp 1 0 _ (by simpa [ex342bTheta] using hasDerivAt_const 0 (k₀ 0 / k₀ 2))
    · have hl2 : HasDerivAt (fun t : ℝ ↦ (k₀ 1 + t) * k₀ 2) (k₀ 2) 0 := by
        simpa using hl.mul_const (k₀ 2)
      refine hd_comp 1 1 _
        (((hl2.inv (by simpa using mul_ne_zero hk1 hk2)).const_mul (k₀ 0 ^ 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by simp [ex342bTheta, div_eq_mul_inv])
          |>.congr_deriv (by simp; field_simp))
    · exact hd_comp 1 2 _ (by simpa [ex342bTheta] using hl.div_const (k₀ 3))
  have hL3 : fderiv ℝ ex342bTheta k₀ (Pi.single 3 1) = ![0, 0, -k₀ 1 / k₀ 3 ^ 2] := by
    have hl : HasDerivAt (fun t : ℝ ↦ k₀ 3 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (k₀ 3)
    ext i; fin_cases i
    · exact hd_comp 3 0 _ (by simpa [ex342bTheta] using hasDerivAt_const 0 (k₀ 0 / k₀ 2))
    · exact hd_comp 3 1 _
        (by simpa [ex342bTheta] using hasDerivAt_const 0 (k₀ 0 ^ 2 / (k₀ 1 * k₀ 2)))
    · refine hd_comp 3 2 _ (((hl.inv (by simpa using hk3)).const_mul (k₀ 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp [ex342bTheta, div_eq_mul_inv])
        |>.congr_deriv (by simp; field_simp))
  intro y
  let c0 : ℝ := k₀ 2 * y 0
  let c1 : ℝ := -(k₀ 1 ^ 2 * k₀ 2 / k₀ 0 ^ 2) * (y 1 - (2 * k₀ 0 / (k₀ 1 * k₀ 2)) * c0)
  let c3 : ℝ := -(k₀ 3 ^ 2 / k₀ 1) * (y 2 - (1 / k₀ 3) * c1)
  refine ⟨c0 • Pi.single 0 1 + c1 • Pi.single 1 1 + c3 • Pi.single 3 1, ?_⟩
  rw [map_add, map_add, map_smul, map_smul, map_smul, hL0, hL1, hL3]
  ext i; fin_cases i <;> simp [c0, c1, c3] <;> field_simp <;> ring

private lemma contDiffAt_ex342bPoly (K : ℝ) (p₀ : (Fin 1 → ℝ) × (Fin 3 → ℝ)) :
    ContDiffAt ℝ 3 (ex342bPoly K) p₀ := by
  rw [contDiffAt_pi]; intro _
  have ha : ContDiff ℝ 3 (fun p : (Fin 1 → ℝ) × (Fin 3 → ℝ) ↦ p.1 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 3 → ℝ))).contDiff
  have ht : ∀ j : Fin 3, ContDiff ℝ 3 (fun p : (Fin 1 → ℝ) × (Fin 3 → ℝ) ↦ p.2 j) := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 3 → ℝ))).contDiff
  exact (((((contDiff_const.mul (ht 0)).mul ha).mul (contDiff_const.sub ha)).add
    (((ht 1).mul (ha.pow 2)).mul (contDiff_const.sub ha))).add
    ((contDiff_const.mul (ht 2)).mul (contDiff_const.sub ha))).sub
    (contDiff_const.mul ha) |>.contDiffAt

private lemma ex342b_equilibriumParam_coords {α : Fin 1 → ℝ} (hα : α ∈ ex342bCS.domain)
    (μ : Fin 0 → ℝ) {k : Fin 4 → ℝ} (hk : k ∈ PosOrthant 4) :
    equilibriumParam ex342bCS ex342bG ex342bQ (α, μ) k 0 = (k 0 / k 2) * (1 - α 0) / 2 ∧
    equilibriumParam ex342bCS ex342bG ex342bQ (α, μ) k 1 =
      (k 0 ^ 2 / (k 1 * k 2)) * α 0 * (1 - α 0) / 4 ∧
    equilibriumParam ex342bCS ex342bG ex342bQ (α, μ) k 2 = (k 1 / k 3) * (2 - α 0) / α 0 := by
  have ha0 := hα.1.ne'; have ha1 := (sub_pos.mpr hα.2).ne'
  have ha2 : 2 - α 0 ≠ 0 := by linarith [hα.2]
  have hk0 := (mem_posOrthant_iff.mp hk 0).ne'; have hk1 := (mem_posOrthant_iff.mp hk 1).ne'
  have hk2 := (mem_posOrthant_iff.mp hk 2).ne'; have hk3 := (mem_posOrthant_iff.mp hk 3).ne'
  have hQ0 : vecMatPow μ (topSourceKernel ex342bQ) = 1 := funext fun i ↦ by
    rw [vecMatPow_apply, powerLawMonomial_def, Fin.prod_univ_zero]; rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [equilibriumParam_apply, hQ0, Pi.one_apply, mul_one, vecMatPow_apply, powerLawMonomial_def];
      simp [ex342bG, ex342bCS_toFun, Fin.prod_univ_four, Real.rpow_neg_one]; field_simp);
    norm_num

private lemma ex342bPoly_hasDerivAt (K : ℝ) (θ : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ex342bPoly K (fun _ ↦ s, θ) 0)
      (2 * θ 0 * (1 - 2 * t) + θ 1 * (2 * t - 3 * t ^ 2) - 4 * θ 2 - 4 * K) t := by
  have hid := hasDerivAt_id' t
  have hsub1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub hid).congr_deriv (by norm_num)
  have hsub2 : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t :=
    ((hasDerivAt_const t (2 : ℝ)).fun_sub hid).congr_deriv (by norm_num)
  have h := ((((hid.const_mul (2 * θ 0)).fun_mul hsub1).fun_add
    (((hasDerivAt_pow 2 t).const_mul (θ 1)).fun_mul hsub1)).fun_add
    (hsub2.const_mul (4 * θ 2))).fun_sub (hid.const_mul (4 * K))
  exact h.congr_deriv (by ring)

private lemma ex342bPoly_stateJac_eq (K : ℝ) (α₀ : Fin 1 → ℝ) (θ : Fin 3 → ℝ) :
    stateJac (ex342bPoly K) (α₀, θ) =
      (2 * θ 0 * (1 - 2 * α₀ 0) + θ 1 * (2 * α₀ 0 - 3 * α₀ 0 ^ 2) - 4 * θ 2 - 4 * K) •
        ContinuousLinearMap.id ℝ (Fin 1 → ℝ) :=
  fin1_stateJac_eq_of_hasDerivAt (ex342bPoly_hasDerivAt K θ (α₀ 0))

private lemma ex342bPoly_stateJac_zero_iff (K : ℝ) (α₀ : Fin 1 → ℝ) (θ : Fin 3 → ℝ) :
    stateJac (ex342bPoly K) (α₀, θ) = 0 ↔
      2 * θ 0 * (1 - 2 * α₀ 0) + θ 1 * (2 * α₀ 0 - 3 * α₀ 0 ^ 2) - 4 * θ 2 - 4 * K = 0 := by
  rw [ex342bPoly_stateJac_eq]
  exact ⟨fun h ↦ by simpa using congrFun (congrArg (fun L : _ →L[ℝ] _ ↦ L 1) h) 0,
    fun h ↦ by rw [h, zero_smul]⟩

private lemma ex342bPoly_quad_cubic (K : ℝ) (α₀ : Fin 1 → ℝ) (θ : Fin 3 → ℝ) :
    quadForm (ex342bPoly K) (α₀, θ) (fun _ ↦ 1) (fun _ ↦ 1) 0 =
        -4 * θ 0 + θ 1 * (2 - 6 * α₀ 0) ∧
      cubicForm (ex342bPoly K) (α₀, θ) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 = -6 * θ 1 := by
  let q : Fin 1 → ℝ := fun _ ↦ 1
  have hcd3 : ContDiffAt ℝ 3 (fun y : Fin 1 → ℝ ↦ ex342bPoly K (y, θ)) α₀ :=
    (contDiffAt_ex342bPoly K (α₀, θ)).comp α₀ (contDiffAt_id.prodMk contDiffAt_const)
  have hslice : (fun t : ℝ ↦ ex342bPoly K (α₀ + t • q, θ)) =
      fun t : ℝ ↦ fun _ : Fin 1 ↦ ex342bPoly K (fun _ ↦ α₀ 0 + t, θ) 0 := by
    ext t i; rw [Fin.eq_zero i]; simp [ex342bPoly_apply, q]
  let ψ : ℝ → ℝ := fun t ↦ ex342bPoly K (fun _ ↦ α₀ 0 + t, θ) 0
  let ψ' : ℝ → ℝ := fun t ↦ 2 * θ 0 * (1 - 2 * (α₀ 0 + t)) +
    θ 1 * (2 * (α₀ 0 + t) - 3 * (α₀ 0 + t) ^ 2) - 4 * θ 2 - 4 * K
  let ψ'' : ℝ → ℝ := fun t ↦ -4 * θ 0 + θ 1 * (2 - 6 * (α₀ 0 + t))
  have h1 : ∀ t, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    simpa [ψ, Function.comp_def] using (ex342bPoly_hasDerivAt K θ (α₀ 0 + t)).comp t
      (by simpa using (hasDerivAt_id t).const_add (α₀ 0) : HasDerivAt (fun s ↦ α₀ 0 + s) 1 t)
  have h2 : ∀ t, HasDerivAt ψ' (ψ'' t) t := fun t ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ α₀ 0 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (α₀ 0)
    exact (((((hasDerivAt_const t (1 : ℝ)).fun_sub (hl.const_mul 2)).const_mul (2 * θ 0)).fun_add
      (((hl.const_mul 2).fun_sub ((hl.pow 2).const_mul 3)).const_mul (θ 1))).sub_const
      (4 * θ 2) |>.sub_const (4 * K)).congr_deriv (by simp [ψ'']; ring)
  have h3 : HasDerivAt ψ'' (-6 * θ 1) 0 := by
    have hl : HasDerivAt (fun s : ℝ ↦ α₀ 0 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (α₀ 0)
    exact ((hasDerivAt_const 0 (-4 * θ 0)).fun_add
      (((hasDerivAt_const 0 (2 : ℝ)).fun_sub (hl.const_mul 6)).const_mul (θ 1))).congr_deriv
      (by ring)
  refine ⟨?_, ?_⟩
  · rw [quadForm_diag_eq_iteratedDeriv_two (hcd3.of_le (by norm_num)) q, hslice]
    exact congrFun (fin1_iteratedDeriv_two h1 (by simpa [ψ''] using h2 0)) 0
  · rw [cubicForm_diag_eq_iteratedDeriv_three hcd3 q, hslice]
    exact congrFun (fin1_iteratedDeriv_three h1 h2 h3) 0

private lemma ex342bPoly_satisfiesB5 (K : ℝ) {α₀ : Fin 1 → ℝ} (hα₀ : α₀ ∈ ex342bCS.domain)
    (θ : Fin 3 → ℝ) (hJ : stateJac (ex342bPoly K) (α₀, θ) = 0)
    (hB2 : SatisfiesB2 (ex342bPoly K) (α₀, θ)) :
    SatisfiesB5 (ex342bPoly K) (α₀, θ) := by
  refine satisfiesB5_iff.mpr ⟨0, 1, satisfiesB5By_iff.mpr fun K₁ K₂ hK ↦ ?_⟩
  let a := α₀ 0
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦
    (2 * a * (1 - a)) • p0 + (a ^ 2 * (1 - a)) • p1 + (4 * (2 - a)) • p2
  have hfun_p : (fun η : Fin 3 → ℝ ↦ ex342bPoly K (α₀, η)) =
      fun η ↦ (fun _ ↦ -4 * K * a) + L η := by
    ext η i; rw [Fin.eq_zero i]
    simp only [ex342bPoly_apply, Pi.add_apply, L, ContinuousLinearMap.pi_apply, add_apply,
      smul_apply, p0, p1, p2, ContinuousLinearMap.proj_apply, smul_eq_mul, a]
    ring
  have hdir_val : dirParamDeriv (ex342bPoly K) (α₀, θ) 0 1 K₁ K₂ 0 =
      K₁ * (2 * a * (1 - a)) + K₂ * (a ^ 2 * (1 - a)) := by
    rw [dirParamDeriv_def, paramPartial_def, paramPartial_def, paramDeriv_def, hfun_p,
      (L.hasFDerivAt.const_add (fun _ ↦ -4 * K * a)).fderiv]
    simp [L, p0, p1, p2]
  let M : (Fin 3 → ℝ) →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦
    (2 * (1 - 2 * a)) • p0 + (2 * a - 3 * a ^ 2) • p1 + (-4 : ℝ) • p2
  have hfun_s : (fun η : Fin 3 → ℝ ↦ stateJac (ex342bPoly K) (α₀, η) (fun _ ↦ 1)) =
      fun η ↦ (fun _ ↦ -4 * K) + M η := by
    ext η i; rw [Fin.eq_zero i, ex342bPoly_stateJac_eq K α₀ η]
    simp only [smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      Pi.add_apply, M, ContinuousLinearMap.pi_apply, add_apply, p0, p1, p2,
      ContinuousLinearMap.proj_apply, a]
    ring
  have hdpsj_val : dirParamStateJac (ex342bPoly K) (α₀, θ) 0 1 K₁ K₂ (fun _ ↦ 1) 0 =
      K₁ * (2 * (1 - 2 * a)) + K₂ * (a * (2 - 3 * a)) := by
    rw [dirParamStateJac_def, hfun_s, (M.hasFDerivAt.const_add (fun _ ↦ -4 * K)).fderiv]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, ContinuousLinearMap.pi_apply,
      add_apply, smul_apply, p0, p1, p2, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    ring
  have hrg : LinearMap.range (stateJac (ex342bPoly K) (α₀, θ)).toLinearMap = ⊥ := by
    ext y; simp [hJ]
  by_cases hD1 : dirParamDeriv (ex342bPoly K) (α₀, θ) 0 1 K₁ K₂ = 0
  · refine Or.inr ⟨hD1 ▸ Submodule.zero_mem _, fun q _ hq_ne h _ ↦ ?_⟩
    rw [hrg, Submodule.mem_bot]
    have hD10 : K₁ * (2 * a * (1 - a)) + K₂ * (a ^ 2 * (1 - a)) = 0 := by
      simpa [hdir_val] using congrFun hD1 0
    have hD2_ne : K₁ * (2 * (1 - 2 * a)) + K₂ * (a * (2 - 3 * a)) ≠ 0 := fun hD20 ↦ by
      have ha0 : 0 < a := hα₀.1; have ha1 : 0 < 1 - a := sub_pos.mpr hα₀.2
      have hdet : 0 < 2 * a ^ 2 * (1 - a) ^ 2 := by positivity
      have hk10 : 2 * a ^ 2 * (1 - a) ^ 2 * K₁ = 0 := by
        linear_combination a * (2 - 3 * a) * hD10 - a ^ 2 * (1 - a) * hD20
      have hk20 : 2 * a ^ 2 * (1 - a) ^ 2 * K₂ = 0 := by
        linear_combination 2 * a * (1 - a) * hD20 - 2 * (1 - 2 * a) * hD10
      exact hK (Prod.ext ((mul_eq_zero.mp hk10).resolve_left hdet.ne')
        ((mul_eq_zero.mp hk20).resolve_left hdet.ne'))
    have hqq0 : quadForm (ex342bPoly K) (α₀, θ) (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
      ext i; rw [Fin.eq_zero i]; exact (fin1_satisfiesB2_iff_quadForm_eq_zero hJ).mp hB2
    have hq_eq : q = q 0 • (fun _ : Fin 1 ↦ 1) := by ext i; rw [Fin.eq_zero i]; simp
    have hh_eq : h = h 0 • (fun _ : Fin 1 ↦ 1) := by ext i; rw [Fin.eq_zero i]; simp
    have hqh : quadForm (ex342bPoly K) (α₀, θ) q h = 0 := by
      conv_lhs => rw [hq_eq, hh_eq]
      rw [quadForm_smul_left, quadForm_smul_right, hqq0, smul_zero, smul_zero]
    rw [hqh, sub_zero]
    intro hzero
    have hq0_ne : q 0 ≠ 0 := fun hz ↦ hq_ne (funext fun i ↦ by rw [Fin.eq_zero i]; exact hz)
    have hs : q 0 * (K₁ * (2 * (1 - 2 * a)) + K₂ * (a * (2 - 3 * a))) = 0 := by
      have hc := congrFun hzero 0
      conv_lhs at hc => rw [hq_eq, dirParamStateJac_smul_right, Pi.smul_apply, smul_eq_mul,
        hdpsj_val]
      exact hc
    exact hD2_ne ((mul_eq_zero.mp hs).resolve_left hq0_ne)
  · exact Or.inl (by rwa [hrg, Submodule.mem_bot])

private lemma ex342b_fSq_eq_poly (x₀ : Fin 3 → ℝ)
    (hdim : 0 + 1 = 1 + 0) {p : (Fin 1 → ℝ) × (Fin 4 → ℝ)}
    (hpα : p.1 ∈ ex342bCS.domain) (hpk : p.2 ∈ PosOrthant 4) :
    let fSq := altEqMap ex342bCS ex342bW ex342bG ex342bQ ex342bZ (ex342bZ *ᵥ x₀) hdim
    (4 * p.1 0) * fSq p 0 = ex342bPoly (x₀ 0 + x₀ 1 + x₀ 2) (p.1, ex342bTheta p.2) 0 := by
  intro fSq
  have hp1_eq : ((prodFinEquivL 1 0).symm p.1).1 = p.1 := by
    ext j; rw [Fin.eq_zero j]
    exact congrFun (congrArg Prod.fst (prodFinEquivL_symm_apply 1 0 p.1)) 0
  have hpair : (prodFinEquivL 1 0).symm p.1 = (p.1, (0 : Fin 0 → ℝ)) :=
    Prod.ext hp1_eq (funext fun i ↦ Fin.elim0 i)
  have hfsq0 : fSq p 0 =
      (ex342bZ *ᵥ equilibriumParam ex342bCS ex342bG ex342bQ (p.1, (0 : Fin 0 → ℝ)) p.2 -
        ex342bZ *ᵥ x₀) 0 := by
    dsimp only [fSq]; rw [altEqMap_def, castFinEquivL_apply]
    change (prodFinEquivL 0 1) (altEqBlockMap ex342bCS ex342bW ex342bG ex342bQ ex342bZ
      (ex342bZ *ᵥ x₀) ((prodFinEquivL 1 0).symm p.1, p.2)) (Fin.natAdd 0 0) = _
    rw [prodFinEquivL_apply_natAdd, altEqBlockMap_snd, hpair]
  have hz_sub (u v : Fin 3 → ℝ) :
      (ex342bZ *ᵥ u - ex342bZ *ᵥ v) 0 = u 0 + u 1 + u 2 - (v 0 + v 1 + v 2) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hθ0 : ex342bTheta p.2 0 = p.2 0 / p.2 2 := rfl
  have hθ1 : ex342bTheta p.2 1 = p.2 0 ^ 2 / (p.2 1 * p.2 2) := rfl
  have hθ2 : ex342bTheta p.2 2 = p.2 1 / p.2 3 := rfl
  have hc := ex342b_equilibriumParam_coords hpα (0 : Fin 0 → ℝ) hpk
  have h1 := (mem_posOrthant_iff.mp hpk 1).ne'; have h2 := (mem_posOrthant_iff.mp hpk 2).ne'
  have h3 := (mem_posOrthant_iff.mp hpk 3).ne'; have hp0 := hpα.1.ne'
  rw [hfsq0, hz_sub, hc.1, hc.2.1, hc.2.2, ex342bPoly_apply]; dsimp only
  rw [hθ0, hθ1, hθ2]; field_simp; ring

private lemma ex342b_cusp_bridge {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ PosOrthant 3)
    {k₀ : Fin 4 → ℝ} (hk₀ : k₀ ∈ PosOrthant 4)
    {α₀ : Fin 1 → ℝ} (hα₀ : α₀ ∈ ex342bCS.domain) {μ₀ : Fin 0 → ℝ} (hμ₀ : μ₀ ∈ PosOrthant 0)
    (hzero : altEqBlockMap ex342bCS ex342bW ex342bG ex342bQ ex342bZ (ex342bZ *ᵥ x₀)
      ((α₀, μ₀), k₀) = 0)
    (hFx : equilibriumParam ex342bCS ex342bG ex342bQ (α₀, μ₀) k₀ = x₀)
    (hB0 : SatisfiesB0 (stoichRestrictedMap ex342bNetwork x₀) (0, k₀) ∨
      SatisfiesB0 (ex342bPoly (x₀ 0 + x₀ 1 + x₀ 2)) (α₀, ex342bTheta k₀)) :
    (HasNondegenerateCuspAt (stoichRestrictedMap ex342bNetwork x₀) (0, k₀) ↔
      HasNondegenerateCuspAt (ex342bPoly (x₀ 0 + x₀ 1 + x₀ 2)) (α₀, ex342bTheta k₀)) ∧
    (HasUnfoldedCuspAt (stoichRestrictedMap ex342bNetwork x₀) (0, k₀) ↔
      HasUnfoldedCuspAt (ex342bPoly (x₀ 0 + x₀ 1 + x₀ 2)) (α₀, ex342bTheta k₀)) := by
  let hdim := altEq_dim_eq ex342bCS networkFactorsOver_ex342b isSolvabilityMatrix_ex342b
    isSourceKernelMatrix_ex342b isConservationMatrix_ex342b
  let z₀ : Fin (1 + 0) → ℝ := prodFinEquivL 1 0 (α₀, μ₀)
  let fSq := altEqMap ex342bCS ex342bW ex342bG ex342bQ ex342bZ (ex342bZ *ᵥ x₀) hdim
  let K := x₀ 0 + x₀ 1 + x₀ 2
  let f_mid : (Fin 1 → ℝ) × (Fin 4 → ℝ) → Fin 1 → ℝ := fun p ↦
    ex342bPoly K (p.1, ex342bTheta p.2)
  let c : (Fin 1 → ℝ) × (Fin 4 → ℝ) → ℝ := fun p ↦ 4 * p.1 0
  have hz₀_eq : z₀ = α₀ := funext fun i ↦ by
    rw [Fin.eq_zero i]; exact prodFinEquivL_apply_castAdd 1 0 (α₀, μ₀) 0
  have heq_pre : ∀ᶠ p in 𝓝 (z₀, k₀), f_mid p = c p • fSq p := by
    filter_upwards [(ex342bCS.isOpen_domain.prod (isOpen_posOrthant 4)).mem_nhds
      ⟨hz₀_eq.symm ▸ hα₀, hk₀⟩] with p ⟨hpα, hpk⟩
    ext i; rw [Fin.eq_zero i]; exact (ex342b_fSq_eq_poly x₀ hdim hpα hpk).symm
  have heq_inv : ∀ᶠ p in 𝓝 (z₀, k₀), fSq p = (c p)⁻¹ • f_mid p := by
    filter_upwards [(ex342bCS.isOpen_domain.prod (isOpen_posOrthant 4)).mem_nhds
      ⟨hz₀_eq.symm ▸ hα₀, hk₀⟩] with p ⟨hpα, hpk⟩
    ext i; rw [Fin.eq_zero i, Pi.smul_apply, smul_eq_mul]
    exact (eq_inv_mul_iff_mul_eq₀ (by dsimp [c]; linarith [hpα.1])).mpr
      (ex342b_fSq_eq_poly x₀ hdim hpα hpk)
  have hf_sq0 : fSq (z₀, k₀) = 0 :=
    (altEqMap_eq_zero_iff ex342bCS ex342bW ex342bG ex342bQ ex342bZ (ex342bZ *ᵥ x₀) hdim
      (z₀, k₀)).mpr (by dsimp only [z₀]; rw [ContinuousLinearEquiv.symm_apply_apply]; exact hzero)
  have hf_mid0 : f_mid (z₀, k₀) = 0 := by rw [heq_pre.self_of_nhds, hf_sq0, smul_zero]
  have hc0 : c (z₀, k₀) ≠ 0 := by dsimp [c]; rw [hz₀_eq]; linarith [hα₀.1]
  have hf_cd : ContDiffAt ℝ 3 fSq (z₀, k₀) :=
    (contDiffAt_altEqMap ex342bCS ex342bW ex342bG ex342bQ ex342bZ (ex342bZ *ᵥ x₀) hdim
      (by dsimp only [z₀]; rw [ContinuousLinearEquiv.symm_apply_apply]; exact hα₀)
      (by dsimp only [z₀]; rw [ContinuousLinearEquiv.symm_apply_apply]; exact hμ₀)
      hk₀).of_le (by norm_num)
  have hc_cd : ContDiffAt ℝ 3 c (z₀, k₀) :=
    ((4 : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 4 → ℝ)))).contDiff.contDiffAt
  have hmid_cd : ContDiffAt ℝ 1 (fun y ↦ f_mid (y, k₀)) z₀ :=
    (((contDiffAt_ex342bPoly K (z₀, ex342bTheta k₀)).of_le (by norm_num)).comp (z₀, k₀)
      (contDiff_fst.contDiffAt.prodMk
        ((contDiffAt_ex342bTheta hk₀).comp (z₀, k₀) contDiff_snd.contDiffAt))).comp z₀
      (contDiffAt_id.prodMk contDiffAt_const)
  have hinv_diff : DifferentiableAt ℝ (fun y : Fin 1 → ℝ ↦ (4 * y 0)⁻¹) z₀ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiableAt.const_mul
      (4 : ℝ)).inv (by rw [hz₀_eq]; change 4 * α₀ 0 ≠ 0; linarith [hα₀.1])
  have hJ_of_B0 : ∀ {g : (Fin 1 → ℝ) × (Fin 4 → ℝ) → Fin 1 → ℝ} {q : Fin 1 → ℝ},
      SatisfiesB0 g (q, k₀) → stateJac g (q, k₀) = 0 := fun {g q} hB0g ↦ by
    have hker : LinearMap.ker (stateJac g (q, k₀)).toLinearMap = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((satisfiesB0_iff.mp hB0g).trans (by simp : (1 : ℕ) = Module.finrank ℝ (Fin 1 → ℝ)))
    ext v i
    have hv : v ∈ LinearMap.ker (stateJac g (q, k₀)).toLinearMap := hker ▸ trivial
    exact congrFun hv i
  have hB0_mid_iff : SatisfiesB0 fSq (z₀, k₀) ↔ SatisfiesB0 f_mid (z₀, k₀) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hJ := fin1_stateJac_eq_zero_of_smul heq_pre hf_sq0
        ((hf_cd.comp z₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
        ((hc_cd.comp z₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
        (hJ_of_B0 h)
      exact (satisfiesB1_of_stateJac_eq_zero_fin1 hJ).satisfiesB0
    · have hJ := fin1_stateJac_eq_zero_of_smul heq_inv hf_mid0
        (hmid_cd.differentiableAt one_ne_zero) hinv_diff (hJ_of_B0 h)
      exact (satisfiesB1_of_stateJac_eq_zero_fin1 hJ).satisfiesB0
  have hB0_rep : SatisfiesB0 f_mid (z₀, k₀) ↔
      SatisfiesB0 (ex342bPoly K) (α₀, ex342bTheta k₀) := by
    rw [← hz₀_eq]
    exact reparam_satisfiesB0 (Eventually.of_forall fun _ ↦ rfl :
      ∀ᶠ p in 𝓝 (z₀, k₀), f_mid p = ex342bPoly K (p.1, ex342bTheta p.2))
  have hB0_res : SatisfiesB0 (stoichRestrictedMap ex342bNetwork x₀) (0, k₀) := by
    rcases hB0 with h | h
    · exact h
    · have hsq := hB0_mid_iff.mpr (hB0_rep.mpr h)
      have halt := (satisfiesB0_altEqMap_iff_altEqBlockMap ex342bCS ex342bW ex342bG ex342bQ
        ex342bZ (ex342bZ *ᵥ x₀) hdim z₀ k₀).mp hsq
      rw [show (prodFinEquivL 1 0).symm z₀ = (α₀, μ₀) from
        (prodFinEquivL 1 0).symm_apply_apply (α₀, μ₀)] at halt
      rw [← hFx]
      exact (satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap networkFactorsOver_ex342b ex342bCS
        (ex342bZ *ᵥ x₀) isSolvabilityMatrix_ex342b isSourceKernelMatrix_ex342b
        isAugGenInverse_ex342b isConservationMatrix_ex342b hα₀ hμ₀ hk₀ hzero).mpr halt
  have heq : massActionMap ex342bNetwork (x₀, k₀) = 0 := by
    have hmap := equilibriumParam_mapsTo_equilibria networkFactorsOver_ex342b ex342bCS
      (ex342bZ *ᵥ x₀) isSolvabilityMatrix_ex342b isSourceKernelMatrix_ex342b
      isAugGenInverse_ex342b hk₀ ⟨⟨hα₀, hμ₀⟩, hzero⟩
    simpa [hFx] using hmap.2
  have hdeg : IsDegenerateEquilibrium ex342bNetwork x₀ k₀ := by
    obtain ⟨q, hq_ker, hq_ne⟩ := hB0_res.exists_ne_zero_mem_ker
    rw [isDegenerateEquilibrium_iff]
    exact ⟨hx₀, hk₀, heq, q, hq_ne, (mem_ker_stateJac_stoichRestrictedMap_iff _ _ _ q).mp hq_ker⟩
  have hB1_res := ex342b_satisfiesB1_of_degenerate hdeg
  have hB0_res' : SatisfiesB0 (stoichRestrictedMap ex342bNetwork
      (equilibriumParam ex342bCS ex342bG ex342bQ (α₀, μ₀) k₀)) (0, k₀) := hFx.symm ▸ hB0_res
  have hB1_res' : SatisfiesB1 (stoichRestrictedMap ex342bNetwork
      (equilibriumParam ex342bCS ex342bG ex342bQ (α₀, μ₀) k₀)) (0, k₀) := hFx.symm ▸ hB1_res
  have hB0_alt := (satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap networkFactorsOver_ex342b
    ex342bCS (ex342bZ *ᵥ x₀) isSolvabilityMatrix_ex342b isSourceKernelMatrix_ex342b
    isAugGenInverse_ex342b isConservationMatrix_ex342b hα₀ hμ₀ hk₀ hzero).mp hB0_res'
  have hmain := foldcuspmain networkFactorsOver_ex342b ex342bCS (ex342bZ *ᵥ x₀)
    isSolvabilityMatrix_ex342b isSourceKernelMatrix_ex342b isAugGenInverse_ex342b
    isConservationMatrix_ex342b hα₀ hμ₀ hk₀ hzero hB0_alt
  have hB0_sq : SatisfiesB0 fSq (z₀, k₀) :=
    (satisfiesB0_altEqMap_iff_altEqBlockMap ex342bCS ex342bW ex342bG ex342bQ ex342bZ
      (ex342bZ *ᵥ x₀) hdim z₀ k₀).mpr
      (by dsimp only [z₀]; rw [ContinuousLinearEquiv.symm_apply_apply]; exact hB0_alt)
  have hB1_sq := satisfiesB1_of_satisfiesB0_fin1 hB0_sq
  have hB1_mid := satisfiesB1_of_satisfiesB0_fin1 (hB0_mid_iff.mp hB0_sq)
  have hfc := hmain.2.2.2.2.2.2.2 hB1_res' hB1_sq
  have hsc := scalarPrefactor_fold_cusp heq_pre hf_sq0 hc0 hf_cd hc_cd hB1_sq hB1_mid
  have hrep := reparam_fold_cusp (Eventually.of_forall fun _ ↦ rfl :
      ∀ᶠ p in 𝓝 (z₀, k₀), f_mid p = ex342bPoly K (p.1, ex342bTheta p.2))
    ((contDiffAt_ex342bPoly K (z₀, ex342bTheta k₀)).of_le (by norm_num))
    (contDiffAt_ex342bTheta hk₀) (surjective_fderiv_ex342bTheta hk₀)
  have hnc_sc : HasNondegenerateCuspAt fSq (z₀, k₀) ↔ HasNondegenerateCuspAt f_mid (z₀, k₀) := by
    simp only [hasNondegenerateCuspAt_iff, isPotentialCuspPointAt_iff, hf_sq0, hf_mid0,
      hB1_sq, hB1_mid, hsc.2.1, hsc.2.2.2.1]
  have hnc_rep : HasNondegenerateCuspAt f_mid (z₀, k₀) ↔
      HasNondegenerateCuspAt (ex342bPoly K) (α₀, ex342bTheta k₀) := by
    rw [← hz₀_eq]
    simp only [hasNondegenerateCuspAt_iff, isPotentialCuspPointAt_iff, hf_mid0,
      show ex342bPoly K (z₀, ex342bTheta k₀) = 0 from hf_mid0, hrep.2.1, hrep.2.2.1, hrep.2.2.2.2.1]
  refine ⟨?_, ?_⟩
  · have hnc := hfc.2.2.2.2.1
    rw [hFx] at hnc
    exact hnc.trans (hnc_sc.trans hnc_rep)
  · have huc := hfc.2.2.2.2.2.2
    rw [hFx] at huc
    have hur : HasUnfoldedCuspAt f_mid (z₀, k₀) ↔
        HasUnfoldedCuspAt (ex342bPoly K) (α₀, ex342bTheta k₀) := by
      conv_rhs => rw [← hz₀_eq]
      exact hrep.2.2.2.2.2.2.2
    exact huc.trans (hsc.2.2.2.2.2.2.trans hur)

/-- **Example `\label{ex342b}`, complete cusp characterization**: for all
$(x_0, \kappa_0) \in \mathbb{R}^3_+ \times \mathbb{R}^4_+$, `stoichRestrictedMap ex342bNetwork x₀`
has a nondegenerate (equivalently, unfolded) cusp bifurcation at $(0, \kappa_0)$ if and only if
there exist $(\alpha, \beta, \gamma) \in (0, 1/3) \times \mathbb{R}_+ \times \mathbb{R}_+$ with
$x_0 = \left(\frac{\beta(1-3\alpha)(1-\alpha)}{4}, \frac{\alpha\beta(1-\alpha)}{4},
\frac{\alpha^2\beta(2-\alpha)}{8}\right)$ and
$\kappa_0 = \gamma\left(\frac{2}{(1-3\alpha)\beta}, \frac{1}{\beta},
\frac{4}{(1-3\alpha)^2\beta^2}, \frac{8}{\alpha^3\beta^2}\right)$. -/
theorem ex342b_cusp_iff {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ PosOrthant 3)
    {k₀ : Fin 4 → ℝ} (hk₀ : k₀ ∈ PosOrthant 4) :
    (HasNondegenerateCuspAt (stoichRestrictedMap ex342bNetwork x₀) (0, k₀) ↔
      ∃ (α β γ : ℝ), 0 < α ∧ α < 1 / 3 ∧ 0 < β ∧ 0 < γ ∧
        x₀ = ![β * (1 - 3 * α) * (1 - α) / 4, α * β * (1 - α) / 4,
          α ^ 2 * β * (2 - α) / 8] ∧
        k₀ = ![2 * γ / ((1 - 3 * α) * β), γ / β,
          4 * γ / ((1 - 3 * α) ^ 2 * β ^ 2), 8 * γ / (α ^ 3 * β ^ 2)]) ∧
    (HasUnfoldedCuspAt (stoichRestrictedMap ex342bNetwork x₀) (0, k₀) ↔
      ∃ (α β γ : ℝ), 0 < α ∧ α < 1 / 3 ∧ 0 < β ∧ 0 < γ ∧
        x₀ = ![β * (1 - 3 * α) * (1 - α) / 4, α * β * (1 - α) / 4,
          α ^ 2 * β * (2 - α) / 8] ∧
        k₀ = ![2 * γ / ((1 - 3 * α) * β), γ / β,
          4 * γ / ((1 - 3 * α) ^ 2 * β ^ 2), 8 * γ / (α ^ 3 * β ^ 2)]) := by
  have hk0 := mem_posOrthant_iff.mp hk₀ 0; have hk1 := mem_posOrthant_iff.mp hk₀ 1
  have hk2 := mem_posOrthant_iff.mp hk₀ 2; have hk3 := mem_posOrthant_iff.mp hk₀ 3
  have honly : HasNondegenerateCuspAt (stoichRestrictedMap ex342bNetwork x₀) (0, k₀) →
      ∃ (α β γ : ℝ), 0 < α ∧ α < 1 / 3 ∧ 0 < β ∧ 0 < γ ∧
        x₀ = ![β * (1 - 3 * α) * (1 - α) / 4, α * β * (1 - α) / 4,
          α ^ 2 * β * (2 - α) / 8] ∧
        k₀ = ![2 * γ / ((1 - 3 * α) * β), γ / β,
          4 * γ / ((1 - 3 * α) ^ 2 * β ^ 2), 8 * γ / (α ^ 3 * β ^ 2)] := by
    intro hcusp
    obtain ⟨h0_res, hB1_res, -⟩ := isPotentialCuspPointAt_iff.mp
      (hasNondegenerateCuspAt_iff.mp hcusp).1
    have heq : massActionMap ex342bNetwork (x₀, k₀) = 0 := by
      ext i; simpa [coe_stoichRestrictedMap] using congrFun (congrArg Subtype.val h0_res) i
    obtain ⟨⟨hα₀, hμ₀⟩, hzero, hFx⟩ := equilibriumParamInv_rightInv networkFactorsOver_ex342b
      ex342bCS (ex342bZ *ᵥ x₀) isSolvabilityMatrix_ex342b isSourceKernelMatrix_ex342b
      isAugGenInverse_ex342b hk₀ ((mem_posStoichClass_iff _ _ _).mpr ⟨hx₀, rfl⟩) heq
    set α₀ := (equilibriumParamInv ex342bCS ex342bG ex342bQ k₀ x₀).1
    have hpoly_cusp := (ex342b_cusp_bridge hx₀ hk₀ hα₀ hμ₀ hzero hFx
      (Or.inl hB1_res.satisfiesB0)).1.mp hcusp
    obtain ⟨hf0, hB1_p, hB2_p⟩ := isPotentialCuspPointAt_iff.mp
      (hasNondegenerateCuspAt_iff.mp hpoly_cusp).1
    have hJ_p : stateJac (ex342bPoly (x₀ 0 + x₀ 1 + x₀ 2)) (α₀, ex342bTheta k₀) = 0 := by
      have hker : LinearMap.ker (stateJac (ex342bPoly (x₀ 0 + x₀ 1 + x₀ 2))
          (α₀, ex342bTheta k₀)).toLinearMap = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          ((satisfiesB0_iff.mp hB1_p.satisfiesB0).trans (by simp))
      ext v i; exact congrFun (hker ▸ trivial : v ∈ LinearMap.ker _) i
    have h1 : (ex342bPoly (x₀ 0 + x₀ 1 + x₀ 2)) (α₀, ex342bTheta k₀) 0 = 0 := congrFun hf0 0
    have h2 := (ex342bPoly_stateJac_zero_iff (x₀ 0 + x₀ 1 + x₀ 2) α₀ (ex342bTheta k₀)).mp hJ_p
    have h3 : -4 * ex342bTheta k₀ 0 + ex342bTheta k₀ 1 * (2 - 6 * α₀ 0) = 0 := by
      rw [← (ex342bPoly_quad_cubic (x₀ 0 + x₀ 1 + x₀ 2) α₀ (ex342bTheta k₀)).1]
      exact (fin1_satisfiesB2_iff_quadForm_eq_zero hJ_p).mp hB2_p
    let a : ℝ := α₀ 0; let β : ℝ := ex342bTheta k₀ 1; let γ : ℝ := k₀ 1 * β
    have ha0 : 0 < a := hα₀.1
    have hθ_pos := ex342bTheta_mem_posOrthant hk₀
    have hθ0_pos : 0 < ex342bTheta k₀ 0 := mem_posOrthant_iff.mp hθ_pos 0
    have hβ_pos : 0 < β := mem_posOrthant_iff.mp hθ_pos 1
    have hγ_pos : 0 < γ := mul_pos hk1 hβ_pos
    have hθ0_eq : ex342bTheta k₀ 0 = (1 - 3 * a) * β / 2 := by linarith
    have ha13 : a < 1 / 3 := by nlinarith
    have hθ2_eq : ex342bTheta k₀ 2 = a ^ 3 * β / 8 := by
      simp only [ex342bPoly_apply] at h1
      linear_combination (1 / 8 : ℝ) * (h1 - a * h2) + (a ^ 2 / 16) * h3
    have ht0 : k₀ 0 / k₀ 2 = (1 - 3 * a) * β / 2 := hθ0_eq
    have ht1 : k₀ 0 ^ 2 / (k₀ 1 * k₀ 2) = β := rfl
    have ht2 : k₀ 1 / k₀ 3 = a ^ 3 * β / 8 := hθ2_eq
    refine ⟨a, β, γ, ha0, ha13, hβ_pos, hγ_pos, ?_, ?_⟩
    · have hc := ex342b_equilibriumParam_coords hα₀
        (equilibriumParamInv ex342bCS ex342bG ex342bQ k₀ x₀).2 hk₀
      have h0' : x₀ 0 = ((1 - 3 * a) * β / 2) * (1 - a) / 2 := by rw [← hFx, hc.1, ht0]
      have h1' : x₀ 1 = β * a * (1 - a) / 4 := by rw [← hFx, hc.2.1, ht1]
      have h2' : x₀ 2 = (a ^ 3 * β / 8) * (2 - a) / a := by rw [← hFx, hc.2.2, ht2]
      ext i; fin_cases i
      · change x₀ 0 = β * (1 - 3 * a) * (1 - a) / 4; rw [h0']; ring
      · change x₀ 1 = a * β * (1 - a) / 4; rw [h1']; ring
      · change x₀ 2 = a ^ 2 * β * (2 - a) / 8; rw [h2']; field_simp [ha0.ne']
    · have hk1_eq : k₀ 1 = γ / β := by simp [γ]; field_simp
      have h13 : 1 - 3 * a ≠ 0 := by linarith
      have hk0_eq : k₀ 0 = 2 * γ / ((1 - 3 * a) * β) := by
        have hdiv : k₀ 0 / k₀ 1 = 2 / (1 - 3 * a) := by
          have hd : k₀ 0 ^ 2 / (k₀ 1 * k₀ 2) / (k₀ 0 / k₀ 2) = β / ((1 - 3 * a) * β / 2) := by
            rw [ht1, ht0]
          convert hd using 1 <;> field_simp
        rw [hk1_eq] at hdiv
        exact (div_eq_iff (div_pos hγ_pos hβ_pos).ne').mp hdiv |>.trans (by field_simp)
      have hk2_eq : k₀ 2 = 4 * γ / ((1 - 3 * a) ^ 2 * β ^ 2) := by
        have h := (div_eq_iff hk2.ne').mp ht0; rw [hk0_eq] at h; field_simp at h ⊢; linarith
      have hk3_eq : k₀ 3 = 8 * γ / (a ^ 3 * β ^ 2) := by
        have h := (div_eq_iff hk3.ne').mp ht2; rw [hk1_eq] at h; field_simp at h ⊢; linarith
      ext i; fin_cases i <;> simp [hk0_eq, hk1_eq, hk2_eq, hk3_eq]
  have hback : (∃ (α β γ : ℝ), 0 < α ∧ α < 1 / 3 ∧ 0 < β ∧ 0 < γ ∧
      x₀ = ![β * (1 - 3 * α) * (1 - α) / 4, α * β * (1 - α) / 4,
        α ^ 2 * β * (2 - α) / 8] ∧
      k₀ = ![2 * γ / ((1 - 3 * α) * β), γ / β,
        4 * γ / ((1 - 3 * α) ^ 2 * β ^ 2), 8 * γ / (α ^ 3 * β ^ 2)]) →
      HasUnfoldedCuspAt (stoichRestrictedMap ex342bNetwork x₀) (0, k₀) := by
    rintro ⟨a, β, γ, ha0, ha13, hβ0, hγ0, hx_eq, hk_eq⟩
    let α₀ : Fin 1 → ℝ := fun _ ↦ a; let μ₀ : Fin 0 → ℝ := 0
    have hα₀ : α₀ ∈ ex342bCS.domain := ⟨ha0, by linarith⟩
    have hμ₀ : μ₀ ∈ PosOrthant 0 := mem_posOrthant_iff.mpr fun i ↦ Fin.elim0 i
    have ha1_ne : 1 - a ≠ 0 := by linarith
    have h13_ne : 1 - 3 * a ≠ 0 := by linarith
    have hk0_eq : k₀ 0 = 2 * γ / ((1 - 3 * a) * β) := by simp [hk_eq]
    have hk1_eq : k₀ 1 = γ / β := by simp [hk_eq]
    have hk2_eq : k₀ 2 = 4 * γ / ((1 - 3 * a) ^ 2 * β ^ 2) := by simp [hk_eq]
    have hk3_eq : k₀ 3 = 8 * γ / (a ^ 3 * β ^ 2) := by simp [hk_eq]
    have hθ0 : ex342bTheta k₀ 0 = (1 - 3 * a) * β / 2 := by
      change k₀ 0 / k₀ 2 = _
      rw [hk0_eq, hk2_eq]; field_simp [h13_ne, hβ0.ne', hγ0.ne']; norm_num
    have hθ1 : ex342bTheta k₀ 1 = β := by
      change k₀ 0 ^ 2 / (k₀ 1 * k₀ 2) = _; rw [hk0_eq, hk1_eq, hk2_eq]
      field_simp [h13_ne, hβ0.ne', hγ0.ne']; ring
    have hθ2 : ex342bTheta k₀ 2 = a ^ 3 * β / 8 := by
      change k₀ 1 / k₀ 3 = _; rw [hk1_eq, hk3_eq]; field_simp [ha0.ne', hβ0.ne', hγ0.ne']
    have hx0_eq : x₀ 0 = β * (1 - 3 * a) * (1 - a) / 4 := by simp [hx_eq]
    have hx1_eq : x₀ 1 = a * β * (1 - a) / 4 := by simp [hx_eq]
    have hx2_eq : x₀ 2 = a ^ 2 * β * (2 - a) / 8 := by simp [hx_eq]
    have hFx : equilibriumParam ex342bCS ex342bG ex342bQ (α₀, μ₀) k₀ = x₀ := by
      have hc := ex342b_equilibriumParam_coords hα₀ μ₀ hk₀
      ext i; fin_cases i
      · change equilibriumParam ex342bCS ex342bG ex342bQ (α₀, μ₀) k₀ 0 = x₀ 0
        rw [hc.1, show k₀ 0 / k₀ 2 = ex342bTheta k₀ 0 from rfl, hθ0, hx0_eq]
        dsimp only [α₀]; ring
      · change equilibriumParam ex342bCS ex342bG ex342bQ (α₀, μ₀) k₀ 1 = x₀ 1
        rw [hc.2.1, show k₀ 0 ^ 2 / (k₀ 1 * k₀ 2) = ex342bTheta k₀ 1 from rfl, hθ1, hx1_eq]
        dsimp only [α₀]; ring
      · change equilibriumParam ex342bCS ex342bG ex342bQ (α₀, μ₀) k₀ 2 = x₀ 2
        rw [hc.2.2, show k₀ 1 / k₀ 3 = ex342bTheta k₀ 2 from rfl, hθ2, hx2_eq]
        dsimp only [α₀]; field_simp [ha0.ne']
    have hzero : altEqBlockMap ex342bCS ex342bW ex342bG ex342bQ ex342bZ (ex342bZ *ᵥ x₀)
        ((α₀, μ₀), k₀) = 0 :=
      (altEqBlockMap_eq_zero_iff ex342bCS ex342bW ex342bG ex342bQ ex342bZ (ex342bZ *ᵥ x₀)
        (α₀, μ₀) k₀).mpr ⟨funext fun i ↦ Fin.elim0 i, congrArg (ex342bZ *ᵥ ·) hFx⟩
    let K := x₀ 0 + x₀ 1 + x₀ 2
    have hK_eq : K = (2 - 6 * a + 6 * a ^ 2 - a ^ 3) * β / 8 := by
      dsimp only [K]; rw [hx0_eq, hx1_eq, hx2_eq]; ring
    have hf0 : ex342bPoly K (α₀, ex342bTheta k₀) = 0 := by
      ext i; rw [Fin.eq_zero i, ex342bPoly_apply, Pi.zero_apply]; dsimp only
      rw [hθ0, hθ1, hθ2, hK_eq]; dsimp only [α₀]; ring
    have hJ : stateJac (ex342bPoly K) (α₀, ex342bTheta k₀) = 0 :=
      (ex342bPoly_stateJac_zero_iff K α₀ (ex342bTheta k₀)).mpr (by
        rw [hθ0, hθ1, hθ2, hK_eq]; dsimp only [α₀]; ring)
    have hB1 := satisfiesB1_of_stateJac_eq_zero_fin1 hJ
    have hB2 : SatisfiesB2 (ex342bPoly K) (α₀, ex342bTheta k₀) :=
      (fin1_satisfiesB2_iff_quadForm_eq_zero hJ).mpr (by
        rw [(ex342bPoly_quad_cubic K α₀ (ex342bTheta k₀)).1, hθ0, hθ1]
        dsimp only [α₀]; ring)
    have hB4 : SatisfiesB4 (ex342bPoly K) (α₀, ex342bTheta k₀) :=
      (fin1_satisfiesB4_iff_cubicForm_ne_zero hJ hB2).mpr (by
        rw [(ex342bPoly_quad_cubic K α₀ (ex342bTheta k₀)).2, hθ1]; linarith)
    have hpoly_uc : HasUnfoldedCuspAt (ex342bPoly K) (α₀, ex342bTheta k₀) :=
      hasUnfoldedCuspAt_iff.mpr
        ⟨hasNondegenerateCuspAt_iff.mpr ⟨isPotentialCuspPointAt_iff.mpr ⟨hf0, hB1, hB2⟩, hB4⟩,
          ex342bPoly_satisfiesB5 K hα₀ (ex342bTheta k₀) hJ hB2⟩
    exact (ex342b_cusp_bridge hx₀ hk₀ hα₀ hμ₀ hzero hFx
      (Or.inr hB1.satisfiesB0)).2.mpr hpoly_uc
  exact ⟨⟨honly, fun h ↦ (hasUnfoldedCuspAt_iff.mp (hback h)).1⟩,
    ⟨fun h ↦ honly (hasUnfoldedCuspAt_iff.mp h).1, hback⟩⟩

/-- **Erratum counterexample for `FoldCusp.tex` line 164**: at
$(\alpha, \beta, \gamma) = (1/4, 1, 1)$, $x_0 = (3/64, 3/64, 7/512)$ and the printed rate vector
$\kappa_0 = (8, 1, 64, 128)$ from $\kappa_4 = 8\gamma / (\alpha^2 \beta^2)$ fail to vanish under
`massActionMap ex342bNetwork`. -/
theorem ex342b_printed_line164_counterexample :
    let α : ℝ := 1 / 4
    let β : ℝ := 1
    let γ : ℝ := 1
    let x₀ : Fin 3 → ℝ := ![β * (1 - 3 * α) * (1 - α) / 4, α * β * (1 - α) / 4,
      α ^ 2 * β * (2 - α) / 8]
    let k₀ : Fin 4 → ℝ := ![2 * γ / ((1 - 3 * α) * β), γ / β,
      4 * γ / ((1 - 3 * α) ^ 2 * β ^ 2), 8 * γ / (α ^ 2 * β ^ 2)]
    0 < α ∧ α < 1 / 3 ∧ 0 < β ∧ 0 < γ ∧
      x₀ = ![3 / 64, 3 / 64, 7 / 512] ∧ k₀ = ![8, 1, 64, 128] ∧
      x₀ ∈ PosOrthant 3 ∧ k₀ ∈ PosOrthant 4 ∧
      massActionMap ex342bNetwork (x₀, k₀) ≠ 0 := by
  intro α β γ x₀ k₀
  have hx : x₀ = ![3 / 64, 3 / 64, 7 / 512] := by ext i; fin_cases i <;> norm_num [x₀, α, β]
  have hk : k₀ = ![8, 1, 64, 128] := by ext i; fin_cases i <;> norm_num [k₀, α, β, γ]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hx, hk, ?_, ?_, ?_⟩
  · rw [mem_posOrthant_iff]; intro i; rw [hx]; fin_cases i <;> norm_num
  · rw [mem_posOrthant_iff]; intro i; rw [hk]; fin_cases i <;> norm_num
  · intro h0
    have hc := congrFun h0 0
    rw [massActionMap_ex342bNetwork, hx, hk] at hc
    norm_num at hc

end CuspCharacterization

end Papers.arxiv_2609_07265
