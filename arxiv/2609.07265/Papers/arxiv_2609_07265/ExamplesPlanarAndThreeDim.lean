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
# Motivating Planar Example

Formalization of Examples `\label{Ex1}`/`\label{Ex1a}` and the Bogdanov--Takens remark in Section 5
of Murad Banaji, *"On the computation of fold and cusp bifurcations in mass action networks via dual
equations"* (`arXiv:2609.07265`), under standard Lean axioms inside
`namespace Papers.arxiv_2609_07265`. (Example `\label{ex342b}` is formalized in
`Example342b.lean`.)

## Main declarations
- `ex1Network`, `massActionMap_ex1Network`, `isFullRankNetwork_ex1`, `ex1W`, `ex1G`, `ex1CS`,
  `ex1AltPoly`, `ex1_equilibria_dichotomy`, `ex1_unfolded_fold_iff`: Example `\label{Ex1}` /
  `\label{Ex1a}` planar $(2, 4, 2)$ network, equilibrium dichotomy (i)--(iii), Bogdanov--Takens
  spectral degeneracy at $\kappa_3 = \frac{2}{3}\kappa_4$, and unfolded fold characterization (iv).

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`):
  - Section 2, Example `\label{Ex1}` (lines 107–136);
  - Section 4.4, Example `\label{Ex1a}` (lines 740–755);
  - Section 5, Remark on simple degeneracy (lines 785–787).

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Polynomial Set Topology
open scoped ContDiff Matrix

/-! ## Shared Small-Dimension Spectral and 1D Helpers -/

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
  have hJ : stateJac f p₀ = 0 := by
    ext v i
    have hv : v ∈ LinearMap.ker (stateJac f p₀).toLinearMap := hker ▸ trivial
    exact congrFun hv i
  exact satisfiesB1_of_stateJac_eq_zero_fin1 hJ

private lemma fin2_charpoly_of_det_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.Finite ℝ E] (b : Module.Basis (Fin 2) ℝ E) (L : Module.End ℝ E)
    (hdet : (LinearMap.toMatrix b b L).det = 0) :
    L.charpoly = X * (X - C (LinearMap.toMatrix b b L).trace) := by
  rw [← LinearMap.charpoly_toMatrix (f := L) b, Matrix.charpoly_fin_two, hdet, map_zero,
    add_zero]
  ring

private lemma fin2_mulVec_injective_of_det_ne_zero (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : M.det ≠ 0) : Function.Injective M.mulVec := by
  intro u v huv
  rw [← sub_eq_zero]
  have hmul : M *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have h0 : M 0 0 * (u - v) 0 + M 0 1 * (u - v) 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hmul 0
  have h1 : M 1 0 * (u - v) 0 + M 1 1 * (u - v) 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hmul 1
  have hd0 : M.det * (u - v) 0 = 0 := by
    rw [Matrix.det_fin_two]; linear_combination M 1 1 * h0 - M 0 1 * h1
  have hd1 : M.det * (u - v) 1 = 0 := by
    rw [Matrix.det_fin_two]; linear_combination -M 1 0 * h0 + M 0 0 * h1
  ext i; fin_cases i
  · exact (mul_eq_zero.mp hd0).resolve_left hdet
  · exact (mul_eq_zero.mp hd1).resolve_left hdet

private lemma fin2_satisfiesB1_of_ker_nontrivial_of_trace_ne_zero {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E × (Fin m → ℝ) → E} {p₀ : E × (Fin m → ℝ)} (b : Module.Basis (Fin 2) ℝ E)
    (hker : LinearMap.ker (stateJac f p₀).toLinearMap ≠ ⊥)
    (htr : (LinearMap.toMatrix b b (stateJac f p₀).toLinearMap).trace ≠ 0) :
    SatisfiesB1 f p₀ := by
  set L := (stateJac f p₀).toLinearMap
  set M := LinearMap.toMatrix b b L
  have hdet : M.det = 0 := by
    by_contra hne
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hLv : L v = 0 := hv_ker
    have hmul : M *ᵥ ⇑(b.repr v) = 0 := by
      rw [LinearMap.toMatrix_mulVec_repr b b L v, hLv, map_zero]; rfl
    have hbv : ⇑(b.repr v) = 0 :=
      fin2_mulVec_injective_of_det_ne_zero M hne (hmul.trans (Matrix.mulVec_zero M).symm)
    exact hv_ne (b.repr.injective (Finsupp.ext fun i ↦ by simpa using congrFun hbv i))
  have hcp : L.charpoly = X * (X - C M.trace) := fin2_charpoly_of_det_zero b L hdet
  rw [satisfiesB1_iff]
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [rootMultiplicity_zero_charpoly_eq_one_iff_eval_derivative, hcp]
    refine ⟨by simp, ?_⟩
    have hderiv : (X * (X - C M.trace)).derivative = (X - C M.trace) + X := by
      simp [derivative_mul]
    rw [hderiv]; simp [htr]
  · rw [hcp, map_mul, aeval_X, map_sub, aeval_X, aeval_C]
    refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hw)) ?_
    intro h0
    exact hw (by simpa using congrArg Complex.im h0)

private lemma fin1_stateJac_eq_of_hasDerivAt {m : ℕ}
    {f : (Fin 1 → ℝ) × (Fin m → ℝ) → Fin 1 → ℝ} {y₀ : Fin 1 → ℝ} {β₀ : Fin m → ℝ} {c : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (fun _ ↦ t, β₀) 0) c (y₀ 0)) :
    stateJac f (y₀, β₀) = c • ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have hdiff : DifferentiableAt ℝ (fun y : Fin 1 → ℝ ↦ f (y, β₀)) y₀ := by
    have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ f (e t, β₀)) (y₀ 0) :=
      differentiableAt_pi.mpr fun j ↦ by
        rw [Fin.eq_zero j]
        exact hd.differentiableAt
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
  ext v i
  rw [Fin.eq_zero i]
  have hv_eq : v = v 0 • (fun _ : Fin 1 ↦ 1) := by ext j; rw [Fin.eq_zero j]; simp
  conv_lhs => rw [hv_eq]
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hd_c]
  simp [mul_comm]

private lemma fin1_stateJac_eq_zero_of_hasDerivAt {m : ℕ}
    {f : (Fin 1 → ℝ) × (Fin m → ℝ) → Fin 1 → ℝ} {y₀ : Fin 1 → ℝ} {β₀ : Fin m → ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (fun _ ↦ t, β₀) 0) 0 (y₀ 0)) :
    stateJac f (y₀, β₀) = 0 := by
  rw [fin1_stateJac_eq_of_hasDerivAt hd, zero_smul]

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
  constructor
  · intro hB2
    obtain ⟨y, hy⟩ := hB2 q (by simp [hJ]) hq_ne
    have h0 : (0 : Fin 1 → ℝ) = quadForm f p₀ q q := by simpa [hJ] using hy
    exact congrFun h0.symm 0
  · intro h0 v _ _
    have hv : v = v 0 • q := by ext i; rw [Fin.eq_zero i]; simp [q]
    rw [hv, quadForm_smul_left, quadForm_smul_right]
    have hzero : quadForm f p₀ q q = 0 := by ext i; rw [Fin.eq_zero i]; exact h0
    rw [hzero, smul_zero, smul_zero]
    exact Submodule.zero_mem _

private lemma fin1_satisfiesB4_iff_cubicForm_ne_zero {m : ℕ}
    {f : (Fin 1 → ℝ) × (Fin m → ℝ) → Fin 1 → ℝ} {p₀ : (Fin 1 → ℝ) × (Fin m → ℝ)}
    (hJ : stateJac f p₀ = 0) (hB2 : SatisfiesB2 f p₀) :
    SatisfiesB4 f p₀ ↔ cubicForm f p₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 ≠ 0 := by
  let q : Fin 1 → ℝ := fun _ ↦ 1
  have hq_ne : q ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hB0 : SatisfiesB0 f p₀ := (satisfiesB1_of_stateJac_eq_zero_fin1 hJ).satisfiesB0
  have hqq : quadForm f p₀ q q = 0 := by
    ext i; rw [Fin.eq_zero i]; exact (fin1_satisfiesB2_iff_quadForm_eq_zero hJ).mp hB2
  have hh : stateJac f p₀ 0 = quadForm f p₀ q q := by simp [hJ, hqq]
  rw [satisfiesB4_iff_of_ne_zero hB0 hB2 (by simp [hJ]) hq_ne hh,
    quadForm_zero_right, smul_zero, sub_zero]
  have hrg : LinearMap.range (stateJac f p₀).toLinearMap = ⊥ := by
    ext y; simp [hJ]
  rw [hrg, Submodule.mem_bot, ne_eq, funext_iff]
  simp only [Fin.forall_fin_one, Pi.zero_apply]
  rfl

end SpectralHelpers

/-! ## Part 1: Example `\label{Ex1}` and `\label{Ex1a}` (`(2, 4, 2)` Network) -/

section Ex1Section

/-- The $2$-species, $4$-reaction network of Example `\label{Ex1}`:
$\mathfrak{X} \to 0$, $0 \to \mathfrak{X} + \mathfrak{Y}$, $\mathfrak{X} + \mathfrak{Y} \to
3\mathfrak{X}$, $2\mathfrak{X} \to 3\mathfrak{X}$, with complexes `![0, X, X+Y, 2X, 3X]`. -/
def ex1Network : MassActionNetwork (Fin 2) (Fin 5) (Fin 4) ℝ where
  complexMatrix := Matrix.of ![![0, 1, 1, 2, 3], ![0, 0, 1, 0, 0]]
  sourceComplex := ![1, 0, 2, 3]
  targetComplex := ![0, 2, 4, 4]
  rate := fun _ ↦ 1

/-- Definitional unfolding of `ex1Network`. -/
theorem ex1Network_def : ex1Network = {
    complexMatrix := Matrix.of ![![0, 1, 1, 2, 3], ![0, 0, 1, 0, 0]]
    sourceComplex := ![1, 0, 2, 3]
    targetComplex := ![0, 2, 4, 4]
    rate := fun _ ↦ 1 } := by rfl

/-- Explicit mass-action ODE right-hand side for `ex1Network`. -/
theorem massActionMap_ex1Network (x : Fin 2 → ℝ) (k : Fin 4 → ℝ) :
    massActionMap ex1Network (x, k) =
      ![-k 0 * x 0 + k 1 + 2 * k 2 * x 0 * x 1 + k 3 * x 0 ^ 2, k 1 - k 2 * x 0 * x 1] := by
  ext i
  fin_cases i <;>
    simp [ex1Network, massActionMap_apply, MassActionNetwork.complexMonomial_def,
      Fin.sum_univ_four, Fin.prod_univ_two] <;>
    ring

/-- Trivial $1$-block reaction partition for `ex1Network`. -/
def ex1Partition : ReactionPartition 4 1 := trivialReactionPartition 4 (by decide)

/-- Definitional unfolding of `ex1Partition`. -/
theorem ex1Partition_def : ex1Partition = trivialReactionPartition 4 (by decide) := by rfl

/-- Solvability matrix $W = (2, -1, 0, -1)$ for `ex1Network`. -/
def ex1W : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![2, -1, 0, -1]]

/-- Definitional unfolding of `ex1W`. -/
theorem ex1W_def : ex1W = Matrix.of ![![2, -1, 0, -1]] := by rfl

/-- Entry evaluation of `ex1W`. -/
@[simp, grind =] theorem ex1W_apply (i : Fin 1) (j : Fin 4) :
    ex1W i j = ![2, -1, 0, -1] j := by
  rw [Fin.eq_zero i]; rfl

/-- Empty source kernel matrix $Q$ (`3 × 0`) for `ex1Network`. -/
def ex1Q : Matrix (Fin 2 ⊕ Fin 1) (Fin 0) ℝ := 0

/-- Definitional unfolding of `ex1Q`. -/
theorem ex1Q_def : ex1Q = 0 := by rfl

/-- Empty conservation matrix $Z$ (`0 × 2`) for `ex1Network`. -/
def ex1Z : Matrix (Fin 0) (Fin 2) ℝ := 0

/-- Definitional unfolding of `ex1Z`. -/
theorem ex1Z_def : ex1Z = 0 := by rfl

/-- Augmented generalized inverse $G$ of $[A \mid \mathbf{1}]$ for `ex1Network`. -/
def ex1G : Matrix (Fin 2 ⊕ Fin 1) (Fin 4) ℝ :=
  Matrix.fromRows
    (Matrix.of ![![1, -1, 0, 0], ![-1, 0, 1, 0]])
    (Matrix.of ![![0, 1, 0, 0]])

/-- Definitional unfolding of `ex1G`. -/
theorem ex1G_def : ex1G = Matrix.fromRows
    (Matrix.of ![![1, -1, 0, 0], ![-1, 0, 1, 0]]) (Matrix.of ![![0, 1, 0, 0]]) := by rfl

private lemma ex1_stoichMatrix :
    ex1Network.stoichiometricMatrixRing ℝ = Matrix.of ![![-1, 1, 2, 1], ![0, 1, -1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex1Network] <;> norm_num

private lemma ex1_exponentMatrixReal :
    exponentMatrixReal ex1Network = Matrix.of ![![1, 0], ![0, 0], ![1, 1], ![2, 0]] := by
  ext j i; fin_cases j <;> fin_cases i <;> simp [ex1Network]

private lemma ex1_partMatrix :
    ex1Partition.partMatrix = Matrix.of ![![1], ![1], ![1], ![1]] := by
  ext j i; fin_cases j <;> fin_cases i <;> simp [ex1Partition]

private lemma ex1G_mul_augSource :
    ex1G * augSourceMatrix ex1Network ex1Partition = 1 := by
  rw [augSourceMatrix_def, ex1_exponentMatrixReal, ex1_partMatrix]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ex1G, Matrix.mul_apply, Fin.sum_univ_four]

/-- `ex1Network` is a full-rank $(2, 4, 2)$ network. -/
theorem isFullRankNetwork_ex1 : IsFullRankNetwork ex1Network := by
  rw [isFullRankNetwork_iff_stoichiometricSubspace_eq_top, eq_top_iff]
  intro y _
  rw [MassActionNetwork.stoichiometricSubspace_eq_range_mulVecLin]
  refine ⟨![0, y 1, 0, y 0 - y 1], ?_⟩
  ext i; rw [Matrix.mulVecLin_apply, ex1_stoichMatrix]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `ex1Network` factors over `ex1Partition`. -/
theorem networkFactorsOver_ex1 : NetworkFactorsOver ex1Network ex1Partition :=
  networkFactorsOver_trivial ex1Network (by decide)

/-- `ex1Z` is a conservation matrix for `ex1Network`. -/
theorem isConservationMatrix_ex1 : IsConservationMatrix ex1Network ex1Z := by
  rw [isConservationMatrix_iff]
  refine ⟨Fintype.linearIndependent_iff.mpr fun _ _ i ↦ Fin.elim0 i, ?_⟩
  have hr : (ex1Network.stoichiometricMatrixRing ℝ).rank = 2 := by
    rw [← stoichiometricRank_eq_rank]
    exact (isFullRankNetwork_iff ex1Network).mp isFullRankNetwork_ex1
  have hrn := (ex1Network.stoichiometricMatrixRing ℝ)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Matrix.rank_transpose, hr, Module.finrank_fin_fun] at hrn
  have hbot : LinearMap.ker (ex1Network.stoichiometricMatrixRing ℝ)ᵀ.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  rw [hbot, Submodule.span_eq_bot]
  rintro _ ⟨i, -⟩; exact Fin.elim0 i

/-- `ex1G` is an augmented generalized inverse of `[A | 1]` for `ex1Network`. -/
theorem isAugGenInverse_ex1 : IsAugGenInverse ex1Network ex1Partition ex1G := by
  rw [isAugGenInverse_iff, Matrix.mul_assoc, ex1G_mul_augSource, Matrix.mul_one]

/-- `ex1Q` is a source kernel matrix for `ex1Network`. -/
theorem isSourceKernelMatrix_ex1 : IsSourceKernelMatrix ex1Network ex1Partition ex1Q := by
  rw [isSourceKernelMatrix_iff]
  refine ⟨Fintype.linearIndependent_iff.mpr fun _ _ i ↦ Fin.elim0 i, ?_⟩
  have hinj : Function.Injective (augSourceMatrix ex1Network ex1Partition).mulVec := fun u v h ↦ by
    have h1 := congrArg ex1G.mulVec h
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ex1G_mul_augSource, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
  rw [LinearMap.ker_eq_bot.mpr hinj, Submodule.span_eq_bot]
  rintro _ ⟨j, -⟩; exact Fin.elim0 j

/-- `ex1W` is a solvability matrix for `ex1Network`. -/
theorem isSolvabilityMatrix_ex1 : IsSolvabilityMatrix ex1Network ex1Partition ex1W := by
  rw [isSolvabilityMatrix_iff]
  let Wrows : Fin 1 → Fin 4 → ℝ := fun i j ↦ ex1W i j
  change LinearIndependent ℝ Wrows ∧ Submodule.span ℝ (Set.range Wrows) =
    LinearMap.ker (augSourceMatrix ex1Network ex1Partition)ᵀ.mulVecLin
  have hli : LinearIndependent ℝ Wrows := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    simpa [Wrows, ex1W] using congrFun hg 0
  refine ⟨hli, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, augSourceMatrix_def,
      ex1_exponentMatrixReal, ex1_partMatrix]
    ext (j | j)
    · fin_cases j <;> simp [Wrows, ex1W, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · fin_cases j
      simp [Wrows, ex1W, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      norm_num
  · have hinj : Function.Injective (augSourceMatrix ex1Network ex1Partition).mulVec :=
        fun u v h ↦ by
      have h1 := congrArg ex1G.mulVec h
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ex1G_mul_augSource, Matrix.one_mulVec,
        Matrix.one_mulVec] at h1
    have hker_bot : LinearMap.ker (augSourceMatrix ex1Network ex1Partition).mulVecLin = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    have hrank : (augSourceMatrix ex1Network ex1Partition).rank = 3 := by
      have hrn0 :=
        (augSourceMatrix ex1Network ex1Partition).mulVecLin.finrank_range_add_finrank_ker
      rw [hker_bot, finrank_bot, add_zero, ← Matrix.rank,
        Module.finrank_fintype_fun_eq_card] at hrn0
      simpa using hrn0
    have hrn := (augSourceMatrix ex1Network ex1Partition)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Matrix.rank_transpose, hrank, Module.finrank_fin_fun] at hrn
    rw [finrank_span_eq_card hli, Fintype.card_fin]; omega

private def ex1LinPart : (Fin 1 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi
    ![2 • ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 0,
      ContinuousLinearMap.proj 0, -ContinuousLinearMap.proj 0]

private lemma ex1LinPart_apply (α : Fin 1 → ℝ) :
    ex1LinPart α = ![2 * α 0, α 0, α 0, -α 0] := by
  ext j; fin_cases j <;> simp [ex1LinPart]

/-- Flat cross-section $h(\alpha) = (2\alpha + 1, \alpha, \alpha, 1 - \alpha)^\top$ on
$\alpha \in (0, 1)$ for `ex1Network`. -/
def ex1CS : FluxCrossSection ex1Network ex1Partition 1 where
  domain := {α : Fin 1 → ℝ | 0 < α 0 ∧ α 0 < 1}
  isOpen_domain :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  domain_nonempty := ⟨fun _ ↦ 1 / 2, by norm_num⟩
  basePoint := ![1, 0, 0, 1]
  linPart := ex1LinPart
  mapsTo_posFluxCone := fun α ⟨h0, h1⟩ ↦ by
    rw [mem_posFluxCone_iff]
    refine ⟨mem_posOrthant_iff.mpr fun j ↦ ?_, ?_⟩
    · rw [Pi.add_apply, ex1LinPart_apply]; fin_cases j <;> simp <;> linarith
    · ext i; rw [ex1_stoichMatrix, ex1LinPart_apply]; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  linPart_injective := fun α β h ↦ by
    have h1 := congrFun h 1
    rw [ex1LinPart_apply, ex1LinPart_apply] at h1
    ext i; fin_cases i; simpa using h1
  range_linPart_le_ker := by
    rintro _ ⟨α, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ex1_stoichMatrix]
    change Matrix.of ![![-1, 1, 2, 1], ![0, 1, -1, 0]] *ᵥ ex1LinPart α = 0
    rw [ex1LinPart_apply]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  factors_linPart := subspaceFactorsOver_trivial (by decide) _
  ray_decomp := fun c hc ↦ by
    rcases mem_posFluxCone_iff.mp hc with ⟨hc_pos, hc_ker⟩
    rw [mem_posOrthant_iff] at hc_pos
    rw [ex1_stoichMatrix] at hc_ker
    have hc0 : -c 0 + c 1 + 2 * c 2 + c 3 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hc_ker 0
    have hc1 : c 1 - c 2 = 0 := by
      have h := congrFun hc_ker 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h; linarith
    have hsum_pos : 0 < c 1 + c 3 := add_pos (hc_pos 1) (hc_pos 3)
    have hlam_j (lam : Fin 1 → ℝ) (j : Fin 4) : (ex1Partition.partMatrix *ᵥ lam) j = lam 0 := by
      rw [ReactionPartition.partMatrix_mulVec_apply, Fin.eq_zero (ex1Partition.blockOf j)]
    let α₀ : Fin 1 → ℝ := fun _ ↦ c 1 / (c 1 + c 3)
    let lam₀ : Fin 1 → ℝ := fun _ ↦ c 1 + c 3
    refine ⟨(α₀, lam₀), ⟨⟨div_pos (hc_pos 1) hsum_pos,
        (div_lt_one hsum_pos).mpr (by linarith [hc_pos 3])⟩,
      mem_posOrthant_iff.mpr fun _ ↦ hsum_pos, ?_⟩, ?_⟩
    · ext j
      rw [Pi.mul_apply, hlam_j lam₀ j, Pi.add_apply, ex1LinPart_apply]
      have h0 : c 0 = 3 * c 1 + c 3 := by linarith
      have h2 : c 2 = c 1 := by linarith
      fin_cases j <;> simp [lam₀, α₀] <;> field_simp <;> linarith
    · rintro ⟨α, lam⟩ ⟨_, _, hceq⟩
      have h1 := congrFun hceq 1
      have h3 := congrFun hceq 3
      rw [Pi.mul_apply, hlam_j lam 1, Pi.add_apply, ex1LinPart_apply] at h1
      rw [Pi.mul_apply, hlam_j lam 3, Pi.add_apply, ex1LinPart_apply] at h3
      simp only [Matrix.cons_val_one, Matrix.cons_val, zero_add] at h1 h3
      have hlam_eq : lam 0 = c 1 + c 3 := by linarith
      have hα_eq : α 0 = c 1 / (c 1 + c 3) := by
        rw [eq_div_iff hsum_pos.ne', ← hlam_eq]; linarith
      exact Prod.ext (funext fun i ↦ by fin_cases i; exact hα_eq)
        (funext fun i ↦ by fin_cases i; exact hlam_eq)

/-- Domain membership characterization for `ex1CS`. -/
@[simp, grind =] theorem mem_ex1CS_domain_iff (α : Fin 1 → ℝ) :
    α ∈ ex1CS.domain ↔ 0 < α 0 ∧ α 0 < 1 := Iff.rfl

/-- Evaluation of `ex1CS.toFun`. -/
@[simp, grind =] theorem ex1CS_toFun (α : Fin 1 → ℝ) :
    ex1CS.toFun α = ![2 * α 0 + 1, α 0, α 0, 1 - α 0] := by
  have hb : ex1CS.basePoint = ![1, 0, 0, 1] := rfl
  have hl : ex1CS.linPart = ex1LinPart := rfl
  rw [FluxCrossSection.toFun_def, hb, hl, ex1LinPart_apply]
  ext j; fin_cases j <;> simp <;> ring

/-- Alternative polynomial equation $f(\alpha, \theta) = (4 + \theta)\alpha^2 + (4 - \theta)\alpha
+ 1$ from `\label{alteq1}` of Example `\label{Ex1}`/`\label{Ex1a}`. -/
def ex1AltPoly (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Fin 1 → ℝ :=
  fun _ ↦ (4 + p.2 0) * p.1 0 ^ 2 + (4 - p.2 0) * p.1 0 + 1

/-- Definitional unfolding of `ex1AltPoly`. -/
theorem ex1AltPoly_def (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    ex1AltPoly p = fun _ ↦ (4 + p.2 0) * p.1 0 ^ 2 + (4 - p.2 0) * p.1 0 + 1 := by rfl

/-- Coordinate evaluation of `ex1AltPoly`. -/
@[simp, grind =] theorem ex1AltPoly_apply (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (i : Fin 1) :
    ex1AltPoly p i = (4 + p.2 0) * p.1 0 ^ 2 + (4 - p.2 0) * p.1 0 + 1 := by rfl

private lemma vecMatPow_ex1W {u : Fin 4 → ℝ} (hu : u ∈ PosOrthant 4) (r : Fin 1) :
    vecMatPow u ex1W r = u 0 ^ 2 / (u 1 * u 3) := by
  rw [Fin.eq_zero r]
  have hu1 := mem_posOrthant_iff.mp hu 1
  have hu3 := mem_posOrthant_iff.mp hu 3
  simp only [vecMatPow_apply, powerLawMonomial_def, ex1W_apply, Fin.prod_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.rpow_two, Real.rpow_zero,
    mul_one, Real.rpow_neg hu1.le, Real.rpow_neg hu3.le, Real.rpow_one]
  ring

private lemma ex1_stateJac_eval (x₀ : Fin 2 → ℝ) (hx₀ : x₀ ∈ PosOrthant 2) (k : Fin 4 → ℝ)
    (v : Fin 2 → ℝ) :
    stateJac (massActionMap ex1Network) (x₀, k) v =
      ![(-k 0 + 2 * k 2 * x₀ 1 + 2 * k 3 * x₀ 0) * v 0 + (2 * k 2 * x₀ 0) * v 1,
        (-k 2 * x₀ 1) * v 0 + (-k 2 * x₀ 0) * v 1] := by
  have hx0 : x₀ 0 ≠ 0 := (mem_posOrthant_iff.mp hx₀ 0).ne'
  have hx1 : x₀ 1 ≠ 0 := (mem_posOrthant_iff.mp hx₀ 1).ne'
  rw [stateJac_massActionMap _ hx₀ k v, ex1_stoichMatrix, ex1_exponentMatrixReal]
  ext i; fin_cases i <;>
    (simp [vecMatPow_apply, powerLawMonomial_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_two]; field_simp [hx0, hx1]; ring)

private lemma ex1_stateJac_toMatrix (x₀ : Fin 2 → ℝ) (hx₀ : x₀ ∈ PosOrthant 2) (k : Fin 4 → ℝ) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (stateJac (massActionMap ex1Network) (x₀, k)).toLinearMap =
      !![-k 0 + 2 * k 2 * x₀ 1 + 2 * k 3 * x₀ 0, 2 * k 2 * x₀ 0;
        -k 2 * x₀ 1, -k 2 * x₀ 0] := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  simp only [Pi.basisFun_apply, Pi.basisFun_repr, ContinuousLinearMap.coe_coe,
    ex1_stateJac_eval x₀ hx₀ k]
  fin_cases i <;> fin_cases j <;> simp

private lemma ex1_not_degenerate_of_det_ne_zero {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ PosOrthant 2)
    {k : Fin 4 → ℝ} (hk : k ∈ PosOrthant 4) (hdet : k 0 - 2 * k 3 * x₀ 0 ≠ 0) :
    ¬ IsDegenerateEquilibrium ex1Network x₀ k := by
  rw [isDegenerateEquilibrium_iff]
  rintro ⟨_, _, _, q, hq_ne, hq_ker⟩
  let b := Pi.basisFun ℝ (Fin 2)
  let M := LinearMap.toMatrix b b (stateJac (massActionMap ex1Network) (x₀, k)).toLinearMap
  have hM_det : M.det = k 2 * x₀ 0 * (k 0 - 2 * k 3 * x₀ 0) := by
    change (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (stateJac (massActionMap ex1Network) (x₀, k)).toLinearMap).det = _
    rw [ex1_stateJac_toMatrix x₀ hx₀ k, Matrix.det_fin_two_of]; ring
  have hdet_ne : M.det ≠ 0 :=
    hM_det ▸ mul_ne_zero (mul_ne_zero (mem_posOrthant_iff.mp hk 2).ne'
      (mem_posOrthant_iff.mp hx₀ 0).ne') hdet
  have hM_mul : M *ᵥ q.1 = 0 := by
    have h1 := LinearMap.toMatrix_mulVec_repr b b
      (stateJac (massActionMap ex1Network) (x₀, k)).toLinearMap q.1
    change M *ᵥ q.1 = b.repr (stateJac (massActionMap ex1Network) (x₀, k) q.1) at h1
    rw [h1, hq_ker, map_zero, Finsupp.coe_zero]
  have hq0 : q.1 = 0 :=
    fin2_mulVec_injective_of_det_ne_zero M hdet_ne (hM_mul.trans (Matrix.mulVec_zero M).symm)
  exact hq_ne (Subtype.ext hq0)

private lemma ex1_eq_iff {x : Fin 2 → ℝ} (hx : x ∈ PosOrthant 2) {k : Fin 4 → ℝ}
    (hk : k ∈ PosOrthant 4) :
    massActionMap ex1Network (x, k) = 0 ↔
      k 3 * x 0 ^ 2 - k 0 * x 0 + 3 * k 1 = 0 ∧ x 1 = k 1 / (k 2 * x 0) := by
  rw [massActionMap_ex1Network]
  have hk2 : k 2 ≠ 0 := (mem_posOrthant_iff.mp hk 2).ne'
  have hx0 : x 0 ≠ 0 := (mem_posOrthant_iff.mp hx 0).ne'
  have h1 : x 1 = k 1 / (k 2 * x 0) ↔ k 1 - k 2 * x 0 * x 1 = 0 := by
    have hden : k 2 * x 0 ≠ 0 := mul_ne_zero hk2 hx0
    exact ⟨fun h ↦ by rw [h]; field_simp [hk2, hx0]; ring,
      fun h ↦ by rw [eq_div_iff hden]; linarith⟩
  constructor
  · intro h
    have h0 : -k 0 * x 0 + k 1 + 2 * k 2 * x 0 * x 1 + k 3 * x 0 ^ 2 = 0 := congrFun h 0
    have h1' : k 1 - k 2 * x 0 * x 1 = 0 := congrFun h 1
    exact ⟨by linarith, h1.mpr h1'⟩
  · rintro ⟨hq, hy⟩
    have h1' : k 1 - k 2 * x 0 * x 1 = 0 := h1.mp hy
    ext i; fin_cases i <;> simp <;> linarith

/-- **Example `\label{Ex1}` / `\label{Ex1a}`, claims (i)--(iii) and Bogdanov--Takens remark**:
for any positive rate constants $\kappa \in \mathbb{R}^4_+$ with $\theta := \kappa_1^2 / (\kappa_2
\kappa_4)$, the network `ex1Network` admits (i) no positive equilibria when $\theta < 12$; (ii) two
distinct positive nondegenerate equilibria (and no others) when $\theta > 12$; and (iii) a unique
positive equilibrium $x_0 = (\kappa_1 / (2\kappa_4),\, 2\kappa_2\kappa_4 / (\kappa_1\kappa_3))$
when $\theta = 12$, which is degenerate, satisfies `SatisfiesB1` iff
$\kappa_3 \ne \frac{2}{3}\kappa_4$, and has characteristic polynomial $X^2$ (Bogdanov--Takens)
at $\kappa_3 = \frac{2}{3}\kappa_4$. -/
theorem ex1_equilibria_dichotomy {k : Fin 4 → ℝ} (hk : k ∈ PosOrthant 4) :
    let θ : ℝ := k 0 ^ 2 / (k 1 * k 3)
    (θ < 12 → ∀ x ∈ PosOrthant 2, massActionMap ex1Network (x, k) ≠ 0) ∧
    (12 < θ → ∃ x₁ x₂ : Fin 2 → ℝ,
      x₁ ∈ PosOrthant 2 ∧ x₂ ∈ PosOrthant 2 ∧ x₁ ≠ x₂ ∧
      massActionMap ex1Network (x₁, k) = 0 ∧ massActionMap ex1Network (x₂, k) = 0 ∧
      ¬ IsDegenerateEquilibrium ex1Network x₁ k ∧
      ¬ IsDegenerateEquilibrium ex1Network x₂ k ∧
      ∀ x ∈ PosOrthant 2, massActionMap ex1Network (x, k) = 0 → x = x₁ ∨ x = x₂) ∧
    (θ = 12 →
      let x₀ : Fin 2 → ℝ := ![k 0 / (2 * k 3), 2 * k 1 * k 3 / (k 0 * k 2)]
      x₀ ∈ PosOrthant 2 ∧ massActionMap ex1Network (x₀, k) = 0 ∧
      IsDegenerateEquilibrium ex1Network x₀ k ∧
      (∀ x ∈ PosOrthant 2, massActionMap ex1Network (x, k) = 0 → x = x₀) ∧
      (SatisfiesB1 (massActionMap ex1Network) (x₀, k) ↔ k 2 ≠ 2 * k 3 / 3) ∧
      (k 2 = 2 * k 3 / 3 →
        (stateJac (massActionMap ex1Network) (x₀, k)).toLinearMap.charpoly = X ^ 2)) := by
  intro θ
  have hk0 : 0 < k 0 := mem_posOrthant_iff.mp hk 0
  have hk1 : 0 < k 1 := mem_posOrthant_iff.mp hk 1
  have hk2 : 0 < k 2 := mem_posOrthant_iff.mp hk 2
  have hk3 : 0 < k 3 := mem_posOrthant_iff.mp hk 3
  have hk13 : 0 < k 1 * k 3 := mul_pos hk1 hk3
  refine ⟨?_, ?_, ?_⟩
  · intro hlt x hx heq
    obtain ⟨hq, _⟩ := (ex1_eq_iff hx hk).mp heq
    have hk_lt : k 0 ^ 2 < 12 * k 1 * k 3 := by
      have h := (div_lt_iff₀ hk13).mp hlt; linarith
    have h4 : (2 * k 3 * x 0 - k 0) ^ 2 + (12 * k 1 * k 3 - k 0 ^ 2) = 0 := by
      calc (2 * k 3 * x 0 - k 0) ^ 2 + (12 * k 1 * k 3 - k 0 ^ 2)
          = 4 * k 3 * (k 3 * x 0 ^ 2 - k 0 * x 0 + 3 * k 1) := by ring
        _ = 0 := by rw [hq, mul_zero]
    have hsq : 0 ≤ (2 * k 3 * x 0 - k 0) ^ 2 := sq_nonneg _
    linarith
  · intro hgt
    have hk_gt : 12 * k 1 * k 3 < k 0 ^ 2 := by
      have h := (lt_div_iff₀ hk13).mp hgt; linarith
    let Δ : ℝ := k 0 ^ 2 - 12 * k 1 * k 3
    have hΔ_pos : 0 < Δ := sub_pos.mpr hk_gt
    have hΔ_lt : Δ < k 0 ^ 2 := by dsimp [Δ]; linarith
    have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
    have hsqrt_lt : Real.sqrt Δ < k 0 := by
      rw [← Real.sqrt_sq hk0.le]; exact Real.sqrt_lt_sqrt hΔ_pos.le hΔ_lt
    let r₁ : ℝ := (k 0 - Real.sqrt Δ) / (2 * k 3)
    let r₂ : ℝ := (k 0 + Real.sqrt Δ) / (2 * k 3)
    let x₁ : Fin 2 → ℝ := ![r₁, k 1 / (k 2 * r₁)]
    let x₂ : Fin 2 → ℝ := ![r₂, k 1 / (k 2 * r₂)]
    have hr₁_pos : 0 < r₁ := div_pos (sub_pos.mpr hsqrt_lt) (by linarith)
    have hr₂_pos : 0 < r₂ := div_pos (by linarith) (by linarith)
    have hx₁_pos : x₁ ∈ PosOrthant 2 := mem_posOrthant_iff.mpr fun i ↦ by
      fin_cases i
      · exact hr₁_pos
      · exact div_pos hk1 (mul_pos hk2 hr₁_pos)
    have hx₂_pos : x₂ ∈ PosOrthant 2 := mem_posOrthant_iff.mpr fun i ↦ by
      fin_cases i
      · exact hr₂_pos
      · exact div_pos hk1 (mul_pos hk2 hr₂_pos)
    have hx_ne : x₁ ≠ x₂ := fun h ↦ by
      have h0 : r₁ = r₂ := congrFun h 0
      have hmul := congrArg (· * (2 * k 3)) h0
      simp only [r₁, r₂] at hmul
      rw [div_mul_cancel₀ _ (by linarith), div_mul_cancel₀ _ (by linarith)] at hmul
      linarith
    have hsqΔ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    have hq₁ : k 3 * r₁ ^ 2 - k 0 * r₁ + 3 * k 1 = 0 := by
      dsimp [r₁]; field_simp [hk3.ne']; nlinarith [hsqΔ]
    have hq₂ : k 3 * r₂ ^ 2 - k 0 * r₂ + 3 * k 1 = 0 := by
      dsimp [r₂]; field_simp [hk3.ne']; nlinarith [hsqΔ]
    have heq₁ : massActionMap ex1Network (x₁, k) = 0 := (ex1_eq_iff hx₁_pos hk).mpr ⟨hq₁, rfl⟩
    have heq₂ : massActionMap ex1Network (x₂, k) = 0 := (ex1_eq_iff hx₂_pos hk).mpr ⟨hq₂, rfl⟩
    have hnd₁ : ¬ IsDegenerateEquilibrium ex1Network x₁ k := by
      refine ex1_not_degenerate_of_det_ne_zero hx₁_pos hk ?_
      change k 0 - 2 * k 3 * r₁ ≠ 0
      dsimp [r₁]; rw [mul_div_cancel₀ _ (by linarith)]; linarith
    have hnd₂ : ¬ IsDegenerateEquilibrium ex1Network x₂ k := by
      refine ex1_not_degenerate_of_det_ne_zero hx₂_pos hk ?_
      change k 0 - 2 * k 3 * r₂ ≠ 0
      dsimp [r₂]; rw [mul_div_cancel₀ _ (by linarith)]; linarith
    refine ⟨x₁, x₂, hx₁_pos, hx₂_pos, hx_ne, heq₁, heq₂, hnd₁, hnd₂, fun x hx heq ↦ ?_⟩
    obtain ⟨hq, hy⟩ := (ex1_eq_iff hx hk).mp heq
    have hfac : (2 * k 3 * x 0 - k 0) ^ 2 = Real.sqrt Δ ^ 2 := by
      rw [hsqΔ]; dsimp [Δ]
      have : 4 * k 3 * (k 3 * x 0 ^ 2 - k 0 * x 0 + 3 * k 1) = 0 := by rw [hq, mul_zero]
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hfac with hpos | hneg
    · right
      have hx0 : x 0 = r₂ := by dsimp [r₂]; rw [eq_div_iff (by linarith)]; linarith
      ext i; fin_cases i
      · exact hx0
      · change x 1 = k 1 / (k 2 * r₂); rw [hy, hx0]
    · left
      have hx0 : x 0 = r₁ := by dsimp [r₁]; rw [eq_div_iff (by linarith)]; linarith
      ext i; fin_cases i
      · exact hx0
      · change x 1 = k 1 / (k 2 * r₁); rw [hy, hx0]
  · intro heq12 x₀
    have hk_eq : k 0 ^ 2 = 12 * k 1 * k 3 := by
      have h := (div_eq_iff hk13.ne').mp heq12; linarith
    have hx₀_pos : x₀ ∈ PosOrthant 2 := mem_posOrthant_iff.mpr fun i ↦ by
      fin_cases i
      · exact div_pos hk0 (by linarith)
      · exact div_pos (by positivity) (mul_pos hk0 hk2)
    have hq₀ : k 3 * x₀ 0 ^ 2 - k 0 * x₀ 0 + 3 * k 1 = 0 := by
      change k 3 * (k 0 / (2 * k 3)) ^ 2 - k 0 * (k 0 / (2 * k 3)) + 3 * k 1 = 0
      field_simp [hk3.ne']; linarith
    have hy₀ : x₀ 1 = k 1 / (k 2 * x₀ 0) := by
      change 2 * k 1 * k 3 / (k 0 * k 2) = k 1 / (k 2 * (k 0 / (2 * k 3)))
      field_simp [hk0.ne', hk2.ne', hk3.ne']
    have heq₀ : massActionMap ex1Network (x₀, k) = 0 := (ex1_eq_iff hx₀_pos hk).mpr ⟨hq₀, hy₀⟩
    have huniq : ∀ x ∈ PosOrthant 2, massActionMap ex1Network (x, k) = 0 → x = x₀ := by
      intro x hx heq
      obtain ⟨hq, hy⟩ := (ex1_eq_iff hx hk).mp heq
      have hsq : (2 * k 3 * x 0 - k 0) ^ 2 = 0 := by
        have h4 : 4 * k 3 * (k 3 * x 0 ^ 2 - k 0 * x 0 + 3 * k 1) = 0 := by rw [hq, mul_zero]
        linarith
      have hx0_eq : x 0 = x₀ 0 := by
        have h := sq_eq_zero_iff.mp hsq
        change x 0 = k 0 / (2 * k 3)
        rw [eq_div_iff (by linarith)]; linarith
      ext i; fin_cases i
      · exact hx0_eq
      · change x 1 = x₀ 1; rw [hy, hx0_eq, ← hy₀]
    let q : Fin 2 → ℝ := ![x₀ 0, -x₀ 1]
    have hq_sub : q ∈ ex1Network.stoichiometricSubspace ℝ := by
      rw [(isFullRankNetwork_iff_stoichiometricSubspace_eq_top ex1Network).mp isFullRankNetwork_ex1]
      trivial
    have hq_ne : (⟨q, hq_sub⟩ : ex1Network.stoichiometricSubspace ℝ) ≠ 0 := fun h ↦
      (mem_posOrthant_iff.mp hx₀_pos 0).ne' (congrFun (congrArg Subtype.val h) 0)
    have hq_ker : stateJac (massActionMap ex1Network) (x₀, k) q = 0 := by
      rw [ex1_stateJac_eval x₀ hx₀_pos k q]
      have hx0_mul : 2 * k 3 * x₀ 0 = k 0 := by
        change 2 * k 3 * (k 0 / (2 * k 3)) = k 0; field_simp [hk3.ne']
      have hq0 : q 0 = x₀ 0 := rfl
      have hq1 : q 1 = -x₀ 1 := rfl
      ext i; fin_cases i
      · simp [hq0, hq1]; linear_combination x₀ 0 * hx0_mul
      · simp [hq0, hq1]; ring
    have hdeg : IsDegenerateEquilibrium ex1Network x₀ k :=
      (isDegenerateEquilibrium_iff ex1Network).mpr ⟨hx₀_pos, hk, heq₀, ⟨q, hq_sub⟩, hq_ne, hq_ker⟩
    let b := Pi.basisFun ℝ (Fin 2)
    let M := LinearMap.toMatrix b b (stateJac (massActionMap ex1Network) (x₀, k)).toLinearMap
    have hdet : M.det = 0 := by
      change (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (stateJac (massActionMap ex1Network) (x₀, k)).toLinearMap).det = 0
      rw [ex1_stateJac_toMatrix x₀ hx₀_pos k, Matrix.det_fin_two_of]
      have hx0_mul : 2 * k 3 * x₀ 0 = k 0 := by
        change 2 * k 3 * (k 0 / (2 * k 3)) = k 0; field_simp [hk3.ne']
      linear_combination -(k 2 * x₀ 0) * hx0_mul
    have htr : M.trace = (k 0 / (2 * k 3)) * (2 * k 3 / 3 - k 2) := by
      change (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (stateJac (massActionMap ex1Network) (x₀, k)).toLinearMap).trace = _
      rw [ex1_stateJac_toMatrix x₀ hx₀_pos k, Matrix.trace_fin_two_of]
      have hx00 : x₀ 0 = k 0 / (2 * k 3) := rfl
      have hx01 : x₀ 1 = 2 * k 1 * k 3 / (k 0 * k 2) := rfl
      rw [hx00, hx01]; field_simp [hk0.ne', hk2.ne', hk3.ne']
      linear_combination -(2 * k 3) * hk_eq
    have hcp : (stateJac (massActionMap ex1Network) (x₀, k)).toLinearMap.charpoly =
        X * (X - C M.trace) := fin2_charpoly_of_det_zero b _ hdet
    have hB1 : SatisfiesB1 (massActionMap ex1Network) (x₀, k) ↔ k 2 ≠ 2 * k 3 / 3 := by
      have hker_ne : LinearMap.ker (stateJac (massActionMap ex1Network) (x₀, k)).toLinearMap ≠ ⊥ :=
        fun hbot ↦ hq_ne (Subtype.ext (by
          have hmem : q ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)) := hbot ▸ hq_ker
          exact hmem))
      have htr_ne : M.trace ≠ 0 ↔ k 2 ≠ 2 * k 3 / 3 := by
        rw [htr, mul_ne_zero_iff, and_iff_right (div_pos hk0 (by linarith)).ne',
          ne_eq, ne_eq, sub_eq_zero, eq_comm]
      constructor
      · intro hB1 hk2_eq
        have htr0 : M.trace = 0 := by rw [htr, hk2_eq, sub_self, mul_zero]
        have hcp2 : (stateJac (massActionMap ex1Network) (x₀, k)).toLinearMap.charpoly = X ^ 2 := by
          rw [hcp, htr0, map_zero, sub_zero, sq]
        have hrm := (rootMultiplicity_zero_charpoly_eq_one_iff_eval_derivative _).mp
          (satisfiesB1_iff.mp hB1).1
        rw [hcp2] at hrm
        exact hrm.2 (by simp)
      · intro hne
        exact fin2_satisfiesB1_of_ker_nontrivial_of_trace_ne_zero b hker_ne (htr_ne.mpr hne)
    refine ⟨hx₀_pos, heq₀, hdeg, huniq, hB1, fun hk2_eq ↦ ?_⟩
    rw [hcp, htr, hk2_eq, sub_self, mul_zero, map_zero, sub_zero, sq]

private lemma ex1_ex1AltPoly_unfolded_fold :
    HasUnfoldedFoldAt ex1AltPoly (fun _ ↦ (1 / 4 : ℝ), fun _ ↦ (12 : ℝ)) := by
  let α₀ : Fin 1 → ℝ := fun _ ↦ 1 / 4
  let θ₀ : Fin 1 → ℝ := fun _ ↦ 12
  have h0 : ex1AltPoly (α₀, θ₀) = 0 := by
    ext i; fin_cases i; norm_num [ex1AltPoly_apply, α₀, θ₀]
  have hd : HasDerivAt (fun t : ℝ ↦ ex1AltPoly (fun _ ↦ t, θ₀) 0) 0 (α₀ 0) := by
    have hd1 := ((hasDerivAt_pow 2 (α₀ 0)).const_mul (4 + θ₀ 0)).add
      ((hasDerivAt_id (α₀ 0)).const_mul (4 - θ₀ 0)) |>.add_const 1
    have hval : (4 + θ₀ 0) * (↑2 * α₀ 0 ^ (2 - 1)) + (4 - θ₀ 0) * 1 = 0 := by norm_num [α₀, θ₀]
    exact hval ▸ hd1
  have hJ : stateJac ex1AltPoly (α₀, θ₀) = 0 := fin1_stateJac_eq_zero_of_hasDerivAt hd
  have hB1 : SatisfiesB1 ex1AltPoly (α₀, θ₀) := satisfiesB1_of_stateJac_eq_zero_fin1 hJ
  have hnotB2 : ¬ SatisfiesB2 ex1AltPoly (α₀, θ₀) := by
    rw [fin1_satisfiesB2_iff_quadForm_eq_zero hJ]
    let q : Fin 1 → ℝ := fun _ ↦ 1
    have hcd : ContDiffAt ℝ 2 (fun y : Fin 1 → ℝ ↦ ex1AltPoly (y, θ₀)) α₀ := by
      rw [contDiffAt_pi]; intro _; simp only [ex1AltPoly_apply]
      have hy0 : ContDiff ℝ 2 (fun y : Fin 1 → ℝ ↦ y 0) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff
      exact (((contDiff_const.mul (hy0.pow 2)).add (contDiff_const.mul hy0)).add
        contDiff_const).contDiffAt
    have hslice : (fun t : ℝ ↦ ex1AltPoly (α₀ + t • q, θ₀)) =
        fun t : ℝ ↦ fun _ : Fin 1 ↦ 16 * t ^ 2 := by
      ext t i; fin_cases i
      simp only [ex1AltPoly_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, α₀, θ₀, q]; ring
    have hB : quadForm ex1AltPoly (α₀, θ₀) q q = fun _ ↦ (32 : ℝ) := by
      rw [quadForm_diag_eq_iteratedDeriv_two hcd q, hslice]
      refine fin1_iteratedDeriv_two (ψ' := fun t ↦ 32 * t)
        (fun t ↦ by
          have h := (hasDerivAt_pow 2 t).const_mul (16 : ℝ)
          exact (show (16 : ℝ) * (↑2 * t ^ (2 - 1)) = 32 * t by ring) ▸ h)
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (32 : ℝ))
    rw [hB]; norm_num
  have hB3 : SatisfiesB3 ex1AltPoly (α₀, θ₀) := by
    refine satisfiesB3_iff.mpr ⟨0, ?_⟩
    rw [satisfiesB3By_iff, paramPartial_def, paramDeriv_def]
    let L : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ ↦
        (-(3 / 16 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    have hfun : (fun θ : Fin 1 → ℝ ↦ ex1AltPoly (α₀, θ)) =
        fun θ ↦ (fun _ : Fin 1 ↦ (9 / 4 : ℝ)) + L θ := by
      ext θ i; fin_cases i
      simp only [ex1AltPoly_apply, Pi.add_apply, L, ContinuousLinearMap.pi_apply,
        smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, α₀]; ring
    have hfd : HasFDerivAt (fun θ : Fin 1 → ℝ ↦ ex1AltPoly (α₀, θ)) L θ₀ := by
      rw [hfun]; exact L.hasFDerivAt.const_add _
    rw [hfd.fderiv]
    intro ⟨y, hy⟩
    have hcontr : (0 : ℝ) = -(3 / 16) := by
      simpa [L] using congrFun (by simpa [hJ] using hy : (0 : Fin 1 → ℝ) = L (Pi.single 0 1)) 0
    norm_num at hcontr
  exact hasUnfoldedFoldAt_iff.mpr ⟨hasNondegenerateFoldAt_iff.mpr ⟨h0, hB1, hnotB2⟩, hB3⟩

/-- **Example `\label{Ex1}` / `\label{Ex1a}`, claim (iv)**: for any positive state
$x_0 \in \mathbb{R}^2_+$ and rate vector $\kappa_0 \in \mathbb{R}^4_+$, `massActionMap ex1Network`
has a nondegenerate (equivalently, unfolded) fold bifurcation at $(x_0, \kappa_0)$
if and only if $(x_0, \kappa_0)$ is an equilibrium with $\kappa_1^2 / (\kappa_2 \kappa_4) = 12$
and $\kappa_3 \ne \frac{2}{3}\kappa_4$. -/
theorem ex1_unfolded_fold_iff {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ PosOrthant 2) {k₀ : Fin 4 → ℝ}
    (hk₀ : k₀ ∈ PosOrthant 4) :
    (HasNondegenerateFoldAt (massActionMap ex1Network) (x₀, k₀) ↔
      massActionMap ex1Network (x₀, k₀) = 0 ∧
        k₀ 0 ^ 2 / (k₀ 1 * k₀ 3) = 12 ∧ k₀ 2 ≠ 2 * k₀ 3 / 3) ∧
    (HasUnfoldedFoldAt (massActionMap ex1Network) (x₀, k₀) ↔
      massActionMap ex1Network (x₀, k₀) = 0 ∧
        k₀ 0 ^ 2 / (k₀ 1 * k₀ 3) = 12 ∧ k₀ 2 ≠ 2 * k₀ 3 / 3) := by
  have honly : HasNondegenerateFoldAt (massActionMap ex1Network) (x₀, k₀) →
      massActionMap ex1Network (x₀, k₀) = 0 ∧
        k₀ 0 ^ 2 / (k₀ 1 * k₀ 3) = 12 ∧ k₀ 2 ≠ 2 * k₀ 3 / 3 := by
    intro hfold
    obtain ⟨heq, hB1, -⟩ := hasNondegenerateFoldAt_iff.mp hfold
    obtain ⟨q, hq_ker, hq_ne⟩ := hB1.satisfiesB0.exists_ne_zero_mem_ker
    have hq_sub : q ∈ ex1Network.stoichiometricSubspace ℝ := by
      rw [(isFullRankNetwork_iff_stoichiometricSubspace_eq_top ex1Network).mp isFullRankNetwork_ex1]
      trivial
    have hdeg : IsDegenerateEquilibrium ex1Network x₀ k₀ :=
      (isDegenerateEquilibrium_iff ex1Network).mpr
        ⟨hx₀, hk₀, heq, ⟨q, hq_sub⟩, fun h0 ↦ hq_ne (congrArg Subtype.val h0), hq_ker⟩
    have hdich := ex1_equilibria_dichotomy hk₀
    rcases lt_trichotomy (k₀ 0 ^ 2 / (k₀ 1 * k₀ 3)) 12 with hlt | heq12 | hgt
    · exact absurd heq (hdich.1 hlt x₀ hx₀)
    · obtain ⟨-, -, -, huniq, hB1_iff, -⟩ := hdich.2.2 heq12
      have hx_eq := huniq x₀ hx₀ heq
      rw [hx_eq] at hB1
      exact ⟨heq, heq12, hB1_iff.mp hB1⟩
    · obtain ⟨x₁, x₂, -, -, -, -, -, hnd₁, hnd₂, huniv⟩ := hdich.2.1 hgt
      rcases huniv x₀ hx₀ heq with rfl | rfl
      · exact absurd hdeg hnd₁
      · exact absurd hdeg hnd₂
  have hback : massActionMap ex1Network (x₀, k₀) = 0 ∧
        k₀ 0 ^ 2 / (k₀ 1 * k₀ 3) = 12 ∧ k₀ 2 ≠ 2 * k₀ 3 / 3 →
      HasUnfoldedFoldAt (massActionMap ex1Network) (x₀, k₀) := by
    rintro ⟨heq, heq12, hk2_ne⟩
    have hdich := ex1_equilibria_dichotomy hk₀
    obtain ⟨-, -, -, huniq, hB1_iff, -⟩ := hdich.2.2 heq12
    have hx_eq := huniq x₀ hx₀ heq
    have hB1_g : SatisfiesB1 (massActionMap ex1Network) (x₀, k₀) := by
      rw [hx_eq]; exact hB1_iff.mpr hk2_ne
    have hbridge := fullRank_stoichRestrictedMap_fold_cusp isFullRankNetwork_ex1 x₀ k₀
    have hB1_res : SatisfiesB1 (stoichRestrictedMap ex1Network x₀) (0, k₀) := hbridge.2.1.mpr hB1_g
    rw [← hbridge.2.2.2.1]
    let α₀ : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let μ₀ : Fin 0 → ℝ := 0
    let K₀ : Fin 0 → ℝ := 0
    have hα₀ : α₀ ∈ ex1CS.domain := by simp [α₀]; norm_num
    have hμ₀ : μ₀ ∈ PosOrthant 0 := mem_posOrthant_iff.mpr fun i ↦ Fin.elim0 i
    have hk1_pos : 0 < k₀ 1 := mem_posOrthant_iff.mp hk₀ 1
    have hk3_pos : 0 < k₀ 3 := mem_posOrthant_iff.mp hk₀ 3
    have hsolv : vecMatPow (ex1CS.toFun α₀) ex1W = vecMatPow k₀ ex1W := by
      ext r
      rw [vecMatPow_ex1W (ex1CS.toFun_mem_posOrthant hα₀) r, vecMatPow_ex1W hk₀ r]
      have hk_eq : k₀ 0 ^ 2 = 12 * k₀ 1 * k₀ 3 := by
        have h := (div_eq_iff (mul_pos hk1_pos hk3_pos).ne').mp heq12; linarith
      simp only [ex1CS_toFun, α₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num; field_simp [hk1_pos.ne', hk3_pos.ne']; linarith
    have hzero : altEqBlockMap ex1CS ex1W ex1G ex1Q ex1Z K₀ ((α₀, μ₀), k₀) = 0 :=
      (altEqBlockMap_eq_zero_iff ex1CS ex1W ex1G ex1Q ex1Z K₀ (α₀, μ₀) k₀).mpr
        ⟨hsolv, funext fun i ↦ Fin.elim0 i⟩
    have hFx : equilibriumParam ex1CS ex1G ex1Q (α₀, μ₀) k₀ = x₀ := by
      have hmap := equilibriumParam_mapsTo_equilibria networkFactorsOver_ex1 ex1CS K₀
        isSolvabilityMatrix_ex1 isSourceKernelMatrix_ex1 isAugGenInverse_ex1 hk₀ ⟨⟨hα₀, hμ₀⟩, hzero⟩
      exact huniq _ ((mem_posStoichClass_iff _ _ _).mp hmap.1).1 hmap.2 |>.trans hx_eq.symm
    have hB0_res : SatisfiesB0 (stoichRestrictedMap ex1Network
        (equilibriumParam ex1CS ex1G ex1Q (α₀, μ₀) k₀)) (0, k₀) :=
      hFx.symm ▸ hB1_res.satisfiesB0
    have hB0_alt := (satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap networkFactorsOver_ex1
      ex1CS K₀ isSolvabilityMatrix_ex1 isSourceKernelMatrix_ex1 isAugGenInverse_ex1
      isConservationMatrix_ex1 hα₀ hμ₀ hk₀ hzero).mp hB0_res
    have hmain := foldcuspmain networkFactorsOver_ex1 ex1CS K₀ isSolvabilityMatrix_ex1
      isSourceKernelMatrix_ex1 isAugGenInverse_ex1 isConservationMatrix_ex1 hα₀ hμ₀ hk₀ hzero
      hB0_alt
    let hdim := altEq_dim_eq ex1CS networkFactorsOver_ex1 isSolvabilityMatrix_ex1
      isSourceKernelMatrix_ex1 isConservationMatrix_ex1
    let z₀ : Fin (1 + 0) → ℝ := prodFinEquivL 1 0 (α₀, μ₀)
    let fSq := altEqMap ex1CS ex1W ex1G ex1Q ex1Z K₀ hdim
    have hz₀_eq : z₀ = α₀ := funext fun i ↦ by
      rw [Fin.eq_zero i]; exact prodFinEquivL_apply_castAdd 1 0 (α₀, μ₀) 0
    have hB0_sq : SatisfiesB0 fSq (z₀, k₀) :=
      (satisfiesB0_altEqMap_iff_altEqBlockMap ex1CS ex1W ex1G ex1Q ex1Z K₀ hdim z₀ k₀).mpr
        (by simpa [z₀, ContinuousLinearEquiv.symm_apply_apply] using hB0_alt)
    have hB1_sq : SatisfiesB1 fSq (z₀, k₀) := satisfiesB1_of_satisfiesB0_fin1 hB0_sq
    have hB1_res' : SatisfiesB1 (stoichRestrictedMap ex1Network
        (equilibriumParam ex1CS ex1G ex1Q (α₀, μ₀) k₀)) (0, k₀) := hFx.symm ▸ hB1_res
    have hfold_sq : HasUnfoldedFoldAt (stoichRestrictedMap ex1Network x₀) (0, k₀) ↔
        HasUnfoldedFoldAt fSq (z₀, k₀) := by
      have h1 := (hmain.2.2.2.2.2.2.2 hB1_res' hB1_sq).2.2.1
      rwa [hFx] at h1
    rw [hfold_sq]
    let Θ : (Fin 4 → ℝ) → (Fin 1 → ℝ) := fun k _ ↦ k 0 ^ 2 / (k 1 * k 3)
    let f_mid : (Fin 1 → ℝ) × (Fin 4 → ℝ) → Fin 1 → ℝ := fun p ↦ ex1AltPoly (p.1, Θ p.2)
    let c : (Fin 1 → ℝ) × (Fin 4 → ℝ) → ℝ := fun p ↦ p.1 0 * (1 - p.1 0)
    have heq_pre : ∀ᶠ p in 𝓝 (z₀, k₀), f_mid p = c p • fSq p := by
      have hopen : IsOpen {p : (Fin 1 → ℝ) × (Fin 4 → ℝ) |
          p.1 ∈ ex1CS.domain ∧ p.2 ∈ PosOrthant 4} :=
        ex1CS.isOpen_domain.prod (isOpen_posOrthant 4)
      filter_upwards [hopen.mem_nhds ⟨hz₀_eq.symm ▸ hα₀, hk₀⟩] with p ⟨hpα, hpk⟩
      ext i; rw [Fin.eq_zero i]
      have hp0 : 0 < p.1 0 := hpα.1
      have hp1 : 0 < 1 - p.1 0 := sub_pos.mpr hpα.2
      have hk1 : 0 < p.2 1 := mem_posOrthant_iff.mp hpk 1
      have hk3 : 0 < p.2 3 := mem_posOrthant_iff.mp hpk 3
      have hfst : ((prodFinEquivL 1 0).symm p.1).1 = p.1 := by
        ext j; rw [Fin.eq_zero j]
        exact congrFun (congrArg Prod.fst (prodFinEquivL_symm_apply 1 0 p.1)) 0
      have hfsq0 : fSq p 0 = solvabilityMap ex1CS ex1W (p.1, p.2) 0 := by
        dsimp only [fSq]
        rw [altEqMap_def, castFinEquivL_apply]
        change (prodFinEquivL 1 0) (altEqBlockMap ex1CS ex1W ex1G ex1Q ex1Z K₀
          ((prodFinEquivL 1 0).symm p.1, p.2)) (Fin.castAdd 0 0) = _
        rw [prodFinEquivL_apply_castAdd, altEqBlockMap_fst, hfst]
      rw [Pi.smul_apply, smul_eq_mul, hfsq0, solvabilityMap_apply,
        vecMatPow_ex1W (ex1CS.toFun_mem_posOrthant hpα) 0, vecMatPow_ex1W hpk 0, ex1CS_toFun]
      dsimp only [f_mid, Θ, c]
      simp only [ex1AltPoly_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hp0.ne', hp1.ne', hk1.ne', hk3.ne']; ring
    have hf_sq0 : fSq (z₀, k₀) = 0 :=
      (altEqMap_eq_zero_iff ex1CS ex1W ex1G ex1Q ex1Z K₀ hdim (z₀, k₀)).mpr
        (by simpa [z₀, ContinuousLinearEquiv.symm_apply_apply] using hzero)
    have hc0 : c (z₀, k₀) ≠ 0 := by simp [c, hz₀_eq, α₀]; norm_num
    have hf_cd : ContDiffAt ℝ 3 fSq (z₀, k₀) :=
      (contDiffAt_altEqMap ex1CS ex1W ex1G ex1Q ex1Z K₀ hdim
        (by simp [z₀, hα₀]) (by simp [z₀, hμ₀]) hk₀).of_le (by norm_num)
    have hc_cd : ContDiffAt ℝ 3 c (z₀, k₀) := by
      have hp1 : ContDiff ℝ 3 (fun p : (Fin 1 → ℝ) × (Fin 4 → ℝ) ↦ p.1 0) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
          (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 4 → ℝ))).contDiff
      exact (hp1.mul (contDiff_const.sub hp1)).contDiffAt
    have hΘ_cd : ContDiffAt ℝ 1 Θ k₀ := by
      rw [contDiffAt_pi]; intro _
      have hk0_cd : ContDiff ℝ 1 (fun k : Fin 4 → ℝ ↦ k 0) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff
      have hk1_cd : ContDiff ℝ 1 (fun k : Fin 4 → ℝ ↦ k 1) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff
      have hk3_cd : ContDiff ℝ 1 (fun k : Fin 4 → ℝ ↦ k 3) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).contDiff
      exact (hk0_cd.pow 2).contDiffAt.div (hk1_cd.mul hk3_cd).contDiffAt
        (mul_ne_zero hk1_pos.ne' hk3_pos.ne')
    have hΘ_surj : Function.Surjective (fderiv ℝ Θ k₀) := by
      let L0 : HasDerivAt (fun t : ℝ ↦ (k₀ 0 + t) ^ 2 / (k₀ 1 * k₀ 3))
          (2 * k₀ 0 / (k₀ 1 * k₀ 3)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ k₀ 0 + t) 1 0 := (hasDerivAt_id 0).const_add (k₀ 0)
        have hval : ↑2 * (k₀ 0 + 0) ^ (2 - 1) * 1 / (k₀ 1 * k₀ 3) =
            2 * k₀ 0 / (k₀ 1 * k₀ 3) := by ring
        exact hval ▸ ((h1.pow 2).div_const (k₀ 1 * k₀ 3))
      have hline : HasDerivAt (fun t : ℝ ↦ k₀ + t • Pi.single 0 (1 : ℝ)) (Pi.single 0 1) 0 := by
        simpa using
          ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (0 : Fin 4) (1 : ℝ))).const_add k₀
      let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      have hfd_k0 : HasFDerivAt (proj0 ∘ Θ) (proj0.comp (fderiv ℝ Θ k₀))
          (k₀ + (0 : ℝ) • Pi.single 0 1) := by
        rw [zero_smul, add_zero]
        exact proj0.hasFDerivAt.comp k₀ (hΘ_cd.differentiableAt one_ne_zero).hasFDerivAt
      have hcomp := hfd_k0.comp_hasDerivAt 0 hline
      change HasDerivAt (fun t : ℝ ↦ proj0 (Θ (k₀ + t • Pi.single 0 1))) _ 0 at hcomp
      have heq_line : (fun t : ℝ ↦ proj0 (Θ (k₀ + t • Pi.single 0 1))) =
          fun t : ℝ ↦ (k₀ 0 + t) ^ 2 / (k₀ 1 * k₀ 3) := by ext t; simp [proj0, Θ]
      rw [heq_line] at hcomp
      have hd_val : fderiv ℝ Θ k₀ (Pi.single 0 1) 0 = 2 * k₀ 0 / (k₀ 1 * k₀ 3) := by
        simpa [proj0, Function.comp_def] using hcomp.unique L0
      have hd_ne : fderiv ℝ Θ k₀ (Pi.single 0 1) 0 ≠ 0 := by
        rw [hd_val]
        exact div_ne_zero (mul_ne_zero two_ne_zero (mem_posOrthant_iff.mp hk₀ 0).ne')
          (mul_ne_zero hk1_pos.ne' hk3_pos.ne')
      intro y
      refine ⟨(y 0 / fderiv ℝ Θ k₀ (Pi.single 0 1) 0) • Pi.single 0 1, ?_⟩
      ext i; rw [Fin.eq_zero i]
      rw [map_smul, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hd_ne]
    have hreparam_cd : ContDiffAt ℝ 2 ex1AltPoly (z₀, Θ k₀) := by
      rw [contDiffAt_pi]; intro _
      have hp1 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
          (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).contDiff
      have hp2 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 0) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
          (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).contDiff
      exact (((contDiff_const.add hp2).mul (hp1.pow 2)).add
        ((contDiff_const.sub hp2).mul hp1) |>.add contDiff_const).contDiffAt
    have heq_reparam : ∀ᶠ p in 𝓝 (z₀, k₀), f_mid p = ex1AltPoly (p.1, Θ p.2) :=
      Eventually.of_forall fun _ ↦ rfl
    have hΘk₀ : Θ k₀ = fun _ ↦ 12 := by ext i; rw [Fin.eq_zero i]; exact heq12
    have hB0_mid : SatisfiesB0 f_mid (z₀, k₀) :=
      (reparam_satisfiesB0 heq_reparam).mpr (by
        rw [hz₀_eq, hΘk₀]
        exact (hasNondegenerateFoldAt_iff.mp
          (hasUnfoldedFoldAt_iff.mp ex1_ex1AltPoly_unfolded_fold).1).2.1.satisfiesB0)
    have hB1_mid : SatisfiesB1 f_mid (z₀, k₀) := satisfiesB1_of_satisfiesB0_fin1 hB0_mid
    have hsc := scalarPrefactor_fold_cusp heq_pre hf_sq0 hc0 hf_cd hc_cd hB1_sq hB1_mid
    have hrep := reparam_fold_cusp heq_reparam hreparam_cd hΘ_cd hΘ_surj
    rw [hsc.2.2.2.2.2.1, hrep.2.2.2.2.2.2.1, hz₀_eq, hΘk₀]
    exact ex1_ex1AltPoly_unfolded_fold
  refine ⟨⟨honly, fun h ↦ (hasUnfoldedFoldAt_iff.mp (hback h)).1⟩,
    ⟨fun h ↦ honly (hasUnfoldedFoldAt_iff.mp h).1, hback⟩⟩

end Ex1Section

end Papers.arxiv_2609_07265
