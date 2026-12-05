module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Topology.Bases
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Complex
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Analysis.Complex.Wirtinger.IteratedFDeriv

/-!
# Problem Statement and RKHS Foundations

Formalization of Sections 2 and 3.1 of *Norm-optimal model order reduction in reproducing kernel
Hilbert spaces* (`arXiv:2610.28224`): generalized model spaces, model order, weak model spaces,
the norm-optimal MOR objective and local minimizers, reproducing inner products, Wirtinger kernel
derivatives, kernel-slice density, feature spaces, finite-dimensional function RKHSs, linear
independence for strictly positive definite kernels, embedded finite-dimensional subspaces, and
the Hilbert space isomorphism theorem.

## Main declarations

- Model spaces and MOR objective (`§2`): `omegaNeq`, `genModelSpace`, `HasModelOrder`,
  `weakModelSpace`, `HasWeakModelOrder`, `morError`, `IsLocalMinOn`.
- Kernel inner products and Wirtinger derivatives (`§3.1`): `scalarKer_inner_self_eq`,
  `kernelSliceExt`, `conjWirtingerSlice`, `evalExt`, `iteratedWirtingerDeriv`,
  `inner_conjWirtingerSlice_eq`, `inner_conjWirtingerSlice_iterated_eq`.
- Kernel density, features, finite dimensions (`§3.1`): `kerFun_span_dense`,
  `countable_dense_kernelSlices_of_separable`, `IsFeaturePair`, `scalarKer_isFeaturePair`,
  `hilbertBasis_isFeaturePair`, `FinDimFunctionSpace`, `kernelSlice_linearIndependent_of_posDef`,
  `embeddedSlice`, `inner_embeddedSlice_eq_starProjection`, `span_embeddedSlice_eq_iff`,
  `embeddedSpan_strict_lt_counterexample`, `hilbertIsometryEquiv_iff_cardinal_eq`.

## Source correspondence

From `sections/problem_statement.tex` and `preliminaries.tex` §3.1:
- `def:RKHS`, `def:reprKer`: Mathlib `RKHS ℂ H ↥Ω ℂ`, `RKHS.eval`, `RKHS.scalarKer`.
- `def:gmodspace`, `def:modelord`, `def:weak`, `def:Objective`, `def:locmin`.
- `thm:reprInnerProd`, `thm:derivKer`, `thm:derivKerOrder`, `thm:kerdens`, `def:features`,
  `thm:findimRKHS`, `thm:posdef`, `thm:embeddedRKHS`, `thm:Hism`.

## Formalization Notes

In `thm:embeddedRKHS` (`preliminaries.tex:132-172`, Eq. `eq:spaneq`), the equality
`V_r = span {ξ_{λ̃_0}, ..., ξ_{λ̃_{r-1}}}` omits the requirement that the kernel slices
`ξ_{λ̃_j}` are linearly independent (Equivalently, `ξ` is not necessarily strictly positive
definite). `embeddedSpan_strict_lt_counterexample` constructs a 2-dimensional function space on `ℂ`
with distinct nodes `1/2, -1/2` where the span is strictly 1-dimensional;
`span_embeddedSlice_eq_iff` gives the sharp equivalence, while
`inner_embeddedSlice_eq_starProjection` (`eq:projRep`) holds unconditionally.
-/

@[expose] public section
noncomputable section

universe u v u₁ u₂

open Complex InnerProductSpace Metric Set Submodule Topology
open scoped Cardinal ComplexConjugate ENNReal InnerProductSpace NNReal lp

namespace Papers.arxiv_2610_28224

section ProblemStatement

section OmegaNeq

variable {Ω : Set ℂ}

/-- Tuple set `Ω_{\neq}^n` of pairwise distinct `n`-tuples in `Ω ⊆ ℂ` (`def:gmodspace`). -/
def omegaNeq (Ω : Set ℂ) (n : ℕ) : Set (Fin n → ↥Ω) :=
  {lam | Function.Injective lam}

theorem omegaNeq_def (Ω : Set ℂ) (n : ℕ) :
    omegaNeq Ω n = {lam : Fin n → ↥Ω | Function.Injective lam} := rfl

@[simp, grind =]
theorem mem_omegaNeq_iff {n : ℕ} {lam : Fin n → ↥Ω} :
    lam ∈ omegaNeq Ω n ↔ Function.Injective lam := Iff.rfl

end OmegaNeq

section ModelSpaces

/-- Generalized model space `\mathfrak{G}_\xi^n` (`def:gmodspace`). -/
def genModelSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (n : ℕ) : Set H :=
  {G | ∃ lam ∈ omegaNeq Ω n,
    G ∈ Submodule.span ℂ (Set.range fun j : Fin n ↦ RKHS.scalarKer H (lam j))}

theorem genModelSpace_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (n : ℕ) :
    genModelSpace H Ω n =
      {G | ∃ lam ∈ omegaNeq Ω n,
        G ∈ Submodule.span ℂ (Set.range fun j : Fin n ↦ RKHS.scalarKer H (lam j))} := rfl

/-- A model `G` has order `n` when `G ∈ \mathfrak{G}_\xi^n` and `G ∉ \mathfrak{G}_\xi^r` for
every `r < n` (`def:modelord`). -/
def HasModelOrder (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (n : ℕ) (G : H) : Prop :=
  G ∈ genModelSpace H Ω n ∧ ∀ r < n, G ∉ genModelSpace H Ω r

theorem hasModelOrder_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (n : ℕ) (G : H) :
    HasModelOrder H Ω n G = (G ∈ genModelSpace H Ω n ∧ ∀ r < n, G ∉ genModelSpace H Ω r) := rfl

/-- Weak model space `\mathfrak{W}_\xi^n` with respect to a companion RKHS `Hhat` (`def:weak`). -/
def weakModelSpace (H Hhat : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup Hhat] [InnerProductSpace ℂ Hhat] [CompleteSpace Hhat]
    (Ωhat : Set ℂ) [RKHS ℂ Hhat ↥Ωhat ℂ] (n : ℕ) : Set H :=
  {G | ∃ (F : H ≃ₗᵢ[ℂ] Hhat) (Ghat : Hhat), Ghat ∈ genModelSpace Hhat Ωhat n ∧ G = F.symm Ghat}

theorem weakModelSpace_def (H Hhat : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup Hhat] [InnerProductSpace ℂ Hhat] [CompleteSpace Hhat]
    (Ωhat : Set ℂ) [RKHS ℂ Hhat ↥Ωhat ℂ] (n : ℕ) :
    weakModelSpace H Hhat Ωhat n =
      {G | ∃ (F : H ≃ₗᵢ[ℂ] Hhat) (Ghat : Hhat),
        Ghat ∈ genModelSpace Hhat Ωhat n ∧ G = F.symm Ghat} := rfl

/-- A weak model has weak order `n` when `G ∈ \mathfrak{W}_\xi^n` and `G ∉ \mathfrak{W}_\xi^r`
for every `r < n` (`def:weak`). -/
def HasWeakModelOrder (H Hhat : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup Hhat] [InnerProductSpace ℂ Hhat] [CompleteSpace Hhat]
    (Ωhat : Set ℂ) [RKHS ℂ Hhat ↥Ωhat ℂ] (n : ℕ) (G : H) : Prop :=
  G ∈ weakModelSpace H Hhat Ωhat n ∧ ∀ r < n, G ∉ weakModelSpace H Hhat Ωhat r

theorem hasWeakModelOrder_def (H Hhat : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup Hhat] [InnerProductSpace ℂ Hhat] [CompleteSpace Hhat]
    (Ωhat : Set ℂ) [RKHS ℂ Hhat ↥Ωhat ℂ] (n : ℕ) (G : H) :
    HasWeakModelOrder H Hhat Ωhat n G =
      (G ∈ weakModelSpace H Hhat Ωhat n ∧ ∀ r < n, G ∉ weakModelSpace H Hhat Ωhat r) := rfl

section ModelSpaceMembership

variable {Ω : Set ℂ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [RKHS ℂ H ↥Ω ℂ]

@[simp, grind =]
theorem mem_genModelSpace_iff {n : ℕ} {G : H} :
    G ∈ genModelSpace H Ω n ↔
      ∃ lam ∈ omegaNeq Ω n,
        G ∈ Submodule.span ℂ (Set.range fun j : Fin n ↦ RKHS.scalarKer H (lam j)) := Iff.rfl

@[simp, grind =]
theorem hasModelOrder_iff {n : ℕ} {G : H} :
    HasModelOrder H Ω n G ↔ G ∈ genModelSpace H Ω n ∧ ∀ r < n, G ∉ genModelSpace H Ω r := Iff.rfl

end ModelSpaceMembership

@[simp, grind =]
theorem mem_weakModelSpace_iff {H Hhat : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup Hhat] [InnerProductSpace ℂ Hhat] [CompleteSpace Hhat] {Ωhat : Set ℂ}
    [RKHS ℂ Hhat ↥Ωhat ℂ] {n : ℕ} {G : H} :
    G ∈ weakModelSpace H Hhat Ωhat n ↔
      ∃ (F : H ≃ₗᵢ[ℂ] Hhat) (Ghat : Hhat),
        Ghat ∈ genModelSpace Hhat Ωhat n ∧ G = F.symm Ghat := Iff.rfl

@[simp, grind =]
theorem hasWeakModelOrder_iff {H Hhat : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup Hhat] [InnerProductSpace ℂ Hhat] [CompleteSpace Hhat] {Ωhat : Set ℂ}
    [RKHS ℂ Hhat ↥Ωhat ℂ] {n : ℕ} {G : H} :
    HasWeakModelOrder H Hhat Ωhat n G ↔
      G ∈ weakModelSpace H Hhat Ωhat n ∧ ∀ r < n, G ∉ weakModelSpace H Hhat Ωhat r := Iff.rfl

end ModelSpaces

section ErrorAndLocalMin

variable {H : Type*} [NormedAddCommGroup H]

/-- The norm-optimal MOR error functional `E(Gr) = ‖G - Gr‖` (`def:Objective`). -/
def morError (G Gr : H) : ℝ := ‖G - Gr‖

theorem morError_def (G Gr : H) : morError G Gr = ‖G - Gr‖ := rfl

theorem morError_nonneg (G Gr : H) : 0 ≤ morError G Gr := norm_nonneg _

/-- Local minimum point of an objective functional `E : H → ℝ` on a constraint set `S ⊆ H`
(`def:locmin`). -/
def IsLocalMinOn (E : H → ℝ) (S : Set H) (Gr : H) : Prop :=
  Gr ∈ S ∧ ∃ δ > 0, ∀ Gtilde ∈ S, ‖Gr - Gtilde‖ < δ → E Gr ≤ E Gtilde

theorem isLocalMinOn_def (E : H → ℝ) (S : Set H) (Gr : H) :
    IsLocalMinOn E S Gr =
      (Gr ∈ S ∧ ∃ δ > 0, ∀ Gtilde ∈ S, ‖Gr - Gtilde‖ < δ → E Gr ≤ E Gtilde) := rfl

@[simp, grind =]
theorem isLocalMinOn_iff {E : H → ℝ} {S : Set H} {Gr : H} :
    IsLocalMinOn E S Gr ↔
      Gr ∈ S ∧ ∃ δ > 0, ∀ Gtilde ∈ S, ‖Gr - Gtilde‖ < δ → E Gr ≤ E Gtilde := Iff.rfl

end ErrorAndLocalMin

end ProblemStatement

section ReproducingAndWirtinger

section EvalExt

/-- Zero-extended function `ℂ → ℂ` representing an element `G : H` on `Ω`. -/
def evalExt (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (G : H) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ Ω then G ⟨z, hz⟩ else 0

/-- Iterated pointwise Wirtinger derivative `G^{(i)}(z)` on `Ω`. -/
def iteratedWirtingerDeriv (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (G : H) : ℕ → ℂ → ℂ
  | 0 => evalExt H Ω G
  | i + 1 => fun z ↦ TauCeti.wirtingerDeriv (iteratedWirtingerDeriv H Ω G i) z 1

section EvalExtLemmas

variable {Ω : Set ℂ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [RKHS ℂ H ↥Ω ℂ]

@[simp]
theorem evalExt_apply_mem (G : H) {z : ℂ} (hz : z ∈ Ω) : evalExt H Ω G z = G ⟨z, hz⟩ := by
  classical
  simp [evalExt, hz]

@[simp]
theorem iteratedWirtingerDeriv_zero (G : H) (z : ℂ) :
    iteratedWirtingerDeriv H Ω G 0 z = evalExt H Ω G z := rfl

theorem iteratedWirtingerDeriv_succ (G : H) (i : ℕ) (z : ℂ) :
    iteratedWirtingerDeriv H Ω G (i + 1) z =
      TauCeti.wirtingerDeriv (iteratedWirtingerDeriv H Ω G i) z 1 := rfl

end EvalExtLemmas

end EvalExt

/-- Zero-extended kernel slice map `ℂ → H` agreeing with `RKHS.scalarKer H` on `Ω`. -/
def kernelSliceExt (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (z : ℂ) : H := by
  classical
  exact if hz : z ∈ Ω then RKHS.scalarKer H ⟨z, hz⟩ else 0

/-- Iterated conjugate Wirtinger derivative `D_{\bar λ}^i ξ_λ` of the extended kernel slice map. -/
def conjWirtingerSlice (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] : ℕ → ℂ → H
  | 0 => kernelSliceExt H Ω
  | i + 1 => fun z ↦ TauCeti.conjWirtingerDeriv (conjWirtingerSlice H Ω i) z 1

section InnerWirtingerHelper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def innerLeftRealCLM (G : H) : H →L[ℝ] ℂ :=
  { toLinearMap :=
      { toFun := fun v ↦ ⟪v, G⟫_ℂ
        map_add' := fun u v ↦ inner_add_left u v G
        map_smul' := fun r v ↦ by
          change ⟪(r : ℂ) • v, G⟫_ℂ = (r : ℂ) * ⟪v, G⟫_ℂ
          rw [inner_smul_left, Complex.conj_ofReal] }
    cont := Continuous.inner continuous_id continuous_const }

private lemma innerLeftRealCLM_apply (G v : H) : innerLeftRealCLM G v = ⟪v, G⟫_ℂ := rfl

private lemma inner_conjWirtingerDeriv_one_eq_wirtingerDeriv {φ : ℂ → H} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ z) (G : H) :
    ⟪TauCeti.conjWirtingerDeriv φ z 1, G⟫_ℂ =
      TauCeti.wirtingerDeriv (fun w ↦ ⟪φ w, G⟫_ℂ) z 1 := by
  have hcomp : HasFDerivAt (fun w ↦ ⟪φ w, G⟫_ℂ)
      ((innerLeftRealCLM G).comp (fderiv ℝ φ z)) z :=
    (innerLeftRealCLM G).hasFDerivAt.comp z hφ.hasFDerivAt
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, innerLeftRealCLM_apply]
  rw [inner_smul_left, inner_add_left, inner_smul_left]
  have hhalf : starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
  have hI : starRingEnd ℂ Complex.I = -Complex.I := by simp
  rw [hhalf, hI]
  ring

end InnerWirtingerHelper

variable {Ω : Set ℂ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [RKHS ℂ H ↥Ω ℂ]

/-- Reproducing inner product formula `ξ(x, λ) = ⟪ξ_x, ξ_λ⟫_ℂ` (`thm:reprInnerProd`). -/
theorem scalarKer_inner_self_eq (x lam : ↥Ω) :
    RKHS.scalarKer H lam x = ⟪RKHS.scalarKer H x, RKHS.scalarKer H lam⟫_ℂ :=
  (RKHS.inner_scalarKer_left x (RKHS.scalarKer H lam)).symm

/-- Conjugate symmetry of the scalar reproducing kernel (`§2`). -/
theorem scalarKer_conj_symm (x lam : ↥Ω) :
    RKHS.scalarKer H lam x = starRingEnd ℂ (RKHS.scalarKer H x lam) := by
  rw [scalarKer_inner_self_eq, ← inner_conj_symm, RKHS.inner_scalarKer_left]

theorem kernelSliceExt_apply_mem {z : ℂ} (hz : z ∈ Ω) :
    kernelSliceExt H Ω z = RKHS.scalarKer H ⟨z, hz⟩ := by
  classical
  simp [kernelSliceExt, hz]

@[simp]
theorem conjWirtingerSlice_zero (z : ℂ) :
    conjWirtingerSlice H Ω 0 z = kernelSliceExt H Ω z := rfl

theorem conjWirtingerSlice_succ (i : ℕ) (z : ℂ) :
    conjWirtingerSlice H Ω (i + 1) z =
      TauCeti.conjWirtingerDeriv (conjWirtingerSlice H Ω i) z 1 := rfl

/-- Derivative reproduction (`thm:derivKer`): if `λ ↦ ξ_λ` is real-differentiable at `z ∈ Ω`
(for open `Ω`), then `⟪D_{\bar λ} ξ_z, G⟫_ℂ = G'(z)` (`= wirtingerDeriv (evalExt H Ω G) z 1`). -/
theorem inner_conjWirtingerSlice_eq (hΩ : IsOpen Ω) {z : ℂ} (hz : z ∈ Ω)
    (hdiff : DifferentiableAt ℝ (kernelSliceExt H Ω) z) (G : H) :
    ⟪conjWirtingerSlice H Ω 1 z, G⟫_ℂ = iteratedWirtingerDeriv H Ω G 1 z := by
  rw [conjWirtingerSlice_succ 0 z, show conjWirtingerSlice H Ω 0 = kernelSliceExt H Ω from rfl,
    inner_conjWirtingerDeriv_one_eq_wirtingerDeriv hdiff G, iteratedWirtingerDeriv_succ,
    show iteratedWirtingerDeriv H Ω G 0 = evalExt H Ω G from rfl]
  have hev : (fun w ↦ ⟪kernelSliceExt H Ω w, G⟫_ℂ) =ᶠ[𝓝 z] evalExt H Ω G := by
    refine Filter.eventually_of_mem (hΩ.mem_nhds hz) fun w hw ↦ ?_
    dsimp only
    rw [kernelSliceExt_apply_mem hw, RKHS.inner_scalarKer_left, evalExt_apply_mem G hw]
  rw [hev.wirtingerDeriv_eq]

/-- Conjugate form of `inner_conjWirtingerSlice_eq`, matching `⟨G, D_{\bar λ} ξ_λ⟩ = G'(λ)`. -/
theorem inner_right_conjWirtingerSlice_eq (hΩ : IsOpen Ω) {z : ℂ} (hz : z ∈ Ω)
    (hdiff : DifferentiableAt ℝ (kernelSliceExt H Ω) z) (G : H) :
    starRingEnd ℂ ⟪G, conjWirtingerSlice H Ω 1 z⟫_ℂ = iteratedWirtingerDeriv H Ω G 1 z := by
  rw [inner_conj_symm, inner_conjWirtingerSlice_eq hΩ hz hdiff G]

private lemma contDiffAt_conjWirtingerSlice {m : ℕ} (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    {z : ℂ} (hz : z ∈ Ω) :
    ∀ i ≤ m, ContDiffAt ℝ ((m - i : ℕ) : WithTop ℕ∞) (conjWirtingerSlice H Ω i) z := by
  intro i
  induction i with
  | zero =>
    intro _
    change ContDiffAt ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) z
    exact hm.contDiffAt (hΩ.mem_nhds hz)
  | succ i ih =>
    intro hi
    have ih' := ih (Nat.le_of_succ_le hi)
    have hle : (((m - (i + 1) : ℕ) : WithTop ℕ∞) + 1) ≤ ((m - i : ℕ) : WithTop ℕ∞) := by
      norm_cast
      omega
    exact ih'.conjWirtingerDeriv_apply hle 1

/-- Higher-order derivative reproduction (`thm:derivKerOrder`): for open `Ω ⊆ ℂ` and
`ContDiffOn ℝ m (kernelSliceExt H Ω) Ω`, `⟪D_{\bar λ}^i ξ_z, G⟫_ℂ = G^{(i)}(z)` for all `i ≤ m`. -/
theorem inner_conjWirtingerSlice_iterated_eq {m : ℕ} (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (G : H) {i : ℕ} (hi : i ≤ m) :
    ∀ z ∈ Ω, ⟪conjWirtingerSlice H Ω i z, G⟫_ℂ = iteratedWirtingerDeriv H Ω G i z := by
  induction i with
  | zero =>
    intro z hz
    rw [conjWirtingerSlice_zero, kernelSliceExt_apply_mem hz, RKHS.inner_scalarKer_left,
      iteratedWirtingerDeriv_zero, evalExt_apply_mem G hz]
  | succ i ih =>
    intro z hz
    have hcd : ContDiffAt ℝ ((m - i : ℕ) : WithTop ℕ∞) (conjWirtingerSlice H Ω i) z :=
      contDiffAt_conjWirtingerSlice hΩ hm hz i (Nat.le_of_succ_le hi)
    have hdiff : DifferentiableAt ℝ (conjWirtingerSlice H Ω i) z :=
      hcd.differentiableAt (by norm_cast; omega)
    rw [conjWirtingerSlice_succ, inner_conjWirtingerDeriv_one_eq_wirtingerDeriv hdiff G,
      iteratedWirtingerDeriv_succ]
    have hev : (fun w ↦ ⟪conjWirtingerSlice H Ω i w, G⟫_ℂ) =ᶠ[𝓝 z]
        iteratedWirtingerDeriv H Ω G i := by
      refine Filter.eventually_of_mem (hΩ.mem_nhds hz) fun w hw ↦ ?_
      exact ih (Nat.le_of_succ_le hi) w hw
    rw [hev.wirtingerDeriv_eq]

/-- Conjugate form of `inner_conjWirtingerSlice_iterated_eq`. -/
theorem inner_right_conjWirtingerSlice_iterated_eq {m : ℕ} (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (G : H) {i : ℕ} (hi : i ≤ m) {z : ℂ} (hz : z ∈ Ω) :
    starRingEnd ℂ ⟪G, conjWirtingerSlice H Ω i z⟫_ℂ = iteratedWirtingerDeriv H Ω G i z := by
  rw [inner_conj_symm]
  exact inner_conjWirtingerSlice_iterated_eq hΩ hm G hi z hz

end ReproducingAndWirtinger

section DensityAndFeatures

section FeaturesDef

variable {Ω : Set ℂ}

/-- A feature pair `(Φ, S)` for a kernel `K : ↥Ω → ↥Ω → ℂ` (`def:features`):
`K x λ = ⟪Φ x, Φ λ⟫`. -/
def IsFeaturePair {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (K : ↥Ω → ↥Ω → ℂ) (Phi : ↥Ω → S) : Prop :=
  ∀ x lam : ↥Ω, K x lam = ⟪Phi x, Phi lam⟫_ℂ

theorem isFeaturePair_def {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (K : ↥Ω → ↥Ω → ℂ) (Phi : ↥Ω → S) :
    IsFeaturePair K Phi = ∀ x lam : ↥Ω, K x lam = ⟪Phi x, Phi lam⟫_ℂ := rfl

end FeaturesDef

variable {Ω : Set ℂ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [RKHS ℂ H ↥Ω ℂ]

/-- Density of scalar kernel slices in `H` (`thm:kerdens`, part 1). -/
theorem kerFun_span_dense :
    (Submodule.span ℂ (Set.range (RKHS.scalarKer H))).topologicalClosure = ⊤ := by
  have hspan : Submodule.span ℂ (Set.range (RKHS.scalarKer H)) =
      Submodule.span ℂ {RKHS.kerFun H x v | (x : ↥Ω) (v : ℂ)} := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, 1, (RKHS.scalarKer_def H x).symm⟩
    · rintro _ ⟨x, v, rfl⟩
      have hvec : RKHS.kerFun H x v = v • RKHS.scalarKer H x := by
        rw [RKHS.scalarKer_def, ← map_smul, smul_eq_mul, mul_one]
      rw [hvec]
      exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rfl⟩)
  rw [hspan]
  exact RKHS.kerFun_dense H

/-- In a separable RKHS, there exists a countable subset of `Ω` whose kernel slices are dense
(`thm:kerdens`, part 2). -/
theorem countable_dense_kernelSlices_of_separable [TopologicalSpace.SeparableSpace H] :
    ∃ s : Set ↥Ω, s.Countable ∧
      (Submodule.span ℂ (RKHS.scalarKer H '' s)).topologicalClosure = ⊤ := by
  classical
  let S : Set H := (Submodule.span ℂ (Set.range (RKHS.scalarKer H)) : Set H)
  have hS_sep : TopologicalSpace.IsSeparable S := TopologicalSpace.IsSeparable.of_separableSpace S
  obtain ⟨D, hD_sub, hD_cnt, hS_cl⟩ := hS_sep.exists_countable_dense_subset
  have hchoice : ∀ d : D, ∃ F : Finset ↥Ω,
      (d : H) ∈ Submodule.span ℂ (RKHS.scalarKer H '' (F : Set ↥Ω)) := by
    rintro ⟨d, hdD⟩
    have hdS : d ∈ Submodule.span ℂ (Set.range (RKHS.scalarKer H)) := hD_sub hdD
    rcases Submodule.mem_span_set.mp hdS with ⟨c, hc_supp, hc_sum⟩
    let F : Finset ↥Ω := c.support.attach.image fun v ↦
      (hc_supp (Finset.mem_coe.mpr v.prop)).choose
    have hc_span :
        (c.sum fun mi r ↦ r • mi) ∈ Submodule.span ℂ (RKHS.scalarKer H '' (F : Set ↥Ω)) := by
      refine Submodule.sum_mem _ fun v hv ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hv_range : v ∈ Set.range (RKHS.scalarKer H) := hc_supp hv
      refine ⟨hv_range.choose, Finset.mem_image.mpr
        ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩,
        hv_range.choose_spec⟩
    exact ⟨F, hc_sum ▸ hc_span⟩
  choose F hF using hchoice
  let s : Set ↥Ω := ⋃ d : D, (F d : Set ↥Ω)
  refine ⟨s, ?_, ?_⟩
  · have : Countable D := hD_cnt.to_subtype
    exact Set.countable_iUnion fun d ↦ (F d).countable_toSet
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ closure S := by
      have hcl : x ∈ (Submodule.span ℂ (Set.range (RKHS.scalarKer H))).topologicalClosure := by
        rw [kerFun_span_dense]
        trivial
      exact hcl
    have hsub_cl : S ⊆ (Submodule.span ℂ (RKHS.scalarKer H '' s)).topologicalClosure := by
      refine hS_cl.trans (closure_minimal ?_ (Submodule.isClosed_topologicalClosure _))
      intro d hd
      have hsub : (F ⟨d, hd⟩ : Set ↥Ω) ⊆ s := Set.subset_iUnion (fun d' : D ↦ (F d' : Set ↥Ω)) _
      exact Submodule.le_topologicalClosure _
        (Submodule.span_mono (Set.image_mono hsub) (hF ⟨d, hd⟩))
    exact closure_minimal hsub_cl (Submodule.isClosed_topologicalClosure _) hx

/-- Canonical feature map `x ↦ ξ_x` into `H` (`def:features`, nonemptiness of `𝔖_ξ`). -/
theorem scalarKer_isFeaturePair :
    IsFeaturePair (fun x lam : ↥Ω ↦ RKHS.scalarKer H lam x) (RKHS.scalarKer H) :=
  fun x lam ↦ scalarKer_inner_self_eq x lam

/-- `ℓ²` feature map induced by any Hilbert basis `b : HilbertBasis ι ℂ H` (`§3.1`). -/
theorem hilbertBasis_isFeaturePair {ι : Type*} (b : HilbertBasis ι ℂ H) :
    IsFeaturePair (fun x lam : ↥Ω ↦ RKHS.scalarKer H lam x)
      (fun x ↦ b.repr (RKHS.scalarKer H x)) := fun x lam ↦ by
  dsimp only
  rw [b.repr.inner_map_map, scalarKer_inner_self_eq]

end DensityAndFeatures

section FiniteDimAndEmbedded

/-- Finite-dimensional Hilbert space `H_n` of functions `↥Ω → ℂ` spanned by a linearly independent
finite family `φ : Fin n → H` inside an ambient Hilbert space `H` with `toFun : H →ₗ[ℂ] (↥Ω → ℂ)`,
endowed with the basis inner product making `φ` orthonormal (`thm:findimRKHS`). -/
@[ext]
structure FinDimFunctionSpace {Ω : Set ℂ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (toFun : H →ₗ[ℂ] (↥Ω → ℂ)) {n : ℕ} (φ : Fin n → H) (hφ : LinearIndependent ℂ φ) where
  /-- Coordinate vector in `EuclideanSpace ℂ (Fin n)`. -/
  coords : EuclideanSpace ℂ (Fin n)

namespace FinDimFunctionSpace

variable {Ω : Set ℂ} {H : Type*} [AddCommGroup H] [Module ℂ H]
variable {toFun : H →ₗ[ℂ] (↥Ω → ℂ)} {n : ℕ} {φ : Fin n → H} {hφ : LinearIndependent ℂ φ}

instance instNormedAddCommGroup :
    NormedAddCommGroup (FinDimFunctionSpace toFun φ hφ) where
  add u v := ⟨u.coords + v.coords⟩
  zero := ⟨0⟩
  neg u := ⟨-u.coords⟩
  sub u v := ⟨u.coords - v.coords⟩
  nsmul k u := ⟨k • u.coords⟩
  zsmul k u := ⟨k • u.coords⟩
  add_assoc u v w := FinDimFunctionSpace.ext (add_assoc u.coords v.coords w.coords)
  zero_add u := FinDimFunctionSpace.ext (zero_add u.coords)
  add_zero u := FinDimFunctionSpace.ext (add_zero u.coords)
  nsmul_zero u := FinDimFunctionSpace.ext (zero_nsmul u.coords)
  nsmul_succ k u := FinDimFunctionSpace.ext (succ_nsmul u.coords k)
  zsmul_zero' u := FinDimFunctionSpace.ext (zero_zsmul u.coords)
  zsmul_succ' k u := FinDimFunctionSpace.ext (SubNegMonoid.zsmul_succ' k u.coords)
  zsmul_neg' k u := FinDimFunctionSpace.ext (SubNegMonoid.zsmul_neg' k u.coords)
  sub_eq_add_neg u v := FinDimFunctionSpace.ext (sub_eq_add_neg u.coords v.coords)
  neg_add_cancel u := FinDimFunctionSpace.ext (neg_add_cancel u.coords)
  add_comm u v := FinDimFunctionSpace.ext (add_comm u.coords v.coords)
  norm u := ‖u.coords‖
  dist u v := dist u.coords v.coords
  dist_self u := dist_self u.coords
  dist_comm u v := dist_comm u.coords v.coords
  dist_triangle u v w := dist_triangle u.coords v.coords w.coords
  eq_of_dist_eq_zero {u v} h := FinDimFunctionSpace.ext (eq_of_dist_eq_zero h)
  dist_eq u v := by
    change dist u.coords v.coords = ‖-u.coords + v.coords‖
    rw [dist_eq_norm_sub, norm_sub_rev, sub_eq_add_neg, add_comm]

instance instSMul : SMul ℂ (FinDimFunctionSpace toFun φ hφ) where
  smul c u := ⟨c • u.coords⟩

instance instNormedSpace : NormedSpace ℂ (FinDimFunctionSpace toFun φ hφ) where
  one_smul u := FinDimFunctionSpace.ext (one_smul ℂ u.coords)
  mul_smul a b u := FinDimFunctionSpace.ext (mul_smul a b u.coords)
  smul_zero a := FinDimFunctionSpace.ext (smul_zero a)
  smul_add a u v := FinDimFunctionSpace.ext (smul_add a u.coords v.coords)
  add_smul a b u := FinDimFunctionSpace.ext (add_smul a b u.coords)
  zero_smul u := FinDimFunctionSpace.ext (zero_smul ℂ u.coords)
  norm_smul_le a u := norm_smul_le a u.coords

instance instInner : Inner ℂ (FinDimFunctionSpace toFun φ hφ) where
  inner u v := ⟪u.coords, v.coords⟫_ℂ

instance instInnerProductSpace : InnerProductSpace ℂ (FinDimFunctionSpace toFun φ hφ) where
  norm_sq_eq_re_inner u := InnerProductSpace.norm_sq_eq_re_inner u.coords
  conj_inner_symm u v := InnerProductSpace.conj_inner_symm u.coords v.coords
  add_left u v w := InnerProductSpace.add_left u.coords v.coords w.coords
  smul_left u v a := InnerProductSpace.smul_left u.coords v.coords a

/-- Linear isometric equivalence to `EuclideanSpace ℂ (Fin n)`. -/
def toEuclideanEquiv :
    FinDimFunctionSpace toFun φ hφ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun u := u.coords
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance instCompleteSpace : CompleteSpace (FinDimFunctionSpace toFun φ hφ) :=
  (toEuclideanEquiv (toFun := toFun) (hφ := hφ)).toIsometryEquiv.completeSpace_iff.mpr
    inferInstance

/-- Ambient embedding `FinDimFunctionSpace →ₗ[ℂ] H`. -/
def toAmbient (u : FinDimFunctionSpace toFun φ hφ) : H := ∑ k : Fin n, u.coords k • φ k

/-- Explicit RKHS instance on `FinDimFunctionSpace` when `toFun : H →ₗ[ℂ] (↥Ω → ℂ)` is injective.
Note `FinDimFunctionSpace` is finite-dimensional, so point evaluation is continuous. -/
@[instance_reducible]
def rkhsOfInjective (hto : Function.Injective toFun) :
    RKHS ℂ (FinDimFunctionSpace toFun φ hφ) ↥Ω ℂ where
  coeCLM :=
    { toLinearMap :=
        { toFun := fun u x ↦ toFun (toAmbient u) x
          map_add' := fun u v ↦ by
            ext x
            change toFun (∑ k : Fin n, (u.coords + v.coords) k • φ k) x =
              toFun (toAmbient u) x + toFun (toAmbient v) x
            simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib, map_add, Pi.add_apply,
              toAmbient]
          map_smul' := fun c u ↦ by
            ext x
            change toFun (∑ k : Fin n, (c • u.coords) k • φ k) x = c * toFun (toAmbient u) x
            simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
              Pi.smul_apply, toAmbient] }
      cont := by
        refine continuous_pi fun x ↦ ?_
        have hfun : (fun u : FinDimFunctionSpace toFun φ hφ ↦ toFun (toAmbient u) x) =
            fun u ↦ ∑ k : Fin n, u.coords k * toFun (φ k) x := by
          ext u
          simp only [toAmbient, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hfun]
        refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
        have hk : Continuous fun u : FinDimFunctionSpace toFun φ hφ ↦ u.coords k :=
          (EuclideanSpace.proj k).continuous.comp
            (toEuclideanEquiv (toFun := toFun) (hφ := hφ)).continuous
        exact hk.mul continuous_const }
  coeCLM_injective := by
    intro u v huv
    have hfun : toFun (toAmbient u) = toFun (toAmbient v) := huv
    have hamb : toAmbient u = toAmbient v := hto hfun
    have hcoord : ∀ k : Fin n, u.coords k = v.coords k := by
      have hsub : ∑ k : Fin n, (u.coords k - v.coords k) • φ k = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr hamb
      have hz := linearIndependent_iff'.mp hφ Finset.univ (fun k ↦ u.coords k - v.coords k)
        (by simpa using hsub)
      intro k
      exact sub_eq_zero.mp (hz k (Finset.mem_univ k))
    ext k
    exact hcoord k

/-- Explicit reproducing kernel formula `ξ(x, λ) = ∑ k, φ_k(x) conj (φ_k(λ))` (`thm:findimRKHS`). -/
theorem scalarKer_rkhsOfInjective_apply (hto : Function.Injective toFun) (x lam : ↥Ω) :
    let _ : RKHS ℂ (FinDimFunctionSpace toFun φ hφ) ↥Ω ℂ := rkhsOfInjective hto
    RKHS.scalarKer (FinDimFunctionSpace toFun φ hφ) lam x =
      ∑ k : Fin n, toFun (φ k) x * starRingEnd ℂ (toFun (φ k) lam) := by
  let _ : RKHS ℂ (FinDimFunctionSpace toFun φ hφ) ↥Ω ℂ := rkhsOfInjective hto
  let ξ_lam : FinDimFunctionSpace toFun φ hφ :=
    ⟨WithLp.toLp 2 fun k : Fin n ↦ starRingEnd ℂ (toFun (φ k) lam)⟩
  have hrep : ∀ u : FinDimFunctionSpace toFun φ hφ,
      ⟪ξ_lam, u⟫_ℂ = toFun (toAmbient u) lam := by
    intro u
    change ⟪ξ_lam.coords, u.coords⟫_ℂ = toFun (toAmbient u) lam
    simp only [PiLp.inner_apply, RCLike.inner_apply, ξ_lam, Complex.conj_conj, toAmbient,
      map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hker : RKHS.scalarKer (FinDimFunctionSpace toFun φ hφ) lam = ξ_lam := by
    refine ext_inner_right ℂ fun u ↦ ?_
    rw [RKHS.inner_scalarKer_left, hrep u]
    rfl
  dsimp only
  rw [hker]
  change toFun (toAmbient ξ_lam) x = _
  simp only [toAmbient, ξ_lam, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

end FinDimFunctionSpace

/-- Closed-form finite-dimensional RKHS inner products on `FinDimFunctionSpace` (`thm:findimRKHS`):
both `⟪G, F⟫_{H_n}` in `FinDimFunctionSpace` and `⟪toAmbient G, toAmbient F⟫_H` in the ambient
Hilbert space `H`. -/
theorem finDimFunctionSpace_inner_eq {Ω : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (toFun : H →ₗ[ℂ] (↥Ω → ℂ)) {n : ℕ} {φ : Fin n → H}
    {hφ : LinearIndependent ℂ φ} (G F : FinDimFunctionSpace toFun φ hφ) :
    ⟪G, F⟫_ℂ = (∑ k : Fin n, starRingEnd ℂ (G.coords k) * F.coords k) ∧
      ⟪G.toAmbient, F.toAmbient⟫_ℂ =
        ∑ k : Fin n, ∑ j : Fin n,
          starRingEnd ℂ (G.coords k) * F.coords j * ⟪φ k, φ j⟫_ℂ := by
  constructor
  · change ⟪G.coords, F.coords⟫_ℂ = _
    simp only [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  · simp only [FinDimFunctionSpace.toAmbient, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [inner_sum, inner_smul_left, inner_smul_right, mul_assoc]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Strict positive definiteness predicate on a complex kernel `K : ↥Ω → ↥Ω → ℂ` (`thm:posdef`). -/
def IsStrictlyPosDefKernel {Ω : Set ℂ} (K : ↥Ω → ↥Ω → ℂ) : Prop :=
  ∀ {n : ℕ} (x : Fin n → ↥Ω), Function.Injective x →
    ∀ c : Fin n → ℂ, c ≠ 0 →
      0 < (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j * K (x i) (x j)).re

/-- Linear independence of kernel slices for strictly positive definite kernels (`thm:posdef`). -/
theorem kernelSlice_linearIndependent_of_posDef {Ω : Set ℂ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥Ω ℂ]
    (hpd : IsStrictlyPosDefKernel (fun x lam : ↥Ω ↦ RKHS.scalarKer H lam x))
    {n : ℕ} {lam : Fin (n + 1) → ↥Ω} (hlam : Function.Injective lam) :
    LinearIndependent ℂ (fun j : Fin (n + 1) ↦ RKHS.scalarKer H (lam j)) ∧
      RKHS.scalarKer H (lam (Fin.last n)) ∉
        Submodule.span ℂ (Set.range fun j : Fin n ↦ RKHS.scalarKer H (lam j.castSucc)) := by
  have hli : LinearIndependent ℂ (fun j : Fin (n + 1) ↦ RKHS.scalarKer H (lam j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hc0
    have hcne : c ≠ 0 := fun h ↦ hc0 fun i ↦ congrFun h i
    have hpos := hpd lam hlam c hcne
    have hzero : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        starRingEnd ℂ (c i) * c j * RKHS.scalarKer H (lam j) (lam i) = 0 := by
      have hsq : ⟪∑ j : Fin (n + 1), c j • RKHS.scalarKer H (lam j),
          ∑ j : Fin (n + 1), c j • RKHS.scalarKer H (lam j)⟫_ℂ = 0 := by
        rw [hc, inner_zero_left]
      rw [sum_inner] at hsq
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, RKHS.inner_scalarKer_left,
        ← mul_assoc] at hsq
      exact hsq
    have hre : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        starRingEnd ℂ (c i) * c j * RKHS.scalarKer H (lam j) (lam i)).re = 0 := by
      rw [hzero]; rfl
    exact hpos.ne' hre
  refine ⟨hli, ?_⟩
  have hnot := hli.notMem_span_image (s := Set.range Fin.castSucc) (x := Fin.last n) ?_
  · rw [← Set.range_comp] at hnot
    exact hnot
  · rintro ⟨j, hj⟩
    exact (Fin.castSucc_lt_last j).ne hj

/-- Kernel slice `ξ_λ = ∑ j, conj (toFun (φ j) λ) • φ_j` of an embedded finite-dimensional
orthonormal system (`thm:embeddedRKHS`). -/
def embeddedSlice {Ω : Set ℂ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (toFun : H →ₗ[ℂ] (↥Ω → ℂ)) {r : ℕ} (φ : Fin r → H) (lam : ↥Ω) : H :=
  ∑ j : Fin r, starRingEnd ℂ (toFun (φ j) lam) • φ j

theorem embeddedSlice_mem_span {Ω : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (toFun : H →ₗ[ℂ] (↥Ω → ℂ)) {r : ℕ} (φ : Fin r → H) (lam : ↥Ω) :
    embeddedSlice toFun φ lam ∈ Submodule.span ℂ (Set.range φ) :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Finite-dimensional span `V_r = span {φ_j}` packaged as a `ClosedSubmodule` so orthogonal
projection is directly available (`thm:embeddedRKHS`). -/
def embeddedSubspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r : ℕ} (φ : Fin r → H) : ClosedSubmodule ℂ H :=
  ⟨Submodule.span ℂ (Set.range φ), by
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range φ)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range φ)
    exact Submodule.isClosed_of_finiteDimensional _⟩

theorem embeddedSubspace_coe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r : ℕ} (φ : Fin r → H) :
    (embeddedSubspace φ : Submodule ℂ H) = Submodule.span ℂ (Set.range φ) := rfl

/-- Unconditional projection-reproducing identity `⟪ξ_{λ̃}, G⟫_ℂ = P_{V_r}[G](λ̃)` (`eq:projRep`
in `thm:embeddedRKHS`). -/
theorem inner_embeddedSlice_eq_starProjection {Ω : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (toFun : H →ₗ[ℂ] (↥Ω → ℂ))
    {r : ℕ} {φ : Fin r → H} (hφ : Orthonormal ℂ φ) (G : H) (lam : ↥Ω) :
    ⟪embeddedSlice toFun φ lam, G⟫_ℂ =
      toFun (((embeddedSubspace φ : Submodule ℂ H).starProjection G : H)) lam := by
  let V : Submodule ℂ H := (embeddedSubspace φ : Submodule ℂ H)
  have horth : ⟪embeddedSlice toFun φ lam, G - (V.starProjection G : H)⟫_ℂ = 0 := by
    have hmem : G - (V.starProjection G : H) ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal G
    exact (Submodule.mem_orthogonal V _).mp hmem _ (embeddedSlice_mem_span toFun φ lam)
  have hsplit : ⟪embeddedSlice toFun φ lam, G⟫_ℂ =
      ⟪embeddedSlice toFun φ lam, (V.starProjection G : H)⟫_ℂ :=
    sub_eq_zero.mp (by rw [← inner_sub_right]; exact horth)
  rw [hsplit]
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (Submodule.starProjection_apply_mem V G)
  rw [← hc]
  simp only [embeddedSlice, sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_sum,
    map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  have horth_mat : ∀ i j : Fin r, ⟪φ i, φ j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp hφ
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · have hjj : ⟪φ j, φ j⟫_ℂ = 1 := by simpa using horth_mat j j
    rw [hjj]
    ring
  · intro i _ hij
    rw [hφ.2 hij, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Sharp characterization of `eq:spaneq` in `thm:embeddedRKHS`: `V_r = span {ξ_{λ̃_j}}` iff
the kernel slices `{ξ_{λ̃_j}}` are linearly independent. -/
theorem span_embeddedSlice_eq_iff {Ω : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (toFun : H →ₗ[ℂ] (↥Ω → ℂ)) {r : ℕ} {φ : Fin r → H}
    (hφ : Orthonormal ℂ φ) (lam : Fin r → ↥Ω) :
    Submodule.span ℂ (Set.range fun j ↦ embeddedSlice toFun φ (lam j)) =
        Submodule.span ℂ (Set.range φ) ↔
      LinearIndependent ℂ (fun j ↦ embeddedSlice toFun φ (lam j)) := by
  let V : Submodule ℂ H := Submodule.span ℂ (Set.range φ)
  have hsub : Submodule.span ℂ (Set.range fun j ↦ embeddedSlice toFun φ (lam j)) ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact embeddedSlice_mem_span toFun φ (lam j)
  have hV_fin : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range φ)
  have hdim : Module.finrank ℂ V = r := by
    rw [finrank_span_eq_card hφ.linearIndependent, Fintype.card_fin]
  constructor
  · intro heq
    have hcard : Module.finrank ℂ
        (Submodule.span ℂ (Set.range fun j ↦ embeddedSlice toFun φ (lam j))) =
          Fintype.card (Fin r) := by
      rw [heq, hdim, Fintype.card_fin]
    exact linearIndependent_iff_card_eq_finrank_span.mpr hcard.symm
  · intro hli
    apply Submodule.eq_of_le_of_finrank_eq hsub
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]

/-- Counterexample witnessing Erratum 1 (`thm:embeddedRKHS`, `eq:spaneq` in `preliminaries.tex`):
in a 2-dimensional Hilbert space of functions on `ℂ` with orthonormal basis `{1, z^2}` and
distinct centers `λ̃ = (1/2, -1/2)`, `span {ξ_{1/2}, ξ_{-1/2}}` is strictly smaller than `V_2`. -/
theorem embeddedSpan_strict_lt_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (toFun : H →ₗ[ℂ] (↥(Set.univ : Set ℂ) → ℂ)) (φ : Fin 2 → H)
      (lam : Fin 2 → ↥(Set.univ : Set ℂ)),
      Orthonormal ℂ φ ∧ Function.Injective toFun ∧ Function.Injective lam ∧
        Submodule.span ℂ (Set.range fun j ↦ embeddedSlice toFun φ (lam j)) <
          Submodule.span ℂ (Set.range φ) := by
  let H := EuclideanSpace ℂ (Fin 2)
  let toFun : H →ₗ[ℂ] (↥(Set.univ : Set ℂ) → ℂ) :=
    { toFun := fun c z ↦ c 0 + c 1 * (z : ℂ) ^ 2
      map_add' := fun u v ↦ by
        ext z
        change (u + v) 0 + (u + v) 1 * (z : ℂ) ^ 2 =
          (u 0 + u 1 * (z : ℂ) ^ 2) + (v 0 + v 1 * (z : ℂ) ^ 2)
        have h0 : (u + v).ofLp 0 = u.ofLp 0 + v.ofLp 0 := rfl
        have h1 : (u + v).ofLp 1 = u.ofLp 1 + v.ofLp 1 := rfl
        change (u + v).ofLp 0 + (u + v).ofLp 1 * (z : ℂ) ^ 2 =
          (u.ofLp 0 + u.ofLp 1 * (z : ℂ) ^ 2) + (v.ofLp 0 + v.ofLp 1 * (z : ℂ) ^ 2)
        rw [h0, h1]
        ring
      map_smul' := fun a u ↦ by
        ext z
        have h0 : (a • u).ofLp 0 = a * u.ofLp 0 := rfl
        have h1 : (a • u).ofLp 1 = a * u.ofLp 1 := rfl
        change (a • u).ofLp 0 + (a • u).ofLp 1 * (z : ℂ) ^ 2 =
          a * (u.ofLp 0 + u.ofLp 1 * (z : ℂ) ^ 2)
        rw [h0, h1]
        ring }
  let φ : Fin 2 → H := EuclideanSpace.basisFun (Fin 2) ℂ
  let lam : Fin 2 → ↥(Set.univ : Set ℂ) :=
    ![⟨(1 / 2 : ℂ), trivial⟩, ⟨(-1 / 2 : ℂ), trivial⟩]
  have hφ : Orthonormal ℂ φ := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
  have hto : Function.Injective toFun := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : toFun c ⟨0, trivial⟩ = 0 := congrFun hc ⟨0, trivial⟩
    have h1 : toFun c ⟨1, trivial⟩ = 0 := congrFun hc ⟨1, trivial⟩
    simp only [toFun, LinearMap.coe_mk, AddHom.coe_mk, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, one_pow, mul_one] at h0 h1
    ext i
    fin_cases i
    · exact h0
    · simpa [h0] using h1
  have hlam : Function.Injective lam := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · dsimp [lam] at hij
      norm_num at hij
    · dsimp [lam] at hij
      norm_num at hij
    · rfl
  have heq : embeddedSlice toFun φ (lam 0) = embeddedSlice toFun φ (lam 1) := by
    ext i
    fin_cases i <;>
    · simp only [embeddedSlice, Fin.sum_univ_two, Fin.isValue, φ,
        EuclideanSpace.basisFun_apply, PiLp.single_apply, lam, toFun,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hle : Submodule.span ℂ (Set.range fun j ↦ embeddedSlice toFun φ (lam j)) ≤
      Submodule.span ℂ (Set.range φ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact embeddedSlice_mem_span toFun φ (lam j)
  have hne : Submodule.span ℂ (Set.range fun j ↦ embeddedSlice toFun φ (lam j)) ≠
      Submodule.span ℂ (Set.range φ) := by
    intro hspan
    have hli := (span_embeddedSlice_eq_iff toFun hφ lam).mp hspan
    have := hli.injective heq
    norm_num at this
  exact ⟨H, inferInstance, inferInstance, inferInstance, toFun, φ, lam, hφ, hto, hlam,
    lt_of_le_of_ne hle hne⟩

private lemma hilbertBasis_cardinalMk_le {𝕜 : Type*} [RCLike 𝕜] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {α : Type u} {β : Type v} (a : HilbertBasis α 𝕜 H) (b : HilbertBasis β 𝕜 H) :
    Cardinal.lift.{v} #α ≤ Cardinal.lift.{u} #β := by
  by_cases hfin : Finite β
  · have _ : Fintype β := Fintype.ofFinite β
    let b0 : Module.Basis β 𝕜 H := b.toOrthonormalBasis.toBasis
    have _ : Module.Finite 𝕜 H := Module.Finite.of_basis b0
    have _ : Finite α := a.orthonormal.linearIndependent.finite
    have _ : Fintype α := Fintype.ofFinite α
    have hle_fin : Fintype.card α ≤ Fintype.card β :=
      calc
        Fintype.card α ≤ Module.finrank 𝕜 H :=
          a.orthonormal.linearIndependent.fintype_card_le_finrank
        _ = Fintype.card β := Module.finrank_eq_card_basis b0
    simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, Nat.cast_le]
    exact hle_fin
  · have hinf : Infinite β := not_finite_iff_infinite.mp hfin
    have haleph : ℵ₀ ≤ Cardinal.lift.{u, v} #β := by
      rw [Cardinal.aleph0_le_lift]
      exact Cardinal.aleph0_le_mk β
    let S : β → Set α := fun j ↦ {i : α | ⟪a i, b j⟫_𝕜 ≠ 0}
    have hS_cnt : ∀ j : β, (S j).Countable := by
      intro j
      have ha : Summable fun i : α ↦ ‖⟪a i, b j⟫_𝕜‖ ^ 2 := by
        have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        have hs := (memℓp_gen_iff hp).mp (a.repr (b j)).prop
        simpa [a.repr_apply_apply, show (2 : ℝ≥0∞).toReal = 2 by norm_num] using hs
      let f : α → ℝ≥0 := fun i ↦ ⟨‖⟪a i, b j⟫_𝕜‖ ^ 2, sq_nonneg _⟩
      have hf_coe : Summable fun i : α ↦ (f i : ℝ) := ha
      have hf : Summable f := NNReal.summable_coe.mp hf_coe
      have hsupp := hf.countable_support_nnreal
      convert hsupp using 1
      ext i
      change ⟪a i, b j⟫_𝕜 ≠ 0 ↔ f i ≠ 0
      rw [ne_eq, ne_eq, not_iff_not, ← NNReal.coe_inj, NNReal.coe_zero]
      change ⟪a i, b j⟫_𝕜 = 0 ↔ ‖⟪a i, b j⟫_𝕜‖ ^ 2 = 0
      simp
    have hcov : (Set.univ : Set α) ⊆ ⋃ j : β, S j := by
      intro i _
      by_contra hnone
      simp only [Set.mem_iUnion, S, Set.mem_ofPred_eq, not_exists, not_not] at hnone
      have hzero : ⟪a i, a i⟫_𝕜 = 0 := by
        have hsum := b.tsum_inner_mul_inner (a i) (a i)
        simp_rw [hnone, zero_mul, tsum_zero] at hsum
        exact hsum.symm
      have h1 : ‖a i‖ = 1 := a.orthonormal.1 i
      have h0 : a i = 0 := inner_self_eq_zero.mp hzero
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hsup : (⨆ j : β, Cardinal.lift.{v} #(S j)) ≤ ℵ₀ := by
      refine ciSup_le' fun j ↦ ?_
      simpa using Cardinal.lift_le.{v}.mpr (Cardinal.mk_le_aleph0_iff.mpr (hS_cnt j))
    calc
      Cardinal.lift.{v} #α = Cardinal.lift.{v} #(Set.univ : Set α) := by simp
      _ ≤ Cardinal.lift.{v} #(⋃ j : β, S j) :=
        Cardinal.lift_le.mpr (Cardinal.mk_le_mk_of_subset hcov)
      _ ≤ Cardinal.lift.{u} #β * ⨆ j : β, Cardinal.lift.{v} #(S j) :=
        Cardinal.mk_iUnion_le_lift S
      _ ≤ Cardinal.lift.{u} #β * ℵ₀ := mul_le_mul' le_rfl hsup
      _ = Cardinal.lift.{u} #β := Cardinal.mul_aleph0_eq haleph

/-- Cardinality of a Hilbert basis is an invariant of a Hilbert space (`thm:Hism` helper). -/
theorem hilbertBasis_cardinalMk_eq {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {ι₁ : Type u} {ι₂ : Type v}
    (b₁ : HilbertBasis ι₁ 𝕜 H) (b₂ : HilbertBasis ι₂ 𝕜 H) :
    Cardinal.lift.{v} #ι₁ = Cardinal.lift.{u} #ι₂ :=
  le_antisymm (hilbertBasis_cardinalMk_le b₁ b₂) (hilbertBasis_cardinalMk_le b₂ b₁)

/-- Hilbert space isomorphism theorem (`thm:Hism`): two Hilbert spaces are isometrically isomorphic
iff any pair of their Hilbert bases have the same cardinality. -/
theorem hilbertIsometryEquiv_iff_cardinal_eq {𝕜 : Type*} [RCLike 𝕜]
    {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    {ι₁ : Type u₁} {ι₂ : Type u₂} (b₁ : HilbertBasis ι₁ 𝕜 H₁) (b₂ : HilbertBasis ι₂ 𝕜 H₂) :
    Nonempty (H₁ ≃ₗᵢ[𝕜] H₂) ↔ Cardinal.lift.{u₂} #ι₁ = Cardinal.lift.{u₁} #ι₂ := by
  constructor
  · rintro ⟨e⟩
    let b' : HilbertBasis ι₁ 𝕜 H₂ := HilbertBasis.ofRepr (e.symm.trans b₁.repr)
    exact hilbertBasis_cardinalMk_eq b' b₂
  · intro hcard
    obtain ⟨eqv⟩ := Cardinal.eq.mp hcard
    have heqv : Nonempty (ι₁ ≃ ι₂) :=
      ⟨Equiv.ulift.symm.trans (eqv.trans Equiv.ulift)⟩
    obtain ⟨σ⟩ := heqv
    have hmem_symm : ∀ f : ℓ²(ι₁, 𝕜), Memℓp (fun j ↦ f (σ.symm j)) 2 := fun f ↦ by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [memℓp_gen_iff hp]
      exact (σ.symm.summable_iff).mpr ((memℓp_gen_iff hp).mp f.prop)
    have hmem_fwd : ∀ g : ℓ²(ι₂, 𝕜), Memℓp (fun i ↦ g (σ i)) 2 := fun g ↦ by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [memℓp_gen_iff hp]
      exact (σ.summable_iff).mpr ((memℓp_gen_iff hp).mp g.prop)
    let e_lp : ℓ²(ι₁, 𝕜) ≃ₗᵢ[𝕜] ℓ²(ι₂, 𝕜) :=
      { toFun := fun f ↦ ⟨fun j ↦ f (σ.symm j), hmem_symm f⟩
        invFun := fun g ↦ ⟨fun i ↦ g (σ i), hmem_fwd g⟩
        left_inv := fun f ↦ by ext i; simp
        right_inv := fun g ↦ by ext j; simp
        map_add' := fun f₁ f₂ ↦ by ext j; rfl
        map_smul' := fun c f ↦ by ext j; rfl
        norm_map' := fun f ↦ by
          have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
          rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
          congr 1
          exact Equiv.tsum_eq σ.symm fun i ↦ ‖f i‖ ^ (2 : ℝ≥0∞).toReal }
    exact ⟨b₁.repr.trans (e_lp.trans b₂.repr.symm)⟩

end FiniteDimAndEmbedded

end Papers.arxiv_2610_28224
