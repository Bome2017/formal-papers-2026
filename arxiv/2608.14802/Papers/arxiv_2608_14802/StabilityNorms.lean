module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Bergmann, Christof Külske, and
Niklas Schubert, "Dynamical Gibbs-non-Gibbs transitions for finite-alphabet models on trees",
arXiv:2608.14802 (v1), https://arxiv.org/abs/2608.14802v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import TauCeti.Analysis.Normed.Module.Complexification
public import Papers.arxiv_2608_14802.BoundaryLawRecursion
public import Papers.arxiv_2608_14802.TreeContraction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tangent Differentials, `f`-Stability, Reversible Hilbert Norm, and Time-Independent Contraction

This module formalizes the tangent-space differentials `Df(l)` and `DF(z)` of the normalized
boundary-law recursions, spectral-radius `f`-stability via complexification, both the general
finite-dimensional Lyapunov-norm equivalence and the canonical `(Q, l)`-reversible Hilbert norm
`‖·‖_l` achieving exact equality `‖Df(l)‖_l = λ`, norm equivalence with `ℓ¹` on `simplexTangent S`,
the diagonal operator-norm bound `‖DF(l, …, l)‖_{max → l} ≤ λ`, and local `d`-tree contraction and
ball invariance of the time-independent inhomogeneous recursion `F` around an `f`-stable fixed
point (`arXiv:2608.14802v1`).

## Main declarations

- `Papers.arxiv_2608_14802.posTransferSet`, `Papers.arxiv_2608_14802.posTransferTupleSet`,
  `Papers.arxiv_2608_14802.homRecursionDiff`, `Papers.arxiv_2608_14802.inhomRecursionDiff`,
  `Papers.arxiv_2608_14802.homRecursionDiff_apply_of_fixedPoint`,
  `Papers.arxiv_2608_14802.inhomRecursionDiff_const`
- `Papers.arxiv_2608_14802.homSpectralRadius`, `Papers.arxiv_2608_14802.IsFStable`,
  `Papers.arxiv_2608_14802.isFStable_iff_forall_spectrum_norm_lt_one`,
  `Papers.arxiv_2608_14802.isFStable_iff_exists_lyapunov_norm`
- `Papers.arxiv_2608_14802.adaptedEmbed`, `Papers.arxiv_2608_14802.adaptedNorm`,
  `Papers.arxiv_2608_14802.adaptedOpNorm`, `Papers.arxiv_2608_14802.adaptedMaxNorm`,
  `Papers.arxiv_2608_14802.adaptedTupleOpNorm`,
  `Papers.arxiv_2608_14802.adaptedOpNorm_homRecursionDiff`,
  `Papers.arxiv_2608_14802.adaptedL1LowerConst`, `Papers.arxiv_2608_14802.adaptedL1UpperConst`,
  `Papers.arxiv_2608_14802.exists_pos_l1Norm_equiv_adaptedNorm`
- `Papers.arxiv_2608_14802.AdaptedSimplex`, `Papers.arxiv_2608_14802.adaptedBall`,
  `Papers.arxiv_2608_14802.adaptedSimplexBall`, `Papers.arxiv_2608_14802.adaptedInhomRecursion`,
  `Papers.arxiv_2608_14802.adaptedTupleOpNorm_inhomRecursionDiff_const_le`,
  `Papers.arxiv_2608_14802.exists_radius_isTreeContractionOnWith_adaptedInhomRecursion`

## Source correspondence

Corresponds to `arXiv:2608.14802v1`: `\label{rk: Equivalence spectral radius and operator
norm}`, and
`\label{lem: time-independent map: tree contraction}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_14802

open Finset Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

/-! ### 1. Positive-Transfer Open Domains and Tangent Differentials `Df` and `DF` -/

section Differentials

variable {S : Type*} [Fintype S]

/-- Open cone `{v : S → ℝ | ∀ i, 0 < (Qv)_i}` on which `homRecursion Q d` is smooth. -/
def posTransferSet (Q : S → S → ℝ) : Set (S → ℝ) := {v : S → ℝ | ∀ i, 0 < transferLinear Q v i}
theorem posTransferSet_def (Q : S → S → ℝ) :
    posTransferSet Q = {v : S → ℝ | ∀ i, 0 < transferLinear Q v i} := rfl
@[simp, grind =] theorem mem_posTransferSet_iff {Q : S → S → ℝ} {v : S → ℝ} :
    v ∈ posTransferSet Q ↔ ∀ i, 0 < transferLinear Q v i := Iff.rfl

/-- Product open cone `{z : Fin d → S → ℝ | ∀ r, z r ∈ posTransferSet Q}` on which
`inhomRecursion Q` is smooth. -/
def posTransferTupleSet (Q : S → S → ℝ) (d : ℕ) : Set (Fin d → S → ℝ) :=
  {z : Fin d → S → ℝ | ∀ r, z r ∈ posTransferSet Q}
theorem posTransferTupleSet_def (Q : S → S → ℝ) (d : ℕ) :
    posTransferTupleSet Q d = {z : Fin d → S → ℝ | ∀ r, z r ∈ posTransferSet Q} := rfl
@[simp, grind =] theorem mem_posTransferTupleSet_iff {Q : S → S → ℝ} {d : ℕ}
    {z : Fin d → S → ℝ} : z ∈ posTransferTupleSet Q d ↔ ∀ r, z r ∈ posTransferSet Q := Iff.rfl

/-- Continuous linear functional evaluating coordinate `i` of `transferLinear Q`. -/
def transferCoordCLM (Q : S → S → ℝ) (i : S) : (S → ℝ) →L[ℝ] ℝ :=
  ∑ j : S, Q i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) j
@[simp, grind =] theorem transferCoordCLM_apply (Q : S → S → ℝ) (i : S) (v : S → ℝ) :
    transferCoordCLM Q i v = transferLinear Q v i := by
  simp [transferCoordCLM, transferLinear_apply]

/-- `posTransferSet Q` is an open subset of `S → ℝ`. -/
theorem isOpen_posTransferSet (Q : S → S → ℝ) : IsOpen (posTransferSet Q) := by
  have heq : posTransferSet Q = ⋂ i : S, {v : S → ℝ | 0 < transferCoordCLM Q i v} := by
    ext v; simp [posTransferSet]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (transferCoordCLM Q i).continuous

/-- `posTransferTupleSet Q d` is an open subset of `Fin d → S → ℝ`. -/
theorem isOpen_posTransferTupleSet (Q : S → S → ℝ) (d : ℕ) :
    IsOpen (posTransferTupleSet Q d) := by
  have heq : posTransferTupleSet Q d =
      ⋂ r : Fin d, (fun z : Fin d → S → ℝ ↦ z r) ⁻¹' posTransferSet Q := by
    ext z; simp [posTransferTupleSet]
  rw [heq]
  exact isOpen_iInter_of_finite fun r ↦ (isOpen_posTransferSet Q).preimage (continuous_apply r)

/-- When `Q` has strictly positive entries, `simplex S` is contained in `posTransferSet Q`. -/
theorem simplex_subset_posTransferSet {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b) :
    simplex S ⊆ posTransferSet Q := fun _ hv i ↦ transferLinear_pos hQ hv i

/-- Any map `F : E → S → ℝ` whose coordinate sum takes values in `{0, 1}` has Fréchet derivative
mapping into `simplexTangent S` at every point. -/
theorem fderiv_mem_simplexTangent_of_sum_zero_or_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → S → ℝ)
    (hsum : ∀ x, (∑ i, F x i) = 0 ∨ (∑ i, F x i) = 1) (x u : E) :
    fderiv ℝ F x u ∈ simplexTangent S := by
  rw [mem_simplexTangent_iff]
  by_cases hdiff : DifferentiableAt ℝ F x
  · let sumCLM : (S → ℝ) →L[ℝ] ℝ :=
      ∑ i : S, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) i
    let g : E → ℝ := fun y ↦ ∑ i, F y i
    have hg : HasFDerivAt g (sumCLM.comp (fderiv ℝ F x)) x := by
      refine (sumCLM.hasFDerivAt.comp x hdiff.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [sumCLM, g]
    have hzero_fn : ∀ y, g y * g y - g y = 0 := fun y ↦ by
      rcases hsum y with h0 | h1
      · change (∑ i, F y i) * (∑ i, F y i) - ∑ i, F y i = 0; rw [h0]; ring
      · change (∑ i, F y i) * (∑ i, F y i) - ∑ i, F y i = 0; rw [h1]; ring
    have hmul : HasFDerivAt (fun y ↦ g y * g y - g y)
        ((g x • sumCLM.comp (fderiv ℝ F x) + g x • sumCLM.comp (fderiv ℝ F x)) -
          sumCLM.comp (fderiv ℝ F x)) x := (hg.mul hg).sub hg
    have hconst : HasFDerivAt (fun y ↦ g y * g y - g y) (0 : E →L[ℝ] ℝ) x := by
      simpa [funext hzero_fn] using hasFDerivAt_const (0 : ℝ) x
    have heq := DFunLike.congr_fun (hmul.unique hconst) u
    simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_zero, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul] at heq
    have hval : sumCLM (fderiv ℝ F x u) = ∑ i, fderiv ℝ F x u i := by simp [sumCLM]
    rw [hval] at heq
    rcases hsum x with h0 | h1
    · rw [show g x = 0 from h0] at heq; linarith
    · rw [show g x = 1 from h1] at heq; linarith
  · simp [fderiv_zero_of_not_differentiableAt hdiff]

private theorem sum_div_sum_zero_or_one (a : S → ℝ) :
    (∑ i, a i / ∑ k, a k) = 0 ∨ (∑ i, a i / ∑ k, a k) = 1 := by
  rw [← sum_div]
  by_cases h : ∑ k, a k = 0
  · left; simp [h]
  · right; exact div_self h

/-- The Fréchet derivative of `homRecursion Q d` maps every vector into `simplexTangent S`. -/
theorem fderiv_homRecursion_mem_simplexTangent (Q : S → S → ℝ) (d : ℕ) (v u : S → ℝ) :
    fderiv ℝ (homRecursion Q d) v u ∈ simplexTangent S :=
  fderiv_mem_simplexTangent_of_sum_zero_or_one (homRecursion Q d)
    (fun x ↦ sum_div_sum_zero_or_one fun i ↦ (transferLinear Q x i) ^ d) v u

/-- The Fréchet derivative of `inhomRecursion Q` maps every tuple vector into `simplexTangent S`. -/
theorem fderiv_inhomRecursion_mem_simplexTangent (Q : S → S → ℝ) {d : ℕ}
    (z w : Fin d → S → ℝ) :
    fderiv ℝ (inhomRecursion Q) z w ∈ simplexTangent S :=
  fderiv_mem_simplexTangent_of_sum_zero_or_one (inhomRecursion Q)
    (fun x ↦ sum_div_sum_zero_or_one fun i ↦ ∏ r : Fin d, transferLinear Q (x r) i) z w

/-- Tangent differential `Df(v) : simplexTangent S →L[ℝ] simplexTangent S` of `homRecursion Q d`. -/
noncomputable def homRecursionDiff (Q : S → S → ℝ) (d : ℕ) (v : S → ℝ) :
    simplexTangent S →L[ℝ] simplexTangent S :=
  ((fderiv ℝ (homRecursion Q d) v).domRestrict (simplexTangent S)).codRestrict
    (simplexTangent S) fun h ↦ fderiv_homRecursion_mem_simplexTangent Q d v h.1
theorem homRecursionDiff_def (Q : S → S → ℝ) (d : ℕ) (v : S → ℝ) (h : simplexTangent S) :
    (homRecursionDiff Q d v h).1 = fderiv ℝ (homRecursion Q d) v h.1 := rfl
@[simp, grind =] theorem coe_homRecursionDiff_apply (Q : S → S → ℝ) (d : ℕ) (v : S → ℝ)
    (h : simplexTangent S) :
    (homRecursionDiff Q d v h : S → ℝ) = fderiv ℝ (homRecursion Q d) v h.1 := rfl

/-- Tangent differential `DF(z) : (Fin d → simplexTangent S) →L[ℝ] simplexTangent S` of
`inhomRecursion Q`. -/
noncomputable def inhomRecursionDiff (Q : S → S → ℝ) {d : ℕ} (z : Fin d → S → ℝ) :
    (Fin d → simplexTangent S) →L[ℝ] simplexTangent S :=
  let emb : (Fin d → simplexTangent S) →L[ℝ] (Fin d → S → ℝ) :=
    ContinuousLinearMap.pi fun r ↦
      (simplexTangent S).subtypeL.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ simplexTangent S) r)
  ((fderiv ℝ (inhomRecursion Q) z).comp emb).codRestrict
    (simplexTangent S) fun w ↦ fderiv_inhomRecursion_mem_simplexTangent Q z (emb w)
theorem inhomRecursionDiff_def (Q : S → S → ℝ) {d : ℕ} (z : Fin d → S → ℝ)
    (w : Fin d → simplexTangent S) :
    (inhomRecursionDiff Q z w).1 = fderiv ℝ (inhomRecursion Q) z (fun r ↦ (w r).1) := rfl
@[simp, grind =] theorem coe_inhomRecursionDiff_apply (Q : S → S → ℝ) {d : ℕ} (z : Fin d → S → ℝ)
    (w : Fin d → simplexTangent S) :
    (inhomRecursionDiff Q z w : S → ℝ) = fderiv ℝ (inhomRecursion Q) z (fun r ↦ (w r).1) := rfl

/-- On `posTransferSet Q`, `homRecursion Q d` sums to `1` when `S` is nonempty. -/
theorem sum_homRecursion_eq_one_of_mem_posTransferSet [Nonempty S] {Q : S → S → ℝ} (d : ℕ)
    {v : S → ℝ} (hv : v ∈ posTransferSet Q) : ∑ i, homRecursion Q d v i = 1 := by
  have hden : 0 < ∑ k, (transferLinear Q v k) ^ d :=
    sum_pos (fun k _ ↦ pow_pos (hv k) d) univ_nonempty
  simp_rw [homRecursion_apply, ← sum_div]; exact div_self hden.ne'

/-- On `posTransferTupleSet Q d`, `inhomRecursion Q` sums to `1` when `S` is nonempty. -/
theorem sum_inhomRecursion_eq_one_of_mem_posTransferTupleSet [Nonempty S] {Q : S → S → ℝ}
    {d : ℕ} {z : Fin d → S → ℝ} (hz : z ∈ posTransferTupleSet Q d) :
    ∑ i, inhomRecursion Q z i = 1 := by
  have hden : 0 < ∑ k, ∏ r : Fin d, transferLinear Q (z r) k :=
    sum_pos (fun k _ ↦ prod_pos fun r _ ↦ hz r k) univ_nonempty
  simp_rw [inhomRecursion_apply, ← sum_div]; exact div_self hden.ne'

/-- `homRecursion Q d` is `C^∞` on `posTransferSet Q` when `S` is nonempty. -/
theorem contDiffOn_homRecursion [Nonempty S] (Q : S → S → ℝ) (d : ℕ) :
    ContDiffOn ℝ ⊤ (homRecursion Q d) (posTransferSet Q) := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  have hlin : ∀ k, ContDiffOn ℝ ⊤ (fun v : S → ℝ ↦ transferLinear Q v k) (posTransferSet Q) :=
    fun k ↦ (transferCoordCLM Q k).contDiff.contDiffOn.congr
      fun v _ ↦ (transferCoordCLM_apply Q k v).symm
  refine ((hlin i).pow d).fun_div (ContDiffOn.sum fun k _ ↦ (hlin k).pow d) fun v hv ↦ ?_
  exact (sum_pos (fun k _ ↦ pow_pos (hv k) d) univ_nonempty).ne'

/-- `inhomRecursion Q` is `C^∞` on `posTransferTupleSet Q d` when `S` is nonempty. -/
theorem contDiffOn_inhomRecursion [Nonempty S] (Q : S → S → ℝ) (d : ℕ) :
    ContDiffOn ℝ ⊤ (inhomRecursion Q (d := d)) (posTransferTupleSet Q d) := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  have hlin : ∀ (r : Fin d) (k : S),
      ContDiffOn ℝ ⊤ (fun z : Fin d → S → ℝ ↦ transferLinear Q (z r) k)
        (posTransferTupleSet Q d) := fun r k ↦
    (((transferCoordCLM Q k).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ S → ℝ) r)).contDiff.contDiffOn).congr
      fun z _ ↦ (transferCoordCLM_apply Q k (z r)).symm
  have hprod : ∀ k : S,
      ContDiffOn ℝ ⊤ (fun z : Fin d → S → ℝ ↦ ∏ r : Fin d, transferLinear Q (z r) k)
        (posTransferTupleSet Q d) := fun k ↦ contDiffOn_prod fun r _ ↦ hlin r k
  refine (hprod i).fun_div (ContDiffOn.sum fun k _ ↦ hprod k) fun z hz ↦ ?_
  exact (sum_pos (fun k _ ↦ prod_pos fun r _ ↦ hz r k) univ_nonempty).ne'

/-- Differentiability of `inhomRecursion Q` at every `z ∈ posTransferTupleSet Q d`. -/
theorem differentiableAt_inhomRecursion [Nonempty S] {Q : S → S → ℝ} {d : ℕ}
    {z : Fin d → S → ℝ} (hz : z ∈ posTransferTupleSet Q d) :
    DifferentiableAt ℝ (inhomRecursion Q) z :=
  ((contDiffOn_inhomRecursion Q d).contDiffAt
    ((isOpen_posTransferTupleSet Q d).mem_nhds hz)).differentiableAt (by simp)

/-- Quotient rule for real-valued `HasFDerivAt` on a normed space. -/
theorem hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x := by
    refine ((hasFDerivAt_inv hgx).comp x hg).congr_fderiv ?_
    ext u; simp [ContinuousLinearMap.toSpanSingleton_apply]; ring
  have hfun : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := by ext y; exact div_eq_mul_inv _ _
  rw [hfun]
  refine (hf.mul hinv).congr_fderiv ?_
  ext u
  simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  ring

/-- Explicit Fréchet derivative of `homRecursion Q d` at any `v ∈ posTransferSet Q`. -/
theorem hasFDerivAt_homRecursion [Nonempty S] {Q : S → S → ℝ} (d : ℕ) {v : S → ℝ}
    (hv : v ∈ posTransferSet Q) :
    HasFDerivAt (homRecursion Q d)
      (ContinuousLinearMap.pi fun i ↦
        let Z := ∑ k : S, (transferLinear Q v k) ^ d
        let num' : S → (S → ℝ) →L[ℝ] ℝ := fun k ↦
          ((d : ℝ) * (transferLinear Q v k) ^ (d - 1)) • transferCoordCLM Q k
        Z⁻¹ • num' i - ((transferLinear Q v i) ^ d / Z ^ 2) • ∑ k : S, num' k) v := by
  rw [hasFDerivAt_pi]; intro i
  have hlin : ∀ k, HasFDerivAt (fun x : S → ℝ ↦ transferLinear Q x k) (transferCoordCLM Q k) v :=
    fun k ↦ (transferCoordCLM Q k).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (transferCoordCLM_apply Q k x).symm)
  have hpow : ∀ k, HasFDerivAt (fun x : S → ℝ ↦ (transferLinear Q x k) ^ d)
      (((d : ℝ) * (transferLinear Q v k) ^ (d - 1)) • transferCoordCLM Q k) v := fun k ↦ by
    simpa [nsmul_eq_mul] using (hlin k).pow d
  have hsum : HasFDerivAt (fun x : S → ℝ ↦ ∑ k : S, (transferLinear Q x k) ^ d)
      (∑ k : S, ((d : ℝ) * (transferLinear Q v k) ^ (d - 1)) • transferCoordCLM Q k) v :=
    (HasFDerivAt.sum fun k (_ : k ∈ (univ : Finset S)) ↦ hpow k).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_apply])
  exact hasFDerivAt_div_real (hpow i) hsum
    (sum_pos (fun k _ ↦ pow_pos (hv k) d) univ_nonempty).ne'

/-- Explicit coordinate formula for `homRecursionDiff Q d l` at a fixed point
`homRecursion Q d l = l` in `simplex S` under positive `Q`. -/
theorem homRecursionDiff_apply_of_fixedPoint {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b) (d : ℕ)
    {l : S → ℝ} (hl : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (h : simplexTangent S) (i : S) :
    (homRecursionDiff Q d l h).1 i =
      (d : ℝ) * ((l i / transferLinear Q l i) * transferLinear Q h.1 i -
        l i * ∑ k, (l k / transferLinear Q l k) * transferLinear Q h.1 k) := by
  have : Nonempty S := nonempty_of_mem_simplex hl
  have hpos : l ∈ posTransferSet Q := simplex_subset_posTransferSet hQ hl
  rw [homRecursionDiff_def, (hasFDerivAt_homRecursion d hpos).fderiv]
  cases d with
  | zero => simp
  | succ m =>
    set Z : ℝ := ∑ k : S, (transferLinear Q l k) ^ (m + 1)
    have hZ : Z ≠ 0 := (sum_transferLinear_pow_pos hQ (m + 1) hl).ne'
    have hl_eq : ∀ k : S, (transferLinear Q l k) ^ m / Z = l k / transferLinear Q l k := fun k ↦ by
      have hk_pos : (transferLinear Q l k) ≠ 0 := (hpos k).ne'
      have hfp_k : (transferLinear Q l k) ^ (m + 1) / Z = l k := by
        simpa [homRecursion_apply, Z] using congr_fun hl_fp k
      rw [← hfp_k, pow_succ]; field_simp [hk_pos, hZ]
    have hli : (transferLinear Q l i) ^ (m + 1) / Z ^ 2 = l i / Z := by
      have hfp_i : (transferLinear Q l i) ^ (m + 1) / Z = l i := by
        simpa [homRecursion_apply, Z] using congr_fun hl_fp i
      rw [sq, ← div_div, hfp_i]
    simp only [ContinuousLinearMap.pi_apply, FunLike.coe_sub, FunLike.coe_smul, sum_apply,
      Pi.sub_apply, Pi.smul_apply, transferCoordCLM_apply, Nat.add_sub_cancel, smul_eq_mul]
    rw [hli]
    have hsum_pull : l i / Z * ∑ k, ↑(m + 1) * transferLinear Q l k ^ m * transferLinear Q h.1 k =
        ↑(m + 1) * (l i * ∑ k, (transferLinear Q l k ^ m / Z) * transferLinear Q h.1 k) := by
      rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun k _ ↦ by ring
    rw [hsum_pull]; simp_rw [← hl_eq]; ring

/-- Permutation invariance `DF(l, …, l)(w ∘ σ) = DF(l, …, l)(w)` at a diagonal point. -/
theorem inhomRecursionDiff_const_comp_perm [Nonempty S] {Q : S → S → ℝ} {d : ℕ}
    {l : S → ℝ} (hl : l ∈ posTransferSet Q) (w : Fin d → simplexTangent S)
    (σ : Equiv.Perm (Fin d)) :
    inhomRecursionDiff Q (fun _ : Fin d ↦ l) (fun r ↦ w (σ r)) =
      inhomRecursionDiff Q (fun _ : Fin d ↦ l) w := by
  ext i
  let permCLM : (Fin d → S → ℝ) →L[ℝ] (Fin d → S → ℝ) :=
    ContinuousLinearMap.pi fun r ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ S → ℝ) (σ r)
  have hdiag : (fun _ : Fin d ↦ l) ∈ posTransferTupleSet Q d := fun _ ↦ hl
  have hcomp_eq : (inhomRecursion Q ∘ permCLM) = inhomRecursion Q := by
    ext z j; exact congr_fun (inhomRecursion_comp_perm Q z σ) j
  have hfderiv : fderiv ℝ (inhomRecursion Q ∘ permCLM) (fun _ : Fin d ↦ l) =
      (fderiv ℝ (inhomRecursion Q) (fun _ : Fin d ↦ l)).comp permCLM := by
    have hfc := fderiv_comp (fun _ : Fin d ↦ l) (differentiableAt_inhomRecursion hdiag)
      permCLM.differentiableAt
    rwa [permCLM.fderiv] at hfc
  rw [hcomp_eq] at hfderiv
  exact (congr_fun (DFunLike.congr_fun hfderiv (fun r ↦ (w r).1)) i).symm

/-- Diagonal differential identity `DF(l, …, l)(u, …, u) = Df(l) u` for `l ∈ posTransferSet Q`. -/
theorem inhomRecursionDiff_const_diag [Nonempty S] {Q : S → S → ℝ} (d : ℕ)
    {l : S → ℝ} (hl : l ∈ posTransferSet Q) (u : simplexTangent S) :
    inhomRecursionDiff Q (fun _ : Fin d ↦ l) (fun _ : Fin d ↦ u) = homRecursionDiff Q d l u := by
  ext i
  let diagCLM : (S → ℝ) →L[ℝ] (Fin d → S → ℝ) :=
    ContinuousLinearMap.pi fun _ : Fin d ↦ ContinuousLinearMap.id ℝ (S → ℝ)
  have hdiag : (fun _ : Fin d ↦ l) ∈ posTransferTupleSet Q d := fun _ ↦ hl
  have hcomp_eq : (inhomRecursion Q ∘ diagCLM) = homRecursion Q d := by
    ext v j; exact congr_fun (inhomRecursion_const Q d v) j
  have hfderiv : fderiv ℝ (inhomRecursion Q ∘ diagCLM) l =
      (fderiv ℝ (inhomRecursion Q) (fun _ : Fin d ↦ l)).comp diagCLM := by
    have hfc := fderiv_comp l (differentiableAt_inhomRecursion hdiag) diagCLM.differentiableAt
    rwa [diagCLM.fderiv] at hfc
  rw [hcomp_eq] at hfderiv
  exact (congr_fun (DFunLike.congr_fun hfderiv u.1) i).symm

/-- Partial-derivative and diagonal decomposition
`DF(l, …, l)(w) = (1 / d) • Df(l) (∑ r, w r)` for `1 ≤ d` and `l ∈ posTransferSet Q`. -/
theorem inhomRecursionDiff_const [Nonempty S] {Q : S → S → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {l : S → ℝ} (hl : l ∈ posTransferSet Q) (w : Fin d → simplexTangent S) :
    inhomRecursionDiff Q (fun _ : Fin d ↦ l) w =
      (1 / (d : ℝ)) • homRecursionDiff Q d l (∑ r : Fin d, w r) := by
  classical
  let r₀ : Fin d := ⟨0, hd⟩
  have hsingle_eq : ∀ (r : Fin d) (u : simplexTangent S),
      inhomRecursionDiff Q (fun _ : Fin d ↦ l) (Pi.single r u) =
        inhomRecursionDiff Q (fun _ : Fin d ↦ l) (Pi.single r₀ u) := fun r u ↦ by
    have hperm := (inhomRecursionDiff_const_comp_perm hl (Pi.single r u) (Equiv.swap r r₀)).symm
    have hswap : (fun s : Fin d ↦ (Pi.single r u : Fin d → simplexTangent S) (Equiv.swap r r₀ s)) =
        Pi.single r₀ u := by
      ext s
      by_cases hs : s = r₀
      · subst hs; simp
      · have hne : Equiv.swap r r₀ s ≠ r := fun hcon ↦
          hs (by simpa [Equiv.swap_apply_left] using
            (Equiv.swap_apply_eq_iff (x := r) (y := r₀) (z := s)).mp hcon)
        simp [hs, hne]
    rwa [hswap] at hperm
  have hpart : ∀ (r : Fin d) (u : simplexTangent S),
      inhomRecursionDiff Q (fun _ : Fin d ↦ l) (Pi.single r u) =
        (1 / (d : ℝ)) • homRecursionDiff Q d l u := fun r u ↦ by
    have hconst_sum : (fun _ : Fin d ↦ u) = ∑ s : Fin d, Pi.single s u := by
      ext s; simp [Pi.single_apply]
    have hdiag := inhomRecursionDiff_const_diag d hl u
    rw [hconst_sum, map_sum] at hdiag
    simp_rw [hsingle_eq _ u] at hdiag
    rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ] at hdiag
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsingle_eq r u, ← hdiag, smul_smul, one_div_mul_cancel hd_ne, one_smul]
  have hw_sum : w = ∑ r : Fin d, Pi.single r (w r) := by ext r; simp [Pi.single_apply]
  conv_lhs => rw [hw_sum]
  rw [map_sum]; simp_rw [hpart]; rw [← Finset.smul_sum, map_sum]

end Differentials

/-! ### 2. Spectral Radius, `f`-Stability, and Finite-Dimensional Lyapunov Norms -/

section SpectralRadius

variable {S : Type*} [Fintype S]

/-- Real Gelfand spectral radius `λ = r(Df(l)_ℂ)` of the complexified tangent differential. -/
noncomputable def homSpectralRadius (Q : S → S → ℝ) (d : ℕ) (l : S → ℝ) : ℝ :=
  gelfandRadius (homRecursionDiff Q d l).complexify
theorem homSpectralRadius_def (Q : S → S → ℝ) (d : ℕ) (l : S → ℝ) :
    homSpectralRadius Q d l = gelfandRadius (homRecursionDiff Q d l).complexify := rfl
theorem homSpectralRadius_nonneg (Q : S → S → ℝ) (d : ℕ) (l : S → ℝ) :
    0 ≤ homSpectralRadius Q d l := gelfandRadius_nonneg _

/-- `f`-stability predicate `homSpectralRadius Q d l < 1`. -/
def IsFStable (Q : S → S → ℝ) (d : ℕ) (l : S → ℝ) : Prop := homSpectralRadius Q d l < 1
theorem isFStable_def (Q : S → S → ℝ) (d : ℕ) (l : S → ℝ) :
    IsFStable Q d l ↔ homSpectralRadius Q d l < 1 := Iff.rfl
@[simp, grind =] theorem isFStable_iff {Q : S → S → ℝ} {d : ℕ} {l : S → ℝ} :
    IsFStable Q d l ↔ homSpectralRadius Q d l < 1 := Iff.rfl

/-- Spectral radius of `(Df(l))_ℂ` equals `ENNReal.ofReal (homSpectralRadius Q d l)`. -/
theorem spectralRadius_complexify_homRecursionDiff (Q : S → S → ℝ) (d : ℕ) (l : S → ℝ) :
    spectralRadius ℂ (homRecursionDiff Q d l).complexify =
      ENNReal.ofReal (homSpectralRadius Q d l) :=
  spectrum.spectralRadius_eq_gelfandRadius (homRecursionDiff Q d l).complexify
private theorem nontrivial_simplexTangent [Nontrivial S] : Nontrivial (simplexTangent S) := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne S
  refine ⟨⟨Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ), by simp [sum_sub_distrib]⟩, 0, fun h ↦ ?_⟩
  have hi := congr_fun (congrArg Subtype.val h) i; simp [hij] at hi
private theorem subsingleton_simplexTangent (hS : ¬ Nontrivial S) :
    Subsingleton (simplexTangent S) := by
  rw [not_nontrivial_iff_subsingleton] at hS
  refine ⟨fun u v ↦ Subtype.ext (funext fun i ↦ ?_)⟩
  have hu := u.2; have hv := v.2
  rw [mem_simplexTangent_iff, Fintype.sum_subsingleton _ i] at hu hv; linarith
private theorem complexify_zero_tangent :
    (0 : simplexTangent S →L[ℝ] simplexTangent S).complexify = 0 :=
  (((0 : simplexTangent S →L[ℝ] simplexTangent S).eq_complexify_iff 0).mpr fun _ ↦ by simp).symm

/-- Spectral characterization of `IsFStable`: every `μ ∈ spectrum ℂ (Df(l))_ℂ` has `‖μ‖ < 1`. -/
theorem isFStable_iff_forall_spectrum_norm_lt_one (Q : S → S → ℝ) (d : ℕ) (l : S → ℝ) :
    IsFStable Q d l ↔ ∀ μ ∈ spectrum ℂ (homRecursionDiff Q d l).complexify, ‖μ‖ < 1 := by
  set A := (homRecursionDiff Q d l).complexify
  refine ⟨fun hstab μ hμ ↦ ?_, fun hall ↦ ?_⟩
  · have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k _ ↦ (‖k‖₊ : ℝ≥0∞)) μ hμ
    rw [spectralRadius_complexify_homRecursionDiff] at hle
    exact_mod_cast hle.trans_lt (ENNReal.ofReal_lt_one.mpr hstab)
  · by_cases hS : Nontrivial S
    · have ht : Nontrivial (simplexTangent S) := nontrivial_simplexTangent
      obtain ⟨u, hu⟩ := exists_ne (0 : simplexTangent S)
      have hcx : Nontrivial (TauCeti.Complexification (simplexTangent S)) :=
        ⟨TauCeti.Complexification.ofReal u, 0, fun h ↦
          hu (by simpa using congrArg TauCeti.Complexification.re h)⟩
      have halg : Nontrivial (TauCeti.Complexification (simplexTangent S) →L[ℂ]
          TauCeti.Complexification (simplexTangent S)) :=
        nontrivial_of_ne 1 0 fun h10 ↦ by
          obtain ⟨z, hz⟩ := exists_ne (0 : TauCeti.Complexification (simplexTangent S))
          exact hz (by simpa using DFunLike.congr_fun h10 z)
      have hlt : spectralRadius ℂ A < (1 : ℝ≥0) :=
        spectrum.spectralRadius_lt_of_forall_lt A fun μ hμ ↦ by exact_mod_cast hall μ hμ
      rw [spectralRadius_complexify_homRecursionDiff] at hlt
      exact ENNReal.ofReal_lt_one.mp (by simpa using hlt)
    · have hsub : Subsingleton (simplexTangent S) := subsingleton_simplexTangent hS
      rw [IsFStable, homSpectralRadius, Subsingleton.elim (homRecursionDiff Q d l) 0,
        complexify_zero_tangent, gelfandRadius_zero]
      exact zero_lt_one

/-- Abstract finite-dimensional Rota–Strang equivalence: `IsFStable Q d l` holds if and only if
`simplexTangent S` admits a norm `N` under which `homRecursionDiff Q d l` contracts by `γ < 1`. -/
theorem isFStable_iff_exists_lyapunov_norm (Q : S → S → ℝ) (d : ℕ) (l : S → ℝ) :
    IsFStable Q d l ↔
      ∃ N : simplexTangent S → ℝ, (∀ h, 0 ≤ N h) ∧ (∀ h, N h = 0 ↔ h = 0) ∧
        (∀ (c : ℝ) h, N (c • h) = |c| * N h) ∧ (∀ u v, N (u + v) ≤ N u + N v) ∧
        ∃ γ < 1, ∀ h, N (homRecursionDiff Q d l h) ≤ γ * N h := by
  set T := homRecursionDiff Q d l
  constructor
  · intro hstab
    set lam := homSpectralRadius Q d l
    have hlam0 : 0 ≤ lam := homSpectralRadius_nonneg Q d l
    let γ : ℝ := (lam + 1) / 2
    let r : ℝ := (lam + γ) / 2
    have hγ_pos : 0 < γ := by positivity
    have hγ_lt : γ < 1 := by dsimp [γ]; linarith [isFStable_iff.mp hstab]
    have hlam_lt_r : gelfandRadius T.complexify < r := by
      dsimp [r, γ, lam]; linarith [isFStable_iff.mp hstab, homSpectralRadius_def Q d l]
    obtain ⟨C, _, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T.complexify hlam_lt_r
    have hratio0 : 0 ≤ r / γ := div_nonneg (by dsimp [r]; positivity) hγ_pos.le
    have hratio1 : r / γ < 1 :=
      (div_lt_one hγ_pos).mpr (by dsimp [r, γ]; linarith [isFStable_iff.mp hstab])
    have htend : Tendsto (fun m : ℕ ↦ C * (r / γ) ^ (m + 1)) atTop (𝓝 0) := by
      simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hratio0 hratio1).comp
        (tendsto_add_atTop_nat 1)).const_mul C
    obtain ⟨M, hM⟩ := (htend.eventually (ge_mem_nhds zero_lt_one)).exists
    have hTM : ‖T ^ (M + 1)‖ ≤ γ ^ (M + 1) := by
      have hp := hpow (M + 1)
      rw [← T.complexify_pow, ContinuousLinearMap.norm_complexify] at hp
      have hdiv : C * r ^ (M + 1) / γ ^ (M + 1) ≤ 1 := by simpa [mul_div_assoc, div_pow] using hM
      exact hp.trans ((div_le_one (pow_pos hγ_pos (M + 1))).mp hdiv)
    refine ⟨fun h ↦ ∑ k ∈ range (M + 1), (γ⁻¹) ^ k * ‖(T ^ k) h‖,
      fun h ↦ sum_nonneg fun k _ ↦
        mul_nonneg (pow_nonneg (inv_nonneg.mpr hγ_pos.le) k) (norm_nonneg _),
      fun h ↦ ⟨fun h0 ↦ norm_le_zero_iff.mp ((by
        simpa using single_le_sum (f := fun k ↦ (γ⁻¹) ^ k * ‖(T ^ k) h‖)
          (fun k _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hγ_pos.le) k) (norm_nonneg _))
          (mem_range.mpr (Nat.zero_lt_succ M)) : ‖h‖ ≤ _).trans_eq h0), fun hh ↦ by simp [hh]⟩,
      fun c h ↦ by
        rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by
          rw [map_smul, norm_smul, Real.norm_eq_abs]; ring,
      fun u v ↦ by
        rw [← sum_add_distrib]; refine sum_le_sum fun k _ ↦ ?_; rw [← mul_add, map_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (inv_nonneg.mpr hγ_pos.le) k),
      γ, hγ_lt, fun h ↦ ?_⟩
    have hstep : ∀ k : ℕ, (T ^ k) (T h) = (T ^ (k + 1)) h := fun k ↦ by rw [pow_succ]; rfl
    simp_rw [hstep]
    rw [sum_range_succ, sum_range_succ' _ M, mul_add, pow_zero, one_mul, pow_zero,
      one_apply_eq_self, mul_sum]
    have hmid : ∑ k ∈ range M, γ * ((γ⁻¹) ^ (k + 1) * ‖(T ^ (k + 1)) h‖) =
        ∑ k ∈ range M, (γ⁻¹) ^ k * ‖(T ^ (k + 1)) h‖ :=
      sum_congr rfl fun k _ ↦ by
        rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hγ_pos.ne', one_mul]
    rw [hmid]
    refine add_le_add le_rfl ?_
    have hinv : (γ⁻¹) ^ M * γ ^ M = 1 := by rw [← mul_pow, inv_mul_cancel₀ hγ_pos.ne', one_pow]
    exact (mul_le_mul_of_nonneg_left (((T ^ (M + 1)).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right hTM (norm_nonneg h)))
      (pow_nonneg (inv_nonneg.mpr hγ_pos.le) M)).trans_eq
      (by rw [pow_succ', show (γ⁻¹) ^ M * (γ * γ ^ M * ‖h‖) =
        γ * ((γ⁻¹) ^ M * γ ^ M) * ‖h‖ by ring, hinv, mul_one])
  · rintro ⟨N, hN0, hNzero, hNsmul, hNadd, γ, hγ_lt, hNcontr⟩
    by_cases hS : Nontrivial S
    · have ht : Nontrivial (simplexTangent S) := nontrivial_simplexTangent
      let γ' : ℝ := max γ 0
      have hγ'0 : 0 ≤ γ' := le_max_right _ _
      have hγ'1 : γ' < 1 := max_lt hγ_lt zero_lt_one
      have hpowN : ∀ (n : ℕ) (h : simplexTangent S), N ((T ^ n) h) ≤ γ' ^ n * N h := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          intro h; have hmul_step : (T ^ (n + 1)) h = T ((T ^ n) h) := by rw [pow_succ']; rfl
          rw [hmul_step]
          exact ((hNcontr _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hN0 _))).trans
            ((mul_le_mul_of_nonneg_left (ih h) hγ'0).trans_eq (by rw [← mul_assoc, ← pow_succ']))
      let b := Module.finBasis ℝ (simplexTangent S)
      let coordCLM := fun i ↦ (b.coord i).toContinuousLinearMap
      let C₂ : ℝ := ∑ i, ‖coordCLM i‖ * N (b i)
      have hC₂_nonneg : 0 ≤ C₂ := sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (hN0 _)
      have hN_upper : ∀ u : simplexTangent S, N u ≤ C₂ * ‖u‖ := fun u ↦ by
        have hsum_N : ∀ s : Finset (Fin (Module.finrank ℝ (simplexTangent S))),
            N (∑ i ∈ s, b.repr u i • b i) ≤ ∑ i ∈ s, |b.repr u i| * N (b i) := by
          classical intro s; induction s using Finset.induction_on with
          | empty => simp [(hNzero 0).mpr rfl]
          | @insert a s ha ih =>
            rw [sum_insert ha, sum_insert ha]
            exact (hNadd _ _).trans ((hNsmul _ _) ▸ add_le_add le_rfl ih)
        have hrepr : N u = N (∑ i, b.repr u i • b i) := by conv_lhs => rw [← b.sum_repr u]
        exact (hrepr.trans_le ((hsum_N univ).trans (sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right
            (by simpa [coordCLM, Module.Basis.coord_apply] using (coordCLM i).le_opNorm u)
            (hN0 _)))).trans_eq (by dsimp [C₂]; rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring)
      have hN_cont : Continuous N := Metric.continuous_iff.mpr fun x ε hε ↦
        ⟨ε / (C₂ + 1), div_pos hε (by linarith), fun y hy ↦ by
          have h1 : N y - N x ≤ N (y - x) := by
            have := hNadd (y - x) x; rw [sub_add_cancel] at this; linarith
          have h2 : N x - N y ≤ N (y - x) := by
            have := hNadd (x - y) y; rw [sub_add_cancel] at this
            have hneg : N (x - y) = N (y - x) := by
              rw [show x - y = (-1 : ℝ) • (y - x) by ext; simp, hNsmul]; simp
            linarith
          have habs := ((abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (hN_upper (y - x))).trans
            (mul_le_mul_of_nonneg_right (show C₂ ≤ C₂ + 1 by linarith) (norm_nonneg _))
          rw [Real.dist_eq]; rw [dist_eq_norm] at hy
          exact (habs.trans_lt (mul_lt_mul_of_pos_left hy (by linarith))).trans_eq
            (mul_div_cancel₀ ε (by linarith))⟩
      obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : simplexTangent S)
      have hv₀_norm : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
      have hsphere_ne : (Metric.sphere (0 : simplexTangent S) 1).Nonempty :=
        ⟨‖v₀‖⁻¹ • v₀, by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv₀_norm), inv_mul_cancel₀ hv₀_norm.ne']⟩
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
        (isCompact_sphere (0 : simplexTangent S) 1).exists_isMinOn hsphere_ne hN_cont.continuousOn
      have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
        have h1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
        simp [h0] at h1
      have hc₁_pos : 0 < N u₀ := lt_of_le_of_ne (hN0 u₀) fun h ↦ hu₀_ne ((hNzero u₀).mp h.symm)
      have hN_lower : ∀ u : simplexTangent S, N u₀ * ‖u‖ ≤ N u := fun u ↦ by
        by_cases hu0 : u = 0
        · simp [hu0, (hNzero 0).mpr rfl]
        · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
          have hmin : N u₀ ≤ N (‖u‖⁻¹ • u) := hu₀_min (by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])
          rw [hNsmul, abs_of_pos (inv_pos.mpr hn)] at hmin
          exact (le_inv_mul_iff₀' hn).mp hmin
      have hop : ∀ n : ℕ, ‖T.complexify ^ n‖ ≤ (C₂ / N u₀) * γ' ^ n := fun n ↦ by
        rw [← T.complexify_pow, ContinuousLinearMap.norm_complexify]
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (div_nonneg hC₂_nonneg hc₁_pos.le) (pow_nonneg hγ'0 n)) fun h ↦ ?_
        have hchain : N u₀ * ‖(T ^ n) h‖ ≤ (C₂ * γ' ^ n) * ‖h‖ :=
          ((hN_lower ((T ^ n) h)).trans ((hpowN n h).trans
            (mul_le_mul_of_nonneg_left (hN_upper h) (pow_nonneg hγ'0 n)))).trans_eq (by ring)
        exact ((le_div_iff₀' hc₁_pos).mpr hchain).trans_eq (by ring)
      exact (gelfandRadius_le_of_bound hγ'0 hop).trans_lt hγ'1
    · have hsub : Subsingleton (simplexTangent S) := subsingleton_simplexTangent hS
      rw [IsFStable, homSpectralRadius]
      change gelfandRadius T.complexify < 1
      rw [Subsingleton.elim T 0, complexify_zero_tangent, gelfandRadius_zero]
      exact zero_lt_one

end SpectralRadius

/-! ### 3. Canonical `(Q, l)`-Reversible Hilbert Norm and Exact Spectral-Radius Equality -/

section ReversibleNorm

variable {S : Type*} [Fintype S]

/-- Linear embedding of `S → ℝ` into `EuclideanSpace ℝ S` inducing the `(Q, l)`-reversible
quadratic norm on `simplexTangent S`. -/
noncomputable def adaptedEmbed (Q : S → S → ℝ) (l : S → ℝ) :
    (S → ℝ) →ₗ[ℝ] EuclideanSpace ℝ S where
  toFun h := WithLp.toLp 2 fun i ↦
    Real.sqrt (l i * transferLinear Q l i) *
      (h i / l i - (∑ k, transferLinear Q l k * h k) / ∑ k, l k * transferLinear Q l k)
  map_add' u v := by
    ext i; simp only [PiLp.add_apply, Pi.add_apply, add_div, mul_add, sum_add_distrib]; ring
  map_smul' c u := by
    ext i; simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : (∑ k, transferLinear Q l k * (c * u k)) = c * ∑ k, transferLinear Q l k * u k := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring

@[simp, grind =] theorem adaptedEmbed_apply (Q : S → S → ℝ) (l : S → ℝ) (h : S → ℝ) (i : S) :
    adaptedEmbed Q l h i =
      Real.sqrt (l i * transferLinear Q l i) *
        (h i / l i - (∑ k, transferLinear Q l k * h k) / ∑ k, l k * transferLinear Q l k) := by
  simp [adaptedEmbed]

/-- Canonical `(Q, l)`-reversible Hilbert seminorm `‖h‖_l = ‖adaptedEmbed Q l h‖` on `S → ℝ`. -/
noncomputable def adaptedNorm (Q : S → S → ℝ) (l : S → ℝ) (h : S → ℝ) : ℝ :=
  ‖adaptedEmbed Q l h‖
theorem adaptedNorm_def (Q : S → S → ℝ) (l : S → ℝ) (h : S → ℝ) :
    adaptedNorm Q l h = ‖adaptedEmbed Q l h‖ := rfl
theorem adaptedNorm_nonneg (Q : S → S → ℝ) (l : S → ℝ) (h : S → ℝ) :
    0 ≤ adaptedNorm Q l h := norm_nonneg _
@[simp, grind =] theorem adaptedNorm_zero (Q : S → S → ℝ) (l : S → ℝ) :
    adaptedNorm Q l 0 = 0 := by simp [adaptedNorm]
theorem adaptedNorm_smul (Q : S → S → ℝ) (l : S → ℝ) (c : ℝ) (h : S → ℝ) :
    adaptedNorm Q l (c • h) = |c| * adaptedNorm Q l h := by
  rw [adaptedNorm, map_smul, norm_smul, Real.norm_eq_abs, adaptedNorm]
@[simp, grind =] theorem adaptedNorm_neg (Q : S → S → ℝ) (l : S → ℝ) (h : S → ℝ) :
    adaptedNorm Q l (-h) = adaptedNorm Q l h := by
  rw [adaptedNorm, map_neg, norm_neg, adaptedNorm]
theorem adaptedNorm_sub_comm (Q : S → S → ℝ) (l : S → ℝ) (u v : S → ℝ) :
    adaptedNorm Q l (u - v) = adaptedNorm Q l (v - u) := by rw [← neg_sub, adaptedNorm_neg]
theorem adaptedNorm_add_le (Q : S → S → ℝ) (l : S → ℝ) (u v : S → ℝ) :
    adaptedNorm Q l (u + v) ≤ adaptedNorm Q l u + adaptedNorm Q l v := by
  rw [adaptedNorm, map_add]; exact norm_add_le _ _

/-- Basepoint vanishing `adaptedEmbed Q l l = 0` for positive `Q` and `l ∈ simplex S`. -/
theorem adaptedEmbed_self {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplex S) : adaptedEmbed Q l l = 0 := by
  obtain ⟨k₀, hk₀⟩ := exists_pos_of_mem_simplex hl
  have hS_pos : 0 < ∑ k, l k * transferLinear Q l k :=
    sum_pos' (fun k _ ↦ mul_nonneg (nonneg_of_mem_simplex hl k) (transferLinear_pos hQ hl k).le)
      ⟨k₀, mem_univ k₀, mul_pos hk₀ (transferLinear_pos hQ hl k₀)⟩
  ext i; simp only [adaptedEmbed_apply, PiLp.zero_apply]
  by_cases hli : l i = 0
  · simp [hli]
  · have hsum_eq : (∑ k, transferLinear Q l k * l k) = ∑ k, l k * transferLinear Q l k :=
      sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [div_self hli, hsum_eq, div_self hS_pos.ne', sub_self, mul_zero]

/-- On `simplexTangent S`, `adaptedNorm Q l` is strictly positive-definite whenever `Q` is
entrywise positive and `l ∈ simplexRelInterior S`. -/
theorem adaptedNorm_eq_zero_iff_of_mem_simplexTangent {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplexRelInterior S) {u : S → ℝ} (hu : u ∈ simplexTangent S) :
    adaptedNorm Q l u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
  have hemb : adaptedEmbed Q l u = 0 := norm_eq_zero.mp h0
  set c : ℝ := (∑ k, transferLinear Q l k * u k) / ∑ k, l k * transferLinear Q l k
  have hcoord : ∀ i : S, u i = c * l i := fun i ↦ by
    have hi : adaptedEmbed Q l u i = 0 := by rw [hemb, PiLp.zero_apply]
    rw [adaptedEmbed_apply] at hi
    have hpi : 0 < l i * transferLinear Q l i := mul_pos (hl.2 i) (transferLinear_pos hQ hl.1 i)
    have hsub : u i / l i - c = 0 := (mul_eq_zero.mp hi).resolve_left (Real.sqrt_pos.mpr hpi).ne'
    exact (div_eq_iff (hl.2 i).ne').mp (sub_eq_zero.mp hsub)
  have hsum : (0 : ℝ) = c := by
    calc
      (0 : ℝ) = ∑ i, u i := (mem_simplexTangent_iff.mp hu).symm
      _ = c * ∑ i, l i := by rw [mul_sum]; exact sum_congr rfl fun i _ ↦ hcoord i
      _ = c := by rw [sum_eq_one_of_mem_simplex hl.1, mul_one]
  ext i; rw [hcoord i, ← hsum, zero_mul, Pi.zero_apply]

/-- Image subspace of `simplexTangent S` in `EuclideanSpace ℝ S` under `adaptedEmbed Q l`. -/
noncomputable def adaptedSubspace (Q : S → S → ℝ) (l : S → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ S) :=
  LinearMap.range ((adaptedEmbed Q l).comp (simplexTangent S).subtype)

/-- Continuous linear equivalence between `simplexTangent S` and `adaptedSubspace Q l`. -/
noncomputable def adaptedTangentEquiv {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S) :
    simplexTangent S ≃L[ℝ] adaptedSubspace Q l :=
  (LinearEquiv.ofInjective ((adaptedEmbed Q l).comp (simplexTangent S).subtype)
    (fun u v huv ↦ by
      have h0 : adaptedEmbed Q l (u.1 - v.1) = 0 := by simpa [map_sub] using sub_eq_zero.mpr huv
      have hnorm0 : adaptedNorm Q l (u.1 - v.1) = 0 := by simp [adaptedNorm, h0]
      exact sub_eq_zero.mp (Subtype.ext
        ((adaptedNorm_eq_zero_iff_of_mem_simplexTangent hQ hl (u - v).2).mp hnorm0)))
    ).toContinuousLinearEquiv

@[simp, grind =] theorem coe_adaptedTangentEquiv_apply {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S) (h : simplexTangent S) :
    (adaptedTangentEquiv hQ hl h : EuclideanSpace ℝ S) = adaptedEmbed Q l h.1 := rfl
theorem norm_adaptedTangentEquiv_apply {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S) (h : simplexTangent S) :
    ‖adaptedTangentEquiv hQ hl h‖ = adaptedNorm Q l h.1 := rfl

private theorem sInf_opNorm_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) :
    sInf {c : ℝ | 0 ≤ c ∧ ∀ x : E, ‖A x‖ ≤ c * ‖x‖} = ‖A‖ :=
  le_antisymm (csInf_le ⟨0, fun _ hc ↦ hc.1⟩ ⟨norm_nonneg A, fun x ↦ A.le_opNorm x⟩)
    (le_csInf ⟨‖A‖, norm_nonneg A, fun x ↦ A.le_opNorm x⟩
      fun _ hc ↦ A.opNorm_le_bound hc.1 hc.2)

/-- Operator norm `‖L‖_l` on `simplexTangent S` induced by `adaptedNorm Q l`. -/
noncomputable def adaptedOpNorm (Q : S → S → ℝ) (l : S → ℝ)
    (L : simplexTangent S →L[ℝ] simplexTangent S) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ h : simplexTangent S, adaptedNorm Q l (L h).1 ≤ c * adaptedNorm Q l h.1}
theorem adaptedOpNorm_def (Q : S → S → ℝ) (l : S → ℝ)
    (L : simplexTangent S →L[ℝ] simplexTangent S) :
    adaptedOpNorm Q l L = sInf {c : ℝ | 0 ≤ c ∧
      ∀ h : simplexTangent S, adaptedNorm Q l (L h).1 ≤ c * adaptedNorm Q l h.1} := rfl

private theorem adaptedOpNorm_eq_conj_norm {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S)
    (L : simplexTangent S →L[ℝ] simplexTangent S) :
    adaptedOpNorm Q l L =
      ‖(adaptedTangentEquiv hQ hl).toContinuousLinearMap.comp
        (L.comp (adaptedTangentEquiv hQ hl).symm.toContinuousLinearMap)‖ := by
  let e := adaptedTangentEquiv hQ hl
  let L_W := e.toContinuousLinearMap.comp (L.comp e.symm.toContinuousLinearMap)
  have hset : {c : ℝ | 0 ≤ c ∧ ∀ h : simplexTangent S,
      adaptedNorm Q l (L h).1 ≤ c * adaptedNorm Q l h.1} =
      {c : ℝ | 0 ≤ c ∧ ∀ w : adaptedSubspace Q l, ‖L_W w‖ ≤ c * ‖w‖} := by
    ext c; refine and_congr_right fun _ ↦ ⟨fun h w ↦ ?_, fun h u ↦ ?_⟩
    · have hw := h (e.symm w)
      change ‖e (L (e.symm w))‖ ≤ c * ‖e (e.symm w)‖ at hw
      rwa [e.apply_symm_apply] at hw
    · have hu := h (e u)
      have heq : L_W (e u) = e (L u) := by
        change e (L (e.symm (e u))) = e (L u); rw [e.symm_apply_apply]
      rwa [heq] at hu
  rw [adaptedOpNorm, hset, sInf_opNorm_eq]

/-- Nonnegativity of `adaptedOpNorm` when `Q` is positive and `l ∈ simplexRelInterior S`. -/
theorem adaptedOpNorm_nonneg {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplexRelInterior S)
    (L : simplexTangent S →L[ℝ] simplexTangent S) : 0 ≤ adaptedOpNorm Q l L := by
  rw [adaptedOpNorm_eq_conj_norm hQ hl L]; exact norm_nonneg _

/-- Operator-norm bound `‖L h‖_l ≤ ‖L‖_l * ‖h‖_l` on `simplexTangent S`. -/
theorem adaptedNorm_apply_le_adaptedOpNorm {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplexRelInterior S)
    (L : simplexTangent S →L[ℝ] simplexTangent S) (h : simplexTangent S) :
    adaptedNorm Q l (L h).1 ≤ adaptedOpNorm Q l L * adaptedNorm Q l h.1 := by
  let e := adaptedTangentEquiv hQ hl
  let L_W := e.toContinuousLinearMap.comp (L.comp e.symm.toContinuousLinearMap)
  rw [adaptedOpNorm_eq_conj_norm hQ hl L]
  have hb := L_W.le_opNorm (e h)
  have heq : L_W (e h) = e (L h) := by
    change e (L (e.symm (e h))) = e (L h); rw [e.symm_apply_apply]
  rwa [heq] at hb

/-- Upper-bound criterion for `adaptedOpNorm`. -/
theorem adaptedOpNorm_le_bound {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplexRelInterior S)
    (L : simplexTangent S →L[ℝ] simplexTangent S) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ h : simplexTangent S, adaptedNorm Q l (L h).1 ≤ C * adaptedNorm Q l h.1) :
    adaptedOpNorm Q l L ≤ C := by
  let e := adaptedTangentEquiv hQ hl
  let L_W := e.toContinuousLinearMap.comp (L.comp e.symm.toContinuousLinearMap)
  rw [adaptedOpNorm_eq_conj_norm hQ hl L]
  refine L_W.opNorm_le_bound hC fun w ↦ ?_
  have hw := hbound (e.symm w)
  change ‖e (L (e.symm w))‖ ≤ C * ‖e (e.symm w)‖ at hw
  rwa [e.apply_symm_apply] at hw

private noncomputable def reversibleSymmOp (Q : S → S → ℝ) (d : ℕ) (l : S → ℝ) :
    EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦
        ∑ j : S, ((d : ℝ) * Q i j *
          (Real.sqrt (l i) / Real.sqrt (transferLinear Q l i)) *
          (Real.sqrt (l j) / Real.sqrt (transferLinear Q l j))) * x j
      map_add' := fun x y ↦ by ext i; simp only [PiLp.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring }

private theorem reversibleSymmOp_apply (Q : S → S → ℝ) (d : ℕ) (l : S → ℝ)
    (x : EuclideanSpace ℝ S) (i : S) :
    reversibleSymmOp Q d l x i =
      ∑ j : S, ((d : ℝ) * Q i j *
        (Real.sqrt (l i) / Real.sqrt (transferLinear Q l i)) *
        (Real.sqrt (l j) / Real.sqrt (transferLinear Q l j))) * x j := by
  simp [reversibleSymmOp]

private theorem inner_reversibleSymmOp {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    (d : ℕ) (l : S → ℝ) (x y : EuclideanSpace ℝ S) :
    ⟪reversibleSymmOp Q d l x, y⟫ = ⟪x, reversibleSymmOp Q d l y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, reversibleSymmOp_apply, mul_sum, sum_mul]
  rw [sum_comm]; refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [hQ.symm i j]; ring

private theorem adaptedEmbed_homRecursionDiff_eq {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    (d : ℕ) {l : S → ℝ} (hl : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (h : simplexTangent S) :
    adaptedEmbed Q l (homRecursionDiff Q d l h).1 =
      reversibleSymmOp Q d l (adaptedEmbed Q l h.1) := by
  have hl_ri := mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl hl_fp
  let A : S → ℝ := fun k ↦ transferLinear Q l k
  have hA_pos : ∀ k, 0 < A k := fun k ↦ transferLinear_pos hQ.pos hl k
  set Sπ : ℝ := ∑ k, l k * A k
  obtain ⟨k₀, hk₀⟩ := exists_pos_of_mem_simplex hl
  have hSπ_pos : 0 < Sπ :=
    sum_pos' (fun k _ ↦ mul_nonneg (hl_ri.2 k).le (hA_pos k).le)
      ⟨k₀, mem_univ k₀, mul_pos hk₀ (hA_pos k₀)⟩
  set c : ℝ := (∑ k, A k * h.1 k) / Sπ
  set φ : S → ℝ := fun k ↦ h.1 k / l k - c
  have hh_decomp : ∀ j : S, h.1 j = l j * φ j + c * l j := fun j ↦ by
    have hlj : l j ≠ 0 := (hl_ri.2 j).ne'; dsimp [φ]; field_simp [hlj]; ring
  have hQh : ∀ i : S, transferLinear Q h.1 i = (∑ j, Q i j * l j * φ j) + c * A i := fun i ↦ by
    rw [transferLinear_apply]
    calc
      ∑ j, Q i j * h.1 j = ∑ j, (Q i j * l j * φ j + c * (Q i j * l j)) :=
        sum_congr rfl fun j _ ↦ by rw [hh_decomp j]; ring
      _ = (∑ j, Q i j * l j * φ j) + c * A i := by rw [sum_add_distrib, ← mul_sum]; rfl
  have hsymm_sum : ∑ m : S, l m * transferLinear Q h.1 m = c * Sπ := by
    calc
      ∑ m : S, l m * transferLinear Q h.1 m
        = ∑ m : S, ∑ j : S, l m * (Q m j * h.1 j) := by simp_rw [transferLinear_apply, mul_sum]
      _ = ∑ j : S, (∑ m : S, Q j m * l m) * h.1 j := by
          rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
          rw [sum_mul]; exact sum_congr rfl fun m _ ↦ by rw [hQ.symm m j]; ring
      _ = c * Sπ := (div_mul_cancel₀ (∑ k, A k * h.1 k) hSπ_pos.ne').symm
  set w : S → ℝ := (homRecursionDiff Q d l h).1
  set B : ℝ := ∑ k, (l k / A k) * transferLinear Q h.1 k
  have hw_eq : ∀ m : S, w m = (d : ℝ) * ((l m / A m) * transferLinear Q h.1 m - l m * B) :=
    fun m ↦ homRecursionDiff_apply_of_fixedPoint hQ.pos d hl hl_fp h m
  have hAw_sum : (∑ m, A m * w m) / Sπ = (d : ℝ) * (c - B) := by
    have hnum : ∑ m, A m * w m = (d : ℝ) * (c - B) * Sπ := by
      calc
        ∑ m, A m * w m
          = ∑ m, ((d : ℝ) * (l m * transferLinear Q h.1 m) - (d : ℝ) * B * (l m * A m)) :=
              sum_congr rfl fun m _ ↦ by
                have hAm : A m ≠ 0 := (hA_pos m).ne'; rw [hw_eq m]; field_simp [hAm]
        _ = (d : ℝ) * (c - B) * Sπ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hsymm_sum]; ring
    rw [hnum, mul_div_cancel_right₀ _ hSπ_pos.ne']
  ext i
  have hli_pos : 0 < l i := hl_ri.2 i
  have hAi_pos : 0 < A i := hA_pos i
  have hwi_div : w i / l i - (∑ m, A m * w m) / Sπ =
      (d : ℝ) * ((∑ j, Q i j * l j * φ j) / A i) := by
    have hw_div : w i / l i = (d : ℝ) * (transferLinear Q h.1 i / A i - B) := by
      rw [hw_eq i]; field_simp [hli_pos.ne']
    rw [hw_div, hAw_sum, hQh i]; field_simp [hAi_pos.ne']; ring
  change adaptedEmbed Q l w i = reversibleSymmOp Q d l (adaptedEmbed Q l h.1) i
  rw [adaptedEmbed_apply, show (∑ k, transferLinear Q l k * w k) / ∑ k, l k * transferLinear Q l k =
      (∑ m, A m * w m) / Sπ from rfl, hwi_div, reversibleSymmOp_apply,
    Real.sqrt_mul hli_pos.le, sum_div, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hlj_pos : 0 < l j := hl_ri.2 j
  have hsqrtAi : Real.sqrt (transferLinear Q l i) ≠ 0 := (Real.sqrt_pos.mpr hAi_pos).ne'
  have hsqrtAj : Real.sqrt (transferLinear Q l j) ≠ 0 := (Real.sqrt_pos.mpr (hA_pos j)).ne'
  have hemb_j : adaptedEmbed Q l h.1 j =
      Real.sqrt (l j) * Real.sqrt (transferLinear Q l j) * φ j := by
    rw [adaptedEmbed_apply, ← Real.sqrt_mul hlj_pos.le]
  rw [hemb_j]
  have hAi_sq : A i = Real.sqrt (transferLinear Q l i) * Real.sqrt (transferLinear Q l i) :=
    (Real.mul_self_sqrt hAi_pos.le).symm
  have hlj_sq : l j = Real.sqrt (l j) * Real.sqrt (l j) := (Real.mul_self_sqrt hlj_pos.le).symm
  rw [hAi_sq]; conv_lhs => rw [hlj_sq]
  field_simp [hsqrtAi, hsqrtAj]

private theorem gelfandRadius_complexify_eq_norm_of_isSymmetric
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) :
    gelfandRadius A.complexify = ‖A‖ := by
  have hnorm_sq : ∀ (B : H →L[ℝ] H), (∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫) → ‖B ^ 2‖ = ‖B‖ ^ 2 := by
    intro B hB
    refine le_antisymm (by rw [sq, sq]; exact norm_mul_le B B) ?_
    have hle_sqrt : ‖B‖ ≤ Real.sqrt ‖B ^ 2‖ :=
      B.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ by
        have hB2x : (B ^ 2) x = B (B x) := by rw [sq]; rfl
        have hsq : ‖B x‖ ^ 2 ≤ (Real.sqrt ‖B ^ 2‖ * ‖x‖) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, hB x (B x), ← hB2x]
          exact ((real_inner_le_norm x _).trans
            (mul_le_mul_of_nonneg_left ((B ^ 2).le_opNorm x) (norm_nonneg x))).trans_eq
            (by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; ring)
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
    exact (pow_le_pow_left₀ (norm_nonneg B) hle_sqrt 2).trans_eq (Real.sq_sqrt (norm_nonneg _))
  have hpow_symm : ∀ (n : ℕ) (x y : H), ⟪(A ^ n) x, y⟫ = ⟪x, (A ^ n) y⟫ := fun n ↦ by
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      have h1 : (A ^ (n + 1)) x = A ((A ^ n) x) := by rw [pow_succ']; rfl
      have h2 : (A ^ n) (A y) = (A ^ (n + 1)) y := by rw [pow_succ]; rfl
      rw [h1, hA, ih, h2]
  have hpow2 : ∀ m : ℕ, ‖A ^ (2 ^ m)‖ = ‖A‖ ^ (2 ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul A (2 ^ m) 2, hnorm_sq (A ^ (2 ^ m)) (hpow_symm (2 ^ m)), ih, ← pow_mul]
  have hsubseq := (tendsto_gelfandRadius A.complexify).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have heq : (fun m : ℕ ↦ ‖A.complexify ^ (2 ^ m)‖ ^ ((2 ^ m : ℕ) : ℝ)⁻¹) = fun _ ↦ ‖A‖ := by
    ext m; rw [← A.complexify_pow, ContinuousLinearMap.norm_complexify, hpow2 m]
    exact Real.pow_rpow_inv_natCast (norm_nonneg A) (pow_ne_zero m two_ne_zero)
  rw [Function.comp_def, heq] at hsubseq
  exact tendsto_nhds_unique hsubseq tendsto_const_nhds

/-- **Exact spectral-radius equality** for the canonical `(Q, l)`-reversible Hilbert norm:
at any fixed point `homRecursion Q d l = l` in `simplex S` of a positive symmetric transfer
operator `Q`, `adaptedOpNorm Q l (homRecursionDiff Q d l) = homSpectralRadius Q d l`. -/
theorem adaptedOpNorm_homRecursionDiff {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q) (d : ℕ)
    {l : S → ℝ} (hl : l ∈ simplex S) (hl_fp : homRecursion Q d l = l) :
    adaptedOpNorm Q l (homRecursionDiff Q d l) = homSpectralRadius Q d l := by
  have hl_ri := mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl hl_fp
  let e := adaptedTangentEquiv hQ.pos hl_ri
  let E₁ := e.toContinuousLinearMap
  let E₂ := e.symm.toContinuousLinearMap
  let T := homRecursionDiff Q d l
  let T_W : adaptedSubspace Q l →L[ℝ] adaptedSubspace Q l := E₁.comp (T.comp E₂)
  have hT_W_coe : ∀ x : adaptedSubspace Q l,
      (T_W x : EuclideanSpace ℝ S) = reversibleSymmOp Q d l x.1 := fun x ↦
    (adaptedEmbed_homRecursionDiff_eq hQ d hl hl_fp (e.symm x)).trans
      (by rw [← coe_adaptedTangentEquiv_apply hQ.pos hl_ri, e.apply_symm_apply])
  have hT_W_symm : ∀ x y : adaptedSubspace Q l, ⟪T_W x, y⟫ = ⟪x, T_W y⟫ := fun x y ↦ by
    change ⟪(T_W x : EuclideanSpace ℝ S), (y : EuclideanSpace ℝ S)⟫ =
      ⟪(x : EuclideanSpace ℝ S), (T_W y : EuclideanSpace ℝ S)⟫
    rw [hT_W_coe x, hT_W_coe y]; exact inner_reversibleSymmOp hQ d l x.1 y.1
  have hpow_real1 : ∀ n : ℕ, T_W ^ n = E₁.comp ((T ^ n).comp E₂) := fun n ↦ by
    induction n with
    | zero => exact ContinuousLinearMap.ext fun x ↦ (e.apply_symm_apply x).symm
    | succ n ih =>
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have h1 : (T_W ^ (n + 1)) x = (T_W ^ n) (T_W x) := by rw [pow_succ]; rfl
      have h2 : (T ^ (n + 1)) (e.symm x) = (T ^ n) (T (e.symm x)) := by rw [pow_succ]; rfl
      rw [h1, ih]
      change e ((T ^ n) (e.symm (e (T (e.symm x))))) = e ((T ^ (n + 1)) (e.symm x))
      rw [e.symm_apply_apply, h2]
  have hpow_real2 : ∀ n : ℕ, T ^ n = E₂.comp ((T_W ^ n).comp E₁) := fun n ↦
    ContinuousLinearMap.ext fun h ↦ by
      rw [hpow_real1 n]
      change (T ^ n) h = e.symm (e ((T ^ n) (e.symm (e h))))
      rw [e.symm_apply_apply, e.symm_apply_apply]
  have hrad_eq : gelfandRadius T_W.complexify = gelfandRadius T.complexify :=
    le_antisymm
      (gelfandRadius_le_of_norm_pow_le (‖E₁‖ * ‖E₂‖) fun n ↦ by
        rw [← T_W.complexify_pow, ContinuousLinearMap.norm_complexify, ← T.complexify_pow,
          ContinuousLinearMap.norm_complexify, hpow_real1 n]
        exact ((E₁.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
          ((T ^ n).opNorm_comp_le E₂) (norm_nonneg E₁))).trans_eq (by ring))
      (gelfandRadius_le_of_norm_pow_le (‖E₂‖ * ‖E₁‖) fun n ↦ by
        rw [← T.complexify_pow, ContinuousLinearMap.norm_complexify, ← T_W.complexify_pow,
          ContinuousLinearMap.norm_complexify, hpow_real2 n]
        exact ((E₂.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
          ((T_W ^ n).opNorm_comp_le E₁) (norm_nonneg E₂))).trans_eq (by ring))
  rw [adaptedOpNorm_eq_conj_norm hQ.pos hl_ri T, homSpectralRadius, ← hrad_eq,
    gelfandRadius_complexify_eq_norm_of_isSymmetric T_W hT_W_symm]

/-- Explicit positive lower norm-equivalence constant `c₁ > 0` satisfying
`c₁ * l1Norm h ≤ adaptedNorm Q l h` on `simplexTangent S`. -/
noncomputable def adaptedL1LowerConst {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplexRelInterior S) : ℝ :=
  ((Fintype.card S : ℝ) * max ‖(adaptedTangentEquiv hQ hl).symm.toContinuousLinearMap‖ 1)⁻¹

/-- Strict positivity of `adaptedL1LowerConst`. -/
theorem adaptedL1LowerConst_pos {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplexRelInterior S) : 0 < adaptedL1LowerConst hQ hl := by
  have : Nonempty S := nonempty_of_mem_simplex hl.1
  exact inv_pos.mpr (mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))

/-- Lower `ℓ¹` comparison `adaptedL1LowerConst hQ hl * l1Norm h ≤ adaptedNorm Q l h` on
`simplexTangent S`. -/
theorem adaptedL1LowerConst_mul_l1Norm_le {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplexRelInterior S) {h : S → ℝ} (hh : h ∈ simplexTangent S) :
    adaptedL1LowerConst hQ hl * l1Norm h ≤ adaptedNorm Q l h := by
  have : Nonempty S := nonempty_of_mem_simplex hl.1
  let e := adaptedTangentEquiv hQ hl
  let hT : simplexTangent S := ⟨h, hh⟩
  let M : ℝ := (Fintype.card S : ℝ) * max ‖e.symm.toContinuousLinearMap‖ 1
  have hcard : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hM_pos : 0 < M := mul_pos hcard (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hl1_le : l1Norm h ≤ (Fintype.card S : ℝ) * ‖hT‖ :=
    (sum_le_sum fun i _ ↦ norm_le_pi_norm h i).trans_eq (by simp [hT])
  have hnorm_le : ‖hT‖ ≤ max ‖e.symm.toContinuousLinearMap‖ 1 * adaptedNorm Q l h := by
    rw [show ‖hT‖ = ‖e.symm (e hT)‖ by rw [e.symm_apply_apply]]
    exact (e.symm.toContinuousLinearMap.le_opNorm (e hT)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg (e hT)))
  have hprod : l1Norm h ≤ M * adaptedNorm Q l h :=
    (hl1_le.trans (mul_le_mul_of_nonneg_left hnorm_le hcard.le)).trans_eq (by dsimp [M]; ring)
  exact (inv_mul_le_iff₀ hM_pos).mpr hprod

/-- Explicit positive upper norm-equivalence constant `c₂ > 0` satisfying
`adaptedNorm Q l u ≤ c₂ * l1Norm u` on `S → ℝ`. -/
noncomputable def adaptedL1UpperConst (Q : S → S → ℝ) (l : S → ℝ) : ℝ :=
  max ‖(adaptedEmbed Q l).toContinuousLinearMap‖ 1

/-- Strict positivity of `adaptedL1UpperConst`. -/
theorem adaptedL1UpperConst_pos (Q : S → S → ℝ) (l : S → ℝ) : 0 < adaptedL1UpperConst Q l :=
  lt_of_lt_of_le zero_lt_one (le_max_right _ _)

/-- Global upper `ℓ¹` comparison `adaptedNorm Q l u ≤ adaptedL1UpperConst Q l * l1Norm u`. -/
theorem adaptedNorm_le_adaptedL1UpperConst_mul_l1Norm (Q : S → S → ℝ) (l : S → ℝ) (u : S → ℝ) :
    adaptedNorm Q l u ≤ adaptedL1UpperConst Q l * l1Norm u := by
  have hpi : ‖u‖ ≤ l1Norm u := (pi_norm_le_iff_of_nonneg (l1Norm_nonneg u)).mpr fun i ↦
    single_le_sum (f := fun j ↦ |u j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
  exact ((adaptedEmbed Q l).toContinuousLinearMap.le_opNorm u).trans
    (mul_le_mul (le_max_left _ _) hpi (norm_nonneg u) (adaptedL1UpperConst_pos Q l).le)

/-- Equivalence of `l1Norm` and `adaptedNorm Q l` on `simplexTangent S`. -/
theorem exists_pos_l1Norm_equiv_adaptedNorm {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    {l : S → ℝ} (hl : l ∈ simplexRelInterior S) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ h ∈ simplexTangent S,
      c₁ * l1Norm h ≤ adaptedNorm Q l h ∧ adaptedNorm Q l h ≤ c₂ * l1Norm h :=
  ⟨adaptedL1LowerConst hQ.pos hl, adaptedL1LowerConst_pos hQ.pos hl,
    adaptedL1UpperConst Q l, adaptedL1UpperConst_pos Q l,
    fun h hh ↦ ⟨adaptedL1LowerConst_mul_l1Norm_le hQ.pos hl hh,
      adaptedNorm_le_adaptedL1UpperConst_mul_l1Norm Q l h⟩⟩

end ReversibleNorm

/-! ### 4. Product Maximum Norm, Adapted Simplex Metric, and Time-Independent Contraction -/

section AdaptedSimplexCarrier

/-- Point of `simplex S` associated with positive `Q` and `l ∈ simplexRelInterior S`. -/
@[ext]
structure AdaptedSimplex {S : Type*} {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S) where
  /-- Underlying probability vector in `S → ℝ`. -/
  val : S → ℝ
  /-- Membership of `val` in `simplex S`. -/
  property : val ∈ simplex S

/-- Basepoint `⟨l, hl.1⟩` in `AdaptedSimplex hQ hl`. -/
def AdaptedSimplex.basepoint {S : Type*} {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S) : AdaptedSimplex hQ hl := ⟨l, hl.1⟩
@[simp, grind =] theorem AdaptedSimplex.val_basepoint {S : Type*} {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S) :
    (AdaptedSimplex.basepoint hQ hl).val = l := rfl

end AdaptedSimplexCarrier

section TimeIndependentContraction

variable {S : Type*} [Fintype S]

/-- Maximum product norm `‖w‖_{max} = max_{r ∈ Fin d} ‖w r‖_l` on `Fin d → simplexTangent S`. -/
noncomputable def adaptedMaxNorm (Q : S → S → ℝ) (l : S → ℝ) {d : ℕ}
    (w : Fin d → simplexTangent S) : ℝ :=
  (((univ : Finset (Fin d)).sup
    (fun r ↦ (⟨adaptedNorm Q l (w r).1, adaptedNorm_nonneg Q l (w r).1⟩ : NNReal)) : NNReal) : ℝ)
theorem adaptedMaxNorm_def (Q : S → S → ℝ) (l : S → ℝ) {d : ℕ} (w : Fin d → simplexTangent S) :
    adaptedMaxNorm Q l w = (((univ : Finset (Fin d)).sup (fun r ↦
      (⟨adaptedNorm Q l (w r).1, adaptedNorm_nonneg Q l (w r).1⟩ : NNReal)) : NNReal) : ℝ) := rfl
theorem adaptedMaxNorm_nonneg (Q : S → S → ℝ) (l : S → ℝ) {d : ℕ}
    (w : Fin d → simplexTangent S) : 0 ≤ adaptedMaxNorm Q l w := NNReal.coe_nonneg _
theorem adaptedNorm_le_adaptedMaxNorm (Q : S → S → ℝ) (l : S → ℝ) {d : ℕ}
    (w : Fin d → simplexTangent S) (r : Fin d) :
    adaptedNorm Q l (w r).1 ≤ adaptedMaxNorm Q l w :=
  NNReal.coe_le_coe.mpr (le_sup
    (f := fun s ↦ (⟨adaptedNorm Q l (w s).1, adaptedNorm_nonneg Q l (w s).1⟩ : NNReal))
    (mem_univ r))

/-- Operator norm `‖M‖_{max → l}` from `(Fin d → simplexTangent S, ‖·‖_{max})` into
`(simplexTangent S, ‖·‖_l)`. -/
noncomputable def adaptedTupleOpNorm (Q : S → S → ℝ) (l : S → ℝ) {d : ℕ}
    (M : (Fin d → simplexTangent S) →L[ℝ] simplexTangent S) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ w : Fin d → simplexTangent S,
    adaptedNorm Q l (M w).1 ≤ c * adaptedMaxNorm Q l w}
theorem adaptedTupleOpNorm_def (Q : S → S → ℝ) (l : S → ℝ) {d : ℕ}
    (M : (Fin d → simplexTangent S) →L[ℝ] simplexTangent S) :
    adaptedTupleOpNorm Q l M = sInf {c : ℝ | 0 ≤ c ∧ ∀ w : Fin d → simplexTangent S,
      adaptedNorm Q l (M w).1 ≤ c * adaptedMaxNorm Q l w} := rfl

private theorem adaptedTupleOpNorm_eq_conj_norm {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S) {d : ℕ}
    (M : (Fin d → simplexTangent S) →L[ℝ] simplexTangent S) :
    adaptedTupleOpNorm Q l M =
      ‖(adaptedTangentEquiv hQ hl).toContinuousLinearMap.comp
        (M.comp (ContinuousLinearEquiv.piCongrRight
          fun _ : Fin d ↦ adaptedTangentEquiv hQ hl).symm.toContinuousLinearMap)‖ := by
  let e := adaptedTangentEquiv hQ hl
  let ePi : (Fin d → simplexTangent S) ≃L[ℝ] (Fin d → adaptedSubspace Q l) :=
    ContinuousLinearEquiv.piCongrRight fun _ : Fin d ↦ e
  let M_W := e.toContinuousLinearMap.comp (M.comp ePi.symm.toContinuousLinearMap)
  have hpi_norm : ∀ w : Fin d → simplexTangent S, ‖ePi w‖ = adaptedMaxNorm Q l w := fun w ↦ by
    rw [Pi.norm_def, adaptedMaxNorm]; rfl
  have hset : {c : ℝ | 0 ≤ c ∧ ∀ w : Fin d → simplexTangent S,
      adaptedNorm Q l (M w).1 ≤ c * adaptedMaxNorm Q l w} =
      {c : ℝ | 0 ≤ c ∧ ∀ u : Fin d → adaptedSubspace Q l, ‖M_W u‖ ≤ c * ‖u‖} := by
    ext c; refine and_congr_right fun _ ↦ ⟨fun h u ↦ ?_, fun h w ↦ ?_⟩
    · have hu := h (ePi.symm u); rwa [← hpi_norm, ePi.apply_symm_apply] at hu
    · have hw : ‖M_W (ePi w)‖ ≤ c * ‖ePi w‖ := h (ePi w)
      have heq : M_W (ePi w) = e (M w) := by
        change e (M (ePi.symm (ePi w))) = e (M w); rw [ePi.symm_apply_apply]
      rwa [heq, hpi_norm] at hw
  rw [adaptedTupleOpNorm, hset, sInf_opNorm_eq]

/-- Bound `adaptedNorm Q l (M w).1 ≤ adaptedTupleOpNorm Q l M * adaptedMaxNorm Q l w`. -/
theorem adaptedNorm_apply_le_adaptedTupleOpNorm {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplexRelInterior S) {d : ℕ}
    (M : (Fin d → simplexTangent S) →L[ℝ] simplexTangent S) (w : Fin d → simplexTangent S) :
    adaptedNorm Q l (M w).1 ≤ adaptedTupleOpNorm Q l M * adaptedMaxNorm Q l w := by
  let e := adaptedTangentEquiv hQ hl
  let ePi : (Fin d → simplexTangent S) ≃L[ℝ] (Fin d → adaptedSubspace Q l) :=
    ContinuousLinearEquiv.piCongrRight fun _ : Fin d ↦ e
  let M_W := e.toContinuousLinearMap.comp (M.comp ePi.symm.toContinuousLinearMap)
  rw [adaptedTupleOpNorm_eq_conj_norm hQ hl M]
  have hb := M_W.le_opNorm (ePi w)
  have heq : M_W (ePi w) = e (M w) := by
    change e (M (ePi.symm (ePi w))) = e (M w); rw [ePi.symm_apply_apply]
  have hpi : ‖ePi w‖ = adaptedMaxNorm Q l w := by rw [Pi.norm_def, adaptedMaxNorm]; rfl
  rwa [heq, hpi] at hb

/-- Upper-bound criterion for `adaptedTupleOpNorm`. -/
theorem adaptedTupleOpNorm_le_bound {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplexRelInterior S) {d : ℕ}
    (M : (Fin d → simplexTangent S) →L[ℝ] simplexTangent S) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ w : Fin d → simplexTangent S,
      adaptedNorm Q l (M w).1 ≤ C * adaptedMaxNorm Q l w) :
    adaptedTupleOpNorm Q l M ≤ C := by
  let e := adaptedTangentEquiv hQ hl
  let ePi : (Fin d → simplexTangent S) ≃L[ℝ] (Fin d → adaptedSubspace Q l) :=
    ContinuousLinearEquiv.piCongrRight fun _ : Fin d ↦ e
  let M_W := e.toContinuousLinearMap.comp (M.comp ePi.symm.toContinuousLinearMap)
  rw [adaptedTupleOpNorm_eq_conj_norm hQ hl M]
  refine M_W.opNorm_le_bound hC fun u ↦ ?_
  have hpi : ‖ePi (ePi.symm u)‖ = adaptedMaxNorm Q l (ePi.symm u) := by
    rw [Pi.norm_def, adaptedMaxNorm]; rfl
  have hu := hbound (ePi.symm u)
  rwa [← hpi, ePi.apply_symm_apply] at hu

/-- **Diagonal operator-norm estimate for `DF(l, …, l)`**: for `1 ≤ d` and
`l ∈ simplexRelInterior S` with positive `Q`, `‖DF(l, …, l)‖_{max → l} ≤ ‖Df(l)‖_l`. -/
theorem adaptedTupleOpNorm_inhomRecursionDiff_const_le_adaptedOpNorm {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {d : ℕ} (hd : 1 ≤ d) {l : S → ℝ} (hl : l ∈ simplexRelInterior S) :
    adaptedTupleOpNorm Q l (inhomRecursionDiff Q (fun _ : Fin d ↦ l)) ≤
      adaptedOpNorm Q l (homRecursionDiff Q d l) := by
  have : Nonempty S := nonempty_of_mem_simplex hl.1
  have hl_pos : l ∈ posTransferSet Q := simplex_subset_posTransferSet hQ hl.1
  refine adaptedTupleOpNorm_le_bound hQ hl _ (adaptedOpNorm_nonneg hQ hl _) fun w ↦ ?_
  rw [inhomRecursionDiff_const hd hl_pos w]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsum_norm : adaptedNorm Q l (∑ r : Fin d, w r).1 ≤ (d : ℝ) * adaptedMaxNorm Q l w := by
    have hsum_step : ∀ s : Finset (Fin d),
        adaptedNorm Q l (∑ r ∈ s, (w r).1) ≤ ∑ r ∈ s, adaptedNorm Q l (w r).1 := by
      classical intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [sum_insert ha, sum_insert ha]
        exact (adaptedNorm_add_le Q l _ _).trans (add_le_add le_rfl ih)
    have hcoe : (∑ r : Fin d, w r).1 = ∑ r : Fin d, (w r).1 := by simp
    exact ((hcoe ▸ hsum_step univ).trans
      (sum_le_sum fun r _ ↦ adaptedNorm_le_adaptedMaxNorm Q l w r)).trans_eq (by simp)
  rw [Submodule.coe_smul, adaptedNorm_smul, abs_of_pos (one_div_pos.mpr hd_pos)]
  exact (mul_le_mul_of_nonneg_left ((adaptedNorm_apply_le_adaptedOpNorm hQ hl _ _).trans
    (mul_le_mul_of_nonneg_left hsum_norm (adaptedOpNorm_nonneg hQ hl _)))
    (one_div_nonneg.mpr hd_pos.le)).trans_eq (by field_simp [hd_pos.ne'])

/-- At a fixed point `homRecursion Q d l = l` of a positive symmetric transfer operator `Q`
(`1 ≤ d`), `adaptedTupleOpNorm Q l (inhomRecursionDiff Q (fun _ ↦ l)) ≤ homSpectralRadius Q d l`. -/
theorem adaptedTupleOpNorm_inhomRecursionDiff_const_le {Q : S → S → ℝ}
    (hQ : IsPosSymmetricTransfer Q) {d : ℕ} (hd : 1 ≤ d) {l : S → ℝ}
    (hl : l ∈ simplex S) (hl_fp : homRecursion Q d l = l) :
    adaptedTupleOpNorm Q l (inhomRecursionDiff Q (fun _ : Fin d ↦ l)) ≤
      homSpectralRadius Q d l :=
  (adaptedTupleOpNorm_inhomRecursionDiff_const_le_adaptedOpNorm hQ.pos hd
    (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl hl_fp)).trans_eq
    (adaptedOpNorm_homRecursionDiff hQ d hl hl_fp)

/-- Metric space structure on `AdaptedSimplex hQ hl` with
`dist x y = adaptedNorm Q l (x.val - y.val)`. -/
noncomputable instance instMetricSpaceAdaptedSimplex {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S) :
    MetricSpace (AdaptedSimplex hQ hl) :=
  MetricSpace.induced (fun x : AdaptedSimplex hQ hl ↦ adaptedEmbed Q l x.val)
    (fun x y hxy ↦ by
      apply AdaptedSimplex.ext
      have h0 : adaptedEmbed Q l (x.val - y.val) = 0 := by simpa [map_sub] using sub_eq_zero.mpr hxy
      have hnorm : adaptedNorm Q l (x.val - y.val) = 0 := by simp [adaptedNorm, h0]
      exact sub_eq_zero.mp ((adaptedNorm_eq_zero_iff_of_mem_simplexTangent hQ hl
        (sub_mem_simplexTangent x.property y.property)).mp hnorm))
    inferInstance

@[simp, grind =] theorem AdaptedSimplex.dist_eq {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S)
    (x y : AdaptedSimplex hQ hl) : dist x y = adaptedNorm Q l (x.val - y.val) := by
  change dist (adaptedEmbed Q l x.val) (adaptedEmbed Q l y.val) = _
  rw [dist_eq_norm, ← map_sub]; rfl

/-- Open ball `U_r(l) = {x ∈ simplex S | adaptedNorm Q l (x - l) < r}` in `S → ℝ`. -/
def adaptedSimplexBall (Q : S → S → ℝ) (l : S → ℝ) (r : ℝ) : Set (S → ℝ) :=
  {x ∈ simplex S | adaptedNorm Q l (x - l) < r}
theorem adaptedSimplexBall_def (Q : S → S → ℝ) (l : S → ℝ) (r : ℝ) :
    adaptedSimplexBall Q l r = {x ∈ simplex S | adaptedNorm Q l (x - l) < r} := rfl
@[simp, grind =] theorem mem_adaptedSimplexBall_iff {Q : S → S → ℝ} {l : S → ℝ} {r : ℝ}
    {x : S → ℝ} : x ∈ adaptedSimplexBall Q l r ↔ x ∈ simplex S ∧ adaptedNorm Q l (x - l) < r :=
  Iff.rfl

/-- `adaptedSimplexBall Q l r` is convex in `S → ℝ`. -/
theorem convex_adaptedSimplexBall (Q : S → S → ℝ) (l : S → ℝ) (r : ℝ) :
    Convex ℝ (adaptedSimplexBall Q l r) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_simplex S hx.1 hy.1 ha hb hab, ?_⟩
  have hsub : (a • x + b • y) - l = a • (x - l) + b • (y - l) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hl_eq : l i = (a + b) * l i := by rw [hab, one_mul]
    linarith
  rw [hsub]
  refine (adaptedNorm_add_le Q l _ _).trans_lt ?_
  rw [adaptedNorm_smul, adaptedNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  by_cases ha0 : a = 0
  · subst ha0; simp only [zero_add] at hab; subst hab; simpa using hy.2
  · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 (lt_of_le_of_ne ha (Ne.symm ha0)))
      (mul_le_mul_of_nonneg_left hy.2.le hb)).trans_eq (by rw [← add_mul, hab, one_mul])

/-- Open metric ball `U_r(l) = Metric.ball (AdaptedSimplex.basepoint hQ hl) r` in
`AdaptedSimplex hQ hl`. -/
noncomputable def adaptedBall {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S) (r : ℝ) :
    Set (AdaptedSimplex hQ hl) := Metric.ball (AdaptedSimplex.basepoint hQ hl) r
theorem adaptedBall_def {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S) (r : ℝ) :
    adaptedBall hQ hl r = Metric.ball (AdaptedSimplex.basepoint hQ hl) r := rfl
@[simp, grind =] theorem mem_adaptedBall_iff {Q : S → S → ℝ} {l : S → ℝ}
    {hQ : ∀ a b, 0 < Q a b} {hl : l ∈ simplexRelInterior S} {r : ℝ}
    {x : AdaptedSimplex hQ hl} :
    x ∈ adaptedBall hQ hl r ↔ x.val ∈ adaptedSimplexBall Q l r := by
  simp [adaptedBall, Metric.mem_ball, adaptedSimplexBall, x.property]
theorem isBounded_adaptedBall {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S) (r : ℝ) :
    Bornology.IsBounded (adaptedBall hQ hl r) := Metric.isBounded_ball

/-- Lift of `inhomRecursion Q` to `AdaptedSimplex hQ hl`. -/
noncomputable def adaptedInhomRecursion {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S) {d : ℕ}
    (v : Fin d → AdaptedSimplex hQ hl) : AdaptedSimplex hQ hl :=
  have : Nonempty S := nonempty_of_mem_simplex hl.1
  ⟨inhomRecursion Q (fun r ↦ (v r).val), inhomRecursion_mem_simplex hQ (fun r ↦ (v r).property)⟩
@[simp, grind =] theorem val_adaptedInhomRecursion {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S) {d : ℕ}
    (v : Fin d → AdaptedSimplex hQ hl) :
    (adaptedInhomRecursion hQ hl v).val = inhomRecursion Q (fun r ↦ (v r).val) := rfl

private theorem continuousOn_adaptedTupleOpNorm_inhomRecursionDiff {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {l : S → ℝ} (hl : l ∈ simplexRelInterior S) (d : ℕ) :
    ContinuousOn (fun z : Fin d → S → ℝ ↦ adaptedTupleOpNorm Q l (inhomRecursionDiff Q z))
      (posTransferTupleSet Q d) := by
  have : Nonempty S := nonempty_of_mem_simplex hl.1
  have hfderiv_cont : ContinuousOn (fderiv ℝ (inhomRecursion Q (d := d)))
      (posTransferTupleSet Q d) :=
    (contDiffOn_inhomRecursion Q d).continuousOn_fderiv_of_isOpen
      (isOpen_posTransferTupleSet Q d) (by simp)
  let emb : (Fin d → simplexTangent S) →L[ℝ] (Fin d → S → ℝ) :=
    ContinuousLinearMap.pi fun r ↦
      (simplexTangent S).subtypeL.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ simplexTangent S) r)
  let e := adaptedTangentEquiv hQ hl
  let ePi : (Fin d → simplexTangent S) ≃L[ℝ] (Fin d → adaptedSubspace Q l) :=
    ContinuousLinearEquiv.piCongrRight fun _ : Fin d ↦ e
  let E_l : (S → ℝ) →L[ℝ] EuclideanSpace ℝ S := (adaptedEmbed Q l).toContinuousLinearMap
  let R_l := emb.comp ePi.symm.toContinuousLinearMap
  let Φ : ((Fin d → S → ℝ) →L[ℝ] (S → ℝ)) →L[ℝ]
      ((Fin d → adaptedSubspace Q l) →L[ℝ] EuclideanSpace ℝ S) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun L ↦ E_l.comp (L.comp R_l)
        map_add' := fun _ _ ↦ by ext u i; simp
        map_smul' := fun _ _ ↦ by ext u i; simp }
  have hnorm_eq : ∀ z : Fin d → S → ℝ,
      adaptedTupleOpNorm Q l (inhomRecursionDiff Q z) = ‖Φ (fderiv ℝ (inhomRecursion Q) z)‖ := by
    intro z; rw [adaptedTupleOpNorm_eq_conj_norm hQ hl (inhomRecursionDiff Q z)]
    let M_W := e.toContinuousLinearMap.comp
      ((inhomRecursionDiff Q z).comp ePi.symm.toContinuousLinearMap)
    have hcoe_eq : (adaptedSubspace Q l).subtypeL.comp M_W =
        Φ (fderiv ℝ (inhomRecursion Q) z) := by ext u i; rfl
    rw [← hcoe_eq]
    exact le_antisymm
      (M_W.opNorm_le_bound (norm_nonneg _) fun u ↦ by
        simpa using ((adaptedSubspace Q l).subtypeL.comp M_W).le_opNorm u)
      (((adaptedSubspace Q l).subtypeL.comp M_W).opNorm_le_bound (norm_nonneg M_W) fun u ↦ by
        simpa using M_W.le_opNorm u)
  simp_rw [hnorm_eq]
  exact (continuous_norm.comp Φ.continuous).comp_continuousOn hfderiv_cont

/-- **Time-independent `d`-tree contraction and ball invariance around an `f`-stable fixed point**:
for `1 ≤ d`, a positive symmetric transfer operator `Q`, an `f`-stable fixed point `l ∈ simplex S`
of `homRecursion Q d`, and any `lamF ∈ (homSpectralRadius Q d l, 1)`, there exists `r₀ > 0` such
that for every `r ∈ (0, r₀)`, `adaptedInhomRecursion` is a `d`-tree contraction on
`adaptedBall hQ.pos hl_ri r` with contraction constant `lamF` and preserves that ball. -/
theorem exists_radius_isTreeContractionOnWith_adaptedInhomRecursion
    {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q) {d : ℕ} (hd : 1 ≤ d)
    {l : S → ℝ} (hl : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (_hl_stab : IsFStable Q d l) {lamF : ℝ}
    (hlamF : lamF ∈ Set.Ioo (homSpectralRadius Q d l) 1) :
    let hl_ri := mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl hl_fp
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
      IsTreeContractionOnWith d (adaptedBall hQ.pos hl_ri r) lamF
        (adaptedInhomRecursion hQ.pos hl_ri) ∧
      ∀ v : Fin d → AdaptedSimplex hQ.pos hl_ri,
        (∀ m, v m ∈ adaptedBall hQ.pos hl_ri r) →
          adaptedInhomRecursion hQ.pos hl_ri v ∈ adaptedBall hQ.pos hl_ri r := by
  intro hl_ri
  have : Nonempty S := nonempty_of_mem_simplex hl
  have hlamF_pos : 0 < lamF := lt_of_le_of_lt (homSpectralRadius_nonneg Q d l) hlamF.1
  have hdiag_mem : (fun _ : Fin d ↦ l) ∈ posTransferTupleSet Q d :=
    fun _ ↦ simplex_subset_posTransferSet hQ.pos hl
  have hdiag_lt : adaptedTupleOpNorm Q l (inhomRecursionDiff Q (fun _ : Fin d ↦ l)) < lamF :=
    (adaptedTupleOpNorm_inhomRecursionDiff_const_le hQ hd hl hl_fp).trans_lt hlamF.1
  have hcont_at : ContinuousAt
      (fun z : Fin d → S → ℝ ↦ adaptedTupleOpNorm Q l (inhomRecursionDiff Q z))
      (fun _ : Fin d ↦ l) :=
    (continuousOn_adaptedTupleOpNorm_inhomRecursionDiff hQ.pos hl_ri d).continuousAt
      ((isOpen_posTransferTupleSet Q d).mem_nhds hdiag_mem)
  have hev : {z : Fin d → S → ℝ |
      z ∈ posTransferTupleSet Q d ∧ adaptedTupleOpNorm Q l (inhomRecursionDiff Q z) ≤ lamF} ∈
      𝓝 (fun _ : Fin d ↦ l) :=
    Filter.inter_mem ((isOpen_posTransferTupleSet Q d).mem_nhds hdiag_mem)
      (hcont_at.eventually (ge_mem_nhds hdiag_lt))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hev
  let c₁ := adaptedL1LowerConst hQ.pos hl_ri
  have hc₁_pos : 0 < c₁ := adaptedL1LowerConst_pos hQ.pos hl_ri
  refine ⟨c₁ * δ, mul_pos hc₁_pos hδ_pos, fun r hr ↦ ?_⟩
  have hball_sub : ∀ z : Fin d → S → ℝ, (∀ m, z m ∈ adaptedSimplexBall Q l r) →
      z ∈ posTransferTupleSet Q d ∧ adaptedTupleOpNorm Q l (inhomRecursionDiff Q z) ≤ lamF := by
    intro z hz; apply hδ
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro m; rw [dist_eq_norm]
    have htan : z m - l ∈ simplexTangent S := sub_mem_simplexTangent (hz m).1 hl
    have h1 : ‖z m - l‖ ≤ l1Norm (z m - l) :=
      (pi_norm_le_iff_of_nonneg (l1Norm_nonneg _)).mpr fun i ↦
        single_le_sum (f := fun j ↦ |(z m - l) j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
    have h2 : c₁ * ‖z m - l‖ < c₁ * δ :=
      ((mul_le_mul_of_nonneg_left h1 hc₁_pos.le).trans
        (adaptedL1LowerConst_mul_l1Norm_le hQ.pos hl_ri htan)).trans_lt ((hz m).2.trans hr.2)
    exact lt_of_mul_lt_mul_left h2 hc₁_pos.le
  have hcontr : IsTreeContractionOnWith d (adaptedBall hQ.pos hl_ri r) lamF
      (adaptedInhomRecursion hQ.pos hl_ri) := by
    refine ⟨hlamF_pos.le, hlamF.2, fun x y hx hy ↦ ?_⟩
    let xv : Fin d → S → ℝ := fun m ↦ (x m).val
    let yv : Fin d → S → ℝ := fun m ↦ (y m).val
    let E_l : (S → ℝ) →L[ℝ] EuclideanSpace ℝ S := (adaptedEmbed Q l).toContinuousLinearMap
    let seg : ℝ → Fin d → S → ℝ := fun s ↦ xv + s • (yv - xv)
    let φ : ℝ → EuclideanSpace ℝ S := fun s ↦ E_l (inhomRecursion Q (seg s))
    let w : Fin d → simplexTangent S :=
      fun m ↦ ⟨yv m - xv m, sub_mem_simplexTangent (y m).property (x m).property⟩
    have hseg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ m, seg s m ∈ adaptedSimplexBall Q l r := by
      intro s hs m
      have hconv := convex_adaptedSimplexBall Q l r
        (mem_adaptedBall_iff.mp (hx m)) (mem_adaptedBall_iff.mp (hy m))
        (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
      have heq : (1 - s) • xv m + s • yv m = seg s m := by
        ext i; simp only [seg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rwa [heq] at hconv
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt φ (E_l (inhomRecursionDiff Q (seg s) w).1) (Set.Icc 0 1) s := by
      intro s hs
      have hseg_deriv : HasDerivAt seg (yv - xv) s := by
        have h1 := ((hasDerivAt_id s).smul_const (yv - xv)).const_add xv; rwa [one_smul] at h1
      have hz_pos : seg s ∈ posTransferTupleSet Q d := (hball_sub (seg s) (hseg_mem s hs)).1
      exact ((E_l.hasFDerivAt.comp (seg s)
        (differentiableAt_inhomRecursion hz_pos).hasFDerivAt).comp_hasDerivAt
          s hseg_deriv).hasDerivWithinAt
    have hmax_eq : adaptedMaxNorm Q l w = maxTupleDist x y := by
      refine congrArg NNReal.toReal (Finset.sup_congr rfl fun m _ ↦ Subtype.ext ?_)
      change adaptedNorm Q l (yv m - xv m) = dist (x m) (y m)
      rw [AdaptedSimplex.dist_eq, adaptedNorm_sub_comm]
    have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        ‖E_l (inhomRecursionDiff Q (seg s) w).1‖ ≤ lamF * maxTupleDist x y := fun s hs ↦
      ((adaptedNorm_apply_le_adaptedTupleOpNorm hQ.pos hl_ri _ w).trans
        (mul_le_mul_of_nonneg_right (hball_sub (seg s) (hseg_mem s ⟨hs.1, hs.2.le⟩)).2
          (adaptedMaxNorm_nonneg Q l w))).trans_eq (by rw [hmax_eq])
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
    have hφ0 : seg 0 = xv := by simp [seg]
    have hφ1 : seg 1 = yv := by ext m i; simp [seg]
    have hnorm_diff : ‖φ 1 - φ 0‖ =
        dist (adaptedInhomRecursion hQ.pos hl_ri x) (adaptedInhomRecursion hQ.pos hl_ri y) := by
      simp only [φ, hφ0, hφ1, ← map_sub, AdaptedSimplex.dist_eq, val_adaptedInhomRecursion]
      exact adaptedNorm_sub_comm Q l _ _
    rwa [← hnorm_diff]
  refine ⟨hcontr, fun v hv ↦ ?_⟩
  let lVec : Fin d → AdaptedSimplex hQ.pos hl_ri := fun _ ↦ AdaptedSimplex.basepoint hQ.pos hl_ri
  have hlVec_mem : ∀ m, lVec m ∈ adaptedBall hQ.pos hl_ri r :=
    fun _ ↦ by simp [lVec, adaptedBall, Metric.mem_ball, hr.1]
  have hfp_lift : adaptedInhomRecursion hQ.pos hl_ri lVec =
      AdaptedSimplex.basepoint hQ.pos hl_ri := by
    apply AdaptedSimplex.ext; simp [lVec, inhomRecursion_const, hl_fp]
  have hdist_le := hcontr.dist_le hv hlVec_mem
  rw [hfp_lift] at hdist_le
  have hmax_lt : maxTupleDist v lVec < r := by
    rw [maxTupleDist_eq_sup'_of_pos hd, Finset.sup'_lt_iff]; exact fun m _ ↦ hv m
  rw [adaptedBall, Metric.mem_ball]
  exact (hdist_le.trans_lt (mul_lt_mul_of_pos_left hmax_lt hlamF_pos)).trans
    ((mul_lt_mul_of_pos_right hlamF.2 hr.1).trans_eq (one_mul r))
end TimeIndependentContraction

/-! ### 5. Concrete Ferromagnetic Ising Benchmark (`S = Fin 2`, `d = 2`, `λ = 2 / 3`) -/

section IsingBenchmark
/-- Ferromagnetic binary transfer matrix `Q(i, j) = 2` if `i = j` else `1` on `Fin 2`. -/
def isingBenchmarkTransfer (i j : Fin 2) : ℝ := if i = j then 2 else 1
/-- Uniform probability vector `(1 / 2, 1 / 2)` on `Fin 2`. -/
noncomputable def isingBenchmarkLaw (_ : Fin 2) : ℝ := 1 / 2

/-- Joint non-vacuity check: `isingBenchmarkTransfer` is positive symmetric, `isingBenchmarkLaw` is
a fixed point of `homRecursion isingBenchmarkTransfer 2` in `simplex (Fin 2)`, and its spectral
radius equals `2 / 3 ∈ (0, 1)`, witnessing `IsFStable` with strictly positive spectral radius. -/
theorem homSpectralRadius_isingBenchmark :
    IsPosSymmetricTransfer isingBenchmarkTransfer ∧ isingBenchmarkLaw ∈ simplex (Fin 2) ∧
      homRecursion isingBenchmarkTransfer 2 isingBenchmarkLaw = isingBenchmarkLaw ∧
      homSpectralRadius isingBenchmarkTransfer 2 isingBenchmarkLaw = 2 / 3 ∧
      IsFStable isingBenchmarkTransfer 2 isingBenchmarkLaw := by
  have hQ : IsPosSymmetricTransfer isingBenchmarkTransfer :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [isingBenchmarkTransfer]⟩
  have hl : isingBenchmarkLaw ∈ simplex (Fin 2) := mem_simplex_iff.mpr
    ⟨fun _ ↦ by norm_num [isingBenchmarkLaw], by simp [isingBenchmarkLaw]⟩
  have hQl : ∀ i : Fin 2, transferLinear isingBenchmarkTransfer isingBenchmarkLaw i = 3 / 2 := by
    intro i; fin_cases i <;>
      simp [transferLinear_apply, Fin.sum_univ_two, isingBenchmarkTransfer, isingBenchmarkLaw] <;>
      norm_num
  have hl_fp : homRecursion isingBenchmarkTransfer 2 isingBenchmarkLaw = isingBenchmarkLaw := by
    ext i; rw [homRecursion_apply]; simp_rw [hQl]; simp [isingBenchmarkLaw]; norm_num
  have hdiff_eq : homRecursionDiff isingBenchmarkTransfer 2 isingBenchmarkLaw =
      (2 / 3 : ℝ) • ContinuousLinearMap.id ℝ (simplexTangent (Fin 2)) := by
    ext h i; rw [coe_homRecursionDiff_apply, ← homRecursionDiff_def,
      homRecursionDiff_apply_of_fixedPoint hQ.pos 2 hl hl_fp h i]; simp_rw [hQl]
    have hsum0 : h.1 0 + h.1 1 = 0 := by
      have hh := mem_simplexTangent_iff.mp h.2; rwa [Fin.sum_univ_two] at hh
    fin_cases i <;>
      simp [transferLinear_apply, Fin.sum_univ_two, isingBenchmarkTransfer, isingBenchmarkLaw] <;>
      linarith
  have hrad : homSpectralRadius isingBenchmarkTransfer 2 isingBenchmarkLaw = 2 / 3 := by
    have ht : Nontrivial (simplexTangent (Fin 2)) := nontrivial_simplexTangent
    obtain ⟨u, hu⟩ := exists_ne (0 : simplexTangent (Fin 2))
    have hcx : Nontrivial (TauCeti.Complexification (simplexTangent (Fin 2))) :=
      ⟨TauCeti.Complexification.ofReal u, 0, fun h ↦
        hu (by simpa using congrArg TauCeti.Complexification.re h)⟩
    have halg : Nontrivial (TauCeti.Complexification (simplexTangent (Fin 2)) →L[ℂ]
        TauCeti.Complexification (simplexTangent (Fin 2))) :=
      nontrivial_of_ne 1 0 fun h10 ↦ by
        obtain ⟨z, hz⟩ := exists_ne (0 : TauCeti.Complexification (simplexTangent (Fin 2)))
        exact hz (by simpa using DFunLike.congr_fun h10 z)
    have hsmul : ((2 / 3 : ℝ) • ContinuousLinearMap.id ℝ (simplexTangent (Fin 2))).complexify =
        ((2 / 3 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ :=
      ((((2 / 3 : ℝ) • ContinuousLinearMap.id ℝ (simplexTangent (Fin 2))).eq_complexify_iff _).mpr
        fun x ↦ by ext <;> simp [TauCeti.Complexification.smul_re,
          TauCeti.Complexification.smul_im]).symm
    rw [homSpectralRadius, hdiff_eq, hsmul]
    change gelfandRadius (((2 / 3 : ℝ) : ℂ) • (1 : _ →L[ℂ] _)) = 2 / 3
    rw [gelfandRadius_smul, gelfandRadius_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  exact ⟨hQ, hl, hl_fp, hrad, by rw [isFStable_iff, hrad]; norm_num⟩
end IsingBenchmark
end Papers.arxiv_2608_14802
