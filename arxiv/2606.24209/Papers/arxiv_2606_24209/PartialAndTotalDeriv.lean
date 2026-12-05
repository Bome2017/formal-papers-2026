module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratiksha, "On normality and
   $\varphi$-normality of holomorphic functions in several complex variables",
   arXiv:2606.24209v1, https://arxiv.org/abs/2606.24209. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FockSpace.MultiPartialDeriv
public import PaperLib.Analysis.SeveralComplexVariables.FiniteOrder.Basic
public import PaperLib.Analysis.UnitBallSpace.RadialDerivative
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Pi.Interval
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import PaperLib.Analysis.SeveralComplexVariables.Zalcman
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Partial, Multi-Index, and Total Derivatives on $\mathbb{C}^n$

Coordinate partial derivatives, multi-index partial derivatives, total and iterated total
derivatives, total differential monomials, non-homogeneous total linear differential polynomials,
and transcendence preservation on `EuclideanSpace ℂ (Fin n)`.

## Source correspondence

In `Pratiksha_paper_1.tex` (`arXiv:2606.24209v1`):
* Equation `(1.7)`: `multiPartialDeriv`, `multiIndexOrder`.
* Definition `1.5`: `totalDeriv`, `iterTotalDeriv`.
* Remark `1.6`: `IsEntirePolynomial`, `IsTranscendentalEntireSCV`,
  `totalDeriv_isTranscendentalEntireSCV`,
  `exists_transcendentalEntireSCV_partialDerivE_not_transcendental`.
* Definition `1.8`: `totalDiffMonomial`, `totalDiffMonomialDeg`, `totalDiffMonomialWeight`.
* Definition `1.10`: `totalLinearDiffPoly`, `totalLinearDiffPolyGen`,
  `totalLinearDiffPolyGen_monic`.
* Proof equations `(E2)`, `(E7)`–`(E8)`, `(4.1)`, `(4)`–`(5)`, and `(3)`:
  `multiPartialDeriv_comp_affine`, `tendstoLocallyUniformlyOn_multiPartialDeriv`,
  `iteratedDeriv_ray_eq_zero_of_multiPartialDeriv_eq_zero`, `iteratedDeriv_exp_ray`,
  `totalDiffMonomial_exp_ray`, and `totalLinearDiffPoly_exp_ray`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_24209

open Filter Function Metric Set
open scoped Topology

/-! ### 1. Coordinate Partial Derivatives on `EuclideanSpace ℂ (Fin n)` -/

section PartialDerivE

/-- The `j`-th coordinate partial derivative of `f : EuclideanSpace ℂ (Fin n) → ℂ` at `z`,
delegating to `TauCeti.partialDeriv` via `EuclideanSpace.equiv (Fin n) ℂ`. -/
public noncomputable abbrev partialDerivE {n : ℕ} (j : Fin n)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  TauCeti.partialDeriv j (f ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm)
    (EuclideanSpace.equiv (Fin n) ℂ z)

theorem partialDerivE_def {n : ℕ} (j : Fin n) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    partialDerivE j f = fun z ↦ fderiv ℂ f z (EuclideanSpace.single j 1) := by
  ext z
  let e := EuclideanSpace.equiv (Fin n) ℂ
  rw [partialDerivE, TauCeti.partialDeriv_apply, e.symm.comp_right_fderiv]
  simp [e]

private lemma partialDerivE_apply {n : ℕ} (j : Fin n) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    partialDerivE j f z = fderiv ℂ f z (EuclideanSpace.single j 1) :=
  congrFun (partialDerivE_def j f) z

@[simp] theorem partialDerivE_const {n : ℕ} (j : Fin n) (c : ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    partialDerivE j (fun _ ↦ c) z = 0 := by simp [partialDerivE_apply]

theorem partialDerivE_add {n : ℕ} (j : Fin n) {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    partialDerivE j (fun w ↦ f w + g w) z = partialDerivE j f z + partialDerivE j g z := by
  simp [partialDerivE_apply, fderiv_fun_add hf hg]

theorem partialDerivE_const_mul {n : ℕ} (j : Fin n) (c : ℂ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    partialDerivE j (fun w ↦ c * f w) z = c * partialDerivE j f z := by
  have hsmul : (fun w ↦ c * f w) = c • f := rfl
  simp [partialDerivE_apply, hsmul, fderiv_const_smul_field]

theorem partialDerivE_sub {n : ℕ} (j : Fin n) {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    partialDerivE j (fun w ↦ f w - g w) z = partialDerivE j f z - partialDerivE j g z := by
  simp [partialDerivE_apply, fderiv_fun_sub hf hg]

theorem partialDerivE_congr {n : ℕ} (j : Fin n) {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (h : f =ᶠ[𝓝 z] g) :
    partialDerivE j f z = partialDerivE j g z := by simp only [partialDerivE_apply, h.fderiv_eq]

private lemma iterate_partialDerivE_const_mul {n : ℕ} (j : Fin n) (m : ℕ) (c : ℂ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    (partialDerivE j)^[m] (fun w ↦ c * f w) z = c * (partialDerivE j)^[m] f z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply',
      show (partialDerivE j)^[m] (fun w ↦ c * f w) = fun w ↦ c * (partialDerivE j)^[m] f w
        from funext ih, partialDerivE_const_mul]

private lemma differentiableOn_fderiv_of_isOpen {n : ℕ} {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fderiv ℂ f) U :=
  ((hf.contDiffOn_of_finiteDimensional (n := 2) hU).fderiv_of_isOpen hU
    (by norm_num)).differentiableOn one_ne_zero

/-- Coordinate partial derivatives preserve holomorphicity on open sets. -/
theorem differentiableOn_partialDerivE {n : ℕ} (j : Fin n) {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (partialDerivE j f) U := by
  rw [partialDerivE_def]
  exact (differentiableOn_fderiv_of_isOpen hU hf).clm_apply (differentiableOn_const _)

/-- Coordinate partial derivatives preserve entireness. -/
theorem differentiable_partialDerivE {n : ℕ} (j : Fin n) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : Differentiable ℂ f) : Differentiable ℂ (partialDerivE j f) := by
  rw [← differentiableOn_univ] at hf ⊢; exact differentiableOn_partialDerivE j isOpen_univ hf

/-- Iterated single-coordinate partial derivatives preserve holomorphicity on open sets. -/
theorem differentiableOn_iterate_partialDerivE {n : ℕ} (j : Fin n) (m : ℕ)
    {U : Set (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ ((partialDerivE j)^[m] f) U := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [iterate_succ_apply']; exact differentiableOn_partialDerivE j hU ih

/-- Symmetry of mixed coordinate partial derivatives for holomorphic functions on open sets. -/
theorem partialDerivE_comm {n : ℕ} (i j : Fin n) {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) :
    partialDerivE i (partialDerivE j f) z = partialDerivE j (partialDerivE i f) z := by
  have hfd : DifferentiableAt ℂ (fderiv ℂ f) z :=
    (differentiableOn_fderiv_of_isOpen hU hf z hz).differentiableAt (hU.mem_nhds hz)
  have key (k l : Fin n) : partialDerivE k (partialDerivE l f) z =
      fderiv ℂ (fderiv ℂ f) z (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
    rw [partialDerivE_apply, partialDerivE_def l f, fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact ((hf.contDiffOn_of_finiteDimensional (n := 2) hU).contDiffAt
    (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp) _ _

/-- Expansion of `fderiv ℂ f z v` in terms of coordinate partial derivatives. -/
theorem fderiv_apply_eq_sum_partialDerivE {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z v : EuclideanSpace ℂ (Fin n)) :
    fderiv ℂ f z v = ∑ j : Fin n, v j * partialDerivE j f z := by
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℂ) := by
    ext i; simp [Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, partialDerivE_apply]

/-- Affine chain rule for coordinate partial derivatives along `u ↦ a + c • u`. -/
theorem partialDerivE_comp_affine {n : ℕ} (j : Fin n) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    {a w : EuclideanSpace ℂ (Fin n)} (c : ℂ) (hf : DifferentiableAt ℂ f (a + c • w)) :
    partialDerivE j (fun u ↦ f (a + c • u)) w = c * partialDerivE j f (a + c • w) := by
  have haff : HasFDerivAt (fun u : EuclideanSpace ℂ (Fin n) ↦ a + c • u)
      (c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))) w := by
    simpa using ((hasFDerivAt_id w).const_smul c).const_add a
  have hcomp : HasFDerivAt (fun u ↦ f (a + c • u))
      ((fderiv ℂ f (a + c • w)).comp (c • ContinuousLinearMap.id ℂ _)) w :=
    hf.hasFDerivAt.comp w haff
  rw [partialDerivE_apply, hcomp.fderiv]; simp [partialDerivE_apply]

/-- Derivative of a holomorphic function along an exponential ray `ζ ↦ exp (ρ * ζ) • z`. -/
theorem deriv_comp_exp_smul_eq_sum_partialDerivE {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} {ρ η : ℂ}
    (hf : DifferentiableAt ℂ f (Complex.exp (ρ * η) • z)) :
    deriv (fun ζ : ℂ ↦ f (Complex.exp (ρ * ζ) • z)) η =
      ρ * ∑ j : Fin n, (Complex.exp (ρ * η) • z) j *
        partialDerivE j f (Complex.exp (ρ * η) • z) := by
  have hexp : HasDerivAt (fun ζ : ℂ ↦ Complex.exp (ρ * ζ)) (ρ * Complex.exp (ρ * η)) η := by
    simpa [mul_comm] using ((hasDerivAt_id η).const_mul ρ).cexp
  have hcomp : HasDerivAt (fun ζ : ℂ ↦ f (Complex.exp (ρ * ζ) • z))
      (fderiv ℂ f (Complex.exp (ρ * η) • z) ((ρ * Complex.exp (ρ * η)) • z)) η :=
    hf.hasFDerivAt.comp_hasDerivAt η (hexp.smul_const z)
  rw [hcomp.deriv, mul_smul, ContinuousLinearMap.map_smul, smul_eq_mul,
    fderiv_apply_eq_sum_partialDerivE]

/-- Locally uniform convergence of holomorphic functions implies locally uniform convergence of
every coordinate partial derivative. -/
theorem tendstoLocallyUniformlyOn_partialDerivE {n : ℕ} (j : Fin n)
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) U) (hconv : TendstoLocallyUniformlyOn F g atTop U) :
    TendstoLocallyUniformlyOn (fun t ↦ partialDerivE j (F t)) (partialDerivE j g) atTop U := by
  have hfd := Complex.tendstoLocallyUniformlyOn_fderiv hU (Eventually.of_forall hF) hconv
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hfd ⊢
  intro K hKU hK
  have hunif := Metric.tendstoUniformlyOn_iff.mp (hfd K hKU hK)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hunif ε hε] with t ht z hz
  have hnorm_e : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by simp
  have hsub : partialDerivE j g z - partialDerivE j (F t) z =
      (fderiv ℂ g z - fderiv ℂ (F t) z) (EuclideanSpace.single j 1) := by
    simp [partialDerivE_apply]
  rw [dist_eq_norm, hsub]
  calc ‖(fderiv ℂ g z - fderiv ℂ (F t) z) (EuclideanSpace.single j 1)‖
      ≤ ‖fderiv ℂ g z - fderiv ℂ (F t) z‖ * ‖EuclideanSpace.single j (1 : ℂ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = dist (fderiv ℂ g z) (fderiv ℂ (F t) z) := by rw [hnorm_e, mul_one, dist_eq_norm]
    _ < ε := ht z hz

end PartialDerivE

/-! ### 2. Multi-Index Partial Derivatives -/

section MultiPartialDeriv

/-- Total order `∑ j, I j` of a multi-index `I : Fin n → ℕ`. -/
def multiIndexOrder {n : ℕ} (I : Fin n → ℕ) : ℕ := ∑ j : Fin n, I j

theorem multiIndexOrder_def {n : ℕ} (I : Fin n → ℕ) :
    multiIndexOrder I = ∑ j : Fin n, I j := rfl

@[simp] theorem multiIndexOrder_zero (n : ℕ) : multiIndexOrder (0 : Fin n → ℕ) = 0 := by
  simp [multiIndexOrder]

@[simp] theorem multiIndexOrder_single {n : ℕ} (j : Fin n) (m : ℕ) :
    multiIndexOrder (Pi.single j m) = m := by simp [multiIndexOrder]

@[simp] theorem multiIndexOrder_add {n : ℕ} (I J : Fin n → ℕ) :
    multiIndexOrder (I + J) = multiIndexOrder I + multiIndexOrder J := by
  simp [multiIndexOrder, Finset.sum_add_distrib]

/-- The multi-index partial derivative `D^I f` on `EuclideanSpace ℂ (Fin n)`, delegating to
`Complex.multiPartialDeriv` via `EuclideanSpace.equiv (Fin n) ℂ`. -/
public noncomputable abbrev multiPartialDeriv {n : ℕ} (I : Fin n → ℕ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  Complex.multiPartialDeriv I (f ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm)
    (EuclideanSpace.equiv (Fin n) ℂ z)

private noncomputable def foldPD {n : ℕ} (l : List (Fin n)) (I : Fin n → ℕ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) : EuclideanSpace ℂ (Fin n) → ℂ :=
  l.foldr (fun j g ↦ (partialDerivE j)^[I j] g) f

private lemma foldPD_cons {n : ℕ} (k : Fin n) (l : List (Fin n)) (I : Fin n → ℕ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    foldPD (k :: l) I f = (partialDerivE k)^[I k] (foldPD l I f) := rfl

private lemma iterate_partialDerivE_comp_symm {n : ℕ} (j : Fin n) (k : ℕ)
    (g : EuclideanSpace ℂ (Fin n) → ℂ) :
    ((partialDerivE j)^[k] g) ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm =
      (TauCeti.partialDeriv j)^[k] (g ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply, iterate_succ_apply, ih]
    have h1 : partialDerivE j g ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm =
        TauCeti.partialDeriv j (g ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm) := by
      ext w
      dsimp only [Function.comp_apply, partialDerivE]
      rw [(EuclideanSpace.equiv (Fin n) ℂ).apply_symm_apply]
    rw [h1]

private lemma foldPD_comp_symm {n : ℕ} (l : List (Fin n)) (I : Fin n → ℕ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    (foldPD l I f) ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm =
      l.foldr (fun j F ↦ (TauCeti.partialDeriv j)^[I j] F)
        (f ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [foldPD_cons, List.foldr_cons, iterate_partialDerivE_comp_symm, ih]

private lemma multiPartialDeriv_eq_foldPD {n : ℕ} (I : Fin n → ℕ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    multiPartialDeriv I f = foldPD (List.finRange n) I f := by
  ext z
  dsimp only [multiPartialDeriv]
  rw [Complex.multiPartialDeriv_def, ← foldPD_comp_symm]
  exact congrArg (foldPD (List.finRange n) I f)
    ((EuclideanSpace.equiv (Fin n) ℂ).symm_apply_apply z)

private lemma multiPartialDeriv_apply_eq_foldPD {n : ℕ} (I : Fin n → ℕ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    multiPartialDeriv I f z = foldPD (List.finRange n) I f z :=
  congrFun (multiPartialDeriv_eq_foldPD I f) z

private lemma fin_foldr_eq_list_foldr {α : Type*} :
    ∀ (n : ℕ) (step : Fin n → α → α) (init : α),
      Fin.foldr n step init = (List.finRange n).foldr step init
  | 0, _, init => by simp
  | n + 1, step, init => by
    rw [Fin.foldr_succ, List.finRange_succ, List.foldr_cons, List.foldr_map]
    exact congrArg (step 0) (fin_foldr_eq_list_foldr n (fun i ↦ step i.succ) init)

theorem multiPartialDeriv_def {n : ℕ} (I : Fin n → ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    multiPartialDeriv I f = Fin.foldr n (fun j g ↦ (partialDerivE j)^[I j] g) f := by
  rw [multiPartialDeriv_eq_foldPD, foldPD, fin_foldr_eq_list_foldr]

/-- In dimension `n = 2`, `multiPartialDeriv I f` equals
`(partialDerivE 0)^[I 0] ((partialDerivE 1)^[I 1] f)`. -/
theorem multiPartialDeriv_fin_two (I : Fin 2 → ℕ) (f : EuclideanSpace ℂ (Fin 2) → ℂ) :
    multiPartialDeriv I f = (partialDerivE 0)^[I 0] ((partialDerivE 1)^[I 1] f) := by
  rw [multiPartialDeriv_def]; rfl

theorem multiPartialDeriv_zero {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    multiPartialDeriv (0 : Fin n → ℕ) f = f := by
  rw [multiPartialDeriv_eq_foldPD]
  suffices h : ∀ l : List (Fin n), foldPD l 0 f = f from h (List.finRange n)
  intro l; induction l with
  | nil => rfl
  | cons k l ih => rw [foldPD_cons, ih]; simp

theorem multiPartialDeriv_single {n : ℕ} (j : Fin n) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    multiPartialDeriv (Pi.single j 1) f = partialDerivE j f := by
  rw [multiPartialDeriv_eq_foldPD]
  suffices h : ∀ (l : List (Fin n)), l.Nodup →
      foldPD l (Pi.single j 1) f = if j ∈ l then partialDerivE j f else f by
    rw [h (List.finRange n) (List.nodup_finRange n)]; simp
  intro l; induction l with
  | nil => intro _; simp [foldPD]
  | cons k l ih =>
    intro hnodup
    obtain ⟨hk_not, hl⟩ := List.nodup_cons.mp hnodup
    rw [foldPD_cons, ih hl]
    by_cases hkj : k = j
    · subst hkj; simp [hk_not]
    · have hne : j ≠ k := fun h ↦ hkj h.symm
      simp [hkj, hne]

private lemma differentiableOn_foldPD {n : ℕ} (l : List (Fin n)) (I : Fin n → ℕ)
    {U : Set (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : DifferentiableOn ℂ (foldPD l I f) U := by
  induction l with
  | nil => exact hf
  | cons k l ih => rw [foldPD_cons]; exact differentiableOn_iterate_partialDerivE k (I k) hU ih

/-- Every multi-index partial derivative of a holomorphic function on `U` is holomorphic on `U`. -/
theorem differentiableOn_multiPartialDeriv {n : ℕ} (I : Fin n → ℕ)
    {U : Set (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (multiPartialDeriv I f) U := by
  rw [multiPartialDeriv_eq_foldPD]; exact differentiableOn_foldPD (List.finRange n) I hU hf

/-- Every multi-index partial derivative of an entire function is entire. -/
theorem differentiable_multiPartialDeriv {n : ℕ} (I : Fin n → ℕ)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (multiPartialDeriv I f) := by
  rw [← differentiableOn_univ] at hf ⊢; exact differentiableOn_multiPartialDeriv I isOpen_univ hf

private lemma iterate_partialDerivE_congr_on {n : ℕ} (j : Fin n) (m : ℕ)
    {U : Set (EuclideanSpace ℂ (Fin n))} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hU : IsOpen U) (heq : ∀ z ∈ U, f z = g z) :
    ∀ z ∈ U, (partialDerivE j)^[m] f z = (partialDerivE j)^[m] g z := by
  induction m with
  | zero => exact heq
  | succ m ih =>
    intro z hz; rw [iterate_succ_apply', iterate_succ_apply']
    exact partialDerivE_congr j (eventually_of_mem (hU.mem_nhds hz) ih)

private lemma iterate_partialDerivE_comm {n : ℕ} (i j : Fin n) (m : ℕ)
    {U : Set (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ∀ z ∈ U, (partialDerivE i)^[m] (partialDerivE j f) z =
      partialDerivE j ((partialDerivE i)^[m] f) z := by
  induction m with
  | zero => intro z _; rfl
  | succ m ih =>
    intro z hz
    rw [iterate_succ_apply', iterate_succ_apply',
      partialDerivE_congr i (eventually_of_mem (hU.mem_nhds hz) ih)]
    exact partialDerivE_comm i j hU (differentiableOn_iterate_partialDerivE i m hU hf) hz

private lemma foldPD_partialDerivE_comm {n : ℕ} (l : List (Fin n)) (I : Fin n → ℕ) (j : Fin n)
    {U : Set (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ∀ z ∈ U, foldPD l I (partialDerivE j f) z = partialDerivE j (foldPD l I f) z := by
  induction l with
  | nil => intro z _; rfl
  | cons k l ih =>
    intro z hz
    rw [foldPD_cons, foldPD_cons, iterate_partialDerivE_congr_on k (I k) hU ih z hz]
    exact iterate_partialDerivE_comm k j (I k) hU (differentiableOn_foldPD l I hU hf) z hz

/-- Commutativity of `multiPartialDeriv I` and `partialDerivE j` on open sets. -/
theorem multiPartialDeriv_partialDerivE_comm {n : ℕ} (I : Fin n → ℕ) (j : Fin n)
    {U : Set (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ∀ z ∈ U, multiPartialDeriv I (partialDerivE j f) z =
      partialDerivE j (multiPartialDeriv I f) z := by
  intro z hz
  rw [multiPartialDeriv_apply_eq_foldPD, multiPartialDeriv_eq_foldPD]
  exact foldPD_partialDerivE_comm (List.finRange n) I j hU hf z hz

private lemma foldPD_eq_of_forall_mem {n : ℕ} (l : List (Fin n)) {I J : Fin n → ℕ}
    (hIJ : ∀ k ∈ l, I k = J k) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    foldPD l I f = foldPD l J f := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [foldPD_cons, foldPD_cons, hIJ k List.mem_cons_self,
      ih (fun x hx ↦ hIJ x (List.mem_cons_of_mem k hx))]

/-- Incrementing the `j`-th coordinate of a multi-index commutes with `partialDerivE j` inside. -/
theorem multiPartialDeriv_add_single' {n : ℕ} (I : Fin n → ℕ) (j : Fin n)
    {U : Set (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) :
    multiPartialDeriv (I + Pi.single j 1) f z =
      multiPartialDeriv I (partialDerivE j f) z := by
  rw [multiPartialDeriv_apply_eq_foldPD, multiPartialDeriv_apply_eq_foldPD]
  suffices h : ∀ (l : List (Fin n)), l.Nodup → j ∈ l →
      ∀ w ∈ U, foldPD l (I + Pi.single j 1) f w = foldPD l I (partialDerivE j f) w from
    h (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j) z hz
  intro l; induction l with
  | nil => intro _ hmem; simp at hmem
  | cons k l ih =>
    intro hnodup hmem w hw
    obtain ⟨hk_not, hl⟩ := List.nodup_cons.mp hnodup
    rw [foldPD_cons, foldPD_cons]
    by_cases hkj : k = j
    · subst hkj
      rw [Pi.add_apply, Pi.single_eq_same, iterate_succ_apply]
      have heq_l : foldPD l (I + Pi.single k 1) f = foldPD l I f :=
        foldPD_eq_of_forall_mem l (fun x hx ↦ by
          have hxk : x ≠ k := fun h ↦ hk_not (h ▸ hx)
          rw [Pi.add_apply, Pi.single_eq_of_ne hxk, add_zero]) f
      rw [heq_l]
      exact (iterate_partialDerivE_congr_on k (I k) hU
        (foldPD_partialDerivE_comm l I k hU hf) w hw).symm
    · have hj_l : j ∈ l := (List.mem_cons.mp hmem).resolve_left (fun h ↦ hkj h.symm)
      rw [Pi.add_apply, Pi.single_eq_of_ne hkj, add_zero]
      exact iterate_partialDerivE_congr_on k (I k) hU (ih hl hj_l) w hw

/-- Incrementing the `j`-th coordinate of a multi-index applies `partialDerivE j` outside. -/
theorem multiPartialDeriv_add_single {n : ℕ} (I : Fin n → ℕ) (j : Fin n)
    {U : Set (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) :
    multiPartialDeriv (I + Pi.single j 1) f z =
      partialDerivE j (multiPartialDeriv I f) z := by
  rw [multiPartialDeriv_add_single' I j hU hf hz,
    multiPartialDeriv_partialDerivE_comm I j hU hf z hz]

private lemma iterate_partialDerivE_comp_affine {n : ℕ} (j : Fin n) (m : ℕ)
    {U : Set (EuclideanSpace ℂ (Fin n))} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) (a : EuclideanSpace ℂ (Fin n)) (c : ℂ) :
    ∀ w : EuclideanSpace ℂ (Fin n), a + c • w ∈ U →
      (partialDerivE j)^[m] (fun u ↦ g (a + c • u)) w =
        c ^ m * (partialDerivE j)^[m] g (a + c • w) := by
  have hV : IsOpen ((fun u : EuclideanSpace ℂ (Fin n) ↦ a + c • u) ⁻¹' U) :=
    hU.preimage (continuous_const.add (continuous_id.const_smul c))
  induction m with
  | zero => intro w _; simp
  | succ m ih =>
    intro w hw
    rw [iterate_succ_apply', iterate_succ_apply',
      partialDerivE_congr j (eventually_of_mem (hV.mem_nhds hw) ih), partialDerivE_const_mul]
    have hdiff_at : DifferentiableAt ℂ ((partialDerivE j)^[m] g) (a + c • w) :=
      (differentiableOn_iterate_partialDerivE j m hU hg _ hw).differentiableAt (hU.mem_nhds hw)
    rw [partialDerivE_comp_affine j c hdiff_at, ← mul_assoc, ← pow_succ]

/-- Affine scaling law for multi-index partial derivatives. -/
theorem multiPartialDeriv_comp_affine {n : ℕ} (I : Fin n → ℕ)
    {U : Set (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {a w : EuclideanSpace ℂ (Fin n)}
    (c : ℂ) (hw : a + c • w ∈ U) :
    multiPartialDeriv I (fun u ↦ f (a + c • u)) w =
      c ^ multiIndexOrder I * multiPartialDeriv I f (a + c • w) := by
  rw [multiPartialDeriv_apply_eq_foldPD, multiPartialDeriv_apply_eq_foldPD]
  have hV : IsOpen ((fun y : EuclideanSpace ℂ (Fin n) ↦ a + c • y) ⁻¹' U) :=
    hU.preimage (continuous_const.add (continuous_id.const_smul c))
  suffices h : ∀ (l : List (Fin n)), ∀ u : EuclideanSpace ℂ (Fin n), a + c • u ∈ U →
      foldPD l I (fun y ↦ f (a + c • y)) u = c ^ (l.map I).sum * foldPD l I f (a + c • u) by
    have hsum : ((List.finRange n).map I).sum = multiIndexOrder I := by
      rw [← Fin.sum_univ_def, multiIndexOrder_def]
    simpa [hsum] using h (List.finRange n) w hw
  intro l; induction l with
  | nil => intro u _; simp [foldPD]
  | cons k l ih =>
    intro u hu
    rw [foldPD_cons, foldPD_cons, List.map_cons, List.sum_cons]
    have hcongr : ∀ y ∈ (fun y : EuclideanSpace ℂ (Fin n) ↦ a + c • y) ⁻¹' U,
        foldPD l I (fun x ↦ f (a + c • x)) y =
          c ^ (l.map I).sum * foldPD l I f (a + c • y) := fun y hy ↦ ih y hy
    rw [iterate_partialDerivE_congr_on k (I k) hV hcongr u hu,
      iterate_partialDerivE_const_mul,
      iterate_partialDerivE_comp_affine k (I k) hU (differentiableOn_foldPD l I hU hf) a c u hu]
    ring

private lemma tendstoLocallyUniformlyOn_iterate_partialDerivE {n : ℕ} (j : Fin n) (m : ℕ)
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) U) (hconv : TendstoLocallyUniformlyOn F g atTop U) :
    TendstoLocallyUniformlyOn (fun t ↦ (partialDerivE j)^[m] (F t))
      ((partialDerivE j)^[m] g) atTop U := by
  induction m with
  | zero => exact hconv
  | succ m ih =>
    simp_rw [iterate_succ_apply']
    exact tendstoLocallyUniformlyOn_partialDerivE j hU
      (fun t ↦ differentiableOn_iterate_partialDerivE j m hU (hF t)) ih

/-- Locally uniform convergence of holomorphic functions implies locally uniform convergence of
every multi-index partial derivative. -/
theorem tendstoLocallyUniformlyOn_multiPartialDeriv {n : ℕ} (I : Fin n → ℕ)
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) U) (hconv : TendstoLocallyUniformlyOn F g atTop U) :
    TendstoLocallyUniformlyOn (fun t ↦ multiPartialDeriv I (F t))
      (multiPartialDeriv I g) atTop U := by
  simp_rw [multiPartialDeriv_eq_foldPD]
  induction (List.finRange n) with
  | nil => exact hconv
  | cons k l ih =>
    simp_rw [foldPD_cons]
    exact tendstoLocallyUniformlyOn_iterate_partialDerivE k (I k) hU
      (fun t ↦ differentiableOn_foldPD l I hU (hF t)) ih

/-- General finite-sum expansion of radial iterated derivatives `d^m/dt^m H(t • w)` in terms
of multi-index partial derivatives of order `m`. -/
theorem iteratedDeriv_ray_eq_sum_multiPartialDeriv {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {H : EuclideanSpace ℂ (Fin n) → ℂ} (hH : DifferentiableOn ℂ H U)
    (m : ℕ) (w : EuclideanSpace ℂ (Fin n)) :
    ∃ c : (Fin n → ℕ) → ℂ,
      (∀ I, multiIndexOrder I ≠ m → c I = 0) ∧
      ∀ μ : ℂ, μ • w ∈ U →
        iteratedDeriv m (fun t : ℂ ↦ H (t • w)) μ =
          ∑ I ∈ Finset.Iic (fun _ ↦ m), c I * multiPartialDeriv I H (μ • w) := by
  induction m with
  | zero =>
    refine ⟨fun I ↦ if I = 0 then 1 else 0,
      fun I hI ↦ by simp [show I ≠ 0 from fun h ↦ by simp [h] at hI], fun μ _ ↦ ?_⟩
    have hIic : Finset.Iic (fun _ : Fin n ↦ (0 : ℕ)) = {0} := by
      ext I; simp only [Finset.mem_Iic, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun i ↦ Nat.eq_zero_of_le_zero (h i), fun h i ↦ by simp [h]⟩
    simp only [hIic, Finset.sum_singleton, ↓reduceIte, one_mul, iteratedDeriv_zero]
    rw [multiPartialDeriv_zero]
  | succ m ih =>
    obtain ⟨c, hc_zero, hc_eq⟩ := ih
    let c' : (Fin n → ℕ) → ℂ := fun J ↦
      ∑ I ∈ Finset.Iic (fun _ ↦ m), ∑ j : Fin n,
        if I + Pi.single j 1 = J then c I * w j else 0
    refine ⟨c', fun J hJ ↦ Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_,
      fun μ hμ ↦ ?_⟩
    · split_ifs with hIJ
      · have hne : multiIndexOrder I ≠ m := fun hm ↦ hJ <| by
          rw [← hIJ, multiIndexOrder_add, multiIndexOrder_single, hm]
        simp [hc_zero I hne]
      · rfl
    · have hV : IsOpen ((fun t : ℂ ↦ t • w) ⁻¹' U) :=
        hU.preimage (continuous_id.smul continuous_const)
      have hev : iteratedDeriv m (fun t : ℂ ↦ H (t • w)) =ᶠ[𝓝 μ]
          fun t : ℂ ↦ ∑ I ∈ Finset.Iic (fun _ ↦ m), c I * multiPartialDeriv I H (t • w) :=
        eventually_of_mem (hV.mem_nhds hμ) hc_eq
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hhas : HasDerivAt
          (fun t : ℂ ↦ ∑ I ∈ Finset.Iic (fun _ ↦ m), c I * multiPartialDeriv I H (t • w))
          (∑ I ∈ Finset.Iic (fun _ ↦ m),
            c I * ∑ j : Fin n, w j * multiPartialDeriv (I + Pi.single j 1) H (μ • w)) μ := by
        refine HasDerivAt.fun_sum fun I _ ↦ ?_
        have hDI : DifferentiableAt ℂ (multiPartialDeriv I H) (μ • w) :=
          (differentiableOn_multiPartialDeriv I hU hH _ hμ).differentiableAt (hU.mem_nhds hμ)
        have hline : HasDerivAt (fun t : ℂ ↦ t • w) w μ := by
          simpa using (hasDerivAt_id μ).smul_const w
        have hcomp : HasDerivAt (fun t : ℂ ↦ multiPartialDeriv I H (t • w))
            (fderiv ℂ (multiPartialDeriv I H) (μ • w) w) μ :=
          HasFDerivAt.comp_hasDerivAt (l := multiPartialDeriv I H) (f := fun t : ℂ ↦ t • w)
            μ hDI.hasFDerivAt hline
        have hval : fderiv ℂ (multiPartialDeriv I H) (μ • w) w =
            ∑ j : Fin n, w j * multiPartialDeriv (I + Pi.single j 1) H (μ • w) := by
          rw [fderiv_apply_eq_sum_partialDerivE]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [multiPartialDeriv_add_single I j hU hH hμ]
        exact hval ▸ hcomp.const_mul (c I)
      rw [hhas.deriv]
      dsimp only [c']
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem : I + Pi.single j 1 ∈ Finset.Iic (fun _ ↦ m + 1) := by
        rw [Finset.mem_Iic] at hI ⊢
        intro i; have hi : I i ≤ m := hI i; dsimp only [Pi.add_apply]
        by_cases hij : i = j
        · subst hij; simp; omega
        · simp [hij]; omega
      symm
      refine (Finset.sum_eq_single (I + Pi.single j 1) (fun x _ hne ↦ ?_)
        (fun hnot ↦ absurd hmem hnot)).trans ?_
      · simp [hne.symm]
      · simp; ring

/-- Vanishing of all multi-index partial derivatives of order `m` at `μ • w` forces the `m`-th
radial iterated derivative `(t ↦ H (t • w))` to vanish at `μ`. -/
theorem iteratedDeriv_ray_eq_zero_of_multiPartialDeriv_eq_zero {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {H : EuclideanSpace ℂ (Fin n) → ℂ} (hH : DifferentiableOn ℂ H U)
    {w : EuclideanSpace ℂ (Fin n)} {μ : ℂ} (hμ : μ • w ∈ U) (m : ℕ)
    (hzero : ∀ I : Fin n → ℕ, multiIndexOrder I = m → multiPartialDeriv I H (μ • w) = 0) :
    iteratedDeriv m (fun t : ℂ ↦ H (t • w)) μ = 0 := by
  obtain ⟨c, hc_zero, hc_eq⟩ := iteratedDeriv_ray_eq_sum_multiPartialDeriv hU hH m w
  rw [hc_eq μ hμ]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  by_cases hI : multiIndexOrder I = m
  · simp [hzero I hI]
  · simp [hc_zero I hI]

end MultiPartialDeriv

/-! ### 3. Total Derivative and Iterated Total Derivatives -/

section TotalDeriv

/-- The total derivative `D_* f(z) = Df(z)(z)` on `EuclideanSpace ℂ (Fin n)`. -/
public noncomputable abbrev totalDeriv {n : ℕ} :
    (EuclideanSpace ℂ (Fin n) → ℂ) → EuclideanSpace ℂ (Fin n) → ℂ :=
  Complex.radialDeriv

theorem totalDeriv_def {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    totalDeriv f = fun z ↦ fderiv ℂ f z z :=
  Complex.radialDeriv_def f

theorem totalDeriv_apply {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    totalDeriv f z = fderiv ℂ f z z :=
  Complex.radialDeriv_apply f z

/-- The `l`-th iterated total derivative `D_*^l f` on `EuclideanSpace ℂ (Fin n)`. -/
public noncomputable abbrev iterTotalDeriv {n : ℕ} (l : ℕ) :
    (EuclideanSpace ℂ (Fin n) → ℂ) → EuclideanSpace ℂ (Fin n) → ℂ :=
  (Complex.radialDeriv (n := n))^[l]

theorem iterTotalDeriv_def {n : ℕ} (l : ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    iterTotalDeriv l f = totalDeriv^[l] f := rfl

@[simp] theorem iterTotalDeriv_zero {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    iterTotalDeriv 0 f = f := rfl

@[simp] theorem iterTotalDeriv_succ {n : ℕ} (l : ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    iterTotalDeriv (l + 1) f = totalDeriv (iterTotalDeriv l f) := iterate_succ_apply' totalDeriv l f

/-- Coordinate expansion `D_* f(z) = ∑ j, z_j ∂_{z_j} f(z)`. -/
theorem totalDeriv_eq_sum_partialDerivE {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    totalDeriv f z = ∑ j : Fin n, z j * partialDerivE j f z := by
  rw [totalDeriv_apply, fderiv_apply_eq_sum_partialDerivE f z z]

theorem totalDeriv_zero_point {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    totalDeriv f 0 = 0 :=
  Complex.radialDeriv_at_zero f

theorem totalDeriv_add {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    totalDeriv (fun w ↦ f w + g w) z = totalDeriv f z + totalDeriv g z :=
  Complex.radialDeriv_add hf hg

theorem totalDeriv_const_mul {n : ℕ} (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : totalDeriv (fun w ↦ c * f w) z = c * totalDeriv f z :=
  Complex.radialDeriv_const_mul c f z

theorem totalDeriv_sub {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    totalDeriv (fun w ↦ f w - g w) z = totalDeriv f z - totalDeriv g z :=
  Complex.radialDeriv_sub hf hg

theorem totalDeriv_congr {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (h : f =ᶠ[𝓝 z] g) : totalDeriv f z = totalDeriv g z := by
  simp only [totalDeriv_apply, h.fderiv_eq]

/-- The total derivative of a holomorphic function on `U` is holomorphic on `U`. -/
theorem differentiableOn_totalDeriv {n : ℕ} {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (totalDeriv f) U :=
  Complex.differentiableOn_radialDeriv hU hf

/-- Every iterated total derivative of a holomorphic function on `U` is holomorphic on `U`. -/
theorem differentiableOn_iterTotalDeriv {n : ℕ} (l : ℕ) {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (iterTotalDeriv l f) U :=
  Complex.differentiableOn_iterate_radialDeriv hU hf l

/-- The total derivative of an entire function is entire. -/
theorem differentiable_totalDeriv {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : Differentiable ℂ f) : Differentiable ℂ (totalDeriv f) := by
  rw [← differentiableOn_univ] at hf ⊢; exact differentiableOn_totalDeriv isOpen_univ hf

/-- Every iterated total derivative of an entire function is entire. -/
theorem differentiable_iterTotalDeriv {n : ℕ} (l : ℕ) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : Differentiable ℂ f) : Differentiable ℂ (iterTotalDeriv l f) := by
  rw [← differentiableOn_univ] at hf ⊢; exact differentiableOn_iterTotalDeriv l isOpen_univ hf

/-- Locally uniform convergence of holomorphic functions implies locally uniform convergence of
their total derivatives. -/
theorem tendstoLocallyUniformlyOn_totalDeriv {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) U) (hconv : TendstoLocallyUniformlyOn F g atTop U) :
    TendstoLocallyUniformlyOn (fun t ↦ totalDeriv (F t)) (totalDeriv g) atTop U := by
  have hfd := Complex.tendstoLocallyUniformlyOn_fderiv hU (Eventually.of_forall hF) hconv
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hfd ⊢
  intro K hKU hK
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hunif := Metric.tendstoUniformlyOn_iff.mp (hfd K hKU hK)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hunif (ε / M) (div_pos hε hM_pos)] with t ht z hz
  have hsub : totalDeriv g z - totalDeriv (F t) z = (fderiv ℂ g z - fderiv ℂ (F t) z) z := by
    simp
  rw [dist_eq_norm, hsub]
  calc ‖(fderiv ℂ g z - fderiv ℂ (F t) z) z‖
      ≤ ‖fderiv ℂ g z - fderiv ℂ (F t) z‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℂ g z - fderiv ℂ (F t) z‖ * M :=
        mul_le_mul_of_nonneg_left ((hM₀ z hz).trans (le_max_left M₀ 1)) (norm_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using ht z hz) hM_pos
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- Locally uniform convergence of holomorphic functions implies locally uniform convergence of
every iterated total derivative. -/
theorem tendstoLocallyUniformlyOn_iterTotalDeriv {n : ℕ} (l : ℕ)
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) U) (hconv : TendstoLocallyUniformlyOn F g atTop U) :
    TendstoLocallyUniformlyOn (fun t ↦ iterTotalDeriv l (F t)) (iterTotalDeriv l g) atTop U := by
  induction l with
  | zero => exact hconv
  | succ l ih =>
    simp_rw [iterTotalDeriv_succ]
    exact tendstoLocallyUniformlyOn_totalDeriv hU
      (fun t ↦ differentiableOn_iterTotalDeriv l hU (hF t)) ih

/-- Radial scaling invariance of `totalDeriv`. -/
theorem totalDeriv_comp_smul {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (c : ℂ) (hf : DifferentiableAt ℂ f (c • z)) :
    totalDeriv (fun w ↦ f (c • w)) z = totalDeriv f (c • z) := by
  have hsmul : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ c • w)
      (c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))) z :=
    (hasFDerivAt_id z).const_smul c
  have hcomp : HasFDerivAt (fun w ↦ f (c • w))
      ((fderiv ℂ f (c • z)).comp (c • ContinuousLinearMap.id ℂ _)) z :=
    hf.hasFDerivAt.comp z hsmul
  rw [totalDeriv_apply, totalDeriv_apply, hcomp.fderiv]; simp

/-- Radial scaling invariance of `iterTotalDeriv`. -/
theorem iterTotalDeriv_comp_smul {n : ℕ} (l : ℕ) {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {z : EuclideanSpace ℂ (Fin n)} (c : ℂ) (hz : c • z ∈ U) :
    iterTotalDeriv l (fun w ↦ f (c • w)) z = iterTotalDeriv l f (c • z) := by
  have hV : IsOpen ((fun w : EuclideanSpace ℂ (Fin n) ↦ c • w) ⁻¹' U) :=
    hU.preimage (continuous_id.const_smul c)
  induction l generalizing z with
  | zero => rfl
  | succ l ih =>
    rw [iterTotalDeriv_succ, iterTotalDeriv_succ,
      totalDeriv_congr (eventually_of_mem (hV.mem_nhds hz) fun _ hw ↦ ih hw)]
    exact totalDeriv_comp_smul c
      ((differentiableOn_iterTotalDeriv l hU hf _ hz).differentiableAt (hU.mem_nhds hz))

/-- Derivative of `ζ ↦ f (exp (ρ * ζ) • z)` in terms of `totalDeriv`. -/
theorem deriv_comp_exp_smul {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} {ρ η : ℂ}
    (hf : DifferentiableAt ℂ f (Complex.exp (ρ * η) • z)) :
    deriv (fun ζ : ℂ ↦ f (Complex.exp (ρ * ζ) • z)) η =
      ρ * totalDeriv f (Complex.exp (ρ * η) • z) := by
  rw [deriv_comp_exp_smul_eq_sum_partialDerivE hf, totalDeriv_eq_sum_partialDerivE]

/-- Exponential ray identity for iterated derivatives:
`d^m/dζ^m [f (exp (ρ * ζ) • z)]|_{ζ = η} = ρ^m * D_*^m f (exp (ρ * η) • z)`. -/
theorem iteratedDeriv_exp_ray {n : ℕ} (m : ℕ) {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {z : EuclideanSpace ℂ (Fin n)} {ρ η : ℂ} (hη : Complex.exp (ρ * η) • z ∈ U) :
    iteratedDeriv m (fun ζ : ℂ ↦ f (Complex.exp (ρ * ζ) • z)) η =
      ρ ^ m * iterTotalDeriv m f (Complex.exp (ρ * η) • z) := by
  have hV : IsOpen ((fun ζ : ℂ ↦ Complex.exp (ρ * ζ) • z) ⁻¹' U) :=
    hU.preimage ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      continuous_const)
  induction m generalizing η with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    have hev : iteratedDeriv m (fun ζ : ℂ ↦ f (Complex.exp (ρ * ζ) • z)) =ᶠ[𝓝 η]
        fun ζ : ℂ ↦ ρ ^ m * iterTotalDeriv m f (Complex.exp (ρ * ζ) • z) :=
      eventually_of_mem (hV.mem_nhds hη) fun _ hζ ↦ ih hζ
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hdiff_at : DifferentiableAt ℂ (iterTotalDeriv m f) (Complex.exp (ρ * η) • z) :=
      (differentiableOn_iterTotalDeriv m hU hf _ hη).differentiableAt (hU.mem_nhds hη)
    have hray_diff : DifferentiableAt ℂ
        (fun ζ : ℂ ↦ iterTotalDeriv m f (Complex.exp (ρ * ζ) • z)) η :=
      hdiff_at.comp η ((Complex.differentiable_exp.comp (differentiable_id.const_mul ρ)).smul_const
        z η)
    rw [deriv_const_mul _ hray_diff, deriv_comp_exp_smul hdiff_at, iterTotalDeriv_succ,
      ← mul_assoc, ← pow_succ]

end TotalDeriv

/-! ### 4. Total Differential Monomials and Linear Differential Polynomials -/

section TotalDiffPoly

/-- The total differential monomial `∏ j : Fin k, (D_*^{j+1} f(z)) ^ (m j)`. -/
noncomputable def totalDiffMonomial {n k : ℕ} (m : Fin k → ℕ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∏ j : Fin k, iterTotalDeriv (j.1 + 1) f z ^ m j

theorem totalDiffMonomial_def {n k : ℕ} (m : Fin k → ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    totalDiffMonomial m f = fun z ↦ ∏ j : Fin k, iterTotalDeriv (j.1 + 1) f z ^ m j := rfl

/-- Degree `∑ j, m j` of a total differential monomial. -/
def totalDiffMonomialDeg {k : ℕ} (m : Fin k → ℕ) : ℕ := ∑ j : Fin k, m j

theorem totalDiffMonomialDeg_def {k : ℕ} (m : Fin k → ℕ) :
    totalDiffMonomialDeg m = ∑ j : Fin k, m j := rfl

/-- Weight `∑ j, (j + 1) * m j` of a total differential monomial. -/
def totalDiffMonomialWeight {k : ℕ} (m : Fin k → ℕ) : ℕ := ∑ j : Fin k, (j.1 + 1) * m j

theorem totalDiffMonomialWeight_def {k : ℕ} (m : Fin k → ℕ) :
    totalDiffMonomialWeight m = ∑ j : Fin k, (j.1 + 1) * m j := rfl

/-- Any total differential monomial of a holomorphic function on `U` is holomorphic on `U`. -/
theorem differentiableOn_totalDiffMonomial {n k : ℕ} (m : Fin k → ℕ)
    {U : Set (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (totalDiffMonomial m f) U := by
  change DifferentiableOn ℂ (fun z ↦ ∏ j ∈ Finset.univ, iterTotalDeriv (j.1 + 1) f z ^ m j) U
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact ((differentiableOn_iterTotalDeriv (a.1 + 1) hU hf).fun_pow (m a)).fun_mul ih

/-- Exponential ray identity for a total differential monomial. -/
theorem totalDiffMonomial_exp_ray {n k : ℕ} (m : Fin k → ℕ)
    {U : Set (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : EuclideanSpace ℂ (Fin n)} {ρ η : ℂ}
    (hη : Complex.exp (ρ * η) • z ∈ U) :
    ρ ^ totalDiffMonomialWeight m * totalDiffMonomial m f (Complex.exp (ρ * η) • z) =
      ∏ j : Fin k, iteratedDeriv (j.1 + 1) (fun ζ : ℂ ↦ f (Complex.exp (ρ * ζ) • z)) η ^ m j := by
  rw [totalDiffMonomial, totalDiffMonomialWeight, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_exp_ray (j.1 + 1) hU hf hη, mul_pow, ← pow_mul]

/-- Monic non-homogeneous total linear differential polynomial
`D_*^l f(z) + ∑_{i < l} α_i(z) D_*^i f(z)`. -/
noncomputable def totalLinearDiffPoly {n l : ℕ} (α : Fin l → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  iterTotalDeriv l f z + ∑ i : Fin l, α i z * iterTotalDeriv i.1 f z

theorem totalLinearDiffPoly_def {n l : ℕ} (α : Fin l → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    totalLinearDiffPoly α f =
      fun z ↦ iterTotalDeriv l f z + ∑ i : Fin l, α i z * iterTotalDeriv i.1 f z := rfl

/-- Exponential ray identity for a monic non-homogeneous total linear differential polynomial. -/
theorem totalLinearDiffPoly_exp_ray {n l : ℕ} (α : Fin l → EuclideanSpace ℂ (Fin n) → ℂ)
    {U : Set (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : EuclideanSpace ℂ (Fin n)} {ρ η : ℂ}
    (hη : Complex.exp (ρ * η) • z ∈ U) :
    ρ ^ l * totalLinearDiffPoly α f (Complex.exp (ρ * η) • z) =
      iteratedDeriv l (fun ζ : ℂ ↦ f (Complex.exp (ρ * ζ) • z)) η +
        ∑ i : Fin l, ρ ^ (l - i.1) * α i (Complex.exp (ρ * η) • z) *
          iteratedDeriv i.1 (fun ζ : ℂ ↦ f (Complex.exp (ρ * ζ) • z)) η := by
  rw [totalLinearDiffPoly, mul_add, iteratedDeriv_exp_ray l hU hf hη, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_exp_ray i.1 hU hf hη]
  calc ρ ^ l * (α i (Complex.exp (ρ * η) • z) * iterTotalDeriv i.1 f (Complex.exp (ρ * η) • z))
      = (ρ ^ (l - i.1) * ρ ^ i.1) * α i (Complex.exp (ρ * η) • z) *
          iterTotalDeriv i.1 f (Complex.exp (ρ * η) • z) := by
        rw [← pow_add, Nat.sub_add_cancel i.2.le, mul_assoc]
    _ = ρ ^ (l - i.1) * α i (Complex.exp (ρ * η) • z) *
          (ρ ^ i.1 * iterTotalDeriv i.1 f (Complex.exp (ρ * η) • z)) := by ring

/-- General non-homogeneous total linear differential polynomial
`∑_{i ≤ k} α_i(z) D_*^i f(z)`. -/
noncomputable def totalLinearDiffPolyGen {n k : ℕ}
    (α : Fin (k + 1) → EuclideanSpace ℂ (Fin n) → ℂ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ i : Fin (k + 1), α i z * iterTotalDeriv i.1 f z

theorem totalLinearDiffPolyGen_def {n k : ℕ}
    (α : Fin (k + 1) → EuclideanSpace ℂ (Fin n) → ℂ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    totalLinearDiffPolyGen α f = fun z ↦ ∑ i : Fin (k + 1), α i z * iterTotalDeriv i.1 f z := rfl

/-- A general non-homogeneous total linear differential polynomial whose top coefficient is
`fun _ ↦ 1` reduces to a monic non-homogeneous total linear differential polynomial. -/
theorem totalLinearDiffPolyGen_monic {n k : ℕ}
    (α : Fin (k + 1) → EuclideanSpace ℂ (Fin n) → ℂ)
    (hα : α (Fin.last k) = fun _ ↦ 1) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    totalLinearDiffPolyGen α f = totalLinearDiffPoly (fun i : Fin k ↦ α i.castSucc) f := by
  ext z
  rw [totalLinearDiffPolyGen, totalLinearDiffPoly, Fin.sum_univ_castSucc, Fin.val_last, hα]
  simp [add_comm]

/-- Appending `fun _ ↦ 1` as the top coefficient of `α` yields a general total linear
differential polynomial equal to `totalLinearDiffPoly α`. -/
theorem totalLinearDiffPolyGen_snoc_one {n k : ℕ}
    (α : Fin k → EuclideanSpace ℂ (Fin n) → ℂ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    totalLinearDiffPolyGen (Fin.snoc α (fun _ ↦ 1)) f = totalLinearDiffPoly α f := by
  rw [totalLinearDiffPolyGen_monic _ (Fin.snoc_last _ _)]
  simp

end TotalDiffPoly

/-! ### 5. Transcendence Under `totalDeriv` vs. `partialDerivE` -/

section Transcendence

/-- Predicate expressing that `f : EuclideanSpace ℂ (Fin n) → ℂ` is given by evaluation of a
multivariate complex polynomial. -/
def IsEntirePolynomial {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, f z = MvPolynomial.eval (fun j ↦ z j) P

theorem isEntirePolynomial_def {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    IsEntirePolynomial f =
      (∃ P : MvPolynomial (Fin n) ℂ, ∀ z, f z = MvPolynomial.eval (fun j ↦ z j) P) := rfl

@[simp, grind =] theorem isEntirePolynomial_iff {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    IsEntirePolynomial f ↔
      ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, f z = MvPolynomial.eval (fun j ↦ z j) P := Iff.rfl

/-- A function `f : EuclideanSpace ℂ (Fin n) → ℂ` is transcendental entire if it is entire
and not a multivariate polynomial. -/
public abbrev IsTranscendentalEntireSCV {n : ℕ}
    (f : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  Complex.IsTranscendentalEntireOn (f ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm)

theorem isTranscendentalEntireSCV_def {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    IsTranscendentalEntireSCV f = (Differentiable ℂ f ∧ ¬ IsEntirePolynomial f) := by
  apply propext
  let e := EuclideanSpace.equiv (Fin n) ℂ
  dsimp only [IsTranscendentalEntireSCV]
  rw [Complex.isTranscendentalEntireOn_iff]
  constructor
  · rintro ⟨hd, hne⟩
    refine ⟨?_, fun ⟨P, hP⟩ ↦ hne P (funext fun w ↦ ?_)⟩
    · have hfn : f = (f ∘ e.symm) ∘ e := funext fun z ↦ by simp [e]
      rw [hfn]
      exact hd.comp e.differentiable
    · simp only [Function.comp_apply]
      rw [hP (e.symm w)]
      rfl
  · rintro ⟨hd, hne⟩
    refine ⟨hd.comp e.symm.differentiable, fun P hP ↦ hne ⟨P, fun z ↦ ?_⟩⟩
    have hz := congrFun hP (e z)
    simp only [Function.comp_apply] at hz
    exact hz

theorem isTranscendentalEntireSCV_iff {n : ℕ}
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    IsTranscendentalEntireSCV f ↔ Differentiable ℂ f ∧ ¬ IsEntirePolynomial f :=
  iff_of_eq (isTranscendentalEntireSCV_def f)

/-- Evaluation of any multivariate complex polynomial on `EuclideanSpace ℂ (Fin n)` is entire. -/
theorem differentiable_mvPolynomial_evalE {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ MvPolynomial.eval (fun j ↦ z j) P) :=
  (MvPolynomial.differentiable_eval P).comp (EuclideanSpace.equiv (Fin n) ℂ).differentiable

/-- Every multivariate polynomial evaluation on `EuclideanSpace ℂ (Fin n)` satisfies
`IsEntirePolynomial`. -/
theorem isEntirePolynomial_mvPolynomial_evalE {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    IsEntirePolynomial (fun z : EuclideanSpace ℂ (Fin n) ↦ MvPolynomial.eval (fun j ↦ z j) P) :=
  ⟨P, fun _ ↦ rfl⟩

private lemma mvPolynomial_eval_zero {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval (fun _ : Fin n ↦ (0 : ℂ)) P = P.coeff 0 := by
  classical
  rw [MvPolynomial.eval_eq]
  have hterm : ∀ d ∈ P.support,
      P.coeff d * ∏ i ∈ d.support, (0 : ℂ) ^ d i = if 0 = d then P.coeff 0 else 0 := by
    intro d _
    by_cases hd : 0 = d
    · subst hd; simp
    · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp (Ne.symm hd)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
      have hprod : ∏ i ∈ d.support, (0 : ℂ) ^ d i = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj) (by simp [hj])
      simp [hd, hprod]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs with h0
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h0).symm

private lemma totalDeriv_mvPolynomial_monomial {n : ℕ} (m : Fin n →₀ ℕ) (a : ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    totalDeriv (fun w : EuclideanSpace ℂ (Fin n) ↦
        MvPolynomial.eval (fun j ↦ w j) (MvPolynomial.monomial m a)) z =
      (∑ j : Fin n, (m j : ℂ)) *
        MvPolynomial.eval (fun j ↦ z j) (MvPolynomial.monomial m a) := by
  let g : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦
    MvPolynomial.eval (fun j ↦ w j) (MvPolynomial.monomial m a)
  have hg_diff := differentiable_mvPolynomial_evalE (MvPolynomial.monomial m a)
  have hline : HasDerivAt (fun t : ℂ ↦ t • z) z (1 : ℂ) := by
    simpa using (hasDerivAt_id (1 : ℂ)).smul_const z
  have hfd : HasFDerivAt g (fderiv ℂ g z) ((1 : ℂ) • z) := by
    rw [one_smul]; exact (hg_diff z).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℂ ↦ g (t • z)) (totalDeriv g z) (1 : ℂ) := by
    simpa [Function.comp_def, totalDeriv_apply] using hfd.comp_hasDerivAt (1 : ℂ) hline
  have hhom : (fun t : ℂ ↦ g (t • z)) =
      fun t : ℂ ↦ t ^ (∑ j : Fin n, m j) * g z := funext fun t ↦ by
    simp only [g, MvPolynomial.eval_monomial, PiLp.smul_apply, smul_eq_mul]
    have hmul : m.prod (fun j e ↦ (t * z j) ^ e) =
        m.prod (fun _ e ↦ t ^ e) * m.prod (fun j e ↦ z j ^ e) := by
      simp_rw [mul_pow]; exact Finsupp.prod_mul
    have ht : m.prod (fun _ e ↦ t ^ e) = t ^ (∑ j : Fin n, m j) := by
      rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
      congr 1; exact Finsupp.sum_fintype m (fun _ e ↦ e) (fun _ ↦ rfl)
    rw [hmul, ht]; ring
  rw [hhom] at hcomp
  simpa [Nat.cast_sum] using
    hcomp.unique (by simpa using (hasDerivAt_pow (∑ j : Fin n, m j) (1 : ℂ)).mul_const (g z))

private lemma totalDeriv_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → EuclideanSpace ℂ (Fin n) → ℂ) {z : EuclideanSpace ℂ (Fin n)}
    (hF : ∀ i ∈ s, DifferentiableAt ℂ (F i) z) :
    totalDeriv (fun w ↦ ∑ i ∈ s, F i w) z = ∑ i ∈ s, totalDeriv (F i) z := by
  have hhas : HasFDerivAt (fun w ↦ ∑ i ∈ s, F i w) (∑ i ∈ s, fderiv ℂ (F i) z) z :=
    HasFDerivAt.fun_sum fun i hi ↦ (hF i hi).hasFDerivAt
  rw [totalDeriv_apply, hhas.fderiv, FunLike.coe_sum, Finset.sum_apply]
  simp only [totalDeriv_apply]

/-- Preservation of transcendence under `totalDeriv` for entire functions on `ℂ^n`. -/
theorem totalDeriv_isTranscendentalEntireSCV {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : IsTranscendentalEntireSCV f) : IsTranscendentalEntireSCV (totalDeriv f) := by
  classical
  rw [isTranscendentalEntireSCV_iff] at hf ⊢
  refine ⟨differentiable_totalDeriv hf.1, fun ⟨P, hP⟩ ↦ hf.2 ?_⟩
  have hP0 : P.coeff 0 = 0 := by
    have h0 := hP 0
    have hzero : (fun j : Fin n ↦ (0 : EuclideanSpace ℂ (Fin n)) j) = fun _ ↦ 0 := rfl
    rw [totalDeriv_zero_point, hzero, mvPolynomial_eval_zero] at h0
    exact h0.symm
  let Q : MvPolynomial (Fin n) ℂ :=
    ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m / ∑ j : Fin n, (m j : ℂ))
  have hQ_td : ∀ z : EuclideanSpace ℂ (Fin n),
      totalDeriv (fun w ↦ MvPolynomial.eval (fun j ↦ w j) Q) z = totalDeriv f z := by
    intro z
    have hfun : (fun w : EuclideanSpace ℂ (Fin n) ↦ MvPolynomial.eval (fun j ↦ w j) Q) =
        fun w ↦ ∑ m ∈ P.support, MvPolynomial.eval (fun j ↦ w j)
          (MvPolynomial.monomial m (P.coeff m / ∑ j : Fin n, (m j : ℂ))) := by
      ext w; simp [Q, map_sum]
    rw [hfun, totalDeriv_finset_sum P.support _ fun m _ ↦ differentiable_mvPolynomial_evalE _ z]
    have hterm : ∀ m ∈ P.support,
        totalDeriv (fun w ↦ MvPolynomial.eval (fun j ↦ w j)
            (MvPolynomial.monomial m (P.coeff m / ∑ j : Fin n, (m j : ℂ)))) z =
          MvPolynomial.eval (fun j ↦ z j) (MvPolynomial.monomial m (P.coeff m)) := by
      intro m hm
      have hm_ne : m ≠ 0 := fun hm0 ↦ MvPolynomial.mem_support_iff.mp hm (hm0 ▸ hP0)
      obtain ⟨j₀, hj₀⟩ := Finsupp.ne_iff.mp hm_ne
      have hsum_pos : 0 < ∑ j : Fin n, m j :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero hj₀)
          (Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))
      have hden_ne : (∑ j : Fin n, (m j : ℂ)) ≠ 0 := by
        rw [show (∑ j : Fin n, (m j : ℂ)) = ((∑ j : Fin n, m j : ℕ) : ℂ) by simp [Nat.cast_sum]]
        exact Nat.cast_ne_zero.mpr hsum_pos.ne'
      rw [totalDeriv_mvPolynomial_monomial]
      simp only [MvPolynomial.eval_monomial]
      rw [← mul_assoc, mul_div_cancel₀ _ hden_ne]
    rw [Finset.sum_congr rfl hterm, hP z]
    conv_rhs => rw [P.as_sum, map_sum]
  let h : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ f z - MvPolynomial.eval (fun j ↦ z j) Q
  have hh_diff : Differentiable ℂ h := hf.1.sub (differentiable_mvPolynomial_evalE Q)
  have hh_td : ∀ z, totalDeriv h z = 0 := fun z ↦ by
    rw [totalDeriv_sub (hf.1 z) (differentiable_mvPolynomial_evalE Q z), hQ_td z, sub_self]
  have hh_const : ∀ z : EuclideanSpace ℂ (Fin n), h z = h 0 := fun z ↦ by
    let γ : ℂ → ℂ := fun t ↦ h (t • z)
    have hγ_diff : Differentiable ℂ γ := hh_diff.comp (differentiable_id.smul_const z)
    have hγ_ne : ∀ t : ℂ, t ≠ 0 → deriv γ t = 0 := fun t ht ↦ by
      have hcomp : HasDerivAt γ (fderiv ℂ h (t • z) z) t :=
        (hh_diff (t • z)).hasFDerivAt.comp_hasDerivAt t
          (by simpa using (hasDerivAt_id t).smul_const z)
      have hscale : z = t⁻¹ • (t • z) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [hcomp.deriv]
      conv_lhs => arg 2; rw [hscale]
      rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← totalDeriv_apply, hh_td, mul_zero]
    have hγ_all : ∀ t : ℂ, deriv γ t = 0 := fun t ↦ by
      by_cases ht : t = 0
      · subst ht
        have hev : deriv γ =ᶠ[𝓝[≠] (0 : ℂ)] fun _ ↦ (0 : ℂ) :=
          eventually_nhdsWithin_of_forall fun s hs ↦ hγ_ne s (Set.mem_compl_singleton_iff.mp hs)
        exact tendsto_nhds_unique
          ((hγ_diff.analyticAt 0).deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' hev.symm)
      · exact hγ_ne t ht
    simpa [γ] using is_const_of_deriv_eq_zero hγ_diff hγ_all 1 0
  refine ⟨Q + MvPolynomial.C (h 0), fun z ↦ ?_⟩
  simp only [map_add, MvPolynomial.eval_C]
  have hz := hh_const z
  dsimp only [h] at hz
  linear_combination hz

private lemma exp_ne_polynomial_eval :
    ¬ ∃ p : Polynomial ℂ, ∀ t : ℂ, Complex.exp t = p.eval t := by
  rintro ⟨p, hp⟩
  have hiter_p : ∀ k : ℕ, ∀ w : ℂ,
      iteratedDeriv k p.eval w = (Polynomial.derivative^[k] p).eval w := fun k ↦ by
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [iteratedDeriv_succ, funext ih, iterate_succ_apply', (Polynomial.derivative^[k] p).deriv]
  have hiter_exp : ∀ k : ℕ, ∀ w : ℂ, iteratedDeriv k Complex.exp w = Complex.exp w := fun k ↦ by
    induction k with
    | zero => intro w; simp
    | succ k ih => intro w; rw [iteratedDeriv_succ, funext ih, Complex.deriv_exp]
  have h1 := congrArg (fun g : ℂ → ℂ ↦ iteratedDeriv (p.natDegree + 1) g 0) (funext hp)
  rw [hiter_exp, Complex.exp_zero, hiter_p,
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self p.natDegree),
    Polynomial.eval_zero] at h1
  exact one_ne_zero h1

/-- On `EuclideanSpace ℂ (Fin 2)`, `f z = exp (z 0) + z 1` is transcendental entire, whereas
`partialDerivE 1 f` is identically `1` (hence polynomial and not transcendental). -/
theorem exists_transcendentalEntireSCV_partialDerivE_not_transcendental :
    ∃ f : EuclideanSpace ℂ (Fin 2) → ℂ,
      IsTranscendentalEntireSCV f ∧ ¬ IsTranscendentalEntireSCV (partialDerivE 1 f) := by
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ Complex.exp (z 0) + z 1
  let e₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj 0
  let e₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj 1
  have hf_diff : Differentiable ℂ f :=
    (Complex.differentiable_exp.comp e₀.differentiable).fun_add e₁.differentiable
  have hf_not_poly : ¬ IsEntirePolynomial f := by
    rintro ⟨P, hP⟩
    have heval_slice : ∀ (Q : MvPolynomial (Fin 2) ℂ) (t : ℂ),
        (MvPolynomial.eval₂ Polynomial.C
          (fun j : Fin 2 ↦ if j = 0 then Polynomial.X else 0) Q).eval t =
          MvPolynomial.eval (fun j : Fin 2 ↦ if j = 0 then t else 0) Q := fun Q t ↦ by
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add A B hA hB => simp [hA, hB]
      | mul_X A i hA =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, map_mul,
          MvPolynomial.eval_X, hA]
        by_cases hi : i = 0 <;> simp [hi]
    refine exp_ne_polynomial_eval
      ⟨MvPolynomial.eval₂ Polynomial.C (fun j : Fin 2 ↦ if j = 0 then Polynomial.X else 0) P,
        fun t ↦ ?_⟩
    have hslice := hP (EuclideanSpace.single (0 : Fin 2) t)
    have hcoord : (fun j : Fin 2 ↦ (EuclideanSpace.single (0 : Fin 2) t) j) =
        fun j : Fin 2 ↦ if j = 0 then t else 0 := by
      ext j; fin_cases j <;> simp
    rw [hcoord, ← heval_slice] at hslice
    simpa [f] using hslice
  have hpd : partialDerivE 1 f = fun _ ↦ (1 : ℂ) := by
    ext z
    have h0 := (Complex.hasDerivAt_exp (z 0)).hasFDerivAt.comp z e₀.hasFDerivAt
    have h1 := e₁.hasFDerivAt (x := z)
    have hfd : fderiv ℂ f z = _ := (h0.add h1).fderiv
    rw [partialDerivE_apply, hfd]
    simp [e₀, e₁]
  refine ⟨f, (isTranscendentalEntireSCV_iff f).mpr ⟨hf_diff, hf_not_poly⟩, fun htr ↦ ?_⟩
  rw [isTranscendentalEntireSCV_iff] at htr
  refine htr.2 ?_
  rw [hpd]
  exact ⟨MvPolynomial.C 1, fun _ ↦ by simp⟩

end Transcendence

end Papers.arxiv_2606_24209
