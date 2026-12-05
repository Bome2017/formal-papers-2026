module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Vedral, Dmitri Kuzmin, "Cell-vertex
   WENO schemes with shock-capturing quadrature for high-order finite element discretizations of
   hyperbolic problems", arXiv:2601.16911, https://arxiv.org/abs/2601.16911. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import PaperLib.NumericalAnalysis.FiniteVolume.TENO
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.RingTheory.MvPolynomial.Basic

import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Foundations for Cell-Vertex WENO Schemes and Shock-Capturing Quadrature

Analytical, polynomial, and differential calculus foundations in Lean with standard Lean axioms for
the cell-vertex WENO finite element framework and quadrature-driven shock capturing of Vedral and
Kuzmin (`arXiv:2601.16911v1`):

1. **Differential operators on $\mathbb{R}^d$**: `coordPartial`, `multiPartial`, `euclidGrad`, and
   `euclidDiv` on `EuclideanSpace ℝ (Fin d)`, with linearity, smoothness, and `fderiv` duality.
2. **Polynomial spaces $\mathbb{P}_p$ and $\mathbb{Q}_p$**: bridges to `MvPolynomial.pderiv` and
   `mvPolyMultiPartial`, smoothness, derivative closure, $\mathbb{P}_p \subseteq \mathbb{Q}_p$, and
   stencil dimensions $\binom{d + p_r}{p_r}$ and $(p_r + 1)^d$.
3. **Exact multivariate Taylor representation**: exact reproduction of every polynomial in
   $\mathbb{P}_p$ (`polyTaylorExpansion_eq_self`) and $\mathbb{Q}_p$
   (`tensorTaylorExpansion_eq_self`) around any point $\mathbf{x}_i \in \mathbb{R}^d$.
4. **Scaled Sobolev and vertex pointwise semi-norms**: `scaledElemSeminorm` (integer exponent
   $2|\mathbf{k}| - d$ via `zpow`) and `pointwiseSeminorm`, with triangle inequalities, $p = 1$
   affine closed forms, and faithfulness modulo constants on $\mathbb{P}_p$.
5. **Smoothness sensor and blended stabilization**: `smoothnessSensor`, `viscosityParam`,
   `lowOrderStabElem`, `highOrderStabElem`, and `blendedStabElem`, with $[0, 1]$ bounds,
   constant-shift invariance, conservation on constants, and single-integral representation.

## Main declarations

* Differential calculus: `Papers.arxiv_2601_16911.coordPartial`,
  `Papers.arxiv_2601_16911.multiPartial`, `Papers.arxiv_2601_16911.euclidGrad`,
  `Papers.arxiv_2601_16911.euclidDiv`, `Papers.arxiv_2601_16911.norm_euclidGrad_sq`,
  `Papers.arxiv_2601_16911.inner_euclidGrad_eq_fderiv`.
* Polynomial spaces: `Papers.arxiv_2601_16911.tensorPolyFunSubmodule`,
  `Papers.arxiv_2601_16911.coordPartial_eval_mvPolynomial`,
  `Papers.arxiv_2601_16911.multiPartial_eval_mvPolynomial`,
  `Papers.arxiv_2601_16911.polyFunSubmodule_le_tensorPolyFunSubmodule`,
  `Papers.arxiv_2601_16911.finrank_polyFunSubmodule_euclidean`,
  `Papers.arxiv_2601_16911.finrank_polyFunSubmodule_mul_factorial`,
  `Papers.arxiv_2601_16911.finrank_tensorPolyFunSubmodule`.
* Taylor & semi-norms: `Papers.arxiv_2601_16911.multiIndexSet`,
  `Papers.arxiv_2601_16911.taylorIndexSet`, `Papers.arxiv_2601_16911.polyTaylorExpansion`,
  `Papers.arxiv_2601_16911.polyTaylorExpansion_eq_self`,
  `Papers.arxiv_2601_16911.tensorTaylorExpansion`,
  `Papers.arxiv_2601_16911.tensorTaylorExpansion_eq_self`,
  `Papers.arxiv_2601_16911.scaledElemSeminorm`, `Papers.arxiv_2601_16911.pointwiseSeminorm`,
  `Papers.arxiv_2601_16911.scaledElemSeminorm_add_le`,
  `Papers.arxiv_2601_16911.pointwiseSeminorm_add_le`,
  `Papers.arxiv_2601_16911.pointwiseSeminorm_one`,
  `Papers.arxiv_2601_16911.scaledElemSeminorm_one_affine`,
  `Papers.arxiv_2601_16911.pointwiseSeminorm_eq_zero_iff_const`,
  `Papers.arxiv_2601_16911.scaledElemSeminorm_eq_zero_iff_const`.
* Smoothness sensor & stabilization: `Papers.arxiv_2601_16911.smoothnessSensor`,
  `Papers.arxiv_2601_16911.smoothnessSensor_mem_Icc`,
  `Papers.arxiv_2601_16911.smoothnessSensor_add_const_right`,
  `Papers.arxiv_2601_16911.viscosityParam`, `Papers.arxiv_2601_16911.lowOrderStabElem`,
  `Papers.arxiv_2601_16911.highOrderStabElem`, `Papers.arxiv_2601_16911.blendedStabElem`,
  `Papers.arxiv_2601_16911.blendedStabElem_eq_simplified`.

## Source correspondence

* `cell_vertex_weno_arxiv.tex`:
  `\label{eq:stab}`, Remark 2,
  `\label{eq:snorm}` (lines 122–208).
* `cell_vertex_weno_arxiv.tex`:
  stencil counts $N_c^{\triangle}, N_c^{\square}$, `\label{eq:pointsnorm}`
  (lines 241–326).

## Formalization Notes

None in the definitions and identities formalized in this module; `pointwiseSeminorm_one` and
`scaledElemSeminorm_one_affine` support `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2601_16911

open MeasureTheory

/-! ### 1. Coordinate and Multi-Index Differential Operators on `EuclideanSpace ℝ (Fin d)` -/
section DifferentialCalculus
variable {d : ℕ}
/-- Euclidean $d$-space $\mathbb{R}^d$. -/
abbrev ESpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Coordinate partial derivative $\partial_{x_i} v(\mathbf{x})$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordPartial (i : Fin d) (v : ESpace d → ℝ) (x : ESpace d) : ℝ :=
  fderiv ℝ v x (EuclideanSpace.single i 1)

/-- Iterated multi-index partial derivative $D^{\mathbf{k}} v$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def multiPartial (k : Fin d → ℕ) (v : ESpace d → ℝ) : ESpace d → ℝ :=
  Fin.foldr d (fun i g ↦ (coordPartial i)^[k i] g) v

/-- Euclidean gradient $\nabla v(\mathbf{x}) \in \mathbb{R}^d$. -/
noncomputable def euclidGrad (v : ESpace d → ℝ) (x : ESpace d) : ESpace d :=
  WithLp.toLp 2 (fun i : Fin d ↦ coordPartial i v x)

/-- Euclidean divergence $\nabla \cdot \mathbf{F}(\mathbf{x}) = \sum_{i=1}^d \partial_{x_i} F_i$. -/
noncomputable def euclidDiv (F : ESpace d → ESpace d) (x : ESpace d) : ℝ :=
  ∑ i : Fin d, coordPartial i (fun y ↦ (F y).ofLp i) x

theorem coordPartial_def (i : Fin d) (v : ESpace d → ℝ) :
    coordPartial i v = fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1) := rfl
@[simp, grind =] theorem coordPartial_apply (i : Fin d) (v : ESpace d → ℝ) (x : ESpace d) :
    coordPartial i v x = fderiv ℝ v x (EuclideanSpace.single i 1) := rfl
theorem multiPartial_def (k : Fin d → ℕ) (v : ESpace d → ℝ) :
    multiPartial k v = Fin.foldr d (fun i g ↦ (coordPartial i)^[k i] g) v := rfl
@[simp, grind =] theorem multiPartial_apply (k : Fin d → ℕ) (v : ESpace d → ℝ) (x : ESpace d) :
    multiPartial k v x = Fin.foldr d (fun i g ↦ (coordPartial i)^[k i] g) v x := rfl
theorem euclidGrad_def (v : ESpace d → ℝ) :
    euclidGrad v = fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ coordPartial i v x) := rfl
@[simp, grind =] theorem euclidGrad_apply (v : ESpace d → ℝ) (x : ESpace d) :
    euclidGrad v x = WithLp.toLp 2 (fun i : Fin d ↦ coordPartial i v x) := rfl
theorem euclidGrad_ofLp_apply (v : ESpace d → ℝ) (x : ESpace d) (i : Fin d) :
    (euclidGrad v x).ofLp i = coordPartial i v x := rfl
theorem euclidDiv_def (F : ESpace d → ESpace d) :
    euclidDiv F = fun x ↦ ∑ i : Fin d, coordPartial i (fun y ↦ (F y).ofLp i) x := rfl
@[simp, grind =] theorem euclidDiv_apply (F : ESpace d → ESpace d) (x : ESpace d) :
    euclidDiv F x = ∑ i : Fin d, coordPartial i (fun y ↦ (F y).ofLp i) x := rfl

private lemma fderiv_const_smul_unconditional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (v : E → ℝ) (x : E) : fderiv ℝ (c • v) x = c • fderiv ℝ v x := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul ℝ v, zero_smul]; exact fderiv_const_apply (0 : ℝ)
  · by_cases hv : DifferentiableAt ℝ v x
    · exact fderiv_const_smul hv c
    · have hcv : ¬ DifferentiableAt ℝ (c • v) x := fun h ↦ hv <| by
        have heq : c⁻¹ • (c • v) = v := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        exact heq ▸ h.const_smul c⁻¹
      rw [fderiv_zero_of_not_differentiableAt hv, fderiv_zero_of_not_differentiableAt hcv,
        smul_zero]

private lemma fderiv_add_const_unconditional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : E → ℝ) (c : ℝ) (x : E) : fderiv ℝ (v + fun _ ↦ c) x = fderiv ℝ v x := by
  by_cases hv : DifferentiableAt ℝ v x
  · rw [fderiv_add hv (differentiableAt_const c), fderiv_const_apply c, add_zero]
  · have hvc : ¬ DifferentiableAt ℝ (v + fun _ ↦ c) x := fun h ↦ hv <| by
      have heq : (v + fun _ : E ↦ c) - (fun _ : E ↦ c) = v := by ext y; simp
      exact heq ▸ h.sub (differentiableAt_const c)
    rw [fderiv_zero_of_not_differentiableAt hvc, fderiv_zero_of_not_differentiableAt hv]

theorem coordPartial_const (i : Fin d) (c : ℝ) : coordPartial i (fun _ ↦ c) = 0 := by
  ext x; simp [coordPartial_apply]
theorem coordPartial_zero (i : Fin d) : coordPartial i (0 : ESpace d → ℝ) = 0 :=
  coordPartial_const i 0
theorem coordPartial_smul (i : Fin d) (c : ℝ) (v : ESpace d → ℝ) :
    coordPartial i (c • v) = c • coordPartial i v := by
  ext x; simp [coordPartial_apply, fderiv_const_smul_unconditional]
theorem coordPartial_neg (i : Fin d) (v : ESpace d → ℝ) :
    coordPartial i (-v) = -coordPartial i v := by simpa using coordPartial_smul i (-1 : ℝ) v
theorem coordPartial_add_const (i : Fin d) (v : ESpace d → ℝ) (c : ℝ) :
    coordPartial i (v + fun _ ↦ c) = coordPartial i v := by
  ext x; rw [coordPartial_apply, coordPartial_apply, fderiv_add_const_unconditional]
theorem coordPartial_add_apply (i : Fin d) {u v : ESpace d → ℝ} {x : ESpace d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    coordPartial i (u + v) x = coordPartial i u x + coordPartial i v x := by
  rw [coordPartial_apply, fderiv_add hu hv, add_apply,
    ← coordPartial_apply, ← coordPartial_apply]
theorem coordPartial_sub_apply (i : Fin d) {u v : ESpace d → ℝ} {x : ESpace d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    coordPartial i (u - v) x = coordPartial i u x - coordPartial i v x := by
  rw [coordPartial_apply, fderiv_sub hu hv, sub_apply,
    ← coordPartial_apply, ← coordPartial_apply]
theorem coordPartial_add (i : Fin d) {u v : ESpace d → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    coordPartial i (u + v) = coordPartial i u + coordPartial i v :=
  funext fun x ↦ coordPartial_add_apply i (hu x) (hv x)
theorem coordPartial_sub (i : Fin d) {u v : ESpace d → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    coordPartial i (u - v) = coordPartial i u - coordPartial i v :=
  funext fun x ↦ coordPartial_sub_apply i (hu x) (hv x)
theorem coordPartial_sum {ι : Type*} (i : Fin d) (s : Finset ι) {f : ι → ESpace d → ℝ}
    (hf : ∀ j ∈ s, Differentiable ℝ (f j)) :
    coordPartial i (fun x ↦ ∑ j ∈ s, f j x) = fun x ↦ ∑ j ∈ s, coordPartial i (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x; simp [coordPartial_apply]
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert a s, f j x) = f a + fun x ↦ ∑ j ∈ s, f j x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum, coordPartial_add i (hf a (Finset.mem_insert_self a s))
      (Differentiable.fun_sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
    ext x; simp [Finset.sum_insert ha]

/-- Real-analytic smoothness `ContDiff ℝ ⊤` is preserved by `coordPartial`. -/
theorem contDiff_coordPartial (i : Fin d) {v : ESpace d → ℝ} (hv : ContDiff ℝ ⊤ v) :
    ContDiff ℝ ⊤ (coordPartial i v) := (hv.fderiv_right le_top).clm_apply contDiff_const

private lemma contDiff_coordPartial_iterate (i : Fin d) (n : ℕ) {v : ESpace d → ℝ}
    (hv : ContDiff ℝ ⊤ v) : ContDiff ℝ ⊤ ((coordPartial i)^[n] v) := by
  induction n with
  | zero => exact hv
  | succ n ih => rw [Function.iterate_succ_apply']; exact contDiff_coordPartial i ih
private lemma coordPartial_iterate_smul (i : Fin d) (n : ℕ) (c : ℝ) (v : ESpace d → ℝ) :
    ((coordPartial i)^[n]) (c • v) = c • ((coordPartial i)^[n]) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, coordPartial_smul, Function.iterate_succ_apply']
private lemma coordPartial_iterate_add (i : Fin d) (n : ℕ) {u v : ESpace d → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hv : ContDiff ℝ ⊤ v) :
    ((coordPartial i)^[n]) (u + v) = ((coordPartial i)^[n]) u + ((coordPartial i)^[n]) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hu_n := (contDiff_coordPartial_iterate i n hu).of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)
    have hv_n := (contDiff_coordPartial_iterate i n hv).of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)
    rw [Function.iterate_succ_apply', ih,
      coordPartial_add i (hu_n.differentiable one_ne_zero) (hv_n.differentiable one_ne_zero),
      Function.iterate_succ_apply', Function.iterate_succ_apply']

private noncomputable def foldCoordPartial {m : ℕ} (ι : Fin m → Fin d) (β : Fin m → ℕ)
    (v : ESpace d → ℝ) : ESpace d → ℝ := Fin.foldr m (fun r g ↦ (coordPartial (ι r))^[β r] g) v
private lemma foldCoordPartial_succ {m : ℕ} (ι : Fin (m + 1) → Fin d) (β : Fin (m + 1) → ℕ)
    (v : ESpace d → ℝ) : foldCoordPartial ι β v =
      ((coordPartial (ι 0))^[β 0]) (foldCoordPartial (fun r ↦ ι r.succ) (fun r ↦ β r.succ) v) :=
  Fin.foldr_succ _ _
private lemma foldCoordPartial_of_forall_zero {m : ℕ} (ι : Fin m → Fin d) {β : Fin m → ℕ}
    (hβ : ∀ r, β r = 0) (v : ESpace d → ℝ) : foldCoordPartial ι β v = v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [foldCoordPartial_succ, ih (fun r ↦ ι r.succ) (fun r ↦ hβ r.succ), hβ 0,
      Function.iterate_zero, id_eq]
private lemma contDiff_foldCoordPartial {m : ℕ} (ι : Fin m → Fin d) (β : Fin m → ℕ)
    {v : ESpace d → ℝ} (hv : ContDiff ℝ ⊤ v) : ContDiff ℝ ⊤ (foldCoordPartial ι β v) := by
  induction m with
  | zero => exact hv
  | succ m ih =>
    rw [foldCoordPartial_succ]
    exact contDiff_coordPartial_iterate (ι 0) (β 0) (ih (fun r ↦ ι r.succ) (fun r ↦ β r.succ))
private lemma foldCoordPartial_smul {m : ℕ} (ι : Fin m → Fin d) (β : Fin m → ℕ) (c : ℝ)
    (v : ESpace d → ℝ) : foldCoordPartial ι β (c • v) = c • foldCoordPartial ι β v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [foldCoordPartial_succ, ih (fun r ↦ ι r.succ) (fun r ↦ β r.succ),
      coordPartial_iterate_smul, foldCoordPartial_succ]
private lemma foldCoordPartial_add {m : ℕ} (ι : Fin m → Fin d) (β : Fin m → ℕ)
    {u v : ESpace d → ℝ} (hu : ContDiff ℝ ⊤ u) (hv : ContDiff ℝ ⊤ v) :
    foldCoordPartial ι β (u + v) = foldCoordPartial ι β u + foldCoordPartial ι β v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [foldCoordPartial_succ, ih (fun r ↦ ι r.succ) (fun r ↦ β r.succ),
      coordPartial_iterate_add (ι 0) (β 0)
        (contDiff_foldCoordPartial _ _ hu) (contDiff_foldCoordPartial _ _ hv),
      foldCoordPartial_succ, foldCoordPartial_succ]
private lemma foldCoordPartial_add_const {m : ℕ} (ι : Fin m → Fin d) {β : Fin m → ℕ}
    (hβ : 1 ≤ ∑ r : Fin m, β r) (v : ESpace d → ℝ) (c : ℝ) :
    foldCoordPartial ι β (v + fun _ ↦ c) = foldCoordPartial ι β v := by
  induction m with
  | zero => simp at hβ
  | succ m ih =>
    rw [foldCoordPartial_succ, foldCoordPartial_succ]; rw [Fin.sum_univ_succ] at hβ
    by_cases htail : 1 ≤ ∑ r : Fin m, β r.succ
    · rw [ih (fun r ↦ ι r.succ) htail]
    · have hsum0 : ∑ r : Fin m, β r.succ = 0 := by omega
      have htail0 : ∀ r : Fin m, β r.succ = 0 :=
        fun r ↦ (Finset.sum_eq_zero_iff.mp hsum0) r (Finset.mem_univ r)
      rw [foldCoordPartial_of_forall_zero (fun r ↦ ι r.succ) htail0,
        foldCoordPartial_of_forall_zero (fun r ↦ ι r.succ) htail0]
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ β 0)
      rw [hb, Function.iterate_succ_apply, Function.iterate_succ_apply, coordPartial_add_const]
private lemma foldCoordPartial_single {m : ℕ} (ι : Fin m → Fin d) {β : Fin m → ℕ}
    {i : Fin d} {r₀ : Fin m} (hι : ι r₀ = i) (hβ₀ : β r₀ = 1)
    (hother : ∀ r, r ≠ r₀ → β r = 0) (v : ESpace d → ℝ) :
    foldCoordPartial ι β v = coordPartial i v := by
  induction m with
  | zero => exact Fin.elim0 r₀
  | succ m ih =>
    rw [foldCoordPartial_succ]; revert hι hβ₀ hother
    refine Fin.cases ?_ (fun r₁ ↦ ?_) r₀
    · intro hι0 hβ0 hother
      rw [foldCoordPartial_of_forall_zero (fun r ↦ ι r.succ)
          (fun r ↦ hother r.succ (Fin.succ_ne_zero r)), hβ0, hι0, Function.iterate_one]
    · intro hι1 hβ1 hother
      rw [ih (fun r ↦ ι r.succ) hι1 hβ1
          (fun r hr ↦ hother r.succ (fun h ↦ hr (Fin.succ_injective m h))),
        hother 0 (Fin.succ_ne_zero r₁).symm, Function.iterate_zero, id_eq]

theorem multiPartial_zero (v : ESpace d → ℝ) : multiPartial 0 v = v :=
  foldCoordPartial_of_forall_zero id (fun _ ↦ rfl) v
theorem multiPartial_single (i : Fin d) (v : ESpace d → ℝ) :
    multiPartial (Pi.single i 1) v = coordPartial i v :=
  foldCoordPartial_single id rfl (Pi.single_eq_same i 1) (fun _ hr ↦ Pi.single_eq_of_ne hr 1) v
/-- Real-analytic smoothness `ContDiff ℝ ⊤` is preserved by `multiPartial k`. -/
theorem contDiff_multiPartial (k : Fin d → ℕ) {v : ESpace d → ℝ} (hv : ContDiff ℝ ⊤ v) :
    ContDiff ℝ ⊤ (multiPartial k v) := contDiff_foldCoordPartial id k hv
theorem multiPartial_smul (k : Fin d → ℕ) (c : ℝ) (v : ESpace d → ℝ) :
    multiPartial k (c • v) = c • multiPartial k v := foldCoordPartial_smul id k c v
theorem multiPartial_zero_fun (k : Fin d → ℕ) : multiPartial k (0 : ESpace d → ℝ) = 0 := by
  simpa using multiPartial_smul k (0 : ℝ) 0
theorem multiPartial_neg (k : Fin d → ℕ) (v : ESpace d → ℝ) :
    multiPartial k (-v) = -multiPartial k v := by simpa using multiPartial_smul k (-1 : ℝ) v
/-- Non-trivial iterated partial derivatives (`1 ≤ ∑ i, k i`) are invariant under constant shifts.
-/
theorem multiPartial_add_const {k : Fin d → ℕ} (hk : 1 ≤ ∑ i : Fin d, k i)
    (v : ESpace d → ℝ) (c : ℝ) :
    multiPartial k (v + fun _ ↦ c) = multiPartial k v := foldCoordPartial_add_const id hk v c
theorem multiPartial_const {k : Fin d → ℕ} (hk : 1 ≤ ∑ i : Fin d, k i) (c : ℝ) :
    multiPartial k (fun _ : ESpace d ↦ c) = 0 := by
  simpa [multiPartial_zero_fun] using multiPartial_add_const hk (0 : ESpace d → ℝ) c
theorem multiPartial_add (k : Fin d → ℕ) {u v : ESpace d → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hv : ContDiff ℝ ⊤ v) :
    multiPartial k (u + v) = multiPartial k u + multiPartial k v := foldCoordPartial_add id k hu hv
theorem multiPartial_sub (k : Fin d → ℕ) {u v : ESpace d → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hv : ContDiff ℝ ⊤ v) :
    multiPartial k (u - v) = multiPartial k u - multiPartial k v := by
  have hneg : ContDiff ℝ ⊤ (-v) := hv.neg
  rw [sub_eq_add_neg, multiPartial_add k hu hneg, multiPartial_neg, sub_eq_add_neg]
theorem multiPartial_sum {ι : Type*} (k : Fin d → ℕ) (s : Finset ι) {f : ι → ESpace d → ℝ}
    (hf : ∀ j ∈ s, ContDiff ℝ ⊤ (f j)) :
    multiPartial k (fun x ↦ ∑ j ∈ s, f j x) = fun x ↦ ∑ j ∈ s, multiPartial k (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => change multiPartial k 0 = 0; exact multiPartial_zero_fun k
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert a s, f j x) = f a + fun x ↦ ∑ j ∈ s, f j x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum, multiPartial_add k (hf a (Finset.mem_insert_self a s))
      (ContDiff.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
    ext x; simp [Finset.sum_insert ha]

theorem euclidGrad_const (c : ℝ) : euclidGrad (fun _ : ESpace d ↦ c) = 0 := by
  ext x i; simp [euclidGrad_apply, coordPartial_apply]
theorem euclidGrad_zero : euclidGrad (0 : ESpace d → ℝ) = 0 := euclidGrad_const 0
theorem euclidGrad_smul (c : ℝ) (v : ESpace d → ℝ) : euclidGrad (c • v) = c • euclidGrad v := by
  ext x i; simpa [euclidGrad_apply] using congrFun (coordPartial_smul i c v) x
theorem euclidGrad_add_const (v : ESpace d → ℝ) (c : ℝ) :
    euclidGrad (v + fun _ ↦ c) = euclidGrad v := by
  ext x i; exact congrFun (coordPartial_add_const i v c) x
theorem euclidGrad_add_apply {u v : ESpace d → ℝ} {x : ESpace d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    euclidGrad (u + v) x = euclidGrad u x + euclidGrad v x :=
  PiLp.ext fun i ↦ coordPartial_add_apply i hu hv
theorem euclidGrad_sub_apply {u v : ESpace d → ℝ} {x : ESpace d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    euclidGrad (u - v) x = euclidGrad u x - euclidGrad v x :=
  PiLp.ext fun i ↦ coordPartial_sub_apply i hu hv
theorem euclidGrad_add {u v : ESpace d → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    euclidGrad (u + v) = euclidGrad u + euclidGrad v :=
  funext fun x ↦ euclidGrad_add_apply (hu x) (hv x)
theorem euclidGrad_sub {u v : ESpace d → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    euclidGrad (u - v) = euclidGrad u - euclidGrad v :=
  funext fun x ↦ euclidGrad_sub_apply (hu x) (hv x)
theorem euclidGrad_sum {ι : Type*} (s : Finset ι) {f : ι → ESpace d → ℝ}
    (hf : ∀ j ∈ s, Differentiable ℝ (f j)) :
    euclidGrad (fun x ↦ ∑ j ∈ s, f j x) = fun x ↦ ∑ j ∈ s, euclidGrad (f j) x := by
  ext x i; simpa [euclidGrad_apply, WithLp.ofLp_sum] using congrFun (coordPartial_sum i s hf) x

/-- Squared Euclidean norm of `euclidGrad v x` equals the sum of squared coordinate partials. -/
theorem norm_euclidGrad_sq (v : ESpace d → ℝ) (x : ESpace d) :
    ‖euclidGrad v x‖ ^ 2 = ∑ i : Fin d, (coordPartial i v x) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl

/-- Inner product with `euclidGrad v x` represents evaluation of `fderiv ℝ v x` on `w`. -/
theorem inner_euclidGrad_eq_fderiv (v : ESpace d → ℝ) (x w : ESpace d) :
    inner ℝ (euclidGrad v x) w = fderiv ℝ v x w := by
  have hw : w = ∑ i : Fin d, w.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  conv_rhs => rw [hw, map_sum]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, euclidGrad_ofLp_apply, coordPartial_apply, map_smul,
    smul_eq_mul]

theorem hasFDerivAt_inner_euclidGrad {v : ESpace d → ℝ} {x : ESpace d}
    (hv : DifferentiableAt ℝ v x) : HasFDerivAt v (innerSL ℝ (euclidGrad v x)) x := by
  have heq : innerSL ℝ (euclidGrad v x) = fderiv ℝ v x := by
    ext w; exact inner_euclidGrad_eq_fderiv v x w
  exact heq ▸ hv.hasFDerivAt

theorem euclidDiv_const (w : ESpace d) : euclidDiv (fun _ : ESpace d ↦ w) = 0 := by
  ext x; simp [euclidDiv_apply, coordPartial_apply]
theorem euclidDiv_zero : euclidDiv (0 : ESpace d → ESpace d) = 0 := euclidDiv_const 0
theorem euclidDiv_smul (c : ℝ) (F : ESpace d → ESpace d) : euclidDiv (c • F) = c • euclidDiv F := by
  ext x; simp only [euclidDiv_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    congrFun (coordPartial_smul i c (fun y ↦ (F y).ofLp i)) x
theorem euclidDiv_add {F G : ESpace d → ESpace d}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) :
    euclidDiv (F + G) = euclidDiv F + euclidDiv G := by
  ext x; simp only [euclidDiv_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let proj_i : ESpace d →L[ℝ] ℝ := EuclideanSpace.proj i
  exact coordPartial_add_apply i ((proj_i.differentiable.comp hF) x)
    ((proj_i.differentiable.comp hG) x)
theorem euclidDiv_sub {F G : ESpace d → ESpace d}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) :
    euclidDiv (F - G) = euclidDiv F - euclidDiv G := by
  have hneg : euclidDiv (-G) = -euclidDiv G := by simpa using euclidDiv_smul (-1 : ℝ) G
  rw [sub_eq_add_neg, euclidDiv_add hF hG.neg, hneg, sub_eq_add_neg]
theorem euclidDiv_sum {ι : Type*} (s : Finset ι) {F : ι → ESpace d → ESpace d}
    (hF : ∀ j ∈ s, Differentiable ℝ (F j)) :
    euclidDiv (fun x ↦ ∑ j ∈ s, F j x) = fun x ↦ ∑ j ∈ s, euclidDiv (F j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => change euclidDiv 0 = 0; exact euclidDiv_zero
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert a s, F j x) = F a + fun x ↦ ∑ j ∈ s, F j x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum, euclidDiv_add (hF a (Finset.mem_insert_self a s))
      (Differentiable.fun_sum fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))]
    ext x; simp [Finset.sum_insert ha]
end DifferentialCalculus

/-! ### 2. Polynomial Spaces $\mathbb{P}_p$ and $\mathbb{Q}_p$, `mvPolyMultiPartial` Bridge, and
Stencil Dimensions -/
section PolynomialSpaces

/-- Tensor-product polynomial function space $\mathbb{Q}_p(\mathbb{R}^d)$ on
`EuclideanSpace ℝ (Fin d)` of coordinate degree at most $p$ in each variable. -/
noncomputable def tensorPolyFunSubmodule (d p : ℕ) : Submodule ℝ (ESpace d → ℝ) :=
  (MvPolynomial.restrictDegree (Fin d) ℝ p).map
    (MvPolynomial.evalFunLM (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toAffineEquiv)

theorem tensorPolyFunSubmodule_def (d p : ℕ) :
    tensorPolyFunSubmodule d p = (MvPolynomial.restrictDegree (Fin d) ℝ p).map
      (MvPolynomial.evalFunLM (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toAffineEquiv) := rfl

@[simp, grind =] theorem mem_tensorPolyFunSubmodule_iff {d p : ℕ} {f : ESpace d → ℝ} :
    f ∈ tensorPolyFunSubmodule d p ↔ ∃ P ∈ MvPolynomial.restrictDegree (Fin d) ℝ p,
      ∀ x : ESpace d, f x = MvPolynomial.eval x.ofLp P := by
  rw [tensorPolyFunSubmodule_def, Submodule.mem_map]
  exact ⟨fun ⟨P, hP, h⟩ ↦ ⟨P, hP, fun x ↦ h ▸ rfl⟩,
    fun ⟨P, hP, h⟩ ↦ ⟨P, hP, by ext x; exact (h x).symm⟩⟩

/-- Inclusion $\mathbb{P}_p(\mathbb{R}^d) \subseteq \mathbb{Q}_p(\mathbb{R}^d)$. -/
theorem polyFunSubmodule_le_tensorPolyFunSubmodule (d p : ℕ) :
    Module.polyFunSubmodule (ESpace d) p ≤ tensorPolyFunSubmodule d p := by
  rw [Module.polyFunSubmodule_eq_evalFunSubmodule
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toAffineEquiv p,
    MvPolynomial.evalFunSubmodule_def, tensorPolyFunSubmodule_def]
  exact Submodule.map_mono (MvPolynomial.restrictTotalDegree_le_restrictDegree (Fin d) ℝ p)

private lemma contDiff_eval_ofLp {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ⊤ (fun y : ESpace d ↦ MvPolynomial.eval y.ofLp P) :=
  (AnalyticOnNhd.eval_linearMap
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap P).contDiff
private lemma differentiable_eval_ofLp {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Differentiable ℝ (fun y : ESpace d ↦ MvPolynomial.eval y.ofLp P) :=
  ((contDiff_eval_ofLp P).of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)).differentiable one_ne_zero

theorem contDiff_of_mem_polyFunSubmodule {d p : ℕ} {v : ESpace d → ℝ}
    (hv : v ∈ Module.polyFunSubmodule (ESpace d) p) : ContDiff ℝ ⊤ v :=
  (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule hv).contDiff
theorem contDiff_of_mem_tensorPolyFunSubmodule {d p : ℕ} {v : ESpace d → ℝ}
    (hv : v ∈ tensorPolyFunSubmodule d p) : ContDiff ℝ ⊤ v := by
  obtain ⟨P, _, hvP⟩ := mem_tensorPolyFunSubmodule_iff.mp hv
  rw [funext hvP]; exact contDiff_eval_ofLp P

/-- Coordinate partial differentiation of a multivariate polynomial evaluation agrees with
evaluating `MvPolynomial.pderiv i P`. -/
theorem coordPartial_eval_mvPolynomial {d : ℕ} (i : Fin d) (P : MvPolynomial (Fin d) ℝ)
    (x : ESpace d) : coordPartial i (fun y : ESpace d ↦ MvPolynomial.eval y.ofLp P) x =
      MvPolynomial.eval x.ofLp (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [coordPartial_apply]
  | add P₁ P₂ ih₁ ih₂ =>
    have hfun : (fun y : ESpace d ↦ MvPolynomial.eval y.ofLp (P₁ + P₂)) =
        (fun y ↦ MvPolynomial.eval y.ofLp P₁) + (fun y ↦ MvPolynomial.eval y.ofLp P₂) := by
      ext y; simp
    rw [hfun, coordPartial_add_apply i (differentiable_eval_ofLp P₁ x)
      (differentiable_eval_ofLp P₂ x), ih₁, ih₂, map_add, map_add]
  | mul_X Q j ih =>
    let g : ESpace d → ℝ := fun y ↦ MvPolynomial.eval y.ofLp Q
    let ℓ : ESpace d →L[ℝ] ℝ := EuclideanSpace.proj j
    have hg : HasFDerivAt g (fderiv ℝ g x) x := (differentiable_eval_ofLp Q x).hasFDerivAt
    have hmul : (fun y : ESpace d ↦ MvPolynomial.eval y.ofLp (Q * MvPolynomial.X j)) =
        fun y ↦ g y * ℓ y := by ext y; simp [g, ℓ]
    have hfd := (hg.fun_mul ℓ.hasFDerivAt).fderiv
    rw [hmul, coordPartial_apply, hfd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hℓ_single : ℓ (EuclideanSpace.single i 1) = if j = i then 1 else 0 := by
      simp [ℓ, PiLp.single_apply, eq_comm]
    have hℓx : ℓ x = x.ofLp j := rfl
    rw [← coordPartial_apply i g x, ih, hℓ_single, hℓx, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X]
    simp only [g, map_add, map_mul, MvPolynomial.eval_X, Pi.single_apply]
    split_ifs <;> simp <;> ring

private lemma foldCoordPartial_eval_mvPolynomial {m d : ℕ} (ι : Fin m → Fin d) (β : Fin m → ℕ)
    (P : MvPolynomial (Fin d) ℝ) :
    foldCoordPartial ι β (fun y : ESpace d ↦ MvPolynomial.eval y.ofLp P) =
      fun x ↦ MvPolynomial.eval x.ofLp
        (Fin.foldr m (fun r q ↦ ((MvPolynomial.pderiv (ι r))^[β r]) q) P) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hiter : ∀ (n : ℕ) (Q : MvPolynomial (Fin d) ℝ),
        ((coordPartial (ι 0))^[n]) (fun y : ESpace d ↦ MvPolynomial.eval y.ofLp Q) =
          fun x ↦ MvPolynomial.eval x.ofLp (((MvPolynomial.pderiv (ι 0))^[n]) Q) := fun n Q ↦ by
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply', ihn, Function.iterate_succ_apply']
        ext x; exact coordPartial_eval_mvPolynomial _ _ x
    rw [foldCoordPartial_succ, ih (fun r ↦ ι r.succ) (fun r ↦ β r.succ), hiter, Fin.foldr_succ]

/-- Multi-index partial differentiation of a multivariate polynomial evaluation agrees with
evaluating `mvPolyMultiPartial k P`. -/
theorem multiPartial_eval_mvPolynomial {d : ℕ} (k : Fin d → ℕ) (P : MvPolynomial (Fin d) ℝ)
    (x : ESpace d) : multiPartial k (fun y : ESpace d ↦ MvPolynomial.eval y.ofLp P) x =
      MvPolynomial.eval x.ofLp (NumericalAnalysis.FiniteVolume.mvPolyMultiPartial k P) :=
  congrFun (foldCoordPartial_eval_mvPolynomial id k P) x

private lemma pderiv_mem_restrictTotalDegree_sub_one {d p : ℕ} (i : Fin d)
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    MvPolynomial.pderiv i P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (p - 1) := by
  rw [MvPolynomial.restrictTotalDegree_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s, hs, rfl⟩ := h; rw [MvPolynomial.pderiv_monomial, one_mul]
    by_cases hsi : s i = 0
    · simp [hsi]
    · refine MvPolynomial.monomial_mem_restrictTotalDegree ?_ _
      have hs_le : s.degree ≤ p := hs
      let s' : Fin d →₀ ℕ := s - Finsupp.single i 1
      have hdeg : s'.degree + 1 ≤ s.degree := by
        have hsum_s' : s'.degree = (Finset.univ.erase i).sum s' + s' i := by
          rw [Finsupp.degree_eq_sum]
          exact (Finset.sum_erase_add Finset.univ (fun j ↦ s' j) (Finset.mem_univ i)).symm
        have hsum_s : s.degree = (Finset.univ.erase i).sum s + s i := by
          rw [Finsupp.degree_eq_sum]
          exact (Finset.sum_erase_add Finset.univ (fun j ↦ s j) (Finset.mem_univ i)).symm
        have h1 : (Finset.univ.erase i).sum s' = (Finset.univ.erase i).sum s :=
          Finset.sum_congr rfl fun j hj ↦ by
            dsimp only [s']
            rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj),
              Nat.sub_zero]
        have hi : s' i = s i - 1 := by
          dsimp only [s']; rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      change s'.degree ≤ p - 1; omega
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => simpa only [map_add] using Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => simpa only [Derivation.map_smul] using Submodule.smul_mem _ c ih

private lemma pderiv_mem_restrictDegree {d p : ℕ} (i : Fin d)
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.restrictDegree (Fin d) ℝ p) :
    MvPolynomial.pderiv i P ∈ MvPolynomial.restrictDegree (Fin d) ℝ p := by
  change P ∈ MvPolynomial.restrictSupport ℝ {s : Fin d →₀ ℕ | ∀ j, s j ≤ p} at hP
  rw [MvPolynomial.restrictSupport_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s, hs, rfl⟩ := h; rw [MvPolynomial.pderiv_monomial, one_mul]
    change MvPolynomial.monomial _ _ ∈
      MvPolynomial.restrictSupport ℝ {t : Fin d →₀ ℕ | ∀ j, t j ≤ p}
    rw [MvPolynomial.monomial_mem_restrictSupport]
    exact Or.inl fun j ↦ (Nat.sub_le _ _).trans (hs j)
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => simpa only [map_add] using Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => simpa only [Derivation.map_smul] using Submodule.smul_mem _ c ih

theorem coordPartial_mem_polyFunSubmodule_sub_one {d p : ℕ} (i : Fin d) {v : ESpace d → ℝ}
    (hv : v ∈ Module.polyFunSubmodule (ESpace d) p) :
    coordPartial i v ∈ Module.polyFunSubmodule (ESpace d) (p - 1) := by
  obtain ⟨P, hP, hvP⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hv
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr
    ⟨MvPolynomial.pderiv i P, pderiv_mem_restrictTotalDegree_sub_one i hP, fun x ↦ ?_⟩
  rw [funext hvP, coordPartial_eval_mvPolynomial]
theorem coordPartial_mem_polyFunSubmodule {d p : ℕ} (i : Fin d) {v : ESpace d → ℝ}
    (hv : v ∈ Module.polyFunSubmodule (ESpace d) p) :
    coordPartial i v ∈ Module.polyFunSubmodule (ESpace d) p :=
  Module.polyFunSubmodule_mono (Nat.sub_le p 1) (coordPartial_mem_polyFunSubmodule_sub_one i hv)
theorem coordPartial_mem_tensorPolyFunSubmodule {d p : ℕ} (i : Fin d) {v : ESpace d → ℝ}
    (hv : v ∈ tensorPolyFunSubmodule d p) : coordPartial i v ∈ tensorPolyFunSubmodule d p := by
  obtain ⟨P, hP, hvP⟩ := mem_tensorPolyFunSubmodule_iff.mp hv
  refine mem_tensorPolyFunSubmodule_iff.mpr
    ⟨MvPolynomial.pderiv i P, pderiv_mem_restrictDegree i hP, fun x ↦ ?_⟩
  rw [funext hvP, coordPartial_eval_mvPolynomial]

private lemma foldCoordPartial_mem_of_closed {m d : ℕ} (V : Submodule ℝ (ESpace d → ℝ))
    (hclosed : ∀ (i : Fin d) {g}, g ∈ V → coordPartial i g ∈ V)
    (ι : Fin m → Fin d) (β : Fin m → ℕ) {v : ESpace d → ℝ} (hv : v ∈ V) :
    foldCoordPartial ι β v ∈ V := by
  induction m with
  | zero => exact hv
  | succ m ih =>
    rw [foldCoordPartial_succ]
    have hiter : ∀ (n : ℕ) {g}, g ∈ V → ((coordPartial (ι 0))^[n]) g ∈ V := fun n ↦ by
      induction n with
      | zero => exact fun hg ↦ hg
      | succ n ihn => exact fun hg ↦ by rw [Function.iterate_succ_apply']; exact hclosed _ (ihn hg)
    exact hiter (β 0) (ih (fun r ↦ ι r.succ) (fun r ↦ β r.succ))

theorem multiPartial_mem_polyFunSubmodule {d p : ℕ} (k : Fin d → ℕ) {v : ESpace d → ℝ}
    (hv : v ∈ Module.polyFunSubmodule (ESpace d) p) :
    multiPartial k v ∈ Module.polyFunSubmodule (ESpace d) p :=
  foldCoordPartial_mem_of_closed _ (fun i _ hg ↦ coordPartial_mem_polyFunSubmodule i hg) id k hv
theorem multiPartial_mem_tensorPolyFunSubmodule {d p : ℕ} (k : Fin d → ℕ) {v : ESpace d → ℝ}
    (hv : v ∈ tensorPolyFunSubmodule d p) : multiPartial k v ∈ tensorPolyFunSubmodule d p :=
  foldCoordPartial_mem_of_closed _
    (fun i _ hg ↦ coordPartial_mem_tensorPolyFunSubmodule i hg) id k hv

instance instModuleFiniteTensorPolyFunSubmodule (d p : ℕ) :
    Module.Finite ℝ (tensorPolyFunSubmodule d p) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toAffineEquiv
  exact Module.Finite.equiv <| (MvPolynomial.restrictDegree (Fin d) ℝ p).equivMapOfInjective
    (MvPolynomial.evalFunLM e) (MvPolynomial.evalFunLM_injective e)

/-- Exact dimension $\binom{d + p_r}{p_r}$ of $\mathbb{P}_{p_r}(\mathbb{R}^d)$. -/
theorem finrank_polyFunSubmodule_euclidean (d p_r : ℕ) :
    Module.finrank ℝ (Module.polyFunSubmodule (ESpace d) p_r) = (d + p_r).choose p_r := by
  rw [Module.finrank_polyFunSubmodule, finrank_euclideanSpace_fin]

/-- Simplicial stencil count identity
$\dim \mathbb{P}_{p_r}(\mathbb{R}^d) \cdot d! = \prod_{j=1}^d (p_r + j)$. -/
theorem finrank_polyFunSubmodule_mul_factorial (d p_r : ℕ) :
    Module.finrank ℝ (Module.polyFunSubmodule (ESpace d) p_r) * d.factorial =
      ∏ j : Fin d, (p_r + (j.1 + 1)) := by
  rw [finrank_polyFunSubmodule_euclidean]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [← ih]
    have hsymm1 : (d + 1 + p_r).choose p_r = (p_r + d + 1).choose (d + 1) := by
      rw [show p_r + d + 1 = p_r + (d + 1) by omega, show d + 1 + p_r = p_r + (d + 1) by omega]
      exact Nat.choose_symm_add (a := p_r) (b := d + 1)
    have hsymm0 : (d + p_r).choose p_r = (p_r + d).choose d := by
      rw [Nat.add_comm]; exact Nat.choose_symm_add (a := p_r) (b := d)
    have hrec := (Nat.add_one_mul_choose_eq (p_r + d) d).symm
    rw [hsymm1, hsymm0, Nat.factorial_succ]
    calc (p_r + d + 1).choose (d + 1) * ((d + 1) * d.factorial)
      _ = ((p_r + d + 1).choose (d + 1) * (d + 1)) * d.factorial := by ring
      _ = ((p_r + d + 1) * (p_r + d).choose d) * d.factorial := by rw [hrec]
      _ = (p_r + d).choose d * d.factorial * (p_r + (d + 1)) := by ring

/-- Exact dimension $(p_r + 1)^d$ of $\mathbb{Q}_{p_r}(\mathbb{R}^d)$. -/
theorem finrank_tensorPolyFunSubmodule (d p_r : ℕ) :
    Module.finrank ℝ (tensorPolyFunSubmodule d p_r) = (p_r + 1) ^ d := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toAffineEquiv
  let eMap := (MvPolynomial.restrictDegree (Fin d) ℝ p_r).equivMapOfInjective
    (MvPolynomial.evalFunLM e) (MvPolynomial.evalFunLM_injective e)
  rw [tensorPolyFunSubmodule_def, ← eMap.finrank_eq]
  change Module.finrank ℝ (MvPolynomial.restrictSupport ℝ {s : Fin d →₀ ℕ | ∀ i, s i ≤ p_r}) =
    (p_r + 1) ^ d
  rw [Module.finrank_eq_nat_card_basis
    (MvPolynomial.basisRestrictSupport ℝ {s : Fin d →₀ ℕ | ∀ i, s i ≤ p_r})]
  let eIdx : {s : Fin d →₀ ℕ | ∀ i, s i ≤ p_r} ≃ (Fin d → Fin (p_r + 1)) :=
    { toFun := fun s i ↦ ⟨s.1 i, Nat.lt_succ_of_le (s.2 i)⟩
      invFun := fun g ↦ ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (g i).1),
        fun i ↦ by simp [Nat.le_of_lt_succ (g i).2]⟩
      left_inv := fun s ↦ Subtype.ext <| Finsupp.ext fun i ↦ by simp
      right_inv := fun g ↦ funext fun i ↦ Fin.ext (by simp) }
  rw [Nat.card_congr eIdx, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
end PolynomialSpaces

/-! ### 3. Exact Multivariate Taylor Polynomial Representation -/
section MultivariateTaylor

/-- Non-constant bounded multi-index set
$\{\mathbf{k} \in \mathbb{N}^d : 1 \le |\mathbf{k}| \le p\}$. -/
def multiIndexSet (d p : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (p + 1)).filter
    (fun k ↦ 1 ≤ ∑ i, k i ∧ ∑ i, k i ≤ p)

/-- Full Taylor multi-index set $\{\mathbf{k} \in \mathbb{N}^d : 0 \le |\mathbf{k}| \le p\}$. -/
def taylorIndexSet (d p : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (p + 1)).filter (fun k ↦ ∑ i, k i ≤ p)

theorem multiIndexSet_def (d p : ℕ) :
    multiIndexSet d p = (Fintype.piFinset fun _ : Fin d ↦ Finset.range (p + 1)).filter
      (fun k ↦ 1 ≤ ∑ i, k i ∧ ∑ i, k i ≤ p) := rfl
theorem taylorIndexSet_def (d p : ℕ) :
    taylorIndexSet d p = (Fintype.piFinset fun _ : Fin d ↦ Finset.range (p + 1)).filter
      (fun k ↦ ∑ i, k i ≤ p) := rfl
@[simp, grind =] theorem mem_multiIndexSet_iff {d p : ℕ} {k : Fin d → ℕ} :
    k ∈ multiIndexSet d p ↔ 1 ≤ ∑ i, k i ∧ ∑ i, k i ≤ p := by
  rw [multiIndexSet_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, h1, h2⟩⟩
  have hj := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); omega
@[simp, grind =] theorem mem_taylorIndexSet_iff {d p : ℕ} {k : Fin d → ℕ} :
    k ∈ taylorIndexSet d p ↔ ∑ i, k i ≤ p := by
  rw [taylorIndexSet_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hj := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); omega
theorem taylorIndexSet_eq_insert_zero (d p : ℕ) :
    taylorIndexSet d p = insert 0 (multiIndexSet d p) := by
  ext k; rw [mem_taylorIndexSet_iff, Finset.mem_insert, mem_multiIndexSet_iff]
  refine ⟨fun hk ↦ ?_, fun h ↦ h.elim (fun h0 ↦ by simp [h0]) And.right⟩
  by_cases h0 : ∑ i, k i = 0
  · exact Or.inl (funext fun j ↦ (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j))
  · exact Or.inr ⟨by omega, hk⟩

/-- Multivariate Taylor polynomial of total degree $p$ centered at $\mathbf{x}_i \in \mathbb{R}^d$.
-/
noncomputable def polyTaylorExpansion {d : ℕ} (p : ℕ) (x_i : ESpace d) (v : ESpace d → ℝ)
    (x : ESpace d) : ℝ :=
  ∑ k ∈ taylorIndexSet d p, (multiPartial k v x_i / ∏ j : Fin d, ((k j).factorial : ℝ)) *
    ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j)

/-- Tensor-product multivariate Taylor polynomial of coordinate degree $p$ centered at
$\mathbf{x}_i \in \mathbb{R}^d$. -/
noncomputable def tensorTaylorExpansion {d : ℕ} (p : ℕ) (x_i : ESpace d) (v : ESpace d → ℝ)
    (x : ESpace d) : ℝ :=
  ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (p + 1)),
    (multiPartial k v x_i / ∏ j : Fin d, ((k j).factorial : ℝ)) *
      ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j)

theorem polyTaylorExpansion_def {d : ℕ} (p : ℕ) (x_i : ESpace d) (v : ESpace d → ℝ) :
    polyTaylorExpansion p x_i v = fun x ↦ ∑ k ∈ taylorIndexSet d p,
      (multiPartial k v x_i / ∏ j : Fin d, ((k j).factorial : ℝ)) *
        ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j) := rfl
@[simp, grind =] theorem polyTaylorExpansion_apply {d : ℕ} (p : ℕ) (x_i : ESpace d)
    (v : ESpace d → ℝ) (x : ESpace d) : polyTaylorExpansion p x_i v x = ∑ k ∈ taylorIndexSet d p,
      (multiPartial k v x_i / ∏ j : Fin d, ((k j).factorial : ℝ)) *
        ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j) := rfl
theorem tensorTaylorExpansion_def {d : ℕ} (p : ℕ) (x_i : ESpace d) (v : ESpace d → ℝ) :
    tensorTaylorExpansion p x_i v = fun x ↦
      ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (p + 1)),
        (multiPartial k v x_i / ∏ j : Fin d, ((k j).factorial : ℝ)) *
          ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j) := rfl
@[simp, grind =] theorem tensorTaylorExpansion_apply {d : ℕ} (p : ℕ) (x_i : ESpace d)
    (v : ESpace d → ℝ) (x : ESpace d) : tensorTaylorExpansion p x_i v x =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (p + 1)),
        (multiPartial k v x_i / ∏ j : Fin d, ((k j).factorial : ℝ)) *
          ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j) := rfl

private lemma pderiv_iterate_monomial {d : ℕ} (i : Fin d) (n : ℕ) (s : Fin d →₀ ℕ) (a : ℝ) :
    ((MvPolynomial.pderiv i)^[n]) (MvPolynomial.monomial s a) =
      MvPolynomial.monomial (s - Finsupp.single i n) (a * ((s i).descFactorial n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_monomial]
    have hsub : s - Finsupp.single i n - Finsupp.single i 1 = s - Finsupp.single i (n + 1) := by
      ext j; simp only [Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs <;> omega
    have hcoeff : a * ((s i).descFactorial n : ℝ) * (((s - Finsupp.single i n) i : ℕ) : ℝ) =
        a * ((s i).descFactorial (n + 1) : ℝ) := by
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.descFactorial_succ, Nat.cast_mul]
      ring
    rw [hsub, hcoeff]

private lemma foldPartial_monomial {m d : ℕ} {ι : Fin m → Fin d} (hι : Function.Injective ι)
    (β : Fin m → ℕ) (s : Fin d →₀ ℕ) (a : ℝ) :
    Fin.foldr m (fun r q ↦ ((MvPolynomial.pderiv (ι r))^[β r]) q) (MvPolynomial.monomial s a) =
      MvPolynomial.monomial (s - ∑ r : Fin m, Finsupp.single (ι r) (β r))
        (a * ∏ r : Fin m, ((s (ι r)).descFactorial (β r) : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.foldr_succ, ih (fun _ _ h ↦ Fin.succ_injective m (hι h)) (fun r ↦ β r.succ),
      pderiv_iterate_monomial]
    let tail : Fin d →₀ ℕ := ∑ r : Fin m, Finsupp.single (ι r.succ) (β r.succ)
    have hzero_at_0 : tail (ι 0) = 0 := by
      rw [Finset.sum_apply']
      exact Finset.sum_eq_zero fun r _ ↦
        Finsupp.single_eq_of_ne fun heq ↦ Fin.succ_ne_zero r (hι (Eq.symm heq))
    have hval0 : (s - tail) (ι 0) = s (ι 0) := by
      rw [Finsupp.tsub_apply, hzero_at_0, Nat.sub_zero]
    have hsub : s - tail - Finsupp.single (ι 0) (β 0) =
        s - ∑ r : Fin (m + 1), Finsupp.single (ι r) (β r) := by
      rw [tsub_tsub, add_comm, Fin.sum_univ_succ]
    change MvPolynomial.monomial (s - tail - Finsupp.single (ι 0) (β 0))
        (a * (∏ r : Fin m, ((s (ι r.succ)).descFactorial (β r.succ) : ℝ)) *
          (((s - tail) (ι 0)).descFactorial (β 0) : ℝ)) = _
    rw [hval0, hsub, Fin.prod_univ_succ]; congr 1; ring

private lemma mvPolyMultiPartial_monomial {d : ℕ} (k : Fin d → ℕ) (s : Fin d →₀ ℕ) :
    NumericalAnalysis.FiniteVolume.mvPolyMultiPartial k (MvPolynomial.monomial s 1) =
      MvPolynomial.monomial (s - Finsupp.equivFunOnFinite.symm k)
        (∏ j : Fin d, ((s j).descFactorial (k j) : ℝ)) := by
  have h := foldPartial_monomial (ι := id) Function.injective_id k s 1
  dsimp only [id] at h; rw [NumericalAnalysis.FiniteVolume.mvPolyMultiPartial_def, h, one_mul]
  have hsum : (∑ r : Fin d, Finsupp.single r (k r)) = Finsupp.equivFunOnFinite.symm k := by
    ext j; rw [Finset.sum_apply', Finset.sum_eq_single j]
    · simp
    · intro r _ hrj; exact Finsupp.single_eq_of_ne hrj.symm
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum]

private lemma taylor_sum_monomial_eq {d : ℕ} (S : Finset (Fin d → ℕ)) (s : Fin d →₀ ℕ)
    (hS : ∀ k : Fin d → ℕ, (∀ j : Fin d, k j ≤ s j) → k ∈ S) (x_i x : ESpace d) :
    (∑ k ∈ S,
      (MvPolynomial.eval x_i.ofLp
          (NumericalAnalysis.FiniteVolume.mvPolyMultiPartial k (MvPolynomial.monomial s 1)) /
        ∏ j : Fin d, ((k j).factorial : ℝ)) *
      ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j)) =
      MvPolynomial.eval x.ofLp (MvPolynomial.monomial s 1) := by
  classical
  have hBS : (Fintype.piFinset fun j : Fin d ↦ Finset.range (s j + 1)) ⊆ S := fun k hk ↦
    hS k fun j ↦ Nat.le_of_lt_succ (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hk) j))
  have hzero_outside : ∀ k ∈ S,
      k ∉ (Fintype.piFinset fun j : Fin d ↦ Finset.range (s j + 1)) →
      (MvPolynomial.eval x_i.ofLp
          (NumericalAnalysis.FiniteVolume.mvPolyMultiPartial k (MvPolynomial.monomial s 1)) /
        ∏ j : Fin d, ((k j).factorial : ℝ)) *
      ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j) = 0 := fun k _ hkB ↦ by
    have hex : ∃ j : Fin d, s j < k j := by
      by_contra hall; push Not at hall
      exact hkB (Fintype.mem_piFinset.mpr fun j ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hall j)))
    obtain ⟨j₀, hj₀⟩ := hex
    have hprod0 : (∏ j : Fin d, ((s j).descFactorial (k j) : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [Nat.descFactorial_of_lt hj₀])
    rw [mvPolyMultiPartial_monomial, hprod0, MvPolynomial.monomial_zero, map_zero, zero_div,
      zero_mul]
  rw [← Finset.sum_subset hBS hzero_outside]
  have hterm : ∀ k ∈ (Fintype.piFinset fun j : Fin d ↦ Finset.range (s j + 1)),
      (MvPolynomial.eval x_i.ofLp
          (NumericalAnalysis.FiniteVolume.mvPolyMultiPartial k (MvPolynomial.monomial s 1)) /
        ∏ j : Fin d, ((k j).factorial : ℝ)) *
      ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j) =
        ∏ j : Fin d, ((x.ofLp j - x_i.ofLp j) ^ (k j) * (x_i.ofLp j) ^ (s j - k j) *
          ((s j).choose (k j) : ℝ)) := fun k _ ↦ by
    rw [mvPolyMultiPartial_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    simp only [Finsupp.tsub_apply, Finsupp.coe_equivFunOnFinite_symm]
    rw [← Finset.prod_mul_distrib, div_eq_mul_inv, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hfac : ((k j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k j))
    have hdesc : ((s j).descFactorial (k j) : ℝ) =
        ((k j).factorial : ℝ) * ((s j).choose (k j) : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (s j) (k j)
    rw [hdesc]; field_simp [hfac]
  rw [Finset.sum_congr rfl hterm, ← Finset.prod_univ_sum (fun j : Fin d ↦ Finset.range (s j + 1))
    (fun j m ↦ (x.ofLp j - x_i.ofLp j) ^ m * (x_i.ofLp j) ^ (s j - m) * ((s j).choose m : ℝ))]
  have hbinom : ∀ j : Fin d, (∑ m ∈ Finset.range (s j + 1),
      (x.ofLp j - x_i.ofLp j) ^ m * (x_i.ofLp j) ^ (s j - m) * ((s j).choose m : ℝ)) =
      (x.ofLp j) ^ (s j) := fun j ↦ by
    rw [← add_pow (x.ofLp j - x_i.ofLp j) (x_i.ofLp j) (s j), sub_add_cancel]
  simp_rw [hbinom]
  rw [MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]

private lemma taylor_sum_span_eq {d : ℕ} (S : Finset (Fin d → ℕ)) (A : Set (Fin d →₀ ℕ))
    (hA : ∀ s ∈ A, ∀ k : Fin d → ℕ, (∀ j : Fin d, k j ≤ s j) → k ∈ S) (x_i x : ESpace d)
    {v : ESpace d → ℝ} {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.restrictSupport ℝ A)
    (hvP : ∀ y : ESpace d, v y = MvPolynomial.eval y.ofLp P) :
    (∑ k ∈ S, (multiPartial k v x_i / ∏ j : Fin d, ((k j).factorial : ℝ)) *
      ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j)) = v x := by
  rw [funext hvP]; simp_rw [multiPartial_eval_mvPolynomial]; clear v hvP
  rw [MvPolynomial.restrictSupport_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem _ h => obtain ⟨s, hs, rfl⟩ := h; exact taylor_sum_monomial_eq S s (hA s hs) x_i x
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ =>
    simp only [NumericalAnalysis.FiniteVolume.mvPolyMultiPartial_add, map_add, add_div, add_mul,
      Finset.sum_add_distrib, ih₁, ih₂]
  | smul c Q _ ih =>
    have hpull : ∀ k : Fin d → ℕ,
        (MvPolynomial.eval x_i.ofLp (NumericalAnalysis.FiniteVolume.mvPolyMultiPartial k (c • Q)) /
          ∏ j : Fin d, ((k j).factorial : ℝ)) * ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j) =
        c * ((MvPolynomial.eval x_i.ofLp (NumericalAnalysis.FiniteVolume.mvPolyMultiPartial k Q) /
          ∏ j : Fin d, ((k j).factorial : ℝ)) * ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j)) :=
      fun k ↦ by
        rw [NumericalAnalysis.FiniteVolume.mvPolyMultiPartial_smul, MvPolynomial.smul_eq_C_mul,
          map_mul, MvPolynomial.eval_C]
        ring
    simp_rw [hpull, ← Finset.mul_sum, ih]
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- **Exact multivariate Taylor representation on $\mathbb{P}_p(\mathbb{R}^d)$**: every polynomial
$v \in \mathbb{P}_p(\mathbb{R}^d)$ equals its degree-$p$ Taylor expansion around $\mathbf{x}_i$. -/
theorem polyTaylorExpansion_eq_self {d p : ℕ} (x_i : ESpace d) {v : ESpace d → ℝ}
    (hv : v ∈ Module.polyFunSubmodule (ESpace d) p) (x : ESpace d) :
    polyTaylorExpansion p x_i v x = v x := by
  obtain ⟨P, hP, hvP⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hv
  rw [MvPolynomial.restrictTotalDegree_eq_restrictSupport] at hP; rw [polyTaylorExpansion_apply]
  refine taylor_sum_span_eq (taylorIndexSet d p) {s : Fin d →₀ ℕ | s.degree ≤ p}
    (fun s hs k hk ↦ ?_) x_i x hP hvP
  rw [mem_taylorIndexSet_iff]
  exact (Finset.sum_le_sum fun j _ ↦ hk j).trans ((Finsupp.degree_eq_sum s).symm.le.trans hs)

/-- **Exact tensor-product Taylor representation on $\mathbb{Q}_p(\mathbb{R}^d)$**: every
$v \in \mathbb{Q}_p(\mathbb{R}^d)$ equals its coordinate-degree-$p$ Taylor expansion around
$\mathbf{x}_i$. -/
theorem tensorTaylorExpansion_eq_self {d p : ℕ} (x_i : ESpace d) {v : ESpace d → ℝ}
    (hv : v ∈ tensorPolyFunSubmodule d p) (x : ESpace d) :
    tensorTaylorExpansion p x_i v x = v x := by
  obtain ⟨P, hP, hvP⟩ := mem_tensorPolyFunSubmodule_iff.mp hv; rw [tensorTaylorExpansion_apply]
  exact taylor_sum_span_eq (Fintype.piFinset fun _ : Fin d ↦ Finset.range (p + 1))
    {s : Fin d →₀ ℕ | ∀ j, s j ≤ p}
    (fun s hs k hk ↦ Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((hk j).trans (hs j)))) x_i x hP hvP
end MultivariateTaylor

/-! ### 4. Scaled Element Sobolev Semi-Norm and Vertex Pointwise Semi-Norm -/
section ScaledSeminorms
variable {d : ℕ}

/-- Squared scaled element Sobolev semi-norm
$\sum_{1 \le |\mathbf{k}| \le p} h_e^{2|\mathbf{k}| - d} \int_{K_e} |D^{\mathbf{k}} v|^2$ with
integer exponent $2|\mathbf{k}| - d \in \mathbb{Z}$ via `zpow`. -/
noncomputable def scaledElemSeminormSq (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d))
    (v : ESpace d → ℝ) : ℝ :=
  ∑ k ∈ multiIndexSet d p,
    h_e ^ (2 * (∑ i : Fin d, (k i : ℤ)) - (d : ℤ)) * ∫ x in K_e, (multiPartial k v x) ^ 2

/-- Scaled element Sobolev semi-norm $\|v\|_e = (\mathrm{scaledElemSeminormSq})^{1/2}$. -/
noncomputable def scaledElemSeminorm (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d))
    (v : ESpace d → ℝ) : ℝ := Real.sqrt (scaledElemSeminormSq p h_e K_e v)

/-- Squared vertex pointwise derivative semi-norm
$\sum_{1 \le |\mathbf{k}| \le p} h_e^{2|\mathbf{k}|} |D^{\mathbf{k}} v(\mathbf{x}_i)|^2$. -/
noncomputable def pointwiseSeminormSq (p : ℕ) (h_e : ℝ) (x_i : ESpace d)
    (v : ESpace d → ℝ) : ℝ :=
  ∑ k ∈ multiIndexSet d p, h_e ^ (2 * ∑ i : Fin d, k i) * (multiPartial k v x_i) ^ 2

/-- Vertex pointwise derivative semi-norm $\|v\|_{\mathbf{x}_i}$. -/
noncomputable def pointwiseSeminorm (p : ℕ) (h_e : ℝ) (x_i : ESpace d)
    (v : ESpace d → ℝ) : ℝ := Real.sqrt (pointwiseSeminormSq p h_e x_i v)

theorem scaledElemSeminormSq_def (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d)) (v : ESpace d → ℝ) :
    scaledElemSeminormSq p h_e K_e v = ∑ k ∈ multiIndexSet d p,
      h_e ^ (2 * (∑ i : Fin d, (k i : ℤ)) - (d : ℤ)) * ∫ x in K_e, (multiPartial k v x) ^ 2 := rfl
theorem scaledElemSeminorm_def (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d)) (v : ESpace d → ℝ) :
    scaledElemSeminorm p h_e K_e v = Real.sqrt (scaledElemSeminormSq p h_e K_e v) := rfl
theorem pointwiseSeminormSq_def (p : ℕ) (h_e : ℝ) (x_i : ESpace d) (v : ESpace d → ℝ) :
    pointwiseSeminormSq p h_e x_i v =
      ∑ k ∈ multiIndexSet d p, h_e ^ (2 * ∑ i : Fin d, k i) * (multiPartial k v x_i) ^ 2 := rfl
theorem pointwiseSeminorm_def (p : ℕ) (h_e : ℝ) (x_i : ESpace d) (v : ESpace d → ℝ) :
    pointwiseSeminorm p h_e x_i v = Real.sqrt (pointwiseSeminormSq p h_e x_i v) := rfl

theorem pointwiseSeminormSq_nonneg (p : ℕ) (h_e : ℝ) (x_i : ESpace d) (v : ESpace d → ℝ) :
    0 ≤ pointwiseSeminormSq p h_e x_i v := by
  rw [pointwiseSeminormSq_def]; refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (sq_nonneg _)
  rw [pow_mul]; exact pow_nonneg (sq_nonneg h_e) _
theorem pointwiseSeminorm_nonneg (p : ℕ) (h_e : ℝ) (x_i : ESpace d) (v : ESpace d → ℝ) :
    0 ≤ pointwiseSeminorm p h_e x_i v := Real.sqrt_nonneg _
theorem scaledElemSeminormSq_nonneg (p : ℕ) {h_e : ℝ} (hh : 0 ≤ h_e) (K_e : Set (ESpace d))
    (v : ESpace d → ℝ) : 0 ≤ scaledElemSeminormSq p h_e K_e v := by
  rw [scaledElemSeminormSq_def]; exact Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (zpow_nonneg hh _) (integral_nonneg fun _ ↦ sq_nonneg _)
theorem scaledElemSeminorm_nonneg (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d)) (v : ESpace d → ℝ) :
    0 ≤ scaledElemSeminorm p h_e K_e v := Real.sqrt_nonneg _

theorem pointwiseSeminormSq_add_const (p : ℕ) (h_e : ℝ) (x_i : ESpace d) (v : ESpace d → ℝ)
    (c : ℝ) : pointwiseSeminormSq p h_e x_i (v + fun _ ↦ c) = pointwiseSeminormSq p h_e x_i v :=
  Finset.sum_congr rfl fun k hk ↦ by rw [multiPartial_add_const (mem_multiIndexSet_iff.mp hk).1]
/-- Constant-shift invariance of `pointwiseSeminorm`. -/
theorem pointwiseSeminorm_add_const (p : ℕ) (h_e : ℝ) (x_i : ESpace d) (v : ESpace d → ℝ) (c : ℝ) :
    pointwiseSeminorm p h_e x_i (v + fun _ ↦ c) = pointwiseSeminorm p h_e x_i v := by
  rw [pointwiseSeminorm_def, pointwiseSeminormSq_add_const, ← pointwiseSeminorm_def]
theorem scaledElemSeminormSq_add_const (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d)) (v : ESpace d → ℝ)
    (c : ℝ) : scaledElemSeminormSq p h_e K_e (v + fun _ ↦ c) = scaledElemSeminormSq p h_e K_e v :=
  Finset.sum_congr rfl fun k hk ↦ by rw [multiPartial_add_const (mem_multiIndexSet_iff.mp hk).1]
/-- Constant-shift invariance of `scaledElemSeminorm`. -/
theorem scaledElemSeminorm_add_const (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d)) (v : ESpace d → ℝ)
    (c : ℝ) : scaledElemSeminorm p h_e K_e (v + fun _ ↦ c) = scaledElemSeminorm p h_e K_e v := by
  rw [scaledElemSeminorm_def, scaledElemSeminormSq_add_const, ← scaledElemSeminorm_def]

theorem pointwiseSeminormSq_smul (p : ℕ) (h_e : ℝ) (x_i : ESpace d) (c : ℝ) (v : ESpace d → ℝ) :
    pointwiseSeminormSq p h_e x_i (c • v) = c ^ 2 * pointwiseSeminormSq p h_e x_i v := by
  rw [pointwiseSeminormSq_def, pointwiseSeminormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [multiPartial_smul]; simp only [Pi.smul_apply, smul_eq_mul]; ring
theorem pointwiseSeminorm_smul (p : ℕ) (h_e : ℝ) (x_i : ESpace d) (c : ℝ) (v : ESpace d → ℝ) :
    pointwiseSeminorm p h_e x_i (c • v) = |c| * pointwiseSeminorm p h_e x_i v := by
  rw [pointwiseSeminorm_def, pointwiseSeminormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← pointwiseSeminorm_def]
theorem pointwiseSeminorm_neg (p : ℕ) (h_e : ℝ) (x_i : ESpace d) (v : ESpace d → ℝ) :
    pointwiseSeminorm p h_e x_i (-v) = pointwiseSeminorm p h_e x_i v := by
  simpa using pointwiseSeminorm_smul p h_e x_i (-1 : ℝ) v
theorem pointwiseSeminorm_zero (p : ℕ) (h_e : ℝ) (x_i : ESpace d) :
    pointwiseSeminorm p h_e x_i 0 = 0 := by simpa using pointwiseSeminorm_smul p h_e x_i (0 : ℝ) 0
theorem pointwiseSeminorm_const (p : ℕ) (h_e : ℝ) (x_i : ESpace d) (c : ℝ) :
    pointwiseSeminorm p h_e x_i (fun _ ↦ c) = 0 := by
  simpa [pointwiseSeminorm_zero] using pointwiseSeminorm_add_const p h_e x_i (0 : ESpace d → ℝ) c

theorem scaledElemSeminormSq_smul (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d)) (c : ℝ)
    (v : ESpace d → ℝ) :
    scaledElemSeminormSq p h_e K_e (c • v) = c ^ 2 * scaledElemSeminormSq p h_e K_e v := by
  rw [scaledElemSeminormSq_def, scaledElemSeminormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfun : (fun x ↦ (multiPartial k (c • v) x) ^ 2) =
      fun x ↦ c ^ 2 * (multiPartial k v x) ^ 2 := by
    ext x; rw [multiPartial_smul]; simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hfun, integral_const_mul]; ring
theorem scaledElemSeminorm_smul (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d)) (c : ℝ)
    (v : ESpace d → ℝ) :
    scaledElemSeminorm p h_e K_e (c • v) = |c| * scaledElemSeminorm p h_e K_e v := by
  rw [scaledElemSeminorm_def, scaledElemSeminormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← scaledElemSeminorm_def]
theorem scaledElemSeminorm_neg (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d)) (v : ESpace d → ℝ) :
    scaledElemSeminorm p h_e K_e (-v) = scaledElemSeminorm p h_e K_e v := by
  simpa using scaledElemSeminorm_smul p h_e K_e (-1 : ℝ) v
theorem scaledElemSeminorm_zero (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d)) :
    scaledElemSeminorm p h_e K_e 0 = 0 := by simpa using scaledElemSeminorm_smul p h_e K_e (0 : ℝ) 0
theorem scaledElemSeminorm_const (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d)) (c : ℝ) :
    scaledElemSeminorm p h_e K_e (fun _ ↦ c) = 0 := by
  simpa [scaledElemSeminorm_zero] using scaledElemSeminorm_add_const p h_e K_e (0 : ESpace d → ℝ) c

private lemma sqrt_sum_mul_add_sq_le {α : Type*} (S : Finset α) {w : α → ℝ}
    (hw : ∀ k ∈ S, 0 ≤ w k) (a b : α → ℝ) :
    Real.sqrt (∑ k ∈ S, w k * (a k + b k) ^ 2) ≤
      Real.sqrt (∑ k ∈ S, w k * (a k) ^ 2) + Real.sqrt (∑ k ∈ S, w k * (b k) ^ 2) := by
  let x : α → ℝ := fun k ↦ Real.sqrt (w k) * a k
  let y : α → ℝ := fun k ↦ Real.sqrt (w k) * b k
  have hx2 : ∑ k ∈ S, (x k) ^ 2 = ∑ k ∈ S, w k * (a k) ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by rw [mul_pow, Real.sq_sqrt (hw k hk)]
  have hy2 : ∑ k ∈ S, (y k) ^ 2 = ∑ k ∈ S, w k * (b k) ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by rw [mul_pow, Real.sq_sqrt (hw k hk)]
  have hxy2 : ∑ k ∈ S, (x k + y k) ^ 2 = ∑ k ∈ S, w k * (a k + b k) ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by
      dsimp only [x, y]; rw [← mul_add, mul_pow, Real.sq_sqrt (hw k hk)]
  rw [← hx2, ← hy2, ← hxy2]
  have hcs : ∑ k ∈ S, x k * y k ≤
      Real.sqrt (∑ k ∈ S, (x k) ^ 2) * Real.sqrt (∑ k ∈ S, (y k) ^ 2) := by
    have h1 := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq S x y)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    exact (le_abs_self _).trans h1
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hexp : (∑ k ∈ S, (x k + y k) ^ 2) =
      (∑ k ∈ S, (x k) ^ 2) + 2 * (∑ k ∈ S, x k * y k) + (∑ k ∈ S, (y k) ^ 2) := by
    have ht : ∀ k : α, (x k + y k) ^ 2 = (x k) ^ 2 + 2 * (x k * y k) + (y k) ^ 2 := fun _ ↦ by ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hexp]; linarith

private lemma setIntegral_add_sq_le_add_sqrt_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {K : Set E} (hK : IsCompact K) {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in K, (f x + g x) ^ 2 ∂μ ≤
      (Real.sqrt (∫ x in K, (f x) ^ 2 ∂μ) + Real.sqrt (∫ x in K, (g x) ^ 2 ∂μ)) ^ 2 := by
  have hf2 : IntegrableOn (fun x ↦ (f x) ^ 2) K μ := (hf.pow 2).continuousOn.integrableOn_compact hK
  have hg2 : IntegrableOn (fun x ↦ (g x) ^ 2) K μ := (hg.pow 2).continuousOn.integrableOn_compact hK
  have hfg : IntegrableOn (fun x ↦ f x * g x) K μ :=
    (hf.mul hg).continuousOn.integrableOn_compact hK
  have hquad : ∀ t : ℝ, 0 ≤ (∫ x in K, (f x) ^ 2 ∂μ) + 2 * t * (∫ x in K, f x * g x ∂μ) +
      t ^ 2 * (∫ x in K, (g x) ^ 2 ∂μ) := fun t ↦ by
    have hnn : 0 ≤ ∫ x in K, (f x + t * g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hfun : (fun x ↦ (f x + t * g x) ^ 2) =
        fun x ↦ ((fun y ↦ (f y) ^ 2) + fun y ↦ 2 * t * (f y * g y)) x + t ^ 2 * (g x) ^ 2 := by
      ext x; simp only [Pi.add_apply]; ring
    have h1 := integral_add hf2 (hfg.const_mul (2 * t))
    have h2 := integral_add (hf2.add (hfg.const_mul (2 * t))) (hg2.const_mul (t ^ 2))
    rw [hfun, h2, show (fun x ↦ ((fun y ↦ (f y) ^ 2) + fun y ↦ 2 * t * (f y * g y)) x) =
      fun x ↦ (f x) ^ 2 + 2 * t * (f x * g x) from rfl, h1, integral_const_mul, integral_const_mul]
      at hnn
    exact hnn
  have hcs : ∫ x in K, f x * g x ∂μ ≤
      Real.sqrt (∫ x in K, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x in K, (g x) ^ 2 ∂μ) := by
    by_cases hg0 : ∫ x in K, (g x) ^ 2 ∂μ = 0
    · have hfg0 : ∫ x in K, f x * g x ∂μ = 0 := by
        by_contra hne
        have hval := hquad (-(∫ x in K, (f x) ^ 2 ∂μ + 1) / (2 * ∫ x in K, f x * g x ∂μ))
        rw [hg0, mul_zero, add_zero] at hval
        have hs : 2 * (-(∫ x in K, (f x) ^ 2 ∂μ + 1) / (2 * ∫ x in K, f x * g x ∂μ)) *
            (∫ x in K, f x * g x ∂μ) = -(∫ x in K, (f x) ^ 2 ∂μ + 1) := by field_simp [hne]
        linarith
      simp [hfg0, hg0]
    · have hg_pos : 0 < ∫ x in K, (g x) ^ 2 ∂μ :=
        lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hg0)
      let t₀ : ℝ := -(∫ x in K, f x * g x ∂μ) / (∫ x in K, (g x) ^ 2 ∂μ)
      have hmul := mul_nonneg hg_pos.le (hquad t₀)
      have hs : (∫ x in K, (g x) ^ 2 ∂μ) *
          ((∫ x in K, (f x) ^ 2 ∂μ) + 2 * t₀ * (∫ x in K, f x * g x ∂μ) +
            t₀ ^ 2 * (∫ x in K, (g x) ^ 2 ∂μ)) =
          (∫ x in K, (f x) ^ 2 ∂μ) * (∫ x in K, (g x) ^ 2 ∂μ) -
            (∫ x in K, f x * g x ∂μ) ^ 2 := by dsimp only [t₀]; field_simp [hg_pos.ne']; ring
      have hsq_le : (∫ x in K, f x * g x ∂μ) ^ 2 ≤
          (∫ x in K, (f x) ^ 2 ∂μ) * (∫ x in K, (g x) ^ 2 ∂μ) := by linarith
      have h1 := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
      exact (le_abs_self _).trans h1
  have hfun : (fun x ↦ (f x + g x) ^ 2) =
      fun x ↦ ((fun y ↦ (f y) ^ 2) + fun y ↦ 2 * (f y * g y)) x + (g x) ^ 2 := by
    ext x; simp only [Pi.add_apply]; ring
  have h1 := integral_add hf2 (hfg.const_mul 2)
  have h2 := integral_add (hf2.add (hfg.const_mul 2)) hg2
  rw [hfun, h2, show (fun x ↦ ((fun y ↦ (f y) ^ 2) + fun y ↦ 2 * (f y * g y)) x) =
    fun x ↦ (f x) ^ 2 + 2 * (f x * g x) from rfl, h1, integral_const_mul, add_sq,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; linarith

/-- Minkowski triangle inequality for `pointwiseSeminorm` on `ContDiff ℝ ⊤` functions. -/
theorem pointwiseSeminorm_add_le (p : ℕ) (h_e : ℝ) (x_i : ESpace d) {u v : ESpace d → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hv : ContDiff ℝ ⊤ v) :
    pointwiseSeminorm p h_e x_i (u + v) ≤
      pointwiseSeminorm p h_e x_i u + pointwiseSeminorm p h_e x_i v := by
  rw [pointwiseSeminorm_def, pointwiseSeminorm_def, pointwiseSeminorm_def,
    pointwiseSeminormSq_def, pointwiseSeminormSq_def, pointwiseSeminormSq_def]
  have hsum : (∑ k ∈ multiIndexSet d p, h_e ^ (2 * ∑ i, k i) * (multiPartial k (u + v) x_i) ^ 2) =
      ∑ k ∈ multiIndexSet d p,
        h_e ^ (2 * ∑ i, k i) * (multiPartial k u x_i + multiPartial k v x_i) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [multiPartial_add k hu hv, Pi.add_apply]
  rw [hsum]; exact sqrt_sum_mul_add_sq_le (multiIndexSet d p)
    (fun k _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg h_e) _)
    (fun k ↦ multiPartial k u x_i) (fun k ↦ multiPartial k v x_i)

/-- Minkowski triangle inequality for `scaledElemSeminorm` on compact elements for `ContDiff ℝ ⊤`
functions and `0 ≤ h_e`. -/
theorem scaledElemSeminorm_add_le (p : ℕ) {h_e : ℝ} (hh : 0 ≤ h_e) {K_e : Set (ESpace d)}
    (hK : IsCompact K_e) {u v : ESpace d → ℝ} (hu : ContDiff ℝ ⊤ u) (hv : ContDiff ℝ ⊤ v) :
    scaledElemSeminorm p h_e K_e (u + v) ≤
      scaledElemSeminorm p h_e K_e u + scaledElemSeminorm p h_e K_e v := by
  let w : (Fin d → ℕ) → ℝ := fun k ↦ h_e ^ (2 * (∑ i : Fin d, (k i : ℤ)) - (d : ℤ))
  let A : (Fin d → ℕ) → ℝ := fun k ↦ Real.sqrt (∫ x in K_e, (multiPartial k u x) ^ 2)
  let B : (Fin d → ℕ) → ℝ := fun k ↦ Real.sqrt (∫ x in K_e, (multiPartial k v x) ^ 2)
  have hle_sq : scaledElemSeminormSq p h_e K_e (u + v) ≤
      ∑ k ∈ multiIndexSet d p, w k * (A k + B k) ^ 2 := by
    rw [scaledElemSeminormSq_def]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hh _)
    have hfun : (fun x ↦ (multiPartial k (u + v) x) ^ 2) =
        fun x ↦ (multiPartial k u x + multiPartial k v x) ^ 2 := by
      ext x; rw [multiPartial_add k hu hv, Pi.add_apply]
    rw [hfun]; exact setIntegral_add_sq_le_add_sqrt_sq hK
      (contDiff_multiPartial k hu).continuous (contDiff_multiPartial k hv).continuous
  have hA2 : scaledElemSeminormSq p h_e K_e u = ∑ k ∈ multiIndexSet d p, w k * (A k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [A, w]; rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hB2 : scaledElemSeminormSq p h_e K_e v = ∑ k ∈ multiIndexSet d p, w k * (B k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [B, w]; rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [scaledElemSeminorm_def, scaledElemSeminorm_def, scaledElemSeminorm_def, hA2, hB2]
  exact (Real.sqrt_le_sqrt hle_sq).trans
    (sqrt_sum_mul_add_sq_le (multiIndexSet d p) (fun _ _ ↦ zpow_nonneg hh _) A B)

private lemma single_injective_fin (d : ℕ) :
    Function.Injective (fun j : Fin d ↦ Pi.single j (1 : ℕ)) := by
  intro j₁ j₂ h; by_contra hne
  have hval := congrFun h j₁; simp [Pi.single_eq_of_ne hne] at hval

theorem multiIndexSet_one (d : ℕ) :
    multiIndexSet d 1 = Finset.univ.image (fun j : Fin d ↦ Pi.single j 1) := by
  ext k; rw [mem_multiIndexSet_iff, Finset.mem_image]
  constructor
  · rintro ⟨h1, hle1⟩
    have hsum1 : ∑ i : Fin d, k i = 1 := by omega
    have hex : ∃ j : Fin d, k j ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hsum1
    obtain ⟨j, hj⟩ := hex; refine ⟨j, Finset.mem_univ j, ?_⟩
    have hkj : k j = 1 := by
      have hle := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    ext i; by_cases hij : i = j
    · subst hij; simp [hkj]
    · have hpair : k j + k i ≤ ∑ l : Fin d, k l := by
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := k)
          (Finset.subset_univ ({j, i} : Finset (Fin d))) fun _ _ _ ↦ Nat.zero_le _
        rwa [Finset.sum_pair (Ne.symm hij)] at h2
      rw [Pi.single_eq_of_ne hij]; omega
  · rintro ⟨j, _, rfl⟩; simp

/-- Gradient lower bound $h_e \|\nabla v(\mathbf{x}_i)\| \le \|v\|_{\mathbf{x}_i}$ when `1 ≤ p` and
`0 ≤ h_e`. -/
theorem mul_norm_euclidGrad_le_pointwiseSeminorm {p : ℕ} (hp : 1 ≤ p) {h_e : ℝ} (hh : 0 ≤ h_e)
    (x_i : ESpace d) (v : ESpace d → ℝ) :
    h_e * ‖euclidGrad v x_i‖ ≤ pointwiseSeminorm p h_e x_i v := by
  have hsub : multiIndexSet d 1 ⊆ multiIndexSet d p := fun k hk ↦ by
    rw [mem_multiIndexSet_iff] at hk ⊢; exact ⟨hk.1, hk.2.trans hp⟩
  have hsq : (h_e * ‖euclidGrad v x_i‖) ^ 2 ≤ pointwiseSeminormSq p h_e x_i v := by
    rw [mul_pow, norm_euclidGrad_sq, Finset.mul_sum, pointwiseSeminormSq_def]
    have h1 : (∑ j : Fin d, h_e ^ 2 * (coordPartial j v x_i) ^ 2) =
        ∑ k ∈ multiIndexSet d 1, h_e ^ (2 * ∑ i, k i) * (multiPartial k v x_i) ^ 2 := by
      rw [multiIndexSet_one, Finset.sum_image (fun _ _ _ _ h ↦ single_injective_fin d h)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [multiPartial_single]; simp
    rw [h1]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by
      refine mul_nonneg ?_ (sq_nonneg _); rw [pow_mul]; exact pow_nonneg (sq_nonneg h_e) _
  rw [pointwiseSeminorm_def, ← Real.sqrt_sq (mul_nonneg hh (norm_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

/-- Exact $p = 1$ closed form $\|v\|_{\mathbf{x}_i} = h_e \|\nabla v(\mathbf{x}_i)\|$ for
`0 ≤ h_e`. -/
theorem pointwiseSeminorm_one {h_e : ℝ} (hh : 0 ≤ h_e) (x_i : ESpace d) (v : ESpace d → ℝ) :
    pointwiseSeminorm 1 h_e x_i v = h_e * ‖euclidGrad v x_i‖ := by
  have hsq : pointwiseSeminormSq 1 h_e x_i v = (h_e * ‖euclidGrad v x_i‖) ^ 2 := by
    rw [pointwiseSeminormSq_def, multiIndexSet_one,
      Finset.sum_image (fun _ _ _ _ h ↦ single_injective_fin d h),
      mul_pow, norm_euclidGrad_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [multiPartial_single]; simp
  rw [pointwiseSeminorm_def, hsq, Real.sqrt_sq (mul_nonneg hh (norm_nonneg _))]

private lemma coordPartial_affine_inner (i : Fin d) (c₀ : ℝ) (g : ESpace d) :
    coordPartial i (fun x ↦ c₀ + inner ℝ g x) = fun _ ↦ g.ofLp i := by
  ext x; have h2 : HasFDerivAt (fun y : ESpace d ↦ inner ℝ g y) (innerSL ℝ g) x :=
    (innerSL ℝ g).hasFDerivAt
  have heq : (fun y : ESpace d ↦ c₀ + inner ℝ g y) = (fun _ ↦ c₀) + (fun y ↦ inner ℝ g y) := rfl
  rw [heq, coordPartial_add_apply i (differentiableAt_const c₀) h2.differentiableAt]
  simp [coordPartial_apply, h2.fderiv, EuclideanSpace.inner_single_right]

theorem scaledElemSeminormSq_one_affine (h_e : ℝ) (K_e : Set (ESpace d)) (c₀ : ℝ) (g : ESpace d) :
    scaledElemSeminormSq 1 h_e K_e (fun x ↦ c₀ + inner ℝ g x) =
      h_e ^ ((2 : ℤ) - (d : ℤ)) * ‖g‖ ^ 2 * (volume K_e).toReal := by
  rw [scaledElemSeminormSq_def, multiIndexSet_one,
    Finset.sum_image (fun _ _ _ _ h ↦ single_injective_fin d h)]
  have hterm : ∀ j : Fin d,
      h_e ^ (2 * (∑ i : Fin d, (((Pi.single j 1 : Fin d → ℕ) i : ℕ) : ℤ)) - (d : ℤ)) *
        (∫ x in K_e, (multiPartial (Pi.single j 1) (fun y ↦ c₀ + inner ℝ g y) x) ^ 2) =
      h_e ^ ((2 : ℤ) - (d : ℤ)) * (g.ofLp j) ^ 2 * (volume K_e).toReal := fun j ↦ by
    have hsum : (∑ i : Fin d, (((Pi.single j 1 : Fin d → ℕ) i : ℕ) : ℤ)) = 1 := by
      simp [Pi.single_apply]
    rw [hsum, two_mul, one_add_one_eq_two, multiPartial_single, coordPartial_affine_inner]
    simp only [setIntegral_const, smul_eq_mul, Measure.real]; ring
  simp_rw [hterm]; rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Exact $p = 1$ scaled element Sobolev semi-norm on any affine function
$v(\mathbf{x}) = c_0 + \langle \mathbf{g}, \mathbf{x} \rangle$. -/
theorem scaledElemSeminorm_one_affine (h_e : ℝ) (K_e : Set (ESpace d)) (c₀ : ℝ) (g : ESpace d) :
    scaledElemSeminorm 1 h_e K_e (fun x ↦ c₀ + inner ℝ g x) =
      Real.sqrt (h_e ^ ((2 : ℤ) - (d : ℤ)) * (volume K_e).toReal) * ‖g‖ := by
  rw [scaledElemSeminorm_def, scaledElemSeminormSq_one_affine]
  have hcomm : h_e ^ ((2 : ℤ) - (d : ℤ)) * ‖g‖ ^ 2 * (volume K_e).toReal =
      ‖g‖ ^ 2 * (h_e ^ ((2 : ℤ) - (d : ℤ)) * (volume K_e).toReal) := by ring
  rw [hcomm, Real.sqrt_mul (sq_nonneg ‖g‖), Real.sqrt_sq (norm_nonneg g), mul_comm]

theorem scaledElemSeminorm_one_affine_of_pos {h_e : ℝ} (hh : 0 < h_e) (K_e : Set (ESpace d))
    (c₀ : ℝ) (g : ESpace d) :
    scaledElemSeminorm 1 h_e K_e (fun x ↦ c₀ + inner ℝ g x) =
      h_e * ‖g‖ * Real.sqrt ((volume K_e).toReal / h_e ^ d) := by
  rw [scaledElemSeminorm_def, scaledElemSeminormSq_one_affine]
  have hzpow : h_e ^ ((2 : ℤ) - (d : ℤ)) = h_e ^ 2 / h_e ^ d := by
    rw [zpow_sub₀ hh.ne', zpow_ofNat, zpow_natCast]
  have hrew : h_e ^ ((2 : ℤ) - (d : ℤ)) * ‖g‖ ^ 2 * (volume K_e).toReal =
      (h_e * ‖g‖) ^ 2 * ((volume K_e).toReal / h_e ^ d) := by rw [hzpow]; ring
  rw [hrew, Real.sqrt_mul (sq_nonneg (h_e * ‖g‖)),
    Real.sqrt_sq (mul_nonneg hh.le (norm_nonneg g))]

/-- **Faithfulness of `pointwiseSeminorm` modulo constants on $\mathbb{P}_p(\mathbb{R}^d)$**: for
`0 < h_e` and $v \in \mathbb{P}_p(\mathbb{R}^d)$, $\|v\|_{\mathbf{x}_i} = 0$ iff $v$ is constant.
-/
theorem pointwiseSeminorm_eq_zero_iff_const {p : ℕ} {h_e : ℝ} (hh : 0 < h_e) (x_i : ESpace d)
    {v : ESpace d → ℝ} (hv : v ∈ Module.polyFunSubmodule (ESpace d) p) :
    pointwiseSeminorm p h_e x_i v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c := by
  constructor
  · intro h0
    rw [pointwiseSeminorm_def, Real.sqrt_eq_zero (pointwiseSeminormSq_nonneg p h_e x_i v),
      pointwiseSeminormSq_def,
      Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_nonneg (pow_nonneg hh.le _) (sq_nonneg _))]
      at h0
    have hpart0 : ∀ k ∈ multiIndexSet d p, multiPartial k v x_i = 0 := fun k hk ↦
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (h0 k hk)).resolve_left (pow_ne_zero _ hh.ne'))
    refine ⟨v x_i, ?_⟩; ext x
    rw [← polyTaylorExpansion_eq_self x_i hv x, polyTaylorExpansion_apply,
      taylorIndexSet_eq_insert_zero]
    have h0_not_mem : (0 : Fin d → ℕ) ∉ multiIndexSet d p := by simp
    rw [Finset.sum_insert h0_not_mem]
    have hrest : (∑ k ∈ multiIndexSet d p,
        (multiPartial k v x_i / ∏ j : Fin d, ((k j).factorial : ℝ)) *
          ∏ j : Fin d, (x.ofLp j - x_i.ofLp j) ^ (k j)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hpart0 k hk, zero_div, zero_mul]
    rw [hrest, add_zero, multiPartial_zero]; simp
  · rintro ⟨c, rfl⟩; exact pointwiseSeminorm_const p h_e x_i c

private lemma eq_zero_of_setIntegral_sq_eq_zero_polyFunSubmodule {p : ℕ} {K_e : Set (ESpace d)}
    (hK_comp : IsCompact K_e) (hK_int : (interior K_e).Nonempty) {q : ESpace d → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (ESpace d) p)
    (hint0 : ∫ x in K_e, (q x) ^ 2 = 0) : q = 0 := by
  by_contra hq_ne
  have hK_fin : volume K_e ≠ ⊤ := hK_comp.measure_lt_top.ne
  have hsq_cont := ((contDiff_of_mem_polyFunSubmodule hq).continuous).pow 2
  have hex : ∃ x₀ ∈ interior K_e, q x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hInt : (interior (interior K_e)).Nonempty := by rwa [interior_interior]
    exact hq_ne (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hInt hq hall)
  obtain ⟨x₀, hx₀_int, hx₀_nz⟩ := hex
  let c₀ : ℝ := (q x₀) ^ 2 / 2
  let U : Set (ESpace d) := interior K_e ∩ {x | c₀ < (q x) ^ 2}
  have hU_open : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const hsq_cont)
  have hU_sub : U ⊆ K_e := Set.inter_subset_left.trans interior_subset
  have hU_pos : 0 < volume U :=
    hU_open.measure_pos volume ⟨x₀, hx₀_int, half_lt_self (sq_pos_of_ne_zero hx₀_nz)⟩
  have hU_fin : volume U ≠ ⊤ := ne_top_of_le_ne_top hK_fin (measure_mono hU_sub)
  have hint_K := hsq_cont.continuousOn.integrableOn_compact hK_comp (μ := volume)
  have hpos : 0 < ∫ x in K_e, (q x) ^ 2 :=
    calc 0 < c₀ * volume.real U :=
          mul_pos (half_pos (sq_pos_of_ne_zero hx₀_nz)) (ENNReal.toReal_pos hU_pos.ne' hU_fin)
      _ = ∫ _ in U, c₀ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in U, (q x) ^ 2 := setIntegral_mono_on (integrableOn_const hU_fin)
          (hint_K.mono_set hU_sub) hU_open.measurableSet fun _ hu ↦ hu.2.le
      _ ≤ ∫ x in K_e, (q x) ^ 2 := setIntegral_mono_set hint_K
          (Filter.Eventually.of_forall fun x ↦ sq_nonneg (q x)) hU_sub.eventuallySubset
  linarith

/-- **Faithfulness of `scaledElemSeminorm` modulo constants on $\mathbb{P}_p(\mathbb{R}^d)$**: on a
compact element $K_e$ with nonempty interior and `0 < h_e`, $v \in \mathbb{P}_p(\mathbb{R}^d)$
satisfies $\|v\|_e = 0$ iff $v$ is constant. -/
theorem scaledElemSeminorm_eq_zero_iff_const {p : ℕ} {h_e : ℝ} (hh : 0 < h_e)
    {K_e : Set (ESpace d)} (hK_comp : IsCompact K_e) (hK_int : (interior K_e).Nonempty)
    {v : ESpace d → ℝ} (hv : v ∈ Module.polyFunSubmodule (ESpace d) p) :
    scaledElemSeminorm p h_e K_e v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c := by
  constructor
  · intro h0
    rw [scaledElemSeminorm_def, Real.sqrt_eq_zero (scaledElemSeminormSq_nonneg p hh.le K_e v),
      scaledElemSeminormSq_def,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
        mul_nonneg (zpow_nonneg hh.le _) (integral_nonneg fun _ ↦ sq_nonneg _))] at h0
    have hpt0 : pointwiseSeminorm p h_e 0 v = 0 := by
      rw [pointwiseSeminorm_def, pointwiseSeminormSq_def]
      have hsum0 : (∑ k ∈ multiIndexSet d p, h_e ^ (2 * ∑ i, k i) * (multiPartial k v 0) ^ 2) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hint0 := (mul_eq_zero.mp (h0 k hk)).resolve_left (zpow_ne_zero _ hh.ne')
          have hk_zero := eq_zero_of_setIntegral_sq_eq_zero_polyFunSubmodule hK_comp hK_int
            (multiPartial_mem_polyFunSubmodule k hv) hint0
          rw [hk_zero]; simp
      rw [hsum0, Real.sqrt_zero]
    exact (pointwiseSeminorm_eq_zero_iff_const hh 0 hv).mp hpt0
  · rintro ⟨c, rfl⟩; exact scaledElemSeminorm_const p h_e K_e c
end ScaledSeminorms

/-! ### 5. Elementwise Smoothness Sensor and Stabilization Operators -/
section Stabilization
variable {d : ℕ}

/-- Elementwise WENO smoothness sensor
$\gamma_e = 1 - \min(1, \|u_e - u_\ast\|_e / \|u_e\|_e)^q$. -/
noncomputable def smoothnessSensor (p : ℕ) (q h_e : ℝ) (K_e : Set (ESpace d))
    (u_e u_star : ESpace d → ℝ) : ℝ :=
  1 - (min 1 (scaledElemSeminorm p h_e K_e (u_e - u_star) / scaledElemSeminorm p h_e K_e u_e)) ^ q

theorem smoothnessSensor_def (p : ℕ) (q h_e : ℝ) (K_e : Set (ESpace d))
    (u_e u_star : ESpace d → ℝ) :
    smoothnessSensor p q h_e K_e u_e u_star =
      1 - (min 1 (scaledElemSeminorm p h_e K_e (u_e - u_star) /
        scaledElemSeminorm p h_e K_e u_e)) ^ q := rfl

/-- For `0 < q`, `smoothnessSensor p q h_e K_e u_e u_star` lies in $[0, 1]$. -/
theorem smoothnessSensor_mem_Icc (p : ℕ) {q : ℝ} (hq : 0 < q) (h_e : ℝ)
    (K_e : Set (ESpace d)) (u_e u_star : ESpace d → ℝ) :
    smoothnessSensor p q h_e K_e u_e u_star ∈ Set.Icc 0 1 := by
  rw [smoothnessSensor_def]
  let m := min 1 (scaledElemSeminorm p h_e K_e (u_e - u_star) / scaledElemSeminorm p h_e K_e u_e)
  have hm0 : 0 ≤ m := le_min zero_le_one
    (div_nonneg (scaledElemSeminorm_nonneg _ _ _ _) (scaledElemSeminorm_nonneg _ _ _ _))
  exact ⟨by linarith [Real.rpow_le_one hm0 (min_le_left _ _) hq.le],
    by linarith [Real.rpow_nonneg hm0 q]⟩

theorem smoothnessSensor_self (p : ℕ) {q : ℝ} (hq : 0 < q) (h_e : ℝ) (K_e : Set (ESpace d))
    (u_e : ESpace d → ℝ) : smoothnessSensor p q h_e K_e u_e u_e = 1 := by
  rw [smoothnessSensor_def, sub_self, scaledElemSeminorm_zero, zero_div,
    min_eq_right zero_le_one, Real.zero_rpow hq.ne', sub_zero]

/-- Adding any constant cell-average correction to `u_star` leaves `smoothnessSensor` unchanged. -/
theorem smoothnessSensor_add_const_right (p : ℕ) (q h_e : ℝ) (K_e : Set (ESpace d))
    (u_e u_star : ESpace d → ℝ) (c : ℝ) :
    smoothnessSensor p q h_e K_e u_e (u_star + fun _ ↦ c) =
      smoothnessSensor p q h_e K_e u_e u_star := by
  have hsub : u_e - (u_star + fun _ ↦ c) = (u_e - u_star) + fun _ ↦ -c := by
    ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [smoothnessSensor_def, smoothnessSensor_def, hsub, scaledElemSeminorm_add_const]

theorem smoothnessSensor_eq_zero_of_le (p : ℕ) (q : ℝ) {h_e : ℝ} {K_e : Set (ESpace d)}
    {u_e u_star : ESpace d → ℝ} (hu_pos : 0 < scaledElemSeminorm p h_e K_e u_e)
    (hle : scaledElemSeminorm p h_e K_e u_e ≤ scaledElemSeminorm p h_e K_e (u_e - u_star)) :
    smoothnessSensor p q h_e K_e u_e u_star = 0 := by
  rw [smoothnessSensor_def, min_eq_left ((one_le_div hu_pos).mpr hle), Real.one_rpow, sub_self]

/-- Local artificial viscosity parameter $\nu_e = \frac{\lambda_e h_e}{2 p}$. -/
noncomputable def viscosityParam (lam_e h_e : ℝ) (p : ℕ) : ℝ := lam_e * h_e / (2 * (p : ℝ))
theorem viscosityParam_def (lam_e h_e : ℝ) (p : ℕ) :
    viscosityParam lam_e h_e p = lam_e * h_e / (2 * (p : ℝ)) := rfl
theorem viscosityParam_nonneg {lam_e h_e : ℝ} (hlam : 0 ≤ lam_e) (hh : 0 ≤ h_e) (p : ℕ) :
    0 ≤ viscosityParam lam_e h_e p := by rw [viscosityParam_def]; positivity
theorem viscosityParam_pos {lam_e h_e : ℝ} {p : ℕ} (hlam : 0 < lam_e) (hh : 0 < h_e)
    (hp : 0 < p) : 0 < viscosityParam lam_e h_e p := by rw [viscosityParam_def]; positivity

/-- Elementwise low-order artificial diffusion operator
$s_h^{e,L}(u, v) = \nu_e \int_{K_e} \nabla v \cdot \nabla u \, \mathrm{d}\mathbf{x}$. -/
noncomputable def lowOrderStabElem (K_e : Set (ESpace d)) (ν_e : ℝ) (u v : ESpace d → ℝ) : ℝ :=
  ν_e * ∫ x in K_e, inner ℝ (euclidGrad v x) (euclidGrad u x)

/-- Elementwise high-order projection-fluctuation stabilization operator
$s_h^{e,H}(u, v) = \nu_e \int_{K_e} \nabla v \cdot (\nabla u - P_h \nabla u) \,
\mathrm{d}\mathbf{x}$. -/
noncomputable def highOrderStabElem (K_e : Set (ESpace d)) (ν_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d)) (u v : ESpace d → ℝ) : ℝ :=
  ν_e * ∫ x in K_e, inner ℝ (euclidGrad v x) (euclidGrad u x - P_h (euclidGrad u) x)

/-- Elementwise nonlinear blended stabilization operator
$s_h^e(u, v) = \gamma_e s_h^{e,H}(u, v) + (1 - \gamma_e) s_h^{e,L}(u, v)$. -/
noncomputable def blendedStabElem (K_e : Set (ESpace d)) (ν_e γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d)) (u v : ESpace d → ℝ) : ℝ :=
  γ_e * highOrderStabElem K_e ν_e P_h u v + (1 - γ_e) * lowOrderStabElem K_e ν_e u v

theorem lowOrderStabElem_def (K_e : Set (ESpace d)) (ν_e : ℝ) (u v : ESpace d → ℝ) :
    lowOrderStabElem K_e ν_e u v = ν_e * ∫ x in K_e, inner ℝ (euclidGrad v x) (euclidGrad u x) :=
  rfl
theorem highOrderStabElem_def (K_e : Set (ESpace d)) (ν_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d)) (u v : ESpace d → ℝ) :
    highOrderStabElem K_e ν_e P_h u v =
      ν_e * ∫ x in K_e, inner ℝ (euclidGrad v x) (euclidGrad u x - P_h (euclidGrad u) x) := rfl
theorem blendedStabElem_def (K_e : Set (ESpace d)) (ν_e γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d)) (u v : ESpace d → ℝ) :
    blendedStabElem K_e ν_e γ_e P_h u v =
      γ_e * highOrderStabElem K_e ν_e P_h u v + (1 - γ_e) * lowOrderStabElem K_e ν_e u v := rfl

@[simp, grind =] theorem blendedStabElem_zero_gamma (K_e : Set (ESpace d)) (ν_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d)) (u v : ESpace d → ℝ) :
    blendedStabElem K_e ν_e 0 P_h u v = lowOrderStabElem K_e ν_e u v := by
  simp [blendedStabElem_def]
@[simp, grind =] theorem blendedStabElem_one_gamma (K_e : Set (ESpace d)) (ν_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d)) (u v : ESpace d → ℝ) :
    blendedStabElem K_e ν_e 1 P_h u v = highOrderStabElem K_e ν_e P_h u v := by
  simp [blendedStabElem_def]

theorem lowOrderStabElem_comm (K_e : Set (ESpace d)) (ν_e : ℝ) (u v : ESpace d → ℝ) :
    lowOrderStabElem K_e ν_e u v = lowOrderStabElem K_e ν_e v u := by
  rw [lowOrderStabElem_def, lowOrderStabElem_def]; congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    real_inner_comm (euclidGrad u x) (euclidGrad v x))
theorem lowOrderStabElem_self_eq (K_e : Set (ESpace d)) (ν_e : ℝ) (u : ESpace d → ℝ) :
    lowOrderStabElem K_e ν_e u u = ν_e * ∫ x in K_e, ‖euclidGrad u x‖ ^ 2 := by
  rw [lowOrderStabElem_def]; simp_rw [real_inner_self_eq_norm_sq]
theorem lowOrderStabElem_self_nonneg (K_e : Set (ESpace d)) {ν_e : ℝ} (hν : 0 ≤ ν_e)
    (u : ESpace d → ℝ) : 0 ≤ lowOrderStabElem K_e ν_e u u := by
  rw [lowOrderStabElem_self_eq]; exact mul_nonneg hν (integral_nonneg fun _ ↦ sq_nonneg _)
theorem lowOrderStabElem_const_right (K_e : Set (ESpace d)) (ν_e : ℝ) (u : ESpace d → ℝ) (c : ℝ) :
    lowOrderStabElem K_e ν_e u (fun _ ↦ c) = 0 := by
  rw [lowOrderStabElem_def, euclidGrad_const]; simp
theorem highOrderStabElem_const_right (K_e : Set (ESpace d)) (ν_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d)) (u : ESpace d → ℝ) (c : ℝ) :
    highOrderStabElem K_e ν_e P_h u (fun _ ↦ c) = 0 := by
  rw [highOrderStabElem_def, euclidGrad_const]; simp
/-- Conservation property: testing `blendedStabElem` against any constant function yields zero. -/
theorem blendedStabElem_const_right (K_e : Set (ESpace d)) (ν_e γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d)) (u : ESpace d → ℝ) (c : ℝ) :
    blendedStabElem K_e ν_e γ_e P_h u (fun _ ↦ c) = 0 := by
  rw [blendedStabElem_def, highOrderStabElem_const_right, lowOrderStabElem_const_right]; ring
theorem highOrderStabElem_eq_zero_of_proj_eq {K_e : Set (ESpace d)} (hK : MeasurableSet K_e)
    (ν_e : ℝ) (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d)) {u : ESpace d → ℝ}
    (hproj : ∀ x ∈ K_e, P_h (euclidGrad u) x = euclidGrad u x) (v : ESpace d → ℝ) :
    highOrderStabElem K_e ν_e P_h u v = 0 := by
  rw [highOrderStabElem_def]
  have hint0 : (∫ x in K_e, inner ℝ (euclidGrad v x) (euclidGrad u x - P_h (euclidGrad u) x)) =
      ∫ _x in K_e, (0 : ℝ) :=
    setIntegral_congr_fun hK fun x hx ↦ by rw [hproj x hx, sub_self, inner_zero_right]
  rw [hint0, integral_zero, mul_zero]

/-- Single-integral representation
$s_h^e(u, v) = \nu_e \int_{K_e} \nabla v \cdot (\nabla u - \gamma_e P_h \nabla u) \,
\mathrm{d}\mathbf{x}$. -/
theorem blendedStabElem_eq_simplified {K_e : Set (ESpace d)} (ν_e γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d)) {u v : ESpace d → ℝ}
    (hint_grad : IntegrableOn (fun x ↦ inner ℝ (euclidGrad v x) (euclidGrad u x)) K_e volume)
    (hint_proj : IntegrableOn
      (fun x ↦ inner ℝ (euclidGrad v x) (P_h (euclidGrad u) x)) K_e volume) :
    blendedStabElem K_e ν_e γ_e P_h u v =
      ν_e * ∫ x in K_e, inner ℝ (euclidGrad v x) (euclidGrad u x - γ_e • P_h (euclidGrad u) x) := by
  have hhigh : (fun x ↦ inner ℝ (euclidGrad v x) (euclidGrad u x - P_h (euclidGrad u) x)) =
      fun x ↦ inner ℝ (euclidGrad v x) (euclidGrad u x) -
        inner ℝ (euclidGrad v x) (P_h (euclidGrad u) x) := by ext x; exact inner_sub_right _ _ _
  have hrhs : (fun x ↦ inner ℝ (euclidGrad v x) (euclidGrad u x - γ_e • P_h (euclidGrad u) x)) =
      fun x ↦ inner ℝ (euclidGrad v x) (euclidGrad u x) -
        γ_e * inner ℝ (euclidGrad v x) (P_h (euclidGrad u) x) := by
    ext x; rw [inner_sub_right, real_inner_smul_right]
  rw [blendedStabElem_def, highOrderStabElem_def, lowOrderStabElem_def, hhigh, hrhs,
    integral_sub hint_grad hint_proj, integral_sub hint_grad (hint_proj.const_mul γ_e),
    integral_const_mul]; ring
end Stabilization

end Papers.arxiv_2601_16911
