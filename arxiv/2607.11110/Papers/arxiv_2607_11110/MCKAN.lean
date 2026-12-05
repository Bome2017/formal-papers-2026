module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aruzhan Tleubek, Salah A Faroughi, "Neural
   Discovery of Memory and Nonlocal Kernels in Integro-Differential Equations with Constrained
   Kolmogorov--Arnold Networks", arXiv:2607.11110 (v1), https://arxiv.org/abs/2607.11110v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2607_11110.BernsteinEdge
public import Papers.arxiv_2607_11110.CompositionRules

import PaperLib.Analysis.Polynomial.Bernstein
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Multi-Layer Monotone--Convex KAN Architecture and Shape-Preservation Theorem

This module formalizes the multi-layer Monotone--Convex Kolmogorov--Arnold Network (MC-KAN)
kernel parameterization, its unconstrained differentiable parameter realization, the main
inductive shape-preservation theorem across arbitrary network depth and hidden widths, interior
$C^2$ regularity and coordinate partial-derivative sign inequalities, amplitude and
instantaneous-modulus normalizations, non-implication of joint convexity from axis-wise
monotonicity and convexity, and intended-domain joint non-vacuity for `arXiv:2607.11110v1`,
proved under standard Lean axioms.

## Main declarations

- `coordSlice`, `partialDerivLag`, `partialDeriv2Lag`, `partialDerivLag_eq_fderiv`, and
  `IsAxiswiseMonotoneConvex`: univariate coordinate slices, first and second lag partial
  derivatives, Fréchet-derivative bridge, and closed-box axis-wise positivity, monotone
  decrease, and convexity.
- `kanWidth`, `mckanLayer`, `mckanState`, and `mckanKernel`: width sequence
  $[d, h_1, \dots, h_M, 1]$, averaged Bernstein edge layer map, recursive depth-$L$ state
  propagation, and scalar MC-KAN kernel evaluation on normalized space-time lags.
- `IsAdmissibleMCKANCoeff`, `reparamMCKANCoeff`, and `isAdmissibleMCKANCoeff_reparamMCKANCoeff`:
  layer-wise decreasing/increasing convex Bernstein coefficient admissibility and unconditional
  realization from unconstrained real weights.
- `mckanState_preserves_constraints`, `mckan_preserves_kernel_constraints`,
  `reparamMCKAN_preserves_kernel_constraints`,
  `reparamMCKAN_sigmoid_preserves_kernel_constraints`, and `mckan_interior_deriv_constraints`:
  inductive propagation of $(0, 1)$-bounds and axis-wise positivity, monotone decrease, and
  convexity across all layers, together with interior $C^2$ regularity and sign constraints on
  $\partial K / \partial \tau_i \le 0$ and $\partial^2 K / \partial \tau_i^2 \ge 0$.
- `IsAxiswiseMonotoneConvex.const_mul`, `normalizedMCKANKernel`, `normalizedMCKANKernel_at_min`,
  and `normalizedMCKANKernel_preserves_kernel_constraints`: positive amplitude scaling and
  unit-instantaneous-modulus normalization $K(\boldsymbol{\tau}) / K(\boldsymbol{\tau}^{\min})$.
- `axiswiseMonotoneConvex_not_imp_joint_convexOn`, `reparamMCKAN_max_lt_min`, and
  `exists_admissible_mckan_exp3`: counterexample refuting joint convexity on $[1/10, 1]^2$ for
  $K(\tau_1, \tau_2) = \exp(-\tau_1 \tau_2)$, strict end-to-end decay of reparameterized
  MC-KANs, and joint non-vacuity of the $[2, 4, 4, 1]$ degree-$6$ architecture.

## Source correspondence

- Kernel positivity and coordinate partial-derivative sign requirements
  (`\label{eq:kernel-properties}`, `main_arxiv_v1.tex:265-279`): `coordSlice`,
  `partialDerivLag`, `partialDeriv2Lag`, `IsAxiswiseMonotoneConvex`,
  `mckan_interior_deriv_constraints`.
- Multi-layer MC-KAN composition and node-averaged Bernstein layer map
  (`\label{eq:mc-kernel}`, `main_arxiv_v1.tex:326-352`, and
  instantaneous-modulus normalization at `main_arxiv_v1.tex:743-745`): `kanWidth`,
  `mckanLayer`, `mckanState`, `mckanKernel`, `normalizedMCKANKernel`.
- Unconstrained parameter vector realization (`\label{sec-appendix:implementation}`,
  `main_arxiv_v1.tex:1291-1309`): `IsAdmissibleMCKANCoeff`, `reparamMCKANCoeff`,
  `isAdmissibleMCKANCoeff_reparamMCKANCoeff`,
  `reparamMCKAN_sigmoid_preserves_kernel_constraints`.
- Main inductive shape-preservation theorem (`\label{thm:main}`,
  `main_arxiv_v1.tex:1183-1200`): `mckanState_preserves_constraints`,
  `mckan_preserves_kernel_constraints`.
- Axis-wise versus joint convexity remark (Remark A.4, `main_arxiv_v1.tex:1202-1204`):
  `axiswiseMonotoneConvex_not_imp_joint_convexOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_11110

open scoped ContDiff

/-! ### Coordinate Slices, Axis-Wise Partial Derivatives, and Shape Constraints -/

/-- Univariate slice $x \mapsto K(\tau_1, \dots, x, \dots, \tau_d)$ of a multivariate lag
kernel $K : \mathbb{R}^d \to \mathbb{R}$ along coordinate $i$ through $\boldsymbol{\tau}$. -/
def coordSlice {d : ℕ} (K : (Fin d → ℝ) → ℝ) (τ : Fin d → ℝ) (i : Fin d) (x : ℝ) : ℝ :=
  K (Function.update τ i x)

/-- Unapplied definitional equation for `coordSlice`. -/
theorem coordSlice_def {d : ℕ} (K : (Fin d → ℝ) → ℝ) (τ : Fin d → ℝ) (i : Fin d) :
    coordSlice K τ i = fun x ↦ K (Function.update τ i x) := by rfl

/-- Pointwise evaluation of `coordSlice`. -/
@[simp, grind =]
theorem coordSlice_apply {d : ℕ} (K : (Fin d → ℝ) → ℝ) (τ : Fin d → ℝ) (i : Fin d) (x : ℝ) :
    coordSlice K τ i x = K (Function.update τ i x) := by rfl

/-- First-order coordinate partial derivative $\partial K / \partial \tau_i$ at
$\boldsymbol{\tau}$. -/
noncomputable def partialDerivLag {d : ℕ} (K : (Fin d → ℝ) → ℝ) (τ : Fin d → ℝ)
    (i : Fin d) : ℝ :=
  deriv (coordSlice K τ i) (τ i)

/-- Unapplied definitional equation for `partialDerivLag`. -/
theorem partialDerivLag_def {d : ℕ} (K : (Fin d → ℝ) → ℝ) :
    partialDerivLag K = fun τ i ↦ deriv (coordSlice K τ i) (τ i) := by rfl

/-- Pointwise evaluation of `partialDerivLag`. -/
@[simp, grind =]
theorem partialDerivLag_apply {d : ℕ} (K : (Fin d → ℝ) → ℝ) (τ : Fin d → ℝ) (i : Fin d) :
    partialDerivLag K τ i = deriv (coordSlice K τ i) (τ i) := by rfl

/-- Second-order coordinate partial derivative $\partial^2 K / \partial \tau_i^2$ at
$\boldsymbol{\tau}$. -/
noncomputable def partialDeriv2Lag {d : ℕ} (K : (Fin d → ℝ) → ℝ) (τ : Fin d → ℝ)
    (i : Fin d) : ℝ :=
  deriv (deriv (coordSlice K τ i)) (τ i)

/-- Unapplied definitional equation for `partialDeriv2Lag`. -/
theorem partialDeriv2Lag_def {d : ℕ} (K : (Fin d → ℝ) → ℝ) :
    partialDeriv2Lag K = fun τ i ↦ deriv (deriv (coordSlice K τ i)) (τ i) := by rfl

/-- Pointwise evaluation of `partialDeriv2Lag`. -/
@[simp, grind =]
theorem partialDeriv2Lag_apply {d : ℕ} (K : (Fin d → ℝ) → ℝ) (τ : Fin d → ℝ) (i : Fin d) :
    partialDeriv2Lag K τ i = deriv (deriv (coordSlice K τ i)) (τ i) := by rfl

/-- When $K$ is Fréchet differentiable at $\boldsymbol{\tau}$, `partialDerivLag K τ i` equals
the Fréchet derivative applied to the $i$-th standard basis vector. -/
theorem partialDerivLag_eq_fderiv {d : ℕ} {K : (Fin d → ℝ) → ℝ} {τ : Fin d → ℝ}
    (hK : DifferentiableAt ℝ K τ) (i : Fin d) :
    partialDerivLag K τ i = (fderiv ℝ K τ) (Pi.single i 1) := by
  have hu : HasDerivAt (Function.update τ i) (Pi.single i 1) (τ i) := by
    convert (hasFDerivAt_update τ (τ i)).hasDerivAt using 1
    ext j
    rcases eq_or_ne j i with rfl | hji <;> simp [*]
  have hK' : HasFDerivAt K (fderiv ℝ K τ) (Function.update τ i (τ i)) := by
    simpa [Function.update_self] using hK.hasFDerivAt
  rw [partialDerivLag_apply, coordSlice_def]
  exact (hK'.comp_hasDerivAt (τ i) hu).deriv

/-- Closed-box axis-wise kernel shape predicate requiring strict positivity on `lagDomain` and
univariate monotone decrease and convexity along every coordinate slice. -/
def IsAxiswiseMonotoneConvex {d : ℕ} (τMin τMax : Fin d → ℝ) (K : (Fin d → ℝ) → ℝ) : Prop :=
  (∀ τ ∈ lagDomain τMin τMax, 0 < K τ) ∧
    (∀ τ ∈ lagDomain τMin τMax, ∀ i : Fin d,
      AntitoneOn (coordSlice K τ i) (Set.Icc (τMin i) (τMax i))) ∧
    (∀ τ ∈ lagDomain τMin τMax, ∀ i : Fin d,
      ConvexOn ℝ (Set.Icc (τMin i) (τMax i)) (coordSlice K τ i))

/-- Equivalence unfolding `IsAxiswiseMonotoneConvex`. -/
@[simp, grind =]
theorem isAxiswiseMonotoneConvex_iff {d : ℕ} {τMin τMax : Fin d → ℝ}
    {K : (Fin d → ℝ) → ℝ} :
    IsAxiswiseMonotoneConvex τMin τMax K ↔
      (∀ τ ∈ lagDomain τMin τMax, 0 < K τ) ∧
        (∀ τ ∈ lagDomain τMin τMax, ∀ i : Fin d,
          AntitoneOn (coordSlice K τ i) (Set.Icc (τMin i) (τMax i))) ∧
        (∀ τ ∈ lagDomain τMin τMax, ∀ i : Fin d,
          ConvexOn ℝ (Set.Icc (τMin i) (τMax i)) (coordSlice K τ i)) := by rfl

/-! ### KAN Architecture Widths and Multi-Layer MC-KAN Composition -/

/-- Layer width profile $[d, h_1, \dots, h_M, 1]$ of a scalar-output KAN with $d$ inputs and
$M$ hidden layers of widths $h : \mathrm{Fin}\,M \to \mathbb{N}$. -/
@[expose]
def kanWidth (d : ℕ) {M : ℕ} (h : Fin M → ℕ) : Fin (M + 2) → ℕ :=
  Fin.cases d (Fin.lastCases 1 h)

/-- Unapplied definitional equation for `kanWidth`. -/
theorem kanWidth_def (d : ℕ) {M : ℕ} (h : Fin M → ℕ) :
    kanWidth d h = Fin.cases d (Fin.lastCases 1 h) := by rfl

/-- Input layer width $h_0 = d$ of `kanWidth`. -/
@[simp]
theorem kanWidth_zero (d : ℕ) {M : ℕ} (h : Fin M → ℕ) : kanWidth d h 0 = d := by
  simp [kanWidth_def]

/-- Scalar output layer width $h_{M+1} = 1$ of `kanWidth`. -/
@[simp]
theorem kanWidth_last (d : ℕ) {M : ℕ} (h : Fin M → ℕ) :
    kanWidth d h (Fin.last (M + 1)) = 1 := by
  simp [kanWidth_def, ← Fin.succ_last]

/-- Hidden layer width $h_{k+1} = h(k)$ of `kanWidth` for $k \in \{0, \dots, M - 1\}$. -/
@[simp]
theorem kanWidth_succ_castSucc (d : ℕ) {M : ℕ} (h : Fin M → ℕ) (k : Fin M) :
    kanWidth d h k.castSucc.succ = h k := by
  simp [kanWidth_def]

/-- Nonzero instance for the scalar output width `kanWidth d h (Fin.last (M + 1)) = 1`. -/
instance instNeZeroKanWidthLast (d : ℕ) {M : ℕ} (h : Fin M → ℕ) :
    NeZero (kanWidth d h (Fin.last (M + 1))) := ⟨by simp⟩

/-- Every incoming layer width `kanWidth d h l.castSucc` is positive when $d > 0$ and all
hidden widths $h(k) > 0$. -/
theorem kanWidth_castSucc_pos {d M : ℕ} {h : Fin M → ℕ} (hd : 0 < d)
    (hh : ∀ k : Fin M, 0 < h k) (l : Fin (M + 1)) :
    0 < kanWidth d h l.castSucc := by
  refine Fin.cases (by simpa using hd) (fun k ↦ ?_) l
  have hcast : k.succ.castSucc = k.castSucc.succ := rfl
  rw [hcast, kanWidth_succ_castSucc]
  exact hh k

/-- Single MC-KAN layer computing the node average of degree-$N$ Bernstein edge evaluations. -/
noncomputable def mckanLayer (N : ℕ) {hIn hOut : ℕ}
    (c : Fin hOut → Fin hIn → Fin (N + 1) → ℝ) (z : Fin hIn → ℝ) (p : Fin hOut) : ℝ :=
  nodeAverage (fun q : Fin hIn ↦ bernsteinEdge N (c p q) (z q))

/-- Unapplied definitional equation for `mckanLayer`. -/
theorem mckanLayer_def (N : ℕ) {hIn hOut : ℕ} (c : Fin hOut → Fin hIn → Fin (N + 1) → ℝ) :
    mckanLayer N c =
      fun z p ↦ nodeAverage (fun q : Fin hIn ↦ bernsteinEdge N (c p q) (z q)) := by rfl

/-- Pointwise evaluation of `mckanLayer`. -/
@[simp, grind =]
theorem mckanLayer_apply (N : ℕ) {hIn hOut : ℕ}
    (c : Fin hOut → Fin hIn → Fin (N + 1) → ℝ) (z : Fin hIn → ℝ) (p : Fin hOut) :
    mckanLayer N c z p = nodeAverage (fun q : Fin hIn ↦ bernsteinEdge N (c p q) (z q)) := by rfl

/-- Explicit normalized sum $(1 / h_{\mathrm{in}}) \sum_q \phi_{p,q}(z_q)$ for `mckanLayer`. -/
theorem mckanLayer_eq_avg_sum (N : ℕ) {hIn hOut : ℕ}
    (c : Fin hOut → Fin hIn → Fin (N + 1) → ℝ) (z : Fin hIn → ℝ) (p : Fin hOut) :
    mckanLayer N c z p = (1 / (hIn : ℝ)) * ∑ q : Fin hIn, bernsteinEdge N (c p q) (z q) := by
  rw [mckanLayer_apply, nodeAverage_apply]

/-- Recursive layer-by-layer state trajectory $\mathbf{z}^{(0)}, \dots, \mathbf{z}^{(L)}$ of a
depth-$L$ MC-KAN starting from initial normalized vector $\mathbf{z}^{(0)}$. -/
noncomputable def mckanState (N : ℕ) {L : ℕ} {w : Fin (L + 1) → ℕ}
    (c : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → Fin (N + 1) → ℝ)
    (z₀ : Fin (w 0) → ℝ) : ∀ l : Fin (L + 1), Fin (w l) → ℝ :=
  Fin.induction z₀ (fun l prev ↦ mckanLayer N (c l) prev)

/-- Unapplied definitional equation for `mckanState`. -/
theorem mckanState_def (N : ℕ) {L : ℕ} {w : Fin (L + 1) → ℕ}
    (c : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → Fin (N + 1) → ℝ)
    (z₀ : Fin (w 0) → ℝ) :
    mckanState N c z₀ = Fin.induction z₀ (fun l prev ↦ mckanLayer N (c l) prev) := by rfl

/-- Initial state identity $\mathbf{z}^{(0)} = z_0$ of `mckanState`. -/
@[simp]
theorem mckanState_zero (N : ℕ) {L : ℕ} {w : Fin (L + 1) → ℕ}
    (c : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → Fin (N + 1) → ℝ)
    (z₀ : Fin (w 0) → ℝ) : mckanState N c z₀ 0 = z₀ := by
  simp [mckanState_def]

/-- Layer transition $\mathbf{z}^{(l+1)} = \boldsymbol{\Phi}_l(\mathbf{z}^{(l)})$ of
`mckanState`. -/
@[simp]
theorem mckanState_succ (N : ℕ) {L : ℕ} {w : Fin (L + 1) → ℕ}
    (c : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → Fin (N + 1) → ℝ)
    (z₀ : Fin (w 0) → ℝ) (l : Fin L) :
    mckanState N c z₀ l.succ = mckanLayer N (c l) (mckanState N c z₀ l.castSucc) := by
  simp [mckanState_def]

private theorem mckanState_first (N : ℕ) {M : ℕ} {w : Fin (M + 2) → ℕ}
    (c : ∀ l : Fin (M + 1), Fin (w l.succ) → Fin (w l.castSucc) → Fin (N + 1) → ℝ)
    (z₀ : Fin (w 0) → ℝ) (p : Fin (w (0 : Fin (M + 1)).succ)) :
    mckanState N c z₀ (0 : Fin (M + 1)).succ p =
      nodeAverage (fun q : Fin (w 0) ↦ bernsteinEdge N (c 0 p q) (z₀ q)) := by rfl

/-- Scalar MC-KAN kernel $K(\boldsymbol{\tau}) = (\boldsymbol{\Phi}_{M+1} \circ \dots \circ
\boldsymbol{\Phi}_1)(\boldsymbol{\zeta}(\boldsymbol{\tau}))$ with architecture
$[d, h_1, \dots, h_M, 1]$ and Bernstein polynomial degree $N$. -/
noncomputable def mckanKernel {d M : ℕ} (h : Fin M → ℕ) (N : ℕ)
    (c : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (N + 1) → ℝ)
    (τMin τMax α τ : Fin d → ℝ) : ℝ :=
  mckanState N c (lagNormalize τMin τMax α τ) (Fin.last (M + 1)) 0

/-- Unapplied definitional equation for `mckanKernel`. -/
theorem mckanKernel_def {d M : ℕ} (h : Fin M → ℕ) (N : ℕ)
    (c : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (N + 1) → ℝ)
    (τMin τMax α : Fin d → ℝ) :
    mckanKernel h N c τMin τMax α =
      fun τ ↦ mckanState N c (lagNormalize τMin τMax α τ) (Fin.last (M + 1)) 0 := by rfl

/-- Pointwise evaluation of `mckanKernel`. -/
@[simp, grind =]
theorem mckanKernel_apply {d M : ℕ} (h : Fin M → ℕ) (N : ℕ)
    (c : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (N + 1) → ℝ)
    (τMin τMax α τ : Fin d → ℝ) :
    mckanKernel h N c τMin τMax α τ =
      mckanState N c (lagNormalize τMin τMax α τ) (Fin.last (M + 1)) 0 := by rfl

/-! ### Admissible and Differentiably Reparameterized Network Coefficients -/

/-- Layer-wise Bernstein coefficient admissibility for a depth-$L$ MC-KAN: the first edge layer
($l = 0$) satisfies `IsDecreasingConvexCoeff` and subsequent layers ($l \ge 1$) satisfy
`IsIncreasingConvexCoeff`. -/
def IsAdmissibleMCKANCoeff {L : ℕ} {w : Fin (L + 1) → ℕ} {N : ℕ}
    (c : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → Fin (N + 1) → ℝ) : Prop :=
  ∀ (l : Fin L) (p : Fin (w l.succ)) (q : Fin (w l.castSucc)),
    if l.1 = 0 then IsDecreasingConvexCoeff (c l p q) else IsIncreasingConvexCoeff (c l p q)

/-- Equivalence unfolding `IsAdmissibleMCKANCoeff`. -/
@[simp, grind =]
theorem isAdmissibleMCKANCoeff_iff {L : ℕ} {w : Fin (L + 1) → ℕ} {N : ℕ}
    {c : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → Fin (N + 1) → ℝ} :
    IsAdmissibleMCKANCoeff c ↔
      ∀ (l : Fin L) (p : Fin (w l.succ)) (q : Fin (w l.castSucc)),
        if l.1 = 0 then IsDecreasingConvexCoeff (c l p q)
        else IsIncreasingConvexCoeff (c l p q) := by rfl

/-- First-layer edges of an admissible MC-KAN coefficient family satisfy
`IsDecreasingConvexCoeff`. -/
theorem IsAdmissibleMCKANCoeff.zero {L : ℕ} {w : Fin (L + 1) → ℕ} {N : ℕ}
    {c : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → Fin (N + 1) → ℝ}
    (hc : IsAdmissibleMCKANCoeff c) (hL : 0 < L)
    (p : Fin (w (⟨0, hL⟩ : Fin L).succ)) (q : Fin (w (⟨0, hL⟩ : Fin L).castSucc)) :
    IsDecreasingConvexCoeff (c ⟨0, hL⟩ p q) := by
  simpa using hc ⟨0, hL⟩ p q

/-- Deeper-layer edges ($l \ne 0$) of an admissible MC-KAN coefficient family satisfy
`IsIncreasingConvexCoeff`. -/
theorem IsAdmissibleMCKANCoeff.succ {L : ℕ} {w : Fin (L + 1) → ℕ} {N : ℕ}
    {c : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → Fin (N + 1) → ℝ}
    (hc : IsAdmissibleMCKANCoeff c) {l : Fin L} (hl : l.1 ≠ 0)
    (p : Fin (w l.succ)) (q : Fin (w l.castSucc)) :
    IsIncreasingConvexCoeff (c l p q) := by
  simpa [hl] using hc l p q

/-- Unconstrained-to-admissible Bernstein coefficient generator across all layers of a depth-$L$
MC-KAN, applying `reparamDecCoeff` on the first layer and `reparamIncCoeff` on deeper layers. -/
noncomputable def reparamMCKANCoeff {L : ℕ} {w : Fin (L + 1) → ℕ} (N : ℕ) (ε : ℝ)
    (ρ : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → Fin (N - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → ℝ)
    (l : Fin L) (p : Fin (w l.succ)) (q : Fin (w l.castSucc)) : Fin (N + 1) → ℝ :=
  if l.1 = 0 then
    reparamDecCoeff N ε (ρ l p q) (ρAnchor l p q) (ρLevel l p q) (ρFloor l p q)
  else
    reparamIncCoeff N ε (ρ l p q) (ρAnchor l p q) (ρLevel l p q) (ρFloor l p q)

/-- Unapplied definitional equation for `reparamMCKANCoeff`. -/
theorem reparamMCKANCoeff_def {L : ℕ} {w : Fin (L + 1) → ℕ} (N : ℕ) (ε : ℝ)
    (ρ : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → Fin (N - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → ℝ) :
    reparamMCKANCoeff N ε ρ ρAnchor ρLevel ρFloor = fun l p q ↦
      if l.1 = 0 then
        reparamDecCoeff N ε (ρ l p q) (ρAnchor l p q) (ρLevel l p q) (ρFloor l p q)
      else
        reparamIncCoeff N ε (ρ l p q) (ρAnchor l p q) (ρLevel l p q) (ρFloor l p q) := by rfl

/-- Pointwise evaluation of `reparamMCKANCoeff`. -/
@[simp, grind =]
theorem reparamMCKANCoeff_apply {L : ℕ} {w : Fin (L + 1) → ℕ} (N : ℕ) (ε : ℝ)
    (ρ : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → Fin (N - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → ℝ)
    (l : Fin L) (p : Fin (w l.succ)) (q : Fin (w l.castSucc)) :
    reparamMCKANCoeff N ε ρ ρAnchor ρLevel ρFloor l p q =
      if l.1 = 0 then
        reparamDecCoeff N ε (ρ l p q) (ρAnchor l p q) (ρLevel l p q) (ρFloor l p q)
      else
        reparamIncCoeff N ε (ρ l p q) (ρAnchor l p q) (ρLevel l p q) (ρFloor l p q) := by rfl

/-- For polynomial degree $N \ge 1$, `reparamMCKANCoeff` produces an admissible MC-KAN
coefficient family for arbitrary unconstrained real parameters. -/
theorem isAdmissibleMCKANCoeff_reparamMCKANCoeff {L : ℕ} {w : Fin (L + 1) → ℕ} {N : ℕ}
    (hN : 1 ≤ N) (ε : ℝ)
    (ρ : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → Fin (N - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → ℝ) :
    IsAdmissibleMCKANCoeff (reparamMCKANCoeff N ε ρ ρAnchor ρLevel ρFloor) := by
  rw [isAdmissibleMCKANCoeff_iff]
  intro l p q
  rw [reparamMCKANCoeff_apply]
  split_ifs with hl
  · exact isDecreasingConvexCoeff_reparamDecCoeff hN ε
      (ρ l p q) (ρAnchor l p q) (ρLevel l p q) (ρFloor l p q)
  · exact isIncreasingConvexCoeff_reparamIncCoeff hN ε
      (ρ l p q) (ρAnchor l p q) (ρLevel l p q) (ρFloor l p q)

/-! ### Inductive Layer Propagation, Main Theorem, and Interior Differential Constraints -/

/-- Inductive layer propagation theorem: for positive incoming widths, valid lag bounds
$\tau_i^{\min} < \tau_i^{\max}$, normalization exponents $\alpha_i \in (0, 1]$, and admissible
MC-KAN coefficients, every post-edge layer node output $z_p^{(m+1)}(\boldsymbol{\tau})$ stays
strictly in $(0, 1)$ and satisfies `IsAxiswiseMonotoneConvex` on `lagDomain`. -/
theorem mckanState_preserves_constraints {L N : ℕ} {w : Fin (L + 1) → ℕ}
    (hw : ∀ l : Fin L, 0 < w l.castSucc)
    {c : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → Fin (N + 1) → ℝ}
    (hc : IsAdmissibleMCKANCoeff c)
    {τMin τMax α : Fin (w 0) → ℝ} (hτ : ∀ i, τMin i < τMax i)
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 1) (m : Fin L) (p : Fin (w m.succ)) :
    (∀ τ ∈ lagDomain τMin τMax,
      mckanState N c (lagNormalize τMin τMax α τ) m.succ p ∈ Set.Ioo (0 : ℝ) 1) ∧
      IsAxiswiseMonotoneConvex τMin τMax
        (fun τ ↦ mckanState N c (lagNormalize τMin τMax α τ) m.succ p) := by
  rcases L with _ | M
  · exact m.elim0
  · refine Fin.induction ?_ (fun l ih p ↦ ?_) m p
    · intro p
      have hdec : ∀ q : Fin (w 0), IsDecreasingConvexCoeff (c 0 p q) :=
        fun q ↦ hc.zero (Nat.succ_pos M) p q
      have hIoo : ∀ τ ∈ lagDomain τMin τMax,
          mckanState N c (lagNormalize τMin τMax α τ) (0 : Fin (M + 1)).succ p ∈
            Set.Ioo (0 : ℝ) 1 := by
        intro τ hmem
        rw [mckanState_first]
        have hw0 : 0 < w 0 := hw 0
        refine nodeAverage_mem_Ioo hw0 fun q ↦
          bernsteinEdge_mem_Ioo (isDecreasingConvexCoeff_iff.mp (hdec q)).1 ?_
        rw [lagNormalize_apply]
        exact mapsTo_powerLawNormalize (hτ q) (hα q) (mem_lagDomain_iff.mp hmem q)
      have hboth (τ : Fin (w 0) → ℝ) (i : Fin (w 0)) :
          let f := coordSlice (fun τ' ↦
            mckanState N c (lagNormalize τMin τMax α τ') (0 : Fin (M + 1)).succ p) τ i
          AntitoneOn f (Set.Icc (τMin i) (τMax i)) ∧
            ConvexOn ℝ (Set.Icc (τMin i) (τMax i)) f := by
        dsimp only
        have hslice : coordSlice (fun τ' ↦
            mckanState N c (lagNormalize τMin τMax α τ') (0 : Fin (M + 1)).succ p) τ i =
            fun x ↦ nodeAverage (fun q : Fin (w 0) ↦
              bernsteinEdge N (c 0 p q)
                (lagNormalize τMin τMax α (Function.update τ i x) q)) := by
          ext x; rw [coordSlice_apply, mckanState_first]
        rw [hslice]
        have hedge (q : Fin (w 0)) :
            let eq := fun x ↦ bernsteinEdge N (c 0 p q)
              (lagNormalize τMin τMax α (Function.update τ i x) q)
            AntitoneOn eq (Set.Icc (τMin i) (τMax i)) ∧
              ConvexOn ℝ (Set.Icc (τMin i) (τMax i)) eq := by
          dsimp only
          rcases eq_or_ne q i with rfl | hqi
          · simp_rw [lagNormalize_update_same]
            have hcq := isDecreasingConvexCoeff_iff.mp (hdec q)
            exact (first_layer_composition (mapsTo_powerLawNormalize (hτ q) (hα q))
              (monotoneOn_powerLawNormalize (hτ q) (hα q).1)
              (concaveOn_powerLawNormalize (hτ q) (hα q))
              (fun z hz ↦ (bernsteinEdge_mem_Ioo hcq.1 hz).1)
              (antitoneOn_bernsteinEdge hcq.2.1) (convexOn_bernsteinEdge hcq.2.2)).2
          · simp_rw [lagNormalize_update_ne τMin τMax α τ hqi]
            exact ⟨antitoneOn_const, convexOn_const _ (convex_Icc (τMin i) (τMax i))⟩
        exact ⟨antitoneOn_nodeAverage fun q ↦ (hedge q).1,
          convexOn_nodeAverage (convex_Icc (τMin i) (τMax i)) fun q ↦ (hedge q).2⟩
      exact ⟨hIoo, isAxiswiseMonotoneConvex_iff.mpr ⟨fun τ hmem ↦ (hIoo τ hmem).1,
        fun τ _ i ↦ (hboth τ i).1, fun τ _ i ↦ (hboth τ i).2⟩⟩
    · have hinc : ∀ q : Fin (w l.succ.castSucc), IsIncreasingConvexCoeff (c l.succ p q) :=
        fun q ↦ hc.succ (Nat.succ_ne_zero l.1) p q
      have hIoo : ∀ τ ∈ lagDomain τMin τMax,
          mckanState N c (lagNormalize τMin τMax α τ) l.succ.succ p ∈ Set.Ioo (0 : ℝ) 1 := by
        intro τ hmem
        rw [mckanState_succ, mckanLayer_apply]
        refine nodeAverage_mem_Ioo (hw l.succ) fun q ↦ ?_
        exact bernsteinEdge_mem_Ioo (isIncreasingConvexCoeff_iff.mp (hinc q)).1
          (Set.Ioo_subset_Icc_self ((ih q).1 τ hmem))
      have hboth (τ : Fin (w 0) → ℝ) (hmem : τ ∈ lagDomain τMin τMax) (i : Fin (w 0)) :
          let f := coordSlice (fun τ' ↦
            mckanState N c (lagNormalize τMin τMax α τ') l.succ.succ p) τ i
          AntitoneOn f (Set.Icc (τMin i) (τMax i)) ∧
            ConvexOn ℝ (Set.Icc (τMin i) (τMax i)) f := by
        dsimp only
        have hslice : coordSlice (fun τ' ↦
            mckanState N c (lagNormalize τMin τMax α τ') l.succ.succ p) τ i =
            fun x ↦ nodeAverage (fun q : Fin (w l.succ.castSucc) ↦
              bernsteinEdge N (c l.succ p q)
                (coordSlice (fun τ' ↦
                  mckanState N c (lagNormalize τMin τMax α τ') l.castSucc.succ q) τ i x)) := by
          ext x; rw [coordSlice_apply, mckanState_succ, mckanLayer_apply]; rfl
        rw [hslice]
        have hedge (q : Fin (w l.succ.castSucc)) :
            let eq := fun x ↦ bernsteinEdge N (c l.succ p q)
              (coordSlice (fun τ' ↦
                mckanState N c (lagNormalize τMin τMax α τ') l.castSucc.succ q) τ i x)
            AntitoneOn eq (Set.Icc (τMin i) (τMax i)) ∧
              ConvexOn ℝ (Set.Icc (τMin i) (τMax i)) eq := by
          dsimp only
          have hprev_mc := isAxiswiseMonotoneConvex_iff.mp (ih q).2
          have hcq := isIncreasingConvexCoeff_iff.mp (hinc q)
          have hg_maps : Set.MapsTo
              (coordSlice (fun τ' ↦
                mckanState N c (lagNormalize τMin τMax α τ') l.castSucc.succ q) τ i)
              (Set.Icc (τMin i) (τMax i)) (Set.Icc 0 1) := fun x hx ↦
            Set.Ioo_subset_Icc_self
              ((ih q).1 (Function.update τ i x) ((update_mem_lagDomain_iff hmem i x).mpr hx))
          exact (deep_layer_composition_Icc hg_maps (hprev_mc.2.1 τ hmem i)
            (hprev_mc.2.2 τ hmem i) (fun z hz ↦ (bernsteinEdge_mem_Ioo hcq.1 hz).1)
            (monotoneOn_bernsteinEdge hcq.2.1) (convexOn_bernsteinEdge hcq.2.2)).2
        exact ⟨antitoneOn_nodeAverage fun q ↦ (hedge q).1,
          convexOn_nodeAverage (convex_Icc (τMin i) (τMax i)) fun q ↦ (hedge q).2⟩
      exact ⟨hIoo, isAxiswiseMonotoneConvex_iff.mpr ⟨fun τ hmem ↦ (hIoo τ hmem).1,
        fun τ hmem i ↦ (hboth τ hmem i).1, fun τ hmem i ↦ (hboth τ hmem i).2⟩⟩

/-- Main shape-preservation theorem for MC-KAN: for any positive input dimension $d > 0$,
arbitrary depth $M$ with positive hidden widths $h_k > 0$, Bernstein degree $N$, admissible
Bernstein coefficients, lag bounds $\tau_i^{\min} < \tau_i^{\max}$, and exponents
$\alpha_i \in (0, 1]$, `mckanKernel` maps `lagDomain` strictly into $(0, 1)$ and satisfies
`IsAxiswiseMonotoneConvex`. -/
theorem mckan_preserves_kernel_constraints {d M N : ℕ} {h : Fin M → ℕ}
    (hd : 0 < d) (hh : ∀ k : Fin M, 0 < h k)
    {c : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (N + 1) → ℝ}
    (hc : IsAdmissibleMCKANCoeff c)
    {τMin τMax α : Fin d → ℝ} (hτ : ∀ i, τMin i < τMax i)
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ τ ∈ lagDomain τMin τMax,
      mckanKernel h N c τMin τMax α τ ∈ Set.Ioo (0 : ℝ) 1) ∧
      IsAxiswiseMonotoneConvex τMin τMax (mckanKernel h N c τMin τMax α) := by
  rw [mckanKernel_def]
  exact mckanState_preserves_constraints (w := kanWidth d h)
    (kanWidth_castSucc_pos hd hh) hc hτ hα (Fin.last M)
    (0 : Fin (kanWidth d h (Fin.last (M + 1))))

/-- Unconstrained-weight MC-KAN shape-preservation guarantee for $N \ge 1$ and valid
normalization exponents $\alpha_i \in (0, 1]$. -/
theorem reparamMCKAN_preserves_kernel_constraints {d M N : ℕ} {h : Fin M → ℕ}
    (hd : 0 < d) (hh : ∀ k : Fin M, 0 < h k) (hN : 1 ≤ N) (ε : ℝ)
    (ρ : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (N - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → ℝ)
    {τMin τMax α : Fin d → ℝ} (hτ : ∀ i, τMin i < τMax i)
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ τ ∈ lagDomain τMin τMax,
      mckanKernel h N (reparamMCKANCoeff N ε ρ ρAnchor ρLevel ρFloor) τMin τMax α τ ∈
        Set.Ioo (0 : ℝ) 1) ∧
      IsAxiswiseMonotoneConvex τMin τMax
        (mckanKernel h N (reparamMCKANCoeff N ε ρ ρAnchor ρLevel ρFloor) τMin τMax α) :=
  mckan_preserves_kernel_constraints hd hh
    (isAdmissibleMCKANCoeff_reparamMCKANCoeff hN ε ρ ρAnchor ρLevel ρFloor) hτ hα

/-- Fully unconstrained MC-KAN shape-preservation guarantee with sigmoid-reparameterized
exponents $\alpha_i = \sigma(\tilde{\alpha}_i)$ and unconstrained real edge parameters. -/
theorem reparamMCKAN_sigmoid_preserves_kernel_constraints {d M N : ℕ} {h : Fin M → ℕ}
    (hd : 0 < d) (hh : ∀ k : Fin M, 0 < h k) (hN : 1 ≤ N) (ε : ℝ)
    (ρ : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (N - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → ℝ)
    (αTilde : Fin d → ℝ) {τMin τMax : Fin d → ℝ} (hτ : ∀ i, τMin i < τMax i) :
    (∀ τ ∈ lagDomain τMin τMax,
      mckanKernel h N (reparamMCKANCoeff N ε ρ ρAnchor ρLevel ρFloor) τMin τMax
        (fun i ↦ Real.sigmoid (αTilde i)) τ ∈ Set.Ioo (0 : ℝ) 1) ∧
      IsAxiswiseMonotoneConvex τMin τMax
        (mckanKernel h N (reparamMCKANCoeff N ε ρ ρAnchor ρLevel ρFloor) τMin τMax
          (fun i ↦ Real.sigmoid (αTilde i))) :=
  reparamMCKAN_preserves_kernel_constraints hd hh hN ε ρ ρAnchor ρLevel ρFloor hτ
    fun i ↦ sigmoid_mem_Ioc (αTilde i)

private theorem contDiffOn_coordSlice_mckanState {L N : ℕ} {w : Fin (L + 1) → ℕ}
    (c : ∀ l : Fin L, Fin (w l.succ) → Fin (w l.castSucc) → Fin (N + 1) → ℝ)
    {τMin τMax : Fin (w 0) → ℝ} (hτ : ∀ i, τMin i < τMax i)
    (α τ : Fin (w 0) → ℝ) (i : Fin (w 0)) :
    ∀ (l : Fin (L + 1)) (p : Fin (w l)),
      ContDiffOn ℝ 2
        (coordSlice (fun τ' ↦ mckanState N c (lagNormalize τMin τMax α τ') l p) τ i)
        (Set.Ioo (τMin i) (τMax i)) := by
  refine Fin.induction (fun p ↦ ?_) (fun l ih p ↦ ?_)
  · have hslice : coordSlice
        (fun τ' ↦ mckanState N c (lagNormalize τMin τMax α τ') 0 p) τ i =
        fun x ↦ lagNormalize τMin τMax α (Function.update τ i x) p := by
      ext x; rw [coordSlice_apply, mckanState_zero]
    rw [hslice]
    rcases eq_or_ne p i with rfl | hpi
    · simp_rw [lagNormalize_update_same]
      exact contDiffOn_powerLawNormalize_Ioo (hτ p) (α p)
    · simp_rw [lagNormalize_update_ne τMin τMax α τ hpi]
      exact contDiffOn_const
  · have hslice : coordSlice
        (fun τ' ↦ mckanState N c (lagNormalize τMin τMax α τ') l.succ p) τ i =
        fun x ↦ (1 / (w l.castSucc : ℝ)) * ∑ q : Fin (w l.castSucc),
          bernsteinEdge N (c l p q)
            (coordSlice (fun τ' ↦
              mckanState N c (lagNormalize τMin τMax α τ') l.castSucc q) τ i x) := by
      ext x; rw [coordSlice_apply, mckanState_succ, mckanLayer_eq_avg_sum]; rfl
    rw [hslice]
    refine contDiffOn_const.mul (ContDiffOn.sum fun q _ ↦ ?_)
    have hb : ContDiff ℝ 2 (bernsteinEdge N (c l p q)) :=
      (contDiff_bernsteinEdge N (c l p q)).of_le (by simp)
    exact hb.fun_comp_contDiffOn (ih q)

/-- Interior $C^2$ smoothness and partial-derivative sign guarantees on `interiorLagDomain`:
each coordinate slice of `mckanKernel` is $C^2$ on $(\tau_i^{\min}, \tau_i^{\max})$, and at any
interior point $\boldsymbol{\tau}$ satisfies $K(\boldsymbol{\tau}) > 0$,
$\partial K / \partial \tau_i \le 0$, and $\partial^2 K / \partial \tau_i^2 \ge 0$. -/
theorem mckan_interior_deriv_constraints {d M N : ℕ} {h : Fin M → ℕ}
    (hd : 0 < d) (hh : ∀ k : Fin M, 0 < h k)
    {c : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (N + 1) → ℝ}
    (hc : IsAdmissibleMCKANCoeff c)
    {τMin τMax α τ : Fin d → ℝ} (hτ : ∀ i, τMin i < τMax i)
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 1)
    (hmem : τ ∈ interiorLagDomain τMin τMax) (i : Fin d) :
    ContDiffOn ℝ 2 (coordSlice (mckanKernel h N c τMin τMax α) τ i)
        (Set.Ioo (τMin i) (τMax i)) ∧
      0 < mckanKernel h N c τMin τMax α τ ∧
      partialDerivLag (mckanKernel h N c τMin τMax α) τ i ≤ 0 ∧
      0 ≤ partialDeriv2Lag (mckanKernel h N c τMin τMax α) τ i := by
  set f := coordSlice (mckanKernel h N c τMin τMax α) τ i
  set s := Set.Ioo (τMin i) (τMax i)
  have hc2 : ContDiffOn ℝ 2 f s := by
    dsimp only [f, s]; rw [mckanKernel_def]
    exact contDiffOn_coordSlice_mckanState c hτ α τ i (Fin.last (M + 1)) 0
  have hclosed : τ ∈ lagDomain τMin τMax := interiorLagDomain_subset_lagDomain τMin τMax hmem
  have hmc := isAxiswiseMonotoneConvex_iff.mp
    (mckan_preserves_kernel_constraints hd hh hc hτ hα).2
  have hx : τ i ∈ s := mem_interiorLagDomain_iff.mp hmem i
  have hanti : AntitoneOn f s := (hmc.2.1 τ hclosed i).mono Set.Ioo_subset_Icc_self
  have hconv : ConvexOn ℝ s f :=
    (hmc.2.2 τ hclosed i).subset Set.Ioo_subset_Icc_self (convex_Ioo (τMin i) (τMax i))
  have hf_diff : DifferentiableOn ℝ f s := hc2.differentiableOn (by decide)
  have hmono_deriv : MonotoneOn (deriv f) s :=
    hconv.monotoneOn_deriv fun y hy ↦ (hf_diff y hy).differentiableAt (Ioo_mem_nhds hy.1 hy.2)
  refine ⟨hc2, hmc.1 τ hclosed, ?_, ?_⟩
  · rw [partialDerivLag_apply, ← derivWithin_of_isOpen isOpen_Ioo hx]
    exact hanti.derivWithin_nonpos
  · rw [partialDeriv2Lag_apply, ← derivWithin_of_isOpen isOpen_Ioo hx]
    exact hmono_deriv.derivWithin_nonneg

/-! ### Positive Amplitude Scaling and Instantaneous-Modulus Normalization -/

/-- Multiplying an axis-wise positive, monotone decreasing, convex kernel by any positive
amplitude $a > 0$ preserves `IsAxiswiseMonotoneConvex`. -/
theorem IsAxiswiseMonotoneConvex.const_mul {d : ℕ} {τMin τMax : Fin d → ℝ}
    {K : (Fin d → ℝ) → ℝ} (hK : IsAxiswiseMonotoneConvex τMin τMax K)
    {a : ℝ} (ha : 0 < a) :
    IsAxiswiseMonotoneConvex τMin τMax (fun τ ↦ a * K τ) := by
  have hK' := isAxiswiseMonotoneConvex_iff.mp hK
  refine isAxiswiseMonotoneConvex_iff.mpr ⟨fun τ hτ ↦ mul_pos ha (hK'.1 τ hτ), ?_, ?_⟩
  · intro τ hτ i x hx y hy hxy
    simp only [coordSlice_apply]
    exact mul_le_mul_of_nonneg_left (hK'.2.1 τ hτ i hx hy hxy) ha.le
  · intro τ hτ i
    have hsmul : coordSlice (fun τ' ↦ a * K τ') τ i = a • coordSlice K τ i := by
      ext x; simp [coordSlice_apply, smul_eq_mul]
    rw [hsmul]
    exact (hK'.2.2 τ hτ i).smul ha.le

/-- Multiplying `mckanKernel` by a positive amplitude $a > 0$ preserves positivity and interior
first- and second-order partial-derivative sign inequalities. -/
theorem const_mul_mckan_interior_deriv_constraints {d M N : ℕ} {h : Fin M → ℕ}
    (hd : 0 < d) (hh : ∀ k : Fin M, 0 < h k)
    {c : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (N + 1) → ℝ}
    (hc : IsAdmissibleMCKANCoeff c)
    {τMin τMax α τ : Fin d → ℝ} (hτ : ∀ i, τMin i < τMax i)
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 1)
    (hmem : τ ∈ interiorLagDomain τMin τMax) {a : ℝ} (ha : 0 < a) (i : Fin d) :
    0 < a * mckanKernel h N c τMin τMax α τ ∧
      partialDerivLag (fun τ' ↦ a * mckanKernel h N c τMin τMax α τ') τ i ≤ 0 ∧
      0 ≤ partialDeriv2Lag (fun τ' ↦ a * mckanKernel h N c τMin τMax α τ') τ i := by
  obtain ⟨_, hpos, hd1, hd2⟩ := mckan_interior_deriv_constraints hd hh hc hτ hα hmem i
  have hslice : coordSlice (fun τ' ↦ a * mckanKernel h N c τMin τMax α τ') τ i =
      fun x ↦ a * coordSlice (mckanKernel h N c τMin τMax α) τ i x := by
    ext x; simp [coordSlice_apply]
  have hd_fun : deriv (coordSlice (fun τ' ↦ a * mckanKernel h N c τMin τMax α τ') τ i) =
      fun x ↦ a * deriv (coordSlice (mckanKernel h N c τMin τMax α) τ i) x := by
    ext x; rw [hslice, deriv_const_mul_field]
  refine ⟨mul_pos ha hpos, ?_, ?_⟩
  · rw [partialDerivLag_apply, hd_fun]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le hd1
  · rw [partialDeriv2Lag_apply, hd_fun, deriv_const_mul_field]
    exact mul_nonneg ha.le hd2

/-- Instantaneous-modulus normalized MC-KAN kernel
$K_{\mathrm{norm}}(\boldsymbol{\tau}) = K(\boldsymbol{\tau}) / K(\boldsymbol{\tau}^{\min})$
enforcing unit initial modulus at the minimum lag vector $\boldsymbol{\tau}^{\min}$. -/
noncomputable def normalizedMCKANKernel {d M : ℕ} (h : Fin M → ℕ) (N : ℕ)
    (c : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (N + 1) → ℝ)
    (τMin τMax α τ : Fin d → ℝ) : ℝ :=
  mckanKernel h N c τMin τMax α τ / mckanKernel h N c τMin τMax α τMin

/-- Unapplied definitional equation for `normalizedMCKANKernel`. -/
theorem normalizedMCKANKernel_def {d M : ℕ} (h : Fin M → ℕ) (N : ℕ)
    (c : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (N + 1) → ℝ)
    (τMin τMax α : Fin d → ℝ) :
    normalizedMCKANKernel h N c τMin τMax α =
      fun τ ↦ mckanKernel h N c τMin τMax α τ / mckanKernel h N c τMin τMax α τMin := by rfl

/-- Pointwise evaluation of `normalizedMCKANKernel`. -/
@[simp, grind =]
theorem normalizedMCKANKernel_apply {d M : ℕ} (h : Fin M → ℕ) (N : ℕ)
    (c : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (N + 1) → ℝ)
    (τMin τMax α τ : Fin d → ℝ) :
    normalizedMCKANKernel h N c τMin τMax α τ =
      mckanKernel h N c τMin τMax α τ / mckanKernel h N c τMin τMax α τMin := by rfl

/-- Unit instantaneous modulus $K_{\mathrm{norm}}(\boldsymbol{\tau}^{\min}) = 1$ at the minimum
lag point. -/
theorem normalizedMCKANKernel_at_min {d M N : ℕ} {h : Fin M → ℕ}
    (hd : 0 < d) (hh : ∀ k : Fin M, 0 < h k)
    {c : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (N + 1) → ℝ}
    (hc : IsAdmissibleMCKANCoeff c)
    {τMin τMax α : Fin d → ℝ} (hτ : ∀ i, τMin i < τMax i)
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 1) :
    normalizedMCKANKernel h N c τMin τMax α τMin = 1 := by
  have hmin_mem : τMin ∈ lagDomain τMin τMax :=
    mem_lagDomain_iff.mpr fun i ↦ ⟨le_rfl, (hτ i).le⟩
  have hpos : 0 < mckanKernel h N c τMin τMax α τMin :=
    ((mckan_preserves_kernel_constraints hd hh hc hτ hα).1 τMin hmin_mem).1
  rw [normalizedMCKANKernel_apply, div_self hpos.ne']

/-- Preservation of `IsAxiswiseMonotoneConvex` under instantaneous-modulus normalization. -/
theorem normalizedMCKANKernel_preserves_kernel_constraints {d M N : ℕ} {h : Fin M → ℕ}
    (hd : 0 < d) (hh : ∀ k : Fin M, 0 < h k)
    {c : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (N + 1) → ℝ}
    (hc : IsAdmissibleMCKANCoeff c)
    {τMin τMax α : Fin d → ℝ} (hτ : ∀ i, τMin i < τMax i)
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 1) :
    IsAxiswiseMonotoneConvex τMin τMax (normalizedMCKANKernel h N c τMin τMax α) := by
  have hmain := mckan_preserves_kernel_constraints hd hh hc hτ hα
  have hmin_mem : τMin ∈ lagDomain τMin τMax :=
    mem_lagDomain_iff.mpr fun i ↦ ⟨le_rfl, (hτ i).le⟩
  have hmin_pos : 0 < mckanKernel h N c τMin τMax α τMin := (hmain.1 τMin hmin_mem).1
  have heq : normalizedMCKANKernel h N c τMin τMax α =
      fun τ ↦ (1 / mckanKernel h N c τMin τMax α τMin) * mckanKernel h N c τMin τMax α τ := by
    ext τ; rw [normalizedMCKANKernel_apply, one_div_mul_eq_div]
  rw [heq]
  exact hmain.2.const_mul (one_div_pos.mpr hmin_pos)

/-! ### Non-Implication of Joint Convexity and Intended-Domain Non-Vacuity -/

private theorem antitoneOn_convexOn_exp_neg_mul {c a b : ℝ} (hc : 0 ≤ c) :
    AntitoneOn (fun x : ℝ ↦ Real.exp (-c * x)) (Set.Icc a b) ∧
      ConvexOn ℝ (Set.Icc a b) (fun x : ℝ ↦ Real.exp (-c * x)) := by
  refine ⟨fun x _ y _ hxy ↦ Real.exp_le_exp.mpr (by nlinarith), ?_⟩
  let L : ℝ →ᵃ[ℝ] ℝ := (-c) • AffineMap.id ℝ ℝ
  have hcomp : ConvexOn ℝ Set.univ (Real.exp ∘ L) := convexOn_exp.comp_affineMap L
  have heq : (Real.exp ∘ L) = fun x : ℝ ↦ Real.exp (-c * x) := by ext x; simp [L]
  rw [← heq]
  exact hcomp.subset (Set.subset_univ _) (convex_Icc a b)

/-- Axis-wise positivity, monotone decrease, and convexity on a multidimensional lag box do not
imply joint convexity: on $[1/10, 1]^2$, the smooth coupled kernel
$K(\tau_1, \tau_2) = \exp(-\tau_1 \tau_2)$ satisfies `IsAxiswiseMonotoneConvex`, yet is not
jointly convex on `lagDomain`. -/
theorem axiswiseMonotoneConvex_not_imp_joint_convexOn :
    let τMin : Fin 2 → ℝ := ![1 / 10, 1 / 10]
    let τMax : Fin 2 → ℝ := ![1, 1]
    let K : (Fin 2 → ℝ) → ℝ := fun τ ↦ Real.exp (-(τ 0 * τ 1))
    (∀ i, 0 < τMin i ∧ τMin i < τMax i) ∧
      IsAxiswiseMonotoneConvex τMin τMax K ∧
      ¬ ConvexOn ℝ (lagDomain τMin τMax) K := by
  dsimp only
  set τMin : Fin 2 → ℝ := ![1 / 10, 1 / 10]
  set τMax : Fin 2 → ℝ := ![1, 1]
  set K : (Fin 2 → ℝ) → ℝ := fun τ ↦ Real.exp (-(τ 0 * τ 1))
  have hboth (τ : Fin 2 → ℝ) (hτ : τ ∈ lagDomain τMin τMax) (i : Fin 2) :
      AntitoneOn (coordSlice K τ i) (Set.Icc (τMin i) (τMax i)) ∧
        ConvexOn ℝ (Set.Icc (τMin i) (τMax i)) (coordSlice K τ i) := by
    have hτ' := mem_lagDomain_iff.mp hτ
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hslice : coordSlice K τ 0 = fun x ↦ Real.exp (-(τ 1) * x) := by
        ext x
        simp only [coordSlice_apply, K, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        ring_nf
      rw [hslice]
      exact antitoneOn_convexOn_exp_neg_mul (le_trans (by norm_num [τMin]) (hτ' 1).1)
    · have hslice : coordSlice K τ 1 = fun x ↦ Real.exp (-(τ 0) * x) := by
        ext x
        simp only [coordSlice_apply, K, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        ring_nf
      rw [hslice]
      exact antitoneOn_convexOn_exp_neg_mul (le_trans (by norm_num [τMin]) (hτ' 0).1)
  refine ⟨Fin.forall_fin_two.mpr ⟨by norm_num [τMin, τMax], by norm_num [τMin, τMax]⟩,
    isAxiswiseMonotoneConvex_iff.mpr ⟨fun τ _ ↦ Real.exp_pos _,
      fun τ hτ i ↦ (hboth τ hτ i).1, fun τ hτ i ↦ (hboth τ hτ i).2⟩, fun hconv ↦ ?_⟩
  let u : Fin 2 → ℝ := ![1 / 10, 1 / 10]
  let v : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hu : u ∈ lagDomain τMin τMax := mem_lagDomain_iff.mpr
    (Fin.forall_fin_two.mpr ⟨by norm_num [u, τMin, τMax], by norm_num [u, τMin, τMax]⟩)
  have hv : v ∈ lagDomain τMin τMax := mem_lagDomain_iff.mpr
    (Fin.forall_fin_two.mpr ⟨by norm_num [v, τMin, τMax], by norm_num [v, τMin, τMax]⟩)
  have hmid := hconv.2 hu hv
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid_eq : K ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) = Real.exp (-9 / 100) := by
    dsimp only [K, u, v]; congr 1; norm_num
  have hu_eq : K u = Real.exp (-1 / 100) := by dsimp only [K, u]; congr 1; norm_num
  have hv_eq : K v = Real.exp (-1 / 4) := by dsimp only [K, v]; congr 1; norm_num
  rw [hmid_eq, hu_eq, hv_eq] at hmid
  simp only [smul_eq_mul] at hmid
  have hlow : 91 / 100 ≤ Real.exp (-9 / 100) := by linarith [Real.add_one_le_exp (-9 / 100)]
  have hup1 : (101 / 100) * Real.exp (-1 / 100) ≤ 1 := by
    have hprod : Real.exp (1 / 100) * Real.exp (-1 / 100) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.add_one_le_exp (1 / 100), Real.exp_pos (-1 / 100)]
  have hup2 : (41 / 32) * Real.exp (-1 / 4) ≤ 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) 3
    have hval : (∑ k ∈ Finset.range 3, (1 / 4 : ℝ) ^ k / (k.factorial : ℝ)) = 41 / 32 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hval] at hsum
    have hprod : Real.exp (1 / 4) * Real.exp (-1 / 4) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-1 / 4)]
  linarith

private theorem strictAntiOn_bernsteinEdge {N : ℕ} (hN : 1 ≤ N) {c : Fin (N + 1) → ℝ}
    (hc : StrictAnti c) : StrictAntiOn (bernsteinEdge N c) (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (differentiable_bernsteinEdge N c).continuous.continuousOn fun z hz ↦ ?_
  rw [interior_Icc] at hz; rw [deriv_bernsteinEdge]
  refine mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hN)
    (Finset.sum_neg' (fun k _ ↦ ?_) ⟨⟨0, hN⟩, Finset.mem_univ _, ?_⟩)
  · exact mul_nonpos_of_nonpos_of_nonneg
      (sub_neg.mpr (hc (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)))).le
      (Polynomial.bernsteinPolynomial_eval_nonneg hz.1.le hz.2.le)
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr (hc (Fin.mk_lt_mk.mpr Nat.zero_lt_one)))
      (Polynomial.bernsteinPolynomial_eval_pos (Nat.zero_le (N - 1)) hz.1 hz.2)

private theorem strictMonoOn_bernsteinEdge {N : ℕ} (hN : 1 ≤ N) {c : Fin (N + 1) → ℝ}
    (hc : StrictMono c) : StrictMonoOn (bernsteinEdge N c) (Set.Icc 0 1) := by
  have heq : bernsteinEdge N c = fun z ↦ -bernsteinEdge N (-c) z := by
    ext z; simp [bernsteinEdge_apply, Finset.sum_neg_distrib]
  rw [heq]
  exact (strictAntiOn_bernsteinEdge hN fun _ _ hij ↦ neg_lt_neg (hc hij)).neg

/-- Strict end-to-end decay $K(\boldsymbol{\tau}^{\max}) < K(\boldsymbol{\tau}^{\min})$ for any
reparameterized MC-KAN with $d > 0$, positive hidden widths, and Bernstein degree $N \ge 1$. -/
theorem reparamMCKAN_max_lt_min {d M N : ℕ} {h : Fin M → ℕ}
    (hd : 0 < d) (hh : ∀ k : Fin M, 0 < h k) (hN : 1 ≤ N) (ε : ℝ)
    (ρ : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (N - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → ℝ)
    {τMin τMax α : Fin d → ℝ} (hτ : ∀ i, τMin i < τMax i)
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 1) :
    mckanKernel h N (reparamMCKANCoeff N ε ρ ρAnchor ρLevel ρFloor) τMin τMax α τMax <
      mckanKernel h N (reparamMCKANCoeff N ε ρ ρAnchor ρLevel ρFloor) τMin τMax α τMin := by
  set c := reparamMCKANCoeff N ε ρ ρAnchor ρLevel ρFloor
  have hc := isAdmissibleMCKANCoeff_reparamMCKANCoeff hN ε ρ ρAnchor ρLevel ρFloor
  have hw := kanWidth_castSucc_pos hd hh
  have hmin_mem : τMin ∈ lagDomain τMin τMax :=
    mem_lagDomain_iff.mpr fun i ↦ ⟨le_rfl, (hτ i).le⟩
  have hmax_mem : τMax ∈ lagDomain τMin τMax :=
    mem_lagDomain_iff.mpr fun i ↦ ⟨(hτ i).le, le_rfl⟩
  suffices hlayer : ∀ (m : Fin (M + 1)) (p : Fin (kanWidth d h m.succ)),
      mckanState N c (lagNormalize τMin τMax α τMax) m.succ p <
        mckanState N c (lagNormalize τMin τMax α τMin) m.succ p by
    rw [mckanKernel_apply, mckanKernel_apply]
    exact hlayer (Fin.last M) (0 : Fin (kanWidth d h (Fin.last (M + 1))))
  refine Fin.induction (fun p ↦ ?_) (fun l ih p ↦ ?_)
  · rw [mckanState_first, mckanState_first, nodeAverage_apply, nodeAverage_apply]
    have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
      Finset.univ_nonempty
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty hne fun q _ ↦ ?_)
      (one_div_pos.mpr (Nat.cast_pos.mpr hd))
    let q' : Fin d := q
    let q0 : Fin (kanWidth d h (0 : Fin (M + 1)).castSucc) := q
    have hc0 : c 0 p q0 =
        reparamDecCoeff N ε (ρ 0 p q0) (ρAnchor 0 p q0) (ρLevel 0 p q0) (ρFloor 0 p q0) :=
      reparamMCKANCoeff_apply N ε ρ ρAnchor ρLevel ρFloor 0 p q0
    have hanti := strictAntiOn_bernsteinEdge hN
      (hc0 ▸ strictAnti_reparamDecCoeff hN ε (ρ 0 p q0) (ρAnchor 0 p q0)
        (ρLevel 0 p q0) (ρFloor 0 p q0))
    have h0 : lagNormalize τMin τMax α τMin q' = 0 := by
      rw [lagNormalize_apply, powerLawNormalize_left _ _ (hα q').1]
    have h1 : lagNormalize τMin τMax α τMax q' = 1 := by
      rw [lagNormalize_apply, powerLawNormalize_right (hτ q')]
    change bernsteinEdge N (c 0 p q0) (lagNormalize τMin τMax α τMax q') <
      bernsteinEdge N (c 0 p q0) (lagNormalize τMin τMax α τMin q')
    rw [h0, h1]
    exact hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  · rw [mckanState_succ, mckanState_succ, mckanLayer_eq_avg_sum, mckanLayer_eq_avg_sum]
    have hne : (Finset.univ : Finset (Fin (kanWidth d h l.succ.castSucc))).Nonempty :=
      have : Nonempty (Fin (kanWidth d h l.succ.castSucc)) :=
        Fin.pos_iff_nonempty.mp (hw l.succ)
      Finset.univ_nonempty
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty hne fun q _ ↦ ?_)
      (one_div_pos.mpr (Nat.cast_pos.mpr (hw l.succ)))
    have hne0 : (l.succ : Fin (M + 1)).1 ≠ 0 := Nat.succ_ne_zero l.1
    have hc_curr : c l.succ p q =
        reparamIncCoeff N ε (ρ l.succ p q) (ρAnchor l.succ p q)
          (ρLevel l.succ p q) (ρFloor l.succ p q) :=
      (reparamMCKANCoeff_apply N ε ρ ρAnchor ρLevel ρFloor l.succ p q).trans
        (ite_eq_right_iff.mpr fun h ↦ absurd h hne0)
    have hmono := strictMonoOn_bernsteinEdge hN
      (hc_curr ▸ strictMono_reparamIncCoeff hN ε (ρ l.succ p q) (ρAnchor l.succ p q)
        (ρLevel l.succ p q) (ρFloor l.succ p q))
    have hmax_in : mckanState N c (lagNormalize τMin τMax α τMax) l.succ.castSucc q ∈
        Set.Icc (0 : ℝ) 1 :=
      Set.Ioo_subset_Icc_self
        ((mckanState_preserves_constraints hw hc hτ hα l.castSucc q).1 τMax hmax_mem)
    have hmin_in : mckanState N c (lagNormalize τMin τMax α τMin) l.succ.castSucc q ∈
        Set.Icc (0 : ℝ) 1 :=
      Set.Ioo_subset_Icc_self
        ((mckanState_preserves_constraints hw hc hτ hα l.castSucc q).1 τMin hmin_mem)
    exact hmono hmax_in hmin_in (ih q)

/-- Intended-domain joint non-vacuity for the two-dimensional $[2, 4, 4, 1]$ MC-KAN architecture
of degree $N = 6$ on $[10^{-3}, 10]^2$ with power-law exponent $\alpha = (3/4, 3/4)$: there
exists an admissible Bernstein coefficient tensor satisfying all hypotheses and conclusions of
`mckan_preserves_kernel_constraints` with strict decay $K(\boldsymbol{\tau}^{\max}) <
K(\boldsymbol{\tau}^{\min})$. -/
theorem exists_admissible_mckan_exp3 :
    let τMin : Fin 2 → ℝ := ![1 / 1000, 1 / 1000]
    let τMax : Fin 2 → ℝ := ![10, 10]
    let α : Fin 2 → ℝ := ![3 / 4, 3 / 4]
    ∃ c : ∀ l : Fin 3,
        Fin (kanWidth 2 ![4, 4] l.succ) → Fin (kanWidth 2 ![4, 4] l.castSucc) → Fin 7 → ℝ,
      IsAdmissibleMCKANCoeff c ∧
        (∀ τ ∈ lagDomain τMin τMax,
          mckanKernel ![4, 4] 6 c τMin τMax α τ ∈ Set.Ioo (0 : ℝ) 1) ∧
        IsAxiswiseMonotoneConvex τMin τMax (mckanKernel ![4, 4] 6 c τMin τMax α) ∧
        mckanKernel ![4, 4] 6 c τMin τMax α τMax <
          mckanKernel ![4, 4] 6 c τMin τMax α τMin := by
  dsimp only
  set τMin : Fin 2 → ℝ := ![1 / 1000, 1 / 1000]
  set τMax : Fin 2 → ℝ := ![10, 10]
  set α : Fin 2 → ℝ := ![3 / 4, 3 / 4]
  have hd : 0 < 2 := by decide
  have hh : ∀ k : Fin 2, 0 < (![4, 4] : Fin 2 → ℕ) k :=
    Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have hN : 1 ≤ 6 := by decide
  have hτ : ∀ i : Fin 2, τMin i < τMax i :=
    Fin.forall_fin_two.mpr ⟨by norm_num [τMin, τMax], by norm_num [τMin, τMax]⟩
  have hα : ∀ i : Fin 2, α i ∈ Set.Ioc (0 : ℝ) 1 :=
    Fin.forall_fin_two.mpr
      ⟨⟨by norm_num [α], by norm_num [α]⟩, ⟨by norm_num [α], by norm_num [α]⟩⟩
  refine ⟨reparamMCKANCoeff 6 (1 / 1000000) (fun _ _ _ _ ↦ 0)
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0),
    isAdmissibleMCKANCoeff_reparamMCKANCoeff hN _ _ _ _ _, ?_, ?_, ?_⟩
  · exact (reparamMCKAN_preserves_kernel_constraints hd hh hN _ _ _ _ _ hτ hα).1
  · exact (reparamMCKAN_preserves_kernel_constraints hd hh hN _ _ _ _ _ hτ hα).2
  · exact reparamMCKAN_max_lt_min hd hh hN _ _ _ _ _ hτ hα

end Papers.arxiv_2607_11110

end
