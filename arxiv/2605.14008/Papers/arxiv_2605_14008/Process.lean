module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torey Hilbert, "Predictive Inference via
   Kernel Density Estimates", arXiv:2605.14008 (v1), https://arxiv.org/abs/2605.14008. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Probability.ConditionalExpectation

/-!
# Kernel Density and Recursive Kernel Predictive Processes

This module formalizes the generative stochastic processes, predictive probability measures,
characteristic functions, natural filtration, and canonical product-space realization from
Sections 1, 2, and 3.1 of T. Hilbert, *Predictive Inference via Kernel Density Estimates*
(`arXiv:2605.14008v1`).

## Main declarations

- `Papers.arxiv_2605_14008.rescaledShiftSet`: the shifted and rescaled Borel set
  $(B - x) / h = \{h^{-1} (b - x) : b \in B\}$ from Section 1.
- `Papers.arxiv_2605_14008.kdeKernelComponent`: the shifted-rescaled kernel probability measure
  $B \mapsto K((B - x) / h)$ represented as the pushforward `K.map (fun y ↦ x + h • y)`.
- `Papers.arxiv_2605_14008.gaussianKdeDensity`: the one-dimensional Gaussian kernel density
  estimator formula from Section 1 (lines 114–118).
- `Papers.arxiv_2605_14008.kdeProcess`, `Papers.arxiv_2605_14008.recursiveProcess`:
  the generative KDE process $X_{n+1} = X_{M_n} + h_n Y_n$ ($X_1 = 0$) and recursive kernel
  process $\tilde{X}_{n+1} = \tilde{X}_{M_n} + h_{M_n} Y_n$ ($\tilde{X}_1 = 0$) from Section 2.
- `Papers.arxiv_2605_14008.kdeBoundProcess`, `Papers.arxiv_2605_14008.recursiveBoundProcess`:
  the majorizing non-negative processes $U_{n+1} = U_{M_n} + h_n \|Y_n\|$ and
  $\tilde{U}_{n+1} = \tilde{U}_{M_n} + h_{M_n} \|Y_n\|$ from Section 3.1, with pointwise norm
  bounds `norm_kdeProcess_le_kdeBoundProcess` ($\|X_n\| \le U_n$) and
  `norm_recursiveProcess_le_recursiveBoundProcess` ($\|\tilde{X}_n\| \le \tilde{U}_n$).
- `Papers.arxiv_2605_14008.kdePredMeasure`, `Papers.arxiv_2605_14008.kdePredProbMeasure`:
  the random KDE predictive measure $P_n(B) = \frac{1}{n} \sum_{i=1}^n K((B - X_i) / h_n)$ and
  its characteristic function formula `charFun_kdePredMeasure`.
- `Papers.arxiv_2605_14008.recursivePredMeasure`,
  `Papers.arxiv_2605_14008.recursivePredProbMeasure`:
  the random recursive predictive measure $\tilde{P}_n$ satisfying the online recursion
  $\tilde{P}_n(B) = (1 - \frac{1}{n}) \tilde{P}_{n-1}(B) + \frac{1}{n} K((B - \tilde{X}_n) / h_n)$
  (`\label{eq-recursive}`, `recursivePredMeasure_succ`) and its characteristic function formula
  `charFun_recursivePredMeasure`.
- `Papers.arxiv_2605_14008.processFiltration`: the natural noise filtration
  $\mathcal{F}_n = \sigma(\{(Y_k, M_k) : k < n\})$ to which $(X_k, \tilde{X}_k, U_k, \tilde{U}_k)$
  for $k \le n$ are adapted and from which $(Y_n, M_n)$ is independent.
- `Papers.arxiv_2605_14008.CanonicalSpace`, `Papers.arxiv_2605_14008.canonicalMeasure`,
  `Papers.arxiv_2605_14008.canonicalY`, `Papers.arxiv_2605_14008.canonicalM`:
  canonical infinite-product probability space realization of the generative model for any kernel
  probability measure $K$.

## Source correspondence

- `main.tex` (`arXiv:2605.14008v1`):
  - Section 1 (`\label{sec-intro}`, lines 108–118):
    `rescaledShiftSet`, `kdeKernelComponent`, `kdePredMeasure`, `kdePredProbMeasure`,
    `kdePredMeasure_apply_eq_sum_rescaledShiftSet`, `gaussianKdeDensity`.
  - Section 2 (`\label{sec-main}`, lines 127–143):
    `kdeProcess`, `recursiveProcess`, `recursivePredMeasure`, `recursivePredProbMeasure`,
    `recursivePredMeasure_succ`, `CanonicalSpace`, `canonicalMeasure`.
  - Section 3.1 (lines 170–177): `kdeBoundProcess`, `recursiveBoundProcess`,
    `norm_kdeProcess_le_kdeBoundProcess`, `norm_recursiveProcess_le_recursiveBoundProcess`,
    `processFiltration`.
  - Section 3.4 & 3.5 (lines 216–219 and 244–247):
    `charFun_kdePredMeasure`, `charFun_recursivePredMeasure`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Complex Filter Finset
open scoped Topology RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2605_14008

/-! ### Section 1: Shifted-Rescaled Sets and Kernel Components -/

section KernelComponents

variable {E : Type*}

/-- The shifted and rescaled subset $(B - x) / h = \{h^{-1} \bullet (b - x) : b \in B\}$ from
Section 1 (`\label{eq-kernel}`, line 112). -/
noncomputable def rescaledShiftSet [Sub E] [SMul ℝ E] (x : E) (h : ℝ) (B : Set E) : Set E :=
  (fun b : E ↦ h⁻¹ • (b - x)) '' B

theorem rescaledShiftSet_def [Sub E] [SMul ℝ E] (x : E) (h : ℝ) (B : Set E) :
    rescaledShiftSet x h B = (fun b : E ↦ h⁻¹ • (b - x)) '' B := by
  rfl

/-- When $h \ne 0$ in a real vector space $E$, $(B - x) / h$ coincides with the preimage of $B$
under the affine map $y \mapsto x + h \bullet y$. -/
theorem rescaledShiftSet_eq_preimage [AddCommGroup E] [Module ℝ E]
    (x : E) {h : ℝ} (hh : h ≠ 0) (B : Set E) :
    rescaledShiftSet x h B = (fun y : E ↦ x + h • y) ⁻¹' B := by
  ext y
  simp only [rescaledShiftSet_def, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [smul_smul, mul_inv_cancel₀ hh, one_smul, add_sub_cancel]
    exact hb
  · intro hy
    refine ⟨x + h • y, hy, ?_⟩
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh, one_smul]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The shifted and rescaled kernel measure $B \mapsto K((B - x) / h)$, defined for all
$h \in \mathbb{R}$ as the pushforward `K.map (fun y ↦ x + h • y)`. -/
noncomputable def kdeKernelComponent (K : Measure E) (x : E) (h : ℝ) : Measure E :=
  K.map (fun y : E ↦ x + h • y)

omit [BorelSpace E] in
theorem kdeKernelComponent_def (K : Measure E) (x : E) (h : ℝ) :
    kdeKernelComponent K x h = K.map (fun y : E ↦ x + h • y) := by
  rfl

/-- For any probability measure $K$, `kdeKernelComponent K x h` is a probability measure. -/
instance instIsProbabilityMeasureKdeKernelComponent (K : Measure E) [IsProbabilityMeasure K]
    (x : E) (h : ℝ) : IsProbabilityMeasure (kdeKernelComponent K x h) :=
  ⟨by rw [kdeKernelComponent_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- On any measurable set $B$ and for any nonzero bandwidth $h \ne 0$,
`kdeKernelComponent K x h B = K ((B - x) / h)`. -/
theorem kdeKernelComponent_apply_eq_rescaledShiftSet (K : Measure E) (x : E) {h : ℝ} (hh : h ≠ 0)
    {B : Set E} (hB : MeasurableSet B) :
    kdeKernelComponent K x h B = K (rescaledShiftSet x h B) := by
  rw [kdeKernelComponent_def, Measure.map_apply (by fun_prop) hB,
    rescaledShiftSet_eq_preimage x hh B]

/-- Integral of an integrable function against `kdeKernelComponent K x h`. -/
theorem integral_kdeKernelComponent {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Measure E) (x : E) (h : ℝ) {f : E → F}
    (hf : AEStronglyMeasurable f (kdeKernelComponent K x h)) :
    ∫ z, f z ∂(kdeKernelComponent K x h) = ∫ y, f (x + h • y) ∂K :=
  integral_map (by fun_prop) hf

end KernelComponents

/-- Characteristic function of a shifted-rescaled kernel component:
$\phi_{K((\cdot - x)/h)}(t) = \exp(i \langle x, t \rangle) \phi_K(h t)$. -/
theorem charFun_kdeKernelComponent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : Measure E) (x : E) (h : ℝ) (t : E) :
    charFun (kdeKernelComponent K x h) t = cexp (⟪x, t⟫ * I) * charFun K (h • t) := by
  have hcomp : (fun y : E ↦ x + h • y) = (x + ·) ∘ (h • ·) := rfl
  rw [kdeKernelComponent_def, hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    charFun_map_const_add, charFun_map_smul, mul_comm]

/-- The classic one-dimensional Gaussian kernel density estimator formula
$f(x \mid X_{1:n}) = \frac{1}{n} \sum_{i=1}^n \frac{1}{h_n \sqrt{2\pi}}
\exp\left(-\frac{1}{2}\left(\frac{x - X_i}{h_n}\right)^2\right)$
from Section 1 (lines 114–118). -/
noncomputable def gaussianKdeDensity {Ω : Type*} (h : ℕ → ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (x : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n,
    (h n)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2⁻¹ * ((x - X i ω) / h n) ^ 2))

theorem gaussianKdeDensity_def {Ω : Type*} (h : ℕ → ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (x : ℝ) :
    gaussianKdeDensity h X n ω x =
      (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n,
        (h n)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2⁻¹ * ((x - X i ω) / h n) ^ 2)) := by
  rfl

/-- The one-dimensional Gaussian KDE density is everywhere non-negative when $h_n > 0$. -/
theorem gaussianKdeDensity_nonneg {Ω : Type*} {h : ℕ → ℝ} (X : ℕ → Ω → ℝ)
    {n : ℕ} (hh : 0 < h n) (ω : Ω) (x : ℝ) :
    0 ≤ gaussianKdeDensity h X n ω x := by
  rw [gaussianKdeDensity_def]
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ ?_)
  positivity

/-! ### Section 2: Parent Index Selector and Generative Tree Processes -/

section GenerativeProcesses

/-- Clamps a candidate parent index $m$ at step $n \ge 1$ into $\{1, \ldots, n\}$, returning $m$
whenever $1 \le m \le n$ and $1$ otherwise. When $M_n \sim \mathrm{Unif}(\{1, \ldots, n\})$,
`parentIdx n (M n ω) = M n ω` almost surely. -/
def parentIdx (n m : ℕ) : ℕ :=
  if 1 ≤ m ∧ m ≤ n then m else 1

theorem parentIdx_def (n m : ℕ) :
    parentIdx n m = if 1 ≤ m ∧ m ≤ n then m else 1 := by
  rfl

@[simp]
theorem parentIdx_eq_self {n m : ℕ} (h1 : 1 ≤ m) (hn : m ≤ n) :
    parentIdx n m = m :=
  ite_eq_left_iff.mpr fun h ↦ (h ⟨h1, hn⟩).elim

theorem one_le_parentIdx (n m : ℕ) : 1 ≤ parentIdx n m := by
  rw [parentIdx_def]
  split_ifs with h
  · exact h.1
  · exact le_rfl

theorem parentIdx_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : parentIdx n m ≤ n := by
  rw [parentIdx_def]
  split_ifs with h
  · exact h.2
  · exact hn

theorem parentIdx_mem_Icc {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : parentIdx n m ∈ Icc 1 n :=
  mem_Icc.mpr ⟨one_le_parentIdx n m, parentIdx_le hn m⟩

/-- Finite-horizon history table for a general recursive kernel tree process
$Z_1 = 0$, $Z_{n+1} = Z_{M_n} + b(n, M_n) \bullet Y_n$ ($n \ge 1$), defined by structural
recursion on the horizon $n$. -/
def treeHistory {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (b : ℕ → ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) : ℕ → Ω → ℕ → E
  | 0, _, _ => 0
  | n + 1, ω, k =>
    if k ≤ n then treeHistory b Y M n ω k
    else if k = n + 1 then
      if n = 0 then 0
      else treeHistory b Y M n ω (parentIdx n (M n ω)) + b n (parentIdx n (M n ω)) • Y n ω
    else 0

theorem treeHistory_eq_of_le {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (b : ℕ → ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {k n : ℕ} (hkn : k ≤ n) (ω : Ω) :
    treeHistory b Y M n ω k = treeHistory b Y M k ω k := by
  induction n with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkn
    subst hk0
    rfl
  | succ n ih =>
    rcases Nat.of_le_succ hkn with hlt | rfl
    · simp only [treeHistory, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
      exact ih hlt
    · rfl

/-- General recursive kernel tree process $Z_1 = 0$,
$Z_{n+1}(\omega) = Z_{\mathrm{parentIdx}\ n\ (M_n(\omega))}(\omega) +
b(n, \mathrm{parentIdx}\ n\ (M_n(\omega))) \bullet Y_n(\omega)$ for $n \ge 1$. -/
def treeProcess {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (b : ℕ → ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : E :=
  treeHistory b Y M n ω n

@[simp]
theorem treeProcess_zero {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (b : ℕ → ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    treeProcess b Y M 0 ω = 0 := by
  rfl

@[simp]
theorem treeProcess_one {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (b : ℕ → ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    treeProcess b Y M 1 ω = 0 := by
  rfl

theorem treeProcess_succ {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (b : ℕ → ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    treeProcess b Y M (n + 1) ω =
      treeProcess b Y M (parentIdx n (M n ω)) ω + b n (parentIdx n (M n ω)) • Y n ω := by
  have hne : n ≠ 0 := by omega
  have hnotle : ¬ (n + 1 ≤ n) := by omega
  have hp : parentIdx n (M n ω) ≤ n := parentIdx_le hn (M n ω)
  dsimp [treeProcess, treeHistory]
  rw [ite_eq_right_iff.mpr fun h ↦ (hnotle h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    ite_eq_right_iff.mpr fun h ↦ (hne h).elim, treeHistory_eq_of_le b Y M hp ω]

/-- The generative classic KDE process $X_{1:\infty}$ from Section 2 (lines 128–132), defined by
$X_1 = 0$ and $X_{n+1} = X_{M_n} + h_n Y_n$ for $n \ge 1$. -/
def kdeProcess {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : E :=
  treeProcess (fun m _ ↦ h m) Y M n ω

theorem kdeProcess_def {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    kdeProcess h Y M n ω = treeProcess (fun m _ ↦ h m) Y M n ω := by
  rfl

@[simp]
theorem kdeProcess_zero {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    kdeProcess h Y M 0 ω = 0 := by
  rfl

@[simp]
theorem kdeProcess_one {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    kdeProcess h Y M 1 ω = 0 := by
  rfl

theorem kdeProcess_succ {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    kdeProcess h Y M (n + 1) ω =
      kdeProcess h Y M (parentIdx n (M n ω)) ω + h n • Y n ω :=
  treeProcess_succ (fun m _ ↦ h m) Y M hn ω

theorem kdeProcess_succ_of_mem_Icc {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {n : ℕ} {ω : Ω}
    (hM : M n ω ∈ Icc 1 n) :
    kdeProcess h Y M (n + 1) ω = kdeProcess h Y M (M n ω) ω + h n • Y n ω := by
  rcases mem_Icc.mp hM with ⟨h1, hn⟩
  rw [kdeProcess_succ h Y M (h1.trans hn) ω, parentIdx_eq_self h1 hn]

/-- The generative recursive kernel process $\tilde{X}_{1:\infty}$ from Section 2 (lines 139–142),
defined by $\tilde{X}_1 = 0$ and $\tilde{X}_{n+1} = \tilde{X}_{M_n} + h_{M_n} Y_n$ for
$n \ge 1$. -/
def recursiveProcess {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : E :=
  treeProcess (fun _ p ↦ h p) Y M n ω

theorem recursiveProcess_def {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    recursiveProcess h Y M n ω = treeProcess (fun _ p ↦ h p) Y M n ω := by
  rfl

@[simp]
theorem recursiveProcess_zero {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    recursiveProcess h Y M 0 ω = 0 := by
  rfl

@[simp]
theorem recursiveProcess_one {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    recursiveProcess h Y M 1 ω = 0 := by
  rfl

theorem recursiveProcess_succ {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    recursiveProcess h Y M (n + 1) ω =
      recursiveProcess h Y M (parentIdx n (M n ω)) ω +
        h (parentIdx n (M n ω)) • Y n ω :=
  treeProcess_succ (fun _ p ↦ h p) Y M hn ω

theorem recursiveProcess_succ_of_mem_Icc {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {n : ℕ} {ω : Ω}
    (hM : M n ω ∈ Icc 1 n) :
    recursiveProcess h Y M (n + 1) ω =
      recursiveProcess h Y M (M n ω) ω + h (M n ω) • Y n ω := by
  rcases mem_Icc.mp hM with ⟨h1, hn⟩
  rw [recursiveProcess_succ h Y M (h1.trans hn) ω, parentIdx_eq_self h1 hn]

/-- The majorizing non-negative process $U_{1:\infty}$ for the KDE process from Section 3.1
(lines 171–176), defined by $U_1 = 0$ and $U_{n+1} = U_{M_n} + h_n \|Y_n\|$. -/
def kdeBoundProcess {Ω E : Type*} [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  treeProcess (fun m _ ↦ h m) (fun k ω' ↦ ‖Y k ω'‖) M n ω

theorem kdeBoundProcess_def {Ω E : Type*} [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    kdeBoundProcess h Y M n ω = treeProcess (fun m _ ↦ h m) (fun k ω' ↦ ‖Y k ω'‖) M n ω := by
  rfl

@[simp]
theorem kdeBoundProcess_zero {Ω E : Type*} [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    kdeBoundProcess h Y M 0 ω = 0 := by
  rfl

@[simp]
theorem kdeBoundProcess_one {Ω E : Type*} [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    kdeBoundProcess h Y M 1 ω = 0 := by
  rfl

theorem kdeBoundProcess_succ {Ω E : Type*} [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    kdeBoundProcess h Y M (n + 1) ω =
      kdeBoundProcess h Y M (parentIdx n (M n ω)) ω + h n * ‖Y n ω‖ :=
  treeProcess_succ (fun m _ ↦ h m) (fun k ω' ↦ ‖Y k ω'‖) M hn ω

/-- The majorizing non-negative process $\tilde{U}_{1:\infty}$ for the recursive process from
Section 3.1 (lines 171–176), defined by $\tilde{U}_1 = 0$ and
$\tilde{U}_{n+1} = \tilde{U}_{M_n} + h_{M_n} \|Y_n\|$. -/
def recursiveBoundProcess {Ω E : Type*} [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  treeProcess (fun _ p ↦ h p) (fun k ω' ↦ ‖Y k ω'‖) M n ω

theorem recursiveBoundProcess_def {Ω E : Type*} [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    recursiveBoundProcess h Y M n ω =
      treeProcess (fun _ p ↦ h p) (fun k ω' ↦ ‖Y k ω'‖) M n ω := by
  rfl

@[simp]
theorem recursiveBoundProcess_zero {Ω E : Type*} [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    recursiveBoundProcess h Y M 0 ω = 0 := by
  rfl

@[simp]
theorem recursiveBoundProcess_one {Ω E : Type*} [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    recursiveBoundProcess h Y M 1 ω = 0 := by
  rfl

theorem recursiveBoundProcess_succ {Ω E : Type*} [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    recursiveBoundProcess h Y M (n + 1) ω =
      recursiveBoundProcess h Y M (parentIdx n (M n ω)) ω +
        h (parentIdx n (M n ω)) * ‖Y n ω‖ :=
  treeProcess_succ (fun _ p ↦ h p) (fun k ω' ↦ ‖Y k ω'‖) M hn ω

/-- Non-negativity of a real tree process with non-negative bandwidths and increments. -/
theorem treeProcess_nonneg {Ω : Type*} {b : ℕ → ℕ → ℝ} {W : ℕ → Ω → ℝ} {M : ℕ → Ω → ℕ}
    (hb : ∀ n p : ℕ, 1 ≤ n → 1 ≤ p → p ≤ n → 0 ≤ b n p)
    (hW : ∀ n : ℕ, 1 ≤ n → ∀ ω, 0 ≤ W n ω) (n : ℕ) (ω : Ω) :
    0 ≤ treeProcess b W M n ω := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp
    rcases n with _ | n
    · simp
    have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    rw [treeProcess_succ b W M hn1 ω]
    have hp1 : 1 ≤ parentIdx (n + 1) (M (n + 1) ω) := one_le_parentIdx _ _
    have hple : parentIdx (n + 1) (M (n + 1) ω) ≤ n + 1 := parentIdx_le hn1 _
    exact add_nonneg (ih _ (Nat.lt_succ_of_le hple))
      (mul_nonneg (hb (n + 1) _ hn1 hp1 hple) (hW (n + 1) hn1 ω))

/-- Triangle-inequality norm bound for any normed-space tree process:
$\|Z_n(\omega)\| \le U_n(\omega)$ when the step bandwidths $b(m, p)$ are non-negative. -/
theorem norm_treeProcess_le {Ω E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℕ → ℕ → ℝ} {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hb : ∀ n p : ℕ, 1 ≤ n → 1 ≤ p → p ≤ n → 0 ≤ b n p) (n : ℕ) (ω : Ω) :
    ‖treeProcess b Y M n ω‖ ≤ treeProcess b (fun k ω' ↦ ‖Y k ω'‖) M n ω := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp
    rcases n with _ | n
    · simp
    have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    rw [treeProcess_succ b Y M hn1 ω, treeProcess_succ b (fun k ω' ↦ ‖Y k ω'‖) M hn1 ω]
    have hp1 : 1 ≤ parentIdx (n + 1) (M (n + 1) ω) := one_le_parentIdx _ _
    have hple : parentIdx (n + 1) (M (n + 1) ω) ≤ n + 1 := parentIdx_le hn1 _
    have hb0 : 0 ≤ b (n + 1) (parentIdx (n + 1) (M (n + 1) ω)) := hb (n + 1) _ hn1 hp1 hple
    calc ‖treeProcess b Y M (parentIdx (n + 1) (M (n + 1) ω)) ω +
          b (n + 1) (parentIdx (n + 1) (M (n + 1) ω)) • Y (n + 1) ω‖
        ≤ ‖treeProcess b Y M (parentIdx (n + 1) (M (n + 1) ω)) ω‖ +
          ‖b (n + 1) (parentIdx (n + 1) (M (n + 1) ω)) • Y (n + 1) ω‖ := norm_add_le _ _
      _ = ‖treeProcess b Y M (parentIdx (n + 1) (M (n + 1) ω)) ω‖ +
          b (n + 1) (parentIdx (n + 1) (M (n + 1) ω)) * ‖Y (n + 1) ω‖ := by
          rw [norm_smul, Real.norm_of_nonneg hb0]
      _ ≤ treeProcess b (fun k ω' ↦ ‖Y k ω'‖) M (parentIdx (n + 1) (M (n + 1) ω)) ω +
          b (n + 1) (parentIdx (n + 1) (M (n + 1) ω)) * ‖Y (n + 1) ω‖ := by
          gcongr
          exact ih _ (Nat.lt_succ_of_le hple)

/-- For non-negative bandwidths $h_n \ge 0$, $U_n(\omega) \ge 0$ for all $n$ and $\omega$. -/
theorem kdeBoundProcess_nonneg {Ω E : Type*} [SeminormedAddCommGroup E]
    {h : ℕ → ℝ} (hh : ∀ n : ℕ, 1 ≤ n → 0 ≤ h n) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    0 ≤ kdeBoundProcess h Y M n ω :=
  treeProcess_nonneg (fun m _ hm _ _ ↦ hh m hm) (fun _ _ _ ↦ norm_nonneg _) n ω

/-- For non-negative bandwidths $h_n \ge 0$, $\tilde{U}_n(\omega) \ge 0$ for all $n$ and
$\omega$. -/
theorem recursiveBoundProcess_nonneg {Ω E : Type*} [SeminormedAddCommGroup E]
    {h : ℕ → ℝ} (hh : ∀ n : ℕ, 1 ≤ n → 0 ≤ h n) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    0 ≤ recursiveBoundProcess h Y M n ω :=
  treeProcess_nonneg (fun _ p _ hp _ ↦ hh p hp) (fun _ _ _ ↦ norm_nonneg _) n ω

/-- Pointwise dominance $\|X_n(\omega)\| \le U_n(\omega)$ from Section 3.1 (line 176). -/
theorem norm_kdeProcess_le_kdeBoundProcess {Ω E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℕ → ℝ} (hh : ∀ n : ℕ, 1 ≤ n → 0 ≤ h n) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    ‖kdeProcess h Y M n ω‖ ≤ kdeBoundProcess h Y M n ω :=
  norm_treeProcess_le (fun m _ hm _ _ ↦ hh m hm) n ω

/-- Pointwise dominance $\|\tilde{X}_n(\omega)\| \le \tilde{U}_n(\omega)$ from Section 3.1
(line 176). -/
theorem norm_recursiveProcess_le_recursiveBoundProcess {Ω E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℕ → ℝ} (hh : ∀ n : ℕ, 1 ≤ n → 0 ≤ h n) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    ‖recursiveProcess h Y M n ω‖ ≤ recursiveBoundProcess h Y M n ω :=
  norm_treeProcess_le (fun _ p _ hp _ ↦ hh p hp) n ω

end GenerativeProcesses

/-! ### Section 3: Predictive Measures and Characteristic Functions -/

section PredictiveMeasureDefs

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The random KDE predictive measure
$P_n(\omega)(B) = \frac{1}{n} \sum_{i=1}^n K\left(\frac{B - X_i(\omega)}{h_n}\right)$
for $n \ge 1$ (and defaulting to `K.map (fun y ↦ X 1 ω + h 1 • y)` at $n = 0$ so that $P_n(\omega)$
is a probability measure for every $n \in \mathbb{N}$), from Section 1 (`\label{eq-kernel}`,
lines 109–113). -/
noncomputable def kdePredMeasure (K : Measure E) (h : ℕ → ℝ) (X : ℕ → Ω → E)
    (n : ℕ) (ω : Ω) : Measure E :=
  if n = 0 then kdeKernelComponent K (X 1 ω) (h 1)
  else ((n : ℝ≥0∞)⁻¹) • ∑ i ∈ Icc 1 n, kdeKernelComponent K (X i ω) (h n)

theorem kdePredMeasure_def (K : Measure E) (h : ℕ → ℝ) (X : ℕ → Ω → E)
    (n : ℕ) (ω : Ω) :
    kdePredMeasure K h X n ω =
      if n = 0 then kdeKernelComponent K (X 1 ω) (h 1)
      else ((n : ℝ≥0∞)⁻¹) • ∑ i ∈ Icc 1 n, kdeKernelComponent K (X i ω) (h n) := by
  rfl

theorem kdePredMeasure_of_one_le (K : Measure E) (h : ℕ → ℝ) (X : ℕ → Ω → E)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    kdePredMeasure K h X n ω =
      ((n : ℝ≥0∞)⁻¹) • ∑ i ∈ Icc 1 n, kdeKernelComponent K (X i ω) (h n) :=
  ite_eq_right_iff.mpr fun h0 ↦ by omega

/-- The random recursive predictive measure
$\tilde{P}_n(\omega)(B) = \frac{1}{n} \sum_{i=1}^n
K\left(\frac{B - \tilde{X}_i(\omega)}{h_i}\right)$
for $n \ge 1$ (defaulting to `K.map (fun y ↦ Xtilde 1 ω + h 1 • y)` at $n = 0$), from Section 2
(`\label{eq-recursive}`, lines 133–136). -/
noncomputable def recursivePredMeasure (K : Measure E) (h : ℕ → ℝ) (Xtilde : ℕ → Ω → E)
    (n : ℕ) (ω : Ω) : Measure E :=
  if n = 0 then kdeKernelComponent K (Xtilde 1 ω) (h 1)
  else ((n : ℝ≥0∞)⁻¹) • ∑ i ∈ Icc 1 n, kdeKernelComponent K (Xtilde i ω) (h i)

theorem recursivePredMeasure_def (K : Measure E) (h : ℕ → ℝ) (Xtilde : ℕ → Ω → E)
    (n : ℕ) (ω : Ω) :
    recursivePredMeasure K h Xtilde n ω =
      if n = 0 then kdeKernelComponent K (Xtilde 1 ω) (h 1)
      else ((n : ℝ≥0∞)⁻¹) • ∑ i ∈ Icc 1 n, kdeKernelComponent K (Xtilde i ω) (h i) := by
  rfl

theorem recursivePredMeasure_of_one_le (K : Measure E) (h : ℕ → ℝ) (Xtilde : ℕ → Ω → E)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    recursivePredMeasure K h Xtilde n ω =
      ((n : ℝ≥0∞)⁻¹) • ∑ i ∈ Icc 1 n, kdeKernelComponent K (Xtilde i ω) (h i) :=
  ite_eq_right_iff.mpr fun h0 ↦ by omega

end PredictiveMeasureDefs

section PredictiveMeasures

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For every $n \in \mathbb{N}$ and $\omega \in \Omega$, `kdePredMeasure K h X n ω` is a
probability measure. -/
instance instIsProbabilityMeasureKdePredMeasure (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    IsProbabilityMeasure (kdePredMeasure K h X n ω) := by
  rw [kdePredMeasure_def]
  split_ifs with hn
  · infer_instance
  · refine ⟨?_⟩
    simp only [smul_apply, sum_apply, measure_univ, sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn) (ENNReal.natCast_ne_top n)

/-- Bundled `ProbabilityMeasure E` version of the KDE predictive measure $P_n(\omega)$. -/
@[expose] noncomputable def kdePredProbMeasure (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ProbabilityMeasure E :=
  ⟨kdePredMeasure K h X n ω, inferInstance⟩

@[simp]
theorem coe_kdePredProbMeasure (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    (kdePredProbMeasure K h X n ω : Measure E) = kdePredMeasure K h X n ω := by
  rfl

/-- Equation `\label{eq-kernel}` (Section 1, line 110): for $n \ge 1$, $h_n \ne 0$, and any
measurable set $B \subseteq E$,
$P_n(\omega)(B) = \frac{1}{n} \sum_{i=1}^n K\left(\frac{B - X_i(\omega)}{h_n}\right)$. -/
theorem kdePredMeasure_apply_eq_sum_rescaledShiftSet (K : Measure E) (h : ℕ → ℝ) (X : ℕ → Ω → E)
    {n : ℕ} (hn : 1 ≤ n) (hh : h n ≠ 0) (ω : Ω) {B : Set E} (hB : MeasurableSet B) :
    kdePredMeasure K h X n ω B =
      ((n : ℝ≥0∞)⁻¹) * ∑ i ∈ Icc 1 n, K (rescaledShiftSet (X i ω) (h n) B) := by
  rw [kdePredMeasure_of_one_le K h X hn ω, smul_apply, sum_apply, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun i _ ↦ kdeKernelComponent_apply_eq_rescaledShiftSet K (X i ω) hh hB

/-- For every $n \in \mathbb{N}$ and $\omega \in \Omega$,
`recursivePredMeasure K h Xtilde n ω` is a probability measure. -/
instance instIsProbabilityMeasureRecursivePredMeasure (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (Xtilde : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    IsProbabilityMeasure (recursivePredMeasure K h Xtilde n ω) := by
  rw [recursivePredMeasure_def]
  split_ifs with hn
  · infer_instance
  · refine ⟨?_⟩
    simp only [smul_apply, sum_apply, measure_univ, sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn) (ENNReal.natCast_ne_top n)

/-- Bundled `ProbabilityMeasure E` version of the recursive predictive measure
$\tilde{P}_n(\omega)$. -/
@[expose] noncomputable def recursivePredProbMeasure (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (Xtilde : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ProbabilityMeasure E :=
  ⟨recursivePredMeasure K h Xtilde n ω, inferInstance⟩

@[simp]
theorem coe_recursivePredProbMeasure (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (Xtilde : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    (recursivePredProbMeasure K h Xtilde n ω : Measure E) =
      recursivePredMeasure K h Xtilde n ω := by
  rfl

/-- Explicit sum representation of $\tilde{P}_n(B)$ in terms of `rescaledShiftSet`. -/
theorem recursivePredMeasure_apply_eq_sum_rescaledShiftSet (K : Measure E) (h : ℕ → ℝ)
    (Xtilde : ℕ → Ω → E) {n : ℕ} (hn : 1 ≤ n) (hh : ∀ i ∈ Icc 1 n, h i ≠ 0) (ω : Ω)
    {B : Set E} (hB : MeasurableSet B) :
    recursivePredMeasure K h Xtilde n ω B =
      ((n : ℝ≥0∞)⁻¹) * ∑ i ∈ Icc 1 n, K (rescaledShiftSet (Xtilde i ω) (h i) B) := by
  rw [recursivePredMeasure_of_one_le K h Xtilde hn ω, smul_apply, sum_apply, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun i hi ↦
    kdeKernelComponent_apply_eq_rescaledShiftSet K (Xtilde i ω) (hh i hi) hB

/-- Equation `\label{eq-recursive}` (Section 2, line 135): for $n \ge 1$ (stepping from $n$ to
$n + 1$), the recursive predictive measure satisfies the online update rule
$\tilde{P}_{n+1}(B) = \left(1 - \frac{1}{n+1}\right) \tilde{P}_n(B) +
\frac{1}{n+1} K\left(\frac{B - \tilde{X}_{n+1}}{h_{n+1}}\right)$. -/
theorem recursivePredMeasure_succ_apply (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (Xtilde : ℕ → Ω → E)
    {n : ℕ} (hn : 1 ≤ n) (hh : h (n + 1) ≠ 0) (ω : Ω) {B : Set E} (hB : MeasurableSet B) :
    (recursivePredMeasure K h Xtilde (n + 1) ω).real B =
      (1 - (1 : ℝ) / ((n : ℝ) + 1)) * (recursivePredMeasure K h Xtilde n ω).real B +
        (1 : ℝ) / ((n : ℝ) + 1) *
          (K (rescaledShiftSet (Xtilde (n + 1) ω) (h (n + 1)) B)).toReal := by
  have hn1 : 1 ≤ n + 1 := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  have hnotmem : n + 1 ∉ Icc 1 n := by simp
  rw [measureReal_def, measureReal_def, recursivePredMeasure_of_one_le K h Xtilde hn1 ω,
    recursivePredMeasure_of_one_le K h Xtilde hn ω]
  simp only [smul_apply, sum_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [Nat.cast_add, Nat.cast_one, hIcc, sum_insert hnotmem,
    ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _),
    kdeKernelComponent_apply_eq_rescaledShiftSet K (Xtilde (n + 1) ω) hh hB]
  set S : ℝ := (∑ x ∈ Icc 1 n, kdeKernelComponent K (Xtilde x ω) (h x) B).toReal
  set T : ℝ := (K (rescaledShiftSet (Xtilde (n + 1) ω) (h (n + 1)) B)).toReal
  have hn_ne : (n : ℝ) ≠ 0 := hnpos.ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := hn1pos.ne'
  field_simp [hn_ne, hn1_ne]
  ring

end PredictiveMeasures

section PredictiveIntegral

variable {E : Type*} [MeasurableSpace E]

/-- Integrability of a function with respect to a finite sum of measures. -/
private theorem integrable_finset_sum_measure {F : Type*} [NormedAddCommGroup F]
    (s : Finset ℕ) (μ : ℕ → Measure E) {f : E → F} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- Bochner integral with respect to a finite sum of measures. -/
private theorem integral_finset_sum_measure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ℕ) (μ : ℕ → Measure E) {f : E → F} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable f (μ a) := hf a (mem_insert_self a s)
    have hs_int : Integrable f (∑ i ∈ s, μ i) :=
      integrable_finset_sum_measure s μ (fun i hi ↦ hf i (mem_insert_of_mem hi))
    rw [sum_insert ha, integral_add_measure ha_int hs_int, sum_insert ha,
      ih (fun i hi ↦ hf i (mem_insert_of_mem hi))]

/-- Bochner integral with respect to a uniform average of measures over `Icc 1 n`. -/
theorem integral_average_measure_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (μ : ℕ → Measure E) {f : E → F}
    (hf : ∀ i ∈ Icc 1 n, Integrable f (μ i)) :
    ∫ x, f x ∂(((n : ℝ≥0∞)⁻¹) • ∑ i ∈ Icc 1 n, μ i) =
      (n : ℝ)⁻¹ • ∑ i ∈ Icc 1 n, ∫ x, f x ∂(μ i) := by
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finset_sum_measure (Icc 1 n) μ hf]

end PredictiveIntegral

section PredictiveCharFun

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Characteristic function of a uniform average of probability measures over `Icc 1 n`. -/
theorem charFun_average_measure_Icc (n : ℕ) (μ : ℕ → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] (t : E) :
    charFun (((n : ℝ≥0∞)⁻¹) • ∑ i ∈ Icc 1 n, μ i) t =
      ((n : ℂ)⁻¹) * ∑ i ∈ Icc 1 n, charFun (μ i) t := by
  have hint : ∀ i ∈ Icc 1 n, Integrable (fun x : E ↦ cexp (⟪x, t⟫ * I)) (μ i) := fun i _ ↦
    BoundedContinuousFunction.integrable (μ i) (BoundedContinuousFunction.innerProbChar t)
  simp only [charFun_apply]
  rw [integral_average_measure_Icc n μ hint, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast]

/-- Characteristic function of the KDE predictive measure $P_n(\omega)$ for $n \ge 1$
(Section 3.4, line 218):
$\phi_n(t)(\omega) = \frac{1}{n} \sum_{k=1}^n \exp(i \langle X_k(\omega), t \rangle)
\phi_K(h_n t)$. -/
theorem charFun_kdePredMeasure (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (X : ℕ → Ω → E) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (t : E) :
    charFun (kdePredMeasure K h X n ω) t =
      ((n : ℂ)⁻¹) * ∑ k ∈ Icc 1 n, cexp (⟪X k ω, t⟫ * I) * charFun K (h n • t) := by
  rw [kdePredMeasure_of_one_le K h X hn ω,
    charFun_average_measure_Icc n (fun k ↦ kdeKernelComponent K (X k ω) (h n)) t]
  congr 1
  refine sum_congr rfl fun k _ ↦ charFun_kdeKernelComponent K (X k ω) (h n) t

/-- Factored form of the KDE predictive characteristic function:
$\phi_n(t)(\omega) = \left(\frac{1}{n} \sum_{k=1}^n \exp(i \langle X_k(\omega), t \rangle)\right)
\phi_K(h_n t)$. -/
theorem charFun_kdePredMeasure_eq_mul (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (X : ℕ → Ω → E) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (t : E) :
    charFun (kdePredMeasure K h X n ω) t =
      (((n : ℂ)⁻¹) * ∑ k ∈ Icc 1 n, cexp (⟪X k ω, t⟫ * I)) * charFun K (h n • t) := by
  rw [charFun_kdePredMeasure K h X hn ω t, ← sum_mul, mul_assoc]

/-- Characteristic function of the recursive predictive measure $\tilde{P}_n(\omega)$ for $n \ge 1$
(Section 3.5, line 246):
$\tilde{\phi}_n(t)(\omega) = \frac{1}{n} \sum_{k=1}^n \exp(i \langle \tilde{X}_k(\omega), t \rangle)
\phi_K(h_k t)$. -/
theorem charFun_recursivePredMeasure (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (Xtilde : ℕ → Ω → E) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (t : E) :
    charFun (recursivePredMeasure K h Xtilde n ω) t =
      ((n : ℂ)⁻¹) * ∑ k ∈ Icc 1 n, cexp (⟪Xtilde k ω, t⟫ * I) * charFun K (h k • t) := by
  rw [recursivePredMeasure_of_one_le K h Xtilde hn ω,
    charFun_average_measure_Icc n (fun k ↦ kdeKernelComponent K (Xtilde k ω) (h k)) t]
  congr 1
  refine sum_congr rfl fun k _ ↦ charFun_kdeKernelComponent K (Xtilde k ω) (h k) t

end PredictiveCharFun

/-! ### Section 4: Natural Noise Filtration, Adaptedness, and Independence -/

section FiltrationDefs

universe u

variable {Ω : Type*} {E : Type u}

/-- Dependent coordinate type in universe `Type u` for the combined noise family indexed by
`(_ : Bool) × ℕ`: `true` indexes vector increments $Y_k \in E$ and `false` indexes
universe-lifted parent selectors $\mathrm{ULift.up}(M_k) \in \mathrm{ULift}\ \mathbb{N}$. -/
@[expose] def noiseCoordType (E : Type u) : Bool → Type u :=
  Bool.rec (ULift.{u} ℕ) E

instance instMeasurableSpaceNoiseCoordType [MeasurableSpace E] (b : Bool) :
    MeasurableSpace (noiseCoordType E b) := by
  cases b
  · exact (inferInstance : MeasurableSpace (ULift.{u} ℕ))
  · exact (inferInstance : MeasurableSpace E)

private theorem measurable_ulift_up_nat [MeasurableSpace E] :
    @Measurable ℕ (noiseCoordType E false) inferInstance
      (instMeasurableSpaceNoiseCoordType false) ULift.up :=
  fun _ _ ↦ trivial

private theorem measurable_ulift_down_nat [MeasurableSpace E] :
    @Measurable (noiseCoordType E false) ℕ
      (instMeasurableSpaceNoiseCoordType false) inferInstance ULift.down :=
  fun _ _ ↦ trivial

/-- Combined noise family $W_{\langle b, k \rangle}(\omega)$ on `(_ : Bool) × ℕ`, evaluating to
$\mathrm{ULift.up}(M_k(\omega))$ when $b = \mathrm{false}$ and to $Y_k(\omega)$ when
$b = \mathrm{true}$. -/
def combinedNoise (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    (p : (_ : Bool) × ℕ) (ω : Ω) : noiseCoordType E p.1 :=
  Bool.rec (motive := fun b ↦ noiseCoordType E b)
    (ULift.up (M p.2 ω)) (Y p.2 ω) p.1

theorem combinedNoise_false (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    combinedNoise Y M ⟨false, k⟩ ω = ULift.up (M k ω) := by
  rfl

theorem combinedNoise_true (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    combinedNoise Y M ⟨true, k⟩ ω = Y k ω := by
  rfl

/-- The history σ-algebra at step $n$ generated by all noise variables $(Y_k, M_k)$ for $k < n$. -/
@[implicit_reducible]
def processSigma [MeasurableSpace E] (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) :
    MeasurableSpace Ω :=
  TauCeti.Probability.blockSigma (combinedNoise Y M) {p : (_ : Bool) × ℕ | p.2 < n}

theorem processSigma_def [MeasurableSpace E] (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) :
    processSigma Y M n =
      TauCeti.Probability.blockSigma (combinedNoise Y M) {p : (_ : Bool) × ℕ | p.2 < n} := by
  rfl

theorem processSigma_mono [MeasurableSpace E] (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {m n : ℕ} (hmn : m ≤ n) :
    processSigma Y M m ≤ processSigma Y M n :=
  TauCeti.Probability.blockSigma_mono fun _ hp ↦ lt_of_lt_of_le hp hmn

/-- For any $k < n$, the increment $Y_k$ is $\mathcal{F}_n$-measurable. -/
theorem measurable_Y_processSigma [MeasurableSpace E] (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {k n : ℕ} (hkn : k < n) :
    Measurable[processSigma Y M n] (Y k) := by
  have hmem : (⟨true, k⟩ : (_ : Bool) × ℕ) ∈ {p : (_ : Bool) × ℕ | p.2 < n} := hkn
  exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := combinedNoise Y M) hmem

/-- For any $k < n$, the parent selector $M_k$ is $\mathcal{F}_n$-measurable. -/
theorem measurable_M_processSigma [MeasurableSpace E] (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {k n : ℕ} (hkn : k < n) :
    Measurable[processSigma Y M n] (M k) := by
  have hmem : (⟨false, k⟩ : (_ : Bool) × ℕ) ∈ {p : (_ : Bool) × ℕ | p.2 < n} := hkn
  have hup : Measurable[processSigma Y M n] (combinedNoise Y M ⟨false, k⟩) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := combinedNoise Y M) hmem
  exact (measurable_ulift_down_nat (E := E)).comp hup

/-- Finite-sum decomposition of a single step of `treeProcess` over candidate parent indices
$j \in \{1, \ldots, n\}$. -/
theorem treeProcess_succ_eq_sum_indicator [AddCommMonoid E] [SMul ℝ E]
    (b : ℕ → ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    treeProcess b Y M (n + 1) ω =
      ∑ j ∈ Icc 1 n,
        {ω' : Ω | parentIdx n (M n ω') = j}.indicator
          (fun ω' ↦ treeProcess b Y M j ω' + b n j • Y n ω') ω := by
  rw [treeProcess_succ b Y M hn ω]
  have hmem : parentIdx n (M n ω) ∈ Icc 1 n := parentIdx_mem_Icc hn (M n ω)
  have hterm : ∀ j ∈ Icc 1 n,
      {ω' : Ω | parentIdx n (M n ω') = j}.indicator
        (fun ω' ↦ treeProcess b Y M j ω' + b n j • Y n ω') ω =
      if parentIdx n (M n ω) = j then treeProcess b Y M j ω + b n j • Y n ω else 0 := by
    intro j _
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [sum_congr rfl hterm, sum_ite_eq (Icc 1 n) (parentIdx n (M n ω)),
    ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]

private theorem stronglyMeasurable_treeProcess_of_meas
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E]
    (b : ℕ → ℕ → ℝ) (Y : ℕ → Ω → E) (W : ℕ → Ω → F) (M : ℕ → Ω → ℕ)
    {k n : ℕ} (hkn : k ≤ n)
    (hW : ∀ m < n, StronglyMeasurable[processSigma Y M n] (W m)) :
    StronglyMeasurable[processSigma Y M n] (treeProcess b W M k) := by
  let _ : MeasurableSpace Ω := processSigma Y M n
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | m
    · exact stronglyMeasurable_const
    rcases m with _ | m
    · exact stronglyMeasurable_const
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hmn : m + 1 < n := hkn
    have hfun : treeProcess b W M (m + 1 + 1) =
        fun ω ↦ ∑ j ∈ Icc 1 (m + 1),
          {ω' : Ω | parentIdx (m + 1) (M (m + 1) ω') = j}.indicator
            (fun ω' ↦ treeProcess b W M j ω' + b (m + 1) j • W (m + 1) ω') ω := by
      funext ω
      exact treeProcess_succ_eq_sum_indicator b W M hm1 ω
    rw [hfun]
    refine Finset.stronglyMeasurable_fun_sum (Icc 1 (m + 1)) fun j hj ↦ ?_
    have hj_le : j ≤ m + 1 := (mem_Icc.mp hj).2
    have hZ_j : StronglyMeasurable (treeProcess b W M j) :=
      ih j (Nat.lt_succ_of_le hj_le) (hj_le.trans hmn.le)
    have hset : MeasurableSet
        {ω' : Ω | parentIdx (m + 1) (M (m + 1) ω') = j} := by
      have hm_parent : Measurable
          (fun ω' ↦ parentIdx (m + 1) (M (m + 1) ω')) :=
        (measurable_of_countable (parentIdx (m + 1))).comp (measurable_M_processSigma Y M hmn)
      exact hm_parent (measurableSet_singleton j)
    exact (hZ_j.add ((hW (m + 1) hmn).const_smul (b (m + 1) j))).indicator hset

/-- For every $k \le n$, `treeProcess b Y M k` is strongly measurable with respect to
`processSigma Y M n`. -/
theorem stronglyMeasurable_treeProcess_processSigma
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (b : ℕ → ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {k n : ℕ} (hkn : k ≤ n) :
    StronglyMeasurable[processSigma Y M n] (treeProcess b Y M k) :=
  stronglyMeasurable_treeProcess_of_meas b Y Y M hkn fun _ hm ↦
    (measurable_Y_processSigma Y M hm).stronglyMeasurable

/-- For every $k \le n$, `kdeProcess h Y M k` is strongly $\mathcal{F}_n$-measurable. -/
theorem stronglyMeasurable_kdeProcess_processSigma
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {k n : ℕ} (hkn : k ≤ n) :
    StronglyMeasurable[processSigma Y M n] (kdeProcess h Y M k) :=
  stronglyMeasurable_treeProcess_processSigma (fun m _ ↦ h m) Y M hkn

/-- For every $k \le n$, `recursiveProcess h Y M k` is strongly $\mathcal{F}_n$-measurable. -/
theorem stronglyMeasurable_recursiveProcess_processSigma
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {k n : ℕ} (hkn : k ≤ n) :
    StronglyMeasurable[processSigma Y M n] (recursiveProcess h Y M k) :=
  stronglyMeasurable_treeProcess_processSigma (fun _ p ↦ h p) Y M hkn

/-- For every $k \le n$, `kdeBoundProcess h Y M k` is strongly $\mathcal{F}_n$-measurable. -/
theorem stronglyMeasurable_kdeBoundProcess_processSigma
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {k n : ℕ} (hkn : k ≤ n) :
    StronglyMeasurable[processSigma Y M n] (kdeBoundProcess h Y M k) :=
  stronglyMeasurable_treeProcess_of_meas (fun m _ ↦ h m) Y (fun r ω' ↦ ‖Y r ω'‖) M hkn fun _ hm ↦
    (measurable_norm.comp (measurable_Y_processSigma Y M hm)).stronglyMeasurable

/-- For every $k \le n$, `recursiveBoundProcess h Y M k` is strongly
$\mathcal{F}_n$-measurable. -/
theorem stronglyMeasurable_recursiveBoundProcess_processSigma
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {k n : ℕ} (hkn : k ≤ n) :
    StronglyMeasurable[processSigma Y M n] (recursiveBoundProcess h Y M k) :=
  stronglyMeasurable_treeProcess_of_meas (fun _ p ↦ h p) Y (fun r ω' ↦ ‖Y r ω'‖) M hkn fun _ hm ↦
    (measurable_norm.comp (measurable_Y_processSigma Y M hm)).stronglyMeasurable

end FiltrationDefs

section FiltrationAndIndependence

universe u

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type u} [MeasurableSpace E]

theorem measurable_combinedNoise {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY : ∀ k, Measurable (Y k)) (hM : ∀ k, Measurable (M k)) (p : (_ : Bool) × ℕ) :
    Measurable (combinedNoise Y M p) := by
  rcases p with ⟨b, k⟩
  cases b
  · exact (measurable_ulift_up_nat (E := E)).comp (hM k)
  · exact hY k

theorem processSigma_le {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY : ∀ k, Measurable (Y k)) (hM : ∀ k, Measurable (M k)) (n : ℕ) :
    processSigma Y M n ≤ mΩ :=
  TauCeti.Probability.blockSigma_le _ fun p _ ↦ measurable_combinedNoise hY hM p

/-- The natural filtration $\mathcal{F}_n = \sigma(\{(Y_k, M_k) : k < n\})$ of the generative
processes $X_{1:\infty}$ and $\tilde{X}_{1:\infty}$ (Section 3.1, line 176). -/
@[expose] def processFiltration {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY : ∀ k, Measurable (Y k)) (hM : ∀ k, Measurable (M k)) : Filtration ℕ mΩ where
  seq := processSigma Y M
  mono' _ _ hmn := processSigma_mono Y M hmn
  le' n := processSigma_le hY hM n

@[simp]
theorem processFiltration_apply {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY : ∀ k, Measurable (Y k)) (hM : ∀ k, Measurable (M k)) (n : ℕ) :
    processFiltration hY hM n = processSigma Y M n := by
  rfl

/-- Two random elements indexed by `Bool` are `iIndepFun` when its `false` and `true` components
are `IndepFun`. -/
private theorem iIndepFun_bool_of_indepFun {β : Bool → Type u}
    [∀ b, MeasurableSpace (β b)] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : (b : Bool) → Ω → β b} (h : IndepFun (Z false) (Z true) P) :
    iIndepFun Z P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases hf_mem : false ∈ S <;> by_cases ht_mem : true ∈ S
  · have hS : S = {false, true} := by ext b; cases b <;> simp [hf_mem, ht_mem]
    have hInter :
        (⋂ b ∈ ({false, true} : Finset Bool), Z b ⁻¹' sets b) =
        Z false ⁻¹' sets false ∩ Z true ⁻¹' sets true := by
      ext ω; simp [Bool.forall_bool]
    rw [hS, hInter, Finset.prod_pair (by decide)]
    exact h.measure_inter_preimage_eq_mul (sets false) (sets true)
      (hsets false hf_mem) (hsets true ht_mem)
  · have hS : S = {false} := by ext b; cases b <;> simp [hf_mem, ht_mem]
    rw [hS]; simp
  · have hS : S = {true} := by ext b; cases b <;> simp [hf_mem, ht_mem]
    rw [hS]; simp
  · have hS : S = ∅ := by ext b; cases b <;> simp [hf_mem, ht_mem]
    rw [hS]; simp

/-- Mutual independence of the entire combined family `combinedNoise Y M` indexed by
`(_ : Bool) × ℕ` whenever $Y$ is i.i.d., $M$ is mutually independent, and the sequence $Y$ is
independent of the sequence $M$. -/
theorem iIndepFun_combinedNoise {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ M n ω) P) :
    iIndepFun (combinedNoise Y M) P := by
  let Mulift : ℕ → Ω → noiseCoordType E false := fun k ω ↦ ULift.up (M k ω)
  let X : (b : Bool) → ℕ → Ω → noiseCoordType E b := Bool.rec Mulift Y
  have hmX : ∀ b k, Measurable (X b k) := fun b k ↦ by
    cases b
    · exact (measurable_ulift_up_nat (E := E)).comp (hM_meas k)
    · exact hY_meas k
  have hMulift_seq_indep :
      IndepFun (fun ω n ↦ Mulift n ω) (fun ω n ↦ Y n ω) P := by
    have hmeas_map :
        Measurable (fun (f : ℕ → ℕ) (n : ℕ) ↦ (ULift.up (f n) : noiseCoordType E false)) :=
      Measurable.of_eval fun n ↦ (measurable_ulift_up_nat (E := E)).comp (measurable_pi_apply n)
    exact hYM_indep.symm.comp hmeas_map measurable_id
  have h1 : iIndepFun (fun b ω ↦ (X b · ω)) P :=
    iIndepFun_bool_of_indepFun hMulift_seq_indep
  have h2 : ∀ b, iIndepFun (X b) P := fun b ↦ by
    cases b
    · exact hM_indep.comp (fun _ ↦ ULift.up) (fun _ ↦ measurable_ulift_up_nat (E := E))
    · exact hY_indep
  have h_uncurry := iIndepFun_uncurry (X := X) hmX h1 h2
  convert h_uncurry with p ω
  rcases p with ⟨b, k⟩
  cases b <;> rfl

/-- Disjoint blocks of coordinates of `combinedNoise Y M` generate independent σ-algebras. -/
theorem indep_blockSigma_combinedNoise {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ M n ω) P)
    {S T : Set ((_ : Bool) × ℕ)} (hST : Disjoint S T) :
    Indep (TauCeti.Probability.blockSigma (combinedNoise Y M) S)
      (TauCeti.Probability.blockSigma (combinedNoise Y M) T) P :=
  TauCeti.Probability.indep_blockSigma_of_disjoint
    (iIndepFun_combinedNoise hY_meas hM_meas hY_indep hM_indep hYM_indep)
    (measurable_combinedNoise hY_meas hM_meas) hST

/-- At step $n$, the increment $Y_n$ is independent of the history σ-algebra $\mathcal{F}_n$. -/
theorem indep_Y_processSigma {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ M n ω) P) (n : ℕ) :
    Indep (MeasurableSpace.comap (Y n) inferInstance) (processSigma Y M n) P := by
  have hmem : (⟨true, n⟩ : (_ : Bool) × ℕ) ∈ ({⟨true, n⟩} : Set ((_ : Bool) × ℕ)) :=
    Set.mem_singleton _
  have hmeas : Measurable[TauCeti.Probability.blockSigma (combinedNoise Y M) {⟨true, n⟩}] (Y n) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := combinedNoise Y M) hmem
  have hdisj : Disjoint ({⟨true, n⟩} : Set ((_ : Bool) × ℕ)) {p | p.2 < n} := by
    simp [Set.disjoint_singleton_left]
  exact indep_of_indep_of_le_left
    (indep_blockSigma_combinedNoise hY_meas hM_meas hY_indep hM_indep hYM_indep hdisj)
    hmeas.comap_le

/-- At step $n$, the selector $M_n$ is independent of the history σ-algebra $\mathcal{F}_n$. -/
theorem indep_M_processSigma {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ M n ω) P) (n : ℕ) :
    Indep (MeasurableSpace.comap (M n) inferInstance) (processSigma Y M n) P := by
  have hmem : (⟨false, n⟩ : (_ : Bool) × ℕ) ∈ ({⟨false, n⟩} : Set ((_ : Bool) × ℕ)) :=
    Set.mem_singleton _
  have hup : Measurable[TauCeti.Probability.blockSigma (combinedNoise Y M) {⟨false, n⟩}]
      (combinedNoise Y M ⟨false, n⟩) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := combinedNoise Y M) hmem
  have hmeas : Measurable[TauCeti.Probability.blockSigma (combinedNoise Y M) {⟨false, n⟩}] (M n) :=
    (measurable_ulift_down_nat (E := E)).comp hup
  have hdisj : Disjoint ({⟨false, n⟩} : Set ((_ : Bool) × ℕ)) {p | p.2 < n} := by
    simp [Set.disjoint_singleton_left]
  exact indep_of_indep_of_le_left
    (indep_blockSigma_combinedNoise hY_meas hM_meas hY_indep hM_indep hYM_indep hdisj)
    hmeas.comap_le

/-- At step $n$, the pair $(Y_n, M_n)$ is independent of the history σ-algebra $\mathcal{F}_n$. -/
theorem indep_pair_processSigma {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ M n ω) P) (n : ℕ) :
    Indep (MeasurableSpace.comap (fun ω ↦ (Y n ω, M n ω)) inferInstance)
      (processSigma Y M n) P := by
  have hmem_t : (⟨true, n⟩ : (_ : Bool) × ℕ) ∈ {p : (_ : Bool) × ℕ | p.2 = n} := rfl
  have hmem_f : (⟨false, n⟩ : (_ : Bool) × ℕ) ∈ {p : (_ : Bool) × ℕ | p.2 = n} := rfl
  have hmeas_Y : Measurable[TauCeti.Probability.blockSigma (combinedNoise Y M)
      {p : (_ : Bool) × ℕ | p.2 = n}] (Y n) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := combinedNoise Y M) hmem_t
  have hmeas_M : Measurable[TauCeti.Probability.blockSigma (combinedNoise Y M)
      {p : (_ : Bool) × ℕ | p.2 = n}] (M n) :=
    (measurable_ulift_down_nat (E := E)).comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := combinedNoise Y M) hmem_f)
  have hle : MeasurableSpace.comap (fun ω ↦ (Y n ω, M n ω)) inferInstance ≤
      TauCeti.Probability.blockSigma (combinedNoise Y M) {p : (_ : Bool) × ℕ | p.2 = n} :=
    (hmeas_Y.prodMk hmeas_M).comap_le
  have hdisj : Disjoint ({p : (_ : Bool) × ℕ | p.2 = n}) {p | p.2 < n} := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact ne_of_lt hp2 hp1
  exact indep_of_indep_of_le_left
    (indep_blockSigma_combinedNoise hY_meas hM_meas hY_indep hM_indep hYM_indep hdisj) hle

/-- At step $n$, $Y_n$ and $M_n$ are independent of each other. -/
theorem indepFun_Y_M_at {P : Measure Ω}
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P) (n : ℕ) :
    IndepFun (Y n) (M n) P :=
  hYM_indep.comp (measurable_pi_apply n) (measurable_pi_apply n)

/-- When $M_n \sim \mathrm{Unif}(\{1, \ldots, n\})$ ($n \ge 1$), $M_n(\omega) \in \{1, \ldots, n\}$
almost surely. -/
theorem ae_mem_Icc_of_hasLaw_uniformOn {P : Measure Ω} {M : ℕ → Ω → ℕ} {n : ℕ}
    (hM_law : HasLaw (M n) (uniformOn (Icc 1 n : Set ℕ)) P) :
    ∀ᵐ ω ∂P, M n ω ∈ Icc 1 n := by
  rw [ae_iff]
  have hpre : {ω : Ω | M n ω ∉ Icc 1 n} = (M n) ⁻¹' ((Icc 1 n : Set ℕ)ᶜ) := by
    ext ω
    simp
  rw [hpre, ← Measure.map_apply_of_aemeasurable hM_law.aemeasurable
    (Icc 1 n).measurableSet.compl, hM_law.map_eq,
    uniformOn, cond_apply (Icc 1 n).measurableSet, Set.inter_compl_self, measure_empty, mul_zero]

/-- When $M_n \sim \mathrm{Unif}(\{1, \ldots, n\})$ ($n \ge 1$),
`parentIdx n (M n ω) = M n ω` almost surely. -/
theorem parentIdx_ae_eq_of_hasLaw_uniformOn {P : Measure Ω} {M : ℕ → Ω → ℕ} {n : ℕ}
    (hM_law : HasLaw (M n) (uniformOn (Icc 1 n : Set ℕ)) P) :
    (fun ω ↦ parentIdx n (M n ω)) =ᵐ[P] M n := by
  filter_upwards [ae_mem_Icc_of_hasLaw_uniformOn hM_law] with ω hω
  rcases mem_Icc.mp hω with ⟨h1, hle⟩
  exact parentIdx_eq_self h1 hle

/-- For $n \ge 1$ and $j \in \{1, \ldots, n\}$, when $M_n \sim \mathrm{Unif}(\{1, \ldots, n\})$,
the probability that $\mathrm{parentIdx}\ n\ (M_n(\omega)) = j$ equals $1 / n$. -/
theorem measureReal_parentIdx_eq {P : Measure Ω} {M : ℕ → Ω → ℕ} {n j : ℕ}
    (hj : j ∈ Icc 1 n) (hM_law : HasLaw (M n) (uniformOn (Icc 1 n : Set ℕ)) P) :
    P.real {ω : Ω | parentIdx n (M n ω) = j} = (n : ℝ)⁻¹ := by
  have hae : ({ω : Ω | parentIdx n (M n ω) = j} : Set Ω) =ᵐ[P] {ω : Ω | M n ω = j} := by
    filter_upwards [parentIdx_ae_eq_of_hasLaw_uniformOn hM_law] with ω hω
    simp only [hω]
  have hmeas_eq : P {ω : Ω | parentIdx n (M n ω) = j} = P {ω : Ω | M n ω = j} :=
    measure_congr hae
  rw [measureReal_def, hmeas_eq]
  have hpre : {ω : Ω | M n ω = j} = (M n) ⁻¹' (({j} : Finset ℕ) : Set ℕ) := by ext ω; simp
  have hmap : P ((M n) ⁻¹' (({j} : Finset ℕ) : Set ℕ)) =
      Measure.map (M n) P (({j} : Finset ℕ) : Set ℕ) :=
    (Measure.map_apply_of_aemeasurable hM_law.aemeasurable
      ( Finset.measurableSet ({j} : Finset ℕ) )).symm
  rw [hpre, hmap, hM_law.map_eq, uniformOn_apply_finset]
  have hinter : Icc 1 n ∩ ({j} : Finset ℕ) = {j} := by
    ext x
    simp only [mem_inter, mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hj, h⟩⟩
  rw [hinter, card_singleton, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_one,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]

/-- Unconditional expectation of the indicator $1_{\{\mathrm{parentIdx}\ n\ (M_n) = j\}}$ for
$j \in \{1, \ldots, n\}$. -/
theorem integral_indicator_parentIdx_eq {P : Measure Ω}
    {M : ℕ → Ω → ℕ} {n j : ℕ} (hM_meas : Measurable (M n))
    (hj : j ∈ Icc 1 n) (hM_law : HasLaw (M n) (uniformOn (Icc 1 n : Set ℕ)) P) :
    ∫ ω, ({ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P =
      (n : ℝ)⁻¹ := by
  have hset : MeasurableSet {ω' : Ω | parentIdx n (M n ω') = j} :=
    ((measurable_of_countable (parentIdx n)).comp hM_meas) (measurableSet_singleton j)
  rw [integral_indicator_const (1 : ℝ) hset, smul_eq_mul, mul_one,
    measureReal_parentIdx_eq hj hM_law]

end FiltrationAndIndependence

/-! ### Section 5: Canonical Product Probability Space Realization -/

section CanonicalModel

variable {E : Type*} [MeasurableSpace E]

/-- Canonical sample space $\Omega = (\mathbb{N} \to E) \times (\mathbb{N} \to \mathbb{N})$
supporting the i.i.d. kernel increment sequence $Y$ and independent uniform selector sequence
$M$. -/
abbrev CanonicalSpace (E : Type*) : Type _ := (ℕ → E) × (ℕ → ℕ)

/-- Canonical increment sequence $Y_n(\omega) = \omega_1(n)$ on `CanonicalSpace E`. -/
def canonicalY (n : ℕ) (ω : CanonicalSpace E) : E :=
  ω.1 n

/-- Canonical parent selector sequence $M_n(\omega) = \omega_2(n)$ on `CanonicalSpace E`. -/
def canonicalM (n : ℕ) (ω : CanonicalSpace E) : ℕ :=
  ω.2 n

/-- Marginal law of the $n$-th uniform selector on `CanonicalSpace E`:
$\mathrm{Unif}(\{1, \ldots, \max(1, n)\})$. -/
noncomputable def canonicalSelectorMarginal (n : ℕ) : Measure ℕ :=
  uniformOn (Icc 1 (max 1 n) : Set ℕ)

instance instIsProbabilityMeasureCanonicalSelectorMarginal (n : ℕ) :
    IsProbabilityMeasure (canonicalSelectorMarginal n) := by
  rw [canonicalSelectorMarginal]
  refine isProbabilityMeasure_uniformOn (Icc 1 (max 1 n)).finite_toSet ?_
  exact ⟨1, mem_coe.mpr (mem_Icc.mpr ⟨le_rfl, le_max_left 1 n⟩)⟩

/-- Canonical product probability measure on `CanonicalSpace E` for any kernel probability measure
$K$ on $E$. -/
noncomputable def canonicalMeasure (K : Measure E) :
    Measure (CanonicalSpace E) :=
  (Measure.infinitePi (fun _ : ℕ ↦ K)).prod
    (Measure.infinitePi canonicalSelectorMarginal)

instance instIsProbabilityMeasureCanonicalMeasure (K : Measure E) [IsProbabilityMeasure K] :
    IsProbabilityMeasure (canonicalMeasure K) := by
  rw [canonicalMeasure]
  infer_instance

theorem measurable_canonicalY (n : ℕ) : Measurable (canonicalY (E := E) n) :=
  (measurable_pi_apply n).comp measurable_fst

theorem measurable_canonicalM (n : ℕ) : Measurable (canonicalM (E := E) n) :=
  (measurable_pi_apply n).comp measurable_snd

/-- On `(CanonicalSpace E, canonicalMeasure K)`, every $Y_n$ has law $K$. -/
theorem hasLaw_canonicalY (K : Measure E) [IsProbabilityMeasure K] (n : ℕ) :
    HasLaw (canonicalY n) K (canonicalMeasure K) where
  aemeasurable := (measurable_canonicalY n).aemeasurable
  map_eq := by
    have hcomp : (canonicalY (E := E) n) = (fun f : ℕ → E ↦ f n) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply n) measurable_fst,
      canonicalMeasure, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.infinitePi_map_eval]

/-- On `(CanonicalSpace E, canonicalMeasure K)`, for every $n \ge 1$,
$M_n \sim \mathrm{Unif}(\{1, \ldots, n\})$. -/
theorem hasLaw_canonicalM (K : Measure E) [IsProbabilityMeasure K] {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (canonicalM n) (uniformOn (Icc 1 n : Set ℕ)) (canonicalMeasure K) where
  aemeasurable := (measurable_canonicalM n).aemeasurable
  map_eq := by
    have hcomp : (canonicalM (E := E) n) = (fun f : ℕ → ℕ ↦ f n) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply n) measurable_snd,
      canonicalMeasure, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.infinitePi_map_eval, canonicalSelectorMarginal, max_eq_right hn]

/-- On `(CanonicalSpace E, canonicalMeasure K)`, the sequence `canonicalY` is mutually
independent. -/
theorem iIndepFun_canonicalY (K : Measure E) [IsProbabilityMeasure K] :
    iIndepFun (canonicalY (E := E)) (canonicalMeasure K) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n ↦ measurable_canonicalY n)]
  have hfst : (fun ω : CanonicalSpace E ↦ fun n ↦ canonicalY n ω) = Prod.fst := rfl
  have hmap : ∀ n : ℕ, (canonicalMeasure K).map (canonicalY n) = K :=
    fun n ↦ (hasLaw_canonicalY K n).map_eq
  simp_rw [hmap]
  rw [hfst, canonicalMeasure, Measure.map_fst_prod, measure_univ, one_smul]

/-- On `(CanonicalSpace E, canonicalMeasure K)`, the sequence `canonicalM` is mutually
independent. -/
theorem iIndepFun_canonicalM (K : Measure E) [IsProbabilityMeasure K] :
    iIndepFun (canonicalM (E := E)) (canonicalMeasure K) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n ↦ measurable_canonicalM n)]
  have hsnd : (fun ω : CanonicalSpace E ↦ fun n ↦ canonicalM n ω) = Prod.snd := rfl
  have hmap : ∀ n : ℕ, (canonicalMeasure K).map (canonicalM n) = canonicalSelectorMarginal n := by
    intro n
    have hcomp : (canonicalM (E := E) n) = (fun f : ℕ → ℕ ↦ f n) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply n) measurable_snd,
      canonicalMeasure, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.infinitePi_map_eval]
  simp_rw [hmap]
  rw [hsnd, canonicalMeasure, Measure.map_snd_prod, measure_univ, one_smul]

/-- On `(CanonicalSpace E, canonicalMeasure K)`, the sequences `canonicalY` and `canonicalM` are
independent of each other. -/
theorem indepFun_canonicalY_canonicalM (K : Measure E) [IsProbabilityMeasure K] :
    IndepFun (fun (ω : CanonicalSpace E) n ↦ canonicalY n ω)
      (fun (ω : CanonicalSpace E) n ↦ canonicalM n ω) (canonicalMeasure K) := by
  change IndepFun Prod.fst Prod.snd (canonicalMeasure K)
  have hid : (fun ω : CanonicalSpace E ↦ (ω.1, ω.2)) = id := rfl
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable, hid, Measure.map_id, canonicalMeasure,
    Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul, measure_univ, one_smul]

end CanonicalModel

end Papers.arxiv_2605_14008
