module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Thomas Cass, Samuel Crew,
   "Topological Recursion and Quantum Path Signatures", arXiv:2608.02861 (v1),
   https://arxiv.org/abs/2608.02861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2608_02861.PathSignature
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid

/-!
# Unitary Matrix Path Development and Path-Space Volterra Uniqueness

This module formalizes the unitary matrix path development (quantum path signature) on
$\mathrm{U}(N, \mathbb{C})$ and the analytic two-simplex Volterra integral equation uniqueness
theorems on path space under standard Lean axioms:

- The skew-Hermitian generator family
  $p(t) = \sum_{\mu = 1}^d i\,\dot{\gamma}^\mu(t)\,A_\mu$ (`pathDevGen`) and the unitary matrix
  path development $U(\gamma; s, t) \in \mathrm{U}(N, \mathbb{C})$ (`pathDev`) defined via the
  time-ordered Dyson series (`TauCeti.dysonSeries`).
- The matrix differential equation $\frac{\mathrm{d}}{\mathrm{d}t} U(\gamma; s, t) =
  i\,U(\gamma; s, t)\sum_\mu \dot{\gamma}^\mu(t)\,A_\mu$ with initial condition
  $U(\gamma; s, s) = I_N$ (`pathDev_self`, `hasDerivAt_pathDev`) and global ODE uniqueness
  (`eq_pathDev_of_hasDerivAt`).
- Unitarity $U(\gamma; s, t) \in \mathrm{U}(N, \mathbb{C})$ for Hermitian generators $A_\mu$
  (`pathDev_mem_unitaryGroup`), uniform entry and trace bounds $\|U_{ij}\| \le 1$ and
  $\|\mathrm{tr}\,U\| \le N$ (`norm_entry_of_mem_unitaryGroup`,
  `norm_trace_of_mem_unitaryGroup`), multiplicative Chen identity
  $U(\gamma; s, u)\,U(\gamma; u, t) = U(\gamma; s, t)$ (`pathDev_mul`), reparametrization
  invariance (`pathDev_comp`), and smooth concatenation multiplicativity
  (`pathDev_smoothConcat`).
- Term-by-term identification of the $n$-th Dyson iterate with the level-$n$ path signature sum
  (`dysonTerm_pathDevGen_eq`) and unconditionally norm-convergent signature expansion
  $U(\gamma; s, t) = \sum_{n=0}^\infty \sum_{|I|=n} S^I_{s,t}(\gamma)\,(iA)_I$
  (`hasSum_pathDev_signature`, `hasSum_pathDev_trace_signature`).
- Linear and quadratic two-simplex Volterra integral equation uniqueness on $[a, b]$
  (`eq_of_linear_twoSimplex_volterra`, `eq_of_quadratic_twoSimplex_volterra`) via iterated
  simplex Gronwall bounds of order $(t - s)^{2k} / (2k)!$.

Continuity, derivative, and infinite-sum statements on `Matrix (Fin N) (Fin N) ℂ` use the
standard entrywise product topology, while Dyson-series definitions and Dyson-iterate statements
(`pathDev`, `dysonTerm_pathDevGen_eq`) use the Frobenius norm instance from
`Matrix.Norms.Frobenius`, whose induced topology coincides definitionally with the entrywise
product topology on `Matrix (Fin N) (Fin N) ℂ`.

## Main declarations

- `Papers.«arxiv-2608.02861».pathDevGen`, `Papers.«arxiv-2608.02861».pathDevGen_def`,
  `Papers.«arxiv-2608.02861».pathDevGen_apply`, `Papers.«arxiv-2608.02861».continuous_pathDevGen`,
  `Papers.«arxiv-2608.02861».star_pathDevGen`
- `Papers.«arxiv-2608.02861».pathDev`, `Papers.«arxiv-2608.02861».pathDev_def`,
  `Papers.«arxiv-2608.02861».pathDev_apply`, `Papers.«arxiv-2608.02861».pathDev_self`,
  `Papers.«arxiv-2608.02861».continuous_pathDev`,
  `Papers.«arxiv-2608.02861».continuous_pathDev_right`,
  `Papers.«arxiv-2608.02861».hasDerivAt_pathDev`,
  `Papers.«arxiv-2608.02861».eq_pathDev_of_hasDerivAt`
- `Papers.«arxiv-2608.02861».pathDev_mem_unitaryGroup`,
  `Papers.«arxiv-2608.02861».norm_entry_of_mem_unitaryGroup`,
  `Papers.«arxiv-2608.02861».norm_trace_of_mem_unitaryGroup`,
  `Papers.«arxiv-2608.02861».norm_pathDev_trace_le`,
  `Papers.«arxiv-2608.02861».pathDev_mul`, `Papers.«arxiv-2608.02861».star_pathDev`
- `Papers.«arxiv-2608.02861».dysonTerm_pathDevGen_eq`,
  `Papers.«arxiv-2608.02861».hasSum_pathDev_signature`,
  `Papers.«arxiv-2608.02861».hasSum_pathDev_trace_signature`,
  `Papers.«arxiv-2608.02861».pathDev_comp`, `Papers.«arxiv-2608.02861».pathDev_add_const`,
  `Papers.«arxiv-2608.02861».pathDev_smoothConcat`
- `Papers.«arxiv-2608.02861».eq_of_linear_twoSimplex_volterra`,
  `Papers.«arxiv-2608.02861».eq_of_quadratic_twoSimplex_volterra`
-/

public section

open Filter Finset MeasureTheory Real
open scoped BigOperators ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2608_02861

/-! ### Unitary Matrix Path Development -/

section UnitaryDevelopment

variable {d N : ℕ}

/-- Instantaneous matrix generator $\sum_{\mu=1}^d i\,\dot{\gamma}^\mu(t)\,A_\mu$ of the
quantum path development along $\gamma : \mathbb{R} \to \mathbb{R}^d$. -/
noncomputable def pathDevGen (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ μ : Fin d, (Complex.I * (deriv γ t μ : ℂ)) • A μ

/-- Function-level unfolding of `pathDevGen`. -/
theorem pathDevGen_def (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) :
    pathDevGen A γ = fun t ↦ ∑ μ : Fin d, (Complex.I * (deriv γ t μ : ℂ)) • A μ := by
  unfold pathDevGen; rfl

/-- Pointwise evaluation of `pathDevGen`. -/
@[simp, grind =]
theorem pathDevGen_apply (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    pathDevGen A γ t = ∑ μ : Fin d, (Complex.I * (deriv γ t μ : ℂ)) • A μ := by
  unfold pathDevGen; rfl

/-- Continuity of the matrix generator $t \mapsto \sum_\mu i\,\dot{\gamma}^\mu(t)\,A_\mu$
for a $C^1$ path $\gamma$. -/
theorem continuous_pathDevGen (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) :
    Continuous (pathDevGen A γ) := by
  rw [pathDevGen_def]
  refine continuous_finsetSum _ fun μ _ ↦ ?_
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_coord_deriv hγ μ))).smul continuous_const

/-- Skew-Hermitian property $(p(t))^* = -p(t)$ of `pathDevGen` when each $A_\mu$ is Hermitian. -/
theorem star_pathDevGen {A : Fin d → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ μ, (A μ).IsHermitian) (γ : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    star (pathDevGen A γ t) = -pathDevGen A γ t := by
  simp only [pathDevGen_apply, star_sum, star_smul, star_mul', Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hAμ : star (A μ) = A μ := (hA μ).eq
  rw [hAμ, neg_mul, neg_smul]

/-- Matrix path development $U(\gamma; s, t)$ solving
$\mathrm{d}U = i\,U \sum_\mu A_\mu\,\mathrm{d}\gamma^\mu$ with $U(\gamma; s, s) = I_N$,
defined via the right-multiplicative Dyson series on $[s, t]$. -/
noncomputable def pathDev (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  TauCeti.dysonSeries (fun u ↦ pathDevGen A γ (s + u)) (t - s)

/-- Function-level unfolding of `pathDev`. -/
theorem pathDev_def (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) :
    pathDev A γ = fun s t ↦ TauCeti.dysonSeries (fun u ↦ pathDevGen A γ (s + u)) (t - s) := by
  unfold pathDev; rfl

/-- Pointwise evaluation of `pathDev` via `TauCeti.dysonSeries`. -/
@[grind =]
theorem pathDev_apply (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    pathDev A γ s t = TauCeti.dysonSeries (fun u ↦ pathDevGen A γ (s + u)) (t - s) := by
  unfold pathDev; rfl

/-- Initial condition $U(\gamma; s, s) = I_N$. -/
@[simp, grind =]
theorem pathDev_self (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    pathDev A γ s s = 1 := by
  simp [pathDev]

/-- Joint continuity of $(s, t) \mapsto U(\gamma; s, t)$ for a $C^1$ path $\gamma$. -/
theorem continuous_pathDev (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) :
    Continuous (Function.uncurry (pathDev A γ)) := by
  have hp : Continuous (Function.uncurry fun s u : ℝ ↦ pathDevGen A γ (s + u)) :=
    (continuous_pathDevGen A hγ).comp (continuous_fst.add continuous_snd)
  have hd := TauCeti.continuous_parametric_dysonSeries hp
  have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.1, q.2 - q.1)) :=
    continuous_fst.prodMk (continuous_snd.sub continuous_fst)
  exact hd.comp hmap

/-- Continuity of $t \mapsto U(\gamma; s, t)$ for a $C^1$ path $\gamma$. -/
theorem continuous_pathDev_right (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) (s : ℝ) :
    Continuous (fun t ↦ pathDev A γ s t) :=
  (continuous_pathDev A hγ).comp (continuous_const.prodMk continuous_id)

/-- Differential equation $\frac{\mathrm{d}}{\mathrm{d}t} U(\gamma; s, t) =
U(\gamma; s, t) \sum_\mu i\,\dot{\gamma}^\mu(t)\,A_\mu$ for a $C^1$ path $\gamma$. -/
theorem hasDerivAt_pathDev (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) (s t : ℝ) :
    HasDerivAt (fun r ↦ pathDev A γ s r) (pathDev A γ s t * pathDevGen A γ t) t := by
  have hp : Continuous (fun u ↦ pathDevGen A γ (s + u)) :=
    (continuous_pathDevGen A hγ).comp (continuous_const.add continuous_id)
  have hd := (TauCeti.hasDerivAt_dysonSeries hp (t - s)).scomp t
    ((hasDerivAt_id' t).sub_const s)
  simpa only [Function.comp_def, one_smul, add_sub_cancel, pathDev_apply] using! hd

/-- Uniqueness for the matrix development ODE: any differentiable matrix curve $U$ with
$U(s) = I_N$ and $U'(t) = U(t)\,\mathrm{pathDevGen}(A, \gamma, t)$ equals
`pathDev A γ s`. -/
theorem eq_pathDev_of_hasDerivAt {A : Fin d → Matrix (Fin N) (Fin N) ℂ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    {U : ℝ → Matrix (Fin N) (Fin N) ℂ} {s : ℝ} (hUs : U s = 1)
    (hU : ∀ t, HasDerivAt U (U t * pathDevGen A γ t) t) (t : ℝ) :
    U t = pathDev A γ s t :=
  congrFun (TauCeti.eq_of_hasDerivAt_mul (continuous_pathDevGen A hγ) hU
    (fun r ↦ hasDerivAt_pathDev A hγ s r) (t₀ := s) (by rw [hUs, pathDev_self])) t

/-- Unitarity of the path development: when $\gamma$ is $C^1$ and every $A_\mu$ is Hermitian,
$U(\gamma; s, t) \in \mathrm{U}(N, \mathbb{C})$. -/
theorem pathDev_mem_unitaryGroup {A : Fin d → Matrix (Fin N) (Fin N) ℂ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (hA : ∀ μ, (A μ).IsHermitian) (s t : ℝ) :
    pathDev A γ s t ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [pathDev_apply]
  exact TauCeti.dysonSeries_mem_unitary
    ((continuous_pathDevGen A hγ).comp (continuous_const.add continuous_id))
    (fun u ↦ star_pathDevGen hA γ (s + u)) (t - s)

/-- Entrywise bound $\|U_{ij}\| \le 1$ for any unitary matrix
$U \in \mathrm{U}(N, \mathbb{C})$. -/
theorem norm_entry_of_mem_unitaryGroup {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (i j : Fin N) :
    ‖U i j‖ ≤ 1 :=
  entry_norm_bound_of_unitary hU i j

/-- Uniform trace norm bound $\|\mathrm{tr}\,U\| \le N$ for any unitary matrix
$U \in \mathrm{U}(N, \mathbb{C})$. -/
theorem norm_trace_of_mem_unitaryGroup {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ‖U.trace‖ ≤ N := by
  calc ‖U.trace‖
      = ‖∑ i : Fin N, U i i‖ := rfl
    _ ≤ ∑ i : Fin N, ‖U i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ entry_norm_bound_of_unitary hU i i
    _ = N := by simp

/-- Uniform trace norm bound $\|\mathrm{tr}\,U(\gamma; s, t)\| \le N$ for the path development
of a $C^1$ path with Hermitian generators. -/
theorem norm_pathDev_trace_le {A : Fin d → Matrix (Fin N) (Fin N) ℂ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (hA : ∀ μ, (A μ).IsHermitian) (s t : ℝ) :
    ‖(pathDev A γ s t).trace‖ ≤ N :=
  norm_trace_of_mem_unitaryGroup (pathDev_mem_unitaryGroup hγ hA s t)

/-- Multiplicative Chen property $U(\gamma; s, u)\,U(\gamma; u, t) = U(\gamma; s, t)$ for
any $C^1$ path $\gamma$ and all $s, u, t \in \mathbb{R}$. -/
theorem pathDev_mul (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) (s u t : ℝ) :
    pathDev A γ s u * pathDev A γ u t = pathDev A γ s t := by
  have hd : ∀ r, HasDerivAt (fun r ↦ pathDev A γ s u * pathDev A γ u r)
      ((pathDev A γ s u * pathDev A γ u r) * pathDevGen A γ r) r := fun r ↦ by
    rw [mul_assoc]
    exact (hasDerivAt_pathDev A hγ u r).const_mul (pathDev A γ s u)
  exact congrFun (TauCeti.eq_of_hasDerivAt_mul (continuous_pathDevGen A hγ) hd
    (fun r ↦ hasDerivAt_pathDev A hγ s r) (t₀ := u) (by simp)) t

/-- Conjugate-transpose time-reversal $U(\gamma; s, t)^* = U(\gamma; t, s)$ for Hermitian
generators $A_\mu$ and a $C^1$ path $\gamma$. -/
theorem star_pathDev {A : Fin d → Matrix (Fin N) (Fin N) ℂ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (hA : ∀ μ, (A μ).IsHermitian) (s t : ℝ) :
    star (pathDev A γ s t) = pathDev A γ t s := by
  have h1 : star (pathDev A γ s t) * pathDev A γ s t = 1 :=
    Unitary.star_mul_self_of_mem (pathDev_mem_unitaryGroup hγ hA s t)
  have h2 : pathDev A γ s t * pathDev A γ t s = 1 := by
    simpa using pathDev_mul A hγ s t s
  calc star (pathDev A γ s t)
      = star (pathDev A γ s t) * (pathDev A γ s t * pathDev A γ t s) := by rw [h2, mul_one]
    _ = (star (pathDev A γ s t) * pathDev A γ s t) * pathDev A γ t s := (mul_assoc _ _ _).symm
    _ = pathDev A γ t s := by rw [h1, one_mul]

private lemma list_ofFn_snoc {α : Type*} {n : ℕ} (g : Fin n → α) (μ : α) :
    List.ofFn (Fin.snoc (α := fun _ ↦ α) g μ) = List.ofFn g ++ [μ] := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_ofFn]
  rw [List.length_ofFn] at hi₁
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi₁) with hlt | heq
  · have hlen : i < (List.ofFn g).length := by simpa using hlt
    rw [List.getElem_append_left hlen, List.getElem_ofFn]
    exact Fin.snoc_castSucc (α := fun _ ↦ α) μ g ⟨i, hlt⟩
  · have hlen : (List.ofFn g).length = n := List.length_ofFn
    simp only [heq, hlen, le_rfl, List.getElem_append_right, Nat.sub_self,
      List.getElem_cons_zero]
    exact Fin.snoc_last (α := fun _ ↦ α) μ g

private lemma real_smul_eq_coe_smul (x : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) :
    (x : ℂ) • M = x • M := by
  ext i j
  simp [Complex.real_smul]

/-- Identification of the $n$-th Dyson iterate of `pathDevGen` on $[s, t]$ with the sum over
words of length $n$ of $S^I_{s,t}(\gamma)\,(iA)_I$. -/
theorem dysonTerm_pathDevGen_eq (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) (n : ℕ) (s t : ℝ) :
    TauCeti.dysonTerm (fun u ↦ pathDevGen A γ (s + u)) n (t - s) =
      ∑ f : Fin n → Fin d,
        (pathSig γ s t (List.ofFn f) : ℂ) •
          ((List.ofFn f).map (fun μ ↦ Complex.I • A μ)).prod := by
  induction n generalizing t with
  | zero =>
    rw [TauCeti.dysonTerm_zero, Finset.univ_unique]
    simp
  | succ n ih =>
    rw [TauCeti.dysonTerm_succ]
    have hshift := (intervalIntegral.integral_comp_sub_right
      (fun r ↦ TauCeti.dysonTerm (fun u ↦ pathDevGen A γ (s + u)) n r *
        pathDevGen A γ (s + r)) s (a := s) (b := t)).symm
    rw [sub_self] at hshift
    rw [hshift]
    let B : Fin d → Matrix (Fin N) (Fin N) ℂ := fun μ ↦ Complex.I • A μ
    let M : (Fin n → Fin d) → Matrix (Fin N) (Fin N) ℂ :=
      fun g ↦ ((List.ofFn g).map B).prod
    have hcongr : ∀ r : ℝ,
        TauCeti.dysonTerm (fun u ↦ pathDevGen A γ (s + u)) n (r - s) *
          pathDevGen A γ (s + (r - s)) =
        ∑ g : Fin n → Fin d, ∑ μ : Fin d,
          (pathSig γ s r (List.ofFn g) * deriv γ r μ) • (M g * B μ) := fun r ↦ by
      rw [add_sub_cancel, ih r, pathDevGen_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have hterm : ((pathSig γ s r (List.ofFn g) : ℂ) • M g) *
          ((Complex.I * (deriv γ r μ : ℂ)) • A μ) =
          (((pathSig γ s r (List.ofFn g) * deriv γ r μ : ℝ) : ℂ) • (M g * B μ)) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, B, Complex.ofReal_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hterm, real_smul_eq_coe_smul]
    simp_rw [hcongr]
    let _ : TopologicalSpace (Matrix (Fin N) (Fin N) ℂ) :=
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    have hint_inner (g : Fin n → Fin d) (μ : Fin d) :
        IntervalIntegrable
          (fun r ↦ (pathSig γ s r (List.ofFn g) * deriv γ r μ) • (M g * B μ))
          volume s t :=
      (((continuous_pathSig hγ s (List.ofFn g)).mul
        (continuous_coord_deriv hγ μ)).smul continuous_const).intervalIntegrable s t
    have hint_outer (g : Fin n → Fin d) :
        IntervalIntegrable
          (fun r ↦ ∑ μ : Fin d, (pathSig γ s r (List.ofFn g) * deriv γ r μ) • (M g * B μ))
          volume s t :=
      (IntervalIntegrable.sum Finset.univ fun μ _ ↦ hint_inner g μ).congr fun r _ ↦ by simp
    rw [intervalIntegral.integral_finsetSum fun g _ ↦ hint_outer g]
    have hstep : (∑ g : Fin n → Fin d, ∫ r in s..t,
          ∑ μ : Fin d, (pathSig γ s r (List.ofFn g) * deriv γ r μ) • (M g * B μ)) =
        ∑ g : Fin n → Fin d, ∑ μ : Fin d,
          (pathSig γ s t (List.ofFn g ++ [μ]) : ℂ) • (M g * B μ) := by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum fun μ _ ↦ hint_inner g μ]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [intervalIntegral.integral_smul_const, ← pathSig_append_singleton,
        real_smul_eq_coe_smul]
    rw [hstep]
    let e : (Fin n → Fin d) × Fin d ≃ (Fin (n + 1) → Fin d) :=
      { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Fin d) p.1 p.2
        invFun := fun f ↦ (Fin.init f, f (Fin.last n))
        left_inv := fun ⟨g, μ⟩ ↦
          Prod.ext (Fin.init_snoc (α := fun _ ↦ Fin d) μ g)
            (Fin.snoc_last (α := fun _ ↦ Fin d) μ g)
        right_inv := fun f ↦ Fin.snoc_init_self f }
    rw [← Finset.sum_product', Finset.univ_product_univ]
    refine Fintype.sum_equiv e _ _ fun ⟨g, μ⟩ ↦ ?_
    dsimp [e]
    rw [list_ofFn_snoc, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]

end UnitaryDevelopment

/-! ### Signature Expansion and Concatenation Properties -/

section SignatureExpansion

variable {d N : ℕ}

/-- **Signature expansion of the unitary path development**: for any $C^1$ path $\gamma$,
$U(\gamma; s, t) = \sum_{n=0}^\infty \sum_{|I|=n} S^I_{s,t}(\gamma)\,(iA)_I$. -/
theorem hasSum_pathDev_signature (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) (s t : ℝ) :
    HasSum (fun n : ℕ ↦ ∑ f : Fin n → Fin d,
        (pathSig γ s t (List.ofFn f) : ℂ) •
          ((List.ofFn f).map (fun μ ↦ Complex.I • A μ)).prod)
      (pathDev A γ s t) := by
  have hp : Continuous (fun u ↦ pathDevGen A γ (s + u)) :=
    (continuous_pathDevGen A hγ).comp (continuous_const.add continuous_id)
  have hsum := TauCeti.hasSum_dysonSeries hp (t - s)
  simpa only [dysonTerm_pathDevGen_eq A hγ _ s t, pathDev_apply] using! hsum

/-- Trace of the signature expansion: for any $C^1$ path $\gamma$,
$\mathrm{tr}\,U(\gamma; s, t) = \sum_{n=0}^\infty \sum_{|I|=n} S^I_{s,t}(\gamma)\,
\mathrm{tr}\,(iA)_I$. -/
theorem hasSum_pathDev_trace_signature (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) (s t : ℝ) :
    HasSum (fun n : ℕ ↦ ∑ f : Fin n → Fin d,
        (pathSig γ s t (List.ofFn f) : ℂ) *
          (((List.ofFn f).map (fun μ ↦ Complex.I • A μ)).prod).trace)
      ((pathDev A γ s t).trace) := by
  let trHom : Matrix (Fin N) (Fin N) ℂ →+ ℂ := (Matrix.traceLinearMap (Fin N) ℂ ℂ).toAddMonoidHom
  have hcont : Continuous trHom := continuous_id.matrix_trace
  have hsum := (hasSum_pathDev_signature A hγ s t).map trHom hcont
  refine hsum.congr_fun fun n ↦ ?_
  simp [trHom, map_sum]

/-- Smooth reparametrization invariance of the path development:
$U(\gamma \circ \tau; s, t) = U(\gamma; \tau(s), \tau(t))$ for $C^1$ $\gamma$ and $\tau$. -/
theorem pathDev_comp (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 1 τ) (s t : ℝ) :
    pathDev A (γ ∘ τ) s t = pathDev A γ (τ s) (τ t) := by
  have h1 := hasSum_pathDev_signature A (hγ.comp hτ) s t
  simp_rw [pathSig_comp hγ hτ] at h1
  exact h1.unique (hasSum_pathDev_signature A hγ (τ s) (τ t))

/-- Translation invariance $U(\gamma + v; s, t) = U(\gamma; s, t)$ for a $C^1$ path $\gamma$. -/
theorem pathDev_add_const (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (v : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    pathDev A (fun u ↦ γ u + v) s t = pathDev A γ s t := by
  have hγv : ContDiff ℝ 1 (fun u ↦ γ u + v) := hγ.add contDiff_const
  have h1 := hasSum_pathDev_signature A hγv s t
  simp_rw [pathSig_add_const hγ v] at h1
  exact h1.unique (hasSum_pathDev_signature A hγ s t)

private lemma pathDev_congr_Icc (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    {s t : ℝ} (hst : s ≤ t) (heq : ∀ u ∈ Set.Icc s t, γ₁ u = γ₂ u) :
    pathDev A γ₁ s t = pathDev A γ₂ s t := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  have hderiv_Ioo : ∀ u ∈ Set.Ioo s t, deriv γ₁ u = deriv γ₂ u := fun u hu ↦ by
    have hnhds : γ₁ =ᶠ[𝓝 u] γ₂ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv ↦
        heq v (Set.Ioo_subset_Icc_self hv)
    exact hnhds.deriv_eq
  have hderiv_Icc : ∀ u ∈ Set.Icc s t, deriv γ₁ u = deriv γ₂ u := by
    have hcl : closure (Set.Ioo s t) = Set.Icc s t := closure_Ioo hlt.ne
    rw [← hcl]
    exact Set.EqOn.closure hderiv_Ioo (hγ₁.continuous_deriv le_rfl)
      (hγ₂.continuous_deriv le_rfl)
  have hgen : ∀ u ∈ Set.Icc 0 (t - s),
      pathDevGen A γ₁ (s + u) = pathDevGen A γ₂ (s + u) := fun u hu ↦ by
    have hmem : s + u ∈ Set.Icc s t := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp only [pathDevGen_apply, hderiv_Icc (s + u) hmem]
  have hterm : ∀ n : ℕ, ∀ r ∈ Set.Icc 0 (t - s),
      TauCeti.dysonTerm (fun u ↦ pathDevGen A γ₁ (s + u)) n r =
        TauCeti.dysonTerm (fun u ↦ pathDevGen A γ₂ (s + u)) n r := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro r hr
      rw [TauCeti.dysonTerm_succ, TauCeti.dysonTerm_succ]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hr.1] at hu
      have hu_mem : u ∈ Set.Icc 0 (t - s) := ⟨hu.1, hu.2.trans hr.2⟩
      rw [ih u hu_mem, hgen u hu_mem]
  have hp₁ : Continuous (fun u ↦ pathDevGen A γ₁ (s + u)) :=
    (continuous_pathDevGen A hγ₁).comp (continuous_const.add continuous_id)
  have hp₂ : Continuous (fun u ↦ pathDevGen A γ₂ (s + u)) :=
    (continuous_pathDevGen A hγ₂).comp (continuous_const.add continuous_id)
  have hs1 := TauCeti.hasSum_dysonSeries hp₁ (t - s)
  have hs2 := TauCeti.hasSum_dysonSeries hp₂ (t - s)
  have hsub : t - s ∈ Set.Icc 0 (t - s) := ⟨sub_nonneg.mpr hst, le_rfl⟩
  rw [pathDev_apply, pathDev_apply]
  exact (hs1.congr_fun fun n ↦ (hterm n (t - s) hsub).symm).unique hs2

/-- Multiplicativity of the unitary path development under smooth path concatenation:
$U(\gamma_1|_{[a_1,b_1]} * \gamma_2|_{[a_2,b_2]}; 0, 1) =
U(\gamma_1; a_1, b_1)\,U(\gamma_2; a_2, b_2)$. -/
theorem pathDev_smoothConcat (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (a₁ b₁ a₂ b₂ : ℝ) :
    pathDev A (smoothConcat γ₁ a₁ b₁ γ₂ a₂ b₂) 0 1 =
      pathDev A γ₁ a₁ b₁ * pathDev A γ₂ a₂ b₂ := by
  have hc := contDiff_one_smoothConcat hγ₁ hγ₂ a₁ b₁ a₂ b₂
  rw [← pathDev_mul A hc 0 (1 / 2) 1]
  let τ₁ : ℝ → ℝ := fun t ↦ a₁ + (b₁ - a₁) * smoothStep (2 * t)
  let τ₂ : ℝ → ℝ := fun t ↦ a₂ + (b₂ - a₂) * smoothStep (2 * t - 1)
  have hτ₁ : ContDiff ℝ 1 τ₁ :=
    contDiff_const.add (contDiff_const.mul
      ((contDiff_smoothStep.of_le (by simp)).comp (contDiff_const.mul contDiff_id)))
  have hτ₂ : ContDiff ℝ 1 τ₂ :=
    contDiff_const.add (contDiff_const.mul
      ((contDiff_smoothStep.of_le (by simp)).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hleft : pathDev A (smoothConcat γ₁ a₁ b₁ γ₂ a₂ b₂) 0 (1 / 2) = pathDev A γ₁ a₁ b₁ := by
    have hcongr : pathDev A (smoothConcat γ₁ a₁ b₁ γ₂ a₂ b₂) 0 (1 / 2) =
        pathDev A (fun t ↦ (γ₁ ∘ τ₁) t + (-γ₁ a₁)) 0 (1 / 2) := by
      refine pathDev_congr_Icc A hc ((hγ₁.comp hτ₁).add contDiff_const) (by norm_num)
        fun t ht ↦ ?_
      have hstep : smoothStep (2 * t - 1) = 0 := smoothStep_of_nonpos (by linarith [ht.2])
      change (γ₁ (τ₁ t) - γ₁ a₁) + (γ₂ (a₂ + (b₂ - a₂) * smoothStep (2 * t - 1)) - γ₂ a₂) =
        γ₁ (τ₁ t) + -γ₁ a₁
      rw [hstep]
      simp only [mul_zero, add_zero, sub_self, sub_eq_add_neg]
    rw [hcongr, pathDev_add_const A (hγ₁.comp hτ₁), pathDev_comp A hγ₁ hτ₁]
    have h0 : τ₁ 0 = a₁ := by simp [τ₁]
    have hhalf : τ₁ (1 / 2) = b₁ := by simp [τ₁]
    rw [h0, hhalf]
  have hright : pathDev A (smoothConcat γ₁ a₁ b₁ γ₂ a₂ b₂) (1 / 2) 1 = pathDev A γ₂ a₂ b₂ := by
    have hcongr : pathDev A (smoothConcat γ₁ a₁ b₁ γ₂ a₂ b₂) (1 / 2) 1 =
        pathDev A (fun t ↦ (γ₂ ∘ τ₂) t + (γ₁ b₁ - γ₁ a₁ - γ₂ a₂)) (1 / 2) 1 := by
      refine pathDev_congr_Icc A hc ((hγ₂.comp hτ₂).add contDiff_const) (by norm_num)
        fun t ht ↦ ?_
      have hstep : smoothStep (2 * t) = 1 := smoothStep_of_one_le (by linarith [ht.1])
      change (γ₁ (a₁ + (b₁ - a₁) * smoothStep (2 * t)) - γ₁ a₁) + (γ₂ (τ₂ t) - γ₂ a₂) =
        γ₂ (τ₂ t) + (γ₁ b₁ - γ₁ a₁ - γ₂ a₂)
      rw [hstep]
      simp only [mul_one, add_sub_cancel]
      abel
    rw [hcongr, pathDev_add_const A (hγ₂.comp hτ₂), pathDev_comp A hγ₂ hτ₂]
    have hhalf : τ₂ (1 / 2) = a₂ := by simp [τ₂]
    have h1 : τ₂ 1 = b₂ := by
      dsimp [τ₂]
      rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, smoothStep_of_one_le le_rfl]
      ring
    rw [hhalf, h1]
  rw [hleft, hright]

end SignatureExpansion

/-! ### Path-Space Two-Simplex Volterra Integral Equation Uniqueness -/

section VolterraUniqueness

private lemma integral_sub_left_pow (m : ℕ) (s r : ℝ) :
    (∫ u in s..r, (u - s) ^ m) = (r - s) ^ (m + 1) / (m + 1 : ℝ) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun x ↦ (x - s) ^ (m + 1) / (m + 1 : ℝ))
      ((u - s) ^ m) u := fun u ↦ by
    have h1 := (((hasDerivAt_id' u).sub_const s).fun_pow (m + 1)).div_const (m + 1 : ℝ)
    refine h1.congr_deriv ?_
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hc : Continuous (fun u : ℝ ↦ (u - s) ^ m) := (continuous_id.sub continuous_const).pow m
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u) (hc.intervalIntegrable s r)]
  simp

private lemma integral_sub_right_pow (m : ℕ) (s r : ℝ) :
    (∫ u in s..r, (r - u) ^ m) = (r - s) ^ (m + 1) / (m + 1 : ℝ) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun x ↦ -((r - x) ^ (m + 1) / (m + 1 : ℝ)))
      ((r - u) ^ m) u := fun u ↦ by
    have hsub : HasDerivAt (fun x ↦ r - x) (-1) u := (hasDerivAt_id' u).const_sub r
    have h1 := ((hsub.fun_pow (m + 1)).div_const (m + 1 : ℝ)).neg
    refine h1.congr_deriv ?_
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hc : Continuous (fun u : ℝ ↦ (r - u) ^ m) := (continuous_const.sub continuous_id).pow m
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u) (hc.intervalIntegrable s r)]
  simp

private lemma eq_zero_of_twoSimplex_volterra_bound {a b : ℝ} {d : ℝ → ℝ → ℝ}
    (hd_cont : Continuous (Function.uncurry d)) (hd_nonneg : ∀ s t, 0 ≤ d s t)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      d s t ≤ B * ∫ r in s..t, ∫ u in s..r, (d u r + d s u))
    {s₀ t₀ : ℝ} (has₀ : a ≤ s₀) (hst₀ : s₀ ≤ t₀) (htb₀ : t₀ ≤ b) :
    d s₀ t₀ = 0 := by
  let S : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_nonempty : S.Nonempty :=
    ⟨(s₀, t₀), ⟨has₀, hst₀.trans htb₀⟩, ⟨has₀.trans hst₀, htb₀⟩⟩
  obtain ⟨p_max, hp_mem, hp_max⟩ :=
    hS_compact.exists_isMaxOn hS_nonempty hd_cont.continuousOn
  let M : ℝ := d p_max.1 p_max.2
  have hM_nonneg : 0 ≤ M := hd_nonneg p_max.1 p_max.2
  have hd_le_M : ∀ s t, a ≤ s → s ≤ t → t ≤ b → d s t ≤ M := fun s t has hst htb ↦
    isMaxOn_iff.mp hp_max (s, t) ⟨⟨has, hst.trans htb⟩, ⟨has.trans hst, htb⟩⟩
  have hind : ∀ (k : ℕ) (s t : ℝ), a ≤ s → s ≤ t → t ≤ b →
      d s t ≤ M * (2 * B) ^ k * (t - s) ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro s t has hst htb
      simpa using hd_le_M s t has hst htb
    | succ k ih =>
      intro s t has hst htb
      let Ck : ℝ := M * (2 * B) ^ k / ((2 * k).factorial : ℝ)
      have hCk : 0 ≤ Ck := by positivity
      have hinner_cont : ∀ r : ℝ, Continuous (fun u ↦ d u r + d s u) := fun r ↦
        (hd_cont.comp (continuous_id.prodMk continuous_const)).add
          (hd_cont.comp (continuous_const.prodMk continuous_id))
      have houter_cont : Continuous (fun r ↦ ∫ u in s..r, (d u r + d s u)) := by
        let g : ℝ → ℝ → ℝ := fun r u ↦ d u r + d s u
        have hg : Continuous (Function.uncurry g) :=
          (hd_cont.comp (continuous_snd.prodMk continuous_fst)).add
            (hd_cont.comp (continuous_const.prodMk continuous_snd))
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg
          continuous_id
      have hinner_le : ∀ r ∈ Set.Icc s t,
          (∫ u in s..r, (d u r + d s u)) ≤
            2 * Ck * ((r - s) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) := by
        intro r hr
        have hmaj_cont : Continuous (fun u : ℝ ↦
            Ck * (r - u) ^ (2 * k) + Ck * (u - s) ^ (2 * k)) :=
          (continuous_const.mul ((continuous_const.sub continuous_id).pow _)).add
            (continuous_const.mul ((continuous_id.sub continuous_const).pow _))
        have hpt : ∀ u ∈ Set.Icc s r,
            d u r + d s u ≤ Ck * (r - u) ^ (2 * k) + Ck * (u - s) ^ (2 * k) := by
          intro u hu
          have h1 := ih u r (has.trans hu.1) hu.2 (hr.2.trans htb)
          have h2 := ih s u has hu.1 (hu.2.trans (hr.2.trans htb))
          dsimp [Ck]
          linarith [show M * (2 * B) ^ k / ((2 * k).factorial : ℝ) * (r - u) ^ (2 * k) =
              M * (2 * B) ^ k * (r - u) ^ (2 * k) / ((2 * k).factorial : ℝ) by ring,
            show M * (2 * B) ^ k / ((2 * k).factorial : ℝ) * (u - s) ^ (2 * k) =
              M * (2 * B) ^ k * (u - s) ^ (2 * k) / ((2 * k).factorial : ℝ) by ring]
        have hint_le := intervalIntegral.integral_mono_on (μ := volume) hr.1
          ((hinner_cont r).intervalIntegrable s r) (hmaj_cont.intervalIntegrable s r) hpt
        have hrhs : (∫ u in s..r, (Ck * (r - u) ^ (2 * k) + Ck * (u - s) ^ (2 * k))) =
            2 * Ck * ((r - s) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) := by
          have hc1 : IntervalIntegrable (fun u ↦ Ck * (r - u) ^ (2 * k)) volume s r :=
            ((continuous_const.mul
              ((continuous_const.sub (continuous_id (X := ℝ))).pow _))).intervalIntegrable s r
          have hc2 : IntervalIntegrable (fun u ↦ Ck * (u - s) ^ (2 * k)) volume s r :=
            ((continuous_const.mul
              (((continuous_id (X := ℝ)).sub continuous_const).pow _))).intervalIntegrable s r
          rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, integral_sub_right_pow, integral_sub_left_pow]
          push_cast
          ring
        exact hint_le.trans_eq hrhs
      have houter_maj_cont : Continuous (fun r : ℝ ↦
          (2 * Ck / (2 * k + 1 : ℝ)) * (r - s) ^ (2 * k + 1)) :=
        continuous_const.mul ((continuous_id.sub continuous_const).pow _)
      have houter_le := intervalIntegral.integral_mono_on (μ := volume) hst
        (houter_cont.intervalIntegrable s t) (houter_maj_cont.intervalIntegrable s t)
        fun r hr ↦ (hinner_le r hr).trans_eq (by ring)
      rw [intervalIntegral.integral_const_mul, integral_sub_left_pow] at houter_le
      have hmul := mul_le_mul_of_nonneg_left houter_le hB
      refine (hbound s t has hst htb).trans (hmul.trans_eq ?_)
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, Nat.factorial_succ, Nat.factorial_succ]
      dsimp [Ck]
      push_cast
      have hfac : ((2 * k).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
      have hk1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have hk2 : (2 * (k : ℝ) + 1 + 1) ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
      ring
  let R : ℝ := 2 * B * (t₀ - s₀) ^ 2
  have hR_nonneg : 0 ≤ R := by positivity
  have hdom : ∀ k : ℕ, d s₀ t₀ ≤ M * (R ^ k / (k.factorial : ℝ)) := fun k ↦ by
    have hk := hind k s₀ t₀ has₀ hst₀ htb₀
    have hpow : (2 * B) ^ k * (t₀ - s₀) ^ (2 * k) = R ^ k := by
      dsimp [R]
      rw [pow_mul, ← mul_pow]
    have hfac_le : (k.factorial : ℝ) ≤ ((2 * k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : k ≤ 2 * k)
    have hdiv : R ^ k / ((2 * k).factorial : ℝ) ≤ R ^ k / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_left (pow_nonneg hR_nonneg k)
        (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac_le
    calc d s₀ t₀
        ≤ M * (2 * B) ^ k * (t₀ - s₀) ^ (2 * k) / ((2 * k).factorial : ℝ) := hk
      _ = M * (R ^ k / ((2 * k).factorial : ℝ)) := by rw [← hpow]; ring
      _ ≤ M * (R ^ k / (k.factorial : ℝ)) := mul_le_mul_of_nonneg_left hdiv hM_nonneg
  have htend : Tendsto (fun k : ℕ ↦ M * (R ^ k / (k.factorial : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.summable_pow_div_factorial R).tendsto_atTop_zero.const_mul M
  exact le_antisymm (ge_of_tendsto' htend hdom) (hd_nonneg s₀ t₀)

private lemma continuous_norm_bound_on_square {a b : ℝ} (hab : a ≤ b)
    {G : ℝ → ℝ → ℂ} (hG : Continuous (Function.uncurry G)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ‖G x y‖ ≤ C := by
  let S : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_nonempty : S.Nonempty := ⟨(a, a), ⟨le_rfl, hab⟩, ⟨le_rfl, hab⟩⟩
  obtain ⟨p, hp_mem, hp_max⟩ :=
    hS_compact.exists_isMaxOn hS_nonempty hG.norm.continuousOn
  exact ⟨‖G p.1 p.2‖, norm_nonneg _, fun x hx y hy ↦ isMaxOn_iff.mp hp_max (x, y) ⟨hx, hy⟩⟩

/-- **Linear two-simplex Volterra integral equation uniqueness**: if two continuous kernels
$F_1, F_2 : \mathbb{R} \to \mathbb{R} \to \mathbb{C}$ both solve the linear Volterra equation
$F(s, t) = -\int_s^t \int_s^r (W_0(s, u)\,F(u, r) + F(s, u)\,W_0(u, r))\,K(u, r)\,\mathrm{d}u\,
\mathrm{d}r + \mathrm{src}(s, t)$ for all $a \le s \le t \le b$, then $F_1(s, t) = F_2(s, t)$
for all $a \le s \le t \le b$. -/
theorem eq_of_linear_twoSimplex_volterra {a b : ℝ} {K W₀ src F₁ F₂ : ℝ → ℝ → ℂ}
    (hK : Continuous (Function.uncurry K))
    (hW₀ : Continuous (Function.uncurry W₀))
    (hF₁_cont : Continuous (Function.uncurry F₁))
    (hF₂_cont : Continuous (Function.uncurry F₂))
    (hF₁ : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      F₁ s t = -(∫ r in s..t, ∫ u in s..r,
        (W₀ s u * F₁ u r + F₁ s u * W₀ u r) * K u r) + src s t)
    (hF₂ : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      F₂ s t = -(∫ r in s..t, ∫ u in s..r,
        (W₀ s u * F₂ u r + F₂ s u * W₀ u r) * K u r) + src s t)
    (s t : ℝ) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    F₁ s t = F₂ s t := by
  have hab : a ≤ b := has.trans (hst.trans htb)
  obtain ⟨CW, hCW, hW_le⟩ := continuous_norm_bound_on_square hab hW₀
  obtain ⟨CK, hCK, hK_le⟩ := continuous_norm_bound_on_square hab hK
  let D : ℝ → ℝ → ℂ := fun x y ↦ F₁ x y - F₂ x y
  let d : ℝ → ℝ → ℝ := fun x y ↦ ‖D x y‖
  have hD_cont : Continuous (Function.uncurry D) := hF₁_cont.sub hF₂_cont
  have hd_cont : Continuous (Function.uncurry d) := hD_cont.norm
  have hbound : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      d x y ≤ (CW * CK) * ∫ r in x..y, ∫ u in x..r, (d u r + d x u) := by
    intro x y hax hxy hyb
    let G₁ : ℝ → ℝ → ℂ := fun r u ↦ (W₀ x u * F₁ u r + F₁ x u * W₀ u r) * K u r
    let G₂ : ℝ → ℝ → ℂ := fun r u ↦ (W₀ x u * F₂ u r + F₂ x u * W₀ u r) * K u r
    let GD : ℝ → ℝ → ℂ := fun r u ↦ (W₀ x u * D u r + D x u * W₀ u r) * K u r
    have hG₁_cont : Continuous (Function.uncurry G₁) :=
      (((hW₀.comp (continuous_const.prodMk continuous_snd)).mul
          (hF₁_cont.comp (continuous_snd.prodMk continuous_fst))).add
        ((hF₁_cont.comp (continuous_const.prodMk continuous_snd)).mul
          (hW₀.comp (continuous_snd.prodMk continuous_fst)))).mul
        (hK.comp (continuous_snd.prodMk continuous_fst))
    have hG₂_cont : Continuous (Function.uncurry G₂) :=
      (((hW₀.comp (continuous_const.prodMk continuous_snd)).mul
          (hF₂_cont.comp (continuous_snd.prodMk continuous_fst))).add
        ((hF₂_cont.comp (continuous_const.prodMk continuous_snd)).mul
          (hW₀.comp (continuous_snd.prodMk continuous_fst)))).mul
        (hK.comp (continuous_snd.prodMk continuous_fst))
    have hGD_cont : Continuous (Function.uncurry GD) :=
      (((hW₀.comp (continuous_const.prodMk continuous_snd)).mul
          (hD_cont.comp (continuous_snd.prodMk continuous_fst))).add
        ((hD_cont.comp (continuous_const.prodMk continuous_snd)).mul
          (hW₀.comp (continuous_snd.prodMk continuous_fst)))).mul
        (hK.comp (continuous_snd.prodMk continuous_fst))
    have hI₁_cont : Continuous (fun r ↦ ∫ u in x..r, G₁ r u) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG₁_cont continuous_id
    have hI₂_cont : Continuous (fun r ↦ ∫ u in x..r, G₂ r u) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG₂_cont continuous_id
    have hID_cont : Continuous (fun r ↦ ∫ u in x..r, ‖GD r u‖) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        hGD_cont.norm continuous_id
    have hD_eq : D x y = -(∫ r in x..y, ∫ u in x..r, GD r u) := by
      dsimp only [D]
      rw [hF₁ x y hax hxy hyb, hF₂ x y hax hxy hyb]
      have hsub_eq : (-(∫ r in x..y, ∫ u in x..r, G₁ r u) + src x y) -
          (-(∫ r in x..y, ∫ u in x..r, G₂ r u) + src x y) =
          -((∫ r in x..y, ∫ u in x..r, G₁ r u) - ∫ r in x..y, ∫ u in x..r, G₂ r u) := by ring
      rw [hsub_eq, ← intervalIntegral.integral_sub (hI₁_cont.intervalIntegrable x y)
        (hI₂_cont.intervalIntegrable x y)]
      congr 1
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have hr₁ : IntervalIntegrable (G₁ r) volume x r :=
        (hG₁_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable x r
      have hr₂ : IntervalIntegrable (G₂ r) volume x r :=
        (hG₂_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable x r
      rw [← intervalIntegral.integral_sub hr₁ hr₂]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [G₁, G₂, GD, D]
      ring
    have hd_norm : d x y ≤ ∫ r in x..y, ∫ u in x..r, ‖GD r u‖ := by
      dsimp only [d]
      rw [hD_eq, norm_neg]
      refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans ?_
      have hIn_cont : Continuous (fun r ↦ ‖∫ u in x..r, GD r u‖) :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          hGD_cont continuous_id).norm
      exact intervalIntegral.integral_mono_on hxy (hIn_cont.intervalIntegrable x y)
        (hID_cont.intervalIntegrable x y) fun r hr ↦
          intervalIntegral.norm_integral_le_integral_norm hr.1
    have hIm_cont : Continuous (fun r ↦ ∫ u in x..r, (CW * CK) * (d u r + d x u)) := by
      let gm : ℝ → ℝ → ℝ := fun r u ↦ (CW * CK) * (d u r + d x u)
      have hgm : Continuous (Function.uncurry gm) :=
        continuous_const.mul ((hd_cont.comp (continuous_snd.prodMk continuous_fst)).add
          (hd_cont.comp (continuous_const.prodMk continuous_snd)))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        hgm continuous_id
    have hstep := intervalIntegral.integral_mono_on (μ := volume) hxy
      (hID_cont.intervalIntegrable x y) (hIm_cont.intervalIntegrable x y) fun r hr ↦ by
        have hc1 : IntervalIntegrable (fun u ↦ ‖GD r u‖) volume x r :=
          (hGD_cont.norm.comp
            (continuous_const.prodMk (continuous_id (X := ℝ)))).intervalIntegrable x r
        have hc2_cont : Continuous (fun u : ℝ ↦ (CW * CK) * (d u r + d x u)) :=
          continuous_const.mul ((hd_cont.comp (continuous_id.prodMk continuous_const)).add
            (hd_cont.comp (continuous_const.prodMk continuous_id)))
        have hc2 : IntervalIntegrable (fun u ↦ (CW * CK) * (d u r + d x u)) volume x r :=
          hc2_cont.intervalIntegrable x r
        refine intervalIntegral.integral_mono_on hr.1 hc1 hc2 fun u hu ↦ ?_
        have hx_mem : x ∈ Set.Icc a b := ⟨hax, hxy.trans hyb⟩
        have hu_mem : u ∈ Set.Icc a b := ⟨hax.trans hu.1, (hu.2.trans hr.2).trans hyb⟩
        have hr_mem : r ∈ Set.Icc a b := ⟨(hax.trans hu.1).trans hu.2, hr.2.trans hyb⟩
        dsimp only [GD, d]
        calc ‖(W₀ x u * D u r + D x u * W₀ u r) * K u r‖
            = ‖W₀ x u * D u r + D x u * W₀ u r‖ * ‖K u r‖ := norm_mul _ _
          _ ≤ (‖W₀ x u * D u r‖ + ‖D x u * W₀ u r‖) * ‖K u r‖ :=
              mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
          _ = (‖W₀ x u‖ * ‖D u r‖ + ‖D x u‖ * ‖W₀ u r‖) * ‖K u r‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ (CW * ‖D u r‖ + ‖D x u‖ * CW) * CK := by
              have hnonneg : 0 ≤ CW * ‖D u r‖ + ‖D x u‖ * CW :=
                (mul_nonneg hCW (add_nonneg (norm_nonneg (D u r)) (norm_nonneg (D x u)))).trans_eq
                  (by ring)
              refine mul_le_mul ?_ (hK_le u hu_mem r hr_mem) (norm_nonneg _) hnonneg
              exact add_le_add
                (mul_le_mul_of_nonneg_right (hW_le x hx_mem u hu_mem) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (hW_le u hu_mem r hr_mem) (norm_nonneg _))
          _ = (CW * CK) * (‖D u r‖ + ‖D x u‖) := by ring
    refine hd_norm.trans (hstep.trans_eq ?_)
    simp_rw [intervalIntegral.integral_const_mul]
  have hzero := eq_zero_of_twoSimplex_volterra_bound hd_cont (fun x y ↦ norm_nonneg _)
    (mul_nonneg hCW hCK) hbound has hst htb
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- **Quadratic two-simplex Volterra integral equation uniqueness**: if two continuous kernels
$F_1, F_2 : \mathbb{R} \to \mathbb{R} \to \mathbb{C}$ both solve the planar path development
equation $F(s, t) = 1 - \int_s^t \int_s^r F(s, u)\,F(u, r)\,K(u, r)\,\mathrm{d}u\,\mathrm{d}r$
for all $a \le s \le t \le b$, then $F_1(s, t) = F_2(s, t)$ for all $a \le s \le t \le b$. -/
theorem eq_of_quadratic_twoSimplex_volterra {a b : ℝ} {K F₁ F₂ : ℝ → ℝ → ℂ}
    (hK : Continuous (Function.uncurry K))
    (hF₁_cont : Continuous (Function.uncurry F₁))
    (hF₂_cont : Continuous (Function.uncurry F₂))
    (hF₁ : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      F₁ s t = 1 - ∫ r in s..t, ∫ u in s..r, F₁ s u * F₁ u r * K u r)
    (hF₂ : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      F₂ s t = 1 - ∫ r in s..t, ∫ u in s..r, F₂ s u * F₂ u r * K u r)
    (s t : ℝ) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    F₁ s t = F₂ s t := by
  have hab : a ≤ b := has.trans (hst.trans htb)
  obtain ⟨CF₁, hCF₁, hF₁_le⟩ := continuous_norm_bound_on_square hab hF₁_cont
  obtain ⟨CF₂, hCF₂, hF₂_le⟩ := continuous_norm_bound_on_square hab hF₂_cont
  obtain ⟨CK, hCK, hK_le⟩ := continuous_norm_bound_on_square hab hK
  let CF : ℝ := max CF₁ CF₂
  have hCF : 0 ≤ CF := le_trans hCF₁ (le_max_left CF₁ CF₂)
  let D : ℝ → ℝ → ℂ := fun x y ↦ F₁ x y - F₂ x y
  let d : ℝ → ℝ → ℝ := fun x y ↦ ‖D x y‖
  have hD_cont : Continuous (Function.uncurry D) := hF₁_cont.sub hF₂_cont
  have hd_cont : Continuous (Function.uncurry d) := hD_cont.norm
  have hbound : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      d x y ≤ (CF * CK) * ∫ r in x..y, ∫ u in x..r, (d u r + d x u) := by
    intro x y hax hxy hyb
    let G₁ : ℝ → ℝ → ℂ := fun r u ↦ F₁ x u * F₁ u r * K u r
    let G₂ : ℝ → ℝ → ℂ := fun r u ↦ F₂ x u * F₂ u r * K u r
    let GD : ℝ → ℝ → ℂ := fun r u ↦ (F₁ x u * D u r + D x u * F₂ u r) * K u r
    have hG₁_cont : Continuous (Function.uncurry G₁) :=
      ((hF₁_cont.comp (continuous_const.prodMk continuous_snd)).mul
        (hF₁_cont.comp (continuous_snd.prodMk continuous_fst))).mul
        (hK.comp (continuous_snd.prodMk continuous_fst))
    have hG₂_cont : Continuous (Function.uncurry G₂) :=
      ((hF₂_cont.comp (continuous_const.prodMk continuous_snd)).mul
        (hF₂_cont.comp (continuous_snd.prodMk continuous_fst))).mul
        (hK.comp (continuous_snd.prodMk continuous_fst))
    have hGD_cont : Continuous (Function.uncurry GD) :=
      (((hF₁_cont.comp (continuous_const.prodMk continuous_snd)).mul
          (hD_cont.comp (continuous_snd.prodMk continuous_fst))).add
        ((hD_cont.comp (continuous_const.prodMk continuous_snd)).mul
          (hF₂_cont.comp (continuous_snd.prodMk continuous_fst)))).mul
        (hK.comp (continuous_snd.prodMk continuous_fst))
    have hI₁_cont : Continuous (fun r ↦ ∫ u in x..r, G₁ r u) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG₁_cont continuous_id
    have hI₂_cont : Continuous (fun r ↦ ∫ u in x..r, G₂ r u) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG₂_cont continuous_id
    have hID_cont : Continuous (fun r ↦ ∫ u in x..r, ‖GD r u‖) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        hGD_cont.norm continuous_id
    have hD_eq : D x y = -(∫ r in x..y, ∫ u in x..r, GD r u) := by
      dsimp only [D]
      rw [hF₁ x y hax hxy hyb, hF₂ x y hax hxy hyb]
      have hsub_eq : (1 - ∫ r in x..y, ∫ u in x..r, G₁ r u) -
          (1 - ∫ r in x..y, ∫ u in x..r, G₂ r u) =
          -((∫ r in x..y, ∫ u in x..r, G₁ r u) - ∫ r in x..y, ∫ u in x..r, G₂ r u) := by ring
      rw [hsub_eq, ← intervalIntegral.integral_sub (hI₁_cont.intervalIntegrable x y)
        (hI₂_cont.intervalIntegrable x y)]
      congr 1
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have hr₁ : IntervalIntegrable (G₁ r) volume x r :=
        (hG₁_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable x r
      have hr₂ : IntervalIntegrable (G₂ r) volume x r :=
        (hG₂_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable x r
      rw [← intervalIntegral.integral_sub hr₁ hr₂]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [G₁, G₂, GD, D]
      ring
    have hd_norm : d x y ≤ ∫ r in x..y, ∫ u in x..r, ‖GD r u‖ := by
      dsimp only [d]
      rw [hD_eq, norm_neg]
      refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans ?_
      have hIn_cont : Continuous (fun r ↦ ‖∫ u in x..r, GD r u‖) :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          hGD_cont continuous_id).norm
      exact intervalIntegral.integral_mono_on hxy (hIn_cont.intervalIntegrable x y)
        (hID_cont.intervalIntegrable x y) fun r hr ↦
          intervalIntegral.norm_integral_le_integral_norm hr.1
    have hIm_cont : Continuous (fun r ↦ ∫ u in x..r, (CF * CK) * (d u r + d x u)) := by
      let gm : ℝ → ℝ → ℝ := fun r u ↦ (CF * CK) * (d u r + d x u)
      have hgm : Continuous (Function.uncurry gm) :=
        continuous_const.mul ((hd_cont.comp (continuous_snd.prodMk continuous_fst)).add
          (hd_cont.comp (continuous_const.prodMk continuous_snd)))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        hgm continuous_id
    have hstep := intervalIntegral.integral_mono_on (μ := volume) hxy
      (hID_cont.intervalIntegrable x y) (hIm_cont.intervalIntegrable x y) fun r hr ↦ by
        have hc1 : IntervalIntegrable (fun u ↦ ‖GD r u‖) volume x r :=
          (hGD_cont.norm.comp
            (continuous_const.prodMk (continuous_id (X := ℝ)))).intervalIntegrable x r
        have hc2_cont : Continuous (fun u : ℝ ↦ (CF * CK) * (d u r + d x u)) :=
          continuous_const.mul ((hd_cont.comp (continuous_id.prodMk continuous_const)).add
            (hd_cont.comp (continuous_const.prodMk continuous_id)))
        have hc2 : IntervalIntegrable (fun u ↦ (CF * CK) * (d u r + d x u)) volume x r :=
          hc2_cont.intervalIntegrable x r
        refine intervalIntegral.integral_mono_on hr.1 hc1 hc2 fun u hu ↦ ?_
        have hx_mem : x ∈ Set.Icc a b := ⟨hax, hxy.trans hyb⟩
        have hu_mem : u ∈ Set.Icc a b := ⟨hax.trans hu.1, (hu.2.trans hr.2).trans hyb⟩
        have hr_mem : r ∈ Set.Icc a b := ⟨(hax.trans hu.1).trans hu.2, hr.2.trans hyb⟩
        have h1 : ‖F₁ x u‖ ≤ CF := (hF₁_le x hx_mem u hu_mem).trans (le_max_left _ _)
        have h2 : ‖F₂ u r‖ ≤ CF := (hF₂_le u hu_mem r hr_mem).trans (le_max_right _ _)
        dsimp only [GD, d]
        calc ‖(F₁ x u * D u r + D x u * F₂ u r) * K u r‖
            = ‖F₁ x u * D u r + D x u * F₂ u r‖ * ‖K u r‖ := norm_mul _ _
          _ ≤ (‖F₁ x u * D u r‖ + ‖D x u * F₂ u r‖) * ‖K u r‖ :=
              mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
          _ = (‖F₁ x u‖ * ‖D u r‖ + ‖D x u‖ * ‖F₂ u r‖) * ‖K u r‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ (CF * ‖D u r‖ + ‖D x u‖ * CF) * CK := by
              have hnonneg : 0 ≤ CF * ‖D u r‖ + ‖D x u‖ * CF :=
                (mul_nonneg hCF (add_nonneg (norm_nonneg (D u r)) (norm_nonneg (D x u)))).trans_eq
                  (by ring)
              refine mul_le_mul ?_ (hK_le u hu_mem r hr_mem) (norm_nonneg _) hnonneg
              exact add_le_add
                (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
                (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
          _ = (CF * CK) * (‖D u r‖ + ‖D x u‖) := by ring
    refine hd_norm.trans (hstep.trans_eq ?_)
    simp_rw [intervalIntegral.integral_const_mul]
  have hzero := eq_zero_of_twoSimplex_volterra_bound hd_cont (fun x y ↦ norm_nonneg _)
    (mul_nonneg hCF hCK) hbound has hst htb
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end VolterraUniqueness

end Papers.arxiv_2608_02861
