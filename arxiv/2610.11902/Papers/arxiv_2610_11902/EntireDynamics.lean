module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "The differentiation and
   integration operator on weighted spaces of analytic functions in the weight sequence
   setting", arXiv:2610.11902, https://arxiv.org/abs/2610.11902. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedAnalytic.EntireSpace
public import PaperLib.Analysis.Complex.WeightedAnalytic.WeightSeq
public import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2610_11902.AssocFunTheory
public import Papers.arxiv_2610_11902.ConvexNorm
public import Papers.arxiv_2610_11902.EntireOperatorsA
public import Papers.arxiv_2610_11902.WeightBridgeMu
public import Papers.arxiv_2610_11902.WeightEssential
public import Papers.arxiv_2610_11902.WeightSeqBasics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Linear Dynamics on Weighted Entire Spaces (`arXiv:2610.11902`, §3.2)

Formalizes the integration-operator dynamics and `\label{Thm33}` periodic-point theory in
Section 3.2 of Gerhard Schindl, *The differentiation and integration operator on weighted spaces
of analytic functions in the weight sequence setting* (`arXiv:2610.11902`):
* Continuity predicate `IsContinuousEntireIntZero`, periodic-point predicates
  (`HasDensePeriodicPoints`, `HasNonzeroPeriodicPoint`), and the non-hypercyclicity and triviality
  of periodic points of `J` (`not_isHypercyclic_entireIntZero`,
  `eq_zero_of_isPeriodicPt_entireInt`, `eq_zero_of_isPeriodicPt_entireIntZero`), plus the
  specialization of Bonet's Proposition 35 to sequence-induced weights (`bonet_prop35_seqWeight`).
* Periodic-point characterizations `\label{Thm33}` for general entire weights and log-convex weight
  sequences (`thm33_weight_tfae`, `thm33_seqWeight`), together with intended-domain witnesses.

## Source correspondence

* `\label{Thm33}`, `\eqref{Thm33equ}` (`thm33_weight_tfae`, `thm33_seqWeight`; in
  `\eqref{Thm33equ}`, the limit subscript `r -> +infty` on `omega_M(t) - t` is read with the
  argument variable `t -> +infty`)
* Bonet Prop. 35 on $H^0_{v_M}(\mathbb{C})$ and $H^\infty_{v_M}(\mathbb{C})$
  (`bonet_prop35_seqWeight`)

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_11902

open Complex.WeightedAnalytic Filter MeasureTheory Metric Set Topology

/-! ### Section 1: Dynamical Predicates and the Radial Integration Operator -/

/-- Continuity of the radial integration operator `entirePrimitive` on `WeightedEntireZero v hv`. -/
def IsContinuousEntireIntZero (v : ℝ → ℝ) (hv : IsEntireWeight v) : Prop :=
  ∃ J : WeightedEntireZero v hv →L[ℂ] WeightedEntireZero v hv,
    ∀ f z, J f z = entirePrimitive f z

/-- A continuous linear operator `T` has a dense set of periodic points of period `n ≥ 1`. -/
def HasDensePeriodicPoints {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (T : E →L[𝕜] E) : Prop :=
  Dense {f : E | ∃ n ≥ 1, (T ^ n) f = f}

@[simp] lemma hasDensePeriodicPoints_iff {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] [TopologicalSpace E] (T : E →L[𝕜] E) :
    HasDensePeriodicPoints T ↔ Dense {f : E | ∃ n ≥ 1, (T ^ n) f = f} := Iff.rfl

/-- A continuous linear operator `T` has a nonzero periodic point of period `n ≥ 1`. -/
def HasNonzeroPeriodicPoint {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (T : E →L[𝕜] E) : Prop :=
  ∃ f : E, f ≠ 0 ∧ ∃ n ≥ 1, (T ^ n) f = f

@[simp] lemma hasNonzeroPeriodicPoint_iff {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] [TopologicalSpace E] (T : E →L[𝕜] E) :
    HasNonzeroPeriodicPoint T ↔ ∃ f : E, f ≠ 0 ∧ ∃ n ≥ 1, (T ^ n) f = f := Iff.rfl

private lemma isOpen_norm_eval_gt {v : ℝ → ℝ} (hv : IsEntireWeight v) (r : ℝ) :
    IsOpen {g : WeightedEntireZero v hv | r < ‖g 0‖} := by
  have hcont : Continuous (fun g : WeightedEntireZero v hv ↦ ‖g 0‖) :=
    ((evalCLM v hv 0).comp (toInftyCLM v hv)).continuous.norm
  exact isOpen_lt continuous_const hcont

/-- The radial integration operator `J` on `WeightedEntireZero v hv` is never hypercyclic. -/
theorem not_isHypercyclic_entireIntZero {v : ℝ → ℝ} (hv : IsEntireWeight v)
    {J : WeightedEntireZero v hv →L[ℂ] WeightedEntireZero v hv}
    (hJ : ∀ f z, J f z = entirePrimitive f z) : ¬ Dynamics.IsHypercyclic J := by
  rw [Dynamics.isHypercyclic_iff]
  rintro ⟨f, hf⟩
  rw [Dynamics.isHypercyclicVector_iff] at hf
  let U : Set (WeightedEntireZero v hv) := {g | ‖f 0‖ + 1 < ‖g 0‖}
  have hUne : U.Nonempty := by
    refine ⟨(((‖f 0‖ + 2 : ℝ) : ℂ)) • monomialZero v hv 0, ?_⟩
    simp only [U, Set.mem_ofPred_eq, WeightedEntireZero.smul_apply, monomialZero_apply, pow_zero,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ‖f 0‖ + 2)]
    linarith
  obtain ⟨_, hgU, n, rfl⟩ := hf.inter_open_nonempty U (isOpen_norm_eval_gt hv (‖f 0‖ + 1)) hUne
  simp only [U, Set.mem_ofPred_eq] at hgU
  cases n with
  | zero =>
    simp only [pow_zero, one_apply_eq_self] at hgU
    linarith
  | succ k =>
    have hpow : (J ^ (k + 1)) f 0 = 0 := by
      rw [pow_succ', mul_apply_eq_comp, hJ, entirePrimitive_zero]
    rw [hpow, norm_zero] at hgU
    linarith [norm_nonneg (f 0)]

private lemma iteratedDeriv_entirePrimitive_eq {g : ℂ → ℂ} (hg : Differentiable ℂ g) (k : ℕ) :
    iteratedDeriv k (entirePrimitive g) 0 = if k = 0 then 0 else iteratedDeriv (k - 1) g 0 := by
  cases k with
  | zero => simp [entirePrimitive_zero]
  | succ m =>
    have hder : deriv (entirePrimitive g) = g := funext fun z ↦ deriv_entirePrimitive hg z
    simp [iteratedDeriv_succ', hder]

private lemma eq_zero_of_entirePrimitive_orbit {F : ℕ → ℂ → ℂ} (hdiff : ∀ n, Differentiable ℂ (F n))
    (hstep : ∀ n z, F (n + 1) z = entirePrimitive (F n) z) {n : ℕ} (hn : 1 ≤ n)
    (hper : F n = F 0) (z : ℂ) : F 0 z = 0 := by
  have hiter : ∀ m k : ℕ,
      iteratedDeriv k (F m) 0 = if k < m then 0 else iteratedDeriv (k - m) (F 0) 0 := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      have hFun : F (m + 1) = entirePrimitive (F m) := funext (hstep m)
      rw [hFun, iteratedDeriv_entirePrimitive_eq (hdiff m) k]
      cases k with
      | zero => simp
      | succ r => simp [ih r]
  have hvanish : ∀ k : ℕ, iteratedDeriv k (F 0) 0 = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hk := hiter n k
      rw [hper] at hk
      rw [hk]
      split_ifs with hkn
      · rfl
      · exact ih (k - n) (by omega)
  have hsum := Complex.taylorSeries_eq_of_entire' (hdiff 0) (c := 0) (z := z)
  rw [← hsum]
  simp [hvanish]

/-- The radial integration operator `J` on `WeightedEntireInfty v hv` has no nonzero periodic
points of period `n ≥ 1`. -/
theorem eq_zero_of_isPeriodicPt_entireInt {v : ℝ → ℝ} {hv : IsEntireWeight v}
    {J : WeightedEntireInfty v hv →L[ℂ] WeightedEntireInfty v hv}
    (hJ : ∀ f z, J f z = entirePrimitive f z) {f : WeightedEntireInfty v hv} {n : ℕ}
    (hn : 1 ≤ n) (hf : (J ^ n) f = f) : f = 0 :=
  WeightedEntireInfty.ext fun z ↦
    eq_zero_of_entirePrimitive_orbit (F := fun m w ↦ (J ^ m) f w)
      (fun m ↦ ((J ^ m) f).differentiable)
      (fun m w ↦ by rw [pow_succ', mul_apply_eq_comp, hJ])
      hn (by rw [hf, pow_zero, one_apply_eq_self]) z

/-- The radial integration operator `J` on `WeightedEntireZero v hv` has no nonzero periodic
points of period `n ≥ 1`. -/
theorem eq_zero_of_isPeriodicPt_entireIntZero {v : ℝ → ℝ} {hv : IsEntireWeight v}
    {J : WeightedEntireZero v hv →L[ℂ] WeightedEntireZero v hv}
    (hJ : ∀ f z, J f z = entirePrimitive f z) {f : WeightedEntireZero v hv} {n : ℕ}
    (hn : 1 ≤ n) (hf : (J ^ n) f = f) : f = 0 :=
  WeightedEntireZero.ext fun z ↦
    eq_zero_of_entirePrimitive_orbit (F := fun m w ↦ (J ^ m) f w)
      (fun m ↦ ((J ^ m) f).differentiable)
      (fun m w ↦ by rw [pow_succ', mul_apply_eq_comp, hJ])
      hn (by rw [hf, pow_zero, one_apply_eq_self]) z

/-! ### Section 2: Periodic Points of Differentiation -/

private lemma clm_pow_toLinearMap_apply {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (T : E →L[ℂ] E) (n : ℕ) (x : E) :
    (T.toLinearMap ^ n) x = (T ^ n) x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    rfl

private lemma exists_eigenpair_of_prod_roots {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : Module.End ℂ E) (s : Multiset ℂ) {f : E} (hf : f ≠ 0)
    (hzero : (Polynomial.aeval T (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod) f = 0) :
    ∃ a ∈ s, ∃ g : E, g ≠ 0 ∧ T g = a • g := by
  induction s using Multiset.induction_on generalizing f with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, map_one, one_apply_eq_self] at hzero
    exact absurd hzero hf
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, mul_apply_eq_comp] at hzero
    set Q : Polynomial ℂ := (s.map fun b ↦ Polynomial.X - Polynomial.C b).prod
    set g : E := Polynomial.aeval T Q f
    by_cases hg : g = 0
    · obtain ⟨b, hb, h, hh, hTh⟩ := ih hf hg
      exact ⟨b, Multiset.mem_cons_of_mem hb, h, hh, hTh⟩
    · refine ⟨a, Multiset.mem_cons_self a s, g, hg, ?_⟩
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
        Module.algebraMap_end_apply] at hzero
      exact sub_eq_zero.mp hzero

private lemma exists_eigenpair_of_pow_eq_self {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (T : E →L[ℂ] E) {f : E} (hf : f ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hper : (T ^ n) f = f) : ∃ μ : ℂ, μ ^ n = 1 ∧ ∃ g : E, g ≠ 0 ∧ T g = μ • g := by
  let P : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C 1
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C (1 : ℂ) (by omega)
  have hP_splits : P.Splits := IsAlgClosed.splits P
  have hP_prod := hP_splits.eq_prod_roots_of_monic hP_monic
  have hzero : (Polynomial.aeval T.toLinearMap P) f = 0 := by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, map_one, LinearMap.sub_apply,
      one_apply_eq_self, clm_pow_toLinearMap_apply, hper, sub_self]
  rw [hP_prod] at hzero
  obtain ⟨μ, hμ, g, hg, hTg⟩ := exists_eigenpair_of_prod_roots T.toLinearMap P.roots hf hzero
  have hroot := Polynomial.isRoot_of_mem_roots hμ
  simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hroot
  exact ⟨μ, hroot, g, hg, hTg⟩

private lemma exp_eigenfun_eq {g : ℂ → ℂ} (hg : Differentiable ℂ g) (μ : ℂ)
    (hderiv : ∀ z, deriv g z = μ * g z) (z : ℂ) : g z = g 0 * Complex.exp (μ * z) := by
  let h : ℂ → ℂ := fun w ↦ Complex.exp (-μ * w) * g w
  have hh_diff : Differentiable ℂ h :=
    ((differentiable_id.const_mul (-μ)).cexp).mul hg
  have hh_deriv : ∀ w : ℂ, deriv h w = 0 := fun w ↦ by
    have h1 : HasDerivAt (fun x : ℂ ↦ Complex.exp (-μ * x))
        ((-μ) * Complex.exp (-μ * w)) w := by
      have hmul : HasDerivAt (fun x : ℂ ↦ -μ * x) (-μ) w := by
        simpa using (hasDerivAt_id w).const_mul (-μ)
      simpa [mul_comm] using hmul.cexp
    have h2 : HasDerivAt g (μ * g w) w := hderiv w ▸ (hg w).hasDerivAt
    have hprod := h1.mul h2
    convert hprod.deriv using 1
    ring
  have hconst := is_const_of_deriv_eq_zero hh_diff hh_deriv z 0
  have heq : Complex.exp (-μ * z) * g z = g 0 := by
    simpa [h, mul_zero, Complex.exp_zero, one_mul] using hconst
  calc g z = Complex.exp (μ * z) * (Complex.exp (-μ * z) * g z) := by
        rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp (μ * z) * g 0 := by rw [heq]
    _ = g 0 * Complex.exp (μ * z) := mul_comm _ _

private lemma norm_exp_unit_mul_le {w z : ℂ} (hw : ‖w‖ = 1) :
    ‖Complex.exp (w * z)‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ((Complex.re_le_norm (w * z)).trans_eq ?_)
  rw [norm_mul, hw, one_mul]

private lemma norm_expTail_le {N : ℕ} {w : ℂ} :
    ‖Complex.exp w - ∑ m ∈ Finset.range N, w ^ m / (m.factorial : ℂ)‖ ≤
      Real.exp ‖w‖ - ∑ m ∈ Finset.range N, ‖w‖ ^ m / (m.factorial : ℝ) := by
  have hsumC : HasSum (fun m : ℕ ↦ w ^ (m + N) / ((m + N).factorial : ℂ))
      (Complex.exp w - ∑ m ∈ Finset.range N, w ^ m / (m.factorial : ℂ)) := by
    refine (hasSum_nat_add_iff' N).mpr ?_
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp w).congr_fun fun m ↦ by
      simp [div_eq_inv_mul, mul_comm]
  have hsumR : HasSum (fun m : ℕ ↦ ‖w‖ ^ (m + N) / ((m + N).factorial : ℝ))
      (Real.exp ‖w‖ - ∑ m ∈ Finset.range N, ‖w‖ ^ m / (m.factorial : ℝ)) := by
    refine (hasSum_nat_add_iff' N).mpr ?_
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖w‖).congr_fun fun m ↦ by simp [div_eq_inv_mul]
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖w ^ (m + N) / ((m + N).factorial : ℂ)‖) := by
    refine hsumR.summable.congr fun m ↦ ?_
    simp [norm_pow]
  calc ‖Complex.exp w - ∑ m ∈ Finset.range N, w ^ m / (m.factorial : ℂ)‖
      = ‖∑' m : ℕ, w ^ (m + N) / ((m + N).factorial : ℂ)‖ := by rw [hsumC.tsum_eq]
    _ ≤ ∑' m : ℕ, ‖w ^ (m + N) / ((m + N).factorial : ℂ)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' m : ℕ, ‖w‖ ^ (m + N) / ((m + N).factorial : ℝ) := by
        congr 1; ext m; simp [norm_pow]
    _ = Real.exp ‖w‖ - ∑ m ∈ Finset.range N, ‖w‖ ^ m / (m.factorial : ℝ) := hsumR.tsum_eq

private lemma expTail_mono_radius {N : ℕ} {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    Real.exp r - ∑ m ∈ Finset.range N, r ^ m / (m.factorial : ℝ) ≤
      Real.exp R - ∑ m ∈ Finset.range N, R ^ m / (m.factorial : ℝ) := by
  have hsum_r : HasSum (fun m : ℕ ↦ r ^ (m + N) / ((m + N).factorial : ℝ))
      (Real.exp r - ∑ m ∈ Finset.range N, r ^ m / (m.factorial : ℝ)) := by
    refine (hasSum_nat_add_iff' N).mpr ?_
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp r).congr_fun fun m ↦ by
      simp [div_eq_inv_mul, mul_comm]
  have hsum_R : HasSum (fun m : ℕ ↦ R ^ (m + N) / ((m + N).factorial : ℝ))
      (Real.exp R - ∑ m ∈ Finset.range N, R ^ m / (m.factorial : ℝ)) := by
    refine (hasSum_nat_add_iff' N).mpr ?_
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp R).congr_fun fun m ↦ by
      simp [div_eq_inv_mul, mul_comm]
  rw [← hsum_r.tsum_eq, ← hsum_R.tsum_eq]
  exact hsum_r.summable.tsum_le_tsum (fun m ↦ by gcongr) hsum_R.summable

private def unitRoot (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

private lemma norm_unitRoot (N : ℕ) : ‖unitRoot N‖ = 1 := by
  rw [unitRoot, Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)).re = 0 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I / (N : ℂ) =
      (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring]
    simp
  simp [hre]

private lemma unitRoot_pow_eq_one {N : ℕ} (hN : 1 ≤ N) : unitRoot N ^ N = 1 := by
  rw [unitRoot, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Complex.exp_two_pi_mul_I]

private lemma unitRoot_orthogonality {N k m : ℕ} (hk : k < N) (hm : m < N) :
    ∑ j ∈ Finset.range N, (unitRoot N)⁻¹ ^ (j * k) * (unitRoot N ^ j) ^ m =
      if m = k then (N : ℂ) else 0 := by
  let ω := unitRoot N
  let ζ : ℂ := ω⁻¹ ^ k * ω ^ m
  have hsum_eq : ∑ j ∈ Finset.range N, ω⁻¹ ^ (j * k) * (ω ^ j) ^ m =
      ∑ j ∈ Finset.range N, ζ ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ζ, mul_pow, ← pow_mul]
    congr 1 <;> ring
  rw [hsum_eq]
  by_cases hmk : m = k
  · subst hmk
    have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_unitRoot]; exact one_ne_zero)
    have hζ : ζ = 1 := by
      simp only [ζ, inv_pow, inv_mul_cancel₀ (pow_ne_zero m hω0)]
    simp [hζ]
  · have hζN : ζ ^ N = 1 := by
      have h1 : 1 ≤ N := by omega
      simp only [ζ, mul_pow, inv_pow, ← pow_mul, mul_comm k N, mul_comm m N]
      rw [pow_mul, pow_mul, unitRoot_pow_eq_one h1, one_pow, one_pow, inv_one, one_mul]
    have hζ1 : ζ ≠ 1 := by
      have hexp_ζ : ζ = Complex.exp (((m : ℤ) - (k : ℤ) : ℂ) *
          (2 * Real.pi * Complex.I / (N : ℂ))) := by
        simp only [ζ, ω, unitRoot, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hexp_ζ, ne_eq, Complex.exp_eq_one_iff]
      rintro ⟨q, hq⟩
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : ((m : ℤ) - (k : ℤ) : ℂ) / (N : ℂ) = (q : ℂ) := by
        have hmul := congrArg (· / (2 * Real.pi * Complex.I)) hq
        rw [show ((m : ℤ) - (k : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
          (((m : ℤ) - (k : ℤ) : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I) by ring,
          mul_div_cancel_right₀ _ h2piI, mul_div_cancel_right₀ _ h2piI] at hmul
        exact hmul
      have h2 : ((m - k : ℤ) : ℂ) = ((q * (N : ℤ) : ℤ) : ℂ) := by
        push_cast; exact (div_eq_iff hN0).mp h1
      have hdiv : (N : ℤ) ∣ (m : ℤ) - (k : ℤ) :=
        ⟨q, by rw [mul_comm]; exact Int.cast_injective h2⟩
      have hdiv_abs : (N : ℤ) ∣ |(m : ℤ) - (k : ℤ)| := by
        rcases abs_choice ((m : ℤ) - (k : ℤ)) with h | h <;> rw [h]
        · exact hdiv
        · exact hdiv.neg_right
      have habs : (N : ℤ) ≤ |(m : ℤ) - (k : ℤ)| :=
        Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hmk))) hdiv_abs
      have hlt : |(m : ℤ) - (k : ℤ)| < (N : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      omega
    rw [geom_sum_eq hζ1, hζN, sub_self, zero_div]
    simp [hmk]

private def expUnitZero {v : ℝ → ℝ} (hv : IsEntireWeight v)
    (htend : Tendsto (fun t : ℝ ↦ Real.exp t * v t) atTop (𝓝 0)) (w : ℂ) (hw : ‖w‖ = 1) :
    WeightedEntireZero v hv where
  toInfty :=
    { toFun := fun z ↦ Complex.exp (w * z)
      differentiable' := (differentiable_id.const_mul w).cexp
      bddAbove' := by
        obtain ⟨R, hR⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
        have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp t * v t) (Set.Icc 0 (max R 0)) :=
          (Real.continuous_exp.continuousOn).mul (hv.continuousOn.mono Set.Icc_subset_Ici_self)
        obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
        refine ⟨max M 1, ?_⟩
        rintro _ ⟨z, rfl⟩
        have h1 : ‖Complex.exp (w * z)‖ * v ‖z‖ ≤ Real.exp ‖z‖ * v ‖z‖ :=
          mul_le_mul_of_nonneg_right (norm_exp_unit_mul_le hw) (hv.nonneg (norm_nonneg z))
        refine h1.trans ?_
        rcases le_or_gt ‖z‖ (max R 0) with hz | hz
        · exact (hM ⟨‖z‖, ⟨norm_nonneg z, hz⟩, rfl⟩).trans (le_max_left M 1)
        · exact (hR ‖z‖ ((le_max_left R 0).trans hz.le)).le.trans (le_max_right M 1) }
  tendsto_zero' := by
    have hcomp : Tendsto (fun z : ℂ ↦ Real.exp ‖z‖ * v ‖z‖) (cocompact ℂ) (𝓝 0) :=
      htend.comp (tendsto_norm_cocompact_atTop (E := ℂ))
    exact squeeze_zero
      (fun z ↦ mul_nonneg (norm_nonneg _) (hv.nonneg (norm_nonneg z)))
      (fun z ↦ mul_le_mul_of_nonneg_right (norm_exp_unit_mul_le hw) (hv.nonneg (norm_nonneg z)))
      hcomp

private lemma expUnitZero_periodic {v : ℝ → ℝ} {hv : IsEntireWeight v}
    (htend : Tendsto (fun t : ℝ ↦ Real.exp t * v t) atTop (𝓝 0))
    (D : WeightedEntireZero v hv →L[ℂ] WeightedEntireZero v hv)
    (hD : ∀ f z, D f z = deriv f z) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    (D ^ N) (expUnitZero hv htend (unitRoot N ^ j) (by simp [norm_unitRoot])) =
      expUnitZero hv htend (unitRoot N ^ j) (by simp [norm_unitRoot]) := by
  let w := unitRoot N ^ j
  let e := expUnitZero hv htend w (by simp [w, norm_unitRoot])
  have hDe : D e = w • e := WeightedEntireZero.ext fun z ↦ by
    rw [hD, WeightedEntireZero.smul_apply]
    have hd : HasDerivAt (fun x : ℂ ↦ Complex.exp (w * x)) (w * Complex.exp (w * z)) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).const_mul w).cexp
    have he_fun : (e : ℂ → ℂ) = fun x ↦ Complex.exp (w * x) := rfl
    rw [he_fun, hd.deriv]
  have hpow : ∀ m : ℕ, (D ^ m) e = (w ^ m) • e := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hDe, smul_smul, mul_comm (w ^ m) w,
        ← pow_succ']
  rw [hpow N]
  have hwN : w ^ N = 1 := by
    dsimp only [w]
    rw [← pow_mul, mul_comm j N, pow_mul, unitRoot_pow_eq_one hN, one_pow]
  rw [hwN, one_smul]

private def rootsAvg {v : ℝ → ℝ} (hv : IsEntireWeight v)
    (htend : Tendsto (fun t : ℝ ↦ Real.exp t * v t) atTop (𝓝 0)) (k N : ℕ) :
    WeightedEntireZero v hv :=
  ((k.factorial : ℂ) * (N : ℂ)⁻¹) •
    ∑ j ∈ Finset.range N, (unitRoot N)⁻¹ ^ (j * k) •
      expUnitZero hv htend (unitRoot N ^ j) (by simp [norm_unitRoot])

private lemma rootsAvg_apply {v : ℝ → ℝ} (hv : IsEntireWeight v)
    (htend : Tendsto (fun t : ℝ ↦ Real.exp t * v t) atTop (𝓝 0)) (k N : ℕ) (z : ℂ) :
    rootsAvg hv htend k N z = ((k.factorial : ℂ) * (N : ℂ)⁻¹) *
      ∑ j ∈ Finset.range N, (unitRoot N)⁻¹ ^ (j * k) * Complex.exp (unitRoot N ^ j * z) := by
  let ev : WeightedEntireZero v hv →ₗ[ℂ] ℂ :=
    (evalCLM v hv z).toLinearMap.comp WeightedEntireZero.toInftyLinMap
  change ev (rootsAvg hv htend k N) = _
  simp only [rootsAvg, map_smul, map_sum, smul_eq_mul]
  rfl

private lemma rootsAvg_periodic {v : ℝ → ℝ} (hv : IsEntireWeight v)
    (htend : Tendsto (fun t : ℝ ↦ Real.exp t * v t) atTop (𝓝 0))
    (D : WeightedEntireZero v hv →L[ℂ] WeightedEntireZero v hv)
    (hD : ∀ f z, D f z = deriv f z) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (D ^ N) (rootsAvg hv htend k N) = rootsAvg hv htend k N := by
  simp only [rootsAvg, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [expUnitZero_periodic htend D hD hN j]

private lemma norm_rootsAvg_sub_monomialZero_mul_le {v : ℝ → ℝ} (hv : IsEntireWeight v)
    (htend : Tendsto (fun t : ℝ ↦ Real.exp t * v t) atTop (𝓝 0))
    {k N : ℕ} (hkN : k < N) (z : ℂ) :
    ‖(rootsAvg hv htend k N - monomialZero v hv k) z‖ * v ‖z‖ ≤
      (k.factorial : ℝ) *
        (Real.exp ‖z‖ - ∑ m ∈ Finset.range N, ‖z‖ ^ m / (m.factorial : ℝ)) * v ‖z‖ := by
  let ω := unitRoot N
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpoly : ((k.factorial : ℂ) * (N : ℂ)⁻¹) *
      ∑ j ∈ Finset.range N, ω⁻¹ ^ (j * k) *
        ∑ m ∈ Finset.range N, (ω ^ j * z) ^ m / (m.factorial : ℂ) = z ^ k := by
    have hswap : ∑ j ∈ Finset.range N, ω⁻¹ ^ (j * k) *
        ∑ m ∈ Finset.range N, (ω ^ j * z) ^ m / (m.factorial : ℂ) =
        ∑ m ∈ Finset.range N,
          (∑ j ∈ Finset.range N, ω⁻¹ ^ (j * k) * (ω ^ j) ^ m) *
            (z ^ m / (m.factorial : ℂ)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]; ring
    rw [hswap]
    have hsum : ∑ m ∈ Finset.range N,
        (∑ j ∈ Finset.range N, ω⁻¹ ^ (j * k) * (ω ^ j) ^ m) * (z ^ m / (m.factorial : ℂ)) =
        (N : ℂ) * (z ^ k / (k.factorial : ℂ)) := by
      rw [Finset.sum_congr rfl fun m hm ↦ by
        rw [unitRoot_orthogonality hkN (Finset.mem_range.mp hm)]]
      simp [hkN]
    rw [hsum]
    field_simp [hN0, hfac0]
  have hdiff : (rootsAvg hv htend k N - monomialZero v hv k) z =
      ((k.factorial : ℂ) * (N : ℂ)⁻¹) *
        ∑ j ∈ Finset.range N, ω⁻¹ ^ (j * k) *
          (Complex.exp (ω ^ j * z) -
            ∑ m ∈ Finset.range N, (ω ^ j * z) ^ m / (m.factorial : ℂ)) := by
    rw [WeightedEntireZero.sub_apply, rootsAvg_apply, monomialZero_apply]
    change ((k.factorial : ℂ) * (N : ℂ)⁻¹) *
        ∑ j ∈ Finset.range N, ω⁻¹ ^ (j * k) * Complex.exp (ω ^ j * z) - z ^ k = _
    nth_rw 1 [← hpoly]
    simp_rw [← mul_sub, ← Finset.sum_sub_distrib, mul_sub]
  have hnorm_ω : ‖ω‖ = 1 := norm_unitRoot N
  have hsum_bd : ‖∑ j ∈ Finset.range N, ω⁻¹ ^ (j * k) *
      (Complex.exp (ω ^ j * z) -
        ∑ m ∈ Finset.range N, (ω ^ j * z) ^ m / (m.factorial : ℂ))‖ ≤
      (N : ℝ) * (Real.exp ‖z‖ - ∑ m ∈ Finset.range N, ‖z‖ ^ m / (m.factorial : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range N, ‖ω⁻¹ ^ (j * k) *
        (Complex.exp (ω ^ j * z) -
          ∑ m ∈ Finset.range N, (ω ^ j * z) ^ m / (m.factorial : ℂ))‖ ≤
        Real.exp ‖z‖ - ∑ m ∈ Finset.range N, ‖z‖ ^ m / (m.factorial : ℝ) := fun j _ ↦ by
      rw [norm_mul, norm_pow, norm_inv, hnorm_ω, inv_one, one_pow, one_mul]
      simpa [norm_mul, norm_pow, hnorm_ω] using
        norm_expTail_le (N := N) (w := ω ^ j * z)
    exact (Finset.sum_le_sum hterm).trans_eq (by simp [mul_sub])
  rw [hdiff, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  calc (k.factorial : ℝ) * (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.range N, _‖ * v ‖z‖
      ≤ (k.factorial : ℝ) * (N : ℝ)⁻¹ *
          ((N : ℝ) * (Real.exp ‖z‖ - ∑ m ∈ Finset.range N, ‖z‖ ^ m / (m.factorial : ℝ))) *
          v ‖z‖ := by
        gcongr
        exact hv.nonneg (norm_nonneg z)
    _ = (k.factorial : ℝ) *
          (Real.exp ‖z‖ - ∑ m ∈ Finset.range N, ‖z‖ ^ m / (m.factorial : ℝ)) * v ‖z‖ := by
        field_simp [hN_pos.ne']

private lemma tendsto_norm_rootsAvg_sub_monomialZero {v : ℝ → ℝ} (hv : IsEntireWeight v)
    (htend : Tendsto (fun t : ℝ ↦ Real.exp t * v t) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ ‖rootsAvg hv htend k N - monomialZero v hv k‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hkpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  let ε₁ : ℝ := ε / (2 * (k.factorial : ℝ))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (htend.eventually (Iic_mem_nhds hε₁))
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hsum : HasSum (fun m : ℕ ↦ R ^ m / (m.factorial : ℝ)) (Real.exp R) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp R).congr_fun fun m ↦ by
      simp [div_eq_inv_mul]
  have htail_lim :
      Tendsto (fun N : ℕ ↦ Real.exp R - ∑ m ∈ Finset.range N, R ^ m / (m.factorial : ℝ))
        atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := Real.exp R)).sub hsum.tendsto_sum_nat
  have hv0 : 0 < v 0 := hv.pos le_rfl
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (htail_lim.eventually (Iic_mem_nhds (div_pos hε₁ hv0)))
  refine ⟨max N₀ (k + 1), fun N hN ↦ ?_⟩
  have hkN : k < N := lt_of_lt_of_le (Nat.lt_succ_self k) ((le_max_right N₀ (k + 1)).trans hN)
  have hle_half : ‖rootsAvg hv htend k N - monomialZero v hv k‖ ≤ ε / 2 := by
    refine WeightedEntireZero.norm_le_of_forall_mul_le _ fun z ↦ ?_
    refine (norm_rootsAvg_sub_monomialZero_mul_le hv htend hkN z).trans ?_
    rcases le_or_gt ‖z‖ R with hzR | hzR
    · have htail_bd :
          Real.exp ‖z‖ - ∑ m ∈ Finset.range N, ‖z‖ ^ m / (m.factorial : ℝ) ≤ ε₁ / v 0 :=
        (expTail_mono_radius (norm_nonneg z) hzR).trans (hN₀ N ((le_max_left N₀ (k + 1)).trans hN))
      have htail_nn : 0 ≤ Real.exp ‖z‖ - ∑ m ∈ Finset.range N, ‖z‖ ^ m / (m.factorial : ℝ) :=
        sub_nonneg.mpr (Real.sum_le_exp_of_nonneg (norm_nonneg z) N)
      calc (k.factorial : ℝ) *
              (Real.exp ‖z‖ - ∑ m ∈ Finset.range N, ‖z‖ ^ m / (m.factorial : ℝ)) * v ‖z‖
          ≤ (k.factorial : ℝ) * (ε₁ / v 0) * v 0 := by
            gcongr
            · exact hv.nonneg (norm_nonneg z)
            · exact hv.le_zero (norm_nonneg z)
        _ = ε / 2 := by dsimp only [ε₁]; field_simp [hkpos.ne', hv0.ne']
    · have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N, ‖z‖ ^ m / (m.factorial : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have htail_le : Real.exp ‖z‖ - ∑ m ∈ Finset.range N, ‖z‖ ^ m / (m.factorial : ℝ) ≤
          Real.exp ‖z‖ := sub_le_self _ hsum_nn
      have hv_far : Real.exp ‖z‖ * v ‖z‖ ≤ ε₁ :=
        hR₀ ‖z‖ ((le_max_left R₀ 0).trans hzR.le)
      calc (k.factorial : ℝ) *
              (Real.exp ‖z‖ - ∑ m ∈ Finset.range N, ‖z‖ ^ m / (m.factorial : ℝ)) * v ‖z‖
          ≤ (k.factorial : ℝ) * Real.exp ‖z‖ * v ‖z‖ := by
            gcongr; exact hv.nonneg (norm_nonneg z)
        _ = (k.factorial : ℝ) * (Real.exp ‖z‖ * v ‖z‖) := mul_assoc _ _ _
        _ ≤ (k.factorial : ℝ) * ε₁ := mul_le_mul_of_nonneg_left hv_far hkpos.le
        _ = ε / 2 := by dsimp only [ε₁]; field_simp [hkpos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

/-- Periodic-point characterization for differentiation on $H^0_v(\mathbb{C})$ for an arbitrary
entire weight `v` (`\label{Thm33}` weight version). -/
theorem thm33_weight_tfae {v : ℝ → ℝ} (hv : IsEntireWeight v)
    (D : WeightedEntireZero v hv →L[ℂ] WeightedEntireZero v hv)
    (hD : ∀ f z, D f z = deriv f z) :
    [ HasDensePeriodicPoints D,
      HasNonzeroPeriodicPoint D,
      Tendsto (fun t : ℝ ↦ Real.exp t * v t) atTop (𝓝 0) ].TFAE := by
  have h12 : HasDensePeriodicPoints D → HasNonzeroPeriodicPoint D := by
    intro hdense
    rw [hasDensePeriodicPoints_iff] at hdense
    let f₀ := monomialZero v hv 0
    have hf₀_pos : 0 < ‖f₀‖ := by
      rw [norm_monomialZero, ← assocWeightSeq_eq_norm_monomial hv 0, assocWeightSeq_zero hv]
      exact hv.pos le_rfl
    obtain ⟨g, hgB, n, hn, hgn⟩ := hdense.inter_open_nonempty
      (Metric.ball f₀ (‖f₀‖ / 2)) Metric.isOpen_ball ⟨f₀, Metric.mem_ball_self (half_pos hf₀_pos)⟩
    refine ⟨g, fun hg0 ↦ ?_, n, hn, hgn⟩
    rw [hg0, Metric.mem_ball, dist_zero_left] at hgB
    linarith
  have h23 : HasNonzeroPeriodicPoint D →
      Tendsto (fun t : ℝ ↦ Real.exp t * v t) atTop (𝓝 0) := by
    rintro ⟨f, hf, n, hn, hfn⟩
    obtain ⟨μ, hμn, g, hg0, hDg⟩ := exists_eigenpair_of_pow_eq_self D hf hn hfn
    have hμ_norm : ‖μ‖ = 1 := by
      have hpow : ‖μ‖ ^ n = 1 := by rw [← norm_pow, hμn, norm_one]
      rcases lt_trichotomy ‖μ‖ 1 with hlt | heq | hgt
      · exact absurd (pow_lt_one₀ (norm_nonneg μ) hlt (Nat.ne_of_gt hn)) (by linarith)
      · exact heq
      · exact absurd (one_lt_pow₀ hgt (Nat.ne_of_gt hn)) (by linarith)
    have hderiv_g : ∀ z : ℂ, deriv g z = μ * g z := fun z ↦ by
      rw [← hD g z, hDg, WeightedEntireZero.smul_apply]
    have hg_eq : ∀ z : ℂ, g z = g 0 * Complex.exp (μ * z) := fun z ↦
      exp_eigenfun_eq g.differentiable μ hderiv_g z
    have hg0_ne : g 0 ≠ 0 := fun h0 ↦ hg0 (WeightedEntireZero.ext fun z ↦ by
      rw [hg_eq z, h0, zero_mul, WeightedEntireZero.zero_apply])
    have hg0_pos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0_ne
    let w : ℝ → ℂ := fun t ↦ (t : ℂ) * starRingEnd ℂ μ
    have hw_norm : ∀ t ≥ (0 : ℝ), ‖w t‖ = t := fun t ht ↦ by
      simp [w, Complex.norm_real, Real.norm_of_nonneg ht, hμ_norm]
    have hμw : ∀ t : ℝ, μ * w t = (t : ℂ) := fun t ↦ by
      have hconj : μ * starRingEnd ℂ μ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ_norm, one_pow, Complex.ofReal_one]
      calc μ * w t = (t : ℂ) * (μ * starRingEnd ℂ μ) := by simp only [w]; ring
        _ = (t : ℂ) := by rw [hconj, mul_one]
    have hcocomp : Tendsto w atTop (cocompact ℂ) := by
      rw [(Filter.hasBasis_cocompact).tendsto_right_iff]
      intro K hK
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      refine eventually_atTop.mpr ⟨max R 0 + 1, fun t ht hmem ↦ ?_⟩
      have h1 : ‖w t‖ ≤ R := mem_closedBall_zero_iff.mp (hR hmem)
      rw [hw_norm t (by linarith [le_max_right R 0])] at h1
      linarith [le_max_left R 0]
    have hlim_g : Tendsto (fun t : ℝ ↦ ‖g (w t)‖ * v ‖w t‖) atTop (𝓝 0) :=
      g.tendsto_zero.comp hcocomp
    have hlim_div : Tendsto (fun t : ℝ ↦ ‖g 0‖⁻¹ * (‖g (w t)‖ * v ‖w t‖)) atTop (𝓝 0) := by
      simpa [mul_zero] using hlim_g.const_mul ‖g 0‖⁻¹
    refine hlim_div.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    rw [hg_eq (w t), hμw t]
    have hexpC : Complex.exp (t : ℂ) = (Real.exp t : ℂ) := (Complex.ofReal_exp t).symm
    rw [hexpC, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le,
      hw_norm t ht, mul_assoc, inv_mul_cancel_left₀ hg0_pos.ne']
  have h31 : Tendsto (fun t : ℝ ↦ Real.exp t * v t) atTop (𝓝 0) → HasDensePeriodicPoints D := by
    intro htend
    rw [hasDensePeriodicPoints_iff, Metric.dense_iff]
    intro f ε hε
    obtain ⟨P, hPf, hPspan⟩ := Metric.dense_iff.mp
      (dense_span_monomialZero (v := v) (hv := hv)) f (ε / 2) (half_pos hε)
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (SetLike.mem_coe.mp hPspan)
    rw [Finsupp.sum] at hc
    have hsum_lim : Tendsto
        (fun N : ℕ ↦ ∑ k ∈ c.support, ‖c k‖ * ‖rootsAvg hv htend k N - monomialZero v hv k‖)
        atTop (𝓝 0) := by
      induction c.support using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        simp_rw [Finset.sum_cons]
        simpa [add_zero] using
          ((tendsto_norm_rootsAvg_sub_monomialZero hv htend a).const_mul ‖c a‖).add ih
    obtain ⟨N₀, hN₀⟩ :=
      eventually_atTop.mp (hsum_lim.eventually (Iio_mem_nhds (half_pos hε)))
    let N : ℕ := max N₀ 1
    let g : WeightedEntireZero v hv := ∑ k ∈ c.support, c k • rootsAvg hv htend k N
    have hg_per : (D ^ N) g = g := by
      dsimp only [g]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, rootsAvg_periodic hv htend D hD (le_max_right N₀ 1) k]
    have hgP : ‖g - P‖ < ε / 2 := by
      have hdiff : g - P =
          ∑ k ∈ c.support, c k • (rootsAvg hv htend k N - monomialZero v hv k) := by
        dsimp only [g]
        rw [← hc, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
      rw [hdiff]
      calc ‖∑ k ∈ c.support, c k • (rootsAvg hv htend k N - monomialZero v hv k)‖
          ≤ ∑ k ∈ c.support, ‖c k • (rootsAvg hv htend k N - monomialZero v hv k)‖ :=
            norm_sum_le _ _
        _ = ∑ k ∈ c.support, ‖c k‖ * ‖rootsAvg hv htend k N - monomialZero v hv k‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ norm_smul _ _
        _ < ε / 2 := hN₀ N (le_max_left N₀ 1)
    refine ⟨g, ?_, N, le_max_right N₀ 1, hg_per⟩
    rw [Metric.mem_ball] at hPf ⊢
    exact (dist_triangle g P f).trans_lt (by rw [dist_eq_norm]; linarith)
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_finish

/-- Equivalence in `\eqref{Thm33equ}`: `exp t * seqWeight M t → 0` iff `assocFun M t - t → ∞`. -/
theorem tendsto_exp_mul_seqWeight_iff (M : ℕ → ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp t * seqWeight M t) atTop (𝓝 0) ↔
      Tendsto (fun t : ℝ ↦ assocFun M t - t) atTop atTop := by
  have heq : ∀ t : ℝ, Real.exp t * seqWeight M t = Real.exp (-(assocFun M t - t)) := fun t ↦ by
    rw [seqWeight_apply, ← Real.exp_add]
    congr 1; ring
  simp_rw [heq]
  constructor
  · intro h
    have hlog : Tendsto (fun t : ℝ ↦ Real.log (Real.exp (-(assocFun M t - t)))) atTop atBot :=
      Real.tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h
          (Eventually.of_forall fun t ↦ Real.exp_pos _))
    have hneg : Tendsto (fun t : ℝ ↦ -(assocFun M t - t)) atTop atBot := by
      simpa [Real.log_exp] using hlog
    exact tendsto_neg_atBot_iff.mp hneg
  · intro h
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr h)

/-- Little-$o$ growth characterization of `t = o(assocFun M t)` as `t → +∞`. -/
theorem tendsto_id_div_assocFun_iff {M : ℕ → ℝ} (hM : IsWeightSeq M) :
    Tendsto (fun t : ℝ ↦ t / assocFun M t) atTop (𝓝 0) ↔
      ∀ ε > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), t ≤ ε * assocFun M t + C := by
  constructor
  · intro h ε hε
    obtain ⟨R₁, hR₁⟩ := tendsto_atTop_atTop.mp hM.tendsto_assocFun_atTop 1
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (h.eventually (Iio_mem_nhds hε))
    let R : ℝ := max (max R₁ R₂) 0
    refine ⟨max R 1, le_max_right R 1, fun t ht ↦ ?_⟩
    rcases le_or_gt t R with htR | htR
    · have hnn : 0 ≤ ε * assocFun M t := mul_nonneg hε.le (hM.assocFun_nonneg t)
      linarith [le_max_left R 1]
    · have ha_pos : 0 < assocFun M t :=
        lt_of_lt_of_le zero_lt_one
          (hR₁ t (((le_max_left R₁ R₂).trans (le_max_left _ 0)).trans htR.le))
      have hdiv : t / assocFun M t < ε :=
        hR₂ t (((le_max_right R₁ R₂).trans (le_max_left _ 0)).trans htR.le)
      have hC_nn : 0 ≤ max R 1 := zero_le_one.trans (le_max_right R 1)
      linarith [(div_lt_iff₀ ha_pos).mp hdiv]
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨C, hC, hbd⟩ := h (ε / 2) (half_pos hε)
    obtain ⟨R, hR⟩ := tendsto_atTop_atTop.mp hM.tendsto_assocFun_atTop (2 * C / ε + 1)
    refine ⟨max R 0, fun t ht ↦ ?_⟩
    have ha_ge : 2 * C / ε + 1 ≤ assocFun M t := hR t ((le_max_left R 0).trans ht)
    have ha_pos : 0 < assocFun M t := by
      have : 0 < 2 * C / ε + 1 := by positivity
      exact this.trans_le ha_ge
    have hC_lt : C < (ε / 2) * assocFun M t := by
      have h1 : 2 * C / ε < assocFun M t := by linarith
      have h2 : 2 * C < ε * assocFun M t := ((div_lt_iff₀ hε).mp h1).trans_eq (mul_comm _ _)
      linarith
    have hlt : t < ε * assocFun M t := by linarith [hbd t ((le_max_right R 0).trans ht)]
    have hnn : 0 ≤ t / assocFun M t :=
      div_nonneg ((le_max_right R 0).trans ht) ha_pos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (div_lt_iff₀ ha_pos).mpr hlt

/-- `\label{Thm33}` (sequence version): characterization of periodic points of the continuous
differentiation operator `D` on $H^0_{v_M}(\mathbb{C})$ for a log-convex weight sequence `M`. -/
theorem thm33_seqWeight {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    (D : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
      WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq))
    (hD : ∀ f z, D f z = deriv f z) :
    [ HasDensePeriodicPoints D,
      HasNonzeroPeriodicPoint D,
      Tendsto (fun t : ℝ ↦ Real.exp t * seqWeight M t) atTop (𝓝 0),
      Tendsto (fun t : ℝ ↦ assocFun M t - t) atTop atTop ].TFAE ∧
    (Tendsto (fun t : ℝ ↦ Real.exp t * seqWeight M t) atTop (𝓝 0) →
      SeqPreceq M (gevreySeq 1)) ∧
    (Tendsto (fun t : ℝ ↦ t / assocFun M t) atTop (𝓝 0) ↔
      SeqTriangle M (gevreySeq 1)) ∧
    (Tendsto (fun t : ℝ ↦ t / assocFun M t) atTop (𝓝 0) →
      Tendsto (fun t : ℝ ↦ Real.exp t * seqWeight M t) atTop (𝓝 0)) := by
  have hv := isEntireWeight_seqWeight hM.isWeightSeq
  have htfae_w := thm33_weight_tfae hv D hD
  have h34 := tendsto_exp_mul_seqWeight_iff M
  have htfae : [ HasDensePeriodicPoints D,
      HasNonzeroPeriodicPoint D,
      Tendsto (fun t : ℝ ↦ Real.exp t * seqWeight M t) atTop (𝓝 0),
      Tendsto (fun t : ℝ ↦ assocFun M t - t) atTop atTop ].TFAE := by
    tfae_have 1 ↔ 2 := htfae_w.out 1 2
    tfae_have 2 ↔ 3 := htfae_w.out 2 3
    tfae_have 3 ↔ 4 := h34
    tfae_finish
  have h36 : Tendsto (fun t : ℝ ↦ Real.exp t * seqWeight M t) atTop (𝓝 0) →
      SeqPreceq M (gevreySeq 1) := by
    intro htend
    have htop := h34.mp htend
    obtain ⟨R₀, hR₀⟩ := tendsto_atTop_atTop.mp htop 0
    let R : ℝ := max R₀ 0
    have hD_bd : ∀ t ≥ (0 : ℝ), -R ≤ assocFun M t - t := fun t ht ↦ by
      rcases le_or_gt t R with htR | htR
      · linarith [hM.isWeightSeq.assocFun_nonneg t]
      · linarith [hR₀ t ((le_max_left R₀ 0).trans htR.le), le_max_right R₀ 0]
    refine (seqPreceq_iff_pow_le hM.pos isLCWeightSeq_gevreyOne.isWeightSeq.pos hM.zero_eq
      isLCWeightSeq_gevreyOne.isWeightSeq.zero_eq).mpr ?_
    refine ⟨max (Real.exp R) 1, le_max_right _ _, fun p ↦ ?_⟩
    cases p with
    | zero => simp [hM.zero_eq]
    | succ n =>
      obtain ⟨t, ht0, hMp⟩ := (hM.isGreatest_pow_mul_seqWeight (n + 1)).1
      change 0 ≤ t at ht0
      dsimp only at hMp
      have hv_le : seqWeight M t ≤ Real.exp R * Real.exp (-t) := by
        rw [seqWeight_apply, ← Real.exp_add, Real.exp_le_exp]
        linarith [hD_bd t ht0]
      have hpow_exp : t ^ (n + 1) * Real.exp (-t) ≤ ((n + 1).factorial : ℝ) := by
        have hsum := (Finset.single_le_sum (f := fun k ↦ t ^ k / (k.factorial : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)))).trans
          (Real.sum_le_exp_of_nonneg ht0 (n + 2))
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))] at hsum
        have h1 := mul_le_mul_of_nonneg_right hsum (Real.exp_pos (-t)).le
        rwa [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
      have hexpR_pow : Real.exp R ≤ (max (Real.exp R) 1) ^ (n + 1) :=
        (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) (Nat.succ_ne_zero n))
      rw [gevreySeq_one_eq_factorial, ← hMp]
      calc t ^ (n + 1) * seqWeight M t
          ≤ t ^ (n + 1) * (Real.exp R * Real.exp (-t)) :=
            mul_le_mul_of_nonneg_left hv_le (pow_nonneg ht0 _)
        _ = Real.exp R * (t ^ (n + 1) * Real.exp (-t)) := by ring
        _ ≤ (max (Real.exp R) 1) ^ (n + 1) * ((n + 1).factorial : ℝ) :=
            mul_le_mul hexpR_pow hpow_exp (by positivity) (by positivity)
  have h45 : Tendsto (fun t : ℝ ↦ t / assocFun M t) atTop (𝓝 0) ↔
      SeqTriangle M (gevreySeq 1) := by
    constructor
    · intro ho
      refine (seqTriangle_iff_forall_le hM.pos isLCWeightSeq_gevreyOne.isWeightSeq.pos).mpr
        fun h hh ↦ ?_
      obtain ⟨C, hC, hbd⟩ := (tendsto_id_div_assocFun_iff hM.isWeightSeq).mp ho h hh
      refine ⟨Real.exp (C / h), Real.one_le_exp (by positivity), fun p ↦ ?_⟩
      obtain ⟨t, ht0, hMp⟩ := (hM.isGreatest_pow_mul_seqWeight p).1
      change 0 ≤ t at ht0
      dsimp only at hMp
      have hv_le : seqWeight M t ≤ Real.exp (C / h) * Real.exp (-(t / h)) := by
        rw [seqWeight_apply, ← Real.exp_add, Real.exp_le_exp]
        have hle := hbd t ht0
        have hdiv : t / h ≤ assocFun M t + C / h := by
          rw [div_le_iff₀ hh]
          calc t ≤ h * assocFun M t + C := hle
            _ = (assocFun M t + C / h) * h := by field_simp [hh.ne']
        linarith
      have hsum := (Finset.single_le_sum (f := fun k ↦ (t / h) ^ k / (k.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self p))).trans
        (Real.sum_le_exp_of_nonneg (div_nonneg ht0 hh.le) (p + 1))
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos p))] at hsum
      have hpow_exp : (t / h) ^ p * Real.exp (-(t / h)) ≤ (p.factorial : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hsum (Real.exp_pos (-(t / h))).le
        rwa [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
      rw [gevreySeq_one_eq_factorial, ← hMp]
      calc t ^ p * seqWeight M t
          ≤ t ^ p * (Real.exp (C / h) * Real.exp (-(t / h))) :=
            mul_le_mul_of_nonneg_left hv_le (pow_nonneg ht0 _)
        _ = Real.exp (C / h) * h ^ p * ((t / h) ^ p * Real.exp (-(t / h))) := by
            rw [div_pow]; field_simp [pow_ne_zero p hh.ne']
        _ ≤ Real.exp (C / h) * h ^ p * (p.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hpow_exp (by positivity)
    · intro hT
      refine (tendsto_id_div_assocFun_iff hM.isWeightSeq).mpr fun ε hε ↦ ?_
      obtain ⟨C, hC, hle⟩ := (seqTriangle_iff_forall_le hM.pos
        isLCWeightSeq_gevreyOne.isWeightSeq.pos).mp hT (ε / 2) (half_pos hε)
      refine ⟨max (ε * (Real.log C + Real.log 2)) 1, le_max_right _ _, fun t ht ↦ ?_⟩
      rcases eq_or_lt_of_le ht with rfl | htpos
      · simp
      · have hG1 := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq
        have hsup : assocFun (gevreySeq 1) (2 * t / ε) ≤ Real.log C + assocFun M t := by
          rw [assocFun_of_pos _ (by positivity)]
          refine ciSup_le fun p ↦ ?_
          have hposG : 0 < gevreySeq 1 0 * (2 * t / ε) ^ p / gevreySeq 1 p := by
            positivity [hG1.pos 0, hG1.pos p]
          have hposM : 0 < M 0 * t ^ p / M p := by positivity [hM.pos 0, hM.pos p]
          have hrat : gevreySeq 1 0 * (2 * t / ε) ^ p / gevreySeq 1 p ≤
              C * (M 0 * t ^ p / M p) := by
            rw [hG1.zero_eq, hM.zero_eq, one_mul, one_mul, mul_div_assoc',
              div_le_div_iff₀ (hG1.pos p) (hM.pos p),
              show (2 * t / ε) ^ p = t ^ p * ((ε / 2) ^ p)⁻¹ by
                rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero p (half_pos hε).ne'), ← mul_pow]
                congr 1; field_simp [hε.ne']]
            have hMp := hle p
            calc t ^ p * ((ε / 2) ^ p)⁻¹ * M p
                ≤ t ^ p * ((ε / 2) ^ p)⁻¹ * (C * (ε / 2) ^ p * gevreySeq 1 p) :=
                  mul_le_mul_of_nonneg_left hMp (by positivity)
              _ = C * t ^ p * gevreySeq 1 p := by
                  have hne : (ε / 2) ^ p ≠ 0 := pow_ne_zero p (half_pos hε).ne'
                  field_simp [hne]
          have hlog := (Real.log_le_log hposG hrat).trans_eq
            (Real.log_mul (by positivity : C ≠ 0) hposM.ne')
          exact hlog.trans (by gcongr; exact hM.isWeightSeq.le_assocFun htpos p)
        have hlow := le_assocFun_gevreyOne (show 0 ≤ 2 * t / ε by positivity)
        have hcomb : t / ε ≤ assocFun M t + (Real.log C + Real.log 2) := by
          rw [show (2 * t / ε) / 2 = t / ε by ring] at hlow
          linarith
        have hmul := (div_le_iff₀ hε).mp hcomb
        calc t ≤ (assocFun M t + (Real.log C + Real.log 2)) * ε := hmul
          _ = ε * assocFun M t + ε * (Real.log C + Real.log 2) := by ring
          _ ≤ ε * assocFun M t + max (ε * (Real.log C + Real.log 2)) 1 := by
              gcongr; exact le_max_left _ _
  have h43 : Tendsto (fun t : ℝ ↦ t / assocFun M t) atTop (𝓝 0) →
      Tendsto (fun t : ℝ ↦ Real.exp t * seqWeight M t) atTop (𝓝 0) := by
    intro ho
    rw [h34]
    obtain ⟨C, hC, hbd⟩ := (tendsto_id_div_assocFun_iff hM.isWeightSeq).mp ho (1 / 2) (by norm_num)
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
      ((hM.isWeightSeq.tendsto_assocFun_atTop.const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add (tendsto_const_nhds (x := -C)))
    dsimp only
    linarith [hbd t ht]
  exact ⟨htfae, h36, h45, h43⟩

/-- Positive witness for `\label{Thm33}`: on $M = \mathrm{scaleSeq}\;G^1\;(1/4)$, differentiation
is continuous on $H^0_{v_M}(\mathbb{C})$ and admits a dense set of periodic points. -/
theorem witness_thm33_seqWeight_densePeriodic :
    let M : ℕ → ℝ := scaleSeq (gevreySeq 1) (1 / 4)
    have hM : IsLogConvexWeightSeq M :=
      isLogConvexWeightSeq_scaleSeq isLCWeightSeq_gevreyOne.isLogConvexWeightSeq (by norm_num)
    ∃ D : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
        WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      (∀ f z, D f z = deriv f z) ∧ HasDensePeriodicPoints D := by
  let M : ℕ → ℝ := scaleSeq (gevreySeq 1) (1 / 4)
  have hM : IsLogConvexWeightSeq M :=
    isLogConvexWeightSeq_scaleSeq isLCWeightSeq_gevreyOne.isLogConvexWeightSeq (by norm_num)
  have hG1 := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq
  have hEq : SeqEquiv M (gevreySeq 1) := (seqEquiv_scaleSeq hG1.pos (by norm_num)).symm
  have hO : ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight (seqWeight M) t ≤ C * t + C := by
    obtain ⟨C, hC, hbd⟩ := ((diffop_seqWeight_tfae hM).out 4 2).mp ((seqEquiv_iff _ _).mp hEq).2
    exact ⟨C, hC, fun t ht ↦ by simpa [omegaOfWeight_apply] using hbd t ht⟩
  obtain ⟨D, hD⟩ := (isContinuousEntireDiff_of_omega_bigO
    (isLogConvexEntireWeight_seqWeight hM.isWeightSeq) hO).2
  have hlim : Tendsto (fun t : ℝ ↦ assocFun M t - t) atTop atTop := by
    have heq : ∀ t : ℝ, assocFun M t = assocFun (gevreySeq 1) (4 * t) := fun t ↦ by
      have h1 := assocFun_dilate (gevreySeq 1) (by norm_num : (0 : ℝ) < 4) t
      simpa [M] using h1.symm
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
      ((tendsto_id (α := ℝ)).atTop_add (tendsto_const_nhds (x := -Real.log 2)))
    dsimp only [id]
    rw [heq t]
    have hlow := le_assocFun_gevreyOne (show 0 ≤ 4 * t by linarith)
    linarith
  exact ⟨D, hD, (((thm33_seqWeight hM D hD).1.out 4 1).mp hlim)⟩

/-- Negative witness for `\label{Thm33}`: on $G^1 = (p!)$, differentiation is continuous on
$H^0_{v_{G^1}}(\mathbb{C})$ and admits no nonzero periodic points. -/
theorem witness_thm33_gevreyOne_noPeriodic :
    let hM := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq
    ∃ D : WeightedEntireZero (seqWeight (gevreySeq 1))
          (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
        WeightedEntireZero (seqWeight (gevreySeq 1))
          (isEntireWeight_seqWeight hM.isWeightSeq),
      (∀ f z, D f z = deriv f z) ∧ ¬ HasNonzeroPeriodicPoint D := by
  obtain ⟨D, hD⟩ := isContinuousEntireDiff_gevreyOne.2
  refine ⟨D, hD, fun hper ↦ ?_⟩
  have hM := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq
  have hlim := ((thm33_seqWeight hM D hD).1.out 2 4).mp hper
  obtain ⟨t, ht⟩ := tendsto_atTop_atTop.mp hlim 1
  have h1 := ht (max t 0) (le_max_left t 0)
  linarith [assocFun_gevreyOne_le (le_max_right t 0)]

/-- Specialization of Bonet Prop. 35 to sequence-induced weights $v_M$: the radial integration
operator `J` is never hypercyclic on $H^0_{v_M}(\mathbb{C})$ and has no nonzero periodic points in
$H^\infty_{v_M}(\mathbb{C})$ or $H^0_{v_M}(\mathbb{C})$. -/
theorem bonet_prop35_seqWeight {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    (∀ J : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
        WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      (∀ f z, J f z = entirePrimitive f z) → ¬ Dynamics.IsHypercyclic J) ∧
    (∀ J : WeightedEntireInfty (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
        WeightedEntireInfty (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      (∀ f z, J f z = entirePrimitive f z) →
        ∀ f n, 1 ≤ n → (J ^ n) f = f → f = 0) ∧
    (∀ J : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
        WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      (∀ f z, J f z = entirePrimitive f z) → ¬ HasNonzeroPeriodicPoint J) := by
  have hv := isEntireWeight_seqWeight hM.isWeightSeq
  refine ⟨fun J hJ ↦ not_isHypercyclic_entireIntZero hv hJ,
    fun J hJ f n hn hf ↦ eq_zero_of_isPeriodicPt_entireInt hJ hn hf,
    fun J hJ ⟨f, hf0, n, hn, hf⟩ ↦ hf0 (eq_zero_of_isPeriodicPt_entireIntZero hJ hn hf)⟩

end Papers.arxiv_2610_11902

