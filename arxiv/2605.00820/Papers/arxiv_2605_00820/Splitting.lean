module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinpai Zhao, Nishant Panda, Yen Ting Lin,
   Eirik Valseth, Diane Oyen, Clint Dawson, "HyCOP: Hybrid Composition Operators for
   Interpretable Learning of PDEs", arXiv:2605.00820 (v1), https://arxiv.org/abs/2605.00820.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_00820.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lie Transformations and Composite Flow Expressivity (`arXiv:2605.00820v1`)

Formalizes the Lie-derivative transformation (`prop:lie`) and compositional expressivity
theorems (`thm:existence`, Steps 1–3, and `cor:higher_order`) of Zhao–Panda–Lin–Valseth–Oyen–
Dawson, *HyCOP: Hybrid Composition Operators for Interpretable Learning of PDEs*
(`arXiv:2605.00820v1`):

- **Lie transformation (`prop:lie`)**: iterated Lie derivatives (`Dynamics.iteratedLieDeriv`)
  along integral curves, exact Taylor–Lie expansion with integral remainder, and exponential
  convergence under Cauchy–analytic growth bounds.
- **Bounded-semigroup splitting**: `n`-operator Lie–Trotter `O(1/N)` convergence and compact
  uniformity bridging `iteratedLieTrotterProg` to
  `PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting`, Strang `O(h²)`, plus `(R1)`
  and `(R3)` nested commutator bounds for bounded linear operators.
- **PDE subflow splitting (`thm:existence` Steps 1–3 & `cor:higher_order`)**: one-step local
  error via the mean value theorem (`lieTrotter_local_error_of_subflows`), Lady Windermere's fan
  global error bound for arbitrary order `p`, and uniform approximation on compact parameter sets
  (`thm_existence`) without smuggled local-error callbacks.

## Source correspondence

- `main.tex`: `prop:lie` (`1943–1967`), `thm:existence`
  (`1880–1895`, `1986–2025`), higher-order splitting corollary (`2027–2029`).

## Formalization notes

See `README.md#formalization-notes` and `Errata.lean` for counterexamples showing that `(R2)`
requires `HasL2LipschitzStability` and `prop:lie` requires real-analyticity.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00820

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Interval

private lemma sum_map_finRange {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map,
      Fin.sum_univ_succ, ih]
    rfl

/-! ### 1. Lie Transformation and Taylor–Lie Expansion (`prop:lie`) -/

section LieTransformation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma contDiff_iteratedLieDeriv (k : ℕ) {F : X → X} {g : X → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (Dynamics.iteratedLieDeriv F k g) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    rw [Dynamics.iteratedLieDeriv_succ, ← contDiffOn_univ]
    exact Dynamics.contDiffOn_lieDeriv isOpen_univ hF.contDiffOn ih.contDiffOn (by simp)

private lemma contDiff_integralCurve {F : X → X} {γ : ℝ → X}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hγ : ∀ τ : ℝ, HasDerivAt γ (F (γ τ)) τ) (m : ℕ) :
    ContDiff ℝ m γ := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun τ ↦ (hγ τ).continuousAt
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun τ ↦ (hγ τ).differentiableAt, fun htop ↦ ?_, ?_⟩
    · simp at htop
    · have hderiv : deriv γ = fun τ ↦ F (γ τ) := funext fun τ ↦ (hγ τ).deriv
      rw [hderiv]
      exact (hF.of_le (by exact_mod_cast le_top)).comp ih

lemma iteratedDeriv_comp_flow_eq {F : X → X} {g : X → ℝ} {γ : ℝ → X}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hγ : ∀ τ : ℝ, HasDerivAt γ (F (γ τ)) τ) (k : ℕ) (τ : ℝ) :
    iteratedDeriv k (fun s ↦ g (γ s)) τ = Dynamics.iteratedLieDeriv F k g (γ τ) := by
  induction k generalizing τ with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Dynamics.iteratedLieDeriv_succ]
    have hfun :
        iteratedDeriv k (fun s ↦ g (γ s)) = fun s ↦ Dynamics.iteratedLieDeriv F k g (γ s) :=
      funext ih
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (Dynamics.iteratedLieDeriv F k g) (γ τ) :=
      (contDiff_iteratedLieDeriv k hF hg).differentiable (by simp) (γ τ)
    exact (Dynamics.hasDerivAt_comp_of_hasDerivAt (hγ τ) hdiff).deriv

/-- Exact Taylor–Lie expansion with integral remainder (`prop:lie`, finite truncation). -/
theorem lieTransform_taylor_remainder {F : X → X} {g : X → ℝ} {γ : ℝ → X}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hγ : ∀ τ : ℝ, HasDerivAt γ (F (γ τ)) τ) (n : ℕ) (t : ℝ) :
    g (γ t) =
      (∑ k ∈ Finset.range (n + 1),
        (t ^ k / (k.factorial : ℝ)) * Dynamics.iteratedLieDeriv F k g (γ 0)) +
      ∫ τ in (0 : ℝ)..t,
        ((t - τ) ^ n / (n.factorial : ℝ)) * Dynamics.iteratedLieDeriv F (n + 1) g (γ τ) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [Finset.sum_range_succ']
  · have hγ_smooth : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) γ :=
      contDiff_integralCurve hF hγ (n + 1)
    have hcomp_smooth : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun s ↦ g (γ s)) :=
      (hg.of_le (by exact_mod_cast le_top)).comp hγ_smooth
    have hrem := taylor_integral_remainder (f := fun s ↦ g (γ s)) (x₀ := 0) (x := t) (n := n)
      hcomp_smooth.contDiffOn
    have hu : UniqueDiffOn ℝ [[(0 : ℝ), t]] := uniqueDiffOn_uIcc ht0.symm
    have h0_mem : (0 : ℝ) ∈ [[(0 : ℝ), t]] := left_mem_uIcc
    have htaylor :
        taylorWithinEval (fun s ↦ g (γ s)) n [[(0 : ℝ), t]] 0 t =
          ∑ k ∈ Finset.range (n + 1),
            (t ^ k / (k.factorial : ℝ)) * Dynamics.iteratedLieDeriv F k g (γ 0) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : (k : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (Finset.mem_range.1 hk).le
      rw [iteratedDerivWithin_eq_iteratedDeriv hu
        ((hcomp_smooth.of_le hk_le).contDiffAt) h0_mem,
        iteratedDeriv_comp_flow_eq hF hg hγ k 0, smul_eq_mul, sub_zero]
      ring
    have hrem_int :
        ∫ τ in (0 : ℝ)..t, ((t - τ) ^ n / (n.factorial : ℝ)) •
            iteratedDerivWithin (n + 1) (fun s ↦ g (γ s)) [[(0 : ℝ), t]] τ =
          ∫ τ in (0 : ℝ)..t,
            ((t - τ) ^ n / (n.factorial : ℝ)) * Dynamics.iteratedLieDeriv F (n + 1) g (γ τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hcomp_smooth.contDiffAt hτ,
        iteratedDeriv_comp_flow_eq hF hg hγ (n + 1) τ, smul_eq_mul]
    rw [htaylor, hrem_int] at hrem
    linarith

/-- Exponential Lie series convergence when the Taylor–Lie integral remainder vanishes
(`prop:lie`). -/
theorem lieTransform_tendsto_of_remainder_tendsto {F : X → X} {g : X → ℝ} {γ : ℝ → X}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hγ : ∀ τ : ℝ, HasDerivAt γ (F (γ τ)) τ) {t : ℝ}
    (hrem : Tendsto (fun n : ℕ ↦
      ∫ τ in (0 : ℝ)..t,
        ((t - τ) ^ n / (n.factorial : ℝ)) * Dynamics.iteratedLieDeriv F (n + 1) g (γ τ))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.range N,
        (t ^ k / (k.factorial : ℝ)) * Dynamics.iteratedLieDeriv F k g (γ 0))
      atTop (𝓝 (g (γ t))) := by
  have hshift :
      Tendsto (fun n : ℕ ↦
        g (γ t) -
          ∫ τ in (0 : ℝ)..t,
            ((t - τ) ^ n / (n.factorial : ℝ)) * Dynamics.iteratedLieDeriv F (n + 1) g (γ τ))
        atTop (𝓝 (g (γ t))) := by
    simpa using tendsto_const_nhds.sub hrem
  have hsum :
      Tendsto (fun n : ℕ ↦
        ∑ k ∈ Finset.range (n + 1),
          (t ^ k / (k.factorial : ℝ)) * Dynamics.iteratedLieDeriv F k g (γ 0))
        atTop (𝓝 (g (γ t))) := by
    refine hshift.congr fun n ↦ ?_
    linarith [lieTransform_taylor_remainder hF hg hγ n t]
  exact (tendsto_add_atTop_iff_nat 1).1 hsum

/-- Exponential Lie series (`prop:lie`) under Cauchy–analytic bounds along the flow. -/
theorem prop_lie_transform_of_analytic_bound {F : X → X} {g : X → ℝ} {γ : ℝ → X}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hγ : ∀ τ : ℝ, HasDerivAt γ (F (γ τ)) τ) {t M R : ℝ}
    (hbd : ∀ k : ℕ, ∀ τ ∈ [[(0 : ℝ), t]], |Dynamics.iteratedLieDeriv F k g (γ τ)| ≤ M * R ^ k) :
    HasSum (fun k : ℕ ↦
        (t ^ k / (k.factorial : ℝ)) * Dynamics.iteratedLieDeriv F k g (γ 0)) (g (γ t)) ∧
      g (γ t) = ∑' k : ℕ,
        (t ^ k / (k.factorial : ℝ)) * Dynamics.iteratedLieDeriv F k g (γ 0) := by
  have hrem_norm : ∀ n : ℕ,
      ‖∫ τ in (0 : ℝ)..t,
        ((t - τ) ^ n / (n.factorial : ℝ)) * Dynamics.iteratedLieDeriv F (n + 1) g (γ τ)‖ ≤
        (M * R) * ((|t| * R) ^ n / (n.factorial : ℝ)) * |t| := by
    intro n
    have hcoeff_bd : ∀ τ ∈ [[(0 : ℝ), t]],
        ‖((t - τ) ^ n / (n.factorial : ℝ)) * Dynamics.iteratedLieDeriv F (n + 1) g (γ τ)‖ ≤
          (M * R) * ((|t| * R) ^ n / (n.factorial : ℝ)) := by
      intro τ hτ
      have hsub : |t - τ| ≤ |t| := by
        rcases Set.mem_uIcc.1 hτ with ⟨h0, ht⟩ | ⟨ht, h0⟩ <;>
          rw [abs_le] <;> constructor <;> linarith [abs_nonneg t, le_abs_self t, neg_abs_le t]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      have h1 : |t - τ| ^ n / (n.factorial : ℝ) ≤ |t| ^ n / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hsub n) (by positivity)
      have h2 := hbd (n + 1) τ hτ
      calc
        |t - τ| ^ n / (n.factorial : ℝ) * |Dynamics.iteratedLieDeriv F (n + 1) g (γ τ)|
            ≤ (|t| ^ n / (n.factorial : ℝ)) * (M * R ^ (n + 1)) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (M * R) * ((|t| * R) ^ n / (n.factorial : ℝ)) := by
              rw [pow_succ, mul_pow]; ring
    simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦
      hcoeff_bd τ (Set.Ioc_subset_Icc_self hτ)
  have hlim0 : Tendsto (fun n : ℕ ↦ (M * R) * ((|t| * R) ^ n / (n.factorial : ℝ)) * |t|)
      atTop (𝓝 0) := by
    have hfac : Tendsto (fun n : ℕ ↦ (|t| * R) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
      (Real.summable_pow_div_factorial (|t| * R)).tendsto_atTop_zero
    simpa [mul_assoc] using
      ((tendsto_const_nhds (x := M * R)).mul hfac).mul (tendsto_const_nhds (x := |t|))
  have hrem0 : Tendsto (fun n : ℕ ↦
      ∫ τ in (0 : ℝ)..t,
        ((t - τ) ^ n / (n.factorial : ℝ)) * Dynamics.iteratedLieDeriv F (n + 1) g (γ τ))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hrem_norm hlim0)
  have hpartial := lieTransform_tendsto_of_remainder_tendsto hF hg hγ hrem0
  have hsummable : Summable (fun k : ℕ ↦
      (t ^ k / (k.factorial : ℝ)) * Dynamics.iteratedLieDeriv F k g (γ 0)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ M * ((|t| * R) ^ k / (k.factorial : ℝ)))
      ((Real.summable_pow_div_factorial (|t| * R)).mul_left M) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have h0 := hbd k 0 left_mem_uIcc
    calc
      |t| ^ k / (k.factorial : ℝ) * |Dynamics.iteratedLieDeriv F k g (γ 0)|
          ≤ (|t| ^ k / (k.factorial : ℝ)) * (M * R ^ k) :=
            mul_le_mul_of_nonneg_left h0 (by positivity)
      _ = M * ((|t| * R) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
  have hhas : HasSum (fun k : ℕ ↦
      (t ^ k / (k.factorial : ℝ)) * Dynamics.iteratedLieDeriv F k g (γ 0)) (g (γ t)) :=
    hsummable.hasSum_iff_tendsto_nat.2 hpartial
  exact ⟨hhas, hhas.tsum_eq.symm⟩

end LieTransformation

/-! ### 2. Bounded-Semigroup `n`-Operator Splitting -/

section BoundedSemigroupSplitting

open TauCeti.Semigroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Real-time flow family `Φ_i(t) = exp(t A_i)` induced by bounded linear generators `A`. -/
def ofBoundedFlow {n : ℕ} (A : Fin n → E →L[ℝ] E) : Fin n → Unit → ℝ → E → E :=
  fun i _ t u ↦ (StronglyContinuousSemigroup.ofBounded (A i)).realOperator t u

/-- Continuous linear map folding a `List (Fin n)` of bounded-generator semigroups on `E`. -/
def listProdCLM {n : ℕ} (A : Fin n → E →L[ℝ] E) (l : List (Fin n)) (h : ℝ)
    (init : E →L[ℝ] E) : E →L[ℝ] E :=
  l.foldl (fun acc i ↦ ((StronglyContinuousSemigroup.ofBounded (A i)).realOperator h).comp acc)
    init

private lemma composeFlow_map_eq_listProdCLM {n : ℕ} (A : Fin n → E →L[ℝ] E)
    (l : List (Fin n)) (h : ℝ) (init : E →L[ℝ] E) (u : E) :
    composeFlow (ofBoundedFlow A) () (l.map fun i ↦ ⟨i, h⟩) (init u) =
      listProdCLM A l h init u := by
  induction l generalizing init with
  | nil => simp [listProdCLM]
  | cons i rest ih =>
    simp only [List.map_cons, composeFlow_cons, ofBoundedFlow, listProdCLM, List.foldl_cons]
    exact ih (((StronglyContinuousSemigroup.ofBounded (A i)).realOperator h).comp init)

lemma composeFlow_lieTrotterStepProg_ofBounded {n : ℕ} (A : Fin n → E →L[ℝ] E)
    (h : ℝ) (u : E) :
    composeFlow (ofBoundedFlow A) () (lieTrotterStepProg n h) u =
      listProdCLM A (List.finRange n) h (ContinuousLinearMap.id ℝ E) u := by
  rw [lieTrotterStepProg_def]
  exact composeFlow_map_eq_listProdCLM A (List.finRange n) h (ContinuousLinearMap.id ℝ E) u

private lemma norm_listProdCLM_le {n : ℕ} (A : Fin n → E →L[ℝ] E) (l : List (Fin n))
    {h : ℝ} (hh : 0 ≤ h) (init : E →L[ℝ] E) :
    ‖listProdCLM A l h init‖ ≤ Real.exp ((l.map fun i ↦ ‖A i‖).sum * h) * ‖init‖ := by
  induction l generalizing init with
  | nil => simp [listProdCLM]
  | cons i rest ih =>
    simp only [listProdCLM, List.foldl_cons, List.map_cons, List.sum_cons, add_mul, Real.exp_add]
    have hstep :=
      (StronglyContinuousSemigroup.ofBounded_hasGrowthBound (A i)).bound h hh
    rw [one_mul] at hstep
    refine (ih (((StronglyContinuousSemigroup.ofBounded (A i)).realOperator h).comp init)).trans ?_
    calc
      Real.exp ((rest.map fun j ↦ ‖A j‖).sum * h) *
          ‖((StronglyContinuousSemigroup.ofBounded (A i)).realOperator h).comp init‖
          ≤ Real.exp ((rest.map fun j ↦ ‖A j‖).sum * h) *
              (Real.exp (‖A i‖ * h) * ‖init‖) := by
            gcongr
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right hstep (norm_nonneg _))
      _ = Real.exp (‖A i‖ * h) * Real.exp ((rest.map fun j ↦ ‖A j‖).sum * h) * ‖init‖ := by
            ring

private lemma ofBounded_pair_local_error (B C : E →L[ℝ] E) {h M : ℝ} (hh : 0 ≤ h)
    (hBM : ‖B‖ ≤ M) (hCM : ‖C‖ ≤ M) (hBCM : ‖B + C‖ ≤ M) (v : E) :
    ‖(StronglyContinuousSemigroup.ofBounded B).realOperator h
        ((StronglyContinuousSemigroup.ofBounded C).realOperator h v) -
      (StronglyContinuousSemigroup.ofBounded (B + C)).realOperator h v‖ ≤
      (‖clmCommutator B C‖ / 2) * h ^ 2 * Real.exp (2 * M * h) * ‖v‖ := by
  have h1 := StronglyContinuousSemigroup.norm_lieTrotterStep_ofBounded_pow_sub_le
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound B)
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound C)
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound (B + C))
    hh (n := 1) (T := h) (by simp) v
  simp only [pow_one, StronglyContinuousSemigroup.lieTrotterStep_apply, Nat.cast_one, one_mul] at h1
  have hmax : max (max ‖B‖ ‖C‖) (max ‖B + C‖ 0) ≤ M :=
    max_le (max_le hBM hCM) (max_le hBCM (norm_nonneg B |>.trans hBM))
  have hexp : Real.exp (2 * max (max ‖B‖ ‖C‖) (max ‖B + C‖ 0) * h) ≤ Real.exp (2 * M * h) := by
    apply Real.exp_le_exp.2; gcongr
  calc
    _ ≤ (‖clmCommutator B C‖ / 2) * h * h *
          Real.exp (2 * max (max ‖B‖ ‖C‖) (max ‖B + C‖ 0) * h) * ‖v‖ := h1
    _ = (‖clmCommutator B C‖ / 2) * h ^ 2 *
          Real.exp (2 * max (max ‖B‖ ‖C‖) (max ‖B + C‖ 0) * h) * ‖v‖ := by ring
    _ ≤ (‖clmCommutator B C‖ / 2) * h ^ 2 * Real.exp (2 * M * h) * ‖v‖ := by gcongr

/-- Commutator constant accumulating pairwise exchanges along a list of bounded generators. -/
def listSplitCommBound {n : ℕ} (A : Fin n → E →L[ℝ] E) :
    List (Fin n) → (E →L[ℝ] E) → ℝ
  | [], _ => 0
  | i :: rest, acc =>
      ‖clmCommutator (A i) acc‖ / 2 + listSplitCommBound A rest (A i + acc)

omit [CompleteSpace E] in
lemma listSplitCommBound_nonneg {n : ℕ} (A : Fin n → E →L[ℝ] E)
    (l : List (Fin n)) (acc : E →L[ℝ] E) : 0 ≤ listSplitCommBound A l acc := by
  induction l generalizing acc with
  | nil => simp [listSplitCommBound]
  | cons i rest ih =>
    simp only [listSplitCommBound]
    exact add_nonneg (by positivity) (ih (A i + acc))

private lemma lieTrotter_list_ofBounded_local_error {n : ℕ} (A : Fin n → E →L[ℝ] E)
    (l : List (Fin n)) (acc : E →L[ℝ] E) {h M : ℝ} (hh : 0 ≤ h)
    (hM : ‖acc‖ + (l.map fun i ↦ ‖A i‖).sum ≤ M) (v : E) :
    ‖listProdCLM A l h ((StronglyContinuousSemigroup.ofBounded acc).realOperator h) v -
      (StronglyContinuousSemigroup.ofBounded (acc + (l.map A).sum)).realOperator h v‖ ≤
      listSplitCommBound A l acc * h ^ 2 *
        Real.exp (2 * ((l.map fun i ↦ ‖A i‖).sum + M) * h) * ‖v‖ := by
  induction l generalizing acc with
  | nil => simp [listProdCLM, listSplitCommBound]
  | cons i rest ih =>
    simp only [listProdCLM, List.foldl_cons, List.map_cons, List.sum_cons, listSplitCommBound]
    simp only [List.map_cons, List.sum_cons] at hM
    have hS :
        listProdCLM A rest h
            (((StronglyContinuousSemigroup.ofBounded (A i)).realOperator h).comp
              ((StronglyContinuousSemigroup.ofBounded acc).realOperator h)) v -
          (StronglyContinuousSemigroup.ofBounded (acc + (A i + (rest.map A).sum))).realOperator
            h v =
          listProdCLM A rest h (ContinuousLinearMap.id ℝ E)
            ((StronglyContinuousSemigroup.ofBounded (A i)).realOperator h
              ((StronglyContinuousSemigroup.ofBounded acc).realOperator h v) -
              (StronglyContinuousSemigroup.ofBounded (A i + acc)).realOperator h v) +
          (listProdCLM A rest h
              ((StronglyContinuousSemigroup.ofBounded (A i + acc)).realOperator h) v -
            (StronglyContinuousSemigroup.ofBounded
              ((A i + acc) + (rest.map A).sum)).realOperator h v) := by
      have hfold : ∀ (T : E →L[ℝ] E) (w : E),
          listProdCLM A rest h T w = listProdCLM A rest h (ContinuousLinearMap.id ℝ E) (T w) := by
        intro T w
        rw [← composeFlow_map_eq_listProdCLM, ← composeFlow_map_eq_listProdCLM,
          ContinuousLinearMap.id_apply]
      rw [hfold _ v, hfold ((StronglyContinuousSemigroup.ofBounded (A i + acc)).realOperator h) v,
        ContinuousLinearMap.comp_apply,
        map_sub (listProdCLM A rest h (ContinuousLinearMap.id ℝ E))]
      rw [show acc + (A i + (rest.map A).sum) = (A i + acc) + (rest.map A).sum by abel]
      abel
    have hrs_nn : 0 ≤ (rest.map fun j ↦ ‖A j‖).sum := List.sum_nonneg fun x hx ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx; exact norm_nonneg _
    have hM_i : ‖A i‖ ≤ M := by linarith [norm_nonneg acc]
    have hM_acc : ‖acc‖ ≤ M := by linarith [norm_nonneg (A i)]
    have hM_sum : ‖A i + acc‖ ≤ M := (norm_add_le (A i) acc).trans (by linarith)
    have hrest_sum_le : ‖A i + acc‖ + (rest.map fun j ↦ ‖A j‖).sum ≤ M := by
      have h1 : (‖A i‖ + ‖acc‖) + (rest.map fun j ↦ ‖A j‖).sum ≤ M := by linarith
      exact (add_le_add (norm_add_le (A i) acc) le_rfl).trans h1
    have hrest_prod := norm_listProdCLM_le A rest hh (ContinuousLinearMap.id ℝ E)
    have hprod_le : ‖listProdCLM A rest h (ContinuousLinearMap.id ℝ E)‖ ≤
        Real.exp ((rest.map fun j ↦ ‖A j‖).sum * h) :=
      hrest_prod.trans (mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le)
    have hterm1 :
        ‖listProdCLM A rest h (ContinuousLinearMap.id ℝ E)
            ((StronglyContinuousSemigroup.ofBounded (A i)).realOperator h
              ((StronglyContinuousSemigroup.ofBounded acc).realOperator h v) -
              (StronglyContinuousSemigroup.ofBounded (A i + acc)).realOperator h v)‖ ≤
          (‖clmCommutator (A i) acc‖ / 2) * h ^ 2 *
            Real.exp (2 * ((‖A i‖ + (rest.map fun j ↦ ‖A j‖).sum) + M) * h) * ‖v‖ := by
      have hpair := ofBounded_pair_local_error (A i) acc hh hM_i hM_acc hM_sum v
      have h1 := ((listProdCLM A rest h (ContinuousLinearMap.id ℝ E)).le_opNorm _).trans
        (mul_le_mul hprod_le hpair (norm_nonneg _) (Real.exp_pos _).le)
      have hexp :
          Real.exp ((rest.map fun j ↦ ‖A j‖).sum * h) * Real.exp (2 * M * h) ≤
            Real.exp (2 * ((‖A i‖ + (rest.map fun j ↦ ‖A j‖).sum) + M) * h) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        nlinarith [norm_nonneg (A i)]
      calc
        _ ≤ Real.exp ((rest.map fun j ↦ ‖A j‖).sum * h) *
              ((‖clmCommutator (A i) acc‖ / 2) * h ^ 2 * Real.exp (2 * M * h) * ‖v‖) := h1
        _ = (‖clmCommutator (A i) acc‖ / 2) * h ^ 2 *
              (Real.exp ((rest.map fun j ↦ ‖A j‖).sum * h) * Real.exp (2 * M * h)) * ‖v‖ := by
              ring
        _ ≤ _ := by gcongr
    have hterm2 :
        ‖listProdCLM A rest h
            ((StronglyContinuousSemigroup.ofBounded (A i + acc)).realOperator h) v -
          (StronglyContinuousSemigroup.ofBounded
            ((A i + acc) + (rest.map A).sum)).realOperator h v‖ ≤
          listSplitCommBound A rest (A i + acc) * h ^ 2 *
            Real.exp (2 * ((‖A i‖ + (rest.map fun j ↦ ‖A j‖).sum) + M) * h) * ‖v‖ := by
      refine (ih (A i + acc) hrest_sum_le).trans ?_
      have hexp :
          Real.exp (2 * ((rest.map fun j ↦ ‖A j‖).sum + M) * h) ≤
            Real.exp (2 * ((‖A i‖ + (rest.map fun j ↦ ‖A j‖).sum) + M) * h) := by
        apply Real.exp_le_exp.2
        nlinarith [norm_nonneg (A i)]
      gcongr
      exact mul_nonneg (listSplitCommBound_nonneg A rest (A i + acc)) (sq_nonneg h)
    change ‖listProdCLM A rest h
        (((StronglyContinuousSemigroup.ofBounded (A i)).realOperator h).comp
          ((StronglyContinuousSemigroup.ofBounded acc).realOperator h)) v -
        (StronglyContinuousSemigroup.ofBounded (acc + (A i + (rest.map A).sum))).realOperator
          h v‖ ≤ _
    rw [hS]
    refine (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
    ring

/-- Global `O(T² / N)` convergence of `n`-operator Lie–Trotter splitting for bounded linear
generators on a Banach space `E`, bridging `iteratedLieTrotterProg` (`Defs.lean`) to
`StronglyContinuousSemigroup.ofBounded` (`OperatorSplitting.lean`). -/
theorem lieTrotter_n_ofBounded_global_error {n N : ℕ} (A : Fin n → E →L[ℝ] E)
    {T : ℝ} (hT : 0 ≤ T) (hN : 0 < N) (u₀ : E) :
    ‖composeFlow (ofBoundedFlow A) () (iteratedLieTrotterProg n N (T / N)) u₀ -
      (StronglyContinuousSemigroup.ofBounded (∑ i : Fin n, A i)).realOperator T u₀‖ ≤
      listSplitCommBound A (List.finRange n) 0 *
        Real.exp (4 * (∑ i : Fin n, ‖A i‖) * T) *
        T * (T / N) * ‖u₀‖ := by
  let h : ℝ := T / N
  have hh : 0 ≤ h := div_nonneg hT (Nat.cast_nonneg N)
  have hNh : (N : ℝ) * h = T := mul_div_cancel₀ T (Nat.cast_ne_zero.2 hN.ne')
  let M : ℝ := ∑ i : Fin n, ‖A i‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsum_fin : ((List.finRange n).map A).sum = ∑ i : Fin n, A i := sum_map_finRange A
  have hnorm_fin : ((List.finRange n).map fun i ↦ ‖A i‖).sum = M :=
    sum_map_finRange fun i ↦ ‖A i‖
  have hstep_norm : ‖listProdCLM A (List.finRange n) h (ContinuousLinearMap.id ℝ E)‖ ≤
      Real.exp (M * h) := by
    have h1 := norm_listProdCLM_le A (List.finRange n) hh (ContinuousLinearMap.id ℝ E)
    rw [hnorm_fin] at h1
    exact h1.trans (mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le)
  let C : ℝ := listSplitCommBound A (List.finRange n) 0
  have hC_nn : 0 ≤ C := listSplitCommBound_nonneg A (List.finRange n) 0
  have hstep_loc : ∀ v : E,
      ‖composeFlow (ofBoundedFlow A) () (lieTrotterStepProg n h) v -
        (StronglyContinuousSemigroup.ofBounded (∑ i : Fin n, A i)).realOperator h v‖ ≤
        C * h ^ 2 * Real.exp (4 * M * h) * ‖v‖ := by
    intro v
    have h0 := lieTrotter_list_ofBounded_local_error A (List.finRange n) 0 hh (by
      rw [norm_zero, zero_add, hnorm_fin]) v
    have h0eq : (StronglyContinuousSemigroup.ofBounded (0 : E →L[ℝ] E)).realOperator h v = v := by
      rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg _ hh,
        smul_zero, NormedSpace.exp_zero]
      rfl
    rw [← composeFlow_map_eq_listProdCLM, h0eq, ← lieTrotterStepProg_def, zero_add, hsum_fin] at h0
    simpa [C, hnorm_fin, show 2 * (M + M) * h = 4 * M * h by ring] using h0
  change ‖composeFlow (ofBoundedFlow A) () (iteratedLieTrotterProg n N h) u₀ -
      (StronglyContinuousSemigroup.ofBounded (∑ i : Fin n, A i)).realOperator T u₀‖ ≤ _
  rw [composeFlow_iteratedLieTrotterProg]
  let S := StronglyContinuousSemigroup.ofBounded (∑ i : Fin n, A i)
  let step := composeFlow (ofBoundedFlow A) () (lieTrotterStepProg n h)
  have hS_bd : S.HasGrowthBound M 1 :=
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound (∑ i : Fin n, A i)).mono_omega
      (norm_sum_le _ _)
  have hfan : ∀ m : ℕ,
      ‖step^[m] u₀ - S.realOperator ((m : ℝ) * h) u₀‖ ≤
        (m : ℝ) * C * h ^ 2 * Real.exp (4 * M * ((m : ℝ) * h)) * ‖u₀‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hdecomp :
          step^[m + 1] u₀ - S.realOperator (((m + 1 : ℕ) : ℝ) * h) u₀ =
            (step (step^[m] u₀) - step (S.realOperator ((m : ℝ) * h) u₀)) +
            (step (S.realOperator ((m : ℝ) * h) u₀) -
              S.realOperator h (S.realOperator ((m : ℝ) * h) u₀)) := by
        rw [Function.iterate_succ_apply']
        have hadd : S.realOperator (((m + 1 : ℕ) : ℝ) * h) u₀ =
            S.realOperator h (S.realOperator ((m : ℝ) * h) u₀) := by
          rw [← S.realOperator_add_apply h ((m : ℝ) * h) hh (mul_nonneg (Nat.cast_nonneg m) hh)]
          congr 2; push_cast; ring
        rw [hadd]; abel
      have hstep_lip : ∀ a b : E, ‖step a - step b‖ ≤ Real.exp (M * h) * ‖a - b‖ := by
        intro a b
        have ha : step a = listProdCLM A (List.finRange n) h (ContinuousLinearMap.id ℝ E) a :=
          composeFlow_lieTrotterStepProg_ofBounded A h a
        have hb : step b = listProdCLM A (List.finRange n) h (ContinuousLinearMap.id ℝ E) b :=
          composeFlow_lieTrotterStepProg_ofBounded A h b
        rw [ha, hb, ← map_sub]
        exact ((listProdCLM A (List.finRange n) h (ContinuousLinearMap.id ℝ E)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hstep_norm (norm_nonneg _))
      have h1 :
          ‖step (step^[m] u₀) - step (S.realOperator ((m : ℝ) * h) u₀)‖ ≤
            (m : ℝ) * C * h ^ 2 * Real.exp (4 * M * (((m + 1 : ℕ) : ℝ) * h)) * ‖u₀‖ := by
        have hmul := (hstep_lip _ _).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
        have hexp :
            Real.exp (M * h) * Real.exp (4 * M * ((m : ℝ) * h)) ≤
              Real.exp (4 * M * (((m + 1 : ℕ) : ℝ) * h)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.2
          push_cast; nlinarith
        calc
          _ ≤ (m : ℝ) * C * h ^ 2 *
                (Real.exp (M * h) * Real.exp (4 * M * ((m : ℝ) * h))) * ‖u₀‖ := by
                linarith [hmul]
          _ ≤ _ := by gcongr
      have hS_norm :
          ‖S.realOperator ((m : ℝ) * h) u₀‖ ≤ Real.exp (M * ((m : ℝ) * h)) * ‖u₀‖ := by
        have hb := hS_bd.bound ((m : ℝ) * h) (mul_nonneg (Nat.cast_nonneg m) hh)
        rw [one_mul] at hb
        exact (S.realOperator ((m : ℝ) * h)).le_opNorm u₀ |>.trans
          (mul_le_mul_of_nonneg_right hb (norm_nonneg u₀))
      have h2 :
          ‖step (S.realOperator ((m : ℝ) * h) u₀) -
              S.realOperator h (S.realOperator ((m : ℝ) * h) u₀)‖ ≤
            C * h ^ 2 * Real.exp (4 * M * (((m + 1 : ℕ) : ℝ) * h)) * ‖u₀‖ := by
        have hloc := hstep_loc (S.realOperator ((m : ℝ) * h) u₀)
        have hexp :
            Real.exp (4 * M * h) * Real.exp (M * ((m : ℝ) * h)) ≤
              Real.exp (4 * M * (((m + 1 : ℕ) : ℝ) * h)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.2
          push_cast; nlinarith [mul_nonneg hM_nn hh]
        calc
          _ ≤ C * h ^ 2 * Real.exp (4 * M * h) * (Real.exp (M * ((m : ℝ) * h)) * ‖u₀‖) := by
                exact hloc.trans (mul_le_mul_of_nonneg_left hS_norm (by positivity))
          _ = C * h ^ 2 * (Real.exp (4 * M * h) * Real.exp (M * ((m : ℝ) * h))) * ‖u₀‖ := by
                ring
          _ ≤ _ := by gcongr
      rw [hdecomp]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      push_cast; ring
  have hN_bound := hfan N
  change ‖step^[N] u₀ - S.realOperator ((N : ℝ) * h) u₀‖ ≤ _ at hN_bound
  rw [hNh] at hN_bound
  refine hN_bound.trans_eq ?_
  calc
    (N : ℝ) * C * h ^ 2 * Real.exp (4 * M * T) * ‖u₀‖
        = C * Real.exp (4 * M * T) * ((N : ℝ) * h) * h * ‖u₀‖ := by ring
    _ = C * Real.exp (4 * M * T) * T * (T / N) * ‖u₀‖ := by rw [hNh]

/-- **Expressivity on compact sets for bounded linear generators**: if `Λ` is compact and
`x ↦ A i x`, `x ↦ u₀ x` are continuous on `Λ`, then finite Lie–Trotter programs approximate
the full coupled flow uniformly on `Λ`. -/
theorem thm_existence_ofBounded {P : Type*} [TopologicalSpace P] {n : ℕ}
    {Λ : Set P} (hΛ : IsCompact Λ)
    (A : Fin n → P → E →L[ℝ] E) (u₀ : P → E)
    (hA : ∀ i, ContinuousOn (A i) Λ) (hu₀ : ContinuousOn u₀ Λ)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ prog : List (FlowStep n),
      (∀ x ∈ Λ, composeFlow
          (fun i x' τ u ↦ (StronglyContinuousSemigroup.ofBounded (A i x')).realOperator τ u)
          x prog ∈ CompositeFlowClass
            (fun i x' τ u ↦ (StronglyContinuousSemigroup.ofBounded (A i x')).realOperator τ u)
            x) ∧
      ∀ x ∈ Λ,
        ‖composeFlow
            (fun i x' τ u ↦ (StronglyContinuousSemigroup.ofBounded (A i x')).realOperator τ u)
            x prog (u₀ x) -
          (StronglyContinuousSemigroup.ofBounded (∑ i : Fin n, A i x)).realOperator
            t (u₀ x)‖ < ε := by
  rcases Λ.eq_empty_or_nonempty with rfl | hΛ_ne
  · exact ⟨[], fun _ hx ↦ False.elim hx, fun _ hx ↦ False.elim hx⟩
  · have hM_bd : BddAbove ((fun x ↦ ∑ i : Fin n, ‖A i x‖) '' Λ) :=
      hΛ.bddAbove_image (continuousOn_finsetSum Finset.univ fun i _ ↦ (hA i).norm)
    have hC_bd :
        BddAbove ((fun x ↦ listSplitCommBound (fun i ↦ A i x) (List.finRange n) 0) '' Λ) := by
      have hC_cont : ContinuousOn
          (fun x ↦ listSplitCommBound (fun i ↦ A i x) (List.finRange n) 0) Λ := by
        have hgen : ∀ (l : List (Fin n)) (acc : P → E →L[ℝ] E),
            ContinuousOn acc Λ →
            ContinuousOn (fun x ↦ listSplitCommBound (fun i ↦ A i x) l (acc x)) Λ := by
          intro l
          induction l with
          | nil => intro _ _; simp only [listSplitCommBound]; exact continuousOn_const
          | cons i rest ih =>
            intro acc hacc
            simp only [listSplitCommBound]
            refine ContinuousOn.add ?_ (ih (fun x ↦ A i x + acc x) ((hA i).add hacc))
            have hcomm : ContinuousOn (fun x ↦ clmCommutator (A i x) (acc x)) Λ :=
              ((hA i).clm_comp hacc).sub (hacc.clm_comp (hA i))
            exact hcomm.norm.div_const 2
        exact hgen (List.finRange n) (fun _ ↦ 0) continuousOn_const
      exact hΛ.bddAbove_image hC_cont
    have hu_bd : BddAbove ((fun x ↦ ‖u₀ x‖) '' Λ) := hΛ.bddAbove_image hu₀.norm
    obtain ⟨M₀, hM₀⟩ := hM_bd
    obtain ⟨C₀, hC₀⟩ := hC_bd
    obtain ⟨U₀, hU₀⟩ := hu_bd
    set K : ℝ := max C₀ 0 * Real.exp (4 * max M₀ 0 * t) * t * max U₀ 0
    have hK_nn : 0 ≤ K := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (K * t / ε)
    let N' : ℕ := max N 1
    have hN'_pos : 0 < N' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hN'_real : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.2 hN'_pos
    have hlt_eps : K * (t / N') < ε := by
      have hN_le : (N : ℝ) ≤ N' := by exact_mod_cast le_max_left N 1
      have hKt_lt : K * t / ε < N' := hN.trans_le hN_le
      rw [div_lt_iff₀ hε] at hKt_lt
      calc
        K * (t / N') = (K * t) / N' := by ring
        _ < ε := (div_lt_iff₀ hN'_real).2 (by linarith)
    refine ⟨iteratedLieTrotterProg n N' (t / N'),
      fun x _ ↦ composeFlow_mem_compositeFlowClass _ x _, fun x hx ↦ ?_⟩
    have hloc := lieTrotter_n_ofBounded_global_error (fun i ↦ A i x) ht hN'_pos (u₀ x)
    have hxM : ∑ i : Fin n, ‖A i x‖ ≤ max M₀ 0 := (hM₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    have hxC : listSplitCommBound (fun i ↦ A i x) (List.finRange n) 0 ≤ max C₀ 0 :=
      (hC₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    have hxU : ‖u₀ x‖ ≤ max U₀ 0 := (hU₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    have heq_flow :
        composeFlow
            (fun i x' τ u ↦ (StronglyContinuousSemigroup.ofBounded (A i x')).realOperator τ u)
            x (iteratedLieTrotterProg n N' (t / N')) (u₀ x) =
          composeFlow (ofBoundedFlow fun i ↦ A i x) ()
            (iteratedLieTrotterProg n N' (t / N')) (u₀ x) := by
      have hgen : ∀ (l : List (FlowStep n)) (v : E),
          composeFlow
              (fun i x' τ u ↦ (StronglyContinuousSemigroup.ofBounded (A i x')).realOperator τ u)
              x l v =
            composeFlow (ofBoundedFlow fun i ↦ A i x) () l v := by
        intro l
        induction l with
        | nil => intro v; simp
        | cons step rest ih =>
          intro v
          simp only [composeFlow_cons]
          exact ih _
      exact hgen _ (u₀ x)
    rw [heq_flow]
    refine hloc.trans_lt (lt_of_le_of_lt ?_ hlt_eps)
    have hexp_le : Real.exp (4 * (∑ i : Fin n, ‖A i x‖) * t) ≤ Real.exp (4 * max M₀ 0 * t) := by
      apply Real.exp_le_exp.2; gcongr
    have h1 : listSplitCommBound (fun i ↦ A i x) (List.finRange n) 0 *
        Real.exp (4 * (∑ i : Fin n, ‖A i x‖) * t) * t * (t / N') * ‖u₀ x‖ ≤
        K * (t / N') := by
      have htt : 0 ≤ t / N' := div_nonneg ht hN'_real.le
      calc
        _ ≤ max C₀ 0 * Real.exp (4 * max M₀ 0 * t) * t * (t / N') * max U₀ 0 := by gcongr
        _ = K * (t / N') := by simp only [K]; ring
    exact h1

/-- Second-order `O(h²)` global convergence of Strang splitting for bounded generators
(`cor:higher_order`, concrete `p = 2` witness via `OperatorSplitting.lean`). -/
theorem cor_strang_ofBounded (A B : E →L[ℝ] E) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N)
    (u₀ : E) :
    ‖(((StronglyContinuousSemigroup.ofBounded A).strangStep
        (StronglyContinuousSemigroup.ofBounded B) (T / N)) ^ N) u₀ -
      (StronglyContinuousSemigroup.ofBounded (A + B)).realOperator T u₀‖ ≤
      (‖clmCommutator A (clmCommutator A B)‖ / 24 +
          ‖clmCommutator B (clmCommutator A B)‖ / 12) * T * (T / N) ^ 2 *
        Real.exp (2 * max (max ‖A‖ ‖B‖) (max ‖A + B‖ 0) * T) * ‖u₀‖ := by
  have hNh : (N : ℝ) * (T / N) = T := mul_div_cancel₀ T (Nat.cast_ne_zero.2 hN.ne')
  have hstr := StronglyContinuousSemigroup.norm_strangStep_ofBounded_pow_sub_le
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound A)
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound B)
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound (A + B))
    (div_nonneg hT (Nat.cast_nonneg N)) (n := N) (T := T) hNh.le u₀
  simpa only [hNh] using hstr

/-- Nested commutator operator for bounded linear generators on a real normed space. -/
def nestedCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (A : Fin n → X →L[ℝ] X) : List (Fin n) → X →L[ℝ] X
  | [] => 0
  | [i] => A i
  | i :: j :: rest => -clmCommutator (A i) (nestedCLM A (j :: rest))

private lemma nestedLieBracket_clm_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (A : Fin n → X →L[ℝ] X) (idx : List (Fin n)) (u : X) :
    nestedLieBracket (fun i x ↦ A i x) idx u = nestedCLM A idx u := by
  match idx with
  | [] => simp [nestedCLM]
  | [_] => simp [nestedCLM]
  | i :: j :: rest =>
    rw [nestedLieBracket_cons₂, nestedCLM]
    have ih : nestedLieBracket (fun k x ↦ A k x) (j :: rest) =
        fun x ↦ nestedCLM A (j :: rest) x :=
      funext (nestedLieBracket_clm_eq A (j :: rest))
    rw [ih]
    simp only [VectorField.lieBracket, (nestedCLM A (j :: rest)).hasFDerivAt.fderiv,
      (A i).hasFDerivAt.fderiv, neg_apply, clmCommutator_apply]
    abel

/-- Bounded linear generators on `TorusSobolev d s` satisfy `(R1)` (`HasCommutatorBound`) via
`clmCommutator`. -/
lemma boundedOperators_hasCommutatorBound {d n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (A : Fin n → TorusSobolev d s →L[ℝ] TorusSobolev d s) :
    HasCommutatorBound hs (fun i u ↦ A i u)
      (fun i j ↦ ‖clmCommutator (A i) (A j)‖) := by
  intro i j u
  have hvb : VectorField.lieBracket ℝ (fun x ↦ A i x) (fun x ↦ A j x) u =
      -clmCommutator (A i) (A j) u := by
    simp only [VectorField.lieBracket, (A j).hasFDerivAt.fderiv, (A i).hasFDerivAt.fderiv,
      clmCommutator_apply]
    abel
  rw [hvb, map_neg, norm_neg]
  exact (norm_toL2Embed_le hs _).trans ((clmCommutator (A i) (A j)).le_opNorm u)

/-- Bounded linear generators on `TorusSobolev d s_p` satisfy `(R3)` (`HasHigherCommutatorBound`)
at any commutator depth `p : ℕ`. -/
lemma boundedOperators_hasHigherCommutatorBound {d n : ℕ} {s_p : ℝ} (hs : 0 ≤ s_p)
    (A : Fin n → TorusSobolev d s_p →L[ℝ] TorusSobolev d s_p) (p : ℕ) :
    HasHigherCommutatorBound hs (fun i u ↦ A i u) p (fun idx ↦ ‖nestedCLM A idx‖) := by
  intro idx _ _ u
  rw [nestedLieBracket_clm_eq]
  exact (norm_toL2Embed_le hs _).trans ((nestedCLM A idx).le_opNorm u)

end BoundedSemigroupSplitting

/-! ### 3. General PDE Subflow Splitting (`thm:existence` Steps 1–3 & `cor:higher_order`) -/

section SubflowSplitting

private lemma list_map_sub_sum {α E : Type*} [AddCommGroup E] (f g : α → E) (l : List α) :
    (l.map f).sum - (l.map g).sum = (l.map fun j ↦ f j - g j).sum := by
  induction l with
  | nil => simp
  | cons j tl ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; abel

private lemma norm_list_sum_le_map {E : Type*} [SeminormedAddCommGroup E] (l : List E) :
    ‖l.sum‖ ≤ (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- **Step 1 (Local error for PDE subflows via MVT)**: if `Φ_full` solves `∂_t u = (∑ i, F i) u`
and each `Φ i` solves `∂_t v = F i v` on `[0, T]` with subflows moving at speed `O(‖v‖)` and
`F i` Lipschitz from `H^{s₀}` (`0 ≤ s₀ ≤ s`) to `L²`, then one Lie–Trotter macro-step of size `h`
incurs local `L²` error `O(h² ‖v‖_{H^s})`. -/
theorem lieTrotter_local_error_of_subflows {d n : ℕ} {s s₀ : ℝ}
    (hs₀ : 0 ≤ s₀) (hs₀s : s₀ ≤ s) {T : ℝ} (hT : 0 ≤ T)
    (F : Fin n → TorusSobolev d s → TorusL2 d)
    (Φ : Fin n → ℝ → TorusSobolev d s → TorusSobolev d s)
    (Φ_full : ℝ → TorusSobolev d s → TorusSobolev d s)
    (hfull : IsSubflowOf (hs₀.trans hs₀s) (fun u ↦ ∑ i : Fin n, F i u) Φ_full T)
    (hsub : ∀ i : Fin n, IsSubflowOf (hs₀.trans hs₀s) (F i) (Φ i) T)
    {K B ω : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hFlip : ∀ i u w, ‖F i u - F i w‖ ≤ K * ‖sobolevEmbed d hs₀s u - sobolevEmbed d hs₀s w‖)
    (hmove_full : ∀ τ ∈ Set.Icc 0 T, ∀ v : TorusSobolev d s,
      ‖sobolevEmbed d hs₀s (Φ_full τ v - v)‖ ≤ B * τ * ‖v‖)
    (hmove_sub : ∀ i, ∀ τ ∈ Set.Icc 0 T, ∀ w : TorusSobolev d s,
      ‖sobolevEmbed d hs₀s (Φ i τ w - w)‖ ≤ B * τ * ‖w‖)
    (hR2 : ∀ i, HasExactGrowth s (Φ i) T ω)
    {h : ℝ} (hh0 : 0 ≤ h) (hhT : h ≤ T) (v : TorusSobolev d s) :
    ‖toL2Embed (hs₀.trans hs₀s) (Φ_full h v) -
      toL2Embed (hs₀.trans hs₀s)
        (composeFlow (fun i (_ : Unit) t w ↦ Φ i t w) () (lieTrotterStepProg n h) v)‖ ≤
      ((n : ℝ) * K * B + (n : ℝ) ^ 2 * K * B * Real.exp ((n : ℝ) * max ω 0 * T)) *
        h ^ 2 * ‖v‖ := by
  let hs := hs₀.trans hs₀s
  let ω₀ := max ω 0
  have hω₀ : 0 ≤ ω₀ := le_max_right _ _
  have hR2' : ∀ i, ∀ w : TorusSobolev d s,
      ‖Φ i h w‖ ≤ Real.exp (ω₀ * T) * ‖w‖ := by
    intro i w
    have h1 := hR2 i h ⟨by linarith, hhT⟩ w
    rw [abs_of_nonneg hh0] at h1
    refine h1.trans ?_
    gcongr
    exact le_max_left ω 0
  have hfull_taylor :
      ‖toL2Embed hs (Φ_full h v) - toL2Embed hs v - h • ∑ i : Fin n, F i v‖ ≤
        (n : ℝ) * K * B * h ^ 2 * ‖v‖ := by
    let ψ : ℝ → TorusL2 d := fun τ ↦ toL2Embed hs (Φ_full τ v) - τ • ∑ i : Fin n, F i v
    have hderiv : ∀ τ ∈ Set.Icc 0 h,
        HasDerivWithinAt ψ ((∑ i : Fin n, F i (Φ_full τ v)) - ∑ i : Fin n, F i v)
          (Set.Icc 0 h) τ := by
      intro τ hτ
      have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.trans hhT⟩
      have hf1 := ((hfull v).2.2 τ hτT).mono (Set.Icc_subset_Icc_right hhT)
      have hf2 : HasDerivWithinAt (fun s' : ℝ ↦ s' • ∑ i : Fin n, F i v)
          ((1 : ℝ) • ∑ i : Fin n, F i v) (Set.Icc 0 h) τ :=
        (hasDerivWithinAt_id τ (Set.Icc 0 h)).smul_const (∑ i : Fin n, F i v)
      simpa only [one_smul] using hf1.fun_sub hf2
    have hbd : ∀ τ ∈ Set.Icc 0 h,
        ‖(∑ i : Fin n, F i (Φ_full τ v)) - ∑ i : Fin n, F i v‖ ≤
          (n : ℝ) * K * B * h * ‖v‖ := by
      intro τ hτ
      have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.trans hhT⟩
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i : Fin n, ‖F i (Φ_full τ v) - F i v‖ ≤ K * B * h * ‖v‖ := by
        intro i
        calc
          ‖F i (Φ_full τ v) - F i v‖
              ≤ K * ‖sobolevEmbed d hs₀s (Φ_full τ v) - sobolevEmbed d hs₀s v‖ :=
                hFlip i (Φ_full τ v) v
          _ = K * ‖sobolevEmbed d hs₀s (Φ_full τ v - v)‖ := by rw [map_sub]
          _ ≤ K * (B * τ * ‖v‖) := by gcongr; exact hmove_full τ hτT v
          _ ≤ K * (B * h * ‖v‖) := by gcongr; exact hτ.2
          _ = K * B * h * ‖v‖ := by ring
      calc
        ∑ i : Fin n, ‖F i (Φ_full τ v) - F i v‖
            ≤ ∑ _i : Fin n, (K * B * h * ‖v‖) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (n : ℝ) * K * B * h * ‖v‖ := by simp [mul_assoc]
    have hmvt := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbd ⟨le_rfl, hh0⟩ ⟨hh0, le_rfl⟩
    simp only [ψ, (hfull v).1, zero_smul, sub_zero, Real.norm_of_nonneg hh0] at hmvt
    rw [sub_right_comm] at hmvt
    simpa [mul_assoc, pow_two, mul_comm, mul_left_comm] using hmvt
  have hsingle_step : ∀ (i : Fin n) (w : TorusSobolev d s),
      ‖toL2Embed hs (Φ i h w) - toL2Embed hs w - h • F i w‖ ≤ K * B * h ^ 2 * ‖w‖ := by
    intro i w
    let ψ : ℝ → TorusL2 d := fun τ ↦ toL2Embed hs (Φ i τ w) - τ • F i w
    have hderiv : ∀ τ ∈ Set.Icc 0 h,
        HasDerivWithinAt ψ (F i (Φ i τ w) - F i w) (Set.Icc 0 h) τ := by
      intro τ hτ
      have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.trans hhT⟩
      have hf1 := ((hsub i w).2.2 τ hτT).mono (Set.Icc_subset_Icc_right hhT)
      have hf2 : HasDerivWithinAt (fun s' : ℝ ↦ s' • F i w) ((1 : ℝ) • F i w) (Set.Icc 0 h) τ :=
        (hasDerivWithinAt_id τ (Set.Icc 0 h)).smul_const (F i w)
      simpa only [one_smul] using hf1.fun_sub hf2
    have hbd : ∀ τ ∈ Set.Icc 0 h, ‖F i (Φ i τ w) - F i w‖ ≤ K * B * h * ‖w‖ := by
      intro τ hτ
      have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.trans hhT⟩
      calc
        ‖F i (Φ i τ w) - F i w‖
            ≤ K * ‖sobolevEmbed d hs₀s (Φ i τ w) - sobolevEmbed d hs₀s w‖ :=
              hFlip i (Φ i τ w) w
        _ = K * ‖sobolevEmbed d hs₀s (Φ i τ w - w)‖ := by rw [map_sub]
        _ ≤ K * (B * τ * ‖w‖) := by gcongr; exact hmove_sub i τ hτT w
        _ ≤ K * (B * h * ‖w‖) := by gcongr; exact hτ.2
        _ = K * B * h * ‖w‖ := by ring
    have hmvt := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbd ⟨le_rfl, hh0⟩ ⟨hh0, le_rfl⟩
    simp only [ψ, (hsub i w).1, zero_smul, sub_zero, Real.norm_of_nonneg hh0] at hmvt
    rw [sub_right_comm] at hmvt
    simpa [mul_assoc, pow_two, mul_comm, mul_left_comm] using hmvt
  let stepList (l : List (Fin n)) (w : TorusSobolev d s) : TorusSobolev d s :=
    composeFlow (fun i (_ : Unit) t u ↦ Φ i t u) () (l.map fun i ↦ ⟨i, h⟩) w
  have hstep_list : ∀ (l : List (Fin n)) (w : TorusSobolev d s),
      ‖toL2Embed hs (stepList l w) - toL2Embed hs w - h • (l.map fun i ↦ F i w).sum‖ ≤
        ((l.length : ℝ) ^ 2 * K * B * Real.exp ((l.length : ℝ) * ω₀ * T)) * h ^ 2 * ‖w‖ := by
    intro l
    induction l with
    | nil =>
      intro w
      simp [stepList]
    | cons i rest ih =>
      intro w
      let w₁ := Φ i h w
      have hw₁ : ‖w₁‖ ≤ Real.exp (ω₀ * T) * ‖w‖ := hR2' i w
      have hdecomp :
          toL2Embed hs (stepList (i :: rest) w) - toL2Embed hs w -
              h • ((i :: rest).map fun j ↦ F j w).sum =
            (toL2Embed hs (stepList rest w₁) - toL2Embed hs w₁ -
              h • (rest.map fun j ↦ F j w₁).sum) +
            (toL2Embed hs w₁ - toL2Embed hs w - h • F i w) +
            h • ((rest.map fun j ↦ F j w₁).sum - (rest.map fun j ↦ F j w).sum) := by
        simp only [stepList, List.map_cons, composeFlow_cons, List.sum_cons, smul_add, smul_sub]
        change toL2Embed hs (stepList rest w₁) - toL2Embed hs w -
            (h • F i w + h • (rest.map fun j ↦ F j w).sum) = _
        abel
      have hexp_ge_one : 1 ≤ Real.exp (((rest.length + 1 : ℕ) : ℝ) * ω₀ * T) := by
        rw [Real.one_le_exp_iff]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hω₀) hT
      have hterm1 :
          ‖toL2Embed hs (stepList rest w₁) - toL2Embed hs w₁ -
              h • (rest.map fun j ↦ F j w₁).sum‖ ≤
            ((rest.length : ℝ) ^ 2 * K * B *
              Real.exp (((rest.length + 1 : ℕ) : ℝ) * ω₀ * T)) * h ^ 2 * ‖w‖ := by
        refine (ih w₁).trans ?_
        have hexp : Real.exp ((rest.length : ℝ) * ω₀ * T) * Real.exp (ω₀ * T) =
            Real.exp (((rest.length + 1 : ℕ) : ℝ) * ω₀ * T) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        calc
          ((rest.length : ℝ) ^ 2 * K * B * Real.exp ((rest.length : ℝ) * ω₀ * T)) *
              h ^ 2 * ‖w₁‖
              ≤ ((rest.length : ℝ) ^ 2 * K * B * Real.exp ((rest.length : ℝ) * ω₀ * T)) *
                  h ^ 2 * (Real.exp (ω₀ * T) * ‖w‖) := by gcongr
          _ = ((rest.length : ℝ) ^ 2 * K * B *
                Real.exp (((rest.length + 1 : ℕ) : ℝ) * ω₀ * T)) * h ^ 2 * ‖w‖ := by
                rw [← hexp]; ring
      have hterm2 :
          ‖toL2Embed hs w₁ - toL2Embed hs w - h • F i w‖ ≤
            (1 * K * B * Real.exp (((rest.length + 1 : ℕ) : ℝ) * ω₀ * T)) * h ^ 2 * ‖w‖ := by
        refine (hsingle_step i w).trans ?_
        calc
          K * B * h ^ 2 * ‖w‖ = (1 * K * B * 1) * h ^ 2 * ‖w‖ := by ring
          _ ≤ (1 * K * B * Real.exp (((rest.length + 1 : ℕ) : ℝ) * ω₀ * T)) * h ^ 2 * ‖w‖ := by
                gcongr
      have hterm3 :
          ‖h • ((rest.map fun j ↦ F j w₁).sum - (rest.map fun j ↦ F j w).sum)‖ ≤
            ((rest.length : ℝ) * K * B *
              Real.exp (((rest.length + 1 : ℕ) : ℝ) * ω₀ * T)) * h ^ 2 * ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg hh0, list_map_sub_sum]
        have hlist_bd :
            ‖(rest.map fun j ↦ F j w₁ - F j w).sum‖ ≤
              (rest.length : ℝ) * (K * B * h * ‖w‖) := by
          refine (norm_list_sum_le_map _).trans ?_
          have hle : ∀ x ∈ (rest.map fun j ↦ F j w₁ - F j w).map norm,
              x ≤ K * B * h * ‖w‖ := by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
            obtain ⟨j, _, rfl⟩ := List.mem_map.1 hy
            calc
              ‖F j w₁ - F j w‖ ≤ K * ‖sobolevEmbed d hs₀s w₁ - sobolevEmbed d hs₀s w‖ :=
                hFlip j w₁ w
              _ = K * ‖sobolevEmbed d hs₀s (Φ i h w - w)‖ := by rw [map_sub]
              _ ≤ K * (B * h * ‖w‖) := by gcongr; exact hmove_sub i h ⟨hh0, hhT⟩ w
              _ = K * B * h * ‖w‖ := by ring
          calc
            ((rest.map fun j ↦ F j w₁ - F j w).map norm).sum
                ≤ ((rest.map fun j ↦ F j w₁ - F j w).map norm).length • (K * B * h * ‖w‖) :=
                  List.sum_le_length_nsmul _ _ hle
            _ = (rest.length : ℝ) * (K * B * h * ‖w‖) := by simp [nsmul_eq_mul]
        calc
          h * ‖(rest.map fun j ↦ F j w₁ - F j w).sum‖
              ≤ h * ((rest.length : ℝ) * (K * B * h * ‖w‖)) := by gcongr
          _ = ((rest.length : ℝ) * K * B * 1) * h ^ 2 * ‖w‖ := by ring
          _ ≤ ((rest.length : ℝ) * K * B *
                Real.exp (((rest.length + 1 : ℕ) : ℝ) * ω₀ * T)) * h ^ 2 * ‖w‖ := by
                gcongr
      rw [hdecomp]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      refine ((add_le_add (add_le_add hterm1 hterm2) hterm3)).trans ?_
      simp only [List.length_cons]
      have hpoly : (rest.length : ℝ) ^ 2 + 1 + (rest.length : ℝ) ≤
          ((rest.length + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      calc
        ((rest.length : ℝ) ^ 2 * K * B * Real.exp (((rest.length + 1 : ℕ) : ℝ) * ω₀ * T)) *
            h ^ 2 * ‖w‖ +
            (1 * K * B * Real.exp (((rest.length + 1 : ℕ) : ℝ) * ω₀ * T)) * h ^ 2 * ‖w‖ +
            ((rest.length : ℝ) * K * B * Real.exp (((rest.length + 1 : ℕ) : ℝ) * ω₀ * T)) *
            h ^ 2 * ‖w‖
            = ((rest.length : ℝ) ^ 2 + 1 + (rest.length : ℝ)) *
                (K * B * Real.exp (((rest.length + 1 : ℕ) : ℝ) * ω₀ * T) * h ^ 2 * ‖w‖) := by
                ring
        _ ≤ (((rest.length + 1 : ℕ) : ℝ) ^ 2) *
              (K * B * Real.exp (((rest.length + 1 : ℕ) : ℝ) * ω₀ * T) * h ^ 2 * ‖w‖) := by
              gcongr
        _ = _ := by ring
  have hstep_n := hstep_list (List.finRange n) v
  simp only [List.length_finRange, sum_map_finRange] at hstep_n
  have hcomp_eq :
      composeFlow (fun i (_ : Unit) t w ↦ Φ i t w) () (lieTrotterStepProg n h) v =
        stepList (List.finRange n) v := rfl
  rw [hcomp_eq]
  have hdiff :
      toL2Embed hs (Φ_full h v) - toL2Embed hs (stepList (List.finRange n) v) =
        (toL2Embed hs (Φ_full h v) - toL2Embed hs v - h • ∑ i : Fin n, F i v) -
        (toL2Embed hs (stepList (List.finRange n) v) - toL2Embed hs v -
          h • ∑ i : Fin n, F i v) := by
    abel
  rw [hdiff]
  refine (norm_sub_le _ _).trans ((add_le_add hfull_taylor hstep_n).trans_eq ?_)
  ring

/-- `L²`-Lipschitz stability of `composeFlow` inherited from primitive `HasL2LipschitzStability`
(`(R2)` repaired). -/
lemma l2LipschitzStability_composeFlow {d n : ℕ} {P : Type*} {s : ℝ} {hs : 0 ≤ s} {T ω : ℝ}
    {Φ : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s} {μ : P}
    (hstab : ∀ i : Fin n, HasL2LipschitzStability hs (Φ i μ) T ω)
    (prog : List (FlowStep n))
    (hdur : ∀ st ∈ prog, st.duration ∈ Set.Icc (-T) T) (u v : TorusSobolev d s) :
    ‖toL2Embed hs (composeFlow Φ μ prog u) - toL2Embed hs (composeFlow Φ μ prog v)‖ ≤
      Real.exp (ω * (prog.map fun st ↦ |st.duration|).sum) *
        ‖toL2Embed hs u - toL2Embed hs v‖ := by
  induction prog generalizing u v with
  | nil => simp
  | cons st rest ih =>
    simp only [composeFlow_cons, List.map_cons, List.sum_cons, mul_add, Real.exp_add]
    have hrest := ih (fun x hx ↦ hdur x (List.mem_cons_of_mem st hx))
      (Φ st.opIdx μ st.duration u) (Φ st.opIdx μ st.duration v)
    have hstep := hstab st.opIdx st.duration (hdur st (List.mem_cons_self ..)) u v
    calc
      _ ≤ Real.exp (ω * (rest.map fun x ↦ |x.duration|).sum) *
            ‖toL2Embed hs (Φ st.opIdx μ st.duration u) -
              toL2Embed hs (Φ st.opIdx μ st.duration v)‖ := hrest
      _ ≤ Real.exp (ω * (rest.map fun x ↦ |x.duration|).sum) *
            (Real.exp (ω * |st.duration|) * ‖toL2Embed hs u - toL2Embed hs v‖) := by
            gcongr
      _ = Real.exp (ω * |st.duration|) *
            Real.exp (ω * (rest.map fun x ↦ |x.duration|).sum) *
            ‖toL2Embed hs u - toL2Embed hs v‖ := by ring

/-- **Step 2 (Lady Windermere's fan / `cor:higher_order`)**: telescoping global error bound
for any order-`p` splitting scheme `step` (`0 ≤ p`) satisfying one-step local error `O(h^{p+1})`
and `L²`-Lipschitz stability `≤ exp(α h)`. -/
theorem ladyWindermere_fan {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (Φ_full : ℝ → TorusSobolev d s → TorusSobolev d s)
    (step : TorusSobolev d s → TorusSobolev d s)
    {h T α C p M : ℝ} (hh : 0 ≤ h) (hα : 0 ≤ α) (hC : 0 ≤ C) (hp : 0 ≤ p) (hM : 0 ≤ M)
    (u₀ : TorusSobolev d s)
    (hinit : Φ_full 0 u₀ = u₀)
    (hcocycle : ∀ m : ℕ, (m : ℝ) * h ≤ T →
      Φ_full (((m + 1 : ℕ) : ℝ) * h) = Φ_full h ∘ Φ_full ((m : ℝ) * h))
    (hstab : ∀ a b : TorusSobolev d s,
      ‖toL2Embed hs (step a) - toL2Embed hs (step b)‖ ≤
        Real.exp (α * h) * ‖toL2Embed hs a - toL2Embed hs b‖)
    (hloc : ∀ v : TorusSobolev d s,
      ‖toL2Embed hs (Φ_full h v) - toL2Embed hs (step v)‖ ≤ C * h ^ (p + 1) * ‖v‖)
    {N : ℕ} (hNT : (N : ℝ) * h ≤ T)
    (hreg : ∀ m ≤ N, ‖Φ_full ((m : ℝ) * h) u₀‖ ≤ M) :
    ‖toL2Embed hs (Φ_full ((N : ℝ) * h) u₀) - toL2Embed hs (step^[N] u₀)‖ ≤
      ((N : ℝ) * h) * Real.exp (α * ((N : ℝ) * h)) * C * h ^ p * M := by
  have hfan : ∀ m ≤ N,
      ‖toL2Embed hs (Φ_full ((m : ℝ) * h) u₀) - toL2Embed hs (step^[m] u₀)‖ ≤
        (m : ℝ) * Real.exp (α * ((m : ℝ) * h)) * C * h ^ (p + 1) * M := by
    intro m hm
    induction m with
    | zero => simp [hinit]
    | succ m ih =>
      have hm_le : m ≤ N := Nat.le_of_succ_le hm
      have hmT : (m : ℝ) * h ≤ T :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm_le) hh).trans hNT
      have hdecomp :
          toL2Embed hs (Φ_full (((m + 1 : ℕ) : ℝ) * h) u₀) -
              toL2Embed hs (step^[m + 1] u₀) =
            (toL2Embed hs (Φ_full h (Φ_full ((m : ℝ) * h) u₀)) -
              toL2Embed hs (step (Φ_full ((m : ℝ) * h) u₀))) +
            (toL2Embed hs (step (Φ_full ((m : ℝ) * h) u₀)) -
              toL2Embed hs (step (step^[m] u₀))) := by
        rw [hcocycle m hmT, Function.comp_apply, Function.iterate_succ_apply']
        abel
      have hterm1 :
          ‖toL2Embed hs (Φ_full h (Φ_full ((m : ℝ) * h) u₀)) -
              toL2Embed hs (step (Φ_full ((m : ℝ) * h) u₀))‖ ≤
            Real.exp (α * (((m + 1 : ℕ) : ℝ) * h)) * C * h ^ (p + 1) * M := by
        have hloc_m := (hloc (Φ_full ((m : ℝ) * h) u₀)).trans
          (mul_le_mul_of_nonneg_left (hreg m hm_le) (by positivity))
        have hexp_ge_one : 1 ≤ Real.exp (α * (((m + 1 : ℕ) : ℝ) * h)) :=
          Real.one_le_exp_iff.2 (mul_nonneg hα (mul_nonneg (Nat.cast_nonneg _) hh))
        calc
          _ ≤ 1 * C * h ^ (p + 1) * M := by linarith [hloc_m]
          _ ≤ Real.exp (α * (((m + 1 : ℕ) : ℝ) * h)) * C * h ^ (p + 1) * M := by gcongr
      have hterm2 :
          ‖toL2Embed hs (step (Φ_full ((m : ℝ) * h) u₀)) -
              toL2Embed hs (step (step^[m] u₀))‖ ≤
            (m : ℝ) * Real.exp (α * (((m + 1 : ℕ) : ℝ) * h)) * C * h ^ (p + 1) * M := by
        have hs_m := (hstab _ _).trans (mul_le_mul_of_nonneg_left (ih hm_le) (Real.exp_pos _).le)
        have hexp_eq :
            Real.exp (α * h) * Real.exp (α * ((m : ℝ) * h)) =
              Real.exp (α * (((m + 1 : ℕ) : ℝ) * h)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        calc
          _ ≤ (m : ℝ) * (Real.exp (α * h) * Real.exp (α * ((m : ℝ) * h))) *
                C * h ^ (p + 1) * M := by linarith [hs_m]
          _ = (m : ℝ) * Real.exp (α * (((m + 1 : ℕ) : ℝ) * h)) * C * h ^ (p + 1) * M := by
                rw [hexp_eq]
      rw [hdecomp]
      refine (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
      push_cast; ring
  refine (hfan N le_rfl).trans_eq ?_
  rw [Real.rpow_add_one' hh (by linarith : p + 1 ≠ 0)]
  ring

/-- **Corollary (`cor:higher_order`)**: an order-`p` splitting scheme (`0 ≤ p`) with uniform step
size `h = T / N` achieves global `L²` convergence `O(h^p)` over `[0, T]`. -/
theorem cor_higher_order_splitting {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (Φ_full : ℝ → TorusSobolev d s → TorusSobolev d s)
    (step : TorusSobolev d s → TorusSobolev d s)
    {T α C p M : ℝ} {N : ℕ} (hT : 0 ≤ T) (hN : 0 < N) (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hM : 0 ≤ M) (u₀ : TorusSobolev d s) (hinit : Φ_full 0 u₀ = u₀)
    (hcocycle : ∀ m : ℕ, (m : ℝ) * (T / N) ≤ T →
      Φ_full (((m + 1 : ℕ) : ℝ) * (T / N)) = Φ_full (T / N) ∘ Φ_full ((m : ℝ) * (T / N)))
    (hstab : ∀ a b : TorusSobolev d s,
      ‖toL2Embed hs (step a) - toL2Embed hs (step b)‖ ≤
        Real.exp (α * (T / N)) * ‖toL2Embed hs a - toL2Embed hs b‖)
    (hloc : ∀ v : TorusSobolev d s,
      ‖toL2Embed hs (Φ_full (T / N) v) - toL2Embed hs (step v)‖ ≤ C * (T / N) ^ (p + 1) * ‖v‖)
    (hreg : ∀ m ≤ N, ‖Φ_full ((m : ℝ) * (T / N)) u₀‖ ≤ M) :
    ‖toL2Embed hs (Φ_full T u₀) - toL2Embed hs (step^[N] u₀)‖ ≤
      T * Real.exp (α * T) * C * (T / N) ^ p * M := by
  have hNh : (N : ℝ) * (T / N) = T := mul_div_cancel₀ T (Nat.cast_ne_zero.2 hN.ne')
  have hfan := ladyWindermere_fan hs Φ_full step (div_nonneg hT (Nat.cast_nonneg N))
    hα hC hp hM u₀ hinit hcocycle hstab hloc hNh.le hreg
  simpa only [hNh] using hfan

private lemma composeFlow_unit_eq {d n : ℕ} {P : Type*} {s : ℝ}
    (Φ : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s) (x : P)
    (prog : List (FlowStep n)) (v : TorusSobolev d s) :
    composeFlow (fun i (_ : Unit) t w ↦ Φ i x t w) () prog v = composeFlow Φ x prog v := by
  induction prog generalizing v with
  | nil => simp
  | cons st rest ih => simp only [composeFlow_cons]; exact ih _

/-- **Theorem (`thm:existence`, Steps 1–3)**: for a stable split system `F = ∑ i, F i` over a
compact parameter set `Λ` with continuous solution trajectories and parameter-dependent regularity
and displacement bounds on `Λ`, finite composite flows in `CompositeFlowClass` approximate the
exact solution operator `Φ_full` uniformly on `Λ` within any `ε > 0`. Step 1 derives the
one-step local error from `F` and `IsSubflowOf` via `lieTrotter_local_error_of_subflows`, Step 2
applies `ladyWindermere_fan`, and Step 3 extracts uniform bounds over compact `Λ`
(`main.tex:1880–1895`, `1986–2025`). -/
theorem thm_existence {P : Type*} [TopologicalSpace P] {d n : ℕ} {s s₀ : ℝ}
    (hs₀ : 0 ≤ s₀) (hs₀s : s₀ ≤ s) {T : ℝ} (hT : 0 ≤ T)
    {Λ : Set P} (hΛ : IsCompact Λ)
    (u₀ : P → TorusSobolev d s)
    (F : Fin n → P → TorusSobolev d s → TorusL2 d)
    (Φ : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (Φ_full : P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (ω K B : P → ℝ)
    (hω_cont : ContinuousOn ω Λ) (hK_cont : ContinuousOn K Λ) (hB_cont : ContinuousOn B Λ)
    (hsol_cont : ContinuousOn (fun p : P × ℝ ↦ Φ_full p.1 p.2 (u₀ p.1)) (Λ ×ˢ Set.Icc 0 T))
    (hfull : ∀ x ∈ Λ,
      IsSubflowOf (hs₀.trans hs₀s) (fun u ↦ ∑ i : Fin n, F i x u) (Φ_full x) T)
    (hsub : ∀ x ∈ Λ, ∀ i : Fin n, IsSubflowOf (hs₀.trans hs₀s) (F i x) (Φ i x) T)
    (hcocycle : ∀ x ∈ Λ, ∀ {h' : ℝ} (m : ℕ), 0 ≤ h' → (m : ℝ) * h' ≤ T →
      Φ_full x (((m + 1 : ℕ) : ℝ) * h') = Φ_full x h' ∘ Φ_full x ((m : ℝ) * h'))
    (hFlip : ∀ x ∈ Λ, ∀ i u w,
      ‖F i x u - F i x w‖ ≤ K x * ‖sobolevEmbed d hs₀s u - sobolevEmbed d hs₀s w‖)
    (hmove_full : ∀ x ∈ Λ, ∀ τ ∈ Set.Icc 0 T, ∀ v : TorusSobolev d s,
      ‖sobolevEmbed d hs₀s (Φ_full x τ v - v)‖ ≤ B x * τ * ‖v‖)
    (hmove_sub : ∀ x ∈ Λ, ∀ i, ∀ τ ∈ Set.Icc 0 T, ∀ w : TorusSobolev d s,
      ‖sobolevEmbed d hs₀s (Φ i x τ w - w)‖ ≤ B x * τ * ‖w‖)
    (hR2_exact : ∀ x ∈ Λ, ∀ i : Fin n, HasExactGrowth s (Φ i x) T (ω x))
    (hR2_lip : ∀ x ∈ Λ, ∀ i : Fin n, HasL2LipschitzStability (hs₀.trans hs₀s) (Φ i x) T (ω x))
    {t ε : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hε : 0 < ε) :
    ∃ prog : List (FlowStep n),
      (∀ x ∈ Λ, composeFlow Φ x prog ∈ CompositeFlowClass Φ x) ∧
      ∀ x ∈ Λ,
        ‖toL2Embed (hs₀.trans hs₀s) (Φ_full x t (u₀ x)) -
          toL2Embed (hs₀.trans hs₀s) (composeFlow Φ x prog (u₀ x))‖ < ε := by
  let hs := hs₀.trans hs₀s
  rcases Λ.eq_empty_or_nonempty with rfl | _
  · exact ⟨[], fun _ hx ↦ False.elim hx, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨ω_sup, hω_sup⟩ := hΛ.bddAbove_image hω_cont
    obtain ⟨K_sup, hK_sup⟩ := hΛ.bddAbove_image hK_cont
    obtain ⟨B_sup, hB_sup⟩ := hΛ.bddAbove_image hB_cont
    obtain ⟨M_sup, hM_sup⟩ := (hΛ.prod isCompact_Icc).bddAbove_image hsol_cont.norm
    let ω₀ : ℝ := max ω_sup 0
    let K₀ : ℝ := max K_sup 0
    let B₀ : ℝ := max B_sup 0
    let M₀ : ℝ := max M_sup 0
    have hω₀ : 0 ≤ ω₀ := le_max_right _ _
    have hK₀ : 0 ≤ K₀ := le_max_right _ _
    have hB₀ : 0 ≤ B₀ := le_max_right _ _
    have hM₀ : 0 ≤ M₀ := le_max_right _ _
    let C_loc : ℝ :=
      (n : ℝ) * K₀ * B₀ + (n : ℝ) ^ 2 * K₀ * B₀ * Real.exp ((n : ℝ) * max ω₀ 0 * T)
    have hC_nn : 0 ≤ C_loc := by positivity
    let K_err : ℝ := t * Real.exp ((n : ℝ) * ω₀ * T) * C_loc * M₀
    have hK_err_nn : 0 ≤ K_err := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (K_err * t / ε)
    let N' : ℕ := max N 1
    have hN'_pos : 0 < N' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hN'_real : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.2 hN'_pos
    let h : ℝ := t / N'
    have hh0 : 0 ≤ h := div_nonneg ht0 hN'_real.le
    have hhT : h ≤ T := (div_le_self ht0 (by exact_mod_cast hN'_pos)).trans htT
    have hNh : (N' : ℝ) * h = t := mul_div_cancel₀ t hN'_real.ne'
    have hlt_eps : K_err * h < ε := by
      have hN_le : (N : ℝ) ≤ N' := by exact_mod_cast le_max_left N 1
      have hKt_lt : K_err * t / ε < N' := hN.trans_le hN_le
      rw [div_lt_iff₀ hε] at hKt_lt
      calc
        K_err * h = (K_err * t) / N' := by dsimp [h]; ring
        _ < ε := (div_lt_iff₀ hN'_real).2 (by linarith)
    refine ⟨iteratedLieTrotterProg n N' h,
      fun x _ ↦ composeFlow_mem_compositeFlowClass Φ x _, fun x hx ↦ ?_⟩
    have hxω : ω x ≤ ω₀ := (hω_sup ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    have hxK : K x ≤ K₀ := (hK_sup ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    have hxB : B x ≤ B₀ := (hB_sup ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    have hx_R2_exact : ∀ i : Fin n, HasExactGrowth s (Φ i x) T ω₀ := by
      intro i τ hτ u
      refine (hR2_exact x hx i τ hτ u).trans ?_
      gcongr
    have hx_R2_lip : ∀ i : Fin n, HasL2LipschitzStability hs (Φ i x) T ω₀ := by
      intro i τ hτ u v
      refine (hR2_lip x hx i τ hτ u v).trans ?_
      gcongr
    have hloc_x : ∀ v : TorusSobolev d s,
        ‖toL2Embed hs (Φ_full x h v) -
            toL2Embed hs (composeFlow Φ x (lieTrotterStepProg n h) v)‖ ≤
          C_loc * h ^ 2 * ‖v‖ := by
      intro v
      rw [← composeFlow_unit_eq Φ x (lieTrotterStepProg n h) v]
      exact lieTrotter_local_error_of_subflows hs₀ hs₀s hT (fun i u ↦ F i x u)
        (fun i τ w ↦ Φ i x τ w) (Φ_full x) (hfull x hx) (hsub x hx) hK₀ hB₀
        (fun i u w ↦ (hFlip x hx i u w).trans
          (mul_le_mul_of_nonneg_right hxK (norm_nonneg _)))
        (fun τ hτ w ↦ (hmove_full x hx τ hτ w).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxB hτ.1) (norm_nonneg _)))
        (fun i τ hτ w ↦ (hmove_sub x hx i τ hτ w).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxB hτ.1) (norm_nonneg _)))
        hx_R2_exact hh0 hhT v
    rw [composeFlow_iteratedLieTrotterProg]
    have hstep_stab : ∀ a b : TorusSobolev d s,
        ‖toL2Embed hs (composeFlow Φ x (lieTrotterStepProg n h) a) -
          toL2Embed hs (composeFlow Φ x (lieTrotterStepProg n h) b)‖ ≤
          Real.exp (((n : ℝ) * ω₀) * h) * ‖toL2Embed hs a - toL2Embed hs b‖ := by
      intro a b
      have hdur : ∀ st ∈ lieTrotterStepProg n h, st.duration ∈ Set.Icc (-T) T := by
        intro st hst
        rw [lieTrotterStepProg_def, List.mem_map] at hst
        obtain ⟨_, _, rfl⟩ := hst
        exact ⟨by linarith, hhT⟩
      have hsum : ((lieTrotterStepProg n h).map fun st ↦ |st.duration|).sum = (n : ℝ) * h := by
        rw [lieTrotterStepProg_def, List.map_map]
        simp [Function.comp_def, abs_of_nonneg hh0]
      have hl := l2LipschitzStability_composeFlow hx_R2_lip (lieTrotterStepProg n h) hdur a b
      rw [hsum] at hl
      simpa [mul_assoc, mul_left_comm, mul_comm] using hl
    have hfan := ladyWindermere_fan (p := 1) hs (Φ_full x)
      (composeFlow Φ x (lieTrotterStepProg n h))
      hh0 (mul_nonneg (Nat.cast_nonneg n) hω₀) hC_nn zero_le_one hM₀ (u₀ x)
      ((hfull x hx (u₀ x)).1)
      (fun m hm ↦ hcocycle x hx m hh0 hm)
      hstep_stab
      (fun v ↦ by
        simpa only [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using hloc_x v)
      (hNh.le.trans htT)
      (fun m hm ↦ by
        have hmT : (m : ℝ) * h ∈ Set.Icc 0 T :=
          ⟨mul_nonneg (Nat.cast_nonneg m) hh0,
            (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm) hh0).trans (hNh.le.trans htT)⟩
        exact (hM_sup ⟨(x, (m : ℝ) * h), ⟨hx, hmT⟩, rfl⟩).trans (le_max_left _ _))
    rw [hNh, Real.rpow_one] at hfan
    refine hfan.trans_lt (lt_of_le_of_lt ?_ hlt_eps)
    have hexp_le : Real.exp ((n : ℝ) * ω₀ * t) ≤ Real.exp ((n : ℝ) * ω₀ * T) := by
      apply Real.exp_le_exp.2; gcongr
    calc
      t * Real.exp ((n : ℝ) * ω₀ * t) * C_loc * h * M₀
          = (t * Real.exp ((n : ℝ) * ω₀ * t) * C_loc * M₀) * h := by ring
      _ ≤ (t * Real.exp ((n : ℝ) * ω₀ * T) * C_loc * M₀) * h := by gcongr
      _ = K_err * h := rfl

end SubflowSplitting

end Papers.arxiv_2605_00820
end
