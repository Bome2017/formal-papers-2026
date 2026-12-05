module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Garg, "Equivalence of Finite- and
   Fixed-time Stability to Asymptotic Stability", arXiv:2603.22802,
   https://arxiv.org/abs/2603.22802. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22802.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Mathematical Preliminaries for Finite- and Fixed-Time Stability (`arXiv:2603.22802`, Section II)

Formalization of Section II (`\label{sec: math prelim}`, lines 156–239) of Kunal Garg,
*"Equivalence of Finite- and Fixed-time Stability to Asymptotic Stability"* (`arXiv:2603.22802`),
built on `Papers.arxiv_2603_22802.Defs` and
`PaperLib.Analysis.ODE.{ClarkeLieDerivative,NonsmoothLaSalle}` under standard Lean axioms:

1. **System `\eqref{eq: sys}`, Filippov regularization, and unique forward solutions**:
   `IsOdeSolution.{hasDerivAt,continuousOn,shift}`, `isOdeSolution_zero`,
   `filippovRegularization_of_continuousAt`, `isFilippovSolution_iff_isOdeSolution_of_continuous`,
   `flowOfUnique_{spec,eq_of_isOdeSolution,zero_eq_zero,add}`, and
   `eq_zero_of_isOdeSolution_eq_zero_at`.
2. **Clarke regularity and set-valued Lie derivatives**:
   `isClarkeRegularAt_of_hasStrictFDerivAt`, `isClarkeRegular_of_contDiff`, and compactness,
   order-boundedness, and singleton properties of `setValuedLieDeriv`.
3. **First- and second-order nonsmooth chain rules (Cortés 2006)**:
   Lemma 1 (`\label{lemma: 1}`, `ac_and_ae_hasDerivAt_mem_setValuedLieDeriv`) and Lemma 2
   (`\label{lemma: 2}`, `ae_secondDeriv_mem_setValuedLieDeriv`).
4. **Stability implication hierarchy (Definition 1)**:
   `IsFixedTimeStable.isFiniteTimeStable`, `IsFiniteTimeStable.isGloballyAsymptoticallyStable`,
   `IsGloballyAsymptoticallyStable.isAsymptoticallyStable`,
   `IsAsymptoticallyStableOn.isLyapunovStable`, `IsAsymptoticallyStable.isLyapunovStable`,
   `IsExponentiallyStableOn.isAsymptoticallyStableOn`,
   `IsExponentiallyStable.isAsymptoticallyStable`, and
   `isLyapunovStable_iff_isGlobalLyapunovStable`.
5. **Upper-right Dini derivative and Lyapunov theorems for FTS and FxTS**:
   `upperRightDiniDeriv_eq_of_hasDerivWithinAt`, `upperRightDiniDeriv_eq_deriv_of_hasDerivAt`,
   Lemma 3 (`\label{FTS Bhat}`, `isFiniteTimeStableOn_of_dini_rpow`), and Theorem 1
   (`\label{FxTS TH}`, `isFixedTimeStable_of_dini_rpow_add`,
   `isFixedTimeStable_of_dini_rpow_add'`).
-/

public section

namespace Papers.arxiv_2603_22802

open Filter MeasureTheory Metric Set
open scoped Topology

/-! ### 1. System `\eqref{eq: sys}`, Filippov Regularization, and Forward Solutions -/

section SystemAndFilippov

/-- At strictly positive times `t > 0`, an `IsOdeSolution` has a two-sided derivative
`HasDerivAt x (f (x t)) t`. -/
theorem IsOdeSolution.hasDerivAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsOdeSolution f x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (f (x t)) t :=
  ODE.IsGlobalAutoODESol.hasDerivAt_of_pos hx ht

/-- Every `IsOdeSolution` is continuous on `Set.Ici 0`. -/
theorem IsOdeSolution.continuousOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsOdeSolution f x) :
    ContinuousOn x (Set.Ici 0) :=
  ODE.IsGlobalAutoODESol.continuousOn hx

/-- Constant zero trajectory is an `IsOdeSolution` whenever `f 0 = 0`. -/
theorem isOdeSolution_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf0 : f 0 = 0) :
    IsOdeSolution f (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin n))) :=
  ODE.isGlobalAutoODESol_const hf0

/-- Time-shifting an `IsOdeSolution` by `s ≥ 0` yields an `IsOdeSolution`. -/
theorem IsOdeSolution.shift {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsOdeSolution f x) {s : ℝ} (hs : 0 ≤ s) :
    IsOdeSolution f (fun t ↦ x (t + s)) :=
  ODE.IsGlobalAutoODESol.shift hx hs

/-- At any point of continuity of `f`, the Filippov regularization reduces to the singleton
`{f x}`. -/
theorem filippovRegularization_of_continuousAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContinuousAt f x) :
    filippovRegularization f x = {f x} :=
  ODE.filippovSet_of_continuousAt hf

/-- For a continuous vector field `f`, Filippov solutions coincide with classical forward ODE
solutions. -/
theorem isFilippovSolution_iff_isOdeSolution_of_continuous {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsFilippovSolution f x ↔ IsOdeSolution f x :=
  ODE.isFilippovSolFrom_iff_isGlobalAutoODESol_of_continuous MeasureTheory.volume hf

/-- Every classical forward ODE solution of a continuous vector field `f` is a Filippov solution.
-/
theorem isFilippovSolution_of_isOdeSolution_of_continuous {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsOdeSolution f x) :
    IsFilippovSolution f x :=
  (isFilippovSolution_iff_isOdeSolution_of_continuous hf).mpr hx

/-- Specification of `flowOfUnique`: it is an `IsOdeSolution` starting at `x₀`. -/
theorem flowOfUnique_spec {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : HasUniqueForwardSolutions f)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsOdeSolution f (flowOfUnique f hf x₀) ∧ flowOfUnique f hf x₀ 0 = x₀ :=
  (hf x₀).1.choose_spec

/-- Any `IsOdeSolution` starting at `x₀` agrees with `flowOfUnique f hf x₀` on `Set.Ici 0`. -/
theorem flowOfUnique_eq_of_isOdeSolution {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : HasUniqueForwardSolutions f)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsOdeSolution f x) (hx0 : x 0 = x₀) {t : ℝ} (ht : 0 ≤ t) :
    x t = flowOfUnique f hf x₀ t :=
  (hf x₀).2 x (flowOfUnique f hf x₀) hx hx0 (flowOfUnique_spec hf x₀).1
    (flowOfUnique_spec hf x₀).2 ht

/-- If `f 0 = 0`, the unique forward solution starting at `0` stays identically `0` on `[0, ∞)`. -/
theorem flowOfUnique_zero_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf0 : f 0 = 0) (hf : HasUniqueForwardSolutions f) {t : ℝ} (ht : 0 ≤ t) :
    flowOfUnique f hf 0 t = 0 :=
  (flowOfUnique_eq_of_isOdeSolution hf (isOdeSolution_zero hf0) rfl ht).symm

/-- Semigroup property of `flowOfUnique` for `s, t ≥ 0`. -/
theorem flowOfUnique_add {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : HasUniqueForwardSolutions f) (x₀ : EuclideanSpace ℝ (Fin n))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flowOfUnique f hf x₀ (s + t) = flowOfUnique f hf (flowOfUnique f hf x₀ s) t := by
  have hshift := (flowOfUnique_spec hf x₀).1.shift hs
  have h0 : (fun u ↦ flowOfUnique f hf x₀ (u + s)) 0 = flowOfUnique f hf x₀ s := by simp
  simpa [add_comm] using flowOfUnique_eq_of_isOdeSolution hf hshift h0 ht

/-- Under forward uniqueness and `f 0 = 0`, any `IsOdeSolution` hitting `0` at time `s ≥ 0`
remains `0` for all `t ≥ s`. -/
theorem eq_zero_of_isOdeSolution_eq_zero_at {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf0 : f 0 = 0) (huniq : HasUniqueForwardSolutions f)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsOdeSolution f x)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hxs : x s = 0) : x t = 0 := by
  have hsub : 0 ≤ t - s := sub_nonneg.mpr hst
  have hflow := flowOfUnique_eq_of_isOdeSolution huniq (hx.shift hs) (by rw [zero_add, hxs]) hsub
  rw [sub_add_cancel] at hflow
  exact hflow.trans (flowOfUnique_zero_eq_zero hf0 huniq hsub)

end SystemAndFilippov

/-! ### 2. Clarke Regularity and Set-Valued Lie Derivatives -/

section ClarkeRegularAndLieDeriv

/-- A function strictly Fréchet differentiable at `x` is Clarke regular at `x`. -/
theorem isClarkeRegularAt_of_hasStrictFDerivAt {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hV : HasStrictFDerivAt V L x) : IsClarkeRegularAt V x := by
  refine ⟨?_, (VariationalAnalysis.hasStrongDerivAt_of_hasStrictFDerivAt hV).isClarkeRegularAt⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.isLittleO.bound zero_lt_one)
  refine ⟨‖L‖ + 1, by positivity, Metric.ball x r, Metric.ball_mem_nhds x hr, fun y hy z hz ↦ ?_⟩
  have hbd : |V y - V z - L (y - z)| ≤ ‖y - z‖ := by
    have hmem : (y, z) ∈ Metric.ball (x, x) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hz)
    simpa [one_mul, Real.norm_eq_abs] using hball hmem
  have h1 : |V y - V z| ≤ |V y - V z - L (y - z)| + |L (y - z)| := by
    simpa [sub_add_cancel] using abs_add_le (V y - V z - L (y - z)) (L (y - z))
  have h2 : |L (y - z)| ≤ ‖L‖ * ‖y - z‖ := by
    simpa [Real.norm_eq_abs] using L.le_opNorm (y - z)
  linarith

/-- Every `C¹` function on `EuclideanSpace ℝ (Fin n)` is Clarke regular. -/
theorem isClarkeRegular_of_contDiff {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 1 V) :
    IsClarkeRegular V :=
  fun x ↦ isClarkeRegularAt_of_hasStrictFDerivAt
    ((hV.contDiffAt (x := x)).hasStrictFDerivAt
      ((hV.differentiable one_ne_zero x).hasFDerivAt) one_ne_zero)

/-- Nonemptiness of `setValuedLieDeriv f V x` when `V` is locally Lipschitz at `x`. -/
theorem nonempty_setValuedLieDeriv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hV : VariationalAnalysis.IsLocallyLipschitzAt V x) :
    (setValuedLieDeriv f V x).Nonempty :=
  ODE.nonempty_clarkeLieDeriv hV

/-- Compactness of `setValuedLieDeriv f V x` when `V` is locally Lipschitz at `x`. -/
theorem isCompact_setValuedLieDeriv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hV : VariationalAnalysis.IsLocallyLipschitzAt V x) :
    IsCompact (setValuedLieDeriv f V x) :=
  ODE.isCompact_clarkeLieDeriv hV

/-- Upper boundedness of `setValuedLieDeriv f V x` when `V` is locally Lipschitz at `x`. -/
theorem bddAbove_setValuedLieDeriv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hV : VariationalAnalysis.IsLocallyLipschitzAt V x) :
    BddAbove (setValuedLieDeriv f V x) :=
  ODE.bddAbove_clarkeLieDeriv hV

/-- Lower boundedness of `setValuedLieDeriv f V x` when `V` is locally Lipschitz at `x`. -/
theorem bddBelow_setValuedLieDeriv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hV : VariationalAnalysis.IsLocallyLipschitzAt V x) :
    BddBelow (setValuedLieDeriv f V x) :=
  ODE.bddBelow_clarkeLieDeriv hV

/-- At a strict Fréchet differentiability point with gradient `g`, `setValuedLieDeriv f V x`
equals the singleton `{⟪g, f x⟫_ℝ}`. -/
theorem setValuedLieDeriv_eq_singleton_of_hasStrictFDerivAt {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {g x : EuclideanSpace ℝ (Fin n)}
    (hV : HasStrictFDerivAt V (innerSL ℝ g) x) :
    setValuedLieDeriv f V x = {inner ℝ g (f x)} :=
  ODE.clarkeLieDeriv_eq_singleton_of_hasStrictFDerivAt hV

end ClarkeRegularAndLieDeriv

/-! ### 3. First- and Second-Order Nonsmooth Chain Rules (Lemmas 1 & 2) -/

section NonsmoothChainRules

/-- **Lemma 1 (`\label{lemma: 1}`, Cortés 2006, Theorem 1)**:
For any Filippov solution `x` of a continuous vector field `f` and any locally Lipschitz, Clarke
regular function `V : EuclideanSpace ℝ (Fin n) → ℝ`, the composition `V ∘ x` is locally
absolutely continuous on `[0, ∞)` and satisfies
$$\frac{d}{dt} V(x(t)) \in \tilde{L}_f V(x(t)) \quad \text{and} \quad
\frac{d}{dt} V(x(t)) \le \sup \tilde{L}_f V(x(t))$$
for almost every $t \in [0, \infty)$. -/
theorem ac_and_ae_hasDerivAt_mem_setValuedLieDeriv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsFilippovSolution f x)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsClarkeRegular V) :
    (∀ T > 0, ODE.IsAbsolutelyContinuousOn (V ∘ x) 0 T) ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici 0)),
        ∃ dV : ℝ, HasDerivAt (V ∘ x) dV t ∧
          dV ∈ setValuedLieDeriv f V (x t) ∧
          dV ≤ sSup (setValuedLieDeriv f V (x t)) :=
  ODE.ae_hasDerivAt_mem_clarkeLieDeriv_of_isFilippovSol hf hx
    (fun y ↦ (hV y).1) (fun y ↦ (hV y).2)

/-- **Lemma 2 (`\label{lemma: 2}`, Cortés 2006, Proposition 2)**:
If `x` is a Filippov solution of continuous `f`, `V` is locally Lipschitz and Clarke regular, and
`W : EuclideanSpace ℝ (Fin n) → ℝ` is locally Lipschitz and Clarke regular with
`∀ y, setValuedLieDeriv f V y = {W y}`, then $\frac{d}{dt} V(x(t)) = W(x(t))$ for all $t > 0$
(with right derivative $W(x(0))$ at $t = 0$), and for almost every $t \in [0, \infty)$,
$\frac{d^2}{dt^2} V(x(t))$ exists and satisfies
$$\frac{d^2}{dt^2} V(x(t)) \in \tilde{L}_f W(x(t)) \quad \text{and} \quad
\inf \tilde{L}_f W(x(t)) \le \frac{d^2}{dt^2} V(x(t)).$$ -/
theorem ae_secondDeriv_mem_setValuedLieDeriv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsFilippovSolution f x)
    {V W : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsClarkeRegular V) (hW : IsClarkeRegular W)
    (hVW : ∀ y, setValuedLieDeriv f V y = {W y}) :
    (∀ t ≥ 0, HasDerivWithinAt (V ∘ x) (W (x t)) (Set.Ici 0) t) ∧
    (∀ t > 0, HasDerivAt (V ∘ x) (W (x t)) t) ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici 0)),
        ∃ d2V : ℝ, HasDerivAt (fun s ↦ W (x s)) d2V t ∧
          HasDerivAt (deriv (V ∘ x)) d2V t ∧
          d2V ∈ setValuedLieDeriv f W (x t) ∧
          sInf (setValuedLieDeriv f W (x t)) ≤ d2V :=
  ODE.ae_secondDeriv_mem_clarkeLieDeriv_of_isFilippovSol hf hx
    (fun y ↦ (hV y).1) (fun y ↦ (hV y).2) (fun y ↦ (hW y).1) (fun y ↦ (hW y).2) hVW

end NonsmoothChainRules

/-! ### 4. Stability Implication Hierarchy (Definition 1) -/

section StabilityDefinitions

/-- Fixed-time stability implies global finite-time stability. -/
theorem IsFixedTimeStable.isFiniteTimeStable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (h : IsFixedTimeStable f) :
    IsFiniteTimeStable f :=
  let ⟨hlyap, T, _, _, hT, hconv⟩ := h
  ⟨isOpen_univ, mem_univ 0, hlyap, T, fun x₀ _ ↦ (hT x₀).1, fun x₀ _ ↦ hconv x₀⟩

/-- Global finite-time stability implies global asymptotic stability. -/
theorem IsFiniteTimeStable.isGloballyAsymptoticallyStable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (h : IsFiniteTimeStable f) :
    IsGloballyAsymptoticallyStable f := by
  obtain ⟨_, _, hlyap, T, _, hconv⟩ := h
  refine ⟨by simp, hlyap, fun x hx _ ↦ ?_⟩
  obtain ⟨_, hzero⟩ := hconv (x 0) (mem_univ _) x hx rfl
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨T (x 0), fun t ht ↦ (hzero t ht).symm⟩)

/-- Global asymptotic stability implies local asymptotic stability. -/
theorem IsGloballyAsymptoticallyStable.isAsymptoticallyStable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsGloballyAsymptoticallyStable f) : IsAsymptoticallyStable f := ⟨Set.univ, h⟩

/-- Asymptotic stability on a domain implies Lyapunov stability. -/
theorem IsAsymptoticallyStableOn.isLyapunovStable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (h : IsAsymptoticallyStableOn f D) :
    IsLyapunovStable f := h.2.1

/-- Local asymptotic stability implies Lyapunov stability. -/
theorem IsAsymptoticallyStable.isLyapunovStable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsAsymptoticallyStable f) : IsLyapunovStable f := let ⟨_, hD⟩ := h; hD.2.1

/-- Exponential stability on `D` implies asymptotic stability on `D`. -/
theorem IsExponentiallyStableOn.isAsymptoticallyStableOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (h : IsExponentiallyStableOn f D) :
    IsAsymptoticallyStableOn f D := by
  obtain ⟨h0, k, hk, lam, hlam, hexp⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  refine ⟨h0, fun ε hε ↦ ?_, fun x hx hxD ↦ ?_⟩
  · refine ⟨min r (ε / lam), lt_min hr (div_pos hε hlam), fun x hx hx0 t ht ↦ ?_⟩
    have hxD : x 0 ∈ D := hball (Metric.mem_ball.mpr (by
      simpa [dist_zero_right] using hx0.trans_le (min_le_left _ _)))
    have h1 := hexp x hx hxD t ht
    have h2 : Real.exp (-k * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h3 : lam * ‖x 0‖ * Real.exp (-k * t) ≤ lam * ‖x 0‖ :=
      mul_le_of_le_one_right (mul_nonneg hlam.le (norm_nonneg _)) h2
    have h4 : lam * ‖x 0‖ < ε := by
      calc lam * ‖x 0‖ < lam * (ε / lam) :=
            mul_lt_mul_of_pos_left (hx0.trans_le (min_le_right _ _)) hlam
        _ = ε := mul_div_cancel₀ ε hlam.ne'
    linarith
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦ lam * ‖x 0‖ * Real.exp (-k * t)) Filter.atTop (nhds 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-k * t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
      simpa using hexp0.const_mul (lam * ‖x 0‖)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ hexp x hx hxD t ht⟩) hlim

/-- Local exponential stability implies local asymptotic stability. -/
theorem IsExponentiallyStable.isAsymptoticallyStable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsExponentiallyStable f) : IsAsymptoticallyStable f :=
  let ⟨D, hD⟩ := h; ⟨D, hD.isAsymptoticallyStableOn⟩

/-- Equivalence between `IsLyapunovStable f` and `ODE.IsGlobalLyapunovStable f 0`. -/
theorem isLyapunovStable_iff_isGlobalLyapunovStable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsLyapunovStable f ↔ ODE.IsGlobalLyapunovStable f 0 := by
  simp [isLyapunovStable_def, ODE.isGlobalLyapunovStable_iff]

/-- Equivalence between `IsAsymptoticallyStable f` and the open-ball Definition 1
characterization: Lyapunov stability together with convergence to `0` from an open ball
`‖x 0‖ < c`. -/
theorem isAsymptoticallyStable_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsAsymptoticallyStable f ↔
      IsLyapunovStable f ∧ ∃ c > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        IsOdeSolution f x → ‖x 0‖ < c → Filter.Tendsto x Filter.atTop (nhds 0) := by
  constructor
  · rintro ⟨D, h0, hlyap, hconv⟩
    obtain ⟨c, hc, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    refine ⟨hlyap, c, hc, fun x hx hx0 ↦ hconv x hx (hball (Metric.mem_ball.mpr ?_))⟩
    simpa [dist_zero_right] using hx0
  · rintro ⟨hlyap, c, hc, hconv⟩
    refine ⟨Metric.ball 0 c, ?_, hlyap, fun x hx hx0 ↦ hconv x hx ?_⟩
    · rw [Metric.isOpen_ball.interior_eq]
      exact Metric.mem_ball_self hc
    · simpa [dist_zero_right] using Metric.mem_ball.mp hx0

/-- Equivalence between `IsExponentiallyStable f` and the open-ball Definition 1
characterization: asymptotic stability together with an exponential decay bound on an open ball
`‖x 0‖ < c`. -/
theorem isExponentiallyStable_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsExponentiallyStable f ↔
      IsAsymptoticallyStable f ∧ ∃ c > 0, ∃ k > 0, ∃ lam > 0,
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          IsOdeSolution f x → ‖x 0‖ < c → ∀ t ≥ 0,
            ‖x t‖ ≤ lam * ‖x 0‖ * Real.exp (-k * t) := by
  constructor
  · intro h
    refine ⟨h.isAsymptoticallyStable, ?_⟩
    obtain ⟨D, h0, k, hk, lam, hlam, hexp⟩ := h
    obtain ⟨c, hc, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    refine ⟨c, hc, k, hk, lam, hlam, fun x hx hx0 t ht ↦
      hexp x hx (hball (Metric.mem_ball.mpr ?_)) t ht⟩
    simpa [dist_zero_right] using hx0
  · rintro ⟨_, c, hc, k, hk, lam, hlam, hexp⟩
    refine ⟨Metric.ball 0 c, ?_, k, hk, lam, hlam, fun x hx hx0 t ht ↦ hexp x hx ?_ t ht⟩
    · rw [Metric.isOpen_ball.interior_eq]
      exact Metric.mem_ball_self hc
    · simpa [dist_zero_right] using Metric.mem_ball.mp hx0

end StabilityDefinitions

/-! ### 5. Upper-Right Dini Derivative, Lemma 3 (FTS), and Theorem 1 (FxTS) -/

section DiniComparisonAndLyapunov

/-- When `g` has a right-hand derivative `g'` within `Set.Ici t` at `t`,
`upperRightDiniDeriv g t = (g' : EReal)`. -/
theorem upperRightDiniDeriv_eq_of_hasDerivWithinAt {g : ℝ → ℝ} {g' t : ℝ}
    (hg : HasDerivWithinAt g g' (Set.Ici t) t) : upperRightDiniDeriv g t = (g' : EReal) :=
  ODE.upperRightDini_eq_of_hasDerivWithinAt hg

/-- When `g` is differentiable at `t` with derivative `g'`,
`upperRightDiniDeriv g t = (g' : EReal)`. -/
theorem upperRightDiniDeriv_eq_deriv_of_hasDerivAt {g : ℝ → ℝ} {g' t : ℝ}
    (hg : HasDerivAt g g' t) : upperRightDiniDeriv g t = (g' : EReal) :=
  ODE.upperRightDini_eq_deriv_of_hasDerivAt hg

private lemma upperRightDini_comp_eq_zero_of_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf0 : f 0 = 0) (huniq : HasUniqueForwardSolutions f)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV0 : V 0 = 0)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsOdeSolution f x)
    {t : ℝ} (ht : 0 ≤ t) (hxt : x t = 0) :
    Real.upperRightDini (V ∘ x) t = 0 := by
  have hzero : ∀ s ∈ Set.Ici t, (V ∘ x) s = 0 := fun s hs ↦ by
    simp [Function.comp_apply, eq_zero_of_isOdeSolution_eq_zero_at hf0 huniq hx ht hs hxt, hV0]
  have hd : HasDerivWithinAt (V ∘ x) 0 (Set.Ici t) t :=
    (hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)).congr hzero (hzero t le_rfl)
  simpa using ODE.upperRightDini_eq_of_hasDerivWithinAt hd

/-- **Lemma 3 (`\label{FTS Bhat}`, Bhat & Bernstein 2000, Theorem 4.2)**:
If $f(0) = 0$, forward solutions of $\dot{x} = f(x)$ are unique, and there exist a continuous
positive definite Lyapunov function $V : D \to \mathbb{R}$ on a neighborhood $D$ of $0$,
constants $c > 0$, $\alpha \in (0, 1)$, and an open neighborhood $V_{\mathrm{nbhd}} \subseteq D$
of $0$ such that
$$D^+ V(x(t)) + c V(x(t))^\alpha \le 0 \quad
  \text{whenever } x(t) \in V_{\mathrm{nbhd}} \setminus \{0\},$$
then the origin is finite-time stable on an open sublevel neighborhood
$U \subseteq V_{\mathrm{nbhd}}$ of $0$ with settling-time function satisfying
$$T(x_0) \le \frac{V(x_0)^{1 - \alpha}}{c(1 - \alpha)}.$$ -/
theorem isFiniteTimeStableOn_of_dini_rpow {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf0 : f 0 = 0) (huniq : HasUniqueForwardSolutions f)
    {D V_nbhd : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_cont : ContinuousOn V D) (hV0 : V 0 = 0) (hV_pos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    (hV_nbhd_open : IsOpen V_nbhd) (hV_nbhd_zero : (0 : EuclideanSpace ℝ (Fin n)) ∈ V_nbhd)
    (hV_nbhd_sub : V_nbhd ⊆ D)
    (hdini : ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x →
      ∀ t ≥ 0, x t ∈ V_nbhd \ {0} →
        upperRightDiniDeriv (V ∘ x) t + ((c * (V (x t)) ^ α : ℝ) : EReal) ≤ 0) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)), U ⊆ V_nbhd ∧ IsFiniteTimeStableOn f U ∧
      ∃ T : EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ x₀ ∈ U, 0 ≤ T x₀ ∧ T x₀ ≤ (V x₀) ^ (1 - α) / (c * (1 - α))) ∧
        ∀ x₀ ∈ U, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          IsOdeSolution f x → x 0 = x₀ →
            Filter.Tendsto x (nhdsWithin (T x₀) (Set.Ici 0)) (nhds 0) ∧ ∀ t ≥ T x₀, x t = 0 := by
  have hdini_all : ∀ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalAutoODESol f x →
      ∀ t ≥ 0, x t ∈ V_nbhd →
        Real.upperRightDini (V ∘ x) t + ((c * (V (x t)) ^ α : ℝ) : EReal) ≤ 0 := by
    intro x hx t ht hxt
    by_cases h0 : x t = 0
    · rw [upperRightDini_comp_eq_zero_of_eq_zero hf0 huniq hV0 hx ht h0, h0, hV0,
        Real.zero_rpow hα0.ne', mul_zero, EReal.coe_zero, zero_add]
    · exact hdini x hx t ht ⟨hxt, h0⟩
  obtain ⟨U, hU_open, h0_U, hU_sub, hstab, T, _, _, hT_bd, hconv⟩ :=
    ODE.exists_settlingTime_of_upperRightDini_rpow hV_nbhd_open hV_nbhd_zero
      (hV_cont.mono hV_nbhd_sub) hV0 (fun z hz hzne ↦ hV_pos z (hV_nbhd_sub hz) hzne)
      hc hα0 hα1 hdini_all
  have hT_conv : ∀ x₀ ∈ U, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      IsOdeSolution f x → x 0 = x₀ →
        Filter.Tendsto x (nhdsWithin (T x₀) (Set.Ici 0)) (nhds 0) ∧ ∀ t ≥ T x₀, x t = 0 := by
    intro x₀ hx₀ x hx hx0
    have hzero : ∀ t ≥ T x₀, x t = 0 := by
      simpa [hx0] using (hconv x hx (hx0.symm ▸ hx₀)).2
    have hcont := (hx.continuousOn (T x₀) (hT_bd x₀ hx₀).1).tendsto
    rw [hzero (T x₀) le_rfl] at hcont
    exact ⟨hcont, hzero⟩
  exact ⟨U, hU_sub, ⟨hU_open, h0_U, isLyapunovStable_iff_isGlobalLyapunovStable.mpr hstab, T,
    fun x₀ hx₀ ↦ (hT_bd x₀ hx₀).1, hT_conv⟩, T, hT_bd, hT_conv⟩

/-- **Theorem 1 (`\label{FxTS TH}`, Polyakov 2012, Lemma 1)**:
If $f(0) = 0$, forward solutions of $\dot{x} = f(x)$ are unique, and there exists a continuous,
positive definite Lyapunov function $V : \mathbb{R}^n \to \mathbb{R}$ satisfying
$$D^+ V(x(t)) \le -a V(x(t))^p - b V(x(t))^q \quad \text{whenever } x(t) \ne 0,$$
with $a, b > 0$, $0 < p < 1$, and $q > 1$, then the origin is fixed-time stable with settling-time
function bounded uniformly by
$$T(x_0) \le \frac{1}{a(1 - p)} + \frac{1}{b(q - 1)}.$$ -/
theorem isFixedTimeStable_of_dini_rpow_add {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf0 : f 0 = 0) (huniq : HasUniqueForwardSolutions f)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV_cont : Continuous V) (hV0 : V 0 = 0)
    (hV_pos : ∀ x, x ≠ 0 → 0 < V x)
    {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q)
    (hdini : ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x →
      ∀ t ≥ 0, x t ≠ 0 →
        upperRightDiniDeriv (V ∘ x) t ≤
          ((-a * (V (x t)) ^ p - b * (V (x t)) ^ q : ℝ) : EReal)) :
    IsLyapunovStable f ∧
      ∃ T : EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ x₀, 0 ≤ T x₀ ∧ T x₀ ≤ 1 / (a * (1 - p)) + 1 / (b * (q - 1))) ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          IsOdeSolution f x → x 0 = x₀ →
            Filter.Tendsto x (nhdsWithin (T x₀) (Set.Ici 0)) (nhds 0) ∧ ∀ t ≥ T x₀, x t = 0 := by
  have hdini_all : ∀ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalAutoODESol f x →
      ∀ t ≥ 0, Real.upperRightDini (V ∘ x) t ≤
        ((-a * (V (x t)) ^ p - b * (V (x t)) ^ q : ℝ) : EReal) := by
    intro x hx t ht
    by_cases h0 : x t = 0
    · rw [upperRightDini_comp_eq_zero_of_eq_zero hf0 huniq hV0 hx ht h0, h0, hV0,
        Real.zero_rpow hp0.ne', Real.zero_rpow (by linarith)]
      simp
    · exact hdini x hx t ht h0
  obtain ⟨_, hstab, hT_nn, hreach⟩ :=
    ODE.isGloballyFixedTimeStableWithin_of_upperRightDini_rpow_add
      (ODE.isEquilibriumPt_iff.mpr hf0) hV_cont hV0 hV_pos ha hb hp0 hp1 hq1 hdini_all
  let T : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 1 / (a * (1 - p)) + 1 / (b * (q - 1))
  refine ⟨isLyapunovStable_iff_isGlobalLyapunovStable.mpr hstab, T,
    fun _ ↦ ⟨hT_nn, le_rfl⟩, fun x₀ x hx _ ↦ ?_⟩
  have hzero : ∀ t ≥ T x₀, x t = 0 := fun t ht ↦ hreach x hx t ht
  have hcont := (hx.continuousOn (T x₀) hT_nn).tendsto
  rw [hzero (T x₀) le_rfl] at hcont
  exact ⟨hcont, hzero⟩

/-- Theorem 1 packaged directly in terms of `IsFixedTimeStable`. -/
theorem isFixedTimeStable_of_dini_rpow_add' {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf0 : f 0 = 0) (huniq : HasUniqueForwardSolutions f)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV_cont : Continuous V) (hV0 : V 0 = 0)
    (hV_pos : ∀ x, x ≠ 0 → 0 < V x)
    {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q)
    (hdini : ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x →
      ∀ t ≥ 0, x t ≠ 0 →
        upperRightDiniDeriv (V ∘ x) t ≤
          ((-a * (V (x t)) ^ p - b * (V (x t)) ^ q : ℝ) : EReal)) :
    IsFixedTimeStable f := by
  obtain ⟨hlyap, T, hT, hconv⟩ :=
    isFixedTimeStable_of_dini_rpow_add hf0 huniq hV_cont hV0 hV_pos ha hb hp0 hp1 hq1 hdini
  exact ⟨hlyap, T, 1 / (a * (1 - p)) + 1 / (b * (q - 1)),
    add_pos (one_div_pos.mpr (mul_pos ha (sub_pos.mpr hp1)))
      (one_div_pos.mpr (mul_pos hb (sub_pos.mpr hq1))), hT, hconv⟩

end DiniComparisonAndLyapunov

end Papers.arxiv_2603_22802
