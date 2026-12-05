module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanjian Zhou, Taiji Suzuki, "On the
   Complexity of Finding Stationary Points of p-th Order Hölder Smooth Functions in One
   Dimension", arXiv:2610.16295 (v1), https://arxiv.org/abs/2610.16295. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16295.Defs
public import Papers.arxiv_2610_16295.Normalization
public import Papers.arxiv_2610_16295.QueryProg
public import Papers.arxiv_2610_16295.Interpolation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Deterministic Zeroth-Order Upper Bound via Bisection and Secant Certificates

Deterministic function-value query complexity upper bound for finding $\varepsilon$-stationary
points of one-dimensional $p$-th order Hölder smooth functions under standard Lean axioms,
formalized from Section 7 and Appendix F.2 of Huanjian Zhou and Taiji Suzuki, *On the Complexity
of Finding Stationary Points of $p$-th Order Hölder Smooth Functions in One Dimension*
(`arXiv:2610.16295v1`, `arxiv.tex`).

## Main declarations

- `secantStepLen`, `valueDerivEstTree`, `valueDerivEstTree_spec`: interpolation step length
  $h_\varepsilon = (\varepsilon / (8 a_r))^{1 / (r + \beta_r - 1)}$ and $O_r(1)$-query value-based
  derivative estimator $D(x)$ approximating $f'(x)$ within $\varepsilon / 8$.
- `secantTermTree`, `secantTermTree_spec`: terminal polynomial derivative crossing step on $[a, b]$
  when $b - a \le h_\varepsilon$.
- `secantLoopTree`, `secantFuel`, `div_two_pow_secantFuel_le`, `secantCoreTree`,
  `zerothOrderNormTree`, `zerothOrderNormConst`: adaptive secant-and-sign bisection tree on
  $[0, 4 / \varepsilon]$ with origin reflection wrapper, universal
  $O_{r, \beta_r}(1 + \log(1 / \varepsilon))$ query-cost bound (`runCost_zerothOrderNormTree_le`),
  and normalized stationarity guarantee (`zerothOrderNormTree_correct`).
- `zerothOrderUpperConst`, `detQueryComplexity_oracle0_le_zerothOrderUpperConst`,
  `deterministic_zeroth_order_upper_bound`, `deterministic_zeroth_order_upper_bound_uniform`,
  `deterministic_zeroth_order_upper_bound_toReal`,
  `deterministic_zeroth_order_upper_bound_oracles`,
  `deterministic_zeroth_order_upper_bound_Icc`: general-parameter logarithmic complexity upper
  bounds for `oracle0`, `oracle01`, `oracle0ToP p`, and `randQueryComplexity`.

## Source correspondence

- `arxiv.tex`, Section 7 (lines 1646–1786) and Appendix F.2
  (`app:function-value-upper`, lines 2750–2866): derivative estimator $D(x)$ (lines 1712–1718,
  2758–2774), Algorithm `SecantSearch` (`alg:secant-search`, lines 1720–1749, 2775–2845), and
  Theorem `thm:deterministic-zeroth-order-upper` (lines 1655–1675, 2846–2866).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16295

/-! ### Value-Based Derivative Estimator -/

section DerivativeEstimator

/-- Interpolation step length $h_\varepsilon := (\varepsilon / (8 a_r))^{1 / (r + \beta_r - 1)}$
for value-based derivative estimation and terminal bisection termination. -/
noncomputable def secantStepLen (r : ℕ) (βr ε : ℝ) : ℝ :=
  (ε / (8 * valueInterpConst r)) ^ (1 / ((r : ℝ) + βr - 1))

/-- Definitional unfolding of `secantStepLen`. -/
theorem secantStepLen_def (r : ℕ) (βr ε : ℝ) :
    secantStepLen r βr ε = (ε / (8 * valueInterpConst r)) ^ (1 / ((r : ℝ) + βr - 1)) := by rfl

/-- Positivity of `secantStepLen r βr ε` whenever `0 < ε`. -/
theorem secantStepLen_pos {r : ℕ} {βr ε : ℝ} (hε : 0 < ε) : 0 < secantStepLen r βr ε := by
  rw [secantStepLen_def]
  have har : 0 < valueInterpConst r := valueInterpConst_pos r
  exact Real.rpow_pos_of_pos (div_pos hε (by positivity)) _

/-- Exact calibration identity $a_r h_\varepsilon^{r + \beta_r - 1} = \varepsilon / 8$ for
`1 ≤ r`, `0 < βr`, and `0 < ε`. -/
theorem valueInterpConst_mul_secantStepLen_rpow {r : ℕ} {βr ε : ℝ}
    (hr : 1 ≤ r) (hβ : 0 < βr) (hε : 0 < ε) :
    valueInterpConst r * (secantStepLen r βr ε) ^ ((r : ℝ) + βr - 1) = ε / 8 := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hα : (r : ℝ) + βr - 1 ≠ 0 := by linarith
  have har : 0 < valueInterpConst r := valueInterpConst_pos r
  have hbase : 0 ≤ ε / (8 * valueInterpConst r) := div_nonneg hε.le (by positivity)
  rw [secantStepLen_def, ← Real.rpow_mul hbase, one_div_mul_cancel hα, Real.rpow_one]
  field_simp [har.ne']

/-- Deterministic value-query subroutine evaluating `approxValueTree` on
`[x, x + secantStepLen r βr ε]` and returning the pair `(Q(x), Q'(x))` of function value and
estimated derivative at `x`. -/
noncomputable def valueDerivEstTree (r : ℕ) (βr ε x : ℝ) : QueryTree ℝ (ℝ × ℝ) :=
  (approxValueTree r x (x + secantStepLen r βr ε)).map
    (fun Q ↦ (Q.eval x, (Polynomial.derivative Q).eval x))

/-- Definitional unfolding of `valueDerivEstTree`. -/
theorem valueDerivEstTree_def (r : ℕ) (βr ε x : ℝ) :
    valueDerivEstTree r βr ε x =
      (approxValueTree r x (x + secantStepLen r βr ε)).map
        (fun Q ↦ (Q.eval x, (Polynomial.derivative Q).eval x)) := by rfl

/-- `valueDerivEstTree r βr ε x` uses `max (r + 1) 3` oracle queries against any oracle. -/
@[simp, grind =]
theorem runCost_valueDerivEstTree (r : ℕ) (βr ε x : ℝ) (o : ℝ → ℝ) :
    (valueDerivEstTree r βr ε x).runCost o = max (r + 1) 3 := by simp [valueDerivEstTree_def]

/-- For `1 ≤ r` and `0 < ε`, the first component returned by `valueDerivEstTree r βr ε x` against
any oracle `o` equals `o x`. -/
@[simp, grind =]
theorem fst_runOut_valueDerivEstTree {r : ℕ} (hr : 1 ≤ r) {βr ε : ℝ} (hε : 0 < ε)
    (x : ℝ) (o : ℝ → ℝ) :
    ((valueDerivEstTree r βr ε x).runOut o).1 = o x := by
  have hxlt : x < x + secantStepLen r βr ε := lt_add_of_pos_right x (secantStepLen_pos hε)
  simpa [valueDerivEstTree_def] using ((approxValueTree_spec hr hxlt).1 o).2.1

/-- Complete specification of `valueDerivEstTree`: against any oracle `o`, it issues
`max (r + 1) 3` queries and records `o x` in its first output coordinate; against `oracle0 f` for
`C^r` functions with unit `βr`-Hölder `r`-th derivative seminorm, its second coordinate estimates
`deriv f x` within `ε / 8`. -/
theorem valueDerivEstTree_spec {r : ℕ} (hr : 1 ≤ r) {βr : ℝ} (hβ : 0 < βr ∧ βr ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∀ o : ℝ → ℝ,
      (valueDerivEstTree r βr ε x).runCost o = max (r + 1) 3 ∧
        ((valueDerivEstTree r βr ε x).runOut o).1 = o x) ∧
    (∀ f : ℝ → ℝ, ContDiff ℝ r f →
      (∀ u v : ℝ, |iteratedDeriv r f u - iteratedDeriv r f v| ≤ |u - v| ^ βr) →
      ((valueDerivEstTree r βr ε x).runOut (oracle0 f)).1 = f x ∧
        |((valueDerivEstTree r βr ε x).runOut (oracle0 f)).2 - deriv f x| ≤ ε / 8) := by
  refine ⟨fun o ↦ ⟨runCost_valueDerivEstTree r βr ε x o,
      fst_runOut_valueDerivEstTree hr hε x o⟩, fun f hf hhold ↦ ?_⟩
  refine ⟨by simpa using fst_runOut_valueDerivEstTree hr hε x (oracle0 f), ?_⟩
  have hxlt : x < x + secantStepLen r βr ε := lt_add_of_pos_right x (secantStepLen_pos hε)
  have herr := (approxValueTree_spec hr hxlt).2 hβ f hf hhold x ⟨le_rfl, hxlt.le⟩
  rw [show x + secantStepLen r βr ε - x = secantStepLen r βr ε by ring,
    valueInterpConst_mul_secantStepLen_rpow hr hβ.1 hε] at herr
  rw [valueDerivEstTree_def, QueryTree.runOut_map]
  dsimp only
  rwa [abs_sub_comm]

private lemma isEpsStationary_of_abs_est_le {ε : ℝ} {f : ℝ → ℝ} {x d : ℝ}
    (herr : |d - deriv f x| ≤ ε / 8) (hd : |d| ≤ 3 * ε / 4) (hε : 0 < ε) :
    IsEpsStationary ε f x := by
  rw [isEpsStationary_iff]
  have h1 : |deriv f x - d| ≤ ε / 8 := by rwa [abs_sub_comm]
  have h2 : |deriv f x| ≤ |deriv f x - d| + |d| := by
    simpa only [sub_add_cancel] using abs_add_le (deriv f x - d) d
  linarith

end DerivativeEstimator

/-! ### Secant Bisection Algorithm (`SecantSearch`) -/

section SecantSearch

/-- Terminal polynomial root-extraction step on `[a, b]`: queries `approxValueTree r a b` and
returns the infimum of `{z ∈ [a, b] | -(ε / 2) ≤ Q'(z)}`. -/
noncomputable def secantTermTree (r : ℕ) (ε a b : ℝ) : QueryTree ℝ ℝ :=
  (approxValueTree r a b).map fun Q ↦
    sInf {z ∈ Set.Icc a b | -(ε / 2) ≤ (Polynomial.derivative Q).eval z}

/-- Definitional unfolding of `secantTermTree`. -/
theorem secantTermTree_def (r : ℕ) (ε a b : ℝ) :
    secantTermTree r ε a b =
      (approxValueTree r a b).map fun Q ↦
        sInf {z ∈ Set.Icc a b | -(ε / 2) ≤ (Polynomial.derivative Q).eval z} := by rfl

/-- `secantTermTree r ε a b` uses `max (r + 1) 3` queries against any oracle `o`. -/
@[simp, grind =]
theorem runCost_secantTermTree (r : ℕ) (ε a b : ℝ) (o : ℝ → ℝ) :
    (secantTermTree r ε a b).runCost o = max (r + 1) 3 := by simp [secantTermTree_def]

/-- Correctness of the terminal polynomial crossing step: on `[a, b]` with `a < b` and
`b - a ≤ secantStepLen r βr ε`, if `deriv f a < -(5 * ε / 8)` and either `5 * ε / 8 < deriv f b`
or `(f b - f a) / (b - a) ≥ -(ε / 4)`, then `secantTermTree` returns `z ∈ [a, b]` where the
interpolant derivative equals `-(ε / 2)` and `|deriv f z| ≤ 5 * ε / 8 < ε`. -/
theorem secantTermTree_spec {r : ℕ} (hr : 1 ≤ r) {βr : ℝ} (hβ : 0 < βr ∧ βr ≤ 1)
    {ε : ℝ} (hε : 0 < ε) {a b : ℝ} (hab : a < b) (hlen : b - a ≤ secantStepLen r βr ε)
    {f : ℝ → ℝ} (hf : ContDiff ℝ r f)
    (hhold : ∀ u v : ℝ, |iteratedDeriv r f u - iteratedDeriv r f v| ≤ |u - v| ^ βr)
    (hfa : deriv f a < -(5 * ε / 8))
    (hcert : 5 * ε / 8 < deriv f b ∨ -(ε / 4) ≤ (f b - f a) / (b - a)) :
    let z := (secantTermTree r ε a b).runOut (oracle0 f)
    z ∈ Set.Icc a b ∧
      (Polynomial.derivative ((approxValueTree r a b).runOut (oracle0 f))).eval z = -(ε / 2) ∧
      |deriv f z| ≤ 5 * ε / 8 ∧
      IsEpsStationary ε f z := by
  set Q : Polynomial ℝ := (approxValueTree r a b).runOut (oracle0 f)
  set P : Polynomial ℝ := Polynomial.derivative Q
  have hspec := approxValueTree_spec hr hab
  have hQa : Q.eval a = f a := by simpa [Q] using (hspec.1 (oracle0 f)).2.1
  have hQb : Q.eval b = f b := by simpa [Q] using (hspec.1 (oracle0 f)).2.2
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hα : 0 < (r : ℝ) + βr - 1 := by linarith [hβ.1]
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hP_err : ∀ x ∈ Set.Icc a b, |deriv f x - P.eval x| ≤ ε / 8 := fun x hx ↦ by
    refine (hspec.2 hβ f hf hhold x hx).trans ?_
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hba_pos.le hlen hα.le)
      (valueInterpConst_pos r).le).trans_eq (valueInterpConst_mul_secantStepLen_rpow hr hβ.1 hε)
  have hPa_lt : P.eval a < -(ε / 2) := by
    linarith [(abs_sub_le_iff.mp (hP_err a ⟨le_rfl, hab.le⟩)).2]
  have hex_ge : ∃ x₁ ∈ Set.Icc a b, -(ε / 2) ≤ P.eval x₁ := by
    rcases hcert with hfb | hsec
    · exact ⟨b, ⟨hab.le, le_rfl⟩, by linarith [(abs_sub_le_iff.mp (hP_err b ⟨hab.le, le_rfl⟩)).1]⟩
    · by_contra! hlt
      have hP_int : IntervalIntegrable (fun x ↦ P.eval x) MeasureTheory.volume a b :=
        P.continuous.intervalIntegrable a b
      have hftc : ∫ x in a..b, P.eval x = Q.eval b - Q.eval a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Q.hasDerivAt x) hP_int
      have hint_le : ∫ x in a..b, P.eval x ≤ ∫ _ in a..b, -(ε / 2) :=
        intervalIntegral.integral_mono_on hab.le hP_int intervalIntegrable_const
          (fun x hx ↦ (hlt x hx).le)
      have hconst : (∫ _ in a..b, -(ε / 2)) = (b - a) * (-(ε / 2)) := by simp [smul_eq_mul]; ring
      rw [hftc, hQb, hQa, hconst] at hint_le
      nlinarith [(le_div_iff₀ hba_pos).mp hsec]
  set S : Set ℝ := {z ∈ Set.Icc a b | -(ε / 2) ≤ P.eval z}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage P.continuous)
  obtain ⟨x₁, hx₁_mem, hx₁_ge⟩ := hex_ge
  have hS_bdd : BddBelow S := ⟨a, fun _ hz ↦ hz.1.1⟩
  have hz_mem_S : sInf S ∈ S := hS_closed.csInf_mem ⟨x₁, hx₁_mem, hx₁_ge⟩ hS_bdd
  dsimp only
  rw [show (secantTermTree r ε a b).runOut (oracle0 f) = sInf S by
    simp [secantTermTree_def, S, P, Q]]
  have hz_Icc : sInf S ∈ Set.Icc a b := hz_mem_S.1
  have hz_eq : P.eval (sInf S) = -(ε / 2) := by
    by_contra hne
    have hgt : -(ε / 2) < P.eval (sInf S) := lt_of_le_of_ne hz_mem_S.2 (Ne.symm hne)
    set y : ℝ := (-(ε / 2) + P.eval (sInf S)) / 2
    have hy_mem : y ∈ Set.Icc (P.eval a) (P.eval (sInf S)) :=
      ⟨by dsimp only [y]; linarith, by dsimp only [y]; linarith⟩
    obtain ⟨w, hw_Icc, hw_eq⟩ := intermediate_value_Icc hz_Icc.1 P.continuous.continuousOn hy_mem
    dsimp only at hw_eq
    have hw_S : w ∈ S :=
      ⟨⟨hw_Icc.1, hw_Icc.2.trans hz_Icc.2⟩, by rw [hw_eq]; dsimp only [y]; linarith⟩
    rw [le_antisymm hw_Icc.2 (csInf_le hS_bdd hw_S)] at hw_eq
    dsimp only [y] at hw_eq; linarith
  have hfz_le : |deriv f (sInf S)| ≤ 5 * ε / 8 := by
    have herr := hP_err (sInf S) hz_Icc
    have htri :
        |deriv f (sInf S)| ≤ |deriv f (sInf S) - P.eval (sInf S)| + |P.eval (sInf S)| := by
      simpa only [sub_add_cancel] using
        abs_add_le (deriv f (sInf S) - P.eval (sInf S)) (P.eval (sInf S))
    have hPabs : |P.eval (sInf S)| = ε / 2 := by rw [hz_eq, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  exact ⟨hz_Icc, hz_eq, hfz_le, isEpsStationary_iff.mpr (by linarith)⟩

/-- Adaptive bisection loop of `SecantSearch`: maintains `[a, b]` together with cached endpoint
values `(va, vb)` and derivative estimates `(da, db)`, halving the active interval via sign or
secant-slope selection until `b - a ≤ secantStepLen r βr ε` (or `fuel = 0`), then extracting a
terminal polynomial root via `secantTermTree`. -/
noncomputable def secantLoopTree (r : ℕ) (βr ε : ℝ) :
    ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → QueryTree ℝ ℝ
  | 0, a, b, _, _, _, _ => secantTermTree r ε a b
  | k + 1, a, b, va, da, vb, db =>
    if b - a ≤ secantStepLen r βr ε then secantTermTree r ε a b
    else
      let c : ℝ := (a + b) / 2
      (valueDerivEstTree r βr ε c).bind fun p ↦
        if |p.2| ≤ 3 * ε / 4 then .ret c
        else if 3 * ε / 4 < p.2 then secantLoopTree r βr ε k a c va da p.1 p.2
        else if 3 * ε / 4 < db then secantLoopTree r βr ε k c b p.1 p.2 vb db
        else if va + vb ≤ 2 * p.1 then secantLoopTree r βr ε k a c va da p.1 p.2
        else secantLoopTree r βr ε k c b p.1 p.2 vb db

/-- Base-case unfolding of `secantLoopTree` at `fuel = 0`. -/
@[simp, grind =]
theorem secantLoopTree_zero (r : ℕ) (βr ε a b va da vb db : ℝ) :
    secantLoopTree r βr ε 0 a b va da vb db = secantTermTree r ε a b := by rfl

/-- Successor-step unfolding of `secantLoopTree` at `fuel = k + 1`. -/
theorem secantLoopTree_succ (r : ℕ) (βr ε : ℝ) (k : ℕ) (a b va da vb db : ℝ) :
    secantLoopTree r βr ε (k + 1) a b va da vb db =
      if b - a ≤ secantStepLen r βr ε then secantTermTree r ε a b
      else
        let c : ℝ := (a + b) / 2
        (valueDerivEstTree r βr ε c).bind fun p ↦
          if |p.2| ≤ 3 * ε / 4 then .ret c
          else if 3 * ε / 4 < p.2 then secantLoopTree r βr ε k a c va da p.1 p.2
          else if 3 * ε / 4 < db then secantLoopTree r βr ε k c b p.1 p.2 vb db
          else if va + vb ≤ 2 * p.1 then secantLoopTree r βr ε k a c va da p.1 p.2
          else secantLoopTree r βr ε k c b p.1 p.2 vb db := by rfl

/-- Against every oracle `o : ℝ → ℝ`, `secantLoopTree` with budget `fuel` issues at most
`(fuel + 1) * max (r + 1) 3` queries. -/
theorem runCost_secantLoopTree_le (r : ℕ) (βr ε : ℝ) (fuel : ℕ)
    (a b va da vb db : ℝ) (o : ℝ → ℝ) :
    (secantLoopTree r βr ε fuel a b va da vb db).runCost o ≤ (fuel + 1) * max (r + 1) 3 := by
  induction fuel generalizing a b va da vb db with
  | zero => simp
  | succ k ih =>
    rw [secantLoopTree_succ]
    by_cases hstop : b - a ≤ secantStepLen r βr ε
    · simp only [hstop, ↓reduceIte, runCost_secantTermTree]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · simp only [hstop, ↓reduceIte, QueryTree.runCost_bind, runCost_valueDerivEstTree]
      set p := (valueDerivEstTree r βr ε ((a + b) / 2)).runOut o
      have hcont :
          (if |p.2| ≤ 3 * ε / 4 then QueryTree.ret ((a + b) / 2)
          else if 3 * ε / 4 < p.2 then secantLoopTree r βr ε k a ((a + b) / 2) va da p.1 p.2
          else if 3 * ε / 4 < db then secantLoopTree r βr ε k ((a + b) / 2) b p.1 p.2 vb db
          else if va + vb ≤ 2 * p.1 then secantLoopTree r βr ε k a ((a + b) / 2) va da p.1 p.2
          else secantLoopTree r βr ε k ((a + b) / 2) b p.1 p.2 vb db).runCost o ≤
            (k + 1) * max (r + 1) 3 := by
        split_ifs
        · simp
        · exact ih a ((a + b) / 2) va da p.1 p.2
        · exact ih ((a + b) / 2) b p.1 p.2 vb db
        · exact ih a ((a + b) / 2) va da p.1 p.2
        · exact ih ((a + b) / 2) b p.1 p.2 vb db
      calc
        max (r + 1) 3 + _ ≤ max (r + 1) 3 + (k + 1) * max (r + 1) 3 := Nat.add_le_add_left hcont _
        _ = (k + 1 + 1) * max (r + 1) 3 := by ring

/-- Loop-invariant correctness of `secantLoopTree`: whenever `[a, b]` satisfies `a < b`,
`b - a ≤ secantStepLen r βr ε * 2 ^ fuel`, valid cached values and `ε / 8`-accurate endpoint
derivative estimates, `da < -(3 * ε / 4)`, `3 * ε / 4 < |db|`, and either `3 * ε / 4 < db` or
`(vb - va) / (b - a) ≥ -(ε / 4)`, `secantLoopTree` outputs an `ε`-stationary point of `f`. -/
theorem secantLoopTree_correct {r : ℕ} (hr : 1 ≤ r) {βr : ℝ} (hβ : 0 < βr ∧ βr ≤ 1)
    {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} (hf : ContDiff ℝ r f)
    (hhold : ∀ u v : ℝ, |iteratedDeriv r f u - iteratedDeriv r f v| ≤ |u - v| ^ βr) :
    ∀ (fuel : ℕ) {a b va da vb db : ℝ},
      a < b → b - a ≤ secantStepLen r βr ε * (2 : ℝ) ^ fuel →
      va = f a → vb = f b →
      |da - deriv f a| ≤ ε / 8 → |db - deriv f b| ≤ ε / 8 →
      da < -(3 * ε / 4) → 3 * ε / 4 < |db| →
      (3 * ε / 4 < db ∨ -(ε / 4) ≤ (vb - va) / (b - a)) →
      IsEpsStationary ε f
        ((secantLoopTree r βr ε fuel a b va da vb db).runOut (oracle0 f)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b va da vb db hab hlen hva hvb hda_err hdb_err hda_neg _ hcert
    rw [secantLoopTree_zero]
    have hfa : deriv f a < -(5 * ε / 8) := by linarith [(abs_sub_le_iff.mp hda_err).2]
    have hcert' : 5 * ε / 8 < deriv f b ∨ -(ε / 4) ≤ (f b - f a) / (b - a) :=
      hcert.imp (fun hpos ↦ by linarith [(abs_sub_le_iff.mp hdb_err).1])
        (fun hsec ↦ by rwa [hva, hvb] at hsec)
    exact (secantTermTree_spec hr hβ hε hab (by simpa using hlen) hf hhold hfa hcert').2.2.2
  | succ k ih =>
    intro a b va da vb db hab hlen hva hvb hda_err hdb_err hda_neg hdb_out hcert
    rw [secantLoopTree_succ]
    by_cases hstop : b - a ≤ secantStepLen r βr ε
    · simp only [hstop, ↓reduceIte]
      have hfa : deriv f a < -(5 * ε / 8) := by linarith [(abs_sub_le_iff.mp hda_err).2]
      have hcert' : 5 * ε / 8 < deriv f b ∨ -(ε / 4) ≤ (f b - f a) / (b - a) :=
        hcert.imp (fun hpos ↦ by linarith [(abs_sub_le_iff.mp hdb_err).1])
          (fun hsec ↦ by rwa [hva, hvb] at hsec)
      exact (secantTermTree_spec hr hβ hε hab hstop hf hhold hfa hcert').2.2.2
    · simp only [hstop, ↓reduceIte, QueryTree.runOut_bind]
      set c : ℝ := (a + b) / 2
      have hac : a < c := by dsimp only [c]; linarith
      have hcb : c < b := by dsimp only [c]; linarith
      have hlen_ac : c - a ≤ secantStepLen r βr ε * (2 : ℝ) ^ k := by
        rw [show secantStepLen r βr ε * (2 : ℝ) ^ (k + 1) =
            (secantStepLen r βr ε * (2 : ℝ) ^ k) * 2 by ring] at hlen
        dsimp only [c]; linarith
      have hlen_cb : b - c ≤ secantStepLen r βr ε * (2 : ℝ) ^ k := by
        rwa [show b - c = c - a by dsimp only [c]; ring]
      set p := (valueDerivEstTree r βr ε c).runOut (oracle0 f)
      obtain ⟨hvc, hdc_err⟩ := (valueDerivEstTree_spec hr hβ hε c).2 f hf hhold
      split_ifs with hdc_acc hdc_pos hdb_pos hmid
      · rw [QueryTree.runOut_ret]
        exact isEpsStationary_of_abs_est_le hdc_err hdc_acc hε
      · exact ih hac hlen_ac hva hvc hda_err hdc_err hda_neg (lt_of_not_ge hdc_acc)
          (Or.inl hdc_pos)
      · have hdc_neg : p.2 < -(3 * ε / 4) := by
          rcases lt_abs.mp (lt_of_not_ge hdc_acc) with h1 | h2
          · exact False.elim (hdc_pos h1)
          · linarith
        exact ih hcb hlen_cb hvc hvb hdc_err hdb_err hdc_neg hdb_out (Or.inl hdb_pos)
      · have hsec_mul : -(ε / 4) * (b - a) ≤ vb - va :=
          (le_div_iff₀ (sub_pos.mpr hab)).mp (hcert.resolve_left hdb_pos)
        have hsec_ac : -(ε / 4) ≤ (p.1 - va) / (c - a) := by
          rw [le_div_iff₀ (sub_pos.mpr hac)]
          rw [show b - a = 2 * (c - a) by dsimp only [c]; ring] at hsec_mul
          linarith
        exact ih hac hlen_ac hva hvc hda_err hdc_err hda_neg (lt_of_not_ge hdc_acc)
          (Or.inr hsec_ac)
      · have hdc_neg : p.2 < -(3 * ε / 4) := by
          rcases lt_abs.mp (lt_of_not_ge hdc_acc) with h1 | h2
          · exact False.elim (hdc_pos h1)
          · linarith
        have hsec_mul : -(ε / 4) * (b - a) ≤ vb - va :=
          (le_div_iff₀ (sub_pos.mpr hab)).mp (hcert.resolve_left hdb_pos)
        have hsec_cb : -(ε / 4) ≤ (vb - p.1) / (b - c) := by
          rw [le_div_iff₀ (sub_pos.mpr hcb)]
          rw [show b - a = 2 * (b - c) by dsimp only [c]; ring] at hsec_mul
          linarith [lt_of_not_ge hmid]
        exact ih hcb hlen_cb hvc hvb hdc_err hdb_err hdc_neg hdb_out (Or.inr hsec_cb)

/-- Bisection fuel $\lceil \log_2 \max(1, (4 / \varepsilon) / h_\varepsilon) \rceil$ ensuring
that `[0, 4 / ε]` halves below `secantStepLen r βr ε` within `secantFuel r βr ε` iterations. -/
noncomputable def secantFuel (r : ℕ) (βr ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (max 1 ((4 / ε) / secantStepLen r βr ε)) / Real.log 2)

/-- Definitional unfolding of `secantFuel`. -/
theorem secantFuel_def (r : ℕ) (βr ε : ℝ) :
    secantFuel r βr ε =
      Nat.ceil (Real.log (max 1 ((4 / ε) / secantStepLen r βr ε)) / Real.log 2) := by rfl

/-- Halving `[0, 4 / ε]` for `secantFuel r βr ε` steps reduces its length to at most
`secantStepLen r βr ε`. -/
theorem div_two_pow_secantFuel_le {r : ℕ} {βr ε : ℝ} (hε : 0 < ε) :
    (4 / ε) / (2 : ℝ) ^ secantFuel r βr ε ≤ secantStepLen r βr ε := by
  have hh_pos : 0 < secantStepLen r βr ε := secantStepLen_pos hε
  set R : ℝ := max 1 ((4 / ε) / secantStepLen r βr ε)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hlog_le : Real.log R ≤ (secantFuel r βr ε : ℝ) * Real.log 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num))).mp (Nat.le_ceil _)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ secantFuel r βr ε := by positivity
  have hR_le_pow : R ≤ (2 : ℝ) ^ secantFuel r βr ε := by
    calc
      R = Real.exp (Real.log R) := (Real.exp_log hR_pos).symm
      _ ≤ Real.exp ((secantFuel r βr ε : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog_le
      _ = Real.exp (Real.log ((2 : ℝ) ^ secantFuel r βr ε)) := by rw [Real.log_pow]
      _ = (2 : ℝ) ^ secantFuel r βr ε := Real.exp_log hpow_pos
  have hmul : 4 / ε ≤ (2 : ℝ) ^ secantFuel r βr ε * secantStepLen r βr ε :=
    (div_le_iff₀ hh_pos).mp ((le_max_right 1 _).trans hR_le_pow)
  exact (div_le_iff₀ hpow_pos).mpr (by linarith)

/-- Core `SecantSearch` query tree on `[0, 4 / ε]` given cached origin value `v0` and negative
origin derivative estimate `d0 < -(3 * ε / 4)`. -/
noncomputable def secantCoreTree (r : ℕ) (βr ε v0 d0 : ℝ) : QueryTree ℝ ℝ :=
  (valueDerivEstTree r βr ε (4 / ε)).bind fun p ↦
    if |p.2| ≤ 3 * ε / 4 then .ret (4 / ε)
    else secantLoopTree r βr ε (secantFuel r βr ε) 0 (4 / ε) v0 d0 p.1 p.2

/-- Definitional unfolding of `secantCoreTree`. -/
theorem secantCoreTree_def (r : ℕ) (βr ε v0 d0 : ℝ) :
    secantCoreTree r βr ε v0 d0 =
      (valueDerivEstTree r βr ε (4 / ε)).bind fun p ↦
        if |p.2| ≤ 3 * ε / 4 then .ret (4 / ε)
        else secantLoopTree r βr ε (secantFuel r βr ε) 0 (4 / ε) v0 d0 p.1 p.2 := by rfl

/-- Against any oracle `o : ℝ → ℝ`, `secantCoreTree` uses at most
`(secantFuel r βr ε + 2) * max (r + 1) 3` queries. -/
theorem runCost_secantCoreTree_le (r : ℕ) (βr ε v0 d0 : ℝ) (o : ℝ → ℝ) :
    (secantCoreTree r βr ε v0 d0).runCost o ≤ (secantFuel r βr ε + 2) * max (r + 1) 3 := by
  rw [secantCoreTree_def, QueryTree.runCost_bind, runCost_valueDerivEstTree]
  set p := (valueDerivEstTree r βr ε (4 / ε)).runOut o
  have hcont :
      (if |p.2| ≤ 3 * ε / 4 then QueryTree.ret (4 / ε)
      else secantLoopTree r βr ε (secantFuel r βr ε) 0 (4 / ε) v0 d0 p.1 p.2).runCost o ≤
        (secantFuel r βr ε + 1) * max (r + 1) 3 := by
    split_ifs
    · simp
    · exact runCost_secantLoopTree_le r βr ε (secantFuel r βr ε) 0 (4 / ε) v0 d0 p.1 p.2 o
  calc
    max (r + 1) 3 + _ ≤ max (r + 1) 3 + (secantFuel r βr ε + 1) * max (r + 1) 3 :=
      Nat.add_le_add_left hcont _
    _ = (secantFuel r βr ε + 2) * max (r + 1) 3 := by ring

/-- Correctness of `secantCoreTree` on a normalized function `g` with `v0 = g 0`,
`|d0 - deriv g 0| ≤ ε / 8`, and `d0 < -(3 * ε / 4)`. -/
theorem secantCoreTree_correct {r : ℕ} (hr : 1 ≤ r) {β : ℕ → ℝ} {βr : ℝ}
    (hβr : β r = βr) (hβ : 0 < βr ∧ βr ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → ℝ} (hg : MemHolderSmoothClass r {r} β (fun _ ↦ 1) 1 g)
    {v0 d0 : ℝ} (hv0 : v0 = g 0) (hd0_err : |d0 - deriv g 0| ≤ ε / 8)
    (hd0_neg : d0 < -(3 * ε / 4)) :
    IsEpsStationary ε g ((secantCoreTree r βr ε v0 d0).runOut (oracle0 g)) := by
  have hhold : ∀ u v : ℝ, |iteratedDeriv r g u - iteratedDeriv r g v| ≤ |u - v| ^ βr :=
    fun u v ↦ by simpa [hβr] using hg.holder_bound (Finset.mem_singleton_self r) u v
  rw [secantCoreTree_def, QueryTree.runOut_bind]
  set p := (valueDerivEstTree r βr ε (4 / ε)).runOut (oracle0 g)
  obtain ⟨hvb, hdb_err⟩ := (valueDerivEstTree_spec hr hβ hε (4 / ε)).2 g hg.contDiff hhold
  split_ifs with hdb_acc
  · rw [QueryTree.runOut_ret]
    exact isEpsStationary_of_abs_est_le hdb_err hdb_acc hε
  · have hab : (0 : ℝ) < 4 / ε := by positivity
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ secantFuel r βr ε := by positivity
    have hlen : 4 / ε - 0 ≤ secantStepLen r βr ε * (2 : ℝ) ^ secantFuel r βr ε := by
      linarith [(div_le_iff₀ hpow_pos).mp (div_two_pow_secantFuel_le (r := r) (βr := βr) hε)]
    have hsec : -(ε / 4) ≤ (p.1 - v0) / (4 / ε - 0) := by
      rw [hvb, hv0, sub_zero, le_div_iff₀ hab]
      have hm : -(ε / 4) * (4 / ε) = -1 := by field_simp [hε.ne']
      linarith [hg.sub_le (4 / ε)]
    exact secantLoopTree_correct hr hβ hε hg.contDiff hhold (secantFuel r βr ε)
      hab hlen hv0 hvb hd0_err hdb_err hd0_neg (lt_of_not_ge hdb_acc) (Or.inr hsec)

/-- Normalized deterministic zeroth-order `SecantSearch` query tree: computes `(v0, d0)` at the
origin, returns `0` if `|d0| ≤ 3 * ε / 4`, executes `secantCoreTree` directly if
`d0 < -(3 * ε / 4)`, and otherwise executes `secantCoreTree` against the reflected oracle
`q ↦ o (-q)` with negated slope estimate `-d0` and reflects the output coordinate back. -/
noncomputable def zerothOrderNormTree (r : ℕ) (βr ε : ℝ) : QueryTree ℝ ℝ :=
  (valueDerivEstTree r βr ε 0).bind fun p ↦
    if |p.2| ≤ 3 * ε / 4 then .ret 0
    else if p.2 < -(3 * ε / 4) then secantCoreTree r βr ε p.1 p.2
    else ((secantCoreTree r βr ε p.1 (-p.2)).mapQueryResp Neg.neg id).map Neg.neg

/-- Definitional unfolding of `zerothOrderNormTree`. -/
theorem zerothOrderNormTree_def (r : ℕ) (βr ε : ℝ) :
    zerothOrderNormTree r βr ε =
      (valueDerivEstTree r βr ε 0).bind fun p ↦
        if |p.2| ≤ 3 * ε / 4 then .ret 0
        else if p.2 < -(3 * ε / 4) then secantCoreTree r βr ε p.1 p.2
        else ((secantCoreTree r βr ε p.1 (-p.2)).mapQueryResp Neg.neg id).map Neg.neg := by rfl

/-- Against every oracle `o : ℝ → ℝ`, `zerothOrderNormTree` issues at most
`(secantFuel r βr ε + 3) * max (r + 1) 3` queries. -/
theorem runCost_zerothOrderNormTree_nat_le (r : ℕ) (βr ε : ℝ) (o : ℝ → ℝ) :
    (zerothOrderNormTree r βr ε).runCost o ≤ (secantFuel r βr ε + 3) * max (r + 1) 3 := by
  rw [zerothOrderNormTree_def, QueryTree.runCost_bind, runCost_valueDerivEstTree]
  set p := (valueDerivEstTree r βr ε 0).runOut o
  have hcont :
      (if |p.2| ≤ 3 * ε / 4 then QueryTree.ret 0
      else if p.2 < -(3 * ε / 4) then secantCoreTree r βr ε p.1 p.2
      else ((secantCoreTree r βr ε p.1 (-p.2)).mapQueryResp Neg.neg id).map Neg.neg).runCost o ≤
        (secantFuel r βr ε + 2) * max (r + 1) 3 := by
    split_ifs
    · simp
    · exact runCost_secantCoreTree_le r βr ε p.1 p.2 o
    · rw [QueryTree.runCost_map,
        QueryTree.runCost_mapQueryResp Neg.neg id (o₁ := fun q ↦ o (-q)) (fun _ ↦ rfl)]
      exact runCost_secantCoreTree_le r βr ε p.1 (-p.2) (fun q ↦ o (-q))
  calc
    max (r + 1) 3 + _ ≤ max (r + 1) 3 + (secantFuel r βr ε + 2) * max (r + 1) 3 :=
      Nat.add_le_add_left hcont _
    _ = (secantFuel r βr ε + 3) * max (r + 1) 3 := by ring

/-- Explicit constant factor $C_{r, \beta_r} > 0$ depending only on `r` and `βr` bounding the
normalized query complexity of `zerothOrderNormTree` for `0 < ε ≤ 1`. -/
noncomputable def zerothOrderNormConst (r : ℕ) (βr : ℝ) : ℝ :=
  let α : ℝ := (r : ℝ) + βr - 1
  let ar : ℝ := valueInterpConst r
  ((Real.log 4 + (1 / α) * Real.log (8 * ar) + 1 + 1 / α) / Real.log 2 + 4) *
    ((max (r + 1) 3 : ℕ) : ℝ)

/-- Definitional unfolding of `zerothOrderNormConst`. -/
theorem zerothOrderNormConst_def (r : ℕ) (βr : ℝ) :
    zerothOrderNormConst r βr =
      let α : ℝ := (r : ℝ) + βr - 1
      let ar : ℝ := valueInterpConst r
      ((Real.log 4 + (1 / α) * Real.log (8 * ar) + 1 + 1 / α) / Real.log 2 + 4) *
        ((max (r + 1) 3 : ℕ) : ℝ) := by rfl

/-- Positivity of `zerothOrderNormConst r βr` for `1 ≤ r` and `0 < βr`. -/
theorem zerothOrderNormConst_pos {r : ℕ} (hr : 1 ≤ r) {βr : ℝ} (hβ : 0 < βr) :
    0 < zerothOrderNormConst r βr := by
  rw [zerothOrderNormConst_def]
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hα : 0 < (r : ℝ) + βr - 1 := by linarith
  have har : 1 ≤ valueInterpConst r := one_le_valueInterpConst r
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog8 : 0 < Real.log (8 * valueInterpConst r) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : (0 : ℝ) < ((max (r + 1) 3 : ℕ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_max_right (r + 1) 3))
  positivity

/-- Logarithmic query-budget bound on `zerothOrderNormTree`: for `1 ≤ r`, `0 < βr ≤ 1`,
`0 < ε ≤ 1`, and every oracle `o : ℝ → ℝ`,
`((zerothOrderNormTree r βr ε).runCost o : ℝ) ≤ zerothOrderNormConst r βr * (1 + log (1 / ε))`. -/
theorem runCost_zerothOrderNormTree_le {r : ℕ} (hr : 1 ≤ r) {βr : ℝ}
    (hβ : 0 < βr ∧ βr ≤ 1) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1) (o : ℝ → ℝ) :
    ((zerothOrderNormTree r βr ε).runCost o : ℝ) ≤
      zerothOrderNormConst r βr * (1 + Real.log (1 / ε)) := by
  rcases hε with ⟨hε0, hε1⟩
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  set α : ℝ := (r : ℝ) + βr - 1
  have hα : 0 < α := by dsimp only [α]; linarith [hβ.1]
  set ar : ℝ := valueInterpConst r
  have har1 : 1 ≤ ar := one_le_valueInterpConst r
  have har0 : 0 < ar := lt_of_lt_of_le zero_lt_one har1
  have hh_pos : 0 < secantStepLen r βr ε := secantStepLen_pos hε0
  have hh_le_one : secantStepLen r βr ε ≤ 1 := by
    rw [secantStepLen_def]
    refine Real.rpow_le_one (div_nonneg hε0.le (by positivity)) ?_ (one_div_pos.mpr hα).le
    exact (div_le_one (by positivity)).mpr (by linarith)
  have h4_le : 4 ≤ 4 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hratio_ge : 1 ≤ (4 / ε) / secantStepLen r βr ε := by
    have h1 : 4 / ε ≤ (4 / ε) / secantStepLen r βr ε := by rw [le_div_iff₀ hh_pos]; nlinarith
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfuel_le : (secantFuel r βr ε : ℝ) ≤
      Real.log ((4 / ε) / secantStepLen r βr ε) / Real.log 2 + 1 := by
    rw [secantFuel_def, max_eq_right hratio_ge]
    exact (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hratio_ge) hlog2.le)).le
  have hlog_ratio :
      Real.log ((4 / ε) / secantStepLen r βr ε) =
        (Real.log 4 + (1 / α) * Real.log (8 * ar)) + (1 + 1 / α) * Real.log (1 / ε) := by
    have h4eps_pos : 0 < 4 / ε := by positivity
    have hbase_pos : 0 < ε / (8 * ar) := div_pos hε0 (by positivity)
    rw [Real.log_div h4eps_pos.ne' hh_pos.ne', show (4 / ε : ℝ) = 4 * (1 / ε) by ring,
      Real.log_mul (by norm_num) (one_div_pos.mpr hε0).ne', secantStepLen_def,
      Real.log_rpow hbase_pos, Real.log_div hε0.ne' (by positivity), one_div ε, Real.log_inv]
    dsimp only [α, ar]; ring
  have hlog_inv_nonneg : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
  set A : ℝ := (Real.log 4 + (1 / α) * Real.log (8 * ar)) / Real.log 2 + 4
  set B : ℝ := (1 + 1 / α) / Real.log 2
  have hA_pos : 0 < A := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlog8 : 0 < Real.log (8 * ar) := Real.log_pos (by linarith)
    dsimp only [A]; positivity
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hsteps_le : ((secantFuel r βr ε + 3 : ℕ) : ℝ) ≤ (A + B) * (1 + Real.log (1 / ε)) := by
    have h1 : ((secantFuel r βr ε + 3 : ℕ) : ℝ) ≤ A + B * Real.log (1 / ε) := by
      push_cast
      have hsplit : Real.log ((4 / ε) / secantStepLen r βr ε) / Real.log 2 + 4 =
          A + B * Real.log (1 / ε) := by rw [hlog_ratio]; dsimp only [A, B]; ring
      linarith
    nlinarith
  have hcast : ((zerothOrderNormTree r βr ε).runCost o : ℝ) ≤
      ((secantFuel r βr ε + 3 : ℕ) : ℝ) * ((max (r + 1) 3 : ℕ) : ℝ) := by
    exact_mod_cast runCost_zerothOrderNormTree_nat_le r βr ε o
  rw [show zerothOrderNormConst r βr = (A + B) * ((max (r + 1) 3 : ℕ) : ℝ) by
    rw [zerothOrderNormConst_def]; dsimp only [A, B, α, ar]; ring]
  exact (hcast.trans (mul_le_mul_of_nonneg_right hsteps_le (Nat.cast_nonneg _))).trans_eq (by ring)

/-- Correctness of `zerothOrderNormTree` on the normalized smoothness class
`MemHolderSmoothClass r {r} β (fun _ ↦ 1) 1`: for every `0 < ε`, the returned point is
`ε`-stationary for `f`. -/
theorem zerothOrderNormTree_correct {r : ℕ} (hr : 1 ≤ r) {β : ℕ → ℝ} {βr : ℝ}
    (hβr : β r = βr) (hβ : 0 < βr ∧ βr ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : MemHolderSmoothClass r {r} β (fun _ ↦ 1) 1 f) :
    IsEpsStationary ε f ((zerothOrderNormTree r βr ε).runOut (oracle0 f)) := by
  have hhold : ∀ u v : ℝ, |iteratedDeriv r f u - iteratedDeriv r f v| ≤ |u - v| ^ βr :=
    fun u v ↦ by simpa [hβr] using hf.holder_bound (Finset.mem_singleton_self r) u v
  rw [zerothOrderNormTree_def, QueryTree.runOut_bind]
  set p := (valueDerivEstTree r βr ε 0).runOut (oracle0 f)
  obtain ⟨hv0, hd0_err⟩ := (valueDerivEstTree_spec hr hβ hε 0).2 f hf.contDiff hhold
  split_ifs with hd0_acc hd0_neg
  · rw [QueryTree.runOut_ret]
    exact isEpsStationary_of_abs_est_le hd0_err hd0_acc hε
  · exact secantCoreTree_correct hr hβr hβ hε hf hv0 hd0_err hd0_neg
  · have hd0_pos : 3 * ε / 4 < p.2 := by
      rcases lt_abs.mp (lt_of_not_ge hd0_acc) with h1 | h2
      · exact h1
      · exact False.elim (hd0_neg (by linarith))
    set g : ℝ → ℝ := fun t ↦ f (-t)
    have hg : MemHolderSmoothClass r {r} β (fun _ ↦ 1) 1 g := hf.reflection
    have hv0_g : p.1 = g 0 := by simpa [g] using hv0
    have hd0_err_g : |-p.2 - deriv g 0| ≤ ε / 8 := by
      have hderiv_g : deriv g 0 = -deriv f 0 := by simpa [g, oracle1_apply] using oracle1_neg f 0
      rw [hderiv_g, show -p.2 - -deriv f 0 = -(p.2 - deriv f 0) by ring, abs_neg]
      exact hd0_err
    rw [QueryTree.runOut_map,
      QueryTree.runOut_mapQueryResp Neg.neg id (o₁ := oracle0 g) (o₂ := oracle0 f) (fun _ ↦ rfl)]
    exact isEpsStationary_neg_iff.mp
      (secantCoreTree_correct hr hβr hβ hε hg hv0_g hd0_err_g (by linarith))

end SecantSearch

/-! ### General-Parameter Complexity Upper Bounds -/

section GeneralUpperBound

/-- Uniform constant $C_{\mathcal{I}, \boldsymbol{\beta}} > 0$ depending only on `ℐ` and `β`
governing the deterministic zeroth-order query complexity upper bound. -/
noncomputable def zerothOrderUpperConst (ℐ : Finset ℕ) (β : ℕ → ℝ) : ℝ :=
  if hℐ : ℐ.Nonempty then max 1 (ℐ.sup' hℐ fun r ↦ zerothOrderNormConst r (β r)) else 1

/-- Definitional unfolding of `zerothOrderUpperConst`. -/
theorem zerothOrderUpperConst_def (ℐ : Finset ℕ) (β : ℕ → ℝ) :
    zerothOrderUpperConst ℐ β =
      if hℐ : ℐ.Nonempty then max 1 (ℐ.sup' hℐ fun r ↦ zerothOrderNormConst r (β r))
      else 1 := by rfl

/-- Evaluation of `zerothOrderUpperConst` on a nonempty active index set `ℐ`. -/
@[simp, grind =]
theorem zerothOrderUpperConst_of_nonempty {ℐ : Finset ℕ} (hℐ : ℐ.Nonempty) (β : ℕ → ℝ) :
    zerothOrderUpperConst ℐ β = max 1 (ℐ.sup' hℐ fun r ↦ zerothOrderNormConst r (β r)) := by
  simp [zerothOrderUpperConst_def, hℐ]

/-- Evaluation of `zerothOrderUpperConst` on the empty index set. -/
@[simp, grind =]
theorem zerothOrderUpperConst_empty (β : ℕ → ℝ) : zerothOrderUpperConst ∅ β = 1 := by
  simp [zerothOrderUpperConst_def]

/-- `zerothOrderUpperConst ℐ β` is always at least `1`. -/
theorem one_le_zerothOrderUpperConst (ℐ : Finset ℕ) (β : ℕ → ℝ) :
    1 ≤ zerothOrderUpperConst ℐ β := by
  rw [zerothOrderUpperConst_def]; split_ifs <;> [exact le_max_left 1 _; exact le_rfl]

/-- Strict positivity of `zerothOrderUpperConst ℐ β`. -/
theorem zerothOrderUpperConst_pos (ℐ : Finset ℕ) (β : ℕ → ℝ) :
    0 < zerothOrderUpperConst ℐ β :=
  lt_of_lt_of_le zero_lt_one (one_le_zerothOrderUpperConst ℐ β)

private lemma zerothOrderNormConst_le_upperConst {ℐ : Finset ℕ} {r : ℕ} (hr : r ∈ ℐ)
    (β : ℕ → ℝ) : zerothOrderNormConst r (β r) ≤ zerothOrderUpperConst ℐ β := by
  rw [zerothOrderUpperConst_of_nonempty ⟨r, hr⟩ β]
  exact (Finset.le_sup' (fun j ↦ zerothOrderNormConst j (β j)) hr).trans (le_max_right 1 _)

private lemma log_one_div_min_one_eq_max {t : ℝ} (ht : 0 < t) :
    Real.log (1 / min t 1) = max (Real.log t⁻¹) 0 := by
  rcases le_or_gt t 1 with hle | hgt
  · rw [min_eq_left hle, one_div]
    have hge1 : 1 ≤ t⁻¹ := by rw [← one_div]; exact (one_le_div ht).mpr hle
    exact (max_eq_left (Real.log_nonneg hge1)).symm
  · rw [min_eq_right hgt.le, div_one, Real.log_one]
    exact (max_eq_right (Real.log_nonpos (inv_pos.mpr ht).le (inv_le_one_of_one_le₀ hgt.le))).symm

private lemma detQueryComplexity_anti_class {Y : Type*} {p p' : ℕ} (hp : p' ≤ p)
    {ℐ ℐ' : Finset ℕ} (hℐ : ℐ' ⊆ ℐ) {β L L' : ℕ → ℝ} (hL : ∀ r ∈ ℐ', L r ≤ L' r)
    (Δ ε : ℝ) (𝒪 : (ℝ → ℝ) → (ℝ → Y)) :
    detQueryComplexity p ℐ β L Δ ε 𝒪 ≤ detQueryComplexity p' ℐ' β L' Δ ε 𝒪 := by
  rw [detQueryComplexity_def, detQueryComplexity_def]
  refine le_sInf fun k ⟨N, A, hk, hA⟩ ↦ ?_
  exact hk ▸ sInf_le ⟨N, A, rfl, fun f hf ↦ hA f (((hf.mono_p hp).mono_ℐ hℐ).mono_L hL)⟩

/-- Normalized single-order upper bound for arbitrary accuracy `epsHat > 0` obtained by running
`zerothOrderNormTree` at capped accuracy `min epsHat 1`. -/
theorem detQueryComplexity_norm_single_le {r : ℕ} (hr : 1 ≤ r) {β : ℕ → ℝ}
    (hβ : 0 < β r ∧ β r ≤ 1) {epsHat : ℝ} (heps : 0 < epsHat) :
    (detQueryComplexity r {r} β (fun _ ↦ 1) 1 epsHat oracle0 : ENNReal) ≤
      ENNReal.ofReal (zerothOrderNormConst r (β r) * (1 + max (Real.log epsHat⁻¹) 0)) := by
  set ε₁ : ℝ := min epsHat 1
  have hε₁_pos : 0 < ε₁ := lt_min heps zero_lt_one
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right _ _
  set B : ℝ := zerothOrderNormConst r (β r) * (1 + Real.log (1 / ε₁))
  have hC_pos : 0 < zerothOrderNormConst r (β r) := zerothOrderNormConst_pos hr hβ.1
  have hlog_nonneg : 0 ≤ Real.log (1 / ε₁) := Real.log_nonneg ((one_le_div hε₁_pos).mpr hε₁_le1)
  have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
  refine (detQueryComplexity_le_ofReal_of_exists (b := B) ?_).trans_eq ?_
  · refine ⟨Nat.floor B, (zerothOrderNormTree r (β r) ε₁).toAlg, Nat.floor_le hB_nonneg, ?_⟩
    intro g hg
    have hcost_nat : (zerothOrderNormTree r (β r) ε₁).runCost (oracle0 g) ≤ Nat.floor B :=
      Nat.le_floor (runCost_zerothOrderNormTree_le hr hβ ⟨hε₁_pos, hε₁_le1⟩ (oracle0 g))
    exact ⟨(zerothOrderNormTree r (β r) ε₁).runOut (oracle0 g),
      QueryTree.execAux_toAlg_of_runCost_le _ _ hcost_nat,
      (zerothOrderNormTree_correct hr rfl hβ hε₁_pos hg).mono (min_le_left _ _)⟩
  · dsimp only [B, ε₁]; rw [log_one_div_min_one_eq_max heps]

/-- Explicit-constant deterministic zeroth-order query complexity upper bound on `oracle0` in
terms of `zerothOrderUpperConst ℐ β` for arbitrary `L r > 0` (`r ∈ ℐ`), `Δ > 0`, and unrestricted
`ε > 0`. -/
theorem detQueryComplexity_oracle0_le_zerothOrderUpperConst {p : ℕ}
    {ℐ : Finset ℕ} (hℐne : ℐ.Nonempty) (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p)
    {β : ℕ → ℝ} (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1)
    {L : ℕ → ℝ} (hL : ∀ r ∈ ℐ, 0 < L r) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) :
    (detQueryComplexity p ℐ β L Δ ε oracle0 : ENNReal) ≤
      ENNReal.ofReal (zerothOrderUpperConst ℐ β *
        (1 + max (Real.log
          (ℐ.inf' hℐne (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) *
            ε⁻¹)) 0)) := by
  let g : ℕ → ℝ := fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := Finset.exists_mem_eq_inf' hℐne g
  obtain ⟨hr₀1, hr₀p⟩ := hℐ r₀ hr₀_mem
  have hβ₀ : 0 < β r₀ ∧ β r₀ ≤ 1 := hβ r₀ hr₀_mem
  have hL₀ : 0 < L r₀ := hL r₀ hr₀_mem
  have hmono1 : detQueryComplexity p ℐ β L Δ ε oracle0 ≤
      detQueryComplexity r₀ {r₀} β L Δ ε oracle0 :=
    detQueryComplexity_anti_class hr₀p (Finset.singleton_subset_iff.mpr hr₀_mem)
      (fun _ _ ↦ le_rfl) Δ ε oracle0
  have hnorm := detQueryComplexity_normalization_oracle0 (p := r₀) (ℐ := {r₀})
    (β := β) (L := L) (Δ := Δ) (ε := ε) hr₀1 (by simp) hβ₀.1.le hL₀ hΔ
  set epsHat : ℝ := ε / g r₀
  have hgr₀_pos : 0 < g r₀ := mul_pos (Real.rpow_pos_of_pos hL₀ _) (Real.rpow_pos_of_pos hΔ _)
  have hepsHat_pos : 0 < epsHat := div_pos hε hgr₀_pos
  have hmono2 :
      detQueryComplexity r₀ {r₀} β (rescaleLipschitz (normScale β L Δ r₀) Δ β L)
          1 epsHat oracle0 ≤
        detQueryComplexity r₀ {r₀} β (fun _ ↦ 1) 1 epsHat oracle0 :=
    detQueryComplexity_anti_class le_rfl (Finset.Subset.refl _)
      (fun j hj ↦ by rw [Finset.mem_singleton.mp hj, hnorm.1]) 1 epsHat oracle0
  have hchain :
      (detQueryComplexity p ℐ β L Δ ε oracle0 : ENNReal) ≤
        (detQueryComplexity r₀ {r₀} β (fun _ ↦ 1) 1 epsHat oracle0 : ENNReal) := by
    exact_mod_cast hmono1.trans (hnorm.2.trans_le hmono2)
  have hsingle := detQueryComplexity_norm_single_le hr₀1 hβ₀ hepsHat_pos
  rw [show epsHat⁻¹ = ℐ.inf' hℐne g * ε⁻¹ by
    dsimp only [epsHat]; rw [inv_div, hr₀_eq, div_eq_mul_inv]] at hsingle
  refine hchain.trans (hsingle.trans (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_mul_of_nonneg_right (zerothOrderNormConst_le_upperConst hr₀_mem β)
    (add_nonneg zero_le_one (le_max_right _ 0))

/-- Deterministic function-value query complexity upper bound with constant depending strictly on
`ℐ` and `β` (uniformly across every ambient smoothness order `p` containing `ℐ`). -/
theorem deterministic_zeroth_order_upper_bound_uniform
    {ℐ : Finset ℕ} (hℐne : ℐ.Nonempty) (hℐ1 : ∀ r ∈ ℐ, 1 ≤ r)
    {β : ℕ → ℝ} (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ}, (∀ r ∈ ℐ, r ≤ p) →
      ∀ (L : ℕ → ℝ), (∀ r ∈ ℐ, 0 < L r) →
      ∀ (Δ ε : ℝ), 0 < Δ → 0 < ε →
        (detQueryComplexity p ℐ β L Δ ε oracle0 : ENNReal) ≤
          ENNReal.ofReal (C * (1 + max (Real.log
            (ℐ.inf' hℐne (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) *
              ε⁻¹)) 0)) :=
  ⟨zerothOrderUpperConst ℐ β, zerothOrderUpperConst_pos ℐ β,
    fun hℐp _ hL _ _ hΔ hε ↦
      detQueryComplexity_oracle0_le_zerothOrderUpperConst hℐne
        (fun r hr ↦ ⟨hℐ1 r hr, hℐp r hr⟩) hβ hL hΔ hε⟩

/-- Deterministic function-value query complexity upper bound: for any nonempty active
smoothness-order set `ℐ ⊆ {1, ..., p}` and Hölder exponents `β r ∈ (0, 1]` on `ℐ`, there exists
`C > 0` (given by `zerothOrderUpperConst ℐ β`, depending only on `ℐ` and `β`) such that for all
`L` with `L r > 0` on `ℐ`, `Δ > 0`, and unrestricted `ε > 0`,
`(detQueryComplexity p ℐ β L Δ ε oracle0 : ENNReal) ≤ ENNReal.ofReal (C * (1 + log_+ (...)))`. -/
theorem deterministic_zeroth_order_upper_bound {p : ℕ}
    {ℐ : Finset ℕ} (hℐne : ℐ.Nonempty) (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p)
    {β : ℕ → ℝ} (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ → ℝ), (∀ r ∈ ℐ, 0 < L r) →
      ∀ (Δ ε : ℝ), 0 < Δ → 0 < ε →
        (detQueryComplexity p ℐ β L Δ ε oracle0 : ENNReal) ≤
          ENNReal.ofReal (C * (1 + max (Real.log
            (ℐ.inf' hℐne (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) *
              ε⁻¹)) 0)) :=
  ⟨zerothOrderUpperConst ℐ β, zerothOrderUpperConst_pos ℐ β,
    fun _ hL _ _ hΔ hε ↦ detQueryComplexity_oracle0_le_zerothOrderUpperConst hℐne hℐ hβ hL hΔ hε⟩

private lemma finiteness_and_toReal_of_le_ofReal {k : ℕ∞} {b : ℝ} (hb : 0 ≤ b)
    (hk : (k : ENNReal) ≤ ENNReal.ofReal b) :
    k < ⊤ ∧ k ≠ ⊤ ∧ (k : ENNReal).toReal ≤ b := by
  obtain ⟨N, rfl, _⟩ := (coe_enat_le_ofReal_iff hb).mp hk
  have hne : (N : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top N
  exact ⟨lt_top_iff_ne_top.mpr hne, hne,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hk).trans_eq (ENNReal.toReal_ofReal hb)⟩

/-- Finiteness (`< ⊤` and `≠ ⊤`) and real-valued `.toReal` formulation of the deterministic
function-value query complexity upper bound on `oracle0`. -/
theorem deterministic_zeroth_order_upper_bound_toReal {p : ℕ}
    {ℐ : Finset ℕ} (hℐne : ℐ.Nonempty) (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p)
    {β : ℕ → ℝ} (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ → ℝ), (∀ r ∈ ℐ, 0 < L r) →
      ∀ (Δ ε : ℝ), 0 < Δ → 0 < ε →
        let B := C * (1 + max (Real.log
          (ℐ.inf' hℐne (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) *
            ε⁻¹)) 0)
        detQueryComplexity p ℐ β L Δ ε oracle0 < ⊤ ∧
          detQueryComplexity p ℐ β L Δ ε oracle0 ≠ ⊤ ∧
          (detQueryComplexity p ℐ β L Δ ε oracle0 : ENNReal).toReal ≤ B := by
  refine ⟨zerothOrderUpperConst ℐ β, zerothOrderUpperConst_pos ℐ β, fun L hL Δ ε hΔ hε ↦ ?_⟩
  dsimp only
  exact finiteness_and_toReal_of_le_ofReal
    (mul_nonneg (zerothOrderUpperConst_pos ℐ β).le (add_nonneg zero_le_one (le_max_right _ 0)))
    (detQueryComplexity_oracle0_le_zerothOrderUpperConst hℐne hℐ hβ hL hΔ hε)

/-- Induced logarithmic upper bounds across `oracle0`, `oracle01`, `oracle0ToP p`, and both
deterministic and randomized query complexity models via oracle factoring and
`randQueryComplexity_le_detQueryComplexity`. -/
theorem deterministic_zeroth_order_upper_bound_oracles {p : ℕ}
    {ℐ : Finset ℕ} (hℐne : ℐ.Nonempty) (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p)
    {β : ℕ → ℝ} (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ → ℝ), (∀ r ∈ ℐ, 0 < L r) →
      ∀ (Δ ε : ℝ), 0 < Δ → 0 < ε →
        let B := ENNReal.ofReal (C * (1 + max (Real.log
          (ℐ.inf' hℐne (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) *
            ε⁻¹)) 0))
        (detQueryComplexity p ℐ β L Δ ε oracle0 : ENNReal) ≤ B ∧
          (detQueryComplexity p ℐ β L Δ ε oracle01 : ENNReal) ≤ B ∧
          (detQueryComplexity p ℐ β L Δ ε (oracle0ToP p) : ENNReal) ≤ B ∧
          (randQueryComplexity p ℐ β L Δ ε oracle0 : ENNReal) ≤ B ∧
          (randQueryComplexity p ℐ β L Δ ε oracle01 : ENNReal) ≤ B ∧
          (randQueryComplexity p ℐ β L Δ ε (oracle0ToP p) : ENNReal) ≤ B := by
  refine ⟨zerothOrderUpperConst ℐ β, zerothOrderUpperConst_pos ℐ β, fun L hL Δ ε hΔ hε ↦ ?_⟩
  dsimp only
  have hdet0 := detQueryComplexity_oracle0_le_zerothOrderUpperConst hℐne hℐ hβ hL hΔ hε
  have h01 : detQueryComplexity p ℐ β L Δ ε oracle01 ≤ detQueryComplexity p ℐ β L Δ ε oracle0 :=
    detQueryComplexity_le_of_factor Prod.fst (fun f _ ↦ oracle0_eq_fst_comp_oracle01 f)
  have h0ToP : detQueryComplexity p ℐ β L Δ ε (oracle0ToP p) ≤
      detQueryComplexity p ℐ β L Δ ε oracle0 :=
    detQueryComplexity_le_of_factor (fun v ↦ v 0) (fun f _ ↦ oracle0_eq_comp_oracle0ToP p f)
  have hdet01 : (detQueryComplexity p ℐ β L Δ ε oracle01 : ENNReal) ≤ _ :=
    (by exact_mod_cast h01 : _ ≤ (detQueryComplexity p ℐ β L Δ ε oracle0 : ENNReal)).trans hdet0
  have hdet0ToP : (detQueryComplexity p ℐ β L Δ ε (oracle0ToP p) : ENNReal) ≤ _ :=
    (by exact_mod_cast h0ToP : _ ≤ (detQueryComplexity p ℐ β L Δ ε oracle0 : ENNReal)).trans hdet0
  have hr0 := randQueryComplexity_le_detQueryComplexity p ℐ β L Δ ε oracle0
  have hr01 := randQueryComplexity_le_detQueryComplexity p ℐ β L Δ ε oracle01
  have hr0ToP := randQueryComplexity_le_detQueryComplexity p ℐ β L Δ ε (oracle0ToP p)
  have hr0_le : (randQueryComplexity p ℐ β L Δ ε oracle0 : ENNReal) ≤ _ :=
    (by exact_mod_cast hr0 : _ ≤ (detQueryComplexity p ℐ β L Δ ε oracle0 : ENNReal)).trans hdet0
  have hr01_le : (randQueryComplexity p ℐ β L Δ ε oracle01 : ENNReal) ≤ _ :=
    (by exact_mod_cast hr01 : _ ≤ (detQueryComplexity p ℐ β L Δ ε oracle01 : ENNReal)).trans hdet01
  have hr0ToP_le : (randQueryComplexity p ℐ β L Δ ε (oracle0ToP p) : ENNReal) ≤ _ :=
    (by exact_mod_cast hr0ToP :
      _ ≤ (detQueryComplexity p ℐ β L Δ ε (oracle0ToP p) : ENNReal)).trans hdet0ToP
  exact ⟨hdet0, hdet01, hdet0ToP, hr0_le, hr01_le, hr0ToP_le⟩

/-- Specialization of `deterministic_zeroth_order_upper_bound` to the full smoothness index set
`ℐ = Finset.Icc 1 p`. -/
theorem deterministic_zeroth_order_upper_bound_Icc (p : ℕ) (hp : 1 ≤ p)
    {β : ℕ → ℝ} (hβ : ∀ r ∈ Finset.Icc 1 p, 0 < β r ∧ β r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ → ℝ), (∀ r ∈ Finset.Icc 1 p, 0 < L r) →
      ∀ (Δ ε : ℝ), 0 < Δ → 0 < ε →
        (detQueryComplexity p (Finset.Icc 1 p) β L Δ ε oracle0 : ENNReal) ≤
          ENNReal.ofReal (C * (1 + max (Real.log
            ((Finset.Icc 1 p).inf' (Finset.nonempty_Icc.mpr hp)
              (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) * ε⁻¹)) 0)) :=
  deterministic_zeroth_order_upper_bound (Finset.nonempty_Icc.mpr hp)
    (fun _ hr ↦ Finset.mem_Icc.mp hr) hβ

end GeneralUpperBound

end Papers.arxiv_2610_16295
