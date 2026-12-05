module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovChain.DoeblinCLT
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Irreducible
public import Papers.arxiv_2610_04069.KnownKernel.Basic
public import TauCeti.Probability.MarkovChain.Period

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability

/-!
# Birth-and-Death Process: Model, Invariant Distribution, and Empirical Asymptotic Variance

Formalizes Section 4.1 (`sec-application-birth-death.tex`, Model + Proposition 4.1 + Lemma 4.1)
and Appendix 3.1–3.2 (`appendix3.tex`) of `arXiv:2610.04069v1`:
- `bdKernel`, `isMarkovKernel_bdKernel`, `bdKernel_real_apply`: lazy birth-and-death chain on
  `Fin (L + 1)` (`L ≥ 2`, `θ, ε ∈ (0, 1)`).
- `bdPiGeneral`, `bdPi`, `bdPiGeneral_eq_bdPi`: stationary laws for `θ ∈ (0, 1)` and `θ < 1 / 2`.
- `prop_4_1_birth_death_law`: Markovity, irreducibility, aperiodicity, positive recurrence,
  reversibility, invariance, uniform ergodicity, uniqueness, Doeblin minorization, and closed form.
- `lem_4_1_birth_death_variance_general`, `lem_4_1_birth_death_variance`, and
  `asymptoticVariance_bdKernel_indicator`: empirical asymptotic variance via the Poisson equation.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. Birth-and-Death Transition Kernel -/

/-- **Lazy birth-and-death transition kernel** `P_{θ, ε}` on `Fin (L + 1)` from Section 4.1 of
`arXiv:2610.04069v1`:
- from `0`: `0` with probability `ε`, `1` with probability `1 - ε`;
- from `L`: `L - 1` with probability `1 - ε`, `L` with probability `ε`;
- from `1 ≤ x ≤ L - 1`: `x - 1` with `(1 - ε)(1 - θ)`, `x` with `ε`, `x + 1` with `(1 - ε)θ`. -/
def bdKernel (L : ℕ) (θ ε : ℝ) : Kernel (Fin (L + 1)) (Fin (L + 1)) where
  toFun x :=
    if hL : 1 ≤ L then
      if hx0 : x.val = 0 then
        ENNReal.ofReal ε • Measure.dirac ⟨0, Nat.succ_pos L⟩ +
          ENNReal.ofReal (1 - ε) • Measure.dirac ⟨1, by omega⟩
      else if hxL : x.val = L then
        ENNReal.ofReal (1 - ε) • Measure.dirac ⟨L - 1, by omega⟩ +
          ENNReal.ofReal ε • Measure.dirac ⟨L, Nat.lt_succ_self L⟩
      else
        ENNReal.ofReal ((1 - ε) * (1 - θ)) • Measure.dirac ⟨x.val - 1, by omega⟩ +
          ENNReal.ofReal ε • Measure.dirac x +
          ENNReal.ofReal ((1 - ε) * θ) • Measure.dirac ⟨x.val + 1, by omega⟩
    else Measure.dirac x
  measurable' := measurable_of_countable _

/-- Definitional unfolding of `bdKernel`. -/
theorem bdKernel_def (L : ℕ) (θ ε : ℝ) (x : Fin (L + 1)) :
    bdKernel L θ ε x =
      if hL : 1 ≤ L then
        if hx0 : x.val = 0 then
          ENNReal.ofReal ε • Measure.dirac ⟨0, Nat.succ_pos L⟩ +
            ENNReal.ofReal (1 - ε) • Measure.dirac ⟨1, by omega⟩
        else if hxL : x.val = L then
          ENNReal.ofReal (1 - ε) • Measure.dirac ⟨L - 1, by omega⟩ +
            ENNReal.ofReal ε • Measure.dirac ⟨L, Nat.lt_succ_self L⟩
        else
          ENNReal.ofReal ((1 - ε) * (1 - θ)) • Measure.dirac ⟨x.val - 1, by omega⟩ +
            ENNReal.ofReal ε • Measure.dirac x +
            ENNReal.ofReal ((1 - ε) * θ) • Measure.dirac ⟨x.val + 1, by omega⟩
      else Measure.dirac x := by rfl

theorem bdKernel_apply_zero {L : ℕ} (hL : 1 ≤ L) (θ ε : ℝ) :
    bdKernel L θ ε 0 =
      ENNReal.ofReal ε • Measure.dirac ⟨0, Nat.succ_pos L⟩ +
        ENNReal.ofReal (1 - ε) • Measure.dirac ⟨1, by omega⟩ := by
  rw [bdKernel_def, dite_eq_left hL, dite_eq_left (by simp)]

theorem bdKernel_apply_last {L : ℕ} (hL : 1 ≤ L) (θ ε : ℝ) :
    bdKernel L θ ε ⟨L, Nat.lt_succ_self L⟩ =
      ENNReal.ofReal (1 - ε) • Measure.dirac ⟨L - 1, by omega⟩ +
        ENNReal.ofReal ε • Measure.dirac ⟨L, Nat.lt_succ_self L⟩ := by
  rw [bdKernel_def, dite_eq_left hL, dite_eq_right (by dsimp; omega), dite_eq_left (by simp)]

theorem bdKernel_apply_interior {L : ℕ} (θ ε : ℝ) {x : Fin (L + 1)} (hx0 : 1 ≤ x.val)
    (hxL : x.val ≤ L - 1) :
    bdKernel L θ ε x =
      ENNReal.ofReal ((1 - ε) * (1 - θ)) • Measure.dirac ⟨x.val - 1, by omega⟩ +
        ENNReal.ofReal ε • Measure.dirac x +
        ENNReal.ofReal ((1 - ε) * θ) • Measure.dirac ⟨x.val + 1, by omega⟩ := by
  rw [bdKernel_def, dite_eq_left (by omega : 1 ≤ L), dite_eq_right (by omega),
    dite_eq_right (by omega)]

/-- For `0 ≤ θ ≤ 1` and `0 ≤ ε ≤ 1`, `bdKernel L θ ε` is a Markov transition kernel. -/
theorem isMarkovKernel_bdKernel {L : ℕ} {θ ε : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : IsMarkovKernel (bdKernel L θ ε) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  by_cases hL : 1 ≤ L
  · by_cases hx0 : x.val = 0
    · rw [show x = 0 from Fin.ext hx0, bdKernel_apply_zero hL]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add hε0 (sub_nonneg.mpr hε1), add_sub_cancel, ENNReal.ofReal_one]
    · by_cases hxL : x.val = L
      · rw [show x = ⟨L, Nat.lt_succ_self L⟩ from Fin.ext hxL, bdKernel_apply_last hL]
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0, sub_add_cancel, ENNReal.ofReal_one]
      · rw [bdKernel_apply_interior θ ε (by omega) (by omega)]
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
        rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (1 - ε) * (1 - θ)) hε0,
          ← ENNReal.ofReal_add (by positivity) (by positivity : 0 ≤ (1 - ε) * θ),
          show (1 - ε) * (1 - θ) + ε + (1 - ε) * θ = 1 by ring, ENNReal.ofReal_one]
  · rw [bdKernel_def, dite_eq_right hL]; exact measure_univ

private lemma dirac_singleton_of_ne_fin {n : ℕ} {a b : Fin n} (h : a.val ≠ b.val) :
    (Measure.dirac a : Measure (Fin n)) {b} = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton b),
    Set.indicator_of_notMem fun hb ↦ h (congrArg Fin.val (Set.mem_singleton_iff.mp hb))]

private lemma dirac_singleton_ite {n : ℕ} (a b : Fin n) :
    (Measure.dirac a : Measure (Fin n)) {b} = if a.val = b.val then 1 else 0 := by
  by_cases h : a.val = b.val
  · rw [ite_eq_left h, show a = b from Fin.ext h]; simp
  · rw [ite_eq_right h, dirac_singleton_of_ne_fin h]

@[simp]
theorem bdKernel_apply_singleton_self {L : ℕ} (hL : 1 ≤ L) (θ ε : ℝ) (x : Fin (L + 1)) :
    bdKernel L θ ε x {x} = ENNReal.ofReal ε := by
  by_cases hx0 : x.val = 0
  · rw [show x = 0 from Fin.ext hx0, bdKernel_apply_zero hL]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dirac_singleton_ite]; simp
  · by_cases hxL : x.val = L
    · rw [show x = ⟨L, Nat.lt_succ_self L⟩ from Fin.ext hxL, bdKernel_apply_last hL]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dirac_singleton_ite]
      simp [show L - 1 ≠ L by omega]
    · rw [bdKernel_apply_interior θ ε (by omega) (by omega)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dirac_singleton_ite]
      simp [show x.val - 1 ≠ x.val by omega]

theorem bdKernel_real_apply_self {L : ℕ} (hL : 1 ≤ L) (θ : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (x : Fin (L + 1)) : ((bdKernel L θ ε) x).real {x} = ε := by
  rw [Measure.real, bdKernel_apply_singleton_self hL, ENNReal.toReal_ofReal hε0]

/-- Exact transition mass `(bdKernel L θ ε x) {y}` in `ℝ≥0∞` for `2 ≤ L`. -/
theorem bdKernel_apply_singleton {L : ℕ} (hL : 2 ≤ L) (θ ε : ℝ) (x y : Fin (L + 1)) :
    bdKernel L θ ε x {y} =
      if x.val = 0 then if y.val = 0 then ENNReal.ofReal ε
        else if y.val = 1 then ENNReal.ofReal (1 - ε) else 0
      else if x.val = L then if y.val = L then ENNReal.ofReal ε
        else if y.val = L - 1 then ENNReal.ofReal (1 - ε) else 0
      else if y.val = x.val - 1 then ENNReal.ofReal ((1 - ε) * (1 - θ))
      else if y.val = x.val then ENNReal.ofReal ε
      else if y.val = x.val + 1 then ENNReal.ofReal ((1 - ε) * θ) else 0 := by
  by_cases hx0 : x.val = 0
  · rw [ite_eq_left hx0, show x = 0 from Fin.ext hx0, bdKernel_apply_zero (by omega)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dirac_singleton_ite]
    split_ifs <;> simp <;> omega
  · by_cases hxL : x.val = L
    · rw [ite_eq_right hx0, ite_eq_left hxL, show x = ⟨L, Nat.lt_succ_self L⟩ from Fin.ext hxL,
        bdKernel_apply_last (by omega)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dirac_singleton_ite]
      split_ifs <;> simp <;> omega
    · rw [ite_eq_right hx0, ite_eq_right hxL, bdKernel_apply_interior θ ε (by omega) (by omega)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dirac_singleton_ite]
      simp only [eq_comm (a := x.val - 1), eq_comm (a := x.val), eq_comm (a := x.val + 1)]
      split_ifs <;> simp <;> omega

/-- Exact real transition probability `((bdKernel L θ ε) x).real {y}` for `2 ≤ L` and
`θ, ε ∈ [0, 1]`. -/
theorem bdKernel_real_apply {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : Fin (L + 1)) :
    ((bdKernel L θ ε) x).real {y} =
      if x.val = 0 then if y.val = 0 then ε else if y.val = 1 then 1 - ε else 0
      else if x.val = L then if y.val = L then ε else if y.val = L - 1 then 1 - ε else 0
      else if y.val = x.val - 1 then (1 - ε) * (1 - θ)
      else if y.val = x.val then ε
      else if y.val = x.val + 1 then (1 - ε) * θ else 0 := by
  rw [Measure.real, bdKernel_apply_singleton hL]
  split_ifs <;> simp only [ENNReal.toReal_ofReal hε0, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 - ε) * (1 - θ)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 - ε) * θ), ENNReal.toReal_zero]

theorem bdKernel_apply_castSucc_succ {L : ℕ} (hL : 2 ≤ L) (θ ε : ℝ) (j : Fin L) :
    bdKernel L θ ε j.castSucc {j.succ} =
      if j.val = 0 then ENNReal.ofReal (1 - ε) else ENNReal.ofReal ((1 - ε) * θ) := by
  rw [bdKernel_apply_singleton hL]; simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases hj0 : j.val = 0 <;>
    simp [hj0, Nat.ne_of_lt j.isLt, show j.val + 1 ≠ j.val - 1 by omega]

theorem bdKernel_real_apply_castSucc_succ {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 ≤ θ)
    (hε1 : ε ≤ 1) (j : Fin L) :
    ((bdKernel L θ ε) j.castSucc).real {j.succ} = (1 - ε) * (if j.val = 0 then 1 else θ) := by
  rw [Measure.real, bdKernel_apply_castSucc_succ hL]
  by_cases hj0 : j.val = 0 <;> simp [hj0, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hε1) hθ0)]

theorem bdKernel_apply_succ_castSucc {L : ℕ} (hL : 2 ≤ L) (θ ε : ℝ) (j : Fin L) :
    bdKernel L θ ε j.succ {j.castSucc} =
      if j.val + 1 = L then ENNReal.ofReal (1 - ε) else ENNReal.ofReal ((1 - ε) * (1 - θ)) := by
  rw [bdKernel_apply_singleton hL]; simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases hjL : j.val + 1 = L
  · simp [show j.val = L - 1 by omega, show L ≠ 0 by omega,
      show L - 1 + 1 = L by omega, show L - 1 ≠ L by omega]
  · simp [hjL]

theorem bdKernel_real_apply_succ_castSucc {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ1 : θ ≤ 1)
    (hε1 : ε ≤ 1) (j : Fin L) :
    ((bdKernel L θ ε) j.succ).real {j.castSucc} =
      (1 - ε) * (if j.val + 1 = L then 1 else 1 - θ) := by
  rw [Measure.real, bdKernel_apply_succ_castSucc hL]
  by_cases hjL : j.val + 1 = L <;> simp [hjL, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hε1) (sub_nonneg.mpr hθ1))]

theorem bdKernel_apply_singleton_eq_zero_of_dist {L : ℕ} (hL : 2 ≤ L) (θ ε : ℝ)
    {x y : Fin (L + 1)} (hdist : x.val + 1 < y.val ∨ y.val + 1 < x.val) :
    bdKernel L θ ε x {y} = 0 := by
  rw [bdKernel_apply_singleton hL]
  rcases hdist with hxy | hyx <;> split_ifs <;> first | rfl | omega

theorem bdKernel_real_apply_eq_zero_of_dist {L : ℕ} (hL : 2 ≤ L) (θ ε : ℝ)
    {x y : Fin (L + 1)} (hdist : x.val + 1 < y.val ∨ y.val + 1 < x.val) :
    ((bdKernel L θ ε) x).real {y} = 0 := by
  rw [Measure.real, bdKernel_apply_singleton_eq_zero_of_dist hL θ ε hdist, ENNReal.toReal_zero]

private lemma integrable_dirac_smul_real {n : ℕ} (c : ℝ) (a : Fin n) (g : Fin n → ℝ) :
    Integrable g (ENNReal.ofReal c • Measure.dirac a) := by
  refine ⟨(measurable_of_countable g).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top

theorem bdKernel_integralOp_zero {L : ℕ} (hL : 1 ≤ L) {θ ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (g : Fin (L + 1) → ℝ) :
    (bdKernel L θ ε).integralOp g 0 = ε * g 0 + (1 - ε) * g ⟨1, by omega⟩ := by
  have hm := (measurable_of_countable g).stronglyMeasurable
  rw [Kernel.integralOp_apply, bdKernel_apply_zero hL,
    integral_add_measure (integrable_dirac_smul_real _ _ g) (integrable_dirac_smul_real _ _ g),
    integral_smul_measure, integral_smul_measure, integral_dirac' g _ hm, integral_dirac' g _ hm]
  simp only [ENNReal.toReal_ofReal hε0, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1), smul_eq_mul]
  rfl

theorem bdKernel_integralOp_interior {L : ℕ} {θ ε : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (g : Fin (L + 1) → ℝ) {x : Fin (L + 1)}
    (hx0 : 1 ≤ x.val) (hxL : x.val ≤ L - 1) :
    (bdKernel L θ ε).integralOp g x =
      (1 - ε) * (1 - θ) * g ⟨x.val - 1, by omega⟩ + ε * g x +
        (1 - ε) * θ * g ⟨x.val + 1, by omega⟩ := by
  have hm := (measurable_of_countable g).stronglyMeasurable
  have h1 := integrable_dirac_smul_real ((1 - ε) * (1 - θ)) ⟨x.val - 1, by omega⟩ g
  have h2 := integrable_dirac_smul_real ε x g
  rw [Kernel.integralOp_apply, bdKernel_apply_interior θ ε hx0 hxL,
    integral_add_measure (h1.add_measure h2) (integrable_dirac_smul_real _ _ g),
    integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac' g _ hm, integral_dirac' g _ hm, integral_dirac' g _ hm]
  simp only [ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hε1) (sub_nonneg.mpr hθ1)),
    ENNReal.toReal_ofReal hε0, ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hε1) hθ0),
    smul_eq_mul]

/-! ### 2. Stationary Distribution (`bdPiGeneral` and Closed-Form `bdPi`) -/

/-- Ratio `ρ = θ / (1 - θ)` parametrizing the invariant distribution of `bdKernel L θ ε`. -/
def bdRho (θ : ℝ) : ℝ := θ / (1 - θ)

theorem bdRho_def (θ : ℝ) : bdRho θ = θ / (1 - θ) := by rfl
theorem bdRho_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) : 0 ≤ bdRho θ :=
  div_nonneg hθ0 (sub_pos.mpr hθ1).le
theorem bdRho_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) : 0 < bdRho θ := div_pos hθ0 (sub_pos.mpr hθ1)
theorem bdRho_lt_one {θ : ℝ} (hθ1 : θ < 1 / 2) : bdRho θ < 1 := by
  rw [bdRho_def, div_lt_one (by linarith)]; linarith
theorem bdRho_ne_one {θ : ℝ} (hθ1 : θ < 1) (hne : θ ≠ 1 / 2) : bdRho θ ≠ 1 := by
  rw [bdRho_def, ne_eq, div_eq_one_iff_eq (sub_pos.mpr hθ1).ne']; intro h; apply hne; linarith

/-- Unnormalized reversible weights `w(0) = 1`, `w(x) = (1 + ρ) ρ^(x - 1)` for `1 ≤ x ≤ L - 1`,
and `w(L) = ρ^(L - 1)` where `ρ = θ / (1 - θ)`. -/
def bdWeight (L : ℕ) (θ : ℝ) (x : Fin (L + 1)) : ℝ :=
  if x.val = 0 then 1 else if x.val = L then bdRho θ ^ (L - 1)
  else (1 + bdRho θ) * bdRho θ ^ (x.val - 1)

theorem bdWeight_def (L : ℕ) (θ : ℝ) (x : Fin (L + 1)) :
    bdWeight L θ x = if x.val = 0 then 1 else if x.val = L then bdRho θ ^ (L - 1)
      else (1 + bdRho θ) * bdRho θ ^ (x.val - 1) := by rfl
theorem bdWeight_zero (L : ℕ) (θ : ℝ) : bdWeight L θ 0 = 1 := by simp [bdWeight_def]
theorem bdWeight_last {L : ℕ} (hL : 1 ≤ L) (θ : ℝ) :
    bdWeight L θ ⟨L, Nat.lt_succ_self L⟩ = bdRho θ ^ (L - 1) := by
  simp [bdWeight_def, show L ≠ 0 by omega]
theorem bdWeight_interior {L : ℕ} (θ : ℝ) {x : Fin (L + 1)} (hx0 : 1 ≤ x.val)
    (hxL : x.val ≤ L - 1) : bdWeight L θ x = (1 + bdRho θ) * bdRho θ ^ (x.val - 1) := by
  simp [bdWeight_def, show x.val ≠ 0 by omega, show x.val ≠ L by omega]
theorem bdWeight_nonneg {L : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (x : Fin (L + 1)) :
    0 ≤ bdWeight L θ x := by
  have hρ := bdRho_nonneg hθ0 hθ1; rw [bdWeight_def]; split_ifs <;> positivity
theorem bdWeight_pos {L : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (x : Fin (L + 1)) :
    0 < bdWeight L θ x := by
  have hρ := bdRho_pos hθ0 hθ1; rw [bdWeight_def]; split_ifs <;> positivity

/-- Sum of unnormalized weights: `∑_{x=0}^L w(x) = 2 ∑_{k=0}^{L-1} ρ^k` for all `L ≥ 2`. -/
theorem bdWeight_sum_eq {L : ℕ} (hL : 2 ≤ L) (θ : ℝ) :
    ∑ x : Fin (L + 1), bdWeight L θ x = 2 * ∑ k ∈ Finset.range L, bdRho θ ^ k := by
  set ρ := bdRho θ; set g : ℕ → ℝ := fun i ↦ if hi : i < L + 1 then bdWeight L θ ⟨i, hi⟩ else 0
  have hLsub : L = (L - 1) + 1 := by omega
  have hfin : ∑ x : Fin (L + 1), bdWeight L θ x = ∑ i ∈ Finset.range (L + 1), g i := by
    rw [← Fin.sum_univ_eq_sum_range g (L + 1)]
    exact Finset.sum_congr rfl fun x _ ↦ by dsimp only [g]; rw [dite_eq_left x.isLt]
  have hg_int : ∑ k ∈ Finset.range (L - 1), g (k + 1) =
      ∑ k ∈ Finset.range (L - 1), (ρ ^ k + ρ ^ (k + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_; have := Finset.mem_range.mp hk
    rw [show g (k + 1) = bdWeight L θ ⟨k + 1, by omega⟩ from dite_eq_left (by omega),
      bdWeight_interior θ (x := ⟨k + 1, by omega⟩) (Nat.succ_pos k) (by dsimp; omega)]
    change (1 + ρ) * ρ ^ (k + 1 - 1) = ρ ^ k + ρ ^ (k + 1); rw [Nat.add_sub_cancel]; ring
  have hk1 : ∑ k ∈ Finset.range (L - 1), ρ ^ k + ρ ^ (L - 1) = ∑ k ∈ Finset.range L, ρ ^ k := by
    conv_rhs => rw [hLsub, Finset.sum_range_succ]
  have hk2 : 1 + ∑ k ∈ Finset.range (L - 1), ρ ^ (k + 1) = ∑ k ∈ Finset.range L, ρ ^ k := by
    conv_rhs => rw [hLsub, Finset.sum_range_succ', pow_zero, add_comm]
  rw [hfin, Finset.sum_range_succ,
    show g L = ρ ^ (L - 1) by
      dsimp only [g]; rw [dite_eq_left (Nat.lt_succ_self L), bdWeight_last (by omega)],
    show ∑ i ∈ Finset.range L, g i = g 0 + ∑ k ∈ Finset.range (L - 1), g (k + 1) by
      conv_lhs => rw [hLsub, Finset.sum_range_succ', add_comm],
    show g 0 = 1 by simp [g, bdWeight_zero], hg_int, Finset.sum_add_distrib]; linarith

theorem bdWeight_sum_pos {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    0 < ∑ x : Fin (L + 1), bdWeight L θ x := by
  rw [bdWeight_sum_eq hL, show L = (L - 1) + 1 by omega, Finset.sum_range_succ', pow_zero]
  linarith [show 0 ≤ ∑ k ∈ Finset.range (L - 1), bdRho θ ^ (k + 1) from
    Finset.sum_nonneg fun k _ ↦ pow_nonneg (bdRho_nonneg hθ0 hθ1) (k + 1)]

private lemma sum_ofReal_dirac_singleton {n : ℕ} (w : Fin n → ℝ) (x : Fin n) :
    (Measure.sum fun y : Fin n ↦ ENNReal.ofReal (w y) • Measure.dirac y) {x} =
      ENNReal.ofReal (w x) := by
  rw [Measure.sum_apply_of_countable _ {x}, tsum_eq_single x]
  · simp
  · intro y hy
    simp [_root_.smul_apply, smul_eq_mul, dirac_singleton_of_ne_fin (Fin.val_ne_of_ne hy)]

/-- General invariant distribution `bdPiGeneral L θ` on `Fin (L + 1)` defined for all `θ ∈ (0, 1)`
(including `θ = 1 / 2`) by normalizing the reversible weights `bdWeight L θ`. -/
def bdPiGeneral (L : ℕ) (θ : ℝ) : Measure (Fin (L + 1)) :=
  Measure.sum fun x : Fin (L + 1) ↦
    ENNReal.ofReal (bdWeight L θ x / ∑ y : Fin (L + 1), bdWeight L θ y) • Measure.dirac x

theorem bdPiGeneral_def (L : ℕ) (θ : ℝ) :
    bdPiGeneral L θ = Measure.sum fun x : Fin (L + 1) ↦
      ENNReal.ofReal (bdWeight L θ x / ∑ y : Fin (L + 1), bdWeight L θ y) • Measure.dirac x := by
  rfl

@[simp]
theorem bdPiGeneral_apply_singleton (L : ℕ) (θ : ℝ) (x : Fin (L + 1)) :
    bdPiGeneral L θ {x} =
      ENNReal.ofReal (bdWeight L θ x / ∑ y : Fin (L + 1), bdWeight L θ y) :=
  sum_ofReal_dirac_singleton _ x

theorem bdPiGeneral_real_apply_singleton {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (x : Fin (L + 1)) :
    (bdPiGeneral L θ).real {x} = bdWeight L θ x / ∑ y : Fin (L + 1), bdWeight L θ y := by
  rw [Measure.real, bdPiGeneral_apply_singleton,
    ENNReal.toReal_ofReal (div_nonneg (bdWeight_nonneg hθ0 hθ1 x) (bdWeight_sum_pos hL hθ0 hθ1).le)]

theorem bdPiGeneral_real_pos {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (x : Fin (L + 1)) : 0 < (bdPiGeneral L θ).real {x} := by
  rw [bdPiGeneral_real_apply_singleton hL hθ0.le hθ1]
  exact div_pos (bdWeight_pos hθ0 hθ1 x) (bdWeight_sum_pos hL hθ0.le hθ1)

/-- For `2 ≤ L` and `0 ≤ θ < 1`, `bdPiGeneral L θ` is a probability measure. -/
theorem isProbabilityMeasure_bdPiGeneral {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) : IsProbabilityMeasure (bdPiGeneral L θ) := by
  refine ⟨?_⟩
  rw [bdPiGeneral_def, Measure.sum_apply_of_countable _ Set.univ, tsum_fintype]
  simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦
      div_nonneg (bdWeight_nonneg hθ0 hθ1 x) (bdWeight_sum_pos hL hθ0 hθ1).le),
    ← Finset.sum_div, div_self (bdWeight_sum_pos hL hθ0 hθ1).ne', ENNReal.ofReal_one]

/-- Closed-form stationary weights `π(x)` for `θ < 1 / 2` from Proposition 4.1
(`sec-application-birth-death.tex:40-46`). -/
def bdPiWeight (L : ℕ) (θ : ℝ) (x : Fin (L + 1)) : ℝ :=
  let ρ := bdRho θ; let π₀ := (1 - ρ) / (2 * (1 - ρ ^ L))
  if x.val = 0 then π₀ else if x.val = L then π₀ * ρ ^ (L - 1) else π₀ * (1 + ρ) * ρ ^ (x.val - 1)

theorem bdPiWeight_def (L : ℕ) (θ : ℝ) (x : Fin (L + 1)) :
    bdPiWeight L θ x = let ρ := bdRho θ; let π₀ := (1 - ρ) / (2 * (1 - ρ ^ L))
      if x.val = 0 then π₀
      else if x.val = L then π₀ * ρ ^ (L - 1) else π₀ * (1 + ρ) * ρ ^ (x.val - 1) := by rfl

theorem bdPiWeight_eq_mul_bdWeight (L : ℕ) (θ : ℝ) (x : Fin (L + 1)) :
    bdPiWeight L θ x = ((1 - bdRho θ) / (2 * (1 - bdRho θ ^ L))) * bdWeight L θ x := by
  rw [bdPiWeight_def, bdWeight_def]; split_ifs <;> ring

theorem bdPiWeight_nonneg {L : ℕ} (hL : 1 ≤ L) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2)
    (x : Fin (L + 1)) : 0 ≤ bdPiWeight L θ x := by
  have hρ0 := bdRho_nonneg hθ0 (by linarith); have hρ1 := bdRho_lt_one hθ1
  have hpow : bdRho θ ^ L < 1 := pow_lt_one₀ hρ0 hρ1 (by omega)
  rw [bdPiWeight_eq_mul_bdWeight]
  exact mul_nonneg (div_nonneg (sub_pos.mpr hρ1).le (by linarith))
    (bdWeight_nonneg hθ0 (by linarith) x)

/-- Closed-form invariant distribution `bdPi L θ` on `Fin (L + 1)` for `θ < 1 / 2` from
Proposition 4.1 (`sec-application-birth-death.tex:38-48`). -/
def bdPi (L : ℕ) (θ : ℝ) : Measure (Fin (L + 1)) :=
  Measure.sum fun x : Fin (L + 1) ↦ ENNReal.ofReal (bdPiWeight L θ x) • Measure.dirac x

theorem bdPi_def (L : ℕ) (θ : ℝ) :
    bdPi L θ = Measure.sum fun x : Fin (L + 1) ↦
      ENNReal.ofReal (bdPiWeight L θ x) • Measure.dirac x := by rfl

@[simp]
theorem bdPi_apply_singleton (L : ℕ) (θ : ℝ) (x : Fin (L + 1)) :
    bdPi L θ {x} = ENNReal.ofReal (bdPiWeight L θ x) := sum_ofReal_dirac_singleton _ x

theorem bdPi_real_apply_singleton {L : ℕ} (hL : 1 ≤ L) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2)
    (x : Fin (L + 1)) : (bdPi L θ).real {x} = bdPiWeight L θ x := by
  rw [Measure.real, bdPi_apply_singleton, ENNReal.toReal_ofReal (bdPiWeight_nonneg hL hθ0 hθ1 x)]

theorem bdPi_real_apply_zero {L : ℕ} (hL : 1 ≤ L) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) :
    (bdPi L θ).real {0} = (1 - bdRho θ) / (2 * (1 - bdRho θ ^ L)) := by
  rw [bdPi_real_apply_singleton hL hθ0 hθ1 0, bdPiWeight_def]; simp

theorem bdPi_real_apply_last {L : ℕ} (hL : 1 ≤ L) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) :
    (bdPi L θ).real {⟨L, Nat.lt_succ_self L⟩} = (bdPi L θ).real {0} * bdRho θ ^ (L - 1) := by
  rw [bdPi_real_apply_singleton hL hθ0 hθ1 _, bdPi_real_apply_zero hL hθ0 hθ1, bdPiWeight_def]
  simp [show L ≠ 0 by omega]

theorem bdPi_real_apply_interior {L : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2)
    {x : Fin (L + 1)} (hx0 : 1 ≤ x.val) (hxL : x.val ≤ L - 1) :
    (bdPi L θ).real {x} = (bdPi L θ).real {0} * (1 + bdRho θ) * bdRho θ ^ (x.val - 1) := by
  rw [bdPi_real_apply_singleton (by omega) hθ0 hθ1 x, bdPi_real_apply_zero (by omega) hθ0 hθ1,
    bdPiWeight_def]
  simp [show x.val ≠ 0 by omega, show x.val ≠ L by omega]

/-- For `2 ≤ L`, `0 ≤ θ < 1`, and `θ ≠ 1 / 2`, `bdPiGeneral L θ` equals `bdPi L θ`. -/
theorem bdPiGeneral_eq_bdPi {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hne : θ ≠ 1 / 2) : bdPiGeneral L θ = bdPi L θ := by
  rw [Measure.ext_iff_singleton]; intro x
  rw [bdPiGeneral_apply_singleton, bdPi_apply_singleton, bdPiWeight_eq_mul_bdWeight,
    bdWeight_sum_eq hL, div_eq_inv_mul]; congr 1
  have hsum_ne : ∑ k ∈ Finset.range L, bdRho θ ^ k ≠ 0 := by
    have hpos := bdWeight_sum_pos hL hθ0 hθ1; rw [bdWeight_sum_eq hL] at hpos; linarith
  rw [← geom_sum_mul_neg (bdRho θ) L]
  field_simp [hsum_ne, sub_ne_zero.mpr (bdRho_ne_one hθ1 hne).symm]

theorem isProbabilityMeasure_bdPi {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1 / 2) : IsProbabilityMeasure (bdPi L θ) := by
  rw [← bdPiGeneral_eq_bdPi hL hθ0 (by linarith) (by linarith)]
  exact isProbabilityMeasure_bdPiGeneral hL hθ0 (by linarith)

theorem bdPi_real_pos {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (x : Fin (L + 1)) : 0 < (bdPi L θ).real {x} := by
  rw [← bdPiGeneral_eq_bdPi hL hθ0.le (by linarith) (by linarith)]
  exact bdPiGeneral_real_pos hL hθ0 (by linarith) x

/-! ### 3. Proposition 4.1 (`prop:birth-death-law`) -/

private lemma bdKernel_reaches_up {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hε1 : ε < 1) :
    ∀ (d a b : ℕ) (ha : a < L + 1) (hb : b < L + 1), b = a + d →
      (bdKernel L θ ε).Reaches ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro d; induction d with
  | zero => intro a b ha hb hab; obtain rfl : a = b := (by omega); exact Kernel.Reaches.refl _
  | succ d ih =>
    intro a b ha hb hab
    refine (Kernel.reaches_of_pos (κ := bdKernel L θ ε) (x := ⟨a, ha⟩)
      (y := ⟨a + 1, by omega⟩) ?_).trans (ih (a + 1) b (by omega) hb (by omega))
    change 0 < bdKernel L θ ε (⟨a, by omega⟩ : Fin L).castSucc {(⟨a, by omega⟩ : Fin L).succ}
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    rw [bdKernel_apply_castSucc_succ hL]; split_ifs <;> exact ENNReal.ofReal_pos.mpr (by positivity)

private lemma bdKernel_reaches_down {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ1 : θ < 1) (hε1 : ε < 1) :
    ∀ (d a b : ℕ) (ha : a < L + 1) (hb : b < L + 1), a = b + d →
      (bdKernel L θ ε).Reaches ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro d; induction d with
  | zero => intro a b ha hb hab; obtain rfl : a = b := (by omega); exact Kernel.Reaches.refl _
  | succ d ih =>
    intro a b ha hb hab; let j : Fin L := ⟨a - 1, by omega⟩
    refine (Kernel.reaches_of_pos (κ := bdKernel L θ ε) (x := ⟨a, ha⟩)
      (y := ⟨a - 1, by omega⟩) ?_).trans (ih (a - 1) b (by omega) hb (by omega))
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε1; have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    rw [show (⟨a, ha⟩ : Fin (L + 1)) = j.succ from Fin.ext (by dsimp [j]; omega),
      show (⟨a - 1, by omega⟩ : Fin (L + 1)) = j.castSucc from Fin.ext rfl,
      bdKernel_apply_succ_castSucc hL]; split_ifs <;> exact ENNReal.ofReal_pos.mpr (by positivity)

/-- `bdKernel L θ ε` is counting-measure irreducible for `2 ≤ L`, `0 < θ < 1`, and `ε < 1`. -/
theorem isIrreducible_bdKernel {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hε1 : ε < 1) : (bdKernel L θ ε).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]; intro x y
  rcases le_total x.val y.val with hxy | hyx
  · exact bdKernel_reaches_up hL hθ0 hε1 (y.val - x.val) x.val y.val x.isLt y.isLt (by omega)
  · exact bdKernel_reaches_down hL hθ1 hε1 (x.val - y.val) x.val y.val x.isLt y.isLt (by omega)

/-- `bdKernel L θ ε` is aperiodic whenever `1 ≤ L` and `0 < ε` (self-loops at every state). -/
theorem isAperiodic_bdKernel {L : ℕ} (hL : 1 ≤ L) (θ : ℝ) {ε : ℝ} (hε0 : 0 < ε) :
    (bdKernel L θ ε).IsAperiodic :=
  Kernel.isAperiodic_iff.mpr fun x ↦ Kernel.period_eq_one_of_pos_apply
    (by rw [bdKernel_apply_singleton_self hL]; exact ENNReal.ofReal_pos.mpr hε0)

private lemma bdWeight_mul_bdKernel_real_adjacent {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hε1 : ε ≤ 1) (j : Fin L) :
    bdWeight L θ j.castSucc * ((bdKernel L θ ε) j.castSucc).real {j.succ} =
      bdWeight L θ j.succ * ((bdKernel L θ ε) j.succ).real {j.castSucc} := by
  rw [bdKernel_real_apply_castSucc_succ hL hθ0 hε1 j,
    bdKernel_real_apply_succ_castSucc hL hθ1.le hε1 j]
  have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθ1).ne'
  by_cases hj0 : j.val = 0
  · rw [show j.castSucc = 0 from Fin.ext hj0, bdWeight_zero,
      bdWeight_interior θ (by simp [hj0]) (by simp [hj0]; omega), ite_eq_left hj0,
      ite_eq_right (by omega : j.val + 1 ≠ L), bdRho_def]
    simp [hj0]; field_simp [h1θ]; ring
  · by_cases hjL : j.val + 1 = L
    · rw [bdWeight_interior θ (by simp; omega) (by simp; omega),
        show j.succ = ⟨L, Nat.lt_succ_self L⟩ from Fin.ext (by simp [hjL]),
        bdWeight_last (by omega : 1 ≤ L), ite_eq_right hj0, ite_eq_left hjL,
        show bdRho θ ^ (L - 1) = bdRho θ ^ (j.val - 1) * bdRho θ by
          rw [show L - 1 = (j.val - 1) + 1 by omega, pow_succ], bdRho_def]
      simp; field_simp [h1θ]; ring
    · rw [bdWeight_interior θ (by simp; omega) (by simp; omega),
        bdWeight_interior θ (by simp) (by simp; omega), ite_eq_right hj0, ite_eq_right hjL,
        show bdRho θ ^ (j.succ.val - 1) = bdRho θ ^ (j.val - 1) * bdRho θ by
          simp only [Fin.val_succ, add_tsub_cancel_right]
          conv_lhs => rw [show j.val = (j.val - 1) + 1 by omega, pow_succ], bdRho_def]
      simp; field_simp [h1θ]

theorem bdPiGeneral_real_mul_bdKernel_real_symm {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hε1 : ε ≤ 1) (x y : Fin (L + 1)) :
    (bdPiGeneral L θ).real {x} * ((bdKernel L θ ε) x).real {y} =
      (bdPiGeneral L θ).real {y} * ((bdKernel L θ ε) y).real {x} := by
  rw [bdPiGeneral_real_apply_singleton hL hθ0 hθ1 x,
    bdPiGeneral_real_apply_singleton hL hθ0 hθ1 y, div_mul_eq_mul_div, div_mul_eq_mul_div]; congr 1
  by_cases hxy : x.val = y.val
  · obtain rfl : x = y := Fin.ext hxy; rfl
  · by_cases hup : x.val + 1 = y.val
    · let j : Fin L := ⟨x.val, by omega⟩
      rw [show x = j.castSucc from Fin.ext rfl, show y = j.succ from Fin.ext (by simp [j, hup])]
      exact bdWeight_mul_bdKernel_real_adjacent hL hθ0 hθ1 hε1 j
    · by_cases hdn : y.val + 1 = x.val
      · let j : Fin L := ⟨y.val, by omega⟩
        rw [show y = j.castSucc from Fin.ext rfl, show x = j.succ from Fin.ext (by simp [j, hdn])]
        exact (bdWeight_mul_bdKernel_real_adjacent hL hθ0 hθ1 hε1 j).symm
      · have hdist : x.val + 1 < y.val ∨ y.val + 1 < x.val := by omega
        rw [bdKernel_real_apply_eq_zero_of_dist hL θ ε hdist,
          bdKernel_real_apply_eq_zero_of_dist hL θ ε hdist.symm, mul_zero, mul_zero]

/-- `bdKernel L θ ε` is reversible with respect to `bdPiGeneral L θ`. -/
theorem isReversible_bdKernel_bdPiGeneral {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (bdKernel L θ ε).IsReversible (bdPiGeneral L θ) := by
  rw [Kernel.isReversible_iff_singleton]; intro x y
  have := isMarkovKernel_bdKernel (L := L) hθ0 hθ1.le hε0 hε1
  have := isProbabilityMeasure_bdPiGeneral hL hθ0 hθ1
  rw [← ENNReal.ofReal_toReal (measure_ne_top (bdPiGeneral L θ) {x}),
    ← ENNReal.ofReal_toReal (measure_ne_top (bdPiGeneral L θ) {y}),
    ← ENNReal.ofReal_toReal (measure_ne_top (bdKernel L θ ε x) {y}),
    ← ENNReal.ofReal_toReal (measure_ne_top (bdKernel L θ ε y) {x}),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact congrArg ENNReal.ofReal (bdPiGeneral_real_mul_bdKernel_real_symm hL hθ0 hθ1 hε1 x y)

/-- `bdPiGeneral L θ` is invariant under `bdKernel L θ ε`. -/
theorem invariant_bdKernel_bdPiGeneral {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (bdKernel L θ ε).Invariant (bdPiGeneral L θ) :=
  have := isMarkovKernel_bdKernel (L := L) hθ0 hθ1.le hε0 hε1
  (isReversible_bdKernel_bdPiGeneral hL hθ0 hθ1 hε0 hε1).invariant

/-- Every invariant probability measure for `bdKernel L θ ε` (`2 ≤ L`, `0 < θ < 1`, `0 ≤ ε < 1`)
equals `bdPiGeneral L θ`. -/
theorem eq_bdPiGeneral_of_invariant {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) {π' : Measure (Fin (L + 1))} [IsProbabilityMeasure π']
    (hπ' : (bdKernel L θ ε).Invariant π') : π' = bdPiGeneral L θ :=
  have := isMarkovKernel_bdKernel (L := L) hθ0.le hθ1.le hε0 hε1.le
  have := isIrreducible_bdKernel hL hθ0 hθ1 hε1
  have := isProbabilityMeasure_bdPiGeneral hL hθ0.le hθ1
  hπ'.eq_of_isProbabilityMeasure (invariant_bdKernel_bdPiGeneral hL hθ0.le hθ1 hε0 hε1.le)

/-- Multi-step global Doeblin minorization for `bdKernel L θ ε` (`2 ≤ L`, `0 < θ < 1`,
`0 < ε < 1`), obtained via `IsAperiodic.eventually_pos_pow_apply_singleton` on `Fin (L + 1)`. -/
theorem exists_isDoeblinMinorized_bdKernel {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (n₀ : ℕ), 0 < n₀ ∧ ∃ (δ : ℝ), 0 < δ ∧ ∃ (ν : Measure (Fin (L + 1))),
      IsProbabilityMeasure ν ∧ IsDoeblinMinorized ((bdKernel L θ ε) ^ n₀) δ ν := by
  have := isMarkovKernel_bdKernel (L := L) hθ0.le hθ1.le hε0.le hε1.le
  have := isIrreducible_bdKernel hL hθ0 hθ1 hε1
  have hap := isAperiodic_bdKernel (by omega : 1 ≤ L) θ hε0
  obtain ⟨n₀, hn₀, hpos⟩ := ((eventually_gt_atTop 0).and (Filter.eventually_all.mpr
    fun p : Fin (L + 1) × Fin (L + 1) ↦ hap.eventually_pos_pow_apply_singleton p.1 p.2)).exists
  set δ : ℝ := (Finset.univ : Finset (Fin (L + 1))).inf' Finset.univ_nonempty
    (fun x ↦ (((bdKernel L θ ε) ^ n₀) x).real {0})
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun x _ ↦
    ENNReal.toReal_pos (hpos (x, 0)).ne' (measure_ne_top _ _)
  refine ⟨n₀, hn₀, δ, hδ, Measure.dirac 0, inferInstance,
    isDoeblinMinorized_iff.mpr ⟨hδ.le, inferInstance, fun x B hB ↦ ?_⟩⟩
  by_cases h0B : (0 : Fin (L + 1)) ∈ B
  · rw [Measure.dirac_apply_of_mem h0B, mul_one]
    exact (ENNReal.ofReal_le_ofReal (Finset.inf'_le _ (Finset.mem_univ x))).trans
      ((ENNReal.ofReal_toReal (measure_ne_top _ _)).le.trans (measure_mono (by simpa)))
  · simp [Measure.dirac_apply' _ hB, h0B]

/-- `bdKernel L θ ε` is uniformly ergodic with respect to `bdPiGeneral L θ`. -/
theorem isUniformlyErgodic_bdKernel {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) : IsUniformlyErgodic (bdKernel L θ ε) (bdPiGeneral L θ) := by
  have := isMarkovKernel_bdKernel (L := L) hθ0.le hθ1.le hε0.le hε1.le
  have := isProbabilityMeasure_bdPiGeneral hL hθ0.le hθ1
  obtain ⟨n₀, hn₀, δ, hδ, ν, _, hD⟩ := exists_isDoeblinMinorized_bdKernel hL hθ0 hθ1 hε0 hε1
  exact isUniformlyErgodic_of_isDoeblinMinorized hD hn₀ hδ
    (invariant_bdKernel_bdPiGeneral hL hθ0.le hθ1 hε0.le hε1.le)

/-- Every state of `Fin (L + 1)` is positive recurrent for `bdKernel L θ ε`. -/
theorem isPositiveRecurrent_bdKernel {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hε1 : ε < 1) [IsMarkovKernel (bdKernel L θ ε)] (x : Fin (L + 1)) :
    (bdKernel L θ ε).IsPositiveRecurrent x :=
  have := isIrreducible_bdKernel hL hθ0 hθ1 hε1
  (bdKernel L θ ε).isPositiveRecurrent_of_finite x

/-- **Proposition 4.1 (`prop:birth-death-law`)**: for `L ≥ 2` and `θ, ε ∈ (0, 1)`, `bdKernel L θ ε`
is Markov, irreducible, aperiodic, positive recurrent, reversible with respect to its unique
invariant probability measure `bdPiGeneral L θ`, uniformly ergodic, and multi-step Doeblin
minorized; for `θ < 1 / 2`, `bdPiGeneral L θ = bdPi L θ` with explicit closed-form weights. -/
theorem prop_4_1_birth_death_law {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsMarkovKernel (bdKernel L θ ε) ∧ (bdKernel L θ ε).IsIrreducible Measure.count ∧
      (bdKernel L θ ε).IsAperiodic ∧
      (∀ [IsMarkovKernel (bdKernel L θ ε)] (x : Fin (L + 1)),
        (bdKernel L θ ε).IsPositiveRecurrent x) ∧
      (bdKernel L θ ε).IsReversible (bdPiGeneral L θ) ∧ IsProbabilityMeasure (bdPiGeneral L θ) ∧
      (bdKernel L θ ε).Invariant (bdPiGeneral L θ) ∧
      IsUniformlyErgodic (bdKernel L θ ε) (bdPiGeneral L θ) ∧
      (∀ π' : Measure (Fin (L + 1)), IsProbabilityMeasure π' → (bdKernel L θ ε).Invariant π' →
        π' = bdPiGeneral L θ) ∧
      (∃ (n₀ : ℕ), 0 < n₀ ∧ ∃ (δ : ℝ), 0 < δ ∧ ∃ (ν : Measure (Fin (L + 1))),
        IsProbabilityMeasure ν ∧ IsDoeblinMinorized ((bdKernel L θ ε) ^ n₀) δ ν) ∧
      (θ < 1 / 2 → bdPiGeneral L θ = bdPi L θ ∧ IsProbabilityMeasure (bdPi L θ) ∧
        (bdKernel L θ ε).IsReversible (bdPi L θ) ∧ (bdKernel L θ ε).Invariant (bdPi L θ) ∧
        (bdPi L θ).real {0} = (1 - bdRho θ) / (2 * (1 - bdRho θ ^ L)) ∧
        (∀ x : Fin (L + 1), 1 ≤ x.val → x.val ≤ L - 1 → (bdPi L θ).real {x} =
          (bdPi L θ).real {0} * (1 + bdRho θ) * bdRho θ ^ (x.val - 1)) ∧
        (bdPi L θ).real {⟨L, Nat.lt_succ_self L⟩} = (bdPi L θ).real {0} * bdRho θ ^ (L - 1)) := by
  refine ⟨isMarkovKernel_bdKernel hθ0.le hθ1.le hε0.le hε1.le,
    isIrreducible_bdKernel hL hθ0 hθ1 hε1, isAperiodic_bdKernel (by omega : 1 ≤ L) θ hε0,
    fun x ↦ isPositiveRecurrent_bdKernel hL hθ0 hθ1 hε1 x,
    isReversible_bdKernel_bdPiGeneral hL hθ0.le hθ1 hε0.le hε1.le,
    isProbabilityMeasure_bdPiGeneral hL hθ0.le hθ1,
    invariant_bdKernel_bdPiGeneral hL hθ0.le hθ1 hε0.le hε1.le,
    isUniformlyErgodic_bdKernel hL hθ0 hθ1 hε0 hε1,
    fun _ _ hinv ↦ eq_bdPiGeneral_of_invariant hL hθ0 hθ1 hε0.le hε1 hinv,
    exists_isDoeblinMinorized_bdKernel hL hθ0 hθ1 hε0 hε1, fun hθhalf ↦ ?_⟩
  have heq := bdPiGeneral_eq_bdPi hL hθ0.le hθ1 hθhalf.ne
  refine ⟨heq, isProbabilityMeasure_bdPi hL hθ0.le hθhalf,
    heq ▸ isReversible_bdKernel_bdPiGeneral hL hθ0.le hθ1 hε0.le hε1.le,
    heq ▸ invariant_bdKernel_bdPiGeneral hL hθ0.le hθ1 hε0.le hε1.le,
    bdPi_real_apply_zero (by omega : 1 ≤ L) hθ0.le hθhalf,
    fun x hx0 hxL ↦ bdPi_real_apply_interior hθ0.le hθhalf hx0 hxL,
    bdPi_real_apply_last (by omega : 1 ≤ L) hθ0.le hθhalf⟩

/-! ### 4. Lemma 4.1 (`prop:birth-death-variance`) -/

private lemma integral_fintype_eq_sum {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (h : α → ℝ) :
    ∫ x, h x ∂μ = ∑ x : α, μ.real {x} * h x := by
  rw [integral_countable Integrable.of_finite, tsum_fintype]; rfl

private lemma dirichlet_form_eq_two_mul_inner_sub {L : ℕ} (w : Fin (L + 1) → ℝ)
    (p : Fin (L + 1) → Fin (L + 1) → ℝ) (g : Fin (L + 1) → ℝ)
    (hrev : ∀ i j, w i * p i j = w j * p j i) (hrow : ∀ i, ∑ j : Fin (L + 1), p i j = 1) :
    ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), w i * p i j * (g i - g j) ^ 2 =
      2 * ∑ i : Fin (L + 1), w i * (g i - ∑ j : Fin (L + 1), p i j * g j) * g i := by
  simp_rw [show ∀ i j : Fin (L + 1), w i * p i j * (g i - g j) ^ 2 =
      w i * p i j * g i ^ 2 - 2 * (w i * p i j * g i * g j) + w i * p i j * g j ^ 2 from
    fun _ _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [show ∑ i, ∑ j, w i * p i j * g i ^ 2 = ∑ i, w i * g i ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show ∑ j, w i * p i j * g i ^ 2 = w i * g i ^ 2 * ∑ j, p i j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hrow i, mul_one],
    show ∑ i, ∑ j, 2 * (w i * p i j * g i * g j) = 2 * ∑ i, w i * (∑ j, p i j * g j) * g i by
      simp_rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show ∑ i, ∑ j, w i * p i j * g j ^ 2 = ∑ j, w j * g j ^ 2 by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show ∑ i, w i * p i j * g j ^ 2 = w j * g j ^ 2 * ∑ i, p j i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← hrev j i]; ring,
        hrow j, mul_one],
    show ∑ i, w i * (g i - ∑ j, p i j * g j) * g i =
      ∑ i, w i * g i ^ 2 - ∑ i, w i * (∑ j, p i j * g j) * g i by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

private lemma tridiagonal_sum_eq_two_mul {L : ℕ} (A : Fin (L + 1) → Fin (L + 1) → ℝ)
    (hdiag : ∀ i, A i i = 0) (hsym : ∀ i j, A i j = A j i)
    (hdist : ∀ i j : Fin (L + 1), i.val + 1 < j.val ∨ j.val + 1 < i.val → A i j = 0) :
    ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), A i j = 2 * ∑ k : Fin L, A k.castSucc k.succ := by
  have hsplit (i j : Fin (L + 1)) : A i j =
      (if j.val = i.val + 1 then A i j else 0) + (if i.val = j.val + 1 then A i j else 0) := by
    by_cases h1 : j.val = i.val + 1; · rw [ite_eq_left h1, ite_eq_right (by omega), add_zero]
    by_cases h2 : i.val = j.val + 1; · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    by_cases heq : i.val = j.val; · obtain rfl : i = j := Fin.ext heq; exact hdiag i
    · exact hdist i j (by omega)
  have hup : ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (if j.val = i.val + 1 then A i j else 0) =
      ∑ k : Fin L, A k.castSucc k.succ := by
    rw [Fin.sum_univ_castSucc, show ∑ j, (if j.val = (Fin.last L).val + 1 then A _ j else 0) = 0
      from Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by simp; omega), add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k.succ (fun j _ hj ↦ ite_eq_right fun hval ↦
      hj (Fin.ext (by simpa using hval))) (fun h ↦ absurd (Finset.mem_univ k.succ) h),
      ite_eq_left (by simp)]
  have hdn : ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (if i.val = j.val + 1 then A i j else 0) =
      ∑ k : Fin L, A k.castSucc k.succ := by
    rw [Finset.sum_comm]; simp_rw [show ∀ j i, (if i.val = j.val + 1 then A i j else 0) =
      (if i.val = j.val + 1 then A j i else 0) from fun j i ↦ by
        by_cases h : i.val = j.val + 1 <;> simp [h, hsym i j]]; exact hup
  rw [show ∑ i, ∑ j, A i j = _ from
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j]
  simp_rw [Finset.sum_add_distrib, hup, hdn]; ring

private lemma poisson_flux_eq_sum_Iic {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (f_bar g : Fin (L + 1) → ℝ)
    (hpoisson : ∀ x : Fin (L + 1), g x - (bdKernel L θ ε).integralOp g x = f_bar x) :
    ∀ (m : ℕ) (hm : m < L),
      (bdPiGeneral L θ).real {⟨m, by omega⟩} *
          ((bdKernel L θ ε) ⟨m, by omega⟩).real {⟨m + 1, by omega⟩} *
          (g ⟨m, by omega⟩ - g ⟨m + 1, by omega⟩) =
        ∑ i ∈ Finset.Iic (⟨m, by omega⟩ : Fin (L + 1)),
          (bdPiGeneral L θ).real {i} * f_bar i := by
  have := isMarkovKernel_bdKernel (L := L) hθ0 hθ1.le hε0 hε1
  have := isProbabilityMeasure_bdPiGeneral hL hθ0 hθ1
  intro m; induction m with
  | zero =>
    intro hm
    rw [show (⟨0, by omega⟩ : Fin (L + 1)) = 0 from rfl,
      show Finset.Iic (0 : Fin (L + 1)) = {0} by
        ext i; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
        dsimp; omega,
      Finset.sum_singleton, ← hpoisson 0,
      bdKernel_integralOp_zero (by omega : 1 ≤ L) hε0 hε1 g,
      show (0 : Fin (L + 1)) = (⟨0, hm⟩ : Fin L).castSucc from rfl,
      show (⟨1, by omega⟩ : Fin (L + 1)) = (⟨0, hm⟩ : Fin L).succ from rfl,
      bdKernel_real_apply_castSucc_succ hL hθ0 hε1 ⟨0, hm⟩]
    change (bdPiGeneral L θ).real {0} * ((1 - ε) * (if (0 : ℕ) = 0 then 1 else θ)) *
        (g 0 - g ⟨1, by omega⟩) =
      (bdPiGeneral L θ).real {0} * (g 0 - (ε * g 0 + (1 - ε) * g ⟨1, by omega⟩))
    simp; ring
  | succ m ih =>
    intro hm; have hmL : m < L := by omega
    rw [show Finset.Iic (⟨m + 1, by omega⟩ : Fin (L + 1)) =
        insert ⟨m + 1, by omega⟩ (Finset.Iic ⟨m, by omega⟩) by
          ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Iic, Fin.le_def]; omega), ← ih hmL]
    let j : Fin L := ⟨m, hmL⟩; let j1 : Fin L := ⟨m + 1, hm⟩
    have hpo : f_bar j1.castSucc = (1 - ε) * (1 - θ) * (g j1.castSucc - g j.castSucc) +
        (1 - ε) * θ * (g j1.castSucc - g j1.succ) := by
      rw [← hpoisson j1.castSucc,
        bdKernel_integralOp_interior hθ0 hθ1.le hε0 hε1 g (by simp [j1]) (by simp [j1]; omega),
        show (⟨j1.castSucc.val - 1, by omega⟩ : Fin (L + 1)) = j.castSucc from
          Fin.ext (by simp [j1, j]),
        show (⟨j1.castSucc.val + 1, by have := j1.isLt; dsimp [j1] at *; omega⟩ : Fin (L + 1)) =
          j1.succ from Fin.ext (by simp [j1])]; ring
    have hsym : (bdPiGeneral L θ).real {j.castSucc} *
        ((bdKernel L θ ε) j.castSucc).real {j1.castSucc} =
      (bdPiGeneral L θ).real {j1.castSucc} *
        ((bdKernel L θ ε) j.succ).real {j.castSucc} := by
      rw [show j1.castSucc = j.succ from Fin.ext rfl,
        bdPiGeneral_real_mul_bdKernel_real_symm hL hθ0 hθ1 hε1 j.castSucc j.succ]
    rw [show (⟨m + 1, by omega⟩ : Fin (L + 1)) = j1.castSucc from rfl,
      show (⟨m + 2, by omega⟩ : Fin (L + 1)) = j1.succ from rfl,
      show (⟨m, by omega⟩ : Fin (L + 1)) = j.castSucc from rfl,
      bdKernel_real_apply_castSucc_succ hL hθ0 hε1 j1, hpo, hsym,
      bdKernel_real_apply_succ_castSucc hL hθ1.le hε1 j]
    simp only [j, j1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      show m + 1 ≠ L by omega]; ring

/-- **Lemma 4.1 (`prop:birth-death-variance`, general `θ ∈ (0, 1)` form)**: exact cumulative-sum
formula for `(bdKernel L θ ε).asymptoticVariance (bdPiGeneral L θ) f` for any `f : Fin (L + 1) → ℝ`.
-/
theorem lem_4_1_birth_death_variance_general {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (f : Fin (L + 1) → ℝ) :
    let f_bar : Fin (L + 1) → ℝ := fun i ↦ f i - ∫ x, f x ∂(bdPiGeneral L θ)
    (bdKernel L θ ε).asymptoticVariance (bdPiGeneral L θ) f =
      2 * ∑ j : Fin L,
          ((bdPiGeneral L θ).real {j.castSucc} *
            ((bdKernel L θ ε) j.castSucc).real {j.succ})⁻¹ *
            (∑ i ∈ Finset.Iic j.castSucc, (bdPiGeneral L θ).real {i} * f_bar i) ^ 2 -
        ∫ x, f_bar x ^ 2 ∂(bdPiGeneral L θ) := by
  intro f_bar; set P := bdKernel L θ ε; set π := bdPiGeneral L θ
  have := isMarkovKernel_bdKernel (L := L) hθ0.le hθ1.le hε0.le hε1.le
  have := isProbabilityMeasure_bdPiGeneral hL hθ0.le hθ1
  have hinv := invariant_bdKernel_bdPiGeneral hL hθ0.le hθ1 hε0.le hε1.le
  obtain ⟨n₀, hn₀, δ, hδ, ν, _, hD⟩ := exists_isDoeblinMinorized_bdKernel hL hθ0 hθ1 hε0 hε1
  have hf_bdd : ∀ y, |f y| ≤ (Finset.univ : Finset (Fin (L + 1))).sup' Finset.univ_nonempty
      (fun x ↦ |f x|) := fun y ↦ Finset.le_sup' (fun x ↦ |f x|) (Finset.mem_univ y)
  set g := P.poissonSolution π f
  have hpoisson (x : Fin (L + 1)) : g x - P.integralOp g x = f_bar x :=
    Kernel.poissonSolution_sub_integralOp hD hn₀ hδ hinv (measurable_of_countable f) hf_bdd x
  have hsq_id : ∫ x, g x ^ 2 ∂π - ∫ x, P.integralOp g x ^ 2 ∂π =
      2 * ∫ x, f_bar x * g x ∂π - ∫ x, f_bar x ^ 2 ∂π := by
    rw [← integral_sub Integrable.of_finite Integrable.of_finite, ← integral_const_mul,
      ← integral_sub (Integrable.of_finite.const_mul 2) Integrable.of_finite]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [← hpoisson x]; ring
  rw [Kernel.asymptoticVariance_eq_sub hD hn₀ hδ hinv (measurable_of_countable f) hf_bdd, hsq_id]
  congr 1
  rw [show ∫ x, f_bar x * g x ∂π =
      ∑ i : Fin (L + 1), π.real {i} * (g i - ∑ j, (P i).real {j} * g j) * g i by
        rw [integral_fintype_eq_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← integral_fintype_eq_sum (P i) g, ← Kernel.integralOp_apply, hpoisson i]; ring,
    ← dirichlet_form_eq_two_mul_inner_sub (fun i ↦ π.real {i}) (fun i j ↦ (P i).real {j}) g
      (fun i j ↦ bdPiGeneral_real_mul_bdKernel_real_symm hL hθ0.le hθ1 hε1.le i j)
      (fun i ↦ by simp [probReal_univ])]
  let A : Fin (L + 1) → Fin (L + 1) → ℝ :=
    fun i j ↦ π.real {i} * (P i).real {j} * (g i - g j) ^ 2
  have htri := tridiagonal_sum_eq_two_mul A (fun i ↦ by simp [A])
    (fun i j ↦ by
      dsimp [A]; rw [bdPiGeneral_real_mul_bdKernel_real_symm hL hθ0.le hθ1 hε1.le i j]; ring)
    (fun i j h ↦ by
      dsimp [A]; rw [bdKernel_real_apply_eq_zero_of_dist hL θ ε h, mul_zero, zero_mul])
  change ∑ i, ∑ j, A i j = _; rw [htri]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hflux := poisson_flux_eq_sum_Iic hL hθ0.le hθ1 hε0.le hε1.le f_bar g hpoisson j.val j.isLt
  rw [show (⟨j.val, by omega⟩ : Fin (L + 1)) = j.castSucc from Fin.ext rfl,
    show (⟨j.val + 1, by omega⟩ : Fin (L + 1)) = j.succ from Fin.ext rfl] at hflux
  set c : ℝ := π.real {j.castSucc} * (P j.castSucc).real {j.succ}
  have hc_pos : 0 < c := mul_pos (bdPiGeneral_real_pos hL hθ0 hθ1 j.castSucc) (by
    rw [bdKernel_real_apply_castSucc_succ hL hθ0.le hε1.le j]; split_ifs <;> positivity)
  dsimp only [A]
  rw [show g j.castSucc - g j.succ = c⁻¹ * ∑ i ∈ Finset.Iic j.castSucc, π.real {i} * f_bar i by
    rw [← hflux]; field_simp [hc_pos.ne']]
  change c * _ = _; field_simp [hc_pos.ne']

/-- **Lemma 4.1 (`prop:birth-death-variance`)**: for `L ≥ 2`, `0 < θ < 1 / 2`, `0 < ε < 1`, and
any `f : Fin (L + 1) → ℝ`, the asymptotic variance of the empirical estimator of `π(f)` equals
`2 ∑_{j=0}^{L-1} (π(j) P(j+1 | j))⁻¹ (∑_{i=0}^j π(i) \bar{f}(i))^2 - π(\bar{f}^2)`. -/
theorem lem_4_1_birth_death_variance {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) (f : Fin (L + 1) → ℝ) :
    let f_bar : Fin (L + 1) → ℝ := fun i ↦ f i - ∫ x, f x ∂(bdPi L θ)
    (bdKernel L θ ε).asymptoticVariance (bdPi L θ) f =
      2 * ∑ j : Fin L,
          ((bdPi L θ).real {j.castSucc} *
            ((bdKernel L θ ε) j.castSucc).real {j.succ})⁻¹ *
            (∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i} * f_bar i) ^ 2 -
        ∫ x, f_bar x ^ 2 ∂(bdPi L θ) := by
  rw [← bdPiGeneral_eq_bdPi hL hθ0.le (by linarith) hθ1.ne]
  exact lem_4_1_birth_death_variance_general hL hθ0 (by linarith) hε0 hε1 f

/-- Specialization of Lemma 4.1 (`lem_4_1_birth_death_variance`) to the indicator observable
`f = ({x} : Set (Fin (L + 1))).indicator 1`, factoring out `(1 - ε)⁻¹` and reducing the inner
cumulative sums to the CDF `cdf(j) = ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}` as in
Appendix 3.2 (`appendix3.tex:176-204`). -/
theorem asymptoticVariance_bdKernel_indicator {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) (x : Fin (L + 1)) :
    let π := bdPi L θ
    let cdf : Fin L → ℝ := fun j ↦ ∑ i ∈ Finset.Iic j.castSucc, π.real {i}
    let S : Fin L → ℝ := fun j ↦
      if j.castSucc < x then -π.real {x} * cdf j else π.real {x} * (1 - cdf j)
    (bdKernel L θ ε).asymptoticVariance π (({x} : Set (Fin (L + 1))).indicator 1) =
      (2 / (1 - ε)) * ∑ j : Fin L,
          (π.real {j.castSucc} * (if j.val = 0 then 1 else θ))⁻¹ * S j ^ 2 -
        (π.real {x} - π.real {x} ^ 2) := by
  intro π cdf S; have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
  set fx : Fin (L + 1) → ℝ := ({x} : Set (Fin (L + 1))).indicator 1
  have hint_fx : ∫ y, fx y ∂π = π.real {x} := integral_indicator_one (measurableSet_singleton x)
  have hinner (j : Fin L) :
      ∑ i ∈ Finset.Iic j.castSucc, π.real {i} * (fx i - ∫ z, fx z ∂π) = S j := by
    rw [hint_fx, show ∑ i ∈ Finset.Iic j.castSucc, π.real {i} * (fx i - π.real {x}) =
        (∑ i ∈ Finset.Iic j.castSucc, π.real {i} * fx i) - π.real {x} * cdf j by
      simp_rw [mul_sub, Finset.sum_sub_distrib, cdf, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    dsimp only [S]; by_cases hlt : j.castSucc < x
    · rw [ite_eq_left hlt, show ∑ i ∈ Finset.Iic j.castSucc, π.real {i} * fx i = 0 from
        Finset.sum_eq_zero fun i hi ↦ by
          have hne : i ≠ x := fun h ↦ (by simp [hlt] : x ∉ Finset.Iic j.castSucc) (h ▸ hi)
          simp [fx, hne]]; ring
    · rw [ite_eq_right hlt, show ∑ i ∈ Finset.Iic j.castSucc, π.real {i} * fx i = π.real {x} by
        rw [Finset.sum_eq_single x (fun i _ hne ↦ by simp [fx, hne])
          (fun h ↦ absurd (Finset.mem_Iic.mpr (le_of_not_gt hlt)) h)]; simp [fx]]; ring
  have hsq : ∫ y, (fx y - ∫ z, fx z ∂π) ^ 2 ∂π = π.real {x} - π.real {x} ^ 2 := by
    rw [hint_fx, integral_fintype_eq_sum]
    simp_rw [show ∀ y, π.real {y} * (fx y - π.real {x}) ^ 2 = π.real {y} * fx y ^ 2 -
        2 * π.real {x} * (π.real {y} * fx y) + π.real {x} ^ 2 * π.real {y} from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hfx : ∑ y : Fin (L + 1), π.real {y} * fx y = π.real {x} := by
      rw [← integral_fintype_eq_sum, hint_fx]
    rw [show ∑ y : Fin (L + 1), π.real {y} * fx y ^ 2 = π.real {x} by
        simp_rw [show ∀ y, fx y ^ 2 = fx y from fun y ↦ by by_cases hy : y = x <;> simp [fx, hy]]
        exact hfx,
      hfx, show ∑ y : Fin (L + 1), π.real {y} = 1 by simp [probReal_univ]]; ring
  rw [lem_4_1_birth_death_variance hL hθ0 hθ1 hε0 hε1 fx, hsq, div_eq_mul_inv, mul_assoc]
  congr 1; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bdKernel_real_apply_castSucc_succ hL hθ0.le hε1.le j, hinner j]; dsimp only [π]
  field_simp [(sub_pos.mpr hε1).ne', (bdPi_real_pos hL hθ0 hθ1 j.castSucc).ne',
    show (if j.val = 0 then (1 : ℝ) else θ) ≠ 0 by split_ifs <;> linarith]

end Papers.arxiv_2610_04069

end
end
