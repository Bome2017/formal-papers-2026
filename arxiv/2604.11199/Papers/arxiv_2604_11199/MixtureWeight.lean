module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Greaves, "Extended One-Liners for the
   Beta, Gamma, and Dirichlet Distributions with Shape Parameters Below One", arXiv:2604.11199
   (v1), https://arxiv.org/abs/2604.11199v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Positivity

/-!
# Extended One-Liner Primitives and the $\mathrm{Beta}(a, 1-a)$ Mixture Weight

This module formalizes Section 1 (`introduction.tex`) and the first half of Section 2
(`algorithm.tex`, lines 1–91) of Dylan Greaves, *Extended One-Liners for the Beta, Gamma, and
Dirichlet Distributions with Shape Parameters Below One* (`arXiv:2604.11199v1`):

1. **Devroye one-liner primitives (Section 1)**:
   - Indicator operator $\mathbf{1}_{\{x > y\}} = \lceil \mathrm{sign}(x - y) / 2 \rceil$
     (`indGt`, `indGt_eq_ite`).
   - Maximum operator $\max(x, y) = x + (y - x)\mathbf{1}_{\{y > x\}}$ (`max_eq_add_mul_indGt`).
   - Real power operator $x^c = \exp(c \log x)$ for $x > 0$ (`rpow_eq_exp_mul_log`).
   - Two-component mixture one-liner (`oneLinerMixture`,
     `map_uniformMeasure_oneLinerMixture_const`, `IndepFun.hasLaw_oneLinerMixture`): combining two
     transformations via an independent $\mathrm{Unif}(0, 1)$ selector $U_{k+1} < w$ produces the
     convex mixture law $w \mu_F + (1 - w) \mu_G$.
2. **Core $\mathrm{Beta}(a, 1 - a)$ generator definitions (Section 2, Algorithm 1)**:
   - Scaling constant $\kappa(a) = \frac{\sin(\pi a)}{\pi a(1 - a)}$ (`kappa`).
   - Symmetric maximum $M(p) = \max(p, 1 - p)$ (`maxSymm`).
   - Mixture weight $\alpha_a(p) = p + \frac{\sin(\pi a)}{\pi a(1 - a)}(1 - a - p)\max(p, 1 - p)$
     (`alphaWeight`, Equation `(2)` / `\label{eq:alpha-def}`).
   - Jöhnk's proposal ratio $P = \frac{U_1^{1/a}}{U_1^{1/a} + U_2^{1/(1-a)}}$ (`johnkRatio`).
   - Conditional mixture step $B \mid P = p$ (`condMixtureStep`, Equation `(1)` /
     `\label{eq:mixture-def}` and Algorithm 1 line 4).
   - Full three-uniform generator (`betaCoreGen`, Algorithm 1 / `\label{alg:beta-core}`).
3. **Lemma 2 and its complete proof**:
   - Reflection symmetries $\kappa(1 - a) = \kappa(a)$, $M(1 - p) = M(p)$, and
     $\alpha_{1 - a}(1 - p) = 1 - \alpha_a(p)$ (`kappa_one_sub`, `maxSymm_one_sub`,
     `alphaWeight_one_sub`).
   - Trigonometric upper bounds $\sin(\pi a) \le \pi a$ and $\sin(\pi a) \le \pi(1 - a)$, yielding
     $\kappa(a) \le \frac{1}{1 - a}$ and $\kappa(a) \le \frac{1}{a}$
     (`kappa_le_one_div_one_sub`, `kappa_le_one_div`).
   - Case 1 ($p \ge 1/2$ and $a + p \le 1$): $0 < p \le \alpha_a(p) \le 1 - a < 1$
     (`le_alphaWeight_of_half_le_of_add_le_one`, `alphaWeight_le_one_sub_of_half_le_of_add_le_one`).
   - Case 2 ($p \ge 1/2$ and $a + p > 1$): $0 < \frac{p(1 - p)}{a} \le \alpha_a(p) < p < 1$
     (`mul_one_sub_div_le_alphaWeight_of_half_le_of_one_lt_add`,
     `alphaWeight_lt_self_of_half_le_of_one_lt_add`).
   - Full Lemma 2 conclusion $0 < \alpha_a(p) < 1$ for all $0 < a < 1$ and $0 < p < 1$
     (`alphaWeight_pos`, `alphaWeight_lt_one`, `alphaWeight_mem_Ioo`).

## Source correspondence

- `introduction.tex`:
  - Lines 24–31: `indGt`, `indGt_eq_ite`, `max_eq_add_mul_indGt`, `rpow_eq_exp_mul_log`.
  - Lines 32–37: `oneLinerMixture`, `map_uniformMeasure_oneLinerMixture_const`,
    `IndepFun.hasLaw_oneLinerMixture`.
- `algorithm.tex`:
  - Lines 3–30:
    `johnkRatio`, `kappa`, `maxSymm`, `alphaWeight`, `condMixtureStep`, `betaCoreGen`.
  - Lines 41–91 (`\label{lem:alpha-bounds}`, Lemma 2 and proof):
    `kappa_pos`, `kappa_one_sub`, `maxSymm_one_sub`, `alphaWeight_one_sub`,
    `alphaWeight_of_half_le`, `kappa_le_one_div_one_sub`, `kappa_le_one_div`,
    `le_alphaWeight_of_half_le_of_add_le_one`, `alphaWeight_le_one_sub_of_half_le_of_add_le_one`,
    `alphaWeight_lt_self_of_half_le_of_one_lt_add`,
    `mul_one_sub_div_le_alphaWeight_of_half_le_of_one_lt_add`,
    `alphaWeight_mem_Ioo_of_half_le`, `alphaWeight_pos`, `alphaWeight_lt_one`,
    `alphaWeight_mem_Ioo`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_11199

/-! ### Section 1: Devroye One-Liner Primitives and Mixture Representation -/

/-- The strict-inequality indicator
$\mathbf{1}_{\{x > y\}} = \lceil \mathrm{sign}(x - y) / 2 \rceil$ expressed in terms of elementary
operations from $\mathcal{F}$ (`introduction.tex`, line 26). -/
def indGt (x y : ℝ) : ℝ :=
  ((⌈Real.sign (x - y) / 2⌉ : ℤ) : ℝ)

/-- Evaluating `indGt x y` yields `1` when `y < x` and `0` when `x ≤ y`
(`introduction.tex`, line 26). -/
theorem indGt_eq_ite (x y : ℝ) :
    indGt x y = if y < x then 1 else 0 := by
  unfold indGt
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hneg : x - y < 0 := sub_neg.mpr hlt
    have hnot : ¬ y < x := not_lt_of_gt hlt
    rw [ite_eq_right hnot, Real.sign_of_neg hneg]
    have hceil : (⌈(-1 : ℝ) / 2⌉ : ℤ) = 0 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    exact_mod_cast hceil
  · simp [Real.sign_zero]
  · have hpos : 0 < x - y := sub_pos.mpr hgt
    rw [ite_eq_left hgt, Real.sign_of_pos hpos]
    have hceil : (⌈(1 : ℝ) / 2⌉ : ℤ) = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    exact_mod_cast hceil

/-- The maximum operator expressed via `indGt`:
$\max(x, y) = x + (y - x)\mathbf{1}_{\{y > x\}}$ (`introduction.tex`, line 28). -/
theorem max_eq_add_mul_indGt (x y : ℝ) :
    max x y = x + (y - x) * indGt y x := by
  rw [indGt_eq_ite]
  split_ifs with h
  · rw [mul_one, add_sub_cancel, max_eq_right h.le]
  · rw [mul_zero, add_zero, max_eq_left (not_lt.mp h)]

/-- The positive real power operator expressed via `exp` and `log`:
$x^c = \exp(c \log x)$ for $x > 0$ (`introduction.tex`, line 30). -/
theorem rpow_eq_exp_mul_log {x : ℝ} (hx : 0 < x) (c : ℝ) :
    x ^ c = Real.exp (c * Real.log x) := by
  rw [Real.rpow_def_of_pos hx, mul_comm]

/-- The two-component mixture one-liner
$\mathbf{1}_{\{u < w\}} x_F + \mathbf{1}_{\{u \ge w\}} x_G$ (`introduction.tex`, lines 34–35). -/
def oneLinerMixture (w u xF xG : ℝ) : ℝ :=
  if u < w then xF else xG

/-- Measurability of `oneLinerMixture w` as a function on `ℝ × (ℝ × ℝ)`. -/
@[fun_prop]
theorem measurable_oneLinerMixture (w : ℝ) :
    Measurable (fun p : ℝ × (ℝ × ℝ) ↦ oneLinerMixture w p.1 p.2.1 p.2.2) := by
  unfold oneLinerMixture
  exact Measurable.ite (measurableSet_Iio.preimage measurable_fst)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

/-- For fixed values `xF` and `xG` and a mixture weight `w ∈ [0, 1]`, pushing `uniformMeasure 0 1`
forward by `u ↦ oneLinerMixture w u xF xG` gives the weighted two-point Dirac mixture. -/
theorem map_uniformMeasure_oneLinerMixture_const {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (xF xG : ℝ) :
    (uniformMeasure 0 1).map (fun u ↦ oneLinerMixture w u xF xG) =
      ENNReal.ofReal w • Measure.dirac xF + ENNReal.ofReal (1 - w) • Measure.dirac xG := by
  have hm : Measurable (fun u : ℝ ↦ oneLinerMixture w u xF xG) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  ext s hs
  rw [Measure.map_apply hm hs, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  by_cases hF : xF ∈ s <;> by_cases hG : xG ∈ s
  · have hpre : (fun u : ℝ ↦ oneLinerMixture w u xF xG) ⁻¹' s = Set.univ := by
      ext u; simp only [mem_preimage, oneLinerMixture, mem_univ, iff_true]; split_ifs <;> assumption
    rw [hpre, indicator_of_mem hF, indicator_of_mem hG, Pi.one_apply, Pi.one_apply, mul_one,
      mul_one, isProbabilityMeasure_uniformMeasure_zero_one.measure_univ,
      ← ENNReal.ofReal_add hw0 (sub_nonneg.mpr hw1), add_sub_cancel, ENNReal.ofReal_one]
  · have hpre : (fun u : ℝ ↦ oneLinerMixture w u xF xG) ⁻¹' s = Iio w := by
      ext u; simp only [mem_preimage, oneLinerMixture, mem_Iio]
      split_ifs with hu <;> simp [hu, hF, hG]
    rw [hpre, indicator_of_mem hF, indicator_of_notMem hG, Pi.one_apply, mul_one, mul_zero,
      add_zero, uniformMeasure_Iio zero_lt_one hw1, sub_zero, sub_zero, div_one]
  · have hpre : (fun u : ℝ ↦ oneLinerMixture w u xF xG) ⁻¹' s = Ici w := by
      ext u; simp only [mem_preimage, oneLinerMixture, mem_Ici, ← not_lt]
      split_ifs with hu <;> simp [hu, hF, hG]
    rw [hpre, indicator_of_notMem hF, indicator_of_mem hG, Pi.one_apply, mul_zero, mul_one,
      zero_add, uniformMeasure_Ici zero_lt_one hw0, sub_zero, div_one]
  · have hpre : (fun u : ℝ ↦ oneLinerMixture w u xF xG) ⁻¹' s = ∅ := by
      ext u; simp only [mem_preimage, oneLinerMixture, mem_empty_iff_false, iff_false]
      split_ifs <;> assumption
    rw [hpre, indicator_of_notMem hF, indicator_of_notMem hG, measure_empty, mul_zero, mul_zero,
      add_zero]

/-- **Mixture one-liner law (`introduction.tex`, lines 32–37)**:
If `TF` has law `μF`, `TG` has law `μG`, and `U ~ uniformMeasure 0 1` is independent of the pair
`(TF, TG)`, then for `0 ≤ w ≤ 1` the random variable
$\mathbf{1}_{\{U < w\}} T_F + \mathbf{1}_{\{U \ge w\}} T_G$ has the mixture law
$w \mu_F + (1 - w) \mu_G$. -/
theorem IndepFun.hasLaw_oneLinerMixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U TF TG : Ω → ℝ} {μF μG : Measure ℝ} {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hU : HasLaw U (uniformMeasure 0 1) P) (hF : HasLaw TF μF P) (hG : HasLaw TG μG P)
    (hindep : IndepFun U (fun ω ↦ (TF ω, TG ω)) P) :
    HasLaw (fun ω ↦ oneLinerMixture w (U ω) (TF ω) (TG ω))
      (ENNReal.ofReal w • μF + ENNReal.ofReal (1 - w) • μG) P := by
  have _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hFG_meas : AEMeasurable (fun ω ↦ (TF ω, TG ω)) P := hF.aemeasurable.prodMk hG.aemeasurable
  let ν : Measure (ℝ × ℝ) := P.map (fun ω ↦ (TF ω, TG ω))
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hFG_meas).mpr inferInstance
  have hν_law : HasLaw (fun ω ↦ (TF ω, TG ω)) ν P := ⟨hFG_meas, rfl⟩
  have hprod : HasLaw (fun ω ↦ (U ω, (TF ω, TG ω))) ((uniformMeasure 0 1).prod ν) P :=
    hindep.hasLaw_prod hU hν_law
  refine ⟨(measurable_oneLinerMixture w).comp_aemeasurable hprod.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ oneLinerMixture w (U ω) (TF ω) (TG ω)) =
      (fun p : ℝ × (ℝ × ℝ) ↦ oneLinerMixture w p.1 p.2.1 p.2.2) ∘
        (fun ω ↦ (U ω, (TF ω, TG ω))) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_oneLinerMixture w).aemeasurable
    hprod.aemeasurable, hprod.map_eq]
  ext s hs
  rw [Measure.map_apply (measurable_oneLinerMixture w) hs,
    Measure.prod_apply_symm ((measurable_oneLinerMixture w) hs)]
  have hslice : ∀ q : ℝ × ℝ,
      (uniformMeasure 0 1) ((fun u : ℝ ↦ (u, q)) ⁻¹'
        ((fun p : ℝ × (ℝ × ℝ) ↦ oneLinerMixture w p.1 p.2.1 p.2.2) ⁻¹' s)) =
      ENNReal.ofReal w * s.indicator 1 q.1 + ENNReal.ofReal (1 - w) * s.indicator 1 q.2 := by
    intro q
    have hmap := congrArg (fun m : Measure ℝ ↦ m s)
      (map_uniformMeasure_oneLinerMixture_const hw0 hw1 q.1 q.2)
    have hm : Measurable (fun u : ℝ ↦ oneLinerMixture w u q.1 q.2) :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    rw [Measure.map_apply hm hs, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs] at hmap
    exact hmap
  simp_rw [hslice]
  have hm1 : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal w * s.indicator 1 q.1) :=
    measurable_const.mul ((measurable_const.indicator hs).comp measurable_fst)
  have hmF : Measurable (fun q : ℝ × ℝ ↦ (s.indicator (1 : ℝ → ℝ≥0∞)) q.1) :=
    (measurable_const.indicator hs).comp measurable_fst
  have hmG : Measurable (fun q : ℝ × ℝ ↦ (s.indicator (1 : ℝ → ℝ≥0∞)) q.2) :=
    (measurable_const.indicator hs).comp measurable_snd
  rw [lintegral_add_left hm1, lintegral_const_mul _ hmF, lintegral_const_mul _ hmG]
  have h1 : (∫⁻ q : ℝ × ℝ, s.indicator 1 q.1 ∂ν) = μF s := by
    rw [show (fun q : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) q.1) =
        (Prod.fst ⁻¹' s).indicator 1 from rfl,
      lintegral_indicator_one (hs.preimage measurable_fst),
      ← Measure.map_apply measurable_fst hs,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hFG_meas,
      show Prod.fst ∘ (fun ω ↦ (TF ω, TG ω)) = TF from rfl, hF.map_eq]
  have h2 : (∫⁻ q : ℝ × ℝ, s.indicator 1 q.2 ∂ν) = μG s := by
    rw [show (fun q : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) q.2) =
        (Prod.snd ⁻¹' s).indicator 1 from rfl,
      lintegral_indicator_one (hs.preimage measurable_snd),
      ← Measure.map_apply measurable_snd hs,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hFG_meas,
      show Prod.snd ∘ (fun ω ↦ (TF ω, TG ω)) = TG from rfl, hG.map_eq]
  rw [h1, h2, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

/-! ### Section 2: Core $\mathrm{Beta}(a, 1 - a)$ Generator Definitions -/

/-- The trigonometric scaling constant $\kappa(a) = \frac{\sin(\pi a)}{\pi a(1 - a)}$
(`algorithm.tex`, line 53). -/
def kappa (a : ℝ) : ℝ :=
  Real.sin (Real.pi * a) / (Real.pi * a * (1 - a))

/-- Definitional expansion of `kappa a`. -/
theorem kappa_def (a : ℝ) :
    kappa a = Real.sin (Real.pi * a) / (Real.pi * a * (1 - a)) :=
  rfl

/-- The symmetric maximum $M(p) = \max(p, 1 - p)$ (`algorithm.tex`, line 55). -/
def maxSymm (p : ℝ) : ℝ :=
  max p (1 - p)

/-- The conditional mixture weight
$\alpha_a(p) = p + \frac{\sin(\pi a)}{\pi a(1 - a)}(1 - a - p)\max(p, 1 - p)$
(`algorithm.tex`, Equation `(2)` / `\label{eq:alpha-def}` and Lemma 2). -/
def alphaWeight (a p : ℝ) : ℝ :=
  p + kappa a * (1 - a - p) * max p (1 - p)

/-- Definitional expansion of `alphaWeight a p` in terms of `kappa a`. -/
theorem alphaWeight_def (a p : ℝ) :
    alphaWeight a p = p + kappa a * (1 - a - p) * max p (1 - p) :=
  rfl

/-- Expanded trigonometric expression for `alphaWeight a p` matching Equation `(2)`. -/
theorem alphaWeight_eq (a p : ℝ) :
    alphaWeight a p =
      p + (Real.sin (Real.pi * a) / (Real.pi * a * (1 - a))) * (1 - a - p) * max p (1 - p) :=
  rfl

/-- Jöhnk's proposal ratio $P = \frac{U_1^{1/a}}{U_1^{1/a} + U_2^{1/(1-a)}}$
(`algorithm.tex`, line 4 and Algorithm 1 line 2). -/
def johnkRatio (a u₁ u₂ : ℝ) : ℝ :=
  u₁ ^ (1 / a) / (u₁ ^ (1 / a) + u₂ ^ (1 / (1 - a)))

/-- The conditional mixture transformation generating $B$ from $(P, U_3)$:
$B = \frac{P}{A} U_3$ if $U_3 \le A$, else $B = P + \frac{1 - P}{1 - A}(U_3 - A)$, where
$A = \alpha_a(P)$ (`algorithm.tex`, Equation `(1)` / `\label{eq:mixture-def}` and Algorithm 1
line 4). -/
def condMixtureStep (a p u₃ : ℝ) : ℝ :=
  let A := alphaWeight a p
  if u₃ ≤ A then (p / A) * u₃ else p + ((1 - p) / (1 - A)) * (u₃ - A)

/-- Definitional expansion of `condMixtureStep a p u₃`. -/
theorem condMixtureStep_def (a p u₃ : ℝ) :
    condMixtureStep a p u₃ =
      if u₃ ≤ alphaWeight a p then (p / alphaWeight a p) * u₃
      else p + ((1 - p) / (1 - alphaWeight a p)) * (u₃ - alphaWeight a p) :=
  rfl

/-- The three-uniform extended one-liner for $\mathrm{Beta}(a, 1 - a)$ (`algorithm.tex`,
Algorithm 1 / `\label{alg:beta-core}`). -/
def betaCoreGen (a u₁ u₂ u₃ : ℝ) : ℝ :=
  condMixtureStep a (johnkRatio a u₁ u₂) u₃

/-! ### Lemma 2: Bounds on $\alpha_a(p)$ and Proof Steps -/

/-- For $0 < a < 1$, the scaling factor $\kappa(a) = \frac{\sin(\pi a)}{\pi a(1 - a)}$ is strictly
positive (`algorithm.tex`, line 53). -/
theorem kappa_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < kappa a := by
  unfold kappa
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hpi_a0 : 0 < Real.pi * a := mul_pos Real.pi_pos ha0
  have hpi_a1 : Real.pi * a < Real.pi := by nlinarith [Real.pi_pos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpi_a0 hpi_a1) (by positivity)

/-- Reflection symmetry $\kappa(1 - a) = \kappa(a)$ (`algorithm.tex`, line 57). -/
@[simp]
theorem kappa_one_sub (a : ℝ) :
    kappa (1 - a) = kappa a := by
  unfold kappa
  have hsin : Real.sin (Real.pi * (1 - a)) = Real.sin (Real.pi * a) := by
    rw [mul_sub, mul_one, Real.sin_pi_sub]
  rw [hsin, sub_sub_cancel]
  ring

/-- Reflection symmetry $M(1 - p) = M(p)$ (`algorithm.tex`, line 57). -/
@[simp]
theorem maxSymm_one_sub (p : ℝ) :
    maxSymm (1 - p) = maxSymm p := by
  unfold maxSymm
  rw [sub_sub_cancel, max_comm]

/-- For $0 < p < 1$, $M(p) = \max(p, 1 - p)$ satisfies $1 / 2 \le M(p)$ and $M(p) < 1$. -/
theorem maxSymm_mem_Ico {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    maxSymm p ∈ Ico (1 / 2 : ℝ) 1 := by
  unfold maxSymm
  refine ⟨?_, max_lt hp1 (by linarith)⟩
  rcases le_total p (1 / 2) with h | h
  · exact le_trans (by linarith) (le_max_right p (1 - p))
  · exact le_trans h (le_max_left p (1 - p))

/-- For $0 < p < 1$, $\max(p, 1 - p) > 0$. -/
theorem max_self_one_sub_pos {p : ℝ} (hp0 : 0 < p) :
    0 < max p (1 - p) :=
  lt_of_lt_of_le hp0 (le_max_left p (1 - p))

/-- Reflection symmetry $\alpha_{1 - a}(1 - p) = 1 - \alpha_a(p)$ (`algorithm.tex`, lines 59–64). -/
theorem alphaWeight_one_sub (a p : ℝ) :
    alphaWeight (1 - a) (1 - p) = 1 - alphaWeight a p := by
  unfold alphaWeight
  have hmax : max (1 - p) (1 - (1 - p)) = max p (1 - p) := by
    rw [sub_sub_cancel, max_comm]
  rw [kappa_one_sub, hmax]
  ring

/-- For $p \ge 1 / 2$, $\max(p, 1 - p) = p$, so $\alpha_a(p) = p + \kappa(a)(1 - a - p)p$
(`algorithm.tex`, lines 66–69). -/
theorem alphaWeight_of_half_le {a p : ℝ} (hp : 1 / 2 ≤ p) :
    alphaWeight a p = p + kappa a * (1 - a - p) * p := by
  unfold alphaWeight
  rw [max_eq_left (by linarith)]

/-- For $p \le 1 / 2$, $\max(p, 1 - p) = 1 - p$, so
$\alpha_a(p) = p + \kappa(a)(1 - a - p)(1 - p)$. -/
theorem alphaWeight_of_le_half {a p : ℝ} (hp : p ≤ 1 / 2) :
    alphaWeight a p = p + kappa a * (1 - a - p) * (1 - p) := by
  unfold alphaWeight
  rw [max_eq_right (by linarith)]

/-- For $0 < a$, $\sin(\pi a) \le \pi a$ (`algorithm.tex`, line 70). -/
theorem sin_pi_mul_le_pi_mul {a : ℝ} (ha0 : 0 < a) :
    Real.sin (Real.pi * a) ≤ Real.pi * a :=
  (Real.sin_lt (mul_pos Real.pi_pos ha0)).le

/-- For $a < 1$, $\sin(\pi a) \le \pi(1 - a)$ (`algorithm.tex`, line 70). -/
theorem sin_pi_mul_le_pi_mul_one_sub {a : ℝ} (ha1 : a < 1) :
    Real.sin (Real.pi * a) ≤ Real.pi * (1 - a) := by
  have hsin : Real.sin (Real.pi * a) = Real.sin (Real.pi * (1 - a)) := by
    rw [mul_sub, mul_one, Real.sin_pi_sub]
  rw [hsin]
  exact (Real.sin_lt (mul_pos Real.pi_pos (sub_pos.mpr ha1))).le

/-- Upper bound $\kappa(a) \le \frac{1}{1 - a}$ for $0 < a < 1$ (`algorithm.tex`, line 70). -/
theorem kappa_le_one_div_one_sub {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    kappa a ≤ 1 / (1 - a) := by
  unfold kappa
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hpi_a : 0 < Real.pi * a := mul_pos Real.pi_pos ha0
  rw [div_le_div_iff₀ (mul_pos hpi_a h1a) h1a]
  nlinarith [sin_pi_mul_le_pi_mul ha0]

/-- Upper bound $\kappa(a) \le \frac{1}{a}$ for $0 < a < 1$ (`algorithm.tex`, line 70). -/
theorem kappa_le_one_div {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    kappa a ≤ 1 / a := by
  have h := kappa_le_one_div_one_sub (sub_pos.mpr ha1) (sub_lt_self 1 ha0)
  rwa [kappa_one_sub, sub_sub_cancel] at h

/-- **Lemma 2 proof, Case 1 lower bound (`algorithm.tex`, lines 73–76)**:
if $0 < a < 1$, $1 / 2 \le p$, and $a + p \le 1$, then $p \le \alpha_a(p)$. -/
theorem le_alphaWeight_of_half_le_of_add_le_one {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp : 1 / 2 ≤ p) (hap : a + p ≤ 1) :
    p ≤ alphaWeight a p := by
  rw [alphaWeight_of_half_le hp]
  have hkap : 0 < kappa a := kappa_pos ha0 ha1
  have hsub : 0 ≤ 1 - a - p := by linarith
  have hp0 : 0 < p := by linarith
  have hnn : 0 ≤ kappa a * (1 - a - p) * p := by positivity
  linarith

/-- **Lemma 2 proof, Case 1 upper bound (`algorithm.tex`, lines 77–80)**:
if $0 < a < 1$, $1 / 2 \le p$, and $a + p \le 1$, then $\alpha_a(p) \le 1 - a$. -/
theorem alphaWeight_le_one_sub_of_half_le_of_add_le_one {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp : 1 / 2 ≤ p) (hap : a + p ≤ 1) :
    alphaWeight a p ≤ 1 - a := by
  rw [alphaWeight_of_half_le hp]
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hkap : kappa a ≤ 1 / (1 - a) := kappa_le_one_div_one_sub ha0 ha1
  have hp_le : p ≤ 1 - a := by linarith
  have hsub : 0 ≤ 1 - a - p := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hmul1 : kappa a * p ≤ (1 / (1 - a)) * (1 - a) :=
    mul_le_mul hkap hp_le hp0 (by positivity)
  rw [one_div_mul_cancel h1a.ne'] at hmul1
  have hmul2 : kappa a * (1 - a - p) * p = (kappa a * p) * (1 - a - p) := by ring
  rw [hmul2]
  nlinarith

/-- **Lemma 2 proof, Case 2 upper bound (`algorithm.tex`, lines 81–84)**:
if $0 < a < 1$, $1 / 2 \le p$, and $1 < a + p$, then $\alpha_a(p) < p$. -/
theorem alphaWeight_lt_self_of_half_le_of_one_lt_add {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp : 1 / 2 ≤ p) (hap : 1 < a + p) :
    alphaWeight a p < p := by
  rw [alphaWeight_of_half_le hp]
  have hkap : 0 < kappa a := kappa_pos ha0 ha1
  have hsub : 1 - a - p < 0 := by linarith
  have hp0 : 0 < p := by linarith
  have hneg : kappa a * (1 - a - p) * p < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hkap hsub) hp0
  linarith

/-- **Lemma 2 proof, Case 2 lower bound (`algorithm.tex`, lines 85–88)**:
if $0 < a < 1$, $1 / 2 \le p$, and $1 < a + p$, then $\frac{p(1 - p)}{a} \le \alpha_a(p)$. -/
theorem mul_one_sub_div_le_alphaWeight_of_half_le_of_one_lt_add {a p : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hp : 1 / 2 ≤ p) (hap : 1 < a + p) :
    p * (1 - p) / a ≤ alphaWeight a p := by
  rw [alphaWeight_of_half_le hp]
  have hkap : kappa a ≤ 1 / a := kappa_le_one_div ha0 ha1
  have hsub : 0 < a + p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hmul : kappa a * ((a + p - 1) * p) ≤ (1 / a) * ((a + p - 1) * p) :=
    mul_le_mul_of_nonneg_right hkap (by positivity)
  have hident : p - (1 / a) * ((a + p - 1) * p) = p * (1 - p) / a := by
    field_simp [ha0.ne']
    ring
  have hrw : p + kappa a * (1 - a - p) * p = p - kappa a * ((a + p - 1) * p) := by ring
  rw [hrw, ← hident]
  linarith

/-- For $0 < a < 1$ and $1 / 2 \le p < 1$, $0 < \alpha_a(p) < 1$
(`algorithm.tex`, lines 66–90). -/
theorem alphaWeight_mem_Ioo_of_half_le {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp_half : 1 / 2 ≤ p) (hp1 : p < 1) :
    alphaWeight a p ∈ Ioo 0 1 := by
  have hp0 : 0 < p := by linarith
  rcases le_or_gt (a + p) 1 with hap | hap
  · exact ⟨lt_of_lt_of_le hp0 (le_alphaWeight_of_half_le_of_add_le_one ha0 ha1 hp_half hap),
      lt_of_le_of_lt (alphaWeight_le_one_sub_of_half_le_of_add_le_one ha0 ha1 hp_half hap)
        (sub_lt_self 1 ha0)⟩
  · have hpos : 0 < p * (1 - p) / a := div_pos (mul_pos hp0 (sub_pos.mpr hp1)) ha0
    exact ⟨lt_of_lt_of_le hpos
        (mul_one_sub_div_le_alphaWeight_of_half_le_of_one_lt_add ha0 ha1 hp_half hap),
      lt_trans (alphaWeight_lt_self_of_half_le_of_one_lt_add ha0 ha1 hp_half hap) hp1⟩

/-- **Lemma 2 (`\label{lem:alpha-bounds}`, full interval form)**:
For $0 < a < 1$ and $0 < p < 1$, $\alpha_a(p) \in (0, 1)$. -/
theorem alphaWeight_mem_Ioo {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    alphaWeight a p ∈ Ioo 0 1 := by
  rcases le_total (1 / 2 : ℝ) p with hp_half | hp_half
  · exact alphaWeight_mem_Ioo_of_half_le ha0 ha1 hp_half hp1
  · have hsymm := alphaWeight_mem_Ioo_of_half_le (sub_pos.mpr ha1) (sub_lt_self 1 ha0)
      (show (1 / 2 : ℝ) ≤ 1 - p by linarith) (sub_lt_self 1 hp0)
    rw [alphaWeight_one_sub] at hsymm
    exact ⟨by linarith [hsymm.2], by linarith [hsymm.1]⟩

/-- **Lemma 2 (`\label{lem:alpha-bounds}`, lower bound)**:
For $0 < a < 1$ and $0 < p < 1$, $0 < \alpha_a(p)$. -/
theorem alphaWeight_pos {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < alphaWeight a p :=
  (alphaWeight_mem_Ioo ha0 ha1 hp0 hp1).1

/-- **Lemma 2 (`\label{lem:alpha-bounds}`, upper bound)**:
For $0 < a < 1$ and $0 < p < 1$, $\alpha_a(p) < 1$. -/
theorem alphaWeight_lt_one {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    alphaWeight a p < 1 :=
  (alphaWeight_mem_Ioo ha0 ha1 hp0 hp1).2

/-! ### Range and Measurability of the Generator Components -/

/-- Continuity of `alphaWeight a` for fixed `a`. -/
@[fun_prop]
theorem continuous_alphaWeight (a : ℝ) :
    Continuous (alphaWeight a) := by
  unfold alphaWeight
  fun_prop

/-- Measurability of `alphaWeight a` for fixed `a`. -/
@[fun_prop]
theorem measurable_alphaWeight (a : ℝ) :
    Measurable (alphaWeight a) :=
  (continuous_alphaWeight a).measurable

/-- For $0 < a < 1$ and $u_1, u_2 > 0$, Jöhnk's ratio
$P = \frac{u_1^{1/a}}{u_1^{1/a} + u_2^{1/(1-a)}}$ lies strictly in $(0, 1)$. -/
theorem johnkRatio_mem_Ioo {a u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    johnkRatio a u₁ u₂ ∈ Ioo 0 1 := by
  unfold johnkRatio
  have hx : 0 < u₁ ^ (1 / a) := Real.rpow_pos_of_pos hu₁ _
  have hy : 0 < u₂ ^ (1 / (1 - a)) := Real.rpow_pos_of_pos hu₂ _
  exact ⟨div_pos hx (add_pos hx hy), (div_lt_one (add_pos hx hy)).mpr (by linarith)⟩

/-- Joint measurability of `johnkRatio a` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_johnkRatio (a : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ johnkRatio a p.1 p.2) := by
  unfold johnkRatio
  fun_prop

/-- Joint measurability of `condMixtureStep a` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_condMixtureStep (a : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ condMixtureStep a q.1 q.2) := by
  unfold condMixtureStep
  refine Measurable.ite ?_ ?_ ?_
  · exact measurableSet_le measurable_snd ((measurable_alphaWeight a).comp measurable_fst)
  · exact (measurable_fst.div ((measurable_alphaWeight a).comp measurable_fst)).mul measurable_snd
  · exact measurable_fst.add (((measurable_const.sub measurable_fst).div
      (measurable_const.sub ((measurable_alphaWeight a).comp measurable_fst))).mul
      (measurable_snd.sub ((measurable_alphaWeight a).comp measurable_fst)))

/-- Measurability of `condMixtureStep a p` in `u₃` for fixed `a` and `p`. -/
@[fun_prop]
theorem measurable_condMixtureStep_right (a p : ℝ) :
    Measurable (condMixtureStep a p) :=
  (measurable_condMixtureStep a).comp (measurable_const.prodMk measurable_id)

/-- Joint measurability of `betaCoreGen a` on `(ℝ × ℝ) × ℝ`. -/
@[fun_prop]
theorem measurable_betaCoreGen (a : ℝ) :
    Measurable (fun u : (ℝ × ℝ) × ℝ ↦ betaCoreGen a u.1.1 u.1.2 u.2) := by
  have hcomp : (fun u : (ℝ × ℝ) × ℝ ↦ betaCoreGen a u.1.1 u.1.2 u.2) =
      (fun q : ℝ × ℝ ↦ condMixtureStep a q.1 q.2) ∘
        (fun u : (ℝ × ℝ) × ℝ ↦ (johnkRatio a u.1.1 u.1.2, u.2)) := rfl
  rw [hcomp]
  exact (measurable_condMixtureStep a).comp
    (((measurable_johnkRatio a).comp measurable_fst).prodMk measurable_snd)

/-- For $0 < a < 1$, $p \in (0, 1)$, and $u_3 \in (0, 1)$, `condMixtureStep a p u₃` lies strictly
in $(0, 1)$. -/
theorem condMixtureStep_mem_Ioo {a p u₃ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 < u₃) (hu1 : u₃ < 1) :
    condMixtureStep a p u₃ ∈ Ioo 0 1 := by
  unfold condMixtureStep
  have hA0 : 0 < alphaWeight a p := alphaWeight_pos ha0 ha1 hp0 hp1
  have hA1 : alphaWeight a p < 1 := alphaWeight_lt_one ha0 ha1 hp0 hp1
  dsimp only
  split_ifs with hle
  · refine ⟨mul_pos (div_pos hp0 hA0) hu0, ?_⟩
    have h1 : p / alphaWeight a p * u₃ ≤ p / alphaWeight a p * alphaWeight a p :=
      mul_le_mul_of_nonneg_left hle (div_nonneg hp0.le hA0.le)
    rw [div_mul_cancel₀ p hA0.ne'] at h1
    exact lt_of_le_of_lt h1 hp1
  · have hgt : alphaWeight a p < u₃ := not_le.mp hle
    have h1A : 0 < 1 - alphaWeight a p := sub_pos.mpr hA1
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hpos : 0 < (1 - p) / (1 - alphaWeight a p) * (u₃ - alphaWeight a p) :=
      mul_pos (div_pos h1p h1A) (sub_pos.mpr hgt)
    have hlt : (1 - p) / (1 - alphaWeight a p) * (u₃ - alphaWeight a p) < 1 - p := by
      calc (1 - p) / (1 - alphaWeight a p) * (u₃ - alphaWeight a p)
          < (1 - p) / (1 - alphaWeight a p) * (1 - alphaWeight a p) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos h1p h1A)
        _ = 1 - p := div_mul_cancel₀ _ h1A.ne'
    exact ⟨by linarith, by linarith⟩

/-- For $0 < a < 1$ and $u_1, u_2, u_3 \in (0, 1)$, `betaCoreGen a u₁ u₂ u₃` lies strictly in
$(0, 1)$. -/
theorem betaCoreGen_mem_Ioo {a u₁ u₂ u₃ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu₁ : u₁ ∈ Ioo 0 1) (hu₂ : u₂ ∈ Ioo 0 1) (hu₃ : u₃ ∈ Ioo 0 1) :
    betaCoreGen a u₁ u₂ u₃ ∈ Ioo 0 1 := by
  have hp := johnkRatio_mem_Ioo (a := a) hu₁.1 hu₂.1
  exact condMixtureStep_mem_Ioo ha0 ha1 hp.1 hp.2 hu₃.1 hu₃.2

end Papers.arxiv_2604_11199
