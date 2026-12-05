module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puyu Zeng, "A summation rule for the
   four-coupling beta function of four-dimensional nonplanar Euclidean scalar $φ^{4}$ theory
   under factorial coefficient bounds, and a domain on which the summed beta function is well
   defined", arXiv:2609.29605 (v1), https://arxiv.org/abs/2609.29605. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Data.Finset.MultiIndex
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_29605.Elementary
public import Papers.arxiv_2609_29605.Prelim
public import Papers.arxiv_2609_29605.RegularityBase
public import Papers.arxiv_2609_29605.Rule
public import Papers.arxiv_2609_29605.RuleAndMaster

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Regularity of the Summed Beta Function (`arXiv:2609.29605v1`, Section 7.3–7.5)

Formalization of Sections 7.3–7.5 (`\label{sec:reg}`) of Puyu Zeng, *"A summation rule for the
four-coupling beta function of four-dimensional nonplanar Euclidean scalar $\varphi^{4}$ theory
under factorial coefficient bounds, and a domain on which the summed beta function is well
defined"* (`arXiv:2609.29605v1`), proved under standard Lean axioms:

- **Holomorphic extension and real-analyticity (`prop:analytic`, `rem:notoptimal`)**:
  `complexSummationNhd`, `complexBorelIntegrand`, `complexSummationRule` ($F(\mathbf{z})$), uniform
  series representation, holomorphy on a neighborhood of $\Delta_0$, real-slice agreement with
  `summationRule`, real-analyticity of `summationRule` on $\mathbb{R}^4 \setminus \{0\}$, and
  sharp Remark `rem:notoptimal` analyticity (`analyticOnNhd_complexSummationRule_interior_sharp`,
  `summationRule_analyticOnNhd_sharp`).
- **Complex master estimate (`thm:cxmaster`)**: two-term remainder bound on $\Delta_0$ for
  $1 \le N \le 1 + \frac{1}{2} \mathrm{Re}\,T(\mathbf{z})$.
- **Global $C^\infty$ smoothness, Taylor series, and non-analyticity at $0$ (`thm:smooth`,
  Theorem 1.2(iv))**: `summationRule_contDiff`, exact origin partial derivatives recovering
  $\beta$, vanishing first Fréchet derivative at $0$, and non-analyticity at $0$ when the formal
  series has radius of convergence $0$.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped Asymptotics ContDiff ENNReal Interval NNReal

namespace Papers.arxiv_2609_29605

/-! ### Section 7.3b: Holomorphic Extension and Real-Analyticity (`prop:analytic`) -/

section HolomorphicExtension

/-- Explicit open neighborhood of `complexPolydisc p.k c₀` on which
$C \|\mathbf{z}\|_\infty \|T(\mathbf{z})\| < \frac{1 + \vartheta^*}{2} < 1$ and
$\|T(\mathbf{z})\| < 2 T(\mathbf{c}_0)$. -/
noncomputable def complexSummationNhd (C : ℝ) (p : AdmissibleParams) (c₀ : Fin 4 → ℝ) :
    Set (Fin 4 → ℂ) :=
  {z ∈ complexPolydiscNhd p.k c₀ |
    C * ‖z‖ * ‖complexCutHeight C p.k p.θ z‖ < (1 + p.thetaStar) / 2 ∧
      ‖complexCutHeight C p.k p.θ z‖ < 2 * cutHeight C p.k p.θ c₀}

/-- Definitional unfolding of `complexSummationNhd`. -/
theorem complexSummationNhd_def (C : ℝ) (p : AdmissibleParams) (c₀ : Fin 4 → ℝ) :
    complexSummationNhd C p c₀ =
      {z ∈ complexPolydiscNhd p.k c₀ |
        C * ‖z‖ * ‖complexCutHeight C p.k p.θ z‖ < (1 + p.thetaStar) / 2 ∧
          ‖complexCutHeight C p.k p.θ z‖ < 2 * cutHeight C p.k p.θ c₀} := by rfl

/-- Membership characterization of `complexSummationNhd`. -/
@[simp, grind =]
theorem mem_complexSummationNhd_iff {C : ℝ} {p : AdmissibleParams} {c₀ : Fin 4 → ℝ}
    {z : Fin 4 → ℂ} :
    z ∈ complexSummationNhd C p c₀ ↔
      z ∈ complexPolydiscNhd p.k c₀ ∧
        C * ‖z‖ * ‖complexCutHeight C p.k p.θ z‖ < (1 + p.thetaStar) / 2 ∧
          ‖complexCutHeight C p.k p.θ z‖ < 2 * cutHeight C p.k p.θ c₀ := by rfl

/-- `complexSummationNhd C p c₀` is open for $C > 0$ and $\mathbf{c}_0 \neq 0$. -/
theorem isOpen_complexSummationNhd {C : ℝ} (hC : 0 < C) (p : AdmissibleParams)
    {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    IsOpen (complexSummationNhd C p c₀) := by
  have hU : IsOpen (complexPolydiscNhd p.k c₀) := isOpen_complexPolydiscNhd p.k c₀
  have hT_cont : ContinuousOn (fun z ↦ ‖complexCutHeight C p.k p.θ z‖)
      (complexPolydiscNhd p.k c₀) :=
    continuous_norm.comp_continuousOn
      (differentiableOn_complexCutHeight hC.ne' p.hk p.θ hc₀).continuousOn
  have hprod_cont : ContinuousOn (fun z ↦ C * ‖z‖ * ‖complexCutHeight C p.k p.θ z‖)
      (complexPolydiscNhd p.k c₀) :=
    (continuousOn_const.mul continuous_norm.continuousOn).mul hT_cont
  have h1 : IsOpen {z ∈ complexPolydiscNhd p.k c₀ |
      C * ‖z‖ * ‖complexCutHeight C p.k p.θ z‖ < (1 + p.thetaStar) / 2} :=
    hprod_cont.isOpen_inter_preimage hU isOpen_Iio
  have h2 : IsOpen {z ∈ complexPolydiscNhd p.k c₀ |
      ‖complexCutHeight C p.k p.θ z‖ < 2 * cutHeight C p.k p.θ c₀} :=
    hT_cont.isOpen_inter_preimage hU isOpen_Iio
  have heq : complexSummationNhd C p c₀ =
      {z ∈ complexPolydiscNhd p.k c₀ |
        C * ‖z‖ * ‖complexCutHeight C p.k p.θ z‖ < (1 + p.thetaStar) / 2} ∩
      {z ∈ complexPolydiscNhd p.k c₀ |
        ‖complexCutHeight C p.k p.θ z‖ < 2 * cutHeight C p.k p.θ c₀} := by
    ext z; simp only [mem_complexSummationNhd_iff, Set.mem_inter_iff, Set.mem_ofPred]; tauto
  rw [heq]
  exact h1.inter h2

/-- Inclusion `complexPolydisc p.k c₀ ⊆ complexSummationNhd C p c₀` for $C > 0$ and
$\mathbf{c}_0 \neq 0$. -/
theorem complexPolydisc_subset_summationNhd {C : ℝ} (hC : 0 < C) (p : AdmissibleParams)
    {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    complexPolydisc p.k c₀ ⊆ complexSummationNhd C p c₀ := by
  intro z hz
  rw [mem_complexSummationNhd_iff]
  refine ⟨complexPolydisc_subset_nhd p.hk hc₀ hz, ?_, ?_⟩
  · have h1 := (mul_norm_mul_norm_complexCutHeight_le p hC hc₀ hz).1
    have h2 := p.thetaStar_lt_one
    linarith
  · have hT := (norm_complexCutHeight_bounds hC p.hk p.hθ₀.le hc₀ hz).2
    have hT₀ : 0 < cutHeight C p.k p.θ c₀ := cutHeight_pos hC p.hk p.hθ₀ hc₀
    have hk_pos : (0 : ℝ) < p.k := Nat.cast_pos.mpr p.hk
    have hk1 : (1 : ℝ) ≤ p.k := Nat.one_le_cast.mpr p.hk
    have hexp_lt : 1 / (2 * (p.k : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hrpow_lt : (2 : ℝ) ^ (1 / (2 * (p.k : ℝ))) < 2 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp_lt
    nlinarith

/-- Segment integrand $s \mapsto e^{-T(\mathbf{z}) s} \widehat{B}(T(\mathbf{z}) s \mathbf{z}) / s$
on $[0, 1]$ (totalized to $0$ at $s = 0$). -/
noncomputable def complexBorelIntegrand (C : ℝ) (k : ℕ) (θ : ℝ)
    (β : MultiIndex 4 → ℝ) (z : Fin 4 → ℂ) (s : ℝ) : ℂ :=
  Complex.exp (-(complexCutHeight C k θ z * (s : ℂ))) *
    borelTransform β ((complexCutHeight C k θ z * (s : ℂ)) • z) / (s : ℂ)

/-- Definitional unfolding of `complexBorelIntegrand`. -/
theorem complexBorelIntegrand_def (C : ℝ) (k : ℕ) (θ : ℝ)
    (β : MultiIndex 4 → ℝ) (z : Fin 4 → ℂ) (s : ℝ) :
    complexBorelIntegrand C k θ β z s =
      Complex.exp (-(complexCutHeight C k θ z * (s : ℂ))) *
        borelTransform β ((complexCutHeight C k θ z * (s : ℂ)) • z) / (s : ℂ) := by rfl

/-- Complexified cut Borel--Laplace summation rule
$F(\mathbf{z}) :=
  \int_{[0, T(\mathbf{z})]} e^{-\tau} \widehat{B}(\tau \mathbf{z}) \frac{d\tau}{\tau}
  = \int_0^1 e^{-T(\mathbf{z}) s} \widehat{B}(T(\mathbf{z}) s \mathbf{z}) \frac{ds}{s}$. -/
noncomputable def complexSummationRule (C : ℝ) (k : ℕ) (θ : ℝ)
    (β : MultiIndex 4 → ℝ) (z : Fin 4 → ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, complexBorelIntegrand C k θ β z s

/-- Definitional unfolding of `complexSummationRule`. -/
theorem complexSummationRule_def (C : ℝ) (k : ℕ) (θ : ℝ)
    (β : MultiIndex 4 → ℝ) (z : Fin 4 → ℂ) :
    complexSummationRule C k θ β z =
      ∫ s in (0 : ℝ)..1, complexBorelIntegrand C k θ β z s := by rfl

/-- Explicit parametrized segment-integral form of `complexSummationRule` when $C \neq 0$ and
$\vartheta \neq 0$. -/
theorem complexSummationRule_eq_segment {C : ℝ} (hC : C ≠ 0) (k : ℕ) {θ : ℝ} (hθ : θ ≠ 0)
    (β : MultiIndex 4 → ℝ) (z : Fin 4 → ℂ) :
    complexSummationRule C k θ β z =
      complexCutHeight C k θ z *
        ∫ s in (0 : ℝ)..1,
          Complex.exp (-(complexCutHeight C k θ z * (s : ℂ))) *
            borelTransform β ((complexCutHeight C k θ z * (s : ℂ)) • z) /
              (complexCutHeight C k θ z * (s : ℂ)) := by
  rw [complexSummationRule_def, ← intervalIntegral.integral_const_mul]
  have hT_ne : complexCutHeight C k θ z ≠ 0 := by
    rw [complexCutHeight_def]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr hθ)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hC) (complexGauge_ne_zero k z))
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  by_cases hs : s = 0
  · subst hs; simp [complexBorelIntegrand_def]
  · have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    rw [complexBorelIntegrand_def]
    field_simp [hT_ne, hs_ne]

private lemma summable_choose_ge_two_div_cplx {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    Summable (fun q : {q : ℕ // 2 ≤ q} ↦
      (Nat.choose (q.1 + 3) 3 : ℝ) * t ^ q.1 / (q.1 : ℝ)) := by
  let e : {q : ℕ // 1 < q} ≃ {q : ℕ // 2 ≤ q} :=
    { toFun := fun q ↦ ⟨q.1, by omega⟩, invFun := fun q ↦ ⟨q.1, by omega⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  have hbase : Summable (fun q : {q : ℕ // 2 ≤ q} ↦
      t * ((Nat.choose (q.1 + 3) 3 : ℝ) * t ^ (q.1 - 1))) :=
    (e.summable_iff (f := fun q : {q : ℕ // 2 ≤ q} ↦
      t * ((Nat.choose (q.1 + 3) 3 : ℝ) * t ^ (q.1 - 1)))).mp
      ((summable_choose_add_three_mul_pow_gt 1 ht₀.le ht₁).mul_left t)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_) hbase
  have hq2 := q.2
  have hq_ge1 : (1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ q.1)
  have hpow : t ^ q.1 = t * t ^ (q.1 - 1) := by
    conv_lhs => rw [show q.1 = (q.1 - 1) + 1 by omega, pow_succ']
  rw [hpow, div_eq_mul_inv]
  calc
    (Nat.choose (q.1 + 3) 3 : ℝ) * (t * t ^ (q.1 - 1)) * (q.1 : ℝ)⁻¹
        ≤ (Nat.choose (q.1 + 3) 3 : ℝ) * (t * t ^ (q.1 - 1)) * 1 := by
          gcongr; exact inv_le_one_of_one_le₀ hq_ge1
    _ = t * ((Nat.choose (q.1 + 3) 3 : ℝ) * t ^ (q.1 - 1)) := by ring

private lemma norm_summationSeriesTerm_le {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {z : Fin 4 → ℂ} {w : ℂ} {t R : ℝ}
    (hprod : C * ‖z‖ * ‖w‖ ≤ t) (hw : ‖w‖ ≤ R) (q : {q : ℕ // 2 ≤ q}) :
    ‖homogPart β q.1 z / ((q.1 - 1).factorial : ℂ) * complexLowerGamma q.1 w‖ ≤
      (Real.exp R / C) * ((Nat.choose (q.1 + 3) 3 : ℝ) * t ^ q.1 / (q.1 : ℝ)) := by
  have hq2 := q.2
  have hfac_pos : (0 : ℝ) < ((q.1 - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hb := norm_homogPart_le hβ hq2 z
  have hg := norm_complexLowerGamma_le (by omega : 1 ≤ q.1) w
  have hexp : Real.exp ‖w‖ ≤ Real.exp R := Real.exp_le_exp.mpr hw
  have hpowC : C ^ q.1 = C * C ^ (q.1 - 1) := by
    conv_lhs => rw [show q.1 = (q.1 - 1) + 1 by omega, pow_succ']
  have hpow_le : (C * ‖z‖ * ‖w‖) ^ q.1 ≤ t ^ q.1 :=
    pow_le_pow_left₀ (by positivity) hprod q.1
  rw [norm_mul, norm_div, Complex.norm_natCast]
  calc
    (‖homogPart β q.1 z‖ / ((q.1 - 1).factorial : ℝ)) * ‖complexLowerGamma q.1 w‖
        ≤ ((((q.1 - 1).factorial : ℝ) * C ^ (q.1 - 1) *
            (Nat.choose (q.1 + 3) 3 : ℝ) * ‖z‖ ^ q.1) / ((q.1 - 1).factorial : ℝ)) *
          (‖w‖ ^ q.1 * Real.exp R / (q.1 : ℝ)) := by
          refine mul_le_mul (div_le_div_of_nonneg_right hb hfac_pos.le) ?_
            (norm_nonneg _) (by positivity)
          exact hg.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp (pow_nonneg (norm_nonneg w) _)) (Nat.cast_nonneg _))
    _ = (Real.exp R / C) *
          ((Nat.choose (q.1 + 3) 3 : ℝ) * (C * ‖z‖ * ‖w‖) ^ q.1 / (q.1 : ℝ)) := by
          have hfac_ne : ((q.1 - 1).factorial : ℝ) ≠ 0 := hfac_pos.ne'
          have hq_ne : (q.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [mul_pow, mul_pow, hpowC]
          field_simp [hfac_ne, hC.ne', hq_ne]
    _ ≤ (Real.exp R / C) * ((Nat.choose (q.1 + 3) 3 : ℝ) * t ^ q.1 / (q.1 : ℝ)) := by
          gcongr

private lemma hasSum_complexSummationRule_of_prod_lt {C : ℝ} (hC : 0 < C) {k : ℕ} (_hk : 1 ≤ k)
    (θ : ℝ) {θ' : ℝ} (hθ'₀ : 0 < θ') (hθ'₁ : θ' < 1)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {z : Fin 4 → ℂ}
    (hprod_lt : C * ‖z‖ * ‖complexCutHeight C k θ z‖ < θ') :
    HasSum (fun q : {q : ℕ // 2 ≤ q} ↦
        homogPart β q.1 z / ((q.1 - 1).factorial : ℂ) *
          complexLowerGamma q.1 (complexCutHeight C k θ z))
      (complexSummationRule C k θ β z) := by
  set T : ℂ := complexCutHeight C k θ z
  let F : {q : ℕ // 2 ≤ q} → ℝ → ℂ := fun q s ↦
    (homogPart β q.1 z / ((q.1 - 1).factorial : ℂ)) *
      (T ^ q.1 * (Complex.exp (-T * (s : ℂ)) * (s : ℂ) ^ (q.1 - 1)))
  let bound : {q : ℕ // 2 ≤ q} → ℝ := fun q ↦
    (Real.exp ‖T‖ / C) * ((Nat.choose (q.1 + 3) 3 : ℝ) * θ' ^ q.1)
  have hbound_sum : Summable bound := by
    let e : {q : ℕ // 1 < q} ≃ {q : ℕ // 2 ≤ q} :=
      { toFun := fun q ↦ ⟨q.1, by omega⟩, invFun := fun q ↦ ⟨q.1, by omega⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
    have h1 := ((summable_choose_add_three_mul_pow_gt 1 hθ'₀.le hθ'₁).mul_left
      (Real.exp ‖T‖ * θ' / C))
    refine (e.summable_iff (f := bound)).mp (h1.congr fun q ↦ ?_)
    dsimp [bound, e]
    have hpow : θ' ^ q.1 = θ' * θ' ^ (q.1 - 1) := by
      conv_lhs => rw [show q.1 = (q.1 - 1) + 1 by omega, pow_succ']
    rw [hpow]; ring
  have hF_le : ∀ q, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖F q s‖ ≤ bound q := by
    intro q s hs
    have hq2 := q.2
    have hfac_pos : (0 : ℝ) < ((q.1 - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hb := norm_homogPart_le hβ hq2 z
    have hexp_le : ‖Complex.exp (-T * (s : ℂ))‖ ≤ Real.exp ‖T‖ := by
      rw [Complex.norm_exp]
      have hre : (-T * (s : ℂ)).re ≤ ‖T‖ := by
        have h1 : (-T * (s : ℂ)).re = -T.re * s := by simp
        have h2 : -T.re ≤ ‖T‖ := (neg_le_abs T.re).trans (Complex.abs_re_le_norm T)
        nlinarith [hs.1, hs.2, norm_nonneg T]
      exact Real.exp_le_exp.mpr hre
    have hs_le : ‖(s : ℂ) ^ (q.1 - 1)‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact pow_le_one₀ hs.1 hs.2
    have hpowC : C ^ q.1 = C * C ^ (q.1 - 1) := by
      conv_lhs => rw [show q.1 = (q.1 - 1) + 1 by omega, pow_succ']
    have hpow_θ : (C * ‖z‖ * ‖T‖) ^ q.1 ≤ θ' ^ q.1 :=
      pow_le_pow_left₀ (by positivity) hprod_lt.le q.1
    dsimp [F, bound]
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_mul, norm_pow, norm_mul]
    calc
      (‖homogPart β q.1 z‖ / ((q.1 - 1).factorial : ℝ)) *
          (‖T‖ ^ q.1 * (‖Complex.exp (-T * (s : ℂ))‖ * ‖(s : ℂ) ^ (q.1 - 1)‖))
          ≤ ((((q.1 - 1).factorial : ℝ) * C ^ (q.1 - 1) *
              (Nat.choose (q.1 + 3) 3 : ℝ) * ‖z‖ ^ q.1) / ((q.1 - 1).factorial : ℝ)) *
            (‖T‖ ^ q.1 * (Real.exp ‖T‖ * 1)) := by
            refine mul_le_mul (div_le_div_of_nonneg_right hb hfac_pos.le) ?_
              (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hexp_le hs_le (norm_nonneg _) (Real.exp_pos _).le)
              (pow_nonneg (norm_nonneg T) _)
      _ = (Real.exp ‖T‖ / C) *
            ((Nat.choose (q.1 + 3) 3 : ℝ) * (C * ‖z‖ * ‖T‖) ^ q.1) := by
            have hfac_ne : ((q.1 - 1).factorial : ℝ) ≠ 0 := hfac_pos.ne'
            rw [mul_pow, mul_pow, hpowC]; field_simp [hfac_ne, hC.ne']
      _ ≤ (Real.exp ‖T‖ / C) * ((Nat.choose (q.1 + 3) 3 : ℝ) * θ' ^ q.1) := by gcongr
  have hhas_int := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) (F := F) (fun q _ ↦ bound q)
    (fun q ↦ (continuous_const.mul (continuous_const.mul
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.pow (q.1 - 1))))).aestronglyMeasurable)
    (fun q ↦ Filter.Eventually.of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact hF_le q s ⟨hs.1.le, hs.2⟩)
    (Filter.Eventually.of_forall fun _ _ ↦ hbound_sum)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact (Summable.of_norm_bounded hbound_sum fun q ↦ hF_le q s ⟨hs.1.le, hs.2⟩).hasSum)
  have hint_eq : (∫ s in (0 : ℝ)..1, ∑' q : {q : ℕ // 2 ≤ q}, F q s) =
      complexSummationRule C k θ β z := by
    rw [complexSummationRule_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    by_cases hs0 : s = 0
    · subst hs0
      have hzero : ∀ q : {q : ℕ // 2 ≤ q}, F q 0 = 0 := fun q ↦ by
        have hq2 := q.2; simp [F, zero_pow (by omega : q.1 - 1 ≠ 0)]
      simp [hzero, complexBorelIntegrand_def]
    · have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
      rw [complexBorelIntegrand_def, borelTransform_def, ← tsum_mul_left, ← tsum_div_const]
      refine tsum_congr fun q ↦ ?_
      have hq2 := q.2
      have hpow : (T * (s : ℂ)) ^ q.1 = (s : ℂ) * (T ^ q.1 * (s : ℂ) ^ (q.1 - 1)) := by
        have hs_pow : (s : ℂ) ^ q.1 = (s : ℂ) * (s : ℂ) ^ (q.1 - 1) := by
          conv_lhs => rw [show q.1 = (q.1 - 1) + 1 by omega, pow_succ']
        rw [mul_pow, hs_pow]; ring
      change (homogPart β q.1 z / ((q.1 - 1).factorial : ℂ)) *
          (T ^ q.1 * (Complex.exp (-T * (s : ℂ)) * (s : ℂ) ^ (q.1 - 1))) =
        Complex.exp (-(T * (s : ℂ))) *
          (homogPart β q.1 ((T * (s : ℂ)) • z) / ((q.1 - 1).factorial : ℂ)) / (s : ℂ)
      rw [homogPart_smul, hpow, neg_mul]
      field_simp [hs_ne]
  rw [hint_eq] at hhas_int
  refine hhas_int.congr_fun fun q ↦ ?_
  symm
  change (∫ s in (0 : ℝ)..1,
      (homogPart β q.1 z / ((q.1 - 1).factorial : ℂ)) *
        (T ^ q.1 * (Complex.exp (-T * (s : ℂ)) * (s : ℂ) ^ (q.1 - 1)))) =
    homogPart β q.1 z / ((q.1 - 1).factorial : ℂ) * complexLowerGamma q.1 T
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← complexLowerGamma_def]

/-- Termwise series representation `HasSum` for `complexSummationRule` on `complexSummationNhd`. -/
theorem hasSum_complexSummationRule_of_mem_nhd (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ}
    {z : Fin 4 → ℂ} (hz : z ∈ complexSummationNhd C p c₀) :
    HasSum (fun q : {q : ℕ // 2 ≤ q} ↦
        homogPart β q.1 z / ((q.1 - 1).factorial : ℂ) *
          complexLowerGamma q.1 (complexCutHeight C p.k p.θ z))
      (complexSummationRule C p.k p.θ β z) :=
  hasSum_complexSummationRule_of_prod_lt hC p.hk p.θ
    (by linarith [p.hθ₀.trans_le p.theta_le_thetaStar]) (by linarith [p.thetaStar_lt_one])
    hβ (mem_complexSummationNhd_iff.mp hz).2.1

/-- Proposition `prop:analytic` (series = segment integral on $\Delta_0$):
$F(\mathbf{z}) = \sum_{p \ge 2} \frac{b_p(\mathbf{z})}{(p-1)!} \gamma_p(T(\mathbf{z}))$. -/
theorem hasSum_complexSummationRule (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc p.k c₀) :
    HasSum (fun q : {q : ℕ // 2 ≤ q} ↦
        homogPart β q.1 z / ((q.1 - 1).factorial : ℂ) *
          complexLowerGamma q.1 (complexCutHeight C p.k p.θ z))
      (complexSummationRule C p.k p.θ β z) :=
  hasSum_complexSummationRule_of_mem_nhd p hC hβ
    (complexPolydisc_subset_summationNhd hC p hc₀ hz)

/-- `tsum` form of `hasSum_complexSummationRule` on $\Delta_0$. -/
theorem complexSummationRule_eq_tsum (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc p.k c₀) :
    complexSummationRule C p.k p.θ β z =
      ∑' q : {q : ℕ // 2 ≤ q},
        homogPart β q.1 z / ((q.1 - 1).factorial : ℂ) *
          complexLowerGamma q.1 (complexCutHeight C p.k p.θ z) :=
  (hasSum_complexSummationRule p hC hβ hc₀ hz).tsum_eq.symm

/-- Proposition `prop:analytic` (absolute summability on $\Delta_0$). -/
theorem summable_norm_complexSummationRule (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc p.k c₀) :
    Summable (fun q : {q : ℕ // 2 ≤ q} ↦
      ‖homogPart β q.1 z / ((q.1 - 1).factorial : ℂ) *
        complexLowerGamma q.1 (complexCutHeight C p.k p.θ z)‖) := by
  have hts_pos : 0 < p.thetaStar := p.hθ₀.trans_le p.theta_le_thetaStar
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun q ↦ norm_summationSeriesTerm_le hC hβ
      (mul_norm_mul_norm_complexCutHeight_le p hC hc₀ hz).1
      (norm_complexCutHeight_bounds hC p.hk p.hθ₀.le hc₀ hz).2 q)
    ((summable_choose_ge_two_div_cplx hts_pos p.thetaStar_lt_one).mul_left _)

/-- Proposition `prop:analytic` (uniform convergence of partial sums on $\Delta_0$). -/
theorem tendstoUniformlyOn_complexSummationRule (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    TendstoUniformlyOn
      (fun (s : Finset {q : ℕ // 2 ≤ q}) (z : Fin 4 → ℂ) ↦
        ∑ q ∈ s, homogPart β q.1 z / ((q.1 - 1).factorial : ℂ) *
          complexLowerGamma q.1 (complexCutHeight C p.k p.θ z))
      (complexSummationRule C p.k p.θ β) Filter.atTop (complexPolydisc p.k c₀) := by
  have hts_pos : 0 < p.thetaStar := p.hθ₀.trans_le p.theta_le_thetaStar
  have hmaj := (summable_choose_ge_two_div_cplx hts_pos p.thetaStar_lt_one).mul_left
    (Real.exp ((2 : ℝ) ^ (1 / (2 * (p.k : ℝ))) * cutHeight C p.k p.θ c₀) / C)
  have hunif := tendstoUniformlyOn_tsum hmaj fun q z (hz : z ∈ complexPolydisc p.k c₀) ↦
    norm_summationSeriesTerm_le hC hβ
      (mul_norm_mul_norm_complexCutHeight_le p hC hc₀ hz).1
      (norm_complexCutHeight_bounds hC p.hk p.hθ₀.le hc₀ hz).2 q
  exact hunif.congr_right fun z hz ↦ (complexSummationRule_eq_tsum p hC hβ hc₀ hz).symm

private lemma differentiableOn_complexSummationRule_of_open {C : ℝ} (hC : 0 < C)
    {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) {θ' R : ℝ} (hθ'₀ : 0 < θ') (hθ'₁ : θ' < 1)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {U : Set (Fin 4 → ℂ)} (hU : IsOpen U) (hU_sub : U ⊆ complexPolydiscNhd k c₀)
    (hprod : ∀ z ∈ U, C * ‖z‖ * ‖complexCutHeight C k θ z‖ < θ')
    (hT_bd : ∀ z ∈ U, ‖complexCutHeight C k θ z‖ ≤ R) :
    DifferentiableOn ℂ (complexSummationRule C k θ β) U := by
  let g : {q : ℕ // 2 ≤ q} → (Fin 4 → ℂ) → ℂ := fun q z ↦
    homogPart β q.1 z / ((q.1 - 1).factorial : ℂ) *
      complexLowerGamma q.1 (complexCutHeight C k θ z)
  have hg : ∀ q, DifferentiableOn ℂ (g q) U := by
    intro q
    have hT : DifferentiableOn ℂ (complexCutHeight C k θ) U :=
      (differentiableOn_complexCutHeight hC.ne' hk θ hc₀).mono hU_sub
    have hgam : DifferentiableOn ℂ
        (fun z ↦ complexLowerGamma q.1 (complexCutHeight C k θ z)) U :=
      (differentiable_complexLowerGamma q.1).comp_differentiableOn hT
    have hpoly : DifferentiableOn ℂ
        (fun z ↦ homogPart β q.1 z / ((q.1 - 1).factorial : ℂ)) U := by
      simpa only [div_eq_mul_inv] using
        ((differentiable_homogPart β q.1).mul_const
          (((q.1 - 1).factorial : ℂ)⁻¹)).differentiableOn
    exact hpoly.mul hgam
  have hmaj_sum := (summable_choose_ge_two_div_cplx hθ'₀ hθ'₁).mul_left (Real.exp R / C)
  have hdiff_tsum : DifferentiableOn ℂ (fun z ↦ ∑' q, g q z) U :=
    weierstrass_tsum_of_summable_norm hU hg fun K hKU _ ↦
      ⟨_, hmaj_sum, fun q z hzK ↦
        norm_summationSeriesTerm_le hC hβ (hprod z (hKU hzK)).le (hT_bd z (hKU hzK)) q⟩
  exact hdiff_tsum.congr fun z hz ↦
    (hasSum_complexSummationRule_of_prod_lt hC hk θ hθ'₀ hθ'₁ hβ (hprod z hz)).tsum_eq.symm

/-- Holomorphy of `complexSummationRule` on the open neighborhood `complexSummationNhd C p c₀`
of $\Delta_0$. -/
theorem differentiableOn_complexSummationRule_nhd (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    DifferentiableOn ℂ (complexSummationRule C p.k p.θ β) (complexSummationNhd C p c₀) :=
  differentiableOn_complexSummationRule_of_open hC p.hk p.θ
    (by linarith [p.hθ₀.trans_le p.theta_le_thetaStar]) (by linarith [p.thetaStar_lt_one])
    hβ hc₀ (isOpen_complexSummationNhd hC p hc₀) (fun _ hz ↦ hz.1)
    (fun _ hz ↦ (mem_complexSummationNhd_iff.mp hz).2.1)
    (fun _ hz ↦ (mem_complexSummationNhd_iff.mp hz).2.2.le)

/-- Complex analyticity of `complexSummationRule` on `complexSummationNhd C p c₀`. -/
theorem analyticOnNhd_complexSummationRule_nhd (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    AnalyticOnNhd ℂ (complexSummationRule C p.k p.θ β) (complexSummationNhd C p c₀) :=
  DifferentiableOn.analyticOnNhd_of_finiteDimensional
    (differentiableOn_complexSummationRule_nhd p hC hβ hc₀)
    (isOpen_complexSummationNhd hC p hc₀)

/-- Proposition `prop:analytic` (holomorphy on the interior of $\Delta_0$). -/
theorem differentiableOn_complexSummationRule_interior (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    DifferentiableOn ℂ (complexSummationRule C p.k p.θ β) (interior (complexPolydisc p.k c₀)) :=
  (differentiableOn_complexSummationRule_nhd p hC hβ hc₀).mono
    (interior_subset.trans (complexPolydisc_subset_summationNhd hC p hc₀))

/-- Proposition `prop:analytic` (analyticity on the interior of $\Delta_0$). -/
theorem analyticOnNhd_complexSummationRule_interior (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    AnalyticOnNhd ℂ (complexSummationRule C p.k p.θ β) (interior (complexPolydisc p.k c₀)) :=
  (analyticOnNhd_complexSummationRule_nhd p hC hβ hc₀).mono
    (interior_subset.trans (complexPolydisc_subset_summationNhd hC p hc₀))

/-- Real-slice agreement $F(\mathbf{c}) = \mathcal{S} B(\mathbf{c})$ for any $k \ge 1$ and
$\vartheta \in (0, 1)$, without needing the complex-analytic admissibility inequality. -/
theorem complexSummationRule_ofRealPi_uncond {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) :
    complexSummationRule C k θ β (ofRealPi c) = (summationRule C k θ β c : ℂ) := by
  by_cases hc : c = 0
  · subst hc
    rw [ofRealPi_zero, summationRule_zero, Complex.ofReal_zero, complexSummationRule_def]
    have h0 : ∀ s : ℝ, complexBorelIntegrand C k θ β 0 s = 0 := fun s ↦ by
      simp [complexBorelIntegrand_def, smul_zero, borelTransform_zero]
    simp [h0]
  · have hT_nn : 0 ≤ cutHeight C k θ c := cutHeight_nonneg hC.le k hθ₀.le c
    have hprod_lt : C * ‖ofRealPi c‖ * ‖complexCutHeight C k θ (ofRealPi c)‖ < (1 + θ) / 2 := by
      rw [norm_ofRealPi, complexCutHeight_ofRealPi C hk θ hc, Complex.norm_real,
        Real.norm_of_nonneg hT_nn]
      linarith [mul_norm_mul_cutHeight_le hC hk hθ₀.le c]
    have hhasF := hasSum_complexSummationRule_of_prod_lt hC hk θ (by linarith) (by linarith)
      hβ hprod_lt
    rw [← hhasF.tsum_eq, summationRule_eq_tsum hC hk hθ₀ hθ₁ hβ c]
    have hhas := Complex.ofRealCLM.hasSum
      (summable_regularizedGamma_mul_homogPartReal hC hk hθ₀ hθ₁ hβ c).hasSum
    simp only [Complex.ofRealCLM_apply] at hhas
    rw [← hhas.tsum_eq]
    refine tsum_congr fun q ↦ ?_
    have hfac_ne : ((q.1 - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [homogPart_ofRealPi, complexCutHeight_ofRealPi C hk θ hc,
      complexLowerGamma_ofReal (by have := q.2; omega) hT_nn]
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
    field_simp [hfac_ne]

/-- Proposition `prop:analytic` (real-slice agreement):
$F(\mathbf{c}) = \mathcal{S} B(\mathbf{c})$ for all $\mathbf{c} \in \mathbb{R}^4$ (and in
particular on $\Delta_0 \cap \mathbb{R}^4$). -/
theorem complexSummationRule_ofRealPi (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) (c : Fin 4 → ℝ) :
    complexSummationRule C p.k p.θ β (ofRealPi c) = (summationRule C p.k p.θ β c : ℂ) :=
  complexSummationRule_ofRealPi_uncond hC p.hk p.hθ₀ p.hθ₁ hβ c

/-- Real-slice agreement on $\Delta_0 \cap \mathbb{R}^4$. -/
theorem complexSummationRule_ofRealPi_of_mem (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ c : Fin 4 → ℝ}
    (_hc : ofRealPi c ∈ complexPolydisc p.k c₀) :
    complexSummationRule C p.k p.θ β (ofRealPi c) = (summationRule C p.k p.θ β c : ℂ) :=
  complexSummationRule_ofRealPi p hC hβ c

/-- Proposition `prop:analytic` (real-analyticity off the origin): for admissible $(k, \vartheta)$,
$C > 0$, and admissible $\beta$, `summationRule C p.k p.θ β` is real-analytic on
$\mathbb{R}^4 \setminus \{0\}$. -/
theorem summationRule_analyticOnNhd (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) :
    AnalyticOnNhd ℝ (summationRule C p.k p.θ β) ({(0 : Fin 4 → ℝ)}ᶜ) := by
  intro c₀ hc₀
  have hc₀_ne : c₀ ≠ 0 := hc₀
  have hmem : ofRealPi c₀ ∈ complexSummationNhd C p c₀ :=
    complexPolydisc_subset_summationNhd hC p hc₀_ne (ofRealPi_mem_complexPolydisc p.k c₀)
  have hF_an : AnalyticAt ℂ (complexSummationRule C p.k p.θ β) (ofRealPi c₀) :=
    analyticOnNhd_complexSummationRule_nhd p hC hβ hc₀_ne (ofRealPi c₀) hmem
  have hF_real : AnalyticAt ℝ (complexSummationRule C p.k p.θ β) (ofRealPi c₀) :=
    hF_an.restrictScalars
  have hcomp1 : AnalyticAt ℝ (fun y : Fin 4 → ℝ ↦ complexSummationRule C p.k p.θ β (ofRealPi y))
      c₀ := by
    simpa [Function.comp_def] using hF_real.comp ((ofRealPiCLM 4).analyticAt c₀)
  have hcomp2 : AnalyticAt ℝ
      (fun y : Fin 4 → ℝ ↦ (complexSummationRule C p.k p.θ β (ofRealPi y)).re) c₀ := by
    simpa [Function.comp_def] using (Complex.reCLM.analyticAt _).comp hcomp1
  exact hcomp2.congr (Filter.Eventually.of_forall fun y ↦ by
    dsimp only
    rw [complexSummationRule_ofRealPi p hC hβ y, Complex.ofReal_re])

/-- Open neighborhood of $\Delta_0$ under the sharpened Remark `rem:notoptimal` condition
$(1 + \delta_k) (100 / 73)^{1/(2k)} \vartheta < 1$. -/
noncomputable def complexSummationNhdSharp (C : ℝ) (k : ℕ) (θ : ℝ) (c₀ : Fin 4 → ℝ) :
    Set (Fin 4 → ℂ) :=
  {z ∈ complexPolydiscNhd k c₀ |
    C * ‖z‖ * ‖complexCutHeight C k θ z‖ <
        (1 + (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ) / 2 ∧
      ‖complexCutHeight C k θ z‖ < 2 * cutHeight C k θ c₀}

/-- Definitional unfolding of `complexSummationNhdSharp`. -/
theorem complexSummationNhdSharp_def (C : ℝ) (k : ℕ) (θ : ℝ) (c₀ : Fin 4 → ℝ) :
    complexSummationNhdSharp C k θ c₀ =
      {z ∈ complexPolydiscNhd k c₀ |
        C * ‖z‖ * ‖complexCutHeight C k θ z‖ <
            (1 + (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ) / 2 ∧
          ‖complexCutHeight C k θ z‖ < 2 * cutHeight C k θ c₀} := by rfl

/-- Membership characterization of `complexSummationNhdSharp`. -/
@[simp, grind =]
theorem mem_complexSummationNhdSharp_iff {C : ℝ} {k : ℕ} {θ : ℝ} {c₀ : Fin 4 → ℝ}
    {z : Fin 4 → ℂ} :
    z ∈ complexSummationNhdSharp C k θ c₀ ↔
      z ∈ complexPolydiscNhd k c₀ ∧
        C * ‖z‖ * ‖complexCutHeight C k θ z‖ <
            (1 + (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ) / 2 ∧
          ‖complexCutHeight C k θ z‖ < 2 * cutHeight C k θ c₀ := by rfl

private lemma sharp_admissibility_theta_lt_one {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hadm : (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ < 1) :
    θ < 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hd : 1 ≤ 1 + deltaK k := by linarith [deltaK_nonneg k]
  have hr : 1 ≤ (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hmul : 1 ≤ (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) := by nlinarith
  nlinarith

/-- Openness of `complexSummationNhdSharp C k θ c₀` for $C > 0$, $k \ge 1$, and
$\mathbf{c}_0 \neq 0$. -/
theorem isOpen_complexSummationNhdSharp {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ)
    {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    IsOpen (complexSummationNhdSharp C k θ c₀) := by
  have hU : IsOpen (complexPolydiscNhd k c₀) := isOpen_complexPolydiscNhd k c₀
  have hT_cont : ContinuousOn (fun z ↦ ‖complexCutHeight C k θ z‖) (complexPolydiscNhd k c₀) :=
    continuous_norm.comp_continuousOn
      (differentiableOn_complexCutHeight hC.ne' hk θ hc₀).continuousOn
  have hprod_cont : ContinuousOn (fun z ↦ C * ‖z‖ * ‖complexCutHeight C k θ z‖)
      (complexPolydiscNhd k c₀) :=
    (continuousOn_const.mul continuous_norm.continuousOn).mul hT_cont
  have h1 : IsOpen {z ∈ complexPolydiscNhd k c₀ |
      C * ‖z‖ * ‖complexCutHeight C k θ z‖ <
        (1 + (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ) / 2} :=
    hprod_cont.isOpen_inter_preimage hU isOpen_Iio
  have h2 : IsOpen {z ∈ complexPolydiscNhd k c₀ |
      ‖complexCutHeight C k θ z‖ < 2 * cutHeight C k θ c₀} :=
    hT_cont.isOpen_inter_preimage hU isOpen_Iio
  have heq : complexSummationNhdSharp C k θ c₀ =
      {z ∈ complexPolydiscNhd k c₀ |
        C * ‖z‖ * ‖complexCutHeight C k θ z‖ <
          (1 + (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ) / 2} ∩
      {z ∈ complexPolydiscNhd k c₀ |
        ‖complexCutHeight C k θ z‖ < 2 * cutHeight C k θ c₀} := by
    ext z; simp only [mem_complexSummationNhdSharp_iff, Set.mem_inter_iff, Set.mem_ofPred]; tauto
  rw [heq]
  exact h1.inter h2

/-- Inclusion `complexPolydisc k c₀ ⊆ complexSummationNhdSharp C k θ c₀` under the sharpened
Remark `rem:notoptimal` condition $(1 + \delta_k)(100/73)^{1/(2k)} \vartheta < 1$. -/
theorem complexPolydisc_subset_summationNhdSharp {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ)
    (hadm : (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ < 1)
    {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    complexPolydisc k c₀ ⊆ complexSummationNhdSharp C k θ c₀ := by
  intro z hz
  rw [mem_complexSummationNhdSharp_iff]
  refine ⟨complexPolydisc_subset_nhd hk hc₀ hz, ?_, ?_⟩
  · have h1 := (mul_norm_mul_norm_complexCutHeight_le_sharp hC hk hθ₀.le hadm hc₀ hz).1
    linarith
  · have hT := (norm_complexCutHeight_bounds_sharp hC hk hθ₀.le hc₀ hz).2
    have hT₀ : 0 < cutHeight C k θ c₀ := cutHeight_pos hC hk hθ₀ hc₀
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hexp_lt : 1 / (2 * (k : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hrpow_lt : (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) < 2 := by
      have hlt : (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) < (100 / 73 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
      rw [Real.rpow_one] at hlt
      linarith
    nlinarith

/-- Remark `rem:notoptimal` (complex analyticity on `complexSummationNhdSharp C k θ c₀` and
hence on `interior (complexPolydisc k c₀)`): holomorphic extension persists under the
sharpened admissibility condition $(1 + \delta_k)(100/73)^{1/(2k)}\vartheta < 1$. -/
theorem analyticOnNhd_complexSummationRule_nhd_sharp {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ)
    (hadm : (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ < 1)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    AnalyticOnNhd ℂ (complexSummationRule C k θ β) (complexSummationNhdSharp C k θ c₀) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hθs_pos : 0 < (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ := by
    have := deltaK_nonneg k; positivity
  have hdiff := differentiableOn_complexSummationRule_of_open hC hk θ
    (by linarith : 0 < (1 + (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ) / 2)
    (by linarith) hβ hc₀ (isOpen_complexSummationNhdSharp hC hk θ hc₀)
    (fun _ hz ↦ (mem_complexSummationNhdSharp_iff.mp hz).1)
    (fun _ hz ↦ (mem_complexSummationNhdSharp_iff.mp hz).2.1)
    (fun _ hz ↦ (mem_complexSummationNhdSharp_iff.mp hz).2.2.le)
  exact hdiff.analyticOnNhd_of_finiteDimensional (isOpen_complexSummationNhdSharp hC hk θ hc₀)

/-- Remark `rem:notoptimal` (complex analyticity on `interior (complexPolydisc k c₀)`):
under $(1 + \delta_k)(100/73)^{1/(2k)} \vartheta < 1$. -/
theorem analyticOnNhd_complexSummationRule_interior_sharp {C : ℝ} (hC : 0 < C)
    {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ₀ : 0 < θ)
    (hadm : (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ < 1)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    AnalyticOnNhd ℂ (complexSummationRule C k θ β) (interior (complexPolydisc k c₀)) :=
  (analyticOnNhd_complexSummationRule_nhd_sharp hC hk hθ₀ hadm hβ hc₀).mono
    (interior_subset.trans (complexPolydisc_subset_summationNhdSharp hC hk hθ₀ hadm hc₀))

/-- Remark `rem:notoptimal` (real-analyticity off the origin): `summationRule C k θ β` is
real-analytic on $\mathbb{R}^4 \setminus \{0\}$ whenever
$(1 + \delta_k)(100/73)^{1/(2k)} \vartheta < 1$. -/
theorem summationRule_analyticOnNhd_sharp {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ)
    (hadm : (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ < 1)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) :
    AnalyticOnNhd ℝ (summationRule C k θ β) ({(0 : Fin 4 → ℝ)}ᶜ) := by
  have hθ₁ : θ < 1 := sharp_admissibility_theta_lt_one hk hadm
  intro c₀ hc₀
  have hc₀_ne : c₀ ≠ 0 := hc₀
  have hmem : ofRealPi c₀ ∈ complexSummationNhdSharp C k θ c₀ :=
    complexPolydisc_subset_summationNhdSharp hC hk hθ₀ hadm hc₀_ne
      (ofRealPi_mem_complexPolydisc k c₀)
  have hF_an : AnalyticAt ℂ (complexSummationRule C k θ β) (ofRealPi c₀) :=
    analyticOnNhd_complexSummationRule_nhd_sharp hC hk hθ₀ hadm hβ hc₀_ne (ofRealPi c₀) hmem
  have hF_real : AnalyticAt ℝ (complexSummationRule C k θ β) (ofRealPi c₀) :=
    hF_an.restrictScalars
  have hcomp1 : AnalyticAt ℝ (fun y : Fin 4 → ℝ ↦ complexSummationRule C k θ β (ofRealPi y))
      c₀ := by
    simpa [Function.comp_def] using hF_real.comp ((ofRealPiCLM 4).analyticAt c₀)
  have hcomp2 : AnalyticAt ℝ
      (fun y : Fin 4 → ℝ ↦ (complexSummationRule C k θ β (ofRealPi y)).re) c₀ := by
    simpa [Function.comp_def] using (Complex.reCLM.analyticAt _).comp hcomp1
  exact hcomp2.congr (Filter.Eventually.of_forall fun y ↦ by
    dsimp only
    rw [complexSummationRule_ofRealPi_uncond hC hk hθ₀ hθ₁ hβ y, Complex.ofReal_re])

end HolomorphicExtension

end Papers.arxiv_2609_29605
