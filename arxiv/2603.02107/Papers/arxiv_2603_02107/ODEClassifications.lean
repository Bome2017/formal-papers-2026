module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydın and Rafael López,
   "Generalization of the catenary in the Dual plane", arXiv:2603.02107 (v1),
   https://arxiv.org/abs/2603.02107. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02107.EnergyAndVariations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit ODE Classifications of Dual $\alpha$-Catenaries and Reversed Catenaries

Explicit classification theorems under standard Lean axioms for dual graph $\alpha$-catenaries
$\gamma(x) = (x, y(x)) + \varepsilon (w(x), z(x))$ in the solvable cases $\alpha \in \{0, 1, -1\}$,
together with the reversed catenary construction and its curvature properties for arbitrary
$\alpha \in \mathbb{R}$:

1. **Zero-catenaries ($\alpha = 0$)**: full variational characterization
   `isDualZeroCatenaryOn_dualGraphCurve_iff` (where $z$ may be any smooth function on $[a, b]$ while
   admissible fixed-endpoint variations still force $y'' = 0$), real slope range lemma
   `no_real_slope_of_c_lt_one` ($c \ge 1$ over $\mathbb{R}$), and explicit solution
   `zeroCatenary_ode_dualGraphCurve_iff` of the coupled second-order ODE system with $z'' = 0$.
2. **Standard dual catenaries ($\alpha = 1$)**: complete equivalence
   `catenary_ode_dualGraphCurve_iff` between the coupled catenary ODE system and the explicit
   hyperbolic family involving $\cosh$, $\tanh$, and $\mathrm{sech}$.
3. **Dual $(-1)$-catenaries ($\alpha = -1$)**: maximal positivity domain
   `maximalDomain_negOneCatenary` ($|x - m| < R$) and complete equivalence
   `negOneCatenary_ode_dualGraphCurve_iff` between the coupled $(-1)$-catenary ODE system and the
   circular-arc / $\arcsin$ family.
4. **Reversed catenaries ($\alpha \in \mathbb{R}$)**: definition `reversedCatenary`, pure real dual
   curvature `dualCurvature_reversedCatenary` and `snd_dualCurvature_reversedCatenary`, and
   stationarity `isDualAlphaCatenaryOn_reversedCatenary` for every $\alpha \in \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2603_02107.no_real_slope_of_c_lt_one`,
  `Papers.arxiv_2603_02107.isDualZeroCatenaryOn_dualGraphCurve_iff`,
  `Papers.arxiv_2603_02107.zeroCatenary_ode_dualGraphCurve_iff`,
  `Papers.arxiv_2603_02107.isDualZeroCatenaryOn_of_affine`.
- `Papers.arxiv_2603_02107.catenary_ode_dualGraphCurve_iff`.
- `Papers.arxiv_2603_02107.maximalDomain_negOneCatenary`,
  `Papers.arxiv_2603_02107.negOneCatenary_ode_dualGraphCurve_iff`.
- `Papers.arxiv_2603_02107.reversedCatenary`,
  `Papers.arxiv_2603_02107.isAdmissibleCurveOn_reversedCatenary`,
  `Papers.arxiv_2603_02107.dualCurvature_reversedCatenary`,
  `Papers.arxiv_2603_02107.snd_dualCurvature_reversedCatenary`,
  `Papers.arxiv_2603_02107.isDualAlphaCatenaryOn_reversedCatenary`.

## Source correspondence

- `dualstationary.tex`: Section 2 (`dualstationary.tex:259-391`, Propositions 2.3,
  2.4, and 2.5, Example 2.6, Theorem 2.7, Definition 2.8, Eqs. (14), (15), (16)) and Section 3
  (`dualstationary.tex:500-509`, Corollary 3.3).

## Formalization Notes

- In Proposition 2.3 (`arXiv:2603.02107v1`, `dualstationary.tex:263-274`), the dual energy
  component vanishes identically at $\alpha = 0$, so variational stationarity leaves $z$ as an
  arbitrary smooth function (`isDualZeroCatenaryOn_dualGraphCurve_iff`), whereas imposing $z'' = 0$
  from the reduced $\alpha \neq 0$ ODE system yields affine $z$ and $w$
  (`zeroCatenary_ode_dualGraphCurve_iff`), which are always dual $0$-catenaries
  (`isDualZeroCatenaryOn_of_affine`); in addition, real-valuedness of $\sqrt{c^2 - 1}$ in
  $1 + y'^2 = c^2$ requires $c \ge 1$ rather than merely $c > 0$ (`no_real_slope_of_c_lt_one`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_02107

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval RealInnerProductSpace

private theorem top_add_one_le_infty : (∞ : ℕ∞ω) + 1 ≤ ∞ := le_rfl
private theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-! ### 1. Calculus, Antiderivative, and Special-Function Helpers on `[a, b]` -/

section Helpers

private theorem is_const_on_Icc_of_derivWithin_eq_zero {a b : ℝ} (f : ℝ → ℝ)
    (hdiff : DifferentiableOn ℝ f (Icc a b))
    (hzero : ∀ s ∈ Icc a b, derivWithin f (Icc a b) s = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) : f t₁ = f t₂ := by
  refine (convex_Icc a b).is_const_of_fderivWithin_eq_zero hdiff (fun s hs ↦ ?_) ht₁ ht₂
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hf : fderivWithin ℝ f (Icc a b) s 1 = derivWithin f (Icc a b) s := rfl
  simp only [zero_apply]
  rw [show v = v • (1 : ℝ) by simp, map_smul, hf, hzero s hs, smul_zero]

private theorem exists_const_add_of_derivWithin_eq {a b : ℝ} (hab : a < b) {f F : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) (hF : ContDiffOn ℝ ∞ F (Icc a b))
    (heq : ∀ x ∈ Icc a b, derivWithin f (Icc a b) x = derivWithin F (Icc a b) x) :
    ∃ d : ℝ, ∀ x ∈ Icc a b, f x = F x + d := by
  refine ⟨f a - F a, fun x hx ↦ ?_⟩
  have hdiff : DifferentiableOn ℝ (fun t ↦ f t - F t) (Icc a b) :=
    (hf.sub hF).differentiableOn infty_ne_zero
  have hz : ∀ t ∈ Icc a b, derivWithin (fun s ↦ f s - F s) (Icc a b) t = 0 := fun t ht ↦ by
    have hd := (((hf t ht).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.sub
      ((hF t ht).differentiableWithinAt infty_ne_zero).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hab t ht)
    change derivWithin (fun s ↦ f s - F s) (Icc a b) t = _ at hd
    linarith [hd, heq t ht]
  have hconst := is_const_on_Icc_of_derivWithin_eq_zero (fun s ↦ f s - F s) hdiff hz
    hx (left_mem_Icc.mpr hab.le)
  linarith

private theorem derivWithin_of_eqOn_hasDerivAt {a b : ℝ} (hab : a < b) {f F F' : ℝ → ℝ}
    (heq : EqOn f F (Icc a b)) (hF : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x)
    {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin f (Icc a b) x = F' x := by
  rw [derivWithin_congr heq (heq hx)]
  exact (hF x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)

private theorem contDiffOn_integral_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ t in a..x, f t) (Icc a b) ∧
      (∫ t in a..a, f t) = 0 ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt (fun s ↦ ∫ t in a..s, f t) (f x) (Icc a b) x := by
  have hhas : ∀ x ∈ Icc a b, HasDerivWithinAt (fun s ↦ ∫ t in a..s, f t) (f x) (Icc a b) x := by
    intro x hx
    have : Fact (x ∈ Icc a b) := ⟨hx⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hf.continuousOn.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
      (hf.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hf.continuousOn.continuousWithinAt hx)
  refine ⟨?_, intervalIntegral.integral_same, hhas⟩
  rw [contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)]
  exact ⟨fun x hx ↦ (hhas x hx).differentiableWithinAt,
    hf.congr fun x hx ↦ (hhas x hx).derivWithin (uniqueDiffOn_Icc hab x hx)⟩

private theorem contDiffOn_and_derivWithin_of_affine {a b k m : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, f x = k * x + m) :
    ContDiffOn ℝ ∞ f (Icc a b) ∧
      (∀ x ∈ Icc a b, derivWithin f (Icc a b) x = k) ∧
      ∀ x ∈ Icc a b, derivWithin (derivWithin f (Icc a b)) (Icc a b) x = 0 := by
  have heq : EqOn f (fun x ↦ k * x + m) (Icc a b) := fun x hx ↦ hf x hx
  have hsm : ContDiffOn ℝ ∞ f (Icc a b) :=
    ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).congr heq
  have hd1 : ∀ x ∈ Icc a b, derivWithin f (Icc a b) x = k := fun x hx ↦
    derivWithin_of_eqOn_hasDerivAt hab heq
      (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul k).add_const m) hx
  have hd2 : ∀ x ∈ Icc a b, derivWithin (derivWithin f (Icc a b)) (Icc a b) x = 0 := fun x hx ↦
    derivWithin_of_eqOn_hasDerivAt hab (fun t ht ↦ hd1 t ht) (fun t _ ↦ hasDerivAt_const t k) hx
  exact ⟨hsm, hd1, hd2⟩

private theorem affine_of_derivWithin_derivWithin_eq_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc a b))
    (hdd : ∀ x ∈ Icc a b, derivWithin (derivWithin f (Icc a b)) (Icc a b) x = 0) :
    ∃ k m : ℝ, (∀ x ∈ Icc a b, derivWithin f (Icc a b) x = k) ∧
      ∀ x ∈ Icc a b, f x = k * x + m := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hf' : ContDiffOn ℝ ∞ (derivWithin f (Icc a b)) (Icc a b) :=
    hf.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty
  let k := derivWithin f (Icc a b) a
  have hk : ∀ x ∈ Icc a b, derivWithin f (Icc a b) x = k := fun x hx ↦
    is_const_on_Icc_of_derivWithin_eq_zero (derivWithin f (Icc a b))
      (hf'.differentiableOn infty_ne_zero) hdd hx ha
  have hlin_sm : ContDiffOn ℝ ∞ (fun x ↦ k * x) (Icc a b) := contDiffOn_const.mul contDiffOn_id
  have hlin_d : ∀ x ∈ Icc a b, derivWithin (fun t ↦ k * t) (Icc a b) x = k := fun x hx ↦
    ((hasDerivWithinAt_id x (Icc a b)).const_mul k).congr_deriv (mul_one k) |>.derivWithin
      (uniqueDiffOn_Icc hab x hx)
  obtain ⟨m, hm⟩ := exists_const_add_of_derivWithin_eq hab hf hlin_sm
    fun x hx ↦ (hk x hx).trans (hlin_d x hx).symm
  exact ⟨k, m, hk, hm⟩

private theorem hasDerivAt_tanh (θ : ℝ) : HasDerivAt Real.tanh (sech θ ^ 2) θ := by
  have hc : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  have hid := Real.cosh_sq_sub_sinh_sq θ
  rw [funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh θ).div (Real.hasDerivAt_cosh θ) hc).congr_deriv ?_
  rw [sech_def]; field_simp; linarith

private theorem contDiff_tanh {n : ℕ∞ω} : ContDiff ℝ n Real.tanh := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

private theorem hasDerivAt_arcsin_div {R m x : ℝ} (hR : 0 < R) (hx : |x - m| < R) :
    HasDerivAt (fun t ↦ Real.arcsin ((t - m) / R)) (1 / √(R ^ 2 - (x - m) ^ 2)) x := by
  have hlt1 : (x - m) / R < 1 := (div_lt_one hR).mpr (abs_lt.mp hx).2
  have hgt1 : -1 < (x - m) / R := (lt_div_iff₀ hR).mpr (by linarith [(abs_lt.mp hx).1])
  have hin : HasDerivAt (fun t ↦ (t - m) / R) (1 / R) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const m).div_const R
  have hcomp := (Real.hasDerivAt_arcsin hgt1.ne' hlt1.ne).comp x hin
  refine hcomp.congr_deriv ?_
  have hsqrt_eq : √(1 - ((x - m) / R) ^ 2) * R = √(R ^ 2 - (x - m) ^ 2) := by
    have hnonneg : 0 ≤ 1 - ((x - m) / R) ^ 2 := by
      have hsq : (x - m) ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hR])
      have : ((x - m) / R) ^ 2 < 1 := by rw [div_pow]; exact (div_lt_one (sq_pos_of_pos hR)).mpr hsq
      linarith
    calc √(1 - ((x - m) / R) ^ 2) * R
        = √(1 - ((x - m) / R) ^ 2) * √(R ^ 2) := by rw [Real.sqrt_sq hR.le]
      _ = √((1 - ((x - m) / R) ^ 2) * R ^ 2) := (Real.sqrt_mul hnonneg (R ^ 2)).symm
      _ = √(R ^ 2 - (x - m) ^ 2) := by congr 1; field_simp [hR.ne']
  calc 1 / √(1 - ((x - m) / R) ^ 2) * (1 / R)
      = 1 / (√(1 - ((x - m) / R) ^ 2) * R) := by ring
    _ = 1 / √(R ^ 2 - (x - m) ^ 2) := by rw [hsqrt_eq]

private theorem contDiffOn_arcsin_div {a b R m : ℝ} (hR : 0 < R)
    (hdom : ∀ x ∈ Icc a b, |x - m| < R) :
    ContDiffOn ℝ ∞ (fun t ↦ Real.arcsin ((t - m) / R)) (Icc a b) := by
  have hlin : ContDiffOn ℝ ∞ (fun t ↦ (t - m) / R) (Icc a b) :=
    (contDiffOn_id.sub contDiffOn_const).div_const R
  refine Real.contDiffOn_arcsin.comp hlin fun x hx ↦ ?_
  have hlt1 : (x - m) / R < 1 := (div_lt_one hR).mpr (abs_lt.mp (hdom x hx)).2
  have hgt1 : -1 < (x - m) / R := (lt_div_iff₀ hR).mpr (by linarith [(abs_lt.mp (hdom x hx)).1])
  simp [hlt1.ne, hgt1.ne']

end Helpers

/-! ### 2. Zero-Catenaries ($\alpha = 0$) -/

/-- Over $\mathbb{R}$, the Euclidean first-integral relation $1 + s^2 = c^2$ with $c > 0$ has no
real slope $s$ when $c < 1$. -/
theorem no_real_slope_of_c_lt_one {c : ℝ} (hc : c < 1) (hc0 : 0 < c) :
    ¬ ∃ s : ℝ, 1 + s ^ 2 = c ^ 2 := by
  rintro ⟨s, hs⟩
  nlinarith [sq_nonneg s]

/-- Along any dual $0$-catenary parametrized as a graph $\gamma(x) = (x, y(x)) + \varepsilon (w(x),
z(x))$ on $[a, b]$, $y''(x) = 0$ everywhere on $[a, b]$ regardless of $z$. -/
private theorem derivWithin_derivWithin_eq_zero_of_isDualZeroCatenaryOn {a b : ℝ} (hab : a < b)
    (v : ℝ) {y w z : ℝ → ℝ}
    (hcat : IsDualAlphaCatenaryOn (canonicalUnitDualVec v) 0 a b (dualGraphCurve y w z)) :
    ∀ x ∈ Icc a b, derivWithin (derivWithin y (Icc a b)) (Icc a b) x = 0 := by
  obtain ⟨hγ, hpos_open, hstat⟩ := (isDualAlphaCatenaryOn_iff_firstVariation_split hab).mp hcat
  obtain ⟨hy, hw, hz, hort⟩ := (isAdmissibleCurveOn_dualGraphCurve_iff hab).mp hγ
  have hy' : ContDiffOn ℝ ∞ (derivWithin y (Icc a b)) (Icc a b) :=
    hy.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty
  have hy'' : ContDiffOn ℝ ∞ (derivWithin (derivWithin y (Icc a b)) (Icc a b)) (Icc a b) :=
    hy'.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty
  have hz' : ContDiffOn ℝ ∞ (derivWithin z (Icc a b)) (Icc a b) :=
    hz.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty
  by_contra hnot_all
  push Not at hnot_all
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hnot_all
  let d2y := derivWithin (derivWithin y (Icc a b)) (Icc a b)
  have hex_Ioo : ∃ t₀ ∈ Ioo a b, d2y t₀ ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have : (nhdsWithin x₀ (Ioo a b)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ hx₀)
    have hx0_zero : d2y x₀ = 0 := tendsto_nhds_unique
      ((hy''.continuousOn.continuousWithinAt hx₀).mono Ioo_subset_Icc_self)
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hall0 s hs).symm))
    exact hx₀_ne hx0_zero
  obtain ⟨t₀, ht₀, ht₀_ne⟩ := hex_Ioo
  let q : ℝ → ℝ := fun x ↦ (x - a) * (b - x)
  have hq : ContDiffOn ℝ ∞ q (Icc a b) :=
    (contDiffOn_id.sub contDiffOn_const).mul (contDiffOn_const.sub contDiffOn_id)
  let η : ℝ → ℝ := fun x ↦ q x * d2y x
  have hη : ContDiffOn ℝ ∞ η (Icc a b) := hq.mul hy''
  have hηa : η a = 0 := by simp [η, q]
  have hηb : η b = 0 := by simp [η, q]
  let dη := derivWithin η (Icc a b)
  have hdη : ContDiffOn ℝ ∞ dη (Icc a b) :=
    hη.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty
  let dy := derivWithin y (Icc a b)
  let dz := derivWithin z (Icc a b)
  let I₀ : ℝ := ∫ t in a..b, dy t * dη t
  have hI₀_ibp : I₀ = -∫ t in a..b, q t * d2y t ^ 2 := by
    have hint1 : IntervalIntegrable (fun t ↦ d2y t * η t) volume a b :=
      (hy''.continuousOn.mul hη.continuousOn).intervalIntegrable_of_Icc hab.le
    have hint2 : IntervalIntegrable (fun t ↦ dy t * dη t) volume a b :=
      (hy'.continuousOn.mul hdη.continuousOn).intervalIntegrable_of_Icc hab.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (hy'.continuousOn.mul hη.continuousOn) (fun t ht ↦ by
        have htI := Ioo_subset_Icc_self ht
        exact (((hy' t htI).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.mul
          ((hη t htI).differentiableWithinAt infty_ne_zero).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)) (hint1.add hint2)
    simp only [Pi.mul_apply, hηa, hηb, mul_zero, sub_self,
      intervalIntegral.integral_add hint1 hint2] at hftc
    have hq_eq : (∫ t in a..b, d2y t * η t) = ∫ t in a..b, q t * d2y t ^ 2 :=
      intervalIntegral.integral_congr fun t _ ↦ by dsimp only [η]; ring
    dsimp only [I₀]; linarith
  have hI₀_neg : I₀ < 0 := by
    rw [hI₀_ibp, Left.neg_neg_iff]
    exact intervalIntegral.integral_pos hab
      (hq.continuousOn.mul (hy''.continuousOn.pow 2))
      (fun t ht ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr ht.2))
        (sq_nonneg _))
      ⟨t₀, Ioo_subset_Icc_self ht₀,
        mul_pos (mul_pos (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2)) (sq_pos_iff.mpr ht₀_ne)⟩
  have hI₀_ne : I₀ ≠ 0 := hI₀_neg.ne
  let A : ℝ := ∫ t in a..b, dη t * dz t
  let B : ℝ := ∫ t in a..b, dη t ^ 2
  let δ : ℝ := |I₀| / (|B| + 1)
  have hδ : 0 < δ := div_pos (abs_pos.mpr hI₀_ne) (by positivity)
  have hden_ne : ∀ ρ ∈ Ioo (-δ) δ, I₀ + ρ * B ≠ 0 := fun ρ hρ h0 ↦ by
    have hlt : |ρ * B| < |I₀| := by
      rw [abs_mul]
      calc |ρ| * |B| < δ * (|B| + 1) := mul_lt_mul'' (abs_lt.mpr hρ) (by linarith)
            (abs_nonneg _) (abs_nonneg _)
        _ = |I₀| := div_mul_cancel₀ _ (by positivity)
    have heq_abs : |I₀| = |ρ * B| := by
      have : I₀ = -(ρ * B) := by linarith
      rw [this, abs_neg]
    linarith
  let σ : ℝ → ℝ := fun ρ ↦ -(ρ * A) / (I₀ + ρ * B)
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσ_sm : ContDiffOn ℝ ∞ σ (Ioo (-δ) δ) :=
    ((contDiffOn_id.mul contDiffOn_const).neg).div
      (contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const)) hden_ne
  obtain ⟨hH₁_sm, _, hH₁_d⟩ := contDiffOn_integral_Icc hab (hdη.mul hz')
  obtain ⟨hH₂_sm, _, hH₂_d⟩ := contDiffOn_integral_Icc hab (hy'.mul hdη)
  obtain ⟨hH₃_sm, _, hH₃_d⟩ := contDiffOn_integral_Icc hab (hdη.pow 2)
  let H₁ : ℝ → ℝ := fun x ↦ ∫ t in a..x, dη t * dz t
  let H₂ : ℝ → ℝ := fun x ↦ ∫ t in a..x, dy t * dη t
  let H₃ : ℝ → ℝ := fun x ↦ ∫ t in a..x, dη t ^ 2
  let Yf : ℝ → ℝ → ℝ := fun ρ x ↦ y x + ρ * η x
  let Zf : ℝ → ℝ → ℝ := fun ρ x ↦ z x + σ ρ * η x
  let Wf : ℝ → ℝ → ℝ := fun ρ x ↦
    w x - ρ * H₁ x - σ ρ * H₂ x - ρ * σ ρ * H₃ x
  let Γ : ℝ → ℝ → DualPlane := fun ρ x ↦ dualGraphCurve (Yf ρ) (Wf ρ) (Zf ρ) x
  have hΓ : IsSmoothAdmissibleVariationOn a b (dualGraphCurve y w z) Γ := by
    rw [isSmoothAdmissibleVariationOn_iff]
    refine ⟨fun x _ ↦ by simp [Γ, Yf, Wf, Zf, hσ0], δ, hδ, ?_, fun ρ hρ ↦ ?_⟩
    · have hfst_m : MapsTo Prod.fst (Ioo (-δ) δ ×ˢ Icc a b) (Ioo (-δ) δ) := fun _ hp ↦ hp.1
      have hsnd_m : MapsTo Prod.snd (Ioo (-δ) δ ×ˢ Icc a b) (Icc a b) := fun _ hp ↦ hp.2
      have hσp : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ σ p.1) (Ioo (-δ) δ ×ˢ Icc a b) :=
        hσ_sm.comp contDiffOn_fst hfst_m
      have hYp : ContDiffOn ℝ ∞ (Function.uncurry Yf) (Ioo (-δ) δ ×ˢ Icc a b) :=
        (hy.comp contDiffOn_snd hsnd_m).add
          (contDiffOn_fst.mul (hη.comp contDiffOn_snd hsnd_m))
      have hZp : ContDiffOn ℝ ∞ (Function.uncurry Zf) (Ioo (-δ) δ ×ˢ Icc a b) :=
        (hz.comp contDiffOn_snd hsnd_m).add (hσp.mul (hη.comp contDiffOn_snd hsnd_m))
      have hWp : ContDiffOn ℝ ∞ (Function.uncurry Wf) (Ioo (-δ) δ ×ˢ Icc a b) :=
        (((hw.comp contDiffOn_snd hsnd_m).sub
          (contDiffOn_fst.mul (hH₁_sm.comp contDiffOn_snd hsnd_m))).sub
          (hσp.mul (hH₂_sm.comp contDiffOn_snd hsnd_m))).sub
          ((contDiffOn_fst.mul hσp).mul (hH₃_sm.comp contDiffOn_snd hsnd_m))
      refine contDiffOn_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · have heq0 : (fun p : ℝ × ℝ ↦ Function.uncurry Γ p 0) = fun p ↦
            TrivSqZeroExt.inlCLM ℝ ℝ p.2 + TrivSqZeroExt.inrCLM ℝ ℝ (Function.uncurry Wf p) :=
          funext fun p ↦ by
            simp [Function.uncurry_def, Γ, dualGraphCurve_def, mkDualVec_def, dualNum_def]
        rw [heq0]
        exact ((TrivSqZeroExt.inlCLM ℝ ℝ).contDiff.comp_contDiffOn contDiffOn_snd).add
          ((TrivSqZeroExt.inrCLM ℝ ℝ).contDiff.comp_contDiffOn hWp)
      · have heq1 : (fun p : ℝ × ℝ ↦ Function.uncurry Γ p 1) = fun p ↦
            TrivSqZeroExt.inlCLM ℝ ℝ (Function.uncurry Yf p) +
              TrivSqZeroExt.inrCLM ℝ ℝ (Function.uncurry Zf p) :=
          funext fun p ↦ by
            simp [Function.uncurry_def, Γ, dualGraphCurve_def, mkDualVec_def, dualNum_def]
        rw [heq1]
        exact ((TrivSqZeroExt.inlCLM ℝ ℝ).contDiff.comp_contDiffOn hYp).add
          ((TrivSqZeroExt.inrCLM ℝ ℝ).contDiff.comp_contDiffOn hZp)
    · refine ⟨?_, ?_, ?_⟩
      · apply dualSpace_ext <;> simp [Γ, Yf, Wf, Zf, hηa, H₁, H₂, H₃]
      · have hrel : ρ * A + σ ρ * I₀ + ρ * σ ρ * B = 0 := by
          have hne := hden_ne ρ hρ
          have h1 : σ ρ * (I₀ + ρ * B) = -(ρ * A) := div_mul_cancel₀ _ hne
          linarith
        have hWb : Wf ρ b = w b := by
          dsimp only [Wf, H₁, H₂, H₃]
          change w b - ρ * A - σ ρ * I₀ - ρ * σ ρ * B = w b
          linarith
        apply dualSpace_ext <;> simp [Γ, Yf, Zf, hηb, hWb]
      · rw [isAdmissibleCurveOn_dualGraphCurve_iff hab]
        refine ⟨hy.add (hη.const_smul ρ),
          ((hw.sub (hH₁_sm.const_smul ρ)).sub (hH₂_sm.const_smul (σ ρ))).sub
            (hH₃_sm.const_smul (ρ * σ ρ)),
          hz.add (hη.const_smul (σ ρ)), fun x hx ↦ ?_⟩
        have hdY : derivWithin (Yf ρ) (Icc a b) x = dy x + ρ * dη x :=
          (((hy x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.add
            (((hη x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.const_mul
              ρ)).derivWithin (uniqueDiffOn_Icc hab x hx)
        have hdZ : derivWithin (Zf ρ) (Icc a b) x = dz x + σ ρ * dη x :=
          (((hz x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.add
            (((hη x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.const_mul
              (σ ρ))).derivWithin (uniqueDiffOn_Icc hab x hx)
        have hdW : derivWithin (Wf ρ) (Icc a b) x =
            derivWithin w (Icc a b) x - ρ * (dη x * dz x) -
              σ ρ * (dy x * dη x) - ρ * σ ρ * dη x ^ 2 :=
          ((((((hw x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.sub
            ((hH₁_d x hx).const_mul ρ)).sub ((hH₂_d x hx).const_mul (σ ρ))).sub
            ((hH₃_d x hx).const_mul (ρ * σ ρ))).derivWithin (uniqueDiffOn_Icc hab x hx))
        rw [hdW, hdY, hdZ]
        have hort_x : derivWithin w (Icc a b) x + dy x * dz x = 0 := hort x hx
        linear_combination hort_x
  have hE0_zero := (hstat Γ hΓ).1
  simp only [realPart_canonicalUnitDualVec] at hE0_zero
  have hpos_ψ : ∀ t ∈ Icc a b, vec2 t (y t) ∈ openHalfPlane (vec2 0 1) := fun t ht ↦ by
    simpa using hpos_open t ht
  have hΨ : IsSmoothRealVariationOn a b (fun t ↦ vec2 t (y t)) (fun ρ t ↦ realPart (Γ ρ t)) := by
    simpa using hΓ.isSmoothRealVariationOn_realPart
  have hfv := hasDerivAt_realAlphaEnergy_variation (α := 0) hab (by simp : ‖vec2 0 1‖ = 1)
    (isRealRegularCurveOn_vec2_graph hab hy) hpos_ψ hΨ
  have hint0 := hfv.unique hE0_zero
  have hint_eq : (∫ t in a..b, ‖derivWithin (fun s ↦ vec2 s (y s)) (Icc a b) t‖ *
        ⟪vec2 0 1, vec2 t (y t)⟫_ℝ ^ (0 : ℝ) *
        (0 * (⟪realUnitNormal a b (fun s ↦ vec2 s (y s)) t, vec2 0 1⟫_ℝ /
          ⟪vec2 t (y t), vec2 0 1⟫_ℝ) - realSignedCurvature a b (fun s ↦ vec2 s (y s)) t) *
        ⟪realUnitNormal a b (fun s ↦ vec2 s (y s)) t,
          deriv (fun ρ ↦ realPart (Γ ρ t)) 0⟫_ℝ) =
      -(∫ t in a..b, q t * d2y t ^ 2 / √(1 + dy t ^ 2) ^ 3) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab.le] at ht
    have hΓr_deriv : deriv (fun ρ ↦ realPart (Γ ρ t)) 0 = vec2 0 (η t) := by
      have hd : HasDerivAt (fun ρ ↦ vec2 t (y t + ρ * η t)) (vec2 0 (η t)) 0 := by
        have h1 : HasDerivAt (fun _ : ℝ ↦ t) 0 0 := hasDerivAt_const 0 t
        have h2 : HasDerivAt (fun ρ : ℝ ↦ y t + ρ * η t) (η t) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η t)).const_add (y t)
        have heq_v : (fun ρ : ℝ ↦ vec2 t (y t + ρ * η t)) =
            fun ρ ↦ t • vec2 1 0 + (y t + ρ * η t) • vec2 0 1 := by
          funext ρ; ext i; fin_cases i <;> simp
        rw [heq_v]
        exact ((h1.smul_const (vec2 1 0)).add (h2.smul_const (vec2 0 1))).congr_deriv
          (by ext i; fin_cases i <;> simp)
      simpa [Γ, Yf] using hd.deriv
    rw [hΓr_deriv, derivWithin_vec2_graph hab hy ht, realSignedCurvature_vec2_graph hab hy ht,
      realUnitNormal_vec2_graph hab hy ht, norm_vec2, Real.rpow_zero]
    have hrt : √(1 + dy t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [η, dy, d2y] at hrt ⊢
    simp only [real_inner_smul_left, inner_vec2, one_pow, mul_one, mul_zero, zero_mul,
      zero_add, zero_sub]
    field_simp [hrt]
  have hint_pos : 0 < ∫ t in a..b, q t * d2y t ^ 2 / √(1 + dy t ^ 2) ^ 3 := by
    have hden_cont : ContinuousOn (fun t ↦ √(1 + dy t ^ 2) ^ 3) (Icc a b) :=
      ((continuousOn_const.add (hy'.continuousOn.pow 2)).sqrt).pow 3
    exact intervalIntegral.integral_pos hab
      ((hq.continuousOn.mul (hy''.continuousOn.pow 2)).div hden_cont
        fun t _ ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne')
      (fun t ht ↦ div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.1.le)
        (sub_nonneg.mpr ht.2)) (sq_nonneg _)) (pow_nonneg (Real.sqrt_nonneg _) 3))
      ⟨t₀, Ioo_subset_Icc_self ht₀, div_pos
        (mul_pos (mul_pos (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2)) (sq_pos_iff.mpr ht₀_ne))
        (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3)⟩
  linarith

/-- Variational classification of dual graph $0$-catenaries on $[a, b]$: a dual graph curve
$\gamma(x) = (x, y(x)) + \varepsilon (w(x), z(x))$ is a dual $0$-catenary in direction
$\mathbf{u} = (0, 1) + \varepsilon (v, 0)$ if and only if $w, z$ are smooth on $[a, b]$, $y > 0$
on $[a, b]$, and $y(x) = \pm \sqrt{c^2 - 1}\,x + m$ with $w'(x) = \mp \sqrt{c^2 - 1}\,z'(x)$ for
some $c \ge 1$ and $m \in \mathbb{R}$. -/
theorem isDualZeroCatenaryOn_dualGraphCurve_iff {a b : ℝ} (hab : a < b) (v : ℝ)
    (y w z : ℝ → ℝ) :
    IsDualAlphaCatenaryOn (canonicalUnitDualVec v) 0 a b (dualGraphCurve y w z) ↔
      ContDiffOn ℝ ∞ w (Set.Icc a b) ∧ ContDiffOn ℝ ∞ z (Set.Icc a b) ∧
        (∀ x ∈ Set.Icc a b, 0 < y x) ∧
        ∃ c ≥ 1, ∃ m : ℝ,
          ((∀ x ∈ Set.Icc a b,
              y x = √(c ^ 2 - 1) * x + m ∧
                derivWithin w (Set.Icc a b) x =
                  -√(c ^ 2 - 1) * derivWithin z (Set.Icc a b) x) ∨
            (∀ x ∈ Set.Icc a b,
              y x = -√(c ^ 2 - 1) * x + m ∧
                derivWithin w (Set.Icc a b) x =
                  √(c ^ 2 - 1) * derivWithin z (Set.Icc a b) x)) := by
  constructor
  · intro hcat
    have hd2y := derivWithin_derivWithin_eq_zero_of_isDualZeroCatenaryOn hab v hcat
    obtain ⟨hγ, hpos_open, _⟩ := (isDualAlphaCatenaryOn_iff_firstVariation_split hab).mp hcat
    obtain ⟨hy, hw, hz, hort⟩ := (isAdmissibleCurveOn_dualGraphCurve_iff hab).mp hγ
    have hpos : ∀ x ∈ Icc a b, 0 < y x := fun x hx ↦ by simpa using hpos_open x hx
    obtain ⟨k, m, hk, hy_eq⟩ := affine_of_derivWithin_derivWithin_eq_zero hab hy hd2y
    let c : ℝ := √(1 + k ^ 2)
    have hc1 : c ≥ 1 := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg k])
    have hc_sq : √(c ^ 2 - 1) = |k| := by
      dsimp only [c]
      rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq_eq_abs]
    refine ⟨hw, hz, hpos, c, hc1, m, ?_⟩
    rcases le_or_gt 0 k with hk0 | hk0
    · left; intro x hx; rw [hc_sq, abs_of_nonneg hk0]
      have h := hort x hx; rw [hk x hx] at h; exact ⟨hy_eq x hx, by linarith⟩
    · right; intro x hx; rw [hc_sq, abs_of_neg hk0]
      have h := hort x hx; rw [hk x hx] at h; exact ⟨by linarith [hy_eq x hx], by linarith⟩
  · rintro ⟨hw, hz, hpos, c, _, m, hcases⟩
    have hbuild : ∀ k : ℝ, (∀ x ∈ Icc a b, y x = k * x + m ∧
        derivWithin w (Icc a b) x = -k * derivWithin z (Icc a b) x) →
        IsDualAlphaCatenaryOn (canonicalUnitDualVec v) 0 a b (dualGraphCurve y w z) := by
      intro k hk
      obtain ⟨hy, hy_d1, hy_d2⟩ := contDiffOn_and_derivWithin_of_affine hab fun x hx ↦ (hk x hx).1
      have hγ : IsAdmissibleCurveOn a b (dualGraphCurve y w z) :=
        (isAdmissibleCurveOn_dualGraphCurve_iff hab).mpr ⟨hy, hw, hz, fun x hx ↦ by
          rw [(hk x hx).2, hy_d1 x hx]; ring⟩
      have hψ : IsRealAlphaCatenaryOn (vec2 0 1) 0 a b (fun x ↦ vec2 x (y x)) :=
        (isRealAlphaCatenaryOn_vec2_graph_iff hab hy).mpr ⟨hpos, fun x hx ↦ by
          rw [hy_d2 x hx, zero_div, zero_div]⟩
      refine isDualAlphaCatenaryOn_of_isRealAlphaCatenaryOn hab hγ (by simpa using hψ) fun _ _ ↦ ?_
      simp only [dualAlphaEnergyPart_zero_alpha]; exact hasDerivAt_const 0 (0 : ℝ)
    rcases hcases with hpos_br | hneg_br
    · exact hbuild (√(c ^ 2 - 1)) hpos_br
    · exact hbuild (-√(c ^ 2 - 1)) fun x hx ↦ ⟨(hneg_br x hx).1, by linarith [(hneg_br x hx).2]⟩

/-- Explicit ODE classification at $\alpha = 0$: an admissible dual graph curve
$\gamma(x) = (x, y(x)) + \varepsilon (w(x), z(x))$ in the upper half-plane $y > 0$ satisfies
$y'' / (1 + y'^2) = 0$ and $z'' = 0$ on $[a, b]$ if and only if $y, w, z$ have the affine form
$y(x) = \pm \sqrt{c^2 - 1}\,x + m$, $w(x) = \mp \sqrt{c^2 - 1}\,d_1 x + d_3$, and
$z(x) = d_1 x + d_2$ with $c \ge 1$. -/
theorem zeroCatenary_ode_dualGraphCurve_iff {a b : ℝ} (hab : a < b) (y w z : ℝ → ℝ) :
    (IsAdmissibleCurveOn a b (dualGraphCurve y w z) ∧
      (∀ x ∈ Set.Icc a b, 0 < y x) ∧
      (∀ x ∈ Set.Icc a b,
        derivWithin (derivWithin y (Set.Icc a b)) (Set.Icc a b) x /
          (1 + derivWithin y (Set.Icc a b) x ^ 2) = 0) ∧
      (∀ x ∈ Set.Icc a b, derivWithin (derivWithin z (Set.Icc a b)) (Set.Icc a b) x = 0)) ↔
      ∃ c ≥ 1, ∃ m d₁ d₂ d₃ : ℝ, (∀ x ∈ Set.Icc a b, 0 < y x) ∧
        ((∀ x ∈ Set.Icc a b,
            y x = √(c ^ 2 - 1) * x + m ∧
              w x = -√(c ^ 2 - 1) * d₁ * x + d₃ ∧
              z x = d₁ * x + d₂) ∨
          (∀ x ∈ Set.Icc a b,
            y x = -√(c ^ 2 - 1) * x + m ∧
              w x = √(c ^ 2 - 1) * d₁ * x + d₃ ∧
              z x = d₁ * x + d₂)) := by
  constructor
  · rintro ⟨hγ, hpos, hy_ode, hz_ode⟩
    obtain ⟨hy, hw, hz, hort⟩ := (isAdmissibleCurveOn_dualGraphCurve_iff hab).mp hγ
    have hd2y : ∀ x ∈ Icc a b, derivWithin (derivWithin y (Icc a b)) (Icc a b) x = 0 :=
      fun x hx ↦ (div_eq_zero_iff.mp (hy_ode x hx)).resolve_right (by positivity)
    obtain ⟨k, m, hk, hy_eq⟩ := affine_of_derivWithin_derivWithin_eq_zero hab hy hd2y
    obtain ⟨d₁, d₂, hd₁, hz_eq⟩ := affine_of_derivWithin_derivWithin_eq_zero hab hz hz_ode
    have hw_lin_sm : ContDiffOn ℝ ∞ (fun x ↦ (-k * d₁) * x) (Icc a b) :=
      contDiffOn_const.mul contDiffOn_id
    have hw_d_eq : ∀ x ∈ Icc a b,
        derivWithin w (Icc a b) x = derivWithin (fun t ↦ (-k * d₁) * t) (Icc a b) x := by
      intro x hx
      have hd_rhs : derivWithin (fun t ↦ (-k * d₁) * t) (Icc a b) x = -k * d₁ :=
        ((hasDerivWithinAt_id x (Icc a b)).const_mul (-k * d₁)).congr_deriv
          (mul_one _) |>.derivWithin (uniqueDiffOn_Icc hab x hx)
      have h := hort x hx; rw [hk x hx, hd₁ x hx] at h; linarith
    obtain ⟨d₃, hw_eq⟩ := exists_const_add_of_derivWithin_eq hab hw hw_lin_sm hw_d_eq
    let c : ℝ := √(1 + k ^ 2)
    have hc1 : c ≥ 1 := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg k])
    have hc_sq : √(c ^ 2 - 1) = |k| := by
      dsimp only [c]; rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq_eq_abs]
    refine ⟨c, hc1, m, d₁, d₂, d₃, hpos, ?_⟩
    rcases le_or_gt 0 k with hk0 | hk0
    · left; intro x hx; rw [hc_sq, abs_of_nonneg hk0]
      exact ⟨hy_eq x hx, by linarith [hw_eq x hx], hz_eq x hx⟩
    · right; intro x hx; rw [hc_sq, abs_of_neg hk0]
      exact ⟨by linarith [hy_eq x hx], by linarith [hw_eq x hx], hz_eq x hx⟩
  · rintro ⟨c, _, m, d₁, d₂, d₃, hpos, hcases⟩
    have hbuild : ∀ k : ℝ, (∀ x ∈ Icc a b,
        y x = k * x + m ∧ w x = (-k * d₁) * x + d₃ ∧ z x = d₁ * x + d₂) →
        IsAdmissibleCurveOn a b (dualGraphCurve y w z) ∧
          (∀ x ∈ Icc a b, 0 < y x) ∧
          (∀ x ∈ Icc a b, derivWithin (derivWithin y (Icc a b)) (Icc a b) x /
            (1 + derivWithin y (Icc a b) x ^ 2) = 0) ∧
          (∀ x ∈ Icc a b, derivWithin (derivWithin z (Icc a b)) (Set.Icc a b) x = 0) := by
      intro k hk
      obtain ⟨hy, hy1, hy2⟩ := contDiffOn_and_derivWithin_of_affine hab fun x hx ↦ (hk x hx).1
      obtain ⟨hw, hw1, _⟩ := contDiffOn_and_derivWithin_of_affine hab fun x hx ↦ (hk x hx).2.1
      obtain ⟨hz, hz1, hz2⟩ := contDiffOn_and_derivWithin_of_affine hab fun x hx ↦ (hk x hx).2.2
      refine ⟨(isAdmissibleCurveOn_dualGraphCurve_iff hab).mpr ⟨hy, hw, hz, fun x hx ↦ ?_⟩,
        hpos, fun x hx ↦ by rw [hy2 x hx, zero_div], hz2⟩
      rw [hw1 x hx, hy1 x hx, hz1 x hx]; ring
    rcases hcases with hpos_br | hneg_br
    · exact hbuild (√(c ^ 2 - 1)) hpos_br
    · exact hbuild (-√(c ^ 2 - 1)) fun x hx ↦
        ⟨(hneg_br x hx).1, by linarith [(hneg_br x hx).2.1], (hneg_br x hx).2.2⟩

/-- Sufficiency of the affine family of Proposition 2.3 for dual $0$-catenaries: every dual graph
curve of the form $y(x) = \pm \sqrt{c^2 - 1}\,x + m$, $w(x) = \mp \sqrt{c^2 - 1}\,d_1 x + d_3$,
$z(x) = d_1 x + d_2$ with $c \ge 1$ and $y > 0$ on $[a, b]$ ($a < b$) is a dual $0$-catenary on
$[a, b]$ in direction $\mathbf{u} = (0, 1) + \varepsilon(v, 0)$. -/
theorem isDualZeroCatenaryOn_of_affine {a b : ℝ} (hab : a < b) (v : ℝ) {y w z : ℝ → ℝ}
    (hc : ∃ c ≥ 1, ∃ m d₁ d₂ d₃ : ℝ, (∀ x ∈ Set.Icc a b, 0 < y x) ∧
      ((∀ x ∈ Set.Icc a b,
          y x = √(c ^ 2 - 1) * x + m ∧
            w x = -√(c ^ 2 - 1) * d₁ * x + d₃ ∧
            z x = d₁ * x + d₂) ∨
        (∀ x ∈ Set.Icc a b,
          y x = -√(c ^ 2 - 1) * x + m ∧
            w x = √(c ^ 2 - 1) * d₁ * x + d₃ ∧
            z x = d₁ * x + d₂))) :
    IsDualAlphaCatenaryOn (canonicalUnitDualVec v) 0 a b (dualGraphCurve y w z) := by
  obtain ⟨hγ, hpos, hy_ode, -⟩ := (zeroCatenary_ode_dualGraphCurve_iff hab y w z).mpr hc
  obtain ⟨hy, -, -, -⟩ := (isAdmissibleCurveOn_dualGraphCurve_iff hab).mp hγ
  have hψ : IsRealAlphaCatenaryOn (vec2 0 1) 0 a b (fun x ↦ vec2 x (y x)) :=
    (isRealAlphaCatenaryOn_vec2_graph_iff hab hy).mpr
      ⟨hpos, fun x hx ↦ (hy_ode x hx).trans (zero_div (y x)).symm⟩
  refine isDualAlphaCatenaryOn_of_isRealAlphaCatenaryOn hab hγ (by simpa using hψ) fun _ _ ↦ ?_
  simp only [dualAlphaEnergyPart_zero_alpha]
  exact hasDerivAt_const 0 (0 : ℝ)

/-! ### 3. Standard Dual Catenaries ($\alpha = 1$) -/

section AlphaOneHelpers

private theorem eq_cosh_of_catenary_ode {a b : ℝ} (hab : a < b) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ ∞ y (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < y x)
    (hy_ode : ∀ x ∈ Icc a b,
      derivWithin (derivWithin y (Icc a b)) (Icc a b) x /
        (1 + derivWithin y (Icc a b) x ^ 2) = 1 / y x) :
    ∃ c > 0, ∃ m : ℝ, ∀ x ∈ Icc a b,
      y x = (1 / c) * Real.cosh (c * x + m) ∧
        derivWithin y (Icc a b) x = Real.sinh (c * x + m) := by
  have hψ : IsRealAlphaCatenaryOn (vec2 0 1) 1 a b (fun x ↦ vec2 x (y x)) :=
    (isRealAlphaCatenaryOn_vec2_graph_iff hab hy).mpr ⟨hpos, hy_ode⟩
  obtain ⟨c, ⟨hc, hfi⟩, _⟩ := exists_first_integral_of_realAlphaCatenary_graph hab hψ
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  let m : ℝ := Real.arsinh (derivWithin y (Icc a b) a) - c * a
  have hθa : c * a + m = Real.arsinh (derivWithin y (Icc a b) a) := by dsimp only [m]; ring
  have hsinh_a : Real.sinh (c * a + m) = derivWithin y (Icc a b) a := by
    rw [hθa, Real.sinh_arsinh]
  have hcosh_a : (1 / c) * Real.cosh (c * a + m) = y a := by
    rw [hθa, Real.cosh_arsinh]
    have hsq := (hfi a ha).1; rw [mul_one, Real.rpow_two] at hsq
    have hcya : 0 < c * y a := mul_pos hc (hpos a ha)
    rw [hsq, show c ^ 2 * y a ^ 2 = (c * y a) ^ 2 by ring, Real.sqrt_sq hcya.le]
    field_simp [hc.ne']
  let Y : ℝ → ℝ := fun x ↦ (1 / c) * Real.cosh (c * x + m)
  have hin : ∀ x, HasDerivAt (fun t ↦ c * t + m) c x := fun x ↦ by
    simpa using ((hasDerivAt_id x).const_mul c).add_const m
  have hY_d1 : ∀ x, HasDerivAt Y (Real.sinh (c * x + m)) x := fun x ↦
    (((Real.hasDerivAt_cosh (c * x + m)).comp x (hin x)).const_mul (1 / c)).congr_deriv
      (by field_simp [hc.ne'])
  have hY'_d1 : ∀ x, HasDerivAt (fun t ↦ Real.sinh (c * t + m)) (c * Real.cosh (c * x + m)) x :=
    fun x ↦ by
      have h := (Real.hasDerivAt_sinh (c * x + m)).comp x (hin x)
      change HasDerivAt (fun t ↦ Real.sinh (c * t + m)) _ x at h
      exact h.congr_deriv (mul_comm _ _)
  let g : ℝ → ℝ := fun x ↦ y x - Y x
  let g' : ℝ → ℝ := fun x ↦ derivWithin y (Icc a b) x - Real.sinh (c * x + m)
  have hy' : ContDiffOn ℝ ∞ (derivWithin y (Icc a b)) (Icc a b) :=
    hy.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty
  have hg_d : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x := fun x hx ↦
    ((hy x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.sub
      (hY_d1 x).hasDerivWithinAt
  have hg'_d : ∀ x ∈ Icc a b, HasDerivWithinAt g' (c ^ 2 * g x) (Icc a b) x := fun x hx ↦ by
    have hdd := (hfi x hx).2; norm_num at hdd
    refine (((hy' x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.sub
      (hY'_d1 x).hasDerivWithinAt).congr_deriv ?_
    rw [hdd]; dsimp only [g, Y]; field_simp [hc.ne']
  have hexp_zero : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ x ∈ Icc a b, g' x + (s * c) * g x = 0 := by
    intro s hs x hx
    let P : ℝ → ℝ := fun t ↦ Real.exp (-(s * c) * t) * (g' t + (s * c) * g t)
    have hP_hd : ∀ t ∈ Icc a b, HasDerivWithinAt P 0 (Icc a b) t := fun t ht ↦ by
      have hin_s : HasDerivWithinAt (fun u ↦ -(s * c) * u) (-(s * c)) (Icc a b) t := by
        simpa using (hasDerivWithinAt_id t (Icc a b)).const_mul (-(s * c))
      have he := ((Real.hasDerivAt_exp _).comp_hasDerivWithinAt t hin_s).congr_deriv (mul_comm _ _)
      change HasDerivWithinAt (fun u ↦ Real.exp (-(s * c) * u)) _ (Icc a b) t at he
      have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      refine (he.mul ((hg'_d t ht).add ((hg_d t ht).const_mul (s * c)))).congr_deriv ?_
      dsimp only [Pi.add_apply]; linear_combination -Real.exp (-(s * c) * t) * c ^ 2 * g t * hs2
    have hPa : P a = 0 := by
      dsimp only [P, g, g', Y]
      rw [hcosh_a, hsinh_a, sub_self, sub_self, mul_zero, add_zero, mul_zero]
    have hPx : P x = 0 := (is_const_on_Icc_of_derivWithin_eq_zero P
      (fun t ht ↦ (hP_hd t ht).differentiableWithinAt)
      (fun t ht ↦ (hP_hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht)) hx ha).trans hPa
    exact (mul_eq_zero.mp hPx).resolve_left (Real.exp_ne_zero _)
  refine ⟨c, hc, m, fun x hx ↦ ?_⟩
  have h1 := hexp_zero 1 (Or.inl rfl) x hx
  have h2 := hexp_zero (-1) (Or.inr rfl) x hx
  have hgx : g x = 0 := by
    have : (2 * c) * g x = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have hg'x : g' x = 0 := by linarith
  exact ⟨sub_eq_zero.mp hgx, sub_eq_zero.mp hg'x⟩

private theorem catenary_explicit_derivs {c m v d₁ d₂ d₃ : ℝ} (hc : 0 < c) :
    let Y : ℝ → ℝ := fun x ↦ (1 / c) * Real.cosh (c * x + m)
    let W : ℝ → ℝ := fun x ↦ (v / c) * Real.cosh (c * x + m) + c * d₁ * x -
      d₁ * Real.tanh (c * x + m) + d₂ * sech (c * x + m) + d₃
    let Z : ℝ → ℝ := fun x ↦ -v * x + d₁ * sech (c * x + m) + d₂ * Real.tanh (c * x + m)
    let Z' : ℝ → ℝ := fun x ↦
      -v - c * d₁ * sech (c * x + m) * Real.tanh (c * x + m) + c * d₂ * sech (c * x + m) ^ 2
    let Z'' : ℝ → ℝ := fun x ↦
      -c ^ 2 * d₁ * sech (c * x + m) * (sech (c * x + m) ^ 2 - Real.tanh (c * x + m) ^ 2) -
        2 * c ^ 2 * d₂ * sech (c * x + m) ^ 2 * Real.tanh (c * x + m)
    ContDiff ℝ ∞ Y ∧ ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ Z ∧
      (∀ x, HasDerivAt Y (Real.sinh (c * x + m)) x) ∧
      (∀ x, HasDerivAt (fun t ↦ Real.sinh (c * t + m)) (c * Real.cosh (c * x + m)) x) ∧
      (∀ x, HasDerivAt Z (Z' x) x) ∧
      (∀ x, HasDerivAt Z' (Z'' x) x) ∧
      (∀ x, HasDerivAt W (-Real.sinh (c * x + m) * Z' x) x) := by
  intro Y W Z Z' Z''
  have hθ_sm : ContDiff ℝ ∞ (fun x ↦ c * x + m) := (contDiff_const.mul contDiff_id).add
    contDiff_const
  have hY_sm : ContDiff ℝ ∞ Y := contDiff_const.mul (Real.contDiff_cosh.comp hθ_sm)
  have hW_sm : ContDiff ℝ ∞ W :=
    ((((contDiff_const.mul (Real.contDiff_cosh.comp hθ_sm)).add
      (contDiff_const.mul contDiff_id)).sub
      (contDiff_const.mul (contDiff_tanh.comp hθ_sm))).add
      (contDiff_const.mul (contDiff_sech.comp hθ_sm))).add contDiff_const
  have hZ_sm : ContDiff ℝ ∞ Z :=
    ((contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_sech.comp hθ_sm))).add
      (contDiff_const.mul (contDiff_tanh.comp hθ_sm))
  have hin : ∀ x, HasDerivAt (fun t ↦ c * t + m) c x := fun x ↦ by
    simpa using ((hasDerivAt_id x).const_mul c).add_const m
  have hsech_d : ∀ x, HasDerivAt (fun t ↦ sech (c * t + m))
      (-c * sech (c * x + m) * Real.tanh (c * x + m)) x := fun x ↦ by
    have h := (hasDerivAt_sech (c * x + m)).comp x (hin x)
    change HasDerivAt (fun t ↦ sech (c * t + m)) _ x at h
    exact h.congr_deriv (by ring)
  have htanh_d : ∀ x, HasDerivAt (fun t ↦ Real.tanh (c * t + m))
      (c * sech (c * x + m) ^ 2) x := fun x ↦ by
    have h := (hasDerivAt_tanh (c * x + m)).comp x (hin x)
    change HasDerivAt (fun t ↦ Real.tanh (c * t + m)) _ x at h
    exact h.congr_deriv (by ring)
  have hY_d : ∀ x, HasDerivAt Y (Real.sinh (c * x + m)) x := fun x ↦
    (((Real.hasDerivAt_cosh (c * x + m)).comp x (hin x)).const_mul (1 / c)).congr_deriv
      (by field_simp [hc.ne'])
  have hY'_d : ∀ x, HasDerivAt (fun t ↦ Real.sinh (c * t + m))
      (c * Real.cosh (c * x + m)) x := fun x ↦ by
    have h := (Real.hasDerivAt_sinh (c * x + m)).comp x (hin x)
    change HasDerivAt (fun t ↦ Real.sinh (c * t + m)) _ x at h
    exact h.congr_deriv (mul_comm _ _)
  have hZ_d : ∀ x, HasDerivAt Z (Z' x) x := fun x ↦ by
    have hv : HasDerivAt (fun t ↦ -v * t) (-v) x := by simpa using (hasDerivAt_id x).const_mul (-v)
    exact ((hv.add ((hsech_d x).const_mul d₁)).add ((htanh_d x).const_mul d₂)).congr_deriv
      (by dsimp only [Z']; ring)
  have hZ'_d : ∀ x, HasDerivAt Z' (Z'' x) x := fun x ↦ by
    have hp1 := ((hsech_d x).mul (htanh_d x)).const_mul (-c * d₁)
    have hp2 := ((hsech_d x).pow 2).const_mul (c * d₂)
    have hsum := ((hasDerivAt_const x (-v)).add hp1).add hp2
    have hZ'_eq : Z' = fun t ↦ -v + (-c * d₁) * (sech (c * t + m) * Real.tanh (c * t + m)) +
        (c * d₂) * sech (c * t + m) ^ 2 := funext fun t ↦ by dsimp only [Z']; ring
    rw [hZ'_eq]
    exact hsum.congr_deriv (by dsimp only [Z'']; ring)
  have hW_d : ∀ x, HasDerivAt W (-Real.sinh (c * x + m) * Z' x) x := fun x ↦ by
    have h1 := ((Real.hasDerivAt_cosh (c * x + m)).comp x (hin x)).const_mul (v / c)
    have h2 : HasDerivAt (fun t ↦ c * d₁ * t) (c * d₁) x := by
      simpa using (hasDerivAt_id x).const_mul (c * d₁)
    have htot := ((((h1.add h2).sub ((htanh_d x).const_mul d₁)).add
      ((hsech_d x).const_mul d₂)).add_const d₃)
    refine htot.congr_deriv ?_
    have hid := sech_sq_add_tanh_sq (c * x + m)
    have hts : Real.sinh (c * x + m) * sech (c * x + m) = Real.tanh (c * x + m) := by
      rw [sech_def, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
    have hv_term : v / c * (Real.sinh (c * x + m) * c) = v * Real.sinh (c * x + m) := by
      field_simp [hc.ne']
    rw [hv_term]; dsimp only [Z']
    linear_combination -c * d₁ * hid -
      c * (d₁ * Real.tanh (c * x + m) - d₂ * sech (c * x + m)) * hts
  exact ⟨hY_sm, hW_sm, hZ_sm, hY_d, hY'_d, hZ_d, hZ'_d, hW_d⟩

end AlphaOneHelpers

/-- Explicit ODE classification of dual catenaries ($\alpha = 1$) on $[a, b]$: an admissible dual
graph curve $\gamma(x) = (x, y(x)) + \varepsilon (w(x), z(x))$ in the upper half-plane $y > 0$
satisfies the coupled catenary ODE system on $[a, b]$ if and only if $y, w, z$ belong to the
five-parameter hyperbolic family with $c > 0$ and $m, d_1, d_2, d_3 \in \mathbb{R}$. -/
theorem catenary_ode_dualGraphCurve_iff {a b : ℝ} (hab : a < b) (v : ℝ) (y w z : ℝ → ℝ) :
    (IsAdmissibleCurveOn a b (dualGraphCurve y w z) ∧
      (∀ x ∈ Set.Icc a b, 0 < y x) ∧
      (∀ x ∈ Set.Icc a b,
        derivWithin (derivWithin y (Set.Icc a b)) (Set.Icc a b) x /
          (1 + derivWithin y (Set.Icc a b) x ^ 2) = 1 / y x) ∧
      (∀ x ∈ Set.Icc a b,
        derivWithin (derivWithin z (Set.Icc a b)) (Set.Icc a b) x +
          1 * (derivWithin y (Set.Icc a b) x / y x) *
            (derivWithin z (Set.Icc a b) x + v) +
          1 * ((z x + v * x) / y x ^ 2) = 0)) ↔
      ∃ c > 0, ∃ m d₁ d₂ d₃ : ℝ, ∀ x ∈ Set.Icc a b,
        y x = (1 / c) * Real.cosh (c * x + m) ∧
        w x = (v / c) * Real.cosh (c * x + m) + c * d₁ * x -
          d₁ * Real.tanh (c * x + m) + d₂ * sech (c * x + m) + d₃ ∧
        z x = -v * x + d₁ * sech (c * x + m) + d₂ * Real.tanh (c * x + m) := by
  constructor
  · rintro ⟨hγ, hpos, hy_ode, hz_ode⟩
    obtain ⟨hy, hw, hz, hort⟩ := (isAdmissibleCurveOn_dualGraphCurve_iff hab).mp hγ
    obtain ⟨c, hc, m, hy_sol⟩ := eq_cosh_of_catenary_ode hab hy hpos hy_ode
    have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    let u : ℝ → ℝ := fun x ↦ z x + v * x
    let u' : ℝ → ℝ := fun x ↦ derivWithin z (Icc a b) x + v
    let u'' : ℝ → ℝ := derivWithin (derivWithin z (Icc a b)) (Icc a b)
    have hz' : ContDiffOn ℝ ∞ (derivWithin z (Icc a b)) (Icc a b) :=
      hz.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty
    have hu_d : ∀ x ∈ Icc a b, HasDerivWithinAt u (u' x) (Icc a b) x := fun x hx ↦
      ((hz x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.add
        (by simpa using (hasDerivWithinAt_id x (Icc a b)).const_mul v)
    have hu'_d : ∀ x ∈ Icc a b, HasDerivWithinAt u' (u'' x) (Icc a b) x := fun x hx ↦
      (((hz' x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.add
        (hasDerivWithinAt_const x (Icc a b) v)).congr_deriv (add_zero _)
    have hu_ode : ∀ x ∈ Icc a b,
        u'' x + c * Real.tanh (c * x + m) * u' x + c ^ 2 * sech (c * x + m) ^ 2 * u x = 0 := by
      intro x hx
      have hzx := hz_ode x hx
      obtain ⟨hyx, hy'x⟩ := hy_sol x hx
      have hy_div : derivWithin y (Icc a b) x / y x = c * Real.tanh (c * x + m) := by
        rw [hyx, hy'x, Real.tanh_eq_sinh_div_cosh]
        field_simp [hc.ne', (Real.cosh_pos (c * x + m)).ne']
      have hy_sq : 1 / y x ^ 2 = c ^ 2 * sech (c * x + m) ^ 2 := by
        rw [hyx, sech_def]; field_simp [hc.ne', (Real.cosh_pos (c * x + m)).ne']
      dsimp only [u, u', u'']
      rw [hy_div, one_mul, one_mul, div_eq_mul_inv (z x + v * x), ← one_div, hy_sq] at hzx
      linear_combination hzx
    let D₁ : ℝ → ℝ := fun x ↦ sech (c * x + m) * u x - c⁻¹ * Real.sinh (c * x + m) * u' x
    let D₂ : ℝ → ℝ := fun x ↦ c⁻¹ * u' x + Real.tanh (c * x + m) * u x
    have hin : ∀ x, HasDerivWithinAt (fun t ↦ c * t + m) c (Icc a b) x := fun x ↦ by
      simpa using ((hasDerivWithinAt_id x (Icc a b)).const_mul c).add_const m
    have hD₁_hd : ∀ x ∈ Icc a b, HasDerivWithinAt D₁ 0 (Icc a b) x := fun x hx ↦ by
      have hsech : HasDerivWithinAt (fun t ↦ sech (c * t + m))
          (-c * sech (c * x + m) * Real.tanh (c * x + m)) (Icc a b) x := by
        have h := (hasDerivAt_sech (c * x + m)).comp_hasDerivWithinAt x (hin x)
        change HasDerivWithinAt (fun t ↦ sech (c * t + m)) _ (Icc a b) x at h
        exact h.congr_deriv (by ring)
      have hsinh : HasDerivWithinAt (fun t ↦ c⁻¹ * Real.sinh (c * t + m))
          (Real.cosh (c * x + m)) (Icc a b) x := by
        have h := (Real.hasDerivAt_sinh (c * x + m)).comp_hasDerivWithinAt x (hin x)
        change HasDerivWithinAt (fun t ↦ Real.sinh (c * t + m)) _ (Icc a b) x at h
        exact (h.const_mul c⁻¹).congr_deriv (by field_simp [hc.ne'])
      refine ((hsech.mul (hu_d x hx)).sub (hsinh.mul (hu'_d x hx))).congr_deriv ?_
      have hcoh : Real.cosh (c * x + m) ≠ 0 := (Real.cosh_pos (c * x + m)).ne'
      have hid := Real.cosh_sq_sub_sinh_sq (c * x + m)
      have hrel : sech (c * x + m) - Real.cosh (c * x + m) =
          -Real.sinh (c * x + m) * Real.tanh (c * x + m) := by
        rw [sech_def, Real.tanh_eq_sinh_div_cosh]; field_simp [hcoh]; linarith
      have hsc0 : c⁻¹ * Real.sinh (c * x + m) * (c * Real.tanh (c * x + m)) =
          Real.sinh (c * x + m) * Real.tanh (c * x + m) := by field_simp [hc.ne']
      have hsc : c⁻¹ * Real.sinh (c * x + m) * (c ^ 2 * sech (c * x + m) ^ 2) =
          c * sech (c * x + m) * Real.tanh (c * x + m) := by
        rw [sech_def, Real.tanh_eq_sinh_div_cosh]; field_simp [hc.ne', hcoh]
      linear_combination -c⁻¹ * Real.sinh (c * x + m) * (hu_ode x hx) +
        u' x * (hrel + hsc0) + u x * hsc
    have hD₂_hd : ∀ x ∈ Icc a b, HasDerivWithinAt D₂ 0 (Icc a b) x := fun x hx ↦ by
      have htanh : HasDerivWithinAt (fun t ↦ Real.tanh (c * t + m))
          (c * sech (c * x + m) ^ 2) (Icc a b) x := by
        have h := (hasDerivAt_tanh (c * x + m)).comp_hasDerivWithinAt x (hin x)
        change HasDerivWithinAt (fun t ↦ Real.tanh (c * t + m)) _ (Icc a b) x at h
        exact h.congr_deriv (by ring)
      refine (((hu'_d x hx).const_mul c⁻¹).add (htanh.mul (hu_d x hx))).congr_deriv ?_
      have hsc : c⁻¹ * (c * Real.tanh (c * x + m)) = Real.tanh (c * x + m) :=
        inv_mul_cancel_left₀ hc.ne' _
      have hsc2 : c⁻¹ * (c ^ 2 * sech (c * x + m) ^ 2) = c * sech (c * x + m) ^ 2 := by
        field_simp [hc.ne']
      linear_combination c⁻¹ * (hu_ode x hx) - u' x * hsc - u x * hsc2
    let d₁ := D₁ a; let d₂ := D₂ a
    have hd₁_eq : ∀ x ∈ Icc a b, D₁ x = d₁ := fun x hx ↦
      is_const_on_Icc_of_derivWithin_eq_zero D₁
        (fun t ht ↦ (hD₁_hd t ht).differentiableWithinAt)
        (fun t ht ↦ (hD₁_hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht)) hx ha
    have hd₂_eq : ∀ x ∈ Icc a b, D₂ x = d₂ := fun x hx ↦
      is_const_on_Icc_of_derivWithin_eq_zero D₂
        (fun t ht ↦ (hD₂_hd t ht).differentiableWithinAt)
        (fun t ht ↦ (hD₂_hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht)) hx ha
    have hz_sol : ∀ x ∈ Icc a b,
        z x = -v * x + d₁ * sech (c * x + m) + d₂ * Real.tanh (c * x + m) := by
      intro x hx
      have hu_eq : u x = D₁ x * sech (c * x + m) + D₂ x * Real.tanh (c * x + m) := by
        have hid := sech_sq_add_tanh_sq (c * x + m)
        have hts : Real.sinh (c * x + m) * sech (c * x + m) = Real.tanh (c * x + m) := by
          rw [sech_def, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
        dsimp only [D₁, D₂]
        linear_combination -u x * hid + c⁻¹ * u' x * hts
      rw [← hd₁_eq x hx, ← hd₂_eq x hx]
      dsimp only [u] at hu_eq; linarith
    obtain ⟨_, hW₀_sm, _, _, _, hZ₀_d, _, hW₀_d⟩ :=
      catenary_explicit_derivs (m := m) (v := v) (d₁ := d₁) (d₂ := d₂) (d₃ := 0) hc
    let W₀ : ℝ → ℝ := fun x ↦ (v / c) * Real.cosh (c * x + m) + c * d₁ * x -
      d₁ * Real.tanh (c * x + m) + d₂ * sech (c * x + m) + 0
    have hw_d_eq : ∀ x ∈ Icc a b, derivWithin w (Icc a b) x = derivWithin W₀ (Icc a b) x := by
      intro x hx
      have hz'_eq : derivWithin z (Icc a b) x =
          -v - c * d₁ * sech (c * x + m) * Real.tanh (c * x + m) +
            c * d₂ * sech (c * x + m) ^ 2 :=
        derivWithin_of_eqOn_hasDerivAt hab hz_sol (fun t _ ↦ hZ₀_d t) hx
      have hW₀'_eq : derivWithin W₀ (Icc a b) x =
          -Real.sinh (c * x + m) * derivWithin z (Icc a b) x := by
        rw [hz'_eq]
        exact (hW₀_d x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)
      have hort_x := hort x hx
      rw [(hy_sol x hx).2] at hort_x
      linarith
    obtain ⟨d₃, hw_sol⟩ := exists_const_add_of_derivWithin_eq hab hw hW₀_sm.contDiffOn hw_d_eq
    refine ⟨c, hc, m, d₁, d₂, d₃, fun x hx ↦ ⟨(hy_sol x hx).1, ?_, hz_sol x hx⟩⟩
    linarith [hw_sol x hx]
  · rintro ⟨c, hc, m, d₁, d₂, d₃, hsol⟩
    obtain ⟨hY_sm, hW_sm, hZ_sm, hY_d, hY'_d, hZ_d, hZ'_d, hW_d⟩ :=
      catenary_explicit_derivs (m := m) (v := v) (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) hc
    have hy_eq : EqOn y (fun x ↦ (1 / c) * Real.cosh (c * x + m)) (Icc a b) :=
      fun x hx ↦ (hsol x hx).1
    have hw_eq : EqOn w (fun x ↦ (v / c) * Real.cosh (c * x + m) + c * d₁ * x -
        d₁ * Real.tanh (c * x + m) + d₂ * sech (c * x + m) + d₃) (Icc a b) :=
      fun x hx ↦ (hsol x hx).2.1
    have hz_eq : EqOn z (fun x ↦ -v * x + d₁ * sech (c * x + m) + d₂ * Real.tanh (c * x + m))
        (Icc a b) := fun x hx ↦ (hsol x hx).2.2
    have hy_d1 : ∀ x ∈ Icc a b, derivWithin y (Icc a b) x = Real.sinh (c * x + m) :=
      fun x hx ↦ derivWithin_of_eqOn_hasDerivAt hab hy_eq (fun t _ ↦ hY_d t) hx
    have hy_d2 : ∀ x ∈ Icc a b,
        derivWithin (derivWithin y (Icc a b)) (Icc a b) x = c * Real.cosh (c * x + m) :=
      fun x hx ↦ derivWithin_of_eqOn_hasDerivAt hab hy_d1 (fun t _ ↦ hY'_d t) hx
    have hz_d1 : ∀ x ∈ Icc a b, derivWithin z (Icc a b) x =
        -v - c * d₁ * sech (c * x + m) * Real.tanh (c * x + m) +
          c * d₂ * sech (c * x + m) ^ 2 :=
      fun x hx ↦ derivWithin_of_eqOn_hasDerivAt hab hz_eq (fun t _ ↦ hZ_d t) hx
    have hz_d2 : ∀ x ∈ Icc a b, derivWithin (derivWithin z (Icc a b)) (Icc a b) x =
        -c ^ 2 * d₁ * sech (c * x + m) * (sech (c * x + m) ^ 2 - Real.tanh (c * x + m) ^ 2) -
          2 * c ^ 2 * d₂ * sech (c * x + m) ^ 2 * Real.tanh (c * x + m) :=
      fun x hx ↦ derivWithin_of_eqOn_hasDerivAt hab hz_d1 (fun t _ ↦ hZ'_d t) hx
    have hw_d1 : ∀ x ∈ Icc a b, derivWithin w (Icc a b) x =
        -Real.sinh (c * x + m) * derivWithin z (Icc a b) x := fun x hx ↦ by
      rw [hz_d1 x hx]
      exact derivWithin_of_eqOn_hasDerivAt hab hw_eq (fun t _ ↦ hW_d t) hx
    refine ⟨(isAdmissibleCurveOn_dualGraphCurve_iff hab).mpr
        ⟨hY_sm.contDiffOn.congr hy_eq, hW_sm.contDiffOn.congr hw_eq,
          hZ_sm.contDiffOn.congr hz_eq, fun x hx ↦ by rw [hw_d1 x hx, hy_d1 x hx]; ring⟩,
      fun x hx ↦ by rw [hy_eq hx]; exact mul_pos (one_div_pos.mpr hc) (Real.cosh_pos _),
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hy_eq hx, hy_d1 x hx, hy_d2 x hx]
      have hid := Real.cosh_sq_sub_sinh_sq (c * x + m)
      have hcoh : Real.cosh (c * x + m) ≠ 0 := (Real.cosh_pos _).ne'
      have h1 : 1 + Real.sinh (c * x + m) ^ 2 = Real.cosh (c * x + m) ^ 2 := by linarith
      rw [h1]; field_simp [hc.ne', hcoh]
    · rw [hy_eq hx, hy_d1 x hx, hz_eq hx, hz_d1 x hx, hz_d2 x hx]
      have hcoh : Real.cosh (c * x + m) ≠ 0 := (Real.cosh_pos _).ne'
      simp only [sech_def, Real.tanh_eq_sinh_div_cosh]
      field_simp [hc.ne', hcoh]; ring

/-! ### 4. Circular-Arc Dual $(-1)$-Catenaries ($\alpha = -1$) and Maximal Domain -/

/-- The maximal positivity domain $\{x \in \mathbb{R} : \sqrt{R^2 - (x - m)^2} > 0\}$ of the
circular-arc profile with $R > 0$ and center $m \in \mathbb{R}$ is $\{x \in \mathbb{R} :
|x - m| < R\}$. -/
theorem maximalDomain_negOneCatenary {R : ℝ} (hR : 0 < R) (m : ℝ) :
    {x : ℝ | 0 < √(R ^ 2 - (x - m) ^ 2)} = {x : ℝ | |x - m| < R} := by
  ext x
  simp only [Set.mem_ofPred_eq, Real.sqrt_pos, sub_pos]
  rw [sq_lt_sq, abs_of_pos hR]

section AlphaNegOneHelpers

private theorem eq_semicircle_of_negOneCatenary_ode {a b : ℝ} (hab : a < b) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ ∞ y (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < y x)
    (hy_ode : ∀ x ∈ Icc a b,
      derivWithin (derivWithin y (Icc a b)) (Icc a b) x /
        (1 + derivWithin y (Icc a b) x ^ 2) = (-1) / y x) :
    ∃ R > 0, ∃ m : ℝ, ∀ x ∈ Icc a b,
      |x - m| < R ∧
        y x = √(R ^ 2 - (x - m) ^ 2) ∧
        y x * derivWithin y (Icc a b) x = -(x - m) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hy' : ContDiffOn ℝ ∞ (derivWithin y (Icc a b)) (Icc a b) :=
    hy.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty
  have hrel : ∀ x ∈ Icc a b,
      1 + derivWithin y (Icc a b) x ^ 2 +
        y x * derivWithin (derivWithin y (Icc a b)) (Icc a b) x = 0 := by
    intro x hx
    have h := hy_ode x hx
    have hden : 1 + derivWithin y (Icc a b) x ^ 2 ≠ 0 := by positivity
    have hyx : y x ≠ 0 := (hpos x hx).ne'
    field_simp [hden, hyx] at h
    linarith
  let M : ℝ → ℝ := fun x ↦ x + y x * derivWithin y (Icc a b) x
  have hM_hd : ∀ x ∈ Icc a b, HasDerivWithinAt M 0 (Icc a b) x := fun x hx ↦ by
    have hd := (hasDerivWithinAt_id x (Icc a b)).add
      (((hy x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.mul
        ((hy' x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt)
    exact hd.congr_deriv (by linear_combination hrel x hx)
  let m := M a
  have hm_eq : ∀ x ∈ Icc a b, y x * derivWithin y (Icc a b) x = -(x - m) := fun x hx ↦ by
    have hconst := is_const_on_Icc_of_derivWithin_eq_zero M
      (fun t ht ↦ (hM_hd t ht).differentiableWithinAt)
      (fun t ht ↦ (hM_hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht)) hx ha
    dsimp only [M] at hconst; linarith
  let K : ℝ → ℝ := fun x ↦ y x ^ 2 + (x - m) ^ 2
  have hK_hd : ∀ x ∈ Icc a b, HasDerivWithinAt K 0 (Icc a b) x := fun x hx ↦ by
    have hd1 := (((hy x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt).pow 2
    have hd2 := (((hasDerivWithinAt_id x (Icc a b)).sub_const m)).pow 2
    exact (hd1.add hd2).congr_deriv (by dsimp only [id]; linear_combination 2 * hm_eq x hx)
  let R := √(K a)
  have hKa_pos : 0 < K a := by
    have hya : 0 < y a := hpos a ha
    dsimp only [K]; positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hKa_pos
  have hR_sq : R ^ 2 = K a := Real.sq_sqrt hKa_pos.le
  refine ⟨R, hR_pos, m, fun x hx ↦ ?_⟩
  have hKx : y x ^ 2 + (x - m) ^ 2 = R ^ 2 := by
    rw [hR_sq]
    exact is_const_on_Icc_of_derivWithin_eq_zero K
      (fun t ht ↦ (hK_hd t ht).differentiableWithinAt)
      (fun t ht ↦ (hK_hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht)) hx ha
  have hyx_pos : 0 < y x := hpos x hx
  have hsq_lt : (x - m) ^ 2 < R ^ 2 := by nlinarith [sq_pos_of_pos hyx_pos]
  have habs : |x - m| < R := by
    have := sq_lt_sq.mp hsq_lt
    rwa [abs_of_pos hR_pos] at this
  have hy_sqrt : y x = √(R ^ 2 - (x - m) ^ 2) := by
    have h1 : R ^ 2 - (x - m) ^ 2 = y x ^ 2 := by linarith
    rw [h1, Real.sqrt_sq hyx_pos.le]
  exact ⟨habs, hy_sqrt, hm_eq x hx⟩

private theorem negOneCatenary_explicit_derivs {a b R m v d₁ d₂ d₃ : ℝ} (hR : 0 < R)
    (hdom : ∀ x ∈ Icc a b, |x - m| < R) :
    let Y : ℝ → ℝ := fun x ↦ √(R ^ 2 - (x - m) ^ 2)
    let S : ℝ → ℝ := fun x ↦ Real.arcsin ((x - m) / R)
    let W : ℝ → ℝ := fun x ↦ (v - d₁) * Y x + d₂ * (x - m) - d₂ * Y x * S x + d₃
    let Z : ℝ → ℝ := fun x ↦ -v * x + d₁ * (x - m) + d₂ * (Y x + (x - m) * S x)
    let Y' : ℝ → ℝ := fun x ↦ -(x - m) / Y x
    let Y'' : ℝ → ℝ := fun x ↦ -R ^ 2 / Y x ^ 3
    let Z' : ℝ → ℝ := fun x ↦ -v + d₁ + d₂ * S x
    ContDiffOn ℝ ∞ Y (Icc a b) ∧ ContDiffOn ℝ ∞ W (Icc a b) ∧ ContDiffOn ℝ ∞ Z (Icc a b) ∧
      (∀ x ∈ Icc a b, 0 < Y x) ∧
      (∀ x ∈ Icc a b, HasDerivAt Y (Y' x) x) ∧
      (∀ x ∈ Icc a b, HasDerivAt Y' (Y'' x) x) ∧
      (∀ x ∈ Icc a b, HasDerivAt Z (Z' x) x) ∧
      (∀ x ∈ Icc a b, HasDerivAt Z' (d₂ / Y x) x) ∧
      (∀ x ∈ Icc a b, HasDerivAt W (-Y' x * Z' x) x) := by
  intro Y S W Z Y' Y'' Z'
  have hrad_pos : ∀ x, |x - m| < R → 0 < R ^ 2 - (x - m) ^ 2 := fun x hx ↦ by
    have hsq : (x - m) ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hR])
    linarith
  have hY_pos : ∀ x ∈ Icc a b, 0 < Y x := fun x hx ↦ Real.sqrt_pos.mpr (hrad_pos x (hdom x hx))
  have hrad_sm : ContDiffOn ℝ ∞ (fun x ↦ R ^ 2 - (x - m) ^ 2) (Icc a b) :=
    contDiffOn_const.sub ((contDiffOn_id.sub contDiffOn_const).pow 2)
  have hY_sm : ContDiffOn ℝ ∞ Y (Icc a b) := by
    have heq : Y = fun x ↦ (R ^ 2 - (x - m) ^ 2) ^ (1 / 2 : ℝ) :=
      funext fun x ↦ Real.sqrt_eq_rpow _
    rw [heq]
    intro x hx
    change ContDiffWithinAt ℝ ∞ ((fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) ∘
      fun t ↦ R ^ 2 - (t - m) ^ 2) (Icc a b) x
    exact (Real.contDiffAt_rpow_const_of_ne
      (hrad_pos x (hdom x hx)).ne').comp_contDiffWithinAt x (hrad_sm x hx)
  have hS_sm : ContDiffOn ℝ ∞ S (Icc a b) := contDiffOn_arcsin_div hR hdom
  have hxm_sm : ContDiffOn ℝ ∞ (fun x ↦ x - m) (Icc a b) := contDiffOn_id.sub contDiffOn_const
  have hW_sm : ContDiffOn ℝ ∞ W (Icc a b) :=
    (((contDiffOn_const.mul hY_sm).add (contDiffOn_const.mul hxm_sm)).sub
      ((contDiffOn_const.mul hY_sm).mul hS_sm)).add contDiffOn_const
  have hZ_sm : ContDiffOn ℝ ∞ Z (Icc a b) :=
    ((contDiffOn_const.mul contDiffOn_id).add (contDiffOn_const.mul hxm_sm)).add
      (contDiffOn_const.mul (hY_sm.add (hxm_sm.mul hS_sm)))
  have hY_d : ∀ x ∈ Icc a b, HasDerivAt Y (Y' x) x := fun x hx ↦ by
    have hpos := hrad_pos x (hdom x hx)
    have hrad_d : HasDerivAt (fun t ↦ R ^ 2 - (t - m) ^ 2) (-2 * (x - m)) x := by
      have h1 : HasDerivAt (fun t ↦ (t - m) ^ 2) (2 * (x - m)) x := by
        have h0 := ((hasDerivAt_id x).sub_const m).pow 2
        exact h0.congr_deriv (by dsimp only [id]; ring)
      exact ((hasDerivAt_const x (R ^ 2)).sub h1).congr_deriv (by ring)
    refine (HasDerivAt.sqrt hrad_d hpos.ne').congr_deriv ?_
    dsimp only [Y', Y]
    have hne : √(R ^ 2 - (x - m) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]
  have hY'_d : ∀ x ∈ Icc a b, HasDerivAt Y' (Y'' x) x := fun x hx ↦ by
    have hpos := hrad_pos x (hdom x hx)
    have hYx_ne : Y x ≠ 0 := (hY_pos x hx).ne'
    have hnum_d : HasDerivAt (fun t ↦ -(t - m)) (-1) x :=
      ((hasDerivAt_id x).sub_const m).neg
    refine (hnum_d.div (hY_d x hx) hYx_ne).congr_deriv ?_
    have hsq : Y x ^ 2 = R ^ 2 - (x - m) ^ 2 := Real.sq_sqrt hpos.le
    dsimp only [Y', Y'']
    field_simp [hYx_ne]
    linear_combination -hsq
  have hS_d : ∀ x ∈ Icc a b, HasDerivAt S (1 / Y x) x := fun x hx ↦
    hasDerivAt_arcsin_div hR (hdom x hx)
  have hZ_d : ∀ x ∈ Icc a b, HasDerivAt Z (Z' x) x := fun x hx ↦ by
    have hYx_ne : Y x ≠ 0 := (hY_pos x hx).ne'
    have hv : HasDerivAt (fun t ↦ -v * t) (-v) x := by simpa using (hasDerivAt_id x).const_mul (-v)
    have h1 : HasDerivAt (fun t ↦ d₁ * (t - m)) d₁ x := by
      simpa using ((hasDerivAt_id x).sub_const m).const_mul d₁
    have hxm : HasDerivAt (fun t ↦ t - m) 1 x := by simpa using (hasDerivAt_id x).sub_const m
    have hu2 := ((hY_d x hx).add (hxm.mul (hS_d x hx))).const_mul d₂
    refine ((hv.add h1).add hu2).congr_deriv ?_
    dsimp only [Y', Z']
    field_simp [hYx_ne]; ring
  have hZ'_d : ∀ x ∈ Icc a b, HasDerivAt Z' (d₂ / Y x) x := fun x hx ↦ by
    have hd := (hasDerivAt_const x (-v + d₁)).add ((hS_d x hx).const_mul d₂)
    exact hd.congr_deriv (by ring)
  have hW_d : ∀ x ∈ Icc a b, HasDerivAt W (-Y' x * Z' x) x := fun x hx ↦ by
    have hYx_ne : Y x ≠ 0 := (hY_pos x hx).ne'
    have h1 := (hY_d x hx).const_mul (v - d₁)
    have h2 : HasDerivAt (fun t ↦ d₂ * (t - m)) d₂ x := by
      simpa using ((hasDerivAt_id x).sub_const m).const_mul d₂
    have h3 : HasDerivAt (fun t ↦ d₂ * Y t * S t)
        (d₂ * Y' x * S x + d₂ * Y x * (1 / Y x)) x :=
      ((hY_d x hx).const_mul d₂).mul (hS_d x hx)
    have htot := (((h1.add h2).sub h3).add_const d₃)
    refine htot.congr_deriv ?_
    dsimp only [Z']; field_simp [hYx_ne]; ring
  exact ⟨hY_sm, hW_sm, hZ_sm, hY_pos, hY_d, hY'_d, hZ_d, hZ'_d, hW_d⟩

end AlphaNegOneHelpers

/-- Explicit ODE classification of dual $(-1)$-catenaries on $[a, b]$: an admissible dual graph
curve $\gamma(x) = (x, y(x)) + \varepsilon (w(x), z(x))$ in the upper half-plane $y > 0$ satisfies
the coupled $(-1)$-catenary ODE system on $[a, b]$ if and only if $y, w, z$ belong to the
circular-arc / $\arcsin$ family with $R > 0$, $m, d_1, d_2, d_3 \in \mathbb{R}$, and $|x - m| < R$
on $[a, b]$. -/
theorem negOneCatenary_ode_dualGraphCurve_iff {a b : ℝ} (hab : a < b) (v : ℝ) (y w z : ℝ → ℝ) :
    (IsAdmissibleCurveOn a b (dualGraphCurve y w z) ∧
      (∀ x ∈ Set.Icc a b, 0 < y x) ∧
      (∀ x ∈ Set.Icc a b,
        derivWithin (derivWithin y (Set.Icc a b)) (Set.Icc a b) x /
          (1 + derivWithin y (Set.Icc a b) x ^ 2) = (-1) / y x) ∧
      (∀ x ∈ Set.Icc a b,
        derivWithin (derivWithin z (Set.Icc a b)) (Set.Icc a b) x +
          (-1) * (derivWithin y (Set.Icc a b) x / y x) *
            (derivWithin z (Set.Icc a b) x + v) +
          (-1) * ((z x + v * x) / y x ^ 2) = 0)) ↔
      ∃ R > 0, ∃ m d₁ d₂ d₃ : ℝ, ∀ x ∈ Set.Icc a b,
        |x - m| < R ∧
        y x = √(R ^ 2 - (x - m) ^ 2) ∧
        w x = (v - d₁) * y x + d₂ * (x - m) -
          d₂ * y x * Real.arcsin ((x - m) / R) + d₃ ∧
        z x = -v * x + d₁ * (x - m) +
          d₂ * (y x + (x - m) * Real.arcsin ((x - m) / R)) := by
  constructor
  · rintro ⟨hγ, hpos, hy_ode, hz_ode⟩
    obtain ⟨hy, hw, hz, hort⟩ := (isAdmissibleCurveOn_dualGraphCurve_iff hab).mp hγ
    obtain ⟨R, hR, m, hy_sol⟩ := eq_semicircle_of_negOneCatenary_ode hab hy hpos hy_ode
    have hdom : ∀ x ∈ Icc a b, |x - m| < R := fun x hx ↦ (hy_sol x hx).1
    have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    let u : ℝ → ℝ := fun x ↦ z x + v * x
    let u' : ℝ → ℝ := fun x ↦ derivWithin z (Icc a b) x + v
    let u'' : ℝ → ℝ := derivWithin (derivWithin z (Icc a b)) (Icc a b)
    have hz' : ContDiffOn ℝ ∞ (derivWithin z (Icc a b)) (Icc a b) :=
      hz.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty
    have hu_d : ∀ x ∈ Icc a b, HasDerivWithinAt u (u' x) (Icc a b) x := fun x hx ↦
      ((hz x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.add
        (by simpa using (hasDerivWithinAt_id x (Icc a b)).const_mul v)
    have hu'_d : ∀ x ∈ Icc a b, HasDerivWithinAt u' (u'' x) (Icc a b) x := fun x hx ↦
      (((hz' x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.add
        (hasDerivWithinAt_const x (Icc a b) v)).congr_deriv (add_zero _)
    have hu_ode : ∀ x ∈ Icc a b,
        y x ^ 2 * u'' x - y x * derivWithin y (Icc a b) x * u' x - u x = 0 := by
      intro x hx
      have h := hz_ode x hx
      have hyx : y x ≠ 0 := (hpos x hx).ne'
      dsimp only [u, u', u'']
      field_simp [hyx] at h
      linarith
    let S : ℝ → ℝ := fun x ↦ Real.arcsin ((x - m) / R)
    let U₂ : ℝ → ℝ := fun x ↦ y x + (x - m) * S x
    have hS_d : ∀ x ∈ Icc a b, HasDerivWithinAt S (1 / y x) (Icc a b) x := fun x hx ↦ by
      rw [(hy_sol x hx).2.1]
      exact (hasDerivAt_arcsin_div hR (hdom x hx)).hasDerivWithinAt
    have hU₂_d : ∀ x ∈ Icc a b, HasDerivWithinAt U₂ (S x) (Icc a b) x := fun x hx ↦ by
      have hy_d := ((hy x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt
      have hxm_d : HasDerivWithinAt (fun t ↦ t - m) 1 (Icc a b) x := by
        simpa using (hasDerivWithinAt_id x (Icc a b)).sub_const m
      refine (hy_d.add (hxm_d.mul (hS_d x hx))).congr_deriv ?_
      have hyx : y x ≠ 0 := (hpos x hx).ne'
      have hm_x := (hy_sol x hx).2.2
      field_simp [hyx]; linear_combination hm_x
    let D₁ : ℝ → ℝ := fun x ↦ (u' x * U₂ x - u x * S x) / y x
    let D₂ : ℝ → ℝ := fun x ↦ (u x - (x - m) * u' x) / y x
    have hD₁_hd : ∀ x ∈ Icc a b, HasDerivWithinAt D₁ 0 (Icc a b) x := fun x hx ↦ by
      have hyx : y x ≠ 0 := (hpos x hx).ne'
      have hy_d := ((hy x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt
      have hnum : HasDerivWithinAt (fun t ↦ u' t * U₂ t - u t * S t)
          (u'' x * U₂ x + u' x * S x - (u' x * S x + u x * (1 / y x))) (Icc a b) x :=
        ((hu'_d x hx).mul (hU₂_d x hx)).sub ((hu_d x hx).mul (hS_d x hx))
      refine (hnum.div hy_d hyx).congr_deriv ?_
      have hU₂_eq : U₂ x = y x * (1 - derivWithin y (Icc a b) x * S x) := by
        dsimp only [U₂]; linear_combination S x * (hy_sol x hx).2.2
      rw [hU₂_eq]
      field_simp [hyx]
      linear_combination (1 - derivWithin y (Icc a b) x * S x) * (hu_ode x hx)
    have hD₂_hd : ∀ x ∈ Icc a b, HasDerivWithinAt D₂ 0 (Icc a b) x := fun x hx ↦ by
      have hyx : y x ≠ 0 := (hpos x hx).ne'
      have hy_d := ((hy x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt
      have hxm_d : HasDerivWithinAt (fun t ↦ t - m) 1 (Icc a b) x := by
        simpa using (hasDerivWithinAt_id x (Icc a b)).sub_const m
      have hnum : HasDerivWithinAt (fun t ↦ u t - (t - m) * u' t)
          (u' x - (1 * u' x + (x - m) * u'' x)) (Icc a b) x :=
        (hu_d x hx).sub (hxm_d.mul (hu'_d x hx))
      refine (hnum.div hy_d hyx).congr_deriv ?_
      have hxm_eq : x - m = -(y x * derivWithin y (Icc a b) x) := by
        linarith [(hy_sol x hx).2.2]
      rw [hxm_eq]
      field_simp [hyx]
      linear_combination derivWithin y (Icc a b) x * (hu_ode x hx)
    let d₁ := D₁ a; let d₂ := D₂ a
    have hd₁_eq : ∀ x ∈ Icc a b, D₁ x = d₁ := fun x hx ↦
      is_const_on_Icc_of_derivWithin_eq_zero D₁
        (fun t ht ↦ (hD₁_hd t ht).differentiableWithinAt)
        (fun t ht ↦ (hD₁_hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht)) hx ha
    have hd₂_eq : ∀ x ∈ Icc a b, D₂ x = d₂ := fun x hx ↦
      is_const_on_Icc_of_derivWithin_eq_zero D₂
        (fun t ht ↦ (hD₂_hd t ht).differentiableWithinAt)
        (fun t ht ↦ (hD₂_hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht)) hx ha
    have hz_sol : ∀ x ∈ Icc a b,
        z x = -v * x + d₁ * (x - m) + d₂ * (y x + (x - m) * Real.arcsin ((x - m) / R)) := by
      intro x hx
      have hyx : y x ≠ 0 := (hpos x hx).ne'
      have hu_eq : u x = D₁ x * (x - m) + D₂ x * U₂ x := by
        dsimp only [D₁, D₂, U₂, S]; field_simp [hyx]; ring
      rw [← hd₁_eq x hx, ← hd₂_eq x hx]
      dsimp only [u, U₂, S] at hu_eq; linarith
    obtain ⟨_, hW₀_sm, _, _, hY₀_d, _, hZ₀_d, _, hW₀_d⟩ :=
      negOneCatenary_explicit_derivs (m := m) (v := v) (d₁ := d₁) (d₂ := d₂) (d₃ := 0) hR hdom
    let Y₀ : ℝ → ℝ := fun x ↦ √(R ^ 2 - (x - m) ^ 2)
    let W₀ : ℝ → ℝ := fun x ↦ (v - d₁) * Y₀ x + d₂ * (x - m) -
      d₂ * Y₀ x * Real.arcsin ((x - m) / R) + 0
    have hz₀_eq : EqOn z
        (fun x ↦ -v * x + d₁ * (x - m) + d₂ * (Y₀ x + (x - m) * Real.arcsin ((x - m) / R)))
        (Icc a b) := fun x hx ↦ by dsimp only [Y₀]; rw [hz_sol x hx, (hy_sol x hx).2.1]
    have hw_d_eq : ∀ x ∈ Icc a b, derivWithin w (Icc a b) x = derivWithin W₀ (Icc a b) x := by
      intro x hx
      have hy'_eq : derivWithin y (Icc a b) x = -(x - m) / Y₀ x :=
        derivWithin_of_eqOn_hasDerivAt hab (fun t ht ↦ (hy_sol t ht).2.1) hY₀_d hx
      have hz'_eq : derivWithin z (Icc a b) x =
          -v + d₁ + d₂ * Real.arcsin ((x - m) / R) :=
        derivWithin_of_eqOn_hasDerivAt hab hz₀_eq hZ₀_d hx
      have hW₀'_eq : derivWithin W₀ (Icc a b) x =
          -derivWithin y (Icc a b) x * derivWithin z (Icc a b) x := by
        rw [hy'_eq, hz'_eq]
        exact (hW₀_d x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)
      linarith [hort x hx, hW₀'_eq]
    obtain ⟨d₃, hw_sol⟩ := exists_const_add_of_derivWithin_eq hab hw hW₀_sm hw_d_eq
    refine ⟨R, hR, m, d₁, d₂, d₃, fun x hx ↦ ⟨hdom x hx, (hy_sol x hx).2.1, ?_, hz_sol x hx⟩⟩
    have hwx := hw_sol x hx; dsimp only [W₀, Y₀] at hwx; rw [← (hy_sol x hx).2.1] at hwx; linarith
  · rintro ⟨R, hR, m, d₁, d₂, d₃, hsol⟩
    have hdom : ∀ x ∈ Icc a b, |x - m| < R := fun x hx ↦ (hsol x hx).1
    obtain ⟨hY_sm, hW_sm, hZ_sm, hY_pos, hY_d, hY'_d, hZ_d, hZ'_d, hW_d⟩ :=
      negOneCatenary_explicit_derivs (m := m) (v := v) (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) hR hdom
    let Y : ℝ → ℝ := fun x ↦ √(R ^ 2 - (x - m) ^ 2)
    have hy_eq : EqOn y Y (Icc a b) := fun x hx ↦ (hsol x hx).2.1
    have hw_eq : EqOn w (fun x ↦ (v - d₁) * Y x + d₂ * (x - m) -
        d₂ * Y x * Real.arcsin ((x - m) / R) + d₃) (Icc a b) := fun x hx ↦ by
      rw [(hsol x hx).2.2.1, hy_eq hx]
    have hz_eq : EqOn z (fun x ↦ -v * x + d₁ * (x - m) +
        d₂ * (Y x + (x - m) * Real.arcsin ((x - m) / R))) (Icc a b) := fun x hx ↦ by
      rw [(hsol x hx).2.2.2, hy_eq hx]
    have hy_d1 : ∀ x ∈ Icc a b, derivWithin y (Icc a b) x = -(x - m) / Y x :=
      fun x hx ↦ derivWithin_of_eqOn_hasDerivAt hab hy_eq hY_d hx
    have hy_d2 : ∀ x ∈ Icc a b,
        derivWithin (derivWithin y (Icc a b)) (Icc a b) x = -R ^ 2 / Y x ^ 3 :=
      fun x hx ↦ derivWithin_of_eqOn_hasDerivAt hab hy_d1 hY'_d hx
    have hz_d1 : ∀ x ∈ Icc a b, derivWithin z (Icc a b) x =
        -v + d₁ + d₂ * Real.arcsin ((x - m) / R) :=
      fun x hx ↦ derivWithin_of_eqOn_hasDerivAt hab hz_eq hZ_d hx
    have hz_d2 : ∀ x ∈ Icc a b,
        derivWithin (derivWithin z (Icc a b)) (Icc a b) x = d₂ / Y x :=
      fun x hx ↦ derivWithin_of_eqOn_hasDerivAt hab hz_d1 hZ'_d hx
    have hw_d1 : ∀ x ∈ Icc a b, derivWithin w (Icc a b) x =
        -derivWithin y (Icc a b) x * derivWithin z (Icc a b) x := fun x hx ↦ by
      rw [hy_d1 x hx, hz_d1 x hx]; exact derivWithin_of_eqOn_hasDerivAt hab hw_eq hW_d hx
    refine ⟨(isAdmissibleCurveOn_dualGraphCurve_iff hab).mpr
        ⟨hY_sm.congr hy_eq, hW_sm.congr hw_eq, hZ_sm.congr hz_eq,
          fun x hx ↦ by rw [hw_d1 x hx]; ring⟩,
      fun x hx ↦ by rw [hy_eq hx]; exact hY_pos x hx, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hy_eq hx, hy_d1 x hx, hy_d2 x hx]
      have hYx_pos : 0 < Y x := hY_pos x hx
      have hYx_ne : Y x ≠ 0 := hYx_pos.ne'
      have hsq : Y x ^ 2 = R ^ 2 - (x - m) ^ 2 := Real.sq_sqrt (Real.sqrt_pos.mp hYx_pos).le
      have h1 : 1 + (-(x - m) / Y x) ^ 2 = R ^ 2 / Y x ^ 2 := by
        field_simp [hYx_ne]; linear_combination hsq
      rw [h1]; field_simp [hYx_ne, hR.ne']
    · rw [hy_eq hx, hy_d1 x hx, hz_eq hx, hz_d1 x hx, hz_d2 x hx]
      field_simp [(hY_pos x hx).ne']; ring

/-! ### 5. Reversed Catenaries and Purely Real Dual Curvature -/

/-- The reversed catenary $\gamma(x) = (x, y(x)) + \varepsilon v (y(x), -x) \in \mathbb{D}^2$
associated to a planar graph curve $\psi(x) = (x, y(x))$ and $v \in \mathbb{R}$. -/
def reversedCatenary (v : ℝ) (y : ℝ → ℝ) (x : ℝ) : DualPlane :=
  dualGraphCurve y (fun t ↦ v * y t) (fun t ↦ -v * t) x

theorem reversedCatenary_def (v : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    reversedCatenary v y x = dualGraphCurve y (fun t ↦ v * y t) (fun t ↦ -v * t) x := by rfl

@[simp, grind =] theorem realPart_reversedCatenary (v : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    realPart (reversedCatenary v y x) = vec2 x (y x) := by simp [reversedCatenary_def]

@[simp, grind =] theorem dualPart_reversedCatenary (v : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    dualPart (reversedCatenary v y x) = vec2 (v * y x) (-v * x) := by simp [reversedCatenary_def]

/-- For any smooth graph function $y : [a, b] \to \mathbb{R}$ and any $v \in \mathbb{R}$, the
reversed curve `reversedCatenary v y` is admissible on $[a, b]$. -/
theorem isAdmissibleCurveOn_reversedCatenary {a b : ℝ} (hab : a < b) (v : ℝ) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ ∞ y (Set.Icc a b)) :
    IsAdmissibleCurveOn a b (reversedCatenary v y) := by
  change IsAdmissibleCurveOn a b (dualGraphCurve y (fun t ↦ v * y t) (fun t ↦ -v * t))
  rw [isAdmissibleCurveOn_dualGraphCurve_iff hab]
  refine ⟨hy, contDiffOn_const.mul hy, contDiffOn_const.mul contDiffOn_id, fun x hx ↦ ?_⟩
  have hdw : derivWithin (fun t ↦ v * y t) (Icc a b) x = v * derivWithin y (Icc a b) x :=
    (((hy x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.const_mul v).derivWithin
      (uniqueDiffOn_Icc hab x hx)
  have hdz : derivWithin (fun t ↦ -v * t) (Icc a b) x = -v := by
    simpa using ((hasDerivWithinAt_id x (Icc a b)).const_mul (-v)).derivWithin
      (uniqueDiffOn_Icc hab x hx)
  rw [hdw, hdz]; ring

/-- The dual curvature of `reversedCatenary v y` on $[a, b]$ coincides with the Euclidean signed
curvature of its planar real part $\psi(x) = (x, y(x))$. -/
theorem dualCurvature_reversedCatenary {a b : ℝ} (hab : a < b) (v : ℝ) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ ∞ y (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    dualCurvature a b (reversedCatenary v y) x =
      TrivSqZeroExt.inl (realSignedCurvature a b (fun t ↦ vec2 t (y t)) x) := by
  have hadm := isAdmissibleCurveOn_reversedCatenary hab v hy
  have hcurv := dualCurvature_dualGraphCurve_eq_realSignedCurvature hab hadm hx
  change dualCurvature a b (dualGraphCurve y (fun t ↦ v * y t) (fun t ↦ -v * t)) x = _
  obtain ⟨_, _, hdz2⟩ := contDiffOn_and_derivWithin_of_affine (k := -v) (m := 0) hab
    (f := fun t ↦ -v * t) fun t _ ↦ by ring
  rw [hcurv, hdz2 x hx, zero_div]; ext <;> simp

/-- In particular, the dual part of the dual curvature of `reversedCatenary v y` vanishes
identically on $[a, b]$. -/
theorem snd_dualCurvature_reversedCatenary {a b : ℝ} (hab : a < b) (v : ℝ) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ ∞ y (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    (dualCurvature a b (reversedCatenary v y) x).snd = 0 := by
  rw [dualCurvature_reversedCatenary hab v hy hx, TrivSqZeroExt.snd_inl]

/-- For every $\alpha \in \mathbb{R}$ and $v \in \mathbb{R}$, if $\psi(x) = (x, y(x))$ is a
Euclidean $\alpha$-catenary on $[a, b]$ in direction $(0, 1)$, then the reversed catenary
$\gamma(x) = (x, y(x)) + \varepsilon v (y(x), -x)$ is a dual $\alpha$-catenary on $[a, b]$ in
direction $\mathbf{u} = (0, 1) + \varepsilon (v, 0)$. -/
theorem isDualAlphaCatenaryOn_reversedCatenary {α a b : ℝ} (hab : a < b) (v : ℝ) {y : ℝ → ℝ}
    (hψ : IsRealAlphaCatenaryOn (vec2 0 1) α a b (fun x ↦ vec2 x (y x))) :
    IsDualAlphaCatenaryOn (canonicalUnitDualVec v) α a b (reversedCatenary v y) := by
  obtain ⟨hψ_reg, hψ_pos, _⟩ := (isRealAlphaCatenaryOn_iff _ _ _ _ _).mp hψ
  have hy : ContDiffOn ℝ ∞ y (Icc a b) := (contDiffOn_vec2_iff.mp hψ_reg.contDiffOn).2
  have hadm := isAdmissibleCurveOn_reversedCatenary hab v hy
  have hpos : ∀ t ∈ Icc a b,
      realPart (reversedCatenary v y t) ∈ openHalfPlane (realPart (canonicalUnitDualVec v)) :=
    fun t ht ↦ by simpa using hψ_pos t ht
  have hκψ := (isRealAlphaCatenaryOn_iff_curvature hab (by simp : ‖vec2 0 1‖ = 1)
    hψ_reg hψ_pos).mp hψ
  refine isDualAlphaCatenaryOn_of_curvature_eq hab (isUnitDualVec_canonicalUnitDualVec v)
    hadm hpos fun x hx ↦ ?_
  rw [dualCurvature_reversedCatenary hab v hy hx, hκψ x hx]
  have hdz : derivWithin (fun t ↦ -v * t) (Icc a b) x = -v :=
    (contDiffOn_and_derivWithin_of_affine (k := -v) (m := 0) hab
      (f := fun t ↦ -v * t) fun t _ ↦ by ring).2.1 x hx
  have hNγ : dualUnitNormal a b (reversedCatenary v y) x =
      mkDualVec (realUnitNormal a b (fun t ↦ vec2 t (y t)) x) 0 -
        (DualNumber.eps * TrivSqZeroExt.inl (-v)) •
          mkDualVec (realUnitTangent a b (fun t ↦ vec2 t (y t)) x) 0 := by
    have h := dualUnitNormal_dualGraphCurve hab hadm hx; rwa [hdz] at h
  have hNu : dualInner (dualUnitNormal a b (reversedCatenary v y) x) (canonicalUnitDualVec v) =
      TrivSqZeroExt.inl ⟪realUnitNormal a b (fun t ↦ vec2 t (y t)) x, vec2 0 1⟫_ℝ := by
    rw [hNγ]; ext
    · simp
    · simp [realUnitNormal_vec2_graph hab hy hx, realUnitTangent_vec2_graph hab hy hx,
        real_inner_smul_left]; ring
  have hγu : dualInner (reversedCatenary v y x) (canonicalUnitDualVec v) =
      TrivSqZeroExt.inl ⟪vec2 x (y x), vec2 0 1⟫_ℝ := by
    ext; · simp
    · simp [inner_vec2]; ring
  rw [hNu, hγu]; ext
  · simp [div_eq_mul_inv]
  · simp [TrivSqZeroExt.snd_inv]

end Papers.arxiv_2603_02107
