module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Cai, César Herrera, "Efficient
   Shallow Ritz Method: 1D Semi-Linear Diffusion-Reaction and Allen-Cahn Equations",
   arXiv:2610.17553, https://arxiv.org/abs/2610.17553. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17553.HessianCoercivity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Minimizer Stationarity, Non-Vacuity Witness, and Counterexample for Unsymmetric First-Cell Step

Formalization of three companion results for the Section 3.4 Hessian coercivity theory of
`arXiv:2610.17553v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Minimizer-to-stationarity bridge and direct minimizer convergence**:
  every interior-knot shallow Ritz minimizer (`isShallowRitzMinimizer`) satisfies first-order
  stationarity `∇_c F(c^*, b^*) = 0` and `∇_b F(c^*, b^*) = 0`
  (`isStationaryParams_of_isShallowRitzMinimizer`), yielding positive definiteness of `hessianFull`
  and local geometric block Newton convergence directly for shallow Ritz minimizers under the
  adjacent-minimum step condition `min(h_{i-1}^*, h_i^*)`
  (`bnGaussSeidel_local_convergence_of_isShallowRitzMinimizer`).
* **Non-degenerate multi-neuron witness (`n = 2`)**:
  concrete `n = 2` semi-linear diffusion-reaction instance with cubic reaction `r₁ = 1`, linear
  reaction `r₂ = 1`, diffusion `a = 1`, interior knots `b^* = (1/3, 2/3)`, and nonzero output
  weights `c_1^* = c_2^* = 1` jointly satisfying all hypotheses of the repaired diagonal-dominance
  theorem (`diag_dominance_nonvacuous_witness`).
* **Counterexample under `\tilde{h}_1^* = h_1^*` (`minAdjacentStep`)**:
  in Section 3.2 (`main.tex`, lines 589–593), `\tilde{h}_1` is defined as `h_1` rather than
  `min(h_0, h_1)`. When `h_0^* ≪ h_1^*`, substituting `\tilde{h}_1^* = h_1^*` into the
  diagonal-dominance inequality of Section 3.4 (`main.tex`, line 884) fails to
  ensure positive definiteness of `∇²_θ F(θ^*)`, even when `θ^*` is a strict global minimizer of
  the shallow Ritz problem. We construct an explicit smooth polynomial source
  `f ∈ C([0, 1])` for `n = 1`, `b_1^* = 1/10`, `c^* = (-57/91, 67/91)` at which `u_n(·; θ^*)`
  globally minimizes `ritzFunctional` over `shallowReLUDirichletSet 1 0`, satisfies
  `isStationaryParams` and the `minAdjacentStep` inequality (`5311/819 > 50/9`), yet has singular
  Hessian (`exists_minimizer_not_hessianFull_posDef_of_minAdjacentStep` and
  `not_hessianFull_posDef_of_minAdjacentStep_diag_dominance`).

## Source correspondence

`main.tex` (Section 3.2, lines 589–594; Section 3.4, lines 882–887).

## Formalization Notes

Documents and formally verifies the `\tilde{h}_1^* = h_1^*` vs. `min(h_0^*, h_1^*)` discrepancy in
`\label{thmDR}` (`README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Matrix

namespace Papers.arxiv_2610_17553

local instance instIsFiniteMeasureIooUnitCnt :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by simp)
private abbrev μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma iInt_eq (g : ℝ → ℝ) : ∫ x in (0 : ℝ)..1, g x = ∫ x, g x ∂μ₀ := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma iInt_congr_ae {g h : ℝ → ℝ} (hgh : g =ᵐ[μ₀] h) :
    ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1, h x := by
  rw [iInt_eq, iInt_eq]; exact integral_congr_ae hgh

private lemma ae_ne_pt (c : ℝ) : ∀ᵐ x ∂μ₀, x ≠ c :=
  ae_iff.mpr (by
    rw [show {x : ℝ | ¬ x ≠ c} = {c} by ext; simp,
      μ₀, Measure.restrict_apply (MeasurableSet.singleton _)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton _))

private lemma contOn_memLp_top {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    MemLp g ⊤ μ₀ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.norm
  exact MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc |>.mono_measure
    (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)) C <|
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦
      hC ⟨_, Set.Ioo_subset_Icc_self hx, rfl⟩

private lemma mono_sub_Icc {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) (p q : ℝ)
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) : IntervalIntegrable g volume p q :=
  hg.mono_set (by
    rw [Set.uIcc_of_le hpq, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc hp0 hq1)

private lemma mkKnot_c0 {n : ℕ} (b : Fin n → ℝ) :
    mkKnotVec b (0 : Fin (n + 1)).castSucc = 0 := by
  rw [Fin.castSucc_zero, mkKnotVec_zero]

private lemma mkKnot_int {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    mkKnotVec b i.succ.castSucc = b i := by
  rw [← Fin.succ_castSucc, mkKnotVec_interior]

private lemma mkKnot_end {n : ℕ} (b : Fin n → ℝ) :
    mkKnotVec b (Fin.last n).succ = 1 := by
  rw [Fin.succ_last, mkKnotVec_last]

private lemma isStrictSubdiv_of_strictMono {n : ℕ} {b : Fin n → ℝ}
    (hb01 : ∀ i : Fin n, 0 < b i ∧ b i < 1) (hmono : StrictMono b) :
    Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1 := by
  rw [Order.isStrictIntervalSubdivision_iff]
  refine ⟨fun p q hpq ↦ ?_, mkKnotVec_zero b, mkKnotVec_last b⟩
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ p
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ q
    · exact absurd hpq (lt_irrefl _)
    · obtain ⟨m, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
      · rw [mkKnotVec_zero, mkKnotVec_interior]; exact (hb01 m).1
      · rw [mkKnotVec_zero, Fin.succ_last, mkKnotVec_last]; exact zero_lt_one
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ q
    · exact absurd hpq (Fin.not_lt_zero _)
    · obtain ⟨m, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
      · obtain ⟨k, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
        · rw [mkKnotVec_interior, mkKnotVec_interior]
          apply hmono
          rw [Fin.lt_def, Fin.val_succ, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc] at hpq
          omega
        · rw [Fin.lt_def, Fin.val_succ, Fin.val_succ, Fin.val_last, Fin.val_castSucc] at hpq
          omega
      · obtain ⟨k, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
        · rw [Fin.succ_last, mkKnotVec_last, mkKnotVec_interior]; exact (hb01 k).2
        · exact absurd hpq (lt_irrefl _)

private lemma stiffMatFull_const_one {n : ℕ} {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) (i j : Fin (n + 1)) :
    stiffMatFull (fun _ ↦ 1) b i j =
      1 - max (mkKnotVec b i.castSucc) (mkKnotVec b j.castSucc) := by
  let pi := mkKnotVec b i.castSucc
  let pj := mkKnotVec b j.castSucc
  let pm := max pi pj
  have hpi : pi ∈ Set.Icc (0 : ℝ) 1 := mkKnotVec_mem_Icc hb i.castSucc
  have hpj : pj ∈ Set.Icc (0 : ℝ) 1 := mkKnotVec_mem_Icc hb j.castSucc
  have hpm : pm ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hpi.1 (le_max_left _ _), max_le hpi.2 hpj.2⟩
  rw [stiffMatFull_apply]
  have hae : (fun x ↦ (1 : ℝ) * heavisideFull b i x * heavisideFull b j x) =ᵐ[μ₀]
      Set.indicator (Set.Ioo pm 1) (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_ne_pt pi, ae_ne_pt pj] with
      x hx hnei hnej
    rw [heavisideFull_apply, heavisideFull_apply]
    change (1 : ℝ) * heaviside (x - pi) * heaviside (x - pj) = _
    by_cases hlt : pm < x
    · have hi_lt : pi < x := lt_of_le_of_lt (le_max_left _ _) hlt
      have hj_lt : pj < x := lt_of_le_of_lt (le_max_right _ _) hlt
      rw [heaviside_of_pos (sub_pos.mpr hi_lt), heaviside_of_pos (sub_pos.mpr hj_lt),
        Set.indicator_of_mem (show x ∈ Set.Ioo pm 1 from ⟨hlt, hx.2⟩)]
      ring
    · have hxle : x ≤ max pi pj := not_lt.mp hlt
      rw [Set.indicator_of_notMem (show x ∉ Set.Ioo pm 1 from fun h ↦ hlt h.1)]
      rcases max_choice pi pj with hmax | hmax
      · rw [hmax] at hxle
        have hxi : x < pi := lt_of_le_of_ne hxle hnei
        rw [heaviside_of_neg (sub_neg.mpr hxi)]; ring
      · rw [hmax] at hxle
        have hxj : x < pj := lt_of_le_of_ne hxle hnej
        rw [heaviside_of_neg (sub_neg.mpr hxj)]; ring
  rw [iInt_congr_ae hae, iInt_eq, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hpm.1 le_rfl)]
  simp [pm, pi, pj, sub_nonneg.mpr hpm.2]

/-! ### 1. Minimizer Stationarity and Direct Theorem 3.2 for Shallow Ritz Minimizers -/

/-- Every interior-knot shallow Ritz minimizer (`isShallowRitzMinimizer`) with continuous PDE data
`a, r₁, r₂, f` on `[0, 1]` satisfies the first-order stationarity system `∇_c F(c^*, b^*) = 0` and
`∇_b F(c^*, b^*) = 0` (`isStationaryParams`). -/
theorem isStationaryParams_of_isShallowRitzMinimizer {n : ℕ} {a r₁ r₂ f : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc (0 : ℝ) 1))
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1))
    (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (α β : ℝ) {cStar : Fin (n + 1) → ℝ} {bStar : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec bStar) 0 1)
    (hmin : isShallowRitzMinimizer n a r₁ r₂ f α β (paramReLU α cStar bStar)) :
    isStationaryParams a r₁ r₂ f α β cStar bStar := by
  rw [isStationaryParams_iff]
  rw [isShallowRitzMinimizer_iff] at hmin
  have ha_mem := contOn_memLp_top ha
  have hr₁_mem := contOn_memLp_top hr₁
  have hr₂_mem := contOn_memLp_top hr₂
  have hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume :=
    (contOn_memLp_top hf).integrable le_top
  constructor
  · ext i
    rw [Pi.zero_apply]
    have hloc : IsLocalMin
        (fun t : ℝ ↦ ritzParamObj a r₁ r₂ f α β (Function.update cStar i t) bStar)
        (cStar i) := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      change ritzParamObj a r₁ r₂ f α β (Function.update cStar i (cStar i)) bStar ≤
        ritzParamObj a r₁ r₂ f α β (Function.update cStar i t) bStar
      rw [Function.update_eq_self, ritzParamObj_def, ritzParamObj_def]
      exact hmin.2 _ (mem_shallowReLUDirichletSet_iff.mpr
        ⟨bStar, Function.update cStar i t, hb, rfl⟩)
    exact hloc.hasDerivAt_eq_zero
      (hasDerivAt_ritzParamObj_coordC ha_mem hr₁_mem hr₂_mem hf_int α β cStar hb i)
  · have hlocB : IsLocalMin (fun b' : Fin n → ℝ ↦ ritzParamObj a r₁ r₂ f α β cStar b') bStar := by
      filter_upwards [(isOpen_strictInteriorKnots n).mem_nhds hb] with b' hb'
      change ritzParamObj a r₁ r₂ f α β cStar bStar ≤ ritzParamObj a r₁ r₂ f α β cStar b'
      rw [ritzParamObj_def, ritzParamObj_def]
      exact hmin.2 _ (mem_shallowReLUDirichletSet_iff.mpr ⟨b', cStar, hb', rfl⟩)
    have hfderiv0 := hlocB.hasFDerivAt_eq_zero
      (hasFDerivAt_ritzParamObj_b ha hr₁ hr₂ hf α β cStar hb)
    ext j
    have hj := ContinuousLinearMap.ext_iff.mp hfderiv0 (Pi.single j (1 : ℝ))
    simp only [zero_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul] at hj
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)] at hj
    simpa using hj

/-- Positive definiteness of the full Hessian `∇²_θ F(θ^*)` and local geometric convergence of the
block Newton Gauss–Seidel iteration at a shallow Ritz minimizer `θ^* = (c^*, b^*)`
(`isShallowRitzMinimizer`) with strict interior breakpoints, nonzero output weights `c_i^* ≠ 0`,
and adjacent-minimum diagonal dominance
`g_i^* / c_i^* + r_0^* min(h_{i-1}^*, h_i^*) / 24 >`
`a(b_i^*)^2 / (2 μ₀) * (1 / h_{i-1}^* + 1 / h_i^*)`. -/
theorem bnGaussSeidel_local_convergence_of_isShallowRitzMinimizer {n : ℕ} (a a' r₁ r₂ f : ℝ → ℝ)
    (ha : ContinuousOn a (Set.Icc (0 : ℝ) 1)) (ha' : ContinuousOn a' (Set.Icc (0 : ℝ) 1))
    (hda : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt a (a' x) x)
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1)) (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {μ₀ r₀ : ℝ} (hμ₀ : 0 < μ₀) (hr₀ : 0 ≤ r₀)
    (ha_lb : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), μ₀ ≤ a x)
    (α β : ℝ) {cStar : Fin (n + 1) → ℝ} {bStar : Fin n → ℝ}
    (hr_lb : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      r₀ ≤ hessianWeight r₁ r₂ α cStar bStar x)
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec bStar) 0 1)
    (hmin : isShallowRitzMinimizer n a r₁ r₂ f α β (paramReLU α cStar bStar))
    (hc : ∀ i : Fin n, cStar i.succ ≠ 0)
    (hcond : ∀ i : Fin n,
      a (bStar i) ^ 2 / (2 * μ₀) *
          (1 / cellStepFull bStar i.castSucc + 1 / cellStepFull bStar i.succ) <
        diagSensitivity a' r₁ r₂ f α cStar bStar i / cStar i.succ +
          r₀ * min (cellStepFull bStar i.castSucc) (cellStepFull bStar i.succ) / 24) :
    (hessianFull a a' r₁ r₂ f α β cStar bStar).PosDef ∧
      ∃ δ q : ℝ, 0 < δ ∧ 0 < q ∧ q < 1 ∧
        ∀ (c₀ : Fin (n + 1) → ℝ) (b₀ : Fin n → ℝ),
          hessianEnergyNorm (hessianFull a a' r₁ r₂ f α β cStar bStar)
            (packParams (c₀ - cStar, b₀ - bStar)) < δ →
          (∀ k : ℕ,
            let θk := bnGaussSeidelSeq a a' r₁ r₂ f α β c₀ b₀ k
            let θk1 := bnGaussSeidelSeq a a' r₁ r₂ f α β c₀ b₀ (k + 1)
            isBnGaussSeidelStep a a' r₁ r₂ f α β θk.1 θk1.1 θk.2 θk1.2) ∧
          (∀ k : ℕ,
            let θk := bnGaussSeidelSeq a a' r₁ r₂ f α β c₀ b₀ k
            hessianEnergyNorm (hessianFull a a' r₁ r₂ f α β cStar bStar)
              (packParams (θk.1 - cStar, θk.2 - bStar)) ≤
              q ^ k * hessianEnergyNorm (hessianFull a a' r₁ r₂ f α β cStar bStar)
                (packParams (c₀ - cStar, b₀ - bStar))) := by
  obtain ⟨hgradC0, hgradB0⟩ :=
    isStationaryParams_of_isShallowRitzMinimizer ha hr₁ hr₂ hf α β hb hmin
  exact bnGaussSeidel_local_convergence_of_diag_dominance a a' r₁ r₂ f ha ha' hda hr₁ hr₂ hf
    hμ₀ hr₀ ha_lb α β hr_lb hb hgradC0 hgradB0 hc hcond

/-! ### 2. Polynomial Integration Helper -/

private lemma intervalIntegral_poly6 (p q a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    ∫ x in p..q,
        (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5 + a₆ * x ^ 6) =
      (a₀ * q + a₁ * q ^ 2 / 2 + a₂ * q ^ 3 / 3 + a₃ * q ^ 4 / 4 + a₄ * q ^ 5 / 5 +
        a₅ * q ^ 6 / 6 + a₆ * q ^ 7 / 7) -
      (a₀ * p + a₁ * p ^ 2 / 2 + a₂ * p ^ 3 / 3 + a₃ * p ^ 4 / 4 + a₄ * p ^ 5 / 5 +
        a₅ * p ^ 6 / 6 + a₆ * p ^ 7 / 7) := by
  let F : ℝ → ℝ := fun x ↦
    a₀ * x + a₁ * x ^ 2 / 2 + a₂ * x ^ 3 / 3 + a₃ * x ^ 4 / 4 + a₄ * x ^ 5 / 5 +
      a₅ * x ^ 6 / 6 + a₆ * x ^ 7 / 7
  have hderiv : ∀ x ∈ Set.uIcc p q, HasDerivAt F
      (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5 + a₆ * x ^ 6) x := by
    intro x _
    have hx := hasDerivAt_id x
    have d0 : HasDerivAt (fun t ↦ a₀ * t) (a₀ * 1) x := hx.const_mul a₀
    have d1 : HasDerivAt (fun t ↦ a₁ * t ^ 2 / 2) (a₁ * (2 * x ^ 1 * 1) / 2) x :=
      ((hx.pow 2).const_mul a₁).div_const 2
    have d2 : HasDerivAt (fun t ↦ a₂ * t ^ 3 / 3) (a₂ * (3 * x ^ 2 * 1) / 3) x :=
      ((hx.pow 3).const_mul a₂).div_const 3
    have d3 : HasDerivAt (fun t ↦ a₃ * t ^ 4 / 4) (a₃ * (4 * x ^ 3 * 1) / 4) x :=
      ((hx.pow 4).const_mul a₃).div_const 4
    have d4 : HasDerivAt (fun t ↦ a₄ * t ^ 5 / 5) (a₄ * (5 * x ^ 4 * 1) / 5) x :=
      ((hx.pow 5).const_mul a₄).div_const 5
    have d5 : HasDerivAt (fun t ↦ a₅ * t ^ 6 / 6) (a₅ * (6 * x ^ 5 * 1) / 6) x :=
      ((hx.pow 6).const_mul a₅).div_const 6
    have d6 : HasDerivAt (fun t ↦ a₆ * t ^ 7 / 7) (a₆ * (7 * x ^ 6 * 1) / 7) x :=
      ((hx.pow 7).const_mul a₆).div_const 7
    convert (((((d0.add d1).add d2).add d3).add d4).add d5).add d6 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) p q)]

/-! ### 3. Concrete Non-Degenerate `n = 2` Witness for Repaired Diagonal Dominance -/

private def fWitness2 (x : ℝ) : ℝ :=
  (5111 / 40 : ℝ) + (-350111 / 240 : ℝ) * x + (50473 / 10 : ℝ) * x ^ 2 +
    (-25985 / 4 : ℝ) * x ^ 3 + (15741 / 8 : ℝ) * x ^ 4 + (77553 / 80 : ℝ) * x ^ 5

private def βWitness2 : ℝ := -25693 / 4860

private def bWitness2 : Fin 2 → ℝ := ![1 / 3, 2 / 3]

private def cWitness2 : Fin 3 → ℝ := ![0, 1, 1]

private lemma hb_bWitness2 : Order.IsStrictIntervalSubdivision (mkKnotVec bWitness2) 0 1 := by
  refine isStrictSubdiv_of_strictMono (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, bWitness2, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, bWitness2,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hij ⊢ <;> first | omega | norm_num

private lemma reluExp_witness2_eq (x : ℝ) :
    FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2) x =
      FreeKnotSpline.relu (x - 1 / 3) + FreeKnotSpline.relu (x - 2 / 3) := by
  rw [FreeKnotSpline.reluExpansion_eq_add_sum, Fin.sum_univ_three]
  have hc0 : cWitness2 0 = 0 := rfl
  have hc1 : cWitness2 1 = 1 := rfl
  have hc2 : cWitness2 2 = 1 := rfl
  have hk1 : mkKnotVec bWitness2 (1 : Fin 3).castSucc = 1 / 3 := mkKnot_int bWitness2 0
  have hk2 : mkKnotVec bWitness2 (2 : Fin 3).castSucc = 2 / 3 := mkKnot_int bWitness2 1
  rw [mkCoeffVec_zero, mkCoeffVec_succ, mkCoeffVec_succ, mkCoeffVec_succ, hc0, hc1, hc2,
    hk1, hk2]
  ring

private lemma reluExp_witness2_cell0 {x : ℝ} (hx : x ≤ 1 / 3) :
    FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2) x = 0 := by
  rw [reluExp_witness2_eq, FreeKnotSpline.relu_def, FreeKnotSpline.relu_def,
    max_eq_left (by linarith), max_eq_left (by linarith), add_zero]

private lemma reluExp_witness2_cell1 {x : ℝ} (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 2 / 3) :
    FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2) x = x - 1 / 3 := by
  rw [reluExp_witness2_eq, FreeKnotSpline.relu_def, FreeKnotSpline.relu_def,
    max_eq_right (by linarith), max_eq_left (by linarith), add_zero]

private lemma reluExp_witness2_cell2 {x : ℝ} (hx : 2 / 3 ≤ x) :
    FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2) x = 2 * x - 1 := by
  rw [reluExp_witness2_eq, FreeKnotSpline.relu_def, FreeKnotSpline.relu_def,
    max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

private lemma split_three_thirds {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
    ∫ x in (0 : ℝ)..1, g x =
      (∫ x in (0 : ℝ)..(1 / 3), g x) +
        (∫ x in (1 / 3 : ℝ)..(2 / 3), g x) +
        (∫ x in (2 / 3 : ℝ)..1, g x) := by
  have h02 := mono_sub_Icc hg 0 (2 / 3) le_rfl (by norm_num) (by norm_num)
  have h01 := mono_sub_Icc hg 0 (1 / 3) le_rfl (by norm_num) (by norm_num)
  have h12 := mono_sub_Icc hg (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
  have h23 := mono_sub_Icc hg (2 / 3) 1 (by norm_num) (by norm_num) le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals h02 h23,
    ← intervalIntegral.integral_add_adjacent_intervals h01 h12]

/-- Concrete non-degenerate `n = 2` semi-linear diffusion-reaction witness (`a = 1`, `r₁ = 1`,
`r₂ = 1`, interior knots `b^* = (1/3, 2/3)`, active weights `c_1^* = c_2^* = 1`) satisfying all
standing regularity, coercivity, stationarity, and adjacent-minimum diagonal-dominance hypotheses,
thereby instantiating positive definiteness of `hessianFull` and local geometric convergence of
`bnGaussSeidelSeq`. -/
theorem diag_dominance_nonvacuous_witness :
    ∃ (f : ℝ → ℝ) (β : ℝ) (cStar : Fin 3 → ℝ) (bStar : Fin 2 → ℝ),
      ContinuousOn f (Set.Icc (0 : ℝ) 1) ∧
      Order.IsStrictIntervalSubdivision (mkKnotVec bStar) 0 1 ∧
      isStationaryParams (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) f 0 β cStar bStar ∧
      (∀ i : Fin 2, cStar i.succ ≠ 0) ∧
      (∀ i : Fin 2,
        (1 : ℝ) ^ 2 / (2 * 1) *
            (1 / cellStepFull bStar i.castSucc + 1 / cellStepFull bStar i.succ) <
          diagSensitivity (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) f 0 cStar bStar i /
            cStar i.succ +
          1 * min (cellStepFull bStar i.castSucc) (cellStepFull bStar i.succ) / 24) ∧
      (hessianFull (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) f 0 β cStar bStar).PosDef ∧
      ∃ δ q : ℝ, 0 < δ ∧ 0 < q ∧ q < 1 ∧
        ∀ (c₀ : Fin 3 → ℝ) (b₀ : Fin 2 → ℝ),
          hessianEnergyNorm
            (hessianFull (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) f 0 β cStar bStar)
            (packParams (c₀ - cStar, b₀ - bStar)) < δ →
          (∀ k : ℕ,
            let θk :=
              bnGaussSeidelSeq (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) f 0 β c₀ b₀ k
            let θk1 :=
              bnGaussSeidelSeq (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) f 0 β c₀ b₀ (k + 1)
            isBnGaussSeidelStep (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
              f 0 β θk.1 θk1.1 θk.2 θk1.2) ∧
          (∀ k : ℕ,
            let θk :=
              bnGaussSeidelSeq (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) f 0 β c₀ b₀ k
            hessianEnergyNorm
              (hessianFull (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) f 0 β cStar bStar)
              (packParams (θk.1 - cStar, θk.2 - bStar)) ≤
              q ^ k * hessianEnergyNorm
                (hessianFull (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) f 0 β cStar bStar)
                (packParams (c₀ - cStar, b₀ - bStar))) := by
  have hf_cont : Continuous fWitness2 := by unfold fWitness2; fun_prop
  have hu_cont : Continuous
      (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2)) :=
    FreeKnotSpline.continuous_reluExpansion _ _
  have hk0 : mkKnotVec bWitness2 (0 : Fin 3).castSucc = 0 := mkKnot_c0 bWitness2
  have hk1 : mkKnotVec bWitness2 (1 : Fin 3).castSucc = 1 / 3 := mkKnot_int bWitness2 0
  have hk2 : mkKnotVec bWitness2 (2 : Fin 3).castSucc = 2 / 3 := mkKnot_int bWitness2 1
  have hstiff_vec : stiffMatFull (fun _ ↦ 1) bWitness2 *ᵥ cWitness2 = ![1, 1, 2 / 3] := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hc0 : cWitness2 0 = 0 := rfl
    have hc1 : cWitness2 1 = 1 := rfl
    have hc2 : cWitness2 2 = 1 := rfl
    rw [hc0, hc1, hc2, mul_zero, zero_add, mul_one, mul_one,
      stiffMatFull_const_one hb_bWitness2 i 1, stiffMatFull_const_one hb_bWitness2 i 2]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; rw [hk0, hk1, hk2]; norm_num
    · simp only [Fin.mk_one, Matrix.cons_val_one]; rw [hk1, hk2]; norm_num
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hk1, hk2]; norm_num
  have hgradC : gradC (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      fWitness2 0 βWitness2 cWitness2 bWitness2 = 0 := by
    ext i
    rw [gradC_apply, Pi.zero_apply, hstiff_vec, loadVecFull_apply]
    have hcont_r : Continuous (fun x ↦
        reactionHat (fun _ ↦ 1) (fun _ ↦ 1)
          (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2)) x *
          reluBasisFull bWitness2 i x) := by
      simp_rw [reactionHat_def, reluBasisFull_apply]; fun_prop
    have hcont_f : Continuous (fun x ↦ fWitness2 x * reluBasisFull bWitness2 i x) := by
      simp_rw [reluBasisFull_apply]; fun_prop
    rw [split_three_thirds (hcont_r.intervalIntegrable 0 1),
      split_three_thirds (hcont_f.intervalIntegrable 0 1)]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      have hb0 : boundaryVec bWitness2 0 = 1 := by
        rw [boundaryVec_eq_one_sub (by rw [hk0]; norm_num), hk0]; norm_num
      have r_c0 : ∫ x in (0 : ℝ)..(1 / 3), reactionHat (fun _ ↦ 1) (fun _ ↦ 1)
          (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2)) x *
          reluBasisFull bWitness2 0 x = 0 := by
        refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reactionHat_def, reluExp_witness2_cell0 hx.2]; ring
      have r_c1 : ∫ x in (1 / 3 : ℝ)..(2 / 3), reactionHat (fun _ ↦ 1) (fun _ ↦ 1)
          (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2)) x *
          reluBasisFull bWitness2 0 x =
          ∫ x in (1 / 3 : ℝ)..(2 / 3),
            ((0 : ℝ) + (-10 / 27) * x + (4 / 3) * x ^ 2 + (-1) * x ^ 3 + 1 * x ^ 4 +
              0 * x ^ 5 + 0 * x ^ 6) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reactionHat_def, reluExp_witness2_cell1 hx.1 hx.2, reluBasisFull_apply, hk0, sub_zero,
          FreeKnotSpline.relu_of_nonneg (by linarith [hx.1])]
        ring
      have r_c2 : ∫ x in (2 / 3 : ℝ)..1, reactionHat (fun _ ↦ 1) (fun _ ↦ 1)
          (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2)) x *
          reluBasisFull bWitness2 0 x =
          ∫ x in (2 / 3 : ℝ)..1,
            ((0 : ℝ) + (-2) * x + 8 * x ^ 2 + (-12) * x ^ 3 + 8 * x ^ 4 + 0 * x ^ 5 +
              0 * x ^ 6) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reactionHat_def, reluExp_witness2_cell2 hx.1, reluBasisFull_apply, hk0, sub_zero,
          FreeKnotSpline.relu_of_nonneg (by linarith [hx.1])]
        ring
      have f_all : (∫ x in (0 : ℝ)..(1 / 3), fWitness2 x * reluBasisFull bWitness2 0 x) +
          (∫ x in (1 / 3 : ℝ)..(2 / 3), fWitness2 x * reluBasisFull bWitness2 0 x) +
          (∫ x in (2 / 3 : ℝ)..1, fWitness2 x * reluBasisFull bWitness2 0 x) =
          ∫ x in (0 : ℝ)..1,
            ((0 : ℝ) + (5111 / 40) * x + (-350111 / 240) * x ^ 2 + (50473 / 10) * x ^ 3 +
              (-25985 / 4) * x ^ 4 + (15741 / 8) * x ^ 5 + (77553 / 80) * x ^ 6) := by
        have hf0_cont : Continuous (fun x ↦ fWitness2 x * reluBasisFull bWitness2 0 x) := by
          simp_rw [reluBasisFull_apply]; fun_prop
        rw [← split_three_thirds (hf0_cont.intervalIntegrable 0 1)]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [reluBasisFull_apply, hk0, sub_zero, FreeKnotSpline.relu_of_nonneg hx.1, fWitness2]
        ring
      rw [r_c0, r_c1, r_c2, f_all, hb0, intervalIntegral_poly6, intervalIntegral_poly6,
        intervalIntegral_poly6, βWitness2]
      norm_num
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      have hb1 : boundaryVec bWitness2 1 = 2 / 3 := by
        rw [boundaryVec_eq_one_sub (by rw [hk1]; norm_num), hk1]; norm_num
      have r_c0 : ∫ x in (0 : ℝ)..(1 / 3), reactionHat (fun _ ↦ 1) (fun _ ↦ 1)
          (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2)) x *
          reluBasisFull bWitness2 1 x = 0 := by
        refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reactionHat_def, reluExp_witness2_cell0 hx.2]; ring
      have r_c1 : ∫ x in (1 / 3 : ℝ)..(2 / 3), reactionHat (fun _ ↦ 1) (fun _ ↦ 1)
          (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2)) x *
          reluBasisFull bWitness2 1 x =
          ∫ x in (1 / 3 : ℝ)..(2 / 3),
            ((10 / 81 : ℝ) + (-22 / 27) * x + (5 / 3) * x ^ 2 + (-4 / 3) * x ^ 3 + 1 * x ^ 4 +
              0 * x ^ 5 + 0 * x ^ 6) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reactionHat_def, reluExp_witness2_cell1 hx.1 hx.2, reluBasisFull_apply, hk1,
          FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hx.1)]
        ring
      have r_c2 : ∫ x in (2 / 3 : ℝ)..1, reactionHat (fun _ ↦ 1) (fun _ ↦ 1)
          (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2)) x *
          reluBasisFull bWitness2 1 x =
          ∫ x in (2 / 3 : ℝ)..1,
            ((2 / 3 : ℝ) + (-14 / 3) * x + 12 * x ^ 2 + (-44 / 3) * x ^ 3 + 8 * x ^ 4 +
              0 * x ^ 5 + 0 * x ^ 6) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reactionHat_def, reluExp_witness2_cell2 hx.1, reluBasisFull_apply, hk1,
          FreeKnotSpline.relu_of_nonneg (by linarith [hx.1])]
        ring
      have f_c0 : ∫ x in (0 : ℝ)..(1 / 3), fWitness2 x * reluBasisFull bWitness2 1 x = 0 := by
        refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reluBasisFull_apply, hk1, FreeKnotSpline.relu_def,
          max_eq_left (sub_nonpos.mpr hx.2), mul_zero]
      have f_c12 : (∫ x in (1 / 3 : ℝ)..(2 / 3), fWitness2 x * reluBasisFull bWitness2 1 x) +
          (∫ x in (2 / 3 : ℝ)..1, fWitness2 x * reluBasisFull bWitness2 1 x) =
          ∫ x in (1 / 3 : ℝ)..1,
            ((-5111 / 120 : ℝ) + (442109 / 720) * x + (-150779 / 48) * x ^ 2 +
              (432763 / 60) * x ^ 3 + (-57217 / 8) * x ^ 4 + (131559 / 80) * x ^ 5 +
              (77553 / 80) * x ^ 6) := by
        have hf1_cont : Continuous (fun x ↦ fWitness2 x * reluBasisFull bWitness2 1 x) := by
          simp_rw [reluBasisFull_apply]; fun_prop
        rw [intervalIntegral.integral_add_adjacent_intervals
          (mono_sub_Icc (hf1_cont.intervalIntegrable 0 1) (1 / 3) (2 / 3)
            (by norm_num) (by norm_num) (by norm_num))
          (mono_sub_Icc (hf1_cont.intervalIntegrable 0 1) (2 / 3) 1
            (by norm_num) (by norm_num) le_rfl)]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reluBasisFull_apply, hk1, FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hx.1),
          fWitness2]
        ring
      rw [r_c0, zero_add, r_c1, r_c2, f_c0, zero_add, f_c12, hb1, intervalIntegral_poly6,
        intervalIntegral_poly6, intervalIntegral_poly6, βWitness2]
      norm_num
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hb2 : boundaryVec bWitness2 2 = 1 / 3 := by
        rw [boundaryVec_eq_one_sub (by rw [hk2]; norm_num), hk2]; norm_num
      have r_c0 : ∫ x in (0 : ℝ)..(1 / 3), reactionHat (fun _ ↦ 1) (fun _ ↦ 1)
          (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2)) x *
          reluBasisFull bWitness2 2 x = 0 := by
        refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reactionHat_def, reluExp_witness2_cell0 hx.2]; ring
      have r_c1 : ∫ x in (1 / 3 : ℝ)..(2 / 3), reactionHat (fun _ ↦ 1) (fun _ ↦ 1)
          (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2)) x *
          reluBasisFull bWitness2 2 x = 0 := by
        refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reluBasisFull_apply, hk2, FreeKnotSpline.relu_def,
          max_eq_left (sub_nonpos.mpr hx.2), mul_zero]
      have r_c2 : ∫ x in (2 / 3 : ℝ)..1, reactionHat (fun _ ↦ 1) (fun _ ↦ 1)
          (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2)) x *
          reluBasisFull bWitness2 2 x =
          ∫ x in (2 / 3 : ℝ)..1,
            ((4 / 3 : ℝ) + (-22 / 3) * x + 16 * x ^ 2 + (-52 / 3) * x ^ 3 + 8 * x ^ 4 +
              0 * x ^ 5 + 0 * x ^ 6) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reactionHat_def, reluExp_witness2_cell2 hx.1, reluBasisFull_apply, hk2,
          FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hx.1)]
        ring
      have f_c0 : ∫ x in (0 : ℝ)..(1 / 3), fWitness2 x * reluBasisFull bWitness2 2 x = 0 := by
        refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reluBasisFull_apply, hk2, FreeKnotSpline.relu_def,
          max_eq_left (by linarith [hx.2]), mul_zero]
      have f_c1 : ∫ x in (1 / 3 : ℝ)..(2 / 3), fWitness2 x * reluBasisFull bWitness2 2 x = 0 := by
        refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reluBasisFull_apply, hk2, FreeKnotSpline.relu_def,
          max_eq_left (sub_nonpos.mpr hx.2), mul_zero]
      have f_c2 : ∫ x in (2 / 3 : ℝ)..1, fWitness2 x * reluBasisFull bWitness2 2 x =
          ∫ x in (2 / 3 : ℝ)..1,
            ((-5111 / 60 : ℝ) + (39611 / 36) * x + (-385893 / 80) * x ^ 2 +
              (140672 / 15) * x ^ 3 + (-7808) * x ^ 4 + (26427 / 20) * x ^ 5 +
              (77553 / 80) * x ^ 6) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reluBasisFull_apply, hk2, FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hx.1),
          fWitness2]
        ring
      rw [r_c0, r_c1, r_c2, f_c0, f_c1, f_c2, hb2, intervalIntegral_poly6,
        intervalIntegral_poly6, βWitness2]
      norm_num
  have hgradB : gradB (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      fWitness2 0 βWitness2 cWitness2 bWitness2 = 0 := by
    ext j
    rw [gradB_apply, breakpointResidual_apply, Pi.zero_apply]
    have hcont_g : Continuous (fun x ↦ fWitness2 x -
        reactionHat (fun _ ↦ 1) (fun _ ↦ 1)
          (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2)) x) := by
      simp_rw [reactionHat_def]; fun_prop
    fin_cases j
    · simp only [Fin.zero_eta]
      have hb0 : bWitness2 0 = 1 / 3 := rfl
      have hsl0 : interiorLeftRightSlope cWitness2 0 = 1 / 2 := by
        rw [interiorLeftRightSlope_def]
        have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ i.val ≤ (0 : Fin 2).val) = {0} := by
          ext i; fin_cases i <;> simp
        rw [hfilt, Finset.sum_singleton]
        change cWitness2 0 + cWitness2 1 / 2 = 1 / 2
        simp [cWitness2]
      rw [hb0, hsl0, ← intervalIntegral.integral_add_adjacent_intervals
        (mono_sub_Icc (hcont_g.intervalIntegrable 0 1) (1 / 3) (2 / 3)
          (by norm_num) (by norm_num) (by norm_num))
        (mono_sub_Icc (hcont_g.intervalIntegrable 0 1) (2 / 3) 1
          (by norm_num) (by norm_num) le_rfl)]
      have hc1 : ∫ x in (1 / 3 : ℝ)..(2 / 3),
          (fWitness2 x - reactionHat (fun _ ↦ 1) (fun _ ↦ 1)
            (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2)) x) =
          ∫ x in (1 / 3 : ℝ)..(2 / 3),
            ((5111 / 40 + 10 / 27 : ℝ) + (-350111 / 240 - 4 / 3) * x + (50473 / 10 + 1) * x ^ 2 +
              (-25985 / 4 - 1) * x ^ 3 + (15741 / 8) * x ^ 4 + (77553 / 80) * x ^ 5 +
              0 * x ^ 6) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reactionHat_def, reluExp_witness2_cell1 hx.1 hx.2, fWitness2]
        ring
      have hc2 : ∫ x in (2 / 3 : ℝ)..1,
          (fWitness2 x - reactionHat (fun _ ↦ 1) (fun _ ↦ 1)
            (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2)) x) =
          ∫ x in (2 / 3 : ℝ)..1,
            ((5111 / 40 + 2 : ℝ) + (-350111 / 240 - 8) * x + (50473 / 10 + 12) * x ^ 2 +
              (-25985 / 4 - 8) * x ^ 3 + (15741 / 8) * x ^ 4 + (77553 / 80) * x ^ 5 +
              0 * x ^ 6) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reactionHat_def, reluExp_witness2_cell2 hx.1, fWitness2]
        ring
      rw [hc1, hc2, intervalIntegral_poly6, intervalIntegral_poly6, βWitness2]
      change cWitness2 1 * _ = 0
      have hc1v : cWitness2 1 = 1 := rfl
      rw [hc1v]; norm_num
    · simp only [Fin.mk_one]
      have hb1 : bWitness2 1 = 2 / 3 := rfl
      have hsl1 : interiorLeftRightSlope cWitness2 1 = 3 / 2 := by
        rw [interiorLeftRightSlope_def]
        have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ i.val ≤ (1 : Fin 2).val) = {0, 1} := by
          ext i; fin_cases i <;> simp
        rw [hfilt, Finset.sum_pair (by decide)]
        change (cWitness2 0 + cWitness2 1) + cWitness2 2 / 2 = 3 / 2
        have hc0v : cWitness2 0 = 0 := rfl
        have hc1v : cWitness2 1 = 1 := rfl
        have hc2v : cWitness2 2 = 1 := rfl
        rw [hc0v, hc1v, hc2v]; norm_num
      have hc2 : ∫ x in (2 / 3 : ℝ)..1,
          (fWitness2 x - reactionHat (fun _ ↦ 1) (fun _ ↦ 1)
            (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2)) x) =
          ∫ x in (2 / 3 : ℝ)..1,
            ((5111 / 40 + 2 : ℝ) + (-350111 / 240 - 8) * x + (50473 / 10 + 12) * x ^ 2 +
              (-25985 / 4 - 8) * x ^ 3 + (15741 / 8) * x ^ 4 + (77553 / 80) * x ^ 5 +
              0 * x ^ 6) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [reactionHat_def, reluExp_witness2_cell2 hx.1, fWitness2]
        ring
      rw [hb1, hsl1, hc2, intervalIntegral_poly6, βWitness2]
      change cWitness2 2 * _ = 0
      have hc2v : cWitness2 2 = 1 := rfl
      rw [hc2v]; norm_num
  have hc_ne : ∀ i : Fin 2, cWitness2 i.succ ≠ 0 := by
    intro i; fin_cases i <;> dsimp only [cWitness2] <;> norm_num
  have hcond2 : ∀ i : Fin 2,
      (1 : ℝ) ^ 2 / (2 * 1) *
          (1 / cellStepFull bWitness2 i.castSucc + 1 / cellStepFull bWitness2 i.succ) <
        diagSensitivity (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) fWitness2 0 cWitness2 bWitness2 i /
          cWitness2 i.succ +
        1 * min (cellStepFull bWitness2 i.castSucc) (cellStepFull bWitness2 i.succ) / 24 := by
    have hk3 : mkKnotVec bWitness2 (2 : Fin 3).succ = 1 := mkKnot_end bWitness2
    have hs0 : cellStepFull bWitness2 0 = 1 / 3 := by
      rw [cellStepFull_def, show (0 : Fin 3).succ = (1 : Fin 3).castSucc from rfl, hk1, hk0]
      norm_num
    have hs1 : cellStepFull bWitness2 1 = 1 / 3 := by
      rw [cellStepFull_def, show (1 : Fin 3).succ = (2 : Fin 3).castSucc from rfl, hk2, hk1]
      norm_num
    have hs2 : cellStepFull bWitness2 2 = 1 / 3 := by
      rw [cellStepFull_def, hk3, hk2]; norm_num
    intro i; fin_cases i
    · simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one, hs0, hs1,
        diagSensitivity_apply, reactionHat_apply, zero_mul, sub_zero]
      have hb0 : bWitness2 0 = 1 / 3 := rfl
      have hc1 : cWitness2 1 = 1 := rfl
      rw [hb0, hc1, reluExp_witness2_cell0 le_rfl, fWitness2]
      norm_num
    · simp only [Fin.mk_one, diagSensitivity_apply, reactionHat_apply, zero_mul, sub_zero]
      have hcs : (1 : Fin 2).castSucc = 1 := rfl
      have hsu : (1 : Fin 2).succ = 2 := rfl
      have hb1 : bWitness2 1 = 2 / 3 := rfl
      have hc2 : cWitness2 2 = 1 := rfl
      rw [hcs, hsu, hs1, hs2, hb1, hc2, reluExp_witness2_cell1 (by norm_num) le_rfl, fWitness2]
      norm_num
  have hmain := bnGaussSeidel_local_convergence_of_diag_dominance
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) fWitness2
    continuousOn_const continuousOn_const (fun x _ ↦ hasDerivAt_const x 1)
    continuousOn_const continuousOn_const hf_cont.continuousOn
    zero_lt_one zero_le_one (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    0 βWitness2
    (Filter.Eventually.of_forall fun x ↦ by
      rw [hessianWeight_apply]; nlinarith [sq_nonneg
        (FreeKnotSpline.reluExpansion (mkKnotVec bWitness2) (mkCoeffVec 0 cWitness2) x)])
    hb_bWitness2 hgradC hgradB hc_ne hcond2
  exact ⟨fWitness2, βWitness2, cWitness2, bWitness2, hf_cont.continuousOn, hb_bWitness2,
    ⟨hgradC, hgradB⟩, hc_ne, hcond2, hmain.1, hmain.2⟩

/-! ### 4. Counterexample Under `\tilde{h}_1^* = h_1^*` (`minAdjacentStep`) -/

private def pCounter (t : ℝ) : ℝ :=
  (56894291 / 12057136 : ℝ) + (-20721392623 / 542571120 : ℝ) * t +
    (36762647 / 4152330 : ℝ) * t ^ 2 + (233690317864 / 549353259 : ℝ) * t ^ 3 +
    (-60169549660 / 61039251 : ℝ) * t ^ 4 + (458109071275 / 549353259 : ℝ) * t ^ 5 +
    (-136748976500 / 549353259 : ℝ) * t ^ 6

private def gCounter (t : ℝ) : ℝ := t * pCounter t

private def gDerivCounter (t : ℝ) : ℝ :=
  (56894291 / 12057136 : ℝ) + 2 * (-20721392623 / 542571120 : ℝ) * t +
    3 * (36762647 / 4152330 : ℝ) * t ^ 2 + 4 * (233690317864 / 549353259 : ℝ) * t ^ 3 +
    5 * (-60169549660 / 61039251 : ℝ) * t ^ 4 + 6 * (458109071275 / 549353259 : ℝ) * t ^ 5 +
    7 * (-136748976500 / 549353259 : ℝ) * t ^ 6

private def gDeriv2Counter (t : ℝ) : ℝ :=
  (-20721392623 / 271285560 : ℝ) + (36762647 / 692055 : ℝ) * t +
    (934761271456 / 183117753 : ℝ) * t ^ 2 + (-1203390993200 / 61039251 : ℝ) * t ^ 3 +
    (4581090712750 / 183117753 : ℝ) * t ^ 4 + (-273497953000 / 26159679 : ℝ) * t ^ 5

private def fCounter (x : ℝ) : ℝ := gDeriv2Counter (1 - x)

private def βCounter : ℝ := 56894291 / 12057136

private def bCounter : Fin 1 → ℝ := ![1 / 10]

private def cCounter : Fin 2 → ℝ := ![-57 / 91, 67 / 91]

private lemma hb_bCounter : Order.IsStrictIntervalSubdivision (mkKnotVec bCounter) 0 1 := by
  refine isStrictSubdiv_of_strictMono (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i; simp only [Fin.zero_eta, bCounter, Matrix.cons_val_zero]; norm_num
  · fin_cases i; fin_cases j; omega

private lemma hasDerivAt_gCounter (t : ℝ) : HasDerivAt gCounter (gDerivCounter t) t := by
  unfold gCounter pCounter gDerivCounter
  have ht := hasDerivAt_id t
  have h1 : HasDerivAt (fun s ↦ (56894291 / 12057136 : ℝ) * s)
      ((56894291 / 12057136 : ℝ) * 1) t := ht.const_mul _
  have h2 : HasDerivAt (fun s ↦ (-20721392623 / 542571120 : ℝ) * s ^ 2)
      ((-20721392623 / 542571120 : ℝ) * (2 * t ^ 1 * 1)) t := (ht.pow 2).const_mul _
  have h3 : HasDerivAt (fun s ↦ (36762647 / 4152330 : ℝ) * s ^ 3)
      ((36762647 / 4152330 : ℝ) * (3 * t ^ 2 * 1)) t := (ht.pow 3).const_mul _
  have h4 : HasDerivAt (fun s ↦ (233690317864 / 549353259 : ℝ) * s ^ 4)
      ((233690317864 / 549353259 : ℝ) * (4 * t ^ 3 * 1)) t := (ht.pow 4).const_mul _
  have h5 : HasDerivAt (fun s ↦ (-60169549660 / 61039251 : ℝ) * s ^ 5)
      ((-60169549660 / 61039251 : ℝ) * (5 * t ^ 4 * 1)) t := (ht.pow 5).const_mul _
  have h6 : HasDerivAt (fun s ↦ (458109071275 / 549353259 : ℝ) * s ^ 6)
      ((458109071275 / 549353259 : ℝ) * (6 * t ^ 5 * 1)) t := (ht.pow 6).const_mul _
  have h7 : HasDerivAt (fun s ↦ (-136748976500 / 549353259 : ℝ) * s ^ 7)
      ((-136748976500 / 549353259 : ℝ) * (7 * t ^ 6 * 1)) t := (ht.pow 7).const_mul _
  have hsum := (((((h1.add h2).add h3).add h4).add h5).add h6).add h7
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply]; ring
  · ring

private lemma hasDerivAt_gDerivCounter (t : ℝ) : HasDerivAt gDerivCounter (gDeriv2Counter t) t := by
  unfold gDerivCounter gDeriv2Counter
  have ht := hasDerivAt_id t
  have h0 : HasDerivAt (fun _ : ℝ ↦ (56894291 / 12057136 : ℝ)) 0 t := hasDerivAt_const t _
  have h1 : HasDerivAt (fun s ↦ 2 * (-20721392623 / 542571120 : ℝ) * s)
      (2 * (-20721392623 / 542571120 : ℝ) * 1) t := ht.const_mul _
  have h2 : HasDerivAt (fun s ↦ 3 * (36762647 / 4152330 : ℝ) * s ^ 2)
      (3 * (36762647 / 4152330 : ℝ) * (2 * t ^ 1 * 1)) t := (ht.pow 2).const_mul _
  have h3 : HasDerivAt (fun s ↦ 4 * (233690317864 / 549353259 : ℝ) * s ^ 3)
      (4 * (233690317864 / 549353259 : ℝ) * (3 * t ^ 2 * 1)) t := (ht.pow 3).const_mul _
  have h4 : HasDerivAt (fun s ↦ 5 * (-60169549660 / 61039251 : ℝ) * s ^ 4)
      (5 * (-60169549660 / 61039251 : ℝ) * (4 * t ^ 3 * 1)) t := (ht.pow 4).const_mul _
  have h5 : HasDerivAt (fun s ↦ 6 * (458109071275 / 549353259 : ℝ) * s ^ 5)
      (6 * (458109071275 / 549353259 : ℝ) * (5 * t ^ 4 * 1)) t := (ht.pow 5).const_mul _
  have h6 : HasDerivAt (fun s ↦ 7 * (-136748976500 / 549353259 : ℝ) * s ^ 6)
      (7 * (-136748976500 / 549353259 : ℝ) * (6 * t ^ 5 * 1)) t := (ht.pow 6).const_mul _
  convert (((((h0.add h1).add h2).add h3).add h4).add h5).add h6 using 1
  ring

private lemma integral_fCounter_shift (p : ℝ) :
    (∫ x in p..1, fCounter x * (x - p)) + βCounter * (1 - p) = gCounter (1 - p) := by
  let Φ : ℝ → ℝ := fun x ↦ -gDerivCounter (1 - x) * (x - p) - gCounter (1 - x)
  have hderiv : ∀ x ∈ Set.uIcc p 1, HasDerivAt Φ (fCounter x * (x - p)) x := by
    intro x _
    have h1x : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := by
      refine (((hasDerivAt_id x).const_mul (-1 : ℝ)).const_add (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by dsimp only [id]; ring) |>.congr_deriv (by ring)
    have hdG' : HasDerivAt (fun s ↦ gDerivCounter (1 - s)) (gDeriv2Counter (1 - x) * (-1)) x :=
      (hasDerivAt_gDerivCounter (1 - x)).comp x h1x
    have hdG : HasDerivAt (fun s ↦ gCounter (1 - s)) (gDerivCounter (1 - x) * (-1)) x :=
      (hasDerivAt_gCounter (1 - x)).comp x h1x
    have hxp : HasDerivAt (fun s ↦ s - p) 1 x := (hasDerivAt_id x).sub_const p
    have hprod := (hdG'.neg).mul hxp
    refine ((hprod.sub hdG).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [Φ, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
    · simp only [Pi.neg_apply, fCounter]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by unfold fCounter gDeriv2Counter; fun_prop) p 1)]
  dsimp only [Φ]
  have hg0 : gCounter 0 = 0 := by unfold gCounter; ring
  have hgd0 : gDerivCounter 0 = βCounter := by unfold gDerivCounter βCounter; ring
  rw [sub_self, hg0, hgd0]
  ring

private lemma qCounter_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (9 / 10 : ℝ) *
        (201 * (1 + 200 * t ^ 2) - t * (1 + 300 * t - 100 * t ^ 2) ^ 2) -
      (201 * 91 / 67 : ℝ) * t * (pCounter t) ^ 2 := by
  let q : ℝ → ℝ := fun s ↦
    (1000 / 729 : ℝ) +
      (-8435861432820625 / 218361328213392 : ℝ) * s +
      (4656415279367127875 / 5895755861761584 : ℝ) * s ^ 2 +
      (3217899373940111075 / 3316362672240891 : ℝ) * s ^ 3 +
      (-73535697430144568525 / 6632725344481782 : ℝ) * s ^ 4 +
      (27510824706835213375 / 1105454224080297 : ℝ) * s ^ 5 +
      (285388640771761151875 / 3316362672240891 : ℝ) * s ^ 6 +
      (-27910869513130675000 / 157922032011471 : ℝ) * s ^ 7 +
      (279108695131306750000 / 3316362672240891 : ℝ) * s ^ 8
  have hfac : (9 / 10 : ℝ) *
        (201 * (1 + 200 * t ^ 2) - t * (1 + 300 * t - 100 * t ^ 2) ^ 2) -
      (201 * 91 / 67 : ℝ) * t * (pCounter t) ^ 2 =
      (201 : ℝ) * (t - 9 / 10) ^ 4 * (1 - t) * q t := by
    dsimp only [pCounter, q]
    ring
  rw [hfac]
  have hq_nn : 0 ≤ q t := by
    rcases le_total t (1 / 5) with hle | hge
    · let u := 5 * t
      let v := 1 - 5 * t
      have hu : 0 ≤ u := by dsimp only [u]; linarith
      have hv : 0 ≤ v := by dsimp only [v]; linarith
      have hbern : q t =
          (1000 / 729 : ℝ) * v ^ 8 +
            (709111150619875 / 218361328213392 : ℝ) * u * v ^ 7 +
            (46914916913976745 / 2947877930880792 : ℝ) * u ^ 2 * v ^ 6 +
            (29680930358052922763 / 265309013779271280 : ℝ) * u ^ 3 * v ^ 5 +
            (26575841471692043767 / 82909066806022275 : ℝ) * u ^ 4 * v ^ 4 +
            (200244313321519589333 / 442181689632118800 : ℝ) * u ^ 5 * v ^ 3 +
            (232554347502753025189 / 663272534448178200 : ℝ) * u ^ 6 * v ^ 2 +
            (1031327695940590189 / 7018756978287600 : ℝ) * u ^ 7 * v +
            (180605280267577757 / 6768087086205900 : ℝ) * u ^ 8 := by
        dsimp only [q, u, v]; ring
      rw [hbern]; positivity
    · let u := (5 * t - 1) / 4
      let v := (5 - 5 * t) / 4
      have hu : 0 ≤ u := by dsimp only [u]; linarith
      have hv : 0 ≤ v := by dsimp only [v]; linarith
      have hbern : q t =
          (180605280267577757 / 6768087086205900 : ℝ) * v ^ 8 +
            (22723630684525836857 / 47376609603441300 : ℝ) * u * v ^ 7 +
            (1232963184552937166377 / 331636267224089100 : ℝ) * u ^ 2 * v ^ 6 +
            (5815436863301894904851 / 331636267224089100 : ℝ) * u ^ 3 * v ^ 5 +
            (6325669727397508408061 / 110545422408029700 : ℝ) * u ^ 4 * v ^ 4 +
            (7846333613774490124729 / 66327253444817820 : ℝ) * u ^ 5 * v ^ 3 +
            (1630016453184371863979 / 13265450688963564 : ℝ) * u ^ 6 * v ^ 2 +
            (562604901897702564265 / 13265450688963564 : ℝ) * u ^ 7 * v +
            (9000 : ℝ) * u ^ 8 := by
        dsimp only [q, u, v]; ring
      rw [hbern]; positivity
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  positivity

private lemma ritzFunctional_counter_formula (c : Fin 2 → ℝ) {b : Fin 1 → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) :
    let t := 1 - b 0
    ritzFunctional (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 600) fCounter βCounter (paramReLU 0 c b) =
      (1 / 2 : ℝ) *
        (201 * (c 0) ^ 2 + 2 * (t + 300 * t ^ 2 - 100 * t ^ 3) * (c 0) * (c 1) +
          (t + 200 * t ^ 3) * (c 1) ^ 2) -
        (c 1) * gCounter t := by
  intro t
  have hk0 : mkKnotVec b (0 : Fin 2).castSucc = 0 := mkKnot_c0 b
  have hk1 : mkKnotVec b (1 : Fin 2).castSucc = b 0 := mkKnot_int b 0
  have hk2 : mkKnotVec b (1 : Fin 2).succ = 1 := mkKnot_end b
  have h0_succ : (0 : Fin 2).succ = (1 : Fin 2).castSucc := rfl
  have hb0_pos : 0 < b 0 := by
    have h := hb.strictMono (show (0 : Fin 2).castSucc < (0 : Fin 2).succ by decide)
    rwa [hk0, h0_succ, hk1] at h
  have hb0_lt : b 0 < 1 := by
    have h := hb.strictMono (show (1 : Fin 2).castSucc < (1 : Fin 2).succ by decide)
    rwa [hk1, hk2] at h
  let u := paramReLU 0 c b
  let exp := FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec 0 c)
  have hexp_eq : ∀ x : ℝ, exp x = c 0 * FreeKnotSpline.relu x +
      c 1 * FreeKnotSpline.relu (x - b 0) := by
    intro x
    dsimp only [exp]
    rw [FreeKnotSpline.reluExpansion_eq_add_sum, Fin.sum_univ_two, mkCoeffVec_zero,
      mkCoeffVec_succ, mkCoeffVec_succ, zero_add, hk0, hk1, sub_zero]
  have hval_ae : TauCeti.W1p.value u =ᵐ[μ₀] exp := value_ae_eq_shallowReLUH1 _ _
  have hgrad_ae : TauCeti.W1p.gradient u =ᵐ[μ₀] deriv exp := gradient_ae_eq_deriv_shallowReLUH1 _ _
  let E_pw : ℝ → ℝ := fun x ↦
    if x ≤ b 0 then (c 0) ^ 2 + 600 * (c 0 * x) ^ 2
    else (c 0 + c 1) ^ 2 + 600 * (c 0 * x + c 1 * (x - b 0)) ^ 2
  have henergy_ae : (fun x ↦ (1 : ℝ) * (TauCeti.W1p.gradient u x) ^ 2 +
      (1 / 2 : ℝ) * 0 * (TauCeti.W1p.value u x) ^ 4 +
      600 * (TauCeti.W1p.value u x) ^ 2) =ᵐ[μ₀] E_pw := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hval_ae, hgrad_ae, ae_ne_pt (b 0)] with
      x hx hval hgrad hxne
    rw [hval, hgrad]
    dsimp only [E_pw]
    split_ifs with hle
    · have hlt : x < b 0 := lt_of_le_of_ne hle hxne
      have hcell : x ∈ Set.Ioo (mkKnotVec b (0 : Fin 2).castSucc) (mkKnotVec b (0 : Fin 2).succ) :=
        ⟨by rw [hk0]; exact hx.1, by rw [h0_succ, hk1]; exact hlt⟩
      have hd := deriv_reluExpansion_eq_sum_heaviside hb 0 c hcell
      rw [Fin.sum_univ_two, heavisideFull_apply, heavisideFull_apply, hk0, hk1, sub_zero,
        heaviside_of_pos hx.1, heaviside_of_neg (sub_neg.mpr hlt)] at hd
      have hv : exp x = c 0 * x := by
        rw [hexp_eq, FreeKnotSpline.relu_of_nonneg hx.1.le, FreeKnotSpline.relu_def,
          max_eq_left (sub_nonpos.mpr hle)]; ring
      dsimp only [exp] at hd hv ⊢
      rw [hd, hv]; ring
    · have hgt : b 0 < x := not_le.mp hle
      have hcell : x ∈ Set.Ioo (mkKnotVec b (1 : Fin 2).castSucc) (mkKnotVec b (1 : Fin 2).succ) :=
        ⟨by rw [hk1]; exact hgt, by rw [hk2]; exact hx.2⟩
      have hd := deriv_reluExpansion_eq_sum_heaviside hb 0 c hcell
      rw [Fin.sum_univ_two, heavisideFull_apply, heavisideFull_apply, hk0, hk1, sub_zero,
        heaviside_of_pos hx.1, heaviside_of_pos (sub_pos.mpr hgt)] at hd
      have hv : exp x = c 0 * x + c 1 * (x - b 0) := by
        rw [hexp_eq, FreeKnotSpline.relu_of_nonneg hx.1.le,
          FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hgt.le)]
      dsimp only [exp] at hd hv ⊢
      rw [hd, hv]; ring
  have hE_ii : IntervalIntegrable E_pw volume 0 1 := by
    have hm : MeasurableSet {x : ℝ | x ≤ b 0} :=
      isClosed_le continuous_id continuous_const |>.measurableSet
    have hmeas : Measurable E_pw := Measurable.ite hm (by fun_prop) (by fun_prop)
    let M : ℝ := ((c 0) ^ 2 + 600 * (c 0) ^ 2) + ((c 0 + c 1) ^ 2 + 600 * (|c 0| + |c 1|) ^ 2)
    have hbd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ‖E_pw x‖ ≤ M := by
      intro x hx
      dsimp only [E_pw, M]
      split_ifs with hle
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
        nlinarith [sq_nonneg (c 0), sq_nonneg (c 0 + c 1), sq_nonneg (|c 0| + |c 1|)]
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hgt : b 0 < x := not_le.mp hle
        have h1 : |c 0 * x| ≤ |c 0| := by
          rw [abs_mul, abs_of_pos hx.1]
          exact mul_le_of_le_one_right (abs_nonneg (c 0)) hx.2.le
        have h2 : |c 1 * (x - b 0)| ≤ |c 1| := by
          rw [abs_mul, abs_of_pos (sub_pos.mpr hgt)]
          exact mul_le_of_le_one_right (abs_nonneg (c 1)) (by linarith [hx.2, hb0_pos])
        have habs : |c 0 * x + c 1 * (x - b 0)| ≤ |c 0| + |c 1| :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
        have hbounds := abs_le.mp habs
        nlinarith [sq_nonneg (c 0), hbounds.1, hbounds.2, abs_nonneg (c 0), abs_nonneg (c 1)]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (MemLp.of_bound hmeas.aestronglyMeasurable M
      ((ae_restrict_mem measurableSet_Ioo).mono hbd)).integrable le_top
  have henergy_int : ∫ x in (0 : ℝ)..1,
      ((1 : ℝ) * (TauCeti.W1p.gradient u x) ^ 2 +
        (1 / 2 : ℝ) * 0 * (TauCeti.W1p.value u x) ^ 4 +
        600 * (TauCeti.W1p.value u x) ^ 2) =
      201 * (c 0) ^ 2 + 2 * (t + 300 * t ^ 2 - 100 * t ^ 3) * (c 0) * (c 1) +
        (t + 200 * t ^ 3) * (c 1) ^ 2 := by
    rw [iInt_congr_ae henergy_ae,
      ← intervalIntegral.integral_add_adjacent_intervals
        (mono_sub_Icc hE_ii 0 (b 0) le_rfl hb0_pos.le hb0_lt.le)
        (mono_sub_Icc hE_ii (b 0) 1 hb0_pos.le hb0_lt.le le_rfl)]
    have hI1 : ∫ x in (0 : ℝ)..(b 0), E_pw x =
        ∫ x in (0 : ℝ)..(b 0),
          ((c 0) ^ 2 + 0 * x + (600 * (c 0) ^ 2) * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 +
            0 * x ^ 5 + 0 * x ^ 6) := by
      rw [intervalIntegral.integral_of_le hb0_pos.le, intervalIntegral.integral_of_le hb0_pos.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      have hle : x ≤ b 0 := hx.2
      simp only [E_pw, hle, ↓reduceIte]; ring
    have hI2 : ∫ x in (b 0)..1, E_pw x =
        ∫ x in (b 0)..1,
          (((c 0 + c 1) ^ 2 + 600 * (c 1 * b 0) ^ 2) +
            (-1200 * c 1 * b 0 * (c 0 + c 1)) * x +
            (600 * (c 0 + c 1) ^ 2) * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6) := by
      rw [intervalIntegral.integral_of_le hb0_lt.le, intervalIntegral.integral_of_le hb0_lt.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      have hnot : ¬ x ≤ b 0 := not_le.mpr hx.1
      simp only [E_pw, hnot, ↓reduceIte]; ring
    rw [hI1, hI2, intervalIntegral_poly6, intervalIntegral_poly6]
    dsimp only [t]; ring
  have hlin_eq : ritzLinearForm fCounter βCounter u = c 1 * gCounter t := by
    rw [ritzLinearForm_def]
    have hright : h1Right u = c 0 * 1 + c 1 * (1 - b 0) := by
      dsimp only [u]
      rw [h1Right_def, paramReLU_def, h1Rep_shallowReLUH1]
      change exp 1 = _
      rw [hexp_eq, FreeKnotSpline.relu_of_nonneg zero_le_one,
        FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hb0_lt.le)]
    have hf_ae : (fun x ↦ fCounter x * TauCeti.W1p.value u x) =ᵐ[μ₀]
        fun x ↦ c 0 * (fCounter x * x) + c 1 * (fCounter x * FreeKnotSpline.relu (x - b 0)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hval_ae] with x hx hv
      rw [hv, hexp_eq, FreeKnotSpline.relu_of_nonneg hx.1.le]; ring
    have hf1_cont : Continuous (fun x ↦ fCounter x * x) := by
      unfold fCounter gDeriv2Counter; fun_prop
    have hf2_cont : Continuous (fun x ↦ fCounter x * FreeKnotSpline.relu (x - b 0)) := by
      unfold fCounter gDeriv2Counter; fun_prop
    rw [iInt_congr_ae hf_ae,
      intervalIntegral.integral_add ((hf1_cont.const_mul (c 0)).intervalIntegrable 0 1)
        ((hf2_cont.const_mul (c 1)).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals
        (mono_sub_Icc (hf2_cont.intervalIntegrable 0 1) 0 (b 0) le_rfl hb0_pos.le hb0_lt.le)
        (mono_sub_Icc (hf2_cont.intervalIntegrable 0 1) (b 0) 1 hb0_pos.le hb0_lt.le le_rfl)]
    have hf2_left : ∫ x in (0 : ℝ)..(b 0), fCounter x * FreeKnotSpline.relu (x - b 0) = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hb0_pos.le] at hx
      rw [FreeKnotSpline.relu_def, max_eq_left (sub_nonpos.mpr hx.2), mul_zero]
    have hf2_right : ∫ x in (b 0)..1, fCounter x * FreeKnotSpline.relu (x - b 0) =
        ∫ x in (b 0)..1, fCounter x * (x - b 0) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hb0_lt.le] at hx
      rw [FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hx.1)]
    have hint0 := congrArg (c 0 * ·) (integral_fCounter_shift 0)
    have hintb := congrArg (c 1 * ·) (integral_fCounter_shift (b 0))
    have hg1 : gCounter 1 = 0 := by unfold gCounter pCounter; norm_num
    simp only [sub_zero, hg1, mul_zero] at hint0
    rw [hf2_left, zero_add, hf2_right, hright]
    dsimp only [t]
    linarith [hint0, hintb]
  rw [ritzFunctional_def, henergy_int, hlin_eq]

private lemma isShallowRitzMinimizer_counter :
    isShallowRitzMinimizer 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 600) fCounter 0 βCounter
      (paramReLU 0 cCounter bCounter) := by
  rw [isShallowRitzMinimizer_iff]
  refine ⟨mem_shallowReLUDirichletSet_iff.mpr ⟨bCounter, cCounter, hb_bCounter, rfl⟩, ?_⟩
  intro v hv
  rcases mem_shallowReLUDirichletSet_iff.mp hv with ⟨b, c, hb, rfl⟩
  change ritzFunctional _ _ _ _ _ (paramReLU 0 cCounter bCounter) ≤
    ritzFunctional _ _ _ _ _ (paramReLU 0 c b)
  rw [ritzFunctional_counter_formula cCounter hb_bCounter, ritzFunctional_counter_formula c hb]
  have hstar_val : (1 / 2 : ℝ) *
      (201 * (cCounter 0) ^ 2 +
        2 * ((1 - bCounter 0) + 300 * (1 - bCounter 0) ^ 2 - 100 * (1 - bCounter 0) ^ 3) *
          (cCounter 0) * (cCounter 1) +
        ((1 - bCounter 0) + 200 * (1 - bCounter 0) ^ 3) * (cCounter 1) ^ 2) -
      (cCounter 1) * gCounter (1 - bCounter 0) = -603 / 1820 := by
    have hb0 : bCounter 0 = 1 / 10 := rfl
    have hc0 : cCounter 0 = -57 / 91 := rfl
    have hc1 : cCounter 1 = 67 / 91 := rfl
    rw [hb0, hc0, hc1]
    unfold gCounter pCounter
    norm_num
  rw [hstar_val]
  let t := 1 - b 0
  have hk0 : mkKnotVec b (0 : Fin 2).castSucc = 0 := mkKnot_c0 b
  have hk1 : mkKnotVec b (1 : Fin 2).castSucc = b 0 := mkKnot_int b 0
  have hk2 : mkKnotVec b (1 : Fin 2).succ = 1 := mkKnot_end b
  have hb0_pos : 0 < b 0 := by
    have h := hb.strictMono (show (0 : Fin 2).castSucc < (1 : Fin 2).castSucc by decide)
    rwa [hk0, hk1] at h
  have hb0_lt : b 0 < 1 := by
    have h := hb.strictMono (show (1 : Fin 2).castSucc < (1 : Fin 2).succ by decide)
    rwa [hk1, hk2] at h
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ht_lt : t < 1 := by dsimp only [t]; linarith
  let S : ℝ := 201 * (1 + 200 * t ^ 2) - t * (1 + 300 * t - 100 * t ^ 2) ^ 2
  have hS_pos : 0 < S := by
    have hS_bern : S = (1 - t) *
        (201 * (1 - t) ^ 4 + 1004 * t * (1 - t) ^ 3 + 41606 * t ^ 2 * (1 - t) ^ 2 +
          31004 * t ^ 3 * (1 - t) + 201 * t ^ 4) := by
      dsimp only [S]; ring
    have h1t : 0 < 1 - t := sub_pos.mpr ht_lt
    rw [hS_bern]; positivity
  have hsq_id : 2 * 201 * S *
      ((1 / 2 : ℝ) *
        (201 * (c 0) ^ 2 + 2 * (t + 300 * t ^ 2 - 100 * t ^ 3) * (c 0) * (c 1) +
          (t + 200 * t ^ 3) * (c 1) ^ 2) -
        (c 1) * gCounter t - (-603 / 1820)) =
      S * (201 * c 0 + (t + 300 * t ^ 2 - 100 * t ^ 3) * c 1) ^ 2 +
        t * (S * c 1 - 201 * pCounter t) ^ 2 +
        (201 * 67 / 91 : ℝ) *
          ((9 / 10 : ℝ) * S - (201 * 91 / 67 : ℝ) * t * (pCounter t) ^ 2) := by
    dsimp only [S, gCounter]; ring
  have hq := qCounter_nonneg ht_pos.le ht_lt.le
  change 0 ≤ (9 / 10 : ℝ) * S - (201 * 91 / 67 : ℝ) * t * (pCounter t) ^ 2 at hq
  have hrhs_nn : 0 ≤ S * (201 * c 0 + (t + 300 * t ^ 2 - 100 * t ^ 3) * c 1) ^ 2 +
      t * (S * c 1 - 201 * pCounter t) ^ 2 +
      (201 * 67 / 91 : ℝ) *
        ((9 / 10 : ℝ) * S - (201 * 91 / 67 : ℝ) * t * (pCounter t) ^ 2) := by
    positivity
  rw [← hsq_id] at hrhs_nn
  have hpos_fac : 0 < 2 * 201 * S := by positivity
  have hdiff_nn : 0 ≤ (1 / 2 : ℝ) *
      (201 * (c 0) ^ 2 + 2 * (t + 300 * t ^ 2 - 100 * t ^ 3) * (c 0) * (c 1) +
        (t + 200 * t ^ 3) * (c 1) ^ 2) -
      (c 1) * gCounter t - (-603 / 1820) :=
    nonneg_of_mul_nonneg_right hrhs_nn hpos_fac
  dsimp only [t] at hdiff_nn
  linarith

private lemma not_posDef_hessianFull_counter :
    ¬ (hessianFull (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 600)
        fCounter 0 βCounter cCounter bCounter).PosDef := by
  have hf_cont : Continuous fCounter := by unfold fCounter gDeriv2Counter; fun_prop
  obtain ⟨_, hgradB0⟩ := isStationaryParams_of_isShallowRitzMinimizer
    continuousOn_const continuousOn_const continuousOn_const hf_cont.continuousOn
    0 βCounter hb_bCounter isShallowRitzMinimizer_counter
  have hc_ne : ∀ i : Fin 1, cCounter i.succ ≠ 0 := by
    intro i; fin_cases i; dsimp only [cCounter]; norm_num
  let HStar := hessianFull (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 600)
    fCounter 0 βCounter cCounter bCounter
  have hcrit := hessianFull_eq_critical_of_gradB_eq_zero
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 600) fCounter 0 βCounter hgradB0 hc_ne
  have hw_eq : hessianWeight (fun _ ↦ 0) (fun _ ↦ 600) 0 cCounter bCounter = fun _ ↦ 600 := by
    ext x; simp [hessianWeight_apply]
  have hk0 : mkKnotVec bCounter (0 : Fin 2).castSucc = 0 := mkKnot_c0 bCounter
  have hk1 : mkKnotVec bCounter (1 : Fin 2).castSucc = 1 / 10 := mkKnot_int bCounter 0
  have hs00 : stiffMatFull (fun _ ↦ 1) bCounter 0 0 = 1 := by
    rw [stiffMatFull_const_one hb_bCounter, hk0]; norm_num
  have hs01 : stiffMatFull (fun _ ↦ 1) bCounter 0 1 = 9 / 10 := by
    rw [stiffMatFull_const_one hb_bCounter, hk0, hk1]; norm_num
  have hs10 : stiffMatFull (fun _ ↦ 1) bCounter 1 0 = 9 / 10 := by
    rw [stiffMatFull_const_one hb_bCounter, hk0, hk1]; norm_num
  have hs11 : stiffMatFull (fun _ ↦ 1) bCounter 1 1 = 9 / 10 := by
    rw [stiffMatFull_const_one hb_bCounter, hk1]; norm_num
  have hm00 : massMatFull (fun _ ↦ 600) bCounter 0 0 = 200 := by
    rw [massMatFull_apply]
    have heq : ∫ x in (0 : ℝ)..1, (600 : ℝ) * reluBasisFull bCounter 0 x *
        reluBasisFull bCounter 0 x =
        ∫ x in (0 : ℝ)..1,
          ((0 : ℝ) + 0 * x + 600 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      rw [reluBasisFull_apply, hk0, sub_zero, FreeKnotSpline.relu_of_nonneg hx.1]; ring
    rw [heq, intervalIntegral_poly6]; norm_num
  have hm01 : massMatFull (fun _ ↦ 600) bCounter 0 1 = 1701 / 10 := by
    rw [massMatFull_apply]
    have hcont : Continuous (fun x ↦
        (600 : ℝ) * reluBasisFull bCounter 0 x * reluBasisFull bCounter 1 x) := by
      simp_rw [reluBasisFull_apply]; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (mono_sub_Icc (hcont.intervalIntegrable 0 1) 0 (1 / 10) le_rfl (by norm_num) (by norm_num))
      (mono_sub_Icc (hcont.intervalIntegrable 0 1) (1 / 10) 1 (by norm_num) (by norm_num) le_rfl)]
    have hL : ∫ x in (0 : ℝ)..(1 / 10),
        (600 : ℝ) * reluBasisFull bCounter 0 x * reluBasisFull bCounter 1 x = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [reluBasisFull_apply bCounter 1 x, hk1, FreeKnotSpline.relu_def,
        max_eq_left (sub_nonpos.mpr hx.2), mul_zero]
    have hR : ∫ x in (1 / 10 : ℝ)..1,
        (600 : ℝ) * reluBasisFull bCounter 0 x * reluBasisFull bCounter 1 x =
        ∫ x in (1 / 10 : ℝ)..1,
          ((0 : ℝ) + (-60) * x + 600 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [reluBasisFull_apply, reluBasisFull_apply, hk0, hk1, sub_zero,
        FreeKnotSpline.relu_of_nonneg (by linarith [hx.1]),
        FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hx.1)]; ring
    rw [hL, zero_add, hR, intervalIntegral_poly6]; norm_num
  have hm10 : massMatFull (fun _ ↦ 600) bCounter 1 0 = 1701 / 10 := by
    rw [← hm01, massMatFull_apply, massMatFull_apply]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hm11 : massMatFull (fun _ ↦ 600) bCounter 1 1 = 729 / 5 := by
    rw [massMatFull_apply]
    have hcont : Continuous (fun x ↦
        (600 : ℝ) * reluBasisFull bCounter 1 x * reluBasisFull bCounter 1 x) := by
      simp_rw [reluBasisFull_apply]; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (mono_sub_Icc (hcont.intervalIntegrable 0 1) 0 (1 / 10) le_rfl (by norm_num) (by norm_num))
      (mono_sub_Icc (hcont.intervalIntegrable 0 1) (1 / 10) 1 (by norm_num) (by norm_num) le_rfl)]
    have hL : ∫ x in (0 : ℝ)..(1 / 10),
        (600 : ℝ) * reluBasisFull bCounter 1 x * reluBasisFull bCounter 1 x = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [reluBasisFull_apply, hk1, FreeKnotSpline.relu_def,
        max_eq_left (sub_nonpos.mpr hx.2), mul_zero]
    have hR : ∫ x in (1 / 10 : ℝ)..1,
        (600 : ℝ) * reluBasisFull bCounter 1 x * reluBasisFull bCounter 1 x =
        ∫ x in (1 / 10 : ℝ)..1,
          ((6 : ℝ) + (-120) * x + 600 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 +
            0 * x ^ 6) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [reluBasisFull_apply, hk1, FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hx.1)]; ring
    rw [hL, zero_add, hR, intervalIntegral_poly6]; norm_num
  have hcm0 : crossMassInt (fun _ ↦ 600) bCounter 0 0 = 297 := by
    rw [crossMassInt_apply]
    have hae : (fun x ↦ (600 : ℝ) * reluBasisFull bCounter 0 x * heavisideInt bCounter 0 x) =ᵐ[μ₀]
        Set.indicator (Set.Ioo (1 / 10 : ℝ) 1) (fun x ↦ 600 * x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_ne_pt (1 / 10 : ℝ)] with x hx hxne
      have hb0 : bCounter 0 = 1 / 10 := rfl
      rw [reluBasisFull_apply, heavisideInt_apply, hk0, hb0, sub_zero,
        FreeKnotSpline.relu_of_nonneg hx.1.le]
      by_cases hlt : (1 / 10 : ℝ) < x
      · rw [heaviside_of_pos (sub_pos.mpr hlt),
          Set.indicator_of_mem (show x ∈ Set.Ioo (1 / 10 : ℝ) 1 from ⟨hlt, hx.2⟩)]; ring
      · have hxlt : x < 1 / 10 := lt_of_le_of_ne (not_lt.mp hlt) hxne
        rw [heaviside_of_neg (sub_neg.mpr hxlt),
          Set.indicator_of_notMem (show x ∉ Set.Ioo (1 / 10 : ℝ) 1 from fun h ↦ hlt h.1)]; ring
    rw [iInt_congr_ae hae, iInt_eq, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (by norm_num) le_rfl),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    have hp : ∫ x in (1 / 10 : ℝ)..1, (600 : ℝ) * x =
        ∫ x in (1 / 10 : ℝ)..1,
          ((0 : ℝ) + 600 * x + 0 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6) :=
      intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hp, intervalIntegral_poly6]; norm_num
  have hcm1 : crossMassInt (fun _ ↦ 600) bCounter 1 0 = 243 := by
    rw [crossMassInt_apply]
    have hae : (fun x ↦ (600 : ℝ) * reluBasisFull bCounter 1 x * heavisideInt bCounter 0 x) =ᵐ[μ₀]
        Set.indicator (Set.Ioo (1 / 10 : ℝ) 1) (fun x ↦ 600 * (x - 1 / 10)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_ne_pt (1 / 10 : ℝ)] with x hx hxne
      have hb0 : bCounter 0 = 1 / 10 := rfl
      rw [reluBasisFull_apply, heavisideInt_apply, hk1, hb0]
      by_cases hlt : (1 / 10 : ℝ) < x
      · rw [FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hlt.le),
          heaviside_of_pos (sub_pos.mpr hlt),
          Set.indicator_of_mem (show x ∈ Set.Ioo (1 / 10 : ℝ) 1 from ⟨hlt, hx.2⟩)]; ring
      · have hxlt : x < 1 / 10 := lt_of_le_of_ne (not_lt.mp hlt) hxne
        rw [heaviside_of_neg (sub_neg.mpr hxlt),
          Set.indicator_of_notMem (show x ∉ Set.Ioo (1 / 10 : ℝ) 1 from fun h ↦ hlt h.1)]; ring
    rw [iInt_congr_ae hae, iInt_eq, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (by norm_num) le_rfl),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    have hp : ∫ x in (1 / 10 : ℝ)..1, (600 : ℝ) * (x - 1 / 10) =
        ∫ x in (1 / 10 : ℝ)..1,
          ((-60 : ℝ) + 600 * x + 0 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6) :=
      intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hp, intervalIntegral_poly6]; norm_num
  have hsi00 : stiffMatInt (fun _ ↦ 600) bCounter 0 0 = 540 := by
    rw [stiffMatInt_apply]
    have hae : (fun x ↦ (600 : ℝ) * heavisideInt bCounter 0 x * heavisideInt bCounter 0 x) =ᵐ[μ₀]
        Set.indicator (Set.Ioo (1 / 10 : ℝ) 1) (fun _ ↦ (600 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_ne_pt (1 / 10 : ℝ)] with x hx hxne
      have hb0 : bCounter 0 = 1 / 10 := rfl
      rw [heavisideInt_apply, hb0]
      by_cases hlt : (1 / 10 : ℝ) < x
      · rw [heaviside_of_pos (sub_pos.mpr hlt),
          Set.indicator_of_mem (show x ∈ Set.Ioo (1 / 10 : ℝ) 1 from ⟨hlt, hx.2⟩)]; ring
      · have hxlt : x < 1 / 10 := lt_of_le_of_ne (not_lt.mp hlt) hxne
        rw [heaviside_of_neg (sub_neg.mpr hxlt),
          Set.indicator_of_notMem (show x ∉ Set.Ioo (1 / 10 : ℝ) 1 from fun h ↦ hlt h.1)]; ring
    rw [iInt_congr_ae hae, iInt_eq, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (by norm_num) le_rfl)]
    simp; norm_num
  have hcj0 : crossJumpMat (fun _ ↦ 1) bCounter 0 0 = 1 := by
    have hb0 : bCounter 0 = 1 / 10 := rfl
    rw [crossJumpMat_apply, heavisideFull_apply, hk0, hb0, sub_zero,
      heaviside_of_pos (by norm_num)]; norm_num
  have hcj1 : crossJumpMat (fun _ ↦ 1) bCounter 1 0 = 1 / 2 := by
    have hb0 : bCounter 0 = 1 / 10 := rfl
    rw [crossJumpMat_apply, heavisideFull_apply, hk1, hb0, sub_self, heaviside_zero]; norm_num
  have hdiag0 : diagSensitivity (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 600)
      fCounter 0 cCounter bCounter 0 = -1757611 / 149058 := by
    simp only [diagSensitivity_apply, reactionHat_apply, zero_mul, zero_add, sub_zero]
    have hb0 : bCounter 0 = 1 / 10 := rfl
    have hc0 : cCounter 0 = -57 / 91 := rfl
    have hc1 : cCounter 1 = 67 / 91 := rfl
    have hu_b0 : FreeKnotSpline.reluExpansion (mkKnotVec bCounter) (mkCoeffVec 0 cCounter)
        (1 / 10) = -57 / 910 := by
      rw [FreeKnotSpline.reluExpansion_eq_add_sum, Fin.sum_univ_two, mkCoeffVec_zero,
        mkCoeffVec_succ, mkCoeffVec_succ, hk0, hk1, hc0, hc1, sub_zero, sub_self,
        FreeKnotSpline.relu_of_nonneg (by norm_num), FreeKnotSpline.relu_of_nonneg le_rfl]
      norm_num
    rw [hb0, hu_b0]; unfold fCounter gDeriv2Counter; norm_num
  intro hPD
  let ξ : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![464109, -449905] ![74529]
  let v : (Fin 2 ⊕ Fin 1) →₀ ℝ := Finsupp.equivFunOnFinite.symm ξ
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h0 : v (Sum.inl 0) = 0 := by rw [hv0]; rfl
    change ξ (Sum.inl 0) = 0 at h0; dsimp only [ξ] at h0; norm_num at h0
  have hpos := hPD.2 hv_ne
  have hquad_eq : (Finsupp.sum v fun x vx ↦ Finsupp.sum v fun y vy ↦ star vx * HStar x y * vy) =
      ξ ⬝ᵥ (HStar *ᵥ ξ) := by
    change (v.support.sum fun x ↦ v.support.sum fun y ↦ star (v x) * HStar x y * v y) =
      ξ ⬝ᵥ (HStar *ᵥ ξ)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_subset (Finset.subset_univ v.support)
      (fun x _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_subset (Finset.subset_univ v.support)
      (fun y _ hy ↦ by simp [Finsupp.notMem_support_iff.mp hy])]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hvx : v x = ξ x := rfl
    have hvy : v y = ξ y := rfl
    rw [hvx, hvy]; ring
  have hzero : ξ ⬝ᵥ (HStar *ᵥ ξ) = 0 := by
    let αv : Fin 2 → ℝ := ![464109, -449905]
    let yv : Fin 1 → ℝ := ![54873]
    have hc1 : cCounter 1 = 67 / 91 := rfl
    have hscale_ξ : hessianScaleBlock cCounter *ᵥ ξ = Sum.elim αv yv := by
      dsimp only [ξ, αv, yv]
      rw [hessianScaleBlock_def, Matrix.fromBlocks_mulVec]
      ext x; cases x with
      | inl k => simp
      | inr i =>
        fin_cases i
        simp only [Fin.zero_eta, Sum.elim_inr, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add,
          Matrix.mulVec_diagonal, Fin.succ_zero_eq_one, hc1, Matrix.cons_val_zero]
        norm_num
    have hscale_symm : (hessianScaleBlock cCounter)ᵀ = hessianScaleBlock cCounter := by
      rw [hessianScaleBlock_def, Matrix.fromBlocks_transpose, Matrix.transpose_one,
        Matrix.transpose_zero, Matrix.diagonal_transpose]
      simp only [Matrix.transpose_zero]
    have hD_vec : ∀ (M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ),
        ξ ⬝ᵥ ((hessianScaleBlock cCounter * M * hessianScaleBlock cCounter) *ᵥ ξ) =
          (Sum.elim αv yv) ⬝ᵥ (M *ᵥ (Sum.elim αv yv)) := by
      intro M
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hscale_ξ,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hscale_symm, hscale_ξ]
    dsimp only [HStar]
    rw [hcrit, hw_eq, Matrix.add_mulVec, dotProduct_add, hD_vec, Matrix.add_mulVec, dotProduct_add]
    have q1 : (Sum.elim αv yv) ⬝ᵥ
        (hessianSigmaBlock (fun _ ↦ 600) bCounter *ᵥ (Sum.elim αv yv)) =
        αv ⬝ᵥ (massMatFull (fun _ ↦ 600) bCounter *ᵥ αv) -
          αv ⬝ᵥ (crossMassInt (fun _ ↦ 600) bCounter *ᵥ yv) -
          yv ⬝ᵥ ((crossMassInt (fun _ ↦ 600) bCounter)ᵀ *ᵥ αv) +
          yv ⬝ᵥ (stiffMatInt (fun _ ↦ 600) bCounter *ᵥ yv) := by
      rw [hessianSigmaBlock_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply,
        Pi.neg_apply, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
    have q2 : (Sum.elim αv yv) ⬝ᵥ
        (hessianLambdaBlock (fun _ ↦ 1) bCounter *ᵥ (Sum.elim αv yv)) =
        αv ⬝ᵥ (stiffMatFull (fun _ ↦ 1) bCounter *ᵥ αv) -
          αv ⬝ᵥ (crossJumpMat (fun _ ↦ 1) bCounter *ᵥ yv) -
          yv ⬝ᵥ ((crossJumpMat (fun _ ↦ 1) bCounter)ᵀ *ᵥ αv) := by
      rw [hessianLambdaBlock_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, Pi.add_apply,
        Pi.neg_apply, Pi.zero_apply, mul_add, mul_neg, mul_zero, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, Finset.sum_const_zero]
      ring
    have q3 : ξ ⬝ᵥ (hessianDiag0Block (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 600)
        fCounter 0 cCounter bCounter *ᵥ ξ) =
        (74529 : ℝ) * (cCounter 1 *
          diagSensitivity (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 600)
            fCounter 0 cCounter bCounter 0 * 74529) := by
      dsimp only [ξ]
      rw [hessianDiag0Block_def, Matrix.fromBlocks_mulVec]
      simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
        Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.zero_mulVec, Pi.zero_apply, add_zero, zero_add,
        mul_zero, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Fin.succ_zero_eq_one,
        Matrix.cons_val_zero]
      ring
    have hq22 : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ),
        αv ⬝ᵥ (M *ᵥ αv) =
          αv 0 * (M 0 0 * αv 0 + M 0 1 * αv 1) + αv 1 * (M 1 0 * αv 0 + M 1 1 * αv 1) :=
      fun M ↦ by simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hq21 : ∀ (B : Matrix (Fin 2) (Fin 1) ℝ),
        αv ⬝ᵥ (B *ᵥ yv) = αv 0 * (B 0 0 * yv 0) + αv 1 * (B 1 0 * yv 0) :=
      fun B ↦ by simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hq12 : ∀ (B : Matrix (Fin 2) (Fin 1) ℝ),
        yv ⬝ᵥ (Bᵀ *ᵥ αv) = yv 0 * (B 0 0 * αv 0 + B 1 0 * αv 1) :=
      fun B ↦ by simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hq11 : ∀ (S : Matrix (Fin 1) (Fin 1) ℝ),
        yv ⬝ᵥ (S *ᵥ yv) = yv 0 * (S 0 0 * yv 0) :=
      fun S ↦ by simp [dotProduct, Matrix.mulVec]
    rw [q1, q2, q3, hq22, hq22, hq21, hq21, hq12, hq12, hq11,
      hs00, hs01, hs10, hs11, hm00, hm01, hm10, hm11, hcm0, hcm1, hsi00, hcj0, hcj1, hdiag0, hc1]
    dsimp only [αv, yv]
    norm_num
  linarith

/-- Explicit `n = 1` counterexample showing that when `\tilde{h}_1^* = h_1^*` (`minAdjacentStep`
from Section 3.2, `main.tex`, lines 589–593) is used in place of `min(h_0^*, h_1^*)`, there exists
a smooth polynomial right-hand side `f ∈ C([0, 1])`, Neumann data `β`, strict interior knot
`b_1^* = 1/10 ∈ (0, 1)`, and nonzero weights `c^* = (-57/91, 67/91)` such that:
1. `u_n(·; θ^*)` is a global minimizer of `ritzFunctional` over `shallowReLUDirichletSet 1 0`
   (`isShallowRitzMinimizer`);
2. first-order stationarity `isStationaryParams` holds (`∇_c F(θ^*) = 0` and `∇_b F(θ^*) = 0`);
3. all interior ReLU weights are nonzero (`c_i^* ≠ 0`);
4. the literal diagonal-dominance inequality with `minAdjacentStep` holds strictly
   (`5311 / 819 > 50 / 9`);
5. yet the full Hessian `∇²_θ F(θ^*)` (`hessianFull`) is **not** positive definite. -/
theorem exists_minimizer_not_hessianFull_posDef_of_minAdjacentStep :
    ∃ (a a' r₁ r₂ f : ℝ → ℝ) (μ₀ r₀ α β : ℝ) (cStar : Fin 2 → ℝ) (bStar : Fin 1 → ℝ),
      ContinuousOn a (Set.Icc (0 : ℝ) 1) ∧ ContinuousOn a' (Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt a (a' x) x) ∧
      ContinuousOn r₁ (Set.Icc (0 : ℝ) 1) ∧ ContinuousOn r₂ (Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn f (Set.Icc (0 : ℝ) 1) ∧ 0 < μ₀ ∧ 0 ≤ r₀ ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), μ₀ ≤ a x) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ r₁ x) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), r₀ ≤ r₂ x) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        r₀ ≤ hessianWeight r₁ r₂ α cStar bStar x) ∧
      Order.IsStrictIntervalSubdivision (mkKnotVec bStar) 0 1 ∧
      isShallowRitzMinimizer 1 a r₁ r₂ f α β (paramReLU α cStar bStar) ∧
      isStationaryParams a r₁ r₂ f α β cStar bStar ∧
      (∀ i : Fin 1, cStar i.succ ≠ 0) ∧
      (∀ i : Fin 1,
        a (bStar i) ^ 2 / (2 * μ₀) *
            (1 / cellStepFull bStar i.castSucc + 1 / cellStepFull bStar i.succ) <
          diagSensitivity a' r₁ r₂ f α cStar bStar i / cStar i.succ +
            r₀ * minAdjacentStep bStar i / 24) ∧
      ¬ (hessianFull a a' r₁ r₂ f α β cStar bStar).PosDef := by
  have hf_cont : Continuous fCounter := by unfold fCounter gDeriv2Counter; fun_prop
  have hstat := isStationaryParams_of_isShallowRitzMinimizer
    continuousOn_const continuousOn_const continuousOn_const hf_cont.continuousOn
    0 βCounter hb_bCounter isShallowRitzMinimizer_counter
  have hc_ne : ∀ i : Fin 1, cCounter i.succ ≠ 0 := by
    intro i; fin_cases i; dsimp only [cCounter]; norm_num
  have hk0 : mkKnotVec bCounter (0 : Fin 2).castSucc = 0 := mkKnot_c0 bCounter
  have hk1 : mkKnotVec bCounter (1 : Fin 2).castSucc = 1 / 10 := mkKnot_int bCounter 0
  have hk2 : mkKnotVec bCounter (1 : Fin 2).succ = 1 := mkKnot_end bCounter
  have hcond_minAdj : ∀ i : Fin 1,
      (1 : ℝ) ^ 2 / (2 * 1) *
          (1 / cellStepFull bCounter i.castSucc + 1 / cellStepFull bCounter i.succ) <
        diagSensitivity (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 600) fCounter 0 cCounter bCounter i /
          cCounter i.succ +
        600 * minAdjacentStep bCounter i / 24 := by
    have hs0 : cellStepFull bCounter 0 = 1 / 10 := by
      rw [cellStepFull_def, show (0 : Fin 2).succ = (1 : Fin 2).castSucc from rfl, hk1, hk0]
      norm_num
    have hs1 : cellStepFull bCounter 1 = 9 / 10 := by
      rw [cellStepFull_def, hk2, hk1]; norm_num
    have hmadj : minAdjacentStep bCounter 0 = 9 / 10 := by
      rw [minAdjacentStep_def]; simp [hs1]
    have hb0 : bCounter 0 = 1 / 10 := rfl
    have hc1 : cCounter 1 = 67 / 91 := rfl
    have hu_b0 : FreeKnotSpline.reluExpansion (mkKnotVec bCounter) (mkCoeffVec 0 cCounter)
        (1 / 10) = -57 / 910 := by
      rw [FreeKnotSpline.reluExpansion_eq_add_sum, Fin.sum_univ_two, mkCoeffVec_zero,
        mkCoeffVec_succ, mkCoeffVec_succ]
      have hc0 : cCounter 0 = -57 / 91 := rfl
      rw [hk0, hk1, hc0, hc1, sub_zero, sub_self, FreeKnotSpline.relu_of_nonneg (by norm_num),
        FreeKnotSpline.relu_of_nonneg le_rfl]
      norm_num
    intro i; fin_cases i
    simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one, hs0, hs1, hmadj,
      diagSensitivity_apply, reactionHat_apply, zero_mul, sub_zero, zero_add, hb0, hc1, hu_b0]
    unfold fCounter gDeriv2Counter
    norm_num
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 600, fCounter, 1, 600, 0, βCounter,
    cCounter, bCounter, continuousOn_const, continuousOn_const,
    fun x _ ↦ hasDerivAt_const x 1, continuousOn_const, continuousOn_const, hf_cont.continuousOn,
    zero_lt_one, by norm_num,
    Filter.Eventually.of_forall fun _ ↦ le_rfl,
    Filter.Eventually.of_forall fun _ ↦ le_rfl,
    Filter.Eventually.of_forall fun _ ↦ le_rfl,
    Filter.Eventually.of_forall fun _ ↦ by rw [hessianWeight_apply]; norm_num,
    hb_bCounter, isShallowRitzMinimizer_counter, hstat, hc_ne, hcond_minAdj,
    not_posDef_hessianFull_counter⟩

/-- Formal refutation of full-Hessian positive definiteness under the unsymmetric first-cell step
size `minAdjacentStep` (`\tilde{h}_1^* = h_1^*`): the diagonal-dominance inequality with
`minAdjacentStep bStar i` in place of
`min (cellStepFull bStar i.castSucc) (cellStepFull bStar i.succ)` does not imply
`(hessianFull ...).PosDef`, even for smooth PDE data at a strict interior-knot global minimizer of
`ritzFunctional` over `shallowReLUDirichletSet n α`. -/
theorem not_hessianFull_posDef_of_minAdjacentStep_diag_dominance :
    ¬ (∀ (n : ℕ) (a a' r₁ r₂ f : ℝ → ℝ) (μ₀ r₀ α β : ℝ)
        (cStar : Fin (n + 1) → ℝ) (bStar : Fin n → ℝ),
        ContinuousOn a (Set.Icc (0 : ℝ) 1) → ContinuousOn a' (Set.Icc (0 : ℝ) 1) →
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt a (a' x) x) →
        ContinuousOn r₁ (Set.Icc (0 : ℝ) 1) → ContinuousOn r₂ (Set.Icc (0 : ℝ) 1) →
        ContinuousOn f (Set.Icc (0 : ℝ) 1) → 0 < μ₀ → 0 ≤ r₀ →
        (∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), μ₀ ≤ a x) →
        (∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ r₁ x) →
        (∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), r₀ ≤ r₂ x) →
        (∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
          r₀ ≤ hessianWeight r₁ r₂ α cStar bStar x) →
        Order.IsStrictIntervalSubdivision (mkKnotVec bStar) 0 1 →
        isShallowRitzMinimizer n a r₁ r₂ f α β (paramReLU α cStar bStar) →
        isStationaryParams a r₁ r₂ f α β cStar bStar →
        (∀ i : Fin n, cStar i.succ ≠ 0) →
        (∀ i : Fin n,
          a (bStar i) ^ 2 / (2 * μ₀) *
              (1 / cellStepFull bStar i.castSucc + 1 / cellStepFull bStar i.succ) <
            diagSensitivity a' r₁ r₂ f α cStar bStar i / cStar i.succ +
              r₀ * minAdjacentStep bStar i / 24) →
        (hessianFull a a' r₁ r₂ f α β cStar bStar).PosDef) := by
  intro hall
  obtain ⟨a, a', r₁, r₂, f, μ₀, r₀, α, β, cStar, bStar, ha, ha', hda, hr₁, hr₂, hf,
    hμ₀, hr₀, ha_lb, hr₁_lb, hr₂_lb, hr_lb, hb, hmin, hstat, hc, hcond, hnot⟩ :=
    exists_minimizer_not_hessianFull_posDef_of_minAdjacentStep
  exact hnot (hall 1 a a' r₁ r₂ f μ₀ r₀ α β cStar bStar ha ha' hda hr₁ hr₂ hf
    hμ₀ hr₀ ha_lb hr₁_lb hr₂_lb hr_lb hb hmin hstat hc hcond)

end Papers.arxiv_2610_17553
