module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Eilyan Bitar, "Wasserstein
   Distributionally Robust Risk-Sensitive Estimation via Conditional Value-at-Risk",
   arXiv:2604.18546 (v2), https://arxiv.org/abs/2604.18546. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18546.WassersteinDuality

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Strong Duality for Worst-Case CVaR over Type-2 Wasserstein Balls

Formalization of Theorem 1 (`\label{thm:cvar_dual}`) of Feras Al Taha and Eilyan Bitar,
*Wasserstein Distributionally Robust Risk-Sensitive Estimation via Conditional Value-at-Risk*
(`arXiv:2604.18546v2`):

1. **Conjugate envelope and dual objective**: `dualConjugatePhi ℓ τ γ z` representing
   `\phi(\tau, \gamma, z) := \sup_{v \in \mathbb{R}^d}`
   `\{ (\ell(v) - \tau)_+ - \gamma \|v - z\|^2 \}`
   in `EReal`, and `cvarDualObj P₀ r α ℓ τ γ` representing
   `\tau + \alpha^{-1} (\gamma r^2 + \mathbb{E}_{P_0}[\phi(\tau, \gamma, z)])`.
2. **Weak duality (`cvar_le_cvarDualObj`, `worstCaseCVaR_le_cvarDualObj`)**: for any
   `P ∈ wasserstein2Ball P₀ r`, `τ ∈ ℝ`, and `γ ≥ 0`, `CVaR_P^α(ℓ)` is bounded above by the
   dual objective `cvarDualObj P₀ r α ℓ τ γ`.
3. **Strong duality (`cvar_strong_duality`)**: for `r > 0`, `α ∈ (0, 1]`, and any loss `ℓ`
   satisfying Assumption 1 (`\label{ass:obj}`),
   `\sup_{P \in \mathcal{P}} \mathrm{CVaR}_P^\alpha(\ell(\bm{z})) =`
   `\inf_{\tau \in \mathbb{R}, \gamma \ge 0}`
   `\{ \tau + \alpha^{-1} (\gamma r^2 + \mathbb{E}_{P_0}[\phi(\tau, \gamma, \bm{z})]) \}`.

## Main declarations

- `Papers.«arxiv-2604.18546».dualConjugatePhi`, `Papers.«arxiv-2604.18546».cvarDualObj`.
- `Papers.«arxiv-2604.18546».cvar_le_cvarDualObj`,
  `Papers.«arxiv-2604.18546».worstCaseCVaR_le_cvarDualObj`.
- `Papers.«arxiv-2604.18546».cvar_strong_duality`.

## Source correspondence

Source file: `Reformulation.tex` (`\label{sec:strong_dual}`):

- Equation `\eqref{eq:zeta}` (`Reformulation.tex:17-20`): `dualConjugatePhi`.
- Theorem 1 (`\label{thm:cvar_dual}`, `Reformulation.tex:12-21`): `cvarDualObj`,
  `cvar_strong_duality`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_18546

/-! ### 1. Conjugate envelope `ϕ(τ, γ, z)` and weak duality -/

section DualDefinitions

/-- Conjugate-type Moreau envelope `ϕ(τ, γ, z) := sup_{v ∈ ℝ^d} { (ℓ(v) - τ)_+ - γ ‖v - z‖^2 }`
in `EReal` appearing in Theorem 1 (`\label{eq:zeta}`). -/
def dualConjugatePhi {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (τ γ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EReal :=
  ⨆ v : EuclideanSpace ℝ (Fin d), ((max (ℓ v - τ) 0 - γ * ‖v - z‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `dualConjugatePhi`. -/
theorem dualConjugatePhi_def {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (τ γ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    dualConjugatePhi ℓ τ γ z =
      ⨆ v : EuclideanSpace ℝ (Fin d), ((max (ℓ v - τ) 0 - γ * ‖v - z‖ ^ 2 : ℝ) : EReal) :=
  rfl

/-- `dualConjugatePhi ℓ τ γ z` is nonnegative in `EReal` (witnessed at `v = z`). -/
theorem dualConjugatePhi_nonneg {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (τ γ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    (0 : EReal) ≤ dualConjugatePhi ℓ τ γ z := by
  refine le_iSup_of_le z ?_
  simp

/-- `z ↦ dualConjugatePhi ℓ τ γ z` is lower semicontinuous as a pointwise supremum of continuous
functions. -/
theorem lowerSemicontinuous_dualConjugatePhi {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ γ : ℝ) :
    LowerSemicontinuous (dualConjugatePhi ℓ τ γ) := by
  refine lowerSemicontinuous_iSup fun v ↦ ?_
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
      ((max (ℓ v - τ) 0 - γ * ‖v - z‖ ^ 2 : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp
      (continuous_const.sub
        (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)))
  exact hcont.lowerSemicontinuous

/-- `z ↦ dualConjugatePhi ℓ τ γ z` is Borel measurable for any function `ℓ : ℝ^d → ℝ`. -/
theorem measurable_dualConjugatePhi {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (τ γ : ℝ) :
    Measurable (dualConjugatePhi ℓ τ γ) :=
  (lowerSemicontinuous_dualConjugatePhi ℓ τ γ).measurable

/-- Dual objective `τ + α⁻¹ * (γ * r ^ 2 + E_{P₀}[ϕ(τ, γ, z)])` in `EReal` appearing on the
right-hand side of Theorem 1 (`\label{eq:strong_duality}`). -/
def cvarDualObj {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (r α : ℝ)
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (τ γ : ℝ) : EReal :=
  (τ : EReal) + ((α⁻¹ : ℝ) : EReal) *
    (((γ * r ^ 2 : ℝ) : EReal) +
      ((∫⁻ z, (dualConjugatePhi ℓ τ γ z).toENNReal ∂P₀ : ℝ≥0∞) : EReal))

/-- Definitional unfolding of `cvarDualObj`. -/
theorem cvarDualObj_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (r α : ℝ)
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (τ γ : ℝ) :
    cvarDualObj P₀ r α ℓ τ γ =
      (τ : EReal) + ((α⁻¹ : ℝ) : EReal) *
        (((γ * r ^ 2 : ℝ) : EReal) +
          ((∫⁻ z, (dualConjugatePhi ℓ τ γ z).toENNReal ∂P₀ : ℝ≥0∞) : EReal)) :=
  rfl

private lemma toENNReal_add_of_nonneg {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b).toENNReal = a.toENNReal + b.toENNReal := by
  have ha_bot : a ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) ha).ne'
  have hb_bot : b ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) hb).ne'
  by_cases ha_top : a = ⊤
  · rw [ha_top, EReal.top_add_of_ne_bot hb_bot]
    simp
  · by_cases hb_top : b = ⊤
    · rw [hb_top, EReal.add_top_of_ne_bot ha_bot]
      simp
    · have ha_eq : a = ((a.toReal : ℝ) : EReal) := (EReal.coe_toReal ha_top ha_bot).symm
      have hb_eq : b = ((b.toReal : ℝ) : EReal) := (EReal.coe_toReal hb_top hb_bot).symm
      rw [ha_eq, hb_eq, ← EReal.coe_add, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
        EReal.real_coe_toENNReal,
        ENNReal.ofReal_add (EReal.toReal_nonneg ha) (EReal.toReal_nonneg hb)]

private lemma ereal_coe_mul_le_coe_mul {c : ℝ} (hc : 0 ≤ c) {a b : EReal} (hab : a ≤ b) :
    ((c : ℝ) : EReal) * a ≤ ((c : ℝ) : EReal) * b := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · induction a using EReal.rec with
    | bot => rw [EReal.coe_mul_bot_of_pos hc_pos]; exact bot_le
    | coe r =>
        induction b using EReal.rec with
        | bot => exact absurd hab (not_le_of_gt (EReal.bot_lt_coe r))
        | coe s =>
            rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
            exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hab) hc
        | top => rw [EReal.coe_mul_top_of_pos hc_pos]; exact le_top
    | top =>
        have hb_top : b = ⊤ := top_unique hab
        rw [hb_top]

private lemma ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + (ε : EReal)) :
    a ≤ b := by
  induction b using EReal.rec with
  | bot =>
      simpa using h 1 zero_lt_one
  | coe r =>
      induction a using EReal.rec with
      | bot => exact bot_le
      | coe s =>
          rw [EReal.coe_le_coe_iff]
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          have h1 := h ε hε
          rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
          exact h1
      | top =>
          have h1 := h 1 zero_lt_one
          rw [← EReal.coe_add] at h1
          exact absurd h1 (not_le_of_gt (EReal.coe_lt_top (r + 1)))
  | top => exact le_top

/-- **Weak duality for a single distribution `P ∈ wasserstein2Ball P₀ r`**: for `0 ≤ r`,
`α ∈ (0, 1]`, any Borel measurable `ℓ` integrable under `P`, `τ ∈ ℝ`, and `0 ≤ γ`,
`CVaR_P^α(ℓ)` is bounded above by `cvarDualObj P₀ r α ℓ τ γ`. -/
theorem cvar_le_cvarDualObj {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ} (hr : 0 ≤ r) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ_meas : Measurable ℓ)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : P ∈ wasserstein2Ball P₀ r)
    (hℓ_int : Integrable ℓ P) (τ γ : ℝ) (hγ : 0 ≤ γ) :
    ((cvar P α ℓ : ℝ) : EReal) ≤ cvarDualObj P₀ r α ℓ τ γ := by
  have : IsProbabilityMeasure P := hP.1.1
  have : IsProbabilityMeasure P₀ := hP₀.1
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ (dualConjugatePhi ℓ τ γ z).toENNReal
  have hΦ_meas : Measurable Φ := (measurable_dualConjugatePhi ℓ τ γ).ereal_toENNReal
  have hint_pos : Integrable (fun x ↦ max (ℓ x - τ) 0) P :=
    (hℓ_int.sub (integrable_const τ)).sup (integrable_const 0)
  have hlint_bound :
      ENNReal.ofReal (∫ x, max (ℓ x - τ) 0 ∂P) ≤
        (∫⁻ y, Φ y ∂P₀) + ENNReal.ofReal (γ * r ^ 2) := by
    by_cases hΦ_top : (∫⁻ y, Φ y ∂P₀) = ⊤
    · rw [hΦ_top, top_add]
      exact le_top
    · have hcoupling : ∀ π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
          TauCeti.IsCoupling π P P₀ →
          ENNReal.ofReal (∫ x, max (ℓ x - τ) 0 ∂P) ≤
            (∫⁻ y, Φ y ∂P₀) + ENNReal.ofReal γ * ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π := by
        intro π hπ
        have hpt : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (max (ℓ z.1 - τ) 0) ≤ Φ z.2 + ENNReal.ofReal (γ * ‖z.1 - z.2‖ ^ 2) := by
          intro z
          have h1 : ((max (ℓ z.1 - τ) 0 - γ * ‖z.1 - z.2‖ ^ 2 : ℝ) : EReal) ≤
              dualConjugatePhi ℓ τ γ z.2 :=
            le_iSup (fun v ↦ ((max (ℓ v - τ) 0 - γ * ‖v - z.2‖ ^ 2 : ℝ) : EReal)) z.1
          have h2 : ((max (ℓ z.1 - τ) 0 : ℝ) : EReal) ≤
              dualConjugatePhi ℓ τ γ z.2 + ((γ * ‖z.1 - z.2‖ ^ 2 : ℝ) : EReal) := by
            calc ((max (ℓ z.1 - τ) 0 : ℝ) : EReal)
                = ((max (ℓ z.1 - τ) 0 - γ * ‖z.1 - z.2‖ ^ 2 : ℝ) : EReal) +
                    ((γ * ‖z.1 - z.2‖ ^ 2 : ℝ) : EReal) := by
                  rw [← EReal.coe_add, sub_add_cancel]
              _ ≤ dualConjugatePhi ℓ τ γ z.2 + ((γ * ‖z.1 - z.2‖ ^ 2 : ℝ) : EReal) :=
                  add_le_add h1 le_rfl
          have h3 := EReal.toENNReal_le_toENNReal h2
          rw [EReal.real_coe_toENNReal,
            toENNReal_add_of_nonneg (dualConjugatePhi_nonneg ℓ τ γ z.2)
              (EReal.coe_nonneg.mpr (mul_nonneg hγ (sq_nonneg _))),
            EReal.real_coe_toENNReal] at h3
          exact h3
        have hmono := lintegral_mono (μ := π) hpt
        have hlhs : ∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (max (ℓ z.1 - τ) 0) ∂π =
            ENNReal.ofReal (∫ x, max (ℓ x - τ) 0 ∂P) := by
          have hm1 : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal (max (ℓ x - τ) 0) :=
            ENNReal.measurable_ofReal.comp ((hℓ_meas.sub measurable_const).max measurable_const)
          have hfst : Measure.map Prod.fst π = P := hπ.1
          rw [← lintegral_map (f := fun x ↦ ENNReal.ofReal (max (ℓ x - τ) 0)) hm1 measurable_fst,
            hfst,
            ← ofReal_integral_eq_lintegral_ofReal hint_pos (ae_of_all P fun _ ↦ le_max_right _ _)]
        have hrhs : ∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (Φ z.2 + ENNReal.ofReal (γ * ‖z.1 - z.2‖ ^ 2)) ∂π =
            (∫⁻ y, Φ y ∂P₀) + ENNReal.ofReal γ * ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π := by
          have hm2 : Measurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) :=
            ENNReal.measurable_ofReal.comp ((measurable_fst.sub measurable_snd).norm.pow_const 2)
          have hm3 : Measurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal (γ * ‖z.1 - z.2‖ ^ 2) :=
            ENNReal.measurable_ofReal.comp
              (measurable_const.mul ((measurable_fst.sub measurable_snd).norm.pow_const 2))
          have hsnd : Measure.map Prod.snd π = P₀ := hπ.2
          rw [lintegral_add_right' _ hm3.aemeasurable,
            ← lintegral_map (f := Φ) hΦ_meas measurable_snd, hsnd]
          congr 1
          simp_rw [ENNReal.ofReal_mul hγ]
          exact lintegral_const_mul _ hm2
        rwa [hlhs, hrhs] at hmono
      rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · have h0 := hcoupling (P.prod P₀) (TauCeti.isCoupling_prod P P₀)
        simpa using h0
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        let γ_nn : ℝ≥0 := ⟨γ, hγ⟩
        have hγ_nn : 0 < γ_nn := hγ_pos
        let ε' : ℝ≥0 := ε / γ_nn
        have hε' : 0 < ε' := div_pos hε hγ_nn
        have hw_le : wasserstein2DistSq P P₀ ≤ ENNReal.ofReal (r ^ 2) := by
          rw [wasserstein2DistSq_eq_wassersteinEDist_sq, ENNReal.ofReal_pow hr 2]
          exact pow_le_pow_left₀ zero_le hP.2 2
        have hw_lt : wasserstein2DistSq P P₀ < ENNReal.ofReal (r ^ 2) + (ε' : ℝ≥0∞) :=
          hw_le.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.coe_pos.mpr hε').ne')
        rw [wasserstein2DistSq_def, iInf_lt_iff] at hw_lt
        obtain ⟨π, hπ_lt⟩ := hw_lt
        rw [iInf_lt_iff] at hπ_lt
        obtain ⟨hπ, hcost_lt⟩ := hπ_lt
        have hc := hcoupling π hπ
        have hmul : ENNReal.ofReal γ * ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π ≤
            ENNReal.ofReal (γ * r ^ 2) + (ε : ℝ≥0∞) := by
          calc ENNReal.ofReal γ * ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π
              ≤ ENNReal.ofReal γ * (ENNReal.ofReal (r ^ 2) + (ε' : ℝ≥0∞)) :=
                mul_le_mul_of_nonneg_left hcost_lt.le zero_le
            _ = ENNReal.ofReal γ * ENNReal.ofReal (r ^ 2) + ENNReal.ofReal γ * (ε' : ℝ≥0∞) :=
                mul_add _ _ _
            _ = ENNReal.ofReal (γ * r ^ 2) + (ε : ℝ≥0∞) := by
                have hγ_eq : ENNReal.ofReal γ = (γ_nn : ℝ≥0∞) :=
                  ENNReal.ofReal_coe_nnreal (p := γ_nn)
                rw [← ENNReal.ofReal_mul hγ, hγ_eq, ← ENNReal.coe_mul,
                  mul_div_cancel₀ _ hγ_nn.ne']
        calc ENNReal.ofReal (∫ x, max (ℓ x - τ) 0 ∂P)
            ≤ (∫⁻ y, Φ y ∂P₀) + ENNReal.ofReal γ * ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π := hc
          _ ≤ (∫⁻ y, Φ y ∂P₀) + (ENNReal.ofReal (γ * r ^ 2) + (ε : ℝ≥0∞)) :=
              add_le_add le_rfl hmul
          _ = (∫⁻ y, Φ y ∂P₀) + ENNReal.ofReal (γ * r ^ 2) + (ε : ℝ≥0∞) :=
              (add_assoc _ _ _).symm
  have hereal := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlint_bound
  have hmax_int : max (∫ x, max (ℓ x - τ) 0 ∂P) 0 = ∫ x, max (ℓ x - τ) 0 ∂P :=
    max_eq_left (integral_nonneg fun _ ↦ le_max_right _ _)
  rw [EReal.coe_ennreal_ofReal, hmax_int, EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg hγ (sq_nonneg r))] at hereal
  have hmul_ereal := ereal_coe_mul_le_coe_mul (inv_nonneg.mpr hα0.le) hereal
  have hadd_ereal := add_le_add (le_refl (τ : EReal)) hmul_ereal
  rw [← EReal.coe_mul, ← EReal.coe_add, add_comm (((∫⁻ y, Φ y ∂P₀ : ℝ≥0∞) : EReal))] at hadd_ereal
  exact (EReal.coe_le_coe_iff.mpr (cvar_le_obj hℓ_int hα0 hα1 τ)).trans hadd_ereal

private lemma worstCaseCVaR_bddAbove {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {r α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : SatisfiesAssumption1 P₀ r ℓ) :
    BddAbove ((fun P ↦ cvar P α ℓ) '' wasserstein2Ball P₀ r) := by
  obtain ⟨Mpos, hMpos⟩ := hℓ.bddAbove_integral_posPart
  refine ⟨α⁻¹ * Mpos, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have : IsProbabilityMeasure P := hP.1.1
  have h1 := cvar_le_obj (hℓ.integrable hP) hα0 hα1 0
  simp only [sub_zero, zero_add] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (hMpos ⟨P, hP, rfl⟩) (inv_nonneg.mpr hα0.le))

/-- **Weak duality for worst-case CVaR**: under Assumption 1, `worstCaseCVaR P₀ r α ℓ` is bounded
above by `cvarDualObj P₀ r α ℓ τ γ` for all `τ ∈ ℝ` and `0 ≤ γ`. -/
theorem worstCaseCVaR_le_cvarDualObj {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ} (hr : 0 ≤ r) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : SatisfiesAssumption1 P₀ r ℓ)
    (τ γ : ℝ) (hγ : 0 ≤ γ) :
    ((worstCaseCVaR P₀ r α ℓ : ℝ) : EReal) ≤ cvarDualObj P₀ r α ℓ τ γ := by
  let D : EReal := cvarDualObj P₀ r α ℓ τ γ
  change ((worstCaseCVaR P₀ r α ℓ : ℝ) : EReal) ≤ D
  by_cases htop : D = ⊤
  · rw [htop]; exact le_top
  · have hP₀_mem : P₀ ∈ wasserstein2Ball P₀ r := self_mem_wasserstein2Ball hP₀ r
    have h0 := cvar_le_cvarDualObj hP₀ hr hα0 hα1 hℓ.measurable hP₀_mem (hℓ.integrable hP₀_mem)
      τ γ hγ
    have hbot : D ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _) h0).ne'
    have hD_eq : D = ((D.toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
    rw [hD_eq, EReal.coe_le_coe_iff, worstCaseCVaR_def]
    refine csSup_le ⟨cvar P₀ α ℓ, P₀, hP₀_mem, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    have hP_le := cvar_le_cvarDualObj hP₀ hr hα0 hα1 hℓ.measurable hP (hℓ.integrable hP) τ γ hγ
    change ((cvar P α ℓ : ℝ) : EReal) ≤ D at hP_le
    rw [hD_eq, EReal.coe_le_coe_iff] at hP_le
    exact hP_le

end DualDefinitions

/-! ### 2. Strong duality for `α = 1` and `0 < α < 1` (Theorem 1) -/

section StrongDualityProof

private lemma cvar_strong_duality_alpha_one {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ} (hr : 0 < r)
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : SatisfiesAssumption1 P₀ r ℓ) :
    ⨅ (τ : ℝ) (γ : ℝ) (_ : 0 ≤ γ), cvarDualObj P₀ r 1 ℓ τ γ ≤
      ((worstCaseCVaR P₀ r 1 ℓ : ℝ) : EReal) := by
  have : IsProbabilityMeasure P₀ := hP₀.1
  have hP₀_mem : P₀ ∈ wasserstein2Ball P₀ r := self_mem_wasserstein2Ball hP₀ r
  have hℓ_P₀ : Integrable ℓ P₀ := hℓ.integrable hP₀_mem
  have hworst : worstCaseCVaR P₀ r 1 ℓ =
      sSup ((fun P ↦ ∫ z, ℓ z ∂P) '' wasserstein2Ball P₀ r) := by
    rw [worstCaseCVaR_def]
    congr 1
    exact Set.image_congr fun P hP ↦
      have : IsProbabilityMeasure P := hP.1.1
      cvar_one_eq_integral (hℓ.integrable hP)
  have hbdd_int : BddAbove ((fun P ↦ ∫ z, ℓ z ∂P) '' wasserstein2Ball P₀ r) := by
    obtain ⟨Mpos, hMpos⟩ := hℓ.bddAbove_integral_posPart
    refine ⟨Mpos, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hP.1.1
    exact (integral_mono (hℓ.integrable hP) ((hℓ.integrable hP).sup (integrable_const 0))
      fun z ↦ le_max_left _ _).trans (hMpos ⟨P, hP, rfl⟩)
  rw [hworst]
  obtain ⟨γ, hγ, hbound⟩ := exists_dual_le_sSup_integral_wasserstein2Ball hP₀ hr
    hℓ.upperSemicontinuous (fun P hP ↦ hℓ.integrable hP) hbdd_int
  let Δ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦
    ((⨆ v : EuclideanSpace ℝ (Fin d),
      ((ℓ v - γ * ‖v - z‖ ^ 2 : ℝ) : EReal)) - (ℓ z : EReal)).toENNReal
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n z ↦ max (ℓ z) (-(n : ℝ))
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) P₀ := fun n ↦
    hℓ_P₀.aestronglyMeasurable.sup aestronglyMeasurable_const
  have hg_bound : ∀ n : ℕ, ∀ᵐ z ∂P₀, ‖g n z‖ ≤ ‖ℓ z‖ := fun n ↦
    ae_of_all P₀ fun z ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp only [g]
      rcases le_or_gt (-(n : ℝ)) (ℓ z) with hle | hlt
      · rw [max_eq_left hle]
      · rw [max_eq_right hlt.le, abs_neg, Nat.abs_cast]
        have hpos : (n : ℝ) < -ℓ z := by linarith
        exact hpos.le.trans (neg_le_abs (ℓ z))
  have hg_tendsto : ∀ᵐ z ∂P₀, Tendsto (fun n : ℕ ↦ g n z) atTop (𝓝 (ℓ z)) :=
    ae_of_all P₀ fun z ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (-ℓ z)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      exact max_eq_left (by linarith)
  have htend := tendsto_integral_of_dominated_convergence (fun z ↦ ‖ℓ z‖) hg_meas hℓ_P₀.norm
    hg_bound hg_tendsto
  refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  have hN_le : ∫ z, g N z ∂P₀ ≤ ∫ z, ℓ z ∂P₀ + ε := by
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hdual_N : cvarDualObj P₀ r 1 ℓ (-(N : ℝ)) γ ≤
      ((∫ z, g N z ∂P₀ : ℝ) : EReal) + ((∫⁻ z, Δ z ∂P₀ : ℝ≥0∞) : EReal) +
        ((γ * r ^ 2 : ℝ) : EReal) := by
    have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
        (dualConjugatePhi ℓ (-(N : ℝ)) γ z).toENNReal ≤
          ENNReal.ofReal (g N z + (N : ℝ)) + Δ z := by
      intro z
      have hψ_ge : (ℓ z : EReal) ≤
          ⨆ w : EuclideanSpace ℝ (Fin d), ((ℓ w - γ * ‖w - z‖ ^ 2 : ℝ) : EReal) := by
        refine le_iSup_of_le z ?_
        simp
      have hΔ_nn : (0 : EReal) ≤
          (⨆ w : EuclideanSpace ℝ (Fin d), ((ℓ w - γ * ‖w - z‖ ^ 2 : ℝ) : EReal)) -
            (ℓ z : EReal) := by
        generalize hW : (⨆ w : EuclideanSpace ℝ (Fin d),
          ((ℓ w - γ * ‖w - z‖ ^ 2 : ℝ) : EReal)) = W at hψ_ge ⊢
        induction W using EReal.rec with
        | bot => exact absurd hψ_ge (not_le_of_gt (EReal.bot_lt_coe _))
        | coe a =>
            rw [← EReal.coe_sub, EReal.coe_nonneg]
            exact sub_nonneg.mpr (EReal.coe_le_coe_iff.mp hψ_ge)
        | top => rw [EReal.top_sub_coe]; exact le_top
      have hgn_nn : 0 ≤ g N z + (N : ℝ) := by
        dsimp only [g]
        linarith [le_max_right (ℓ z) (-(N : ℝ))]
      have hsup_le : dualConjugatePhi ℓ (-(N : ℝ)) γ z ≤
          ((g N z + (N : ℝ) : ℝ) : EReal) +
            ((⨆ w : EuclideanSpace ℝ (Fin d), ((ℓ w - γ * ‖w - z‖ ^ 2 : ℝ) : EReal)) -
              (ℓ z : EReal)) := by
        refine iSup_le fun v ↦ ?_
        rcases le_or_gt 0 (ℓ v - (-(N : ℝ))) with hv | hv
        · rw [max_eq_left hv]
          have h1 : ((ℓ v - γ * ‖v - z‖ ^ 2 : ℝ) : EReal) ≤
              ⨆ w : EuclideanSpace ℝ (Fin d), ((ℓ w - γ * ‖w - z‖ ^ 2 : ℝ) : EReal) :=
            le_iSup (fun w ↦ ((ℓ w - γ * ‖w - z‖ ^ 2 : ℝ) : EReal)) v
          have h2 : ((ℓ v - γ * ‖v - z‖ ^ 2 : ℝ) : EReal) - (ℓ z : EReal) ≤
              (⨆ w : EuclideanSpace ℝ (Fin d), ((ℓ w - γ * ‖w - z‖ ^ 2 : ℝ) : EReal)) -
                (ℓ z : EReal) :=
            EReal.sub_le_sub h1 le_rfl
          have h3 : ((ℓ v - (-(N : ℝ)) - γ * ‖v - z‖ ^ 2 : ℝ) : EReal) ≤
              ((g N z + (N : ℝ) : ℝ) : EReal) +
                (((ℓ v - γ * ‖v - z‖ ^ 2 : ℝ) : EReal) - (ℓ z : EReal)) := by
            rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
            have hℓ_le_g : ℓ z ≤ g N z := le_max_left _ _
            linarith
          exact h3.trans (add_le_add le_rfl h2)
        · rw [max_eq_right hv.le]
          have h1 : ((0 - γ * ‖v - z‖ ^ 2 : ℝ) : EReal) ≤ ((g N z + (N : ℝ) : ℝ) : EReal) := by
            rw [EReal.coe_le_coe_iff]
            have : 0 ≤ γ * ‖v - z‖ ^ 2 := mul_nonneg hγ (sq_nonneg _)
            linarith
          calc ((0 - γ * ‖v - z‖ ^ 2 : ℝ) : EReal)
              ≤ ((g N z + (N : ℝ) : ℝ) : EReal) + 0 := by simpa using h1
            _ ≤ ((g N z + (N : ℝ) : ℝ) : EReal) +
                  ((⨆ w : EuclideanSpace ℝ (Fin d), ((ℓ w - γ * ‖w - z‖ ^ 2 : ℝ) : EReal)) -
                    (ℓ z : EReal)) :=
                add_le_add le_rfl hΔ_nn
      have hconv := EReal.toENNReal_le_toENNReal hsup_le
      rw [toENNReal_add_of_nonneg (EReal.coe_nonneg.mpr hgn_nn) hΔ_nn,
        EReal.real_coe_toENNReal] at hconv
      exact hconv
    have hgn_sup : Integrable (fun z ↦ g N z) P₀ := hℓ_P₀.sup (integrable_const _)
    have hgn_int : Integrable (fun z ↦ g N z + (N : ℝ)) P₀ :=
      hgn_sup.add (integrable_const _)
    have hgn_nn : ∀ z, 0 ≤ g N z + (N : ℝ) := fun z ↦ by
      dsimp only [g]; linarith [le_max_right (ℓ z) (-(N : ℝ))]
    have hlint_le : ∫⁻ z, (dualConjugatePhi ℓ (-(N : ℝ)) γ z).toENNReal ∂P₀ ≤
        ENNReal.ofReal ((∫ z, g N z ∂P₀) + (N : ℝ)) + ∫⁻ z, Δ z ∂P₀ := by
      have hm : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (g N z + (N : ℝ)) :=
        ENNReal.measurable_ofReal.comp ((hℓ.measurable.max measurable_const).add measurable_const)
      calc ∫⁻ z, (dualConjugatePhi ℓ (-(N : ℝ)) γ z).toENNReal ∂P₀
          ≤ ∫⁻ z, (ENNReal.ofReal (g N z + (N : ℝ)) + Δ z) ∂P₀ := lintegral_mono (μ := P₀) hpt
        _ = (∫⁻ z, ENNReal.ofReal (g N z + (N : ℝ)) ∂P₀) + ∫⁻ z, Δ z ∂P₀ :=
            lintegral_add_left hm _
        _ = ENNReal.ofReal (∫ z, (g N z + (N : ℝ)) ∂P₀) + ∫⁻ z, Δ z ∂P₀ := by
            rw [← ofReal_integral_eq_lintegral_ofReal hgn_int (ae_of_all P₀ hgn_nn)]
        _ = ENNReal.ofReal ((∫ z, g N z ∂P₀) + (N : ℝ)) + ∫⁻ z, Δ z ∂P₀ := by
            rw [integral_add hgn_sup (integrable_const _),
              integral_const, probReal_univ, one_smul]
    have hereal := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlint_le
    have hint_nn : 0 ≤ (∫ z, g N z ∂P₀) + (N : ℝ) := by
      have := integral_nonneg (μ := P₀) (f := fun z ↦ g N z + (N : ℝ)) (fun z ↦ hgn_nn z)
      rwa [integral_add hgn_sup (integrable_const _),
        integral_const, probReal_univ, one_smul] at this
    rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hint_nn] at hereal
    dsimp only [cvarDualObj]
    rw [inv_one, EReal.coe_one, one_mul]
    calc ((-(N : ℝ) : ℝ) : EReal) +
          (((γ * r ^ 2 : ℝ) : EReal) +
            ((∫⁻ z, (dualConjugatePhi ℓ (-(N : ℝ)) γ z).toENNReal ∂P₀ : ℝ≥0∞) : EReal))
        ≤ ((-(N : ℝ) : ℝ) : EReal) +
            (((γ * r ^ 2 : ℝ) : EReal) +
              ((((∫ z, g N z ∂P₀) + (N : ℝ) : ℝ) : EReal) +
                ((∫⁻ z, Δ z ∂P₀ : ℝ≥0∞) : EReal))) :=
          add_le_add le_rfl (add_le_add le_rfl hereal)
      _ = (((-(N : ℝ) : ℝ) : EReal) + (((∫ z, g N z ∂P₀) + (N : ℝ) : ℝ) : EReal)) +
            ((∫⁻ z, Δ z ∂P₀ : ℝ≥0∞) : EReal) + ((γ * r ^ 2 : ℝ) : EReal) := by
          ac_rfl
      _ = ((∫ z, g N z ∂P₀ : ℝ) : EReal) + ((∫⁻ z, Δ z ∂P₀ : ℝ≥0∞) : EReal) +
            ((γ * r ^ 2 : ℝ) : EReal) := by
          rw [← EReal.coe_add, add_comm (∫ z, g N z ∂P₀) (N : ℝ), neg_add_cancel_left]
  have hinf_le : ⨅ (τ : ℝ) (γ' : ℝ) (_ : 0 ≤ γ'), cvarDualObj P₀ r 1 ℓ τ γ' ≤
      cvarDualObj P₀ r 1 ℓ (-(N : ℝ)) γ :=
    iInf_le_of_le (-(N : ℝ)) (iInf_le_of_le γ (iInf_le_of_le hγ le_rfl))
  calc ⨅ (τ : ℝ) (γ' : ℝ) (_ : 0 ≤ γ'), cvarDualObj P₀ r 1 ℓ τ γ'
      ≤ cvarDualObj P₀ r 1 ℓ (-(N : ℝ)) γ := hinf_le
    _ ≤ ((∫ z, g N z ∂P₀ : ℝ) : EReal) + ((∫⁻ z, Δ z ∂P₀ : ℝ≥0∞) : EReal) +
          ((γ * r ^ 2 : ℝ) : EReal) := hdual_N
    _ ≤ ((∫ z, ℓ z ∂P₀ + ε : ℝ) : EReal) + ((∫⁻ z, Δ z ∂P₀ : ℝ≥0∞) : EReal) +
          ((γ * r ^ 2 : ℝ) : EReal) := by
        gcongr
    _ = (((∫ z, ℓ z ∂P₀ : ℝ) : EReal) + ((∫⁻ z, Δ z ∂P₀ : ℝ≥0∞) : EReal) +
          ((γ * r ^ 2 : ℝ) : EReal)) + (ε : EReal) := by
        rw [EReal.coe_add]
        ac_rfl
    _ ≤ ((sSup ((fun P ↦ ∫ z, ℓ z ∂P) '' wasserstein2Ball P₀ r) : ℝ) : EReal) + (ε : EReal) :=
        add_le_add hbound le_rfl

private lemma csInf_neg_image {s : Set ℝ} (hs : s.Nonempty) (hbdd : BddAbove s) :
    sInf (Neg.neg '' s) = -sSup s := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hge⟩ := exists_lt_of_lt_csSup hs (sub_one_lt (sSup s))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hy, hy_gt⟩ := exists_lt_of_lt_csSup hs (sub_lt_self (sSup s) hε)
    have hmem : -y ∈ Neg.neg '' s := ⟨y, hy, rfl⟩
    have hbdd_neg : BddBelow (Neg.neg '' s) := by
      obtain ⟨M, hM⟩ := hbdd
      exact ⟨-M, by rintro _ ⟨z, hz, rfl⟩; exact neg_le_neg (hM hz)⟩
    have hle := csInf_le hbdd_neg hmem
    linarith
  · refine le_csInf (hs.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (le_csSup hbdd hx)

private lemma csSup_neg_image {s : Set ℝ} (hs : s.Nonempty) (hbdd : BddBelow s) :
    sSup (Neg.neg '' s) = -sInf s := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (hs.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (csInf_le hbdd hx)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hy, hy_lt⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right (sInf s) hε)
    have hmem : -y ∈ Neg.neg '' s := ⟨y, hy, rfl⟩
    have hbdd_neg : BddAbove (Neg.neg '' s) := by
      obtain ⟨m, hm⟩ := hbdd
      exact ⟨-m, by rintro _ ⟨z, hz, rfl⟩; exact neg_le_neg (hm hz)⟩
    have hle := le_csSup hbdd_neg hmem
    linarith

private lemma abs_max_sub_max_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [max_eq_left ha, max_eq_left hb]
  · rw [max_eq_left ha, max_eq_right hb.le, sub_zero, abs_of_nonneg ha]
    exact (by linarith : a ≤ a - b).trans (le_abs_self _)
  · rw [max_eq_right ha.le, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
    exact (by linarith : b ≤ b - a).trans ((abs_sub_comm a b) ▸ le_abs_self (b - a))
  · rw [max_eq_right ha.le, max_eq_right hb.le, sub_self, abs_zero]
    exact abs_nonneg _

private lemma cvar_strong_duality_alpha_lt_one {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ}
    (hr : 0 < r) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : SatisfiesAssumption1 P₀ r ℓ) :
    ⨅ (τ : ℝ) (γ : ℝ) (_ : 0 ≤ γ), cvarDualObj P₀ r α ℓ τ γ ≤
      ((worstCaseCVaR P₀ r α ℓ : ℝ) : EReal) := by
  have : IsProbabilityMeasure P₀ := hP₀.1
  have hP₀_mem : P₀ ∈ wasserstein2Ball P₀ r := self_mem_wasserstein2Ball hP₀ r
  have hℓ_P₀ : Integrable ℓ P₀ := hℓ.integrable hP₀_mem
  obtain ⟨B, hB⟩ := hℓ.bddBelow_integral hP₀
  obtain ⟨Mpos, hMpos⟩ := hℓ.bddAbove_integral_posPart
  have hMpos_nn : 0 ≤ Mpos :=
    (integral_nonneg fun _ ↦ le_max_right _ _).trans (hMpos ⟨P₀, hP₀_mem, rfl⟩)
  let τ_lo : ℝ := min 0 ((B - Mpos) / (1 - α))
  let τ_hi : ℝ := max 0 (α⁻¹ * Mpos)
  let K : Set ℝ := Set.Icc τ_lo τ_hi
  have h0_K : (0 : ℝ) ∈ K := ⟨min_le_left _ _, le_max_left _ _⟩
  have hK_ne : K.Nonempty := ⟨0, h0_K⟩
  have hK_comp : IsCompact K := isCompact_Icc
  have hK_conv : Convex ℝ K := convex_Icc τ_lo τ_hi
  let gOf : Measure (EuclideanSpace ℝ (Fin d)) → ℝ → ℝ :=
    fun P τ ↦ τ + α⁻¹ * ∫ z, max (ℓ z - τ) 0 ∂P
  have hcvar_K : ∀ P ∈ wasserstein2Ball P₀ r, cvar P α ℓ = sInf (gOf P '' K) := by
    intro P hP
    have : IsProbabilityMeasure P := hP.1.1
    have hP_int : Integrable ℓ P := hℓ.integrable hP
    refine le_antisymm ?_ ?_
    · rw [cvar_def]
      exact csInf_le_csInf (bddBelow_cvar_range hP_int hα0 hα1.le) (hK_ne.image _)
        (Set.image_subset_range _ K)
    · rw [cvar_def]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨τ, rfl⟩
      by_cases hτ_K : τ ∈ K
      · exact csInf_le (bddBelow_cvar_range hP_int hα0 hα1.le |>.mono
          (Set.image_subset_range _ K)) ⟨τ, hτ_K, rfl⟩
      · have h0_le : gOf P 0 ≤ gOf P τ := by
          dsimp only [gOf]
          rw [zero_add]
          have h0_pos : ∫ z, max (ℓ z - 0) 0 ∂P ≤ Mpos := by
            simpa only [sub_zero] using hMpos ⟨P, hP, rfl⟩
          have h0_mul : α⁻¹ * ∫ z, max (ℓ z - 0) 0 ∂P ≤ α⁻¹ * Mpos :=
            mul_le_mul_of_nonneg_left h0_pos (inv_nonneg.mpr hα0.le)
          simp only [K, Set.mem_Icc, not_and_or, not_le] at hτ_K
          rcases hτ_K with hlt | hgt
          · have h1α : 0 < 1 - α := sub_pos.mpr hα1
            have hlt1 : τ < (B - Mpos) / (1 - α) := hlt.trans_le (min_le_right _ _)
            have hlt2 : τ * (1 - α) < B - Mpos := (lt_div_iff₀ h1α).mp hlt1
            have hint_sub : Integrable (fun z ↦ ℓ z - τ) P := hP_int.sub (integrable_const τ)
            have hint_max : Integrable (fun z ↦ max (ℓ z - τ) 0) P :=
              hint_sub.sup (integrable_const 0)
            have hge_sub : B - τ ≤ ∫ z, max (ℓ z - τ) 0 ∂P := by
              have h1 : B ≤ ∫ z, ℓ z ∂P := hB ⟨P, hP, rfl⟩
              have h2 : ∫ z, (ℓ z - τ) ∂P ≤ ∫ z, max (ℓ z - τ) 0 ∂P :=
                integral_mono hint_sub hint_max fun z ↦ le_max_left _ _
              rw [integral_sub hP_int (integrable_const τ), integral_const, probReal_univ,
                one_smul] at h2
              linarith
            have hge_obj : τ + α⁻¹ * (B - τ) ≤ τ + α⁻¹ * ∫ z, max (ℓ z - τ) 0 ∂P :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hge_sub (inv_nonneg.mpr hα0.le))
            have hgt_M : α⁻¹ * Mpos < τ + α⁻¹ * (B - τ) := by
              have hne : α ≠ 0 := hα0.ne'
              have hrew : τ + α⁻¹ * (B - τ) - α⁻¹ * Mpos = (B - Mpos - τ * (1 - α)) / α := by
                field_simp
                ring
              have hpos : 0 < (B - Mpos - τ * (1 - α)) / α := div_pos (by linarith) hα0
              linarith
            exact h0_mul.trans (hgt_M.le.trans hge_obj)
          · have hgt1 : α⁻¹ * Mpos < τ := (le_max_right _ _).trans_lt hgt
            have hnn : 0 ≤ α⁻¹ * ∫ z, max (ℓ z - τ) 0 ∂P :=
              mul_nonneg (inv_nonneg.mpr hα0.le) (integral_nonneg fun _ ↦ le_max_right _ _)
            linarith
        exact (csInf_le (bddBelow_cvar_range hP_int hα0 hα1.le |>.mono
          (Set.image_subset_range _ K)) ⟨0, h0_K, rfl⟩).trans h0_le
  let X : Set (ℝ → ℝ) := gOf '' wasserstein2Ball P₀ r
  have hX_ne : X.Nonempty := ⟨gOf P₀, P₀, hP₀_mem, rfl⟩
  have hX_conv : Convex ℝ X := by
    rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ a b ha hb hab
    have : IsProbabilityMeasure P₁ := hP₁.1.1
    have : IsProbabilityMeasure P₂ := hP₂.1.1
    let P := ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂
    refine ⟨P, convex_wasserstein2Ball hP₀ hP₁ hP₂ ha hb hab, ?_⟩
    funext τ
    have hint₁ : Integrable (fun z ↦ max (ℓ z - τ) 0) P₁ :=
      ((hℓ.integrable hP₁).sub (integrable_const τ)).sup (integrable_const 0)
    have hint₂ : Integrable (fun z ↦ max (ℓ z - τ) 0) P₂ :=
      ((hℓ.integrable hP₂).sub (integrable_const τ)).sup (integrable_const 0)
    have hint_P : ∫ z, max (ℓ z - τ) 0 ∂P =
        a * (∫ z, max (ℓ z - τ) 0 ∂P₁) + b * (∫ z, max (ℓ z - τ) 0 ∂P₂) := by
      dsimp only [P]
      rw [integral_add_measure (hint₁.smul_measure ENNReal.ofReal_ne_top)
        (hint₂.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
        ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gOf, hint_P]
    calc τ + α⁻¹ * (a * ∫ z, max (ℓ z - τ) 0 ∂P₁ + b * ∫ z, max (ℓ z - τ) 0 ∂P₂)
        = (a + b) * τ + α⁻¹ * (a * ∫ z, max (ℓ z - τ) 0 ∂P₁ + b * ∫ z, max (ℓ z - τ) 0 ∂P₂) := by
          rw [hab, one_mul]
      _ = a * (τ + α⁻¹ * ∫ z, max (ℓ z - τ) 0 ∂P₁) + b * (τ + α⁻¹ * ∫ z, max (ℓ z - τ) 0 ∂P₂) := by
          ring
  let L : (ℝ → ℝ) → ℝ → ℝ := fun g τ ↦ -g τ
  have hbdd_below : ∀ τ ∈ K, BddBelow ((fun g ↦ L g τ) '' X) := by
    intro τ _
    refine ⟨-(τ + α⁻¹ * (Mpos + max (-τ) 0)), ?_⟩
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    have : IsProbabilityMeasure P := hP.1.1
    have hP_int : Integrable ℓ P := hℓ.integrable hP
    have hP_pos : Integrable (fun z ↦ max (ℓ z) 0) P := hP_int.sup (integrable_const 0)
    have hpt : ∀ z, max (ℓ z - τ) 0 ≤ max (ℓ z) 0 + max (-τ) 0 := fun z ↦ by
      refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
      have : ℓ z - τ = ℓ z + (-τ) := sub_eq_add_neg _ _
      rw [this]
      exact add_le_add (le_max_left _ _) (le_max_left _ _)
    have hint_le : ∫ z, max (ℓ z - τ) 0 ∂P ≤ Mpos + max (-τ) 0 := by
      have hint_pos_sub : Integrable (fun z ↦ max (ℓ z - τ) 0) P :=
        (hP_int.sub (integrable_const τ)).sup (integrable_const 0)
      have hm := integral_mono hint_pos_sub (hP_pos.add (integrable_const (max (-τ) 0))) hpt
      dsimp only [Pi.add_apply] at hm
      rw [integral_add hP_pos (integrable_const _),
        integral_const, probReal_univ, one_smul] at hm
      linarith [hMpos ⟨P, hP, rfl⟩]
    dsimp only [L, gOf]
    have hmul : α⁻¹ * ∫ z, max (ℓ z - τ) 0 ∂P ≤ α⁻¹ * (Mpos + max (-τ) 0) :=
      mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hα0.le)
    linarith
  have hcont_x : ∀ τ ∈ K, ContinuousOn (fun g ↦ L g τ) X := fun τ _ ↦
    (continuous_apply τ).neg.continuousOn
  have hconv : ∀ τ ∈ K, ConvexOn ℝ X (fun g ↦ L g τ) := fun τ _ ↦
    (-LinearMap.proj (R := ℝ) (φ := fun _ : ℝ ↦ ℝ) τ).convexOn hX_conv
  have hcont_y : ∀ g ∈ X, ContinuousOn (fun τ ↦ L g τ) K := by
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hP.1.1
    have hP_int : Integrable ℓ P := hℓ.integrable hP
    refine Continuous.continuousOn ?_
    refine Continuous.neg (continuous_id.add (continuous_const.mul ?_))
    rw [Metric.continuous_iff]
    intro τ₀ ε hε
    refine ⟨ε, hε, fun τ hτ ↦ ?_⟩
    rw [Real.dist_eq] at hτ ⊢
    have hint₁ : Integrable (fun z ↦ max (ℓ z - τ) 0) P :=
      (hP_int.sub (integrable_const τ)).sup (integrable_const 0)
    have hint₀ : Integrable (fun z ↦ max (ℓ z - τ₀) 0) P :=
      (hP_int.sub (integrable_const τ₀)).sup (integrable_const 0)
    have hpt : ∀ z, |max (ℓ z - τ) 0 - max (ℓ z - τ₀) 0| ≤ |τ - τ₀| := fun z ↦ by
      have h1 := abs_max_sub_max_le (ℓ z - τ) (ℓ z - τ₀)
      have hsub : (ℓ z - τ) - (ℓ z - τ₀) = -(τ - τ₀) := by ring
      rwa [hsub, abs_neg] at h1
    calc |(∫ z, max (ℓ z - τ) 0 ∂P) - ∫ z, max (ℓ z - τ₀) 0 ∂P|
        = |∫ z, (max (ℓ z - τ) 0 - max (ℓ z - τ₀) 0) ∂P| := by rw [← integral_sub hint₁ hint₀]
      _ ≤ ∫ z, |max (ℓ z - τ) 0 - max (ℓ z - τ₀) 0| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, |τ - τ₀| ∂P :=
          integral_mono (hint₁.sub hint₀).abs (integrable_const _) hpt
      _ = |τ - τ₀| := by rw [integral_const, probReal_univ, one_smul]
      _ < ε := hτ
  have hconc : ∀ g ∈ X, ConcaveOn ℝ K (fun τ ↦ L g τ) := by
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hP.1.1
    have hP_int : Integrable ℓ P := hℓ.integrable hP
    have hconv_univ : ConvexOn ℝ Set.univ (gOf P) := by
      refine ⟨convex_univ, fun τ₁ _ τ₂ _ a b ha hb hab ↦ ?_⟩
      have hint₁ : Integrable (fun z ↦ max (ℓ z - τ₁) 0) P :=
        (hP_int.sub (integrable_const τ₁)).sup (integrable_const 0)
      have hint₂ : Integrable (fun z ↦ max (ℓ z - τ₂) 0) P :=
        (hP_int.sub (integrable_const τ₂)).sup (integrable_const 0)
      have hint_ab : Integrable (fun z ↦ max (ℓ z - (a * τ₁ + b * τ₂)) 0) P :=
        (hP_int.sub (integrable_const _)).sup (integrable_const 0)
      have hpt : ∀ z, max (ℓ z - (a * τ₁ + b * τ₂)) 0 ≤
          a • max (ℓ z - τ₁) 0 + b • max (ℓ z - τ₂) 0 := fun z ↦ by
        simp only [smul_eq_mul]
        refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
          (mul_nonneg hb (le_max_right _ _)))
        have hlin : ℓ z - (a * τ₁ + b * τ₂) = a * (ℓ z - τ₁) + b * (ℓ z - τ₂) := by
          calc ℓ z - (a * τ₁ + b * τ₂) = (a + b) * ℓ z - (a * τ₁ + b * τ₂) := by
                rw [hab, one_mul]
            _ = a * (ℓ z - τ₁) + b * (ℓ z - τ₂) := by ring
        rw [hlin]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
      have hm := integral_mono hint_ab ((hint₁.const_mul a).add (hint₂.const_mul b)) hpt
      dsimp only [Pi.add_apply] at hm
      rw [integral_add (hint₁.const_mul a) (hint₂.const_mul b), integral_const_mul,
        integral_const_mul] at hm
      simp only [smul_eq_mul, gOf]
      have hmul := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hα0.le)
      linarith
    exact (hconv_univ.subset (Set.subset_univ K) hK_conv).neg
  have hminimax := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
    hX_ne hK_ne hK_comp hbdd_below hcont_x hconv hcont_y hconc
  have hminimax_lhs : GameTheory.maximinValue X K L =
      -sInf ((fun τ ↦ sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r)) '' K) := by
    rw [GameTheory.maximinValue_def]
    have himg : (fun τ ↦ sInf ((fun g ↦ L g τ) '' X)) '' K =
        Neg.neg '' ((fun τ ↦ sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r)) '' K) := by
      ext y
      simp only [Set.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        refine ⟨τ, hτ, ?_⟩
        have hb : BddAbove ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r) := by
          obtain ⟨m, hm⟩ := hbdd_below τ hτ
          refine ⟨-m, ?_⟩
          rintro _ ⟨P, hP, rfl⟩
          exact le_neg.mp (by simpa [L] using hm ⟨gOf P, ⟨P, hP, rfl⟩, rfl⟩)
        have hneg_img : ((fun g ↦ L g τ) '' X) =
            Neg.neg '' ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r) := by
          ext z; simp only [X, L, Set.mem_image, exists_exists_and_eq_and]
        have hne : ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r).Nonempty :=
          ⟨gOf P₀ τ, P₀, hP₀_mem, rfl⟩
        rw [hneg_img, csInf_neg_image hne hb]
      · rintro ⟨τ, hτ, rfl⟩
        refine ⟨τ, hτ, ?_⟩
        have hb : BddAbove ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r) := by
          obtain ⟨m, hm⟩ := hbdd_below τ hτ
          refine ⟨-m, ?_⟩
          rintro _ ⟨P, hP, rfl⟩
          exact le_neg.mp (by simpa [L] using hm ⟨gOf P, ⟨P, hP, rfl⟩, rfl⟩)
        have hneg_img : ((fun g ↦ L g τ) '' X) =
            Neg.neg '' ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r) := by
          ext z; simp only [X, L, Set.mem_image, exists_exists_and_eq_and]
        have hne : ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r).Nonempty :=
          ⟨gOf P₀ τ, P₀, hP₀_mem, rfl⟩
        rw [hneg_img, csInf_neg_image hne hb]
    have hbdd_sup :
        BddAbove ((fun τ ↦ sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r)) '' K) := by
      refine ⟨τ_hi + α⁻¹ * (Mpos + max (-τ_lo) 0), ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      refine csSup_le ⟨gOf P₀ τ, P₀, hP₀_mem, rfl⟩ ?_
      rintro _ ⟨P, hP, rfl⟩
      obtain ⟨m, hm⟩ := hbdd_below τ hτ
      have : IsProbabilityMeasure P := hP.1.1
      have hP_int : Integrable ℓ P := hℓ.integrable hP
      have hP_pos : Integrable (fun z ↦ max (ℓ z) 0) P := hP_int.sup (integrable_const 0)
      have hpt : ∀ z, max (ℓ z - τ) 0 ≤ max (ℓ z) 0 + max (-τ) 0 := fun z ↦ by
        refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
        rw [sub_eq_add_neg]
        exact add_le_add (le_max_left _ _) (le_max_left _ _)
      have hint_le : ∫ z, max (ℓ z - τ) 0 ∂P ≤ Mpos + max (-τ) 0 := by
        have hint_pos_sub : Integrable (fun z ↦ max (ℓ z - τ) 0) P :=
          (hP_int.sub (integrable_const τ)).sup (integrable_const 0)
        have hm' := integral_mono hint_pos_sub (hP_pos.add (integrable_const (max (-τ) 0))) hpt
        dsimp only [Pi.add_apply] at hm'
        rw [integral_add hP_pos (integrable_const _),
          integral_const, probReal_univ, one_smul] at hm'
        linarith [hMpos ⟨P, hP, rfl⟩]
      have hneg_τ : max (-τ) 0 ≤ max (-τ_lo) 0 := max_le_max_right 0 (neg_le_neg hτ.1)
      have hmul := mul_le_mul_of_nonneg_left (hint_le.trans (add_le_add le_rfl hneg_τ))
        (inv_nonneg.mpr hα0.le)
      dsimp only [gOf]
      linarith [hτ.2]
    have hbdd_outer :
        BddBelow ((fun τ ↦ sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r)) '' K) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      have hbdd_P : BddAbove ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r) := by
        obtain ⟨m, hm⟩ := hbdd_below τ hτ
        refine ⟨-m, ?_⟩
        rintro _ ⟨P, hP, rfl⟩
        exact le_neg.mp (by simpa [L] using hm ⟨gOf P, ⟨P, hP, rfl⟩, rfl⟩)
      have hle : gOf P₀ τ ≤ sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r) :=
        le_csSup hbdd_P ⟨P₀, hP₀_mem, rfl⟩
      exact (hB ⟨P₀, hP₀_mem, rfl⟩).trans ((integral_le_cvar_obj hℓ_P₀ hα0 hα1.le τ).trans hle)
    have hne_outer :
        ((fun τ ↦ sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r)) '' K).Nonempty :=
      hK_ne.image _
    rw [himg, csSup_neg_image hne_outer hbdd_outer]
  have hminimax_rhs : GameTheory.minimaxValue X K L = -worstCaseCVaR P₀ r α ℓ := by
    rw [GameTheory.minimaxValue_def]
    have himg : (fun g ↦ sSup ((fun τ ↦ L g τ) '' K)) '' X =
        Neg.neg '' ((fun P ↦ cvar P α ℓ) '' wasserstein2Ball P₀ r) := by
      ext y
      simp only [X, Set.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨P, hP, rfl⟩
        refine ⟨P, hP, ?_⟩
        have : IsProbabilityMeasure P := hP.1.1
        have hb : BddBelow (gOf P '' K) :=
          (bddBelow_cvar_range (hℓ.integrable hP) hα0 hα1.le).mono (Set.image_subset_range _ K)
        have hneg_img : ((fun τ ↦ L (gOf P) τ) '' K) = Neg.neg '' (gOf P '' K) := by
          ext z; simp only [L, Set.mem_image, exists_exists_and_eq_and]
        rw [hneg_img, csSup_neg_image (hK_ne.image _) hb, ← hcvar_K P hP]
      · rintro ⟨P, hP, rfl⟩
        refine ⟨P, hP, ?_⟩
        have : IsProbabilityMeasure P := hP.1.1
        have hb : BddBelow (gOf P '' K) :=
          (bddBelow_cvar_range (hℓ.integrable hP) hα0 hα1.le).mono (Set.image_subset_range _ K)
        have hneg_img : ((fun τ ↦ L (gOf P) τ) '' K) = Neg.neg '' (gOf P '' K) := by
          ext z; simp only [L, Set.mem_image, exists_exists_and_eq_and]
        rw [hneg_img, csSup_neg_image (hK_ne.image _) hb, ← hcvar_K P hP]
    have hne_w : ((fun P ↦ cvar P α ℓ) '' wasserstein2Ball P₀ r).Nonempty :=
      ⟨cvar P₀ α ℓ, P₀, hP₀_mem, rfl⟩
    rw [himg, csInf_neg_image hne_w (worstCaseCVaR_bddAbove hα0 hα1.le hℓ), worstCaseCVaR_def]
  have hworst_eq : worstCaseCVaR P₀ r α ℓ =
      sInf ((fun τ ↦ sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r)) '' K) := by
    linarith [hminimax, hminimax_lhs, hminimax_rhs]
  rw [hworst_eq]
  have hinner_bound : ∀ τ ∈ K,
      ⨅ (τ' : ℝ) (γ' : ℝ) (_ : 0 ≤ γ'), cvarDualObj P₀ r α ℓ τ' γ' ≤
        ((sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r) : ℝ) : EReal) := by
    intro τ hτ
    let fτ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ max (ℓ z - τ) 0
    have hfτ_usc : UpperSemicontinuous fτ := by
      have heq : fτ = fun z ↦ (ℓ z + (-τ)) ⊔ 0 := by ext z; simp [fτ, sub_eq_add_neg]
      rw [heq]
      exact (hℓ.upperSemicontinuous.add upperSemicontinuous_const).sup upperSemicontinuous_const
    have hfτ_nn : ∀ z, 0 ≤ fτ z := fun z ↦ le_max_right _ _
    have hfτ_int : ∀ P ∈ wasserstein2Ball P₀ r, Integrable fτ P := by
      intro P hP
      have : IsProbabilityMeasure P := hP.1.1
      exact ((hℓ.integrable hP).sub (integrable_const τ)).sup (integrable_const 0)
    have hfτ_bdd : BddAbove ((fun P ↦ ∫ z, fτ z ∂P) '' wasserstein2Ball P₀ r) := by
      refine ⟨Mpos + max (-τ) 0, ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      have : IsProbabilityMeasure P := hP.1.1
      have hP_int : Integrable ℓ P := hℓ.integrable hP
      have hP_pos : Integrable (fun z ↦ max (ℓ z) 0) P := hP_int.sup (integrable_const 0)
      have hpt : ∀ z, fτ z ≤ max (ℓ z) 0 + max (-τ) 0 := fun z ↦ by
        refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
        rw [sub_eq_add_neg]
        exact add_le_add (le_max_left _ _) (le_max_left _ _)
      have hm := integral_mono (hfτ_int P hP)
        (hP_pos.add (integrable_const (max (-τ) 0))) hpt
      dsimp only [Pi.add_apply] at hm
      rw [integral_add hP_pos (integrable_const _),
        integral_const, probReal_univ, one_smul] at hm
      linarith [hMpos ⟨P, hP, rfl⟩]
    obtain ⟨γ, hγ, hγ_bound⟩ := exists_dual_le_sSup_integral_wasserstein2Ball_of_nonneg hP₀ hr
      hfτ_usc hfτ_nn hfτ_int hfτ_bdd
    have hsup_shift : τ + α⁻¹ * sSup ((fun P ↦ ∫ z, fτ z ∂P) '' wasserstein2Ball P₀ r) =
        sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r) := by
      have hbdd_g : BddAbove ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r) := by
        obtain ⟨m, hm⟩ := hbdd_below τ hτ
        refine ⟨-m, ?_⟩
        rintro _ ⟨P, hP, rfl⟩
        exact le_neg.mp (by simpa [L] using hm ⟨gOf P, ⟨P, hP, rfl⟩, rfl⟩)
      refine le_antisymm ?_ ?_
      · have hle_sub : sSup ((fun P ↦ ∫ z, fτ z ∂P) '' wasserstein2Ball P₀ r) ≤
            (sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r) - τ) * α := by
          refine csSup_le ⟨∫ z, fτ z ∂P₀, P₀, hP₀_mem, rfl⟩ ?_
          rintro _ ⟨P, hP, rfl⟩
          have hP_le : gOf P τ ≤ sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r) :=
            le_csSup hbdd_g ⟨P, hP, rfl⟩
          dsimp only [gOf, fτ] at hP_le ⊢
          have h1 : α⁻¹ * ∫ z, max (ℓ z - τ) 0 ∂P ≤
              sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r) - τ := by linarith
          calc ∫ z, max (ℓ z - τ) 0 ∂P
              = (α⁻¹ * ∫ z, max (ℓ z - τ) 0 ∂P) * α := by field_simp
            _ ≤ (sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r) - τ) * α :=
                mul_le_mul_of_nonneg_right h1 hα0.le
        have hmul := mul_le_mul_of_nonneg_left hle_sub (inv_nonneg.mpr hα0.le)
        have hcancel : α⁻¹ * ((sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r) - τ) * α) =
            sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r) - τ := by field_simp
        linarith
      · refine csSup_le ⟨gOf P₀ τ, P₀, hP₀_mem, rfl⟩ ?_
        rintro _ ⟨P, hP, rfl⟩
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (le_csSup hfτ_bdd ⟨P, hP, rfl⟩) (inv_nonneg.mpr hα0.le))
    have hmul_ereal := ereal_coe_mul_le_coe_mul (inv_nonneg.mpr hα0.le) hγ_bound
    have hadd_ereal := add_le_add (le_refl (τ : EReal)) hmul_ereal
    rw [← EReal.coe_mul, ← EReal.coe_add, hsup_shift] at hadd_ereal
    refine (iInf_le_of_le τ (iInf_le_of_le γ (iInf_le_of_le hγ le_rfl))).trans ?_
    rw [cvarDualObj_def, add_comm (((γ * r ^ 2 : ℝ) : EReal))]
    exact hadd_ereal
  let L_inf : EReal := ⨅ (τ' : ℝ) (γ' : ℝ) (_ : 0 ≤ γ'), cvarDualObj P₀ r α ℓ τ' γ'
  have hL_top : L_inf ≠ ⊤ := by
    obtain ⟨y, hy⟩ := hK_ne.image (fun τ ↦ sSup ((fun P ↦ gOf P τ) '' wasserstein2Ball P₀ r))
    obtain ⟨τ, hτ, rfl⟩ := hy
    exact (lt_of_le_of_lt (hinner_bound τ hτ) (EReal.coe_lt_top _)).ne
  have hL_bot : L_inf ≠ ⊥ := by
    have h0 := worstCaseCVaR_le_cvarDualObj hP₀ hr.le hα0 hα1.le hℓ
    have hle : ((worstCaseCVaR P₀ r α ℓ : ℝ) : EReal) ≤ L_inf :=
      le_iInf fun τ ↦ le_iInf fun γ ↦ le_iInf fun hγ ↦ h0 τ γ hγ
    exact (lt_of_lt_of_le (EReal.bot_lt_coe _) hle).ne'
  have hL_eq : L_inf = ((L_inf.toReal : ℝ) : EReal) := (EReal.coe_toReal hL_top hL_bot).symm
  change L_inf ≤ _
  rw [hL_eq, EReal.coe_le_coe_iff]
  refine le_csInf (hK_ne.image _) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  have hle := hinner_bound τ hτ
  change L_inf ≤ _ at hle
  rw [hL_eq, EReal.coe_le_coe_iff] at hle
  exact hle

/-- **Theorem 1 (Strong Duality, `\label{thm:cvar_dual}`)**: for `r > 0`, `α ∈ (0, 1]`, and any
loss `ℓ : ℝ^d → ℝ` satisfying Assumption 1 (`\label{ass:obj}`),
`sup_{P ∈ 𝒫} CVaR_P^α(ℓ(z)) = inf_{τ ∈ ℝ, γ ≥ 0} { τ + α⁻¹ (γ r^2 + E_{P₀}[ϕ(τ, γ, z)]) }`. -/
theorem cvar_strong_duality {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ} (hr : 0 < r) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : SatisfiesAssumption1 P₀ r ℓ) :
    ((worstCaseCVaR P₀ r α ℓ : ℝ) : EReal) =
      ⨅ (τ : ℝ) (γ : ℝ) (_ : 0 ≤ γ), cvarDualObj P₀ r α ℓ τ γ := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun τ ↦ le_iInf fun γ ↦ le_iInf fun hγ ↦
      worstCaseCVaR_le_cvarDualObj hP₀ hr.le hα0 hα1 hℓ τ γ hγ
  · rcases eq_or_lt_of_le hα1 with rfl | hα_lt
    · exact cvar_strong_duality_alpha_one hP₀ hr hℓ
    · exact cvar_strong_duality_alpha_lt_one hP₀ hr hα0 hα_lt hℓ

end StrongDualityProof

end Papers.arxiv_2604_18546
