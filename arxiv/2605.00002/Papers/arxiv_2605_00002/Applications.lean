module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Vajahat Karim Khan, Vijendra Kumar Varshney, and Md. Kalimuddin
Ahmad, "Fixed-Time Convergence of Time-Varying Neurodynamic Systems for Mixed
Variational Inequalities", arXiv:2605.00002 (v1),
https://arxiv.org/abs/2605.00002. Original paper copyright (c) 2026 Vajahat Karim
Khan, Vijendra Kumar Varshney, and Md. Kalimuddin Ahmad, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.Minimax.SionMinimax
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2605_00002.TVPNM
public import TauCeti.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Applications to Composite and Minimax Optimization Problems

Applications of the Time-Varying Proximal Neurodynamic Model
(`Papers.arxiv_2605_00002.tvpnmField`) to
composite optimization problems (COPs) and minimax optimization problems (MOPs)
(`arXiv:2605.00002v1`, Section 4):

1. **Composite Optimization (`Section 4.1`, `TV-PGDM`)**: `Papers.arxiv_2605_00002.tvPgdmField`
specializing
   `Papers.arxiv_2605_00002.tvpnmField` to `Ω = Set.univ` with smooth gradient `∇h`,
   identification
   `Papers.arxiv_2605_00002.mviOperator_univ_eq_proxGradStep` with `TauCeti.proxGradStep`, the
   forward
   stationarity theorem `Papers.arxiv_2605_00002.tv_pgdm_minimizer_implies_equilibrium` for
   arbitrary
   differentiable `h`, the repaired equivalence
   `Papers.arxiv_2605_00002.tv_pgdm_sol_iff_equilibrium_of_convex`
   assuming convexity of `h`, and fixed-time convergence
   `Papers.arxiv_2605_00002.tv_pgdm_fixedTime_convergence` (together with
   `Papers.arxiv_2605_00002.isStronglyMonotoneOperatorOn_of_strongConvexOn`).
2. **Minimax Optimization (`Section 4.2`, `MOP`)**: the extended-real minimax kernel
   `Papers.arxiv_2605_00002.mopKernel`, the MVIP–MOP equivalence
   (`Papers.arxiv_2605_00002.lemMOP1_iff` and
   `Papers.arxiv_2605_00002.minimax_mopKernel_eq_zero_of_sol`), Minty's lemma and the repaired
   saddle-point
   equivalence at `w*` under `(A1*)`
   (`Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_iff_minty_mop`,
   `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_iff_isSaddlePointOn_mopKernel`,
   `Papers.arxiv_2605_00002.mop_saddle_value_eq_zero`), product-Hilbert formalization on `WithLp 2
   (H₁ × H₂)`
   (`Papers.arxiv_2605_00002.prodConstraintSet`, `Papers.arxiv_2605_00002.prodPsi`,
   `Papers.arxiv_2605_00002.mopSaddleField`),
   saddle-point and `SionMinimax`/`ZeroSum` value characterizations
   (`Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_prod_iff_isSaddlePointOn`,
   `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_prod_iff_isSaddlePointOn_zero`,
   `Papers.arxiv_2605_00002.maximinValue_eq_minimaxValue_of_prod_mvi`), the `min {ζ₁, ζ₂}`
   strong-monotonicity
   theorem
   `Papers.arxiv_2605_00002.isPsiStronglyPseudomonotoneOn_mopSaddleField_of_strongConvexConcave`,
   and
   fixed-time convergence `Papers.arxiv_2605_00002.mop_fixedTime_convergence`.

## Main declarations

* `Papers.arxiv_2605_00002.tvPgdmField`,
  `Papers.arxiv_2605_00002.mviOperator_univ_eq_proxGradStep`,
  `Papers.arxiv_2605_00002.tvPgdmField_of_proxGradStep_eq_self`,
  `Papers.arxiv_2605_00002.tvPgdmField_of_proxGradStep_ne_self`,
  `Papers.arxiv_2605_00002.tv_pgdm_minimizer_implies_equilibrium`,
  `Papers.arxiv_2605_00002.tv_pgdm_sol_iff_equilibrium_of_convex`,
  `Papers.arxiv_2605_00002.isStronglyMonotoneOperatorOn_of_strongConvexOn`,
  `Papers.arxiv_2605_00002.tv_pgdm_fixedTime_convergence`.
* `Papers.arxiv_2605_00002.mopKernel`, `Papers.arxiv_2605_00002.lemMOP1_iff`,
  `Papers.arxiv_2605_00002.minimax_mopKernel_eq_zero_of_sol`,
  `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_iff_minty_mop`,
  `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_iff_isSaddlePointOn_mopKernel`,
  `Papers.arxiv_2605_00002.mop_saddle_value_eq_zero`.
* `Papers.arxiv_2605_00002.prodConstraintSet`, `Papers.arxiv_2605_00002.prodPsi`,
  `Papers.arxiv_2605_00002.mopSaddleField`,
  `Papers.arxiv_2605_00002.isPsiStronglyPseudomonotoneOn_mopSaddleField_of_strongConvexConcave`,
  `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_prod_iff_isSaddlePointOn`,
  `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_prod_iff_isSaddlePointOn_zero`,
  `Papers.arxiv_2605_00002.maximinValue_eq_minimaxValue_of_prod_mvi`,
  `Papers.arxiv_2605_00002.mop_fixedTime_convergence`.

## Source correspondence

* `main.tex` (`arXiv:2605.00002v1`, Section 4):
  - Eq. `\eqref{eqCOP}`, `\eqref{ODfpgdm}`, COP Lemma: `Papers.arxiv_2605_00002.tvPgdmField`,
    `Papers.arxiv_2605_00002.mviOperator_univ_eq_proxGradStep`,
    `Papers.arxiv_2605_00002.tv_pgdm_minimizer_implies_equilibrium`,
    `Papers.arxiv_2605_00002.tv_pgdm_sol_iff_equilibrium_of_convex`,
    `Papers.arxiv_2605_00002.tv_pgdm_fixedTime_convergence`.
  - Eq. `\eqref{eqMO1}` and Lemma `\ref{lemMOP1}`: `Papers.arxiv_2605_00002.mopKernel`,
    `Papers.arxiv_2605_00002.lemMOP1_iff`,
    `Papers.arxiv_2605_00002.minimax_mopKernel_eq_zero_of_sol`.
  - Lemma `\ref{MOPlemm}` (repaired):
    `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_iff_isSaddlePointOn_mopKernel`,
    `Papers.arxiv_2605_00002.mop_saddle_value_eq_zero`.
  - General product MOP and Corollary (`(A3)–(A6)`): `Papers.arxiv_2605_00002.prodConstraintSet`,
    `Papers.arxiv_2605_00002.prodPsi`, `Papers.arxiv_2605_00002.mopSaddleField`,
    `Papers.arxiv_2605_00002.isPsiStronglyPseudomonotoneOn_mopSaddleField_of_strongConvexConcave`,
    `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_prod_iff_isSaddlePointOn_zero`,
    `Papers.arxiv_2605_00002.maximinValue_eq_minimaxValue_of_prod_mvi`,
    `Papers.arxiv_2605_00002.mop_fixedTime_convergence`.

## Formalization Notes

* In `arXiv:2605.00002v1` (Section 4.1), the COP lemma omits convexity of `h`; nonconvex local
  maxima such as `h(w) = -Real.cos w` at `Real.pi` are equilibria of `\eqref{ODfpgdm}` without
  minimizing `h + Ψ`. Only `minimizer → equilibrium` holds unconditionally, while the equivalence
  requires `ConvexOn ℝ univ h` (`Papers.arxiv_2605_00002.tv_pgdm_sol_iff_equilibrium_of_convex`).
* In `arXiv:2605.00002v1` (Section 4.2, `\ref{MOPlemm}`), the minimax equality
  `min_w sup_y M(w, y) = max_y inf_w M(w, y) = 0` omits the free variable `w*` on the right-hand
  side (as well as convexity of `Ω` and `Ψ`); repaired here via Minty equivalence and `(w*, w*)`
  being a minimax saddle point of `Papers.arxiv_2605_00002.mopKernel`. Counterexamples appear in
  `ErrataCounterexamples.lean`.
-/

@[expose] public section

open Filter MeasureTheory PaperLib Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_00002

/-! ### 1. Composite Optimization Problems and `TV-PGDM` (Section 4.1) -/

section COPDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Right-hand side vector field of the Time-Varying Proximal-Gradient Dynamical Model
(`TV-PGDM`, `\eqref{ODfpgdm}`) for the composite optimization problem
`min_w (h w + Ψ w)`. -/
noncomputable def tvPgdmField (Ψ : H → EReal) (gradH : H → H) (μ ρ₁ ρ₂ : ℝ)
    (u₁ u₂ u₃ : ℝ → ℝ) (t : ℝ) (w : H) : H :=
  tvpnmField Set.univ Ψ gradH μ ρ₁ ρ₂ u₁ u₂ u₃ t w

/-- Definitional unfolding of `Papers.arxiv_2605_00002.tvPgdmField`. -/
lemma tvPgdmField_def (Ψ : H → EReal) (gradH : H → H) (μ ρ₁ ρ₂ : ℝ)
    (u₁ u₂ u₃ : ℝ → ℝ) (t : ℝ) (w : H) :
    tvPgdmField Ψ gradH μ ρ₁ ρ₂ u₁ u₂ u₃ t w =
      tvpnmField Set.univ Ψ gradH μ ρ₁ ρ₂ u₁ u₂ u₃ t w :=
  rfl

/-- For `0 < μ`, the unconstrained forward-backward operator `Papers.arxiv_2605_00002.mviOperator
Set.univ`
coincides with `TauCeti.proxGradStep`. -/
theorem mviOperator_univ_eq_proxGradStep (Ψ : H → EReal) (gradH : H → H) {μ : ℝ}
    (hμ : 0 < μ) (w : H) :
    mviOperator Set.univ Ψ gradH μ w = TauCeti.proxGradStep gradH Ψ μ.toNNReal w := by
  rw [mviOperator_def, mviProx_univ, TauCeti.proxGradStep_def, Real.coe_toNNReal μ hμ.le]

/-- Equivalent residual identity `w - mviOperator Set.univ Ψ gradH μ w = w - proxGradStep ...`
for `0 < μ`. -/
theorem mviResidual_univ_eq_sub_proxGradStep (Ψ : H → EReal) (gradH : H → H) {μ : ℝ}
    (hμ : 0 < μ) (w : H) :
    mviResidual Set.univ Ψ gradH μ w = w - TauCeti.proxGradStep gradH Ψ μ.toNNReal w := by
  rw [mviResidual_def, mviOperator_univ_eq_proxGradStep Ψ gradH hμ w]

/-- At any fixed point `TauCeti.proxGradStep gradH Ψ μ.toNNReal w = w` (`0 < μ`),
`Papers.arxiv_2605_00002.tvPgdmField` vanishes. -/
theorem tvPgdmField_of_proxGradStep_eq_self {Ψ : H → EReal} {gradH : H → H} {μ ρ₁ ρ₂ : ℝ}
    {u₁ u₂ u₃ : ℝ → ℝ} {t : ℝ} {w : H} (hμ : 0 < μ)
    (hfix : TauCeti.proxGradStep gradH Ψ μ.toNNReal w = w) :
    tvPgdmField Ψ gradH μ ρ₁ ρ₂ u₁ u₂ u₃ t w = 0 := by
  rw [tvPgdmField_def]
  exact tvpnmField_of_mviResidual_eq_zero (by
    rw [mviResidual_univ_eq_sub_proxGradStep Ψ gradH hμ w, hfix, sub_self])

/-- Explicit `TauCeti.proxGradStep` expansion of `Papers.arxiv_2605_00002.tvPgdmField` off its
fixed-point
locus (`0 < μ`). -/
theorem tvPgdmField_of_proxGradStep_ne_self {Ψ : H → EReal} {gradH : H → H} {μ ρ₁ ρ₂ : ℝ}
    {u₁ u₂ u₃ : ℝ → ℝ} {t : ℝ} {w : H} (hμ : 0 < μ)
    (hne : TauCeti.proxGradStep gradH Ψ μ.toNNReal w ≠ w) :
    let φ := w - TauCeti.proxGradStep gradH Ψ μ.toNNReal w
    tvPgdmField Ψ gradH μ ρ₁ ρ₂ u₁ u₂ u₃ t w =
      -(u₁ t / ‖φ‖ ^ (1 - ρ₁)) • φ - (u₂ t / ‖φ‖ ^ (1 - ρ₂)) • φ - (u₃ t / ‖φ‖) • φ := by
  have hres : mviResidual Set.univ Ψ gradH μ w ≠ 0 := by
    rw [mviResidual_univ_eq_sub_proxGradStep Ψ gradH hμ w, sub_ne_zero]
    exact hne.symm
  simpa only [tvPgdmField_def, mviResidual_univ_eq_sub_proxGradStep Ψ gradH hμ w] using
    tvpnmField_of_mviResidual_ne_zero (u₁ := u₁) (u₂ := u₂) (u₃ := u₃) (t := t)
      (ρ₁ := ρ₁) (ρ₂ := ρ₂) hres

end COPDefs

section COPTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma neg_mem_subdifferential_of_isMin_composite
    {h : H → ℝ} {gradH : H → H} {Ψ : H → EReal} {wStar : H}
    (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (hdom : ∃ x₀, Ψ x₀ ≠ ⊤)
    (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hf_deriv : ∀ x, HasFDerivAt h (innerSL ℝ (gradH x)) x)
    (hmin : ∀ z : H, TauCeti.erealCompositeObj h Ψ wStar ≤ TauCeti.erealCompositeObj h Ψ z) :
    -gradH wStar ∈ TauCeti.subdifferential (innerₗ H) Ψ wStar := by
  obtain ⟨z₀, hz₀⟩ := hdom
  have hx_top : Ψ wStar ≠ ⊤ := fun htop ↦ by
    have hle := hmin z₀
    rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def, htop, EReal.coe_add_top,
      top_le_iff] at hle
    exact EReal.add_ne_top (EReal.coe_ne_top _) hz₀ hle
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hΨ_bot hx_top).2
    fun z hz ↦ ?_
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
  let φ : ℝ → ℝ := h ∘ AffineMap.lineMap (k := ℝ) wStar z
  have hderiv : HasDerivAt φ ⟪gradH wStar, z - wStar⟫ 0 := by
    have hd :
        HasFDerivAt h (innerSL ℝ (gradH wStar)) (AffineMap.lineMap (k := ℝ) wStar z (0 : ℝ)) := by
      rw [AffineMap.lineMap_apply_zero]
      exact hf_deriv wStar
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := H) (E := ℝ) (0 : ℝ) hd
      AffineMap.hasDerivAt_lineMap
  have hslope_lim : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪gradH wStar, z - wStar⟫) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hderiv.hasDerivWithinAt
  have hslope_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ), (Ψ wStar).toReal - (Ψ z).toReal ≤ slope φ 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    set w := AffineMap.lineMap (k := ℝ) wStar z t
    have hw_epi := TauCeti.le_coe_of_convex_epigraph hΨ_conv hx_top hz
      (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [← AffineMap.lineMap_apply_module (k := ℝ) wStar z t] at hw_epi
    have hw_top : Ψ w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hw_epi
    have hw_real := EReal.toReal_le_toReal hw_epi (hΨ_bot w) (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at hw_real
    have hmin_w := hmin w
    rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def,
      ← EReal.coe_toReal hx_top (hΨ_bot wStar), ← EReal.coe_toReal hw_top (hΨ_bot w),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_w
    simp only [slope_def_field, φ, Function.comp_apply, AffineMap.lineMap_apply_zero, sub_zero]
    rw [le_div_iff₀ ht.1]
    change ((Ψ wStar).toReal - (Ψ z).toReal) * t ≤ h w - h wStar
    nlinarith
  linarith [ge_of_tendsto hslope_lim hslope_ge]

/-- Forward stationarity for COP `\eqref{eqCOP}`: every global minimizer `wStar` of `h + Ψ`
(for arbitrary Fréchet differentiable `h`, without convexity of `h`) is an equilibrium point of
`TV-PGDM` `\eqref{ODfpgdm}`. -/
theorem tv_pgdm_minimizer_implies_equilibrium
    {h : H → ℝ} {gradH : H → H} {Ψ : H → EReal} {μ ρ₁ ρ₂ : ℝ}
    {u₁ u₂ u₃ : ℝ → ℝ} {t : ℝ} {wStar : H}
    (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (hdom : ∃ x₀, Ψ x₀ ≠ ⊤)
    (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ)
    (hf_deriv : ∀ x, HasFDerivAt h (innerSL ℝ (gradH x)) x) (hμ : 0 < μ)
    (hu₁ : 0 ≤ u₁ t) (hu₂ : 0 ≤ u₂ t) (hu₃ : 0 ≤ u₃ t) (hsum : 0 < u₁ t + u₂ t + u₃ t)
    (hmin : ∀ z : H, TauCeti.erealCompositeObj h Ψ wStar ≤ TauCeti.erealCompositeObj h Ψ z) :
    tvPgdmField Ψ gradH μ ρ₁ ρ₂ u₁ u₂ u₃ t wStar = 0 := by
  have hsub := neg_mem_subdifferential_of_isMin_composite hΨ_bot hdom hΨ_conv hf_deriv hmin
  rw [← mviTotalPsi_univ Ψ] at hsub
  have hmvi :=
    (isMixedVariationalInequalitySol_iff_neg_mem_subdifferential hΨ_bot).mpr hsub
  obtain ⟨x₀, hx₀⟩ := hdom
  rw [tvPgdmField_def]
  exact (isMixedVariationalInequalitySol_iff_tvpnmField_eq_zero isClosed_univ convex_univ hΨ_bot
    ⟨x₀, mem_univ x₀, hx₀⟩ hΨ_conv hΨ_lsc hμ hu₁ hu₂ hu₃ hsum).mp hmvi

/-- Repaired Lemma (Section 4.1): when `h` is convex on `H` and Fréchet differentiable with
gradient `gradH`, `wStar` globally minimizes `h + Ψ` iff `wStar` is an equilibrium point of
`TV-PGDM` `\eqref{ODfpgdm}`. -/
theorem tv_pgdm_sol_iff_equilibrium_of_convex
    {h : H → ℝ} {gradH : H → H} {Ψ : H → EReal} {μ ρ₁ ρ₂ : ℝ}
    {u₁ u₂ u₃ : ℝ → ℝ} {t : ℝ} {wStar : H}
    (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (hdom : ∃ x₀, Ψ x₀ ≠ ⊤)
    (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ)
    (hh_conv : ConvexOn ℝ univ h) (hf_deriv : ∀ x, HasFDerivAt h (innerSL ℝ (gradH x)) x)
    (hμ : 0 < μ) (hu₁ : 0 ≤ u₁ t) (hu₂ : 0 ≤ u₂ t) (hu₃ : 0 ≤ u₃ t)
    (hsum : 0 < u₁ t + u₂ t + u₃ t) :
    (∀ z : H, TauCeti.erealCompositeObj h Ψ wStar ≤ TauCeti.erealCompositeObj h Ψ z) ↔
      tvPgdmField Ψ gradH μ ρ₁ ρ₂ u₁ u₂ u₃ t wStar = 0 := by
  obtain ⟨x₀, hx₀⟩ := hdom
  have hprop : TauCeti.IsProper Ψ := TauCeti.isProper_iff.mpr ⟨hΨ_bot, x₀, hx₀⟩
  rw [tvPgdmField_def,
    ← isMixedVariationalInequalitySol_iff_tvpnmField_eq_zero isClosed_univ convex_univ hΨ_bot
      ⟨x₀, mem_univ x₀, hx₀⟩ hΨ_conv hΨ_lsc hμ hu₁ hu₂ hu₃ hsum,
    isMixedVariationalInequalitySol_iff_neg_mem_subdifferential hΨ_bot, mviTotalPsi_univ,
    TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le hprop hΨ_conv hh_conv hf_deriv]

omit [CompleteSpace H] in
/-- Strong convexity `StrongConvexOn univ m h` with Fréchet gradient `gradH` implies
`m`-strong monotonicity of `gradH` on `Set.univ` (hence `(A1)` by Remark 1). -/
theorem isStronglyMonotoneOperatorOn_of_strongConvexOn
    {h : H → ℝ} {gradH : H → H} {m : ℝ} (hsc : StrongConvexOn univ m h)
    (hf_deriv : ∀ x, HasFDerivAt h (innerSL ℝ (gradH x)) x) :
    GameTheory.IsStronglyMonotoneOperatorOn univ m gradH := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x hx y hy
  have h1 := hsc.add_add_le_of_hasFDerivWithinAt hx hy (hf_deriv x).hasFDerivWithinAt
  have h2 := hsc.add_add_le_of_hasFDerivWithinAt hy hx (hf_deriv y).hasFDerivWithinAt
  simp only [innerSL_apply_apply] at h1 h2
  rw [norm_sub_rev y x] at h1
  have hin : ⟪gradH x - gradH y, x - y⟫ = -⟪gradH x, y - x⟫ - ⟪gradH y, x - y⟫ := by
    rw [inner_sub_left, ← neg_sub y x, inner_neg_right]
  linarith

/-- Fixed-time convergence of `TV-PGDM` `\eqref{ODfpgdm}` to a global minimizer `wStar` of
`min_w (h w + Ψ w)` under `(A1)` on `Set.univ`, `L`-Lipschitz gradient `gradH`, `μ * L^2 < 2 * ζ`,
and divergent time-varying gains. -/
theorem tv_pgdm_fixedTime_convergence
    {ζ L μ ρ₁ ρ₂ t₀ : ℝ} {h : H → ℝ} {gradH : H → H} {Ψ : H → EReal}
    {u₁ u₂ u₃ : ℝ → ℝ} {w : ℝ → H} {wStar : H}
    (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (hdom : ∃ x₀, Ψ x₀ ≠ ⊤)
    (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ)
    (hf_deriv : ∀ x, HasFDerivAt h (innerSL ℝ (gradH x)) x)
    (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Set.univ ζ gradH Ψ)
    (hA2 : ∀ x y : H, ‖gradH x - gradH y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : ∀ z : H, TauCeti.erealCompositeObj h Ψ wStar ≤ TauCeti.erealCompositeObj h Ψ z)
    (hρ₁₀ : 0 ≤ ρ₁) (hρ₁₁ : ρ₁ < 1) (hρ₂ : 1 < ρ₂)
    (hu₁_cont : ContinuousOn u₁ (Ici t₀)) (hu₁_pos : ∀ s ∈ Ici t₀, 0 < u₁ s)
    (hu₂_cont : ContinuousOn u₂ (Ici t₀)) (hu₂_pos : ∀ s ∈ Ici t₀, 0 < u₂ s)
    (hu₃_nn : ∀ s ∈ Ici t₀, 0 ≤ u₃ s)
    (hI₂ : ENNReal.ofReal (1 / (((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂) *
        (((1 + ρ₂) / 2) - 1))) < ODE.improperWeight t₀ u₂)
    (hI₁ : ENNReal.ofReal (ODE.cumulativeWeight t₀ u₁
        (ODE.cumulativeWeightInv t₀ u₂
          (1 / (((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂) *
            (((1 + ρ₂) / 2) - 1)))) +
        1 / (((2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - xiModulus μ ζ L)) *
          (1 - (1 + ρ₁) / 2))) <
      ODE.improperWeight t₀ u₁)
    (hw_cont : ContinuousOn w (Ici t₀))
    (hw_ode : ∀ t ∈ Ici t₀, w t ≠ wStar →
      HasDerivWithinAt w (tvPgdmField Ψ gradH μ ρ₁ ρ₂ u₁ u₂ u₃ t (w t)) (Ici t) t) :
    AntitoneOn (fun t ↦ ‖w t - wStar‖) (Ici t₀) ∧
      ∀ t, ODE.fixedTimeSettlingBound t₀ ((2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - xiModulus μ ζ L))
          ((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂)
          ((1 + ρ₁) / 2) ((1 + ρ₂) / 2) u₁ u₂ ≤ t → w t = wStar := by
  obtain ⟨x₀, hx₀⟩ := hdom
  have hsub := neg_mem_subdifferential_of_isMin_composite hΨ_bot ⟨x₀, hx₀⟩ hΨ_conv hf_deriv hwStar
  rw [← mviTotalPsi_univ Ψ] at hsub
  have hmvi := (isMixedVariationalInequalitySol_iff_neg_mem_subdifferential hΨ_bot).mpr hsub
  exact tvpnm_fixedTime_convergence isClosed_univ convex_univ hΨ_bot ⟨x₀, mem_univ x₀, hx₀⟩
    hΨ_conv hΨ_lsc hμ hζ hL hA1 hA2 hA3 hmvi hρ₁₀ hρ₁₁ hρ₂ hu₁_cont hu₁_pos hu₂_cont hu₂_pos
    hu₃_nn hI₂ hI₁ hw_cont hw_ode

end COPTheorems

/-! ### 2. Minimax Kernel and MVIP–MOP Equivalences (Section 4.2) -/

section MOPKernelDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Extended-real minimax kernel `M(w, y) := ⟪Υ w, w - y⟫ + Ψ w - Ψ y` associated with
`MVIP(Υ, Ω, Ψ)` (`Section 4.2`). -/
noncomputable def mopKernel (Υ : H → H) (Ψ : H → EReal) (w y : H) : EReal :=
  ((⟪Υ w, w - y⟫ : ℝ) : EReal) + Ψ w - Ψ y

/-- Definitional unfolding of `Papers.arxiv_2605_00002.mopKernel`. -/
lemma mopKernel_def (Υ : H → H) (Ψ : H → EReal) (w y : H) :
    mopKernel Υ Ψ w y = ((⟪Υ w, w - y⟫ : ℝ) : EReal) + Ψ w - Ψ y :=
  rfl

/-- Diagonal evaluation `mopKernel Υ Ψ w w = 0` when `Ψ w` is finite. -/
@[simp, grind =]
theorem mopKernel_self_of_ne_top_ne_bot {Υ : H → H} {Ψ : H → EReal} {w : H}
    (htop : Ψ w ≠ ⊤) (hbot : Ψ w ≠ ⊥) :
    mopKernel Υ Ψ w w = 0 := by
  rw [mopKernel_def, sub_self, inner_zero_right, EReal.coe_zero, zero_add,
    EReal.sub_self htop hbot]

/-- Simplification of `Papers.arxiv_2605_00002.mopKernel` when `Ψ = 0`. -/
@[simp]
theorem mopKernel_zero (Υ : H → H) (w y : H) :
    mopKernel Υ (0 : H → EReal) w y = ((⟪Υ w, w - y⟫ : ℝ) : EReal) := by
  simp [mopKernel_def]

/-- Real-valued simplification of `Papers.arxiv_2605_00002.mopKernel` when `Ψ x = (ψ x : EReal)`.
-/
theorem mopKernel_coe (Υ : H → H) (ψ : H → ℝ) (w y : H) :
    mopKernel Υ (fun x ↦ (ψ x : EReal)) w y = ((⟪Υ w, w - y⟫ + ψ w - ψ y : ℝ) : EReal) := by
  simp [mopKernel_def, ← EReal.coe_add, ← EReal.coe_sub]

end MOPKernelDefs

section MOPEquivalences

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma ereal_add_coe_neg_le_iff (a b : EReal) (c : ℝ) :
    a + ((-c : ℝ) : EReal) ≤ b ↔ a ≤ b + (c : EReal) := by
  cases a <;> cases b
  · exact Iff.rfl
  · simp [EReal.bot_add]
  · exact Iff.rfl
  · simp
  · simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · simp
  · exact Iff.rfl
  · simp
  · exact Iff.rfl

private lemma mopKernel_le_zero_iff_ineq {Υ : H → H} {Ψ : H → EReal} {w y : H} :
    mopKernel Υ Ψ w y ≤ 0 ↔ Ψ w ≤ Ψ y + ((⟪Υ w, y - w⟫ : ℝ) : EReal) := by
  rw [mopKernel_def, EReal.sub_nonpos]
  have hopp : ⟪Υ w, w - y⟫ = -⟪Υ w, y - w⟫ := by
    rw [show w - y = -(y - w) by abel, inner_neg_right]
  rw [hopp, add_comm]
  exact ereal_add_coe_neg_le_iff (Ψ w) (Ψ y) ⟪Υ w, y - w⟫

private lemma zero_le_mopKernel_of_ne_top {Υ : H → H} {Ψ : H → EReal} {w y : H}
    (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (hy_top : Ψ y ≠ ⊤) :
    0 ≤ mopKernel Υ Ψ w y ↔ Ψ y ≤ Ψ w + ((⟪Υ w, w - y⟫ : ℝ) : EReal) := by
  rw [mopKernel_def, EReal.sub_nonneg (Or.inr hy_top) (Or.inr (hΨ_bot y)), add_comm]

/-- For every `w ∈ Ω` under properness of `Ψ + δ_Ω`, `0 ≤ ⨆ y ∈ Ω, mopKernel Υ Ψ w y`. -/
theorem zero_le_biSup_mopKernel {Ω : Set H} {Υ : H → H} {Ψ : H → EReal}
    (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) {w : H} (hw : w ∈ Ω) :
    (0 : EReal) ≤ ⨆ y ∈ Ω, mopKernel Υ Ψ w y := by
  rcases eq_or_ne (Ψ w) ⊤ with htop | htop
  · obtain ⟨x₀, hx₀, hx₀_top⟩ := hdom
    refine le_trans le_top (le_iSup₂_of_le x₀ hx₀ ?_)
    rw [mopKernel_def, htop, EReal.coe_add_top, EReal.top_sub hx₀_top]
  · refine le_iSup₂_of_le w hw ?_
    rw [mopKernel_self_of_ne_top_ne_bot htop (hΨ_bot w)]

/-- For every `y ∈ Ω` under properness of `Ψ + δ_Ω`, `⨅ w ∈ Ω, mopKernel Υ Ψ w y ≤ 0`. -/
theorem biInf_mopKernel_le_zero {Ω : Set H} {Υ : H → H} {Ψ : H → EReal}
    (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) {y : H} (hy : y ∈ Ω) :
    (⨅ w ∈ Ω, mopKernel Υ Ψ w y) ≤ 0 := by
  rcases eq_or_ne (Ψ y) ⊤ with htop | htop
  · obtain ⟨x₀, hx₀, _⟩ := hdom
    refine iInf₂_le_of_le x₀ hx₀ ?_
    rw [mopKernel_def, htop, EReal.sub_top]
    exact bot_le
  · refine iInf₂_le_of_le y hy ?_
    rw [mopKernel_self_of_ne_top_ne_bot htop (hΨ_bot y)]

/-- Lemma (`\ref{lemMOP1}`): a point `wStar` solves `MVIP(Υ, Ω, Ψ)` iff `wStar ∈ Ω` and
`⨆ y ∈ Ω, mopKernel Υ Ψ wStar y = 0`. -/
theorem lemMOP1_iff {Ω : Set H} {Υ : H → H} {Ψ : H → EReal}
    (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) {wStar : H} :
    IsMixedVariationalInequalitySol Ω Υ Ψ wStar ↔
      wStar ∈ Ω ∧ (⨆ y ∈ Ω, mopKernel Υ Ψ wStar y) = 0 := by
  constructor
  · intro hw
    refine ⟨hw.mem, le_antisymm ?_ (zero_le_biSup_mopKernel hΨ_bot hdom hw.mem)⟩
    exact iSup₂_le fun y hy ↦ mopKernel_le_zero_iff_ineq.mpr (hw.2.2.2 y hy)
  · rintro ⟨hw, hsup⟩
    have hw_top : Ψ wStar ≠ ⊤ := by
      intro htop
      obtain ⟨x₀, hx₀, hx₀_top⟩ := hdom
      have hle : mopKernel Υ Ψ wStar x₀ ≤ 0 := hsup ▸ le_iSup₂_of_le x₀ hx₀ le_rfl
      rw [mopKernel_def, htop, EReal.coe_add_top, EReal.top_sub hx₀_top, top_le_iff] at hle
      exact EReal.top_ne_zero hle.symm
    refine ⟨hw, hΨ_bot wStar, hw_top, fun y hy ↦ mopKernel_le_zero_iff_ineq.mp ?_⟩
    exact hsup ▸ le_iSup₂_of_le y hy le_rfl

/-- Minimax attainment form of Lemma `\ref{lemMOP1}`: whenever `wStar` solves `MVIP(Υ, Ω, Ψ)`,
`⨅ w ∈ Ω, ⨆ y ∈ Ω, mopKernel Υ Ψ w y = 0`, attained at `wStar`. -/
theorem minimax_mopKernel_eq_zero_of_sol {Ω : Set H} {Υ : H → H} {Ψ : H → EReal}
    (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) {wStar : H}
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar) :
    (⨅ w ∈ Ω, ⨆ y ∈ Ω, mopKernel Υ Ψ w y) = 0 ∧
      (⨆ y ∈ Ω, mopKernel Υ Ψ wStar y) = 0 := by
  have hsup := (lemMOP1_iff hΨ_bot hdom).mp hwStar
  refine ⟨le_antisymm ?_ (le_iInf₂ fun w hw ↦ zero_le_biSup_mopKernel hΨ_bot hdom hw), hsup.2⟩
  exact hsup.2 ▸ iInf₂_le wStar hsup.1

/-- **Minty's lemma for MVIP (`Section 4.2`)**: when `Ω` is convex, `Ψ` is proper and epigraph
convex, `Υ` is continuous on `Ω`, and `Υ` is `Ψ`-pseudomonotone (`(A1*)`) on `Ω`, `wStar` solves
`MVIP(Υ, Ω, Ψ)` iff `wStar ∈ Ω` and `(⨅ w ∈ Ω, mopKernel Υ Ψ w wStar) = 0`. -/
theorem isMixedVariationalInequalitySol_iff_minty_mop
    {Ω : Set H} {Υ : H → H} {Ψ : H → EReal}
    (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤)
    (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΥ_cont : ContinuousOn Υ Ω) (hA1s : IsPsiPseudomonotoneOn Ω Υ Ψ) {wStar : H} :
    IsMixedVariationalInequalitySol Ω Υ Ψ wStar ↔
      wStar ∈ Ω ∧ (⨅ w ∈ Ω, mopKernel Υ Ψ w wStar) = 0 := by
  constructor
  · intro hw
    refine ⟨hw.mem, le_antisymm (biInf_mopKernel_le_zero hΨ_bot hdom hw.mem) ?_⟩
    refine le_iInf₂ fun y hy ↦ (zero_le_mopKernel_of_ne_top hΨ_bot hw.2.2.1).mpr ?_
    exact hA1s wStar hw.mem y hy hw.2.2.1 (hw.2.2.2 y hy)
  · rintro ⟨hw, hinf⟩
    have hw_top : Ψ wStar ≠ ⊤ := by
      intro htop
      obtain ⟨x₀, hx₀, _⟩ := hdom
      have hge : 0 ≤ mopKernel Υ Ψ x₀ wStar := hinf ▸ iInf₂_le x₀ hx₀
      rw [mopKernel_def, htop, EReal.sub_top] at hge
      exact absurd hge (by decide)
    refine ⟨hw, hΨ_bot wStar, hw_top, fun y hy ↦ ?_⟩
    rcases eq_or_ne (Ψ y) ⊤ with hy_top | hy_top
    · rw [hy_top, EReal.top_add_coe]
      exact le_top
    · have hminty : ∀ z ∈ Ω, Ψ wStar ≤ Ψ z + ((⟪Υ z, z - wStar⟫ : ℝ) : EReal) := by
        intro z hz
        have hge : 0 ≤ mopKernel Υ Ψ z wStar := hinf ▸ iInf₂_le z hz
        exact (zero_le_mopKernel_of_ne_top hΨ_bot hw_top).mp hge
      let path : ℝ → H := fun t ↦ (1 - t) • wStar + t • y
      have hpath_mem : ∀ t ∈ Icc (0 : ℝ) 1, path t ∈ Ω := fun t ht ↦
        hΩ_conv hw hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have hpath_cont : Continuous path :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have htend_path : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝[Ω] wStar) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h0 : path 0 = wStar := by simp [path]
          exact h0 ▸ (hpath_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          exact hpath_mem t ⟨ht.1.le, ht.2.le⟩
      have htend_inner :
          Tendsto (fun t ↦ ⟪Υ (path t), y - wStar⟫) (𝓝[>] 0) (𝓝 ⟪Υ wStar, y - wStar⟫) :=
        ((hΥ_cont wStar hw).tendsto.comp htend_path).inner tendsto_const_nhds
      have hev_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          (Ψ wStar).toReal - (Ψ y).toReal ≤ ⟪Υ (path t), y - wStar⟫ := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hp_epi := TauCeti.le_coe_of_convex_epigraph hΨ_conv hw_top hy_top
          (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
        have hp_top : Ψ (path t) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hp_epi
        have hp_real := EReal.toReal_le_toReal hp_epi (hΨ_bot (path t)) (EReal.coe_ne_top _)
        rw [EReal.toReal_coe] at hp_real
        have hmt := hminty (path t) (hpath_mem t ⟨ht.1.le, ht.2.le⟩)
        rw [← EReal.coe_toReal hw_top (hΨ_bot wStar),
          ← EReal.coe_toReal hp_top (hΨ_bot (path t)),
          ← EReal.coe_add, EReal.coe_le_coe_iff] at hmt
        have hdiff : path t - wStar = t • (y - wStar) := by
          dsimp only [path]; module
        rw [hdiff, real_inner_smul_right] at hmt
        have hmul_pos : 0 ≤ t * ((Ψ y).toReal - (Ψ wStar).toReal + ⟪Υ (path t), y - wStar⟫) := by
          linarith
        have hpos := nonneg_of_mul_nonneg_right hmul_pos ht.1
        linarith
      have hlim : (Ψ wStar).toReal - (Ψ y).toReal ≤ ⟪Υ wStar, y - wStar⟫ :=
        ge_of_tendsto htend_inner hev_ge
      rw [← EReal.coe_toReal hw_top (hΨ_bot wStar), ← EReal.coe_toReal hy_top (hΨ_bot y),
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- Repaired Lemma (`\ref{MOPlemm}`): under convexity of `Ω` and `Ψ`, continuity of `Υ`, and
`(A1*)` (`IsPsiPseudomonotoneOn Ω Υ Ψ`), `wStar` solves `MVIP(Υ, Ω, Ψ)` iff `wStar ∈ Ω` and
`(wStar, wStar)` is a saddle point of `Papers.arxiv_2605_00002.mopKernel Υ Ψ` on `Ω × Ω`. -/
theorem isMixedVariationalInequalitySol_iff_isSaddlePointOn_mopKernel
    {Ω : Set H} {Υ : H → H} {Ψ : H → EReal}
    (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤)
    (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΥ_cont : ContinuousOn Υ Ω) (hA1s : IsPsiPseudomonotoneOn Ω Υ Ψ) {wStar : H} :
    IsMixedVariationalInequalitySol Ω Υ Ψ wStar ↔
      wStar ∈ Ω ∧ IsSaddlePointOn Ω Ω (mopKernel Υ Ψ) wStar wStar := by
  constructor
  · intro hw
    have hsup := (lemMOP1_iff hΨ_bot hdom).mp hw
    have hinf := (isMixedVariationalInequalitySol_iff_minty_mop
      hΩ_conv hΨ_bot hdom hΨ_conv hΥ_cont hA1s).mp hw
    refine ⟨hw.mem, fun x hx y hy ↦ ?_⟩
    exact (hsup.2 ▸ le_iSup₂_of_le y hy le_rfl).trans (hinf.2 ▸ iInf₂_le x hx)
  · rintro ⟨hw, hsad⟩
    have hw_top : Ψ wStar ≠ ⊤ := by
      intro htop
      obtain ⟨x₀, hx₀, hx₀_top⟩ := hdom
      have hle := hsad x₀ hx₀ x₀ hx₀
      rw [mopKernel_def, htop, EReal.coe_add_top, EReal.top_sub hx₀_top,
        mopKernel_def, htop, EReal.sub_top] at hle
      exact absurd hle (by decide)
    have hsup_eq : (⨆ y ∈ Ω, mopKernel Υ Ψ wStar y) = 0 := by
      refine le_antisymm ?_ (zero_le_biSup_mopKernel hΨ_bot hdom hw)
      refine iSup₂_le fun y hy ↦ ?_
      simpa only [mopKernel_self_of_ne_top_ne_bot hw_top (hΨ_bot wStar)] using hsad wStar hw y hy
    exact (lemMOP1_iff hΨ_bot hdom).mpr ⟨hw, hsup_eq⟩

/-- Minimax and maximin value equality `inf sup = sup inf = 0` at a solution `wStar` of
`MVIP(Υ, Ω, Ψ)` (`\ref{MOPlemm}`), attained at `wStar`. -/
theorem mop_saddle_value_eq_zero
    {Ω : Set H} {Υ : H → H} {Ψ : H → EReal}
    (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤)
    (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΥ_cont : ContinuousOn Υ Ω) (hA1s : IsPsiPseudomonotoneOn Ω Υ Ψ) {wStar : H}
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar) :
    (⨆ y ∈ Ω, mopKernel Υ Ψ wStar y) = 0 ∧
      (⨅ w ∈ Ω, mopKernel Υ Ψ w wStar) = 0 ∧
      (⨅ w ∈ Ω, ⨆ y ∈ Ω, mopKernel Υ Ψ w y) = 0 ∧
      (⨆ y ∈ Ω, ⨅ w ∈ Ω, mopKernel Υ Ψ w y) = 0 := by
  have hsup := (lemMOP1_iff hΨ_bot hdom).mp hwStar
  have hinf := (isMixedVariationalInequalitySol_iff_minty_mop
    hΩ_conv hΨ_bot hdom hΨ_conv hΥ_cont hA1s).mp hwStar
  have hminimax : (⨅ w ∈ Ω, ⨆ y ∈ Ω, mopKernel Υ Ψ w y) = 0 :=
    (minimax_mopKernel_eq_zero_of_sol hΨ_bot hdom hwStar).1
  have hmaximin : (⨆ y ∈ Ω, ⨅ w ∈ Ω, mopKernel Υ Ψ w y) = 0 := by
    refine le_antisymm ?_ (hinf.2 ▸ le_iSup₂_of_le wStar hwStar.mem le_rfl)
    exact iSup₂_le fun y hy ↦ biInf_mopKernel_le_zero hΨ_bot hdom hy
  exact ⟨hsup.2, hinf.2, hminimax, hmaximin⟩

end MOPEquivalences

/-! ### 3. General Product-Space Minimax Problems (Section 4.2) -/

section ProductMOPBasic

variable {H₁ H₂ : Type*}

/-- Product constraint subset `Ω₁ × Ω₂` embedded in `WithLp 2 (H₁ × H₂)`. -/
def prodConstraintSet (Ω₁ : Set H₁) (Ω₂ : Set H₂) : Set (WithLp 2 (H₁ × H₂)) :=
  {z | (WithLp.ofLp z).1 ∈ Ω₁ ∧ (WithLp.ofLp z).2 ∈ Ω₂}

/-- Definitional unfolding of `Papers.arxiv_2605_00002.prodConstraintSet`. -/
lemma prodConstraintSet_def (Ω₁ : Set H₁) (Ω₂ : Set H₂) :
    prodConstraintSet Ω₁ Ω₂ = {z | (WithLp.ofLp z).1 ∈ Ω₁ ∧ (WithLp.ofLp z).2 ∈ Ω₂} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2605_00002.prodConstraintSet`. -/
@[simp, grind =]
theorem mem_prodConstraintSet_iff {Ω₁ : Set H₁} {Ω₂ : Set H₂} {z : WithLp 2 (H₁ × H₂)} :
    z ∈ prodConstraintSet Ω₁ Ω₂ ↔ (WithLp.ofLp z).1 ∈ Ω₁ ∧ (WithLp.ofLp z).2 ∈ Ω₂ :=
  Iff.rfl

/-- Separable extended-real regularizer `Ψ(w, y) = Ψ₁(w) + Ψ₂(y)` on `WithLp 2 (H₁ × H₂)`. -/
noncomputable def prodPsi (Ψ₁ : H₁ → EReal) (Ψ₂ : H₂ → EReal)
    (z : WithLp 2 (H₁ × H₂)) : EReal :=
  Ψ₁ (WithLp.ofLp z).1 + Ψ₂ (WithLp.ofLp z).2

/-- Definitional unfolding of `Papers.arxiv_2605_00002.prodPsi`. -/
lemma prodPsi_def (Ψ₁ : H₁ → EReal) (Ψ₂ : H₂ → EReal) (z : WithLp 2 (H₁ × H₂)) :
    prodPsi Ψ₁ Ψ₂ z = Ψ₁ (WithLp.ofLp z).1 + Ψ₂ (WithLp.ofLp z).2 :=
  rfl

/-- Evaluation of `Papers.arxiv_2605_00002.prodPsi` at `WithLp.toLp 2 (w, y)`. -/
@[simp, grind =]
theorem prodPsi_toLp (Ψ₁ : H₁ → EReal) (Ψ₂ : H₂ → EReal) (w : H₁) (y : H₂) :
    prodPsi Ψ₁ Ψ₂ (WithLp.toLp 2 (w, y)) = Ψ₁ w + Ψ₂ y :=
  rfl

/-- Zero-regularizer specialization `prodPsi 0 0 = 0`. -/
@[simp]
theorem prodPsi_zero :
    prodPsi (0 : H₁ → EReal) (0 : H₂ → EReal) = 0 := by
  ext z
  simp [prodPsi_def]

theorem prodPsi_ne_bot {Ψ₁ : H₁ → EReal} {Ψ₂ : H₂ → EReal}
    (h₁ : ∀ x, Ψ₁ x ≠ ⊥) (h₂ : ∀ y, Ψ₂ y ≠ ⊥) (z : WithLp 2 (H₁ × H₂)) :
    prodPsi Ψ₁ Ψ₂ z ≠ ⊥ := by
  rw [prodPsi_def]
  exact EReal.add_ne_bot_iff.mpr ⟨h₁ _, h₂ _⟩

/-- Primal–dual saddle gradient operator `(∇_w M, -∇_y M)` on `WithLp 2 (H₁ × H₂)`. -/
def mopSaddleField [Neg H₂] (g₁ : H₁ × H₂ → H₁) (g₂ : H₁ × H₂ → H₂)
    (z : WithLp 2 (H₁ × H₂)) : WithLp 2 (H₁ × H₂) :=
  WithLp.toLp 2 (g₁ (WithLp.ofLp z), -g₂ (WithLp.ofLp z))

/-- Definitional unfolding of `Papers.arxiv_2605_00002.mopSaddleField`. -/
lemma mopSaddleField_def [Neg H₂] (g₁ : H₁ × H₂ → H₁) (g₂ : H₁ × H₂ → H₂)
    (z : WithLp 2 (H₁ × H₂)) :
    mopSaddleField g₁ g₂ z = WithLp.toLp 2 (g₁ (WithLp.ofLp z), -g₂ (WithLp.ofLp z)) :=
  rfl

/-- Evaluation of `Papers.arxiv_2605_00002.mopSaddleField` at `WithLp.toLp 2 (w, y)`. -/
@[simp, grind =]
theorem mopSaddleField_toLp [Neg H₂] (g₁ : H₁ × H₂ → H₁) (g₂ : H₁ × H₂ → H₂) (w : H₁) (y : H₂) :
    mopSaddleField g₁ g₂ (WithLp.toLp 2 (w, y)) = WithLp.toLp 2 (g₁ (w, y), -g₂ (w, y)) :=
  rfl

end ProductMOPBasic

section ProductMOPDefs

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

omit [InnerProductSpace ℝ H₁] [InnerProductSpace ℝ H₂] in
theorem isClosed_prodConstraintSet {Ω₁ : Set H₁} {Ω₂ : Set H₂}
    (h₁ : IsClosed Ω₁) (h₂ : IsClosed Ω₂) :
    IsClosed (prodConstraintSet Ω₁ Ω₂) := by
  have h1 : IsClosed {z : WithLp 2 (H₁ × H₂) | (WithLp.ofLp z).1 ∈ Ω₁} :=
    h₁.preimage (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 H₁ H₂))
  have h2 : IsClosed {z : WithLp 2 (H₁ × H₂) | (WithLp.ofLp z).2 ∈ Ω₂} :=
    h₂.preimage (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 H₁ H₂))
  exact h1.inter h2

theorem convex_prodConstraintSet {Ω₁ : Set H₁} {Ω₂ : Set H₂}
    (h₁ : Convex ℝ Ω₁) (h₂ : Convex ℝ Ω₂) :
    Convex ℝ (prodConstraintSet Ω₁ Ω₂) := by
  intro x hx y hy a b ha hb hab
  refine ⟨h₁ hx.1 hy.1 ha hb hab, h₂ hx.2 hy.2 ha hb hab⟩

theorem convex_epigraph_prodPsi {Ψ₁ : H₁ → EReal} {Ψ₂ : H₂ → EReal}
    (hbot₁ : ∀ x, Ψ₁ x ≠ ⊥) (hbot₂ : ∀ y, Ψ₂ y ≠ ⊥)
    (hconv₁ : Convex ℝ {p : H₁ × ℝ | Ψ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : H₂ × ℝ | Ψ₂ p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : WithLp 2 (H₁ × H₂) × ℝ | prodPsi Ψ₁ Ψ₂ p.1 ≤ (p.2 : EReal)} := by
  intro ⟨z, r⟩ hz ⟨w, s⟩ hw a b ha hb hab
  simp only [mem_ofPred_eq, prodPsi_def, Prod.fst_add, Prod.smul_fst,
    WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hz hw ⊢
  have hz_top : Ψ₁ (WithLp.ofLp z).1 + Ψ₂ (WithLp.ofLp z).2 ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top r) hz
  have hw_top : Ψ₁ (WithLp.ofLp w).1 + Ψ₂ (WithLp.ofLp w).2 ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top s) hw
  obtain ⟨hz₁_top, hz₂_top⟩ :=
    (EReal.add_ne_top_iff_ne_top₂ (hbot₁ _) (hbot₂ _)).mp hz_top
  obtain ⟨hw₁_top, hw₂_top⟩ :=
    (EReal.add_ne_top_iff_ne_top₂ (hbot₁ _) (hbot₂ _)).mp hw_top
  have h1 := TauCeti.le_coe_of_convex_epigraph hconv₁ hz₁_top hw₁_top ha hb hab
  have h2 := TauCeti.le_coe_of_convex_epigraph hconv₂ hz₂_top hw₂_top ha hb hab
  have hadd := add_le_add h1 h2
  rw [← EReal.coe_toReal hz₁_top (hbot₁ _), ← EReal.coe_toReal hz₂_top (hbot₂ _),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hz
  rw [← EReal.coe_toReal hw₁_top (hbot₁ _), ← EReal.coe_toReal hw₂_top (hbot₂ _),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hw
  have hle : ((a * (Ψ₁ (WithLp.ofLp z).1).toReal + b * (Ψ₁ (WithLp.ofLp w).1).toReal : ℝ) :
      EReal) + ((a * (Ψ₂ (WithLp.ofLp z).2).toReal + b * (Ψ₂ (WithLp.ofLp w).2).toReal : ℝ) :
      EReal) ≤ ((a * r + b * s : ℝ) : EReal) := by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith
  exact hadd.trans hle

omit [InnerProductSpace ℝ H₁] [InnerProductSpace ℝ H₂] in
theorem lowerSemicontinuous_prodPsi {Ψ₁ : H₁ → EReal} {Ψ₂ : H₂ → EReal}
    (hbot₁ : ∀ x, Ψ₁ x ≠ ⊥) (hbot₂ : ∀ y, Ψ₂ y ≠ ⊥)
    (hlsc₁ : LowerSemicontinuous Ψ₁) (hlsc₂ : LowerSemicontinuous Ψ₂) :
    LowerSemicontinuous (prodPsi Ψ₁ Ψ₂) := by
  intro z r hr
  rcases eq_or_ne r ⊥ with rfl | hr_bot
  · exact Eventually.of_forall fun w ↦ bot_lt_iff_ne_bot.2 (prodPsi_ne_bot hbot₁ hbot₂ w)
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · exact absurd hr not_top_lt
  set a : ℝ := r.toReal
  rw [← EReal.coe_toReal hr_top hr_bot] at hr ⊢
  have hofLp₁ : Continuous (fun w : WithLp 2 (H₁ × H₂) ↦ (WithLp.ofLp w).1) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 H₁ H₂)
  have hofLp₂ : Continuous (fun w : WithLp 2 (H₁ × H₂) ↦ (WithLp.ofLp w).2) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 H₁ H₂)
  have hstep : ∀ (c₁ c₂ : ℝ), c₁ + c₂ > a →
      (c₁ : EReal) < Ψ₁ (WithLp.ofLp z).1 → (c₂ : EReal) < Ψ₂ (WithLp.ofLp z).2 →
      ∀ᶠ w in 𝓝 z, (a : EReal) < prodPsi Ψ₁ Ψ₂ w := by
    intro c₁ c₂ hca hc₁ hc₂
    have hev₁ : ∀ᶠ w in 𝓝 z, (c₁ : EReal) < Ψ₁ (WithLp.ofLp w).1 :=
      (hofLp₁.continuousAt).eventually (hlsc₁ _ _ hc₁)
    have hev₂ : ∀ᶠ w in 𝓝 z, (c₂ : EReal) < Ψ₂ (WithLp.ofLp w).2 :=
      (hofLp₂.continuousAt).eventually (hlsc₂ _ _ hc₂)
    filter_upwards [hev₁, hev₂] with w hw₁ hw₂
    have ha_lt : (a : EReal) < (c₁ : EReal) + (c₂ : EReal) := by
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      exact hca
    exact ha_lt.trans (EReal.add_lt_add hw₁ hw₂)
  rcases eq_or_ne (Ψ₁ (WithLp.ofLp z).1) ⊤ with hz₁ | hz₁
  · have hbot2' : ⊥ < Ψ₂ (WithLp.ofLp z).2 := bot_lt_iff_ne_bot.mpr (hbot₂ _)
    obtain ⟨c₂, hc₂_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hbot2'
    rcases eq_or_ne (Ψ₂ (WithLp.ofLp z).2) ⊤ with hz₂ | hz₂
    · exact hstep (|a| + 1) 1 (by linarith [abs_nonneg a, le_abs_self a])
        (hz₁ ▸ EReal.coe_lt_top _) (hz₂ ▸ EReal.coe_lt_top _)
    · set b₂ := (Ψ₂ (WithLp.ofLp z).2).toReal
      have hb₂ : (b₂ : EReal) = Ψ₂ (WithLp.ofLp z).2 := EReal.coe_toReal hz₂ (hbot₂ _)
      exact hstep (a - b₂ + 2) (b₂ - 1) (by linarith) (hz₁ ▸ EReal.coe_lt_top _)
        (by rw [← hb₂, EReal.coe_lt_coe_iff]; linarith)
  · rcases eq_or_ne (Ψ₂ (WithLp.ofLp z).2) ⊤ with hz₂ | hz₂
    · set b₁ := (Ψ₁ (WithLp.ofLp z).1).toReal
      have hb₁ : (b₁ : EReal) = Ψ₁ (WithLp.ofLp z).1 := EReal.coe_toReal hz₁ (hbot₁ _)
      exact hstep (b₁ - 1) (a - b₁ + 2) (by linarith)
        (by rw [← hb₁, EReal.coe_lt_coe_iff]; linarith) (hz₂ ▸ EReal.coe_lt_top _)
    · set b₁ := (Ψ₁ (WithLp.ofLp z).1).toReal
      set b₂ := (Ψ₂ (WithLp.ofLp z).2).toReal
      have hb₁ : (b₁ : EReal) = Ψ₁ (WithLp.ofLp z).1 := EReal.coe_toReal hz₁ (hbot₁ _)
      have hb₂ : (b₂ : EReal) = Ψ₂ (WithLp.ofLp z).2 := EReal.coe_toReal hz₂ (hbot₂ _)
      rw [prodPsi_def, ← hb₁, ← hb₂, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at hr
      set ε := (b₁ + b₂ - a) / 3
      exact hstep (b₁ - ε) (b₂ - ε) (by dsimp only [ε]; linarith)
        (by rw [← hb₁, EReal.coe_lt_coe_iff]; dsimp only [ε]; linarith)
        (by rw [← hb₂, EReal.coe_lt_coe_iff]; dsimp only [ε]; linarith)

end ProductMOPDefs

section ProductMOPTheorems

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Coupled strongly convex–concave strong monotonicity (`(A6)` with `ζ = min ζ₁ ζ₂`)**:
if `M(·, y)` is `ζ₁`-strongly convex on `Ω₁` and `y ↦ -M(w, y)` is `ζ₂`-strongly convex on `Ω₂`
with partial Fréchet gradients `(g₁, g₂)`, then `Papers.arxiv_2605_00002.mopSaddleField g₁ g₂` is
`(min ζ₁ ζ₂)`-strongly monotone on `Papers.arxiv_2605_00002.prodConstraintSet Ω₁ Ω₂`, hence
satisfies `(A6)`
for any separable regularizer `Papers.arxiv_2605_00002.prodPsi Ψ₁ Ψ₂`. -/
theorem isPsiStronglyPseudomonotoneOn_mopSaddleField_of_strongConvexConcave
    {Ω₁ : Set H₁} {Ω₂ : Set H₂} {ζ₁ ζ₂ : ℝ}
    {M : H₁ → H₂ → ℝ} {g₁ : H₁ × H₂ → H₁} {g₂ : H₁ × H₂ → H₂}
    {Ψ₁ : H₁ → EReal} {Ψ₂ : H₂ → EReal}
    (hΨ₁_bot : ∀ x, Ψ₁ x ≠ ⊥) (hΨ₂_bot : ∀ y, Ψ₂ y ≠ ⊥)
    (hM_conv : ∀ y ∈ Ω₂, StrongConvexOn Ω₁ ζ₁ (fun w ↦ M w y))
    (hM_conc : ∀ w ∈ Ω₁, StrongConvexOn Ω₂ ζ₂ (fun y ↦ -M w y))
    (hg₁ : ∀ w ∈ Ω₁, ∀ y ∈ Ω₂, HasFDerivWithinAt (fun w' ↦ M w' y) (innerSL ℝ (g₁ (w, y))) Ω₁ w)
    (hg₂ : ∀ w ∈ Ω₁, ∀ y ∈ Ω₂,
      HasFDerivWithinAt (fun y' ↦ -M w y') (innerSL ℝ (-g₂ (w, y))) Ω₂ y) :
    IsPsiStronglyPseudomonotoneOn (prodConstraintSet Ω₁ Ω₂) (min ζ₁ ζ₂)
      (mopSaddleField g₁ g₂) (prodPsi Ψ₁ Ψ₂) := by
  refine isPsiStronglyPseudomonotoneOn_of_isStronglyMonotoneOperatorOn
    (prodPsi_ne_bot hΨ₁_bot hΨ₂_bot) ?_
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  rintro z₁ hz₁ z₂ hz₂
  rcases hz₁ with ⟨hw₁, hy₁⟩
  rcases hz₂ with ⟨hw₂, hy₂⟩
  have hA := (hM_conv _ hy₁).add_add_le_of_hasFDerivWithinAt hw₁ hw₂ (hg₁ _ hw₁ _ hy₁)
  have hB := (hM_conv _ hy₂).add_add_le_of_hasFDerivWithinAt hw₂ hw₁ (hg₁ _ hw₂ _ hy₂)
  have hC := (hM_conc _ hw₁).add_add_le_of_hasFDerivWithinAt hy₁ hy₂ (hg₂ _ hw₁ _ hy₁)
  have hD := (hM_conc _ hw₂).add_add_le_of_hasFDerivWithinAt hy₂ hy₁ (hg₂ _ hw₂ _ hy₂)
  simp only [innerSL_apply_apply, Prod.mk.eta] at hA hB hC hD
  rw [norm_sub_rev (WithLp.ofLp z₂).1 (WithLp.ofLp z₁).1] at hA
  rw [norm_sub_rev (WithLp.ofLp z₂).2 (WithLp.ofLp z₁).2] at hC
  have hsum :
      ζ₁ * ‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ ^ 2 +
          ζ₂ * ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ ^ 2 ≤
        ⟪g₁ (WithLp.ofLp z₁) - g₁ (WithLp.ofLp z₂), (WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1⟫ +
          ⟪(-g₂ (WithLp.ofLp z₁)) - (-g₂ (WithLp.ofLp z₂)),
            (WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2⟫ := by
    rw [← neg_sub (WithLp.ofLp z₁).1 (WithLp.ofLp z₂).1, inner_neg_right] at hA
    rw [← neg_sub (WithLp.ofLp z₁).2 (WithLp.ofLp z₂).2, inner_neg_right] at hC
    rw [inner_sub_left, inner_sub_left]
    linarith
  have hnorm_sq : ‖z₁ - z₂‖ ^ 2 =
      ‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ ^ 2 +
        ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ ^ 2 := by
    simpa [WithLp.ofLp_sub] using WithLp.prod_norm_sq_eq_of_L2 (z₁ - z₂)
  have hmin_le : min ζ₁ ζ₂ * ‖z₁ - z₂‖ ^ 2 ≤
      ζ₁ * ‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ ^ 2 +
        ζ₂ * ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ ^ 2 := by
    rw [hnorm_sq, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  refine hmin_le.trans (hsum.trans_eq ?_)
  rw [WithLp.prod_inner_apply, WithLp.ofLp_sub, WithLp.ofLp_sub]
  simp only [mopSaddleField_def, WithLp.ofLp_toLp, Prod.fst_sub, Prod.snd_sub]

/-- Regularized convex–concave saddle-point equivalence: when `M` is convex on `Ω₁` in `w` and
concave on `Ω₂` in `y` with partial Fréchet gradients `(g₁, g₂)` and separable convex
regularizers `Ψ₁, Ψ₂`, `WithLp.toLp 2 (wStar, yStar)` solves the product MVIP iff
`wStar ∈ Ω₁`, `yStar ∈ Ω₂`, `Ψ₁ wStar` and `Ψ₂ yStar` are finite, and
`(M wStar y : EReal) + Ψ₁ wStar + Ψ₂ yStar ≤ (M w yStar : EReal) + Ψ₁ w + Ψ₂ y` for all
`(w, y) ∈ Ω₁ × Ω₂`. -/
theorem isMixedVariationalInequalitySol_prod_iff_isSaddlePointOn
    {Ω₁ : Set H₁} {Ω₂ : Set H₂} {M : H₁ → H₂ → ℝ} {g₁ : H₁ × H₂ → H₁} {g₂ : H₁ × H₂ → H₂}
    {Ψ₁ : H₁ → EReal} {Ψ₂ : H₂ → EReal}
    (hΩ₁_conv : Convex ℝ Ω₁) (hΩ₂_conv : Convex ℝ Ω₂)
    (hΨ₁_bot : ∀ x, Ψ₁ x ≠ ⊥) (hΨ₂_bot : ∀ y, Ψ₂ y ≠ ⊥)
    (hΨ₁_conv : Convex ℝ {p : H₁ × ℝ | Ψ₁ p.1 ≤ (p.2 : EReal)})
    (hΨ₂_conv : Convex ℝ {p : H₂ × ℝ | Ψ₂ p.1 ≤ (p.2 : EReal)})
    (hM_conv : ∀ y ∈ Ω₂, ConvexOn ℝ Ω₁ (fun w ↦ M w y))
    (hM_conc : ∀ w ∈ Ω₁, ConcaveOn ℝ Ω₂ (fun y ↦ M w y))
    (hg₁ : ∀ w ∈ Ω₁, ∀ y ∈ Ω₂, HasFDerivWithinAt (fun w' ↦ M w' y) (innerSL ℝ (g₁ (w, y))) Ω₁ w)
    (hg₂ : ∀ w ∈ Ω₁, ∀ y ∈ Ω₂,
      HasFDerivWithinAt (fun y' ↦ -M w y') (innerSL ℝ (-g₂ (w, y))) Ω₂ y)
    {wStar : H₁} {yStar : H₂} :
    IsMixedVariationalInequalitySol (prodConstraintSet Ω₁ Ω₂) (mopSaddleField g₁ g₂)
        (prodPsi Ψ₁ Ψ₂) (WithLp.toLp 2 (wStar, yStar)) ↔
      wStar ∈ Ω₁ ∧ yStar ∈ Ω₂ ∧ Ψ₁ wStar ≠ ⊤ ∧ Ψ₂ yStar ≠ ⊤ ∧
        ∀ w ∈ Ω₁, ∀ y ∈ Ω₂,
          ((M wStar y : ℝ) : EReal) + Ψ₁ wStar + Ψ₂ yStar ≤
            ((M w yStar : ℝ) : EReal) + Ψ₁ w + Ψ₂ y := by
  constructor
  · intro hsol
    rcases hsol.mem with ⟨hwStar, hyStar⟩
    have htop := (EReal.add_ne_top_iff_ne_top₂ (hΨ₁_bot wStar) (hΨ₂_bot yStar)).mp
      (by simpa using hsol.2.2.1)
    refine ⟨hwStar, hyStar, htop.1, htop.2, fun w hw y hy ↦ ?_⟩
    have hw_ineq := hsol.2.2.2 (WithLp.toLp 2 (w, yStar)) ⟨hw, hyStar⟩
    have hy_ineq := hsol.2.2.2 (WithLp.toLp 2 (wStar, y)) ⟨hwStar, hy⟩
    rw [prodPsi_toLp, prodPsi_toLp, mopSaddleField_toLp, WithLp.prod_inner_apply]
      at hw_ineq hy_ineq
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, sub_self,
      inner_zero_right, add_zero, zero_add] at hw_ineq hy_ineq
    have hM1 := (strongConvexOn_zero.mpr (hM_conv yStar hyStar)).add_add_le_of_hasFDerivWithinAt
      hwStar hw (hg₁ wStar hwStar yStar hyStar)
    have hM2 :=
      (strongConvexOn_zero.mpr (hM_conc wStar hwStar).neg).add_add_le_of_hasFDerivWithinAt
        hyStar hy (hg₂ wStar hwStar yStar hyStar)
    simp only [innerSL_apply_apply, zero_div, zero_mul, add_zero] at hM1 hM2
    rcases eq_or_ne (Ψ₁ w) ⊤ with hw_top | hw_top
    · rw [hw_top, EReal.coe_add_top, EReal.top_add_of_ne_bot (hΨ₂_bot y)]
      exact le_top
    · rcases eq_or_ne (Ψ₂ y) ⊤ with hy_top | hy_top
      · rw [hy_top, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _,
          hΨ₁_bot w⟩)]
        exact le_top
      · rw [← EReal.coe_toReal htop.1 (hΨ₁_bot wStar),
          ← EReal.coe_toReal htop.2 (hΨ₂_bot yStar),
          ← EReal.coe_toReal hw_top (hΨ₁_bot w),
          ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hw_ineq
        rw [← EReal.coe_toReal htop.1 (hΨ₁_bot wStar),
          ← EReal.coe_toReal htop.2 (hΨ₂_bot yStar),
          ← EReal.coe_toReal hy_top (hΨ₂_bot y),
          ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy_ineq
        rw [← EReal.coe_toReal htop.1 (hΨ₁_bot wStar),
          ← EReal.coe_toReal htop.2 (hΨ₂_bot yStar),
          ← EReal.coe_toReal hw_top (hΨ₁_bot w),
          ← EReal.coe_toReal hy_top (hΨ₂_bot y),
          ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        change -M wStar yStar + ⟪-g₂ (wStar, yStar), y - yStar⟫ ≤ -M wStar y at hM2
        linarith
  · rintro ⟨hwStar, hyStar, hw_top, hy_top, hsad⟩
    refine ⟨⟨hwStar, hyStar⟩, prodPsi_ne_bot hΨ₁_bot hΨ₂_bot _, ?_, fun z hz ↦ ?_⟩
    · rw [prodPsi_toLp]
      exact EReal.add_ne_top hw_top hy_top
    · set w := (WithLp.ofLp z).1
      set y := (WithLp.ofLp z).2
      have hw : w ∈ Ω₁ := hz.1
      have hy : y ∈ Ω₂ := hz.2
      rw [prodPsi_toLp, prodPsi_def, mopSaddleField_toLp, WithLp.prod_inner_apply]
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
      rcases eq_or_ne (Ψ₁ w) ⊤ with hw_top' | hw_top'
      · rw [hw_top', EReal.top_add_of_ne_bot (hΨ₂_bot y), EReal.top_add_coe]
        exact le_top
      · rcases eq_or_ne (Ψ₂ y) ⊤ with hy_top' | hy_top'
        · rw [hy_top', EReal.add_top_of_ne_bot (hΨ₁_bot w), EReal.top_add_coe]
          exact le_top
        · have hsad_w := hsad w hw yStar hyStar
          have hsad_y := hsad wStar hwStar y hy
          rw [← EReal.coe_toReal hw_top (hΨ₁_bot wStar),
            ← EReal.coe_toReal hy_top (hΨ₂_bot yStar),
            ← EReal.coe_toReal hw_top' (hΨ₁_bot w),
            ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
            EReal.coe_le_coe_iff] at hsad_w
          rw [← EReal.coe_toReal hw_top (hΨ₁_bot wStar),
            ← EReal.coe_toReal hy_top (hΨ₂_bot yStar),
            ← EReal.coe_toReal hy_top' (hΨ₂_bot y),
            ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
            EReal.coe_le_coe_iff] at hsad_y
          let φ₁ : ℝ → ℝ := (fun w' ↦ M w' yStar) ∘ AffineMap.lineMap (k := ℝ) wStar w
          have hderiv₁ :
              HasDerivWithinAt φ₁ ⟪g₁ (wStar, yStar), w - wStar⟫ (Icc 0 1) 0 := by
            have hmem : ∀ t ∈ Icc (0 : ℝ) 1,
                AffineMap.lineMap (k := ℝ) wStar w t ∈ Ω₁ := fun t ht ↦ by
              rw [AffineMap.lineMap_apply_module]
              exact hΩ₁_conv hwStar hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
            have hg1_0 : HasFDerivWithinAt (fun w' ↦ M w' yStar)
                (innerSL ℝ (g₁ (wStar, yStar))) Ω₁
                (AffineMap.lineMap (k := ℝ) wStar w 0) := by
              rw [AffineMap.lineMap_apply_zero]
              exact hg₁ wStar hwStar yStar hyStar
            exact (hg1_0.comp_hasDerivWithinAt 0
              (AffineMap.hasDerivAt_lineMap (x := 0)).hasDerivWithinAt hmem).congr_deriv rfl
          have hslope₁ :
              ⟪g₁ (wStar, yStar), w - wStar⟫ ≥ (Ψ₁ wStar).toReal - (Ψ₁ w).toReal := by
            have hderiv_ioo :
                HasDerivWithinAt φ₁ ⟪g₁ (wStar, yStar), w - wStar⟫ (Ioo 0 1) 0 :=
              hderiv₁.mono Ioo_subset_Icc_self
            have hlim : Tendsto (slope φ₁ 0) (𝓝[>] 0) (𝓝 ⟪g₁ (wStar, yStar), w - wStar⟫) := by
              rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
              exact (hasDerivWithinAt_iff_tendsto_slope'
                (by simp : (0 : ℝ) ∉ Ioo (0 : ℝ) 1)).mp hderiv_ioo
            have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
                (Ψ₁ wStar).toReal - (Ψ₁ w).toReal ≤ slope φ₁ 0 t := by
              filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
              set w_t := (1 - t) • wStar + t • w
              have hwt_mem : w_t ∈ Ω₁ :=
                hΩ₁_conv hwStar hw (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
              have hΨ_epi := TauCeti.le_coe_of_convex_epigraph hΨ₁_conv hw_top hw_top'
                (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
              have hΨ_top : Ψ₁ w_t ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hΨ_epi
              have hΨ_real := EReal.toReal_le_toReal hΨ_epi (hΨ₁_bot w_t) (EReal.coe_ne_top _)
              rw [EReal.toReal_coe] at hΨ_real
              have hsad_t := hsad w_t hwt_mem yStar hyStar
              rw [← EReal.coe_toReal hw_top (hΨ₁_bot wStar),
                ← EReal.coe_toReal hy_top (hΨ₂_bot yStar),
                ← EReal.coe_toReal hΨ_top (hΨ₁_bot w_t),
                ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
                EReal.coe_le_coe_iff] at hsad_t
              simp only [slope_def_field, φ₁, Function.comp_apply, AffineMap.lineMap_apply_module,
                sub_zero, zero_smul, one_smul, add_zero]
              rw [le_div_iff₀ ht.1]
              change ((Ψ₁ wStar).toReal - (Ψ₁ w).toReal) * t ≤ M w_t yStar - M wStar yStar
              nlinarith
            exact ge_of_tendsto hlim hev
          let φ₂ : ℝ → ℝ := (fun y' ↦ -M wStar y') ∘ AffineMap.lineMap (k := ℝ) yStar y
          have hderiv₂ :
              HasDerivWithinAt φ₂ ⟪-g₂ (wStar, yStar), y - yStar⟫ (Icc 0 1) 0 := by
            have hmem : ∀ t ∈ Icc (0 : ℝ) 1,
                AffineMap.lineMap (k := ℝ) yStar y t ∈ Ω₂ := fun t ht ↦ by
              rw [AffineMap.lineMap_apply_module]
              exact hΩ₂_conv hyStar hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
            have hg2_0 : HasFDerivWithinAt (fun y' ↦ -M wStar y')
                (innerSL ℝ (-g₂ (wStar, yStar))) Ω₂
                (AffineMap.lineMap (k := ℝ) yStar y 0) := by
              rw [AffineMap.lineMap_apply_zero]
              exact hg₂ wStar hwStar yStar hyStar
            exact (hg2_0.comp_hasDerivWithinAt 0
              (AffineMap.hasDerivAt_lineMap (x := 0)).hasDerivWithinAt hmem).congr_deriv rfl
          have hslope₂ :
              ⟪-g₂ (wStar, yStar), y - yStar⟫ ≥ (Ψ₂ yStar).toReal - (Ψ₂ y).toReal := by
            have hderiv_ioo :
                HasDerivWithinAt φ₂ ⟪-g₂ (wStar, yStar), y - yStar⟫ (Ioo 0 1) 0 :=
              hderiv₂.mono Ioo_subset_Icc_self
            have hlim : Tendsto (slope φ₂ 0) (𝓝[>] 0) (𝓝 ⟪-g₂ (wStar, yStar), y - yStar⟫) := by
              rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
              exact (hasDerivWithinAt_iff_tendsto_slope'
                (by simp : (0 : ℝ) ∉ Ioo (0 : ℝ) 1)).mp hderiv_ioo
            have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
                (Ψ₂ yStar).toReal - (Ψ₂ y).toReal ≤ slope φ₂ 0 t := by
              filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
              set y_t := (1 - t) • yStar + t • y
              have hyt_mem : y_t ∈ Ω₂ :=
                hΩ₂_conv hyStar hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
              have hΨ_epi := TauCeti.le_coe_of_convex_epigraph hΨ₂_conv hy_top hy_top'
                (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
              have hΨ_top : Ψ₂ y_t ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hΨ_epi
              have hΨ_real := EReal.toReal_le_toReal hΨ_epi (hΨ₂_bot y_t) (EReal.coe_ne_top _)
              rw [EReal.toReal_coe] at hΨ_real
              have hsad_t := hsad wStar hwStar y_t hyt_mem
              rw [← EReal.coe_toReal hw_top (hΨ₁_bot wStar),
                ← EReal.coe_toReal hy_top (hΨ₂_bot yStar),
                ← EReal.coe_toReal hΨ_top (hΨ₂_bot y_t),
                ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
                EReal.coe_le_coe_iff] at hsad_t
              simp only [slope_def_field, φ₂, Function.comp_apply, AffineMap.lineMap_apply_module,
                sub_zero, zero_smul, one_smul, add_zero]
              rw [le_div_iff₀ ht.1]
              change ((Ψ₂ yStar).toReal - (Ψ₂ y).toReal) * t ≤ -M wStar y_t - -M wStar yStar
              nlinarith
            exact ge_of_tendsto hlim hev
          rw [← EReal.coe_toReal hw_top (hΨ₁_bot wStar),
            ← EReal.coe_toReal hy_top (hΨ₂_bot yStar),
            ← EReal.coe_toReal hw_top' (hΨ₁_bot w),
            ← EReal.coe_toReal hy_top' (hΨ₂_bot y),
            ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
          linarith

/-- Unregularized convex–concave saddle-point equivalence (`Ψ₁ = Ψ₂ = 0`):
`WithLp.toLp 2 (wStar, yStar)` solves the product MVIP iff `wStar ∈ Ω₁`, `yStar ∈ Ω₂`, and
`IsSaddlePointOn Ω₁ Ω₂ M wStar yStar`. -/
theorem isMixedVariationalInequalitySol_prod_iff_isSaddlePointOn_zero
    {Ω₁ : Set H₁} {Ω₂ : Set H₂} {M : H₁ → H₂ → ℝ} {g₁ : H₁ × H₂ → H₁} {g₂ : H₁ × H₂ → H₂}
    (hΩ₁_conv : Convex ℝ Ω₁) (hΩ₂_conv : Convex ℝ Ω₂)
    (hM_conv : ∀ y ∈ Ω₂, ConvexOn ℝ Ω₁ (fun w ↦ M w y))
    (hM_conc : ∀ w ∈ Ω₁, ConcaveOn ℝ Ω₂ (fun y ↦ M w y))
    (hg₁ : ∀ w ∈ Ω₁, ∀ y ∈ Ω₂, HasFDerivWithinAt (fun w' ↦ M w' y) (innerSL ℝ (g₁ (w, y))) Ω₁ w)
    (hg₂ : ∀ w ∈ Ω₁, ∀ y ∈ Ω₂,
      HasFDerivWithinAt (fun y' ↦ -M w y') (innerSL ℝ (-g₂ (w, y))) Ω₂ y)
    {wStar : H₁} {yStar : H₂} :
    IsMixedVariationalInequalitySol (prodConstraintSet Ω₁ Ω₂) (mopSaddleField g₁ g₂)
        (0 : WithLp 2 (H₁ × H₂) → EReal) (WithLp.toLp 2 (wStar, yStar)) ↔
      wStar ∈ Ω₁ ∧ yStar ∈ Ω₂ ∧ IsSaddlePointOn Ω₁ Ω₂ M wStar yStar := by
  have hconv0₁ : Convex ℝ {p : H₁ × ℝ | (0 : H₁ → EReal) p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb _
    simp only [mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  have hconv0₂ : Convex ℝ {p : H₂ × ℝ | (0 : H₂ → EReal) p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb _
    simp only [mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  have heq := isMixedVariationalInequalitySol_prod_iff_isSaddlePointOn
    (Ψ₁ := (0 : H₁ → EReal)) (Ψ₂ := (0 : H₂ → EReal))
    hΩ₁_conv hΩ₂_conv (fun _ ↦ EReal.zero_ne_bot) (fun _ ↦ EReal.zero_ne_bot) hconv0₁ hconv0₂
    hM_conv hM_conc hg₁ hg₂ (wStar := wStar) (yStar := yStar)
  rw [prodPsi_zero] at heq
  simpa only [Pi.zero_apply, add_zero, EReal.zero_ne_top, ne_eq, not_false_eq_true, true_and,
    EReal.coe_le_coe_iff, IsSaddlePointOn] using heq

/-- Linking a product MVIP solution to `GameTheory.maximinValue` and `GameTheory.minimaxValue`
(when slice values are bounded) and Sion minimax duality
(`Optimization.maximinValue_eq_minimaxValue`). -/
theorem maximinValue_eq_minimaxValue_of_prod_mvi
    {Ω₁ : Set H₁} {Ω₂ : Set H₂} {M : H₁ → H₂ → ℝ} {g₁ : H₁ × H₂ → H₁} {g₂ : H₁ × H₂ → H₂}
    (hΩ₁_conv : Convex ℝ Ω₁) (hΩ₂_conv : Convex ℝ Ω₂)
    (hM_conv : ∀ y ∈ Ω₂, ConvexOn ℝ Ω₁ (fun w ↦ M w y))
    (hM_conc : ∀ w ∈ Ω₁, ConcaveOn ℝ Ω₂ (fun y ↦ M w y))
    (hg₁ : ∀ w ∈ Ω₁, ∀ y ∈ Ω₂, HasFDerivWithinAt (fun w' ↦ M w' y) (innerSL ℝ (g₁ (w, y))) Ω₁ w)
    (hg₂ : ∀ w ∈ Ω₁, ∀ y ∈ Ω₂,
      HasFDerivWithinAt (fun y' ↦ -M w y') (innerSL ℝ (-g₂ (w, y))) Ω₂ y)
    (hbdd_below : ∀ y ∈ Ω₂, BddBelow ((fun w ↦ M w y) '' Ω₁))
    (hbdd_above : ∀ w ∈ Ω₁, BddAbove ((fun y ↦ M w y) '' Ω₂))
    {wStar : H₁} {yStar : H₂}
    (hsol : IsMixedVariationalInequalitySol (prodConstraintSet Ω₁ Ω₂) (mopSaddleField g₁ g₂)
      (0 : WithLp 2 (H₁ × H₂) → EReal) (WithLp.toLp 2 (wStar, yStar))) :
    GameTheory.maximinValue Ω₁ Ω₂ M = M wStar yStar ∧
      GameTheory.minimaxValue Ω₁ Ω₂ M = M wStar yStar := by
  obtain ⟨hwStar, hyStar, hsad⟩ :=
    (isMixedVariationalInequalitySol_prod_iff_isSaddlePointOn_zero
      hΩ₁_conv hΩ₂_conv hM_conv hM_conc hg₁ hg₂).mp hsol
  exact ⟨GameTheory.maximinValue_eq_of_isSaddlePointOn hwStar hyStar hsad hbdd_below,
    GameTheory.minimaxValue_eq_of_isSaddlePointOn hwStar hyStar hsad hbdd_above⟩

/-- **General MOP Fixed-Time Convergence Corollary (Section 4.2, `(A3)–(A6)`)**:
under `(A3)`, `(A5)` (`L`-Lipschitz `mopSaddleField g₁ g₂`), and `(A6)`
(`IsPsiStronglyPseudomonotoneOn` with separable `prodPsi Ψ₁ Ψ₂`), any trajectory `z` of TVPNM on
`WithLp 2 (H₁ × H₂)` converges in fixed time to the unique product MVIP solution
`WithLp.toLp 2 (wStar, yStar)`. -/
theorem mop_fixedTime_convergence
    [CompleteSpace H₁] [CompleteSpace H₂]
    {Ω₁ : Set H₁} {Ω₂ : Set H₂} {ζ L μ ρ₁ ρ₂ t₀ : ℝ}
    {g₁ : H₁ × H₂ → H₁} {g₂ : H₁ × H₂ → H₂}
    {Ψ₁ : H₁ → EReal} {Ψ₂ : H₂ → EReal}
    {u₁ u₂ u₃ : ℝ → ℝ} {z : ℝ → WithLp 2 (H₁ × H₂)} {wStar : H₁} {yStar : H₂}
    (hΩ₁_cl : IsClosed Ω₁) (hΩ₁_conv : Convex ℝ Ω₁)
    (hΩ₂_cl : IsClosed Ω₂) (hΩ₂_conv : Convex ℝ Ω₂)
    (hΨ₁_bot : ∀ x, Ψ₁ x ≠ ⊥) (hΨ₂_bot : ∀ y, Ψ₂ y ≠ ⊥)
    (hdom₁ : ∃ x₀ ∈ Ω₁, Ψ₁ x₀ ≠ ⊤) (hdom₂ : ∃ y₀ ∈ Ω₂, Ψ₂ y₀ ≠ ⊤)
    (hΨ₁_conv : Convex ℝ {p : H₁ × ℝ | Ψ₁ p.1 ≤ (p.2 : EReal)})
    (hΨ₂_conv : Convex ℝ {p : H₂ × ℝ | Ψ₂ p.1 ≤ (p.2 : EReal)})
    (hΨ₁_lsc : LowerSemicontinuous Ψ₁) (hΨ₂_lsc : LowerSemicontinuous Ψ₂)
    (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA6 : IsPsiStronglyPseudomonotoneOn (prodConstraintSet Ω₁ Ω₂) ζ
      (mopSaddleField g₁ g₂) (prodPsi Ψ₁ Ψ₂))
    (hA5 : ∀ a b : WithLp 2 (H₁ × H₂),
      ‖mopSaddleField g₁ g₂ a - mopSaddleField g₁ g₂ b‖ ≤ L * ‖a - b‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hzStar : IsMixedVariationalInequalitySol (prodConstraintSet Ω₁ Ω₂)
      (mopSaddleField g₁ g₂) (prodPsi Ψ₁ Ψ₂) (WithLp.toLp 2 (wStar, yStar)))
    (hρ₁₀ : 0 ≤ ρ₁) (hρ₁₁ : ρ₁ < 1) (hρ₂ : 1 < ρ₂)
    (hu₁_cont : ContinuousOn u₁ (Ici t₀)) (hu₁_pos : ∀ s ∈ Ici t₀, 0 < u₁ s)
    (hu₂_cont : ContinuousOn u₂ (Ici t₀)) (hu₂_pos : ∀ s ∈ Ici t₀, 0 < u₂ s)
    (hu₃_nn : ∀ s ∈ Ici t₀, 0 ≤ u₃ s)
    (hI₂ : ENNReal.ofReal (1 / (((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂) *
        (((1 + ρ₂) / 2) - 1))) < ODE.improperWeight t₀ u₂)
    (hI₁ : ENNReal.ofReal (ODE.cumulativeWeight t₀ u₁
        (ODE.cumulativeWeightInv t₀ u₂
          (1 / (((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂) *
            (((1 + ρ₂) / 2) - 1)))) +
        1 / (((2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - xiModulus μ ζ L)) *
          (1 - (1 + ρ₁) / 2))) <
      ODE.improperWeight t₀ u₁)
    (hz_cont : ContinuousOn z (Ici t₀))
    (hz_ode : ∀ t ∈ Ici t₀, z t ≠ WithLp.toLp 2 (wStar, yStar) →
      HasDerivWithinAt z (tvpnmField (prodConstraintSet Ω₁ Ω₂) (prodPsi Ψ₁ Ψ₂)
        (mopSaddleField g₁ g₂) μ ρ₁ ρ₂ u₁ u₂ u₃ t (z t)) (Ici t) t) :
    AntitoneOn (fun t ↦ ‖z t - WithLp.toLp 2 (wStar, yStar)‖) (Ici t₀) ∧
      ∀ t, ODE.fixedTimeSettlingBound t₀ ((2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - xiModulus μ ζ L))
          ((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂)
          ((1 + ρ₁) / 2) ((1 + ρ₂) / 2) u₁ u₂ ≤ t →
        z t = WithLp.toLp 2 (wStar, yStar) := by
  obtain ⟨x₀, hx₀, hx₀_top⟩ := hdom₁
  obtain ⟨y₀, hy₀, hy₀_top⟩ := hdom₂
  have hdom : ∃ z₀ ∈ prodConstraintSet Ω₁ Ω₂, prodPsi Ψ₁ Ψ₂ z₀ ≠ ⊤ :=
    ⟨WithLp.toLp 2 (x₀, y₀), ⟨hx₀, hy₀⟩, EReal.add_ne_top hx₀_top hy₀_top⟩
  exact tvpnm_fixedTime_convergence
    (isClosed_prodConstraintSet hΩ₁_cl hΩ₂_cl)
    (convex_prodConstraintSet hΩ₁_conv hΩ₂_conv)
    (prodPsi_ne_bot hΨ₁_bot hΨ₂_bot)
    hdom
    (convex_epigraph_prodPsi hΨ₁_bot hΨ₂_bot hΨ₁_conv hΨ₂_conv)
    (lowerSemicontinuous_prodPsi hΨ₁_bot hΨ₂_bot hΨ₁_lsc hΨ₂_lsc)
    hμ hζ hL hA6 hA5 hA3 hzStar hρ₁₀ hρ₁₁ hρ₂ hu₁_cont hu₁_pos hu₂_cont hu₂_pos hu₃_nn
    hI₂ hI₁ hz_cont hz_ode

end ProductMOPTheorems

end Papers.arxiv_2605_00002
