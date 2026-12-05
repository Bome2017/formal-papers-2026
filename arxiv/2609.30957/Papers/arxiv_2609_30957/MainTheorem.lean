module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Zeyu Bian, Kaiyue Wen, Beining Wu,
   Siyu Chen, Tianhao Wang, Zhiyuan Li, "Towards Understanding Momentum Acceleration in
   River-Valley Loss Landscape", arXiv:2609.30957 (v1), https://arxiv.org/abs/2609.30957.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30957.FlatDominance
public import Papers.arxiv_2609_30957.VanillaGD
public import Papers.arxiv_2609_30957.Landscape3D

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Main Tracking, Linear Time-Growth, and Non-Vacuity Theorems for GD with Momentum

This module completes the formalization of `arXiv:2609.30957v1` by establishing the close
river-tracking bound, the continuous-time reference-flow reparametrization $S(t)$ and its linear
growth rate, the formal and informal main theorems (`thm: main formal`, `thm: main`), the
proof-outline lemmas, the ODE/momentum comparison remarks, and a joint non-vacuity witness on
the non-convex 3D landscape `landscape3D`.

## Main declarations

- `Papers.arxiv_2609_30957.gdmEpsRem`, `Papers.arxiv_2609_30957.gdmEpsRem_isLittleO`:
  explicit higher-order remainder $o_\beta(\kappa + \eta \gamma_{\mathrm{flat}})$ in the
  time-alignment error rate $\epsilon(\beta)$.
- `Papers.arxiv_2609_30957.lem_gd_momentum_tracks_the_river_closely_formal`:
  `lem: gd momentum tracks the river closely formal` (`tex/appendix/momentum_lemmas.tex:2807`).
- `Papers.arxiv_2609_30957.lem_time_index_grows_almost_linearly_with_learning_rate_formal`:
  `lem: time index grows almost linearly with learning rate formal`
  (`tex/appendix/momentum_lemmas.tex:2875`).
- `Papers.arxiv_2609_30957.thm_main_formal`: `thm: main formal`
  (`tex/appendix/momentum_lemmas.tex:7-57`).
- `Papers.arxiv_2609_30957.thm_main`: `thm: main` (`tex/theory.tex:89-129`).
- `Papers.arxiv_2609_30957.lem_flat_dominance_momentum_main`,
  `Papers.arxiv_2609_30957.lem_gd_momentum_tracks_the_river_closely`,
  `Papers.arxiv_2609_30957.lem_time_index_grows_almost_linearly_with_learning_rate`:
  main-text proof outline lemmas (`tex/proof.tex:78-127`).
- `Papers.arxiv_2609_30957.rem_gd_comparison_lr_gt`,
  `Papers.arxiv_2609_30957.gdmW_two_step_recursion`,
  `Papers.arxiv_2609_30957.hasDerivAt_loss_refFlow`:
  comparison and discussion identities (`tex/theory.tex:63-67`, `tex/appendix/discussions.tex`).
- `Papers.arxiv_2609_30957.thm_main_formal_nonvacuous_3D`:
  joint non-vacuity witness on `landscape3D`.

## Source correspondence

- `tex/theory.tex:63-67, 89-129` (`rem: gd comparison`, `thm: main`)
- `tex/proof.tex:78-127` (`lem: flat dominance momentum main`,
  `lem: gd momentum tracks the river closely`,
  `lem: time index grows almost linearly with learning rate`)
- `tex/appendix/discussions.tex:19-23, 61-65`
- `tex/appendix/momentum_lemmas.tex:7-102, 2807-3023`

## Formalization Notes

- Because literal `β ≤ 1 - ς(β)` permits negative `polyR` discriminants and violated `qBarTerm`
  bounds (disproved in `Papers/arxiv_2609_30957/Errata.lean`), `thm_main_formal` uses the
  tightened scale condition `4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β`, Footnote-1 exact
  `intervalI4`, and the repaired `5 * κ * ‖u‖` projection Jacobian bound from `RiverFlow.lean`.
-/

public section

namespace Papers.arxiv_2609_30957

open Filter Matrix Metric Set
open scoped ContDiff Manifold RealInnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Remainder Rate `o_β(κ + η * γ_flat)` and Post-Transient Decay -/

/-- Explicit higher-order remainder term in $\epsilon(\beta)$ for
`lem: time index grows almost linearly with learning rate formal` and `thm: main formal`
(`tex/appendix/momentum_lemmas.tex:48, 2880`). -/
noncomputable def gdmEpsRem (β η γ_flat κ : ℝ) : ℝ :=
  (72 * κ ^ (1 / 32 : ℝ) + 25 * κ + 60 * paramB β * κ ^ (3 / 4 : ℝ)) * κ +
    15 * (6 * (1 + 6 * paramC β) + 4 + 100 * β * paramC β / (1 - β)) * κ * (η * γ_flat)

theorem gdmEpsRem_def (β η γ_flat κ : ℝ) :
    gdmEpsRem β η γ_flat κ =
      (72 * κ ^ (1 / 32 : ℝ) + 25 * κ + 60 * paramB β * κ ^ (3 / 4 : ℝ)) * κ +
        15 * (6 * (1 + 6 * paramC β) + 4 + 100 * β * paramC β / (1 - β)) *
          κ * (η * γ_flat) := by
  rfl

theorem gdmEpsRem_nonneg {β η γ_flat κ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hη : 0 ≤ η) (hγf : 0 ≤ γ_flat) (hκ : 0 ≤ κ) :
    0 ≤ gdmEpsRem β η γ_flat κ := by
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hB : 0 ≤ paramB β := (paramB_pos hβ1).le
  have hC : 0 ≤ paramC β := by
    have h5 : 5 ≤ 5 * (1 + β) / (1 - β) := (le_div_iff₀ h1mb).mpr (by linarith)
    rw [paramC_def]; linarith
  rw [gdmEpsRem_def]
  positivity

/-- The explicit remainder `gdmEpsRem β η γ_flat κ` is
$o_\beta(\kappa + \eta \gamma_{\mathrm{flat}})$ as
$\kappa + \eta \gamma_{\mathrm{flat}} \to 0^+$ for every fixed $\beta \in (0, 1)$. -/
theorem gdmEpsRem_isLittleO {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ ε > 0, ∃ δ > 0, ∀ {η γ_flat κ : ℝ}, 0 ≤ η → 0 ≤ γ_flat → 0 ≤ κ →
      κ + η * γ_flat ≤ δ → gdmEpsRem β η γ_flat κ ≤ ε * (κ + η * γ_flat) := by
  intro ε hε
  let A₁ : ℝ := 25 + 15 * (6 * (1 + 6 * paramC β) + 4 + 100 * β * paramC β / (1 - β))
  let A₂ : ℝ := 72 + 60 * paramB β
  have hB := paramB_pos hβ1
  have hC := paramC_pos hβ0 hβ1
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hA₁_pos : 0 < A₁ := by dsimp [A₁]; positivity
  have hA₂_pos : 0 < A₂ := by dsimp [A₂]; positivity
  let δ : ℝ := min 1 (min (ε / (2 * A₁)) ((ε / (2 * A₂)) ^ 32))
  refine ⟨δ, lt_min zero_lt_one (lt_min (by positivity) (by positivity)),
    fun {η γ_flat κ} hη hγf hκ hsum ↦ ?_⟩
  let r : ℝ := κ + η * γ_flat
  have hr_nn : 0 ≤ r := add_nonneg hκ (mul_nonneg hη hγf)
  have hr_le1 : r ≤ 1 := hsum.trans (min_le_left _ _)
  have hκ_le_r : κ ≤ r := le_add_of_nonneg_right (mul_nonneg hη hγf)
  have hηgf_le_r : η * γ_flat ≤ r := le_add_of_nonneg_left hκ
  have hr132 : r ^ (1 / 32 : ℝ) ≤ ε / (2 * A₂) := by
    have hδ32 : r ≤ (ε / (2 * A₂)) ^ 32 := hsum.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpow := Real.rpow_le_rpow hr_nn hδ32 (by norm_num : (0 : ℝ) ≤ 1 / 32)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((32 : ℕ) : ℝ) * (1 / 32 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  have hκ132 : κ ^ (1 / 32 : ℝ) ≤ r ^ (1 / 32 : ℝ) :=
    Real.rpow_le_rpow hκ hκ_le_r (by norm_num)
  have hκ34 : κ ^ (3 / 4 : ℝ) ≤ r ^ (1 / 32 : ℝ) := by
    have h1 := Real.rpow_le_rpow hκ hκ_le_r (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h2 : r ^ (3 / 4 : ℝ) ≤ r ^ (1 / 32 : ℝ) := by
      rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
      · rw [← hr0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
      · exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by norm_num)
    exact h1.trans h2
  have hA₁r : A₁ * r ≤ ε / 2 := by
    have hr_le := hsum.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (mul_le_mul_of_nonneg_left hr_le hA₁_pos.le).trans_eq (by
      field_simp [hA₁_pos.ne'])
  have hA₂r : A₂ * r ^ (1 / 32 : ℝ) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hr132 hA₂_pos.le).trans_eq (by field_simp [hA₂_pos.ne'])
  have hterm1 : (72 * κ ^ (1 / 32 : ℝ) + 25 * κ + 60 * paramB β * κ ^ (3 / 4 : ℝ)) * κ ≤
      (A₂ * r ^ (1 / 32 : ℝ) + 25 * r) * r := by
    have h1 : 72 * κ ^ (1 / 32 : ℝ) + 60 * paramB β * κ ^ (3 / 4 : ℝ) ≤
        A₂ * r ^ (1 / 32 : ℝ) := by
      dsimp [A₂]
      linarith [mul_le_mul_of_nonneg_left hκ132 (by norm_num : (0 : ℝ) ≤ 72),
        mul_le_mul_of_nonneg_left hκ34 (by positivity : 0 ≤ 60 * paramB β)]
    exact mul_le_mul (by linarith) hκ_le_r hκ (by positivity [Real.rpow_nonneg hr_nn (1 / 32 : ℝ)])
  have hterm2 : 15 * (6 * (1 + 6 * paramC β) + 4 + 100 * β * paramC β / (1 - β)) * κ *
      (η * γ_flat) ≤ (A₁ - 25) * r * r := by
    have hpos : 0 ≤ 15 * (6 * (1 + 6 * paramC β) + 4 + 100 * β * paramC β / (1 - β)) := by
      positivity
    rw [show (A₁ - 25 : ℝ) = 15 * (6 * (1 + 6 * paramC β) + 4 + 100 * β * paramC β / (1 - β)) by
      dsimp [A₁]; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hκ_le_r hpos) hηgf_le_r (mul_nonneg hη hγf)
      (mul_nonneg hpos hr_nn)
  rw [gdmEpsRem_def]
  calc (72 * κ ^ (1 / 32 : ℝ) + 25 * κ + 60 * paramB β * κ ^ (3 / 4 : ℝ)) * κ +
        15 * (6 * (1 + 6 * paramC β) + 4 + 100 * β * paramC β / (1 - β)) * κ * (η * γ_flat)
      ≤ (A₂ * r ^ (1 / 32 : ℝ) + 25 * r) * r + (A₁ - 25) * r * r := add_le_add hterm1 hterm2
    _ = (A₂ * r ^ (1 / 32 : ℝ) + A₁ * r) * r := by ring
    _ ≤ (ε / 2 + ε / 2) * r := mul_le_mul_of_nonneg_right (add_le_add hA₂r hA₁r) hr_nn
    _ = ε * (κ + η * γ_flat) := by dsimp [r]; ring

/-- Characterization `postTransientKStar β η γ_flat ≤ k ↔ log(β η γ_flat / (1 - β)) / log β ≤ k`. -/
theorem postTransientKStar_le_iff {β η γ_flat : ℝ} {k : ℕ} :
    postTransientKStar β η γ_flat ≤ k ↔
      Real.log (β * η * γ_flat / (1 - β)) / Real.log β ≤ (k : ℝ) := by
  rw [postTransientKStar_def, Int.toNat_le, max_le_iff, Int.ceil_le]
  exact ⟨fun h ↦ by exact_mod_cast h.2, fun h ↦ ⟨by positivity, by exact_mod_cast h⟩⟩

/-- Post-transient decay bound `β ^ (k + 1) ≤ β * η * γ_flat / (1 - β)` whenever
`postTransientKStar β η γ_flat ≤ k` (`tex/appendix/momentum_lemmas.tex:2975`). -/
theorem pow_succ_le_of_postTransientKStar_le {β η γ_flat : ℝ} {k : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η) (hγf : 0 < γ_flat)
    (hk : postTransientKStar β η γ_flat ≤ k) :
    β ^ (k + 1) ≤ β * η * γ_flat / (1 - β) := by
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hc_pos : 0 < β * η * γ_flat / (1 - β) := by positivity
  have hlog_neg : Real.log β < 0 := Real.log_neg hβ0 hβ1
  have hceil : Real.log (β * η * γ_flat / (1 - β)) / Real.log β ≤ (k : ℝ) :=
    postTransientKStar_le_iff.mp hk
  have hmul : (k : ℝ) * Real.log β ≤ Real.log (β * η * γ_flat / (1 - β)) := by
    have := mul_le_mul_of_nonpos_right hceil hlog_neg.le
    rwa [div_mul_cancel₀ _ hlog_neg.ne] at this
  have hpowk : β ^ k ≤ β * η * γ_flat / (1 - β) := by
    have hexp := Real.exp_le_exp.mpr hmul
    rwa [Real.exp_log hc_pos, mul_comm (k : ℝ), ← Real.rpow_def_of_pos hβ0, Real.rpow_natCast]
      at hexp
  calc β ^ (k + 1) = β * β ^ k := by rw [pow_succ']
    _ ≤ 1 * β ^ k := mul_le_mul_of_nonneg_right hβ1.le (pow_nonneg hβ0.le k)
    _ ≤ β * η * γ_flat / (1 - β) := by simpa only [one_mul] using hpowk

/-! ### 2. River-Tracking Lemma (`lem: gd momentum tracks the river closely formal`) -/

/-- Formal river-tracking lemma for GD with momentum
(`lem: gd momentum tracks the river closely formal`,
`tex/appendix/momentum_lemmas.tex:2807-2812`): along the entire continuous linear interpolation,
the neighborhood ball `B(w_{k,τ}, 2 g_max / γ)` stays inside `U`, and the projection distance
satisfies `‖w_{k,τ} - Φ(w_{k,τ})‖ ≤ 12 B(β) κ^{3/4} ‖P_f(w_{k,τ}) ∇L(w_{k,τ})‖ / (γ + 2 γ_flat)`.
-/
theorem lem_gd_momentum_tracks_the_river_closely_formal {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ R.M)
    (hβ0 : 0 < β) (hβ99 : β ≤ 99 / 100)
    (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη : η ∈ intervalI β R.γ_max R.γ_flat R.κ)
    (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    let w_τ := gdmInterp R.L η β w₀ 0 k τ
    Metric.ball w_τ (2 * R.g_max / R.γ) ⊆ R.U ∧
      ‖w_τ - riverProj R w_τ‖ ≤
        12 * paramB β * R.κ ^ (3 / 4 : ℝ) *
          ‖flatProj R.v_d w_τ (gradient R.L w_τ)‖ / (R.γ + 2 * R.γ_flat) := by
  intro w_τ
  have hβ1 : β < 1 := lt_of_le_of_lt hβ99 (by norm_num)
  have hwB := gdmInterp_ball_subset_U R hw₀ hβ0 hβ99 hs4 hη k hτ
  have hwU : w_τ ∈ R.U := hwB (Metric.mem_ball_self (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos))
  have hw₀U : w₀ ∈ R.U := R.M_subset_U hw₀
  have hs_le : paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β := by
    linarith [(paramS_pos R hw₀U hβ0 hβ1).le]
  have hdom := (lem_flat_dominance_momentum R hw₀ hβ0 hβ99 hs4 hη k hτ).2.2
  have hgrad_sharp : ‖sharpProj R.v_d w_τ (gradient R.L w_τ)‖ ≤
      cInt β R.κ * ‖flatProj R.v_d w_τ (gradient R.L w_τ)‖ :=
    (le_max_left _ _).trans hdom
  have hcInt_lt : cInt β R.κ < 1 := by
    have hcEnd_lt := (prop_useful_properties_item6 R hwU hβ0 hβ1 hs_le).2
    rw [cInt_def, show 6 * paramB β * R.κ ^ (3 / 4 : ℝ) = 2 * cEnd β R.κ by
      rw [cEnd_def]; ring]
    linarith [lt_of_lt_of_le hcEnd_lt (min_le_right _ _)]
  have hws : ‖sharpProj R.v_d w_τ (gradient R.L w_τ)‖ < R.g_max := by
    have h1 := hgrad_sharp.trans (mul_le_mul hcInt_lt.le (R.item1_flatGrad w_τ hwU)
      (norm_nonneg _) zero_le_one)
    linarith [R.g_max_pos]
  have hΦ := (lem_existence_of_projection_1_2_3 R hwB hws).2.1.1
  have hden : 0 < R.γ + 2 * R.γ_flat := by linarith [R.γ_pos, R.γ_flat_nonneg]
  refine ⟨hwB, hΦ.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgrad_sharp two_pos.le) hden.le).trans_eq ?_)⟩
  rw [cInt_def]; ring

/-! ### 3. Continuous Curve and Linear Time Growth (`lem: time index grows almost linearly`) -/

private lemma gdmInterp_sharp_grad_lt {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} {w₀ : Euc d} (hw₀ : w₀ ∈ R.M)
    (hβ0 : 0 < β) (hβ99 : β ≤ 99 / 100)
    (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη : η ∈ intervalI β R.γ_max R.γ_flat R.κ)
    (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ‖sharpProj R.v_d (gdmInterp R.L η β w₀ 0 k τ)
        (gradient R.L (gdmInterp R.L η β w₀ 0 k τ))‖ < R.g_max := by
  have hβ1 : β < 1 := lt_of_le_of_lt hβ99 (by norm_num)
  have hwB := gdmInterp_ball_subset_U R hw₀ hβ0 hβ99 hs4 hη k hτ
  have hwU : gdmInterp R.L η β w₀ 0 k τ ∈ R.U :=
    hwB (Metric.mem_ball_self (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos))
  have hs_le : paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β := by
    linarith [(paramS_pos R (R.M_subset_U hw₀) hβ0 hβ1).le]
  have hcInt_lt : cInt β R.κ < 1 := by
    have hcEnd_lt := (prop_useful_properties_item6 R hwU hβ0 hβ1 hs_le).2
    rw [cInt_def, show 6 * paramB β * R.κ ^ (3 / 4 : ℝ) = 2 * cEnd β R.κ by
      rw [cEnd_def]; ring]
    linarith [lt_of_lt_of_le hcEnd_lt (min_le_right _ _)]
  have hdom := (le_max_left _ _).trans (lem_flat_dominance_momentum R hw₀ hβ0 hβ99 hs4 hη k hτ).2.2
  have h1 := hdom.trans
    (mul_le_mul hcInt_lt.le (R.item1_flatGrad _ hwU) (norm_nonneg _) zero_le_one)
  linarith [R.g_max_pos]

private lemma gdmCurve_eq_gdmInterp_of_mem_Icc {d : ℕ} (L : Euc d → ℝ) (η β : ℝ)
    (w₀ m₀ : Euc d) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    gdmCurve L η β w₀ m₀ t = gdmInterp L η β w₀ m₀ k (t - (k : ℝ)) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [gdmCurve_def, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    push_cast; rw [sub_self, gdmInterp_zero, add_sub_cancel_left, gdmInterp_one]
  · rw [gdmCurve_def, Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht.1) |>.mpr ⟨ht.1, hlt⟩]

private lemma continuousOn_gdmCurve {d : ℕ} (L : Euc d → ℝ) (η β : ℝ) (w₀ m₀ : Euc d) :
    ContinuousOn (gdmCurve L η β w₀ m₀) (Set.Ici 0) := by
  have hIcc : ∀ k : ℕ, ContinuousOn (gdmCurve L η β w₀ m₀) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    fun k ↦ ((by simp only [gdmInterp_def]; fun_prop : Continuous fun t : ℝ ↦
      gdmInterp L η β w₀ m₀ k (t - k)).continuousOn).congr fun _ ht ↦
      gdmCurve_eq_gdmInterp_of_mem_Icc L η β w₀ m₀ k ht
  intro t ht
  rcases eq_or_lt_of_le (ht : (0 : ℝ) ≤ t) with rfl | ht_pos
  · exact (hIcc 0 0 (by simp)).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with x h0 h1; exact ⟨by simpa using h0, by simpa using h1.le⟩)
  · rcases eq_or_lt_of_le (Nat.floor_le ht_pos.le) with hk_eq | hk_lt
    · obtain ⟨m, hm⟩ : ∃ m, ⌊t⌋₊ = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
        rw [h0, Nat.cast_zero] at hk_eq; linarith
      rw [hm] at hk_eq; push_cast at hk_eq
      have hsub : Set.Ioo (m : ℝ) ((m : ℝ) + 2) ⊆ Set.Icc (m : ℝ) ((m : ℝ) + 1) ∪
          Set.Icc ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1) := fun x hx ↦ by
        push_cast at hx ⊢; rcases le_or_gt x ((m : ℝ) + 1) with h1 | h1
        exacts [Or.inl ⟨hx.1.le, h1⟩, Or.inr ⟨h1.le, by linarith [hx.2]⟩]
      exact (((hIcc m).union_of_isClosed (hIcc (m + 1)) isClosed_Icc isClosed_Icc).mono
        hsub |>.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))).continuousWithinAt
    · exact ((hIcc ⌊t⌋₊).continuousAt (mem_nhds_iff.mpr ⟨_, Ioo_subset_Icc_self, isOpen_Ioo,
        ⟨hk_lt, Nat.lt_floor_add_one t⟩⟩)).continuousWithinAt

private lemma hasDerivAt_gdmCurve {d : ℕ} (L : Euc d → ℝ) (η β : ℝ) (w₀ m₀ : Euc d)
    (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (gdmCurve L η β w₀ m₀) (-η • gdmM L η β w₀ m₀ (k + 1)) ((k : ℝ) + τ) := by
  refine (((((hasDerivAt_id' ((k : ℝ) + τ)).sub_const (k : ℝ)).smul_const
    (-η • gdmM L η β w₀ m₀ (k + 1))).const_add (gdmW L η β w₀ m₀ k)).congr_deriv
    (one_smul _ _)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith [hτ.1] : (k : ℝ) < (k : ℝ) + τ)
    (by linarith [hτ.2] : (k : ℝ) + τ < (k : ℝ) + 1)] with s hs
  rw [gdmCurve_eq_gdmInterp_of_mem_Icc L η β w₀ m₀ k (Ioo_subset_Icc_self hs), gdmInterp_def]
  module

private lemma gdm_reparam_deriv_bound {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} {w₀ : Euc d} (hw₀ : w₀ ∈ R.M)
    (hβ0 : 0 < β) (hβ99 : β ≤ 99 / 100)
    (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη : η ∈ intervalI β R.γ_max R.γ_flat R.κ)
    {k : ℕ} (hk : postTransientKStar β η R.γ_flat ≤ k) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    let w_τ := gdmInterp R.L η β w₀ 0 k τ
    let m_next := gdmM R.L η β w₀ 0 (k + 1)
    let u := -riverTangentProj R.M (riverProj R w_τ) (gradient R.L (riverProj R w_τ))
    u ≠ 0 ∧ ‖u + fderiv ℝ (riverProj R) w_τ m_next‖ ≤
      (gdmEpsLeading β η R.γ_flat R.κ + gdmEpsRem β η R.γ_flat R.κ) * ‖u‖ := by
  intro w_τ m_next u
  have hβ1 : β < 1 := lt_of_le_of_lt hβ99 (by norm_num)
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hτ_cc : τ ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ
  have hη' := hη; rw [intervalI_def] at hη'; obtain ⟨⟨⟨hη1, hη2⟩, hη3⟩, _⟩ := hη'
  have hwB := gdmInterp_ball_subset_U R hw₀ hβ0 hβ99 hs4 hη k hτ_cc
  have hwU : w_τ ∈ R.U := hwB (Metric.mem_ball_self (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos))
  have hwkU : gdmW R.L η β w₀ 0 k ∈ R.U := by
    simpa [gdmInterp_zero] using gdmInterp_ball_subset_U R hw₀ hβ0 hβ99 hs4 hη k
      ⟨le_rfl, zero_le_one⟩ (Metric.mem_ball_self (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos))
  have hws := gdmInterp_sharp_grad_lt R hw₀ hβ0 hβ99 hs4 hη k hτ_cc
  have hΦ := lem_existence_of_projection_1_2_3 R hwB hws
  have hu_ne : u ≠ 0 := neg_ne_zero.mpr (riverTangentProj_grad_ne_zero R hΦ.1.2)
  have hu_nn : 0 ≤ ‖u‖ := norm_nonneg u
  obtain ⟨hgf_pos, _, hκ_pos⟩ := R.pos_of_mem_U hwU
  have hη_pos := (intervalI_eta_γmax_le R hwU hβ1 hη1).1
  have hκ_pow := R.κ_le_inv_200_pow_32 hwU
  have hκ_le1 : R.κ ≤ 1 := R.κ_le_one hwU
  have hk32 : R.κ ^ (1 / 32 : ℝ) ≤ (200 : ℝ)⁻¹ :=
    le_of_mul_le_mul_right (by linarith [R.item2_scales.2.2.1, R.item2_scales.2.2.2])
      (R.pos_of_mem_U hwU).2.1
  have hdist := (lem_gd_momentum_tracks_the_river_closely_formal R hw₀ hβ0 hβ99 hs4 hη k hτ_cc).2
  set G_τ := flatProj R.v_d w_τ (gradient R.L w_τ)
  set w_k := gdmW R.L η β w₀ 0 k
  set G_k := flatProj R.v_d w_k (gradient R.L w_k)
  set ρ : ℝ := (12 * paramB β) * R.κ ^ (3 / 4 : ℝ) * ((R.γ_flat + R.γ * R.κ) / (R.γ + 2 * R.γ_flat))
  have hρ_bd : ρ ≤ 6 * R.κ ^ (33 / 32 : ℝ) := by
    have hgf_γ : R.γ_flat ≤ R.κ ^ (15 / 32 : ℝ) * R.γ := by
      have h1 := R.item2_scales.2.1
      rw [show R.κ ^ (1 / 2 : ℝ) = R.κ ^ (15 / 32 : ℝ) * R.κ ^ (1 / 32 : ℝ) by
        rw [← Real.rpow_add hκ_pos]; norm_num, mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left R.item2_scales.2.2.1
        (Real.rpow_nonneg R.κ_nonneg _))
    have hγκ : R.γ * R.κ ≤ R.κ ^ (15 / 32 : ℝ) * R.γ := by
      have hk_le : R.κ ≤ R.κ ^ (15 / 32 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one R.κ]
        exact Real.rpow_le_rpow_of_exponent_ge hκ_pos hκ_le1 (by norm_num)
      exact (mul_le_mul_of_nonneg_left hk_le R.γ_pos.le).trans_eq (mul_comm _ _)
    have hfrac : (R.γ_flat + R.γ * R.κ) / (R.γ + 2 * R.γ_flat) ≤ 2 * R.κ ^ (15 / 32 : ℝ) :=
      (div_le_iff₀ (by linarith [R.γ_pos, R.γ_flat_nonneg])).mpr
        (by nlinarith [Real.rpow_nonneg R.κ_nonneg (15 / 32 : ℝ), R.γ_flat_nonneg])
    have hB316 : paramB β * R.κ ^ (3 / 16 : ℝ) ≤ 1 / 4 := by
      have h1 := (paramB_mul_rpow_le_paramS R hβ0 hβ1).trans (by linarith :
        paramS β R.κ R.γ_flat R.γ_max ≤ (1 - β) / 4)
      linarith
    have hκ34 : R.κ ^ (3 / 4 : ℝ) = R.κ ^ (3 / 16 : ℝ) * R.κ ^ (9 / 16 : ℝ) := by
      rw [← Real.rpow_add hκ_pos]; norm_num
    have hκ33 : R.κ ^ (33 / 32 : ℝ) = R.κ ^ (9 / 16 : ℝ) * R.κ ^ (15 / 32 : ℝ) := by
      rw [← Real.rpow_add hκ_pos]; norm_num
    dsimp only [ρ]
    calc (12 * paramB β) * R.κ ^ (3 / 4 : ℝ) * ((R.γ_flat + R.γ * R.κ) / (R.γ + 2 * R.γ_flat))
        ≤ (12 * paramB β) * R.κ ^ (3 / 4 : ℝ) * (2 * R.κ ^ (15 / 32 : ℝ)) :=
          mul_le_mul_of_nonneg_left hfrac (by have := (paramB_pos hβ1).le; positivity)
      _ = 12 * (paramB β * R.κ ^ (3 / 16 : ℝ)) * R.κ ^ (9 / 16 : ℝ) *
            (2 * R.κ ^ (15 / 32 : ℝ)) := by rw [hκ34]; ring
      _ ≤ 12 * (1 / 4 : ℝ) * R.κ ^ (9 / 16 : ℝ) * (2 * R.κ ^ (15 / 32 : ℝ)) := by
          gcongr
      _ = 6 * R.κ ^ (33 / 32 : ℝ) := by rw [hκ33]; ring
  have hκ33_le : R.κ ^ (33 / 32 : ℝ) ≤ (200 : ℝ)⁻¹ ^ 33 := by
    have h1 : (R.κ ^ (1 / 32 : ℝ)) ^ 33 = R.κ ^ (33 / 32 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul R.κ_nonneg]; norm_num
    rw [← h1]; exact pow_le_pow_left₀ (Real.rpow_nonneg R.κ_nonneg _) hk32 33
  have hρ_lt : ρ < 1 := hρ_bd.trans_lt ((mul_le_mul_of_nonneg_left hκ33_le (by norm_num)).trans_lt
    (by norm_num))
  have htan := lem_tangent_vector_flat_direction R hwB hws (12 * paramB β) (R.κ ^ (3 / 4 : ℝ))
    (by linarith [paramB_pos hβ1]) (Real.rpow_pos_of_pos hκ_pos _) (by
      simpa only [mul_assoc, G_τ] using hdist) hρ_lt
  have hζ : ρ * (1 + 4 * R.κ) / (1 - ρ) ≤ 72 * R.κ ^ (33 / 32 : ℝ) := by
    have h1ρ : 1 / 2 ≤ 1 - ρ := by
      have h200 : 6 * (200 : ℝ)⁻¹ ^ 33 ≤ 1 / 2 := by norm_num
      linarith [hρ_bd.trans (mul_le_mul_of_nonneg_left hκ33_le (by norm_num)), h200]
    have h14κ : 1 + 4 * R.κ ≤ 2 := by linarith
    have hnum : ρ * (1 + 4 * R.κ) ≤ (6 * R.κ ^ (33 / 32 : ℝ)) * 2 :=
      mul_le_mul hρ_bd h14κ (by positivity) (by positivity)
    have hκ33_nn : 0 ≤ R.κ ^ (33 / 32 : ℝ) := Real.rpow_nonneg R.κ_nonneg _
    exact (div_le_iff₀ (by linarith)).mpr (by nlinarith only [hnum, h1ρ, hκ33_nn])
  have hpieceA : ‖u + G_τ‖ ≤ (4 * R.κ + 72 * R.κ ^ (33 / 32 : ℝ)) * ‖u‖ := by
    have h1 := htan.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hζ) hu_nn)
    simpa only [u, G_τ] using h1
  have hκ_small : 4 * R.κ + 72 * R.κ ^ (33 / 32 : ℝ) ≤ 5 * R.κ := by
    have h33 : R.κ ^ (33 / 32 : ℝ) = R.κ ^ (1 / 32 : ℝ) * R.κ := by
      rw [show (33 / 32 : ℝ) = 1 / 32 + 1 by norm_num, Real.rpow_add hκ_pos, Real.rpow_one]
    rw [h33]
    have h72 : 72 * R.κ ^ (1 / 32 : ℝ) ≤ 1 := by linarith
    nlinarith
  have hGτ_u : ‖G_τ‖ ≤ (1 + 4 * R.κ + 72 * R.κ ^ (33 / 32 : ℝ)) * ‖u‖ := by
    have htri := norm_le_norm_sub_add G_τ (-u)
    rw [sub_neg_eq_add, add_comm G_τ u, norm_neg] at htri
    linarith [hpieceA]
  have hGτ_2u : ‖G_τ‖ ≤ 2 * ‖u‖ := hGτ_u.trans (mul_le_mul_of_nonneg_right (by linarith) hu_nn)
  have hdom := lem_flat_dominance_momentum R hw₀ hβ0 hβ99 hs4 hη k hτ_cc
  have hq_le : qUnderSeq β η R.γ_flat k ≤ η * R.γ_flat * (1 + 6 * paramC β) := by
    have h1 := qUnderSeq_le_of_mem_intervalI2 hβ0 hβ1 hη2 k
    linarith
  have hq_16 := qUnderSeq_le_one_div_sixteen hβ0 hβ1 hη2 k
  have hGk_Gτ : ‖G_k‖ ≤ 2 * ‖G_τ‖ := by
    have h1 : (15 / 16 : ℝ) * ‖G_k‖ ≤ ‖G_τ‖ :=
      (mul_le_mul_of_nonneg_right (by linarith : 15 / 16 ≤ 1 - qUnderSeq β η R.γ_flat k)
        (norm_nonneg _)).trans hdom.1
    linarith [norm_nonneg G_k]
  have hpieceB : ‖G_τ - G_k‖ ≤ 6 * (1 + 6 * paramC β) * (η * R.γ_flat) * ‖G_τ‖ := by
    have h1 : ‖G_τ - G_k‖ ≤ (η * R.γ_flat * (1 + 6 * paramC β)) * (2 * ‖G_τ‖) :=
      (gdmInterp_flatGrad_diff_le R hw₀ hβ0 hβ99 hs4 hη k hτ_cc).trans
        (mul_le_mul hq_le hGk_Gτ (norm_nonneg _) (by
          have := (paramC_pos hβ0 hβ1).le; positivity))
    have hnn : 0 ≤ (1 + 6 * paramC β) * (η * R.γ_flat) * ‖G_τ‖ := by
      have := (paramC_pos hβ0 hβ1).le; positivity
    have heq : (η * R.γ_flat * (1 + 6 * paramC β)) * (2 * ‖G_τ‖) =
        2 * ((1 + 6 * paramC β) * (η * R.γ_flat) * ‖G_τ‖) := by ring
    have heq6 : 6 * (1 + 6 * paramC β) * (η * R.γ_flat) * ‖G_τ‖ =
        6 * ((1 + 6 * paramC β) * (η * R.γ_flat) * ‖G_τ‖) := by ring
    linarith only [h1, hnn, heq, heq6]
  have hpow_succ : β ^ (k + 1) ≤ (β * paramC β / (1 - β)) * (η * R.γ_flat) := by
    have hC : 1 ≤ paramC β := by linarith [paramC_ge_six hβ0 hβ1]
    have h1 := pow_succ_le_of_postTransientKStar_le hβ0 hβ1 hη_pos hgf_pos hk
    have h2 : β * η * R.γ_flat / (1 - β) = (β / (1 - β)) * (η * R.γ_flat) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hβ0.le hC) h1mb.le).trans_eq (by ring))
      (mul_nonneg hη_pos.le hgf_pos.le))
  have hPf_mk : ‖G_k - flatProj R.v_d w_k m_next‖ ≤
      (25 * β * paramC β / (1 - β)) * (η * R.γ_flat) * ‖G_k‖ := by
    have hsplit : G_k - flatProj R.v_d w_k m_next =
        (((1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j) • G_k - flatProj R.v_d w_k m_next) +
          β ^ (k + 1) • G_k := by
      have hgeom : (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j = 1 - β ^ (k + 1) :=
        (mul_comm _ _).trans (geom_sum_mul_neg β (k + 1))
      rw [hgeom, sub_smul, one_smul]; abel
    have htri := hsplit ▸ norm_add_le _ _
    have h5 := prop_useful_properties_item5 hβ0 hβ1 hη3 k
    have h1 : ‖((1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j) • G_k -
        flatProj R.v_d w_k m_next‖ ≤ (24 * β * paramC β / (1 - β)) * (η * R.γ_flat) * ‖G_k‖ :=
      hdom.2.1.trans (mul_le_mul_of_nonneg_right (h5.trans_eq (by ring)) (norm_nonneg _))
    have h2 : ‖β ^ (k + 1) • G_k‖ ≤ (β * paramC β / (1 - β)) * (η * R.γ_flat) * ‖G_k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hβ0.le _)]
      exact mul_le_mul_of_nonneg_right hpow_succ (norm_nonneg _)
    have hsum : (24 * β * paramC β / (1 - β)) * (η * R.γ_flat) * ‖G_k‖ +
        (β * paramC β / (1 - β)) * (η * R.γ_flat) * ‖G_k‖ =
        (25 * β * paramC β / (1 - β)) * (η * R.γ_flat) * ‖G_k‖ := by ring
    linarith only [htri, h1, h2, hsum]
  have hm_wk : ‖m_next‖ ≤ (2 + (25 * β * paramC β / (1 - β)) * (η * R.γ_flat)) * ‖G_k‖ := by
    have htri := norm_le_flatProj_add_sharpProj R.v_d w_k m_next
    have hpfm : ‖flatProj R.v_d w_k m_next‖ ≤
        (1 + (25 * β * paramC β / (1 - β)) * (η * R.γ_flat)) * ‖G_k‖ := by
      have ht := norm_le_norm_sub_add (flatProj R.v_d w_k m_next) G_k
      rw [norm_sub_rev] at ht; linarith
    have hpsm : ‖sharpProj R.v_d w_k m_next‖ ≤ ‖G_k‖ := by
      have hs_le : paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β := by
        linarith [(paramS_pos R hwkU hβ0 hβ1).le]
      have hc := (prop_useful_properties_item6 R hwkU hβ0 hβ1 hs_le).2.le.trans (min_le_right _ _)
      have h0 : max ‖sharpProj R.v_d w_k (gradient R.L w_k)‖ ‖sharpProj R.v_d w_k m_next‖ ≤
          cInt β R.κ * ‖G_k‖ := by
        simpa [w_k, m_next, G_k, gdmInterp_zero] using
          (lem_flat_dominance_momentum R hw₀ hβ0 hβ99 hs4 hη k ⟨le_rfl, zero_le_one⟩).2.2
      have h1 := ((le_max_right _ _).trans h0).trans_eq (by
        rw [cInt_def, show 6 * paramB β * R.κ ^ (3 / 4 : ℝ) = 2 * cEnd β R.κ by
          rw [cEnd_def]; ring])
      exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
    linarith
  have hseg_k : ∀ s ∈ Set.Icc (0 : ℝ) 1, gdmInterp R.L η β w₀ 0 k s ∈ R.U := fun s hs ↦
    gdmInterp_ball_subset_U R hw₀ hβ0 hβ99 hs4 hη k hs
      (Metric.mem_ball_self (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos))
  have hm_bd : ‖m_next‖ ≤ R.g_max :=
    lem_uniform_momentum_bound R hβ0.le hβ1 fun j _ ↦ by
      simpa only [gdmInterp_zero] using gdmInterp_grad_norm_le R hw₀ hβ0 hβ99 hs4 hη j
        ⟨le_rfl, zero_le_one⟩
  have hch : ‖flatProj R.v_d w_k - flatProj R.v_d w_τ‖ ≤ η * R.γ * R.κ := by
    simpa [w_k, w_τ, gdmInterp_zero] using (lem_change_sharp R η β w₀ k hη_pos.le hseg_k
      hm_bd ⟨le_rfl, zero_le_one⟩ hτ_cc).2
  have hηgf_le1 : η * R.γ_flat ≤ 1 := by
    have h2 := prop_useful_properties_item2 hη2
    have hC := paramC_ge_six hβ0 hβ1
    nlinarith [mul_nonneg hη_pos.le hgf_pos.le]
  have hpieceC : ‖G_k - flatProj R.v_d w_τ m_next‖ ≤
      (4 + 100 * β * paramC β / (1 - β)) * (η * R.γ_flat) * ‖G_τ‖ := by
    have h1 : ‖flatProj R.v_d w_k m_next - flatProj R.v_d w_τ m_next‖ ≤
        η * R.γ * R.κ * ‖m_next‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hch (norm_nonneg _))
    have h2 : η * R.γ * R.κ * ‖m_next‖ ≤
        (2 + (25 * β * paramC β / (1 - β)) * (η * R.γ_flat)) * (η * R.γ_flat) * ‖G_k‖ := by
      have hm_nn : 0 ≤ ‖m_next‖ := norm_nonneg _
      have hηκγ : η * R.γ * R.κ ≤ η * R.γ_flat := by
        calc η * R.γ * R.κ = η * (R.κ * R.γ) := by ring
          _ ≤ η * R.γ_flat := mul_le_mul_of_nonneg_left R.item2_scales.1 hη_pos.le
      exact (mul_le_mul hηκγ hm_wk hm_nn (mul_nonneg hη_pos.le hgf_pos.le)).trans_eq (by ring)
    have htri := (norm_sub_le_norm_sub_add_norm_sub G_k (flatProj R.v_d w_k m_next)
      (flatProj R.v_d w_τ m_next)).trans (add_le_add hPf_mk (h1.trans h2))
    have h3 : ((25 * β * paramC β / (1 - β)) * (η * R.γ_flat) +
        (2 + (25 * β * paramC β / (1 - β)) * (η * R.γ_flat)) * (η * R.γ_flat)) * ‖G_k‖ ≤
        ((2 + 50 * β * paramC β / (1 - β)) * (η * R.γ_flat)) * (2 * ‖G_τ‖) := by
      have hC := (paramC_pos hβ0 hβ1).le
      have hfac : (25 * β * paramC β / (1 - β)) * (η * R.γ_flat) +
          (2 + (25 * β * paramC β / (1 - β)) * (η * R.γ_flat)) * (η * R.γ_flat) ≤
          (2 + 50 * β * paramC β / (1 - β)) * (η * R.γ_flat) := by
        have hp : 0 ≤ 25 * β * paramC β / (1 - β) := by positivity
        have hm := mul_le_mul_of_nonneg_left hηgf_le1 hp
        have hnn_gf : 0 ≤ η * R.γ_flat := mul_nonneg hη_pos.le hgf_pos.le
        have hmul_le := mul_le_mul_of_nonneg_right hm hnn_gf
        have hid1 : (25 * β * paramC β / (1 - β)) * (η * R.γ_flat) +
            (2 + (25 * β * paramC β / (1 - β)) * (η * R.γ_flat)) * (η * R.γ_flat) =
            (25 * β * paramC β / (1 - β)) * (η * R.γ_flat) + 2 * (η * R.γ_flat) +
            (25 * β * paramC β / (1 - β) * (η * R.γ_flat)) * (η * R.γ_flat) := by ring
        have hid2 : (2 + 50 * β * paramC β / (1 - β)) * (η * R.γ_flat) =
            (25 * β * paramC β / (1 - β)) * (η * R.γ_flat) + 2 * (η * R.γ_flat) +
            (25 * β * paramC β / (1 - β) * 1) * (η * R.γ_flat) := by ring
        linarith only [hid1, hid2, hmul_le]
      exact mul_le_mul hfac hGk_Gτ (norm_nonneg _) (by positivity)
    exact (htri.trans_eq (by ring)).trans (h3.trans_eq (by ring))
  set Lgf : ℝ := 6 * (1 + 6 * paramC β) + 4 + 100 * β * paramC β / (1 - β)
  have hLgf_nn : 0 ≤ Lgf := by have := (paramC_pos hβ0 hβ1).le; dsimp [Lgf]; positivity
  have hPieceABC : ‖u + flatProj R.v_d w_τ m_next‖ ≤
      (4 * R.κ + 72 * R.κ ^ (33 / 32 : ℝ) +
        Lgf * (η * R.γ_flat) * (1 + 4 * R.κ + 72 * R.κ ^ (33 / 32 : ℝ))) * ‖u‖ := by
    have hsplit : u + flatProj R.v_d w_τ m_next =
        (u + G_τ) - (G_τ - G_k) - (G_k - flatProj R.v_d w_τ m_next) := by abel
    have htri : ‖u + flatProj R.v_d w_τ m_next‖ ≤
        ‖u + G_τ‖ + ‖G_τ - G_k‖ + ‖G_k - flatProj R.v_d w_τ m_next‖ := by
      rw [hsplit]; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hBC : ‖G_τ - G_k‖ + ‖G_k - flatProj R.v_d w_τ m_next‖ ≤
        Lgf * (η * R.γ_flat) * (1 + 4 * R.κ + 72 * R.κ ^ (33 / 32 : ℝ)) * ‖u‖ := by
      have h1 : ‖G_τ - G_k‖ + ‖G_k - flatProj R.v_d w_τ m_next‖ ≤
          Lgf * (η * R.γ_flat) * ‖G_τ‖ := by
        dsimp [Lgf]; linarith only [hpieceB, hpieceC]
      exact h1.trans ((mul_le_mul_of_nonneg_left hGτ_u (by positivity)).trans_eq (by ring))
    linarith only [htri, hpieceA, hBC]
  have hm_u : ‖m_next‖ ≤
      (1 + (5 * R.κ + Lgf * (η * R.γ_flat) * (1 + 5 * R.κ) +
        2 * (6 * paramB β * R.κ ^ (3 / 4 : ℝ)))) * ‖u‖ := by
    have htri := norm_le_flatProj_add_sharpProj R.v_d w_τ m_next
    have hp1 : ‖flatProj R.v_d w_τ m_next‖ ≤
        (1 + (5 * R.κ + Lgf * (η * R.γ_flat) * (1 + 5 * R.κ))) * ‖u‖ := by
      have h1 := norm_le_norm_sub_add (flatProj R.v_d w_τ m_next) (-u)
      rw [sub_neg_eq_add, add_comm (flatProj R.v_d w_τ m_next) u, norm_neg] at h1
      have h2 : 4 * R.κ + 72 * R.κ ^ (33 / 32 : ℝ) +
          Lgf * (η * R.γ_flat) * (1 + 4 * R.κ + 72 * R.κ ^ (33 / 32 : ℝ)) ≤
          5 * R.κ + Lgf * (η * R.γ_flat) * (1 + 5 * R.κ) := by
        have h3 := mul_le_mul_of_nonneg_left (by linarith only [hκ_small] :
          1 + 4 * R.κ + 72 * R.κ ^ (33 / 32 : ℝ) ≤ 1 + 5 * R.κ)
          (mul_nonneg hLgf_nn (mul_nonneg hη_pos.le hgf_pos.le))
        linarith only [hκ_small, h3]
      linarith only [h1, hPieceABC, mul_le_mul_of_nonneg_right h2 hu_nn]
    have hp2 : ‖sharpProj R.v_d w_τ m_next‖ ≤ 2 * (6 * paramB β * R.κ ^ (3 / 4 : ℝ)) * ‖u‖ := by
      have h1 := ((le_max_right _ _).trans hdom.2.2).trans_eq (by rw [cInt_def])
      have h2 : 0 ≤ 6 * paramB β * R.κ ^ (3 / 4 : ℝ) := by
        have := (paramB_pos hβ1).le; positivity
      exact (h1.trans (mul_le_mul_of_nonneg_left hGτ_2u h2)).trans_eq (by ring)
    linarith only [htri, hp1, hp2]
  have hPieceD : ‖fderiv ℝ (riverProj R) w_τ m_next - flatProj R.v_d w_τ m_next‖ ≤
      (5 * R.κ + (25 * R.κ ^ 2 + 60 * paramB β * R.κ ^ (7 / 4 : ℝ) +
        6 * Lgf * R.κ * (η * R.γ_flat))) * ‖u‖ := by
    have hch_proj := lem_change_of_projection_to_river R hwB hws m_next
    have h1 := hch_proj.trans (mul_le_mul_of_nonneg_left hm_u (by positivity [R.κ_nonneg]))
    have h200 : (200 : ℝ)⁻¹ ^ 32 ≤ 1 / 25 := by norm_num
    have h5κ : 1 + 5 * R.κ ≤ 6 / 5 := by linarith only [hκ_pow, h200]
    have hκ74 : R.κ ^ (7 / 4 : ℝ) = R.κ * R.κ ^ (3 / 4 : ℝ) := by
      rw [show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num, Real.rpow_add hκ_pos, Real.rpow_one]
    have hcoeff : 5 * R.κ * (1 + (5 * R.κ + Lgf * (η * R.γ_flat) * (1 + 5 * R.κ) +
        2 * (6 * paramB β * R.κ ^ (3 / 4 : ℝ)))) ≤
        5 * R.κ + (25 * R.κ ^ 2 + 60 * paramB β * R.κ ^ (7 / 4 : ℝ) +
          6 * Lgf * R.κ * (η * R.γ_flat)) := by
      have hLgf_η_nn : 0 ≤ Lgf * (η * R.γ_flat) :=
        mul_nonneg hLgf_nn (mul_nonneg hη_pos.le hgf_pos.le)
      have hm1 : 5 * R.κ * (Lgf * (η * R.γ_flat) * (1 + 5 * R.κ)) ≤
          6 * Lgf * R.κ * (η * R.γ_flat) := by
        calc 5 * R.κ * (Lgf * (η * R.γ_flat) * (1 + 5 * R.κ))
            ≤ 5 * R.κ * (Lgf * (η * R.γ_flat) * (6 / 5)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5κ hLgf_η_nn)
                (by positivity [R.κ_nonneg])
          _ = 6 * Lgf * R.κ * (η * R.γ_flat) := by ring
      have h_eq : 5 * R.κ * (2 * (6 * paramB β * R.κ ^ (3 / 4 : ℝ))) =
          60 * paramB β * R.κ ^ (7 / 4 : ℝ) := by rw [hκ74]; ring
      have h_exp : 5 * R.κ * (1 + (5 * R.κ + Lgf * (η * R.γ_flat) * (1 + 5 * R.κ) +
          2 * (6 * paramB β * R.κ ^ (3 / 4 : ℝ)))) =
          5 * R.κ + 25 * R.κ ^ 2 + 5 * R.κ * (Lgf * (η * R.γ_flat) * (1 + 5 * R.κ)) +
          5 * R.κ * (2 * (6 * paramB β * R.κ ^ (3 / 4 : ℝ))) := by ring
      linarith only [h_exp, hm1, h_eq]
    exact h1.trans ((mul_le_mul_of_nonneg_right hcoeff hu_nn).trans_eq' (by ring))
  have htot : u + fderiv ℝ (riverProj R) w_τ m_next =
      (u + flatProj R.v_d w_τ m_next) +
        (fderiv ℝ (riverProj R) w_τ m_next - flatProj R.v_d w_τ m_next) := by abel
  have htot_norm := htot ▸ norm_add_le (u + flatProj R.v_d w_τ m_next)
    (fderiv ℝ (riverProj R) w_τ m_next - flatProj R.v_d w_τ m_next)
  have hLgf_rem : Lgf * (η * R.γ_flat) * (4 * R.κ + 72 * R.κ ^ (33 / 32 : ℝ)) ≤
      5 * Lgf * R.κ * (η * R.γ_flat) := by
    have h1 := mul_le_mul_of_nonneg_left hκ_small
      (mul_nonneg hLgf_nn (mul_nonneg hη_pos.le hgf_pos.le))
    linarith only [h1]
  have hκ33_prod : R.κ ^ (33 / 32 : ℝ) = R.κ ^ (1 / 32 : ℝ) * R.κ := by
    rw [show (33 / 32 : ℝ) = 1 / 32 + 1 by norm_num, Real.rpow_add hκ_pos, Real.rpow_one]
  have hκ74_prod : R.κ ^ (7 / 4 : ℝ) = R.κ ^ (3 / 4 : ℝ) * R.κ := by
    rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, Real.rpow_add hκ_pos, Real.rpow_one]
  have hfinal_coeff : (4 * R.κ + 72 * R.κ ^ (33 / 32 : ℝ) +
      Lgf * (η * R.γ_flat) * (1 + 4 * R.κ + 72 * R.κ ^ (33 / 32 : ℝ))) +
      (5 * R.κ + (25 * R.κ ^ 2 + 60 * paramB β * R.κ ^ (7 / 4 : ℝ) +
        6 * Lgf * R.κ * (η * R.γ_flat))) ≤
      gdmEpsLeading β η R.γ_flat R.κ + gdmEpsRem β η R.γ_flat R.κ := by
    have hLR : 0 ≤ Lgf * R.κ * (η * R.γ_flat) :=
      mul_nonneg (mul_nonneg hLgf_nn R.κ_nonneg) (mul_nonneg hη_pos.le hgf_pos.le)
    have h_rhs : gdmEpsLeading β η R.γ_flat R.κ + gdmEpsRem β η R.γ_flat R.κ =
        (9 * R.κ + Lgf * (η * R.γ_flat)) +
        ((72 * R.κ ^ (33 / 32 : ℝ) + 25 * R.κ ^ 2 + 60 * paramB β * R.κ ^ (7 / 4 : ℝ)) +
          15 * Lgf * R.κ * (η * R.γ_flat)) := by
      rw [gdmEpsLeading_def, gdmEpsRem_def, hκ33_prod, hκ74_prod]
      dsimp only [Lgf]; ring
    have h_exp : Lgf * (η * R.γ_flat) * (1 + 4 * R.κ + 72 * R.κ ^ (33 / 32 : ℝ)) =
        Lgf * (η * R.γ_flat) + Lgf * (η * R.γ_flat) * (4 * R.κ + 72 * R.κ ^ (33 / 32 : ℝ)) := by
      ring
    rw [h_rhs, h_exp]
    linarith only [hLgf_rem, hLR]
  exact ⟨hu_ne, (htot_norm.trans (add_le_add hPieceABC hPieceD)).trans (by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right hfinal_coeff hu_nn)⟩

private lemma exists_gdmCurve_reparam {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} {w₀ : Euc d} (hw₀ : w₀ ∈ R.M)
    (hβ0 : 0 < β) (hβ99 : β ≤ 99 / 100)
    (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη : η ∈ intervalI β R.γ_max R.γ_flat R.κ) :
    ∃ S : ℝ → ℝ, S 0 = 0 ∧ ContinuousOn S (Set.Ici 0) ∧
      (∀ t ≥ 0, refFlow R w₀ (S t) = riverProj R (gdmCurve R.L η β w₀ 0 t)) ∧
      (∀ t > 0, ∀ w' : Euc d, HasDerivAt (gdmCurve R.L η β w₀ 0) w' t →
        ∃ s' : ℝ, HasDerivAt S s' t ∧
          s' • (-riverTangentProj R.M (refFlow R w₀ (S t))
            (gradient R.L (refFlow R w₀ (S t)))) =
            fderiv ℝ (riverProj R) (gdmCurve R.L η β w₀ 0 t) w') := by
  have hdom : ∀ t ≥ 0, Metric.ball (gdmCurve R.L η β w₀ 0 t) (2 * R.g_max / R.γ) ⊆ R.U ∧
      ‖sharpProj R.v_d (gdmCurve R.L η β w₀ 0 t)
        (gradient R.L (gdmCurve R.L η β w₀ 0 t))‖ < R.g_max := fun t ht ↦ by
    have hτ : t - (⌊t⌋₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Nat.floor_le ht), by linarith [Nat.lt_floor_add_one t]⟩
    rw [gdmCurve_def]
    exact ⟨gdmInterp_ball_subset_U R hw₀ hβ0 hβ99 hs4 hη ⌊t⌋₊ hτ,
      gdmInterp_sharp_grad_lt R hw₀ hβ0 hβ99 hs4 hη ⌊t⌋₊ hτ⟩
  exact exists_reparam_refFlow R hw₀ (continuousOn_gdmCurve R.L η β w₀ 0)
    (by simp [gdmCurve_def]) hdom

/-- Formal time-index linear-growth lemma
(`lem: time index grows almost linearly with learning rate formal`,
`tex/appendix/momentum_lemmas.tex:2875-2882`): the continuous reparametrization `S(t)` satisfying
`refFlow R w₀ (S t) = riverProj R (gdmCurve R.L η β w₀ 0 t)` is differentiable at every
non-integer post-transient point `t = k + τ` with `τ ∈ (0, 1)` and satisfies
`|S'(t) - η| ≤ (gdmEpsLeading + gdmEpsRem) * η`. -/
theorem lem_time_index_grows_almost_linearly_with_learning_rate_formal {d : ℕ}
    (R : RiverValleyLandscape d) {η β : ℝ} {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ R.M)
    (hβ0 : 0 < β) (hβ99 : β ≤ 99 / 100)
    (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη : η ∈ intervalI β R.γ_max R.γ_flat R.κ) :
    ∃ S : ℝ → ℝ, S 0 = 0 ∧ ContinuousOn S (Set.Ici 0) ∧
      (∀ t ≥ 0, refFlow R w₀ (S t) = riverProj R (gdmCurve R.L η β w₀ 0 t)) ∧
      ∀ (k : ℕ), Real.log (β * η * R.γ_flat / (1 - β)) / Real.log β ≤ (k : ℝ) →
        ∀ {τ : ℝ}, τ ∈ Set.Ioo (0 : ℝ) 1 →
          ∃ s' : ℝ, HasDerivAt S s' ((k : ℝ) + τ) ∧
            |s' - η| ≤
              (gdmEpsLeading β η R.γ_flat R.κ + gdmEpsRem β η R.γ_flat R.κ) * η := by
  have hβ1 : β < 1 := lt_of_le_of_lt hβ99 (by norm_num)
  have hη_pos := (intervalI_eta_γmax_le R (R.M_subset_U hw₀) hβ1
    (by rw [intervalI_def] at hη; exact hη.1.1.1)).1
  obtain ⟨S, hS0, hS_cont, hS_eq, hS_deriv⟩ :=
    exists_gdmCurve_reparam R hw₀ hβ0 hβ99 hs4 hη
  refine ⟨S, hS0, hS_cont, hS_eq, fun k hk {τ} hτ ↦ ?_⟩
  have hk_star : postTransientKStar β η R.γ_flat ≤ k := postTransientKStar_le_iff.mpr hk
  have ht_pos : 0 < (k : ℝ) + τ := by linarith [Nat.cast_nonneg (α := ℝ) k, hτ.1]
  obtain ⟨s', hs'_d, hs'_eq⟩ := hS_deriv ((k : ℝ) + τ) ht_pos
    (-η • gdmM R.L η β w₀ 0 (k + 1)) (hasDerivAt_gdmCurve R.L η β w₀ 0 k hτ)
  have hcurve_eq : gdmCurve R.L η β w₀ 0 ((k : ℝ) + τ) = gdmInterp R.L η β w₀ 0 k τ := by
    rw [gdmCurve_eq_gdmInterp_of_mem_Icc R.L η β w₀ 0 k (by
      constructor <;> linarith [hτ.1, hτ.2])]
    ring_nf
  rw [hS_eq ((k : ℝ) + τ) ht_pos.le, hcurve_eq] at hs'_eq
  obtain ⟨hu_ne, hbd⟩ := gdm_reparam_deriv_bound R hw₀ hβ0 hβ99 hs4 hη hk_star hτ
  set w_τ := gdmInterp R.L η β w₀ 0 k τ
  set u := -riverTangentProj R.M (riverProj R w_τ) (gradient R.L (riverProj R w_τ))
  have hnorm_eq := congrArg norm (show (s' - η) • u =
      -η • (u + fderiv ℝ (riverProj R) w_τ (gdmM R.L η β w₀ 0 (k + 1))) by
    rw [sub_smul, hs'_eq, map_smul]; module)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hη_pos.le] at hnorm_eq
  exact ⟨s', hs'_d, le_of_mul_le_mul_right (hnorm_eq ▸
    (mul_le_mul_of_nonneg_left hbd hη_pos.le).trans_eq (by ring)) (norm_pos_iff.mpr hu_ne)⟩

/-! ### 4. Main Theorems (`thm: main formal`, `rem: post-transient time shift`, `thm: main`) -/

/-- Coordinate shift identity from `rem: post-transient time shift`
(`tex/appendix/momentum_lemmas.tex:59-75`). -/
theorem rem_post_transient_time_shift {d : ℕ} (R : RiverValleyLandscape d)
    (S : ℝ → ℝ) (kStar k : ℕ) (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (hS_eq : refFlow R w₀ (S (k : ℝ)) = riverProj R (gdmW R.L η β w₀ 0 k)) :
    let T₀ := S (kStar : ℝ) - η * (kStar : ℝ)
    let Tk := S (k : ℝ) - T₀
    T₀ + Tk = S (k : ℝ) ∧
      Tk = η * (kStar : ℝ) + (S (k : ℝ) - S (kStar : ℝ)) ∧
      refFlow R w₀ (T₀ + Tk) = riverProj R (gdmW R.L η β w₀ 0 k) := by
  intro T₀ Tk
  refine ⟨by dsimp [T₀, Tk]; ring, by dsimp [T₀, Tk]; ring, ?_⟩
  rw [show T₀ + Tk = S (k : ℝ) by dsimp [T₀, Tk]; ring]
  exact hS_eq

/-- Formal main theorem for GD with heavy-ball momentum in a river-valley loss landscape
(`thm: main formal`, `tex/appendix/momentum_lemmas.tex:7-57`). -/
theorem thm_main_formal {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ R.M)
    (hβ0 : 0 < β) (hβ99 : β ≤ 99 / 100)
    (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη : η ∈ intervalI β R.γ_max R.γ_flat R.κ) :
    let kStar := postTransientKStar β η R.γ_flat
    let eps := gdmEpsLeading β η R.γ_flat R.κ + gdmEpsRem β η R.γ_flat R.κ
    ∃ T₀ : ℝ, ∀ k : ℕ, kStar ≤ k → ∃ Tk : ℝ,
      ‖refFlow R w₀ (T₀ + Tk) - gdmW R.L η β w₀ 0 k‖ ≤
        12 * paramB β * R.κ ^ (3 / 4 : ℝ) * R.g_max / R.γ ∧
        |Tk - η * (k : ℝ)| ≤ eps * η * ((k : ℝ) - (kStar : ℝ)) ∧
        |Tk - η * (k : ℝ)| ≤ eps * η * (k : ℝ) := by
  intro kStar eps
  have hβ1 : β < 1 := lt_of_le_of_lt hβ99 (by norm_num)
  have hw₀U : w₀ ∈ R.U := R.M_subset_U hw₀
  have hη_pos := (intervalI_eta_γmax_le R hw₀U hβ1
    (by rw [intervalI_def] at hη; exact hη.1.1.1)).1
  have heps_nn : 0 ≤ eps := by
    dsimp [eps]
    have hC := (paramC_pos hβ0 hβ1).le
    have h1mb := (sub_pos.mpr hβ1).le
    have hlead : 0 ≤ gdmEpsLeading β η R.γ_flat R.κ := by
      rw [gdmEpsLeading_def]
      have := R.κ_nonneg; have := R.γ_flat_nonneg; positivity
    exact add_nonneg hlead (gdmEpsRem_nonneg hβ0.le hβ1 hη_pos.le R.γ_flat_nonneg R.κ_nonneg)
  obtain ⟨S, hS0, hS_cont, hS_eq, hS_lin⟩ :=
    lem_time_index_grows_almost_linearly_with_learning_rate_formal R hw₀ hβ0 hβ99 hs4 hη
  have h_step : ∀ j : ℕ, |S ((kStar + (j + 1) : ℕ) : ℝ) - η * ((kStar + (j + 1) : ℕ) : ℝ) -
      (S ((kStar + j : ℕ) : ℝ) - η * ((kStar + j : ℕ) : ℝ))| ≤ eps * η := fun j ↦ by
    let m := kStar + j
    let f : ℝ → ℝ := fun t ↦ S t - η * t
    have hf_cont : ContinuousOn f (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := (hS_cont.mono
      fun _ (ht : _ ∈ Set.Icc (m : ℝ) _) ↦ le_trans (Nat.cast_nonneg m) ht.1).sub (by fun_prop)
    have hf_deriv : ∀ t ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1),
        HasDerivAt f (deriv S t - η) t ∧ |deriv S t - η| ≤ eps * η := fun t ht ↦ by
      let τ := t - (m : ℝ)
      have hτ : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hm_real : Real.log (β * η * R.γ_flat / (1 - β)) / Real.log β ≤ (m : ℝ) :=
        postTransientKStar_le_iff.mp (Nat.le_add_right kStar j)
      obtain ⟨s', hs'_d, hs'_bd⟩ := hS_lin m hm_real hτ
      rw [show (m : ℝ) + τ = t by dsimp [τ]; ring] at hs'_d
      rw [hs'_d.deriv]
      exact ⟨hs'_d.sub (by simpa using (hasDerivAt_id' t).const_mul η), hs'_bd⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ deriv S t - η)
      (by linarith) hf_cont (fun t ht ↦ (hf_deriv t ht).1)
    have hbd := (hf_deriv c hc).2
    rw [show deriv S c - η = f ((m : ℝ) + 1) - f (m : ℝ) by rw [hslope]; ring] at hbd
    simpa only [f, m, Nat.cast_add, Nat.cast_one, add_assoc] using hbd
  have h_ind : ∀ m : ℕ, |(S ((kStar + m : ℕ) : ℝ) - η * ((kStar + m : ℕ) : ℝ)) -
      (S (kStar : ℝ) - η * (kStar : ℝ))| ≤ eps * η * (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have htri := abs_add_le
        ((S ((kStar + m : ℕ) : ℝ) - η * ((kStar + m : ℕ) : ℝ)) -
          (S (kStar : ℝ) - η * (kStar : ℝ)))
        ((S ((kStar + (m + 1) : ℕ) : ℝ) - η * ((kStar + (m + 1) : ℕ) : ℝ)) -
          (S ((kStar + m : ℕ) : ℝ) - η * ((kStar + m : ℕ) : ℝ)))
      have hid : (S ((kStar + m : ℕ) : ℝ) - η * ((kStar + m : ℕ) : ℝ) -
          (S (kStar : ℝ) - η * (kStar : ℝ))) +
          (S ((kStar + (m + 1) : ℕ) : ℝ) - η * ((kStar + (m + 1) : ℕ) : ℝ) -
            (S ((kStar + m : ℕ) : ℝ) - η * ((kStar + m : ℕ) : ℝ))) =
          (S ((kStar + (m + 1) : ℕ) : ℝ) - η * ((kStar + (m + 1) : ℕ) : ℝ)) -
            (S (kStar : ℝ) - η * (kStar : ℝ)) := by ring
      rw [hid] at htri
      have hstep := h_step m
      push_cast at ih htri hstep ⊢
      linarith
  let T₀ : ℝ := S (kStar : ℝ) - η * (kStar : ℝ)
  refine ⟨T₀, fun k hk ↦ ⟨S (k : ℝ) - T₀, ?_, ?_, ?_⟩⟩
  · have htrack := (lem_gd_momentum_tracks_the_river_closely_formal R hw₀ hβ0 hβ99 hs4 hη k
      ⟨le_rfl, zero_le_one⟩).2
    simp only [gdmInterp_zero] at htrack
    have hwkU : gdmW R.L η β w₀ 0 k ∈ R.U := by
      simpa only [gdmInterp_zero] using
        gdmInterp_ball_subset_U R hw₀ hβ0 hβ99 hs4 hη k ⟨le_rfl, zero_le_one⟩
          (Metric.mem_ball_self (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos))
    have hS_w : refFlow R w₀ (T₀ + (S (k : ℝ) - T₀)) =
        riverProj R (gdmW R.L η β w₀ 0 k) := by
      rw [show T₀ + (S (k : ℝ) - T₀) = S (k : ℝ) by ring, hS_eq (k : ℝ) (Nat.cast_nonneg k)]
      simp [gdmCurve_def]
    rw [hS_w, norm_sub_rev]
    have hflat_le : ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k)
        (gradient R.L (gdmW R.L η β w₀ 0 k))‖ ≤ R.g_max :=
      (R.item1_flatGrad _ hwkU).trans (by linarith [R.g_max_pos])
    have hnum : 12 * paramB β * R.κ ^ (3 / 4 : ℝ) *
        ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖ ≤
        12 * paramB β * R.κ ^ (3 / 4 : ℝ) * R.g_max :=
      mul_le_mul_of_nonneg_left hflat_le (by
        have := (paramB_pos hβ1).le; have := Real.rpow_nonneg R.κ_nonneg (3 / 4 : ℝ); positivity)
    exact htrack.trans (div_le_div₀ (by
      have := (paramB_pos hβ1).le; have := Real.rpow_nonneg R.κ_nonneg (3 / 4 : ℝ)
      have := R.g_max_pos.le; positivity) hnum R.γ_pos (by linarith [R.γ_flat_nonneg]))
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hmain := h_ind n
    rw [show S ((kStar + n : ℕ) : ℝ) - T₀ - η * ((kStar + n : ℕ) : ℝ) =
      (S ((kStar + n : ℕ) : ℝ) - η * ((kStar + n : ℕ) : ℝ)) - (S (kStar : ℝ) - η * (kStar : ℝ)) by
      dsimp [T₀]; ring]
    simpa only [Nat.cast_add, add_sub_cancel_left] using hmain
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hmain := h_ind n
    rw [show S ((kStar + n : ℕ) : ℝ) - T₀ - η * ((kStar + n : ℕ) : ℝ) =
      (S ((kStar + n : ℕ) : ℝ) - η * ((kStar + n : ℕ) : ℝ)) - (S (kStar : ℝ) - η * (kStar : ℝ)) by
      dsimp [T₀]; ring]
    exact hmain.trans (mul_le_mul_of_nonneg_left
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) kStar]) (mul_nonneg heps_nn hη_pos.le))

private lemma eps_le_O_beta {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} {w₀ : Euc d} (hw₀ : w₀ ∈ R.M)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη : η ∈ intervalI β R.γ_max R.γ_flat R.κ) :
    gdmEpsLeading β η R.γ_flat R.κ + gdmEpsRem β η R.γ_flat R.κ ≤
      max 121 (2 * (6 * (1 + 6 * paramC β) + 4 + 100 * β * paramC β / (1 - β))) *
        (R.κ + η * R.γ_flat) := by
  have hw₀U : w₀ ∈ R.U := R.M_subset_U hw₀
  have hη' := hη; rw [intervalI_def] at hη'; obtain ⟨⟨⟨hη1, _⟩, _⟩, _⟩ := hη'
  have hη_pos := (intervalI_eta_γmax_le R hw₀U hβ1 hη1).1
  have hκ_le1 := R.κ_le_one hw₀U
  have hk32 : R.κ ^ (1 / 32 : ℝ) ≤ (200 : ℝ)⁻¹ :=
    le_of_mul_le_mul_right (by linarith [R.item2_scales.2.2.1, R.item2_scales.2.2.2])
      (R.pos_of_mem_U hw₀U).2.1
  have hk32_le1 : R.κ ^ (1 / 32 : ℝ) ≤ 1 := hk32.trans (by norm_num)
  have hB316 : paramB β * R.κ ^ (3 / 16 : ℝ) ≤ 1 / 4 := by
    linarith [(paramB_mul_rpow_le_paramS R hβ0 hβ1).trans (by linarith :
      paramS β R.κ R.γ_flat R.γ_max ≤ (1 - β) / 4)]
  have hκ_pos := (R.pos_of_mem_U hw₀U).2.2
  have hB34 : 60 * paramB β * R.κ ^ (3 / 4 : ℝ) ≤ 15 := by
    have hr : R.κ ^ (3 / 4 : ℝ) = R.κ ^ (3 / 16 : ℝ) * R.κ ^ (9 / 16 : ℝ) := by
      rw [← Real.rpow_add hκ_pos]; norm_num
    have h916 : R.κ ^ (9 / 16 : ℝ) ≤ 1 :=
      Real.rpow_le_one R.κ_nonneg hκ_le1 (by norm_num)
    have : paramB β * R.κ ^ (3 / 4 : ℝ) ≤ 1 / 4 := by
      rw [hr, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left h916 (by
        have := (paramB_pos hβ1).le; positivity)).trans (by linarith)
    linarith
  set Lgf : ℝ := 6 * (1 + 6 * paramC β) + 4 + 100 * β * paramC β / (1 - β)
  have hLgf_nn : 0 ≤ Lgf := by
    have := (paramC_pos hβ0 hβ1).le; have := (sub_pos.mpr hβ1).le; dsimp [Lgf]; positivity
  have hκ_bd : (9 + (72 * R.κ ^ (1 / 32 : ℝ) + 25 * R.κ + 60 * paramB β * R.κ ^ (3 / 4 : ℝ))) ≤
      max 121 (2 * Lgf) := by
    have h1 : 9 + (72 * R.κ ^ (1 / 32 : ℝ) + 25 * R.κ + 60 * paramB β * R.κ ^ (3 / 4 : ℝ)) ≤
        121 := by linarith
    exact h1.trans (le_max_left _ _)
  have hgf_bd : (1 + 15 * R.κ) * Lgf ≤ max 121 (2 * Lgf) := by
    have h1 : (1 + 15 * R.κ) * Lgf ≤ 2 * Lgf := by
      have h200 : (200 : ℝ)⁻¹ ^ 32 ≤ 1 / 15 := by norm_num
      have hκ_15 : 1 + 15 * R.κ ≤ 2 := by linarith [R.κ_le_inv_200_pow_32 hw₀U, h200]
      exact mul_le_mul_of_nonneg_right hκ_15 hLgf_nn
    exact h1.trans (le_max_right _ _)
  have hid : gdmEpsLeading β η R.γ_flat R.κ + gdmEpsRem β η R.γ_flat R.κ =
      (9 + (72 * R.κ ^ (1 / 32 : ℝ) + 25 * R.κ + 60 * paramB β * R.κ ^ (3 / 4 : ℝ))) * R.κ +
        ((1 + 15 * R.κ) * Lgf) * (η * R.γ_flat) := by
    rw [gdmEpsLeading_def, gdmEpsRem_def]; dsimp only [Lgf]; ring
  rw [hid]
  rw [mul_add (max 121 (2 * Lgf))]
  exact add_le_add (mul_le_mul_of_nonneg_right hκ_bd R.κ_nonneg)
    (mul_le_mul_of_nonneg_right hgf_bd (mul_nonneg hη_pos.le R.γ_flat_nonneg))

/-- Informal main theorem for GD with heavy-ball momentum (`thm: main`, `tex/theory.tex:89-129`). -/
theorem thm_main {d : ℕ} (R : RiverValleyLandscape d) :
    ∃ (C₁ C₂ : ℝ → ℝ), (∀ β ∈ Set.Ioc (0 : ℝ) (99 / 100), 0 < C₁ β ∧ 0 < C₂ β) ∧
      ∀ {β : ℝ}, 0 < β → β ≤ 99 / 100 →
        4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β →
        ∀ {w₀ : EuclideanSpace ℝ (Fin d)}, w₀ ∈ R.M →
          ∀ {η : ℝ}, η ∈ intervalI β R.γ_max R.γ_flat R.κ →
            ∃ T₀ : ℝ, ∀ k : ℕ, postTransientKStar β η R.γ_flat ≤ k → ∃ Tk : ℝ,
              ‖refFlow R w₀ (T₀ + Tk) - gdmW R.L η β w₀ 0 k‖ ≤
                C₁ β * (R.κ ^ (3 / 4 : ℝ) * R.g_max / R.γ) ∧
                |Tk - η * (k : ℝ)| ≤ C₂ β * (R.κ + η * R.γ_flat) * (η * (k : ℝ)) := by
  let C₁ : ℝ → ℝ := fun β ↦ 12 * paramB β
  let C₂ : ℝ → ℝ := fun β ↦
    max 121 (2 * (6 * (1 + 6 * paramC β) + 4 + 100 * β * paramC β / (1 - β)))
  refine ⟨C₁, C₂, fun β hβ ↦ ⟨by have := paramB_pos (lt_of_le_of_lt hβ.2 (by norm_num)); positivity,
    by positivity⟩, fun {β} hβ0 hβ99 hs4 {w₀} hw₀ {η} hη ↦ ?_⟩
  have hβ1 : β < 1 := lt_of_le_of_lt hβ99 (by norm_num)
  have hη_pos := (intervalI_eta_γmax_le R (R.M_subset_U hw₀) hβ1
    (by rw [intervalI_def] at hη; exact hη.1.1.1)).1
  obtain ⟨T₀, hT⟩ := thm_main_formal R hw₀ hβ0 hβ99 hs4 hη
  refine ⟨T₀, fun k hk ↦ ?_⟩
  obtain ⟨Tk, hc, _, hs⟩ := hT k hk
  have heps := eps_le_O_beta R hw₀ hβ0 hβ1 hs4 hη
  refine ⟨Tk, hc.trans_eq (by dsimp [C₁]; ring), (hs.trans_eq (mul_assoc _ _ _)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right heps (mul_nonneg hη_pos.le (Nat.cast_nonneg k))

/-! ### 5. Proof-Outline Lemmas (`tex/proof.tex`) and Discussion Identities -/

/-- Main-text proof-outline lemma 1 (`lem: flat dominance momentum main`,
`tex/proof.tex:78-85`). -/
theorem lem_flat_dominance_momentum_main {d : ℕ} (R : RiverValleyLandscape d) :
    ∃ C : ℝ → ℝ, (∀ β ∈ Set.Ioc (0 : ℝ) (99 / 100), 0 < C β) ∧
      ∀ {β : ℝ}, 0 < β → β ≤ 99 / 100 →
        4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β →
        ∀ {w₀ : EuclideanSpace ℝ (Fin d)}, w₀ ∈ R.M →
          ∀ {η : ℝ}, η ∈ intervalI β R.γ_max R.γ_flat R.κ →
            ∀ (k : ℕ) {τ : ℝ}, τ ∈ Set.Icc (0 : ℝ) 1 →
              let w_τ := gdmInterp R.L η β w₀ 0 k τ
              let m_next := gdmM R.L η β w₀ 0 (k + 1)
              max ‖sharpProj R.v_d w_τ (gradient R.L w_τ)‖ ‖sharpProj R.v_d w_τ m_next‖ ≤
                C β * R.κ ^ (3 / 4 : ℝ) * ‖flatProj R.v_d w_τ (gradient R.L w_τ)‖ := by
  refine ⟨fun β ↦ 6 * paramB β, fun β hβ ↦
    mul_pos (by norm_num) (paramB_pos (lt_of_le_of_lt hβ.2 (by norm_num))),
    fun {β} hβ0 hβ99 hs4 {w₀} hw₀ {η} hη k {τ} hτ ↦ ?_⟩
  simpa only [cInt_def, mul_assoc] using
    (lem_flat_dominance_momentum R hw₀ hβ0 hβ99 hs4 hη k hτ).2.2

/-- Main-text proof-outline lemma 2 (`lem: gd momentum tracks the river closely`,
`tex/proof.tex:108-114`). -/
theorem lem_gd_momentum_tracks_the_river_closely {d : ℕ} (R : RiverValleyLandscape d) :
    ∃ C : ℝ → ℝ, (∀ β ∈ Set.Ioc (0 : ℝ) (99 / 100), 0 < C β) ∧
      ∀ {β : ℝ}, 0 < β → β ≤ 99 / 100 →
        4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β →
        ∀ {w₀ : EuclideanSpace ℝ (Fin d)}, w₀ ∈ R.M →
          ∀ {η : ℝ}, η ∈ intervalI β R.γ_max R.γ_flat R.κ →
            ∀ (k : ℕ) {τ : ℝ}, τ ∈ Set.Icc (0 : ℝ) 1 →
              let w_τ := gdmInterp R.L η β w₀ 0 k τ
              Metric.ball w_τ (2 * R.g_max / R.γ) ⊆ R.U ∧
                ‖w_τ - riverProj R w_τ‖ ≤
                  C β * (R.κ ^ (3 / 4 : ℝ) * ‖flatProj R.v_d w_τ (gradient R.L w_τ)‖ /
                    (R.γ + 2 * R.γ_flat)) := by
  refine ⟨fun β ↦ 12 * paramB β, fun β hβ ↦
    mul_pos (by norm_num) (paramB_pos (lt_of_le_of_lt hβ.2 (by norm_num))),
    fun {β} hβ0 hβ99 hs4 {w₀} hw₀ {η} hη k {τ} hτ ↦ ?_⟩
  obtain ⟨hU, hbd⟩ := lem_gd_momentum_tracks_the_river_closely_formal R hw₀ hβ0 hβ99 hs4 hη k hτ
  exact ⟨hU, hbd.trans_eq (by ring)⟩

/-- Main-text proof-outline lemma 3 (`lem: time index grows almost linearly with learning rate`,
`tex/proof.tex:122-127`). -/
theorem lem_time_index_grows_almost_linearly_with_learning_rate {d : ℕ}
    (R : RiverValleyLandscape d) :
    ∃ C : ℝ → ℝ, (∀ β ∈ Set.Ioc (0 : ℝ) (99 / 100), 0 < C β) ∧
      ∀ {β : ℝ}, 0 < β → β ≤ 99 / 100 →
        4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β →
        ∀ {w₀ : EuclideanSpace ℝ (Fin d)}, w₀ ∈ R.M →
          ∀ {η : ℝ}, η ∈ intervalI β R.γ_max R.γ_flat R.κ →
            ∃ S : ℝ → ℝ, S 0 = 0 ∧ ContinuousOn S (Set.Ici 0) ∧
              (∀ t ≥ 0, refFlow R w₀ (S t) = riverProj R (gdmCurve R.L η β w₀ 0 t)) ∧
              ∀ (k : ℕ), Real.log (β * η * R.γ_flat / (1 - β)) / Real.log β ≤ (k : ℝ) →
                ∀ {τ : ℝ}, τ ∈ Set.Ioo (0 : ℝ) 1 →
                  ∃ s' : ℝ, HasDerivAt S s' ((k : ℝ) + τ) ∧
                    |s' - η| ≤ C β * (R.κ + η * R.γ_flat) * η := by
  let C : ℝ → ℝ := fun β ↦
    max 121 (2 * (6 * (1 + 6 * paramC β) + 4 + 100 * β * paramC β / (1 - β)))
  refine ⟨C, fun _ _ ↦ by positivity, fun {β} hβ0 hβ99 hs4 {w₀} hw₀ {η} hη ↦ ?_⟩
  have hβ1 : β < 1 := lt_of_le_of_lt hβ99 (by norm_num)
  have hη_pos := (intervalI_eta_γmax_le R (R.M_subset_U hw₀) hβ1
    (by rw [intervalI_def] at hη; exact hη.1.1.1)).1
  obtain ⟨S, hS0, hS_cont, hS_eq, hS_lin⟩ :=
    lem_time_index_grows_almost_linearly_with_learning_rate_formal R hw₀ hβ0 hβ99 hs4 hη
  refine ⟨S, hS0, hS_cont, hS_eq, fun k hk {τ} hτ ↦ ?_⟩
  obtain ⟨s', hs'_d, hs'_bd⟩ := hS_lin k hk hτ
  exact ⟨s', hs'_d, hs'_bd.trans
    (mul_le_mul_of_nonneg_right (eps_le_O_beta R hw₀ hβ0 hβ1 hs4 hη) hη_pos.le)⟩

/-- Strict improvement of `thm: gd` learning-rate threshold `(1.9 - 2 γ_flat/γ_max - 12 κ)/γ_max`
over `γ / (2 γ_max^2)` from Wen et al. (`rem: gd comparison`, `tex/theory.tex:63-67`). -/
theorem rem_gd_comparison_lr_gt {d : ℕ} (R : RiverValleyLandscape d) (hU : R.U.Nonempty) :
    R.γ / (2 * R.γ_max ^ 2) < (1.9 - 2 * R.γ_flat / R.γ_max - 12 * R.κ) / R.γ_max := by
  obtain ⟨w, hw⟩ := hU
  obtain ⟨_, hgmax, _⟩ := R.pos_of_mem_U hw
  have hκ := R.κ_le_inv_200_pow_32 hw
  have h1 : R.γ / (2 * R.γ_max ^ 2) ≤ (1 / 400 : ℝ) / R.γ_max := by
    have hsc : R.γ / R.γ_max ≤ 1 / 200 :=
      (div_le_iff₀ hgmax).mpr (by linarith [R.item2_scales.2.2.2])
    calc R.γ / (2 * R.γ_max ^ 2) = (R.γ / R.γ_max) / (2 * R.γ_max) := by ring
      _ ≤ (1 / 200) / (2 * R.γ_max) := div_le_div_of_nonneg_right hsc (by positivity)
      _ = (1 / 400 : ℝ) / R.γ_max := by ring
  have h2 : (1 / 400 : ℝ) / R.γ_max < (1.9 - 2 * R.γ_flat / R.γ_max - 12 * R.κ) / R.γ_max := by
    apply div_lt_div_of_pos_right _ hgmax
    have hgf2 : R.γ_flat / R.γ_max ≤ (200 : ℝ)⁻¹ ^ 16 := by
      rw [div_le_iff₀ hgmax]
      exact R.item2_scales.2.1.trans (mul_le_mul_of_nonneg_right (by
        have hr : R.κ ^ (1 / 2 : ℝ) = (R.κ ^ (1 / 32 : ℝ)) ^ 16 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul R.κ_nonneg]; norm_num
        have hk32 : R.κ ^ (1 / 32 : ℝ) ≤ (200 : ℝ)⁻¹ :=
          le_of_mul_le_mul_right (by linarith [R.item2_scales.2.2.1, R.item2_scales.2.2.2]) hgmax
        rw [hr]; exact pow_le_pow_left₀ (Real.rpow_nonneg R.κ_nonneg _) hk32 16) hgmax.le)
    have h16 : (200 : ℝ)⁻¹ ^ 16 ≤ 1 / 1000 := by norm_num
    have h32 : (200 : ℝ)⁻¹ ^ 32 ≤ 1 / 1000 := by norm_num
    have h2gf : 2 * R.γ_flat / R.γ_max = 2 * (R.γ_flat / R.γ_max) := by ring
    linarith
  exact h1.trans_lt h2

/-- Equivalent two-step heavy-ball recursion for normalized GD-M
(`tex/appendix/discussions.tex:20-23`). -/
theorem gdmW_two_step_recursion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) (k : ℕ) :
    gdmW L η β w₀ m₀ (k + 2) - (2 : ℝ) • gdmW L η β w₀ m₀ (k + 1) + gdmW L η β w₀ m₀ k =
      -(1 - β) • (gdmW L η β w₀ m₀ (k + 1) - gdmW L η β w₀ m₀ k) -
        (η * (1 - β)) • gradient L (gdmW L η β w₀ m₀ (k + 1)) := by
  have h1 : gdmW L η β w₀ m₀ (k + 1) - gdmW L η β w₀ m₀ k =
      -η • gdmM L η β w₀ m₀ (k + 1) := by
    rw [gdmW_succ]; module
  have h2 : gdmW L η β w₀ m₀ (k + 2) - gdmW L η β w₀ m₀ (k + 1) =
      -η • gdmM L η β w₀ m₀ (k + 2) := by
    rw [gdmW_succ]; module
  rw [show gdmW L η β w₀ m₀ (k + 2) - (2 : ℝ) • gdmW L η β w₀ m₀ (k + 1) + gdmW L η β w₀ m₀ k =
    (gdmW L η β w₀ m₀ (k + 2) - gdmW L η β w₀ m₀ (k + 1)) -
      (gdmW L η β w₀ m₀ (k + 1) - gdmW L η β w₀ m₀ k) by module,
    h2, h1, gdmM_succ, smul_add, smul_smul, smul_smul, smul_smul]
  module

/-- Instantaneous loss decay along the reference flow `refFlow R x₀`
(`tex/appendix/discussions.tex:61-65`): `d/dT L(x(T)) = -‖P_M(x(T)) ∇L(x(T))‖^2`. -/
theorem hasDerivAt_loss_refFlow {d : ℕ} (R : RiverValleyLandscape d)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ R.M) (t : ℝ) :
    HasDerivAt (fun s ↦ R.L (refFlow R x₀ s))
      (-‖riverTangentProj R.M (refFlow R x₀ t) (gradient R.L (refFlow R x₀ t))‖ ^ 2) t := by
  have hL_d : HasFDerivAt R.L (innerSL ℝ (gradient R.L (refFlow R x₀ t))) (refFlow R x₀ t) :=
    ((R.L_contDiff_two.differentiable (by norm_num) _).hasGradientAt).hasFDerivAt
  refine (hL_d.comp_hasDerivAt t (hasDerivAt_refFlow R hx₀ t)).congr_deriv ?_
  rw [innerSL_apply_apply, inner_neg_right, neg_inj]
  let x := refFlow R x₀ t
  let T := (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Euc d) R.M x).map
    (NormedSpace.fromTangentSpace x).toLinearMap
  rw [riverTangentProj_def]
  change ⟪gradient R.L x, T.starProjection (gradient R.L x)⟫ =
    ‖T.starProjection (gradient R.L x)‖ ^ 2
  have h_orth : ⟪Tᗮ.starProjection (gradient R.L x), T.starProjection (gradient R.L x)⟫ = 0 := by
    rw [Submodule.starProjection_orthogonal_val]
    exact T.starProjection_inner_eq_zero _ _ (T.starProjection_apply_mem _)
  nth_rw 1 [← T.starProjection_add_starProjection_orthogonal (gradient R.L x)]
  rw [inner_add_left, h_orth, add_zero, real_inner_self_eq_norm_sq]

/-! ### 6. Joint Non-Vacuity Witness on the Non-Convex 3D Landscape `landscape3D` -/

/-- Joint non-vacuity of `thm_main_formal` and `thm_gd_formal` on the non-convex curved
3-dimensional river-valley landscape `landscape3D ((200 : ℝ)⁻¹ ^ 40)` with `w₀ = 0`, `β = 1 / 2`,
and `η = 1 / 200`: all hypotheses of `thm_main_formal`, `thm_gd_formal`, and
`lem_flat_dominance_momentum` hold simultaneously. -/
theorem thm_main_formal_nonvacuous_3D :
    let μ : ℝ := (200 : ℝ)⁻¹ ^ 40
    have hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40 := by rw [abs_of_nonneg (by positivity)]
    let R := landscape3D μ hμ
    let w₀ : EuclideanSpace ℝ (Fin 3) := 0
    let β : ℝ := 1 / 2
    let η : ℝ := 1 / 200
    w₀ ∈ R.M ∧ 0 < β ∧ β ≤ 99 / 100 ∧ 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β ∧
      η ∈ intervalI β R.γ_max R.γ_flat R.κ ∧
      (∃ T₀ : ℝ, ∀ k : ℕ, postTransientKStar β η R.γ_flat ≤ k → ∃ Tk : ℝ,
        ‖refFlow R w₀ (T₀ + Tk) - gdmW R.L η β w₀ 0 k‖ ≤
          12 * paramB β * R.κ ^ (3 / 4 : ℝ) * R.g_max / R.γ ∧
          |Tk - η * (k : ℝ)| ≤
            (gdmEpsLeading β η R.γ_flat R.κ + gdmEpsRem β η R.γ_flat R.κ) * η * (k : ℝ)) ∧
      (∃ T₀_gd : ℝ, ∀ k : ℕ, ∃ Tk_gd : ℝ,
        ‖refFlow R w₀ (T₀_gd + Tk_gd) - gdIter R.L η w₀ k‖ ≤
          80 * R.κ * R.g_max / R.γ ∧
          |Tk_gd - η * (k : ℝ)| ≤ 11 * (R.κ + η * R.γ_flat) * (η * (k : ℝ))) := by
  let μ : ℝ := (200 : ℝ)⁻¹ ^ 40
  have hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40 := by rw [abs_of_nonneg (by positivity)]
  let R := landscape3D μ hμ
  let w₀ : EuclideanSpace ℝ (Fin 3) := 0
  let β : ℝ := 1 / 2
  let η : ℝ := 1 / 200
  have hw₀ : w₀ ∈ R.M := by simp [R, landscape3D_M, mem_river3D_iff, w₀]
  have hw₀U : w₀ ∈ R.U := R.M_subset_U hw₀
  have hβ0 : 0 < β := by norm_num
  have hβ99 : β ≤ 99 / 100 := by norm_num
  have hβ1 : β < 1 := by norm_num
  have hκ532 : R.κ ^ (5 / 32 : ℝ) = (200 : ℝ)⁻¹ ^ 5 := by
    rw [landscape3D_κ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hκ316 : R.κ ^ (3 / 16 : ℝ) = (200 : ℝ)⁻¹ ^ 6 := by
    rw [landscape3D_κ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hκ1532 : R.κ ^ (15 / 32 : ℝ) = (200 : ℝ)⁻¹ ^ 15 := by
    rw [landscape3D_κ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hC : paramC β = 16 := by rw [paramC_def]; norm_num [β]
  have hD2 : paramD2 β = 2328 := by rw [paramD2_def, hC]; norm_num [β]
  have hB : paramB β ≤ 2016 := by
    rw [paramB_def]
    have hsqrt : Real.sqrt (16 / (1 - β) ^ 3 + 6) ≤ 12 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [β]⟩
    norm_num [β] at hsqrt ⊢; nlinarith
  have hA : paramA β ≤ 3 * 10 ^ 8 := by rw [paramA_def]; norm_num [β]
  have hD1 : paramD1 β ≤ 7 * 10 ^ 8 := by rw [paramD1_def]; linarith
  have hs4_sq : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ (1 - β) ^ 2 := by
    rw [paramS_def, hκ316, landscape3D_γ_flat, landscape3D_γ_max, hD2]
    norm_num [β] at hD1 ⊢; nlinarith
  have hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β := hs4_sq.trans (by norm_num [β])
  have hsmall1 : 2 * (paramD1 β * R.κ ^ (5 / 32 : ℝ) + paramD2 β * R.κ ^ (15 / 32 : ℝ)) < 1 := by
    rw [hκ532, hκ1532, hD2]; norm_num at hD1 ⊢; nlinarith
  have hsmall2 : 16 * (1 + 6 * paramC β) * R.γ_flat < R.γ_max := by
    rw [hC, landscape3D_γ_flat, landscape3D_γ_max]; norm_num
  have hsmall3 :
      (8 * β * paramC β + 2 * β * (1 + 6 * paramC β)) * R.γ_flat < (1 - β) * R.γ_max := by
    rw [hC, landscape3D_γ_flat, landscape3D_γ_max]; norm_num [β]
  have hη : η ∈ intervalI β R.γ_max R.γ_flat R.κ := by
    simpa [η, R, landscape3D_γ_max] using
      (mem_intervalI_nonempty_of_small R hw₀U hβ0 hβ1 hs4_sq hsmall1 hsmall2 hsmall3).1
  obtain ⟨T₀, hT⟩ := thm_main_formal R hw₀ hβ0 hβ99 hs4 hη
  have hη_gd : η ≤ (1.9 - 2 * R.γ_flat / R.γ_max - 12 * R.κ) / R.γ_max := by
    rw [landscape3D_γ_flat, landscape3D_γ_max, landscape3D_κ]; norm_num [η]
  obtain ⟨T₀_gd, hT_gd⟩ := thm_gd_formal R hw₀ (by norm_num [η]) hη_gd
  exact ⟨hw₀, hβ0, hβ99, hs4, hη, ⟨T₀, fun k hk ↦ let ⟨Tk, hc, _, hs⟩ := hT k hk
    ⟨Tk, hc, hs⟩⟩, ⟨T₀_gd, hT_gd⟩⟩

end Papers.arxiv_2609_30957
