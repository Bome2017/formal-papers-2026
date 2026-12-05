module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.QuadReduction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Oracle Reduction for Quadratic Regularised Actions

Formalization of Appendix `app:oracle-errors` ("Computing the quadratic actions") from
Jack J. Mayo, *Minimax-Optimal Small-Loss Bounds for Online Linear Optimisation on $\ell_p$ Balls*
(`arXiv:2610.36097v1`, `olo_paper_oracle_errors.tex`), under standard Lean axioms:

- **Coordinate root**: unique nonnegative root `oracleCoordRoot p β χ z` of
  `oracleCoordFun p β χ a = z`, with monotonicity, continuity, and endpoint asymptotics in `χ`.
- **Scalar radius equation**: unique positive root `oracleScalarRoot p β y` of
  `oracleScalarNormSum p β χ y = 1` for `y ≠ 0`.
- **Exact oracle action**: explicit formula `oracleAction p β y` coinciding with
  `gradient (potBQ p β β) y` everywhere, and before/after-crossover characterization
  `actionOf_before_after_crossover` of the one-clock schedule.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. Coordinate Equation and Scalar Monotone Root -/

section CoordinateEquation

/-- Scalar coordinate equation right-hand side
`a ↦ β * ((1 - exp (-χ)) * a + χ * a ^ (p - 1))` from Appendix `app:oracle-errors`. -/
def oracleCoordFun (p β χ a : ℝ) : ℝ :=
  β * ((1 - Real.exp (-χ)) * a + χ * a ^ (p - 1))

/-- Function-level unfolding of `oracleCoordFun`. -/
theorem oracleCoordFun_def (p β χ : ℝ) :
    oracleCoordFun p β χ = fun a ↦ β * ((1 - Real.exp (-χ)) * a + χ * a ^ (p - 1)) := by rfl

/-- Pointwise unfolding of `oracleCoordFun`. -/
@[simp]
theorem oracleCoordFun_apply (p β χ a : ℝ) :
    oracleCoordFun p β χ a = β * ((1 - Real.exp (-χ)) * a + χ * a ^ (p - 1)) := by rfl

/-- At `a = 0`, `oracleCoordFun p β χ 0 = 0` when `p ≠ 1`. -/
theorem oracleCoordFun_zero {p : ℝ} (hp : p ≠ 1) (β χ : ℝ) :
    oracleCoordFun p β χ 0 = 0 := by
  simp [oracleCoordFun_apply, sub_ne_zero.2 hp]

/-- Nonnegativity of `oracleCoordFun p β χ a` for `0 ≤ β`, `0 ≤ χ`, `0 ≤ a`. -/
theorem oracleCoordFun_nonneg {p β χ a : ℝ} (hβ : 0 ≤ β) (hχ : 0 ≤ χ) (ha : 0 ≤ a) :
    0 ≤ oracleCoordFun p β χ a := by
  have hexp : 0 ≤ 1 - Real.exp (-χ) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hχ))
  exact mul_nonneg hβ (add_nonneg (mul_nonneg hexp ha)
    (mul_nonneg hχ (Real.rpow_nonneg ha _)))

/-- Continuity of `a ↦ oracleCoordFun p β χ a` for `1 ≤ p`. -/
theorem continuous_oracleCoordFun {p : ℝ} (hp : 1 ≤ p) (β χ : ℝ) :
    Continuous (oracleCoordFun p β χ) := by
  rw [oracleCoordFun_def]
  refine continuous_const.mul ((continuous_const.mul continuous_id).add ?_)
  exact continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))

private lemma continuous_oracleCoordFun_chi (p β a : ℝ) :
    Continuous (fun χ : ℝ ↦ oracleCoordFun p β χ a) := by
  simp_rw [oracleCoordFun_apply]
  exact continuous_const.mul
    (((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).mul continuous_const).add
      (continuous_id.mul continuous_const))

/-- Strict monotonicity of `a ↦ oracleCoordFun p β χ a` on `[0, ∞)` for `2 ≤ p`, `0 < β`,
`0 < χ`. -/
theorem strictMonoOn_oracleCoordFun {p β χ : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hχ : 0 < χ) :
    StrictMonoOn (oracleCoordFun p β χ) (Set.Ici 0) := by
  intro a₁ ha₁ a₂ _ hlt
  have hexp : 0 < 1 - Real.exp (-χ) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hχ))
  have hrpow : a₁ ^ (p - 1) < a₂ ^ (p - 1) := Real.rpow_lt_rpow ha₁ hlt (by linarith)
  rw [oracleCoordFun_apply, oracleCoordFun_apply]
  exact mul_lt_mul_of_pos_left
    (add_lt_add (mul_lt_mul_of_pos_left hlt hexp) (mul_lt_mul_of_pos_left hrpow hχ)) hβ

private lemma strictMonoOn_oracleCoordFun_chi {p β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    StrictMonoOn (fun χ ↦ oracleCoordFun p β χ a) (Set.Ioi 0) := by
  intro χ₁ _ χ₂ _ hlt
  have hexp : 1 - Real.exp (-χ₁) < 1 - Real.exp (-χ₂) := by
    linarith [Real.exp_lt_exp.2 (neg_lt_neg hlt)]
  dsimp only
  rw [oracleCoordFun_apply, oracleCoordFun_apply]
  exact mul_lt_mul_of_pos_left
    (add_lt_add (mul_lt_mul_of_pos_right hexp ha)
      (mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos ha _))) hβ

/-- Existence and uniqueness of the nonnegative coordinate root solving
`oracleCoordFun p β χ a = z`. -/
theorem existsUnique_oracleCoordRoot {p β χ z : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hχ : 0 < χ)
    (hz : 0 ≤ z) : ∃! a : ℝ, 0 ≤ a ∧ oracleCoordFun p β χ a = z := by
  have hp1 : 1 < p := by linarith
  have hexp : 0 < 1 - Real.exp (-χ) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hχ))
  set B : ℝ := z / (β * (1 - Real.exp (-χ)))
  have hB : 0 ≤ B := div_nonneg hz (mul_pos hβ hexp).le
  have hf0 : oracleCoordFun p β χ 0 = 0 := oracleCoordFun_zero hp1.ne' β χ
  have hzB : z ≤ oracleCoordFun p β χ B := by
    rw [oracleCoordFun_apply]
    have hrhs : β * ((1 - Real.exp (-χ)) * B) = z := by
      dsimp [B]; field_simp [hβ.ne', hexp.ne']
    have hpow : 0 ≤ β * (χ * B ^ (p - 1)) :=
      mul_nonneg hβ.le (mul_nonneg hχ.le (Real.rpow_nonneg hB _))
    linarith
  have hiv := intermediate_value_Icc hB (continuous_oracleCoordFun hp1.le β χ).continuousOn
  obtain ⟨a, ha_mem, ha_eq⟩ := hiv ⟨hf0.trans_le hz, hzB⟩
  refine ⟨a, ⟨ha_mem.1, ha_eq⟩, fun a' ⟨ha', ha'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_oracleCoordFun hp hβ hχ).injOn ha' ha_mem.1 (ha'_eq.trans ha_eq.symm)

/-- Unique nonnegative solution `a ≥ 0` to `oracleCoordFun p β χ a = z` (`0` if unsolvable). -/
def oracleCoordRoot (p β χ z : ℝ) : ℝ := by
  classical
  exact if h : ∃ a : ℝ, 0 ≤ a ∧ oracleCoordFun p β χ a = z then Classical.choose h else 0

/-- Nonnegativity of `oracleCoordRoot p β χ z`. -/
theorem oracleCoordRoot_nonneg (p β χ z : ℝ) : 0 ≤ oracleCoordRoot p β χ z := by
  classical
  rw [oracleCoordRoot]; split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact le_rfl

/-- Defining equation `oracleCoordFun p β χ (oracleCoordRoot p β χ z) = z`. -/
theorem oracleCoordFun_oracleCoordRoot {p β χ z : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hχ : 0 < χ)
    (hz : 0 ≤ z) : oracleCoordFun p β χ (oracleCoordRoot p β χ z) = z := by
  classical
  have hex : ∃ a : ℝ, 0 ≤ a ∧ oracleCoordFun p β χ a = z :=
    (existsUnique_oracleCoordRoot hp hβ hχ hz).exists
  rw [oracleCoordRoot]; split_ifs
  exact (Classical.choose_spec hex).2

/-- Uniqueness characterization of `oracleCoordRoot`. -/
theorem oracleCoordRoot_eq_of {p β χ z a : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hχ : 0 < χ)
    (ha : 0 ≤ a) (heq : oracleCoordFun p β χ a = z) : oracleCoordRoot p β χ z = a := by
  have hz : 0 ≤ z := heq ▸ oracleCoordFun_nonneg hβ.le hχ.le ha
  exact (existsUnique_oracleCoordRoot hp hβ hχ hz).unique
    ⟨oracleCoordRoot_nonneg p β χ z, oracleCoordFun_oracleCoordRoot hp hβ hχ hz⟩ ⟨ha, heq⟩

/-- At `z = 0`, `oracleCoordRoot p β χ 0 = 0`. -/
theorem oracleCoordRoot_zero {p β χ : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hχ : 0 < χ) :
    oracleCoordRoot p β χ 0 = 0 :=
  oracleCoordRoot_eq_of hp hβ hχ le_rfl (oracleCoordFun_zero (by linarith) β χ)

/-- Zero characterization: `oracleCoordRoot p β χ z = 0 ↔ z = 0`. -/
theorem oracleCoordRoot_eq_zero_iff {p β χ z : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hχ : 0 < χ)
    (hz : 0 ≤ z) : oracleCoordRoot p β χ z = 0 ↔ z = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, oracleCoordRoot_zero hp hβ hχ]⟩
  have h1 := oracleCoordFun_oracleCoordRoot hp hβ hχ hz
  rw [h0, oracleCoordFun_zero (by linarith)] at h1
  exact h1.symm

/-- Positivity characterization: `0 < oracleCoordRoot p β χ z ↔ 0 < z`. -/
theorem oracleCoordRoot_pos_iff {p β χ z : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hχ : 0 < χ)
    (hz : 0 ≤ z) : 0 < oracleCoordRoot p β χ z ↔ 0 < z := by
  rw [lt_iff_le_and_ne, and_iff_right (oracleCoordRoot_nonneg p β χ z), ne_comm, ne_eq,
    oracleCoordRoot_eq_zero_iff hp hβ hχ hz, lt_iff_le_and_ne, and_iff_right hz, ne_comm]

/-- For `z > 0`, `χ ↦ oracleCoordRoot p β χ z` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_oracleCoordRoot {p β z : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hz : 0 < z) :
    StrictAntiOn (fun χ ↦ oracleCoordRoot p β χ z) (Set.Ioi 0) := by
  intro χ₁ hχ₁ χ₂ hχ₂ hlt
  have hχ₁_pos : 0 < χ₁ := hχ₁
  have hχ₂_pos : 0 < χ₂ := hχ₂
  set a₁ := oracleCoordRoot p β χ₁ z
  set a₂ := oracleCoordRoot p β χ₂ z
  have ha₂_pos : 0 < a₂ := (oracleCoordRoot_pos_iff hp hβ hχ₂_pos hz.le).2 hz
  have hlt_f : oracleCoordFun p β χ₁ a₂ < oracleCoordFun p β χ₁ a₁ := by
    calc oracleCoordFun p β χ₁ a₂
        < oracleCoordFun p β χ₂ a₂ := strictMonoOn_oracleCoordFun_chi hβ ha₂_pos hχ₁ hχ₂ hlt
      _ = z := oracleCoordFun_oracleCoordRoot hp hβ hχ₂_pos hz.le
      _ = oracleCoordFun p β χ₁ a₁ := (oracleCoordFun_oracleCoordRoot hp hβ hχ₁_pos hz.le).symm
  by_contra hle
  exact hlt_f.not_ge ((strictMonoOn_oracleCoordFun hp hβ hχ₁_pos).monotoneOn
    (oracleCoordRoot_nonneg p β χ₁ z) ha₂_pos.le (not_lt.1 hle))

/-- For `z ≥ 0`, `χ ↦ oracleCoordRoot p β χ z` is antitone on `(0, ∞)`. -/
theorem antitoneOn_oracleCoordRoot {p β z : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hz : 0 ≤ z) :
    AntitoneOn (fun χ ↦ oracleCoordRoot p β χ z) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · intro χ₁ hχ₁ χ₂ hχ₂ _
    dsimp only; rw [oracleCoordRoot_zero hp hβ hχ₁, oracleCoordRoot_zero hp hβ hχ₂]
  · exact (strictAntiOn_oracleCoordRoot hp hβ hz_pos).antitoneOn

/-- For `z > 0`, `χ ↦ oracleCoordRoot p β χ z` is continuous on `(0, ∞)`. -/
theorem continuousOn_oracleCoordRoot {p β z : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hz : 0 < z) :
    ContinuousOn (fun χ ↦ oracleCoordRoot p β χ z) (Set.Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro χ₀ hχ₀ ε hε
  have hχ₀_pos : 0 < χ₀ := hχ₀
  set a₀ := oracleCoordRoot p β χ₀ z
  have ha₀_pos : 0 < a₀ := (oracleCoordRoot_pos_iff hp hβ hχ₀_pos hz.le).2 hz
  set δa : ℝ := min (ε / 2) (a₀ / 2)
  have hδa_pos : 0 < δa := lt_min (half_pos hε) (half_pos ha₀_pos)
  set am : ℝ := a₀ - δa
  set ap : ℝ := a₀ + δa
  have ham_nn : 0 ≤ am := by dsimp [am]; linarith [min_le_right (ε / 2) (a₀ / 2)]
  have hap_nn : 0 ≤ ap := add_nonneg ha₀_pos.le hδa_pos.le
  have hmono := strictMonoOn_oracleCoordFun (β := β) (χ := χ₀) hp hβ hχ₀_pos
  have hz_eq : oracleCoordFun p β χ₀ a₀ = z := oracleCoordFun_oracleCoordRoot hp hβ hχ₀_pos hz.le
  have hm_lt : oracleCoordFun p β χ₀ am < z := by
    rw [← hz_eq]; exact hmono ham_nn ha₀_pos.le (by dsimp [am]; linarith)
  have hp_gt : z < oracleCoordFun p β χ₀ ap := by
    rw [← hz_eq]; exact hmono ha₀_pos.le hap_nn (by dsimp [ap]; linarith)
  have hev : ∀ᶠ χ in 𝓝 χ₀,
      oracleCoordFun p β χ am < z ∧ z < oracleCoordFun p β χ ap :=
    ((continuous_oracleCoordFun_chi p β am).continuousAt.tendsto.eventually
        (Iio_mem_nhds hm_lt)).and
      ((continuous_oracleCoordFun_chi p β ap).continuousAt.tendsto.eventually
        (Ioi_mem_nhds hp_gt))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ_pos, fun χ hχ_mem hχ_dist ↦ ?_⟩
  obtain ⟨hx_m, hx_p⟩ := hball hχ_dist
  have hχ_pos : 0 < χ := hχ_mem
  have hax_nn : 0 ≤ oracleCoordRoot p β χ z := oracleCoordRoot_nonneg p β χ z
  have hax_eq : oracleCoordFun p β χ (oracleCoordRoot p β χ z) = z :=
    oracleCoordFun_oracleCoordRoot hp hβ hχ_pos hz.le
  have hmon_x := strictMonoOn_oracleCoordFun (β := β) (χ := χ) hp hβ hχ_pos
  have hlow : am < oracleCoordRoot p β χ z := by
    by_contra hle
    exact hx_m.not_ge (hax_eq.symm ▸ hmon_x.monotoneOn hax_nn ham_nn (not_lt.1 hle))
  have hupp : oracleCoordRoot p β χ z < ap := by
    by_contra hle
    exact hx_p.not_ge (hax_eq.symm ▸ hmon_x.monotoneOn hap_nn hax_nn (not_lt.1 hle))
  rw [Real.dist_eq, abs_lt]
  constructor <;> [linarith [min_le_left (ε / 2) (a₀ / 2)]; linarith [min_le_left (ε / 2) (a₀ / 2)]]

/-- For `z ≥ 0`, `χ ↦ oracleCoordRoot p β χ z` is continuous on `(0, ∞)`. -/
theorem continuousOn_oracleCoordRoot_nonneg {p β z : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hz : 0 ≤ z) :
    ContinuousOn (fun χ ↦ oracleCoordRoot p β χ z) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · exact continuousOn_const.congr fun χ hχ ↦ oracleCoordRoot_zero hp hβ hχ
  · exact continuousOn_oracleCoordRoot hp hβ hz_pos

/-- For `z > 0`, `oracleCoordRoot p β χ z → ∞` as `χ ↓ 0`. -/
theorem tendsto_oracleCoordRoot_nhdsWithin_zero {p β z : ℝ} (hp : 2 ≤ p) (hβ : 0 < β)
    (hz : 0 < z) : Tendsto (fun χ ↦ oracleCoordRoot p β χ z) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro b
  set M : ℝ := max b 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have ht0 : Tendsto (fun χ : ℝ ↦ oracleCoordFun p β χ M) (𝓝[>] 0) (𝓝 0) := by
    have h0 : oracleCoordFun p β 0 M = 0 := by simp [oracleCoordFun_apply]
    simpa [h0] using
      ((continuous_oracleCoordFun_chi p β M).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [ht0.eventually (Iio_mem_nhds hz), self_mem_nhdsWithin] with χ hχ_lt hχ_mem
  have hχ_pos : 0 < χ := hχ_mem
  have ha_nn : 0 ≤ oracleCoordRoot p β χ z := oracleCoordRoot_nonneg p β χ z
  have h_eq : oracleCoordFun p β χ (oracleCoordRoot p β χ z) = z :=
    oracleCoordFun_oracleCoordRoot hp hβ hχ_pos hz.le
  have hlt : M < oracleCoordRoot p β χ z := by
    by_contra hle
    exact hχ_lt.not_ge (h_eq.symm ▸ (strictMonoOn_oracleCoordFun hp hβ hχ_pos).monotoneOn
      ha_nn hM_pos.le (not_lt.1 hle))
  exact (le_max_left b 1).trans hlt.le

/-- For `z ≥ 0`, `oracleCoordRoot p β χ z → 0` as `χ → ∞`. -/
theorem tendsto_oracleCoordRoot_atTop {p β z : ℝ} (hp : 2 ≤ p) (hβ : 0 < β) (hz : 0 ≤ z) :
    Tendsto (fun χ ↦ oracleCoordRoot p β χ z) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (z / (β * ε ^ (p - 1)) + 1), fun χ hχ ↦ ?_⟩
  have hχ_pos : 0 < χ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hχ)
  have hχ_gt : z / (β * ε ^ (p - 1)) < χ := by
    linarith [(le_max_right (1 : ℝ) (z / (β * ε ^ (p - 1)) + 1)).trans hχ]
  have hz_lt : z < β * χ * ε ^ (p - 1) := by
    have h1 := (div_lt_iff₀ (mul_pos hβ (Real.rpow_pos_of_pos hε _))).1 hχ_gt
    linarith
  set a := oracleCoordRoot p β χ z
  have ha_nn : 0 ≤ a := oracleCoordRoot_nonneg p β χ z
  have hexp : 0 ≤ (1 - Real.exp (-χ)) * a :=
    mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hχ_pos.le))) ha_nn
  have h_le_z : β * χ * a ^ (p - 1) ≤ z := by
    have h_eq := oracleCoordFun_oracleCoordRoot hp hβ hχ_pos hz
    rw [oracleCoordFun_apply] at h_eq
    nlinarith
  have hpow_lt : a ^ (p - 1) < ε ^ (p - 1) :=
    lt_of_mul_lt_mul_left (h_le_z.trans_lt hz_lt) (mul_pos hβ hχ_pos).le
  have ha_lt : a < ε := by
    by_contra hle
    exact hpow_lt.not_ge (Real.rpow_le_rpow hε.le (not_lt.1 hle) (by linarith))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ha_nn]
  exact ha_lt

end CoordinateEquation

/-! ### 2. Scalar Radial Norm Equation and Exact Oracle Action -/

section ScalarNormAndOracleAction

private lemma exists_ne_zero_coord {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    ∃ i₀ : Fin d, y.ofLp i₀ ≠ 0 := by
  by_contra h; push Not at h
  exact hy (WithLp.ofLp_injective 2 (funext h))

/-- Coordinate power sum `∑ i, oracleCoordRoot p β χ |y_i| ^ p` whose unique solution to `= 1`
gives the radial parameter `χ` for `y ≠ 0` (`app:oracle-errors`). -/
def oracleScalarNormSum {d : ℕ} (p β χ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, oracleCoordRoot p β χ |y.ofLp i| ^ p

/-- Function-level unfolding of `oracleScalarNormSum`. -/
theorem oracleScalarNormSum_def {d : ℕ} (p β χ : ℝ) :
    oracleScalarNormSum (d := d) p β χ =
      fun y ↦ ∑ i : Fin d, oracleCoordRoot p β χ |y.ofLp i| ^ p := by rfl

/-- Pointwise unfolding of `oracleScalarNormSum`. -/
@[simp]
theorem oracleScalarNormSum_apply {d : ℕ} (p β χ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    oracleScalarNormSum p β χ y = ∑ i : Fin d, oracleCoordRoot p β χ |y.ofLp i| ^ p := by rfl

/-- Nonnegativity of `oracleScalarNormSum`. -/
theorem oracleScalarNormSum_nonneg {d : ℕ} (p β χ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ oracleScalarNormSum p β χ y :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (oracleCoordRoot_nonneg p β χ _) _

/-- Continuity of `χ ↦ oracleScalarNormSum p β χ y` on `(0, ∞)` for `2 ≤ p` and `0 < β`. -/
theorem continuousOn_oracleScalarNormSum {d : ℕ} {p β : ℝ} (hp : 2 ≤ p) (hβ : 0 < β)
    (y : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun χ ↦ oracleScalarNormSum p β χ y) (Set.Ioi 0) := by
  simp_rw [oracleScalarNormSum_apply]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
  exact (continuousOn_oracleCoordRoot_nonneg hp hβ (abs_nonneg _)).rpow_const
    fun _ _ ↦ Or.inr (by linarith)

/-- Strict antitonicity of `χ ↦ oracleScalarNormSum p β χ y` on `(0, ∞)` for `y ≠ 0`. -/
theorem strictAntiOn_oracleScalarNormSum {d : ℕ} {p β : ℝ} (hp : 2 ≤ p) (hβ : 0 < β)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    StrictAntiOn (fun χ ↦ oracleScalarNormSum p β χ y) (Set.Ioi 0) := by
  obtain ⟨i₀, hi₀⟩ := exists_ne_zero_coord hy
  intro χ₁ hχ₁ χ₂ hχ₂ hlt
  simp_rw [oracleScalarNormSum_apply]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · exact Real.rpow_le_rpow (oracleCoordRoot_nonneg p β χ₂ _)
      (antitoneOn_oracleCoordRoot hp hβ (abs_nonneg _) hχ₁ hχ₂ hlt.le) (by linarith)
  · exact Real.rpow_lt_rpow (oracleCoordRoot_nonneg p β χ₂ _)
      (strictAntiOn_oracleCoordRoot hp hβ (abs_pos.2 hi₀) hχ₁ hχ₂ hlt) (by linarith)

/-- Divergence `oracleScalarNormSum p β χ y → ∞` as `χ ↓ 0` for `y ≠ 0`. -/
theorem tendsto_oracleScalarNormSum_nhdsWithin_zero {d : ℕ} {p β : ℝ} (hp : 2 ≤ p)
    (hβ : 0 < β) {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    Tendsto (fun χ ↦ oracleScalarNormSum p β χ y) (𝓝[>] 0) atTop := by
  obtain ⟨i₀, hi₀⟩ := exists_ne_zero_coord hy
  have hterm : Tendsto (fun χ ↦ oracleCoordRoot p β χ |y.ofLp i₀| ^ p) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < p)).comp
      (tendsto_oracleCoordRoot_nhdsWithin_zero hp hβ (abs_pos.2 hi₀))
  refine Filter.tendsto_atTop_mono (fun χ ↦ ?_) hterm
  rw [oracleScalarNormSum_apply]
  exact Finset.single_le_sum (f := fun i : Fin d ↦ oracleCoordRoot p β χ |y.ofLp i| ^ p)
    (fun _ _ ↦ Real.rpow_nonneg (oracleCoordRoot_nonneg p β χ _) _) (Finset.mem_univ i₀)

/-- Decay `oracleScalarNormSum p β χ y → 0` as `χ → ∞`. -/
theorem tendsto_oracleScalarNormSum_atTop {d : ℕ} {p β : ℝ} (hp : 2 ≤ p) (hβ : 0 < β)
    (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun χ ↦ oracleScalarNormSum p β χ y) atTop (𝓝 0) := by
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have hsum0 : (∑ _i : Fin d, (0 : ℝ)) = 0 := by simp
  rw [← hsum0]
  simp_rw [oracleScalarNormSum_apply]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  have ht := (tendsto_oracleCoordRoot_atTop hp hβ (abs_nonneg (y.ofLp i))).rpow_const
    (p := p) (Or.inr hp0)
  simpa [Real.zero_rpow (by linarith : p ≠ 0)] using ht

/-- Existence and uniqueness of the positive scalar root `χ > 0` solving
`oracleScalarNormSum p β χ y = 1` for `y ≠ 0`. -/
theorem existsUnique_oracleScalarRoot {d : ℕ} {p β : ℝ} (hp : 2 ≤ p) (hβ : 0 < β)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    ∃! χ : ℝ, 0 < χ ∧ oracleScalarNormSum p β χ y = 1 := by
  have htop := tendsto_oracleScalarNormSum_nhdsWithin_zero hp hβ hy
  have hlim := tendsto_oracleScalarNormSum_atTop hp hβ y
  have hev1 : ∀ᶠ χ in 𝓝[>] (0 : ℝ), 0 < χ ∧ 1 ≤ oracleScalarNormSum p β χ y :=
    (eventually_mem_set.2 self_mem_nhdsWithin).and (tendsto_atTop.1 htop 1)
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨χ₁, hχ₁_pos, hS₁⟩ := @Filter.Eventually.exists _ _ _ hne hev1
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds one_pos))
  set χ₂ : ℝ := max (χ₁ + 1) M
  have hχ₁₂ : χ₁ ≤ χ₂ := (by linarith : χ₁ ≤ χ₁ + 1).trans (le_max_left _ _)
  have hS₂ : oracleScalarNormSum p β χ₂ y ≤ 1 := (hM χ₂ (le_max_right _ _)).le
  have hcont : ContinuousOn (fun χ ↦ oracleScalarNormSum p β χ y) (Set.Icc χ₁ χ₂) :=
    (continuousOn_oracleScalarNormSum hp hβ y).mono fun _ hx ↦ lt_of_lt_of_le hχ₁_pos hx.1
  obtain ⟨χ, hχ_mem, hχ_eq⟩ := intermediate_value_Icc' hχ₁₂ hcont ⟨hS₂, hS₁⟩
  have hχ_pos : 0 < χ := lt_of_lt_of_le hχ₁_pos hχ_mem.1
  refine ⟨χ, ⟨hχ_pos, hχ_eq⟩, fun χ' ⟨hχ'_pos, hχ'_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_oracleScalarNormSum hp hβ hy).injOn hχ'_pos hχ_pos
    (hχ'_eq.trans hχ_eq.symm)

/-- Unique positive solution `χ > 0` to `oracleScalarNormSum p β χ y = 1` (`0` if `y = 0`). -/
def oracleScalarRoot {d : ℕ} (p β : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if h : ∃ χ : ℝ, 0 < χ ∧ oracleScalarNormSum p β χ y = 1 then Classical.choose h else 0

/-- Positivity of `oracleScalarRoot p β y` for `2 ≤ p`, `0 < β`, `y ≠ 0`. -/
theorem oracleScalarRoot_pos {d : ℕ} {p β : ℝ} (hp : 2 ≤ p) (hβ : 0 < β)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) : 0 < oracleScalarRoot p β y := by
  classical
  have hex := (existsUnique_oracleScalarRoot hp hβ hy).exists
  rw [oracleScalarRoot]; split_ifs
  exact (Classical.choose_spec hex).1

/-- Defining equation `oracleScalarNormSum p β (oracleScalarRoot p β y) y = 1` for `y ≠ 0`. -/
theorem oracleScalarNormSum_oracleScalarRoot {d : ℕ} {p β : ℝ} (hp : 2 ≤ p) (hβ : 0 < β)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    oracleScalarNormSum p β (oracleScalarRoot p β y) y = 1 := by
  classical
  have hex := (existsUnique_oracleScalarRoot hp hβ hy).exists
  rw [oracleScalarRoot]; split_ifs
  exact (Classical.choose_spec hex).2

/-- Uniqueness characterization of `oracleScalarRoot`. -/
theorem oracleScalarRoot_eq_of {d : ℕ} {p β χ : ℝ} (hp : 2 ≤ p) (hβ : 0 < β)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) (hχ : 0 < χ)
    (hsum : oracleScalarNormSum p β χ y = 1) : oracleScalarRoot p β y = χ :=
  (existsUnique_oracleScalarRoot hp hβ hy).unique
    ⟨oracleScalarRoot_pos hp hβ hy, oracleScalarNormSum_oracleScalarRoot hp hβ hy⟩
    ⟨hχ, hsum⟩

/-- Explicit quadratic-regularised action `oracleAction p β y` from Appendix `app:oracle-errors`:
`0` at `y = 0`, and coordinate `i` given by `ρ * sign(y_i) * a_i(χ)` for `y ≠ 0`, where
`χ = oracleScalarRoot p β y` and `ρ = 1 - exp (-χ)`. -/
def oracleAction {d : ℕ} (p β : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if y = 0 then 0
  else
    let χ := oracleScalarRoot p β y
    let ρ := 1 - Real.exp (-χ)
    WithLp.toLp 2 (fun i : Fin d ↦
      ρ * Real.sign (y.ofLp i) * oracleCoordRoot p β χ |y.ofLp i|)

/-- Function-level unfolding of `oracleAction`. -/
theorem oracleAction_def {d : ℕ} (p β : ℝ) :
    oracleAction (d := d) p β = fun y ↦
      if y = 0 then 0
      else
        let χ := oracleScalarRoot p β y
        let ρ := 1 - Real.exp (-χ)
        WithLp.toLp 2 (fun i : Fin d ↦
          ρ * Real.sign (y.ofLp i) * oracleCoordRoot p β χ |y.ofLp i|) := by rfl

/-- Pointwise unfolding of `oracleAction`. -/
theorem oracleAction_apply {d : ℕ} (p β : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    oracleAction p β y =
      if y = 0 then 0
      else
        let χ := oracleScalarRoot p β y
        let ρ := 1 - Real.exp (-χ)
        WithLp.toLp 2 (fun i : Fin d ↦
          ρ * Real.sign (y.ofLp i) * oracleCoordRoot p β χ |y.ofLp i|) := by rfl

/-- At `y = 0`, `oracleAction p β 0 = 0`. -/
@[simp]
theorem oracleAction_zero {d : ℕ} (p β : ℝ) :
    oracleAction (d := d) p β 0 = 0 := by simp [oracleAction_apply]

/-- Coordinate formula for `oracleAction p β y` when `y ≠ 0`. -/
theorem oracleAction_of_ne_zero {d : ℕ} (p β : ℝ) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ≠ 0) (i : Fin d) :
    (oracleAction p β y).ofLp i =
      (1 - Real.exp (-oracleScalarRoot p β y)) * Real.sign (y.ofLp i) *
        oracleCoordRoot p β (oracleScalarRoot p β y) |y.ofLp i| := by
  simp [oracleAction_apply, hy]

end ScalarNormAndOracleAction

/-! ### 3. Verification of `oracleAction = ∇Φ^{β,β}` and Crossover Formula -/

section VerificationAndCrossover

private lemma real_sign_mul_abs (t : ℝ) : Real.sign t * |t| = t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

/-- Primal norm of `oracleAction p β y` equals `1 - exp (-oracleScalarRoot p β y) < 1` for
`y ≠ 0`. -/
theorem primalNorm_oracleAction {d : ℕ} {p β : ℝ} (hp : 2 ≤ p) (hβ : 0 < β)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    primalNorm p (oracleAction p β y) = 1 - Real.exp (-oracleScalarRoot p β y) ∧
      primalNorm p (oracleAction p β y) < 1 := by
  have hp0 : 0 < p := by linarith
  set χ := oracleScalarRoot p β y
  set ρ := 1 - Real.exp (-χ)
  have hχ_pos : 0 < χ := oracleScalarRoot_pos hp hβ hy
  have hρ_pos : 0 < ρ := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hχ_pos))
  have habs : ∀ i : Fin d,
      |(oracleAction p β y).ofLp i| = ρ * oracleCoordRoot p β χ |y.ofLp i| := fun i ↦ by
    rw [oracleAction_of_ne_zero p β hy i]
    rcases eq_or_ne (y.ofLp i) 0 with hi | hi
    · simp [hi, oracleCoordRoot_zero hp hβ hχ_pos]
    · have hsr : |Real.sign (y.ofLp i)| = 1 := by
        rcases lt_or_gt_of_ne hi with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
      rw [abs_mul, abs_mul, hsr, mul_one, abs_of_pos hρ_pos,
        abs_of_nonneg (oracleCoordRoot_nonneg p β χ _)]
  have hnorm : primalNorm p (oracleAction p β y) = ρ := by
    rw [primalNorm_apply, Convex.lpVecNorm_apply]
    have hsum : ∑ i : Fin d, |(oracleAction p β y).ofLp i| ^ p = ρ ^ p := by
      calc ∑ i : Fin d, |(oracleAction p β y).ofLp i| ^ p
          = ∑ i : Fin d, (ρ * oracleCoordRoot p β χ |y.ofLp i|) ^ p :=
            Finset.sum_congr rfl fun i _ ↦ by rw [habs i]
        _ = ∑ i : Fin d, ρ ^ p * oracleCoordRoot p β χ |y.ofLp i| ^ p :=
            Finset.sum_congr rfl fun i _ ↦
              Real.mul_rpow hρ_pos.le (oracleCoordRoot_nonneg p β χ _)
        _ = ρ ^ p * oracleScalarNormSum p β χ y := by
            rw [← Finset.mul_sum, oracleScalarNormSum_apply]
        _ = ρ ^ p := by rw [oracleScalarNormSum_oracleScalarRoot hp hβ hy, mul_one]
    rw [hsum, ← Real.rpow_mul hρ_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  exact ⟨hnorm, hnorm.symm ▸ sub_lt_self 1 (Real.exp_pos _)⟩

/-- Coordinate gradient formula `(∇‖oracleAction p β y‖_p)_i = sign(y_i) * a_i(χ)^{p-1}` for
`y ≠ 0` (`app:oracle-errors`). -/
theorem primalNormGrad_oracleAction {d : ℕ} {p β : ℝ} (hp : 2 ≤ p) (hβ : 0 < β)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) (i : Fin d) :
    (primalNormGrad p (oracleAction p β y)).ofLp i =
      Real.sign (y.ofLp i) * oracleCoordRoot p β (oracleScalarRoot p β y) |y.ofLp i| ^ (p - 1) := by
  set χ := oracleScalarRoot p β y
  set ρ := 1 - Real.exp (-χ)
  set a := oracleCoordRoot p β χ |y.ofLp i|
  have hχ_pos : 0 < χ := oracleScalarRoot_pos hp hβ hy
  have hρ_pos : 0 < ρ := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hχ_pos))
  have hnorm_eq : primalNorm p (oracleAction p β y) = ρ := (primalNorm_oracleAction hp hβ hy).1
  rw [primalNormGrad_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply, ← primalNorm_apply,
    hnorm_eq, Convex.lpPowerDeriv_eq_sign_mul, oracleAction_of_ne_zero p β hy i]
  rcases eq_or_ne (y.ofLp i) 0 with hi | hi
  · simp [hi, show p - 1 ≠ 0 by linarith]
  · have ha_pos : 0 < a := (oracleCoordRoot_pos_iff hp hβ hχ_pos (abs_nonneg _)).2 (abs_pos.2 hi)
    have hsign : Real.sign (ρ * Real.sign (y.ofLp i) * a) = Real.sign (y.ofLp i) := by
      rcases lt_or_gt_of_ne hi with h | h
      · have hs : Real.sign (y.ofLp i) = -1 := Real.sign_of_neg h
        have hneg : ρ * (-1) * a < 0 := by nlinarith
        rw [hs, Real.sign_of_neg hneg]
      · have hs : Real.sign (y.ofLp i) = 1 := Real.sign_of_pos h
        have hpos : 0 < ρ * 1 * a := by positivity
        rw [hs, Real.sign_of_pos hpos]
    have habs_x : |ρ * Real.sign (y.ofLp i) * a| = ρ * a := by
      have hsr : |Real.sign (y.ofLp i)| = 1 := by
        rcases lt_or_gt_of_ne hi with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
      rw [abs_mul, abs_mul, hsr, mul_one, abs_of_pos hρ_pos, abs_of_pos ha_pos]
    rw [hsign, habs_x, Real.mul_rpow hρ_pos.le ha_pos.le]
    have hden : ρ ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
    field_simp [hden]

/-- Appendix `app:oracle-errors` verification: `oracleAction p β y` equals
`gradient (potBQ p β β) y` everywhere, and for `y ≠ 0` satisfies
`primalNorm p (oracleAction p β y) = 1 - exp (-oracleScalarRoot p β y) < 1` and
`β • gradF2 p (oracleAction p β y) = y`. -/
theorem oracleAction_eq_gradient {d : ℕ} {p β : ℝ} (hp : 2 ≤ p) (hβ : 0 < β)
    (y : EuclideanSpace ℝ (Fin d)) :
    (y ≠ 0 →
      primalNorm p (oracleAction p β y) = 1 - Real.exp (-oracleScalarRoot p β y) ∧
        primalNorm p (oracleAction p β y) < 1 ∧
        β • gradF2 p (oracleAction p β y) = y ∧
        oracleAction p β y = gradient (potBQ p β β) y) ∧
      (y = 0 →
        gradient (potBQ (d := d) p β β) 0 = 0 ∧ oracleAction (d := d) p β 0 = 0) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  refine ⟨fun hy ↦ ?_, fun _ ↦ ⟨gradient_potBQ_zero hp1 hβ hβ.le, oracleAction_zero p β⟩⟩
  set x := oracleAction p β y
  set χ := oracleScalarRoot p β y
  set ρ := 1 - Real.exp (-χ)
  have hχ_pos : 0 < χ := oracleScalarRoot_pos hp hβ hy
  have hρ_pos : 0 < ρ := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hχ_pos))
  obtain ⟨hnorm_eq, hnorm_lt⟩ := primalNorm_oracleAction hp hβ hy
  have hlog : -Real.log (1 - primalNorm p x) = χ := by
    rw [hnorm_eq, show 1 - ρ = Real.exp (-χ) by dsimp [ρ]; ring, Real.log_exp, neg_neg]
  have hgrad_eq : β • gradF2 p x = y := by
    ext i
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, gradF2_apply, WithLp.ofLp_add,
      Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hlog,
      primalNormGrad_oracleAction hp hβ hy i, oracleAction_of_ne_zero p β hy i]
    have hcoord := oracleCoordFun_oracleCoordRoot hp hβ hχ_pos (abs_nonneg (y.ofLp i))
    rw [oracleCoordFun_apply] at hcoord
    calc β * (χ * (Real.sign (y.ofLp i) * oracleCoordRoot p β χ |y.ofLp i| ^ (p - 1)) +
            ρ * Real.sign (y.ofLp i) * oracleCoordRoot p β χ |y.ofLp i|)
        = Real.sign (y.ofLp i) *
            (β * (ρ * oracleCoordRoot p β χ |y.ofLp i| +
              χ * oracleCoordRoot p β χ |y.ofLp i| ^ (p - 1))) := by ring
      _ = Real.sign (y.ofLp i) * |y.ofLp i| := by rw [hcoord]
      _ = y.ofLp i := real_sign_mul_abs (y.ofLp i)
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h0 : primalNorm p x = 0 := by rw [hx0, primalNorm_zero hp0.ne']
    exact hρ_pos.ne' (by dsimp [ρ, χ]; exact hnorm_eq.symm.trans h0)
  have hw_eq : y - β • x = (β * χ) • primalNormGrad p x := by
    rw [← hgrad_eq, gradF2_apply, hlog, smul_add, smul_smul, add_sub_cancel_right]
  have hrad_eq : x = radialAction p β (y - β • x) := by
    have hbc_pos : 0 < β * χ := mul_pos hβ hχ_pos
    have hS_eq : supportFun p (y - β • x) = β * χ := by
      rw [hw_eq, supportFun_smul hp1, abs_of_pos hbc_pos,
        supportFun_primalNormGrad_eq_one hp1 hx_ne, mul_one]
    have hcoeff : 1 - Real.exp (-supportFun p (y - β • x) / β) = ρ := by
      rw [hS_eq, show -(β * χ) / β = -χ by field_simp [hβ.ne']]
    have hftl : ftlSelect p (y - β • x) = ρ⁻¹ • x := by
      rw [hw_eq, ftlSelect_smul_pos hp1 hbc_pos, ftlSelect_primalNormGrad hp1 hx_ne, hnorm_eq]
    rw [radialAction_apply, hcoeff, hftl, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
  exact ⟨hnorm_eq, hnorm_lt, hgrad_eq,
    (potBQ_effective_dual_point hp1 hβ hβ.le y).2.2.1 x hrad_eq⟩

/-- Unconditional identity `oracleAction p β y = gradient (potBQ p β β) y` for `2 ≤ p`,
`0 < β`. -/
theorem oracleAction_eq_gradient_potBQ {d : ℕ} {p β : ℝ} (hp : 2 ≤ p) (hβ : 0 < β)
    (y : EuclideanSpace ℝ (Fin d)) :
    oracleAction p β y = gradient (potBQ p β β) y := by
  by_cases hy : y = 0
  · subst hy
    have h0 := (oracleAction_eq_gradient hp hβ (0 : EuclideanSpace ℝ (Fin d))).2 rfl
    rw [h0.1, h0.2]
  · exact ((oracleAction_eq_gradient hp hβ y).1 hy).2.2.2

private lemma one_le_barKappa_of_two_le {p : ℝ} (hp : 2 ≤ p) : 1 ≤ barKappa p := by
  have hp_pos : 0 < p := by linarith
  have hsqrt_ge : 1 < Real.sqrt (p ^ 2 - 1) := by
    rw [Real.lt_sqrt zero_le_one]; nlinarith
  have htk : 1 ≤ tildeKappa p := by rw [tildeKappa_apply]; linarith
  have hη_pos : 0 < etaBar p := by
    rw [etaBar_apply]; exact div_pos (Real.log_pos (by linarith)) hp_pos
  have hlog_div := Real.log_le_sub_one_of_pos (div_pos hp_pos (Real.exp_pos 1))
  rw [Real.log_div hp_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog_div
  have hη_le : etaBar p ≤ (Real.exp 1)⁻¹ := by
    rw [etaBar_apply, div_le_iff₀ hp_pos, inv_mul_eq_div]; linarith
  have hexp2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hη_lt : etaBar p < 1 / 2 :=
    lt_of_le_of_lt hη_le ((inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).2 (by linarith))
  have hinv_gt : 2 < (etaBar p)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hη_pos]; linarith
  have hbd : 1 ≤ (1 / 2) * max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p)) := by
    have hmax : (2 : ℝ) ≤ max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p)) :=
      le_max_of_le_left hinv_gt.le
    linarith
  rw [barKappa_def]
  exact le_min htk hbd

/-- Before and after crossover characterization of `actionOf p u y` (`app:oracle-errors`):
before `dStar d p`, `beta2 d p u = 0` and `actionOf` is `radialAction`; at or after `dStar d p`,
`0 < beta2 d p u`, `beta1 d p u = beta2 d p u`, and `actionOf` is `oracleAction`. -/
theorem actionOf_before_after_crossover {d : ℕ} {p u : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (hu : 0 ≤ u) (y : EuclideanSpace ℝ (Fin d)) :
    (u < dStar d p →
      beta2 d p u = 0 ∧ actionOf p u y = radialAction p (beta1 d p u) y) ∧
      (dStar d p ≤ u →
        0 < beta2 d p u ∧ beta1 d p u = beta2 d p u ∧
          actionOf p u y = oracleAction p (beta2 d p u) y) := by
  have hp1 : 1 < p := by linarith
  have hε_pos : 0 < epsP p := by
    rw [epsP_apply]; exact lt_min zero_lt_one (one_div_pos.2 (Real.log_pos (by linarith)))
  have hm_ge1 : 1 ≤ mp p := by
    rw [mp_apply]
    exact Real.one_le_rpow (one_le_barKappa_of_two_le hp) (le_min zero_le_one (by linarith))
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1m2p : 0 ≤ 1 - 2 / p := by rw [sub_nonneg, div_le_one (by linarith)]; exact hp
  have hF2_pos : 0 < capF2 d p := by
    rw [capF2_apply]; linarith [Real.one_le_rpow hd1 h1m2p]
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · have hβ2 : beta2 d p u = 0 := by
      rw [beta2_apply, ite_eq_right_iff.2 fun h ↦ absurd h hlt.not_ge]
    have hβ1 : 0 < beta1 d p u := by
      rw [beta1_apply, ite_eq_left_iff.2 fun h ↦ absurd hlt h]
      exact mul_pos hε_pos (Real.rpow_pos_of_pos (by linarith) _)
    refine ⟨hβ2, ?_⟩
    rw [actionOf_apply, hβ2, potBQ_zero_right hp1 hβ1, gradient_radialPot hp1 hβ1]
  · have hβ2_pos : 0 < beta2 d p u := by
      rw [beta2_apply, ite_eq_left_iff.2 fun h ↦ absurd hge h]
      exact Real.sqrt_pos.2 (div_pos (mul_pos (by linarith) (by linarith)) hF2_pos)
    have hβ1_eq : beta1 d p u = beta2 d p u := by
      rw [beta1_apply, ite_eq_right_iff.2 fun h ↦ absurd h hge.not_gt]
    refine ⟨hβ2_pos, hβ1_eq, ?_⟩
    rw [actionOf_apply, hβ1_eq, oracleAction_eq_gradient_potBQ hp hβ2_pos y]

end VerificationAndCrossover

end Papers.arxiv_2610_36097
