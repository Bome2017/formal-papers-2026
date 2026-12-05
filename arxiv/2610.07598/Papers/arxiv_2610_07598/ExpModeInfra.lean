module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.ModeEnergyCoercivity

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exponentially Weighted Mode Series, Dissipation Coercivity, and `\eqref{4.45}` / `\eqref{4.64}`

Dissipation lower bounds (`modeOmegaDissipation`, `modeThetaDissipation`), `pSeriesConst`,
`ExpModeBound`, `ExpL1Bound`, exponential summation stability/coercivity (`\eqref{4.45}`,
`\eqref{4.64}`), and discrete Hölder/Sobolev `ℓ¹` series infrastructure for Nangao Zhang,
*Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Section 2 (`\eqref{2.8}`–`\eqref{2.13}`) and Section 4
(`\eqref{4.45}`, `\eqref{4.64}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Filter Complex

/-! ### 1. Pointwise Dissipation Lower Bounds and Comparison -/

private theorem modeOmegaDissipation_pieces_nn {D : VerticalDomain} {ν : ℝ} {k : ℤ}
    (hν : 0 ≤ ν) (ωk φk : ℝ → ℂ) :
    0 ≤ ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D ωk ∧
      0 ≤ ν * modeGradSq D k ωk ∧
      0 ≤ ν ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun ωk) ∧
      0 ≤ |(k : ℝ)| * yNormSq D (fun y : ℝ ↦ (y : ℂ) * ωk y) ∧
      0 ≤ |(k : ℝ)| * modeGradSq D k φk ∧
      0 ≤ ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k ωk :=
  ⟨mul_nonneg (by positivity) (yNormSq_nonneg D ωk), mul_nonneg hν (modeGradSq_nonneg D k ωk),
    mul_nonneg (by positivity) (modeGradSq_nonneg D k (dyFun ωk)),
    mul_nonneg (abs_nonneg (k : ℝ)) (yNormSq_nonneg D _),
    mul_nonneg (abs_nonneg (k : ℝ)) (modeGradSq_nonneg D k φk),
    mul_nonneg (by positivity) (weightedModeGradSq_nonneg D k ωk)⟩

theorem modeOmegaDissipation_lower_yNormSq {D : VerticalDomain} {ν : ℝ} {k : ℤ}
    (hν : 0 ≤ ν) (ωk φk : ℝ → ℂ) :
    ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D ωk ≤
      modeOmegaDissipation D ν k ωk φk := by
  obtain ⟨_, p2, p3, p4, p5, p6⟩ := modeOmegaDissipation_pieces_nn (D := D) hν ωk φk
  rw [modeOmegaDissipation_def]
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl p2) p3) p4) p5) p6

theorem modeOmegaDissipation_lower_y_mul {D : VerticalDomain} {ν : ℝ} {k : ℤ}
    (hν : 0 ≤ ν) (ωk φk : ℝ → ℂ) :
    |(k : ℝ)| * yNormSq D (fun y : ℝ ↦ (y : ℂ) * ωk y) ≤
      modeOmegaDissipation D ν k ωk φk := by
  obtain ⟨p1, p2, p3, _, p5, p6⟩ := modeOmegaDissipation_pieces_nn (D := D) hν ωk φk
  rw [modeOmegaDissipation_def]
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_nonneg_of_le (add_nonneg (add_nonneg p1 p2) p3) le_rfl) p5) p6

theorem modeOmegaDissipation_lower_phi {D : VerticalDomain} {ν : ℝ} {k : ℤ}
    (hν : 0 ≤ ν) (ωk φk : ℝ → ℂ) :
    |(k : ℝ)| * modeGradSq D k φk ≤ modeOmegaDissipation D ν k ωk φk := by
  obtain ⟨p1, p2, p3, p4, _, p6⟩ := modeOmegaDissipation_pieces_nn (D := D) hν ωk φk
  rw [modeOmegaDissipation_def]
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_of_le (add_nonneg (add_nonneg (add_nonneg p1 p2) p3) p4) le_rfl) p6

theorem modeOmegaDissipation_lower_weighted {D : VerticalDomain} {ν : ℝ} {k : ℤ}
    (hν : 0 ≤ ν) (ωk φk : ℝ → ℂ) :
    ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
        yNormSq D (fun y : ℝ ↦ (y : ℂ) * dyFun ωk y) ≤
      modeOmegaDissipation D ν k ωk φk := by
  obtain ⟨p1, p2, p3, p4, p5, _⟩ := modeOmegaDissipation_pieces_nn (D := D) hν ωk φk
  have p6b : 0 ≤ ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      ((k : ℝ) ^ 2 * yNormSq D (fun y : ℝ ↦ (y : ℂ) * ωk y)) :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg (k : ℝ)) (yNormSq_nonneg D _))
  rw [modeOmegaDissipation_def, weightedModeGradSq_def, mul_add]
  exact le_add_of_nonneg_of_le (add_nonneg (add_nonneg (add_nonneg (add_nonneg p1 p2) p3) p4) p5)
    (le_add_of_le_of_nonneg le_rfl p6b)

theorem modeThetaDissipation_lower_weighted {D : VerticalDomain} {μ : ℝ} {k : ℤ}
    (hμ : 0 ≤ μ) (θk : ℝ → ℂ) :
    μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
        yNormSq D (fun y : ℝ ↦ (y : ℂ) * dyFun θk y) ≤
      modeThetaDissipation D μ k θk := by
  obtain ⟨p1, p2, p3, p4, _, _⟩ := modeOmegaDissipation_pieces_nn (D := D) hμ θk θk
  have p6b : 0 ≤ μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      ((k : ℝ) ^ 2 * yNormSq D (fun y : ℝ ↦ (y : ℂ) * θk y)) :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg (k : ℝ)) (yNormSq_nonneg D _))
  rw [modeThetaDissipation_def, weightedModeGradSq_def, mul_add]
  exact le_add_of_nonneg_of_le (add_nonneg (add_nonneg (add_nonneg p1 p2) p3) p4)
    (le_add_of_le_of_nonneg le_rfl p6b)

theorem modeThetaDissipation_le_modeOmegaDissipation {D : VerticalDomain} {ν : ℝ}
    (k : ℤ) (ω φ : ℝ → ℂ) : modeThetaDissipation D ν k ω ≤ modeOmegaDissipation D ν k ω φ := by
  rw [modeThetaDissipation_def, modeOmegaDissipation_def]
  have hnn : 0 ≤ |(k : ℝ)| * modeGradSq D k φ :=
    mul_nonneg (abs_nonneg (k : ℝ)) (modeGradSq_nonneg D k φ)
  exact add_le_add (le_add_of_le_of_nonneg le_rfl hnn) le_rfl

/-! ### 2. `p`-Series Constant, `ExpModeBound` / `ExpL1Bound`, `\eqref{4.45}`, and `\eqref{4.64}` -/

/-- `p`-series constant `√(∑'_{k ≠ 0} |k|^{-2m})` for `m > 1 / 2`, depending only on `m`. -/
noncomputable def pSeriesConst (m : ℝ) : ℝ :=
  Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (-2 * m))

theorem pSeriesConst_def (m : ℝ) :
    pSeriesConst m = Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (-2 * m)) := by rfl

theorem pSeriesConst_nonneg (m : ℝ) : 0 ≤ pSeriesConst m := Real.sqrt_nonneg _

theorem pSeriesConst_pos {m : ℝ} (hm : 1 / 2 < m) : 0 < pSeriesConst m := by
  rw [pSeriesConst_def, Real.sqrt_pos]
  exact (summable_abs_int_rpow hm).tsum_pos (fun _ ↦ by positivity) ⟨1, one_ne_zero⟩ (by simp)

/-- Exponentially weighted `|k|^p`-summation bound `exp(2 δ₀ κ^{1/2} t) ∑' |k|^p u_k ≤ B`. -/
abbrev ExpModeBound (ν μ p δ₀ t : ℝ) (u : ℤ → ℝ) (B : ℝ) : Prop :=
  Summable (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ p * u k.1) ∧
    Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
      ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ p * u k.1 ≤ B

/-- Exponentially weighted `ℓ¹` summation bound `exp(δ₀ κ^{1/2} t) ∑' u_k ≤ B`. -/
abbrev ExpL1Bound (ν μ δ₀ t : ℝ) (u : ℤ → ℝ) (B : ℝ) : Prop :=
  Summable (fun k : {k : ℤ // k ≠ 0} ↦ u k.1) ∧
    Real.exp (δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
      ∑' k : {k : ℤ // k ≠ 0}, u k.1 ≤ B

theorem expModeBound_comm {ν μ p δ₀ t : ℝ} {u : ℤ → ℝ} {B : ℝ}
    (h : ExpModeBound ν μ p δ₀ t u B) : ExpModeBound μ ν p δ₀ t u B := by
  simpa [ExpModeBound, kappaMin_apply, min_comm] using h

theorem expL1Bound_comm {ν μ δ₀ t : ℝ} {u : ℤ → ℝ} {B : ℝ}
    (h : ExpL1Bound ν μ δ₀ t u B) : ExpL1Bound μ ν δ₀ t u B := by
  simpa [ExpL1Bound, kappaMin_apply, min_comm] using h

theorem exp_weight_ge_one {ν μ δ₀ t : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ₀) (ht : 0 ≤ t) :
    1 ≤ Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) := by
  refine Real.one_le_exp ?_
  have hκ : 0 ≤ kappaMin ν μ := by rw [kappaMin_apply]; exact le_min hν hμ
  exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hδ) (Real.rpow_nonneg hκ _)) ht

private theorem abs_rpow_add (m α : ℝ) {k : ℤ} (hk : k ≠ 0) :
    |(k : ℝ)| ^ (2 * m + α) = |(k : ℝ)| ^ (2 * m) * |(k : ℝ)| ^ α :=
  Real.rpow_add (abs_pos.mpr (Int.cast_ne_zero.mpr hk)) _ _

theorem exp_tsum_le_of_pointwise {ν μ m δ₀ t c : ℝ} {f g : ℤ → ℝ}
    (hf : ∀ k : {k : ℤ // k ≠ 0}, 0 ≤ f k.1 ∧ f k.1 ≤ c * g k.1)
    (hg_sum : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * g k.1) :
    ExpModeBound ν μ (2 * m) δ₀ t f
      (c * (Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * g k.1)) := by
  have hle : ∀ k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * f k.1 ≤ c * (|(k.1 : ℝ)| ^ (2 * m) * g k.1) := fun k ↦
    (mul_le_mul_of_nonneg_left (hf k).2 (by positivity : 0 ≤ |(k.1 : ℝ)| ^ (2 * m))).trans_eq
      (by ring)
  have hf_sum : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * f k.1 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (hf k).1) hle (hg_sum.mul_left c)
  have hts : ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * f k.1 ≤
      c * ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * g k.1 := by
    simpa [tsum_mul_left] using hf_sum.tsum_mono (hg_sum.mul_left c) hle
  have hexp : 0 ≤ Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) := (Real.exp_pos _).le
  exact ⟨hf_sum, (mul_le_mul_of_nonneg_left hts hexp).trans_eq (by ring)⟩

theorem exp_tsum_l1_of_bound {ν μ m δ₀ t B : ℝ} (hm : 1 / 2 < m) {a : ℤ → ℝ}
    (ha : ∀ k : ℤ, 0 ≤ a k) (h : ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ a k ^ 2) B) :
    ExpL1Bound ν μ δ₀ t a (pSeriesConst m * Real.sqrt B) := by
  have hsob := tsum_l1_le_pSeries_mul_sobolev hm ha h.1
  set E := δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t
  have h2E : ((2 : ℕ) : ℝ) * E = 2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t := by
    dsimp [E]; norm_num; ring
  have hexp : Real.exp E *
      Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * a k.1 ^ 2) ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq (Real.exp_pos E).le, ← Real.sqrt_mul (sq_nonneg _), ← Real.exp_nat_mul, h2E]
    exact Real.sqrt_le_sqrt h.2
  refine ⟨hsob.1, (mul_le_mul_of_nonneg_left hsob.2 (Real.exp_pos E).le).trans ?_⟩
  rw [pSeriesConst_def]
  calc Real.exp E * (Real.sqrt _ * Real.sqrt _)
      = pSeriesConst m * (Real.exp E * Real.sqrt _) := by rw [pSeriesConst_def]; ring
    _ ≤ pSeriesConst m * Real.sqrt B := mul_le_mul_of_nonneg_left hexp (pSeriesConst_nonneg m)

theorem exp_tsum_l1_le_of_pointwise {ν μ m δ₀ t C : ℝ} (hm : 1 / 2 < m) (hC : 0 ≤ C)
    {a g : ℤ → ℝ} (ha : ∀ k : ℤ, 0 ≤ a k)
    (hle : ∀ k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * a k.1 ^ 2 ≤ C * (|(k.1 : ℝ)| ^ (2 * m) * g k.1))
    (hg_sum : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * g k.1) :
    ExpL1Bound ν μ δ₀ t a (pSeriesConst m * Real.sqrt C *
      Real.sqrt (Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * g k.1)) := by
  have ha2 : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * a k.1 ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle (hg_sum.mul_left C)
  have hts : ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * a k.1 ^ 2 ≤
      C * ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * g k.1 := by
    simpa [tsum_mul_left] using ha2.tsum_mono (hg_sum.mul_left C) hle
  have hB : ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ a k ^ 2)
      (C * (Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * g k.1)) :=
    ⟨ha2, (mul_le_mul_of_nonneg_left hts (Real.exp_pos _).le).trans_eq (by ring)⟩
  have hres := exp_tsum_l1_of_bound hm ha hB
  exact ⟨hres.1, hres.2.trans_eq (by rw [Real.sqrt_mul hC]; ring)⟩

theorem summable_modeThetaEnergy_of_modeDissipation {D : VerticalDomain} {ν μ m : ℝ}
    {θk : ℤ → ℝ → ℂ} (hν : 0 < ν) (hμ : 0 < μ)
    (hreg : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (θk k))
    (hsum : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (θk k.1)) :
    Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (θk k.1) := by
  have hκ : 0 < (kappaMin ν μ) ^ (1 / 2 : ℝ) := by
    rw [kappaMin_apply]; exact Real.rpow_pos_of_pos (lt_min hν hμ) _
  exact (exp_tsum_le_of_pointwise (ν := ν) (μ := μ) (m := m) (δ₀ := 0) (t := 0)
    (c := (1 / 2 : ℝ) * ((kappaMin ν μ) ^ (1 / 2 : ℝ))⁻¹)
    (f := fun k ↦ modeThetaEnergy D μ k (θk k)) (g := fun k ↦ modeThetaDissipation D μ k (θk k))
    (fun k ↦ ⟨modeThetaEnergy_nonneg hμ k.2 (hreg k.1 k.2).memLp_y_g (hreg k.1 k.2).memLp_dy, by
      have hm := mul_le_mul_of_nonneg_left (kappaMin_sqrt_mul_modeThetaEnergy_le hν hμ k.2
        (hreg k.1 k.2).memLp_y_g (hreg k.1 k.2).memLp_dy) (inv_nonneg.mpr hκ.le)
      rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at hm
      exact hm.trans_eq (by ring)⟩) hsum).1

theorem summable_modeOmegaEnergy_of_modeDissipation {D : VerticalDomain} {ν μ m : ℝ}
    {ωk φk : ℤ → ℝ → ℂ} (hν : 0 < ν) (hμ : 0 < μ)
    (hreg : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (ωk k))
    (hsum : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) :
    Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1) := by
  have hκ : 0 < (kappaMin ν μ) ^ (1 / 2 : ℝ) := by
    rw [kappaMin_apply]; exact Real.rpow_pos_of_pos (lt_min hν hμ) _
  exact (exp_tsum_le_of_pointwise (ν := ν) (μ := μ) (m := m) (δ₀ := 0) (t := 0)
    (c := 100 * ((kappaMin ν μ) ^ (1 / 2 : ℝ))⁻¹)
    (f := fun k ↦ modeOmegaEnergy D ν k (ωk k) (φk k))
    (g := fun k ↦ modeOmegaDissipation D ν k (ωk k) (φk k))
    (fun k ↦ ⟨modeOmegaEnergy_nonneg hν k.2 (hreg k.1 k.2).memLp_y_g (hreg k.1 k.2).memLp_dy, by
      have hm := mul_le_mul_of_nonneg_left (kappaMin_sqrt_mul_modeOmegaEnergy_le (φ := φk k.1) hν
        hμ k.2 (hreg k.1 k.2).memLp_y_g (hreg k.1 k.2).memLp_dy) (inv_nonneg.mpr hκ.le)
      rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at hm
      exact hm.trans_eq (by ring)⟩) hsum).1

theorem summable_modeOmegaEnergy_of_dissipation {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity)
      (modeOmegaEnergy_nonneg hν k.2 (hsol.decay_ω t ht k.1 k.2).memLp_y_g
        (hsol.decay_ω t ht k.1 k.2).memLp_dy)) (fun k ↦ ?_)
    ((hsol.summable_modeOmegaDissipation t ht).mul_left (ν ^ (-(1 / 2 : ℝ)) * 200))
  have hle := modeOmegaEnergy_le_mul_modeOmegaDissipation hν k.2 (hsol.decay_ω t ht k.1 k.2)
    (φk := xMode (φ t) k.1)
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

theorem summable_modeThetaEnergy_of_dissipation {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (xMode (θ t) k.1) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity)
      (modeThetaEnergy_nonneg hμ k.2 (hsol.decay_θ t ht k.1 k.2).memLp_y_g
        (hsol.decay_θ t ht k.1 k.2).memLp_dy)) (fun k ↦ ?_)
    ((hsol.summable_modeThetaDissipation t ht).mul_left (μ ^ (-(1 / 2 : ℝ))))
  have hle := modeThetaEnergy_le_mul_modeThetaDissipation hμ k.2 (hsol.decay_θ t ht k.1 k.2)
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

theorem nonzeroThetaDissipation_nonneg {D : VerticalDomain} {ν μ m δ₀ t : ℝ} (hμ : 0 ≤ μ)
    (θk : ℤ → ℝ → ℂ) : 0 ≤ nonzeroThetaDissipation D ν μ m δ₀ t θk := by
  rw [nonzeroThetaDissipation_def]; exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k ↦
    mul_nonneg (by positivity) (modeThetaDissipation_nonneg hμ k.1 (θk k.1)))

theorem nonzeroOmegaDissipation_nonneg {D : VerticalDomain} {ν μ m δ₀ t : ℝ} (hν : 0 ≤ ν)
    (ωk φk : ℤ → ℝ → ℂ) : 0 ≤ nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk := by
  rw [nonzeroOmegaDissipation_def]; exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k ↦
    mul_nonneg (by positivity) (modeOmegaDissipation_nonneg hν k.1 (ωk k.1) (φk k.1)))

theorem nonzeroThetaEnergy_nonneg {D : VerticalDomain} {ν μ m δ₀ t : ℝ} (hμ : 0 < μ)
    {θk : ℤ → ℝ → ℂ} (hreg : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (θk k)) :
    0 ≤ nonzeroThetaEnergy D ν μ m δ₀ t θk := by
  rw [nonzeroThetaEnergy_def]; exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k ↦
    mul_nonneg (by positivity)
      (modeThetaEnergy_nonneg hμ k.2 (hreg k.1 k.2).memLp_y_g (hreg k.1 k.2).memLp_dy))

theorem nonzeroOmegaEnergy_nonneg {D : VerticalDomain} {ν μ m δ₀ t : ℝ} (hν : 0 < ν)
    {ωk φk : ℤ → ℝ → ℂ} (hreg : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (ωk k)) :
    0 ≤ nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk := by
  rw [nonzeroOmegaEnergy_def]; exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k ↦
    mul_nonneg (by positivity)
      (modeOmegaEnergy_nonneg hν k.2 (hreg k.1 k.2).memLp_y_g (hreg k.1 k.2).memLp_dy))

theorem nonzeroThetaDissipation_swap_le_nonzeroOmegaDissipation {D : VerticalDomain}
    {ν μ m δ₀ t : ℝ} (hν : 0 ≤ ν) {ωk φk : ℤ → ℝ → ℂ}
    (hsum : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦
        |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D ν k.1 (ωk k.1)) ∧
      nonzeroThetaDissipation D μ ν m δ₀ t ωk ≤
        nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk := by
  have hres := exp_tsum_le_of_pointwise (ν := ν) (μ := μ) (m := m) (δ₀ := δ₀) (t := t) (c := 1)
    (f := fun k ↦ modeThetaDissipation D ν k (ωk k))
    (g := fun k ↦ modeOmegaDissipation D ν k (ωk k) (φk k)) (fun k ↦
      ⟨modeThetaDissipation_nonneg hν k.1 (ωk k.1),
        (modeThetaDissipation_le_modeOmegaDissipation k.1 (ωk k.1) (φk k.1)).trans_eq
          (one_mul _).symm⟩) hsum
  refine ⟨hres.1, ?_⟩
  rw [nonzeroThetaDissipation_def, nonzeroOmegaDissipation_def, kappaMin_apply, kappaMin_apply,
    min_comm μ ν]
  simpa [kappaMin_apply] using hres.2

private theorem two_mul_delta_kappa_le {ν μ δ₀ c K E D : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    (hδ : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ)) (hE0 : 0 ≤ E) (hD0 : 0 ≤ D)
    (hK : (2 : ℝ) ^ (-15 : ℤ) * c ≤ K) (hκE : (kappaMin ν μ) ^ (1 / 2 : ℝ) * E ≤ c * D) :
    2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * E ≤ K * D := by
  have hκ : 0 ≤ (kappaMin ν μ) ^ (1 / 2 : ℝ) := by
    rw [kappaMin_apply]; exact Real.rpow_nonneg (le_min hν.le hμ.le) _
  have h2δ : 2 * δ₀ ≤ 2 * (2 : ℝ) ^ (-16 : ℤ) := mul_le_mul_of_nonneg_left hδ zero_le_two
  have h2K : 2 * (2 : ℝ) ^ (-16 : ℤ) * c ≤ K := by
    have : 2 * (2 : ℝ) ^ (-16 : ℤ) = (2 : ℝ) ^ (-15 : ℤ) := by norm_num
    rwa [this]
  calc 2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * E
      = (2 * δ₀) * ((kappaMin ν μ) ^ (1 / 2 : ℝ) * E) := by ring
    _ ≤ (2 * (2 : ℝ) ^ (-16 : ℤ)) * (c * D) :=
        (mul_le_mul_of_nonneg_right h2δ (mul_nonneg hκ hE0)).trans
          (mul_le_mul_of_nonneg_left hκE (by positivity))
    _ = (2 * (2 : ℝ) ^ (-16 : ℤ) * c) * D := by ring
    _ ≤ K * D := mul_le_mul_of_nonneg_right h2K hD0

/-- `\eqref{4.45}`: `2 δ₀ κ^{1/2} ℰ_{θ,≠} ≤ 2^{-14} 𝒟_{θ,≠}` when `δ₀ ≤ 2^{-16}`. -/
theorem two_mul_delta_kappa_mul_nonzeroThetaEnergy_le {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hδ : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ))
    {θk : ℤ → ℝ → ℂ} (hreg : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (θk k))
    (hsum : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (θk k.1)) :
    2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * nonzeroThetaEnergy D ν μ m δ₀ t θk ≤
      (2 : ℝ) ^ (-14 : ℤ) * nonzeroThetaDissipation D ν μ m δ₀ t θk := by
  have hκ0 : 0 ≤ (kappaMin ν μ) ^ (1 / 2 : ℝ) := by
    rw [kappaMin_apply]; exact Real.rpow_nonneg (le_min hν.le hμ.le) _
  have hts := (exp_tsum_le_of_pointwise (ν := ν) (μ := μ) (m := m) (δ₀ := δ₀) (t := t)
    (c := (1 / 2 : ℝ))
    (f := fun k ↦ (kappaMin ν μ) ^ (1 / 2 : ℝ) * modeThetaEnergy D μ k (θk k))
    (g := fun k ↦ modeThetaDissipation D μ k (θk k)) (fun k ↦
      ⟨mul_nonneg hκ0 (modeThetaEnergy_nonneg hμ k.2 (hreg k.1 k.2).memLp_y_g
          (hreg k.1 k.2).memLp_dy),
        kappaMin_sqrt_mul_modeThetaEnergy_le hν hμ k.2 (hreg k.1 k.2).memLp_y_g
          (hreg k.1 k.2).memLp_dy⟩) hsum).2
  have hpull : (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
      ((kappaMin ν μ) ^ (1 / 2 : ℝ) * modeThetaEnergy D μ k.1 (θk k.1))) =
      (kappaMin ν μ) ^ (1 / 2 : ℝ) * ∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (θk k.1) := by
    rw [← tsum_mul_left]; congr 1; ext k; ring
  refine two_mul_delta_kappa_le (c := (1 / 2 : ℝ)) hν hμ hδ (nonzeroThetaEnergy_nonneg hμ hreg)
    (nonzeroThetaDissipation_nonneg hμ.le θk) (by norm_num) ?_
  rw [nonzeroThetaEnergy_def, nonzeroThetaDissipation_def]; rw [hpull] at hts
  exact hts.trans_eq' (by ring)

/-- `\eqref{4.64}`: `2 δ₀ κ^{1/2} ℰ_{ω,≠} ≤ (1 / 16) 𝒟_{ω,≠}` when `δ₀ ≤ 2^{-16}`. -/
theorem two_mul_delta_kappa_mul_nonzeroOmegaEnergy_le {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hδ : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ))
    {ωk φk : ℤ → ℝ → ℂ} (hreg : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (ωk k))
    (hsum : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) :
    2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk ≤
      (1 / 16 : ℝ) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk := by
  have hκ0 : 0 ≤ (kappaMin ν μ) ^ (1 / 2 : ℝ) := by
    rw [kappaMin_apply]; exact Real.rpow_nonneg (le_min hν.le hμ.le) _
  have hts := (exp_tsum_le_of_pointwise (ν := ν) (μ := μ) (m := m) (δ₀ := δ₀) (t := t) (c := 100)
    (f := fun k ↦ (kappaMin ν μ) ^ (1 / 2 : ℝ) * modeOmegaEnergy D ν k (ωk k) (φk k))
    (g := fun k ↦ modeOmegaDissipation D ν k (ωk k) (φk k)) (fun k ↦
      ⟨mul_nonneg hκ0 (modeOmegaEnergy_nonneg hν k.2 (hreg k.1 k.2).memLp_y_g
          (hreg k.1 k.2).memLp_dy),
        kappaMin_sqrt_mul_modeOmegaEnergy_le (φ := φk k.1) hν hμ k.2 (hreg k.1 k.2).memLp_y_g
          (hreg k.1 k.2).memLp_dy⟩) hsum).2
  have hpull : (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
      ((kappaMin ν μ) ^ (1 / 2 : ℝ) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1))) =
      (kappaMin ν μ) ^ (1 / 2 : ℝ) * ∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1) := by
    rw [← tsum_mul_left]; congr 1; ext k; ring
  refine two_mul_delta_kappa_le (c := 100) hν hμ hδ (nonzeroOmegaEnergy_nonneg hν hreg)
    (nonzeroOmegaDissipation_nonneg hν.le ωk φk) (by norm_num) ?_
  rw [nonzeroOmegaEnergy_def, nonzeroOmegaDissipation_def]; rw [hpull] at hts
  exact hts.trans_eq' (by ring)

theorem exp_tsum_rpow_le_of_pointwise {ν μ m α δ₀ t c : ℝ} {f g : ℤ → ℝ}
    (hf : ∀ k : {k : ℤ // k ≠ 0}, 0 ≤ f k.1 ∧ |(k.1 : ℝ)| ^ α * f k.1 ≤ c * g k.1)
    (hg_sum : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * g k.1) :
    ExpModeBound ν μ (2 * m + α) δ₀ t f
      (c * (Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * g k.1)) := by
  have h := exp_tsum_le_of_pointwise (ν := ν) (μ := μ) (m := m) (δ₀ := δ₀) (t := t) (c := c)
    (f := fun k ↦ |(k : ℝ)| ^ α * f k) (g := g)
    (fun k ↦ ⟨mul_nonneg (by positivity) (hf k).1, (hf k).2⟩) hg_sum
  dsimp only [ExpModeBound] at h ⊢
  rwa [show (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * (|(k.1 : ℝ)| ^ α * f k.1)) =
    fun k ↦ |(k.1 : ℝ)| ^ (2 * m + α) * f k.1 from
      funext fun k ↦ by rw [← mul_assoc, ← abs_rpow_add m α k.2] ] at h

theorem exp_tsum_holder_one_third {ν μ m α β δ₀ t c₁ c₂ D : ℝ}
    {f : ℤ → ℝ} (hf : ∀ k : {k : ℤ // k ≠ 0}, 0 ≤ f k.1)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hD : 0 ≤ D)
    (h1 : ExpModeBound ν μ (2 * m + α) δ₀ t f (c₁ * D))
    (h2 : ExpModeBound ν μ (2 * m + β) δ₀ t f (c₂ * D)) :
    ExpModeBound ν μ (2 * m + (α / 3 + 2 * β / 3)) δ₀ t f
      (c₁ ^ (1 / 3 : ℝ) * c₂ ^ (2 / 3 : ℝ) * D) := by
  let u : {k : ℤ // k ≠ 0} → ℝ := fun k ↦ |(k.1 : ℝ)| ^ (2 * m + α) * f k.1
  let v : {k : ℤ // k ≠ 0} → ℝ := fun k ↦ |(k.1 : ℝ)| ^ (2 * m + β) * f k.1
  have hu : ∀ k, 0 ≤ u k := fun k ↦ mul_nonneg (by positivity) (hf k)
  have hv : ∀ k, 0 ≤ v k := fun k ↦ mul_nonneg (by positivity) (hf k)
  have hh := tsum_holder_one_third hu hv h1.1 h2.1
  have heq : (fun k : {k : ℤ // k ≠ 0} ↦ u k ^ (1 / 3 : ℝ) * v k ^ (2 / 3 : ℝ)) =
      fun k ↦ |(k.1 : ℝ)| ^ (2 * m + (α / 3 + 2 * β / 3)) * f k.1 := by
    ext k; have hk_pos : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
    have hf_nn := hf k; dsimp [u, v]
    rw [Real.mul_rpow (by positivity) hf_nn, Real.mul_rpow (by positivity) hf_nn,
      ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hk_pos.le, mul_mul_mul_comm,
      ← Real.rpow_add hk_pos, ← Real.rpow_add' hf_nn (by norm_num),
      show (1 / 3 + 2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]; congr 2; ring
  rw [heq] at hh; set E := Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t)
  have hE_nn : 0 ≤ E := (Real.exp_pos _).le
  have hr1 : E ^ (1 / 3 : ℝ) * E ^ (2 / 3 : ℝ) = E := by
    rw [← Real.rpow_add (Real.exp_pos _), show (1 / 3 + 2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
  refine ⟨hh.1, ?_⟩
  have hv_nn : 0 ≤ ∑' k, v k := tsum_nonneg hv
  calc E * ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m + (α / 3 + 2 * β / 3)) * f k.1
      ≤ E * ((∑' k, u k) ^ (1 / 3 : ℝ) * (∑' k, v k) ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hh.2 hE_nn
    _ = (E * ∑' k, u k) ^ (1 / 3 : ℝ) * (E * ∑' k, v k) ^ (2 / 3 : ℝ) := by
        conv_lhs => rw [← hr1, mul_mul_mul_comm, ← Real.mul_rpow hE_nn (tsum_nonneg hu),
          ← Real.mul_rpow hE_nn hv_nn]
    _ ≤ (c₁ * D) ^ (1 / 3 : ℝ) * (c₂ * D) ^ (2 / 3 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow (mul_nonneg hE_nn (tsum_nonneg hu)) h1.2 (by norm_num))
          (Real.rpow_le_rpow (mul_nonneg hE_nn hv_nn) h2.2 (by norm_num))
          (by positivity) (by positivity)
    _ = c₁ ^ (1 / 3 : ℝ) * c₂ ^ (2 / 3 : ℝ) * D := by
        rw [Real.mul_rpow hc₁ hD, Real.mul_rpow hc₂ hD, mul_mul_mul_comm,
          ← Real.rpow_add' hD (by norm_num), show (1 / 3 + 2 / 3 : ℝ) = 1 by norm_num,
          Real.rpow_one]

end Papers.arxiv_2610_07598
