/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Abdilaziz Zoir Ugli
   Komilov, "Homogenization in fractional phase transitions at the critical scale",
   arXiv:2606.08134, https://arxiv.org/abs/2606.08134v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08134.Compactness
public import Papers.arxiv_2606_08134.HarmonicSum

/-!
# Small-Scale Lower Bounds and Mesh Asymptotics for Critical Phase Transitions

Power-scale and periodic-mesh logarithmic asymptotics together with the Step 1 small-scale
diagonal-minimum lower bound on transition subintervals for critical-scale $H^{1/2}$
phase-transition functionals with periodic coefficients (`arXiv:2606.08134`, Section 4.1).

## Main declarations

* `Papers.arxiv_2606_08134.periodicMeshCount`, `Papers.arxiv_2606_08134.periodicMesh`:
  integer period multiplicity `⌊ε ^ θ'' / δ⌋₊` and periodic mesoscopic scale `h'' = N_per · δ`.
* `Papers.arxiv_2606_08134.tendsto_log_rpow_div_log`,
  `Papers.arxiv_2606_08134.tendsto_rpow_nhdsGT_zero`,
  `Papers.arxiv_2606_08134.tendsto_rpow_div_oscillation_zero`,
  `Papers.arxiv_2606_08134.tendsto_oscillation_div_rpow_zero`,
  `Papers.arxiv_2606_08134.tendsto_periodicMeshCount_atTop`,
  `Papers.arxiv_2606_08134.tendsto_log_periodicMesh_div_log`,
  `Papers.arxiv_2606_08134.tendsto_periodicMesh_nhdsGT_zero`,
  `Papers.arxiv_2606_08134.eventually_two_mul_rpow_lt_periodicMesh`: logarithmic and ratio
  asymptotics for power scales `ε ^ θ'` and periodic meshes `h''`.
* `Papers.arxiv_2606_08134.step1_small_scale_lower_bound`: small-scale diagonal minimum lower
  bound `8 (1 - τ)² (1 - θ') a_min` on transition subintervals `I_1^ε` (`\eqref{first-lb}`).

## Source correspondence

* `2026BK.tex`:
  * Section 4.1, Step 1 (`\eqref{first-lb}`, lines 572–701): `step1_small_scale_lower_bound`.
  * Section 4.1, Step 2 (mesh parameters `h''`, lines 704–724): `periodicMeshCount`,
    `periodicMesh`, `tendsto_periodicMeshCount_atTop`, `tendsto_log_periodicMesh_div_log`,
    `tendsto_periodicMesh_nhdsGT_zero`, `eventually_two_mul_rpow_lt_periodicMesh`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08134

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

/-- If `(η : EReal) ≤ L` for every real `η < c`, then `(c : EReal) ≤ L`. -/
theorem ereal_le_of_forall_lt {L : EReal} {c : ℝ} (h : ∀ η < c, (η : EReal) ≤ L) :
    (c : EReal) ≤ L := by
  induction L using EReal.rec with
  | bot => exact absurd (h (c - 1) (by linarith)) (not_le.mpr (EReal.bot_lt_coe _))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have hm := EReal.coe_le_coe_iff.mp (h ((r + c) / 2) (by linarith))
    linarith
  | top => exact le_top

/-- If `(η : EReal) ≤ F i` eventually along `l'` for every real `η < c`, then
`(c : EReal) ≤ liminf F l'`. -/
theorem ereal_le_liminf_of_forall_lt {ι : Type*} {l' : Filter ι}
    {F : ι → EReal} {c : ℝ} (h : ∀ η < c, ∀ᶠ i in l', (η : EReal) ≤ F i) :
    (c : EReal) ≤ liminf F l' :=
  ereal_le_of_forall_lt fun η hη ↦ le_liminf_of_le (by isBoundedDefault) (h η hη)

/-! ### Power-scale and periodic-mesh logarithmic asymptotics -/

section ScaleAsymptotics

/-- Period multiplicity `⌊ε ^ θ'' / δ⌋₊` defining the mesoscopic periodic mesh. -/
def periodicMeshCount (δ ε θ'' : ℝ) : ℕ :=
  ⌊ε ^ θ'' / δ⌋₊

theorem periodicMeshCount_def (δ ε θ'' : ℝ) :
    periodicMeshCount δ ε θ'' = ⌊ε ^ θ'' / δ⌋₊ := by
  rfl

@[simp, grind =]
theorem periodicMeshCount_apply (δ ε θ'' : ℝ) :
    periodicMeshCount δ ε θ'' = ⌊ε ^ θ'' / δ⌋₊ := by
  rfl

/-- Mesoscopic periodic grid mesh `h'' = ⌊ε ^ θ'' / δ⌋₊ * δ` commensurate with `δ`. -/
def periodicMesh (δ ε θ'' : ℝ) : ℝ :=
  (periodicMeshCount δ ε θ'' : ℝ) * δ

theorem periodicMesh_def (δ ε θ'' : ℝ) :
    periodicMesh δ ε θ'' = (periodicMeshCount δ ε θ'' : ℝ) * δ := by
  rfl

@[simp, grind =]
theorem periodicMesh_apply (δ ε θ'' : ℝ) :
    periodicMesh δ ε θ'' = (periodicMeshCount δ ε θ'' : ℝ) * δ := by
  rfl

/-- For `ε_n → 0⁺` and `θ : ℝ`, `log(ε_n ^ θ) / log(ε_n) → θ`. -/
theorem tendsto_log_rpow_div_log {ι : Type*} {l' : Filter ι} {ε : ι → ℝ} {θ : ℝ}
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ))) :
    Tendsto (fun i ↦ Real.log ((ε i) ^ θ) / Real.log (ε i)) l' (𝓝 θ) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one)] with i hi
  have hln_ne : Real.log (ε i) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hi.1 hi.2.ne
  rw [Real.log_rpow hi.1, mul_div_cancel_right₀ _ hln_ne]

/-- For `ε_n → 0⁺` and `θ > 0`, `(ε_n) ^ θ → 0⁺`. -/
theorem tendsto_rpow_nhdsGT_zero {ι : Type*} {l' : Filter ι} {ε : ι → ℝ} {θ : ℝ}
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ))) (hθ : 0 < θ) :
    Tendsto (fun i ↦ (ε i) ^ θ) l' (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsGT_zero_of_log_ratio hε ?_ (tendsto_log_rpow_div_log hε) hθ
  filter_upwards [hε self_mem_nhdsWithin] with i hi
  exact Real.rpow_pos_of_pos hi θ

/-- When `log δ(ε) / log ε → λ₀ < θ'`, the scale ratio `(ε_n) ^ θ' / δ(ε_n)` tends to `0`. -/
theorem tendsto_rpow_div_oscillation_zero {ι : Type*} {l' : Filter ι} {δ : ℝ → ℝ} {ε : ι → ℝ}
    {lam₀ θ' : ℝ}
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hθ' : lam₀ < θ') :
    Tendsto (fun i ↦ (ε i) ^ θ' / δ (ε i)) l' (𝓝 (0 : ℝ)) := by
  let m : ℝ := (lam₀ + θ') / 2
  have hlm : lam₀ < m := by dsimp [m]; linarith
  have hmθ : m < θ' := by dsimp [m]; linarith
  have hrpow0 : Tendsto (fun i ↦ (ε i) ^ (θ' - m)) l' (𝓝 (0 : ℝ)) :=
    tendsto_nhds_of_tendsto_nhdsWithin (tendsto_rpow_nhdsGT_zero hε (sub_pos.mpr hmθ))
  have hlog_ev := (hδ.tendsto_log_div.comp hε) (Iio_mem_nhds hlm)
  have hδ_pos : ∀ᶠ i in l', 0 < δ (ε i) := (hδ.tendsto_pos.comp hε) self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow0 ?_ ?_
  · filter_upwards [hε self_mem_nhdsWithin, hδ_pos] with i hi hδi
    exact div_nonneg (Real.rpow_nonneg hi.le _) hδi.le
  · filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hδ_pos, hlog_ev] with i hi hδi hlogi
    have hlogε : Real.log (ε i) < 0 := Real.log_neg hi.1 hi.2
    have hlogδ : m * Real.log (ε i) < Real.log (δ (ε i)) :=
      (div_lt_iff_of_neg hlogε).mp hlogi
    have hexp : (ε i) ^ m < δ (ε i) := by
      rw [Real.rpow_def_of_pos hi.1, ← Real.exp_log hδi]
      exact Real.exp_lt_exp.mpr (by linarith)
    calc (ε i) ^ θ' / δ (ε i)
        ≤ (ε i) ^ θ' / (ε i) ^ m :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hi.1.le _)
            (Real.rpow_pos_of_pos hi.1 m) hexp.le
      _ = (ε i) ^ (θ' - m) := (Real.rpow_sub hi.1 θ' m).symm

/-- When `θ'' < λ₀`, the ratio `δ(ε_n) / (ε_n) ^ θ''` tends to `0`. -/
theorem tendsto_oscillation_div_rpow_zero {ι : Type*} {l' : Filter ι} {δ : ℝ → ℝ} {ε : ι → ℝ}
    {lam₀ θ'' : ℝ}
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hθ'' : θ'' < lam₀) :
    Tendsto (fun i ↦ δ (ε i) / (ε i) ^ θ'') l' (𝓝 (0 : ℝ)) := by
  let m : ℝ := (θ'' + lam₀) / 2
  have hθm : θ'' < m := by dsimp [m]; linarith
  have hml : m < lam₀ := by dsimp [m]; linarith
  have hrpow0 : Tendsto (fun i ↦ (ε i) ^ (m - θ'')) l' (𝓝 (0 : ℝ)) :=
    tendsto_nhds_of_tendsto_nhdsWithin (tendsto_rpow_nhdsGT_zero hε (sub_pos.mpr hθm))
  have hlog_ev := (hδ.tendsto_log_div.comp hε) (Ioi_mem_nhds hml)
  have hδ_pos : ∀ᶠ i in l', 0 < δ (ε i) := (hδ.tendsto_pos.comp hε) self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow0 ?_ ?_
  · filter_upwards [hε self_mem_nhdsWithin, hδ_pos] with i hi hδi
    exact div_nonneg hδi.le (Real.rpow_nonneg hi.le _)
  · filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hδ_pos, hlog_ev] with i hi hδi hlogi
    have hlogε : Real.log (ε i) < 0 := Real.log_neg hi.1 hi.2
    have hlogδ : Real.log (δ (ε i)) < m * Real.log (ε i) :=
      (lt_div_iff_of_neg hlogε).mp hlogi
    have hexp : δ (ε i) < (ε i) ^ m := by
      rw [Real.rpow_def_of_pos hi.1, ← Real.exp_log hδi]
      exact Real.exp_lt_exp.mpr (by linarith)
    calc δ (ε i) / (ε i) ^ θ''
        ≤ (ε i) ^ m / (ε i) ^ θ'' :=
          div_le_div_of_nonneg_right hexp.le (Real.rpow_nonneg hi.1.le _)
      _ = (ε i) ^ (m - θ'') := (Real.rpow_sub hi.1 m θ'').symm

/-- For `θ'' < λ₀`, the period multiplicity `periodicMeshCount (δ (ε i)) (ε i) θ''` tends
to `+∞`. -/
theorem tendsto_periodicMeshCount_atTop {ι : Type*} {l' : Filter ι} {δ : ℝ → ℝ} {ε : ι → ℝ}
    {lam₀ θ'' : ℝ}
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hθ'' : θ'' < lam₀) :
    Tendsto (fun i ↦ periodicMeshCount (δ (ε i)) (ε i) θ'') l' atTop := by
  have hquot0 := tendsto_oscillation_div_rpow_zero hε hδ hθ''
  have hδ_pos : ∀ᶠ i in l', 0 < δ (ε i) := (hδ.tendsto_pos.comp hε) self_mem_nhdsWithin
  have hquot_gt : Tendsto (fun i ↦ δ (ε i) / (ε i) ^ θ'') l' (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hquot0, ?_⟩
    filter_upwards [hε self_mem_nhdsWithin, hδ_pos] with i hi hδi
    exact div_pos hδi (Real.rpow_pos_of_pos hi θ'')
  have hinv : Tendsto (fun i ↦ (ε i) ^ θ'' / δ (ε i)) l' atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp hquot_gt).congr fun i ↦ ?_
    simp [inv_div]
  exact tendsto_nat_floor_atTop.comp hinv

/-- For `θ'' < λ₀`, `log(periodicMesh (δ (ε i)) (ε i) θ'') / log(ε i) → θ''`. -/
theorem tendsto_log_periodicMesh_div_log {ι : Type*} {l' : Filter ι} {δ : ℝ → ℝ} {ε : ι → ℝ}
    {lam₀ θ'' : ℝ}
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hθ'' : θ'' < lam₀) :
    Tendsto (fun i ↦ Real.log (periodicMesh (δ (ε i)) (ε i) θ'') / Real.log (ε i))
      l' (𝓝 θ'') := by
  have hcnt := tendsto_periodicMeshCount_atTop hε hδ hθ''
  have hδ_pos : ∀ᶠ i in l', 0 < δ (ε i) := (hδ.tendsto_pos.comp hε) self_mem_nhdsWithin
  have habs_top := tendsto_abs_log_atTop hε
  have hupp : Tendsto (fun i ↦ θ'' - Real.log (1 / 2) / |Real.log (ε i)|) l' (𝓝 θ'') := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop habs_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp ?_ ?_
  · filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hδ_pos,
      hcnt.eventually (eventually_ge_atTop 1)] with i hi hδi hNi
    have hN1 : (1 : ℝ) ≤ (periodicMeshCount (δ (ε i)) (ε i) θ'' : ℝ) := by exact_mod_cast hNi
    have hN_pos : 0 < (periodicMeshCount (δ (ε i)) (ε i) θ'' : ℝ) := by linarith
    have hmesh_pos : 0 < periodicMesh (δ (ε i)) (ε i) θ'' := by
      rw [periodicMesh_def]; exact mul_pos hN_pos hδi
    have hfl : (periodicMeshCount (δ (ε i)) (ε i) θ'' : ℝ) ≤ (ε i) ^ θ'' / δ (ε i) := by
      rw [periodicMeshCount_def]
      exact Nat.floor_le (div_nonneg (Real.rpow_nonneg hi.1.le _) hδi.le)
    have hmesh_le : periodicMesh (δ (ε i)) (ε i) θ'' ≤ (ε i) ^ θ'' := by
      rw [periodicMesh_def]
      have hmul := mul_le_mul_of_nonneg_right hfl hδi.le
      rwa [div_mul_cancel₀ _ hδi.ne'] at hmul
    have hlogε : Real.log (ε i) < 0 := Real.log_neg hi.1 hi.2
    have hlog_le : Real.log (periodicMesh (δ (ε i)) (ε i) θ'') ≤ Real.log ((ε i) ^ θ'') :=
      Real.log_le_log hmesh_pos hmesh_le
    rw [Real.log_rpow hi.1] at hlog_le
    exact (le_div_iff_of_neg hlogε).mpr hlog_le
  · filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hδ_pos,
      hcnt.eventually (eventually_ge_atTop 2)] with i hi hδi hNi
    have hN2 : (2 : ℝ) ≤ (periodicMeshCount (δ (ε i)) (ε i) θ'' : ℝ) := by exact_mod_cast hNi
    have hlt : (ε i) ^ θ'' / δ (ε i) - 1 < (periodicMeshCount (δ (ε i)) (ε i) θ'' : ℝ) := by
      rw [periodicMeshCount_def]
      exact sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
    have hhalf_cnt : (1 / 2 : ℝ) * ((ε i) ^ θ'' / δ (ε i)) ≤
        (periodicMeshCount (δ (ε i)) (ε i) θ'' : ℝ) := by
      linarith
    have hmesh_ge : (1 / 2 : ℝ) * (ε i) ^ θ'' ≤ periodicMesh (δ (ε i)) (ε i) θ'' := by
      rw [periodicMesh_def]
      have hmul := mul_le_mul_of_nonneg_right hhalf_cnt hδi.le
      rwa [mul_assoc, div_mul_cancel₀ _ hδi.ne'] at hmul
    have hlogε : Real.log (ε i) < 0 := Real.log_neg hi.1 hi.2
    have hlog_le : Real.log ((1 / 2 : ℝ) * (ε i) ^ θ'') ≤
        Real.log (periodicMesh (δ (ε i)) (ε i) θ'') :=
      Real.log_le_log (mul_pos (by norm_num) (Real.rpow_pos_of_pos hi.1 θ'')) hmesh_ge
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hi.1 θ'').ne',
      Real.log_rpow hi.1] at hlog_le
    have hdiv : Real.log (periodicMesh (δ (ε i)) (ε i) θ'') / Real.log (ε i) ≤
        (Real.log (1 / 2) + θ'' * Real.log (ε i)) / Real.log (ε i) := by
      rw [div_le_iff_of_neg hlogε, div_mul_cancel₀ _ hlogε.ne]
      exact hlog_le
    rw [add_div, mul_div_cancel_right₀ _ hlogε.ne] at hdiv
    rw [abs_of_neg hlogε, div_neg]
    linarith

/-- For `0 < θ'' < λ₀`, `periodicMesh (δ (ε i)) (ε i) θ'' → 0⁺`. -/
theorem tendsto_periodicMesh_nhdsGT_zero {ι : Type*} {l' : Filter ι} {δ : ℝ → ℝ} {ε : ι → ℝ}
    {lam₀ θ'' : ℝ}
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hθ''₀ : 0 < θ'') (hθ'' : θ'' < lam₀) :
    Tendsto (fun i ↦ periodicMesh (δ (ε i)) (ε i) θ'') l' (𝓝[>] (0 : ℝ)) := by
  have hcnt := tendsto_periodicMeshCount_atTop hε hδ hθ''
  have hδ_pos : ∀ᶠ i in l', 0 < δ (ε i) := (hδ.tendsto_pos.comp hε) self_mem_nhdsWithin
  refine tendsto_nhdsGT_zero_of_log_ratio hε ?_
    (tendsto_log_periodicMesh_div_log hε hδ hθ'') hθ''₀
  filter_upwards [hδ_pos, hcnt.eventually (eventually_ge_atTop 1)] with i hδi hNi
  have hN1 : (1 : ℝ) ≤ (periodicMeshCount (δ (ε i)) (ε i) θ'' : ℝ) := by exact_mod_cast hNi
  rw [periodicMesh_def]
  exact mul_pos (by linarith) hδi

/-- Whenever `θ'' < λ₀` and `θ'' < θ'`, eventually
`2 * (ε n) ^ θ' < periodicMesh (δ (ε n)) (ε n) θ''`. -/
theorem eventually_two_mul_rpow_lt_periodicMesh {ι : Type*} {l' : Filter ι}
    {δ : ℝ → ℝ} {ε : ι → ℝ} {lam₀ θ' θ'' : ℝ}
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hθ'' : θ'' < lam₀) (hθ : θ'' < θ') :
    ∀ᶠ i in l', 2 * (ε i) ^ θ' < periodicMesh (δ (ε i)) (ε i) θ'' := by
  have hcnt := tendsto_periodicMeshCount_atTop hε hδ hθ''
  have hδ_pos : ∀ᶠ i in l', 0 < δ (ε i) := (hδ.tendsto_pos.comp hε) self_mem_nhdsWithin
  have hrpow0 : Tendsto (fun i ↦ 4 * (ε i) ^ (θ' - θ'')) l' (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_nhds_of_tendsto_nhdsWithin (tendsto_rpow_nhdsGT_zero hε (sub_pos.mpr hθ)))
  filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hδ_pos,
    hcnt.eventually (eventually_ge_atTop 2), hrpow0 (Iio_mem_nhds zero_lt_one)] with
      i hi hδi hNi hlt
  have hN2 : (2 : ℝ) ≤ (periodicMeshCount (δ (ε i)) (ε i) θ'' : ℝ) := by exact_mod_cast hNi
  have hfl : (ε i) ^ θ'' / δ (ε i) - 1 < (periodicMeshCount (δ (ε i)) (ε i) θ'' : ℝ) := by
    rw [periodicMeshCount_def]
    exact sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
  have hmesh_ge : (1 / 2 : ℝ) * (ε i) ^ θ'' ≤ periodicMesh (δ (ε i)) (ε i) θ'' := by
    rw [periodicMesh_def]
    have hmul := mul_le_mul_of_nonneg_right (by linarith :
      (1 / 2 : ℝ) * ((ε i) ^ θ'' / δ (ε i)) ≤
        (periodicMeshCount (δ (ε i)) (ε i) θ'' : ℝ)) hδi.le
    rwa [mul_assoc, div_mul_cancel₀ _ hδi.ne'] at hmul
  have hpos_pow : 0 < (ε i) ^ θ'' := Real.rpow_pos_of_pos hi.1 θ''
  have h4 : 4 * (ε i) ^ (θ' - θ'') < 1 := Set.mem_Iio.mp hlt
  have hmul_pow : 4 * (ε i) ^ θ' < (ε i) ^ θ'' := by
    calc 4 * (ε i) ^ θ'
        = (4 * (ε i) ^ (θ' - θ'')) * (ε i) ^ θ'' := by
          rw [mul_assoc, ← Real.rpow_add hi.1, sub_add_cancel]
      _ < 1 * (ε i) ^ θ'' := mul_lt_mul_of_pos_right h4 hpos_pow
      _ = (ε i) ^ θ'' := one_mul _
  linarith

end ScaleAsymptotics

/-! ### Step 1: Small-scale diagonal minimum lower bound -/

section Step1SmallScale

private lemma measurableSet_gridOpenCell' (x₀ h : ℝ) (k : ℤ) :
    MeasurableSet (gridOpenCell x₀ h k) := by
  rw [gridOpenCell_def]
  exact measurableSet_Ioo

private lemma sum_cell_well_vol_le {l r t₁ h c : ℝ} {u : ℝ → ℝ} {P : ℝ → Prop} {S : Finset ℤ}
    (hP : MeasurableSet {x : ℝ | P x}) (hc : 0 ≤ c)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ioo l r)))
    (hS_sub : ∀ k ∈ S, gridOpenCell t₁ h k ⊆ Ioo l r)
    (hS_vol : ∀ k ∈ S, c ≤ (volume {t ∈ gridCell t₁ h k | P (u t)}).toReal) :
    (S.card : ℝ) * c ≤ (volume {t ∈ Ioo l r | P (u t)}).toReal := by
  let u' := hu_meas.mk u
  have hu'_meas : Measurable u' := hu_meas.stronglyMeasurable_mk.measurable
  let Q : Set ℝ := {t ∈ Ioo l r | P (u' t)}
  have hQ_ae : ({t ∈ Ioo l r | P (u t)} : Set ℝ) =ᵐ[volume] Q :=
    Filter.eventuallyEqSet_iff.mpr <| by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hu_meas.ae_eq_mk] with t ht
      exact and_congr_right fun htI ↦ by rw [ht htI]
  have hQ_fin : volume Q ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono (sep_subset _ _))
  let Qk : ℤ → Set ℝ := fun k ↦ {t ∈ gridOpenCell t₁ h k | P (u' t)}
  have hQk_meas : ∀ k ∈ S, MeasurableSet (Qk k) :=
    fun k _ ↦ (measurableSet_gridOpenCell' t₁ h k).inter (hu'_meas hP)
  have hQk_disj : (S : Set ℤ).PairwiseDisjoint Qk :=
    fun j _ k _ hjk ↦ (pairwise_disjoint_gridOpenCell t₁ h hjk).mono
      (sep_subset _ _) (sep_subset _ _)
  have hQk_vol : ∀ k ∈ S, ENNReal.ofReal c ≤ volume (Qk k) := by
    intro k hk
    have hae_open : u =ᵐ[volume.restrict (gridOpenCell t₁ h k)] u' :=
      ae_restrict_of_ae_restrict_of_subset (hS_sub k hk) hu_meas.ae_eq_mk
    have hae_cell : u =ᵐ[volume.restrict (gridCell t₁ h k)] u' := by
      rwa [gridCell_def, ← Measure.restrict_congr_set Ioo_ae_eq_Ico]
    have hcell_meas : MeasurableSet (gridCell t₁ h k) := by
      rw [gridCell_def]; exact measurableSet_Ico
    have h1 : ({t ∈ gridCell t₁ h k | P (u t)} : Set ℝ) =ᵐ[volume]
        {t ∈ gridCell t₁ h k | P (u' t)} :=
      Filter.eventuallyEqSet_iff.mpr <| by
        filter_upwards [(ae_restrict_iff' hcell_meas).mp hae_cell] with t ht
        exact and_congr_right fun htI ↦ by rw [ht htI]
    have h2 : ({t ∈ gridCell t₁ h k | P (u' t)} : Set ℝ) =ᵐ[volume] Qk k :=
      Filter.eventuallyEqSet_iff.mpr <| by
        have hae_I : gridCell t₁ h k =ᵐ[volume] gridOpenCell t₁ h k := by
          rw [gridCell_def, gridOpenCell_def]
          exact Ioo_ae_eq_Ico.symm
        filter_upwards [Filter.eventuallyEqSet_iff.mp hae_I] with t ht
        exact and_congr_left fun _ ↦ ht
    have hveq : volume {t ∈ gridCell t₁ h k | P (u t)} = volume (Qk k) :=
      measure_congr (h1.trans h2)
    have hfin : volume (Qk k) ≠ ⊤ :=
      ne_top_of_le_ne_top hQ_fin (measure_mono fun t ht ↦ ⟨hS_sub k hk ht.1, ht.2⟩)
    calc ENNReal.ofReal c
        ≤ ENNReal.ofReal (volume {t ∈ gridCell t₁ h k | P (u t)}).toReal :=
          ENNReal.ofReal_le_ofReal (hS_vol k hk)
      _ = volume (Qk k) := by rw [hveq, ENNReal.ofReal_toReal hfin]
  have hsum : ENNReal.ofReal ((S.card : ℝ) * c) ≤ volume Q := by
    calc ENNReal.ofReal ((S.card : ℝ) * c)
        = ∑ _k ∈ S, ENNReal.ofReal c := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ∑ k ∈ S, volume (Qk k) := Finset.sum_le_sum hQk_vol
      _ = volume (⋃ k ∈ S, Qk k) := (measure_biUnion_finset hQk_disj hQk_meas).symm
      _ ≤ volume Q := measure_mono (iUnion₂_subset fun k hk t ht ↦ ⟨hS_sub k hk ht.1, ht.2⟩)
  rw [measure_congr hQ_ae, ← ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hc)]
  exact ENNReal.toReal_mono hQ_fin hsum

private lemma exists_adjacent_transition_of_partition {P1 P2 K : Finset ℤ} {m : ℕ}
    (hK : K = Finset.Ico (-(m : ℤ)) (m : ℤ))
    (hpart : P1 ∪ P2 = K)
    (hdisj : Disjoint P1 P2)
    (h1 : P1.Nonempty) (h2 : P2.Nonempty) :
    ∃ k ∈ K, (k ∈ P1 ∧ k + 1 ∈ P2) ∨ (k ∈ P2 ∧ k + 1 ∈ P1) := by
  obtain ⟨k₁, hk₁⟩ := h1
  obtain ⟨k₂, hk₂⟩ := h2
  have hk₁K : k₁ ∈ Finset.Ico (-(m : ℤ)) (m : ℤ) := hK ▸ hpart ▸ Finset.mem_union_left _ hk₁
  have hk₂K : k₂ ∈ Finset.Ico (-(m : ℤ)) (m : ℤ) := hK ▸ hpart ▸ Finset.mem_union_right _ hk₂
  rw [Finset.mem_Ico] at hk₁K hk₂K
  have hne : k₁ ≠ k₂ := fun heq ↦ Finset.disjoint_left.mp hdisj hk₁ (heq ▸ hk₂)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let S := (Finset.Icc 1 (k₂ - k₁).toNat).filter fun j : ℕ ↦ k₁ + (j : ℤ) ∈ P2
    have hS_ne : S.Nonempty := by
      refine ⟨(k₂ - k₁).toNat, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
      have heq : k₁ + ((k₂ - k₁).toNat : ℤ) = k₂ := by omega
      rwa [heq]
    let j₀ := S.min' hS_ne
    have hj₀_mem := Finset.mem_filter.mp (S.min'_mem hS_ne)
    have hj₀_Icc := Finset.mem_Icc.mp hj₀_mem.1
    let k := k₁ + ((j₀ - 1 : ℕ) : ℤ)
    have hk_in : k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ) := by
      rw [Finset.mem_Ico]; dsimp [k]; omega
    have hk_not_P2 : k ∉ P2 := by
      rcases Nat.eq_zero_or_pos (j₀ - 1) with h0 | hpos
      · have hkeq : k = k₁ := by dsimp [k]; omega
        rw [hkeq]
        exact fun hP2 ↦ Finset.disjoint_left.mp hdisj hk₁ hP2
      · intro hP2
        have hlt_min : j₀ - 1 < j₀ := by omega
        have hmem_S : j₀ - 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, by omega⟩, hP2⟩
        exact lt_irrefl _ (hlt_min.trans_le (Finset.min'_le S _ hmem_S))
    have hk_P1 : k ∈ P1 := by
      have hkU : k ∈ P1 ∪ P2 := hpart ▸ (hK ▸ hk_in)
      rcases Finset.mem_union.mp hkU with hP1 | hP2
      · exact hP1
      · exact absurd hP2 hk_not_P2
    have hk1_P2 : k + 1 ∈ P2 := by
      have heq : k + 1 = k₁ + (j₀ : ℤ) := by dsimp [k]; omega
      rw [heq]; exact hj₀_mem.2
    exact ⟨k, hK ▸ hk_in, Or.inl ⟨hk_P1, hk1_P2⟩⟩
  · let S := (Finset.Icc 1 (k₁ - k₂).toNat).filter fun j : ℕ ↦ k₂ + (j : ℤ) ∈ P1
    have hS_ne : S.Nonempty := by
      refine ⟨(k₁ - k₂).toNat, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
      have heq : k₂ + ((k₁ - k₂).toNat : ℤ) = k₁ := by omega
      rwa [heq]
    let j₀ := S.min' hS_ne
    have hj₀_mem := Finset.mem_filter.mp (S.min'_mem hS_ne)
    have hj₀_Icc := Finset.mem_Icc.mp hj₀_mem.1
    let k := k₂ + ((j₀ - 1 : ℕ) : ℤ)
    have hk_in : k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ) := by
      rw [Finset.mem_Ico]; dsimp [k]; omega
    have hk_not_P1 : k ∉ P1 := by
      rcases Nat.eq_zero_or_pos (j₀ - 1) with h0 | hpos
      · have hkeq : k = k₂ := by dsimp [k]; omega
        rw [hkeq]
        exact fun hP1 ↦ Finset.disjoint_left.mp hdisj hP1 hk₂
      · intro hP1
        have hlt_min : j₀ - 1 < j₀ := by omega
        have hmem_S : j₀ - 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, by omega⟩, hP1⟩
        exact lt_irrefl _ (hlt_min.trans_le (Finset.min'_le S _ hmem_S))
    have hk_P2 : k ∈ P2 := by
      have hkU : k ∈ P1 ∪ P2 := hpart ▸ (hK ▸ hk_in)
      rcases Finset.mem_union.mp hkU with hP1 | hP2
      · exact absurd hP1 hk_not_P1
      · exact hP2
    have hk1_P1 : k + 1 ∈ P1 := by
      have heq : k + 1 = k₂ + (j₀ : ℤ) := by dsimp [k]; omega
      rw [heq]; exact hj₀_mem.2
    exact ⟨k, hK ▸ hk_in, Or.inr ⟨hk_P2, hk1_P1⟩⟩

private lemma eventually_bad_index_nonempty {t₁ ρ s τ : ℝ} {h : ℕ → ℝ}
    {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hρ : 0 < ρ)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ)),
      Tendsto (fun n ↦ u n t) atTop (𝓝 (u₀ t)))
    (hs : s = -1 ∨ s = 1)
    (hu_left : u₀ =ᵐ[volume.restrict (Ioo (t₁ - ρ) t₁)] fun _ ↦ s)
    (hu_right : u₀ =ᵐ[volume.restrict (Ioo t₁ (t₁ + ρ))] fun _ ↦ -s)
    (hh : Tendsto h atTop (𝓝[>] (0 : ℝ)))
    (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8))
    (hpart : ∀ᶠ n in atTop,
      indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ∪
        indexSetP2 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ∪
        indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) =
        centeredGridIdx ρ (h n)) :
    ∀ᶠ n in atTop,
      (indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ∪
        indexSetP3Bar τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))).Nonempty := by
  have hτ01 : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
  have h12τ : 0 ≤ 1 - 2 * τ := by linarith [hτ.2]
  obtain ⟨hA_lim, hB_lim⟩ :=
    tendsto_well_measure_toReal_around_jump hρ hu_meas hu_ae hs hu_left hu_right hτ01
  have hnh := tendsto_centeredGridCount_mul hρ hh
  have hn_top := tendsto_centeredGridCount_atTop hρ hh
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := hh.eventually eventually_mem_nhdsWithin
  have hn_ge1 : ∀ᶠ n in atTop, 1 ≤ centeredGridCount ρ (h n) :=
    hn_top.eventually (eventually_ge_atTop 1)
  have hprod_lim : Tendsto
      (fun n ↦ 2 * (1 - 2 * τ) * ((centeredGridCount ρ (h n) : ℝ) * h n))
      atTop (𝓝 (2 * (1 - 2 * τ) * ρ)) :=
    tendsto_const_nhds.mul hnh
  have hgt_ρ : ρ < 2 * (1 - 2 * τ) * ρ := by nlinarith [hτ.2]
  let mid : ℝ := (ρ + 2 * (1 - 2 * τ) * ρ) / 2
  have hρ_mid : ρ < mid := by dsimp [mid]; linarith
  have hmid_prod : mid < 2 * (1 - 2 * τ) * ρ := by dsimp [mid]; linarith
  filter_upwards [hh_pos, hn_ge1, hpart,
    hA_lim (Iio_mem_nhds hρ_mid), hB_lim (Iio_mem_nhds hρ_mid),
    hprod_lim (Ioi_mem_nhds hmid_prod)] with n hhn hnn hpartn hAn hBn hprodn
  set K := centeredGridIdx ρ (h n)
  set P1 := indexSetP1 τ t₁ (h n) (u n) K
  set P2 := indexSetP2 τ t₁ (h n) (u n) K
  set P3 := indexSetP3 τ t₁ (h n) (u n) K
  set P3Bar := indexSetP3Bar τ t₁ (h n) (u n) K
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
  rcases hemp with ⟨hP3_empty, hP3Bar_empty⟩
  have hP12 : P1 ∪ P2 = K := by simpa [hP3_empty] using hpartn
  have hdisj12 : Disjoint P1 P2 :=
    disjoint_indexSetP1_indexSetP2 (by linarith [hτ.2]) hhn
      (fun k hk ↦ gridOpenCell_subset_Ioo_centeredGridIdx hρ.le hhn hk)
      (hu_meas n).aemeasurable
  have h_one_empty : P1 = ∅ ∨ P2 = ∅ := by
    by_contra hboth
    push Not at hboth
    obtain ⟨k, hkK, hk_adj⟩ := exists_adjacent_transition_of_partition
      (centeredGridIdx_def ρ (h n)) hP12 hdisj12 hboth.1 hboth.2
    have hk_bar : k ∈ P3Bar := mem_indexSetP3Bar.mpr ⟨hkK, hk_adj⟩
    rw [hP3Bar_empty] at hk_bar
    exact Finset.notMem_empty k hk_bar
  rcases h_one_empty with hP1_empty | hP2_empty
  · have hP2_eq : P2 = K := by simpa [hP1_empty] using hP12
    have hvol := sum_cell_well_vol_le (S := K) measurableSet_Ici (mul_nonneg h12τ hhn.le)
      (hu_meas n)
      (fun k hk ↦ gridOpenCell_subset_Ioo_centeredGridIdx hρ.le hhn hk)
      (fun k hk ↦ by
        have hkP2 : k ∈ P2 := by rwa [hP2_eq]
        simpa only [cellPlusVol_def, cellPlusSet_def] using (mem_indexSetP2.mp hkP2).2)
    rw [card_centeredGridIdx, Nat.cast_mul, Nat.cast_ofNat] at hvol
    have hmul_eq : (2 * (centeredGridCount ρ (h n) : ℝ)) * ((1 - 2 * τ) * h n) =
        2 * (1 - 2 * τ) * ((centeredGridCount ρ (h n) : ℝ) * h n) := by ring
    linarith [Set.mem_Iio.mp hBn, Set.mem_Ioi.mp hprodn]
  · have hP1_eq : P1 = K := by simpa [hP2_empty] using hP12
    have hvol := sum_cell_well_vol_le (S := K) measurableSet_Iic (mul_nonneg h12τ hhn.le)
      (hu_meas n)
      (fun k hk ↦ gridOpenCell_subset_Ioo_centeredGridIdx hρ.le hhn hk)
      (fun k hk ↦ by
        have hkP1 : k ∈ P1 := by rwa [hP1_eq]
        simpa only [cellMinusVol_def, cellMinusSet_def] using (mem_indexSetP1.mp hkP1).2)
    rw [card_centeredGridIdx, Nat.cast_mul, Nat.cast_ofNat] at hvol
    have hmul_eq : (2 * (centeredGridCount ρ (h n) : ℝ)) * ((1 - 2 * τ) * h n) =
        2 * (1 - 2 * τ) * ((centeredGridCount ρ (h n) : ℝ) * h n) := by ring
    linarith [Set.mem_Iio.mp hAn, Set.mem_Ioi.mp hprodn]

private lemma volume_gridCell_filter_eq_Ioo {t₁ h : ℝ} (k : ℤ) (P : ℝ → Prop) :
    volume {t ∈ gridCell t₁ h k | P t} =
      volume {t ∈ Ioo (t₁ + (k : ℝ) * h) (t₁ + ((k : ℝ) + 1) * h) | P t} := by
  refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
  have hae_I : gridCell t₁ h k =ᵐ[volume]
      Ioo (t₁ + (k : ℝ) * h) (t₁ + ((k : ℝ) + 1) * h) := by
    rw [gridCell_def]
    exact Ioo_ae_eq_Ico.symm
  filter_upwards [Filter.eventuallyEqSet_iff.mp hae_I] with t ht
  exact and_congr_left fun _ ↦ ht

private lemma volume_gridCell_filter_le_double {t₁ h : ℝ} {k j : ℤ} (P : ℝ → Prop)
    (hj : j = k ∨ j = k + 1) :
    volume {t ∈ gridCell t₁ h j | P t} ≤
      volume {t ∈ Ioo (t₁ + (k : ℝ) * h) (t₁ + ((k : ℝ) + 2) * h) | P t} := by
  have hsub : {t ∈ gridCell t₁ h j | P t} ⊆
      {t ∈ Ico (t₁ + (k : ℝ) * h) (t₁ + ((k : ℝ) + 2) * h) | P t} := by
    intro t ht
    rw [mem_ofPred_eq, mem_gridCell] at ht
    rcases hj with rfl | rfl
    · exact ⟨⟨ht.1.1, by linarith [ht.1.2]⟩, ht.2⟩
    · push_cast at ht
      exact ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, ht.2⟩
  have hae : ({t ∈ Ico (t₁ + (k : ℝ) * h) (t₁ + ((k : ℝ) + 2) * h) | P t} : Set ℝ) =ᵐ[volume]
      {t ∈ Ioo (t₁ + (k : ℝ) * h) (t₁ + ((k : ℝ) + 2) * h) | P t} :=
    Filter.eventuallyEqSet_iff.mpr <| by
      filter_upwards [Filter.eventuallyEqSet_iff.mp (Ioo_ae_eq_Ico (μ := volume)
        (a := t₁ + (k : ℝ) * h) (b := t₁ + ((k : ℝ) + 2) * h)).symm] with t ht
      exact and_congr_left fun _ ↦ ht
  exact (measure_mono hsub).trans_eq (measure_congr hae)

private lemma pos_volume_of_le_div {S : Set ℝ} {d c : ℝ} (hc : 0 < c)
    (h : c ≤ (volume S).toReal / d) : 0 < volume S := by
  by_contra h0
  have hvol0 : volume S = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
  rw [hvol0, ENNReal.toReal_zero, zero_div] at h
  linarith

private lemma bad_cell_energy_lower_bound {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    {δ ε τ t₁ ρ h' α' β l r : ℝ} {k : ℤ}
    (hW : IsDoubleWellPotential W) (hρ : 0 < ρ)
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 8)
    (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hh' : 0 < h')
    (hα' : 0 < α') (hαβ : α' ≤ β)
    (hu : AEMeasurable u (volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))))
    (hk : k ∈ indexSetP3 τ t₁ h' u (centeredGridIdx ρ h') ∪
      indexSetP3Bar τ t₁ h' u (centeredGridIdx ρ h'))
    (hlr_eq : (l, r) = if k ∈ indexSetP3 τ t₁ h' u (centeredGridIdx ρ h') then
      (t₁ + (k : ℝ) * h', t₁ + ((k : ℝ) + 1) * h')
    else (t₁ + (k : ℝ) * h', t₁ + ((k : ℝ) + 2) * h'))
    (ha_low : ∀ s ∈ Ioo l r, ∀ t ∈ Ioo l r, α' ≤ a (s / δ) (t / δ)) :
    ((8 * α' * (1 - τ) ^ 2 / |Real.log ε| *
        (Real.log (τ * τ) + |Real.log ε| + Real.log h' +
          Real.log (wellGapHeight W τ / (8 * β * (1 - τ) ^ 2))) : ℝ) : EReal) ≤
      criticalEnergyOn W a δ ε l r u := by
  classical
  set K := centeredGridIdx ρ h'
  set P3 := indexSetP3 τ t₁ h' u K
  set P3Bar := indexSetP3Bar τ t₁ h' u K
  have hlog_pos : 0 < |Real.log ε| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hε₀ hε₁.ne)
  have hcoeff_nn : 0 ≤ 8 * α' * (1 - τ) ^ 2 / |Real.log ε| := by positivity
  by_cases hk3 : k ∈ P3
  · rw [ite_eq_left hk3] at hlr_eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlr_eq
    have hkI : Ioo (t₁ + (k : ℝ) * h') (t₁ + ((k : ℝ) + 1) * h') ⊆ Ioo (t₁ - ρ) (t₁ + ρ) := by
      rw [← gridOpenCell_def]
      exact gridOpenCell_subset_Ioo_centeredGridIdx (t₁ := t₁) hρ.le hh' (mem_indexSetP3.mp hk3).1
    have hcell_lt : t₁ + (k : ℝ) * h' < t₁ + ((k : ℝ) + 1) * h' := by linarith
    have hmin_ge := (mem_indexSetP3.mp hk3).2.2.2
    have ha_ge : τ ≤ (volume {t ∈ Ioo (t₁ + (k : ℝ) * h') (t₁ + ((k : ℝ) + 1) * h') |
        u t ≤ τ - 1}).toReal / h' := by
      rw [← volume_gridCell_filter_eq_Ioo k (fun t ↦ u t ≤ τ - 1), ← cellMinusSet_def,
        ← cellMinusVol_def]
      exact (le_div_iff₀ hh').mpr (le_min_iff.mp hmin_ge).1
    have hb_ge : τ ≤ (volume {t ∈ Ioo (t₁ + (k : ℝ) * h') (t₁ + ((k : ℝ) + 1) * h') |
        1 - τ ≤ u t}).toReal / h' := by
      rw [← volume_gridCell_filter_eq_Ioo k (fun t ↦ 1 - τ ≤ u t), ← cellPlusSet_def,
        ← cellPlusVol_def]
      exact (le_div_iff₀ hh').mpr (le_min_iff.mp hmin_ge).2
    have hlb := criticalEnergyOn_lowerBound_of_lower (δ := δ) hW hτ₀ hτ₁ hε₀ hε₁ hcell_lt
      hα' hαβ ha_low (hu.mono_measure (Measure.restrict_mono hkI le_rfl))
      (pos_volume_of_le_div hτ₀ ha_ge) (pos_volume_of_le_div hτ₀ hb_ge)
    dsimp only at hlb
    rw [show t₁ + ((k : ℝ) + 1) * h' - (t₁ + (k : ℝ) * h') = h' by ring] at hlb
    have hlog_mono := Real.log_le_log (mul_pos hτ₀ hτ₀)
      (mul_le_mul ha_ge hb_ge hτ₀.le (by positivity))
    exact (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn)).trans hlb
  · rw [ite_eq_right hk3] at hlr_eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlr_eq
    have hk_mem := mem_indexSetP3Bar.mp ((Finset.mem_union.mp hk).resolve_left hk3)
    have hk1_in : k + 1 ∈ K := by
      rcases hk_mem.2 with ⟨_, h1⟩ | ⟨_, h1⟩
      · exact (mem_indexSetP2.mp h1).1
      · exact (mem_indexSetP1.mp h1).1
    have hk_sub := gridOpenCell_subset_Ioo_centeredGridIdx (t₁ := t₁) hρ.le hh' hk_mem.1
    have hk1_sub := gridOpenCell_subset_Ioo_centeredGridIdx (t₁ := t₁) hρ.le hh' hk1_in
    rw [gridOpenCell_def] at hk_sub hk1_sub
    have hright : t₁ + ((k : ℝ) + 2) * h' ≤ t₁ + ρ := by
      have hr1 := ((Ioo_subset_Ioo_iff (by push_cast; linarith)).mp hk1_sub).2
      push_cast at hr1; linarith
    have hkI : Ioo (t₁ + (k : ℝ) * h') (t₁ + ((k : ℝ) + 2) * h') ⊆ Ioo (t₁ - ρ) (t₁ + ρ) :=
      Ioo_subset_Ioo ((Ioo_subset_Ioo_iff (by linarith)).mp hk_sub).1 hright
    have hcell_lt : t₁ + (k : ℝ) * h' < t₁ + ((k : ℝ) + 2) * h' := by linarith
    let I2 := Ioo (t₁ + (k : ℝ) * h') (t₁ + ((k : ℝ) + 2) * h')
    have hI2_ne : volume I2 ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have ha_ge : τ ≤ (volume {t ∈ I2 | u t ≤ τ - 1}).toReal / (2 * h') := by
      have hle_vol : (1 - 2 * τ) * h' ≤ (volume {t ∈ I2 | u t ≤ τ - 1}).toReal := by
        rcases hk_mem.2 with ⟨h1, _⟩ | ⟨_, h1⟩
        · have h1v := (mem_indexSetP1.mp h1).2
          rw [cellMinusVol_def, cellMinusSet_def] at h1v
          exact h1v.trans (ENNReal.toReal_mono
            (ne_top_of_le_ne_top hI2_ne (measure_mono fun _ ht ↦ ht.1))
            (volume_gridCell_filter_le_double (fun t ↦ u t ≤ τ - 1) (Or.inl rfl)))
        · have h1v := (mem_indexSetP1.mp h1).2
          rw [cellMinusVol_def, cellMinusSet_def] at h1v
          exact h1v.trans (ENNReal.toReal_mono
            (ne_top_of_le_ne_top hI2_ne (measure_mono fun _ ht ↦ ht.1))
            (volume_gridCell_filter_le_double (fun t ↦ u t ≤ τ - 1) (Or.inr rfl)))
      have hhalf_ge : 1 / 2 - τ ≤ (volume {t ∈ I2 | u t ≤ τ - 1}).toReal / (2 * h') :=
        (le_div_iff₀ (by linarith)).mpr (by linarith)
      linarith
    have hb_ge : τ ≤ (volume {t ∈ I2 | 1 - τ ≤ u t}).toReal / (2 * h') := by
      have hle_vol : (1 - 2 * τ) * h' ≤ (volume {t ∈ I2 | 1 - τ ≤ u t}).toReal := by
        rcases hk_mem.2 with ⟨_, h2⟩ | ⟨h2, _⟩
        · have h2v := (mem_indexSetP2.mp h2).2
          rw [cellPlusVol_def, cellPlusSet_def] at h2v
          exact h2v.trans (ENNReal.toReal_mono
            (ne_top_of_le_ne_top hI2_ne (measure_mono fun _ ht ↦ ht.1))
            (volume_gridCell_filter_le_double (fun t ↦ 1 - τ ≤ u t) (Or.inr rfl)))
        · have h2v := (mem_indexSetP2.mp h2).2
          rw [cellPlusVol_def, cellPlusSet_def] at h2v
          exact h2v.trans (ENNReal.toReal_mono
            (ne_top_of_le_ne_top hI2_ne (measure_mono fun _ ht ↦ ht.1))
            (volume_gridCell_filter_le_double (fun t ↦ 1 - τ ≤ u t) (Or.inl rfl)))
      have hhalf_ge : 1 / 2 - τ ≤ (volume {t ∈ I2 | 1 - τ ≤ u t}).toReal / (2 * h') :=
        (le_div_iff₀ (by linarith)).mpr (by linarith)
      linarith
    have hlb := criticalEnergyOn_lowerBound_of_lower (δ := δ) hW hτ₀ hτ₁ hε₀ hε₁ hcell_lt
      hα' hαβ ha_low (hu.mono_measure (Measure.restrict_mono hkI le_rfl))
      (pos_volume_of_le_div hτ₀ ha_ge) (pos_volume_of_le_div hτ₀ hb_ge)
    dsimp only at hlb
    rw [show t₁ + ((k : ℝ) + 2) * h' - (t₁ + (k : ℝ) * h') = 2 * h' by ring] at hlb
    have hlog_mono := Real.log_le_log (mul_pos hτ₀ hτ₀)
      (mul_le_mul ha_ge hb_ge hτ₀.le (by positivity))
    have hlog_h : Real.log h' ≤ Real.log (2 * h') := Real.log_le_log hh' (by linarith)
    exact (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn)).trans hlb

/-- **Step 1 small-scale lower bound (`\eqref{first-lb}`)**: around an isolated jump point `t₁`
with `effScaleExponent λ₀ < θ'` and `τ ∈ (0, 1/8)`, there exist subintervals
`(l₁ n, r₁ n) ⊆ (t₁ - ρ, t₁ + ρ)` of length `0 < r₁ n - l₁ n ≤ 2 (ε n) ^ θ'` carrying at least
`8 (1 - τ)² (1 - θ') a_min` in the `liminf` as `n → ∞`. -/
theorem step1_small_scale_lower_bound {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {ε : ℕ → ℝ}
    {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ} {α β lam₀ t₁ ρ s C τ θ' : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hρ : 0 < ρ)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ)),
      Tendsto (fun n ↦ u n t) atTop (𝓝 (u₀ t)))
    (hs : s = -1 ∨ s = 1)
    (hu_left : u₀ =ᵐ[volume.restrict (Ioo (t₁ - ρ) t₁)] fun _ ↦ s)
    (hu_right : u₀ =ᵐ[volume.restrict (Ioo t₁ (t₁ + ρ))] fun _ ↦ -s)
    (hE : ∀ n, criticalEnergyOn W a (δ (ε n)) (ε n) (t₁ - ρ) (t₁ + ρ) (u n) ≤ (C : EReal))
    (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8))
    (hθ' : effScaleExponent lam₀ < θ') :
    ∃ (l₁ r₁ : ℕ → ℝ),
      (∀ n, Ioo (l₁ n) (r₁ n) ⊆ Ioo (t₁ - ρ) (t₁ + ρ)) ∧
      (∀ᶠ n in atTop, 0 < r₁ n - l₁ n ∧ r₁ n - l₁ n ≤ 2 * (ε n) ^ θ') ∧
      ((8 * (1 - τ) ^ 2 * (1 - θ') * kernelDiagMin a : ℝ) : EReal) ≤
        liminf (fun n ↦ criticalEnergyOn W a (δ (ε n)) (ε n) (l₁ n) (r₁ n) (u n)) atTop := by
  classical
  by_cases hθ'_ge : 1 ≤ θ'
  · refine ⟨fun n ↦ t₁ - min (ρ / 2) ((ε n) ^ θ'),
      fun n ↦ t₁ + min (ρ / 2) ((ε n) ^ θ'), ?_, ?_, ?_⟩
    · intro n
      exact Ioo_subset_Ioo (by linarith [min_le_left (ρ / 2) ((ε n) ^ θ')])
        (by linarith [min_le_left (ρ / 2) ((ε n) ^ θ')])
    · filter_upwards [hε self_mem_nhdsWithin] with n hn
      have hmin_pos : 0 < min (ρ / 2) ((ε n) ^ θ') :=
        lt_min (half_pos hρ) (Real.rpow_pos_of_pos hn θ')
      exact ⟨by linarith, by linarith [min_le_right (ρ / 2) ((ε n) ^ θ')]⟩
    · have hnonpos : 8 * (1 - τ) ^ 2 * (1 - θ') * kernelDiagMin a ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hθ'_ge))
          ha.kernelDiagMin_pos.le
      exact (EReal.coe_le_coe_iff.mpr hnonpos).trans
        (le_liminf_of_le (by isBoundedDefault)
          (Eventually.of_forall fun n ↦ criticalEnergyOn_nonneg _ _ _ _ _ _ _))
  · push Not at hθ'_ge
    have hlam_lt : lam₀ < θ' := by
      rw [effScaleExponent_def, min_lt_iff] at hθ'
      exact hθ'.resolve_right hθ'_ge.le.not_gt
    have hθ'_pos : 0 < θ' := hδ.nonneg.trans_lt hlam_lt
    let h' : ℕ → ℝ := fun n ↦ (ε n) ^ θ'
    have hh'_gt := tendsto_rpow_nhdsGT_zero hε hθ'_pos
    have hh'_pos : ∀ᶠ n in atTop, 0 < h' n := hh'_gt.eventually eventually_mem_nhdsWithin
    have hlog' := tendsto_log_rpow_div_log (θ := θ') hε
    have hK_sub : ∀ᶠ n in atTop, ∀ k ∈ centeredGridIdx ρ (h' n),
        gridOpenCell t₁ (h' n) k ⊆ Ioo (t₁ - ρ) (t₁ + ρ) := by
      filter_upwards [hh'_pos] with n hhn k hk
      exact gridOpenCell_subset_Ioo_centeredGridIdx hρ.le hhn hk
    have hpart := discretization_partition_eventually (a := a)
      (δ := fun n ↦ δ (ε n)) (x₀ := fun _ ↦ t₁)
      (K := fun n ↦ centeredGridIdx ρ (h' n)) (u := u)
      (l := t₁ - ρ) (r := t₁ + ρ) (C := C) hW hε hh'_pos hlog' hθ'_ge hK_sub
      (Eventually.of_forall fun n ↦ (hu_meas n).aemeasurable)
      (Eventually.of_forall hE) τ hτ
    have hbad := eventually_bad_index_nonempty hρ hu_meas hu_ae hs hu_left hu_right
      hh'_gt hτ hpart
    let B : ℕ → Finset ℤ := fun n ↦
      indexSetP3 τ t₁ (h' n) (u n) (centeredGridIdx ρ (h' n)) ∪
        indexSetP3Bar τ t₁ (h' n) (u n) (centeredGridIdx ρ (h' n))
    let l₁ : ℕ → ℝ := fun n ↦
      if h : (B n).Nonempty ∧ 0 < h' n then t₁ + ((B n).min' h.1 : ℝ) * h' n
      else t₁ - ρ / 2
    let r₁ : ℕ → ℝ := fun n ↦
      if h : (B n).Nonempty ∧ 0 < h' n then
        if (B n).min' h.1 ∈ indexSetP3 τ t₁ (h' n) (u n) (centeredGridIdx ρ (h' n)) then
          t₁ + (((B n).min' h.1 : ℝ) + 1) * h' n
        else t₁ + (((B n).min' h.1 : ℝ) + 2) * h' n
      else t₁ + ρ / 2
    refine ⟨l₁, r₁, ?_, ?_, ?_⟩
    · intro n
      dsimp only [l₁, r₁]
      split_ifs with h hk3
      · rw [← gridOpenCell_def]
        exact gridOpenCell_subset_Ioo_centeredGridIdx (t₁ := t₁) hρ.le h.2
          (mem_indexSetP3.mp hk3).1
      · have hkbar : (B n).min' h.1 ∈
            indexSetP3Bar τ t₁ (h' n) (u n) (centeredGridIdx ρ (h' n)) :=
          (Finset.mem_union.mp (Finset.min'_mem (B n) h.1)).resolve_left hk3
        have hk_mem := mem_indexSetP3Bar.mp hkbar
        have hk1_in : (B n).min' h.1 + 1 ∈ centeredGridIdx ρ (h' n) := by
          rcases hk_mem.2 with ⟨_, h1⟩ | ⟨_, h1⟩
          · exact (mem_indexSetP2.mp h1).1
          · exact (mem_indexSetP1.mp h1).1
        have hk_sub := gridOpenCell_subset_Ioo_centeredGridIdx (t₁ := t₁) hρ.le h.2 hk_mem.1
        have hk1_sub := gridOpenCell_subset_Ioo_centeredGridIdx (t₁ := t₁) hρ.le h.2 hk1_in
        rw [gridOpenCell_def] at hk_sub hk1_sub
        have hright : t₁ + (((B n).min' h.1 : ℝ) + 2) * h' n ≤ t₁ + ρ := by
          have hr1 := ((Ioo_subset_Ioo_iff (by push_cast; linarith)).mp hk1_sub).2
          push_cast at hr1; linarith
        exact Ioo_subset_Ioo ((Ioo_subset_Ioo_iff (by linarith)).mp hk_sub).1 hright
      · exact Ioo_subset_Ioo (by linarith) (by linarith)
    · filter_upwards [hbad, hh'_pos] with n hbn hhn
      have h : (B n).Nonempty ∧ 0 < h' n := ⟨hbn, hhn⟩
      dsimp only [l₁, r₁]
      rw [dite_eq_left h, dite_eq_left h]
      split_ifs <;> exact ⟨by linarith, by change _ ≤ 2 * h' n; linarith⟩
    · have hratio0 : Tendsto (fun n ↦ 2 * (ε n) ^ θ' / δ (ε n)) atTop (𝓝 0) := by
        simpa only [mul_zero, mul_div_assoc] using
          tendsto_const_nhds.mul (tendsto_rpow_div_oscillation_zero hε hδ hlam_lt)
      have hδ_pos : ∀ᶠ n in atTop, 0 < δ (ε n) := (hδ.tendsto_pos.comp hε) self_mem_nhdsWithin
      refine ereal_le_liminf_of_forall_lt fun η hη ↦ ?_
      have h1τ : 0 < 1 - τ := by linarith [hτ.2]
      have h1τ_pos : 0 < 8 * (1 - τ) ^ 2 := by positivity
      have h1θ'_pos : 0 < 1 - θ' := sub_pos.mpr hθ'_ge
      have hamin_pos : 0 < kernelDiagMin a := ha.kernelDiagMin_pos
      let c_scale : ℝ := 8 * (1 - τ) ^ 2 * (1 - θ')
      have hc_pos : 0 < c_scale := mul_pos h1τ_pos h1θ'_pos
      have hdiff_pos : 0 < kernelDiagMin a - η / c_scale := by
        rw [sub_pos, div_lt_iff₀ hc_pos]; dsimp [c_scale]; linarith
      let γ : ℝ := min (kernelDiagMin a / 2) ((kernelDiagMin a - η / c_scale) / 2)
      have hγ_pos : 0 < γ := lt_min (half_pos hamin_pos) (half_pos hdiff_pos)
      let α' : ℝ := kernelDiagMin a - γ
      have hα'_pos : 0 < α' := by
        dsimp [α', γ]
        linarith [min_le_left (kernelDiagMin a / 2) ((kernelDiagMin a - η / c_scale) / 2)]
      have hα'β : α' ≤ β := by dsimp [α']; linarith [ha.kernelDiagMin_le_beta]
      have hη_lt_lim : η < 8 * α' * (1 - τ) ^ 2 * (1 - θ') := by
        have hγ_le : γ ≤ (kernelDiagMin a - η / c_scale) / 2 := min_le_right _ _
        have h1 : η / c_scale < α' := by dsimp [α']; linarith
        have h2 : η < α' * c_scale := (div_lt_iff₀ hc_pos).mp h1
        dsimp [c_scale] at h2; linarith
      obtain ⟨d₀, hd₀_pos, hd₀_uc⟩ :=
        Metric.uniformContinuous_iff.mp ha.uniformContinuous γ hγ_pos
      let c_rat : ℝ := wellGapHeight W τ / (8 * β * (1 - τ) ^ 2)
      have hlim_lb : Tendsto
          (fun n ↦ 8 * α' * (1 - τ) ^ 2 / |Real.log (ε n)| *
            (Real.log (τ * τ) + |Real.log (ε n)| + Real.log (1 * h' n) + Real.log c_rat))
          atTop (𝓝 (8 * α' * (1 - τ) ^ 2 * (1 - θ'))) := by
        have hat := tendsto_abs_log_atTop hε
        have h1 : Tendsto
            (fun n ↦ (Real.log (τ * τ) + Real.log 1 + Real.log c_rat) / |Real.log (ε n)|)
            atTop (𝓝 0) := tendsto_const_nhds.div_atTop hat
        have h2 := tendsto_log_div_abs_log hε hlog'
        have h3 : Tendsto (fun n ↦ 8 * α' * (1 - τ) ^ 2 *
            (1 + (Real.log (τ * τ) + Real.log 1 + Real.log c_rat) / |Real.log (ε n)| +
              Real.log (h' n) / |Real.log (ε n)|))
            atTop (𝓝 (8 * α' * (1 - τ) ^ 2 * (1 + 0 + -θ'))) :=
          tendsto_const_nhds.mul ((tendsto_const_nhds.add h1).add h2)
        rw [show (1 : ℝ) + 0 + -θ' = 1 - θ' by ring] at h3
        refine h3.congr' ?_
        filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hh'_pos] with n hi hhi
        have hlog_ne : |Real.log (ε n)| ≠ 0 :=
          abs_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hi.1 hi.2.ne)
        rw [Real.log_mul one_ne_zero hhi.ne']
        field_simp [hlog_ne]
        ring
      filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hδ_pos, hh'_pos, hbad,
        hratio0 (Iio_mem_nhds hd₀_pos), hlim_lb (Ioi_mem_nhds hη_lt_lim)] with
          n hi hδi hhi hbi hdist_lt hlb_gt
      have h : (B n).Nonempty ∧ 0 < h' n := ⟨hbi, hhi⟩
      have hlr_eq : (l₁ n, r₁ n) =
          if (B n).min' h.1 ∈ indexSetP3 τ t₁ (h' n) (u n) (centeredGridIdx ρ (h' n)) then
            (t₁ + ((B n).min' h.1 : ℝ) * h' n, t₁ + (((B n).min' h.1 : ℝ) + 1) * h' n)
          else
            (t₁ + ((B n).min' h.1 : ℝ) * h' n, t₁ + (((B n).min' h.1 : ℝ) + 2) * h' n) := by
        dsimp only [l₁, r₁]
        rw [dite_eq_left h, dite_eq_left h]
        split_ifs <;> rfl
      have hlen_le : r₁ n - l₁ n ≤ 2 * (ε n) ^ θ' := by
        dsimp only [l₁, r₁]
        rw [dite_eq_left h, dite_eq_left h]
        change _ ≤ 2 * h' n
        split_ifs <;> linarith
      have ha_low : ∀ x ∈ Ioo (l₁ n) (r₁ n), ∀ y ∈ Ioo (l₁ n) (r₁ n),
          α' ≤ a (x / δ (ε n)) (y / δ (ε n)) := by
        intro x hx y hy
        have hxy_abs : |x - y| ≤ 2 * (ε n) ^ θ' :=
          (abs_sub_lt_iff.mpr
            ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩).le.trans hlen_le
        have hdist_prod : dist (x / δ (ε n), y / δ (ε n)) (y / δ (ε n), y / δ (ε n)) < d₀ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
            max_eq_left (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hδi]
          exact (div_le_div_of_nonneg_right hxy_abs hδi.le).trans_lt (Set.mem_Iio.mp hdist_lt)
        have hadist := hd₀_uc hdist_prod
        simp only [Function.uncurry_apply_pair, Real.dist_eq, abs_lt] at hadist
        linarith [ha.kernelDiagMin_le (y / δ (ε n))]
      have hcell_lb := bad_cell_energy_lower_bound (δ := δ (ε n)) hW hρ hτ.1 hτ.2
        hi.1 hi.2 hhi hα'_pos hα'β (hu_meas n).aemeasurable
        (Finset.min'_mem (B n) h.1) hlr_eq ha_low
      have hlb_gt' : η < 8 * α' * (1 - τ) ^ 2 / |Real.log (ε n)| *
          (Real.log (τ * τ) + |Real.log (ε n)| + Real.log (h' n) + Real.log c_rat) := by
        simpa only [mem_preimage, mem_Ioi, one_mul] using hlb_gt
      exact (EReal.coe_le_coe_iff.mpr hlb_gt'.le).trans hcell_lb

end Step1SmallScale

end Papers.arxiv_2606_08134

end
