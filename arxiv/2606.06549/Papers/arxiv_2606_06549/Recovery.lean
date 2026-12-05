module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Yin Peng, Bing-Zhao Li, "The
   uncertainty principles of random signals related to the linear canonical transform",
   arXiv:2606.06549 (v1), https://arxiv.org/abs/2606.06549. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06549.DonohoStark

/-!
# Stable Recovery of LCT-Bandlimited Random Signals from Incomplete Observations

This module formalizes Section 4, Part 2 (`\label{sec4}`, lines 1209–1546) of Jia-Yin Peng and
Bing-Zhao Li, *The uncertainty principles of random signals related to the linear canonical
transform* (`arXiv:2606.06549v1`), establishing:

* The complementary time-truncation operator `\tau_{(B_T \times T)^c} = I - \tau_{B_T \times T}`
  and the noisy observed random signal `r = \tau_{(B_T \times T)^c}(f + n)` (Definition 7).
* Uniqueness, explicit Neumann-series reconstruction
  `Q = (I - \tau_{B_T \times T}\tau_{B_U \times U})^{-1}`, noiseless recovery, and Lipschitz noise
  stability for LCT-frequency-limited random signals when
  `|U||T|P(B_T \cap B_U) < 2\pi|b|` (Theorem 3).
* Quadratic reconstruction error stability `\|f - \tilde{f}\|_{\Omega}^2 \le \delta` for
  approximate reconstructions consistent with the noisy observation `r` (Theorem 4).

## Main declarations

* `Papers.arxiv_2606_06549.compTimeLimitingOp`: orthogonal projection `\tau_{(B_T \times T)^c}`
  onto the complement of `T \times B_T`.
* `Papers.arxiv_2606_06549.noisyObservedSignal`: noisy incomplete observation
  `r = \tau_{(B_T \times T)^c}(f + n)` (Definition 7).
* `Papers.arxiv_2606_06549.lctRecoveryOperator`,
  `Papers.arxiv_2606_06549.lct_random_recovery_unique`,
  `Papers.arxiv_2606_06549.lct_random_recovery_stable_operator`,
  `Papers.arxiv_2606_06549.lct_random_recovery_noiseless`: uniqueness, Neumann-series recovery
  operator, noiseless exact recovery, and noise-stability bound (Theorem 3).
* `Papers.arxiv_2606_06549.lct_random_noisy_reconstruction_bound`: quadratic error stability
  under bounded noise and observation residual (Theorem 4).

## Source correspondence

* `elsarticle-template-num-names.tex`:
  * Definition 7: `compTimeLimitingOp`, `noisyObservedSignal`.
  * Theorem 3 (lines 1222–1374): `lct_random_recovery_unique`, `lctRecoveryOperator`,
    `lct_random_recovery_stable_operator`, `lct_random_recovery_noiseless`.
  * Theorem 4 (lines 1377–1546): `lct_random_noisy_reconstruction_bound`.

## Formalization Notes

* As noted in `DonohoStark.lean`, the operator-norm bound
  `\|\tau_{B_U \times U}\tau_{B_T \times T}\|^2 \le |U||T|P(B_T \cap B_U)/(2\pi|b|)` used in
  Theorems 3 and 4 holds when the fiber Hilbert–Schmidt norm is `P`-a.e. bounded by its
  `P`-expectation (specifically `P.real (B_T \cap B_U) = 0 \lor 1 \le P.real (B_T \cap B_U)`).
-/

public section

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace MatrixGroups NNReal Real

namespace Papers.arxiv_2606_06549

/-! ### Complementary truncation operator and noisy observation (Definition 7) -/

section Observation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The complementary time-truncation operator
`\tau_{(B_T \times T)^c} = I - \tau_{B_T \times T}` on `Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)`. -/
@[expose]
def compTimeLimitingOp (P : Measure Ω) {B_T : Set Ω} {T : Set ℝ}
    (hB_T : MeasurableSet B_T) (hT : MeasurableSet T) :
    Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) →L[ℂ] Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) :=
  ContinuousLinearMap.id ℂ _ - timeLimitingOp P hB_T hT

/-- Definitional unfolding `I - \tau_{(B_T \times T)^c} = \tau_{B_T \times T}` (line 1474). -/
theorem id_sub_compTimeLimitingOp (P : Measure Ω) {B_T : Set Ω} {T : Set ℝ}
    (hB_T : MeasurableSet B_T) (hT : MeasurableSet T) :
    ContinuousLinearMap.id ℂ _ - compTimeLimitingOp P hB_T hT = timeLimitingOp P hB_T hT := by
  dsimp only [compTimeLimitingOp]
  abel

/-- Almost-everywhere indicator action of `compTimeLimitingOp P hB_T hT` on `(T ×ˢ B_T)ᶜ`. -/
theorem compTimeLimitingOp_apply_ae (P : Measure Ω) {B_T : Set Ω} {T : Set ℝ}
    (hB_T : MeasurableSet B_T) (hT : MeasurableSet T)
    (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    ⇑(compTimeLimitingOp P hB_T hT f) =ᵐ[volume.prod P]
      (T ×ˢ B_T)ᶜ.indicator f := by
  dsimp only [compTimeLimitingOp]
  filter_upwards [Lp.coeFn_sub f (timeLimitingOp P hB_T hT f),
    timeLimitingOp_apply_ae P hB_T hT f] with p hsub hop
  rw [sub_apply, ContinuousLinearMap.id_apply, hsub, Pi.sub_apply, hop]
  by_cases hp : p ∈ T ×ˢ B_T <;> simp [hp]

/-- `compTimeLimitingOp` is nonexpansive (`‖\tau_{(B_T \times T)^c}‖ ≤ 1`). -/
theorem norm_compTimeLimitingOp_le_one (P : Measure Ω) {B_T : Set Ω} {T : Set ℝ}
    (hB_T : MeasurableSet B_T) (hT : MeasurableSet T) :
    ‖compTimeLimitingOp P hB_T hT‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
  have hae : ∀ᵐ p : ℝ × Ω ∂volume.prod P,
      ‖(compTimeLimitingOp P hB_T hT f) p‖ ≤ ‖f p‖ := by
    filter_upwards [compTimeLimitingOp_apply_ae P hB_T hT f] with p hp
    rw [hp]
    by_cases hp' : p ∈ T ×ˢ B_T <;> simp [hp']
  exact eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae

/-- Orthogonal decomposition `‖g‖² = ‖\tau_{(B_T \times T)^c} g‖² + ‖\tau_{B_T \times T} g‖²`. -/
theorem norm_sq_eq_compTimeLimitingOp_add_timeLimitingOp (P : Measure Ω)
    {B_T : Set Ω} {T : Set ℝ} (hB_T : MeasurableSet B_T) (hT : MeasurableSet T)
    (g : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    ‖g‖ ^ 2 =
      ‖compTimeLimitingOp P hB_T hT g‖ ^ 2 + ‖timeLimitingOp P hB_T hT g‖ ^ 2 := by
  let u := compTimeLimitingOp P hB_T hT g
  let v := timeLimitingOp P hB_T hT g
  have huv : u + v = g := by
    dsimp only [u, v, compTimeLimitingOp]
    simp
  have hu0 : timeLimitingOp P hB_T hT u = 0 := by
    dsimp only [u, compTimeLimitingOp]
    rw [sub_apply, ContinuousLinearMap.id_apply, map_sub,
      timeLimitingOp_apply_self, sub_self]
  have horth : ⟪u, v⟫_ℂ = 0 := by
    calc ⟪u, v⟫_ℂ
        = ⟪u, timeLimitingOp P hB_T hT g⟫_ℂ := rfl
      _ = ⟪timeLimitingOp P hB_T hT u, g⟫_ℂ := (inner_timeLimitingOp P hB_T hT u g).symm
      _ = 0 := by rw [hu0, inner_zero_left]
  have horth' : ⟪v, u⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hnorm_uv : (‖u + v‖ ^ 2 : ℂ) = ⟪u + v, u + v⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (u + v)).symm
  rw [inner_add_left, inner_add_right, inner_add_right, horth, horth',
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, huv] at hnorm_uv
  have hcomplex : ((‖g‖ ^ 2 : ℝ) : ℂ) = ((‖u‖ ^ 2 + ‖v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination hnorm_uv
  exact Complex.ofReal_injective hcomplex

/-- Observed noisy random signal `r = \tau_{(B_T \times T)^c}(f + n)` missing observations on
`T ×ˢ B_T` (Definition 7). -/
@[expose]
def noisyObservedSignal (P : Measure Ω) {B_T : Set Ω} {T : Set ℝ}
    (hB_T : MeasurableSet B_T) (hT : MeasurableSet T)
    (f n : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) :=
  compTimeLimitingOp P hB_T hT (f + n)

/-- Definitional unfolding of `noisyObservedSignal`. -/
theorem noisyObservedSignal_def (P : Measure Ω) {B_T : Set Ω} {T : Set ℝ}
    (hB_T : MeasurableSet B_T) (hT : MeasurableSet T)
    (f n : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    noisyObservedSignal P hB_T hT f n = compTimeLimitingOp P hB_T hT (f + n) :=
  rfl

/-- Almost-everywhere piecewise formula for `noisyObservedSignal` (eq. `\label{r}`):
`r(t, η) = f(t, η) + n(t, η)` for `(t, η) ∉ T ×ˢ B_T`, and `0` for `(t, η) ∈ T ×ˢ B_T`. -/
theorem noisyObservedSignal_apply_ae (P : Measure Ω) {B_T : Set Ω} {T : Set ℝ}
    (hB_T : MeasurableSet B_T) (hT : MeasurableSet T)
    [DecidablePred (· ∈ T ×ˢ B_T)]
    (f n : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    ∀ᵐ p : ℝ × Ω ∂volume.prod P,
      noisyObservedSignal P hB_T hT f n p =
        if p ∈ T ×ˢ B_T then 0 else f p + n p := by
  filter_upwards [compTimeLimitingOp_apply_ae P hB_T hT (f + n), Lp.coeFn_add f n] with p hp hadd
  rw [noisyObservedSignal_def, hp]
  by_cases hp' : p ∈ T ×ˢ B_T
  · simp [hp']
  · rw [Set.indicator_of_mem (Set.mem_compl hp'), ite_eq_right_iff.mpr fun h ↦ absurd h hp']
    exact hadd

end Observation

/-! ### Operator norm symmetry and Neumann-series recovery operator -/

section RecoveryOperators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Symmetry of operator norms for the two self-adjoint projections:
`‖\tau_{B_T \times T} \tau_{B_U \times U}‖ = ‖\tau_{B_U \times U} \tau_{B_T \times T}‖`
(line 1288). -/
theorem opNorm_timeLimiting_comp_lctFreqLimiting_eq
    (P : Measure Ω) [SigmaFinite P] (A : SL(2, ℝ))
    {B_T B_U : Set Ω} (hB_T : MeasurableSet B_T) (hB_U : MeasurableSet B_U)
    {T U : Set ℝ} (hT : MeasurableSet T) (hU : MeasurableSet U) :
    ‖(timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU)‖ =
      ‖(lctFreqLimitingOp P A hB_U hU).comp (timeLimitingOp P hB_T hT)‖ := by
  let P_T := timeLimitingOp P hB_T hT
  let P_U := lctFreqLimitingOp P A hB_U hU
  have hle : ∀ (X Y : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) →L[ℂ]
      Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)),
      (∀ u v, ⟪X u, v⟫_ℂ = ⟪u, X v⟫_ℂ) →
      (∀ u v, ⟪Y u, v⟫_ℂ = ⟪u, Y v⟫_ℂ) →
      ‖X.comp Y‖ ≤ ‖Y.comp X‖ := fun X Y hX hY ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    rw [ContinuousLinearMap.comp_apply]
    rcases eq_or_lt_of_le (norm_nonneg (X (Y f))) with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · have hinner : ⟪X (Y f), X (Y f)⟫_ℂ = ⟪f, Y (X (X (Y f)))⟫_ℂ := by
        rw [hX (Y f) (X (Y f)), hY f (X (X (Y f)))]
      have hsq : ‖X (Y f)‖ ^ 2 ≤ ‖f‖ * (‖Y.comp X‖ * ‖X (Y f)‖) := by
        have hre : ‖X (Y f)‖ ^ 2 = Complex.re ⟪f, Y (X (X (Y f)))⟫_ℂ := by
          rw [← hinner, inner_self_eq_norm_sq_to_K]
          norm_cast
        calc ‖X (Y f)‖ ^ 2
            = Complex.re ⟪f, Y (X (X (Y f)))⟫_ℂ := hre
          _ ≤ ‖⟪f, Y (X (X (Y f)))⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖f‖ * ‖Y (X (X (Y f)))‖ := norm_inner_le_norm _ _
          _ ≤ ‖f‖ * (‖Y.comp X‖ * ‖X (Y f)‖) :=
              mul_le_mul_of_nonneg_left
                (ContinuousLinearMap.le_opNorm (Y.comp X) (X (Y f))) (norm_nonneg _)
      have hsq' : ‖X (Y f)‖ * ‖X (Y f)‖ ≤ (‖Y.comp X‖ * ‖f‖) * ‖X (Y f)‖ := by
        nlinarith
      exact le_of_mul_le_mul_right hsq' hpos
  exact le_antisymm
    (hle P_T P_U (inner_timeLimitingOp P hB_T hT) (inner_lctFreqLimitingOp P A hB_U hU))
    (hle P_U P_T (inner_lctFreqLimitingOp P A hB_U hU) (inner_timeLimitingOp P hB_T hT))

/-- Strict operator-norm contraction `‖\tau_{B_T \times T} \tau_{B_U \times U}‖ < 1` under the
recovery condition `|U| |T| P(B_T \cap B_U) < 2\pi |b|`. -/
theorem opNorm_timeLimiting_comp_lctFreqLimiting_lt_one
    (P : Measure Ω) [SigmaFinite P] {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {B_T B_U : Set Ω} (hB_T : MeasurableSet B_T) (hB_U : MeasurableSet B_U)
    {T U : Set ℝ} (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hT_fin : volume T < ⊤) (hU_fin : volume U < ⊤)
    (hB_fin : P (B_T ∩ B_U) < ⊤)
    (hB_ge : P.real (B_T ∩ B_U) = 0 ∨ 1 ≤ P.real (B_T ∩ B_U))
    (hcond : volume.real U * volume.real T * P.real (B_T ∩ B_U) < 2 * Real.pi * |A 0 1|) :
    ‖(timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU)‖ < 1 := by
  have hden : 0 < 2 * Real.pi * |A 0 1| := by positivity
  have hfrac_lt :
      (volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |A 0 1|) < 1 := by
    rw [div_lt_one hden]
    exact hcond
  have hsq :
      ‖(timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU)‖ ^ 2 < 1 := by
    rw [opNorm_timeLimiting_comp_lctFreqLimiting_eq]
    exact (opNorm_sq_lctFreqLimiting_comp_timeLimiting
      P hb hB_U hU hU_fin hB_T hT hT_fin hB_fin hB_ge).trans_lt hfrac_lt
  nlinarith [norm_nonneg ((timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU))]

/-- Explicit Neumann-series recovery operator
`Q = (I - \tau_{B_T \times T} \tau_{B_U \times U})^{-1}` constructed via `Units.oneSub`
(eq. `(1303)`). -/
@[expose]
def lctRecoveryOperator
    (P : Measure Ω) [SigmaFinite P] {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {B_T B_U : Set Ω} (hB_T : MeasurableSet B_T) (hB_U : MeasurableSet B_U)
    {T U : Set ℝ} (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hT_fin : volume T < ⊤) (hU_fin : volume U < ⊤)
    (hB_fin : P (B_T ∩ B_U) < ⊤)
    (hB_ge : P.real (B_T ∩ B_U) = 0 ∨ 1 ≤ P.real (B_T ∩ B_U))
    (hcond : volume.real U * volume.real T * P.real (B_T ∩ B_U) < 2 * Real.pi * |A 0 1|) :
    Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) →L[ℂ] Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) :=
  ((Units.oneSub ((timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU))
    (opNorm_timeLimiting_comp_lctFreqLimiting_lt_one
      P hb hB_T hB_U hT hU hT_fin hU_fin hB_fin hB_ge hcond))⁻¹ :
        (Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) →L[ℂ] Lp (α := ℝ × Ω) ℂ 2 (volume.prod P))ˣ)

/-- Left inverse identity `Q (I - \tau_{B_T \times T} \tau_{B_U \times U}) = I`. -/
theorem lctRecoveryOperator_comp_one_sub
    (P : Measure Ω) [SigmaFinite P] {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {B_T B_U : Set Ω} (hB_T : MeasurableSet B_T) (hB_U : MeasurableSet B_U)
    {T U : Set ℝ} (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hT_fin : volume T < ⊤) (hU_fin : volume U < ⊤)
    (hB_fin : P (B_T ∩ B_U) < ⊤)
    (hB_ge : P.real (B_T ∩ B_U) = 0 ∨ 1 ≤ P.real (B_T ∩ B_U))
    (hcond : volume.real U * volume.real T * P.real (B_T ∩ B_U) < 2 * Real.pi * |A 0 1|) :
    (lctRecoveryOperator P hb hB_T hB_U hT hU hT_fin hU_fin hB_fin hB_ge hcond).comp
      (ContinuousLinearMap.id ℂ _ -
        (timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU)) =
      ContinuousLinearMap.id ℂ _ := by
  let u := Units.oneSub ((timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU))
    (opNorm_timeLimiting_comp_lctFreqLimiting_lt_one
      P hb hB_T hB_U hT hU hT_fin hU_fin hB_fin hB_ge hcond)
  change ((u⁻¹ :
    (Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) →L[ℂ] Lp (α := ℝ × Ω) ℂ 2 (volume.prod P))ˣ) :
      Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) →L[ℂ] Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) *
    (u : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) →L[ℂ] Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) = 1
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- Operator-norm bound for the Neumann-series recovery operator `Q`:
`‖Q‖ ≤ (1 - \sqrt{(|U| |T| P(B_T \cap B_U)) / (2\pi |b|)})⁻¹` (eqs. `(1348)`–`(1371)`). -/
theorem norm_lctRecoveryOperator_le
    (P : Measure Ω) [SigmaFinite P] {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {B_T B_U : Set Ω} (hB_T : MeasurableSet B_T) (hB_U : MeasurableSet B_U)
    {T U : Set ℝ} (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hT_fin : volume T < ⊤) (hU_fin : volume U < ⊤)
    (hB_fin : P (B_T ∩ B_U) < ⊤)
    (hB_ge : P.real (B_T ∩ B_U) = 0 ∨ 1 ≤ P.real (B_T ∩ B_U))
    (hcond : volume.real U * volume.real T * P.real (B_T ∩ B_U) < 2 * Real.pi * |A 0 1|) :
    ‖lctRecoveryOperator P hb hB_T hB_U hT hU hT_fin hU_fin hB_fin hB_ge hcond‖ ≤
      (1 - Real.sqrt
        ((volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |A 0 1|)))⁻¹ := by
  let K := (timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU)
  have hK_lt : ‖K‖ < 1 := opNorm_timeLimiting_comp_lctFreqLimiting_lt_one
    P hb hB_T hB_U hT hU hT_fin hU_fin hB_fin hB_ge hcond
  have hpow_le : ∀ n : ℕ, ‖K ^ n‖ ≤ ‖K‖ ^ n := by
    intro n
    induction n with
    | zero =>
        rw [pow_zero, pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    | succ n ih =>
        rw [pow_succ, pow_succ]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right ih (norm_nonneg K))
  have hsum_norm : Summable (fun n : ℕ ↦ ‖K ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow_le
      (summable_geometric_of_lt_one (norm_nonneg K) hK_lt)
  have hQ_le_geom :
      ‖lctRecoveryOperator P hb hB_T hB_U hT hU hT_fin hU_fin hB_fin hB_ge hcond‖ ≤
        (1 - ‖K‖)⁻¹ := by
    change ‖∑' n : ℕ, K ^ n‖ ≤ (1 - ‖K‖)⁻¹
    calc ‖∑' n : ℕ, K ^ n‖
        ≤ ∑' n : ℕ, ‖K ^ n‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, ‖K‖ ^ n :=
          hsum_norm.tsum_le_tsum hpow_le (summable_geometric_of_lt_one (norm_nonneg K) hK_lt)
      _ = (1 - ‖K‖)⁻¹ :=
          tsum_geometric_of_lt_one (norm_nonneg K) hK_lt
  have hK_le_sqrt :
      ‖K‖ ≤ Real.sqrt
        ((volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |A 0 1|)) := by
    rw [Real.le_sqrt (norm_nonneg K) (by positivity)]
    dsimp only [K]
    rw [opNorm_timeLimiting_comp_lctFreqLimiting_eq]
    exact opNorm_sq_lctFreqLimiting_comp_timeLimiting
      P hb hB_U hU hU_fin hB_T hT hT_fin hB_fin hB_ge
  have hden : 0 < 2 * Real.pi * |A 0 1| := by positivity
  have hsqrt_lt :
      Real.sqrt
        ((volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |A 0 1|)) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hden]
    exact hcond
  have h1_sub_pos :
      0 < 1 - Real.sqrt
        ((volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |A 0 1|)) := by
    linarith
  exact hQ_le_geom.trans (inv_anti₀ h1_sub_pos (by linarith))

end RecoveryOperators

/-! ### Theorems 3 and 4: Uniqueness, stable recovery, and noisy reconstruction bound -/

section RecoveryTheorems

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Theorem 3, Part 1 (Uniqueness, lines 1244–1283): if `|U| |T| P(B_T \cap B_U) < 2\pi |b|` with
`b \ne 0`, then two LCT-frequency-limited random signals `f, f'` on `U ×ˢ B_U` that agree on
`(T ×ˢ B_T)ᶜ` are equal in `Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)`. -/
theorem lct_random_recovery_unique
    (P : Measure Ω) [SigmaFinite P] {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {B_T B_U : Set Ω} (hB_T : MeasurableSet B_T) (hB_U : MeasurableSet B_U)
    {T U : Set ℝ} (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hT_fin : volume T < ⊤) (hU_fin : volume U < ⊤)
    (hB_fin : P (B_T ∩ B_U) < ⊤)
    (hB_ge : P.real (B_T ∩ B_U) = 0 ∨ 1 ≤ P.real (B_T ∩ B_U))
    (hcond : volume.real U * volume.real T * P.real (B_T ∩ B_U) < 2 * Real.pi * |A 0 1|)
    {f f' : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)}
    (hf_lim : IsLCTFreqLimited P A B_U U f)
    (hf'_lim : IsLCTFreqLimited P A B_U U f')
    (h_obs : compTimeLimitingOp P hB_T hT f = compTimeLimitingOp P hB_T hT f') :
    f = f' := by
  by_contra hne
  let l := f - f'
  have hl_ne : l ≠ 0 := sub_ne_zero.mpr hne
  have hl_norm_ne : ‖l‖ ≠ 0 := norm_ne_zero_iff.mpr hl_ne
  have hl_time : timeLimitingOp P hB_T hT l = l := by
    have hcomp0 : compTimeLimitingOp P hB_T hT l = 0 := by
      dsimp only [l]
      rw [map_sub, h_obs, sub_self]
    have h1 := congrArg (fun M ↦ M l) (id_sub_compTimeLimitingOp P hB_T hT)
    simpa [hcomp0] using h1.symm
  have hl_freq : lctFreqLimitingOp P A hB_U hU l = l := by
    dsimp only [l]
    rw [map_sub, (isLCTFreqLimited_iff_lctFreqLimitingOp_eq P A hB_U hU f).mp hf_lim,
      (isLCTFreqLimited_iff_lctFreqLimitingOp_eq P A hB_U hU f').mp hf'_lim]
  let g := (‖l‖⁻¹ : ℂ) • l
  have hg_norm : ‖g‖ = 1 := by
    dsimp only [g]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg l), inv_mul_cancel₀ hl_norm_ne]
  have hg_T : IsTimeConcentrated P B_T T 0 g := by
    refine ⟨g, (isTimeLimited_iff_timeLimitingOp_eq P hB_T hT g).mpr ?_, by simp⟩
    dsimp only [g]
    rw [map_smul, hl_time]
  have hg_U : IsLCTFreqConcentrated P A B_U U 0 g := by
    refine ⟨randomLCTLIE P A g, ?_, by simp⟩
    have hg_fix : lctFreqLimitingOp P A hB_U hU g = g := by
      dsimp only [g]
      rw [map_smul, hl_freq]
    exact (isLCTFreqLimited_iff_lctFreqLimitingOp_eq P A hB_U hU g).mpr hg_fix
  have hdsup := lct_random_donoho_stark P hb hB_T hB_U hB_fin hB_ge hT hU hT_fin hU_fin
    (by norm_num) hg_norm hg_T hg_U
  have hden : 0 < 2 * Real.pi * |A 0 1| := by positivity
  rw [sub_zero, sub_zero, one_pow, ge_iff_le, le_div_iff₀ hden, one_mul] at hdsup
  linarith

/-- Theorem 3, Part 2 (Explicit recovery operator & stability, lines 1285–1374): for any
LCT-frequency-limited signal `f` on `U ×ˢ B_U` and noisy observation
`r = \tau_{(B_T \times T)^c}(f + n)`, the Neumann-series operator
`Q = lctRecoveryOperator ... = (I - \tau_{B_T \times T} \tau_{B_U \times U})^{-1}` satisfies
`f - Q r = - Q (\tau_{(B_T \times T)^c} n)` and
`‖f - Q r‖ ≤ (1 - \sqrt{(|U| |T| P(B_T \cap B_U)) / (2\pi |b|)})⁻¹ * ‖n‖`. -/
theorem lct_random_recovery_stable_operator
    (P : Measure Ω) [SigmaFinite P] {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {B_T B_U : Set Ω} (hB_T : MeasurableSet B_T) (hB_U : MeasurableSet B_U)
    {T U : Set ℝ} (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hT_fin : volume T < ⊤) (hU_fin : volume U < ⊤)
    (hB_fin : P (B_T ∩ B_U) < ⊤)
    (hB_ge : P.real (B_T ∩ B_U) = 0 ∨ 1 ≤ P.real (B_T ∩ B_U))
    (hcond : volume.real U * volume.real T * P.real (B_T ∩ B_U) < 2 * Real.pi * |A 0 1|)
    {f n : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)}
    (hf_lim : IsLCTFreqLimited P A B_U U f) :
    let Q := lctRecoveryOperator P hb hB_T hB_U hT hU hT_fin hU_fin hB_fin hB_ge hcond
    let r := noisyObservedSignal P hB_T hT f n
    f - Q r = -Q (compTimeLimitingOp P hB_T hT n) ∧
      ‖f - Q r‖ ≤
        (1 - Real.sqrt
          ((volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |A 0 1|)))⁻¹ *
          ‖n‖ := by
  intro Q r
  have hf_fix : lctFreqLimitingOp P A hB_U hU f = f :=
    (isLCTFreqLimited_iff_lctFreqLimitingOp_eq P A hB_U hU f).mp hf_lim
  have hcomp_f :
      compTimeLimitingOp P hB_T hT f =
        ((ContinuousLinearMap.id ℂ (Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) -
          (timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU)) f) := by
    dsimp only [compTimeLimitingOp]
    rw [sub_apply, ContinuousLinearMap.id_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, hf_fix]
  have hQf : Q (compTimeLimitingOp P hB_T hT f) = f := by
    rw [hcomp_f]
    have hcomp := congrArg (fun M ↦ M f)
      (lctRecoveryOperator_comp_one_sub P hb hB_T hB_U hT hU hT_fin hU_fin hB_fin hB_ge hcond)
    simpa [Q] using hcomp
  have hsub_eq : f - Q r = -Q (compTimeLimitingOp P hB_T hT n) := by
    dsimp only [r, noisyObservedSignal]
    rw [map_add, map_add, hQf]
    abel
  refine ⟨hsub_eq, ?_⟩
  rw [hsub_eq, norm_neg]
  calc ‖Q (compTimeLimitingOp P hB_T hT n)‖
      ≤ ‖Q‖ * ‖compTimeLimitingOp P hB_T hT n‖ := ContinuousLinearMap.le_opNorm Q _
    _ ≤ ‖Q‖ * (1 * ‖n‖) :=
        mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ n).trans
            (mul_le_mul_of_nonneg_right (norm_compTimeLimitingOp_le_one P hB_T hT)
              (norm_nonneg n)))
          (norm_nonneg Q)
    _ = ‖Q‖ * ‖n‖ := by rw [one_mul]
    _ ≤ (1 - Real.sqrt
          ((volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |A 0 1|)))⁻¹ *
          ‖n‖ :=
        mul_le_mul_of_nonneg_right
          (norm_lctRecoveryOperator_le P hb hB_T hB_U hT hU hT_fin hU_fin hB_fin hB_ge hcond)
          (norm_nonneg n)

/-- Theorem 3, Part 3 (Noiseless exact recovery): when `n = 0`,
`lctRecoveryOperator ... (compTimeLimitingOp P hB_T hT f) = f`. -/
theorem lct_random_recovery_noiseless
    (P : Measure Ω) [SigmaFinite P] {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {B_T B_U : Set Ω} (hB_T : MeasurableSet B_T) (hB_U : MeasurableSet B_U)
    {T U : Set ℝ} (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hT_fin : volume T < ⊤) (hU_fin : volume U < ⊤)
    (hB_fin : P (B_T ∩ B_U) < ⊤)
    (hB_ge : P.real (B_T ∩ B_U) = 0 ∨ 1 ≤ P.real (B_T ∩ B_U))
    (hcond : volume.real U * volume.real T * P.real (B_T ∩ B_U) < 2 * Real.pi * |A 0 1|)
    {f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)}
    (hf_lim : IsLCTFreqLimited P A B_U U f) :
    lctRecoveryOperator P hb hB_T hB_U hT hU hT_fin hU_fin hB_fin hB_ge hcond
      (compTimeLimitingOp P hB_T hT f) = f := by
  have h := (lct_random_recovery_stable_operator P hb hB_T hB_U hT hU hT_fin hU_fin hB_fin hB_ge
    hcond (n := 0) hf_lim).1
  dsimp only [noisyObservedSignal] at h
  rw [add_zero, map_zero, map_zero, neg_zero, sub_eq_zero] at h
  exact h.symm

/-- Theorem 4 (lines 1377–1546): quadratic reconstruction stability under noisy observations.
If `|U| |T| P(B_T \cap B_U) < 2\pi |b|` (`b \ne 0`), both `f` and `\tilde{f}` are
LCT-frequency-limited on `U ×ˢ B_U`, and both `‖n‖²` and
`‖r - \tau_{(B_T \times T)^c}\tilde{f}‖²` are bounded by
`(1 - |U| |T| P(B_T \cap B_U) / (2\pi |b|)) (\delta / 4)`, then
`‖f - \tilde{f}‖² ≤ \delta`. -/
theorem lct_random_noisy_reconstruction_bound
    (P : Measure Ω) [SigmaFinite P] {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {B_T B_U : Set Ω} (hB_T : MeasurableSet B_T) (hB_U : MeasurableSet B_U)
    {T U : Set ℝ} (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hT_fin : volume T < ⊤) (hU_fin : volume U < ⊤)
    (hB_fin : P (B_T ∩ B_U) < ⊤)
    (hB_ge : P.real (B_T ∩ B_U) = 0 ∨ 1 ≤ P.real (B_T ∩ B_U))
    (hcond : volume.real U * volume.real T * P.real (B_T ∩ B_U) < 2 * Real.pi * |A 0 1|)
    {f f_tilde n : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)} {δ : ℝ}
    (hf_lim : IsLCTFreqLimited P A B_U U f)
    (hf_tilde_lim : IsLCTFreqLimited P A B_U U f_tilde)
    (hn_bound : ‖n‖ ^ 2 ≤
      (1 - (volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |A 0 1|)) *
        (δ / 4))
    (hobs_bound :
      ‖noisyObservedSignal P hB_T hT f n - compTimeLimitingOp P hB_T hT f_tilde‖ ^ 2 ≤
        (1 - (volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |A 0 1|)) *
          (δ / 4)) :
    ‖f - f_tilde‖ ^ 2 ≤ δ := by
  let κ : ℝ := (volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |A 0 1|)
  have hden : 0 < 2 * Real.pi * |A 0 1| := by positivity
  have hκ_lt : κ < 1 := by
    dsimp only [κ]
    rw [div_lt_one hden]
    exact hcond
  have h1_sub_pos : 0 < 1 - κ := sub_pos.mpr hκ_lt
  have hdecomp : ‖f - f_tilde‖ ^ 2 =
      ‖compTimeLimitingOp P hB_T hT (f - f_tilde)‖ ^ 2 +
        ‖timeLimitingOp P hB_T hT (f - f_tilde)‖ ^ 2 :=
    norm_sq_eq_compTimeLimitingOp_add_timeLimitingOp P hB_T hT (f - f_tilde)
  have hfirst : ‖compTimeLimitingOp P hB_T hT (f - f_tilde)‖ ^ 2 ≤ (1 - κ) * δ := by
    have hsplit : compTimeLimitingOp P hB_T hT (f - f_tilde) =
        (noisyObservedSignal P hB_T hT f n - compTimeLimitingOp P hB_T hT f_tilde) -
          compTimeLimitingOp P hB_T hT n := by
      dsimp only [noisyObservedSignal]
      rw [map_sub, map_add]
      abel
    have hcomp_n_le : ‖compTimeLimitingOp P hB_T hT n‖ ≤ ‖n‖ := by
      calc ‖compTimeLimitingOp P hB_T hT n‖
          ≤ ‖compTimeLimitingOp P hB_T hT‖ * ‖n‖ := ContinuousLinearMap.le_opNorm _ n
        _ ≤ 1 * ‖n‖ :=
            mul_le_mul_of_nonneg_right (norm_compTimeLimitingOp_le_one P hB_T hT) (norm_nonneg n)
        _ = ‖n‖ := one_mul _
    have htri : ‖compTimeLimitingOp P hB_T hT (f - f_tilde)‖ ≤
        ‖noisyObservedSignal P hB_T hT f n - compTimeLimitingOp P hB_T hT f_tilde‖ + ‖n‖ := by
      calc ‖compTimeLimitingOp P hB_T hT (f - f_tilde)‖
          = ‖(noisyObservedSignal P hB_T hT f n - compTimeLimitingOp P hB_T hT f_tilde) -
              compTimeLimitingOp P hB_T hT n‖ := congrArg (‖·‖) hsplit
        _ ≤ ‖noisyObservedSignal P hB_T hT f n - compTimeLimitingOp P hB_T hT f_tilde‖ +
              ‖compTimeLimitingOp P hB_T hT n‖ := norm_sub_le _ _
        _ ≤ ‖noisyObservedSignal P hB_T hT f n - compTimeLimitingOp P hB_T hT f_tilde‖ +
              ‖n‖ := by linarith
    set a := ‖noisyObservedSignal P hB_T hT f n - compTimeLimitingOp P hB_T hT f_tilde‖
    set b := ‖n‖
    have ha_nonneg : 0 ≤ a := norm_nonneg _
    have hb_nonneg : 0 ≤ b := norm_nonneg _
    have hsq1 : ‖compTimeLimitingOp P hB_T hT (f - f_tilde)‖ ^ 2 ≤ (a + b) ^ 2 := by
      nlinarith [norm_nonneg (compTimeLimitingOp P hB_T hT (f - f_tilde))]
    have hsq2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
      nlinarith [sq_nonneg (a - b)]
    have hab_sum : a ^ 2 + b ^ 2 ≤ (1 - κ) * (δ / 2) := by
      have h1 : a ^ 2 ≤ (1 - κ) * (δ / 4) := hobs_bound
      have h2 : b ^ 2 ≤ (1 - κ) * (δ / 4) := hn_bound
      linarith
    linarith
  have hsecond : ‖timeLimitingOp P hB_T hT (f - f_tilde)‖ ^ 2 ≤ κ * ‖f - f_tilde‖ ^ 2 := by
    have hfix : lctFreqLimitingOp P A hB_U hU (f - f_tilde) = f - f_tilde := by
      rw [map_sub, (isLCTFreqLimited_iff_lctFreqLimitingOp_eq P A hB_U hU f).mp hf_lim,
        (isLCTFreqLimited_iff_lctFreqLimitingOp_eq P A hB_U hU f_tilde).mp hf_tilde_lim]
    have heq : timeLimitingOp P hB_T hT (f - f_tilde) =
        ((timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU)) (f - f_tilde) := by
      rw [ContinuousLinearMap.comp_apply, hfix]
    have hnorm : ‖timeLimitingOp P hB_T hT (f - f_tilde)‖ ≤
        ‖(timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU)‖ * ‖f - f_tilde‖ := by
      rw [heq]
      exact ContinuousLinearMap.le_opNorm _ _
    have hsq : ‖timeLimitingOp P hB_T hT (f - f_tilde)‖ ^ 2 ≤
        ‖(timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU)‖ ^ 2 *
          ‖f - f_tilde‖ ^ 2 := by
      have h1 := mul_self_le_mul_self (norm_nonneg _) hnorm
      calc ‖timeLimitingOp P hB_T hT (f - f_tilde)‖ ^ 2
          = ‖timeLimitingOp P hB_T hT (f - f_tilde)‖ *
              ‖timeLimitingOp P hB_T hT (f - f_tilde)‖ := sq _
        _ ≤ (‖(timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU)‖ *
              ‖f - f_tilde‖) *
            (‖(timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU)‖ *
              ‖f - f_tilde‖) := h1
        _ = ‖(timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU)‖ ^ 2 *
              ‖f - f_tilde‖ ^ 2 := by ring
    have hop_le :
        ‖(timeLimitingOp P hB_T hT).comp (lctFreqLimitingOp P A hB_U hU)‖ ^ 2 ≤ κ := by
      rw [opNorm_timeLimiting_comp_lctFreqLimiting_eq]
      exact opNorm_sq_lctFreqLimiting_comp_timeLimiting
        P hb hB_U hU hU_fin hB_T hT hT_fin hB_fin hB_ge
    exact hsq.trans (mul_le_mul_of_nonneg_right hop_le (sq_nonneg _))
  have hlin : (1 - κ) * ‖f - f_tilde‖ ^ 2 ≤ (1 - κ) * δ := by
    nlinarith
  exact le_of_mul_le_mul_left hlin h1_sub_pos

/-- Counterexample showing that the unconditioned bound
`\|\tau_{B_U \times U} \tau_{B_T \times T}\|^2 \le |U| |T| P(B_T \cap B_U) / (2\pi |b|)`
(eq. `\label{th3}`) fails when `0 < P(B_T \cap B_U) < 1`: on `Ω = Bool` with
`P({true}) = 1 / 1000`, `P({false}) = 999 / 1000`, `B_T = B_U = {true}`, `T = U = (0, 1/2]`, and
`A = fourierMatrix`, we have
`‖\tau_{B_U \times U} \tau_{B_T \times T}‖^2 ≥ 1 / (32\pi) > 1 / (8000\pi)`. -/
theorem opNorm_lctFreqLimiting_comp_timeLimiting_counterexample_of_partial_prob :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P),
      let A := Matrix.SpecialLinearGroup.fourierMatrix
      let B : Set Bool := {true}
      let I : Set ℝ := Set.Ioc (0 : ℝ) (1 / 2)
      have hB : MeasurableSet B := measurableSet_singleton true
      have hI : MeasurableSet I := measurableSet_Ioc
      (volume.real I * volume.real I * P.real (B ∩ B)) / (2 * Real.pi * |A 0 1|) <
        ‖(lctFreqLimitingOp P A hB hI).comp (timeLimitingOp P hB hI)‖ ^ 2 := by
  let P : Measure Bool :=
    (1 / 1000 : ℝ≥0∞) • Measure.dirac true + (999 / 1000 : ℝ≥0∞) • Measure.dirac false
  have hP_univ : P Set.univ = 1 := by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
      Pi.one_apply, smul_eq_mul]
    have hnn : (((1 / 1000 : ℝ≥0) * 1 + 999 / 1000 * 1 : ℝ≥0) : ℝ≥0∞) = (1 : ℝ≥0) :=
      ENNReal.coe_inj.mpr (by norm_num)
    simpa using hnn
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  refine ⟨P, hP_prob, ?_⟩
  dsimp only
  let A := Matrix.SpecialLinearGroup.fourierMatrix
  let B : Set Bool := {true}
  let I : Set ℝ := Set.Ioc (0 : ℝ) (1 / 2)
  have hB : MeasurableSet B := measurableSet_singleton true
  have hI : MeasurableSet I := measurableSet_Ioc
  have hI_vol : volume I = (1 / 2 : ℝ≥0∞) := by
    simp [I, Real.volume_Ioc]
  let u : Lp (α := ℝ) ℂ 2 volume :=
    indicatorConstLp (α := ℝ) 2 hI (by simp [hI_vol]) ((Real.sqrt 2 : ℝ) : ℂ)
  let v : Lp (α := Bool) ℂ 2 P :=
    indicatorConstLp (α := Bool) 2 hB (measure_ne_top P B) ((Real.sqrt 1000 : ℝ) : ℂ)
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    have hpow : volume.real I ^ (1 / (2 : ℝ≥0∞).toReal) = (Real.sqrt 2)⁻¹ := by
      simp only [Measure.real, hI_vol, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
        Real.sqrt_eq_rpow]
      rw [one_div, Real.inv_rpow (by norm_num)]
    rw [hpow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_pow]
  have hP_B : P B = (1 / 1000 : ℝ≥0∞) := by
    simp [P, B]
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    have hpow : P.real B ^ (1 / (2 : ℝ≥0∞).toReal) = (Real.sqrt 1000)⁻¹ := by
      simp only [Measure.real, hP_B, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
        Real.sqrt_eq_rpow]
      rw [one_div, Real.inv_rpow (by norm_num)]
    rw [hpow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_pow]
  let f := prodLp P u v
  have hf_norm : ‖f‖ = 1 := by
    have hsq : ‖f‖ ^ 2 = 1 := by
      rw [norm_prodLp_sq, hu_sq, hv_sq, mul_one]
    nlinarith [norm_nonneg f]
  have hf_time : timeLimitingOp P hB hI f = f := by
    apply Lp.ext
    filter_upwards [timeLimitingOp_apply_ae P hB hI f, coeFn_prodLp P u v,
      Measure.quasiMeasurePreserving_fst.ae
        (indicatorConstLp_coeFn (α := ℝ) (p := 2) (hs := hI) (hμs := by simp [hI_vol])
          (c := ((Real.sqrt 2 : ℝ) : ℂ))),
      Measure.quasiMeasurePreserving_snd.ae
        (indicatorConstLp_coeFn (α := Bool) (p := 2) (hs := hB) (hμs := measure_ne_top P B)
          (c := ((Real.sqrt 1000 : ℝ) : ℂ)))] with p hp hprod hu_fn hv_fn
    rw [hp]
    by_cases hp' : p ∈ I ×ˢ B
    · simp [hp']
    · rw [Set.indicator_of_notMem hp', hprod]
      dsimp only [u, v]
      rw [hu_fn, hv_fn]
      rcases not_and_or.mp (mt Set.mem_prod.mpr hp') with ht | hη
      · simp [ht]
      · simp [hη]
  let Q := (lctFreqLimitingOp P A hB hI).comp (timeLimitingOp P hB hI)
  have hQf_eq : Q f =
      (randomLCTLIE P A).symm (prodLp P
        ((Lp.memLp (MeasureTheory.lct1DLIE A u)).indicator hI.nullMeasurableSet |>.toLp _) v) := by
    have h1 : Q f = lctFreqLimitingOp P A hB hI f := by
      dsimp only [Q]
      rw [ContinuousLinearMap.comp_apply, hf_time]
    rw [h1, lctFreqLimitingOp_apply]
    congr 1
    apply Lp.ext
    rw [randomLCTLIE_prodLp]
    filter_upwards [timeLimitingOp_apply_ae P hB hI (prodLp P (MeasureTheory.lct1DLIE A u) v),
      coeFn_prodLp P (MeasureTheory.lct1DLIE A u) v,
      coeFn_prodLp P
        ((Lp.memLp (MeasureTheory.lct1DLIE A u)).indicator hI.nullMeasurableSet |>.toLp _) v,
      Measure.quasiMeasurePreserving_fst.ae
        ((Lp.memLp (MeasureTheory.lct1DLIE A u)).indicator hI.nullMeasurableSet).coeFn_toLp,
      Measure.quasiMeasurePreserving_snd.ae
        (indicatorConstLp_coeFn (α := Bool) (p := 2) (hs := hB) (hμs := measure_ne_top P B)
          (c := ((Real.sqrt 1000 : ℝ) : ℂ)))] with p hp1 hp2 hp3 hind hv_fn
    rw [hp1, hp3, hind]
    by_cases hp' : p ∈ I ×ˢ B
    · have ht : p.1 ∈ I := (Set.mem_prod.mp hp').1
      simp [hp', ht, hp2]
    · rw [Set.indicator_of_notMem hp']
      rcases not_and_or.mp (mt Set.mem_prod.mpr hp') with ht | hη
      · simp [ht]
      · dsimp only [v]
        simp [hv_fn, hη]
  have hQf_norm_sq : ‖Q f‖ ^ 2 =
      (∫ ξ in I, ‖(MeasureTheory.lct1DLIE A u) ξ‖ ^ 2 ∂volume) * ‖v‖ ^ 2 := by
    rw [hQf_eq, LinearIsometryEquiv.norm_map, norm_prodLp_sq]
    congr 1
    have hmem : MemLp (I.indicator (MeasureTheory.lct1DLIE A u)) 2 volume :=
      (Lp.memLp (MeasureTheory.lct1DLIE A u)).indicator hI.nullMeasurableSet
    let w := hmem.toLp (I.indicator (MeasureTheory.lct1DLIE A u))
    have hw_sq : ‖w‖ ^ 2 = ∫ ξ : ℝ, ‖w ξ‖ ^ 2 ∂volume := by
      have h1 : ‖w‖ ^ 2 = Complex.re ⟪w, w⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [h1, L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner w w)]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hw_sq, ← integral_indicator hI]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with ξ hξ
    rw [hξ]
    by_cases hξ' : ξ ∈ I <;> simp [hξ']
  have hu_int1 : Integrable (fun t : ℝ ↦ (u : ℝ → ℂ) t) volume := by
    have hdom : Integrable (I.indicator (fun _ : ℝ ↦ ((Real.sqrt 2 : ℝ) : ℂ))) volume :=
      (integrableOn_const (hs := by simp [hI_vol])).integrable_indicator hI
    refine hdom.congr ?_
    filter_upwards [indicatorConstLp_coeFn (α := ℝ) (p := 2) (hs := hI) (hμs := by simp [hI_vol])
      (c := ((Real.sqrt 2 : ℝ) : ℂ))] with t ht
    dsimp only [u]
    rw [ht]
  have hu_mem2 : MemLp (fun t : ℝ ↦ (u : ℝ → ℂ) t) 2 volume := Lp.memLp u
  have hu_toLp : hu_mem2.toLp (fun t : ℝ ↦ (u : ℝ → ℂ) t) = u := by
    apply Lp.ext
    exact hu_mem2.coeFn_toLp
  have hbA : A 0 1 ≠ 0 := by
    dsimp only [A]
    rw [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one]
    exact one_ne_zero
  have hae_lct : ⇑(MeasureTheory.lct1DLIE A u) =ᵐ[volume]
      fun ξ : ℝ ↦ randomLCT A (fun t _ ↦ (u : ℝ → ℂ) t) ξ () := by
    filter_upwards [coeFn_lct1DLIE_toLp_of_integrable hbA hu_int1 hu_mem2] with ξ hξ
    rw [hu_toLp] at hξ
    rw [hξ, randomLCT_apply_of_ne_zero hbA]
  have h_ptwise : ∀ ξ ∈ I,
      1 / (16 * Real.pi) ≤ ‖randomLCT A (fun t _ ↦ (u : ℝ → ℂ) t) ξ ()‖ ^ 2 := by
    intro ξ hξ
    dsimp only [A]
    rw [norm_randomLCT_fourierMatrix, randomFourierTransform_def, norm_mul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h_int_eq :
        (∫ t : ℝ, (u : ℝ → ℂ) t * Complex.exp (-(((t * ξ : ℝ) : ℂ) * Complex.I))) =
          ((Real.sqrt 2 : ℝ) : ℂ) *
            ∫ t in I, Complex.exp (-(((t * ξ : ℝ) : ℂ) * Complex.I)) := by
      rw [← integral_const_mul, ← integral_indicator hI]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (α := ℝ) (p := 2) (hs := hI) (hμs := by simp [hI_vol])
        (c := ((Real.sqrt 2 : ℝ) : ℂ))] with t ht
      dsimp only [u]
      rw [ht]
      by_cases ht' : t ∈ I <;> simp [ht', mul_comm]
    rw [h_int_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hre_ge : (1 / 4 : ℝ) ≤
        Complex.re (∫ t in I, Complex.exp (-(((t * ξ : ℝ) : ℂ) * Complex.I))) := by
      have hint_exp : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(((t * ξ : ℝ) : ℂ) * Complex.I)))
          I volume := by
        have hfin : IsFiniteMeasure (volume.restrict I) := ⟨by simp [hI_vol]⟩
        refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (.of_forall fun t ↦ ?_)
        have hneg : -(((t * ξ : ℝ) : ℂ) * Complex.I) = (((-(t * ξ) : ℝ) : ℂ) * Complex.I) := by
          rw [← neg_mul, ← Complex.ofReal_neg]
        rw [hneg, Complex.norm_exp_ofReal_mul_I]
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_exp]
      have hre_pt : ∀ t ∈ I, (1 / 2 : ℝ) ≤
          Complex.reCLM (Complex.exp (-(((t * ξ : ℝ) : ℂ) * Complex.I))) := by
        intro t ht
        rw [Complex.reCLM_apply]
        have hneg : -(((t * ξ : ℝ) : ℂ) * Complex.I) = (((-(t * ξ) : ℝ) : ℂ) * Complex.I) := by
          rw [← neg_mul, ← Complex.ofReal_neg]
        rw [hneg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        have ht0 : 0 ≤ t := le_of_lt ht.1
        have ht1 : t ≤ 1 / 2 := ht.2
        have hξ0 : 0 ≤ ξ := le_of_lt hξ.1
        have hξ1 : ξ ≤ 1 / 2 := hξ.2
        have hmul_nonneg : 0 ≤ t * ξ := mul_nonneg ht0 hξ0
        have hmul_le : t * ξ ≤ 1 / 4 := by
          calc t * ξ ≤ (1 / 2) * ξ := mul_le_mul_of_nonneg_right ht1 hξ0
            _ ≤ 1 / 4 := by linarith
        have hpi3 : (1 / 4 : ℝ) ≤ Real.pi / 3 := by linarith [Real.two_le_pi]
        have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hmul_nonneg (by linarith [Real.pi_pos])
          (hmul_le.trans hpi3)
        rwa [Real.cos_pi_div_three] at hcos
      calc (1 / 4 : ℝ)
          = ∫ _ in I, (1 / 2 : ℝ) := by
              simp [Measure.real, hI_vol]
              norm_num
        _ ≤ ∫ t in I, Complex.reCLM (Complex.exp (-(((t * ξ : ℝ) : ℂ) * Complex.I))) :=
            setIntegral_mono_on (integrableOn_const (hs := by simp [hI_vol]))
              (Complex.reCLM.integrable_comp hint_exp) hI hre_pt
    have hnorm_ge : (1 / 4 : ℝ) ≤
        ‖∫ t in I, Complex.exp (-(((t * ξ : ℝ) : ℂ) * Complex.I))‖ :=
      hre_ge.trans (Complex.re_le_norm _)
    have hsq1 : (1 / 16 : ℝ) ≤
        ‖∫ t in I, Complex.exp (-(((t * ξ : ℝ) : ℂ) * Complex.I))‖ ^ 2 := by
      nlinarith
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
    have hpi_pos : 0 < (2 * Real.pi)⁻¹ := by positivity
    calc 1 / (16 * Real.pi)
        = (2 * Real.pi)⁻¹ * (2 * (1 / 16)) := by ring
      _ ≤ (2 * Real.pi)⁻¹ * (2 * ‖∫ t in I, Complex.exp (-(((t * ξ : ℝ) : ℂ) * Complex.I))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hpi_pos.le
  have h_int_ge : 1 / (32 * Real.pi) ≤ ∫ ξ in I, ‖(MeasureTheory.lct1DLIE A u) ξ‖ ^ 2 ∂volume := by
    have hcongr : (∫ ξ in I, ‖(MeasureTheory.lct1DLIE A u) ξ‖ ^ 2 ∂volume) =
        ∫ ξ in I, ‖randomLCT A (fun t _ ↦ (u : ℝ → ℂ) t) ξ ()‖ ^ 2 ∂volume := by
      refine setIntegral_congr_ae hI ?_
      filter_upwards [hae_lct] with ξ hξ _
      rw [hξ]
    rw [hcongr]
    have hint_rhs : IntegrableOn
        (fun ξ : ℝ ↦ ‖randomLCT A (fun t _ ↦ (u : ℝ → ℂ) t) ξ ()‖ ^ 2) I volume := by
      have h1 : IntegrableOn (fun ξ : ℝ ↦ ‖(MeasureTheory.lct1DLIE A u) ξ‖ ^ 2) I volume :=
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
          (Lp.memLp (MeasureTheory.lct1DLIE A u))).integrableOn
      refine h1.congr_fun_ae ?_
      filter_upwards [ae_restrict_of_ae hae_lct] with ξ hξ
      rw [hξ]
    calc 1 / (32 * Real.pi)
        = ∫ _ in I, (1 / (16 * Real.pi)) := by
            simp only [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
              smul_eq_mul, Measure.real, hI_vol, ENNReal.toReal_div, ENNReal.toReal_one,
              ENNReal.toReal_ofNat]
            ring
      _ ≤ ∫ ξ in I, ‖randomLCT A (fun t _ ↦ (u : ℝ → ℂ) t) ξ ()‖ ^ 2 ∂volume :=
          setIntegral_mono_on (integrableOn_const (hs := by simp [hI_vol])) hint_rhs hI h_ptwise
  have hQ_norm_ge : 1 / (32 * Real.pi) ≤ ‖Q‖ ^ 2 := by
    have h1 : ‖Q f‖ ^ 2 ≤ ‖Q‖ ^ 2 := by
      have hle := ContinuousLinearMap.le_opNorm Q f
      rw [hf_norm, mul_one] at hle
      nlinarith [norm_nonneg (Q f), norm_nonneg Q]
    rw [hQf_norm_sq, hv_sq, mul_one] at h1
    exact h_int_ge.trans h1
  have hlhs_val :
      (volume.real I * volume.real I * P.real (B ∩ B)) / (2 * Real.pi * |A 0 1|) =
        1 / (8000 * Real.pi) := by
    have hPB_real : P.real (B ∩ B) = 1 / 1000 := by
      rw [Set.inter_self, Measure.real, hP_B]
      norm_num
    have hI_real : volume.real I = 1 / 2 := by
      simp [Measure.real, hI_vol]
    have hA_abs : |A 0 1| = 1 := by
      dsimp only [A]
      rw [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one, abs_one]
    rw [hI_real, hPB_real, hA_abs]
    ring
  rw [hlhs_val]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlt : 1 / (8000 * Real.pi) < 1 / (32 * Real.pi) := by
    gcongr
    norm_num
  exact hlt.trans_le hQ_norm_ge

end RecoveryTheorems

end Papers.arxiv_2606_06549

end
