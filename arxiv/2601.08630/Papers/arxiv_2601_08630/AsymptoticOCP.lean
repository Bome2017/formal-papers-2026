module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Nadin, David Nahmani, Nicolas
   Vauchelet, "Optimal Dirac controls for time-periodic bistable ODEs, application to population
   replacement", arXiv:2601.08630, https://arxiv.org/abs/2601.08630. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08630.DiracConvergence
public import Papers.arxiv_2601_08630.PeriodicSolutions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Optimal Control Problem and Convergence of Optimal Release Efforts

Formalizes the equivalence of convergence to `1` for the asymptotic single-impulse Cauchy problem
`\eqref{Cauchy_IVP_0}` (`main_results.tex:211`), the limit equilibrium problem `\eqref{P_eq}`
(`main_results.tex:230`), the admissible effort set `ℐ_S` and infimum `C_S^*`
(`main_results.tex:249`), nonemptiness and upper bounds of `ℐ_S` for large `S`, and the
convergence `C_S^* → C^*` as `S → +∞` (the first half of Theorem `OCP_asymptotic`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_08630.eqObjective`, `optimalAsymptoticEffort`,
  `exists_isMinOn_eqObjective`, `optimalAsymptoticEffort_pos`, `optimalAsymptoticEffort_le`.
* `Papers.arxiv_2601_08630.asymptoticJumpSol_zero_tendsto_one_iff`,
  `isAsymptoticJumpSol_zero_tendsto_one_iff`.
* `Papers.arxiv_2601_08630.admissibleEfforts`, `optimalEffort`,
  `mem_admissibleEfforts_iff_gt_maximal`, `admissibleEfforts_mono`,
  `admissibleEfforts_nonempty_of_large`, `tendsto_optimalEffort`.

## Source correspondence

* `main_results.tex`: `\eqref{Cauchy_IVP_0}`, `\eqref{P_eq}`,
  `ℐ_S`, `C_S^*`, `C^*`, and Theorem `OCP_asymptotic`.
* `proofs_ocp.tex`: Proof of Theorem `OCP_asymptotic`
  (infimum existence, `C_∞ ≤ C^*`, and `C_∞ ≥ C^*`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2601_08630

private lemma period_pos_a {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) : 0 < T :=
  (isTimePeriodic_iff.mp (hasBistableODEHyps_iff.mp hf).2.1).1

private lemma hasCarryingCapacityHyp_add_nat_mul_T {K : ℝ → ℝ} {T : ℝ}
    (hK : HasCarryingCapacityHyp K T) :
    ∀ n : ℕ, ∀ t ∈ Ici (0 : ℝ), K (t + (n : ℝ) * T) = K t := fun n ↦ by
  obtain ⟨hT, _, hper, _⟩ := hasCarryingCapacityHyp_iff.mp hK
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
      intro t ht
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
        hper _ (add_nonneg ht (mul_nonneg n.cast_nonneg hT.le)), ih t ht]

private lemma maximalPeriodicSol_add_nat_mul_T {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    ∀ n : ℕ, ∀ t ∈ Ici (0 : ℝ),
      maximalPeriodicSol f T (t + (n : ℝ) * T) = maximalPeriodicSol f T t := fun n ↦ by
  have hT := period_pos_a hf
  have hper := (isPeriodicOdefSol_iff.mp (maximalPeriodicSol_spec hf).1).2
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
      intro t ht
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
        hper _ (add_nonneg ht (mul_nonneg n.cast_nonneg hT.le)), ih t ht]

/-! ### Equilibrium objective `\underline{C}(t) = K(t) G(p^T_M(t))` and `\eqref{P_eq}` -/

/-- Equilibrium effort objective `\underline{C}(t) = K(t) G(p^T_M(t))` in `\eqref{P_eq}`. -/
noncomputable def eqObjective (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (T t : ℝ) : ℝ :=
  K t * controlAntideriv g (maximalPeriodicSol f T t)

theorem eqObjective_def (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (T t : ℝ) :
    eqObjective f g K T t = K t * controlAntideriv g (maximalPeriodicSol f T t) := by rfl

@[simp, grind =]
theorem eqObjective_apply (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (T t : ℝ) :
    eqObjective f g K T t = K t * controlAntideriv g (maximalPeriodicSol f T t) := by rfl

/-- Minimum asymptotic effort `C^* = inf_{t ∈ [0, T]} K(t) G(p^T_M(t))` for `\eqref{P_eq}`. -/
noncomputable def optimalAsymptoticEffort (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (T : ℝ) : ℝ :=
  sInf (eqObjective f g K T '' Icc (0 : ℝ) T)

theorem optimalAsymptoticEffort_def (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (T : ℝ) :
    optimalAsymptoticEffort f g K T = sInf (eqObjective f g K T '' Icc (0 : ℝ) T) := by rfl

/-- Continuity of `eqObjective f g K T` on `ℝ₊`. -/
theorem eqObjective_continuousOn {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) :
    ContinuousOn (eqObjective f g K T) (Ici (0 : ℝ)) := by
  have hK_cont := (hasCarryingCapacityHyp_iff.mp hK).2.1
  have hM_Ioo := (maximalPeriodicSol_spec hf).2.1
  have hG_comp : ContinuousOn (fun t ↦ controlAntideriv g (maximalPeriodicSol f T t))
      (Ici (0 : ℝ)) :=
    hg.continuousOn_controlAntideriv.comp (maximalPeriodicSol_continuousOn hf)
      fun t ht ↦ Ioo_subset_Ico_self (hM_Ioo t ht)
  exact (hK_cont.mul hG_comp).congr fun _ _ ↦ (eqObjective_apply f g K T _).symm

/-- `T`-periodicity of `eqObjective f g K T` on `ℝ₊`. -/
theorem eqObjective_periodic {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) (hK : HasCarryingCapacityHyp K T) :
    ∀ t ∈ Ici (0 : ℝ), eqObjective f g K T (t + T) = eqObjective f g K T t := fun t ht ↦ by
  have hKper := (hasCarryingCapacityHyp_iff.mp hK).2.2.1 t ht
  have hMper := (isPeriodicOdefSol_iff.mp (maximalPeriodicSol_spec hf).1).2 t ht
  simp only [eqObjective_apply, hKper, hMper]

/-- Shift invariance of `eqObjective f g K T` by integer multiples of `T`. -/
theorem eqObjective_add_nat_mul_T {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) (hK : HasCarryingCapacityHyp K T) :
    ∀ n : ℕ, ∀ t ∈ Ici (0 : ℝ), eqObjective f g K T (t + (n : ℝ) * T) = eqObjective f g K T t :=
  fun n t ht ↦ by
    simp only [eqObjective_apply, hasCarryingCapacityHyp_add_nat_mul_T hK n t ht,
      maximalPeriodicSol_add_nat_mul_T hf n t ht]

/-- Strict positivity of `eqObjective f g K T` on `ℝ₊`. -/
theorem eqObjective_pos {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) :
    ∀ t ∈ Ici (0 : ℝ), 0 < eqObjective f g K T t := fun t ht ↦ by
  rw [eqObjective_apply]
  exact mul_pos (hK.pos_of_nonneg ht)
    (hg.controlAntideriv_pos ((maximalPeriodicSol_spec hf).2.1 t ht))

/-- Existence of a global minimizer `t₀^* ∈ [0, T]` for `\eqref{P_eq}`. -/
theorem exists_isMinOn_eqObjective {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) :
    ∃ t₀Star ∈ Icc (0 : ℝ) T, IsMinOn (eqObjective f g K T) (Icc (0 : ℝ) T) t₀Star :=
  isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (period_pos_a hf).le)
    ((eqObjective_continuousOn hf hg hK).mono Icc_subset_Ici_self)

/-- Value of `optimalAsymptoticEffort f g K T` at any global minimizer on `[0, T]`. -/
theorem optimalAsymptoticEffort_eq_of_isMinOn {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T t₀Star : ℝ}
    (ht₀ : t₀Star ∈ Icc (0 : ℝ) T) (hmin : IsMinOn (eqObjective f g K T) (Icc (0 : ℝ) T) t₀Star) :
    optimalAsymptoticEffort f g K T = eqObjective f g K T t₀Star := by
  rw [optimalAsymptoticEffort_def]
  exact le_antisymm
    (csInf_le ⟨eqObjective f g K T t₀Star, fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hmin hx⟩
      ⟨t₀Star, ht₀, rfl⟩)
    (le_csInf ⟨eqObjective f g K T t₀Star, t₀Star, ht₀, rfl⟩
      fun _ ⟨_, hx, hfx⟩ ↦ hfx ▸ hmin hx)

/-- Lower bound `C^* ≤ K(t) G(p^T_M(t))` for all `t ≥ 0`. -/
theorem optimalAsymptoticEffort_le {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    optimalAsymptoticEffort f g K T ≤ eqObjective f g K T t := by
  have hT := period_pos_a hf
  obtain ⟨t₀Star, ht₀_mem, hmin⟩ := exists_isMinOn_eqObjective hf hg hK
  rw [optimalAsymptoticEffort_eq_of_isMinOn ht₀_mem hmin]
  let k : ℕ := Nat.floor (t / T)
  have hr0 : 0 ≤ t - (k : ℝ) * T := by
    linarith [(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (mem_Ici.mp ht) hT.le))]
  have hrT : t - (k : ℝ) * T < T := by
    linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))]
  have heq := eqObjective_add_nat_mul_T (g := g) hf hK k (t - (k : ℝ) * T) hr0
  rw [sub_add_cancel] at heq
  rw [heq]
  exact hmin ⟨hr0, hrT.le⟩

/-- Strict positivity `0 < C^*` of the optimal asymptotic effort. -/
theorem optimalAsymptoticEffort_pos {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) :
    0 < optimalAsymptoticEffort f g K T := by
  obtain ⟨t₀Star, ht₀_mem, hmin⟩ := exists_isMinOn_eqObjective hf hg hK
  rw [optimalAsymptoticEffort_eq_of_isMinOn ht₀_mem hmin]
  exact eqObjective_pos hf hg hK t₀Star ht₀_mem.1

/-! ### Threshold characterization for `\eqref{Cauchy_IVP_0}` (`main_results.tex:211`) -/

/-- Exact threshold equivalence for `\eqref{Cauchy_IVP_0}`: the canonical single-impulse solution
with `p(0) = 0` converges to `1` iff `C > K(t₀) G(p^T_M(t₀))`. -/
theorem asymptoticJumpSol_zero_tendsto_one_iff {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T C t₀ : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hC : 0 ≤ C) (ht₀ : 0 < t₀) :
    Tendsto (asymptoticJumpSol f g K 0 C t₀) atTop (𝓝 1) ↔ eqObjective f g K T t₀ < C := by
  have hspec := asymptoticJumpSol_spec hf hg hK ⟨le_rfl, zero_lt_one⟩ hC ht₀
  obtain ⟨_, hmem, _, _, _, _, hderiv, _, hderiv_t₀, _⟩ := isAsymptoticJumpSol_iff.mp hspec
  have hsol_t₀ : IsOdefSol f t₀ (asymptoticJumpSol f g K 0 C t₀) :=
    isOdefSol_iff.mpr ⟨fun t ht ↦ Ico_subset_Icc_self (hmem t (ht₀.le.trans ht)), fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hgt
      · exact hderiv_t₀
      · exact (hderiv t hgt).hasDerivWithinAt⟩
  rw [tendsto_one_iff_gt_maximalPeriodicSol hf ht₀.le hsol_t₀]
  have hKt₀ : 0 < K t₀ := hK.pos_of_nonneg ht₀.le
  have hy_nn : 0 ≤ C / K t₀ := div_nonneg hC hKt₀.le
  have hat_t₀ : asymptoticJumpSol f g K 0 C t₀ t₀ = controlAntiderivInv g (C / K t₀) := by
    rw [asymptoticJumpSol_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl t₀),
      odefFlow_zero hf le_rfl t₀ ht₀.le, controlAntideriv_zero, zero_add]
    exact (isOdefSolFrom_iff.mp
      (odefFlow_spec hf ht₀.le (Ico_subset_Icc_self (hg.controlAntiderivInv_mem hy_nn)))).2
  rw [hat_t₀, eqObjective_apply]
  have hM_Ioo := (maximalPeriodicSol_spec hf).2.1 t₀ ht₀.le
  have hM_Ico : maximalPeriodicSol f T t₀ ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hM_Ioo
  have hG_nn : 0 ≤ controlAntideriv g (maximalPeriodicSol f T t₀) :=
    hg.controlAntideriv_nonneg hM_Ico
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hG_lt := hg.strictMonoOn_controlAntideriv hM_Ico (hg.controlAntiderivInv_mem hy_nn) hlt
    rw [hg.controlAntideriv_controlAntiderivInv hy_nn] at hG_lt
    exact (lt_div_iff₀' hKt₀).mp hG_lt
  · have hG_lt : controlAntideriv g (maximalPeriodicSol f T t₀) < C / K t₀ :=
      (lt_div_iff₀' hKt₀).mpr hlt
    have hinv_lt := hg.strictMonoOn_controlAntiderivInv hG_nn hy_nn hG_lt
    rwa [hg.controlAntiderivInv_controlAntideriv hM_Ico] at hinv_lt

/-- Exact threshold equivalence for any solution `p` of `\eqref{Cauchy_IVP_0}`. -/
theorem isAsymptoticJumpSol_zero_tendsto_one_iff {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T C t₀ : ℝ}
    {p : ℝ → ℝ} (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hC : 0 ≤ C) (ht₀ : 0 < t₀)
    (hp : IsAsymptoticJumpSol f g K 0 C t₀ p) :
    Tendsto p atTop (𝓝 1) ↔ eqObjective f g K T t₀ < C := by
  have heq := isAsymptoticJumpSol_eq_asymptoticJumpSol hf hg hp
  have hcongr : Tendsto p atTop (𝓝 1) ↔
      Tendsto (asymptoticJumpSol f g K 0 C t₀) atTop (𝓝 1) :=
    tendsto_congr' (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; exact heq t ht)
  exact hcongr.trans (asymptoticJumpSol_zero_tendsto_one_iff hf hg hK hC ht₀)

/-! ### Admissible efforts `ℐ_S`, infimum `C_S^*`, and convergence `C_S^* → C^*` -/

/-- Set `ℐ_S` of positive release efforts `C` admitting a release time `t₀ ≥ 1 / S` for which
the finite-width pulse solution converges to `1` (`main_results.tex:249`). -/
def admissibleEfforts (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (S : ℝ) : Set ℝ :=
  {C : ℝ | 0 < C ∧
    ∃ t₀ ≥ 1 / S,
      Tendsto (controlSol f g K (singlePulseControl C t₀ (1 / S)) 0) atTop (𝓝 1)}

theorem admissibleEfforts_def (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (S : ℝ) :
    admissibleEfforts f g K S =
      {C : ℝ | 0 < C ∧
        ∃ t₀ ≥ 1 / S,
          Tendsto (controlSol f g K (singlePulseControl C t₀ (1 / S)) 0) atTop (𝓝 1)} := by
  rfl

/-- Minimal admissible release effort `C_S^* = inf ℐ_S`. -/
noncomputable def optimalEffort (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (S : ℝ) : ℝ :=
  sInf (admissibleEfforts f g K S)

theorem optimalEffort_def (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (S : ℝ) :
    optimalEffort f g K S = sInf (admissibleEfforts f g K S) := by rfl

/-- `admissibleEfforts f g K S` is bounded below by `0`. -/
theorem admissibleEfforts_bddBelow (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (S : ℝ) :
    BddBelow (admissibleEfforts f g K S) :=
  ⟨0, fun _ hC ↦ hC.1.le⟩

/-- Characterization of `C ∈ ℐ_S` via `p_S(t₀) > p^T_M(t₀)` (`proofs_ocp.tex:100`). -/
theorem mem_admissibleEfforts_iff_gt_maximal {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T S C : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hS : 0 < S) :
    C ∈ admissibleEfforts f g K S ↔
      0 < C ∧ ∃ t₀ ≥ 1 / S,
        maximalPeriodicSol f T t₀ < controlSol f g K (singlePulseControl C t₀ (1 / S)) 0 t₀ := by
  refine ⟨fun ⟨hC, t₀, ht₀, htend⟩ ↦ ⟨hC, t₀, ht₀, ?_⟩,
    fun ⟨hC, t₀, ht₀, hgt⟩ ↦ ⟨hC, t₀, ht₀, ?_⟩⟩
  · have ht₀_nn : 0 ≤ t₀ := (one_div_pos.mpr hS).le.trans ht₀
    have hu0 : ∀ᵐ s ∂volume.restrict (Ioi t₀), singlePulseControl C t₀ (1 / S) s = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [singlePulseControl_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt hs)
    have hspec := controlSol_spec (u := singlePulseControl C t₀ (1 / S)) hf hg hK
      (left_mem_Icc.mpr zero_le_one) (fun _ _ ↦ integrableOn_singlePulseControl)
      (ae_nonneg_singlePulseControl hC.le (one_div_pos.mpr hS))
    have hsol := (isOdefSolFrom_iff.mp (controlSol_isOdefSol_after hf hg hK
      (fun _ _ ↦ integrableOn_singlePulseControl) ht₀_nn hu0 hspec)).1
    exact (tendsto_one_iff_gt_maximalPeriodicSol hf ht₀_nn hsol).mp htend
  · have ht₀_nn : 0 ≤ t₀ := (one_div_pos.mpr hS).le.trans ht₀
    have hu0 : ∀ᵐ s ∂volume.restrict (Ioi t₀), singlePulseControl C t₀ (1 / S) s = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [singlePulseControl_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt hs)
    have hspec := controlSol_spec (u := singlePulseControl C t₀ (1 / S)) hf hg hK
      (left_mem_Icc.mpr zero_le_one) (fun _ _ ↦ integrableOn_singlePulseControl)
      (ae_nonneg_singlePulseControl hC.le (one_div_pos.mpr hS))
    have hsol := (isOdefSolFrom_iff.mp (controlSol_isOdefSol_after hf hg hK
      (fun _ _ ↦ integrableOn_singlePulseControl) ht₀_nn hu0 hspec)).1
    exact tendsto_one_of_gt_maximalPeriodicSol hf ht₀_nn hsol hgt

/-- Upward monotonicity of `admissibleEfforts`: `C ∈ ℐ_S` and `C ≤ C'` imply `C' ∈ ℐ_S`. -/
theorem admissibleEfforts_mono {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T S C C' : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hS : 0 < S)
    (hC : C ∈ admissibleEfforts f g K S) (hCC' : C ≤ C') :
    C' ∈ admissibleEfforts f g K S := by
  rw [mem_admissibleEfforts_iff_gt_maximal hf hg hK hS] at hC ⊢
  obtain ⟨hC_pos, t₀, ht₀, hgt⟩ := hC
  have hC'_pos : 0 < C' := hC_pos.trans_le hCC'
  refine ⟨hC'_pos, t₀, ht₀, ?_⟩
  have hle_u : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)),
      singlePulseControl C t₀ (1 / S) s ≤ singlePulseControl C' t₀ (1 / S) s :=
    Filter.Eventually.of_forall fun s ↦ by
      rw [singlePulseControl_def, singlePulseControl_def]
      split_ifs
      · exact div_le_div_of_nonneg_right hCC' (one_div_pos.mpr hS).le
      · exact le_rfl
  have hsol_le := controlSol_le_controlSol hf hg hK (left_mem_Icc.mpr zero_le_one)
    (left_mem_Icc.mpr zero_le_one) (fun _ _ ↦ integrableOn_singlePulseControl)
    (fun _ _ ↦ integrableOn_singlePulseControl)
    (ae_nonneg_singlePulseControl hC_pos.le (one_div_pos.mpr hS))
    (ae_nonneg_singlePulseControl hC'_pos.le (one_div_pos.mpr hS)) le_rfl hle_u
  have ht₀_nn : 0 ≤ t₀ := (one_div_pos.mpr hS).le.trans ht₀
  exact hgt.trans_le (hsol_le t₀ ht₀_nn)

theorem controlSol_singlePulse_zero_pre {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T C t₀ S : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hC : 0 ≤ C) (hS : 0 < S) (ht₀ : 1 / S ≤ t₀) :
    ∀ t ∈ Icc (0 : ℝ) (t₀ - 1 / S),
      controlSol f g K (singlePulseControl C t₀ (1 / S)) 0 t = 0 := by
  have hu0 : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) (t₀ - 1 / S)),
      singlePulseControl C t₀ (1 / S) s = 0 := by
    have hne : ∀ᵐ s ∂volume, s ≠ t₀ - 1 / S := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with s hsne hsI
    rw [singlePulseControl_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (le_antisymm hsI.2 h.1) hsne
  have hspec := controlSol_spec (u := singlePulseControl C t₀ (1 / S)) hf hg hK
    (left_mem_Icc.mpr zero_le_one) (fun _ _ ↦ integrableOn_singlePulseControl)
    (ae_nonneg_singlePulseControl hC (one_div_pos.mpr hS))
  exact controlSol_eq_zero_of_u_zero hf hg hK (fun _ _ ↦ integrableOn_singlePulseControl)
    (sub_nonneg.mpr ht₀) hu0 hspec

theorem controlSol_singlePulse_hasDerivWithinAt {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ}
    {T C t₀ S : ℝ} (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hC : 0 ≤ C) (hS : 0 < S) (ht₀ : 1 / S ≤ t₀) :
    let p := controlSol f g K (singlePulseControl C t₀ (1 / S)) 0
    ∀ t ∈ Icc (t₀ - 1 / S) t₀,
      HasDerivWithinAt p (f t (p t) + (C * S / K t) * g (p t)) (Icc (t₀ - 1 / S) t₀) t := by
  intro p t ht
  have hspec := controlSol_spec (u := singlePulseControl C t₀ (1 / S)) hf hg hK
    (left_mem_Icc.mpr zero_le_one) (fun _ _ ↦ integrableOn_singlePulseControl)
    (ae_nonneg_singlePulseControl hC (one_div_pos.mpr hS))
  obtain ⟨hmem, hcont, _, _, hint⟩ := isCaratheodoryControlSol_iff.mp hspec
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  obtain ⟨⟨Lg, hLg⟩, _, _, _⟩ := hasControlWeightHyp_iff.mp hg
  obtain ⟨Kmin, hKmin_pos, hKmin⟩ := hK.exists_pos_min
  have ha : 0 ≤ t₀ - 1 / S := sub_nonneg.mpr ht₀
  have ht₀_nn : 0 ≤ t₀ := ha.trans (ht.1.trans ht.2)
  have hL_ctrl := isCaratheodoryLipschitzOn_clampedControlVF hf hLf hLg hK hKmin_pos hKmin
    le_rfl ht₀_nn (integrableOn_singlePulseControl (C := C) (t₀ := t₀) (eps := 1 / S))
  have hRHS_int : IntegrableOn
      (fun s ↦ f s (p s) + (singlePulseControl C t₀ (1 / S) s / K s) * g (p s)) (Icc 0 t₀) :=
    (hL_ctrl.integrableOn_comp (hcont.mono Icc_subset_Ici_self)).congr_fun
      (fun s hs ↦ by
        simp only [clampedControlVF_apply]
        rw [Set.projIcc_of_mem _ (hmem s hs.1)])
      measurableSet_Icc
  have hp_int : ∀ r ∈ Icc (t₀ - 1 / S) t₀,
      p r = p (t₀ - 1 / S) + ∫ s in (t₀ - 1 / S)..r, (f s (p s) + (C * S / K s) * g (p s)) :=
    fun r hr ↦ by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
          (hRHS_int.mono_set (Icc_subset_Icc_right (hr.1.trans hr.2))))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hRHS_int.mono_set (Icc_subset_Icc ha hr.2)))
      have hp_sub : p r = p (t₀ - 1 / S) +
          ∫ s in (t₀ - 1 / S)..r,
            (f s (p s) + (singlePulseControl C t₀ (1 / S) s / K s) * g (p s)) := by
        linarith [hint r (ha.trans hr.1), hint (t₀ - 1 / S) ha, hsplit]
      rw [hp_sub]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      rw [singlePulseControl_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs.1, hs.2.trans hr.2⟩ h,
        one_div, div_inv_eq_mul]
  have hcont_f := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).1
  have hcont_K := (hasCarryingCapacityHyp_iff.mp hK).2.1
  have hsub_Ici : Icc (t₀ - 1 / S) t₀ ⊆ Ici (0 : ℝ) := fun _ hs ↦ ha.trans hs.1
  have hp_cont_win : ContinuousOn p (Icc (t₀ - 1 / S) t₀) := hcont.mono hsub_Ici
  have hcont_rhs : ContinuousOn (fun s ↦ f s (p s) + (C * S / K s) * g (p s))
      (Icc (t₀ - 1 / S) t₀) := by
    have h1 : ContinuousOn (fun s ↦ f s (p s)) (Icc (t₀ - 1 / S) t₀) :=
      hcont_f.comp (continuousOn_id.prodMk hp_cont_win)
        fun s hs ↦ ⟨ha.trans hs.1, hmem s (ha.trans hs.1)⟩
    have h2 : ContinuousOn (fun s ↦ (C * S / K s) * g (p s)) (Icc (t₀ - 1 / S) t₀) :=
      (continuousOn_const.div (hcont_K.mono hsub_Ici)
        fun s hs ↦ (hK.pos_of_nonneg (ha.trans hs.1)).ne').mul
        (hg.continuousOn.comp hp_cont_win fun s hs ↦ hmem s (ha.trans hs.1))
    exact h1.add h2
  have hint_t : IntervalIntegrable (fun s ↦ f s (p s) + (C * S / K s) * g (p s)) volume
      (t₀ - 1 / S) t :=
    (hcont_rhs.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hmeas : StronglyMeasurableAtFilter
      (fun s ↦ f s (p s) + (C * S / K s) * g (p s)) (𝓝[Icc (t₀ - 1 / S) t₀] t) volume :=
    hcont_rhs.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc t
  have : Fact (t ∈ Icc (t₀ - 1 / S) t₀) := ⟨ht⟩
  have hd_int := (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc (t₀ - 1 / S) t₀)
    hint_t hmeas (hcont_rhs t ht)).const_add (p (t₀ - 1 / S))
  exact hd_int.congr (fun r hr ↦ hp_int r hr) (hp_int t ht)

/-- For large `S`, any `C > K_max / g(M_max)` eventually lies in `ℐ_S`, `ℐ_S` is nonempty, and
`C_S^*` is uniformly bounded above (`proofs_ocp.tex:105-142`). -/
theorem admissibleEfforts_nonempty_of_large {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) :
    ∃ Cmax > 0,
      (∀ C > Cmax, ∀ᶠ S in atTop, C ∈ admissibleEfforts f g K S) ∧
      (∀ᶠ S in atTop,
        (admissibleEfforts f g K S).Nonempty ∧ optimalEffort f g K S ≤ Cmax + 1) := by
  obtain ⟨Mmax, hMmax_lt, hMmax⟩ := exists_maximalPeriodicSol_le_lt_one hf
  have hMmax_pos : 0 < Mmax :=
    ((maximalPeriodicSol_spec hf).2.1 0 le_rfl).1.trans_le (hMmax 0 le_rfl)
  have hgM_pos : 0 < g Mmax := hg.pos_of_mem_Ico ⟨hMmax_pos.le, hMmax_lt⟩
  obtain ⟨Kmax, hKmax_pos, hKmax⟩ := hK.exists_max
  obtain ⟨Mf, hMf_pos, hMf⟩ := hf.exists_abs_le
  set Cmax : ℝ := Kmax / g Mmax
  have hCmax_pos : 0 < Cmax := div_pos hKmax_pos hgM_pos
  have hmem_of : ∀ C > Cmax, ∀ᶠ S in atTop, C ∈ admissibleEfforts f g K S := by
    intro C hC_gt
    have hC_pos : 0 < C := hCmax_pos.trans hC_gt
    have hCg_gap : 0 < C * g Mmax / Kmax - Mmax := by
      have h1 : 1 < C * g Mmax / Kmax := by
        have : 1 = Cmax * g Mmax / Kmax := by
          simp only [Cmax]; field_simp [hgM_pos.ne', hKmax_pos.ne']
        rw [this]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hC_gt hgM_pos) hKmax_pos
      linarith
    set S₁ : ℝ := max 1 (Mf / (C * g Mmax / Kmax - Mmax) + 1)
    filter_upwards [Ici_mem_atTop S₁] with S hS
    have hS1 : 1 ≤ S := (le_max_left _ _).trans hS
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
    have hS_big : Mf < (C * g Mmax / Kmax - Mmax) * S := by
      have hlt : Mf / (C * g Mmax / Kmax - Mmax) < S :=
        lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hS)
      have hmul := (div_lt_iff₀ hCg_gap).mp hlt
      rwa [mul_comm] at hmul
    rw [mem_admissibleEfforts_iff_gt_maximal hf hg hK hS_pos]
    refine ⟨hC_pos, 1 / S, le_rfl, ?_⟩
    set t₀ : ℝ := 1 / S
    set p := controlSol f g K (singlePulseControl C t₀ (1 / S)) 0
    have hp_deriv := controlSol_singlePulse_hasDerivWithinAt hf hg hK hC_pos.le hS_pos
      (le_rfl : 1 / S ≤ t₀)
    have hp_0 : p (t₀ - 1 / S) = 0 := by
      simpa only [t₀, sub_self] using (isCaratheodoryControlSol_iff.mp
        (controlSol_spec (u := singlePulseControl C t₀ (1 / S)) hf hg hK
          (left_mem_Icc.mpr zero_le_one) (fun _ _ ↦ integrableOn_singlePulseControl)
          (ae_nonneg_singlePulseControl hC_pos.le (one_div_pos.mpr hS_pos)))).2.2.1
    have hp_mem := controlSol_mem_Ico (u := singlePulseControl C t₀ (1 / S)) hf hg hK
      ⟨le_rfl, zero_lt_one⟩ (fun _ _ ↦ integrableOn_singlePulseControl)
      (ae_nonneg_singlePulseControl hC_pos.le (one_div_pos.mpr hS_pos))
    have hp_cont : ContinuousOn p (Icc (t₀ - 1 / S) t₀) := fun s hs ↦
      (hp_deriv s hs).continuousWithinAt
    have hderiv_lb : ∀ s ∈ Icc (t₀ - 1 / S) t₀, p s ≤ Mmax →
        Mmax * S < f s (p s) + (C * S / K s) * g (p s) := fun s hs hps ↦ by
      have hs0 : 0 ≤ s := by linarith [hs.1, show t₀ - 1 / S = 0 by simp [t₀] ]
      have hps_mem : p s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (hp_mem s hs0)
      have hf_lb : -Mf ≤ f s (p s) := (abs_le.mp (hMf s hs0 (p s) hps_mem)).1
      have hg_lb : g Mmax ≤ g (p s) :=
        (hasControlWeightHyp_iff.mp hg).2.1.antitoneOn hps_mem ⟨hMmax_pos.le, hMmax_lt.le⟩ hps
      have hK_pos_s : 0 < K s := hK.pos_of_nonneg hs0
      have hK_le_s : K s ≤ Kmax := hKmax s hs0
      have hcs_lb : C * S / Kmax * g Mmax ≤ (C * S / K s) * g (p s) := by
        calc C * S / Kmax * g Mmax ≤ (C * S / K s) * g Mmax :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (by positivity) hK_pos_s hK_le_s) hgM_pos.le
          _ ≤ (C * S / K s) * g (p s) := mul_le_mul_of_nonneg_left hg_lb (by positivity)
      have halg : -Mf + C * S / Kmax * g Mmax =
          ((C * g Mmax / Kmax - Mmax) * S - Mf) + Mmax * S := by ring
      linarith
    have hpt₀_gt : Mmax < p t₀ := by
      by_contra hle
      push Not at hle
      by_cases hex : ∃ s₁ ∈ Ico (t₀ - 1 / S) t₀, Mmax < p s₁
      · obtain ⟨s₁, hs₁, hps₁⟩ := hex
        let A : Set ℝ := {s ∈ Icc s₁ t₀ | p s ≤ Mmax}
        have hA_ne : A.Nonempty := ⟨t₀, ⟨hs₁.2.le, le_rfl⟩, hle⟩
        have hA_closed : IsClosed A := by
          rw [show A = Icc s₁ t₀ ∩ p ⁻¹' Iic Mmax by ext s; simp [A] ]
          exact (hp_cont.mono (Icc_subset_Icc_left hs₁.1)).preimage_isClosed_of_isClosed
            isClosed_Icc isClosed_Iic
        set s_star : ℝ := sInf A
        have hs_star_mem : s_star ∈ A :=
          hA_closed.csInf_mem hA_ne ⟨s₁, fun _ (h : _ ∈ A) ↦ h.1.1⟩
        have hs₁_lt_s_star : s₁ < s_star := lt_of_le_of_ne hs_star_mem.1.1 fun h ↦ by
          have := hs_star_mem.2; rw [← h] at this; linarith
        have hs_star_in : s_star ∈ Icc (t₀ - 1 / S) t₀ := ⟨hs₁.1.trans hs₁_lt_s_star.le,
          hs_star_mem.1.2⟩
        have hp_s_star_ge : Mmax ≤ p s_star := by
          have hsub : 𝓝[<] s_star ≤ 𝓝[Icc (t₀ - 1 / S) t₀] s_star := nhdsWithin_le_of_mem (by
            filter_upwards [Ioo_mem_nhdsLT hs₁_lt_s_star] with r hr
            exact ⟨hs₁.1.trans hr.1.le, hr.2.le.trans hs_star_mem.1.2⟩)
          exact ge_of_tendsto ((hp_cont s_star hs_star_in).mono_left hsub) (by
            filter_upwards [Ioo_mem_nhdsLT hs₁_lt_s_star] with r hr
            by_contra hlt
            push Not at hlt
            have hr_mem : r ∈ A := ⟨⟨hr.1.le, hr.2.le.trans hs_star_mem.1.2⟩, hlt.le⟩
            exact (csInf_le ⟨s₁, fun _ (h : _ ∈ A) ↦ h.1.1⟩ hr_mem).not_gt hr.2)
        have hp_s_star_eq : p s_star = Mmax := le_antisymm hs_star_mem.2 hp_s_star_ge
        have hd_pos : 0 < f s_star (p s_star) + (C * S / K s_star) * g (p s_star) :=
          (mul_pos hMmax_pos hS_pos).trans (hderiv_lb s_star hs_star_in hs_star_mem.2)
        have hslope_le : ∀ᶠ r in 𝓝[<] s_star, slope p s_star r ≤ 0 := by
          filter_upwards [Ioo_mem_nhdsLT hs₁_lt_s_star] with r hr
          have hr_gt : Mmax < p r := by
            by_contra hle_r
            push Not at hle_r
            have hr_mem : r ∈ A := ⟨⟨hr.1.le, hr.2.le.trans hs_star_mem.1.2⟩, hle_r⟩
            exact (csInf_le ⟨s₁, fun _ (h : _ ∈ A) ↦ h.1.1⟩ hr_mem).not_gt hr.2
          rw [slope_def_field, hp_s_star_eq]
          exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hr.2])
        have hslope_tend : Tendsto (slope p s_star) (𝓝[<] s_star)
            (𝓝 (f s_star (p s_star) + (C * S / K s_star) * g (p s_star))) := by
          have hsub : 𝓝[<] s_star ≤ 𝓝[Icc (t₀ - 1 / S) t₀ \ {s_star}] s_star := by
            refine nhdsWithin_le_of_mem ?_
            filter_upwards [Ioo_mem_nhdsLT hs₁_lt_s_star] with r hr
            exact ⟨⟨hs₁.1.trans hr.1.le, hr.2.le.trans hs_star_mem.1.2⟩, hr.2.ne⟩
          exact (hasDerivWithinAt_iff_tendsto_slope.mp (hp_deriv s_star hs_star_in)).mono_left
            hsub
        have hd_le0 := le_of_tendsto hslope_tend hslope_le
        linarith
      · push Not at hex
        have hall : ∀ s ∈ Icc (t₀ - 1 / S) t₀, p s ≤ Mmax := fun s hs ↦ by
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · exact hle
          · exact hex s ⟨hs.1, hlt⟩
        obtain ⟨c, hc, hc_slope⟩ := exists_hasDerivAt_eq_slope p
          (fun s ↦ f s (p s) + (C * S / K s) * g (p s))
          (by linarith [one_div_pos.mpr hS_pos])
          hp_cont
          (fun s hs ↦ (hp_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt
            (Icc_mem_nhds hs.1 hs.2))
        have hc_lb := hderiv_lb c (Ioo_subset_Icc_self hc) (hall c (Ioo_subset_Icc_self hc))
        have hslope_eq : (p t₀ - p (t₀ - 1 / S)) / (t₀ - (t₀ - 1 / S)) = p t₀ * S := by
          rw [hp_0, sub_zero, sub_sub_cancel]
          field_simp [hS_pos.ne']
        have hlt_mul : Mmax * S < p t₀ * S := by linarith
        exact absurd (lt_of_mul_lt_mul_right hlt_mul hS_pos.le) (not_lt.mpr hle)
    exact (hMmax t₀ (one_div_pos.mpr hS_pos).le).trans_lt hpt₀_gt
  refine ⟨Cmax, hCmax_pos, hmem_of, ?_⟩
  filter_upwards [hmem_of (Cmax + 1) (lt_add_one Cmax)] with S hS
  exact ⟨⟨Cmax + 1, hS⟩, csInf_le (admissibleEfforts_bddBelow f g K S) hS⟩

private lemma exists_uniform_K_lower {K : ℝ → ℝ} {T ρ : ℝ}
    (hK : HasCarryingCapacityHyp K T) (hρ : 0 < ρ) :
    ∃ δ > 0, δ < T ∧ ∀ t₀ ≥ (0 : ℝ), ∀ s ∈ Icc (t₀ - δ) t₀, 0 ≤ s →
      K t₀ * (1 - ρ) ≤ K s := by
  obtain ⟨hT, hcont, _, _⟩ := hasCarryingCapacityHyp_iff.mp hK
  obtain ⟨Kmin, hKmin_pos, hKmin⟩ := hK.exists_pos_min
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous
    (hcont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (2 * T) ⊆ Ici 0))
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hunif (ρ * Kmin) (mul_pos hρ hKmin_pos)
  set δ : ℝ := min (δ₀ / 2) (T / 2)
  refine ⟨δ, lt_min (by positivity) (by positivity), (min_le_right _ _).trans_lt (by linarith),
    fun t₀ _ s hs hs_nn ↦ ?_⟩
  let k : ℕ := Nat.floor (s / T)
  have hk_le : (k : ℝ) * T ≤ s := by
    linarith [(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg hs_nn hT.le))]
  have hs_lt : s - (k : ℝ) * T < T := by
    linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (s / T))]
  have hs'_mem : s - (k : ℝ) * T ∈ Icc (0 : ℝ) (2 * T) :=
    ⟨by linarith, by linarith⟩
  have ht₀'_mem : t₀ - (k : ℝ) * T ∈ Icc (0 : ℝ) (2 * T) := by
    have hδ_le_T : δ ≤ T / 2 := min_le_right _ _
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hdist_x : dist (s - (k : ℝ) * T) (t₀ - (k : ℝ) * T) < δ₀ := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2]), neg_sub]
    have h1 : t₀ - s ≤ δ := by linarith [hs.1]
    calc (t₀ - (k : ℝ) * T) - (s - (k : ℝ) * T) = t₀ - s := by ring
      _ ≤ δ := h1
      _ ≤ δ₀ / 2 := min_le_left _ _
      _ < δ₀ := by linarith
  have hK_diff := hδ₀ _ hs'_mem _ ht₀'_mem hdist_x
  have hKs : K (s - (k : ℝ) * T) = K s := by
    have h := hasCarryingCapacityHyp_add_nat_mul_T hK k (s - (k : ℝ) * T) hs'_mem.1
    simpa only [sub_add_cancel] using h.symm
  have hKt₀ : K (t₀ - (k : ℝ) * T) = K t₀ := by
    have h := hasCarryingCapacityHyp_add_nat_mul_T hK k (t₀ - (k : ℝ) * T) ht₀'_mem.1
    simpa only [sub_add_cancel] using h.symm
  rw [hKs, hKt₀, Real.dist_eq, abs_lt] at hK_diff
  have ht₀_nn : 0 ≤ t₀ := hs_nn.trans hs.2
  have hmin_t₀ : Kmin ≤ K t₀ := hKmin t₀ ht₀_nn
  nlinarith

/-- Convergence of the optimal release efforts `C_S^* → C^*` as `S → +∞` (first half of
**Theorem `OCP_asymptotic`**, `main_results.tex:252-255`, `proofs_ocp.tex:140-218`). -/
theorem tendsto_optimalEffort {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) :
    Tendsto (optimalEffort f g K) atTop (𝓝 (optimalAsymptoticEffort f g K T)) := by
  have hT := period_pos_a hf
  set Cstar : ℝ := optimalAsymptoticEffort f g K T
  have hCstar_pos : 0 < Cstar := optimalAsymptoticEffort_pos hf hg hK
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set ε : ℝ := Cstar - a
    have hε_pos : 0 < ε := sub_pos.mpr ha
    set δ : ℝ := min (1 / 2) (ε / (2 * Cstar))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_eps : δ ≤ ε / (2 * Cstar) := min_le_right _ _
    set ρ : ℝ := δ / 2
    have hρ_pos : 0 < ρ := by positivity
    set χ : ℝ := Cstar * (δ / 2)
    have hχ_pos : 0 < χ := by positivity
    obtain ⟨Mmax, hMmax_lt, hMmax⟩ := exists_maximalPeriodicSol_le_lt_one hf
    have hMmax_pos : 0 < Mmax :=
      ((maximalPeriodicSol_spec hf).2.1 0 le_rfl).1.trans_le (hMmax 0 le_rfl)
    set pCut : ℝ := (Mmax + 1) / 2
    have hpCut_gt : Mmax < pCut := by dsimp only [pCut]; linarith
    have hpCut_lt : pCut < 1 := by dsimp only [pCut]; linarith
    have hpCut_Ico : pCut ∈ Ico (0 : ℝ) 1 := ⟨hMmax_pos.le.trans hpCut_gt.le, hpCut_lt⟩
    have hgpCut_pos : 0 < g pCut := hg.pos_of_mem_Ico hpCut_Ico
    obtain ⟨Kmax, hKmax_pos, hKmax⟩ := hK.exists_max
    obtain ⟨Mf, hMf_pos, hMf⟩ := hf.exists_abs_le
    obtain ⟨δK, hδK_pos, _, hδK⟩ := exists_uniform_K_lower hK hρ_pos
    obtain ⟨_, _, _, hnonempty_ev⟩ := admissibleEfforts_nonempty_of_large hf hg hK
    have h1mρ_pos : 0 < 1 - ρ := by dsimp only [ρ]; linarith
    set S_min : ℝ := max (1 / δK) (Mf * Kmax * (1 - ρ) / (χ * g pCut) + 1)
    filter_upwards [Ici_mem_atTop (max 1 S_min), hnonempty_ev] with S hS ⟨hne_S, _⟩
    have hS1 : 1 ≤ S := (le_max_left _ _).trans hS
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
    have hS_min : S_min ≤ S := (le_max_right _ _).trans hS
    have h1S_le_δK : 1 / S ≤ δK := by
      have h1 : 1 / δK ≤ S := (le_max_left _ _).trans hS_min
      exact (div_le_iff₀ hS_pos).mpr ((div_le_iff₀ hδK_pos).mp h1 |>.trans_eq (mul_comm _ _))
    have hS_Mf : Mf / g pCut ≤ S * χ / (Kmax * (1 - ρ)) := by
      have h1 : Mf * Kmax * (1 - ρ) / (χ * g pCut) ≤ S :=
        le_trans (le_add_of_le_of_nonneg le_rfl zero_le_one) ((le_max_right _ _).trans hS_min)
      have h2 := (div_le_iff₀ (mul_pos hχ_pos hgpCut_pos)).mp h1
      rw [div_le_div_iff₀ hgpCut_pos (mul_pos hKmax_pos h1mρ_pos)]
      nlinarith
    have hCstar_le : Cstar * (1 - δ) ≤ optimalEffort f g K S := by
      by_contra hlt
      push Not at hlt
      rw [optimalEffort_def] at hlt
      obtain ⟨C, hC_mem, hC_lt⟩ := (csInf_lt_iff (admissibleEfforts_bddBelow f g K S) hne_S).mp hlt
      rw [mem_admissibleEfforts_iff_gt_maximal hf hg hK hS_pos] at hC_mem
      obtain ⟨hC_pos, t₀, ht₀, hgt⟩ := hC_mem
      set p := controlSol f g K (singlePulseControl C t₀ (1 / S)) 0
      set qStar : ℝ := min pCut (p t₀)
      have hM_lt_qStar : maximalPeriodicSol f T t₀ < qStar :=
        lt_min ((hMmax t₀ ((one_div_pos.mpr hS_pos).le.trans ht₀)).trans_lt hpCut_gt) hgt
      have hqStar_le_pCut : qStar ≤ pCut := min_le_left _ _
      have hqStar_le_pt₀ : qStar ≤ p t₀ := min_le_right _ _
      have hqStar_pos : 0 < qStar :=
        ((maximalPeriodicSol_spec hf).2.1 t₀
          ((one_div_pos.mpr hS_pos).le.trans ht₀)).1.trans hM_lt_qStar
      have hqStar_Ico : qStar ∈ Ico (0 : ℝ) 1 := ⟨hqStar_pos.le, hqStar_le_pCut.trans_lt hpCut_lt⟩
      have hp_0 : p (t₀ - 1 / S) = 0 :=
        controlSol_singlePulse_zero_pre hf hg hK hC_pos.le hS_pos ht₀ (t₀ - 1 / S)
          ⟨sub_nonneg.mpr ht₀, le_rfl⟩
      have hp_deriv := controlSol_singlePulse_hasDerivWithinAt hf hg hK hC_pos.le hS_pos ht₀
      have hp_cont : ContinuousOn p (Icc (t₀ - 1 / S) t₀) := fun s hs ↦
        (hp_deriv s hs).continuousWithinAt
      have hp_mem := controlSol_mem_Ico (u := singlePulseControl C t₀ (1 / S)) hf hg hK
        ⟨le_rfl, zero_lt_one⟩ (fun _ _ ↦ integrableOn_singlePulseControl)
        (ae_nonneg_singlePulseControl hC_pos.le (one_div_pos.mpr hS_pos))
      let B : Set ℝ := {t ∈ Icc (t₀ - 1 / S) t₀ | qStar ≤ p t}
      have hB_ne : B.Nonempty := ⟨t₀, ⟨by linarith [one_div_pos.mpr hS_pos], le_rfl⟩, hqStar_le_pt₀⟩
      have hB_closed : IsClosed B := by
        rw [show B = Icc (t₀ - 1 / S) t₀ ∩ p ⁻¹' Ici qStar by ext s; simp [B] ]
        exact hp_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      set tStar : ℝ := sInf B
      have htStar_mem : tStar ∈ B :=
        hB_closed.csInf_mem hB_ne ⟨t₀ - 1 / S, fun _ (h : _ ∈ B) ↦ h.1.1⟩
      have ha_lt_tStar : t₀ - 1 / S < tStar := lt_of_le_of_ne htStar_mem.1.1 fun h ↦ by
        have := htStar_mem.2; rw [← h, hp_0] at this; linarith
      have hp_le_qStar : ∀ s ∈ Icc (t₀ - 1 / S) tStar, p s ≤ qStar := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · have hsub : 𝓝[<] tStar ≤ 𝓝[Icc (t₀ - 1 / S) t₀] tStar := nhdsWithin_le_of_mem (by
            filter_upwards [Ioo_mem_nhdsLT ha_lt_tStar] with r hr
            exact ⟨hr.1.le, hr.2.le.trans htStar_mem.1.2⟩)
          have hle_tStar : p tStar ≤ qStar :=
            le_of_tendsto ((hp_cont tStar htStar_mem.1).mono_left hsub)
              (by filter_upwards [Ioo_mem_nhdsLT ha_lt_tStar] with r hr
                  by_contra hgt_r
                  push Not at hgt_r
                  have hr_mem : r ∈ B := ⟨⟨hr.1.le, hr.2.le.trans htStar_mem.1.2⟩, hgt_r.le⟩
                  exact (csInf_le ⟨t₀ - 1 / S, fun _ (h : _ ∈ B) ↦ h.1.1⟩ hr_mem).not_gt hr.2)
          exact hle_tStar
        · by_contra hgt_s
          push Not at hgt_s
          have hs_mem : s ∈ B := ⟨⟨hs.1, hlt.le.trans htStar_mem.1.2⟩, hgt_s.le⟩
          exact (csInf_le ⟨t₀ - 1 / S, fun _ (h : _ ∈ B) ↦ h.1.1⟩ hs_mem).not_gt hlt
      have hp_tStar_eq : p tStar = qStar := le_antisymm (hp_le_qStar tStar ⟨ha_lt_tStar.le, le_rfl⟩)
        htStar_mem.2
      have hGp_deriv : ∀ s ∈ Icc (t₀ - 1 / S) tStar,
          HasDerivWithinAt (controlAntideriv g ∘ p)
            ((g (p s))⁻¹ * (f s (p s) + (C * S / K s) * g (p s))) (Icc (t₀ - 1 / S) tStar) s :=
        fun s hs ↦ by
          have hs0 : 0 ≤ s := (sub_nonneg.mpr ht₀).trans hs.1
          have hps_Ico : p s ∈ Ico (0 : ℝ) 1 := hp_mem s hs0
          have hg_d := hg.hasDerivWithinAt_controlAntideriv hps_Ico
          have hp_d := (hp_deriv s ⟨hs.1, hs.2.trans htStar_mem.1.2⟩).mono
            (Icc_subset_Icc_right htStar_mem.1.2)
          exact hg_d.comp s hp_d fun r hr ↦ hp_mem r ((sub_nonneg.mpr ht₀).trans hr.1)
      have hGp_cont : ContinuousOn (controlAntideriv g ∘ p) (Icc (t₀ - 1 / S) tStar) :=
        fun s hs ↦ (hGp_deriv s hs).continuousWithinAt
      have hGp_rhs_cont : ContinuousOn
          (fun s ↦ (g (p s))⁻¹ * (f s (p s) + (C * S / K s) * g (p s)))
          (Icc (t₀ - 1 / S) tStar) := by
        have hcont_f := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).1
        have hcont_K := (hasCarryingCapacityHyp_iff.mp hK).2.1
        have hsub : Icc (t₀ - 1 / S) tStar ⊆ Ici (0 : ℝ) := fun _ hs ↦
          (sub_nonneg.mpr ht₀).trans hs.1
        have hp_c := hp_cont.mono (Icc_subset_Icc_right htStar_mem.1.2)
        have hginv_c : ContinuousOn (fun s ↦ (g (p s))⁻¹) (Icc (t₀ - 1 / S) tStar) :=
          (hg.continuousOn.comp hp_c fun s hs ↦ Ico_subset_Icc_self (hp_mem s (hsub hs))).inv₀
            fun s hs ↦ (hg.pos_of_mem_Ico (hp_mem s (hsub hs))).ne'
        have hf_c : ContinuousOn (fun s ↦ f s (p s)) (Icc (t₀ - 1 / S) tStar) :=
          hcont_f.comp (continuousOn_id.prodMk hp_c)
            fun s hs ↦ ⟨hsub hs, Ico_subset_Icc_self (hp_mem s (hsub hs))⟩
        have hcs_c : ContinuousOn (fun s ↦ (C * S / K s) * g (p s)) (Icc (t₀ - 1 / S) tStar) :=
          (continuousOn_const.div (hcont_K.mono hsub)
            fun s hs ↦ (hK.pos_of_nonneg (hsub hs)).ne').mul
            (hg.continuousOn.comp hp_c fun s hs ↦ Ico_subset_Icc_self (hp_mem s (hsub hs)))
        exact hginv_c.mul (hf_c.add hcs_c)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha_lt_tStar.le
        hGp_cont
        (fun s hs ↦ (hGp_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2))
        (hGp_rhs_cont.intervalIntegrable_of_Icc ha_lt_tStar.le)
      have hKt₀_pos : 0 < K t₀ := hK.pos_of_nonneg ((one_div_pos.mpr hS_pos).le.trans ht₀)
      set U : ℝ := (C + χ) * S / (K t₀ * (1 - ρ))
      have hpt_bd : ∀ s ∈ Icc (t₀ - 1 / S) tStar,
          (g (p s))⁻¹ * (f s (p s) + (C * S / K s) * g (p s)) ≤ U := fun s hs ↦ by
        have hs0 : 0 ≤ s := (sub_nonneg.mpr ht₀).trans hs.1
        have hps_Ico : p s ∈ Ico (0 : ℝ) 1 := hp_mem s hs0
        have hps_le : p s ≤ pCut := (hp_le_qStar s hs).trans hqStar_le_pCut
        have hgs_pos : 0 < g (p s) := hg.pos_of_mem_Ico hps_Ico
        have hgs_ge : g pCut ≤ g (p s) :=
          (hasControlWeightHyp_iff.mp hg).2.1.antitoneOn
            (Ico_subset_Icc_self hps_Ico) (Ico_subset_Icc_self hpCut_Ico) hps_le
        have hf_ub : f s (p s) ≤ Mf := (abs_le.mp (hMf s hs0 (p s) (Ico_subset_Icc_self hps_Ico))).2
        have hterm1 : (g (p s))⁻¹ * f s (p s) ≤ Mf / g pCut := by
          rw [inv_mul_eq_div]
          calc f s (p s) / g (p s) ≤ Mf / g (p s) := div_le_div_of_nonneg_right hf_ub hgs_pos.le
            _ ≤ Mf / g pCut := div_le_div_of_nonneg_left hMf_pos.le hgpCut_pos hgs_ge
        have hterm1' : Mf / g pCut ≤ χ * S / (K t₀ * (1 - ρ)) := by
          have hK_le : K t₀ * (1 - ρ) ≤ Kmax * (1 - ρ) :=
            mul_le_mul_of_nonneg_right (hKmax t₀ ((one_div_pos.mpr hS_pos).le.trans ht₀))
              h1mρ_pos.le
          have h1 : S * χ / (Kmax * (1 - ρ)) ≤ χ * S / (K t₀ * (1 - ρ)) := by
            rw [mul_comm S χ]
            exact div_le_div_of_nonneg_left (by positivity) (mul_pos hKt₀_pos h1mρ_pos) hK_le
          exact hS_Mf.trans h1
        have hs_in_K : s ∈ Icc (t₀ - δK) t₀ :=
          ⟨by linarith [hs.1], hs.2.trans htStar_mem.1.2⟩
        have hK_lb : K t₀ * (1 - ρ) ≤ K s :=
          hδK t₀ ((one_div_pos.mpr hS_pos).le.trans ht₀) s hs_in_K hs0
        have hK_pos_s : 0 < K s := hK.pos_of_nonneg hs0
        have hterm2 : C * S / K s ≤ C * S / (K t₀ * (1 - ρ)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hKt₀_pos h1mρ_pos) hK_lb
        have heq_s : (g (p s))⁻¹ * (f s (p s) + (C * S / K s) * g (p s)) =
            (g (p s))⁻¹ * f s (p s) + C * S / K s := by
          field_simp [hgs_pos.ne']
        rw [heq_s]
        have halg : χ * S / (K t₀ * (1 - ρ)) + C * S / (K t₀ * (1 - ρ)) = U := by
          dsimp only [U]; ring
        linarith
      have hint_ub := intervalIntegral.integral_mono_on ha_lt_tStar.le
        (hGp_rhs_cont.intervalIntegrable_of_Icc ha_lt_tStar.le)
        (intervalIntegrable_const (μ := volume)) hpt_bd
      rw [hftc, Function.comp_apply, Function.comp_apply, hp_tStar_eq, hp_0, controlAntideriv_zero,
        sub_zero, intervalIntegral.integral_const, smul_eq_mul] at hint_ub
      have hlen_le : tStar - (t₀ - 1 / S) ≤ 1 / S := by linarith [htStar_mem.1.2]
      have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
      have hG_q_ub : controlAntideriv g qStar ≤ (C + χ) / (K t₀ * (1 - ρ)) := by
        calc controlAntideriv g qStar ≤ (tStar - (t₀ - 1 / S)) * U := hint_ub
          _ ≤ (1 / S) * U := mul_le_mul_of_nonneg_right hlen_le hU_nn
          _ = (C + χ) / (K t₀ * (1 - ρ)) := by dsimp only [U]; field_simp [hS_pos.ne']
      have hCstar_le_t₀ : Cstar ≤ K t₀ * controlAntideriv g (maximalPeriodicSol f T t₀) :=
        optimalAsymptoticEffort_le hf hg hK ((one_div_pos.mpr hS_pos).le.trans ht₀)
      have hM_Ico : maximalPeriodicSol f T t₀ ∈ Ico (0 : ℝ) 1 :=
        Ioo_subset_Ico_self ((maximalPeriodicSol_spec hf).2.1 t₀
          ((one_div_pos.mpr hS_pos).le.trans ht₀))
      have hG_lt : controlAntideriv g (maximalPeriodicSol f T t₀) < controlAntideriv g qStar :=
        hg.strictMonoOn_controlAntideriv hM_Ico hqStar_Ico hM_lt_qStar
      have hlt_mul : Cstar * (1 - ρ) < C + χ := by
        have h1 : Cstar * (1 - ρ) ≤
            (1 - ρ) * (K t₀ * controlAntideriv g (maximalPeriodicSol f T t₀)) := by
          rw [mul_comm Cstar]; exact mul_le_mul_of_nonneg_left hCstar_le_t₀ h1mρ_pos.le
        have h2 : (1 - ρ) * (K t₀ * controlAntideriv g (maximalPeriodicSol f T t₀)) <
            (1 - ρ) * (K t₀ * controlAntideriv g qStar) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hG_lt hKt₀_pos) h1mρ_pos
        have h3 : (1 - ρ) * (K t₀ * controlAntideriv g qStar) ≤ C + χ := by
          have := (le_div_iff₀ (mul_pos hKt₀_pos h1mρ_pos)).mp hG_q_ub
          linarith
        exact h1.trans_lt (h2.trans_le h3)
      have hC_sum : C + χ < Cstar * (1 - ρ) := by
        dsimp only [χ, ρ]
        linarith
      linarith
    have ha_le : a < Cstar * (1 - δ) := by
      have h1 : Cstar * δ ≤ ε / 2 := by
        calc Cstar * δ ≤ Cstar * (ε / (2 * Cstar)) :=
              mul_le_mul_of_nonneg_left hδ_le_eps hCstar_pos.le
          _ = ε / 2 := by field_simp [hCstar_pos.ne']
      dsimp only [ε] at h1 ⊢
      linarith
    exact ha_le.trans_le hCstar_le
  · set δ : ℝ := b - Cstar
    have hδ_pos : 0 < δ := sub_pos.mpr hb
    obtain ⟨t₀Star, ht₀_mem, hmin⟩ := exists_isMinOn_eqObjective hf hg hK
    have hCstar_eq : Cstar = eqObjective f g K T t₀Star :=
      optimalAsymptoticEffort_eq_of_isMinOn ht₀_mem hmin
    set t₀ : ℝ := t₀Star + T
    have ht₀_ge_T : T ≤ t₀ := by linarith [ht₀_mem.1]
    have ht₀_pos : 0 < t₀ := hT.trans_le ht₀_ge_T
    have heq_t₀ : eqObjective f g K T t₀ = Cstar := by
      rw [hCstar_eq]
      exact eqObjective_periodic hf hK t₀Star ht₀_mem.1
    set C₁ : ℝ := Cstar + δ / 2
    have hC₁_pos : 0 < C₁ := by positivity
    have hC₁_gt : eqObjective f g K T t₀ < C₁ := by
      rw [heq_t₀]; dsimp only [C₁]; linarith
    have hjump_tend : Tendsto (asymptoticJumpSol f g K 0 C₁ t₀) atTop (𝓝 1) :=
      (asymptoticJumpSol_zero_tendsto_one_iff hf hg hK hC₁_pos.le ht₀_pos).mpr hC₁_gt
    have hspec_jump := asymptoticJumpSol_spec hf hg hK ⟨le_rfl, zero_lt_one⟩ hC₁_pos.le ht₀_pos
    obtain ⟨_, hmem_j, _, _, _, _, hderiv_j, _, hderiv_j_t₀, _⟩ :=
      isAsymptoticJumpSol_iff.mp hspec_jump
    have hsol_j : IsOdefSol f t₀ (asymptoticJumpSol f g K 0 C₁ t₀) :=
      isOdefSol_iff.mpr ⟨fun t ht ↦ Ico_subset_Icc_self (hmem_j t (ht₀_pos.le.trans ht)),
        fun t ht ↦ by
          rcases eq_or_lt_of_le ht with rfl | hgt
          · exact hderiv_j_t₀
          · exact (hderiv_j t hgt).hasDerivWithinAt⟩
    have hgt_jump : maximalPeriodicSol f T t₀ < asymptoticJumpSol f g K 0 C₁ t₀ t₀ :=
      (tendsto_one_iff_gt_maximalPeriodicSol hf ht₀_pos.le hsol_j).mp hjump_tend
    have htend_pulse := tendsto_controlSol_singlePulse_atTop hf hg hK ⟨le_rfl, zero_lt_one⟩
      hC₁_pos.le ht₀_pos t₀ ht₀_pos.le
    have hev_gt := htend_pulse.eventually (Ioi_mem_nhds hgt_jump)
    filter_upwards [hev_gt, Ici_mem_atTop (max (1 / T) 1)] with S hS_gt hS_ge
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hS_ge)
    have h1S_le_t₀ : 1 / S ≤ t₀ :=
      ((div_le_iff₀ hS_pos).mpr
        ((div_le_iff₀ hT).mp ((le_max_left _ _).trans hS_ge) |>.trans_eq (mul_comm _ _))).trans
        ht₀_ge_T
    have hC₁_mem : C₁ ∈ admissibleEfforts f g K S :=
      (mem_admissibleEfforts_iff_gt_maximal hf hg hK hS_pos).mpr ⟨hC₁_pos, t₀, h1S_le_t₀, hS_gt⟩
    have hle_b : C₁ < b := by dsimp only [C₁, δ]; linarith
    exact (csInf_le (admissibleEfforts_bddBelow f g K S) hC₁_mem).trans_lt hle_b

end Papers.arxiv_2601_08630
