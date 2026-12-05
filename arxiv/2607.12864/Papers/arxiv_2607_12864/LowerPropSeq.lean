module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.SolutionDefs

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial Muller's Ratchet: Recursive Lower-Bound Mutation Proportions

Recursive sequence $\underline{\pi}_k(T)$ providing spatially uniform lower bounds for
$u_k(T, x) / u_0(T, x)$: recurrence identities, continuity, strict monotonicity on $[0, \infty)$
for $k \ge 1$, upper bound by the limiting equilibrium, and convergence
$\lim_{T \to \infty} \underline{\pi}_k(T) = \alpha_k (\mathfrak{Q}_{\min} /
\mathfrak{Q}_{\max})^k > 0$ (`arXiv:2607.12864`).

## Main declarations

* `lowerPropSeq`, `lowerPropSeq_succ`, `lowerPropSeq_succ_rate`: recursive lower-bound sequence
  $\underline{\pi}_k(T)$ and its recurrence identities.
* `continuous_lowerPropSeq`, `lowerPropSeq_nonneg`, `lowerPropSeq_strictMonoOn`,
  `lowerPropSeq_pos`: continuity, non-negativity, strict monotonicity, and positivity for
  $k \ge 1, T > 0$.
* `lowerPropSeq_le_limit`, `tendsto_lowerPropSeq`: uniform equilibrium upper bound and limit.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  * `\label{Paper02_evolution_proportions_characterisation}`,
    `\label{Paper02_evolution_proportion_time}`,
    `\label{Paper02_limit_time_lower_bound_prevalence_mutations}`: `lowerPropSeq`,
    `lowerPropSeq_succ`, `lowerPropSeq_strictMonoOn`, `lowerPropSeq_pos`,
    `tendsto_lowerPropSeq`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory Real Set
open scoped Topology Polynomial

/-- Recursive lower-bound sequence $\underline{\pi}_k(T)$ for $u_k(T, x) / u_0(T, x)$. -/
def lowerPropSeq (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, T =>
    μ * birthMin qPos * ∫ t in Icc (0 : ℝ) T, exp (-t * birthMax qPos * (1 - s 1) * (1 - μ))
  | k + 2, T => μ * s (k + 1) * birthMin qPos * ∫ t in Icc (0 : ℝ) T,
      lowerPropSeq s qPos μ (k + 1) (T - t) * exp (-t * birthMax qPos * (1 - s (k + 2)) * (1 - μ))

@[simp] theorem lowerPropSeq_zero (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ T : ℝ) :
    lowerPropSeq s qPos μ 0 T = 1 := by rfl

theorem lowerPropSeq_one (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ T : ℝ) :
    lowerPropSeq s qPos μ 1 T = μ * birthMin qPos *
      ∫ t in Icc (0 : ℝ) T, exp (-t * birthMax qPos * (1 - s 1) * (1 - μ)) := by rfl

theorem lowerPropSeq_add_two (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ) (k : ℕ) (T : ℝ) :
    lowerPropSeq s qPos μ (k + 2) T = μ * s (k + 1) * birthMin qPos * ∫ t in Icc (0 : ℝ) T,
      lowerPropSeq s qPos μ (k + 1) (T - t) *
        exp (-t * birthMax qPos * (1 - s (k + 2)) * (1 - μ)) := by rfl

theorem lowerPropSeq_succ {s : ℕ → ℝ} (hs : IsFitnessSeq s) (qPos : Polynomial ℝ) (μ : ℝ)
    (k : ℕ) (T : ℝ) :
    lowerPropSeq s qPos μ (k + 1) T = μ * s k * birthMin qPos * ∫ t in Icc (0 : ℝ) T,
      lowerPropSeq s qPos μ k (T - t) * exp (-t * birthMax qPos * (1 - s (k + 1)) * (1 - μ)) := by
  cases k with | zero => simp [lowerPropSeq, hs.zero_eq] | succ _ => rfl

theorem lowerPropSeq_of_nonpos (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : T ≤ 0) : lowerPropSeq s qPos μ k T = 0 := by
  have hvol : volume (Icc (0 : ℝ) T) = 0 := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_of_nonpos (by linarith)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m <;> simp [lowerPropSeq, Measure.restrict_eq_zero.mpr hvol]

@[simp] theorem lowerPropSeq_apply_zero (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) : lowerPropSeq s qPos μ k 0 = 0 :=
  lowerPropSeq_of_nonpos s qPos μ hk le_rfl

/-- Exact evaluation of $\int_0^T e^{-t a}\,dt = (1 - e^{-T a})/a$ for $a \ne 0, T \ge 0$. -/
theorem integral_Icc_exp_neg_mul {a T : ℝ} (ha : a ≠ 0) (hT : 0 ≤ T) :
    ∫ t in Icc (0 : ℝ) T, exp (-t * a) = (1 - exp (-T * a)) / a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  have hderiv (t : ℝ) : HasDerivAt (fun u : ℝ ↦ -exp (-u * a) / a) (exp (-t * a)) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ -u * a) (-a) t :=
      ((hasDerivAt_id t).neg.mul_const a).congr_deriv (by ring)
    exact (h1.exp.neg.div_const a).congr_deriv (by field_simp [ha])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
  simp only [neg_zero, zero_mul, exp_zero]; ring

/-- Grouped-rate form of the recursive identity `lowerPropSeq_succ`. -/
theorem lowerPropSeq_succ_rate {s : ℕ → ℝ} (hs : IsFitnessSeq s) (qPos : Polynomial ℝ)
    (μ : ℝ) (k : ℕ) (T : ℝ) :
    lowerPropSeq s qPos μ (k + 1) T = μ * s k * birthMin qPos * ∫ t in Icc (0 : ℝ) T,
      lowerPropSeq s qPos μ k (T - t) *
        exp (-t * (birthMax qPos * (1 - s (k + 1)) * (1 - μ))) := by
  rw [lowerPropSeq_succ hs]; congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by congr 2; ring

private lemma lowerPropSeq_succ_uncond (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ) (k : ℕ) (T : ℝ) :
    lowerPropSeq s qPos μ (k + 1) T =
      (if k = 0 then μ * birthMin qPos else μ * s k * birthMin qPos) *
        ∫ t in Icc (0 : ℝ) T, lowerPropSeq s qPos μ k (T - t) *
          exp (-t * (birthMax qPos * (1 - s (k + 1)) * (1 - μ))) := by
  cases k <;> simp only [lowerPropSeq, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  · congr 1; exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by
      simp only [one_mul]; congr 1; ring
  · congr 1; exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by congr 2; ring

theorem continuous_lowerPropSeq (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ) (k : ℕ) :
    Continuous (lowerPropSeq s qPos μ k) := by
  induction k with
  | zero => exact (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ))).congr fun _ ↦ rfl
  | succ k ih =>
    let a := birthMax qPos * (1 - s (k + 1)) * (1 - μ)
    let ck := if k = 0 then μ * birthMin qPos else μ * s k * birthMin qPos
    have hg_c : Continuous (fun u : ℝ ↦ lowerPropSeq s qPos μ k u * exp (u * a)) := by fun_prop
    have hc_base : Continuous (fun T : ℝ ↦ ck * (exp (-T * a) *
        ∫ u in (0 : ℝ)..max 0 T, lowerPropSeq s qPos μ k u * exp (u * a))) :=
      continuous_const.mul ((by fun_prop : Continuous _).mul
        ((intervalIntegral.continuous_primitive
          (fun u v ↦ hg_c.intervalIntegrable (μ := volume) u v) 0).comp
          (continuous_const.max continuous_id)))
    refine hc_base.congr fun T ↦ ?_
    rcases le_total T 0 with hT | hT
    · rw [max_eq_left hT, intervalIntegral.integral_same, mul_zero, mul_zero,
        lowerPropSeq_of_nonpos s qPos μ (Nat.succ_pos k) hT]
    · rw [max_eq_right hT, intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
        ← integral_const_mul, lowerPropSeq_succ_uncond]; congr 1
      have hsub : (∫ u in Icc (0 : ℝ) T, exp (-T * a) *
          (lowerPropSeq s qPos μ k u * exp (u * a))) =
          ∫ u in Icc (0 : ℝ) T, lowerPropSeq s qPos μ k u * exp (-(T - u) * a) :=
        setIntegral_congr_fun measurableSet_Icc fun u _ ↦ by
          rw [show -(T - u) * a = -T * a + u * a by ring, exp_add]; ring
      have hrefl : (∫ u in Icc (0 : ℝ) T, lowerPropSeq s qPos μ k u * exp (-(T - u) * a)) =
          ∫ t in Icc (0 : ℝ) T, lowerPropSeq s qPos μ k (T - t) * exp (-t * a) := by
        rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
          ← integral_sub_left_eq_self (fun u ↦ (Icc (0 : ℝ) T).indicator
            (fun v ↦ lowerPropSeq s qPos μ k v * exp (-(T - v) * a)) u) volume T]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        have hm : T - t ∈ Icc (0 : ℝ) T ↔ t ∈ Icc (0 : ℝ) T :=
          ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
            fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
        by_cases ht : t ∈ Icc (0 : ℝ) T
        · simp [ht, hm.mpr ht]
        · simp [ht, mt hm.mp ht]
      exact (hsub.trans hrefl).trans
        (setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by congr 2)

theorem lowerPropSeq_nonneg {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) (k : ℕ) (T : ℝ) :
    0 ≤ lowerPropSeq s qPos μ k T := by
  induction k generalizing T with
  | zero => simp
  | succ k ih =>
    rcases le_total T 0 with hT | hT
    · rw [lowerPropSeq_of_nonpos s qPos μ (Nat.succ_pos k) hT]
    · rw [lowerPropSeq_succ hmono.fitness]
      exact mul_nonneg (mul_nonneg (mul_nonneg hmono.mu_mem.1.le (hmono.s_pos k).le)
        hmono.birthMin_pos.le) (setIntegral_nonneg measurableSet_Icc fun t _ ↦
          mul_nonneg (ih (T - t)) (exp_pos _).le)

private lemma lowerPropSeq_strictMonoOn_aux {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) :
    ∀ k : ℕ, MonotoneOn (lowerPropSeq s qPos μ k) (Ici 0) ∧
      (∀ T > 0, 0 < lowerPropSeq s qPos μ k T) ∧
      (1 ≤ k → StrictMonoOn (lowerPropSeq s qPos μ k) (Ici 0)) := by
  intro k; induction k with
  | zero => exact ⟨fun _ _ _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun h ↦ absurd h (by omega)⟩
  | succ k ih =>
    obtain ⟨hmon_k, hpos_k, _⟩ := ih
    have hstrict : StrictMonoOn (lowerPropSeq s qPos μ (k + 1)) (Ici 0) := by
      intro T₁ hT₁ T₂ _ hlt
      let g := lowerPropSeq s qPos μ k; let a := birthMax qPos * (1 - s (k + 1)) * (1 - μ)
      have hc_pos := mul_pos (mul_pos hmono.mu_mem.1 (hmono.s_pos k)) hmono.birthMin_pos
      have hc_g := continuous_lowerPropSeq s qPos μ k
      have hcont (S : ℝ) : Continuous (fun t : ℝ ↦ g (S - t) * exp (-t * a)) := by
        dsimp [g]; fun_prop
      have hdisj : Disjoint (Icc (0 : ℝ) T₁) (Ioc T₁ T₂) :=
        Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2.not_gt h₂.1
      have hsplit : (∫ t in Icc (0 : ℝ) T₂, g (T₂ - t) * exp (-t * a)) =
          (∫ t in Icc (0 : ℝ) T₁, g (T₂ - t) * exp (-t * a)) +
            ∫ t in Ioc T₁ T₂, g (T₂ - t) * exp (-t * a) := by
        rw [← Icc_union_Ioc_eq_Icc hT₁ hlt.le, setIntegral_union hdisj measurableSet_Ioc
          (hcont T₂).integrableOn_Icc (hcont T₂).integrableOn_Ioc]
      have hle₁ : (∫ t in Icc (0 : ℝ) T₁, g (T₁ - t) * exp (-t * a)) ≤
          ∫ t in Icc (0 : ℝ) T₁, g (T₂ - t) * exp (-t * a) :=
        setIntegral_mono_on (hcont T₁).integrableOn_Icc (hcont T₂).integrableOn_Icc
          measurableSet_Icc fun t ht ↦ mul_le_mul_of_nonneg_right (hmon_k
            (mem_Ici.mpr (sub_nonneg.mpr ht.2)) (mem_Ici.mpr (by linarith [ht.1, ht.2, hlt]))
            (by linarith)) (exp_pos _).le
      let mid := (T₁ + T₂) / 2; have hd_pos : 0 < (T₂ - T₁) / 2 := by linarith
      let δ := g ((T₂ - T₁) / 2) * exp (-T₂ * a)
      have htail_pos : 0 < ∫ t in Ioc T₁ T₂, g (T₂ - t) * exp (-t * a) := by
        have hsub_int : (∫ t in Ioc T₁ mid, g (T₂ - t) * exp (-t * a)) ≤
            ∫ t in Ioc T₁ T₂, g (T₂ - t) * exp (-t * a) :=
          setIntegral_mono_set (hcont T₂).integrableOn_Ioc
            ((ae_restrict_mem measurableSet_Ioc).mono fun t _ ↦
              mul_nonneg (lowerPropSeq_nonneg hmono k _) (exp_pos _).le)
            (Eventually.of_forall fun t ht ↦ ⟨ht.1, ht.2.trans (by dsimp [mid]; linarith)⟩)
        have hlow : (∫ _ in Ioc T₁ mid, δ) ≤ ∫ t in Ioc T₁ mid, g (T₂ - t) * exp (-t * a) := by
          refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
            (hcont T₂).integrableOn_Ioc measurableSet_Ioc fun t ht ↦ ?_
          have hml : (T₂ - T₁) / 2 ≤ T₂ - t := by dsimp [mid] at ht; linarith [ht.2]
          have ha_pos : 0 < a := mul_pos (mul_pos hmono.birthMax_pos
            (hmono.one_sub_s_pos (Nat.succ_pos k))) (sub_pos.mpr hmono.mu_mem.2)
          exact mul_le_mul (hmon_k (mem_Ici.mpr hd_pos.le) (mem_Ici.mpr (hd_pos.le.trans hml))
            hml) (exp_le_exp.mpr (by nlinarith [ht.2, show mid ≤ T₂ by dsimp [mid]; linarith]))
            (exp_pos _).le (lowerPropSeq_nonneg hmono k _)
        have hconst_pos : 0 < ∫ _ in Ioc T₁ mid, δ := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le (by dsimp [mid]; linarith),
            smul_eq_mul]
          exact mul_pos (by dsimp [mid]; linarith) (mul_pos (hpos_k _ hd_pos) (exp_pos _))
        exact (hconst_pos.trans_le hlow).trans_le hsub_int
      rw [lowerPropSeq_succ_rate hmono.fitness _ _ k T₁,
        lowerPropSeq_succ_rate hmono.fitness _ _ k T₂]
      exact mul_lt_mul_of_pos_left (by linarith) hc_pos
    refine ⟨hstrict.monotoneOn, fun T hT ↦ ?_, fun _ ↦ hstrict⟩
    simpa [lowerPropSeq_apply_zero s qPos μ (Nat.succ_pos k)] using
      hstrict (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT.le) hT

/-- Strict monotonicity of $T \mapsto \underline{\pi}_k(T)$ on $[0, \infty)$ for $k \ge 1$. -/
theorem lowerPropSeq_strictMonoOn {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (lowerPropSeq s qPos μ k) (Ici 0) :=
  (lowerPropSeq_strictMonoOn_aux hmono k).2.2 hk

/-- Strict positivity $\underline{\pi}_k(T) > 0$ for $k \ge 1$ and $T > 0$. -/
theorem lowerPropSeq_pos {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) {k : ℕ} (_hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) :
    0 < lowerPropSeq s qPos μ k T :=
  (lowerPropSeq_strictMonoOn_aux hmono k).2.1 T hT

theorem lowerPropSeq_le_limit {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) (k : ℕ) (T : ℝ) :
    lowerPropSeq s qPos μ k T ≤ alphaSeq μ s k * (birthMin qPos / birthMax qPos) ^ k := by
  induction k generalizing T with
  | zero => simp
  | succ k ih =>
    have hlim_pos := mul_pos (hmono.alphaSeq_pos (k + 1))
      (pow_pos (div_pos hmono.birthMin_pos hmono.birthMax_pos) (k + 1))
    rcases le_total T 0 with hT | hT
    · rw [lowerPropSeq_of_nonpos s qPos μ (Nat.succ_pos k) hT]; exact hlim_pos.le
    · let a := birthMax qPos * (1 - s (k + 1)) * (1 - μ)
      let Lk := alphaSeq μ s k * (birthMin qPos / birthMax qPos) ^ k
      have ha_pos : 0 < a := mul_pos (mul_pos hmono.birthMax_pos
        (hmono.one_sub_s_pos (Nat.succ_pos k))) (sub_pos.mpr hmono.mu_mem.2)
      have hc_nn := mul_nonneg (mul_nonneg hmono.mu_mem.1.le (hmono.s_pos k).le)
        hmono.birthMin_pos.le
      have hc_l := continuous_lowerPropSeq s qPos μ k
      have hcont : Continuous (fun t : ℝ ↦ lowerPropSeq s qPos μ k (T - t) * exp (-t * a)) := by
        fun_prop
      have hcont_m : Continuous (fun t : ℝ ↦ Lk * exp (-t * a)) := by fun_prop
      have hint_le : (∫ t in Icc (0 : ℝ) T, lowerPropSeq s qPos μ k (T - t) * exp (-t * a)) ≤
          Lk * ((1 - exp (-T * a)) / a) :=
        (setIntegral_mono_on hcont.integrableOn_Icc hcont_m.integrableOn_Icc measurableSet_Icc
          fun t _ ↦ mul_le_mul_of_nonneg_right (ih (T - t)) (exp_pos _).le).trans_eq
          (by rw [integral_const_mul, integral_Icc_exp_neg_mul ha_pos.ne' hT])
      have hLk_nn := mul_nonneg (hmono.alphaSeq_pos k).le
        (pow_nonneg (div_nonneg hmono.birthMin_pos.le hmono.birthMax_pos.le) k)
      have hdiv_le := div_le_div_of_nonneg_right (by linarith [exp_pos (-T * a)] :
        1 - exp (-T * a) ≤ 1) ha_pos.le
      rw [lowerPropSeq_succ_rate hmono.fitness]
      refine (mul_le_mul_of_nonneg_left (hint_le.trans (mul_le_mul_of_nonneg_left hdiv_le hLk_nn))
        hc_nn).trans_eq ?_
      dsimp [Lk, a]; rw [alphaSeq_succ, pow_succ]
      field_simp [(sub_pos.mpr hmono.mu_mem.2).ne',
        (hmono.one_sub_s_pos (Nat.succ_pos k)).ne', hmono.birthMax_pos.ne']

/-- Convergence $\lim_{T \to \infty} \underline{\pi}_k(T) = \alpha_k (\mathfrak{Q}_{\min} /
\mathfrak{Q}_{\max})^k > 0$. -/
theorem tendsto_lowerPropSeq {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) (k : ℕ) :
    Tendsto (lowerPropSeq s qPos μ k) atTop
        (𝓝 (alphaSeq μ s k * (birthMin qPos / birthMax qPos) ^ k)) ∧
      0 < alphaSeq μ s k * (birthMin qPos / birthMax qPos) ^ k := by
  have hpos (j : ℕ) := mul_pos (hmono.alphaSeq_pos j)
    (pow_pos (div_pos hmono.birthMin_pos hmono.birthMax_pos) j)
  refine ⟨?_, hpos k⟩
  induction k with
  | zero =>
    simp only [alphaSeq_zero, pow_zero, mul_one]
    exact tendsto_const_nhds.congr fun _ ↦ (lowerPropSeq_zero _ _ _ _).symm
  | succ k ih =>
    let Lk := alphaSeq μ s k * (birthMin qPos / birthMax qPos) ^ k
    let L1 := alphaSeq μ s (k + 1) * (birthMin qPos / birthMax qPos) ^ (k + 1)
    let a := birthMax qPos * (1 - s (k + 1)) * (1 - μ); let c := μ * s k * birthMin qPos
    have ha_pos : 0 < a := mul_pos (mul_pos hmono.birthMax_pos
      (hmono.one_sub_s_pos (Nat.succ_pos k))) (sub_pos.mpr hmono.mu_mem.2)
    have hc_pos := mul_pos (mul_pos hmono.mu_mem.1 (hmono.s_pos k)) hmono.birthMin_pos
    have hL_rel : c * Lk / a = L1 := by
      dsimp [c, Lk, L1, a]; rw [alphaSeq_succ, pow_succ]
      field_simp [(sub_pos.mpr hmono.mu_mem.2).ne',
        (hmono.one_sub_s_pos (Nat.succ_pos k)).ne', hmono.birthMax_pos.ne']
    refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦
      Eventually.of_forall fun T ↦ (lowerPropSeq_le_limit hmono (k + 1) T).trans_lt hb⟩
    by_cases hb0 : b < 0
    · exact (eventually_gt_atTop 0).mono fun T hT ↦
        hb0.trans (lowerPropSeq_pos hmono (Nat.succ_pos k) hT)
    push Not at hb0
    let l' := Lk * ((b + 2 * L1) / (3 * L1)); have hL1_pos : 0 < L1 := hpos (k + 1)
    have hl'_lt : l' < Lk :=
      mul_lt_of_lt_one_right (hpos k) ((div_lt_one (by positivity)).mpr (by linarith))
    obtain ⟨S, hS⟩ := eventually_atTop.mp (ih.eventually (eventually_gt_nhds hl'_lt))
    have hexp_zero : Tendsto (fun M : ℝ ↦ exp (-M * a)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (Filter.tendsto_id.atTop_mul_const ha_pos))).congr fun M ↦ by simp [neg_mul]
    have hlim_M : Tendsto (fun M : ℝ ↦ c * l' * ((1 - exp (-M * a)) / a)) atTop
        (𝓝 ((b + 2 * L1) / 3)) := by
      have hval : c * l' * ((1 - 0) / a) = (b + 2 * L1) / 3 := by
        dsimp [l']
        have hstep : c * (Lk * ((b + 2 * L1) / (3 * L1))) * ((1 - 0) / a) =
            (c * Lk / a) * ((b + 2 * L1) / (3 * L1)) := by ring
        rw [hstep, hL_rel]; field_simp [hL1_pos.ne']
      exact hval ▸ tendsto_const_nhds.mul ((tendsto_const_nhds.sub hexp_zero).div_const a)
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (hlim_M.eventually (eventually_gt_nhds (by linarith : b < (b + 2 * L1) / 3)))
    let M' := max 1 M; have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
    refine (eventually_ge_atTop (max 0 S + M')).mono fun T hT ↦
      (hM M' (le_max_right 1 M)).trans_le ?_
    have hc_l := continuous_lowerPropSeq s qPos μ k
    have hcont : Continuous (fun t : ℝ ↦ lowerPropSeq s qPos μ k (T - t) * exp (-t * a)) := by
      fun_prop
    have hcont_l : Continuous (fun t : ℝ ↦ l' * exp (-t * a)) := by fun_prop
    rw [lowerPropSeq_succ_rate hmono.fitness, mul_assoc c]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    have hlow_eq : l' * ((1 - exp (-M' * a)) / a) = ∫ t in Icc (0 : ℝ) M', l' * exp (-t * a) := by
      rw [integral_const_mul, integral_Icc_exp_neg_mul ha_pos.ne' hM'_pos.le]
    exact hlow_eq.trans_le ((setIntegral_mono_on hcont_l.integrableOn_Icc hcont.integrableOn_Icc
      measurableSet_Icc fun t ht ↦ mul_le_mul_of_nonneg_right
        (hS (T - t) (by linarith [ht.2, le_max_right 0 S])).le (exp_pos _).le).trans
      (setIntegral_mono_set hcont.integrableOn_Icc ((ae_restrict_mem measurableSet_Icc).mono
        fun t _ ↦ mul_nonneg (lowerPropSeq_nonneg hmono k _) (exp_pos _).le)
        (Eventually.of_forall fun t ht ↦ ⟨ht.1, ht.2.trans (by linarith [le_max_left 0 S])⟩)))

end Papers.arxiv_2607_12864
