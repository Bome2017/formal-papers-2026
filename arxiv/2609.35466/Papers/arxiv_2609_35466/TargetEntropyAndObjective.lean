module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35466.BoundedLogDensityAndThreePoint
public import Papers.arxiv_2609_35466.SquashedGaussian

import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Target Entropy Continuity (`thm:main_value_bound`), Uniform KL Bounds, and Objective Decomposition

Formalization of uniform KL bounds, Theorem 5 (entropy continuity relative to KL divergence),
and the log-cosh potential
decomposition of the reverse-KL actor objective for *An analysis of Mirror-Descent Soft
Actor-Critic*
(`arXiv:2609.35466v1`):

* `klDiv_actorPolicy_le_of_boundedLogDensity`, `klDiv_actorPolicy_mirrorTarget_le`,
  `klDiv_actorPolicy_gibbsTarget_le`: uniform bound
  $\mathrm{KL}(\pi_w(\cdot \mid s) \mid \pi) \le K_{\Sigma, \mathrm{R}} + C = M_J$.
* `entropyKLContConst`, `abs_actionEntropy_actorPolicy_sub_mirrorTarget_le`:
  $|\mathrm{H}(\pi_{w}(\cdot \mid s)) - \mathrm{H}(\pi^n(\cdot \mid s))| \le C_{\mathrm{KL}}
  \sqrt{\mathrm{KL}(\pi_w(\cdot \mid s) \mid \pi^n(\cdot \mid s))}$.
* `gibbsKernel_zero_eq`, `klDiv_actorPolicy_gibbsKernel_eq`, `actorObjective_gibbsKernel_eq`:
  unified decomposition for `gibbsKernel g` covering all
  $n \in \mathbb{N}$ of both `mirrorTarget` and `gibbsTarget` (including $n = 0$ via $g = 0$).

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Appendix D.
  * Appendix F (`\label{lemma:policy_drift}`, Eq. (1455)–(1459)).
  * Appendix G.1 & G.2.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

/-! ### Uniform KL bounds and Theorem 5 (`thm:main_value_bound`, `eq:KL_continuity`) -/

private lemma integrable_llr_of_boundedLogDensity {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (w : EuclideanSpace ℝ (Fin d)) (s : S)
    {m : Measure (ActionSpace M)} (hm : HasBoundedLogDensity m) :
    Integrable (llr m (actionLebesgue M)) (actorPolicy x hx σ w s) := by
  let _ := hm.isProbabilityMeasure
  obtain ⟨C, _, hC⟩ := (hasBoundedLogDensity_iff.mp hm).2.2.2
  refine Integrable.of_bound (measurable_llr _ _).aestronglyMeasurable C ?_
  filter_upwards [(actorPolicy_absolutelyContinuous_actionLebesgue x hx hσ w s).ae_le hC]
    with a ha
  rwa [Real.norm_eq_abs]

theorem klDiv_actorPolicy_ne_top_of_boundedLogDensity {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (w : EuclideanSpace ℝ (Fin d)) (s : S)
    {m : Measure (ActionSpace M)} (hm : HasBoundedLogDensity m) :
    klDiv (actorPolicy x hx σ w s) m ≠ ∞ := by
  let πw := actorPolicy x hx σ w s
  let _ := hm.isProbabilityMeasure
  have hac_Λ := actorPolicy_absolutelyContinuous_actionLebesgue x hx hσ w s
  have hac_m : πw ≪ m := hac_Λ.trans hm.lebesgue_ac
  have hchain := TauCeti.llr_add_llr hac_m hac_Λ
  have hsub : llr πw m =ᵐ[πw] fun a ↦ llr πw (actionLebesgue M) a - llr m (actionLebesgue M) a :=
    Filter.Eventually.mono hchain fun a ha ↦ by
      simp only [Pi.add_apply] at ha
      linarith
  have hint : Integrable (llr πw m) πw :=
    ((integrable_llr_actorPolicy x hx hσ w s).sub
      (integrable_llr_of_boundedLogDensity x hx hσ w s hm)).congr hsub.symm
  exact klDiv_ne_top_iff.mpr ⟨hac_m, hint⟩

private lemma toReal_klDiv_actorPolicy_eq {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (w : EuclideanSpace ℝ (Fin d)) (s : S)
    {m : Measure (ActionSpace M)} (hm : HasBoundedLogDensity m) :
    (klDiv (actorPolicy x hx σ w s) m).toReal =
      -actionEntropy (actorPolicy x hx σ w s) -
        ∫ a, llr m (actionLebesgue M) a ∂(actorPolicy x hx σ w s) := by
  let πw := actorPolicy x hx σ w s
  let _ := hm.isProbabilityMeasure
  have hac_Λ := actorPolicy_absolutelyContinuous_actionLebesgue x hx hσ w s
  have hac_m : πw ≪ m := hac_Λ.trans hm.lebesgue_ac
  have hchain := TauCeti.llr_add_llr hac_m hac_Λ
  have hsub : llr πw m =ᵐ[πw] fun a ↦ llr πw (actionLebesgue M) a - llr m (actionLebesgue M) a :=
    Filter.Eventually.mono hchain fun a ha ↦ by
      simp only [Pi.add_apply] at ha
      linarith
  rw [toReal_klDiv_of_measure_eq hac_m (by rw [measure_univ, measure_univ]),
    integral_congr_ae hsub,
    integral_sub (integrable_llr_actorPolicy x hx hσ w s)
      (integrable_llr_of_boundedLogDensity x hx hσ w s hm),
    actionEntropy_eq_neg_integral_llr _ hac_Λ]
  ring

/-- Uniform KL upper bound against any bounded-log-density measure
(`eq:KL_difference_bound_by_logdens`, `main_arxiv.tex` Eq. (2197)–(2199), Eq. (1455)–(1459)):
if $|\log \frac{dm}{d\Lambda}| \le C$ $\Lambda$-a.e. and $w \in \mathfrak{B}(\mathrm{R})$, then
$\mathrm{KL}(\pi_w(\cdot \mid s) \mid m) \le K_{\Sigma, \mathrm{R}} + C$. -/
theorem klDiv_actorPolicy_le_of_boundedLogDensity {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ paramBall d R) (s : S) {m : Measure (ActionSpace M)} (hm : HasBoundedLogDensity m)
    {C : ℝ} (hC : ∀ᵐ a ∂actionLebesgue M, |llr m (actionLebesgue M) a| ≤ C) :
    (klDiv (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s) m).toReal ≤
      entropyLowerBound M σ R + C := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  let πw := actorPolicy x hx_meas σ w s
  have hkl_eq := toReal_klDiv_actorPolicy_eq x hx_meas hσ w s hm
  have hent := entropyLowerBound_le_actionEntropy_actorPolicy hx hσ hw s
  have hac_Λ := actorPolicy_absolutelyContinuous_actionLebesgue x hx_meas hσ w s
  have hneg_le : -∫ a, llr m (actionLebesgue M) a ∂πw ≤ C := by
    calc -∫ a, llr m (actionLebesgue M) a ∂πw
        ≤ |∫ a, llr m (actionLebesgue M) a ∂πw| := neg_le_abs _
      _ ≤ C := by
          have hle := norm_integral_le_of_norm_le_const (μ := πw) (C := C)
            (hac_Λ.ae_le (hC.mono fun a ha ↦ by rwa [Real.norm_eq_abs]))
          simpa [Real.norm_eq_abs, probReal_univ, mul_one] using hle
  linarith

/-- Uniform KL bound against `mirrorTarget`:
$\mathrm{KL}(\pi_w(\cdot \mid s) \mid \pi^n(\cdot \mid s)) \le
K_{\Sigma, \mathrm{R}} + \frac{2\widehat{Q}_{\max}}{\tau}$ (`M_J`). -/
theorem klDiv_actorPolicy_mirrorTarget_le {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R lam QMax : ℝ} (hlam : 0 < lam)
    (hτlam : mdp.tau * lam ≤ 1) (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (hQ : ∀ k, ‖QHat k‖ ≤ QMax)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ paramBall d R) (n : ℕ) (s : S) :
    (klDiv (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s)
      (mirrorTarget mdp lam QHat n s)).toReal ≤
      entropyLowerBound M σ R + 2 * QMax / mdp.tau :=
  klDiv_actorPolicy_le_of_boundedLogDensity hx hσ hw s
    (hasBoundedLogDensity_mirrorTarget mdp lam QHat n s)
    (abs_llr_mirrorTarget_le mdp hlam hτlam hQMax QHat hQ n s)

/-- Uniform KL bound against `gibbsTarget`:
$\mathrm{KL}(\pi_w(\cdot \mid s) \mid \pi_{\mathrm{G}}^n(\cdot \mid s)) \le
K_{\Sigma, \mathrm{R}} + \frac{2\widehat{Q}_{\max}}{\tau}$ (`M_G`). -/
theorem klDiv_actorPolicy_gibbsTarget_le {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R QMax : ℝ} (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (hQ : ∀ k, ‖QHat k‖ ≤ QMax)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ paramBall d R) (n : ℕ) (s : S) :
    (klDiv (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s)
      (gibbsTarget mdp QHat n s)).toReal ≤
      entropyLowerBound M σ R + 2 * QMax / mdp.tau :=
  klDiv_actorPolicy_le_of_boundedLogDensity hx hσ hw s
    (hasBoundedLogDensity_gibbsTarget mdp QHat n s)
    (abs_llr_gibbsTarget_le mdp hQMax QHat hQ n s)

/-- Uniform KL-entropy continuity bound for any $m \in M_\Lambda$ with
$|\log \frac{dm}{d\Lambda}| \le C$ (`main_arxiv.tex` Eq. (2225)–(2239)). -/
theorem abs_actionEntropy_sub_le_of_boundedLogDensity {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ paramBall d R) (s : S) {m : Measure (ActionSpace M)} (hm : HasBoundedLogDensity m)
    {C : ℝ} (hC_nn : 0 ≤ C) (hC : ∀ᵐ a ∂actionLebesgue M, |llr m (actionLebesgue M) a| ≤ C) :
    |actionEntropy (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s) - actionEntropy m| ≤
      (√(entropyLowerBound M σ R + C) + √2 * C) *
        √(klDiv (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s) m).toReal := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  let πw := actorPolicy x hx_meas σ w s
  let _ := hm.isProbabilityMeasure
  have hac_Λ := actorPolicy_absolutelyContinuous_actionLebesgue x hx_meas hσ w s
  have hne := klDiv_actorPolicy_ne_top_of_boundedLogDensity x hx_meas hσ w s hm
  have hkl_eq := toReal_klDiv_actorPolicy_eq x hx_meas hσ w s hm
  have hent_m := actionEntropy_eq_neg_integral_llr m hm.ac_lebesgue
  let fTrunc : ActionSpace M → ℝ := fun a ↦
    if |llr m (actionLebesgue M) a| ≤ C then llr m (actionLebesgue M) a else 0
  have hf_meas : Measurable fTrunc :=
    Measurable.ite ((continuous_abs.measurable.comp (measurable_llr _ _)) measurableSet_Iic)
      (measurable_llr _ _) measurable_const
  let fB : BoundedBorelMap (ActionSpace M) ℝ :=
    BoundedBorelMap.ofFunction fTrunc hf_meas ⟨C, hC_nn, fun a ↦ by
      dsimp only [fTrunc]
      split_ifs with h
      · rwa [Real.norm_eq_abs]
      · simpa using hC_nn⟩
  have hfB_norm : ‖fB‖ ≤ C := by
    refine (BoundedBorelMap.norm_le hC_nn).mpr fun a ↦ ?_
    rw [BoundedBorelMap.ofFunction_apply]
    dsimp only [fTrunc]
    split_ifs with h
    · rwa [Real.norm_eq_abs]
    · simpa using hC_nn
  have hint_πw_eq : ∫ a, llr m (actionLebesgue M) a ∂πw = ∫ a, fB a ∂πw := by
    refine integral_congr_ae ?_
    filter_upwards [hac_Λ.ae_le hC] with a ha
    rw [BoundedBorelMap.ofFunction_apply]
    dsimp only [fTrunc]
    exact (ite_eq_left_iff.mpr fun hbad ↦ absurd ha hbad).symm
  have hint_m_eq : ∫ a, llr m (actionLebesgue M) a ∂m = ∫ a, fB a ∂m := by
    refine integral_congr_ae ?_
    filter_upwards [hm.ac_lebesgue.ae_le hC] with a ha
    rw [BoundedBorelMap.ofFunction_apply]
    dsimp only [fTrunc]
    exact (ite_eq_left_iff.mpr fun hbad ↦ absurd ha hbad).symm
  have hpinsker : |∫ a, llr m (actionLebesgue M) a ∂πw - ∫ a, llr m (actionLebesgue M) a ∂m| ≤
      √2 * C * √(klDiv πw m).toReal := by
    rw [hint_πw_eq, hint_m_eq]
    calc |∫ a, fB a ∂πw - ∫ a, fB a ∂m|
        ≤ ‖fB‖ * √(2 * (klDiv πw m).toReal) :=
          abs_integral_sub_le_norm_mul_sqrt_two_klDiv πw m hne fB
      _ ≤ C * √(2 * (klDiv πw m).toReal) := by gcongr
      _ = √2 * C * √(klDiv πw m).toReal := by
          rw [Real.sqrt_mul (by norm_num)]; ring
  have hkl_le := klDiv_actorPolicy_le_of_boundedLogDensity hx hσ hw s hm hC
  have hkl_nn : 0 ≤ (klDiv πw m).toReal := ENNReal.toReal_nonneg
  have hkl_self : (klDiv πw m).toReal ≤ √(entropyLowerBound M σ R + C) * √(klDiv πw m).toReal := by
    calc (klDiv πw m).toReal
        = √(klDiv πw m).toReal * √(klDiv πw m).toReal := (Real.mul_self_sqrt hkl_nn).symm
      _ ≤ √(entropyLowerBound M σ R + C) * √(klDiv πw m).toReal := by
          gcongr
  have hdiff_eq : actionEntropy πw - actionEntropy m =
      -(klDiv πw m).toReal - (∫ a, llr m (actionLebesgue M) a ∂πw -
        ∫ a, llr m (actionLebesgue M) a ∂m) := by
    linarith
  calc |actionEntropy πw - actionEntropy m|
      ≤ |(klDiv πw m).toReal| +
          |∫ a, llr m (actionLebesgue M) a ∂πw - ∫ a, llr m (actionLebesgue M) a ∂m| := by
        rw [hdiff_eq]
        simpa [abs_neg] using abs_sub (-(klDiv πw m).toReal)
          (∫ a, llr m (actionLebesgue M) a ∂πw - ∫ a, llr m (actionLebesgue M) a ∂m)
    _ = (klDiv πw m).toReal +
          |∫ a, llr m (actionLebesgue M) a ∂πw - ∫ a, llr m (actionLebesgue M) a ∂m| := by
        rw [abs_of_nonneg hkl_nn]
    _ ≤ √(entropyLowerBound M σ R + C) * √(klDiv πw m).toReal +
          √2 * C * √(klDiv πw m).toReal := add_le_add hkl_self hpinsker
    _ = (√(entropyLowerBound M σ R + C) + √2 * C) * √(klDiv πw m).toReal := by ring

/-- Explicit entropy-continuity constant
$C_{\mathrm{KL}} = \sqrt{K_{\Sigma, \mathrm{R}} + 2\widehat{Q}_{\max}/\tau} +
\sqrt{2}\frac{2\widehat{Q}_{\max}}{\tau}$ (`main_arxiv.tex` Eq. (2233)–(2279)). -/
def entropyKLContConst {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (σ : Fin M → ℝ) (R QMax : ℝ) : ℝ :=
  √(entropyLowerBound M σ R + 2 * QMax / mdp.tau) + √2 * (2 * QMax / mdp.tau)

theorem entropyKLContConst_nonneg {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {σ : Fin M → ℝ} (_hσ : ∀ i, 0 < σ i)
    {R QMax : ℝ} (hQMax : 0 ≤ QMax) :
    0 ≤ entropyKLContConst mdp σ R QMax := by
  have h2 : 0 ≤ √2 * (2 * QMax / mdp.tau) :=
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg zero_le_two hQMax) mdp.tau_pos.le)
  exact add_nonneg (Real.sqrt_nonneg _) h2

/-- **Theorem 5, explicit form**:
for every $w \in \mathfrak{B}(\mathrm{R})$, $n \in \mathbb{N}$, and $s \in S$,
$|\mathrm{H}(\pi_w(\cdot \mid s)) - \mathrm{H}(\pi^n(\cdot \mid s))| \le
C_{\mathrm{KL}} \sqrt{\mathrm{KL}(\pi_w(\cdot \mid s) \mid \pi^n(\cdot \mid s))}$. -/
theorem abs_actionEntropy_actorPolicy_sub_mirrorTarget_le
    {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R lam QMax : ℝ} (hlam : 0 < lam)
    (hτlam : mdp.tau * lam ≤ 1) (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (hQ : ∀ k, ‖QHat k‖ ≤ QMax)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ paramBall d R) (n : ℕ) (s : S) :
    |actionEntropy (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s) -
        actionEntropy (mirrorTarget mdp lam QHat n s)| ≤
      entropyKLContConst mdp σ R QMax *
        √(klDiv (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s)
          (mirrorTarget mdp lam QHat n s)).toReal :=
  abs_actionEntropy_sub_le_of_boundedLogDensity hx hσ hw s
    (hasBoundedLogDensity_mirrorTarget mdp lam QHat n s)
    (div_nonneg (mul_nonneg zero_le_two hQMax) mdp.tau_pos.le)
    (abs_llr_mirrorTarget_le mdp hlam hτlam hQMax QHat hQ n s)

/-- **Theorem 5**:
there exists $C_{\mathrm{KL}} \ge 0$ such that for all $n \in \mathbb{N}$, $s \in S$, and
$w \in \mathfrak{B}(\mathrm{R})$,
$|\mathrm{H}(\pi_w(\cdot \mid s)) - \mathrm{H}(\pi^n(\cdot \mid s))| \le
C_{\mathrm{KL}} \sqrt{\mathrm{KL}(\pi_w(\cdot \mid s) \mid \pi^n(\cdot \mid s))}$. -/
theorem thm_main_value_bound {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (R : ℝ) {lam QMax : ℝ} (hlam : 0 < lam)
    (hτlam : mdp.tau * lam ≤ 1) (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (hQ : ∀ k, ‖QHat k‖ ≤ QMax) :
    ∃ CKL : ℝ, 0 ≤ CKL ∧
      ∀ (n : ℕ) (s : S) {w : EuclideanSpace ℝ (Fin d)}, w ∈ paramBall d R →
        |actionEntropy (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s) -
            actionEntropy (mirrorTarget mdp lam QHat n s)| ≤
          CKL * √(klDiv (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s)
            (mirrorTarget mdp lam QHat n s)).toReal :=
  ⟨entropyKLContConst mdp σ R QMax, entropyKLContConst_nonneg mdp hσ hQMax,
    fun n s _ hw ↦
      abs_actionEntropy_actorPolicy_sub_mirrorTarget_le mdp hx hσ hlam hτlam hQMax QHat hQ hw n s⟩

/-! ### Log-cosh potential decomposition (`eq:uniform_objective_decomp`, `eq:uniform_J_decomp`) -/

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_two_sum_log_cosh_gaussian {M : ℕ} (m : EuclideanSpace ℝ (Fin M))
    (σ : Fin M → ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦
      2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))) (multivariateGaussian m (diagCov σ)) := by
  refine Integrable.const_mul ?_ 2
  have hm_cosh : Measurable fun u : EuclideanSpace ℝ (Fin M) ↦
      ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) :=
    Finset.measurable_sum _ fun i _ ↦
      Real.measurable_log.comp (Real.continuous_cosh.comp (PiLp.continuous_apply 2 _ i)).measurable
  have hL1 : ∀ i : Fin M, Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦ |u.ofLp i|)
      (multivariateGaussian m (diagCov σ)) := by
    intro i
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin M)) := PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i
    exact (IsGaussian.integrable_dual (multivariateGaussian m (diagCov σ)) L).norm
  have hsum_abs : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦ ∑ i : Fin M, |u.ofLp i|)
      (multivariateGaussian m (diagCov σ)) :=
    integrable_finset_sum_fun Finset.univ fun i _ ↦ hL1 i
  refine hsum_abs.mono' hm_cosh.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  have hnn : 0 ≤ ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) :=
    Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (Real.one_le_cosh _)
  rw [Real.norm_of_nonneg hnn]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcosh : Real.cosh (u.ofLp i) ≤ Real.exp |u.ofLp i| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self (u.ofLp i)),
      Real.exp_le_exp.mpr (neg_le_abs (u.ofLp i))]
  simpa [Real.log_exp] using Real.log_le_log (Real.cosh_pos _) hcosh

/-- `gibbsKernel 0` equals the constant uniform kernel `Kernel.const S (actionLebesgue M)`,
unifying the $n = 0$ initialization $\pi^0 = \pi_{\mathrm{G}}^0 = \Lambda$ with the $n + 1$
Gibbs updates. -/
theorem gibbsKernel_zero_eq {S : Type*} [MeasurableSpace S] (M : ℕ) :
    gibbsKernel (0 : BoundedBorelMap (S × ActionSpace M) ℝ) =
      Kernel.const S (actionLebesgue M) := by
  ext s B hB
  rw [gibbsKernel_apply, Kernel.const_apply, gibbsPosterior_apply _ _ hB]
  have hpart : gibbsPartition (actionLebesgue M)
      (fun a ↦ (0 : BoundedBorelMap (S × ActionSpace M) ℝ) (s, a)) = 1 := by
    rw [gibbsPartition_eq_integral]
    simp
  have hdens : ∀ a : ActionSpace M,
      gibbsDensity (actionLebesgue M)
        (fun a' ↦ (0 : BoundedBorelMap (S × ActionSpace M) ℝ) (s, a')) a = 1 := fun a ↦ by
    rw [gibbsDensity_apply, hpart]
    simp
  simp_rw [hdens, ENNReal.ofReal_one]
  simp

private lemma llr_gibbsKernel_ae_eq {S : Type*} [MeasurableSpace S] {M : ℕ}
    (g : BoundedBorelMap (S × ActionSpace M) ℝ) (s : S) :
    llr (gibbsKernel g s) (actionLebesgue M) =ᵐ[actionLebesgue M]
      fun a ↦ -g (s, a) - Real.log (gibbsPartition (actionLebesgue M) (fun a' ↦ g (s, a'))) := by
  let Λ := actionLebesgue M
  have hm : Measurable fun a : ActionSpace M ↦ g (s, a) :=
    g.measurable.comp (measurable_const.prodMk measurable_id)
  have hlo : ∃ B : ℝ, ∀ᵐ a ∂Λ, B ≤ g (s, a) :=
    ⟨-‖g‖, Eventually.of_forall fun a ↦ neg_le_of_abs_le (g.norm_coe_le_norm (s, a))⟩
  have hZ_pos : 0 < gibbsPartition Λ (fun a' ↦ g (s, a')) :=
    gibbsPartition_pos_of_bddBelow hm.aemeasurable hlo
  have hwith : gibbsKernel g s =
      Λ.withDensity fun a ↦
        ENNReal.ofReal
          (Real.exp (-g (s, a) - Real.log (gibbsPartition Λ (fun a' ↦ g (s, a'))))) := by
    rw [gibbsKernel_apply, gibbsPosterior_def, weightedGibbsPosterior_def]
    congr 1; ext a
    rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul, ← gibbsPartition_def,
      ← Real.exp_log hZ_pos, ← Real.exp_neg, ← Real.exp_add]
    simp [sub_eq_add_neg, add_comm]
  rw [hwith]
  exact TauCeti.llr_withDensity_exp (hm.neg.sub measurable_const).aemeasurable

/-- **Statewise objective decomposition (`\label{eq:uniform_objective_decomp}`,
`main_arxiv.tex` Eq. (1084)–(1087))**: for any bounded potential
$g \in B_b(S \times A)$ and $w \in \mathbb{R}^d$, $s \in S$,
$$\mathrm{KL}(\pi_w(\cdot \mid s) \mid \mathrm{gibbsKernel}(g)(s)) =
  \int_{\mathbb{R}^M} \bigl(2 \sum_{i=1}^M \log \cosh u_i + g(s, \tanh u)\bigr) q_w(du \mid s)
  + \log \frac{2^M Z_g(s)}{(2\pi)^{M/2}\sqrt{\det \Sigma}} - \frac{M}{2}.$$ -/
theorem klDiv_actorPolicy_gibbsKernel_eq {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (w : EuclideanSpace ℝ (Fin d))
    (g : BoundedBorelMap (S × ActionSpace M) ℝ) (s : S) :
    (klDiv (actorPolicy x hx σ w s) (gibbsKernel g s)).toReal =
      (∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g (s, vecTanh u))
          ∂(actorGaussianKernel x hx σ w s)) +
        (Real.log ((2 : ℝ) ^ M * gibbsPartition (actionLebesgue M) (fun a ↦ g (s, a)) /
            ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)) - (M : ℝ) / 2) := by
  let πw := actorPolicy x hx σ w s
  let qw := actorGaussianKernel x hx σ w s
  let Z := gibbsPartition (actionLebesgue M) (fun a ↦ g (s, a))
  have hm := hasBoundedLogDensity_gibbsKernel g s
  have hac_Λ := actorPolicy_absolutelyContinuous_actionLebesgue x hx hσ w s
  have hkl_eq := toReal_klDiv_actorPolicy_eq x hx hσ w s hm
  have hllr_int : ∫ a, llr (gibbsKernel g s) (actionLebesgue M) a ∂πw =
      ∫ a, (-g (s, a) - Real.log Z) ∂πw :=
    integral_congr_ae (hac_Λ.ae_le (llr_gibbsKernel_ae_eq g s))
  have hg_int : Integrable (fun a ↦ g (s, a)) πw :=
    ((g.compL (Prod.mk s) (measurable_const.prodMk measurable_id)).integrable πw).congr
      (Eventually.of_forall fun a ↦ BoundedBorelMap.compL_apply (Prod.mk s) _ g a)
  have hg_u_int : Integrable (fun u ↦ g (s, vecTanh u)) qw :=
    ((g.compL (fun u ↦ (s, vecTanh u))
      (measurable_const.prodMk (measurable_vecTanh M))).integrable qw).congr
      (Eventually.of_forall fun u ↦ BoundedBorelMap.compL_apply _ _ g u)
  have hmap_qw : πw = qw.map vecTanh := by
    dsimp only [πw, qw]
    rw [actorPolicy_apply, actorGaussianKernel_apply]
  have hg_map : ∫ a, g (s, a) ∂πw = ∫ u, g (s, vecTanh u) ∂qw := by
    rw [hmap_qw]
    exact integral_map (measurable_vecTanh M).aemeasurable
      (g.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hcosh_int : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦
      2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))) qw := by
    dsimp only [qw]
    rw [actorGaussianKernel_apply]
    exact integrable_two_sum_log_cosh_gaussian (actorMean x w s) σ
  have hneg_llr : -∫ a, llr (gibbsKernel g s) (actionLebesgue M) a ∂πw =
      (∫ u, g (s, vecTanh u) ∂qw) + Real.log Z := by
    rw [hllr_int,
      integral_sub (f := fun a ↦ -g (s, a)) (g := fun _ ↦ Real.log Z) hg_int.neg
        (integrable_const _),
      integral_neg, integral_const, probReal_univ, smul_eq_mul, one_mul, hg_map]
    ring
  have hdet_pos : 0 < √(diagCov σ).det := Real.sqrt_pos.mpr (posDef_diagCov hσ).det_pos
  have hden_pos : 0 < (2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det := by positivity
  have hZ_pos : 0 < Z := gibbsPartition_pos_of_bddBelow
    (g.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable
    ⟨-‖g‖, Eventually.of_forall fun a ↦ neg_le_of_abs_le (g.norm_coe_le_norm (s, a))⟩
  have hlog : -Real.log ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det / (2 : ℝ) ^ M) +
      Real.log Z =
      Real.log ((2 : ℝ) ^ M * Z / ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)) := by
    rw [Real.log_div hden_pos.ne' (by positivity), Real.log_div (by positivity) hden_pos.ne',
      Real.log_mul (by positivity) hZ_pos.ne']
    ring
  have hkl' : (klDiv πw (gibbsKernel g s)).toReal =
      -actionEntropy πw + (-∫ a, llr (gibbsKernel g s) (actionLebesgue M) a ∂πw) := by
    change (klDiv (actorPolicy x hx σ w s) (gibbsKernel g s)).toReal = _
    linarith [hkl_eq]
  rw [hkl', hneg_llr, show actionEntropy πw = actionEntropy (actorPolicy x hx σ w s) from rfl,
    actionEntropy_actorPolicy_eq x hx hσ w s, integral_add hcosh_int hg_u_int, integral_const_mul]
  change -(Real.log ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det / (2 : ℝ) ^ M) +
      (M : ℝ) / 2 - 2 * ∫ u, ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) ∂qw) +
      ((∫ u, g (s, vecTanh u) ∂qw) + Real.log Z) =
    (2 * ∫ u, ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) ∂qw + ∫ u, g (s, vecTanh u) ∂qw) +
      (Real.log ((2 : ℝ) ^ M * Z / ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)) -
        (M : ℝ) / 2)
  linarith

/-- Statewise $w$-independent constant term $C_g(s)$ in the potential decomposition of
$J(\mu, w, \mathrm{gibbsKernel}(g))$ (`main_arxiv.tex` Eq. (1095)). -/
def gibbsConstTerm {S : Type*} [MeasurableSpace S] {M : ℕ}
    (σ : Fin M → ℝ) (g : BoundedBorelMap (S × ActionSpace M) ℝ) (s : S) : ℝ :=
  Real.log ((2 : ℝ) ^ M * gibbsPartition (actionLebesgue M) (fun a ↦ g (s, a)) /
    ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)) - (M : ℝ) / 2

theorem gibbsConstTerm_def {S : Type*} [MeasurableSpace S] {M : ℕ}
    (σ : Fin M → ℝ) (g : BoundedBorelMap (S × ActionSpace M) ℝ) (s : S) :
    gibbsConstTerm σ g s =
      Real.log ((2 : ℝ) ^ M * gibbsPartition (actionLebesgue M) (fun a ↦ g (s, a)) /
        ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)) - (M : ℝ) / 2 := by rfl

theorem integrable_gibbsConstTerm {S : Type*} [MeasurableSpace S] {M : ℕ}
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (g : BoundedBorelMap (S × ActionSpace M) ℝ)
    (μ : Measure S) [IsFiniteMeasure μ] :
    Integrable (gibbsConstTerm σ g) μ := by
  have hpart_meas : Measurable fun s : S ↦
      gibbsPartition (actionLebesgue M) (fun a ↦ g (s, a)) := by
    have heq : (fun s : S ↦ gibbsPartition (actionLebesgue M) (fun a ↦ g (s, a))) =
        fun s : S ↦ ∫ a, Real.exp (-g (s, a)) ∂actionLebesgue M := by
      ext s; exact gibbsPartition_eq_integral _ _
    rw [heq]
    have hsm : StronglyMeasurable fun sa : S × ActionSpace M ↦ Real.exp (-g sa) :=
      (Real.continuous_exp.comp continuous_neg).measurable.comp g.measurable |>.stronglyMeasurable
    exact hsm.integral_prod_right'.measurable
  have hm : Measurable (gibbsConstTerm σ g) :=
    (Real.measurable_log.comp (((measurable_const.mul hpart_meas).div_const _))).sub
      measurable_const
  set c₀ := Real.log ((2 : ℝ) ^ M / ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)) -
    (M : ℝ) / 2
  refine Integrable.of_bound hm.aestronglyMeasurable (|c₀| + ‖g‖) (Eventually.of_forall fun s ↦ ?_)
  have hpart_eq : gibbsConstTerm σ g s =
      c₀ + Real.log (gibbsPartition (actionLebesgue M) (fun a ↦ g (s, a))) := by
    have hdet_pos : 0 < √(diagCov σ).det := Real.sqrt_pos.mpr (posDef_diagCov hσ).det_pos
    have hZ_pos : 0 < gibbsPartition (actionLebesgue M) (fun a ↦ g (s, a)) :=
      gibbsPartition_pos_of_bddBelow
        (g.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable
        ⟨-‖g‖, Eventually.of_forall fun a ↦ neg_le_of_abs_le (g.norm_coe_le_norm (s, a))⟩
    rw [gibbsConstTerm_def, show (2 : ℝ) ^ M *
        gibbsPartition (actionLebesgue M) (fun a ↦ g (s, a)) /
        ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det) =
      ((2 : ℝ) ^ M / ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)) *
        gibbsPartition (actionLebesgue M) (fun a ↦ g (s, a)) by ring,
      Real.log_mul (by positivity) hZ_pos.ne']
    dsimp only [c₀]
    ring
  have hexp_int : Integrable (fun a ↦ Real.exp (-g (s, a))) (actionLebesgue M) := by
    have hm' : Measurable fun a : ActionSpace M ↦ Real.exp (-g (s, a)) :=
      (Real.continuous_exp.comp continuous_neg).measurable.comp
        (g.measurable.comp (measurable_const.prodMk measurable_id))
    refine Integrable.of_bound hm'.aestronglyMeasurable (Real.exp ‖g‖)
      (Eventually.of_forall fun a ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    exact neg_le.mp ((abs_le.mp (g.norm_coe_le_norm (s, a))).1)
  have hZ_lo : Real.exp (-‖g‖) ≤ gibbsPartition (actionLebesgue M) (fun a ↦ g (s, a)) := by
    rw [gibbsPartition_eq_integral]
    calc Real.exp (-‖g‖) = ∫ _, Real.exp (-‖g‖) ∂actionLebesgue M := by simp
      _ ≤ ∫ a, Real.exp (-g (s, a)) ∂actionLebesgue M :=
          integral_mono (integrable_const _) hexp_int fun a ↦
            Real.exp_le_exp.mpr (neg_le_neg (abs_le.mp (g.norm_coe_le_norm (s, a))).2)
  have hZ_hi : gibbsPartition (actionLebesgue M) (fun a ↦ g (s, a)) ≤ Real.exp ‖g‖ := by
    rw [gibbsPartition_eq_integral]
    calc ∫ a, Real.exp (-g (s, a)) ∂actionLebesgue M
        ≤ ∫ _, Real.exp ‖g‖ ∂actionLebesgue M :=
          integral_mono hexp_int (integrable_const _) fun a ↦
            Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp (g.norm_coe_le_norm (s, a))).1)
      _ = Real.exp ‖g‖ := by simp
  have hlog_bdd : |Real.log (gibbsPartition (actionLebesgue M) (fun a ↦ g (s, a)))| ≤ ‖g‖ :=
    abs_le.mpr ⟨by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hZ_lo,
      by simpa [Real.log_exp] using Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hZ_lo) hZ_hi⟩
  rw [Real.norm_eq_abs, hpart_eq]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hlog_bdd)

theorem integrable_state_actorPotential {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (w : EuclideanSpace ℝ (Fin d))
    (g : BoundedBorelMap (S × ActionSpace M) ℝ) (μ : Measure S) [IsFiniteMeasure μ] :
    Integrable (fun s ↦
      ∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g (s, vecTanh u))
        ∂(actorGaussianKernel x (isBoundedFeatureMap_iff.mp hx).1 σ w s)) μ := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have hsm : StronglyMeasurable fun su : S × EuclideanSpace ℝ (Fin M) ↦
      2 * ∑ i : Fin M, Real.log (Real.cosh (su.2.ofLp i)) + g (su.1, vecTanh su.2) := by
    have h1 : Measurable fun su : S × EuclideanSpace ℝ (Fin M) ↦
        2 * ∑ i : Fin M, Real.log (Real.cosh (su.2.ofLp i)) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        Real.measurable_log.comp (Real.continuous_cosh.measurable.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).measurable.comp
            measurable_snd))).const_mul 2
    have h2 : Measurable fun su : S × EuclideanSpace ℝ (Fin M) ↦ g (su.1, vecTanh su.2) :=
      g.measurable.comp (measurable_fst.prodMk ((measurable_vecTanh M).comp measurable_snd))
    exact (h1.add h2).stronglyMeasurable
  have hm : Measurable fun s ↦
      ∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g (s, vecTanh u))
        ∂(actorGaussianKernel x hx_meas σ w s) :=
    hsm.integral_kernel_prod_right'.measurable
  set c₀ :=
    |Real.log ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det / (2 : ℝ) ^ M) + (M : ℝ) / 2|
  set B : ℝ := 2 * (√(M : ℝ) * ‖w‖ + √(2 / Real.pi) * ∑ i : Fin M, σ i) + 2 * c₀ + ‖g‖
  refine Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun s ↦ ?_)
  have hcosh_le :
      |2 * ∫ u, ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))
        ∂(actorGaussianKernel x hx_meas σ w s)| ≤
        2 * (√(M : ℝ) * ‖w‖ + √(2 / Real.pi) * ∑ i : Fin M, σ i) + 2 * c₀ := by
    have h1 : 0 ≤ 2 * ∫ u, ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))
        ∂(actorGaussianKernel x hx_meas σ w s) := by
      refine mul_nonneg zero_le_two (integral_nonneg fun u ↦ ?_)
      exact Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (Real.one_le_cosh _)
    have hw_ball : w ∈ paramBall d ‖w‖ := Metric.mem_closedBall.mpr (by rw [dist_zero_right])
    have hlow := entropyLowerBound_le_actionEntropy_actorPolicy hx hσ hw_ball s
    rw [actionEntropy_actorPolicy_eq x hx_meas hσ w s, entropyLowerBound_def] at hlow
    have habs_c : Real.log ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det / (2 : ℝ) ^ M) +
        (M : ℝ) / 2 ≤ c₀ := le_abs_self _
    rw [abs_of_nonneg h1]
    linarith
  have hg_int : Integrable (fun u ↦ g (s, vecTanh u)) (actorGaussianKernel x hx_meas σ w s) :=
    ((g.compL (fun u ↦ (s, vecTanh u))
      (measurable_const.prodMk (measurable_vecTanh M))).integrable _).congr
      (Eventually.of_forall fun u ↦ BoundedBorelMap.compL_apply _ _ g u)
  have hcosh_int : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦
      2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))) (actorGaussianKernel x hx_meas σ w s) := by
    rw [actorGaussianKernel_apply]
    exact integrable_two_sum_log_cosh_gaussian (actorMean x w s) σ
  have hg_le : |∫ u, g (s, vecTanh u) ∂(actorGaussianKernel x hx_meas σ w s)| ≤ ‖g‖ := by
    have hle := norm_integral_le_of_norm_le_const (μ := actorGaussianKernel x hx_meas σ w s)
      (C := ‖g‖) (Eventually.of_forall fun u ↦ g.norm_coe_le_norm (s, vecTanh u))
    simpa [Real.norm_eq_abs, probReal_univ, mul_one] using hle
  rw [Real.norm_eq_abs, integral_add hcosh_int hg_int, integral_const_mul]
  exact (abs_add_le _ _).trans (add_le_add hcosh_le hg_le)

/-- **Actor objective log-cosh potential decomposition (`\label{eq:uniform_J_decomp}`,
`main_arxiv.tex` Eq. (1099)–(1103))**: for any finite measure $\mu$ on $S$ and bounded target
potential $g \in B_b(S \times A)$,
$$J(\mu, w, \mathrm{gibbsKernel}(g)) =
  \int_S \int_{\mathbb{R}^M} \bigl(2 \sum_{i=1}^M \log \cosh u_i + g(s, \tanh u)\bigr)
  q_w(du \mid s) \mu(ds) + \int_S C_g(s) \mu(ds).$$ -/
theorem actorObjective_gibbsKernel_eq {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (μ : Measure S) [IsFiniteMeasure μ]
    (w : EuclideanSpace ℝ (Fin d)) (g : BoundedBorelMap (S × ActionSpace M) ℝ) :
    actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w (gibbsKernel g) =
      (∫ s, ∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g (s, vecTanh u))
          ∂(actorGaussianKernel x (isBoundedFeatureMap_iff.mp hx).1 σ w s) ∂μ) +
        ∫ s, gibbsConstTerm σ g s ∂μ := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  rw [actorObjective_def]
  have heq : (fun s ↦ (klDiv (actorPolicy x hx_meas σ w s) (gibbsKernel g s)).toReal) =
      fun s ↦
        (∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g (s, vecTanh u))
            ∂(actorGaussianKernel x hx_meas σ w s)) +
          gibbsConstTerm σ g s := by
    ext s
    exact klDiv_actorPolicy_gibbsKernel_eq x hx_meas hσ w g s
  rw [heq, integral_add (integrable_state_actorPotential hx hσ w g μ)
    (integrable_gibbsConstTerm hσ g μ)]

/-- Unified target-potential representation for `mirrorTarget mdp lam QHat n` across all
$n \in \mathbb{N}$ (both $n = 0$ and $n + 1$). -/
theorem mirrorTarget_eq_gibbsKernel {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (lam : ℝ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    mirrorTarget mdp lam QHat n =
      gibbsKernel (match n with
        | 0 => (0 : BoundedBorelMap (S × ActionSpace M) ℝ)
        | k + 1 => mirrorCumPot mdp lam QHat k) := by
  cases n with
  | zero => rw [mirrorTarget_zero]; exact (gibbsKernel_zero_eq (S := S) M).symm
  | succ k => rw [mirrorTarget_succ]

/-- Unified target-potential representation for `gibbsTarget mdp QHat n` across all
$n \in \mathbb{N}$ (both $n = 0$ and $n + 1$). -/
theorem gibbsTarget_eq_gibbsKernel {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    gibbsTarget mdp QHat n =
      gibbsKernel (match n with
        | 0 => (0 : BoundedBorelMap (S × ActionSpace M) ℝ)
        | k + 1 => mdp.tau⁻¹ • QHat k) := by
  cases n with
  | zero => rw [gibbsTarget_zero]; exact (gibbsKernel_zero_eq (S := S) M).symm
  | succ k => rw [gibbsTarget_succ]

end Papers.arxiv_2609_35466
