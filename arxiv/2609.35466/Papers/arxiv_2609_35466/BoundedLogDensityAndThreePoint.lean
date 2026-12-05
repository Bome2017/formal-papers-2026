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

public import Papers.arxiv_2609_35466.OptimalPolicy

import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Bounded Log-Density Class $M_\Lambda$, Target Log-Density Bounds, and Three-Point Lemma

Formalization of the convex bounded log-density class $M_\Lambda$, explicit and recursive Gibbs
identities for `mirrorTarget`, uniform log-density bounds for `mirrorTarget` and `gibbsTarget`,
and Lemma 6b (three-point / Bregman proximal inequality) for
*An analysis of Mirror-Descent Soft Actor-Critic* (`arXiv:2609.35466v1`):

* `HasBoundedLogDensity` ($M_\Lambda$), closure under convex mixtures
  (`hasBoundedLogDensity_convex_mix`), membership of $\Lambda$, Gibbs posteriors, $\pi^*$,
  `mirrorTarget`, and `gibbsTarget`.
* `mirrorTarget_eq_explicit`, `mirrorTarget_succ_eq_gibbsPosterior`.
* `abs_llr_mirrorTarget_le` and `abs_llr_gibbsTarget_le`: $|\log \frac{d\pi^n}{d\Lambda}(s, a)| \le
  \frac{2 \widehat{Q}_{\max}}{\tau}$ and similarly for $\pi_{\mathrm{G}}^n$.
* `three_point_kl_mirror`: Bregman proximal three-point inequality
  for convex functionals on $M_\Lambda$.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Section 9 & Appendix B (`\label{lemma:three_point}`, Eq. (731)–(744)).
  * Appendix E & G.2 (`\label{eq:mirror_descent_closed_form}`, Eq. (1943)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Bounded log-density class $M_\Lambda$ -/

/-- Bounded log-density policy class
$M_\Lambda = \{m \in \mathcal{P}(A) : \log \frac{dm}{d\Lambda} \in B_b(A)\}$ (`main_arxiv.tex`
L731). Both `m ≪ actionLebesgue M` and `actionLebesgue M ≪ m` are included so the density ratio
is bounded both above and away from zero $\Lambda$-almost everywhere. -/
def HasBoundedLogDensity {M : ℕ} (m : Measure (ActionSpace M)) : Prop :=
  IsProbabilityMeasure m ∧ m ≪ actionLebesgue M ∧ actionLebesgue M ≪ m ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a ∂actionLebesgue M, |llr m (actionLebesgue M) a| ≤ C

theorem hasBoundedLogDensity_iff {M : ℕ} {m : Measure (ActionSpace M)} :
    HasBoundedLogDensity m ↔
      IsProbabilityMeasure m ∧ m ≪ actionLebesgue M ∧ actionLebesgue M ≪ m ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a ∂actionLebesgue M, |llr m (actionLebesgue M) a| ≤ C := by
  rfl

namespace HasBoundedLogDensity

theorem isProbabilityMeasure {M : ℕ} {m : Measure (ActionSpace M)}
    (hm : HasBoundedLogDensity m) : IsProbabilityMeasure m := hm.1

theorem ac_lebesgue {M : ℕ} {m : Measure (ActionSpace M)}
    (hm : HasBoundedLogDensity m) : m ≪ actionLebesgue M := hm.2.1

theorem lebesgue_ac {M : ℕ} {m : Measure (ActionSpace M)}
    (hm : HasBoundedLogDensity m) : actionLebesgue M ≪ m := hm.2.2.1

theorem ac_of {M : ℕ} {m m' : Measure (ActionSpace M)}
    (hm : HasBoundedLogDensity m) (hm' : HasBoundedLogDensity m') : m ≪ m' :=
  hm.ac_lebesgue.trans hm'.lebesgue_ac

theorem integrable_llr_lebesgue {M : ℕ} {m m' : Measure (ActionSpace M)}
    (hm : HasBoundedLogDensity m) (hm' : HasBoundedLogDensity m') :
    Integrable (llr m' (actionLebesgue M)) m := by
  let _ := hm.isProbabilityMeasure
  obtain ⟨C, _, hC⟩ := hm'.2.2.2
  refine Integrable.of_bound (measurable_llr _ _).aestronglyMeasurable C ?_
  filter_upwards [hm.ac_lebesgue.ae_le hC] with a ha
  rwa [Real.norm_eq_abs]

theorem integrable_llr {M : ℕ} {m m' : Measure (ActionSpace M)}
    (hm : HasBoundedLogDensity m) (hm' : HasBoundedLogDensity m') :
    Integrable (llr m m') m := by
  let _ := hm.isProbabilityMeasure
  let _ := hm'.isProbabilityMeasure
  have hchain := TauCeti.llr_add_llr (hm.ac_of hm') hm.ac_lebesgue
  have hsub : llr m m' =ᵐ[m] fun a ↦ llr m (actionLebesgue M) a - llr m' (actionLebesgue M) a :=
    Filter.Eventually.mono hchain fun a ha ↦ by
      simp only [Pi.add_apply] at ha
      linarith
  exact ((hm.integrable_llr_lebesgue hm).sub (hm.integrable_llr_lebesgue hm')).congr hsub.symm

theorem klDiv_ne_top {M : ℕ} {m m' : Measure (ActionSpace M)}
    (hm : HasBoundedLogDensity m) (hm' : HasBoundedLogDensity m') : klDiv m m' ≠ ∞ :=
  klDiv_ne_top_iff.mpr ⟨hm.ac_of hm', hm.integrable_llr hm'⟩

theorem integral_llr_eq_neg_actionEntropy_sub_klDiv {M : ℕ} {m m' : Measure (ActionSpace M)}
    (hm : HasBoundedLogDensity m) (hm' : HasBoundedLogDensity m') :
    ∫ a, llr m' (actionLebesgue M) a ∂m = -actionEntropy m - (klDiv m m').toReal := by
  let _ := hm.isProbabilityMeasure
  let _ := hm'.isProbabilityMeasure
  have hchain := TauCeti.llr_add_llr (hm.ac_of hm') hm.ac_lebesgue
  have hadd : (∫ a, llr m m' a ∂m) + ∫ a, llr m' (actionLebesgue M) a ∂m =
      ∫ a, llr m (actionLebesgue M) a ∂m := by
    rw [← integral_add (hm.integrable_llr hm') (hm.integrable_llr_lebesgue hm')]
    exact integral_congr_ae hchain
  rw [← toReal_klDiv_of_measure_eq (hm.ac_of hm') (by simp)] at hadd
  have hent := actionEntropy_eq_neg_integral_llr m hm.ac_lebesgue
  linarith

end HasBoundedLogDensity

theorem hasBoundedLogDensity_actionLebesgue (M : ℕ) :
    HasBoundedLogDensity (actionLebesgue M) := by
  refine ⟨inferInstance, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl,
    0, le_rfl, ?_⟩
  filter_upwards [(actionLebesgue M).rnDeriv_self] with a ha
  simp [llr_def, ha]

theorem hasBoundedLogDensity_gibbsPosterior {M : ℕ} {c : ActionSpace M → ℝ}
    (hc_meas : Measurable c) {C : ℝ} (hC_nn : 0 ≤ C) (hc_bdd : ∀ a, |c a| ≤ C) :
    HasBoundedLogDensity (gibbsPosterior (actionLebesgue M) c) ∧
      ∀ᵐ a ∂actionLebesgue M,
        |llr (gibbsPosterior (actionLebesgue M) c) (actionLebesgue M) a| ≤ 2 * C := by
  let Λ := actionLebesgue M
  have hbdd_lo : ∃ B : ℝ, ∀ᵐ a ∂Λ, B ≤ c a :=
    ⟨-C, Eventually.of_forall fun a ↦ neg_le_of_abs_le (hc_bdd a)⟩
  have hprob : IsProbabilityMeasure (gibbsPosterior Λ c) :=
    isProbabilityMeasure_gibbsPosterior_of_bddBelow hc_meas.aemeasurable hbdd_lo
  have hZ_pos : 0 < gibbsPartition Λ c :=
    gibbsPartition_pos_of_bddBelow hc_meas.aemeasurable hbdd_lo
  have hdens_pos : ∀ a : ActionSpace M, 0 < gibbsDensity Λ c a := fun a ↦ by
    rw [gibbsDensity_apply]; exact mul_pos (inv_pos.mpr hZ_pos) (Real.exp_pos _)
  have hac₂ : Λ ≪ gibbsPosterior Λ c := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
    rw [gibbsPosterior_apply _ _ hs] at hμs
    have h0 := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
      (measurable_gibbsDensity Λ hc_meas))).mp hμs
    change ∀ᵐ a ∂Λ.restrict s, ENNReal.ofReal (gibbsDensity Λ c a) = 0 at h0
    rw [ae_restrict_iff' hs] at h0
    have hzero : ∀ᵐ a ∂Λ, a ∉ s := Filter.Eventually.mono h0 fun a ha has ↦
      absurd (ENNReal.ofReal_eq_zero.mp (ha has)) (not_le.mpr (hdens_pos a))
    simpa [ae_iff] using hzero
  have hwith : gibbsPosterior Λ c =
      Λ.withDensity fun a ↦ ENNReal.ofReal (Real.exp (-c a - Real.log (gibbsPartition Λ c))) := by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def]
    congr 1; ext a
    rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul, ← gibbsPartition_def,
      ← Real.exp_log hZ_pos, ← Real.exp_neg, ← Real.exp_add]
    simp [sub_eq_add_neg, add_comm]
  have hllr_ae : llr (gibbsPosterior Λ c) Λ =ᵐ[Λ]
      fun a ↦ -c a - Real.log (gibbsPartition Λ c) := by
    rw [hwith]
    exact TauCeti.llr_withDensity_exp (hc_meas.neg.sub measurable_const).aemeasurable
  have hZ_lo : Real.exp (-C) ≤ gibbsPartition Λ c := by
    rw [gibbsPartition_eq_integral]
    calc Real.exp (-C) = ∫ _, Real.exp (-C) ∂Λ := by simp
      _ ≤ ∫ a, Real.exp (-c a) ∂Λ := integral_mono (integrable_const _)
          (integrable_exp_neg_of_bddBelow hc_meas.aemeasurable hbdd_lo) fun a ↦
            Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hc_bdd a)).2])
  have hZ_hi : gibbsPartition Λ c ≤ Real.exp C := by
    rw [gibbsPartition_eq_integral]
    calc ∫ a, Real.exp (-c a) ∂Λ ≤ ∫ _, Real.exp C ∂Λ :=
          integral_mono (integrable_exp_neg_of_bddBelow hc_meas.aemeasurable hbdd_lo)
            (integrable_const _) fun a ↦
              Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hc_bdd a)).1])
      _ = Real.exp C := by simp
  have hlog_bdd : |Real.log (gibbsPartition Λ c)| ≤ C := abs_le.mpr ⟨by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hZ_lo, by
    simpa [Real.log_exp] using Real.log_le_log hZ_pos hZ_hi⟩
  have hllr_bdd : ∀ᵐ a ∂Λ, |llr (gibbsPosterior Λ c) Λ a| ≤ 2 * C := by
    filter_upwards [hllr_ae] with a ha
    rw [ha]
    calc |-c a - Real.log (gibbsPartition Λ c)|
        ≤ |-c a| + |Real.log (gibbsPartition Λ c)| := abs_sub _ _
      _ = |c a| + |Real.log (gibbsPartition Λ c)| := by rw [abs_neg]
      _ ≤ C + C := add_le_add (hc_bdd a) hlog_bdd
      _ = 2 * C := by ring
  exact ⟨⟨hprob, hwith ▸ withDensity_absolutelyContinuous _ _, hac₂, 2 * C, by positivity,
    hllr_bdd⟩, hllr_bdd⟩

theorem hasBoundedLogDensity_optPolicy {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (s : S) : HasBoundedLogDensity (optPolicy mdp s) := by
  rw [optPolicy_apply]
  have hm : Measurable fun a : ActionSpace M ↦ mdp.tau⁻¹ * optQValue mdp (s, a) :=
    ((optQValue mdp).measurable.comp (measurable_const.prodMk measurable_id)).const_mul _
  refine (hasBoundedLogDensity_gibbsPosterior hm
    (mul_nonneg (inv_nonneg.mpr mdp.tau_pos.le) (norm_nonneg (optQValue mdp))) fun a ↦ ?_).1
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr mdp.tau_pos.le)]
  exact mul_le_mul_of_nonneg_left ((optQValue mdp).norm_coe_le_norm (s, a))
    (inv_nonneg.mpr mdp.tau_pos.le)

private lemma rnDeriv_lebesgue_bounds {M : ℕ} {m : Measure (ActionSpace M)}
    (hm : HasBoundedLogDensity m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a ∂actionLebesgue M,
      Real.exp (-C) ≤ (m.rnDeriv (actionLebesgue M) a).toReal ∧
        (m.rnDeriv (actionLebesgue M) a).toReal ≤ Real.exp C := by
  let Λ := actionLebesgue M
  let _ := hm.isProbabilityMeasure
  obtain ⟨C, hC_nn, hC⟩ := hm.2.2.2
  have hm_set : m {a | m.rnDeriv Λ a = 0} = 0 := by
    rw [← Measure.setLIntegral_rnDeriv hm.ac_lebesgue {a | m.rnDeriv Λ a = 0}]
    refine (lintegral_eq_zero_iff'
      (Measure.measurable_rnDeriv m Λ).aemeasurable.restrict).mpr ?_
    have hs_meas : MeasurableSet {a | m.rnDeriv Λ a = 0} :=
      (measurableSet_singleton 0).preimage (Measure.measurable_rnDeriv m Λ)
    change ∀ᵐ a ∂Λ.restrict {a | m.rnDeriv Λ a = 0}, m.rnDeriv Λ a = 0
    rw [ae_restrict_iff' hs_meas]
    exact Eventually.of_forall fun a ha ↦ ha
  have hpos : ∀ᵐ a ∂Λ, 0 < m.rnDeriv Λ a :=
    ae_iff.mpr (by simpa [not_lt, le_zero_iff] using hm.lebesgue_ac hm_set)
  refine ⟨C, hC_nn, ?_⟩
  filter_upwards [hC, hpos, Measure.rnDeriv_lt_top m Λ] with a ha hpos_a hlt_a
  have hr_pos : 0 < (m.rnDeriv Λ a).toReal := ENNReal.toReal_pos hpos_a.ne' hlt_a.ne
  rw [llr_def, abs_le] at ha
  exact ⟨(Real.exp_log hr_pos).symm ▸ Real.exp_le_exp.mpr ha.1,
    (Real.exp_log hr_pos).symm ▸ Real.exp_le_exp.mpr ha.2⟩

private lemma rnDeriv_convex_mix {M : ℕ} {m₁ m₂ : Measure (ActionSpace M)}
    (hm₁ : HasBoundedLogDensity m₁) (hm₂ : HasBoundedLogDensity m₂)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (fun a ↦ ((ENNReal.ofReal (1 - t) • m₁ + ENNReal.ofReal t • m₂).rnDeriv
        (actionLebesgue M) a).toReal) =ᵐ[actionLebesgue M]
      fun a ↦ (1 - t) * (m₁.rnDeriv (actionLebesgue M) a).toReal +
        t * (m₂.rnDeriv (actionLebesgue M) a).toReal := by
  let Λ := actionLebesgue M
  let _ := hm₁.isProbabilityMeasure
  let _ := hm₂.isProbabilityMeasure
  have : IsFiniteMeasure (ENNReal.ofReal (1 - t) • m₁) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal t • m₂) := ⟨by simp⟩
  filter_upwards [Measure.rnDeriv_add' (ENNReal.ofReal (1 - t) • m₁) (ENNReal.ofReal t • m₂) Λ,
    Measure.rnDeriv_smul_left_of_ne_top' m₁ Λ ENNReal.ofReal_ne_top,
    Measure.rnDeriv_smul_left_of_ne_top' m₂ Λ ENNReal.ofReal_ne_top,
    Measure.rnDeriv_lt_top m₁ Λ, Measure.rnDeriv_lt_top m₂ Λ] with a hadd h1 h2 hlt₁ hlt₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd h1 h2
  rw [hadd, h1, h2, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt₁.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt₂.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr ht₁),
    ENNReal.toReal_ofReal ht₀]

theorem hasBoundedLogDensity_convex_mix {M : ℕ} {m₁ m₂ : Measure (ActionSpace M)}
    (hm₁ : HasBoundedLogDensity m₁) (hm₂ : HasBoundedLogDensity m₂)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    HasBoundedLogDensity (ENNReal.ofReal (1 - t) • m₁ + ENNReal.ofReal t • m₂) := by
  let Λ := actionLebesgue M
  let _ := hm₁.isProbabilityMeasure
  let _ := hm₂.isProbabilityMeasure
  let m := ENNReal.ofReal (1 - t) • m₁ + ENNReal.ofReal t • m₂
  have hprob : IsProbabilityMeasure m := ⟨by
    simp only [m, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht₁) ht₀, sub_add_cancel, ENNReal.ofReal_one]⟩
  have hac₁ : m ≪ Λ := (hm₁.ac_lebesgue.smul_left _).add_left (hm₂.ac_lebesgue.smul_left _)
  have hac₂ : Λ ≪ m := by
    by_cases ht_lt : t < 1
    · have hpos : ENNReal.ofReal (1 - t) ≠ 0 := by
        simpa [ENNReal.ofReal_eq_zero] using sub_pos.mpr ht_lt
      exact hm₁.lebesgue_ac.trans ((Measure.absolutelyContinuous_smul hpos).trans
        (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)))
    · have ht_pos : 0 < t := by linarith
      have hpos : ENNReal.ofReal t ≠ 0 := by simpa [ENNReal.ofReal_eq_zero] using ht_pos
      exact hm₂.lebesgue_ac.trans ((Measure.absolutelyContinuous_smul hpos).trans
        (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)))
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := rnDeriv_lebesgue_bounds hm₁
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := rnDeriv_lebesgue_bounds hm₂
  set C := max C₁ C₂
  refine ⟨hprob, hac₁, hac₂, C, le_max_of_le_left hC₁_nn, ?_⟩
  filter_upwards [rnDeriv_convex_mix hm₁ hm₂ ht₀ ht₁, hC₁, hC₂] with a hreal hb₁ hb₂
  have hlo : Real.exp (-C) ≤ (m.rnDeriv Λ a).toReal := by
    rw [hreal]
    have h1 := (Real.exp_le_exp.mpr (neg_le_neg (le_max_left C₁ C₂))).trans hb₁.1
    have h2 := (Real.exp_le_exp.mpr (neg_le_neg (le_max_right C₁ C₂))).trans hb₂.1
    nlinarith [sub_nonneg.mpr ht₁]
  have hhi : (m.rnDeriv Λ a).toReal ≤ Real.exp C := by
    rw [hreal]
    have h1 := hb₁.2.trans (Real.exp_le_exp.mpr (le_max_left C₁ C₂))
    have h2 := hb₂.2.trans (Real.exp_le_exp.mpr (le_max_right C₁ C₂))
    nlinarith [sub_nonneg.mpr ht₁]
  rw [llr_def, abs_le]
  exact ⟨by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo,
    by simpa [Real.log_exp] using Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlo) hhi⟩

/-! ### Explicit and recursive Gibbs forms of `mirrorTarget` and `gibbsTarget` -/

/-- Explicit closed form of the mirror-descent target (`\label{eq:mirror_descent_closed_form}`,
`main_arxiv.tex` L2242–2257):
$\frac{d\pi^{n+1}}{d\Lambda}(s, a) = \overline{Z}_{n+1}(s)^{-1}
\exp\bigl(-\lambda \sum_{k=0}^n (1 - \tau\lambda)^{n-k} \widehat{Q}^k(s, a)\bigr)$. -/
theorem mirrorTarget_eq_explicit {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (lam : ℝ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) (s : S) :
    mirrorTarget mdp lam QHat (n + 1) s =
      gibbsPosterior (actionLebesgue M)
        (fun a ↦ lam * ∑ k ∈ Finset.range (n + 1),
          (1 - mdp.tau * lam) ^ (n - k) * QHat k (s, a)) := by
  rw [mirrorTarget_succ, gibbsKernel_apply]
  congr 1; ext a
  exact mirrorCumPot_apply mdp lam QHat n (s, a)

private lemma gibbsPosterior_gibbsPosterior {α : Type*} [MeasurableSpace α]
    (Λ : Measure α) [IsProbabilityMeasure Λ] {Φ ψ : α → ℝ}
    (hΦ : Measurable Φ) (hψ : Measurable ψ)
    (hΦ_bdd : ∃ B, ∀ a, |Φ a| ≤ B) (hψ_bdd : ∃ B, ∀ a, |ψ a| ≤ B) :
    gibbsPosterior (gibbsPosterior Λ Φ) ψ = gibbsPosterior Λ (fun a ↦ Φ a + ψ a) := by
  obtain ⟨B₁, hB₁⟩ := hΦ_bdd
  obtain ⟨B₂, hB₂⟩ := hψ_bdd
  have hΦ_lo : ∃ B, ∀ᵐ a ∂Λ, B ≤ Φ a := ⟨-B₁, Eventually.of_forall fun a ↦ neg_le_of_abs_le (hB₁ a)⟩
  have hΦψ_lo : ∃ B, ∀ᵐ a ∂Λ, B ≤ Φ a + ψ a :=
    ⟨-(B₁ + B₂), Eventually.of_forall fun a ↦ by
      linarith [neg_le_of_abs_le (hB₁ a), neg_le_of_abs_le (hB₂ a)]⟩
  have hZ₁_pos : 0 < gibbsPartition Λ Φ := gibbsPartition_pos_of_bddBelow hΦ.aemeasurable hΦ_lo
  have hZ₂_pos : 0 < gibbsPartition Λ (fun a ↦ Φ a + ψ a) :=
    gibbsPartition_pos_of_bddBelow (hΦ.add hψ).aemeasurable hΦψ_lo
  have hgp_eq : ∀ (γ : Measure α) (f : α → ℝ),
      gibbsPosterior γ f = γ.withDensity fun a ↦ ENNReal.ofReal (gibbsDensity γ f a) := by
    intro γ f
    rw [gibbsPosterior_def, weightedGibbsPosterior_def]
    congr 1; ext a
    rw [gibbsDensity_apply, weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
      gibbsPartition_def]
  have hd_meas : Measurable fun a ↦ ENNReal.ofReal (gibbsDensity Λ Φ a) :=
    ENNReal.measurable_ofReal.comp (measurable_gibbsDensity Λ hΦ)
  have hpart_rel : gibbsPartition (gibbsPosterior Λ Φ) ψ =
      (gibbsPartition Λ Φ)⁻¹ * gibbsPartition Λ (fun a ↦ Φ a + ψ a) := by
    conv_lhs => rw [gibbsPartition_eq_integral]
    conv_rhs => arg 2; rw [gibbsPartition_eq_integral]
    rw [hgp_eq Λ Φ, integral_withDensity_eq_integral_toReal_smul hd_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [smul_eq_mul, gibbsDensity_apply, ENNReal.toReal_ofReal (mul_nonneg
      (inv_nonneg.mpr hZ₁_pos.le) (Real.exp_nonneg _)), mul_assoc, integral_const_mul]
    rw [show (fun a ↦ Real.exp (-Φ a) * Real.exp (-ψ a)) = fun a ↦ Real.exp (-(Φ a + ψ a)) from
      funext fun a ↦ by rw [← Real.exp_add, neg_add]]
  have hd_meas₂ : Measurable fun a ↦ ENNReal.ofReal (gibbsDensity (gibbsPosterior Λ Φ) ψ a) :=
    ENNReal.measurable_ofReal.comp (measurable_gibbsDensity (gibbsPosterior Λ Φ) hψ)
  rw [hgp_eq (gibbsPosterior Λ Φ) ψ]
  conv_lhs => arg 1; rw [hgp_eq Λ Φ]
  rw [← withDensity_mul _ hd_meas hd_meas₂, hgp_eq Λ (fun a ↦ Φ a + ψ a)]
  congr 1; ext a
  have hd_nn : 0 ≤ gibbsDensity Λ Φ a := by
    rw [gibbsDensity_apply]
    exact mul_nonneg (inv_nonneg.mpr hZ₁_pos.le) (Real.exp_nonneg _)
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul hd_nn]
  congr 1
  simp only [gibbsDensity_apply, hpart_rel, mul_inv, inv_inv, neg_add, Real.exp_add]
  have hZ₁_ne := hZ₁_pos.ne'
  field_simp [hZ₁_ne]

/-- Recursive proximal Gibbs identity:
$\pi^{n+1}(\cdot \mid s) \propto \pi^n(\cdot \mid s)
\exp\bigl(-\lambda (\widehat{Q}^n(s, \cdot) + \tau \log \frac{d\pi^n}{d\Lambda}(s, \cdot))\bigr)$.
-/
theorem mirrorTarget_succ_eq_gibbsPosterior {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (lam : ℝ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) (s : S) :
    mirrorTarget mdp lam QHat (n + 1) s =
      gibbsPosterior (mirrorTarget mdp lam QHat n s)
        (fun a ↦ lam * (QHat n (s, a) +
          mdp.tau * llr (mirrorTarget mdp lam QHat n s) (actionLebesgue M) a)) := by
  let Λ := actionLebesgue M
  have hQ_meas : ∀ k, Measurable fun a : ActionSpace M ↦ QHat k (s, a) := fun k ↦
    (QHat k).measurable.comp (measurable_const.prodMk measurable_id)
  cases n with
  | zero =>
      rw [mirrorTarget_zero, Kernel.const_apply, mirrorTarget_succ, gibbsKernel_apply]
      have hpot : (fun a : ActionSpace M ↦ lam * (QHat 0 (s, a) + mdp.tau * llr Λ Λ a)) =ᵐ[Λ]
          fun a ↦ mirrorCumPot mdp lam QHat 0 (s, a) := by
        filter_upwards [Λ.rnDeriv_self] with a ha
        simp [llr_def, ha, mirrorCumPot_apply]
      rw [gibbsPosterior_eq_tilted, gibbsPosterior_eq_tilted]
      exact tilted_congr (Filter.Eventually.mono hpot.symm fun a ha ↦ congrArg Neg.neg ha)
  | succ n =>
      let Φ : ActionSpace M → ℝ := fun a ↦ mirrorCumPot mdp lam QHat n (s, a)
      have hΦ_meas : Measurable Φ :=
        (mirrorCumPot mdp lam QHat n).measurable.comp (measurable_const.prodMk measurable_id)
      have hΦ_bdd : ∃ B, ∀ a, |Φ a| ≤ B :=
        ⟨‖mirrorCumPot mdp lam QHat n‖,
          fun a ↦ (mirrorCumPot mdp lam QHat n).norm_coe_le_norm (s, a)⟩
      have hZ_pos : 0 < gibbsPartition Λ Φ :=
        gibbsPartition_pos_of_bddBelow hΦ_meas.aemeasurable
          ⟨-‖mirrorCumPot mdp lam QHat n‖, Eventually.of_forall fun a ↦
            neg_le_of_abs_le ((mirrorCumPot mdp lam QHat n).norm_coe_le_norm (s, a))⟩
      have hwith : mirrorTarget mdp lam QHat (n + 1) s =
          Λ.withDensity fun a ↦
            ENNReal.ofReal (Real.exp (-Φ a - Real.log (gibbsPartition Λ Φ))) := by
        rw [mirrorTarget_succ, gibbsKernel_apply, gibbsPosterior_def, weightedGibbsPosterior_def]
        congr 1; ext a
        rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
          ← gibbsPartition_def]
        congr 1
        dsimp only [Φ]
        rw [sub_eq_add_neg, Real.exp_add]
        simp_rw [Real.exp_neg]
        rw [Real.exp_log hZ_pos, mul_comm]
      have hllr_ae : llr (mirrorTarget mdp lam QHat (n + 1) s) Λ =ᵐ[Λ]
          fun a ↦ -Φ a - Real.log (gibbsPartition Λ Φ) := by
        rw [hwith]
        exact TauCeti.llr_withDensity_exp (hΦ_meas.neg.sub measurable_const).aemeasurable
      have hac : mirrorTarget mdp lam QHat (n + 1) s ≪ Λ := by
        rw [hwith]; exact withDensity_absolutelyContinuous _ _
      have hpot_ae : (fun a ↦ lam * (QHat (n + 1) (s, a) +
            mdp.tau * llr (mirrorTarget mdp lam QHat (n + 1) s) Λ a)) =ᵐ[mirrorTarget mdp lam QHat
              (n + 1) s]
          fun a ↦ (lam * QHat (n + 1) (s, a) - lam * mdp.tau * Φ a) -
            lam * mdp.tau * Real.log (gibbsPartition Λ Φ) := by
        filter_upwards [hac.ae_le hllr_ae] with a ha
        rw [ha]; ring
      rw [gibbsPosterior_eq_tilted,
        tilted_congr (Filter.Eventually.mono hpot_ae fun a ha ↦ congrArg Neg.neg ha),
        ← gibbsPosterior_eq_tilted, gibbsPosterior_sub_const]
      conv_lhs => rw [mirrorTarget_succ, gibbsKernel_apply]
      conv_rhs =>
        rw [mirrorTarget_succ, gibbsKernel_apply]
        change gibbsPosterior (gibbsPosterior Λ Φ)
          (fun a ↦ lam * QHat (n + 1) (s, a) - lam * mdp.tau * Φ a)
      have hψ_meas : Measurable (fun a ↦ lam * QHat (n + 1) (s, a) - lam * mdp.tau * Φ a) :=
        ((hQ_meas (n + 1)).const_mul lam).sub (hΦ_meas.const_mul (lam * mdp.tau))
      rw [gibbsPosterior_gibbsPosterior Λ hΦ_meas hψ_meas
        hΦ_bdd ⟨|lam| * ‖QHat (n + 1)‖ + |lam * mdp.tau| * ‖mirrorCumPot mdp lam QHat n‖,
          fun a ↦ by
            calc |lam * QHat (n + 1) (s, a) - lam * mdp.tau * Φ a|
                ≤ |lam * QHat (n + 1) (s, a)| + |lam * mdp.tau * Φ a| := abs_sub _ _
              _ = |lam| * |QHat (n + 1) (s, a)| + |lam * mdp.tau| * |Φ a| := by
                  rw [abs_mul, abs_mul]
              _ ≤ |lam| * ‖QHat (n + 1)‖ + |lam * mdp.tau| * ‖mirrorCumPot mdp lam QHat n‖ := by
                  gcongr
                  · exact (QHat (n + 1)).norm_coe_le_norm (s, a)
                  · exact (mirrorCumPot mdp lam QHat n).norm_coe_le_norm (s, a)⟩]
      congr 1; ext a
      dsimp only [Φ]
      simp_rw [mirrorCumPot_apply]
      rw [Finset.sum_range_succ, tsub_self, pow_zero, one_mul]
      have hsum :
          (∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n + 1 - k) * QHat k (s, a)) =
          (1 - mdp.tau * lam) *
            ∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * QHat k (s, a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ']
        ring
      rw [hsum]
      ring

theorem hasBoundedLogDensity_gibbsKernel {S : Type*} [MeasurableSpace S] {M : ℕ}
    (g : BoundedBorelMap (S × ActionSpace M) ℝ) (s : S) :
    HasBoundedLogDensity (gibbsKernel g s) := by
  rw [gibbsKernel_apply]
  have hm : Measurable fun a : ActionSpace M ↦ g (s, a) :=
    g.measurable.comp (measurable_const.prodMk measurable_id)
  exact (hasBoundedLogDensity_gibbsPosterior hm (norm_nonneg g)
    fun a ↦ g.norm_coe_le_norm (s, a)).1

theorem hasBoundedLogDensity_mirrorTarget {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (lam : ℝ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) (s : S) :
    HasBoundedLogDensity (mirrorTarget mdp lam QHat n s) := by
  cases n with
  | zero => rw [mirrorTarget_zero]; exact hasBoundedLogDensity_actionLebesgue M
  | succ n => rw [mirrorTarget_succ]; exact hasBoundedLogDensity_gibbsKernel _ s

theorem hasBoundedLogDensity_gibbsTarget {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) (s : S) :
    HasBoundedLogDensity (gibbsTarget mdp QHat n s) := by
  cases n with
  | zero => rw [gibbsTarget_zero]; exact hasBoundedLogDensity_actionLebesgue M
  | succ n => rw [gibbsTarget_succ]; exact hasBoundedLogDensity_gibbsKernel _ s

/-- Uniform log-density bound (`\label{eq:uniform_target_log_density_bound}`,
`main_arxiv.tex` L2258–2277):
$\left|\log \frac{d\pi^n}{d\Lambda}(s, a)\right| \le \frac{2 \widehat{Q}_{\max}}{\tau}$
$\Lambda$-almost everywhere for every $n \ge 0$ and $s \in S$. -/
theorem abs_llr_mirrorTarget_le {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {lam QMax : ℝ} (hlam : 0 < lam) (hτlam : mdp.tau * lam ≤ 1)
    (hQMax : 0 ≤ QMax) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ)
    (hQ : ∀ k, ‖QHat k‖ ≤ QMax) (n : ℕ) (s : S) :
    ∀ᵐ a ∂actionLebesgue M,
      |llr (mirrorTarget mdp lam QHat n s) (actionLebesgue M) a| ≤ 2 * QMax / mdp.tau := by
  have hC_nn : 0 ≤ QMax / mdp.tau := div_nonneg hQMax mdp.tau_pos.le
  cases n with
  | zero =>
      rw [mirrorTarget_zero]
      filter_upwards [(actionLebesgue M).rnDeriv_self] with a ha
      simpa [llr_def, ha] using div_nonneg (mul_nonneg zero_le_two hQMax) mdp.tau_pos.le
  | succ n =>
      rw [mirrorTarget_succ, gibbsKernel_apply]
      have hm : Measurable fun a : ActionSpace M ↦ mirrorCumPot mdp lam QHat n (s, a) :=
        (mirrorCumPot mdp lam QHat n).measurable.comp (measurable_const.prodMk measurable_id)
      have hpot_bdd : ∀ a : ActionSpace M,
          |mirrorCumPot mdp lam QHat n (s, a)| ≤ QMax / mdp.tau := by
        intro a
        rw [mirrorCumPot_apply, abs_mul, abs_of_pos hlam]
        have hβ₀ : 0 ≤ 1 - mdp.tau * lam := sub_nonneg.mpr hτlam
        have hsum_le : |∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * QHat k (s, a)| ≤
            (∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k)) * QMax := by
          calc |∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * QHat k (s, a)|
              ≤ ∑ k ∈ Finset.range (n + 1), |(1 - mdp.tau * lam) ^ (n - k) * QHat k (s, a)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * QMax := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (pow_nonneg hβ₀ _)]
                exact mul_le_mul_of_nonneg_left ((QHat k).norm_coe_le_norm (s, a) |>.trans (hQ k))
                  (pow_nonneg hβ₀ _)
            _ = (∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k)) * QMax :=
                (Finset.sum_mul _ _ _).symm
        have hgeom : (∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k)) * (mdp.tau * lam) =
            1 - (1 - mdp.tau * lam) ^ (n + 1) := by
          have hrefl : ∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) =
              ∑ j ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ j := by
            simpa using Finset.sum_range_reflect (fun k ↦ (1 - mdp.tau * lam) ^ k) (n + 1)
          have hx : (∑ j ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ j) *
              (1 - (1 - mdp.tau * lam)) = 1 - (1 - mdp.tau * lam) ^ (n + 1) :=
            geom_sum_mul_neg _ _
          rw [hrefl]
          rwa [show 1 - (1 - mdp.tau * lam) = mdp.tau * lam by ring] at hx
        have hτlam_pos : 0 < mdp.tau * lam := mul_pos mdp.tau_pos hlam
        have hsum_inv : ∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) ≤
            (mdp.tau * lam)⁻¹ := by
          rw [← one_div, le_div_iff₀ hτlam_pos]
          exact hgeom.le.trans (by linarith [pow_nonneg hβ₀ (n + 1)])
        calc lam * |∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * QHat k (s, a)|
            ≤ lam * ((∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k)) * QMax) :=
              mul_le_mul_of_nonneg_left hsum_le hlam.le
          _ ≤ lam * ((mdp.tau * lam)⁻¹ * QMax) := by gcongr
          _ = QMax / mdp.tau := by
              have := hlam.ne'; have := mdp.tau_pos.ne'; field_simp
      simpa only [show 2 * (QMax / mdp.tau) = 2 * QMax / mdp.tau by ring] using
        (hasBoundedLogDensity_gibbsPosterior hm hC_nn hpot_bdd).2

/-- Uniform log-density bound for classical Gibbs targets (`main_arxiv.tex` Eq. (1943)):
$\left|\log \frac{d\pi_{\mathrm{G}}^n}{d\Lambda}(s, a)\right| \le \frac{2 \widehat{Q}_{\max}}{\tau}$
$\Lambda$-almost everywhere for every $n \ge 0$ and $s \in S$. -/
theorem abs_llr_gibbsTarget_le {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {QMax : ℝ} (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ)
    (hQ : ∀ k, ‖QHat k‖ ≤ QMax) (n : ℕ) (s : S) :
    ∀ᵐ a ∂actionLebesgue M,
      |llr (gibbsTarget mdp QHat n s) (actionLebesgue M) a| ≤ 2 * QMax / mdp.tau := by
  have hC_nn : 0 ≤ QMax / mdp.tau := div_nonneg hQMax mdp.tau_pos.le
  cases n with
  | zero =>
      rw [gibbsTarget_zero]
      filter_upwards [(actionLebesgue M).rnDeriv_self] with a ha
      simpa [llr_def, ha] using div_nonneg (mul_nonneg zero_le_two hQMax) mdp.tau_pos.le
  | succ n =>
      rw [gibbsTarget_succ, gibbsKernel_apply]
      have hm : Measurable fun a : ActionSpace M ↦ (mdp.tau⁻¹ • QHat n) (s, a) :=
        ((mdp.tau⁻¹ • QHat n).measurable.comp (measurable_const.prodMk measurable_id))
      have hpot_bdd : ∀ a : ActionSpace M, |(mdp.tau⁻¹ • QHat n) (s, a)| ≤ QMax / mdp.tau := by
        intro a
        rw [BoundedBorelMap.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr mdp.tau_pos), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (((QHat n).norm_coe_le_norm (s, a)).trans (hQ n))
          mdp.tau_pos.le
      simpa only [show 2 * (QMax / mdp.tau) = 2 * QMax / mdp.tau by ring] using
        (hasBoundedLogDensity_gibbsPosterior hm hC_nn hpot_bdd).2

/-! ### Lemma 6b: Three-point lemma / Bregman proximal inequality (`lemma:three_point`) -/

private lemma abs_log_div_le_of_exp_bounds {u v C₁ C₂ : ℝ}
    (hu : Real.exp (-C₁) ≤ u ∧ u ≤ Real.exp C₁)
    (hv : Real.exp (-C₂) ≤ v ∧ v ≤ Real.exp C₂) :
    |Real.log (u / v)| ≤ C₁ + C₂ := by
  have hv_pos : 0 < v := lt_of_lt_of_le (Real.exp_pos _) hv.1
  have hlo : Real.exp (-(C₁ + C₂)) ≤ u / v := by
    rw [le_div_iff₀ hv_pos, neg_add, Real.exp_add]
    calc Real.exp (-C₁) * Real.exp (-C₂) * v
        = Real.exp (-C₁) * (Real.exp (-C₂) * v) := by ring
      _ ≤ Real.exp (-C₁) * (Real.exp (-C₂) * Real.exp C₂) := by
          gcongr; exact hv.2
      _ = Real.exp (-C₁) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ u := hu.1
  have hhi : u / v ≤ Real.exp (C₁ + C₂) := by
    rw [div_le_iff₀ hv_pos, Real.exp_add]
    calc u ≤ Real.exp C₁ := hu.2
      _ = Real.exp C₁ * (Real.exp C₂ * Real.exp (-C₂)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp C₁ * (Real.exp C₂ * v) := by gcongr; exact hv.1
      _ = Real.exp C₁ * Real.exp C₂ * v := by ring
  exact abs_le.mpr ⟨by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo,
    by simpa [Real.log_exp] using Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlo) hhi⟩

private lemma integrable_rnDeriv_mul_log_div {M : ℕ} {m₁ m₂ m₃ : Measure (ActionSpace M)}
    (hm₁ : HasBoundedLogDensity m₁) (hm₂ : HasBoundedLogDensity m₂)
    (hm₃ : HasBoundedLogDensity m₃) :
    Integrable (fun a ↦ (m₁.rnDeriv (actionLebesgue M) a).toReal *
      Real.log ((m₂.rnDeriv (actionLebesgue M) a).toReal /
        (m₃.rnDeriv (actionLebesgue M) a).toReal)) (actionLebesgue M) := by
  let Λ := actionLebesgue M
  obtain ⟨C₁, _, hC₁⟩ := rnDeriv_lebesgue_bounds hm₁
  obtain ⟨C₂, _, hC₂⟩ := rnDeriv_lebesgue_bounds hm₂
  obtain ⟨C₃, _, hC₃⟩ := rnDeriv_lebesgue_bounds hm₃
  have hdiv : Measurable fun a ↦ (m₂.rnDeriv Λ a).toReal / (m₃.rnDeriv Λ a).toReal :=
    (Measure.measurable_rnDeriv m₂ Λ).ennreal_toReal.div
      (Measure.measurable_rnDeriv m₃ Λ).ennreal_toReal
  have hm : Measurable fun a ↦ (m₁.rnDeriv Λ a).toReal *
      Real.log ((m₂.rnDeriv Λ a).toReal / (m₃.rnDeriv Λ a).toReal) :=
    ((Measure.measurable_rnDeriv m₁ Λ).ennreal_toReal).mul (Real.measurable_log.comp hdiv)
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp C₁ * (C₂ + C₃)) ?_
  filter_upwards [hC₁, hC₂, hC₃] with a ha₁ ha₂ ha₃
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) ha₁.1)]
  exact mul_le_mul ha₁.2 (abs_log_div_le_of_exp_bounds ha₂ ha₃) (abs_nonneg _) (Real.exp_pos _).le

/-- **Lemma 6b (Three-point lemma / Bregman proximal inequality)**:
if $G : M_\Lambda \to \mathbb{R}$ is convex, $m' \in M_\Lambda$, and
$m^* = \arg\min_{m \in M_\Lambda} \{G(m) + \mathrm{KL}(m \mid m')\}$, then for all
$m \in M_\Lambda$, $G(m^*) + \mathrm{KL}(m \mid m^*) + \mathrm{KL}(m^* \mid m') \le
G(m) + \mathrm{KL}(m \mid m')$. -/
theorem three_point_kl_mirror {M : ℕ} {G : Measure (ActionSpace M) → ℝ}
    (hG : ∀ ⦃m₁ m₂ : Measure (ActionSpace M)⦄,
      HasBoundedLogDensity m₁ → HasBoundedLogDensity m₂ →
      ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
        G (ENNReal.ofReal (1 - t) • m₁ + ENNReal.ofReal t • m₂) ≤ (1 - t) * G m₁ + t * G m₂)
    {m' mStar : Measure (ActionSpace M)} (hm' : HasBoundedLogDensity m')
    (hmStar : HasBoundedLogDensity mStar)
    (hmin : ∀ ⦃m : Measure (ActionSpace M)⦄, HasBoundedLogDensity m →
      G mStar + (klDiv mStar m').toReal ≤ G m + (klDiv m m').toReal)
    {m : Measure (ActionSpace M)} (hm : HasBoundedLogDensity m) :
    G mStar + (klDiv m mStar).toReal + (klDiv mStar m').toReal ≤ G m + (klDiv m m').toReal := by
  let Λ := actionLebesgue M
  let _ := hm'.isProbabilityMeasure
  let _ := hmStar.isProbabilityMeasure
  let _ := hm.isProbabilityMeasure
  obtain ⟨C₁, _, hC₁⟩ := rnDeriv_lebesgue_bounds hmStar
  obtain ⟨C₂, _, hC₂⟩ := rnDeriv_lebesgue_bounds hm
  obtain ⟨C₃, _, hC₃⟩ := rnDeriv_lebesgue_bounds hm'
  set C := max C₁ (max C₂ C₃)
  let pStar : ActionSpace M → ℝ := fun a ↦ (mStar.rnDeriv Λ a).toReal
  let p : ActionSpace M → ℝ := fun a ↦ (m.rnDeriv Λ a).toReal
  let p' : ActionSpace M → ℝ := fun a ↦ (m'.rnDeriv Λ a).toReal
  have hp_meas : Measurable p := (Measure.measurable_rnDeriv m Λ).ennreal_toReal
  have hpStar_meas : Measurable pStar := (Measure.measurable_rnDeriv mStar Λ).ennreal_toReal
  have hlo : ∀ {q : ActionSpace M → ℝ} {Cq : ℝ}, Cq ≤ C →
      (∀ᵐ a ∂Λ, Real.exp (-Cq) ≤ q a ∧ q a ≤ Real.exp Cq) →
      ∀ᵐ a ∂Λ, Real.exp (-C) ≤ q a ∧ q a ≤ Real.exp C := fun hCq hq ↦
    hq.mono fun a ha ↦ ⟨(Real.exp_le_exp.mpr (neg_le_neg hCq)).trans ha.1,
      ha.2.trans (Real.exp_le_exp.mpr hCq)⟩
  have hC_pStar := hlo (le_max_left _ _) hC₁
  have hC_p := hlo ((le_max_left _ _).trans (le_max_right _ _)) hC₂
  have hC_p' := hlo ((le_max_right _ _).trans (le_max_right _ _)) hC₃
  set K : ℝ := (2 * Real.exp C) ^ 2 * Real.exp C
  have hK_nn : 0 ≤ K := by positivity
  have hrate : ∀ t : ℝ, 0 < t → t < 1 →
      G mStar - G m ≤ (klDiv m m').toReal - (klDiv m mStar).toReal -
        (klDiv mStar m').toReal + t * K := by
    intro t ht₀ ht₁
    let mₜ := ENNReal.ofReal (1 - t) • mStar + ENNReal.ofReal t • m
    have hmₜ : HasBoundedLogDensity mₜ := hasBoundedLogDensity_convex_mix hmStar hm ht₀.le ht₁.le
    let _ := hmₜ.isProbabilityMeasure
    have hG_diff : t * (G mStar - G m) ≤ (klDiv mₜ m').toReal - (klDiv mStar m').toReal := by
      linarith [hmin hmₜ, hG hmStar hm ht₀.le ht₁.le]
    have hrn_mix : (fun a ↦ (mₜ.rnDeriv Λ a).toReal) =ᵐ[Λ]
        fun a ↦ (1 - t) * pStar a + t * p a :=
      rnDeriv_convex_mix hmStar hm ht₀.le ht₁.le
    have hkl_form : ∀ {μ : Measure (ActionSpace M)} (hμ : HasBoundedLogDensity μ),
        (klDiv μ m').toReal =
          ∫ a, (μ.rnDeriv Λ a).toReal * Real.log ((μ.rnDeriv Λ a).toReal / p' a) ∂Λ := by
      intro μ hμ
      let _ := hμ.isProbabilityMeasure
      rw [toReal_klDiv_of_measure_eq (hμ.ac_of hm') (by simp),
        ← integral_rnDeriv_smul (f := llr μ m') hμ.ac_lebesgue]
      refine integral_congr_ae ?_
      have hchain := TauCeti.llr_add_llr (hμ.ac_of hm') hμ.ac_lebesgue
      filter_upwards [hμ.lebesgue_ac.ae_le hchain, (rnDeriv_lebesgue_bounds hμ).choose_spec.2,
        hC_p'] with a hc hq hp'
      simp only [Pi.add_apply] at hc
      have hsub : llr μ m' a = llr μ Λ a - llr m' Λ a := by linarith
      have hpos1 : 0 < (μ.rnDeriv Λ a).toReal := lt_of_lt_of_le (Real.exp_pos _) hq.1
      have hpos2 : 0 < p' a := lt_of_lt_of_le (Real.exp_pos _) hp'.1
      rw [smul_eq_mul, hsub, llr_def, llr_def, Real.log_div hpos1.ne' hpos2.ne']
    have hi₁ := integrable_rnDeriv_mul_log_div hmₜ hmₜ hm'
    have hi₂ := integrable_rnDeriv_mul_log_div hmStar hmStar hm'
    have hlog_int₁ := integrable_rnDeriv_mul_log_div hm hmStar hm'
    have hquad_int : Integrable (fun a ↦ (p a - pStar a) ^ 2 / pStar a) Λ := by
      refine Integrable.of_bound
        (((hp_meas.sub hpStar_meas).pow_const 2).div hpStar_meas).aestronglyMeasurable K ?_
      filter_upwards [hC_pStar, hC_p] with a hs hp
      have hsub_abs : |p a - pStar a| ≤ 2 * Real.exp C := by
        calc |p a - pStar a| ≤ |p a| + |pStar a| := abs_sub _ _
          _ ≤ Real.exp C + Real.exp C := by
              rw [abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) hp.1),
                abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) hs.1)]
              exact add_le_add hp.2 hs.2
          _ = 2 * Real.exp C := by ring
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) hs.1),
        div_eq_mul_inv, abs_pow]
      refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hsub_abs 2) ?_
        (inv_nonneg.mpr (lt_of_lt_of_le (Real.exp_pos _) hs.1).le) (by positivity)
      simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) hs.1
    have hp_int : Integrable p Λ := Measure.integrable_toReal_rnDeriv
    have hpStar_int : Integrable pStar Λ := Measure.integrable_toReal_rnDeriv
    have hfirst_int : Integrable (fun a ↦ (p a - pStar a) * Real.log (pStar a / p' a)) Λ :=
      (hlog_int₁.sub hi₂).congr (Eventually.of_forall fun a ↦ by
        simp only [Pi.sub_apply]
        dsimp only [p, pStar, p']
        ring)
    have hp_diff : Integrable (fun a ↦ p a - pStar a) Λ :=
      (hp_int.sub hpStar_int).congr (Eventually.of_forall fun a ↦ Pi.sub_apply p pStar a)
    have hlin : Integrable
        (fun a ↦ (p a - pStar a) * Real.log (pStar a / p' a) + (p a - pStar a)) Λ :=
      hfirst_int.add hp_diff
    have hi₃ : Integrable
        (fun a ↦ t * ((p a - pStar a) * Real.log (pStar a / p' a) + (p a - pStar a)) +
          t ^ 2 * ((p a - pStar a) ^ 2 / pStar a)) Λ :=
      (hlin.const_mul t).add (hquad_int.const_mul (t ^ 2))
    have hint_diff : (klDiv mₜ m').toReal - (klDiv mStar m').toReal ≤
        ∫ a, (t * ((p a - pStar a) * Real.log (pStar a / p' a) + (p a - pStar a)) +
          t ^ 2 * ((p a - pStar a) ^ 2 / pStar a)) ∂Λ := by
      rw [hkl_form hmₜ, hkl_form hmStar, ← integral_sub hi₁ hi₂]
      refine integral_mono_ae (hi₁.sub hi₂) hi₃ ?_
      filter_upwards [hrn_mix, hC_pStar, hC_p, hC_p'] with a hmix hs hp hp'
      set v := (1 - t) * pStar a + t * p a
      have hv_eq : v = pStar a + t * (p a - pStar a) := by dsimp [v]; ring
      have hs_pos : 0 < pStar a := lt_of_lt_of_le (Real.exp_pos _) hs.1
      have hp'_pos : 0 < p' a := lt_of_lt_of_le (Real.exp_pos _) hp'.1
      have hv_pos : 0 < v := by
        dsimp [v]
        nlinarith [sub_pos.mpr ht₁, lt_of_lt_of_le (Real.exp_pos _) hp.1]
      have hlog_split :
          Real.log (v / p' a) = Real.log (pStar a / p' a) + Real.log (v / pStar a) := by
        rw [← Real.log_mul (div_pos hs_pos hp'_pos).ne' (div_pos hv_pos hs_pos).ne']
        congr 1; field_simp [hs_pos.ne', hp'_pos.ne']
      have hquad : v * (v / pStar a - 1) =
          t * (p a - pStar a) + t ^ 2 * ((p a - pStar a) ^ 2 / pStar a) := by
        rw [hv_eq]; field_simp [hs_pos.ne']; ring
      rw [hmix]
      calc v * Real.log (v / p' a) - pStar a * Real.log (pStar a / p' a)
          = t * (p a - pStar a) * Real.log (pStar a / p' a) + v * Real.log (v / pStar a) := by
              rw [hlog_split, hv_eq]; ring
        _ ≤ t * (p a - pStar a) * Real.log (pStar a / p' a) + v * (v / pStar a - 1) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos hv_pos hs_pos)) hv_pos.le)
        _ = _ := by rw [hquad]; ring
    have hmass_diff : ∫ a, (p a - pStar a) ∂Λ = 0 := by
      rw [integral_sub hp_int hpStar_int]
      have h1 : ∫ a, p a ∂Λ = 1 := by
        simpa [smul_eq_mul, probReal_univ] using
          integral_rnDeriv_smul (f := fun _ : ActionSpace M ↦ (1 : ℝ)) hm.ac_lebesgue
      have h2 : ∫ a, pStar a ∂Λ = 1 := by
        simpa [smul_eq_mul, probReal_univ] using
          integral_rnDeriv_smul (f := fun _ : ActionSpace M ↦ (1 : ℝ)) hmStar.ac_lebesgue
      linarith
    have hquad_le : ∫ a, (p a - pStar a) ^ 2 / pStar a ∂Λ ≤ K := by
      calc ∫ a, (p a - pStar a) ^ 2 / pStar a ∂Λ ≤ ∫ _, K ∂Λ := by
            refine integral_mono_ae hquad_int (integrable_const K) ?_
            filter_upwards [hC_pStar, hC_p] with a hs hp
            have hsub_abs : |p a - pStar a| ≤ 2 * Real.exp C := by
              calc |p a - pStar a| ≤ |p a| + |pStar a| := abs_sub _ _
                _ ≤ Real.exp C + Real.exp C := by
                    rw [abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) hp.1),
                      abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) hs.1)]
                    exact add_le_add hp.2 hs.2
                _ = 2 * Real.exp C := by ring
            rw [div_eq_mul_inv, ← sq_abs]
            refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hsub_abs 2) ?_
              (inv_nonneg.mpr (lt_of_lt_of_le (Real.exp_pos _) hs.1).le) (by positivity)
            simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) hs.1
        _ = K := by simp
    have hfirst_term : ∫ a, (p a - pStar a) * Real.log (pStar a / p' a) ∂Λ =
        (klDiv m m').toReal - (klDiv m mStar).toReal - (klDiv mStar m').toReal := by
      rw [show (fun a ↦ (p a - pStar a) * Real.log (pStar a / p' a)) =
          fun a ↦ p a * Real.log (pStar a / p' a) - pStar a * Real.log (pStar a / p' a) from
        funext fun _ ↦ by ring, integral_sub hlog_int₁ hi₂]
      have hA : ∫ a, p a * Real.log (pStar a / p' a) ∂Λ =
          (klDiv m m').toReal - (klDiv m mStar).toReal := by
        have hllr_eq : (fun a ↦ p a * Real.log (pStar a / p' a)) =ᵐ[Λ]
            fun a ↦ p a * (llr mStar Λ a - llr m' Λ a) := by
          filter_upwards [hC_pStar, hC_p'] with a hs hp'
          rw [llr_def, llr_def, Real.log_div (lt_of_lt_of_le (Real.exp_pos _) hs.1).ne'
            (lt_of_lt_of_le (Real.exp_pos _) hp'.1).ne']
        have hsmul : (fun a ↦ p a * (llr mStar Λ a - llr m' Λ a)) =
            fun a ↦ (m.rnDeriv Λ a).toReal • (llr mStar Λ a - llr m' Λ a) :=
          funext fun a ↦ (smul_eq_mul _ _).symm
        rw [integral_congr_ae hllr_eq, hsmul,
          integral_rnDeriv_smul (f := fun a ↦ llr mStar Λ a - llr m' Λ a) hm.ac_lebesgue,
          integral_sub (hm.integrable_llr_lebesgue hmStar) (hm.integrable_llr_lebesgue hm'),
          hm.integral_llr_eq_neg_actionEntropy_sub_klDiv hmStar,
          hm.integral_llr_eq_neg_actionEntropy_sub_klDiv hm']
        ring
      have hB : ∫ a, pStar a * Real.log (pStar a / p' a) ∂Λ = (klDiv mStar m').toReal := by
        simpa [pStar, p'] using (hkl_form hmStar).symm
      rw [hA, hB]
    have hsplit_int : ∫ a, (t * ((p a - pStar a) * Real.log (pStar a / p' a) + (p a - pStar a)) +
          t ^ 2 * ((p a - pStar a) ^ 2 / pStar a)) ∂Λ =
        t * ((klDiv m m').toReal - (klDiv m mStar).toReal - (klDiv mStar m').toReal) +
          t ^ 2 * ∫ a, (p a - pStar a) ^ 2 / pStar a ∂Λ := by
      rw [integral_add (hlin.const_mul t) (hquad_int.const_mul (t ^ 2)), integral_const_mul,
        integral_const_mul, integral_add hfirst_int hp_diff, hfirst_term, hmass_diff, add_zero]
    rw [hsplit_int] at hint_diff
    have hcombined : t * (G mStar - G m) ≤
        t * ((klDiv m m').toReal - (klDiv m mStar).toReal - (klDiv mStar m').toReal) +
          t ^ 2 * K :=
      hG_diff.trans (hint_diff.trans (by gcongr))
    have hdiv := div_le_div_of_nonneg_right hcombined ht₀.le
    rwa [mul_div_cancel_left₀ _ ht₀.ne', add_div, mul_div_cancel_left₀ _ ht₀.ne', sq,
      mul_assoc, mul_div_cancel_left₀ _ ht₀.ne'] at hdiv
  by_contra hbad
  push Not at hbad
  set δ :=
    (G mStar + (klDiv m mStar).toReal + (klDiv mStar m').toReal) - (G m + (klDiv m m').toReal)
  have hδ : 0 < δ := sub_pos.mpr hbad
  set t := min (1 / 2 : ℝ) (δ / (2 * (K + 1)))
  have ht₀ : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hr := hrate t ht₀ (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  have htK : t * K ≤ δ / 2 := by
    calc t * K ≤ (δ / (2 * (K + 1))) * K :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hK_nn
      _ ≤ (δ / (2 * (K + 1))) * (K + 1) := by gcongr; linarith
      _ = δ / 2 := by field_simp [show (K + 1 : ℝ) ≠ 0 by positivity]
  linarith

end Papers.arxiv_2609_35466
