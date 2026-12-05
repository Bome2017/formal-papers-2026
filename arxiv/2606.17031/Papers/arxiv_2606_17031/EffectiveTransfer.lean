module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhod Haydarov, Shirali Kadyrov,
   Mirmukhsin Makhmudov, Khudoyor Mamayusupov, "Effective Intrinsic Ergodicity for renewal-type
   potentials on S-gap shifts", arXiv:2606.17031, https://arxiv.org/abs/2606.17031v1, DOI:
   https://doi.org/10.1007/s00605-026-02255-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17031.Abramov
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Effective Transfer from the Induced Renewal Shift to the $S$-Gap Shift

Formalization of Subsections 5.1–5.3 (`\label{sec:transfer}`) of Farhod Haydarov, Shirali
Kadyrov, Mirmukhsin Makhmudov, and Khudoyor Mamayusupov, *Effective Intrinsic Ergodicity for
renewal-type potentials on $S$-gap shifts* (`arXiv:2606.17031`).

## Main declarations

- `inducedRemainder`, `inducedRemainder_def`: the centered return-sum remainder
  $G_f(y) = F_f(y) - f(0^\infty)\tau(y)$ on $Y_S$.
- `inducedRemainder_sup_le`, `inducedRemainder_holder_le`, `isRenewalHolder_inducedRemainder`,
  `inducedRemainder_holderNorm_le`, `inducedRemainder_bounds`: bounded $\theta$-Hölder regularity
  and explicit norm bounds for $G_f$ (`\label{lem:Gf}`).
- `integral_eq_zeroSeq_add_inducedRemainder`,
  `integral_equilibrium_eq_zeroSeq_add_inducedRemainder`: inducing ratio formulas for $\mu$ and
  $\mu_\phi$ (`\eqref{eq:f-ratio}`, `\eqref{eq:f-ratio-equilibrium}`).
- `induced_pressure_gap`: induced pressure-gap estimate without an explicit potential
  integrability assumption (`\label{thm:induced-gap}`).
- `inducedDefect_eq_mul_freeEnergyDefect`: defect identity $\Delta_Y(\nu) = m\Delta_\phi(\mu)$ for
  invariant measures with $\mu(\{0^\infty\}) = 0$ (`\label{lem:defect-identity}`).
- `integral_potential_le_zeroSeq_add`: original-system potential bound
  $\int \phi\,d\mu \le \phi(0^\infty) + \frac{|\phi|_\theta}{1-\theta}\mu([1])$
  (`\label{lem:phi-control}`).
- `returnTime_average_control`: quantitative control of $\int \tau\,d\nu - \bar\tau_\phi$ and
  uniform return-time bound in the small-defect regime (`\label{lem:roof-control}`).

## Source correspondence

- `\label{lem:Gf}`: `inducedRemainder_sup_le`, `inducedRemainder_holder_le`,
  `isRenewalHolder_inducedRemainder`, `inducedRemainder_holderNorm_le`, `inducedRemainder_bounds`.
- `\eqref{eq:f-ratio}`, `\eqref{eq:f-ratio-equilibrium}`:
  `integral_eq_zeroSeq_add_inducedRemainder`,
  `integral_equilibrium_eq_zeroSeq_add_inducedRemainder`.
- `\label{thm:induced-gap}`: `induced_pressure_gap`.
- `\label{lem:defect-identity}`: `inducedDefect_eq_mul_freeEnergyDefect`.
- `\label{lem:phi-control}`: `integral_potential_le_zeroSeq_add`.
- `\label{lem:roof-control}`: `returnTime_average_control`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_17031

/-! ### Local norm and Hölder unfolding helpers -/

lemma sGapSupNorm_def (S : Set ℕ) (f : SGapSpace S → ℝ) :
    sGapSupNorm S f = Dynamics.metricSupNormOn Set.univ f := rfl

lemma sGapHolderSeminorm_def (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (f : SGapSpace S → ℝ) :
    sGapHolderSeminorm S θ hθ f =
      @Dynamics.metricHolderSeminormOn (SGapSpace S) (sGapMetricSpace S θ hθ).toPseudoMetricSpace
        1 Set.univ f := rfl

lemma isRenewalHolder_def (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (H : RenewalSpace S → ℝ) :
    IsRenewalHolder S θ hθ H =
      @Dynamics.IsMetricHolder (RenewalSpace S) (renewalMetricSpace S θ hθ).toPseudoMetricSpace
        1 H := rfl

lemma renewalSupNorm_def (S : Set ℕ) (H : RenewalSpace S → ℝ) :
    renewalSupNorm S H = Dynamics.metricSupNormOn Set.univ H := rfl

lemma renewalHolderSeminorm_def (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (H : RenewalSpace S → ℝ) :
    renewalHolderSeminorm S θ hθ H =
      @Dynamics.metricHolderSeminormOn (RenewalSpace S)
        (renewalMetricSpace S θ hθ).toPseudoMetricSpace 1 Set.univ H := rfl

lemma atomWeight_def {S : Set ℕ} (μ : Measure (SGapSpace S)) :
    atomWeight μ = μ.real {zeroSeq S} := rfl

lemma nonAtomWeight_def {S : Set ℕ} (μ : Measure (SGapSpace S)) :
    nonAtomWeight μ = 1 - atomWeight μ := rfl

lemma sGapSupNorm_nonneg (S : Set ℕ) (f : SGapSpace S → ℝ) :
    0 ≤ sGapSupNorm S f := by
  rw [sGapSupNorm_def]
  exact Dynamics.metricSupNormOn_nonneg Set.univ f

lemma sGapHolderSeminorm_nonneg (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (f : SGapSpace S → ℝ) :
    0 ≤ sGapHolderSeminorm S θ hθ f := by
  rw [sGapHolderSeminorm_def]
  let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
  exact Dynamics.metricHolderSeminormOn_nonneg 1 Set.univ f

lemma sGapHolderNorm_nonneg (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (f : SGapSpace S → ℝ) :
    0 ≤ sGapHolderNorm S θ hθ f := by
  rw [sGapHolderNorm_eq]
  exact add_nonneg (sGapSupNorm_nonneg S f) (sGapHolderSeminorm_nonneg S θ hθ f)

lemma sGapSupNorm_le_holderNorm (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (f : SGapSpace S → ℝ) :
    sGapSupNorm S f ≤ sGapHolderNorm S θ hθ f := by
  rw [sGapHolderNorm_eq]
  linarith [sGapHolderSeminorm_nonneg S θ hθ f]

lemma sGapHolderSeminorm_le_holderNorm (S : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (f : SGapSpace S → ℝ) :
    sGapHolderSeminorm S θ hθ f ≤ sGapHolderNorm S θ hθ f := by
  rw [sGapHolderNorm_eq]
  linarith [sGapSupNorm_nonneg S f]

lemma abs_le_sGapSupNorm {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {f : SGapSpace S → ℝ} (hf : IsSGapHolder S θ hθ f) (x : SGapSpace S) :
    |f x| ≤ sGapSupNorm S f := by
  rw [sGapSupNorm_def]
  rw [isSGapHolder_def] at hf
  exact Dynamics.abs_apply_le_metricSupNormOn hf.2.2.1 (Set.mem_univ x)

lemma abs_sub_le_sGapHolderSeminorm {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {f : SGapSpace S → ℝ} (hf : IsSGapHolder S θ hθ f) (x z : SGapSpace S) :
    |f x - f z| ≤
      sGapHolderSeminorm S θ hθ f * thetaDist θ (x : ℕ → Bool) (z : ℕ → Bool) := by
  let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
  have hf' : Dynamics.IsMetricHolderOn 1 Set.univ f := by
    rwa [← Dynamics.isMetricHolder_def, ← isSGapHolder_def]
  have h := Dynamics.abs_sub_le_metricHolderSeminormOn_mul hf' (Set.mem_univ x) (Set.mem_univ z)
  rwa [Real.rpow_one, sGapMetricSpace_dist, ← sGapHolderSeminorm_def] at h

lemma abs_integral_le_sGapSupNorm {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {f : SGapSpace S → ℝ} (hf : IsSGapHolder S θ hθ f)
    (μ : Measure (SGapSpace S)) [IsProbabilityMeasure μ] :
    |∫ x, f x ∂μ| ≤ sGapSupNorm S f := by
  have hint : Integrable f μ :=
    Integrable.of_bound hf.continuous.measurable.aestronglyMeasurable (sGapSupNorm S f)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_le_sGapSupNorm hf x)
  have h1 : ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm f
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have h2 : ∫ x, ‖f x‖ ∂μ ≤ ∫ _ : SGapSpace S, sGapSupNorm S f ∂μ :=
    integral_mono hint.norm (integrable_const _) fun x => by
      rw [Real.norm_eq_abs]; exact abs_le_sGapSupNorm hf x
  simpa using h2

/-! ### Bounded remainder of an induced observable (`\label{lem:Gf}`) -/

/-- The bounded remainder $G_f(y) = F_f(y) - f(0^\infty)\tau(y)$ of an induced observable on $Y_S$
(`\label{lem:Gf}`). -/
@[expose] def inducedRemainder {S : Set ℕ} (f : SGapSpace S → ℝ) (y : RenewalSpace S) : ℝ :=
  returnSum f y - f (zeroSeq S) * (returnTime S y : ℝ)

/-- Definitional unfolding of `inducedRemainder`. -/
lemma inducedRemainder_def {S : Set ℕ} (f : SGapSpace S → ℝ) (y : RenewalSpace S) :
    inducedRemainder f y = returnSum f y - f (zeroSeq S) * (returnTime S y : ℝ) := rfl

private lemma inducedRemainder_eq_sum {S : Set ℕ} (f : SGapSpace S → ℝ) (y : RenewalSpace S) :
    inducedRemainder f y =
      ∑ j ∈ Finset.range (returnTime S y),
        (f ((sGapShift S)^[j] (renewalEncode S y)) - f (zeroSeq S)) := by
  rw [inducedRemainder_def, returnSum_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_comm]

private lemma abs_inducedRemainder_le {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {f : SGapSpace S → ℝ} (hf : IsSGapHolder S θ hθ f) (y : RenewalSpace S) :
    |inducedRemainder f y| ≤ (1 - θ)⁻¹ * sGapHolderSeminorm S θ hθ f := by
  have hsemi_nn := sGapHolderSeminorm_nonneg S θ hθ f
  have hstep : ∀ j ∈ Finset.range (returnTime S y),
      |f ((sGapShift S)^[j] (renewalEncode S y)) - f (zeroSeq S)| ≤
        sGapHolderSeminorm S θ hθ f *
          (if j = 0 then (1 : ℝ) else θ ^ (returnTime S y - j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    refine (abs_sub_le_sGapHolderSeminorm hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hsemi_nn)
    by_cases hj0 : j = 0
    · rw [ite_eq_left hj0]
      exact thetaDist_le_one hθ.1.le hθ.2.le _ _
    · rw [ite_eq_right hj0, ← mem_cylinder_iff_thetaDist_le hθ, PiNat.mem_cylinder_iff]
      intro i hi
      rw [sGapShift_iterate_apply, coe_renewalEncode, coe_zeroSeq]
      have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
      rw [returnTime_def] at hj hi
      exact renewalEncodeSeq_of_lt_first_return (by omega) (by omega)
  have hgeom_eq :
      ∑ j ∈ Finset.range (returnTime S y),
        (if j = 0 then (1 : ℝ) else θ ^ (returnTime S y - j)) =
      ∑ k ∈ Finset.range (returnTime S y), θ ^ k := by
    rw [returnTime_def, Finset.sum_range_succ', Finset.sum_range_succ']
    rw [ite_eq_left rfl, pow_zero]
    congr 1
    rw [← Finset.sum_range_reflect (fun k => θ ^ (k + 1)) (y 0 : ℕ)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [ite_eq_right (Nat.succ_ne_zero j)]
    congr 1
    omega
  have hgeom_le : ∑ k ∈ Finset.range (returnTime S y), θ ^ k ≤ (1 - θ)⁻¹ :=
    ((summable_geometric_of_lt_one hθ.1.le hθ.2).sum_le_tsum _ fun _ _ =>
      pow_nonneg hθ.1.le _).trans_eq (tsum_geometric_of_lt_one hθ.1.le hθ.2)
  calc
    |inducedRemainder f y|
      ≤ ∑ j ∈ Finset.range (returnTime S y),
          |f ((sGapShift S)^[j] (renewalEncode S y)) - f (zeroSeq S)| := by
          rw [inducedRemainder_eq_sum]
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (returnTime S y),
          sGapHolderSeminorm S θ hθ f *
            (if j = 0 then (1 : ℝ) else θ ^ (returnTime S y - j)) :=
          Finset.sum_le_sum hstep
    _ = sGapHolderSeminorm S θ hθ f * ∑ k ∈ Finset.range (returnTime S y), θ ^ k := by
          rw [← Finset.mul_sum, hgeom_eq]
    _ ≤ sGapHolderSeminorm S θ hθ f * (1 - θ)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom_le hsemi_nn
    _ = (1 - θ)⁻¹ * sGapHolderSeminorm S θ hθ f := mul_comm _ _

private lemma renewalBlockStart_ge_returnTime_add {S : Set ℕ} (y : RenewalSpace S)
    {n : ℕ} (hn : 1 ≤ n) :
    returnTime S y + (n - 1) ≤ renewalBlockStart S y n := by
  rcases n with _ | m
  · omega
  · induction m with
    | zero =>
      rw [renewalBlockStart_succ, renewalBlockStart_zero, returnTime_def]
      omega
    | succ m ih =>
      have ih' := ih (Nat.succ_pos m)
      rw [renewalBlockStart_succ]
      omega

private lemma abs_sub_inducedRemainder_le {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {f : SGapSpace S → ℝ} (hf : IsSGapHolder S θ hθ f) (y z : RenewalSpace S) :
    |inducedRemainder f y - inducedRemainder f z| ≤
      (2 * (1 - θ)⁻¹ * sGapHolderSeminorm S θ hθ f) * thetaDist θ y z := by
  have hsemi_nn := sGapHolderSeminorm_nonneg S θ hθ f
  have hinv_nn : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hθ.2.le)
  rcases eq_or_ne y z with rfl | hne
  · rw [sub_self, abs_zero, thetaDist_self, mul_zero]
  rw [thetaDist_eq_of_ne θ hne]
  set n := PiNat.firstDiff y z
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [hn0, pow_zero, mul_one]
    calc
      |inducedRemainder f y - inducedRemainder f z|
        ≤ |inducedRemainder f y| + |inducedRemainder f z| := abs_sub _ _
      _ ≤ (1 - θ)⁻¹ * sGapHolderSeminorm S θ hθ f +
            (1 - θ)⁻¹ * sGapHolderSeminorm S θ hθ f :=
          add_le_add (abs_inducedRemainder_le hf y) (abs_inducedRemainder_le hf z)
      _ = 2 * (1 - θ)⁻¹ * sGapHolderSeminorm S θ hθ f := by ring
  · have hprefix : ∀ i < n, y i = z i := fun _ hi => PiNat.apply_eq_of_lt_firstDiff hi
    have hyz0 : y 0 = z 0 := hprefix 0 hn_pos
    have hrt : returnTime S y = returnTime S z := by
      rw [returnTime_def, returnTime_def, hyz0]
    have hdiff_eq : inducedRemainder f y - inducedRemainder f z =
        ∑ j ∈ Finset.range (returnTime S y),
          (f ((sGapShift S)^[j] (renewalEncode S y)) -
            f ((sGapShift S)^[j] (renewalEncode S z))) := by
      rw [inducedRemainder_def, inducedRemainder_def, returnSum_def, returnSum_def, ← hrt,
        sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    let L := renewalBlockStart S y n
    have hL_ge : returnTime S y + (n - 1) ≤ L := renewalBlockStart_ge_returnTime_add y hn_pos
    have hstep : ∀ j ∈ Finset.range (returnTime S y),
        |f ((sGapShift S)^[j] (renewalEncode S y)) -
            f ((sGapShift S)^[j] (renewalEncode S z))| ≤
          sGapHolderSeminorm S θ hθ f * θ ^ (returnTime S y + (n - 1) - j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      refine (abs_sub_le_sGapHolderSeminorm hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hsemi_nn)
      rw [← mem_cylinder_iff_thetaDist_le hθ, PiNat.mem_cylinder_iff]
      intro i hi
      rw [sGapShift_iterate_apply, sGapShift_iterate_apply, coe_renewalEncode, coe_renewalEncode]
      exact renewalEncodeSeq_eq_of_prefix_eq hprefix (by omega)
    have hsum_pow :
        ∑ j ∈ Finset.range (returnTime S y), θ ^ (returnTime S y + (n - 1) - j) =
          θ ^ n * ∑ k ∈ Finset.range (returnTime S y), θ ^ k := by
      rw [← Finset.sum_range_reflect (fun j => θ ^ (returnTime S y + (n - 1) - j)) (returnTime S y),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [← pow_add]
      congr 1
      omega
    have hgeom_le : ∑ k ∈ Finset.range (returnTime S y), θ ^ k ≤ (1 - θ)⁻¹ :=
      ((summable_geometric_of_lt_one hθ.1.le hθ.2).sum_le_tsum _ fun _ _ =>
        pow_nonneg hθ.1.le _).trans_eq (tsum_geometric_of_lt_one hθ.1.le hθ.2)
    calc
      |inducedRemainder f y - inducedRemainder f z|
        ≤ ∑ j ∈ Finset.range (returnTime S y),
            |f ((sGapShift S)^[j] (renewalEncode S y)) -
              f ((sGapShift S)^[j] (renewalEncode S z))| := by
            rw [hdiff_eq]
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (returnTime S y),
            sGapHolderSeminorm S θ hθ f * θ ^ (returnTime S y + (n - 1) - j) :=
            Finset.sum_le_sum hstep
      _ = sGapHolderSeminorm S θ hθ f *
            (θ ^ n * ∑ k ∈ Finset.range (returnTime S y), θ ^ k) := by
            rw [← Finset.mul_sum, hsum_pow]
      _ ≤ sGapHolderSeminorm S θ hθ f * (θ ^ n * (1 - θ)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hgeom_le (pow_nonneg hθ.1.le n)) hsemi_nn
      _ = ((1 - θ)⁻¹ * sGapHolderSeminorm S θ hθ f) * θ ^ n := by ring
      _ ≤ (2 * (1 - θ)⁻¹ * sGapHolderSeminorm S θ hθ f) * θ ^ n := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hθ.1.le n)
            nlinarith

/-- Sharp uniform norm bound $\|G_f\|_\infty \le (1 - \theta)^{-1}|f|_\theta$ (`\label{lem:Gf}`). -/
theorem inducedRemainder_sup_le {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {f : SGapSpace S → ℝ} (hf : IsSGapHolder S θ hθ f) :
    renewalSupNorm S (inducedRemainder f) ≤ (1 - θ)⁻¹ * sGapHolderSeminorm S θ hθ f := by
  rw [renewalSupNorm_def]
  refine Real.sSup_le ?_ (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hθ.2.le))
    (sGapHolderSeminorm_nonneg S θ hθ f))
  rintro _ ⟨y, _, rfl⟩
  exact abs_inducedRemainder_le hf y

/-- Sharp $\theta$-Hölder seminorm bound $|G_f|_\theta \le 2(1 - \theta)^{-1}|f|_\theta$
(`\label{lem:Gf}`). -/
theorem inducedRemainder_holder_le {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {f : SGapSpace S → ℝ} (hf : IsSGapHolder S θ hθ f) :
    renewalHolderSeminorm S θ hθ (inducedRemainder f) ≤
      (2 * (1 - θ)⁻¹) * sGapHolderSeminorm S θ hθ f := by
  rw [renewalHolderSeminorm_def]
  let _ : MetricSpace (RenewalSpace S) := renewalMetricSpace S θ hθ
  refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg zero_le_two
    (inv_nonneg.mpr (sub_nonneg.mpr hθ.2.le))) (sGapHolderSeminorm_nonneg S θ hθ f))
  rintro _ ⟨y, _, z, _, hdist, rfl⟩
  rw [Real.rpow_one, div_le_iff₀ (lt_of_le_of_ne dist_nonneg hdist.symm), renewalMetricSpace_dist]
  exact abs_sub_inducedRemainder_le hf y z

/-- For every $f \in C^\theta(X_S)$, the remainder $G_f$ belongs to $C^\theta(Y_S)$
(`\label{lem:Gf}`). -/
theorem isRenewalHolder_inducedRemainder {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {f : SGapSpace S → ℝ} (hf : IsSGapHolder S θ hθ f) :
    IsRenewalHolder S θ hθ (inducedRemainder f) := by
  let _ : MetricSpace (RenewalSpace S) := renewalMetricSpace S θ hθ
  rw [isRenewalHolder_def, Dynamics.isMetricHolder_def, Dynamics.isMetricHolderOn_def]
  refine ⟨zero_lt_one, le_rfl, ⟨(1 - θ)⁻¹ * sGapHolderSeminorm S θ hθ f, ?_⟩,
    ⟨(2 * (1 - θ)⁻¹) * sGapHolderSeminorm S θ hθ f, ?_⟩⟩
  · rintro _ ⟨y, _, rfl⟩
    exact abs_inducedRemainder_le hf y
  · rintro _ ⟨y, _, z, _, hdist, rfl⟩
    rw [Real.rpow_one, div_le_iff₀ (lt_of_le_of_ne dist_nonneg hdist.symm), renewalMetricSpace_dist]
    exact abs_sub_inducedRemainder_le hf y z

/-- Sharp $\theta$-Hölder norm bound $\|G_f\|_\theta \le 3(1 - \theta)^{-1}\|f\|_\theta$
(`\label{lem:Gf}`). -/
theorem inducedRemainder_holderNorm_le {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {f : SGapSpace S → ℝ} (hf : IsSGapHolder S θ hθ f) :
    renewalHolderNorm S θ hθ (inducedRemainder f) ≤
      (3 * (1 - θ)⁻¹) * sGapHolderNorm S θ hθ f := by
  have hinv_nn : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hθ.2.le)
  have hsup0 := sGapSupNorm_nonneg S f
  rw [renewalHolderNorm_eq, sGapHolderNorm_eq]
  have h1 := inducedRemainder_sup_le hf
  have h2 := inducedRemainder_holder_le hf
  nlinarith

/-- **Lemma 5.1 (`\label{lem:Gf}`)**: with $C_\theta = 3 / (1 - \theta) > 0$, every
$f \in C^\theta(X_S)$ satisfies $G_f \in C^\theta(Y_S)$,
$\|G_f\|_\infty \le C_\theta |f|_\theta$, $|G_f|_\theta \le C_\theta |f|_\theta$, and
$\|G_f\|_\theta \le C_\theta \|f\|_\theta$. -/
theorem inducedRemainder_bounds {S : Set ℕ} {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    let Cθ : ℝ := 3 / (1 - θ)
    0 < Cθ ∧
      ∀ {f : SGapSpace S → ℝ}, IsSGapHolder S θ hθ f →
        IsRenewalHolder S θ hθ (inducedRemainder f) ∧
        renewalSupNorm S (inducedRemainder f) ≤ Cθ * sGapHolderSeminorm S θ hθ f ∧
        renewalHolderSeminorm S θ hθ (inducedRemainder f) ≤ Cθ * sGapHolderSeminorm S θ hθ f ∧
        renewalHolderNorm S θ hθ (inducedRemainder f) ≤ Cθ * sGapHolderNorm S θ hθ f := by
  intro Cθ
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hCθ_pos : 0 < Cθ := div_pos zero_lt_three h1θ
  refine ⟨hCθ_pos, fun {f} hf => ⟨isRenewalHolder_inducedRemainder hf, ?_, ?_, ?_⟩⟩
  · have hsemi_nn := sGapHolderSeminorm_nonneg S θ hθ f
    have hinv_nn : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr h1θ.le
    have h1 := inducedRemainder_sup_le hf
    have hC : Cθ = 3 * (1 - θ)⁻¹ := div_eq_mul_inv 3 (1 - θ)
    rw [hC]
    nlinarith
  · have hsemi_nn := sGapHolderSeminorm_nonneg S θ hθ f
    have hinv_nn : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr h1θ.le
    have h2 := inducedRemainder_holder_le hf
    have hC : Cθ = 3 * (1 - θ)⁻¹ := div_eq_mul_inv 3 (1 - θ)
    rw [hC]
    nlinarith
  · have h3 := inducedRemainder_holderNorm_le hf
    have hC : Cθ = 3 * (1 - θ)⁻¹ := div_eq_mul_inv 3 (1 - θ)
    rwa [hC]

/-! ### Inducing ratio formulas (`\eqref{eq:f-ratio}`, `\eqref{eq:f-ratio-equilibrium}`) -/

private lemma integrable_inducedRemainder {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {f : SGapSpace S → ℝ} (hf : IsSGapHolder S θ hθ f)
    (ν : Measure (RenewalSpace S)) [IsProbabilityMeasure ν] :
    Integrable (inducedRemainder f) ν := by
  let _ : MetricSpace (RenewalSpace S) := renewalMetricSpace S θ hθ
  have hG : Dynamics.IsMetricHolderOn 1 Set.univ (inducedRemainder f) := by
    have h := isRenewalHolder_inducedRemainder hf
    rwa [isRenewalHolder_def, Dynamics.isMetricHolder_def] at h
  have hcont : Continuous (inducedRemainder f) := continuousOn_univ.mp hG.continuousOn
  exact Integrable.of_bound hcont.measurable.aestronglyMeasurable
    ((1 - θ)⁻¹ * sGapHolderSeminorm S θ hθ f)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_inducedRemainder_le hf y)

lemma abs_integral_inducedRemainder_le {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {f : SGapSpace S → ℝ} (hf : IsSGapHolder S θ hθ f)
    (ν : Measure (RenewalSpace S)) [IsProbabilityMeasure ν] :
    |∫ y, inducedRemainder f y ∂ν| ≤ renewalSupNorm S (inducedRemainder f) := by
  have hint := integrable_inducedRemainder hf ν
  let _ : MetricSpace (RenewalSpace S) := renewalMetricSpace S θ hθ
  have hG := isRenewalHolder_inducedRemainder hf
  rw [isRenewalHolder_def, Dynamics.isMetricHolder_def] at hG
  have h1 : ‖∫ y, inducedRemainder f y ∂ν‖ ≤ ∫ y, ‖inducedRemainder f y‖ ∂ν :=
    norm_integral_le_integral_norm _
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have h2 : ∫ y, ‖inducedRemainder f y‖ ∂ν ≤
      ∫ _ : RenewalSpace S, renewalSupNorm S (inducedRemainder f) ∂ν :=
    integral_mono hint.norm (integrable_const _) fun y => by
      rw [Real.norm_eq_abs, renewalSupNorm_def]
      exact Dynamics.abs_apply_le_metricSupNormOn hG.2.2.1 (Set.mem_univ y)
  simpa using h2

private lemma integral_towerLift_eq_zeroSeq_add_inducedRemainder {S : Set ℕ} {θ : ℝ}
    {hθ : θ ∈ Set.Ioo (0 : ℝ) 1} {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    {f : SGapSpace S → ℝ} (hf : IsSGapHolder S θ hθ f) :
    ∫ x, f x ∂(towerLift ν) =
      f (zeroSeq S) + (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ * ∫ y, inducedRemainder f y ∂ν := by
  have hm_pos : 0 < ∫ y, (returnTime S y : ℝ) ∂ν :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm)
  have hG_int : Integrable (inducedRemainder f) ν := integrable_inducedRemainder hf ν
  have hF_eq : returnSum f =
      fun y => inducedRemainder f y + f (zeroSeq S) * (returnTime S y : ℝ) := by
    ext y; rw [inducedRemainder_def, sub_add_cancel]
  rw [integral_towerLift hm hf.continuous.measurable (abs_le_sGapSupNorm hf), hF_eq,
    integral_add hG_int (hm.const_mul (f (zeroSeq S))), integral_const_mul]
  field_simp [hm_pos.ne']
  ring

/-- Inducing ratio formula `\eqref{eq:f-ratio}`: for $\mu \in \mathcal{M}_\sigma(X_S)$ with
$\mu(\{0^\infty\}) = 0$ and induced measure $\nu$,
$\int f\,d\mu = f(0^\infty) + \frac{1}{m}\int G_f\,d\nu$. -/
theorem integral_eq_zeroSeq_add_inducedRemainder {S : Set ℕ} (hS : S.Nonempty)
    {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hzero : μ {zeroSeq S} = 0)
    {f : SGapSpace S → ℝ} (hf : IsSGapHolder S θ hθ f) :
    let ν := inducedMeasure hS μ
    ∫ x, f x ∂μ =
      f (zeroSeq S) + (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ * ∫ y, inducedRemainder f y ∂ν := by
  intro ν
  have : IsProbabilityMeasure ν := isProbabilityMeasure_inducedMeasure hS hμ hzero
  have ⟨hm_int, _⟩ := integrable_returnTime_inducedMeasure hS hμ hzero
  calc
    ∫ x, f x ∂μ = ∫ x, f x ∂(towerLift ν) := by rw [towerLift_inducedMeasure hS hμ hzero]
    _ = f (zeroSeq S) + (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ * ∫ y, inducedRemainder f y ∂ν :=
          integral_towerLift_eq_zeroSeq_add_inducedRemainder hm_int hf

/-- Equilibrium inducing ratio formula `\eqref{eq:f-ratio-equilibrium}`:
$\int f\,d\mu_\phi = f(0^\infty) + \frac{1}{\bar\tau_\phi}\int G_f\,d\nu_\phi$. -/
theorem integral_equilibrium_eq_zeroSeq_add_inducedRemainder {S : Set ℕ}
    {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1} {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P)
    {f : SGapSpace S → ℝ} (hf : IsSGapHolder S θ hθ f) :
    ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP) =
      f (zeroSeq S) +
        (meanReturnTime ψ P hP)⁻¹ *
          ∫ y, inducedRemainder f y ∂(renewalBernoulliMeasure ψ P hP) := by
  rw [equilibriumLiftMeasure_def, meanReturnTime_def]
  exact integral_towerLift_eq_zeroSeq_add_inducedRemainder
    (integrable_returnTime_renewalBernoulliMeasure hϕ hψ hP hsep) hf

/-! ### Defect identity (`\label{lem:defect-identity}`) and defect nonnegativity -/

lemma integrable_psi_of_integrable_returnTime {S : Set ℕ} {θ : ℝ}
    {hθ : θ ∈ Set.Ioo (0 : ℝ) 1} {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    Integrable (fun y => ψ (y 0)) ν := by
  have hG_int : Integrable (inducedRemainder ϕ) ν := integrable_inducedRemainder hϕ ν
  have heq : (fun y : RenewalSpace S => ψ (y 0)) =
      fun y => inducedRemainder ϕ y + ϕ (zeroSeq S) * (returnTime S y : ℝ) := by
    ext y
    rw [← hψ y, inducedPotential_def, inducedRemainder_def, sub_add_cancel]
  rw [heq]
  exact hG_int.add (hm.const_mul (ϕ (zeroSeq S)))

/-- **Pressure-gap estimate on the induced renewal shift (`\label{thm:induced-gap}`)**:
for every $H \in C^\theta(Y_S)$ and every $\nu \in \mathcal{M}_\sigma(Y_S)$ with
$\int \tau\,d\nu < \infty$,
$$\left|\int H\,d\nu - \int H\,d\nu_\phi\right|
  \le \frac{|H|_\theta}{\sqrt{2}(1 - \theta)} \sqrt{\Delta_Y(\nu)}.$$ -/
theorem induced_pressure_gap {S : Set ℕ} (hS : S.Nonempty)
    {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    {H : RenewalSpace S → ℝ} (hH : IsRenewalHolder S θ hθ H)
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (renewalShift S) ν ν)
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    |∫ y, H y ∂ν - ∫ y, H y ∂(renewalBernoulliMeasure ψ P hP)| ≤
      (renewalHolderSeminorm S θ hθ H / (Real.sqrt 2 * (1 - θ))) *
        Real.sqrt (inducedDefect P ψ ν) := by
  have hψ_int : Integrable (fun y => ψ (y 0)) ν :=
    integrable_psi_of_integrable_returnTime hϕ hψ hm
  have hp_val : ∀ n : ↥S, (renewalPMF ψ P hP n).toReal =
      Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)) := fun n => by
    rw [renewalPMF_toReal, renewalWeight_def]
  rw [renewalBernoulliMeasure_def]
  exact induced_pressure_gap_of_integrable hS hθ hp_val hH hν hm hψ_int

/-- **Defect identity (`\label{lem:defect-identity}`)**: for $\mu \in \mathcal{M}_\sigma(X_S)$ with
$\mu(\{0^\infty\}) = 0$ and induced measure $\nu$,
$\Delta_Y(\nu) = \bigl(\int \tau\,d\nu\bigr)\Delta_\phi(\mu)$. -/
theorem inducedDefect_eq_mul_freeEnergyDefect {S : Set ℕ} (hS : S.Nonempty)
    {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1} (P : ℝ)
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hzero : μ {zeroSeq S} = 0) :
    let ν := inducedMeasure hS μ
    inducedDefect P ψ ν = (∫ y, (returnTime S y : ℝ) ∂ν) * freeEnergyDefect P ϕ μ := by
  intro ν
  have ⟨_, hprob, _, hm_int, _, habr, hint⟩ := kac_abramov_forward hS hμ hzero
  have : IsProbabilityMeasure ν := hprob
  have hm_pos : 0 < ∫ y, (returnTime S y : ℝ) ∂ν :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm_int)
  have hϕ_int : ∫ x, ϕ x ∂μ = (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ * ∫ y, ψ (y 0) ∂ν := by
    rw [hint ϕ (sGapSupNorm S ϕ) hϕ.continuous.measurable (abs_le_sGapSupNorm hϕ)]
    congr 2
    ext y
    rw [← inducedPotential_def, hψ y]
  dsimp only [ν] at hm_pos ⊢
  rw [inducedDefect_def, freeEnergyDefect_def, habr, hϕ_int]
  dsimp only [ν]
  have hm_ne : (∫ y, (returnTime S y : ℝ) ∂(inducedMeasure hS μ)) ≠ 0 := hm_pos.ne'
  field_simp [hm_ne]

lemma freeEnergyDefect_nonneg_of_no_atom {S : Set ℕ} (hS : S.Nonempty)
    {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hzero : μ {zeroSeq S} = 0) :
    0 ≤ freeEnergyDefect P ϕ μ := by
  let ν := inducedMeasure hS μ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_inducedMeasure hS hμ hzero
  have hmp_ν : MeasurePreserving (renewalShift S) ν ν :=
    measurePreserving_renewalShift_inducedMeasure hS hμ hzero
  have ⟨hm_int, _⟩ := integrable_returnTime_inducedMeasure hS hμ hzero
  have hψ_int : Integrable (fun y => ψ (y 0)) ν :=
    integrable_psi_of_integrable_returnTime hϕ hψ hm_int
  have hp_val : ∀ n : ↥S, (renewalPMF ψ P hP n).toReal =
      Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)) := fun n => by
    rw [renewalPMF_toReal, renewalWeight_def]
  have hdef_nn := inducedDefect_nonneg hS hp_val hmp_ν hm_int hψ_int
  rw [inducedDefect_eq_mul_freeEnergyDefect hS P hϕ hψ hμ hzero] at hdef_nn
  have hm_pos : 0 < ∫ y, (returnTime S y : ℝ) ∂ν :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm_int)
  exact nonneg_of_mul_nonneg_right hdef_nn hm_pos

lemma eq_dirac_zeroSeq_of_nonAtomWeight_le_zero {S : Set ℕ}
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hβ : nonAtomWeight μ ≤ 0) :
    μ = Measure.dirac (zeroSeq S) := by
  have ha1 : atomWeight μ = 1 :=
    le_antisymm (atomWeight_le_one μ) (by rw [nonAtomWeight_def] at hβ; linarith)
  have hcompl_real : μ.real ({zeroSeq S}ᶜ) = 0 := by
    rw [← nonAtomWeight_eq_measureReal_compl, nonAtomWeight_def, ha1, sub_self]
  have hcompl : μ ({zeroSeq S}ᶜ) = 0 := by
    have h := ofReal_measureReal (measure_ne_top μ ({zeroSeq S}ᶜ))
    rw [hcompl_real, ENNReal.ofReal_zero] at h
    exact h.symm
  have hsing : μ {zeroSeq S} = 1 := by
    have h := ofReal_measureReal (measure_ne_top μ {zeroSeq S})
    rw [← atomWeight_def, ha1, ENNReal.ofReal_one] at h
    exact h.symm
  ext A hA
  have hunion : (A ∩ {zeroSeq S}) ∪ (A \ {zeroSeq S}) = A :=
    Set.inter_union_sdiff A {zeroSeq S}
  have hdisj : Disjoint (A ∩ {zeroSeq S}) (A \ {zeroSeq S}) :=
    Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right
  have hdiff0 : μ (A \ {zeroSeq S}) = 0 :=
    measure_mono_null (fun _ hx => hx.2) hcompl
  rw [Measure.dirac_apply' _ hA]
  nth_rw 1 [← hunion]
  rw [measure_union hdisj (hA.diff (measurableSet_singleton _)), hdiff0, add_zero]
  by_cases hz : zeroSeq S ∈ A
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hz), hsing,
      Set.indicator_of_mem hz, Pi.one_apply]
  · have hempty : A ∩ {zeroSeq S} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxA, hxz⟩ =>
        hz ((Set.mem_singleton_iff.mp hxz) ▸ hxA)
    rw [hempty, measure_empty, Set.indicator_of_notMem hz]

lemma freeEnergyDefect_nonneg_aux {S : Set ℕ} (hS : S.Nonempty)
    {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) :
    0 ≤ freeEnergyDefect P ϕ μ := by
  by_cases hβ : 0 < nonAtomWeight μ
  · obtain ⟨hprob_t, hmp_t, hzero_t, _⟩ := splitOffZeroSeq_props hμ hβ
    have : IsProbabilityMeasure (splitOffZeroSeq μ) := hprob_t
    have hnn_t := freeEnergyDefect_nonneg_of_no_atom hS hϕ hψ hP hmp_t hzero_t
    rw [defect_splitting P hϕ.continuous hμ hβ]
    exact add_nonneg (mul_nonneg (atomWeight_nonneg μ) (sub_nonneg.mpr hsep.le))
      (mul_nonneg hβ.le hnn_t)
  · have hμ_eq := eq_dirac_zeroSeq_of_nonAtomWeight_le_zero (le_of_not_gt hβ)
    rw [hμ_eq, freeEnergyDefect_def, kolmogorovSinaiEntropy_dirac, ENNReal.toReal_zero, zero_add,
      integral_dirac' ϕ (zeroSeq S) hϕ.continuous.measurable.stronglyMeasurable]
    linarith

/-! ### Original-system potential control (`\label{lem:phi-control}`) -/

/-- **Potential control (`\label{lem:phi-control}`)**: for every $\sigma$-invariant probability
measure $\mu$ on $X_S$ and every $\phi \in C^\theta(X_S)$,
$\int \phi\,d\mu \le \phi(0^\infty) + \frac{|\phi|_\theta}{1-\theta}\mu([1])$. -/
theorem integral_potential_le_zeroSeq_add {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} (hϕ : IsSGapHolder S θ hθ ϕ)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) :
    ∫ x, ϕ x ∂μ ≤
      ϕ (zeroSeq S) + (sGapHolderSeminorm S θ hθ ϕ / (1 - θ)) * μ.real (cylinderOne S) := by
  have hsemi_nn := sGapHolderSeminorm_nonneg S θ hθ ϕ
  have hϕ_int : Integrable ϕ μ :=
    Integrable.of_bound hϕ.continuous.measurable.aestronglyMeasurable (sGapSupNorm S ϕ)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_le_sGapSupNorm hϕ x)
  let E := cylinderOne S
  have hE_meas : MeasurableSet E := measurableSet_cylinderOne S
  let g : ℕ → SGapSpace S → ℝ := fun k =>
    ((sGapShift S)^[k] ⁻¹' E).indicator (fun _ => sGapHolderSeminorm S θ hθ ϕ * θ ^ k)
  have hg_int : ∀ k : ℕ, Integrable (g k) μ := fun k =>
    (integrable_const _).indicator ((measurable_sGapShift S).iterate k hE_meas)
  have hg_integral : ∀ k : ℕ,
      ∫ x, g k x ∂μ = sGapHolderSeminorm S θ hθ ϕ * θ ^ k * μ.real E := by
    intro k
    have hpre_meas : MeasurableSet ((sGapShift S)^[k] ⁻¹' E) :=
      (measurable_sGapShift S).iterate k hE_meas
    rw [integral_indicator hpre_meas, integral_const, smul_eq_mul, Measure.real,
      Measure.restrict_apply_univ,
      (hμ.iterate k).measure_preimage hE_meas.nullMeasurableSet, ← Measure.real,
      mul_comm (μ.real E), mul_assoc]
  have hpt : ∀ (N : ℕ) (x : SGapSpace S),
      ϕ x - ϕ (zeroSeq S) ≤
        (∑ k ∈ Finset.range N, g k x) + sGapHolderSeminorm S θ hθ ϕ * θ ^ N := by
    intro N x
    have hsum_nn : ∀ s : Finset ℕ, 0 ≤ ∑ k ∈ s, g k x := fun s =>
      Finset.sum_nonneg fun k _ => indicator_nonneg
        (fun _ _ => mul_nonneg hsemi_nn (pow_nonneg hθ.1.le k)) x
    rcases eq_or_ne x (zeroSeq S) with rfl | hne
    · rw [sub_self]
      exact add_nonneg (hsum_nn _) (mul_nonneg hsemi_nn (pow_nonneg hθ.1.le N))
    · have hne_val : (x : ℕ → Bool) ≠ (zeroSeq S : ℕ → Bool) := fun h => hne (Subtype.ext h)
      let m := PiNat.firstDiff (x : ℕ → Bool) (zeroSeq S : ℕ → Bool)
      have hosc : ϕ x - ϕ (zeroSeq S) ≤ sGapHolderSeminorm S θ hθ ϕ * θ ^ m := by
        refine (le_abs_self _).trans ((abs_sub_le_sGapHolderSeminorm hϕ x (zeroSeq S)).trans ?_)
        rw [thetaDist_eq_of_ne θ hne_val]
      by_cases hmN : m < N
      · have htrue : (x : ℕ → Bool) m = true := by
          have hne_m := PiNat.apply_firstDiff_ne hne_val
          rw [coe_zeroSeq] at hne_m
          exact Bool.eq_true_of_not_eq_false hne_m
        have hmem_m : x ∈ (sGapShift S)^[m] ⁻¹' E := by
          rw [mem_preimage, mem_cylinderOne_iff, sGapShift_iterate_apply, zero_add]
          exact htrue
        have hsingle : sGapHolderSeminorm S θ hθ ϕ * θ ^ m ≤ ∑ k ∈ Finset.range N, g k x := by
          have hgm : g m x = sGapHolderSeminorm S θ hθ ϕ * θ ^ m := indicator_of_mem hmem_m _
          rw [← hgm]
          exact Finset.single_le_sum (f := fun k => g k x)
            (fun k _ => indicator_nonneg (fun _ _ => mul_nonneg hsemi_nn (pow_nonneg hθ.1.le k)) x)
            (Finset.mem_range.mpr hmN)
        linarith [mul_nonneg hsemi_nn (pow_nonneg hθ.1.le N)]
      · have hNm : N ≤ m := le_of_not_gt hmN
        have hpow : θ ^ m ≤ θ ^ N := pow_le_pow_of_le_one hθ.1.le hθ.2.le hNm
        have hle1 : sGapHolderSeminorm S θ hθ ϕ * θ ^ m ≤
            sGapHolderSeminorm S θ hθ ϕ * θ ^ N := mul_le_mul_of_nonneg_left hpow hsemi_nn
        linarith [hsum_nn (Finset.range N)]
  have hN_bound : ∀ N : ℕ,
      ∫ x, ϕ x ∂μ - ϕ (zeroSeq S) ≤
        (sGapHolderSeminorm S θ hθ ϕ / (1 - θ)) * μ.real E +
          sGapHolderSeminorm S θ hθ ϕ * θ ^ N := by
    intro N
    have hsub_int : ∫ x, (ϕ x - ϕ (zeroSeq S)) ∂μ = ∫ x, ϕ x ∂μ - ϕ (zeroSeq S) := by
      rw [integral_sub hϕ_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    have hfin_int : ∀ s : Finset ℕ,
        Integrable (fun x => ∑ k ∈ s, g k x) μ ∧
          ∫ x, (∑ k ∈ s, g k x) ∂μ = ∑ k ∈ s, ∫ x, g k x ∂μ := fun s => by
      classical
      induction s using Finset.induction with
      | empty => exact ⟨integrable_zero _ _ _, by simp⟩
      | @insert k s hks ih =>
        have hadd : Integrable (fun x => g k x + ∑ j ∈ s, g j x) μ :=
          Integrable.add (hg_int k) ih.1
        have hcongr_eq : (fun x => ∑ j ∈ insert k s, g j x) =
            fun x => g k x + ∑ j ∈ s, g j x := by
          ext x; exact Finset.sum_insert hks
        refine ⟨hcongr_eq ▸ hadd, ?_⟩
        rw [hcongr_eq, integral_add (hg_int k) ih.1, ih.2, Finset.sum_insert hks]
    have hrhs_int : Integrable
        (fun x => (∑ k ∈ Finset.range N, g k x) + sGapHolderSeminorm S θ hθ ϕ * θ ^ N) μ :=
      (hfin_int (Finset.range N)).1.add (integrable_const _)
    have hmono := integral_mono (hϕ_int.sub (integrable_const (ϕ (zeroSeq S)))) hrhs_int (hpt N)
    change ∫ x, (ϕ x - ϕ (zeroSeq S)) ∂μ ≤ _ at hmono
    rw [hsub_int, integral_add (hfin_int (Finset.range N)).1 (integrable_const _),
      (hfin_int (Finset.range N)).2, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hmono
    have hsum_eq : ∑ k ∈ Finset.range N, ∫ x, g k x ∂μ =
        sGapHolderSeminorm S θ hθ ϕ * (∑ k ∈ Finset.range N, θ ^ k) * μ.real E := by
      simp_rw [hg_integral]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hgeom_le : ∑ k ∈ Finset.range N, θ ^ k ≤ (1 - θ)⁻¹ :=
      ((summable_geometric_of_lt_one hθ.1.le hθ.2).sum_le_tsum _ fun _ _ =>
        pow_nonneg hθ.1.le _).trans_eq (tsum_geometric_of_lt_one hθ.1.le hθ.2)
    have hsum_le : ∑ k ∈ Finset.range N, ∫ x, g k x ∂μ ≤
        (sGapHolderSeminorm S θ hθ ϕ / (1 - θ)) * μ.real E := by
      rw [hsum_eq, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom_le hsemi_nn)
        measureReal_nonneg
    linarith
  have htend : Tendsto (fun N : ℕ =>
      (sGapHolderSeminorm S θ hθ ϕ / (1 - θ)) * μ.real E +
        sGapHolderSeminorm S θ hθ ϕ * θ ^ N)
      atTop (𝓝 ((sGapHolderSeminorm S θ hθ ϕ / (1 - θ)) * μ.real E)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).const_mul
        (sGapHolderSeminorm S θ hθ ϕ))
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hN_bound)
  linarith

/-! ### Controlling the return-time average (`\label{lem:roof-control}`) -/

private lemma exp_le_one_add_add_sq_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 * Real.exp |u| := by
  have hc : ‖(u : ℂ)‖ = |u| := Complex.norm_real u
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    hc] at h
  have hreal : ‖Complex.exp (u : ℂ) - (1 + (u : ℂ))‖ = |Real.exp u - (1 + u)| := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hreal, sq_abs] at h
  linarith [(abs_le.mp h).2]

private lemma sq_le_two_mul_exp_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    z ^ 2 ≤ 2 * Real.exp z := by
  have h := Real.sum_le_exp_of_nonneg hz 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    at h
  norm_num [Nat.factorial] at h
  linarith

private lemma ksEntropy_sGapShift_le_bin {S : Set ℕ} {μ : Measure (SGapSpace S)}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving (sGapShift S) μ μ) :
    (kolmogorovSinaiEntropy (sGapShift S) μ).toReal ≤
      Real.negMulLog (μ.real (cylinderOne S)) + Real.negMulLog (1 - μ.real (cylinderOne S)) := by
  have hks := hμ.kolmogorovSinaiEntropy_eq_of_generateFrom_eq (generateFrom_sGapCoordPart_eq S)
  have hdyn_nn : 0 ≤ dynamicalPartitionEntropy (sGapShift S) μ (sGapCoordPart S) :=
    dynamicalPartitionEntropy_nonneg (sGapShift S) (sGapCoordPart S)
  have hks_real : (kolmogorovSinaiEntropy (sGapShift S) μ).toReal =
      dynamicalPartitionEntropy (sGapShift S) μ (sGapCoordPart S) := by
    rw [hks, ENNReal.toReal_ofReal hdyn_nn]
  have hle_part : dynamicalPartitionEntropy (sGapShift S) μ (sGapCoordPart S) ≤
      partitionEntropy μ (sGapCoordPart S) :=
    hμ.dynamicalPartitionEntropy_le_partitionEntropy (fun _ => measurableSet_of_mem_sGapCoordPart S)
  have hpart_le : partitionEntropy μ (sGapCoordPart S) ≤
      Real.negMulLog (μ.real (cylinderOne S)) + Real.negMulLog (1 - μ.real (cylinderOne S)) := by
    rw [partitionEntropy_def]
    have hparts : (sGapCoordPart S).parts =
        (({cylinderOne S, (cylinderOne S)ᶜ} : Finset (Set (SGapSpace S))).erase ⊥) :=
      Finpartition.parts_bipartition (cylinderOne S)
    rw [hparts]
    have hcompl_real : μ.real (cylinderOne S)ᶜ = 1 - μ.real (cylinderOne S) := by
      have h := probReal_add_probReal_compl (μ := μ) (measurableSet_cylinderOne S)
      linarith
    have hsub : (({cylinderOne S, (cylinderOne S)ᶜ} : Finset (Set (SGapSpace S))).erase ⊥) ⊆
        {cylinderOne S, (cylinderOne S)ᶜ} := Finset.erase_subset _ _
    have hle_pair :
        ∑ A ∈ ({cylinderOne S, (cylinderOne S)ᶜ} : Finset (Set (SGapSpace S))).erase ⊥,
          Real.negMulLog (μ.real A) ≤
        ∑ A ∈ ({cylinderOne S, (cylinderOne S)ᶜ} : Finset (Set (SGapSpace S))),
          Real.negMulLog (μ.real A) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun A _ _ =>
        Real.negMulLog_nonneg measureReal_nonneg
          ((measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ)
    refine hle_pair.trans ?_
    by_cases hEq : cylinderOne S = (cylinderOne S)ᶜ
    · exfalso
      have h0 : zeroSeq S ∈ (cylinderOne S)ᶜ := by
        rw [mem_compl_iff, mem_cylinderOne_iff, coe_zeroSeq]
        decide
      rw [← hEq, mem_cylinderOne_iff, coe_zeroSeq] at h0
      cases h0
    · rw [Finset.sum_pair hEq, hcompl_real]
  linarith

private lemma exists_cylinderOne_lower_bound {S : Set ℕ} {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} (hϕ : IsSGapHolder S θ hθ ϕ) (hsep : ϕ (zeroSeq S) < P) :
    let γ : ℝ := P - ϕ (zeroSeq S)
    ∃ p_star : ℝ, 0 < p_star ∧
      ∀ {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ],
        MeasurePreserving (sGapShift S) μ μ →
        freeEnergyDefect P ϕ μ ≤ γ / 2 →
        p_star ≤ μ.real (cylinderOne S) := by
  intro γ
  have hγ_pos : 0 < γ := sub_pos.mpr hsep
  let Bϕ : ℝ := sGapHolderSeminorm S θ hθ ϕ / (1 - θ)
  let F : ℝ → ℝ := fun u => Real.negMulLog u + Real.negMulLog (1 - u) + Bϕ * u
  have hF_cont : Continuous F := by
    refine (Real.continuous_negMulLog.add ?_).add (continuous_const.mul continuous_id)
    exact Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [Real.negMulLog_zero, sub_zero, Real.negMulLog_one, mul_zero, add_zero, add_zero]
  obtain ⟨p_star, hp_pos, hp_ball⟩ := Metric.continuousAt_iff.mp hF_cont.continuousAt
    (γ / 2) (half_pos hγ_pos)
  refine ⟨p_star, hp_pos, fun {μ} _ hμ hdef => ?_⟩
  by_contra hlt
  push Not at hlt
  have hp_nn : 0 ≤ μ.real (cylinderOne S) := measureReal_nonneg
  have hdist : dist (μ.real (cylinderOne S)) 0 < p_star := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hp_nn]
  have hF_lt : F (μ.real (cylinderOne S)) < γ / 2 := by
    have hd := hp_ball hdist
    rw [hF0, Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hks_le := ksEntropy_sGapShift_le_bin hμ
  have hϕ_le := integral_potential_le_zeroSeq_add hϕ hμ
  have hfe_le : (kolmogorovSinaiEntropy (sGapShift S) μ).toReal + ∫ x, ϕ x ∂μ ≤
      ϕ (zeroSeq S) + F (μ.real (cylinderOne S)) := by
    dsimp only [F, Bϕ]
    linarith
  rw [freeEnergyDefect_def] at hdef
  have hγ_eq : P - ϕ (zeroSeq S) = γ := rfl
  linarith

private lemma klDiv_marginal_le_inducedDefect {S : Set ℕ} [Nonempty ↥S]
    {P : ℝ} {ψ : ↥S → ℝ}
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (renewalShift S) ν ν)
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    (hψ : Integrable (fun y => ψ (y 0)) ν) :
    let q : PMF ↥S := (ν.map (· 0)).toPMF
    let p : PMF ↥S := renewalPMF ψ P hP
    klDiv q.toMeasure p.toMeasure ≠ ⊤ ∧
      (klDiv q.toMeasure p.toMeasure).toReal ≤ inducedDefect P ψ ν := by
  intro q p
  have hp_val : ∀ n : ↥S, (p n).toReal = Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)) := fun n => by
    rw [renewalPMF_toReal, renewalWeight_def]
  have hlog : ∀ n : ↥S,
      0 ≤ P * ((n : ℕ) + 1 : ℝ) - ψ n ∧
        (-ENNReal.log (p n)).toENNReal = ENNReal.ofReal (P * ((n : ℕ) + 1 : ℝ) - ψ n) := by
    intro n
    have hne : p n ≠ 0 := (renewalPMF_pos ψ P hP n).ne'
    have hle1 : (p n).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one n)
    have hnn : 0 ≤ P * ((n : ℕ) + 1 : ℝ) - ψ n := by
      rw [hp_val n, Real.exp_le_one_iff] at hle1; linarith
    refine ⟨hnn, ?_⟩
    rw [ENNReal.log_pos_real hne (p.apply_ne_top n), hp_val n, Real.log_exp, ← EReal.coe_neg,
      EReal.real_coe_toENNReal]
    congr 1; ring
  let g : ↥S → ℝ := fun n => P * ((n : ℕ) + 1 : ℝ) - ψ n
  have hg_nn : ∀ n : ↥S, 0 ≤ g n := fun n => (hlog n).1
  have hcomp_eq : (fun y : RenewalSpace S => g (y 0)) =
      fun y => P * (returnTime S y : ℝ) - ψ (y 0) := by
    ext y; dsimp only [g]; rw [returnTime_def]; push_cast; rfl
  have hint_g : Integrable (fun y : RenewalSpace S => g (y 0)) ν :=
    hcomp_eq ▸ (hm.const_mul P).sub hψ
  have hint_val : ∫ y, g (y 0) ∂ν = P * (∫ y, (returnTime S y : ℝ) ∂ν) - ∫ y, ψ (y 0) ∂ν := by
    rw [hcomp_eq, integral_sub (hm.const_mul P) hψ, integral_const_mul]
  have hval_nn : 0 ≤ P * (∫ y, (returnTime S y : ℝ) ∂ν) - ∫ y, ψ (y 0) ∂ν :=
    hint_val ▸ integral_nonneg fun y => hg_nn (y 0)
  have hce : pmfCrossEntropy q p =
      ENNReal.ofReal (P * (∫ y, (returnTime S y : ℝ) ∂ν) - ∫ y, ψ (y 0) ∂ν) := by
    rw [pmfCrossEntropy_def]
    calc
      ∑' n : ↥S, q n * (-ENNReal.log (p n)).toENNReal
        = ∑' n : ↥S, ENNReal.ofReal (g n) * (ν.map (· 0)) {n} :=
            tsum_congr fun n => by
              rw [Measure.toPMF_apply, (hlog n).2, mul_comm]
      _ = ∫⁻ n : ↥S, ENNReal.ofReal (g n) ∂(ν.map (· 0)) := (lintegral_countable' _).symm
      _ = ∫⁻ y : RenewalSpace S, ENNReal.ofReal (g (y 0)) ∂ν :=
            lintegral_map Measurable.of_discrete (measurable_pi_apply 0)
      _ = ENNReal.ofReal (∫ y, g (y 0) ∂ν) :=
            (ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ fun y => hg_nn (y 0))).symm
      _ = ENNReal.ofReal (P * (∫ y, (returnTime S y : ℝ) ∂ν) - ∫ y, ψ (y 0) ∂ν) := by
            rw [hint_val]
  have hsh : shannonEntropy (ν.map (· 0)) = pmfShannonEntropy q := by
    rw [← shannonEntropy_toMeasure, Measure.toPMF_toMeasure]
  have hks_le : kolmogorovSinaiEntropy (renewalShift S) ν ≤ pmfShannonEntropy q :=
    (kolmogorovSinaiEntropy_shift_le_shannonEntropy ν hν).trans_eq hsh
  have hdecomp := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv q p
  have hsum_le : kolmogorovSinaiEntropy (renewalShift S) ν + klDiv q.toMeasure p.toMeasure ≤
      ENNReal.ofReal (P * (∫ y, (returnTime S y : ℝ) ∂ν) - ∫ y, ψ (y 0) ∂ν) :=
    (add_le_add_left hks_le _).trans_eq (hdecomp.symm.trans hce)
  have hkl_ne_top : klDiv q.toMeasure p.toMeasure ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hsum_le)
  have hks_ne_top : kolmogorovSinaiEntropy (renewalShift S) ν ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hsum_le)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le
  rw [ENNReal.toReal_add hks_ne_top hkl_ne_top, ENNReal.toReal_ofReal hval_nn] at htoReal
  refine ⟨hkl_ne_top, ?_⟩
  rw [inducedDefect_def]
  linarith

private lemma integrable_of_summable_pmf {A : Type*} [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [Countable A] (p : PMF A) {g : A → ℝ}
    (hg0 : ∀ a, 0 ≤ g a) (hsum : Summable (fun a : A => (p a).toReal * g a)) :
    Integrable g p.toMeasure := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have heq : (∑' a : A, ‖g a‖ₑ * p.toMeasure {a}) =
      ∑' a : A, ENNReal.ofReal ((p a).toReal * g a) := by
    refine tsum_congr fun a => ?_
    rw [p.toMeasure_apply_singleton a (measurableSet_singleton a), Real.eNorm_eq_ofReal (hg0 a),
      mul_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (p.apply_ne_top a)]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
    (fun a => mul_nonneg ENNReal.toReal_nonneg (hg0 a)) hsum]
  exact ENNReal.ofReal_lt_top

private lemma mgf_quadratic_bound_aux {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [Countable A] (p : PMF A) (τ : A → ℝ) (τbar η : ℝ)
    (hτ_pos : ∀ a, 0 ≤ τ a)
    (hη_pos : 0 < η)
    (hp_sum : HasSum (fun a : A => (p a).toReal) 1)
    (hτ_sum : HasSum (fun a : A => (p a).toReal * τ a) τbar)
    (hexp_sum : Summable (fun a : A => (p a).toReal * Real.exp (η * τ a))) :
    let t₀ : ℝ := η / 2
    ∃ K : ℝ, 0 < K ∧
      ∀ t : ℝ, |t| ≤ t₀ →
        Integrable (fun a : A => Real.exp (t * (τ a - τbar))) p.toMeasure ∧
        Real.log (∫ a, Real.exp (t * (τ a - τbar)) ∂p.toMeasure) ≤ K * t ^ 2 := by
  intro t₀
  have ht₀_pos : 0 < t₀ := half_pos hη_pos
  have hτbar_nn : 0 ≤ τbar :=
    hτ_sum.nonneg fun a => mul_nonneg ENNReal.toReal_nonneg (hτ_pos a)
  let C₁ : ℝ := Real.exp (t₀ * τbar) * (16 / η ^ 2 + 2 * τbar ^ 2)
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    positivity
  let w : A → ℝ := fun a =>
    (p a).toReal * ((τ a - τbar) ^ 2 * Real.exp (t₀ * |τ a - τbar|))
  have hw_nn : ∀ a : A, 0 ≤ w a := fun a =>
    mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hw_dom : Summable w := by
    have hupper : Summable fun a : A => (p a).toReal * (C₁ * Real.exp (η * τ a)) :=
      (hexp_sum.mul_left C₁).congr fun a => by ring
    refine Summable.of_nonneg_of_le hw_nn (fun a => ?_) hupper
    have hsq_le : (τ a - τbar) ^ 2 ≤ 2 * (τ a) ^ 2 + 2 * τbar ^ 2 := by
      nlinarith [sq_nonneg (τ a + τbar)]
    have habs_le : t₀ * |τ a - τbar| ≤ t₀ * τ a + t₀ * τbar := by
      have h1 : |τ a - τbar| ≤ τ a + τbar :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (hτ_pos a), abs_of_nonneg hτbar_nn])
      nlinarith
    have hexp_le : Real.exp (t₀ * |τ a - τbar|) ≤
        Real.exp (t₀ * τbar) * Real.exp (t₀ * τ a) := by
      rw [← Real.exp_add, add_comm]
      exact Real.exp_le_exp.mpr habs_le
    have hτ2_le : (τ a) ^ 2 ≤ (8 / η ^ 2) * Real.exp (t₀ * τ a) := by
      have hz : 0 ≤ t₀ * τ a := mul_nonneg ht₀_pos.le (hτ_pos a)
      have h2 := sq_le_two_mul_exp_of_nonneg hz
      have hsq_eq : (t₀ * τ a) ^ 2 = (η ^ 2 / 4) * (τ a) ^ 2 := by dsimp only [t₀]; ring
      rw [hsq_eq] at h2
      have hη2_pos : 0 < η ^ 2 := sq_pos_of_pos hη_pos
      have hdiv : (τ a) ^ 2 ≤ (2 * Real.exp (t₀ * τ a)) / (η ^ 2 / 4) :=
        (le_div_iff₀' (div_pos hη2_pos (by norm_num))).mpr h2
      refine hdiv.trans_eq ?_
      field_simp [hη2_pos.ne']
      ring
    have hge1 : 1 ≤ Real.exp (t₀ * τ a) := Real.one_le_exp (mul_nonneg ht₀_pos.le (hτ_pos a))
    have hstep1 : (τ a - τbar) ^ 2 ≤ (16 / η ^ 2 + 2 * τbar ^ 2) * Real.exp (t₀ * τ a) := by
      have h3 : 2 * τbar ^ 2 ≤ 2 * τbar ^ 2 * Real.exp (t₀ * τ a) := by
        nlinarith [sq_nonneg τbar]
      have h4 : 2 * (τ a) ^ 2 ≤ (16 / η ^ 2) * Real.exp (t₀ * τ a) :=
        (mul_le_mul_of_nonneg_left hτ2_le zero_le_two).trans_eq (by ring)
      linarith
    have hprod : (τ a - τbar) ^ 2 * Real.exp (t₀ * |τ a - τbar|) ≤ C₁ * Real.exp (η * τ a) := by
      calc
        (τ a - τbar) ^ 2 * Real.exp (t₀ * |τ a - τbar|)
          ≤ ((16 / η ^ 2 + 2 * τbar ^ 2) * Real.exp (t₀ * τ a)) *
              (Real.exp (t₀ * τbar) * Real.exp (t₀ * τ a)) :=
            mul_le_mul hstep1 hexp_le (Real.exp_pos _).le (by positivity)
        _ = C₁ * (Real.exp (t₀ * τ a) * Real.exp (t₀ * τ a)) := by dsimp only [C₁]; ring
        _ = C₁ * Real.exp (η * τ a) := by
            rw [← Real.exp_add]
            congr 2
            dsimp only [t₀]
            ring
    exact mul_le_mul_of_nonneg_left hprod ENNReal.toReal_nonneg
  let K : ℝ := ∑' a : A, w a + 1
  have hK_pos : 0 < K := add_pos_of_nonneg_of_pos (tsum_nonneg hw_nn) zero_lt_one
  refine ⟨K, hK_pos, fun t ht => ?_⟩
  have hpt_le : ∀ a : A,
      (p a).toReal * Real.exp (t * (τ a - τbar)) ≤
        (p a).toReal + t * ((p a).toReal * τ a - (p a).toReal * τbar) + t ^ 2 * w a := by
    intro a
    have h1 := exp_le_one_add_add_sq_mul_exp_abs (t * (τ a - τbar))
    have habs : |t * (τ a - τbar)| ≤ t₀ * |τ a - τbar| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    have hexp_m : Real.exp |t * (τ a - τbar)| ≤ Real.exp (t₀ * |τ a - τbar|) :=
      Real.exp_le_exp.mpr habs
    have hsq_eq : (t * (τ a - τbar)) ^ 2 = t ^ 2 * (τ a - τbar) ^ 2 := by ring
    have h2 : Real.exp (t * (τ a - τbar)) ≤
        1 + t * (τ a - τbar) + t ^ 2 * ((τ a - τbar) ^ 2 * Real.exp (t₀ * |τ a - τbar|)) := by
      rw [hsq_eq] at h1
      calc
        Real.exp (t * (τ a - τbar))
          ≤ 1 + t * (τ a - τbar) + (t ^ 2 * (τ a - τbar) ^ 2) * Real.exp |t * (τ a - τbar)| := h1
        _ ≤ 1 + t * (τ a - τbar) +
              (t ^ 2 * (τ a - τbar) ^ 2) * Real.exp (t₀ * |τ a - τbar|) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hexp_m (by positivity)) _
        _ = 1 + t * (τ a - τbar) +
              t ^ 2 * ((τ a - τbar) ^ 2 * Real.exp (t₀ * |τ a - τbar|)) := by ring
    calc
      (p a).toReal * Real.exp (t * (τ a - τbar))
        ≤ (p a).toReal *
            (1 + t * (τ a - τbar) +
              t ^ 2 * ((τ a - τbar) ^ 2 * Real.exp (t₀ * |τ a - τbar|))) :=
          mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg
      _ = (p a).toReal + t * ((p a).toReal * τ a - (p a).toReal * τbar) + t ^ 2 * w a := by
          dsimp only [w]; ring
  have hrhs_hasSum : HasSum
      (fun a : A => (p a).toReal + t * ((p a).toReal * τ a - (p a).toReal * τbar) + t ^ 2 * w a)
      (1 + t ^ 2 * ∑' a : A, w a) := by
    have hmid : HasSum (fun a : A => (p a).toReal * τ a - (p a).toReal * τbar) 0 := by
      simpa [sub_self] using hτ_sum.sub (hp_sum.mul_right τbar)
    have h12 := hp_sum.add (hmid.mul_left t)
    rw [mul_zero, add_zero] at h12
    exact h12.add (hw_dom.hasSum.mul_left (t ^ 2))
  have hlhs_sum : Summable (fun a : A => (p a).toReal * Real.exp (t * (τ a - τbar))) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      hpt_le hrhs_hasSum.summable
  have hint : Integrable (fun a : A => Real.exp (t * (τ a - τbar))) p.toMeasure :=
    integrable_of_summable_pmf p (fun _ => (Real.exp_pos _).le) hlhs_sum
  have hint_pos : 0 < ∫ a, Real.exp (t * (τ a - τbar)) ∂p.toMeasure := by
    have h1 : ∫ a, Real.exp (t * (τ a - τbar)) ∂p.toMeasure =
        ∑' a : A, (p a).toReal * Real.exp (t * (τ a - τbar)) := by
      rw [PMF.integral_eq_tsum p _ hint]
      exact tsum_congr fun a => smul_eq_mul _ _
    obtain ⟨a₀, ha₀⟩ := p.support_nonempty
    have ha₀_pos : 0 < (p a₀).toReal * Real.exp (t * (τ a₀ - τbar)) :=
      mul_pos (ENNReal.toReal_pos ((p.mem_support_iff a₀).mp ha₀) (p.apply_ne_top a₀))
        (Real.exp_pos _)
    rw [h1]
    exact lt_of_lt_of_le ha₀_pos
      (hlhs_sum.le_tsum a₀ fun a _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
  have hint_le : ∫ a, Real.exp (t * (τ a - τbar)) ∂p.toMeasure ≤ 1 + K * t ^ 2 := by
    rw [PMF.integral_eq_tsum p _ hint]
    have hcongr : (∑' a : A, (p a).toReal • Real.exp (t * (τ a - τbar))) =
        ∑' a : A, (p a).toReal * Real.exp (t * (τ a - τbar)) :=
      tsum_congr fun a => smul_eq_mul _ _
    rw [hcongr]
    have htsum_le := hlhs_sum.tsum_le_tsum hpt_le hrhs_hasSum.summable
    rw [hrhs_hasSum.tsum_eq] at htsum_le
    refine htsum_le.trans ?_
    dsimp only [K]
    nlinarith [sq_nonneg t]
  refine ⟨hint, ?_⟩
  exact (Real.log_le_sub_one_of_pos hint_pos).trans (by linarith)

/-- **Return-time average control (`\label{lem:roof-control}`)**: there exist constants
$\delta_0 > 0$, $C_\tau > 0$, and $M_0 > 0$, depending only on $S, \phi, \psi, P$, and $\theta$,
such that for every $\mu \in \mathcal{M}_\sigma(X_S)$ with $\mu(\{0^\infty\}) = 0$ and
$\Delta_\phi(\mu) \le \delta_0$, the induced measure $\nu$ satisfies
$\bigl|\int \tau\,d\nu - \bar\tau_\phi\bigr| \le C_\tau \sqrt{\Delta_\phi(\mu)}$ and
$\int \tau\,d\nu \le M_0$. -/
theorem returnTime_average_control {S : Set ℕ} (hS : S.Nonempty)
    {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P) :
    ∃ δ₀ > 0, ∃ Cτ > 0, ∃ M₀ > 0,
      ∀ {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ],
        MeasurePreserving (sGapShift S) μ μ →
        μ {zeroSeq S} = 0 →
        freeEnergyDefect P ϕ μ ≤ δ₀ →
        let ν := inducedMeasure hS μ
        |∫ y, (returnTime S y : ℝ) ∂ν - meanReturnTime ψ P hP| ≤
          Cτ * Real.sqrt (freeEnergyDefect P ϕ μ) ∧
        ∫ y, (returnTime S y : ℝ) ∂ν ≤ M₀ := by
  have _ : Nonempty ↥S := hS.to_subtype
  let γ : ℝ := P - ϕ (zeroSeq S)
  have hγ_pos : 0 < γ := sub_pos.mpr hsep
  obtain ⟨p_star, hp_star_pos, hp_star_le⟩ := exists_cylinderOne_lower_bound hϕ hsep
  let M_star : ℝ := p_star⁻¹
  have hM_star_pos : 0 < M_star := inv_pos.mpr hp_star_pos
  let p : PMF ↥S := renewalPMF ψ P hP
  let τ₀ : ↥S → ℝ := fun n => ((n : ℕ) + 1 : ℝ)
  let τbar : ℝ := meanReturnTime ψ P hP
  let η : ℝ := γ / 2
  have hη_pos : 0 < η := half_pos hγ_pos
  have hp_sum : HasSum (fun n : ↥S => (p n).toReal) 1 := by
    refine hP.congr_fun fun n => ?_
    rw [renewalPMF_toReal, renewalWeight_def]
  obtain ⟨hexp_tail, hmom1_tail⟩ := bernoulli_exp_tail hϕ hψ hsep
  have hτ_sum : HasSum (fun n : ↥S => (p n).toReal * τ₀ n) τbar := by
    have hsum' : Summable (fun n : ↥S => τ₀ n * renewalWeight ψ P n) := by
      refine hmom1_tail.congr fun n => ?_
      rw [renewalWeight_def]
    have htsum := (meanReturnTime_eq_tsum hϕ hψ hP hsep).symm
    have hh := hsum'.hasSum
    rw [htsum] at hh
    exact hh.congr_fun fun n => by rw [renewalPMF_toReal, mul_comm]
  have hexp_sum : Summable (fun n : ↥S => (p n).toReal * Real.exp (η * τ₀ n)) := by
    refine hexp_tail.congr fun n => ?_
    rw [renewalPMF_toReal, renewalWeight_def]
  let t₀ : ℝ := η / 2
  have ht₀_pos : 0 < t₀ := half_pos hη_pos
  obtain ⟨K, hK_pos, hmgf⟩ := mgf_quadratic_bound_aux p τ₀ τbar η
    (fun n => by dsimp only [τ₀]; positivity) hη_pos hp_sum hτ_sum hexp_sum
  let δ₀ : ℝ := min (γ / 2) (t₀ ^ 2 / M_star)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hγ_pos) (div_pos (sq_pos_of_pos ht₀_pos) hM_star_pos)
  let Cτ : ℝ := (1 + K) * Real.sqrt M_star
  have hCτ_pos : 0 < Cτ := mul_pos (by linarith) (Real.sqrt_pos.mpr hM_star_pos)
  refine ⟨δ₀, hδ₀_pos, Cτ, hCτ_pos, M_star, hM_star_pos, fun {μ} _ hμ hzero hdef_δ => ?_⟩
  let ν := inducedMeasure hS μ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_inducedMeasure hS hμ hzero
  have hmp_ν : MeasurePreserving (renewalShift S) ν ν :=
    measurePreserving_renewalShift_inducedMeasure hS hμ hzero
  have ⟨hm_int, hkac⟩ := integrable_returnTime_inducedMeasure hS hμ hzero
  have hψ_int : Integrable (fun y => ψ (y 0)) ν :=
    integrable_psi_of_integrable_returnTime hϕ hψ hm_int
  have hdef_γ : freeEnergyDefect P ϕ μ ≤ γ / 2 := hdef_δ.trans (min_le_left _ _)
  have hp_le_cyl : p_star ≤ μ.real (cylinderOne S) := hp_star_le hμ hdef_γ
  have hm_le_M : ∫ y, (returnTime S y : ℝ) ∂ν ≤ M_star := by
    rw [hkac]
    exact inv_anti₀ hp_star_pos hp_le_cyl
  refine ⟨?_, hm_le_M⟩
  let q_meas : Measure ↥S := ν.map (· 0)
  let q : PMF ↥S := q_meas.toPMF
  have hq_toMeasure : q.toMeasure = q_meas := Measure.toPMF_toMeasure q_meas
  obtain ⟨hkl_ne, hkl_le_ind⟩ := klDiv_marginal_le_inducedDefect hP hmp_ν hm_int hψ_int
  have hind_eq := inducedDefect_eq_mul_freeEnergyDefect hS P hϕ hψ hμ hzero
  have hdef_nn := freeEnergyDefect_nonneg_of_no_atom hS hϕ hψ hP hμ hzero
  have hkl_le_M : (klDiv q.toMeasure p.toMeasure).toReal ≤ M_star * freeEnergyDefect P ϕ μ := by
    refine hkl_le_ind.trans ?_
    rw [hind_eq]
    exact mul_le_mul_of_nonneg_right hm_le_M hdef_nn
  let D : ℝ := (klDiv q.toMeasure p.toMeasure).toReal
  have hD_nn : 0 ≤ D := ENNReal.toReal_nonneg
  have hD_le_t0 : D ≤ t₀ ^ 2 := by
    have h1 : M_star * freeEnergyDefect P ϕ μ ≤ M_star * (t₀ ^ 2 / M_star) :=
      mul_le_mul_of_nonneg_left (hdef_δ.trans (min_le_right _ _)) hM_star_pos.le
    rw [mul_div_cancel₀ _ hM_star_pos.ne'] at h1
    exact hkl_le_M.trans h1
  have hτ_q_int : Integrable (fun n : ↥S => τ₀ n - τbar) q.toMeasure := by
    rw [hq_toMeasure]
    have hcomp_int :
        Integrable ((fun n : ↥S => τ₀ n - τbar) ∘ fun y : RenewalSpace S => y 0) ν := by
      have heq : ((fun n : ↥S => τ₀ n - τbar) ∘ fun y : RenewalSpace S => y 0) =
          fun y => (returnTime S y : ℝ) - τbar := by
        ext y; dsimp only [Function.comp_apply, τ₀]; rw [returnTime_def]; push_cast; rfl
      rw [heq]
      exact hm_int.sub (integrable_const τbar)
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mpr hcomp_int
  have hτ_q_eq : ∫ n : ↥S, (τ₀ n - τbar) ∂q.toMeasure =
      ∫ y, (returnTime S y : ℝ) ∂ν - τbar := by
    rw [hq_toMeasure, integral_map (measurable_pi_apply 0).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    have heq : (fun y : RenewalSpace S => τ₀ (y 0) - τbar) =
        fun y => (returnTime S y : ℝ) - τbar := by
      ext y; dsimp only [τ₀]; rw [returnTime_def]; push_cast; rfl
    rw [heq, integral_sub hm_int (integrable_const τbar), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have htilt : ∀ s : ℝ, |s| ≤ t₀ →
      s * (∫ y, (returnTime S y : ℝ) ∂ν - τbar) ≤ D + K * s ^ 2 := by
    intro s hs
    obtain ⟨hexp_int, hlog_le⟩ := hmgf s hs
    have hvar := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
      (μ := q.toMeasure) (ν := p.toMeasure) (hτ_q_int.const_mul s) hexp_int
    have hreal := ENNReal.toReal_mono hkl_ne hvar
    have hx_le : (∫ n, s * (τ₀ n - τbar) ∂q.toMeasure -
        Real.log (∫ n, Real.exp (s * (τ₀ n - τbar)) ∂p.toMeasure)) ≤ D := by
      by_cases hx0 : 0 ≤ ∫ n, s * (τ₀ n - τbar) ∂q.toMeasure -
          Real.log (∫ n, Real.exp (s * (τ₀ n - τbar)) ∂p.toMeasure)
      · rwa [ENNReal.toReal_ofReal hx0] at hreal
      · linarith
    rw [integral_const_mul, hτ_q_eq] at hx_le
    linarith
  have hlin : ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |∫ y, (returnTime S y : ℝ) ∂ν - τbar| ≤ D / t + K * t := by
    intro t ht_pos ht_le
    have habs_t : |t| ≤ t₀ := by rwa [abs_of_pos ht_pos]
    have habs_nt : |-t| ≤ t₀ := by rwa [abs_neg]
    have hpos_b := htilt t habs_t
    have hneg_b := htilt (-t) habs_nt
    rw [neg_sq] at hneg_b
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hdiv : -(D + K * t ^ 2) / t ≤ ∫ y, (returnTime S y : ℝ) ∂ν - τbar :=
        (div_le_iff₀ ht_pos).mpr (by linarith)
      have heq : -(D + K * t ^ 2) / t = -(D / t + K * t) := by field_simp [ht_pos.ne']
      linarith
    · have hdiv : ∫ y, (returnTime S y : ℝ) ∂ν - τbar ≤ (D + K * t ^ 2) / t :=
        (le_div_iff₀ ht_pos).mpr (by linarith)
      have heq : (D + K * t ^ 2) / t = D / t + K * t := by field_simp [ht_pos.ne']
      linarith
  have hsqrt_D : |∫ y, (returnTime S y : ℝ) ∂ν - τbar| ≤ (1 + K) * Real.sqrt D := by
    rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
    · have hall : ∀ t : ℝ, 0 < t → t ≤ t₀ →
          |∫ y, (returnTime S y : ℝ) ∂ν - τbar| ≤ K * t := by
        intro t ht1 ht2
        have h := hlin t ht1 ht2
        rw [← hD0, zero_div, zero_add] at h
        exact h
      have hle0 : |∫ y, (returnTime S y : ℝ) ∂ν - τbar| ≤ 0 := by
        by_contra hgt
        push Not at hgt
        let t₁ : ℝ := min t₀ (|∫ y, (returnTime S y : ℝ) ∂ν - τbar| / (2 * K))
        have ht₁_pos : 0 < t₁ := lt_min ht₀_pos (div_pos hgt (by positivity))
        have hb := hall t₁ ht₁_pos (min_le_left _ _)
        have hm := mul_le_mul_of_nonneg_left (min_le_right _ _ :
          t₁ ≤ |∫ y, (returnTime S y : ℝ) ∂ν - τbar| / (2 * K)) hK_pos.le
        have heq : K * (|∫ y, (returnTime S y : ℝ) ∂ν - τbar| / (2 * K)) =
            |∫ y, (returnTime S y : ℝ) ∂ν - τbar| / 2 := by field_simp [hK_pos.ne']
        linarith
      rw [← hD0, Real.sqrt_zero, mul_zero]
      exact hle0
    · let t : ℝ := Real.sqrt D
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hD_pos
      have ht_le : t ≤ t₀ := by
        rw [← Real.sqrt_sq ht₀_pos.le]
        exact Real.sqrt_le_sqrt hD_le_t0
      have hb := hlin t ht_pos ht_le
      have hdiv_sqrt : D / t = t := by
        dsimp only [t]
        rw [div_eq_iff ht_pos.ne', ← sq, Real.sq_sqrt hD_pos.le]
      rw [hdiv_sqrt] at hb
      linarith
  calc
    |∫ y, (returnTime S y : ℝ) ∂ν - τbar|
      ≤ (1 + K) * Real.sqrt D := hsqrt_D
    _ ≤ (1 + K) * Real.sqrt (M_star * freeEnergyDefect P ϕ μ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkl_le_M) (by positivity)
    _ = Cτ * Real.sqrt (freeEnergyDefect P ϕ μ) := by
          rw [Real.sqrt_mul hM_star_pos.le]
          dsimp only [Cτ]
          ring


end Papers.arxiv_2606_17031

end
