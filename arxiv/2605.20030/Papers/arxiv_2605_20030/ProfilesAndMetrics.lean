module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Salil Parth Tripathi, Bertrand Chapron,
Fabrice Collard, Nicolas Courty, and Ronan Fablet, "Take It or Leave It: Intent-Controlled
Partial Optimal Transport", arXiv:2605.20030 (v1), https://arxiv.org/abs/2605.20030.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2605_20030.SlackAndSubcoupling

/-!
# Unmatched Cost Profiles and Geophysical Evaluation Metrics

This module formalizes the unmatched cost profile instantiations from Appendices A, F, G, and H
and the geophysical partial-transport evaluation metrics from Appendix A of `arXiv:2605.20030v1`,
built directly over the IC-POT slack and reduced sub-coupling formulations in
`Papers.arxiv_2605_20030.SlackAndSubcoupling`.

## Main declarations

- **Affine Unmatched Cost Profile** (Appendices A, F `\label{app:intent-instantiation}`,
  and G `\label{app:pu-selection-bias-extra}`):
  - `Papers.arxiv_2605_20030.affineUnmatchedCost`,
    `Papers.arxiv_2605_20030.affineUnmatchedCost_le_affineUnmatchedCost`,
    `Papers.arxiv_2605_20030.affineUnmatchedCost_mem_Icc`,
    `Papers.arxiv_2605_20030.icpotReducedObj_affineUnmatchedCost_const`,
    `Papers.arxiv_2605_20030.icpotReducedObj_affineUnmatchedCost_of_forall_eq`.
- **OPDA Entropy-Based Unmatched Cost Profile** (Appendix H `\label{app:opda-unmatched}`):
  - `Papers.arxiv_2605_20030.normalizedPosteriorEntropy`,
    `Papers.arxiv_2605_20030.normalizedPosteriorEntropy_mem_Icc`,
    `Papers.arxiv_2605_20030.posteriorConfidence`,
    `Papers.arxiv_2605_20030.posteriorConfidence_mem_Icc`,
    `Papers.arxiv_2605_20030.entropyUnmatchedCost`,
    `Papers.arxiv_2605_20030.entropyUnmatchedCost_le_entropyUnmatchedCost`,
    `Papers.arxiv_2605_20030.entropyUnmatchedCost_mem_Icc`,
    `Papers.arxiv_2605_20030.entropyUnmatchedCost_mem_Icc_of_prob`.
- **OPDA Prototype-Support Unmatched Cost Profile** (Appendix H `\label{app:opda-unmatched}`):
  - `Papers.arxiv_2605_20030.prototypeSupportScore`,
    `Papers.arxiv_2605_20030.prototypeSupportScore_mem_Icc`,
    `Papers.arxiv_2605_20030.prototypeSupportUnmatchedCost`,
    `Papers.arxiv_2605_20030.prototypeSupportUnmatchedCost_le_prototypeSupportUnmatchedCost`,
    `Papers.arxiv_2605_20030.prototypeSupportUnmatchedCost_mem_Icc`.
- **Geophysical Evaluation Metrics** (Appendix A `\label{app:geophysical-motivation}`):
  - `Papers.arxiv_2605_20030.matchedSourceMass`,
    `Papers.arxiv_2605_20030.comparableMovedMass`,
    `Papers.arxiv_2605_20030.comparableRecovery`,
    `Papers.arxiv_2605_20030.reliableLoss`,
    `Papers.arxiv_2605_20030.comparableMovedMass_add_reliableLoss`,
    `Papers.arxiv_2605_20030.comparableRecovery_add_reliableLoss_div_eq_one`,
    `Papers.arxiv_2605_20030.comparableRecovery_mem_Icc`,
    `Papers.arxiv_2605_20030.unmatchPrecision`,
    `Papers.arxiv_2605_20030.unmatchPrecision_mem_Icc`,
    `Papers.arxiv_2605_20030.spuriousTransport`,
    `Papers.arxiv_2605_20030.spuriousTransport_nonneg`,
    `Papers.arxiv_2605_20030.spuriousTransport_add_comparable`,
    `Papers.arxiv_2605_20030.spuriousTransport_eq_inclusion_exclusion`.

## Source correspondence

- `main.tex` (`arXiv:2605.20030v1`):
  - Appendix A (`\label{app:geophysical-motivation}`, lines 382–436): affine unmatched costs for
    synthetic SAR/SWIM spectra and evaluation metrics (`matchedSourceMass`,
    `comparableMovedMass`, `comparableRecovery`, `reliableLoss`, `unmatchPrecision`,
    `spuriousTransport`).
  - Appendix F (`\label{app:intent-instantiation}`, lines 949–965): affine unmatched cost profile
    `c_s(i) = c_min + (c_max - c_min) * r_i` and its constant-score reduction to Proposition 2.
  - Appendix G (`\label{app:pu-selection-bias-extra}`, lines 967–1000): PU unmatched cost profile
    as an instance of the affine profile.
  - Appendix H (`\label{app:opda-unmatched}`, lines 1043–1105): OPDA normalized posterior entropy,
    posterior confidence, entropy-based unmatched cost, prototype-support score, and
    prototype-support unmatched cost.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2605_20030

/-! ### Affine Unmatched Cost Profile (Appendices A, F, G) -/

section AffineProfile

variable {ι κ : Type*}

/-- The affine unmatched cost profile `c_s(i) = c_min + (c_max - c_min) * r i` mapping a scalar
relevance or protection score `r : ι → ℝ` into `[c_min, c_max]` (Appendices A, F, and G). -/
def affineUnmatchedCost (c_min c_max : ℝ) (r : ι → ℝ) (i : ι) : ℝ :=
  c_min + (c_max - c_min) * r i

/-- Unapplied definitional unfolding for `affineUnmatchedCost`. -/
theorem affineUnmatchedCost_def (c_min c_max : ℝ) (r : ι → ℝ) :
    affineUnmatchedCost c_min c_max r = fun i ↦ c_min + (c_max - c_min) * r i := by rfl

/-- Pointwise evaluation of `affineUnmatchedCost`. -/
@[simp, grind =]
theorem affineUnmatchedCost_apply (c_min c_max : ℝ) (r : ι → ℝ) (i : ι) :
    affineUnmatchedCost c_min c_max r i = c_min + (c_max - c_min) * r i := by rfl

/-- When `c_min ≤ c_max`, `affineUnmatchedCost` is monotone in the relevance score `r`. -/
theorem affineUnmatchedCost_le_affineUnmatchedCost {c_min c_max : ℝ} {r : ι → ℝ} {i₁ i₂ : ι}
    (hc : c_min ≤ c_max) (hr : r i₁ ≤ r i₂) :
    affineUnmatchedCost c_min c_max r i₁ ≤ affineUnmatchedCost c_min c_max r i₂ := by
  simp only [affineUnmatchedCost_apply]
  have hdiff : 0 ≤ c_max - c_min := sub_nonneg.mpr hc
  linarith [mul_le_mul_of_nonneg_left hr hdiff]

/-- For `c_min ≤ c_max` and `r i ∈ [0, 1]`, `affineUnmatchedCost c_min c_max r i` lies in
`[c_min, c_max]`. -/
theorem affineUnmatchedCost_mem_Icc {c_min c_max : ℝ} {r : ι → ℝ} {i : ι}
    (hc : c_min ≤ c_max) (hr0 : 0 ≤ r i) (hr1 : r i ≤ 1) :
    c_min ≤ affineUnmatchedCost c_min c_max r i ∧
      affineUnmatchedCost c_min c_max r i ≤ c_max := by
  simp only [affineUnmatchedCost_apply]
  have hdiff : 0 ≤ c_max - c_min := sub_nonneg.mpr hc
  constructor
  · linarith [mul_nonneg hdiff hr0]
  · linarith [mul_le_mul_of_nonneg_left hr1 hdiff]

/-- When the relevance score is constant `r ≡ r₀` and the target unmatched cost is constant
`c_t ≡ c_t₀`, the reduced IC-POT objective with `affineUnmatchedCost` reduces to the
constant-rebate objective with uniform rebate `c_min + (c_max - c_min) * r₀ + c_t₀`
(Appendix F, specialization to Proposition 2). -/
theorem icpotReducedObj_affineUnmatchedCost_const [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (c_min c_max r₀ c_t₀ : ℝ) (P : Matrix ι κ ℝ) :
    icpotReducedObj C (affineUnmatchedCost c_min c_max (fun _ ↦ r₀)) (fun _ ↦ c_t₀) P =
      constantRebateObj C (c_min + (c_max - c_min) * r₀ + c_t₀) P := by
  exact icpotReducedObj_eq_constantRebateObj_of_forall_eq C
    (fun _ ↦ affineUnmatchedCost_apply c_min c_max (fun _ ↦ r₀) _) (fun _ ↦ rfl) P

/-- Pointwise-constant form of the affine unmatched cost reduction to the constant-rebate
objective (Appendix F). -/
theorem icpotReducedObj_affineUnmatchedCost_of_forall_eq [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) {c_min c_max r₀ c_t₀ : ℝ} {r : ι → ℝ} {c_t : κ → ℝ}
    (hr : ∀ i, r i = r₀) (ht : ∀ j, c_t j = c_t₀) (P : Matrix ι κ ℝ) :
    icpotReducedObj C (affineUnmatchedCost c_min c_max r) c_t P =
      constantRebateObj C (c_min + (c_max - c_min) * r₀ + c_t₀) P := by
  refine icpotReducedObj_eq_constantRebateObj_of_forall_eq C (fun i ↦ ?_) ht P
  rw [affineUnmatchedCost_apply, hr i]

end AffineProfile

/-! ### OPDA Entropy-Based Unmatched Cost Profile (Appendix H) -/

section EntropyProfile

variable {ι K : Type*} [Fintype K]

/-- Normalized Shannon entropy `H̄(p) = -(∑ c, p c * log (p c)) / log |K|` of a posterior vector
`p : K → ℝ` over `K` prototypes (Appendix H). -/
noncomputable def normalizedPosteriorEntropy (p : K → ℝ) : ℝ :=
  -((∑ c, p c * Real.log (p c)) / Real.log (Fintype.card K : ℝ))

/-- Unapplied definitional unfolding for `normalizedPosteriorEntropy`. -/
theorem normalizedPosteriorEntropy_def :
    (normalizedPosteriorEntropy (K := K)) =
      fun p ↦ -((∑ c, p c * Real.log (p c)) / Real.log (Fintype.card K : ℝ)) := by rfl

/-- Pointwise evaluation of `normalizedPosteriorEntropy`. -/
@[simp, grind =]
theorem normalizedPosteriorEntropy_apply (p : K → ℝ) :
    normalizedPosteriorEntropy p =
      -((∑ c, p c * Real.log (p c)) / Real.log (Fintype.card K : ℝ)) := by rfl

/-- For `2 ≤ Fintype.card K` and any probability vector `p` on the simplex (`∀ c, 0 ≤ p c` and
`∑ c, p c = 1`), the normalized posterior entropy `normalizedPosteriorEntropy p` lies in `[0, 1]`.
-/
theorem normalizedPosteriorEntropy_mem_Icc {p : K → ℝ}
    (hK : 2 ≤ Fintype.card K) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1) :
    0 ≤ normalizedPosteriorEntropy p ∧ normalizedPosteriorEntropy p ≤ 1 := by
  have hK_gt_one : (1 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast (by omega : 1 < Fintype.card K)
  have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by linarith
  have hlogK_pos : 0 < Real.log (Fintype.card K : ℝ) := Real.log_pos hK_gt_one
  rw [normalizedPosteriorEntropy_apply]
  constructor
  · have hsum_nonpos : ∑ c, p c * Real.log (p c) ≤ 0 := by
      refine Finset.sum_nonpos fun c _ ↦ ?_
      have hpc_le : p c ≤ 1 := by
        rw [← hp1]
        exact Finset.single_le_sum (fun c' _ ↦ hp0 c') (Finset.mem_univ c)
      exact mul_nonpos_of_nonneg_of_nonpos (hp0 c) (Real.log_nonpos (hp0 c) hpc_le)
    rw [← neg_div]
    exact div_nonneg (neg_nonneg.mpr hsum_nonpos) hlogK_pos.le
  · rw [← neg_div, div_le_one hlogK_pos]
    have hpt : ∀ c : K,
        p c * (-Real.log (Fintype.card K : ℝ) - Real.log (p c)) ≤
          (Fintype.card K : ℝ)⁻¹ - p c := by
      intro c
      rcases (hp0 c).eq_or_lt with hzero | hpos
      · rw [← hzero, zero_mul, sub_zero]
        exact inv_nonneg.mpr hK_pos.le
      · have hx_pos : 0 < (Fintype.card K : ℝ)⁻¹ / p c :=
          div_pos (inv_pos.mpr hK_pos) hpos
        have hlog := Real.log_le_sub_one_of_pos hx_pos
        rw [Real.log_div (inv_ne_zero hK_pos.ne') hpos.ne', Real.log_inv] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hrhs : p c * ((Fintype.card K : ℝ)⁻¹ / p c - 1) =
            (Fintype.card K : ℝ)⁻¹ - p c := by
          rw [mul_sub, mul_div_cancel₀ _ hpos.ne', mul_one]
        rwa [hrhs] at hmul
    have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hpt c
    have hlhs :
        (∑ c : K, p c * (-Real.log (Fintype.card K : ℝ) - Real.log (p c))) =
          -Real.log (Fintype.card K : ℝ) - ∑ c, p c * Real.log (p c) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
    have hrhs : (∑ c : K, ((Fintype.card K : ℝ)⁻¹ - p c)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hK_pos.ne', hp1, sub_self]
    rw [hlhs, hrhs] at hsum
    linarith

/-- Posterior confidence score `q = 1 - H̄(p)` derived from normalized posterior entropy
(Appendix H). -/
noncomputable def posteriorConfidence (p : K → ℝ) : ℝ :=
  1 - normalizedPosteriorEntropy p

/-- Unapplied definitional unfolding for `posteriorConfidence`. -/
theorem posteriorConfidence_def :
    (posteriorConfidence (K := K)) = fun p ↦ 1 - normalizedPosteriorEntropy p := by rfl

/-- Structural identity `posteriorConfidence p = 1 - normalizedPosteriorEntropy p`. -/
theorem posteriorConfidence_eq_one_sub (p : K → ℝ) :
    posteriorConfidence p = 1 - normalizedPosteriorEntropy p := by rfl

/-- Expanded pointwise evaluation of `posteriorConfidence` in `simp`-normal form. -/
@[simp, grind =]
theorem posteriorConfidence_apply (p : K → ℝ) :
    posteriorConfidence p =
      1 + (∑ c, p c * Real.log (p c)) / Real.log (Fintype.card K : ℝ) := by
  simp [posteriorConfidence_eq_one_sub, normalizedPosteriorEntropy_apply]

/-- For `2 ≤ Fintype.card K` and any probability vector `p` on the simplex, the posterior
confidence `posteriorConfidence p` lies in `[0, 1]`. -/
theorem posteriorConfidence_mem_Icc {p : K → ℝ}
    (hK : 2 ≤ Fintype.card K) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1) :
    0 ≤ posteriorConfidence p ∧ posteriorConfidence p ≤ 1 := by
  obtain ⟨h0, h1⟩ := normalizedPosteriorEntropy_mem_Icc hK hp0 hp1
  rw [posteriorConfidence_eq_one_sub]
  constructor <;> linarith

/-- Entropy-based OPDA source unmatched cost `c_s(i) = A + λ_ent * (2 * q_i - 1)` where
`q_i = posteriorConfidence (p i)` (Appendix H). -/
noncomputable def entropyUnmatchedCost (A lam_ent : ℝ) (p : ι → K → ℝ) (i : ι) : ℝ :=
  A + lam_ent * (2 * posteriorConfidence (p i) - 1)

/-- Unapplied definitional unfolding for `entropyUnmatchedCost`. -/
theorem entropyUnmatchedCost_def (A lam_ent : ℝ) (p : ι → K → ℝ) :
    entropyUnmatchedCost A lam_ent p =
      fun i ↦ A + lam_ent * (2 * posteriorConfidence (p i) - 1) := by rfl

/-- Structural identity `entropyUnmatchedCost A lam_ent p i = A + lam_ent * (2 * q_i - 1)`. -/
theorem entropyUnmatchedCost_eq_confidence (A lam_ent : ℝ) (p : ι → K → ℝ) (i : ι) :
    entropyUnmatchedCost A lam_ent p i =
      A + lam_ent * (2 * posteriorConfidence (p i) - 1) := by rfl

/-- Expanded pointwise evaluation of `entropyUnmatchedCost` in `simp`-normal form. -/
@[simp, grind =]
theorem entropyUnmatchedCost_apply (A lam_ent : ℝ) (p : ι → K → ℝ) (i : ι) :
    entropyUnmatchedCost A lam_ent p i =
      A + lam_ent *
        (2 * (1 + (∑ c, p i c * Real.log (p i c)) / Real.log (Fintype.card K : ℝ)) - 1) := by
  simp [entropyUnmatchedCost_eq_confidence, posteriorConfidence_apply]

/-- When `0 ≤ lam_ent`, `entropyUnmatchedCost` is monotone in posterior confidence (equivalently,
antitone in normalized posterior entropy): more confident predictions are costlier to leave
unmatched (Appendix H). -/
theorem entropyUnmatchedCost_le_entropyUnmatchedCost {A lam_ent : ℝ} {p : ι → K → ℝ} {i₁ i₂ : ι}
    (hlam : 0 ≤ lam_ent) (hq : posteriorConfidence (p i₁) ≤ posteriorConfidence (p i₂)) :
    entropyUnmatchedCost A lam_ent p i₁ ≤ entropyUnmatchedCost A lam_ent p i₂ := by
  rw [entropyUnmatchedCost_eq_confidence, entropyUnmatchedCost_eq_confidence]
  have h2q : 2 * posteriorConfidence (p i₁) - 1 ≤ 2 * posteriorConfidence (p i₂) - 1 := by
    linarith
  linarith [mul_le_mul_of_nonneg_left h2q hlam]

/-- Direct interval bound for `entropyUnmatchedCost`: whenever `posteriorConfidence (p i) ∈ [0, 1]`
and `0 ≤ lam_ent`, the unmatched cost lies in `[A - lam_ent, A + lam_ent]`. -/
theorem entropyUnmatchedCost_mem_Icc {A lam_ent : ℝ} {p : ι → K → ℝ} {i : ι}
    (hq0 : 0 ≤ posteriorConfidence (p i)) (hq1 : posteriorConfidence (p i) ≤ 1)
    (hlam : 0 ≤ lam_ent) :
    A - lam_ent ≤ entropyUnmatchedCost A lam_ent p i ∧
      entropyUnmatchedCost A lam_ent p i ≤ A + lam_ent := by
  rw [entropyUnmatchedCost_eq_confidence]
  have hlo : -1 ≤ 2 * posteriorConfidence (p i) - 1 := by linarith
  have hhi : 2 * posteriorConfidence (p i) - 1 ≤ 1 := by linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left hlo hlam]
  · linarith [mul_le_mul_of_nonneg_left hhi hlam]

/-- Simplex interval bound for `entropyUnmatchedCost`: for `2 ≤ Fintype.card K`, a probability
vector `p i` on the simplex (`∀ c, 0 ≤ p i c`, `∑ c, p i c = 1`), and `0 ≤ lam_ent`, the
entropy-based unmatched cost lies in `[A - lam_ent, A + lam_ent]`. -/
theorem entropyUnmatchedCost_mem_Icc_of_prob {A lam_ent : ℝ} {p : ι → K → ℝ} {i : ι}
    (hK : 2 ≤ Fintype.card K) (hp0 : ∀ c, 0 ≤ p i c) (hp1 : ∑ c, p i c = 1)
    (hlam : 0 ≤ lam_ent) :
    A - lam_ent ≤ entropyUnmatchedCost A lam_ent p i ∧
      entropyUnmatchedCost A lam_ent p i ≤ A + lam_ent := by
  obtain ⟨hq0, hq1⟩ := posteriorConfidence_mem_Icc hK hp0 hp1
  exact entropyUnmatchedCost_mem_Icc hq0 hq1 hlam

end EntropyProfile

/-! ### OPDA Prototype-Support Unmatched Cost Profile (Appendix H) -/

section PrototypeSupportProfile

variable {ι K : Type*}

/-- Prototype-support neighborhood consistency score
`r_i = (∑ l ∈ nbrs i, p l (y_hat i)) / (nbrs i).card`, measuring the average posterior mass
assigned by the neighborhood `nbrs i` to the predicted prototype `y_hat i` (Appendix H). -/
noncomputable def prototypeSupportScore (nbrs : ι → Finset ι) (p : ι → K → ℝ)
    (y_hat : ι → K) (i : ι) : ℝ :=
  (∑ l ∈ nbrs i, p l (y_hat i)) / (nbrs i).card

/-- Unapplied definitional unfolding for `prototypeSupportScore`. -/
theorem prototypeSupportScore_def (nbrs : ι → Finset ι) (p : ι → K → ℝ) (y_hat : ι → K) :
    prototypeSupportScore nbrs p y_hat =
      fun i ↦ (∑ l ∈ nbrs i, p l (y_hat i)) / (nbrs i).card := by rfl

/-- Pointwise evaluation of `prototypeSupportScore`. -/
@[simp, grind =]
theorem prototypeSupportScore_apply (nbrs : ι → Finset ι) (p : ι → K → ℝ)
    (y_hat : ι → K) (i : ι) :
    prototypeSupportScore nbrs p y_hat i =
      (∑ l ∈ nbrs i, p l (y_hat i)) / (nbrs i).card := by rfl

/-- When the neighborhood `nbrs i` is nonempty and every neighbor's posterior mass on `y_hat i`
lies in `[0, 1]`, the prototype-support score lies in `[0, 1]`. -/
theorem prototypeSupportScore_mem_Icc {nbrs : ι → Finset ι} {p : ι → K → ℝ}
    {y_hat : ι → K} {i : ι} (hne : (nbrs i).Nonempty)
    (hp0 : ∀ l ∈ nbrs i, 0 ≤ p l (y_hat i)) (hp1 : ∀ l ∈ nbrs i, p l (y_hat i) ≤ 1) :
    0 ≤ prototypeSupportScore nbrs p y_hat i ∧
      prototypeSupportScore nbrs p y_hat i ≤ 1 := by
  have hcard_pos : (0 : ℝ) < (nbrs i).card := by
    exact_mod_cast hne.card_pos
  rw [prototypeSupportScore_apply]
  constructor
  · exact div_nonneg (Finset.sum_nonneg hp0) hcard_pos.le
  · rw [div_le_one hcard_pos]
    calc ∑ l ∈ nbrs i, p l (y_hat i)
        ≤ ∑ _l ∈ nbrs i, (1 : ℝ) := Finset.sum_le_sum hp1
      _ = (nbrs i).card := by simp

/-- Prototype-support OPDA source unmatched cost `c_s(i) = A + λ_ps * r_i` where `r_i` is the
prototype-support score (Appendix H). -/
noncomputable def prototypeSupportUnmatchedCost (A lam_ps : ℝ) (nbrs : ι → Finset ι)
    (p : ι → K → ℝ) (y_hat : ι → K) (i : ι) : ℝ :=
  A + lam_ps * prototypeSupportScore nbrs p y_hat i

/-- Unapplied definitional unfolding for `prototypeSupportUnmatchedCost`. -/
theorem prototypeSupportUnmatchedCost_def (A lam_ps : ℝ) (nbrs : ι → Finset ι)
    (p : ι → K → ℝ) (y_hat : ι → K) :
    prototypeSupportUnmatchedCost A lam_ps nbrs p y_hat =
      fun i ↦ A + lam_ps * prototypeSupportScore nbrs p y_hat i := by rfl

/-- Structural identity `prototypeSupportUnmatchedCost = A + lam_ps * prototypeSupportScore`. -/
theorem prototypeSupportUnmatchedCost_eq_score (A lam_ps : ℝ) (nbrs : ι → Finset ι)
    (p : ι → K → ℝ) (y_hat : ι → K) (i : ι) :
    prototypeSupportUnmatchedCost A lam_ps nbrs p y_hat i =
      A + lam_ps * prototypeSupportScore nbrs p y_hat i := by rfl

/-- Expanded pointwise evaluation of `prototypeSupportUnmatchedCost` in `simp`-normal form. -/
@[simp, grind =]
theorem prototypeSupportUnmatchedCost_apply (A lam_ps : ℝ) (nbrs : ι → Finset ι)
    (p : ι → K → ℝ) (y_hat : ι → K) (i : ι) :
    prototypeSupportUnmatchedCost A lam_ps nbrs p y_hat i =
      A + lam_ps * ((∑ l ∈ nbrs i, p l (y_hat i)) / (nbrs i).card) := by
  simp [prototypeSupportUnmatchedCost_eq_score, prototypeSupportScore_apply]

/-- When `0 ≤ lam_ps`, `prototypeSupportUnmatchedCost` is monotone in the prototype-support
score: samples with stronger neighborhood support are costlier to leave unmatched (Appendix H). -/
theorem prototypeSupportUnmatchedCost_le_prototypeSupportUnmatchedCost {A lam_ps : ℝ}
    {nbrs : ι → Finset ι} {p : ι → K → ℝ} {y_hat : ι → K} {i₁ i₂ : ι} (hlam : 0 ≤ lam_ps)
    (hr : prototypeSupportScore nbrs p y_hat i₁ ≤ prototypeSupportScore nbrs p y_hat i₂) :
    prototypeSupportUnmatchedCost A lam_ps nbrs p y_hat i₁ ≤
      prototypeSupportUnmatchedCost A lam_ps nbrs p y_hat i₂ := by
  rw [prototypeSupportUnmatchedCost_eq_score, prototypeSupportUnmatchedCost_eq_score]
  linarith [mul_le_mul_of_nonneg_left hr hlam]

/-- When `nbrs i` is nonempty, `p l (y_hat i) ∈ [0, 1]` for all `l ∈ nbrs i`, and `0 ≤ lam_ps`,
the prototype-support unmatched cost lies in `[A, A + lam_ps]`. -/
theorem prototypeSupportUnmatchedCost_mem_Icc {A lam_ps : ℝ} {nbrs : ι → Finset ι}
    {p : ι → K → ℝ} {y_hat : ι → K} {i : ι} (hne : (nbrs i).Nonempty)
    (hp0 : ∀ l ∈ nbrs i, 0 ≤ p l (y_hat i)) (hp1 : ∀ l ∈ nbrs i, p l (y_hat i) ≤ 1)
    (hlam : 0 ≤ lam_ps) :
    A ≤ prototypeSupportUnmatchedCost A lam_ps nbrs p y_hat i ∧
      prototypeSupportUnmatchedCost A lam_ps nbrs p y_hat i ≤ A + lam_ps := by
  obtain ⟨hr0, hr1⟩ := prototypeSupportScore_mem_Icc hne hp0 hp1
  rw [prototypeSupportUnmatchedCost_eq_score]
  constructor
  · linarith [mul_nonneg hlam hr0]
  · linarith [mul_le_mul_of_nonneg_left hr1 hlam]

end PrototypeSupportProfile

/-! ### Geophysical Evaluation Metrics (Appendix A) -/

section GeophysicalMetrics

variable {ι κ : Type*}

/-- Matched mass `m_i = ∑ j, P i j` leaving source cell `i` under transport plan `P`
(Appendix A). -/
def matchedSourceMass [Fintype κ] (P : Matrix ι κ ℝ) (i : ι) : ℝ :=
  ∑ j, P i j

/-- Unapplied definitional unfolding for `matchedSourceMass`. -/
theorem matchedSourceMass_def [Fintype κ] (P : Matrix ι κ ℝ) :
    matchedSourceMass P = fun i ↦ ∑ j, P i j := by rfl

/-- Pointwise evaluation of `matchedSourceMass`. -/
@[simp, grind =]
theorem matchedSourceMass_apply [Fintype κ] (P : Matrix ι κ ℝ) (i : ι) :
    matchedSourceMass P i = ∑ j, P i j := by rfl

/-- Total transported mass leaving the ground-truth source comparable support `compS`
(Appendix A). -/
def comparableMovedMass [Fintype κ] (compS : Finset ι) (P : Matrix ι κ ℝ) : ℝ :=
  ∑ i ∈ compS, matchedSourceMass P i

/-- Unapplied definitional unfolding for `comparableMovedMass`. -/
theorem comparableMovedMass_def [Fintype κ] (compS : Finset ι) :
    comparableMovedMass compS =
      fun P : Matrix ι κ ℝ ↦ ∑ i ∈ compS, matchedSourceMass P i := by rfl

/-- Structural identity `comparableMovedMass compS P = ∑ i ∈ compS, matchedSourceMass P i`. -/
theorem comparableMovedMass_eq_sum_matchedSourceMass [Fintype κ]
    (compS : Finset ι) (P : Matrix ι κ ℝ) :
    comparableMovedMass compS P = ∑ i ∈ compS, matchedSourceMass P i := by rfl

/-- Expanded evaluation of `comparableMovedMass` in `simp`-normal form. -/
@[simp, grind =]
theorem comparableMovedMass_apply [Fintype κ] (compS : Finset ι) (P : Matrix ι κ ℝ) :
    comparableMovedMass compS P = ∑ i ∈ compS, ∑ j, P i j := by
  simp [comparableMovedMass_eq_sum_matchedSourceMass, matchedSourceMass_apply]

/-- Comparable recovery: the fraction of ground-truth source comparable mass transported by `P`
(Appendix A). -/
noncomputable def comparableRecovery [Fintype κ] (compS : Finset ι) (μ : ι → ℝ)
    (P : Matrix ι κ ℝ) : ℝ :=
  comparableMovedMass compS P / ∑ i ∈ compS, μ i

/-- Unapplied definitional unfolding for `comparableRecovery`. -/
theorem comparableRecovery_def [Fintype κ] (compS : Finset ι) (μ : ι → ℝ) :
    comparableRecovery compS μ =
      fun P : Matrix ι κ ℝ ↦ comparableMovedMass compS P / ∑ i ∈ compS, μ i := by rfl

/-- Structural identity expressing `comparableRecovery` as a ratio over `comparableMovedMass`. -/
theorem comparableRecovery_eq_div [Fintype κ] (compS : Finset ι) (μ : ι → ℝ)
    (P : Matrix ι κ ℝ) :
    comparableRecovery compS μ P = comparableMovedMass compS P / ∑ i ∈ compS, μ i := by rfl

/-- Expanded evaluation of `comparableRecovery` in `simp`-normal form. -/
@[simp, grind =]
theorem comparableRecovery_apply [Fintype κ] (compS : Finset ι) (μ : ι → ℝ)
    (P : Matrix ι κ ℝ) :
    comparableRecovery compS μ P = (∑ i ∈ compS, ∑ j, P i j) / ∑ i ∈ compS, μ i := by
  simp [comparableRecovery_eq_div, comparableMovedMass_apply]

/-- Reliable loss: the ground-truth source comparable mass left unmatched (Appendix A). -/
def reliableLoss (compS : Finset ι) (u : ι → ℝ) : ℝ :=
  ∑ i ∈ compS, u i

/-- Unapplied definitional unfolding for `reliableLoss`. -/
theorem reliableLoss_def (compS : Finset ι) :
    reliableLoss compS = fun u : ι → ℝ ↦ ∑ i ∈ compS, u i := by rfl

/-- Evaluation of `reliableLoss`. -/
@[simp, grind =]
theorem reliableLoss_apply (compS : Finset ι) (u : ι → ℝ) :
    reliableLoss compS u = ∑ i ∈ compS, u i := by rfl

/-- Conservation of ground-truth source comparable mass for any slack-feasible triplet `(P, u, v)`:
transported comparable mass plus reliable loss equals the total comparable source mass. -/
theorem comparableMovedMass_add_reliableLoss [Fintype ι] [Fintype κ]
    {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (compS : Finset ι) (h : IsICPOTSlackFeasible μ ν P u v) :
    comparableMovedMass compS P + reliableLoss compS u = ∑ i ∈ compS, μ i := by
  rw [comparableMovedMass_apply, reliableLoss_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ h.row_eq i

/-- For any slack-feasible triplet `(P, u, v)` with nonzero ground-truth comparable source mass,
comparable recovery plus normalized reliable loss equals `1`. -/
theorem comparableRecovery_add_reliableLoss_div_eq_one [Fintype ι] [Fintype κ]
    {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (compS : Finset ι) (h : IsICPOTSlackFeasible μ ν P u v) (hcomp : ∑ i ∈ compS, μ i ≠ 0) :
    comparableRecovery compS μ P + reliableLoss compS u / ∑ i ∈ compS, μ i = 1 := by
  rw [comparableRecovery_eq_div, ← add_div, comparableMovedMass_add_reliableLoss compS h,
    div_self hcomp]

/-- For any slack-feasible triplet `(P, u, v)` with strictly positive ground-truth comparable
source mass, `comparableRecovery compS μ P` lies in `[0, 1]`. -/
theorem comparableRecovery_mem_Icc [Fintype ι] [Fintype κ]
    {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (compS : Finset ι) (h : IsICPOTSlackFeasible μ ν P u v) (hcomp : 0 < ∑ i ∈ compS, μ i) :
    0 ≤ comparableRecovery compS μ P ∧ comparableRecovery compS μ P ≤ 1 := by
  rw [comparableRecovery_eq_div]
  constructor
  · refine div_nonneg ?_ hcomp.le
    rw [comparableMovedMass_apply]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ h.plan_nonneg i j
  · rw [div_le_one hcomp]
    have hloss_nonneg : 0 ≤ reliableLoss compS u := by
      rw [reliableLoss_apply]
      exact Finset.sum_nonneg fun i _ ↦ h.sourceSlack_nonneg i
    linarith [comparableMovedMass_add_reliableLoss compS h]

/-- Unmatch precision: the fraction of total unmatched source and target mass lying in the
ground-truth non-comparable supports `compSᶜ` and `compTᶜ` (Appendix A). -/
noncomputable def unmatchPrecision [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (compS : Finset ι) (compT : Finset κ) (u : ι → ℝ) (v : κ → ℝ) : ℝ :=
  ((∑ i ∈ compSᶜ, u i) + (∑ j ∈ compTᶜ, v j)) / ((∑ i, u i) + (∑ j, v j))

/-- Unapplied definitional unfolding for `unmatchPrecision`. -/
theorem unmatchPrecision_def [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (compS : Finset ι) (compT : Finset κ) (u : ι → ℝ) :
    unmatchPrecision compS compT u =
      fun v ↦ ((∑ i ∈ compSᶜ, u i) + (∑ j ∈ compTᶜ, v j)) / ((∑ i, u i) + (∑ j, v j)) := by rfl

/-- Evaluation of `unmatchPrecision`. -/
@[simp, grind =]
theorem unmatchPrecision_apply [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (compS : Finset ι) (compT : Finset κ) (u : ι → ℝ) (v : κ → ℝ) :
    unmatchPrecision compS compT u v =
      ((∑ i ∈ compSᶜ, u i) + (∑ j ∈ compTᶜ, v j)) / ((∑ i, u i) + (∑ j, v j)) := by rfl

/-- For nonnegative unmatched masses `u, v` with strictly positive total unmatched mass,
`unmatchPrecision compS compT u v` lies in `[0, 1]`. -/
theorem unmatchPrecision_mem_Icc [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (compS : Finset ι) (compT : Finset κ) {u : ι → ℝ} {v : κ → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (htot : 0 < (∑ i, u i) + (∑ j, v j)) :
    0 ≤ unmatchPrecision compS compT u v ∧ unmatchPrecision compS compT u v ≤ 1 := by
  rw [unmatchPrecision_apply]
  constructor
  · exact div_nonneg
      (add_nonneg (Finset.sum_nonneg fun i _ ↦ hu i) (Finset.sum_nonneg fun j _ ↦ hv j))
      htot.le
  · rw [div_le_one htot]
    have hsu : ∑ i ∈ compSᶜ, u i ≤ ∑ i, u i :=
      Finset.sum_le_univ_sum_of_nonneg hu
    have hsv : ∑ j ∈ compTᶜ, v j ≤ ∑ j, v j :=
      Finset.sum_le_univ_sum_of_nonneg hv
    linarith

/-- Spurious transport: the transported mass incident to source or target cells marked
non-comparable, with pairs where both endpoints are non-comparable counted once (Appendix A). -/
def spuriousTransport [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (compS : Finset ι) (compT : Finset κ) (P : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, if i ∉ compS ∨ j ∉ compT then P i j else 0

/-- Unapplied definitional unfolding for `spuriousTransport`. -/
theorem spuriousTransport_def [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (compS : Finset ι) (compT : Finset κ) :
    spuriousTransport compS compT =
      fun P : Matrix ι κ ℝ ↦ ∑ i, ∑ j, if i ∉ compS ∨ j ∉ compT then P i j else 0 := by rfl

/-- Evaluation of `spuriousTransport`. -/
@[simp, grind =]
theorem spuriousTransport_apply [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (compS : Finset ι) (compT : Finset κ) (P : Matrix ι κ ℝ) :
    spuriousTransport compS compT P =
      ∑ i, ∑ j, if i ∉ compS ∨ j ∉ compT then P i j else 0 := by rfl

/-- Spurious transport is nonnegative for any entrywise nonnegative transport plan. -/
theorem spuriousTransport_nonneg [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (compS : Finset ι) (compT : Finset κ) {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    0 ≤ spuriousTransport compS compT P := by
  rw [spuriousTransport_apply]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact hP i j
  · exact le_rfl

/-- Total transported mass decomposes into mass moved between comparable supports plus spurious
transport. -/
theorem spuriousTransport_add_comparable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (compS : Finset ι) (compT : Finset κ) (P : Matrix ι κ ℝ) :
    (∑ i ∈ compS, ∑ j ∈ compT, P i j) + spuriousTransport compS compT P =
      ∑ i, ∑ j, P i j := by
  rw [spuriousTransport_apply]
  have hcomp :
      (∑ i ∈ compS, ∑ j ∈ compT, P i j) =
        ∑ i : ι, ∑ j : κ, if i ∈ compS ∧ j ∈ compT then P i j else 0 := by
    have h1 : ∀ i : ι,
        (∑ j : κ, if i ∈ compS ∧ j ∈ compT then P i j else 0) =
          if i ∈ compS then ∑ j ∈ compT, P i j else 0 := by
      intro i
      by_cases hi : i ∈ compS
      · simp [hi, Finset.sum_ite_mem]
      · simp [hi]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hcomp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : i ∈ compS <;> by_cases hj : j ∈ compT <;> simp [hi, hj]

/-- Inclusion-exclusion identity for `spuriousTransport`, confirming that mass incident to both
non-comparable source and non-comparable target cells is counted once. -/
theorem spuriousTransport_eq_inclusion_exclusion [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (compS : Finset ι) (compT : Finset κ) (P : Matrix ι κ ℝ) :
    spuriousTransport compS compT P =
      (∑ i ∈ compSᶜ, ∑ j, P i j) + (∑ i, ∑ j ∈ compTᶜ, P i j) -
        (∑ i ∈ compSᶜ, ∑ j ∈ compTᶜ, P i j) := by
  have hS : (∑ i ∈ compSᶜ, ∑ j, P i j) = ∑ i : ι, ∑ j : κ, if i ∉ compS then P i j else 0 := by
    have h1 : ∀ i : ι, (∑ j : κ, if i ∉ compS then P i j else 0) =
        if i ∈ compSᶜ then ∑ j, P i j else 0 := by
      intro i; by_cases hi : i ∈ compS <;> simp [hi]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  have hT : (∑ i, ∑ j ∈ compTᶜ, P i j) = ∑ i : ι, ∑ j : κ, if j ∉ compT then P i j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ∀ j : κ, (if j ∉ compT then P i j else 0) =
        if j ∈ compTᶜ then P i j else 0 := by
      intro j; by_cases hj : j ∈ compT <;> simp [hj]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  have hST : (∑ i ∈ compSᶜ, ∑ j ∈ compTᶜ, P i j) =
      ∑ i : ι, ∑ j : κ, if i ∉ compS ∧ j ∉ compT then P i j else 0 := by
    have h1 : ∀ i : ι, (∑ j : κ, if i ∉ compS ∧ j ∉ compT then P i j else 0) =
        if i ∈ compSᶜ then ∑ j ∈ compTᶜ, P i j else 0 := by
      intro i
      by_cases hi : i ∈ compS
      · simp [hi]
      · have h2 : ∀ j : κ, (if j ∉ compT then P i j else 0) =
            if j ∈ compTᶜ then P i j else 0 := by
          intro j; by_cases hj : j ∈ compT <;> simp [hj]
        simp [hi, h2, Finset.sum_ite_mem]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  rw [spuriousTransport_apply, hS, hT, hST, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : i ∈ compS <;> by_cases hj : j ∈ compT <;> simp [hi, hj]

end GeophysicalMetrics

end Papers.arxiv_2605_20030
