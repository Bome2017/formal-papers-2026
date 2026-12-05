module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Caldas, Ruben Belo, Cláudia
   Soares, "AdamX: Cosine similarity meets gradient descent", arXiv:2609.11867 (v1),
   https://arxiv.org/abs/2609.11867. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11867.OneStep
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Regret Guarantees for AdamX-OCO

Formalization of Section 3 (`samplepaper.tex:492-633`) of Caldas–Belo–Soares,
*AdamX: Cosine similarity meets gradient descent* (`arXiv:2609.11867v1`):

1. **Coarse diagonal preconditioner and step-size envelope bounds** (`samplepaper.tex:502,555-561`):
   `ocoSecondMoment_le`, `ocoSecondMomentHat_le`, `ocoSecondMomentMax_le`,
   `ocoMetricDiagH_mem_Icc`, `ocoStepEnvelope_ge_inv_sqrt`, `ocoStepEnvelope_le_inv_sqrt`,
   and `sum_inv_sqrt_le_two_sqrt`.
2. **Theorem 1 — Convex OCO regret** (`samplepaper.tex:492-576`):
   - First bound (`convex_oco_regret_metric_bound`, `samplepaper.tex:495-501`):
     `R_T(u) ≤ (D_∞^2 / (2 q_T)) ∑_i H_{T,i} + (1 / 2) ∑_{t=1}^T q_t ∑_i g_{t,i}^2 / H_{t,i}`.
   - Second explicit `O(√T)` bound (`convex_oco_regret_explicit_bound`, `samplepaper.tex:503-509`):
     `R_T(u) ≤ (d D_∞^2 (G_∞ + ε) / (2 η e^{-λ})) √T + (η e^λ d G_∞^2 / ε) √T`.
   - Uniform `O(√T)` constant (`convex_oco_regret_le_const_mul_sqrt`) and asymptotic
     `R_T(u) = O(√T)` (`convex_oco_regret_isBigO`, `samplepaper.tex:512`).
3. **Remark 1 — Effect of the alignment parameter** (`samplepaper.tex:578-580`):
   `alignment_constant_factorization` and `alignment_constant_mono`.
4. **Proposition 1 — Variation-dependent regret with raw alignment** (`samplepaper.tex:596-608`):
   `ocoRawStepSize`, `ocoRawMetricDiagA`, `ocoRawIterate`, and
   `variation_dependent_regret_raw_alignment` in terms of `(A_t - A_{t-1})_+`.
5. **Momentum decomposition and `ℓ_1` bias bound** (`samplepaper.tex:612-633`):
   `inner_subgrad_momentum_decomp` and `sum_momentum_bias_le_l1`.
6. **Non-degenerate intended-domain sanity witness**: `nonvacuity_oco_witness_1d`.

## Main declarations

- `Papers.arxiv_2609_11867.ocoMetricDiagH_mem_Icc`,
  `Papers.arxiv_2609_11867.ocoStepEnvelope_ge_inv_sqrt`,
  `Papers.arxiv_2609_11867.ocoStepEnvelope_le_inv_sqrt`.
- `Papers.arxiv_2609_11867.convex_oco_regret_metric_bound`,
  `Papers.arxiv_2609_11867.convex_oco_regret_explicit_bound`,
  `Papers.arxiv_2609_11867.convex_oco_regret_le_const_mul_sqrt`,
  `Papers.arxiv_2609_11867.convex_oco_regret_isBigO`,
  `Papers.arxiv_2609_11867.alignment_constant_factorization`,
  `Papers.arxiv_2609_11867.alignment_constant_mono`.
- `Papers.arxiv_2609_11867.ocoRawStepSize`,
  `Papers.arxiv_2609_11867.ocoRawMetricDiagA`,
  `Papers.arxiv_2609_11867.ocoRawIterate`,
  `Papers.arxiv_2609_11867.variation_dependent_regret_raw_alignment`.
- `Papers.arxiv_2609_11867.inner_subgrad_momentum_decomp`,
  `Papers.arxiv_2609_11867.sum_momentum_bias_le_l1`.
- `Papers.arxiv_2609_11867.nonvacuity_oco_witness_1d`.

## Source correspondence

- `samplepaper.tex:492-576` (Theorem 1): `ocoMetricDiagH_mem_Icc`,
  `ocoStepEnvelope_ge_inv_sqrt`, `ocoStepEnvelope_le_inv_sqrt`, `sum_inv_sqrt_le_two_sqrt`,
  `convex_oco_regret_metric_bound`, `convex_oco_regret_explicit_bound`,
  `convex_oco_regret_le_const_mul_sqrt`, `convex_oco_regret_isBigO`.
- `samplepaper.tex:578-580` (Remark 1): `alignment_constant_factorization`,
  `alignment_constant_mono`.
- `samplepaper.tex:586-608` (Proposition 1): `ocoRawStepSize`, `ocoRawMetricDiagA`,
  `ocoRawIterate`, `variation_dependent_regret_raw_alignment`.
- `samplepaper.tex:619-631`: `inner_subgrad_momentum_decomp`, `sum_momentum_bias_le_l1`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2609_11867

private lemma finset_Icc_one_succ (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-! ### 1. Second-Moment and Diagonal Preconditioner Bounds under Assumption 1 -/

section CoarseBounds

variable {d : ℕ}

/-- Nonnegativity of `ocoSecondMoment cfg g t i` when `0 ≤ cfg.beta2` and `cfg.beta2 ≤ 1`. -/
theorem ocoSecondMoment_nonneg (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hβ0 : 0 ≤ cfg.beta2) (hβ1 : cfg.beta2 ≤ 1)
    (t : ℕ) (i : Fin d) :
    0 ≤ ocoSecondMoment cfg g t i := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [ocoSecondMoment_succ]
    exact add_nonneg (mul_nonneg hβ0 ih) (mul_nonneg (sub_nonneg.mpr hβ1) (sq_nonneg _))

/-- Geometric-series bound `v_{t,i} ≤ (1 - β_2^t) G_∞^2` under `‖g_s‖_∞ ≤ G_∞` (`1 ≤ s ≤ T`)
(`samplepaper.tex:561`). -/
theorem ocoSecondMoment_le (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hβ0 : 0 ≤ cfg.beta2) (hβ1 : cfg.beta2 ≤ 1)
    {T : ℕ} {G_inf : ℝ} (hG0 : 0 ≤ G_inf)
    (hg : ∀ s ∈ Finset.Icc 1 T, lInfNorm (g s) ≤ G_inf) :
    ∀ {t : ℕ}, t ≤ T → ∀ i : Fin d,
      ocoSecondMoment cfg g t i ≤ (1 - cfg.beta2 ^ t) * G_inf ^ 2
  | 0, _, _ => by simp
  | m + 1, hm, i => by
    rw [ocoSecondMoment_succ]
    have hmT : m ≤ T := by omega
    have ih := ocoSecondMoment_le cfg g hβ0 hβ1 hG0 hg hmT i
    have hgm1 : lInfNorm (g (m + 1)) ≤ G_inf :=
      hg (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hm⟩)
    have hsq : (g (m + 1) i) ^ 2 ≤ G_inf ^ 2 := by
      have habs : |g (m + 1) i| ≤ G_inf := (abs_apply_le_lInfNorm (g (m + 1)) i).trans hgm1
      have hsq_abs : |g (m + 1) i| ^ 2 ≤ G_inf ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (g (m + 1) i)]) habs
      simpa [sq_abs] using hsq_abs
    have h1 : cfg.beta2 * ocoSecondMoment cfg g m i ≤
        cfg.beta2 * ((1 - cfg.beta2 ^ m) * G_inf ^ 2) :=
      mul_le_mul_of_nonneg_left ih hβ0
    have h2 : (1 - cfg.beta2) * (g (m + 1) i) ^ 2 ≤ (1 - cfg.beta2) * G_inf ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hβ1)
    have hid :
        cfg.beta2 * ((1 - cfg.beta2 ^ m) * G_inf ^ 2) + (1 - cfg.beta2) * G_inf ^ 2 =
          (1 - cfg.beta2 ^ (m + 1)) * G_inf ^ 2 := by
      rw [pow_succ']
      ring
    linarith

/-- Bias-corrected second-moment bound `v̂_{t,i} ≤ G_∞^2` for `1 ≤ t ≤ T`
(`samplepaper.tex:561`). -/
theorem ocoSecondMomentHat_le (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hβ0 : 0 ≤ cfg.beta2) (hβ1 : cfg.beta2 < 1)
    {T : ℕ} {G_inf : ℝ} (hG0 : 0 ≤ G_inf)
    (hg : ∀ s ∈ Finset.Icc 1 T, lInfNorm (g s) ≤ G_inf) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T)
    (i : Fin d) :
    ocoSecondMomentHat cfg g t i ≤ G_inf ^ 2 := by
  rw [ocoSecondMomentHat_def]
  have hden : 0 < 1 - cfg.beta2 ^ t :=
    sub_pos.mpr (pow_lt_one₀ hβ0 hβ1 (by omega))
  rw [div_le_iff₀ hden]
  exact (ocoSecondMoment_le cfg g hβ0 hβ1.le hG0 hg htT i).trans_eq (mul_comm _ _)

/-- Nonnegativity of the monotone second-moment envelope `ṽ_{t,i}` (`samplepaper.tex:307`). -/
theorem ocoSecondMomentMax_nonneg (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    0 ≤ ocoSecondMomentMax cfg g t i :=
  ocoSecondMomentMax_mono cfg g (Nat.zero_le t) i

/-- Upper bound `ṽ_{t,i} ≤ G_∞^2` for `0 ≤ t ≤ T` (`samplepaper.tex:561`). -/
theorem ocoSecondMomentMax_le (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hβ0 : 0 ≤ cfg.beta2) (hβ1 : cfg.beta2 < 1)
    {T : ℕ} {G_inf : ℝ} (hG0 : 0 ≤ G_inf)
    (hg : ∀ s ∈ Finset.Icc 1 T, lInfNorm (g s) ≤ G_inf) :
    ∀ {t : ℕ}, t ≤ T → ∀ i : Fin d, ocoSecondMomentMax cfg g t i ≤ G_inf ^ 2
  | 0, _, _ => by
    rw [ocoSecondMomentMax_zero]
    exact sq_nonneg G_inf
  | m + 1, hm, i => by
    rw [ocoSecondMomentMax_succ]
    refine max_le (ocoSecondMomentMax_le cfg g hβ0 hβ1 hG0 hg (by omega) i) ?_
    exact ocoSecondMomentHat_le cfg g hβ0 hβ1 hG0 hg (by omega) hm i

/-- Two-sided bound `ε ≤ H_{t,i} ≤ G_∞ + ε` on the diagonal preconditioner entries
(`samplepaper.tex:502,561`). -/
theorem ocoMetricDiagH_mem_Icc (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hβ0 : 0 ≤ cfg.beta2) (hβ1 : cfg.beta2 < 1)
    {T : ℕ} {G_inf : ℝ} (hG0 : 0 ≤ G_inf)
    (hg : ∀ s ∈ Finset.Icc 1 T, lInfNorm (g s) ≤ G_inf) {t : ℕ} (htT : t ≤ T) (i : Fin d) :
    ocoMetricDiagH cfg g t i ∈ Icc cfg.eps (G_inf + cfg.eps) := by
  rw [ocoMetricDiagH_def, mem_Icc]
  refine ⟨?_, ?_⟩
  · linarith [Real.sqrt_nonneg (ocoSecondMomentMax cfg g t i)]
  · have hsqrt : Real.sqrt (ocoSecondMomentMax cfg g t i) ≤ G_inf := by
      calc Real.sqrt (ocoSecondMomentMax cfg g t i)
          ≤ Real.sqrt (G_inf ^ 2) :=
            Real.sqrt_le_sqrt (ocoSecondMomentMax_le cfg g hβ0 hβ1 hG0 hg htT i)
        _ = G_inf := Real.sqrt_sq hG0
    linarith

/-- Lower bound `q_T ≥ η e^{-λ} / √T` when `α_t = η / √t` (`samplepaper.tex:557`). -/
theorem ocoStepEnvelope_ge_inv_sqrt (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible) {eta : ℝ} (heta : 0 < eta)
    (halpha : ∀ t : ℕ, 1 ≤ t → cfg.alpha t = eta / Real.sqrt (t : ℝ))
    {T : ℕ} (hT : 1 ≤ T) :
    eta * Real.exp (-cfg.lam) / Real.sqrt (T : ℝ) ≤ ocoStepEnvelope cfg g T := by
  obtain ⟨_, _, _, _, hlam, _, _, hδ⟩ := hcfg
  induction T, hT using Nat.le_induction with
  | base =>
    rw [ocoStepEnvelope_one, ocoAlignment_one, halpha 1 le_rfl, mul_one]
    have hexp : Real.exp (-cfg.lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsqrt1 : 0 < Real.sqrt ((1 : ℕ) : ℝ) := by simp
    refine div_le_div_of_nonneg_right ?_ hsqrt1.le
    nlinarith
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [ocoStepEnvelope_succ_succ]
    refine le_min ?_ ?_
    · refine le_trans ?_ ih
      have hnum : 0 ≤ eta * Real.exp (-cfg.lam) := mul_nonneg heta.le (Real.exp_pos _).le
      have hsq_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsq_le : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt ((m + 2 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m + 1 ≤ m + 2))
      exact div_le_div_of_nonneg_left hnum hsq_pos hsq_le
    · rw [ocoAlignment_succ_succ, halpha (m + 2) (by omega)]
      have hgam := (alignmentMultiplier_mem_Icc hlam hδ (g (m + 2)) (g (m + 1))).1
      have hsq_pos : 0 < Real.sqrt ((m + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgam heta.le) hsq_pos.le

/-- Upper bound `q_t ≤ η e^λ / √t` when `α_t = η / √t` (`samplepaper.tex:559`). -/
theorem ocoStepEnvelope_le_inv_sqrt (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible) {eta : ℝ} (heta : 0 < eta)
    (halpha : ∀ t : ℕ, 1 ≤ t → cfg.alpha t = eta / Real.sqrt (t : ℝ))
    {t : ℕ} (ht : 1 ≤ t) :
    ocoStepEnvelope cfg g t ≤ eta * Real.exp cfg.lam / Real.sqrt (t : ℝ) := by
  obtain ⟨_, _, _, _, hlam, _, _, hδ⟩ := hcfg
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  cases m with
  | zero =>
    rw [ocoStepEnvelope_one, ocoAlignment_one, halpha 1 le_rfl, mul_one]
    have hexp : 1 ≤ Real.exp cfg.lam := Real.one_le_exp hlam
    have hsqrt1 : 0 < Real.sqrt ((1 : ℕ) : ℝ) := by simp
    refine div_le_div_of_nonneg_right ?_ hsqrt1.le
    nlinarith
  | succ r =>
    rw [ocoStepEnvelope_succ_succ]
    refine (min_le_right _ _).trans ?_
    rw [ocoAlignment_succ_succ, halpha (r + 2) (by omega)]
    have hgam := (alignmentMultiplier_mem_Icc hlam hδ (g (r + 2)) (g (r + 1))).2
    have hsq_pos : 0 < Real.sqrt ((r + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgam heta.le) hsq_pos.le

/-- Elementary harmonic square-root inequality `∑_{t=1}^T 1 / √t ≤ 2 √T`
(`samplepaper.tex:571-573`). -/
theorem sum_inv_sqrt_le_two_sqrt (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (t : ℝ)) ≤ 2 * Real.sqrt (T : ℝ) := by
  induction T with
  | zero => simp
  | succ m ih =>
    rw [finset_Icc_one_succ m, Finset.sum_insert (by simp)]
    have hstep :
        1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
          2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
      have hm1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hm_nn : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
      have hm_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
      have hsum_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by linarith
      have hdiff_prod :
          (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
        have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 1 := by
          rw [Real.sq_sqrt (by positivity)]
          push_cast
          ring
        have hsq0 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
        nlinarith
      have hinv1 :
          1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
            1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) :=
        one_div_le_one_div_of_le hsum_pos (by linarith)
      have hinv2 :
          1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) =
            Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) := by
        rw [div_eq_iff hsum_pos.ne']
        exact hdiff_prod.symm
      linarith [show 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
        2 * (1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ))) by ring]
    linarith

end CoarseBounds

/-! ### 2. Telescoping Helpers, Theorem 1 (`samplepaper.tex:492-576`), and Remark 1 -/

section ConvexRegret

variable {d : ℕ}

private lemma sum_Icc_two_succ (m : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 2 (m + 2), f t = (∑ t ∈ Finset.Icc 2 (m + 1), f t) + f (m + 2) := by
  have hset : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

private lemma diagWeightedNormSq_sub_eq (w₁ w₂ : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    diagWeightedNormSq w₂ x - diagWeightedNormSq w₁ x =
      diagWeightedNormSq (fun i ↦ w₂ i - w₁ i) x := by
  simp only [diagWeightedNormSq_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma sum_diagWeightedNormSq_diff_telescoping (a : ℕ → Fin d → ℝ)
    (ha_nn : ∀ {t : ℕ}, 1 ≤ t → ∀ i, 0 ≤ a t i) (θ : ℕ → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T,
        (diagWeightedNormSq (a t) (θ t - u) - diagWeightedNormSq (a t) (θ (t + 1) - u)) ≤
      diagWeightedNormSq (a 1) (θ 1 - u) +
        ∑ t ∈ Finset.Icc 2 T,
          diagWeightedNormSq (fun i ↦ a t i - a (t - 1) i) (θ t - u) := by
  obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, by omega⟩
  have htel : ∀ r : ℕ,
      ∑ t ∈ Finset.Icc 1 (r + 1),
          (diagWeightedNormSq (a t) (θ t - u) - diagWeightedNormSq (a t) (θ (t + 1) - u)) =
        diagWeightedNormSq (a 1) (θ 1 - u) +
          (∑ t ∈ Finset.Icc 2 (r + 1),
            diagWeightedNormSq (fun i ↦ a t i - a (t - 1) i) (θ t - u)) -
          diagWeightedNormSq (a (r + 1)) (θ (r + 2) - u) := by
    intro r
    induction r with
    | zero => simp
    | succ k ih =>
      rw [finset_Icc_one_succ (k + 1), Finset.sum_insert (by simp), ih,
        sum_Icc_two_succ k (fun t ↦ diagWeightedNormSq (fun i ↦ a t i - a (t - 1) i) (θ t - u))]
      have hdiff := diagWeightedNormSq_sub_eq (a (k + 1)) (a (k + 2)) (θ (k + 2) - u)
      simp only [Nat.reduceSubDiff]
      linarith
  rw [htel m]
  linarith [diagWeightedNormSq_nonneg (ha_nn (by omega : 1 ≤ m + 1)) (θ (m + 2) - u)]

/-- **Theorem 1 (first bound, `samplepaper.tex:495-501`)**: under Assumption 1, along Algorithm
2, for every comparator
`u ∈ K` and horizon `T : ℕ`,
`R_T(u) ≤ (D_∞^2 / (2 q_T)) ∑_i H_{T,i} + (1 / 2) ∑_{t=1}^T q_t ∑_i g_{t,i}^2 / H_{t,i}`. -/
theorem convex_oco_regret_metric_bound (cfg : AdamXOCOParams)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (hcfg : cfg.IsAdmissible) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKcp : IsCompact K) (hKcv : Convex ℝ K) {θ₁ : EuclideanSpace ℝ (Fin d)}
    (hθ₁ : θ₁ ∈ K) {T : ℕ} {D_inf G_inf : ℝ}
    (hsub : IsSubgradientSequence K f (ocoIterate cfg g hcfg K θ₁) g T)
    (hbnd : BoundedDomainAndGradients K g T D_inf G_inf)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K) :
    ocoRegret f (ocoIterate cfg g hcfg K θ₁) T u ≤
      D_inf ^ 2 / (2 * ocoStepEnvelope cfg g T) *
          ∑ i : Fin d, ocoMetricDiagH cfg g T i +
        (1 / 2) * ∑ t ∈ Finset.Icc 1 T, ocoStepEnvelope cfg g t *
          ∑ i : Fin d, (g t i) ^ 2 / ocoMetricDiagH cfg g t i := by
  obtain ⟨hD0, _, hdom, _⟩ := hbnd
  cases T with
  | zero =>
    simp only [ocoRegret_def, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty,
      mul_zero, add_zero]
    have hq0 : 0 < ocoStepEnvelope cfg g 0 := ocoStepEnvelope_pos_of_admissible cfg g hcfg 1 le_rfl
    have hH0 : 0 ≤ ∑ i : Fin d, ocoMetricDiagH cfg g 0 i :=
      Finset.sum_nonneg fun i _ ↦ (ocoMetricDiagH_pos cfg g hcfg.2.2.2.1 0 i).le
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) hH0
  | succ m =>
    set T := m + 1
    set θ := ocoIterate cfg g hcfg K θ₁
    have hKne : K.Nonempty := ⟨θ₁, hθ₁⟩
    have hθ_mem : ∀ t : ℕ, θ t ∈ K := ocoIterate_mem cfg g hcfg hKcp hKcv hθ₁
    have hstep1 : ocoRegret f θ T u ≤ ∑ t ∈ Finset.Icc 1 T, ⟪g t, θ t - u⟫_ℝ :=
      ocoRegret_le_sum_inner hsub hu
    have hstep2 :
        ∑ t ∈ Finset.Icc 1 T, ⟪g t, θ t - u⟫_ℝ ≤
          (1 / 2) * ∑ t ∈ Finset.Icc 1 T,
              (diagWeightedNormSq (ocoMetricDiagA cfg g t) (θ t - u) -
                diagWeightedNormSq (ocoMetricDiagA cfg g t) (θ (t + 1) - u)) +
            (1 / 2) * ∑ t ∈ Finset.Icc 1 T,
              diagWeightedNormSq (fun i ↦ (ocoMetricDiagA cfg g t i)⁻¹) (g t) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      exact oneStep_adaptive_proj_bound cfg g hcfg hKne hKcp hKcv θ₁
        (Finset.mem_Icc.mp ht).1 hu
    have htel := sum_diagWeightedNormSq_diff_telescoping
      (fun t ↦ ocoMetricDiagA cfg g t)
      (fun ht i ↦ (ocoMetricDiagA_pos cfg g hcfg ht i).le)
      θ u (by omega : 1 ≤ T)
    have hdom_sq : ∀ (t : ℕ) (i : Fin d), (θ t i - u i) ^ 2 ≤ D_inf ^ 2 := by
      intro t i
      have habs : |θ t i - u i| ≤ D_inf :=
        (abs_apply_le_lInfNorm (θ t - u) i).trans (hdom (θ t) (hθ_mem t) u hu)
      have hsq : |θ t i - u i| ^ 2 ≤ D_inf ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (θ t i - u i)]) habs
      simpa [sq_abs] using hsq
    have hA1 :
        diagWeightedNormSq (ocoMetricDiagA cfg g 1) (θ 1 - u) ≤
          D_inf ^ 2 * ∑ i : Fin d, ocoMetricDiagA cfg g 1 i := by
      rw [diagWeightedNormSq_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hAi : 0 ≤ ocoMetricDiagA cfg g 1 i :=
        (ocoMetricDiagA_pos cfg g hcfg le_rfl i).le
      calc ocoMetricDiagA cfg g 1 i * (θ 1 i - u i) ^ 2
          ≤ ocoMetricDiagA cfg g 1 i * D_inf ^ 2 := mul_le_mul_of_nonneg_left (hdom_sq 1 i) hAi
        _ = D_inf ^ 2 * ocoMetricDiagA cfg g 1 i := mul_comm _ _
    have hA_inc :
        ∑ t ∈ Finset.Icc 2 T,
            diagWeightedNormSq
              (fun i ↦ ocoMetricDiagA cfg g t i - ocoMetricDiagA cfg g (t - 1) i) (θ t - u) ≤
          D_inf ^ 2 * ∑ t ∈ Finset.Icc 2 T,
            ∑ i : Fin d, (ocoMetricDiagA cfg g t i - ocoMetricDiagA cfg g (t - 1) i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
      rw [diagWeightedNormSq_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdiff_nn : 0 ≤ ocoMetricDiagA cfg g t i - ocoMetricDiagA cfg g (t - 1) i :=
        sub_nonneg.mpr (ocoMetricDiagA_mono cfg g hcfg (by omega) (by omega) i)
      calc (ocoMetricDiagA cfg g t i - ocoMetricDiagA cfg g (t - 1) i) * (θ t i - u i) ^ 2
          ≤ (ocoMetricDiagA cfg g t i - ocoMetricDiagA cfg g (t - 1) i) * D_inf ^ 2 :=
            mul_le_mul_of_nonneg_left (hdom_sq t i) hdiff_nn
        _ = D_inf ^ 2 * (ocoMetricDiagA cfg g t i - ocoMetricDiagA cfg g (t - 1) i) :=
            mul_comm _ _
    have hA_tel_sum :
        (∑ i : Fin d, ocoMetricDiagA cfg g 1 i) +
            ∑ t ∈ Finset.Icc 2 T,
              ∑ i : Fin d, (ocoMetricDiagA cfg g t i - ocoMetricDiagA cfg g (t - 1) i) =
          ∑ i : Fin d, ocoMetricDiagA cfg g T i := by
      have hcomm :
          ∑ t ∈ Finset.Icc 2 (m + 1),
              ∑ i : Fin d, (ocoMetricDiagA cfg g t i - ocoMetricDiagA cfg g (t - 1) i) =
            ∑ i : Fin d, ∑ t ∈ Finset.Icc 2 (m + 1),
              (ocoMetricDiagA cfg g t i - ocoMetricDiagA cfg g (t - 1) i) :=
        Finset.sum_comm
      rw [hcomm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htel_i : ∀ r : ℕ,
          ocoMetricDiagA cfg g 1 i +
              ∑ t ∈ Finset.Icc 2 (r + 1),
                (ocoMetricDiagA cfg g t i - ocoMetricDiagA cfg g (t - 1) i) =
            ocoMetricDiagA cfg g (r + 1) i := by
        intro r
        induction r with
        | zero => simp
        | succ k ih =>
          rw [sum_Icc_two_succ k
            (fun t ↦ ocoMetricDiagA cfg g t i - ocoMetricDiagA cfg g (t - 1) i)]
          simp only [Nat.reduceSubDiff]
          linarith
      exact htel_i m
    have hfirst_term :
        (1 / 2) * ∑ t ∈ Finset.Icc 1 T,
            (diagWeightedNormSq (ocoMetricDiagA cfg g t) (θ t - u) -
              diagWeightedNormSq (ocoMetricDiagA cfg g t) (θ (t + 1) - u)) ≤
          D_inf ^ 2 / (2 * ocoStepEnvelope cfg g T) *
            ∑ i : Fin d, ocoMetricDiagH cfg g T i := by
      have hcomb :
          diagWeightedNormSq (ocoMetricDiagA cfg g 1) (θ 1 - u) +
              ∑ t ∈ Finset.Icc 2 T,
                diagWeightedNormSq
                  (fun i ↦ ocoMetricDiagA cfg g t i - ocoMetricDiagA cfg g (t - 1) i) (θ t - u) ≤
            D_inf ^ 2 * ∑ i : Fin d, ocoMetricDiagA cfg g T i := by
        calc diagWeightedNormSq (ocoMetricDiagA cfg g 1) (θ 1 - u) +
              ∑ t ∈ Finset.Icc 2 T,
                diagWeightedNormSq
                  (fun i ↦ ocoMetricDiagA cfg g t i - ocoMetricDiagA cfg g (t - 1) i) (θ t - u)
            ≤ D_inf ^ 2 * ∑ i : Fin d, ocoMetricDiagA cfg g 1 i +
                D_inf ^ 2 * ∑ t ∈ Finset.Icc 2 T,
                  ∑ i : Fin d, (ocoMetricDiagA cfg g t i - ocoMetricDiagA cfg g (t - 1) i) :=
              add_le_add hA1 hA_inc
          _ = D_inf ^ 2 * ((∑ i : Fin d, ocoMetricDiagA cfg g 1 i) +
                ∑ t ∈ Finset.Icc 2 T,
                  ∑ i : Fin d, (ocoMetricDiagA cfg g t i - ocoMetricDiagA cfg g (t - 1) i)) := by
              ring
          _ = D_inf ^ 2 * ∑ i : Fin d, ocoMetricDiagA cfg g T i := by rw [hA_tel_sum]
      have hrew :
          (1 / 2) * (D_inf ^ 2 * ∑ i : Fin d, ocoMetricDiagA cfg g T i) =
            D_inf ^ 2 / (2 * ocoStepEnvelope cfg g T) *
              ∑ i : Fin d, ocoMetricDiagH cfg g T i := by
        simp only [ocoMetricDiagA_def, ← Finset.sum_div]
        ring
      linarith
    have hsecond_term :
        (1 / 2) * ∑ t ∈ Finset.Icc 1 T,
            diagWeightedNormSq (fun i ↦ (ocoMetricDiagA cfg g t i)⁻¹) (g t) =
          (1 / 2) * ∑ t ∈ Finset.Icc 1 T, ocoStepEnvelope cfg g t *
            ∑ i : Fin d, (g t i) ^ 2 / ocoMetricDiagH cfg g t i := by
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [diagWeightedNormSq_def, ocoMetricDiagA_def, inv_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith

/-- **Theorem 1 (explicit `O(√T)` bound, `samplepaper.tex:503-509`)**: under Assumption 1,
running Algorithm 2 with
`α_t = η / √t` (`η > 0`) yields, for every `u ∈ K` and `T : ℕ`,
`R_T(u) ≤ (d D_∞^2 (G_∞ + ε) / (2 η e^{-λ})) √T + (η e^λ d G_∞^2 / ε) √T`. -/
theorem convex_oco_regret_explicit_bound (cfg : AdamXOCOParams)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (hcfg : cfg.IsAdmissible) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKcp : IsCompact K) (hKcv : Convex ℝ K) {θ₁ : EuclideanSpace ℝ (Fin d)}
    (hθ₁ : θ₁ ∈ K) {T : ℕ} {D_inf G_inf eta : ℝ}
    (heta : 0 < eta)
    (halpha : ∀ t : ℕ, 1 ≤ t → cfg.alpha t = eta / Real.sqrt (t : ℝ))
    (hsub : IsSubgradientSequence K f (ocoIterate cfg g hcfg K θ₁) g T)
    (hbnd : BoundedDomainAndGradients K g T D_inf G_inf)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K) :
    ocoRegret f (ocoIterate cfg g hcfg K θ₁) T u ≤
      (d : ℝ) * D_inf ^ 2 * (G_inf + cfg.eps) / (2 * eta * Real.exp (-cfg.lam)) *
          Real.sqrt (T : ℝ) +
        eta * Real.exp cfg.lam * (d : ℝ) * G_inf ^ 2 / cfg.eps * Real.sqrt (T : ℝ) := by
  have h1 := convex_oco_regret_metric_bound cfg f g hcfg hKcp hKcv hθ₁ hsub hbnd hu
  obtain ⟨hD0, hG0, _, hg⟩ := hbnd
  have hβ0 : 0 ≤ cfg.beta2 := hcfg.2.1
  have hβ1 : cfg.beta2 < 1 := hcfg.2.2.1
  have heps : 0 < cfg.eps := hcfg.2.2.2.1
  cases T with
  | zero =>
    simp only [ocoRegret_def, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty,
      Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero, le_rfl]
  | succ m =>
    set T := m + 1
    have hH_bnd : ∀ t ≤ T, ∀ i : Fin d,
        ocoMetricDiagH cfg g t i ∈ Icc cfg.eps (G_inf + cfg.eps) :=
      fun t ht i ↦ ocoMetricDiagH_mem_Icc cfg g hβ0 hβ1 hG0.le hg ht i
    have hsumH :
        ∑ i : Fin d, ocoMetricDiagH cfg g T i ≤ (d : ℝ) * (G_inf + cfg.eps) := by
      calc ∑ i : Fin d, ocoMetricDiagH cfg g T i
          ≤ ∑ _i : Fin d, (G_inf + cfg.eps) :=
            Finset.sum_le_sum fun i _ ↦ (hH_bnd T le_rfl i).2
        _ = (d : ℝ) * (G_inf + cfg.eps) := by simp; ring
    have hqT_ge :
        eta * Real.exp (-cfg.lam) / Real.sqrt (T : ℝ) ≤ ocoStepEnvelope cfg g T :=
      ocoStepEnvelope_ge_inv_sqrt cfg g hcfg heta halpha (by omega)
    have hqT_pos : 0 < eta * Real.exp (-cfg.lam) / Real.sqrt (T : ℝ) :=
      div_pos (mul_pos heta (Real.exp_pos _)) (Real.sqrt_pos.mpr (by positivity))
    have hterm1 :
        D_inf ^ 2 / (2 * ocoStepEnvelope cfg g T) * ∑ i : Fin d, ocoMetricDiagH cfg g T i ≤
          (d : ℝ) * D_inf ^ 2 * (G_inf + cfg.eps) / (2 * eta * Real.exp (-cfg.lam)) *
            Real.sqrt (T : ℝ) := by
      have hdiv_le :
          D_inf ^ 2 / (2 * ocoStepEnvelope cfg g T) ≤
            D_inf ^ 2 / (2 * (eta * Real.exp (-cfg.lam) / Real.sqrt (T : ℝ))) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
      have hsumH_nn : 0 ≤ ∑ i : Fin d, ocoMetricDiagH cfg g T i :=
        Finset.sum_nonneg fun i _ ↦ (ocoMetricDiagH_pos cfg g heps T i).le
      calc D_inf ^ 2 / (2 * ocoStepEnvelope cfg g T) * ∑ i : Fin d, ocoMetricDiagH cfg g T i
          ≤ D_inf ^ 2 / (2 * (eta * Real.exp (-cfg.lam) / Real.sqrt (T : ℝ))) *
              ((d : ℝ) * (G_inf + cfg.eps)) :=
            mul_le_mul hdiv_le hsumH hsumH_nn (div_nonneg (sq_nonneg _) (by linarith))
        _ = (d : ℝ) * D_inf ^ 2 * (G_inf + cfg.eps) / (2 * eta * Real.exp (-cfg.lam)) *
              Real.sqrt (T : ℝ) := by
            have hsq_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hsq_ne]
    have hterm2 :
        (1 / 2) * ∑ t ∈ Finset.Icc 1 T, ocoStepEnvelope cfg g t *
            ∑ i : Fin d, (g t i) ^ 2 / ocoMetricDiagH cfg g t i ≤
          eta * Real.exp cfg.lam * (d : ℝ) * G_inf ^ 2 / cfg.eps * Real.sqrt (T : ℝ) := by
      have hround : ∀ t ∈ Finset.Icc 1 T,
          ocoStepEnvelope cfg g t * ∑ i : Fin d, (g t i) ^ 2 / ocoMetricDiagH cfg g t i ≤
            (eta * Real.exp cfg.lam * (d : ℝ) * G_inf ^ 2 / cfg.eps) *
              (1 / Real.sqrt (t : ℝ)) := by
        intro t ht
        obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
        have hqt := ocoStepEnvelope_le_inv_sqrt cfg g hcfg heta halpha ht1
        have hqt_nn : 0 ≤ ocoStepEnvelope cfg g t :=
          (ocoStepEnvelope_pos_of_admissible cfg g hcfg t ht1).le
        have hgt := hg t ht
        have hsum_i :
            ∑ i : Fin d, (g t i) ^ 2 / ocoMetricDiagH cfg g t i ≤
              (d : ℝ) * G_inf ^ 2 / cfg.eps := by
          calc ∑ i : Fin d, (g t i) ^ 2 / ocoMetricDiagH cfg g t i
              ≤ ∑ _i : Fin d, (G_inf ^ 2 / cfg.eps) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have habs : |g t i| ≤ G_inf := (abs_apply_le_lInfNorm (g t) i).trans hgt
                have hgsq : (g t i) ^ 2 ≤ G_inf ^ 2 := by
                  have hsq_abs : |g t i| ^ 2 ≤ G_inf ^ 2 :=
                    sq_le_sq' (by linarith [abs_nonneg (g t i)]) habs
                  simpa [sq_abs] using hsq_abs
                exact div_le_div₀ (sq_nonneg _) hgsq heps (hH_bnd t htT i).1
            _ = (d : ℝ) * G_inf ^ 2 / cfg.eps := by
                simp
                ring
        have hsum_i_nn : 0 ≤ ∑ i : Fin d, (g t i) ^ 2 / ocoMetricDiagH cfg g t i :=
          Finset.sum_nonneg fun i _ ↦
            div_nonneg (sq_nonneg _) (ocoMetricDiagH_pos cfg g heps t i).le
        calc ocoStepEnvelope cfg g t * ∑ i : Fin d, (g t i) ^ 2 / ocoMetricDiagH cfg g t i
            ≤ (eta * Real.exp cfg.lam / Real.sqrt (t : ℝ)) * ((d : ℝ) * G_inf ^ 2 / cfg.eps) :=
              mul_le_mul hqt hsum_i hsum_i_nn
                (div_nonneg (mul_nonneg heta.le (Real.exp_pos _).le) (Real.sqrt_nonneg _))
          _ = (eta * Real.exp cfg.lam * (d : ℝ) * G_inf ^ 2 / cfg.eps) *
                (1 / Real.sqrt (t : ℝ)) := by ring
      have hsum_rounds :
          ∑ t ∈ Finset.Icc 1 T, ocoStepEnvelope cfg g t *
              ∑ i : Fin d, (g t i) ^ 2 / ocoMetricDiagH cfg g t i ≤
            (eta * Real.exp cfg.lam * (d : ℝ) * G_inf ^ 2 / cfg.eps) *
              (2 * Real.sqrt (T : ℝ)) := by
        calc ∑ t ∈ Finset.Icc 1 T, ocoStepEnvelope cfg g t *
                ∑ i : Fin d, (g t i) ^ 2 / ocoMetricDiagH cfg g t i
            ≤ ∑ t ∈ Finset.Icc 1 T,
                (eta * Real.exp cfg.lam * (d : ℝ) * G_inf ^ 2 / cfg.eps) *
                  (1 / Real.sqrt (t : ℝ)) := Finset.sum_le_sum hround
          _ = (eta * Real.exp cfg.lam * (d : ℝ) * G_inf ^ 2 / cfg.eps) *
                ∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (t : ℝ)) := by rw [← Finset.mul_sum]
          _ ≤ (eta * Real.exp cfg.lam * (d : ℝ) * G_inf ^ 2 / cfg.eps) *
                (2 * Real.sqrt (T : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_two_sqrt T) (by positivity)
      linarith
    linarith

/-- Uniform `O(√T)` regret constant under uniform subgradient and boundedness assumptions
(`samplepaper.tex:512`). -/
theorem convex_oco_regret_le_const_mul_sqrt (cfg : AdamXOCOParams)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (hcfg : cfg.IsAdmissible) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKcp : IsCompact K) (hKcv : Convex ℝ K) {θ₁ : EuclideanSpace ℝ (Fin d)}
    (hθ₁ : θ₁ ∈ K) {D_inf G_inf eta : ℝ} (heta : 0 < eta)
    (halpha : ∀ t : ℕ, 1 ≤ t → cfg.alpha t = eta / Real.sqrt (t : ℝ))
    (hsub : ∀ T : ℕ, IsSubgradientSequence K f (ocoIterate cfg g hcfg K θ₁) g T)
    (hbnd : ∀ T : ℕ, BoundedDomainAndGradients K g T D_inf G_inf)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ,
      ocoRegret f (ocoIterate cfg g hcfg K θ₁) T u ≤ C * Real.sqrt (T : ℝ) := by
  let C0 : ℝ :=
    (d : ℝ) * D_inf ^ 2 * (G_inf + cfg.eps) / (2 * eta * Real.exp (-cfg.lam)) +
      eta * Real.exp cfg.lam * (d : ℝ) * G_inf ^ 2 / cfg.eps
  refine ⟨C0 + 1, ?_, fun T ↦ ?_⟩
  · obtain ⟨hD0, hG0, _, _⟩ := hbnd 0
    have heps := hcfg.2.2.2.1
    have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
    linarith
  · have hT := convex_oco_regret_explicit_bound cfg f g hcfg hKcp hKcv hθ₁ heta halpha
      (hsub T) (hbnd T) hu
    have hsq : 0 ≤ Real.sqrt (T : ℝ) := Real.sqrt_nonneg _
    dsimp [C0]
    nlinarith

/-- **Theorem 1 (`R_T(u) = O(√T)`, `samplepaper.tex:512`)**: asymptotic Big-O regret rate of
AdamX-OCO against any comparator `u ∈ K` whose cumulative loss does not exceed the learner's. -/
theorem convex_oco_regret_isBigO (cfg : AdamXOCOParams)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (hcfg : cfg.IsAdmissible) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKcp : IsCompact K) (hKcv : Convex ℝ K) {θ₁ : EuclideanSpace ℝ (Fin d)}
    (hθ₁ : θ₁ ∈ K) {D_inf G_inf eta : ℝ} (heta : 0 < eta)
    (halpha : ∀ t : ℕ, 1 ≤ t → cfg.alpha t = eta / Real.sqrt (t : ℝ))
    (hsub : ∀ T : ℕ, IsSubgradientSequence K f (ocoIterate cfg g hcfg K θ₁) g T)
    (hbnd : ∀ T : ℕ, BoundedDomainAndGradients K g T D_inf G_inf)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K)
    (hcomp : ∀ T : ℕ, 0 ≤ ocoRegret f (ocoIterate cfg g hcfg K θ₁) T u) :
    (fun T : ℕ ↦ ocoRegret f (ocoIterate cfg g hcfg K θ₁) T u) =O[atTop]
      (fun T : ℕ ↦ Real.sqrt (T : ℝ)) := by
  obtain ⟨C, _, hC⟩ := convex_oco_regret_le_const_mul_sqrt cfg f g hcfg hKcp hKcv hθ₁ heta
    halpha hsub hbnd hu
  rw [isBigO_iff]
  refine ⟨C, Eventually.of_forall fun T ↦ ?_⟩
  rw [Real.norm_of_nonneg (hcomp T), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact hC T

/-- **Remark 1 (`samplepaper.tex:578-580`)**: the leading constant in the explicit `O(√T)`
regret bound of Theorem 1 factors linearly in `exp λ`. -/
theorem alignment_constant_factorization (d : ℕ) (D_inf G_inf eps eta lam : ℝ) :
    (d : ℝ) * D_inf ^ 2 * (G_inf + eps) / (2 * eta * Real.exp (-lam)) +
        eta * Real.exp lam * (d : ℝ) * G_inf ^ 2 / eps =
      ((d : ℝ) * D_inf ^ 2 * (G_inf + eps) / (2 * eta) +
          eta * (d : ℝ) * G_inf ^ 2 / eps) * Real.exp lam := by
  rw [Real.exp_neg]
  field_simp

/-- **Remark 1 (`samplepaper.tex:578-580`)**: the explicit regret constant is monotone
non-decreasing in the alignment parameter `λ`. -/
theorem alignment_constant_mono (d : ℕ) {D_inf G_inf eps eta lam₁ lam₂ : ℝ}
    (hG : 0 ≤ G_inf) (heps : 0 < eps) (heta : 0 < eta) (hlam : lam₁ ≤ lam₂) :
    (d : ℝ) * D_inf ^ 2 * (G_inf + eps) / (2 * eta * Real.exp (-lam₁)) +
        eta * Real.exp lam₁ * (d : ℝ) * G_inf ^ 2 / eps ≤
      (d : ℝ) * D_inf ^ 2 * (G_inf + eps) / (2 * eta * Real.exp (-lam₂)) +
        eta * Real.exp lam₂ * (d : ℝ) * G_inf ^ 2 / eps := by
  rw [alignment_constant_factorization, alignment_constant_factorization]
  have hbase :
      0 ≤ (d : ℝ) * D_inf ^ 2 * (G_inf + eps) / (2 * eta) +
        eta * (d : ℝ) * G_inf ^ 2 / eps := by positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlam) hbase

end ConvexRegret

/-! ### 3. Proposition 1: Variation-Dependent Regret with Raw Alignment (`samplepaper.tex:596-608`)
-/

section RawAlignment

variable {d : ℕ}

/-- Raw alignment-scaled step size `r_t = α_t γ_t` (`samplepaper.tex:588`). -/
noncomputable def ocoRawStepSize (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  cfg.alpha t * ocoAlignment cfg g t

/-- Definitional unfolding of `ocoRawStepSize`. -/
theorem ocoRawStepSize_def (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ocoRawStepSize cfg g t = cfg.alpha t * ocoAlignment cfg g t := rfl

/-- Raw effective diagonal metric `A_t = H_t / r_t` without the monotone step-size envelope
(`samplepaper.tex:592`). -/
noncomputable def ocoRawMetricDiagA (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) : ℝ :=
  ocoMetricDiagH cfg g t i / ocoRawStepSize cfg g t

/-- Definitional unfolding of `ocoRawMetricDiagA`. -/
theorem ocoRawMetricDiagA_def (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    ocoRawMetricDiagA cfg g t i = ocoMetricDiagH cfg g t i / ocoRawStepSize cfg g t := rfl

/-- Strict positivity of `ocoRawStepSize cfg g t` for `t ≥ 1` under admissible hyperparameters. -/
theorem ocoRawStepSize_pos (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible) {t : ℕ} (ht : 1 ≤ t) :
    0 < ocoRawStepSize cfg g t := by
  rw [ocoRawStepSize_def]
  have hal : 0 < ocoAlignment cfg g t := by
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    cases m with
    | zero =>
      rw [ocoAlignment_one]
      exact zero_lt_one
    | succ r =>
      rw [ocoAlignment_succ_succ]
      exact alignmentMultiplier_pos _ _ _ _
  exact mul_pos (hcfg.1 t ht) hal

/-- Strict positivity of `ocoRawMetricDiagA cfg g t i` for `t ≥ 1` under admissible
hyperparameters. -/
theorem ocoRawMetricDiagA_pos (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible) {t : ℕ} (ht : 1 ≤ t)
    (i : Fin d) :
    0 < ocoRawMetricDiagA cfg g t i :=
  div_pos (ocoMetricDiagH_pos cfg g hcfg.2.2.2.1 t i) (ocoRawStepSize_pos cfg g hcfg ht)

/-- Iterate sequence generated by AdamX-OCO using the raw step size `r_t = α_t γ_t` instead of
the monotone envelope `q_t` (`samplepaper.tex:586-597`). -/
noncomputable def ocoRawIterate (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible)
    (K : Set (EuclideanSpace ℝ (Fin d))) (θ₁ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ₁
  | 1 => θ₁
  | n + 2 =>
    let t := n + 1
    let a := ocoRawMetricDiagA cfg g t
    have ha : ∀ i, 0 < a i := ocoRawMetricDiagA_pos cfg g hcfg (by omega)
    let θt := ocoRawIterate cfg g hcfg K θ₁ t
    diagWeightedProj a ha K (θt - diagInvVec a (g t))

@[simp, grind =] theorem ocoRawIterate_one (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible)
    (K : Set (EuclideanSpace ℝ (Fin d))) (θ₁ : EuclideanSpace ℝ (Fin d)) :
    ocoRawIterate cfg g hcfg K θ₁ 1 = θ₁ := rfl

@[simp, grind =] theorem ocoRawIterate_succ_succ (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible)
    (K : Set (EuclideanSpace ℝ (Fin d))) (θ₁ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ocoRawIterate cfg g hcfg K θ₁ (n + 2) =
      diagWeightedProj (ocoRawMetricDiagA cfg g (n + 1))
        (ocoRawMetricDiagA_pos cfg g hcfg (by omega)) K
        (ocoRawIterate cfg g hcfg K θ₁ (n + 1) -
          diagInvVec (ocoRawMetricDiagA cfg g (n + 1)) (g (n + 1))) :=
  rfl

/-- **Proposition 1 (`samplepaper.tex:596-608`, Variation-dependent regret with raw alignment)**:
when AdamX-OCO uses the raw step size `r_t = α_t γ_t` (`A_t = H_t / r_t`) instead of the monotone
envelope `q_t`, for every `u ∈ K` and `T : ℕ`,
`R_T(u) ≤ (1 / 2) ‖θ_1 - u‖_{A_1}^2 + (1 / 2) ∑_{t=2}^T ‖θ_t - u‖_{(A_t - A_{t-1})_+}^2 +`
`(1 / 2) ∑_{t=1}^T ‖g_t‖_{A_t⁻¹}^2`. -/
theorem variation_dependent_regret_raw_alignment (cfg : AdamXOCOParams)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (hcfg : cfg.IsAdmissible) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hKcp : IsCompact K) (hKcv : Convex ℝ K)
    (θ₁ : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hsub : IsSubgradientSequence K f (ocoRawIterate cfg g hcfg K θ₁) g T)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K) :
    ocoRegret f (ocoRawIterate cfg g hcfg K θ₁) T u ≤
      (1 / 2) * diagWeightedNormSq (ocoRawMetricDiagA cfg g 1) (θ₁ - u) +
        (1 / 2) * ∑ t ∈ Finset.Icc 2 T,
          diagWeightedNormSq
            (diagPosPart
              (fun i ↦ ocoRawMetricDiagA cfg g t i - ocoRawMetricDiagA cfg g (t - 1) i))
            (ocoRawIterate cfg g hcfg K θ₁ t - u) +
        (1 / 2) * ∑ t ∈ Finset.Icc 1 T,
          diagWeightedNormSq (fun i ↦ (ocoRawMetricDiagA cfg g t i)⁻¹) (g t) := by
  cases T with
  | zero =>
    simp only [ocoRegret_def, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0),
      Finset.Icc_eq_empty_of_lt (by omega : 2 > 0), Finset.sum_empty, mul_zero, add_zero]
    have hnn := diagWeightedNormSq_nonneg
      (fun i ↦ (ocoRawMetricDiagA_pos cfg g hcfg le_rfl i).le) (θ₁ - u)
    linarith
  | succ m =>
    set T := m + 1
    set θ := ocoRawIterate cfg g hcfg K θ₁
    have hstep1 : ocoRegret f θ T u ≤ ∑ t ∈ Finset.Icc 1 T, ⟪g t, θ t - u⟫_ℝ :=
      ocoRegret_le_sum_inner hsub hu
    have hstep2 :
        ∑ t ∈ Finset.Icc 1 T, ⟪g t, θ t - u⟫_ℝ ≤
          (1 / 2) * ∑ t ∈ Finset.Icc 1 T,
              (diagWeightedNormSq (ocoRawMetricDiagA cfg g t) (θ t - u) -
                diagWeightedNormSq (ocoRawMetricDiagA cfg g t) (θ (t + 1) - u)) +
            (1 / 2) * ∑ t ∈ Finset.Icc 1 T,
              diagWeightedNormSq (fun i ↦ (ocoRawMetricDiagA cfg g t i)⁻¹) (g t) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
      change ⟪g (r + 1), θ (r + 1) - u⟫_ℝ ≤
        (1 / 2) *
            (diagWeightedNormSq (ocoRawMetricDiagA cfg g (r + 1)) (θ (r + 1) - u) -
              diagWeightedNormSq (ocoRawMetricDiagA cfg g (r + 1)) (θ (r + 2) - u)) +
          (1 / 2) * diagWeightedNormSq (fun i ↦ (ocoRawMetricDiagA cfg g (r + 1) i)⁻¹) (g (r + 1))
      dsimp only [θ]
      rw [ocoRawIterate_succ_succ]
      exact oneStep_adaptive_proj_bound_general (ocoRawMetricDiagA_pos cfg g hcfg (by omega))
        hKne hKcp hKcv (ocoRawIterate cfg g hcfg K θ₁ (r + 1)) (g (r + 1)) hu
    have htel := sum_diagWeightedNormSq_diff_telescoping
      (fun t ↦ ocoRawMetricDiagA cfg g t)
      (fun ht i ↦ (ocoRawMetricDiagA_pos cfg g hcfg ht i).le)
      θ u (by omega : 1 ≤ T)
    have hpos_part :
        ∑ t ∈ Finset.Icc 2 T,
            diagWeightedNormSq
              (fun i ↦ ocoRawMetricDiagA cfg g t i - ocoRawMetricDiagA cfg g (t - 1) i) (θ t - u) ≤
          ∑ t ∈ Finset.Icc 2 T,
            diagWeightedNormSq
              (diagPosPart
                (fun i ↦ ocoRawMetricDiagA cfg g t i - ocoRawMetricDiagA cfg g (t - 1) i))
              (θ t - u) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      simp only [diagWeightedNormSq_def, diagPosPart_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have hθ1 : θ 1 = θ₁ := rfl
    rw [hθ1] at htel
    linarith

end RawAlignment

/-! ### 4. Momentum Decomposition and `ℓ_1` Bias Bound (`samplepaper.tex:612-633`) -/

section MomentumBias

variable {d : ℕ}

/-- Linear decomposition `⟪g_t, θ_t - u⟫ = ⟪m̂_t, θ_t - u⟫ + ⟪g_t - m̂_t, θ_t - u⟫` isolating the
momentum-bias inner product (`samplepaper.tex:620-624`). -/
theorem inner_subgrad_momentum_decomp (g mHat θ u : EuclideanSpace ℝ (Fin d)) :
    ⟪g, θ - u⟫_ℝ = ⟪mHat, θ - u⟫_ℝ + ⟪g - mHat, θ - u⟫_ℝ := by
  rw [← inner_add_left, add_sub_cancel]

/-- Hölder-type `ℓ_∞`–`ℓ_1` inner product bound `⟪x, y⟫ ≤ ‖y‖_∞ * ‖x‖_1`. -/
theorem inner_le_lInfNorm_mul_l1Norm (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ ≤ lInfNorm y * l1Norm x := by
  rw [PiLp.inner_apply, l1Norm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  calc y i * x i
      ≤ |y i * x i| := le_abs_self _
    _ = |y i| * |x i| := abs_mul _ _
    _ ≤ lInfNorm y * |x i| :=
        mul_le_mul_of_nonneg_right (abs_apply_le_lInfNorm y i) (abs_nonneg _)

/-- Cumulative momentum-bias bound (`samplepaper.tex:628-631`): under bounded `ℓ_∞` domain
diameter `‖θ_t - u‖_∞ ≤ D_∞`,
`∑_{t=1}^T ⟪g_t - m̂_t, θ_t - u⟫ ≤ D_∞ ∑_{t=1}^T ‖g_t - m̂_t‖_1`. -/
theorem sum_momentum_bias_le_l1 {K : Set (EuclideanSpace ℝ (Fin d))}
    {g mHat θ : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ} {D_inf G_inf : ℝ}
    (hbnd : BoundedDomainAndGradients K g T D_inf G_inf)
    (hθ : ∀ t ∈ Finset.Icc 1 T, θ t ∈ K) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K) :
    ∑ t ∈ Finset.Icc 1 T, ⟪g t - mHat t, θ t - u⟫_ℝ ≤
      D_inf * ∑ t ∈ Finset.Icc 1 T, l1Norm (g t - mHat t) := by
  obtain ⟨_, _, hdom, _⟩ := hbnd
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  calc ⟪g t - mHat t, θ t - u⟫_ℝ
      ≤ lInfNorm (θ t - u) * l1Norm (g t - mHat t) :=
        inner_le_lInfNorm_mul_l1Norm (g t - mHat t) (θ t - u)
    _ ≤ D_inf * l1Norm (g t - mHat t) :=
        mul_le_mul_of_nonneg_right (hdom (θ t) (hθ t ht) u hu)
          (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)

end MomentumBias

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-degenerate 1D convex OCO witness on
`K = {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ [-1, 1]}` with linear losses `f_t(x) = x_0`,
constant subgradients `g_t = (1)`, `α_t = 1 / √t`, `β_2 = 1/2`, `ε = 1`, `λ = 1`, `θ_1 = (1)`, and
`u = (-1)`, jointly inhabiting all hypotheses of Theorem 1 (`convex_oco_regret_explicit_bound`)
with `D_∞ = 2` and `G_∞ = 1`. -/
theorem nonvacuity_oco_witness_1d (T : ℕ) :
    ∃ (cfg : AdamXOCOParams) (hcfg : cfg.IsAdmissible)
      (K : Set (EuclideanSpace ℝ (Fin 1)))
      (f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : ℕ → EuclideanSpace ℝ (Fin 1))
      (θ₁ u : EuclideanSpace ℝ (Fin 1)),
      IsCompact K ∧ Convex ℝ K ∧ θ₁ ∈ K ∧ u ∈ K ∧
      (∀ t : ℕ, 1 ≤ t → cfg.alpha t = 1 / Real.sqrt (t : ℝ)) ∧
      IsSubgradientSequence K f (ocoIterate cfg g hcfg K θ₁) g T ∧
      BoundedDomainAndGradients K g T 2 1 := by
  let cfg : AdamXOCOParams :=
    { alpha := fun t ↦ 1 / Real.sqrt (t : ℝ)
      beta2 := 1 / 2
      eps := 1
      lam := 1
      rho := 0
      delta := 0 }
  have hcfg : cfg.IsAdmissible := by
    refine ⟨fun t ht ↦ ?_, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    exact div_pos zero_lt_one (Real.sqrt_pos.mpr ht_pos)
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Icc (-1 : ℝ) 1}
  have hKcl : IsClosed K := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
      (continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))
    exact isClosed_Icc.preimage hcont
  have hKbnd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Finset.univ_unique]
    simp only [Fin.default_eq_zero, Real.norm_eq_abs, Finset.sum_singleton, Real.sqrt_sq_eq_abs]
    have hx0 : x.ofLp 0 ∈ Icc (-1 : ℝ) 1 := hx
    rw [abs_abs]
    exact abs_le.mpr hx0
  have hKcp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKcl hKbnd
  have hKcv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    have hx0 : x.ofLp 0 ∈ Icc (-1 : ℝ) 1 := hx
    have hy0 : y.ofLp 0 ∈ Icc (-1 : ℝ) 1 := hy
    change a * x.ofLp 0 + b * y.ofLp 0 ∈ Icc (-1 : ℝ) 1
    rw [mem_Icc] at hx0 hy0 ⊢
    constructor <;> nlinarith
  let θ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
  have hθ₁ : θ₁ ∈ K := by
    change (1 : ℝ) ∈ Icc (-1 : ℝ) 1
    norm_num
  have hu : u ∈ K := by
    change (-1 : ℝ) ∈ Icc (-1 : ℝ) 1
    norm_num
  let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x.ofLp 0
  let g : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  refine ⟨cfg, hcfg, K, f, g, θ₁, u, hKcp, hKcv, hθ₁, hu, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro t _ v _
    simp [f, g, PiLp.inner_apply]
  · refine ⟨by norm_num, by norm_num, fun x hx y hy ↦ ?_, fun t _ ↦ ?_⟩
    · rw [lInfNorm_le_iff (by norm_num)]
      intro i
      fin_cases i
      have hx0 : x.ofLp 0 ∈ Icc (-1 : ℝ) 1 := hx
      have hy0 : y.ofLp 0 ∈ Icc (-1 : ℝ) 1 := hy
      rw [mem_Icc] at hx0 hy0
      change |x.ofLp 0 - y.ofLp 0| ≤ 2
      rw [abs_le]
      constructor <;> linarith
    · rw [lInfNorm_le_iff (by norm_num)]
      intro i
      fin_cases i
      change |(1 : ℝ)| ≤ 1
      norm_num

end NonVacuity

end Papers.arxiv_2609_11867
