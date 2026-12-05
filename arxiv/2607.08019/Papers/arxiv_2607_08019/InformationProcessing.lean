module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremie Houssineau, Badr-Eddine
   Chérief-Abdellatif, "From Bayes' Rule to Bayes Rules: Optimal Information Processing and
   Axiomatic Foundations Beyond Probability", arXiv:2607.08019,
   https://arxiv.org/abs/2607.08019. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08019.Possibility
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Information Processing: Pointwise Information Conservation and Maxitive Duality

This module formalizes View 1 (Optimal Information Processing) and its probabilistic contrast from
*From Bayes' Rule to Bayes Rules: Optimal Information Processing and Axiomatic Foundations Beyond
Probability* (`arXiv:2607.08019`) under standard Lean axioms:

1. **Canonical pointwise information score (Assumptions A1.1–A1.4 & Proposition 1)**:
   `isPointwiseInfoScore` and `canonical_pointwise_information`, proving that every
   order-consistent, normalized, multiplicatively additive, continuous information score
   $S : (0, 1] \to \mathbb{R}$ has the logarithmic form $S(a) = -k \log a$ for some $k > 0$,
   together with the unit-scale operator `pointwiseInfo`
   ($\mathcal{I}[f](\theta) = -\log f(\theta)$), extended-real score `pointwiseInfoWithTop`, and
   per-factor vs. common-unit scaling identities.
2. **Information imbalance functional and optimal information processing**:
   `possibilisticInfoImbalance` ($\Delta(\mathrm{IPR})(\theta)$), exact equivalence with
   $\log(g(\theta) / \pi_w(\theta \mid y))$, no-creation ($\Delta \succeq 0 \iff g \ge \pi_w$),
   no-loss ($\Delta \preceq 0 \iff g \le \pi_w$), unique exact conservation ($\Delta = 0 \iff g =
   \pi_w$), and a mixed-incomparability witness on `Bool`.
3. **Maxitive Donsker–Varadhan duality**:
   `unshiftedGibbsPartition` ($Z_{\max}$), `dvConsistencyIntegrand`, `maxRelEntropy` ($D_{\max}$),
   the exact identity
   $\Delta_g(\theta) = \log Z_{\max} - (-w\ell(\theta) - \log(g(\theta)/\pi(\theta)))$,
   slack identities $\sup_\theta \Delta_g = D_{\max}(g \,\|\, \pi_w)$ and
   $-\inf_\theta \Delta_g = D_{\max}(\pi_w \,\|\, g)$, and the dual min/max intersection
   characterization of the possibilistic posterior.
4. **Probabilistic Zellner ICP contrast**:
   `zellnerProbInfoLoss`, proving $\Delta_{\mathrm{prob}}(q) = \mathbb{E}_q[-\log L] +
   \mathrm{KL}(q \,\|\, \pi) + \log p(y) = \mathrm{KL}(q \,\|\, \pi_{\mathrm{add}}) \ge 0$,
   uniqueness of zero at the Bayesian posterior `Π₀.tilted (fun θ ↦ Real.log (L θ))`, and its
   variational characterization.

## Main declarations

* `Papers.«arxiv-2607.08019».IsPointwiseInfoScore`,
  `Papers.«arxiv-2607.08019».canonical_pointwise_information`,
  `Papers.«arxiv-2607.08019».pointwiseInfo`,
  `Papers.«arxiv-2607.08019».pointwiseInfoWithTop`.
* `Papers.«arxiv-2607.08019».possibilisticInfoImbalance`,
  `Papers.«arxiv-2607.08019».possibilisticInfoImbalance_eq_log_div`,
  `Papers.«arxiv-2607.08019».possibilisticInfoImbalance_nonneg_iff`,
  `Papers.«arxiv-2607.08019».possibilisticInfoImbalance_nonpos_iff`,
  `Papers.«arxiv-2607.08019».possibilisticInfoImbalance_eq_zero_iff`,
  `Papers.«arxiv-2607.08019».mixed_incomparability_bool_witness`.
* `Papers.«arxiv-2607.08019».unshiftedGibbsPartition`,
  `Papers.«arxiv-2607.08019».dvConsistencyIntegrand`,
  `Papers.«arxiv-2607.08019».maxRelEntropy`,
  `Papers.«arxiv-2607.08019».possibilisticInfoImbalance_eq_log_zMax_sub`,
  `Papers.«arxiv-2607.08019».dv_dual_optimality_iff`.
* `Papers.«arxiv-2607.08019».zellnerProbInfoLoss`,
  `Papers.«arxiv-2607.08019».zellnerProbInfoLoss_eq_toReal_klDiv_tilted`,
  `Papers.«arxiv-2607.08019».zellnerProbInfoLoss_eq_zero_iff`.

## Source correspondence

Reference: `main.tex` (`arXiv:2607.08019`).

* Section 4.1 (`\label{sec:probabilisticIPR}`, lines 198–221) & Appendix C
  (`\label{app:optimal_information_processing}`, lines 554–642): `zellnerProbInfoLoss`,
  `zellnerProbInfoLoss_eq_toReal_klDiv_tilted`, `zellnerProbInfoLoss_nonneg`,
  `zellnerProbInfoLoss_eq_zero_iff`, `zellner_variational_optimality_iff`.
* Section 4.2 (`Assumptions A1.1–A1.4`, `\label{prop:canonical_pointwise_information}`,
  `\label{eq:BayesByCombination}`, lines 223–362) & Appendix A (line 497):
  `IsPointwiseInfoScore`, `canonical_pointwise_information`, `pointwiseInfo`,
  `pointwiseInfoScaled`, `pointwiseInfoWithTop`, `possibilisticInfoImbalance`,
  `possibilisticInfoImbalance_eq_log_div`, `possibilisticInfoImbalance_nonneg_iff`,
  `possibilisticInfoImbalance_nonpos_iff`, `possibilisticInfoImbalance_eq_zero_iff`,
  `mixed_incomparability_bool_witness`.
* Section 4.3 (`\label{sec:dual-guarantees}`, lines 364–374) & Appendix C (lines 643–653):
  `unshiftedGibbsPartition`, `dvConsistencyIntegrand`, `maxRelEntropy`,
  `possibilisticInfoImbalance_eq_log_zMax_sub`, `sSup_possibilisticInfoImbalance_eq_maxRelEntropy`,
  `neg_sInf_possibilisticInfoImbalance_eq_maxRelEntropy`, `dv_lowerBound_optimality_iff`,
  `dv_upperBound_optimality_iff`, `dv_dual_optimality_iff`.

-/

@[expose] public section

open Filter MeasureTheory InformationTheory Set
open scoped ENNReal NNReal Topology Pointwise

namespace Papers.arxiv_2607_08019

/-! ### 1. Cauchy functional equation helpers and Proposition 1 (canonical pointwise information) -/

section CauchyAndPointwiseInfo

private lemma additive_nsmul_of_nonneg {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hadd : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    f (n * x) = n * f x := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
    rw [Nat.cast_succ, add_mul, one_mul, hadd hnx hx, ih, add_mul, one_mul]

private lemma additive_nat_of_nonneg {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hadd : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y) (n : ℕ) :
    f n = n * f 1 := by
  simpa using additive_nsmul_of_nonneg h0 hadd n zero_le_one

private lemma additive_rat_of_nonneg {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hadd : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y) {q : ℚ} (hq : 0 ≤ q) :
    f q = f 1 * q := by
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnum
  have hden_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
  have hq_rat : q = (m : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q, hm, Int.cast_natCast]
  have hq_eq : (q : ℝ) = (m : ℝ) / (q.den : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (Rat.cast : ℚ → ℝ) hq_rat
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq
  have hmul : (q.den : ℝ) * (q : ℝ) = (m : ℝ) := by rw [hq_eq]; field_simp [hden_pos.ne']
  have h1 : (q.den : ℝ) * f q = f m := by
    rw [← additive_nsmul_of_nonneg h0 hadd q.den hq_nonneg, hmul]
  rw [additive_nat_of_nonneg h0 hadd m] at h1
  calc f q = ((q.den : ℝ) * f q) / (q.den : ℝ) := by field_simp [hden_pos.ne']
    _ = ((m : ℝ) * f 1) / (q.den : ℝ) := by rw [h1]
    _ = f 1 * ((m : ℝ) / (q.den : ℝ)) := by ring
    _ = f 1 * q := by rw [← hq_eq]

/-- Every additive, strictly increasing map `f : [0, ∞) → ℝ` with `f 0 = 0` is linear:
`f x = f 1 * x` for all `0 ≤ x`. -/
theorem additive_strictMono_eq_mul_of_nonneg {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hadd : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y)
    (hmono : StrictMonoOn f (Set.Ici 0)) {x : ℝ} (hx : 0 ≤ x) : f x = f 1 * x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [h0]
  have hk_pos : 0 < f 1 := by
    simpa [h0] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one
  refine le_antisymm ?_ ?_
  · by_contra hgt; push Not at hgt
    obtain ⟨q, hxq, hq_lt⟩ := exists_rat_btwn (show x < f x / f 1 by rwa [lt_div_iff₀' hk_pos])
    have hq_pos : (0 : ℝ) < q := hx_pos.trans hxq
    have hq_nonneg : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp hq_pos.le
    have hfq : f q < f x := by
      rw [additive_rat_of_nonneg h0 hadd hq_nonneg]; exact (lt_div_iff₀' hk_pos).mp hq_lt
    exact not_lt_of_gt
      (hmono (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hq_pos.le) hxq) hfq
  · by_contra hlt; push Not at hlt
    obtain ⟨q, hlt_q, hqx⟩ := exists_rat_btwn (show f x / f 1 < x by rwa [div_lt_iff₀' hk_pos])
    by_cases hq_nonneg : (0 : ℝ) ≤ q
    · have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp hq_nonneg
      have hfq : f x < f q := by
        rw [additive_rat_of_nonneg h0 hadd hq0]; exact (div_lt_iff₀' hk_pos).mp hlt_q
      exact not_lt_of_gt
        (hmono (Set.mem_Ici.mpr hq_nonneg) (Set.mem_Ici.mpr hx) hqx) hfq
    · push Not at hq_nonneg
      have hfx_pos : 0 < f x := by
        simpa [h0] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx_pos
      have : f x / f 1 < 0 := hlt_q.trans hq_nonneg
      linarith [div_pos hfx_pos hk_pos]

/-- Every additive, strictly antitone function `f : ℝ → ℝ` has the form `f x = -w * x` for some
`w > 0`. -/
theorem additive_strictAnti_eq_neg_mul {f : ℝ → ℝ}
    (hadd : ∀ x y : ℝ, f (x + y) = f x + f y) (hanti : StrictAnti f) :
    ∃ w : ℝ, 0 < w ∧ ∀ x : ℝ, f x = -w * x := by
  have h0 : f 0 = 0 := by have h := hadd 0 0; rw [add_zero] at h; linarith
  have hneg : ∀ x : ℝ, f (-x) = -f x := fun x ↦ by
    have := hadd x (-x); rw [add_neg_cancel, h0] at this; linarith
  let g : ℝ → ℝ := fun x ↦ -f x
  have hg0 : g 0 = 0 := by simp [g, h0]
  have hgadd : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → g (x + y) = g x + g y := fun _ _ ↦ by
    simp [g, hadd]; ring
  have hgmono : StrictMonoOn g (Set.Ici 0) := fun _ _ _ _ hxy ↦ neg_lt_neg (hanti hxy)
  refine ⟨g 1, ?_, fun x ↦ ?_⟩
  · simpa [hg0] using hgmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one
  · rcases le_total 0 x with hx | hx
    · have hgx := additive_strictMono_eq_mul_of_nonneg hg0 hgadd hgmono hx
      have : f x = -g x := by simp [g]
      rw [this, hgx]; ring
    · have hgx := additive_strictMono_eq_mul_of_nonneg hg0 hgadd hgmono (neg_nonneg.mpr hx)
      have : f x = g (-x) := by simp [g, hneg]
      rw [this, hgx]; ring

/-- Assumptions A1.1–A1.4 characterizing a scalar pointwise information score `S : (0, 1] → ℝ`:
order-consistency (`StrictAntiOn S (0, 1]`), normalisation (`S 1 = 0`), additivity under
independent product conjunction (`S (a * b) = S a + S b`), and continuity on `(0, 1]`. -/
structure IsPointwiseInfoScore (S : ℝ → ℝ) : Prop where
  /-- A1.1 (`Order-consistency`): higher possibility yields strictly lower information score. -/
  strictAnti : StrictAntiOn S (Set.Ioc 0 1)
  /-- A1.2 (`Normalisation`): total ignorance `1` carries zero information. -/
  map_one : S 1 = 0
  /-- A1.3 (`Additivity under independent conjunction`): `S (a * b) = S a + S b` on `(0, 1]`. -/
  map_mul : ∀ {a b : ℝ}, a ∈ Set.Ioc 0 1 → b ∈ Set.Ioc 0 1 → S (a * b) = S a + S b
  /-- A1.4 (`Regularity`): `S` is continuous on `(0, 1]`. -/
  continuousOn : ContinuousOn S (Set.Ioc 0 1)

/-- **Proposition 1 (`prop:canonical_pointwise_information`)**: under Assumptions A1.1–A1.4, there
exists `k > 0` such that `S a = -k * Real.log a` for every `a ∈ (0, 1]`. -/
theorem canonical_pointwise_information {S : ℝ → ℝ} (hS : IsPointwiseInfoScore S) :
    ∃ k : ℝ, 0 < k ∧ ∀ a ∈ Set.Ioc 0 1, S a = -k * Real.log a := by
  let f : ℝ → ℝ := fun t ↦ S (Real.exp (-t))
  have hexp_mem : ∀ {t : ℝ}, 0 ≤ t → Real.exp (-t) ∈ Set.Ioc 0 1 := fun ht ↦
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  have hf0 : f 0 = 0 := by simp [f, hS.map_one]
  have hfadd : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → 0 ≤ t₂ → f (t₁ + t₂) = f t₁ + f t₂ := fun ht₁ ht₂ ↦ by
    simp only [f, neg_add, Real.exp_add]
    exact hS.map_mul (hexp_mem ht₁) (hexp_mem ht₂)
  have hfmono : StrictMonoOn f (Set.Ici 0) := fun t₁ ht₁ t₂ ht₂ ht ↦
    hS.strictAnti (hexp_mem ht₂) (hexp_mem ht₁) (Real.exp_lt_exp.mpr (neg_lt_neg ht))
  refine ⟨f 1, ?_, fun a ha ↦ ?_⟩
  · simpa [hf0] using hfmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one
  · have hlog_nonneg : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha.1.le ha.2)
    have hfa : f (-Real.log a) = S a := by
      simp only [f, neg_neg, Real.exp_log ha.1]
    rw [← hfa, additive_strictMono_eq_mul_of_nonneg hf0 hfadd hfmono hlog_nonneg]; ring

section PointwiseOperator
variable {Θ Θ' : Type*}

/-- Canonical unit-scale (`k = 1`) pointwise information score `ℐ[f](θ) = -log (f θ)`. -/
noncomputable def pointwiseInfo (f : Θ → ℝ) (θ : Θ) : ℝ := -Real.log (f θ)
/-- Function-level unfolding of `pointwiseInfo`. -/
theorem pointwiseInfo_def (f : Θ → ℝ) : pointwiseInfo f = fun θ ↦ -Real.log (f θ) := rfl
/-- Pointwise evaluation of `pointwiseInfo`. -/
@[simp, grind =] theorem pointwiseInfo_apply (f : Θ → ℝ) (θ : Θ) :
    pointwiseInfo f θ = -Real.log (f θ) := rfl
/-- Pointwise nonnegativity `0 ≤ pointwiseInfo f θ` when `f θ ∈ (0, 1]`. -/
theorem pointwiseInfo_nonneg {f : Θ → ℝ} {θ : Θ} (h0 : 0 < f θ) (h1 : f θ ≤ 1) :
    0 ≤ pointwiseInfo f θ := neg_nonneg.mpr (Real.log_nonpos h0.le h1)
/-- Total ignorance `ignorancePossibility Θ` carries identically zero information. -/
theorem pointwiseInfo_ignorancePossibility (Θ : Type*) (θ : Θ) :
    pointwiseInfo (ignorancePossibility Θ) θ = 0 := by simp [pointwiseInfo_apply]
/-- Additivity of `pointwiseInfo` under independent product conjunction `(f₁ ⊗ f₂)(θ, θ')`. -/
theorem pointwiseInfo_productPossibility {f₁ : Θ → ℝ} {f₂ : Θ' → ℝ} {p : Θ × Θ'}
    (h₁ : 0 < f₁ p.1) (h₂ : 0 < f₂ p.2) :
    pointwiseInfo (productPossibility f₁ f₂) p = pointwiseInfo f₁ p.1 + pointwiseInfo f₂ p.2 := by
  simp only [pointwiseInfo_apply, productPossibility_apply, Real.log_mul h₁.ne' h₂.ne']; ring
/-- Power tempering scales pointwise information linearly: `ℐ[f^w](θ) = w * ℐ[f](θ)` for `f θ > 0`.
-/
theorem pointwiseInfo_temperPossibility {f : Θ → ℝ} {θ : Θ} (hf : 0 < f θ) (w : ℝ) :
    pointwiseInfo (temperPossibility w f) θ = w * pointwiseInfo f θ := by
  simp only [pointwiseInfo_apply, temperPossibility_apply, Real.log_rpow hf]; ring
/-- Pointwise information of tempered loss evidence: `ℐ[h_y^w](θ) = w * (ℓ θ - lossInf ℓ)`. -/
theorem pointwiseInfo_temperedEvidence (w : ℝ) (ℓ : Θ → ℝ) (θ : Θ) :
    pointwiseInfo (temperedEvidence w ℓ) θ = w * (ℓ θ - lossInf ℓ) := by
  simp only [pointwiseInfo_apply, temperedEvidence_apply, Real.log_exp]; ring
/-- Pointwise information of a regulariser prior: `ℐ[regulariserPrior R β](θ) = β * R θ`. -/
theorem pointwiseInfo_regulariserPrior (R : Θ → ℝ) (β : ℝ) (θ : Θ) :
    pointwiseInfo (regulariserPrior R β) θ = β * R θ := by
  simp only [pointwiseInfo_apply, regulariserPrior_apply, Real.log_exp]; ring

/-- Scaled pointwise information score `ℐ_k[f](θ) = -k * log (f θ)` with unit constant `k`. -/
noncomputable def pointwiseInfoScaled (k : ℝ) (f : Θ → ℝ) (θ : Θ) : ℝ := -k * Real.log (f θ)
/-- Definitional unfolding of `pointwiseInfoScaled`. -/
theorem pointwiseInfoScaled_def (k : ℝ) (f : Θ → ℝ) :
    pointwiseInfoScaled k f = fun θ ↦ -k * Real.log (f θ) := rfl
/-- Per-factor information constants `(k_π, k_L)` equal unit-scale information of `(π^{k_π},
h_y^{k_L})` (Appendix A, line 497). -/
theorem pointwiseInfoScaled_add_eq {π : Θ → ℝ} {θ : Θ} (hπ : 0 < π θ) (kπ kL : ℝ) (ℓ : Θ → ℝ) :
    pointwiseInfoScaled kπ π θ + pointwiseInfoScaled kL (relativeEvidence ℓ) θ =
      pointwiseInfo (temperPossibility kπ π) θ + pointwiseInfo (temperedEvidence kL ℓ) θ := by
  simp only [pointwiseInfoScaled, pointwiseInfo_apply, temperPossibility_apply,
    relativeEvidence_apply, temperedEvidence_apply, Real.log_rpow hπ, Real.log_exp]; ring

/-- Extended-real pointwise information score in `WithTop ℝ`, sending `f θ ≤ 0` to `⊤`
(`+∞`). -/
noncomputable def pointwiseInfoWithTop (f : Θ → ℝ) (θ : Θ) : WithTop ℝ :=
  if f θ ≤ 0 then ⊤ else ((-Real.log (f θ) : ℝ) : WithTop ℝ)
/-- On strictly positive values `0 < f θ`, `pointwiseInfoWithTop f θ` coerces `pointwiseInfo f θ`.
-/
theorem pointwiseInfoWithTop_of_pos {f : Θ → ℝ} {θ : Θ} (hf : 0 < f θ) :
    pointwiseInfoWithTop f θ = (pointwiseInfo f θ : WithTop ℝ) := by
  simp [pointwiseInfoWithTop, not_le.mpr hf, pointwiseInfo_apply]
/-- At impossible parameter values `f θ ≤ 0`, `pointwiseInfoWithTop f θ = ⊤`. -/
theorem pointwiseInfoWithTop_of_nonpos {f : Θ → ℝ} {θ : Θ} (hf : f θ ≤ 0) :
    pointwiseInfoWithTop f θ = ⊤ := by
  simp [pointwiseInfoWithTop, hf]

end PointwiseOperator
end CauchyAndPointwiseInfo

/-! ### 2. Information imbalance functional `Δ(IPR)` and optimal information processing -/

section InfoImbalance
variable {Θ : Type*}

/-- Pointwise information imbalance functional
`Δ(IPR)(θ) = (ℐ[π](θ) + ℐ[L](θ)) - (ℐ[g](θ) + ℐ[c(y)])` comparing input and output information.
-/
noncomputable def possibilisticInfoImbalance (π L g : Θ → ℝ) (θ : Θ) : ℝ :=
  (pointwiseInfo π θ + pointwiseInfo L θ) -
    (pointwiseInfo g θ + pointwiseInfo (fun _ ↦ possibilisticConsistency π L) θ)
/-- Function-level unfolding of `possibilisticInfoImbalance`. -/
theorem possibilisticInfoImbalance_def (π L g : Θ → ℝ) :
    possibilisticInfoImbalance π L g = fun θ ↦
      (pointwiseInfo π θ + pointwiseInfo L θ) -
        (pointwiseInfo g θ + pointwiseInfo (fun _ ↦ possibilisticConsistency π L) θ) := rfl
/-- Pointwise evaluation of `possibilisticInfoImbalance`. -/
@[simp, grind =] theorem possibilisticInfoImbalance_apply (π L g : Θ → ℝ) (θ : Θ) :
    possibilisticInfoImbalance π L g θ =
      (pointwiseInfo π θ + pointwiseInfo L θ) -
        (pointwiseInfo g θ + pointwiseInfo (fun _ ↦ possibilisticConsistency π L) θ) := rfl

/-- Explicit logarithmic expansion of `possibilisticInfoImbalance` for tempered loss evidence
`L = temperedEvidence w ℓ` (equation (6) in `main.tex`). -/
theorem possibilisticInfoImbalance_temperedEvidence_apply (π ℓ g : Θ → ℝ) (w : ℝ) (θ : Θ) :
    possibilisticInfoImbalance π (temperedEvidence w ℓ) g θ =
      -Real.log (π θ) + w * (ℓ θ - lossInf ℓ) + Real.log (g θ) +
        Real.log (possibilisticConsistency π (temperedEvidence w ℓ)) := by
  rw [possibilisticInfoImbalance_apply, pointwiseInfo_temperedEvidence, pointwiseInfo_apply,
    pointwiseInfo_apply, pointwiseInfo_apply]
  ring

/-- Fundamental log-ratio identity: on positive values, `Δ(IPR)(θ) = log(g(θ) / π(θ | y))`. -/
theorem possibilisticInfoImbalance_eq_log_div {π L g : Θ → ℝ} {θ : Θ}
    (hπ : 0 < π θ) (hL : 0 < L θ) (hg : 0 < g θ) (hc : 0 < possibilisticConsistency π L) :
    possibilisticInfoImbalance π L g θ = Real.log (g θ / maxBayesUpdate π L θ) := by
  have hpost : 0 < maxBayesUpdate π L θ := div_pos (mul_pos hπ hL) hc
  simp only [possibilisticInfoImbalance_apply, pointwiseInfo_apply]
  rw [Real.log_div hg.ne' hpost.ne', maxBayesUpdate_eq_div_possibilisticConsistency,
    Real.log_div (mul_pos hπ hL).ne' hc.ne', Real.log_mul hπ.ne' hL.ne']
  ring

/-- Difference form `Δ(IPR)(θ) = log (g θ) - log (maxBayesUpdate π L θ)`. -/
theorem possibilisticInfoImbalance_eq_log_sub_log {π L g : Θ → ℝ} {θ : Θ}
    (hπ : 0 < π θ) (hL : 0 < L θ) (hg : 0 < g θ) (hc : 0 < possibilisticConsistency π L) :
    possibilisticInfoImbalance π L g θ = Real.log (g θ) - Real.log (maxBayesUpdate π L θ) := by
  have hpost : 0 < maxBayesUpdate π L θ := div_pos (mul_pos hπ hL) hc
  rw [possibilisticInfoImbalance_eq_log_div hπ hL hg hc, Real.log_div hg.ne' hpost.ne']

/-- Pointwise sign correspondence: `0 ≤ Δ(IPR)(θ) ↔ maxBayesUpdate π L θ ≤ g θ`. -/
theorem possibilisticInfoImbalance_nonneg_at_iff {π L g : Θ → ℝ} {θ : Θ}
    (hπ : 0 < π θ) (hL : 0 < L θ) (hg : 0 < g θ) (hc : 0 < possibilisticConsistency π L) :
    0 ≤ possibilisticInfoImbalance π L g θ ↔ maxBayesUpdate π L θ ≤ g θ := by
  have hpost : 0 < maxBayesUpdate π L θ := div_pos (mul_pos hπ hL) hc
  rw [possibilisticInfoImbalance_eq_log_sub_log hπ hL hg hc, sub_nonneg,
    Real.log_le_log_iff hpost hg]

/-- Pointwise sign correspondence: `Δ(IPR)(θ) ≤ 0 ↔ g θ ≤ maxBayesUpdate π L θ`. -/
theorem possibilisticInfoImbalance_nonpos_at_iff {π L g : Θ → ℝ} {θ : Θ}
    (hπ : 0 < π θ) (hL : 0 < L θ) (hg : 0 < g θ) (hc : 0 < possibilisticConsistency π L) :
    possibilisticInfoImbalance π L g θ ≤ 0 ↔ g θ ≤ maxBayesUpdate π L θ := by
  have hpost : 0 < maxBayesUpdate π L θ := div_pos (mul_pos hπ hL) hc
  rw [possibilisticInfoImbalance_eq_log_sub_log hπ hL hg hc, sub_nonpos,
    Real.log_le_log_iff hg hpost]

/-- Pointwise conservation correspondence: `Δ(IPR)(θ) = 0 ↔ g θ = maxBayesUpdate π L θ`. -/
theorem possibilisticInfoImbalance_eq_zero_at_iff {π L g : Θ → ℝ} {θ : Θ}
    (hπ : 0 < π θ) (hL : 0 < L θ) (hg : 0 < g θ) (hc : 0 < possibilisticConsistency π L) :
    possibilisticInfoImbalance π L g θ = 0 ↔ g θ = maxBayesUpdate π L θ := by
  have hpost : 0 < maxBayesUpdate π L θ := div_pos (mul_pos hπ hL) hc
  rw [possibilisticInfoImbalance_eq_log_sub_log hπ hL hg hc, sub_eq_zero,
    Real.log_injOn_pos.eq_iff hg hpost]

/-- **No extraneous information creation**: `Δ(IPR) ⪰ 0` iff `g` is everywhere at least as large
(weakly less informative) as the possibilistic Bayes posterior `maxBayesUpdate π L`. -/
theorem possibilisticInfoImbalance_nonneg_iff {π L g : Θ → ℝ}
    (hπ : ∀ θ, 0 < π θ) (hL : ∀ θ, 0 < L θ) (hg : ∀ θ, 0 < g θ)
    (hc : 0 < possibilisticConsistency π L) :
    (∀ θ, 0 ≤ possibilisticInfoImbalance π L g θ) ↔ MoreInformative (maxBayesUpdate π L) g :=
  forall_congr' fun θ ↦ possibilisticInfoImbalance_nonneg_at_iff (hπ θ) (hL θ) (hg θ) hc

/-- **No information loss**: `Δ(IPR) ⪯ 0` iff `g` is everywhere bounded above by (weakly more
informative than) the possibilistic Bayes posterior `maxBayesUpdate π L`. -/
theorem possibilisticInfoImbalance_nonpos_iff {π L g : Θ → ℝ}
    (hπ : ∀ θ, 0 < π θ) (hL : ∀ θ, 0 < L θ) (hg : ∀ θ, 0 < g θ)
    (hc : 0 < possibilisticConsistency π L) :
    (∀ θ, possibilisticInfoImbalance π L g θ ≤ 0) ↔ MoreInformative g (maxBayesUpdate π L) :=
  forall_congr' fun θ ↦ possibilisticInfoImbalance_nonpos_at_iff (hπ θ) (hL θ) (hg θ) hc

/-- **Optimal Information Processing Rule (100% informational efficiency)**: `Δ(IPR) = 0` iff
`g = maxBayesUpdate π L`, the unique postdata rule neither losing nor creating information. -/
theorem possibilisticInfoImbalance_eq_zero_iff {π L g : Θ → ℝ}
    (hπ : ∀ θ, 0 < π θ) (hL : ∀ θ, 0 < L θ) (hg : ∀ θ, 0 < g θ)
    (hc : 0 < possibilisticConsistency π L) :
    possibilisticInfoImbalance π L g = 0 ↔ g = maxBayesUpdate π L := by
  rw [funext_iff, funext_iff]
  simp only [Pi.zero_apply]
  exact forall_congr' fun θ ↦ possibilisticInfoImbalance_eq_zero_at_iff (hπ θ) (hL θ) (hg θ) hc

/-- Common scaling constant `k > 0` in `ℐ_k` leaves exact information conservation invariant
(Appendix A, line 497). -/
theorem common_scale_conservation_invariant {π L g : Θ → ℝ} {k : ℝ} (hk : 0 < k) (θ : Θ) :
    k * possibilisticInfoImbalance π L g θ = 0 ↔ possibilisticInfoImbalance π L g θ = 0 := by
  rw [mul_eq_zero]; simp [hk.ne']

/-- **Mixed incomparability regime witness on `Bool`**: under uniform prior `π ≡ 1`, likelihood
`L false = 1`, `L true = 1 / 2`, and candidate posterior `g false = 1 / 2`, `g true = 1`, `g` is
incomparable to `maxBayesUpdate π L` and `Δ(IPR)` takes both strictly negative (`< 0`, local
creation) and strictly positive (`> 0`, local loss) values. -/
theorem mixed_incomparability_bool_witness :
    let π : Bool → ℝ := fun _ ↦ 1
    let L : Bool → ℝ := fun b ↦ bif b then (1 / 2 : ℝ) else 1
    let g : Bool → ℝ := fun b ↦ bif b then 1 else (1 / 2 : ℝ)
    IsPossibilityFunction π ∧ IsPossibilityFunction L ∧ IsPossibilityFunction g ∧
      possibilisticInfoImbalance π L g false < 0 ∧
      0 < possibilisticInfoImbalance π L g true := by
  intro π L g
  have hπ : IsPossibilityFunction π := isPossibilityFunction_ignorancePossibility
  have hL : IsPossibilityFunction L :=
    IsPossibilityFunction.of_exists_eq_one (by intro b; cases b <;> norm_num [L])
      (by intro b; cases b <;> norm_num [L]) ⟨false, by simp [L]⟩
  have hg : IsPossibilityFunction g :=
    IsPossibilityFunction.of_exists_eq_one (by intro b; cases b <;> norm_num [g])
      (by intro b; cases b <;> norm_num [g]) ⟨true, by simp [g]⟩
  have hc : possibilisticConsistency π L = 1 := by
    have hfun : (fun ϑ : Bool ↦ π ϑ * L ϑ) = L := by ext b; cases b <;> simp [π, L]
    rw [possibilisticConsistency_def, hfun, hL.sSup_eq_one]
  have hc_pos : 0 < possibilisticConsistency π L := by linarith
  have hfalse : possibilisticInfoImbalance π L g false < 0 := by
    rw [possibilisticInfoImbalance_eq_log_div (by simp [π]) (by simp [L]) (by norm_num [g]) hc_pos,
      maxBayesUpdate_eq_div_possibilisticConsistency, hc]
    norm_num [π, L, g]
    exact Real.log_neg (by norm_num) (by norm_num)
  have htrue : 0 < possibilisticInfoImbalance π L g true := by
    rw [possibilisticInfoImbalance_eq_log_div (by simp [π]) (by norm_num [L]) (by simp [g]) hc_pos,
      maxBayesUpdate_eq_div_possibilisticConsistency, hc]
    norm_num [π, L, g]
    exact Real.log_pos (by norm_num)
  exact ⟨hπ, hL, hg, hfalse, htrue⟩

end InfoImbalance

/-! ### 3. Connection to maxitive Donsker–Varadhan duality -/

section MaxitiveDonskerVaradhan
variable {Θ : Type*}

/-- Unshifted maxitive partition constant
`Z_max(π, ℓ, w) = sup_{ϑ ∈ Θ} π(ϑ) exp(-w ℓ(ϑ))`. -/
noncomputable def unshiftedGibbsPartition (π ℓ : Θ → ℝ) (w : ℝ) : ℝ :=
  possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ ϑ))
/-- Definitional unfolding of `unshiftedGibbsPartition`. -/
theorem unshiftedGibbsPartition_def (π ℓ : Θ → ℝ) (w : ℝ) :
    unshiftedGibbsPartition π ℓ w = possibilisticConsistency π (fun ϑ ↦ Real.exp (-w * ℓ ϑ)) := rfl

/-- Exact bridge `temperedConsistency π ℓ 1 w = exp(w * lossInf ℓ) * unshiftedGibbsPartition π ℓ w`.
-/
theorem temperedConsistency_one_eq_exp_mul_unshiftedGibbsPartition (π ℓ : Θ → ℝ) (w : ℝ) :
    temperedConsistency π ℓ 1 w = Real.exp (w * lossInf ℓ) * unshiftedGibbsPartition π ℓ w := by
  have hfun : temperedEvidence w ℓ =
      fun ϑ ↦ Real.exp (w * lossInf ℓ) * Real.exp (-w * ℓ ϑ) := by
    ext ϑ; rw [temperedEvidence_apply, ← Real.exp_add]; congr 1; ring
  rw [temperedConsistency_def, temperPossibility_one, hfun,
    possibilisticConsistency_const_mul_right _ _ (Real.exp_pos _), unshiftedGibbsPartition_def]

/-- Log-evidence bridge `log c(y) = w * m(y) + log Z_max` (Section 4.3, line 367). -/
theorem log_temperedConsistency_one_eq {π ℓ : Θ → ℝ} (hπ : IsPossibilityFunction π)
    (hℓ : BddBelow (Set.range ℓ)) {w : ℝ} (hw : 0 ≤ w) :
    Real.log (temperedConsistency π ℓ 1 w) =
      w * lossInf ℓ + Real.log (unshiftedGibbsPartition π ℓ w) := by
  have hZ : 0 < unshiftedGibbsPartition π ℓ w :=
    possibilisticConsistency_exp_neg_mul_pos hπ hℓ hw
  rw [temperedConsistency_one_eq_exp_mul_unshiftedGibbsPartition,
    Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp]

/-- Maxitive Donsker–Varadhan consistency integrand `-w * ℓ(θ) - log(g(θ) / π(θ))`. -/
noncomputable def dvConsistencyIntegrand (π ℓ : Θ → ℝ) (w : ℝ) (g : Θ → ℝ) (θ : Θ) : ℝ :=
  -w * ℓ θ - Real.log (g θ / π θ)
/-- Definitional unfolding of `dvConsistencyIntegrand`. -/
theorem dvConsistencyIntegrand_def (π ℓ : Θ → ℝ) (w : ℝ) (g : Θ → ℝ) :
    dvConsistencyIntegrand π ℓ w g = fun θ ↦ -w * ℓ θ - Real.log (g θ / π θ) := rfl
/-- Pointwise evaluation of `dvConsistencyIntegrand`. -/
@[simp, grind =] theorem dvConsistencyIntegrand_apply (π ℓ : Θ → ℝ) (w : ℝ) (g : Θ → ℝ) (θ : Θ) :
    dvConsistencyIntegrand π ℓ w g θ = -w * ℓ θ - Real.log (g θ / π θ) := rfl

/-- **Exact Donsker–Varadhan / information-imbalance identity** (Section 4.3, line 369):
`Δ_g(θ) = log Z_max - (-w * ℓ(θ) - log(g(θ) / π(θ)))`. -/
theorem possibilisticInfoImbalance_eq_log_zMax_sub {π ℓ g : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hℓ : BddBelow (Set.range ℓ)) {w : ℝ} (hw : 0 ≤ w)
    {θ : Θ} (hπθ : 0 < π θ) (hgθ : 0 < g θ) :
    possibilisticInfoImbalance π (temperedEvidence w ℓ) g θ =
      Real.log (unshiftedGibbsPartition π ℓ w) - dvConsistencyIntegrand π ℓ w g θ := by
  have hc_eq : possibilisticConsistency π (temperedEvidence w ℓ) = temperedConsistency π ℓ 1 w := by
    rw [temperedConsistency_def, temperPossibility_one]
  rw [possibilisticInfoImbalance_temperedEvidence_apply, hc_eq,
    log_temperedConsistency_one_eq hπ hℓ hw, dvConsistencyIntegrand_apply,
    Real.log_div hgθ.ne' hπθ.ne']
  ring

/-- Max-relative entropy
$D_{\max}(p \,\|\, q) = \sup_{\theta \in \Theta} \log(p(\theta) / q(\theta))$
between two possibility profiles. -/
noncomputable def maxRelEntropy (p q : Θ → ℝ) : ℝ :=
  sSup (Set.range fun θ ↦ Real.log (p θ / q θ))
/-- Definitional unfolding of `maxRelEntropy`. -/
theorem maxRelEntropy_def (p q : Θ → ℝ) :
    maxRelEntropy p q = sSup (Set.range fun θ ↦ Real.log (p θ / q θ)) := rfl

/-- Upper slack identity `sup_θ Δ_g(θ) = D_max(g ‖ π_w(· | y))` (Section 4.3, line 372). -/
theorem sSup_possibilisticInfoImbalance_eq_maxRelEntropy {π L g : Θ → ℝ}
    (hπ : ∀ θ, 0 < π θ) (hL : ∀ θ, 0 < L θ) (hg : ∀ θ, 0 < g θ)
    (hc : 0 < possibilisticConsistency π L) :
    sSup (Set.range (possibilisticInfoImbalance π L g)) =
      maxRelEntropy g (maxBayesUpdate π L) := by
  have hfun : possibilisticInfoImbalance π L g =
      fun θ ↦ Real.log (g θ / maxBayesUpdate π L θ) :=
    funext fun θ ↦ possibilisticInfoImbalance_eq_log_div (hπ θ) (hL θ) (hg θ) hc
  rw [hfun, maxRelEntropy_def]

/-- Lower slack identity `-inf_θ Δ_g(θ) = D_max(π_w(· | y) ‖ g)` (Section 4.3, line 372). -/
theorem neg_sInf_possibilisticInfoImbalance_eq_maxRelEntropy {π L g : Θ → ℝ}
    (hπ : ∀ θ, 0 < π θ) (hL : ∀ θ, 0 < L θ) (hg : ∀ θ, 0 < g θ)
    (hc : 0 < possibilisticConsistency π L) :
    -sInf (Set.range (possibilisticInfoImbalance π L g)) =
      maxRelEntropy (maxBayesUpdate π L) g := by
  have hfun : (fun θ ↦ -possibilisticInfoImbalance π L g θ) =
      fun θ ↦ Real.log (maxBayesUpdate π L θ / g θ) := by
    ext θ
    have hpost : 0 < maxBayesUpdate π L θ := div_pos (mul_pos (hπ θ) (hL θ)) hc
    rw [possibilisticInfoImbalance_eq_log_div (hπ θ) (hL θ) (hg θ) hc,
      ← Real.log_inv (g θ / maxBayesUpdate π L θ), inv_div]
  have hneg_range : -Set.range (possibilisticInfoImbalance π L g) =
      Set.range fun θ ↦ -possibilisticInfoImbalance π L g θ := by
    ext x; simp only [Set.mem_neg, Set.mem_range]
    exact ⟨fun ⟨θ, hθ⟩ ↦ ⟨θ, by linarith⟩, fun ⟨θ, hθ⟩ ↦ ⟨θ, by linarith⟩⟩
  rw [Real.sInf_def, neg_neg, hneg_range, hfun, maxRelEntropy_def]

/-- **Donsker–Varadhan lower-bound variational optimality**: a positive possibility function `g`
loses no information (`Δ_g ⪯ 0`, i.e., `g ≤ π_w(· | y)`) iff `log Z_max` lower-bounds
`dvConsistencyIntegrand π ℓ w g` everywhere. -/
theorem dv_lowerBound_optimality_iff {π ℓ g : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hπ_pos : ∀ θ, 0 < π θ) (hℓ : BddBelow (Set.range ℓ))
    {w : ℝ} (hw : 0 ≤ w) (hg_pos : ∀ θ, 0 < g θ) :
    MoreInformative g (maxBayesUpdate π (temperedEvidence w ℓ)) ↔
      ∀ θ, Real.log (unshiftedGibbsPartition π ℓ w) ≤ dvConsistencyIntegrand π ℓ w g θ := by
  have hc := temperedConsistency_pos hπ hℓ zero_le_one hw
  rw [temperedConsistency_def, temperPossibility_one] at hc
  have hiff := possibilisticInfoImbalance_nonpos_iff hπ_pos (temperedEvidence_pos w ℓ) hg_pos hc
  rw [← hiff]
  refine forall_congr' fun θ ↦ ?_
  rw [possibilisticInfoImbalance_eq_log_zMax_sub hπ hℓ hw (hπ_pos θ) (hg_pos θ)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Donsker–Varadhan upper-bound variational optimality**: a positive possibility function `g`
creates no extraneous information (`Δ_g ⪰ 0`, i.e., `π_w(· | y) ≤ g`) iff
`dvConsistencyIntegrand π ℓ w g` is everywhere bounded above by `log Z_max`. -/
theorem dv_upperBound_optimality_iff {π ℓ g : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hπ_pos : ∀ θ, 0 < π θ) (hℓ : BddBelow (Set.range ℓ))
    {w : ℝ} (hw : 0 ≤ w) (hg_pos : ∀ θ, 0 < g θ) :
    MoreInformative (maxBayesUpdate π (temperedEvidence w ℓ)) g ↔
      ∀ θ, dvConsistencyIntegrand π ℓ w g θ ≤ Real.log (unshiftedGibbsPartition π ℓ w) := by
  have hc := temperedConsistency_pos hπ hℓ zero_le_one hw
  rw [temperedConsistency_def, temperPossibility_one] at hc
  have hiff := possibilisticInfoImbalance_nonneg_iff hπ_pos (temperedEvidence_pos w ℓ) hg_pos hc
  rw [← hiff]
  refine forall_congr' fun θ ↦ ?_
  rw [possibilisticInfoImbalance_eq_log_zMax_sub hπ hℓ hw (hπ_pos θ) (hg_pos θ)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Singleton intersection of dual Donsker–Varadhan solution sets** (Section 4.3, line 373 &
Appendix C, line 645): `g` solves both the lower-bound maximisation and upper-bound minimisation
problems simultaneously iff `g = maxBayesUpdate π (temperedEvidence w ℓ)`. -/
theorem dv_dual_optimality_iff {π ℓ g : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hπ_pos : ∀ θ, 0 < π θ) (hℓ : BddBelow (Set.range ℓ))
    {w : ℝ} (hw : 0 ≤ w) (hg_pos : ∀ θ, 0 < g θ) :
    ((∀ θ, Real.log (unshiftedGibbsPartition π ℓ w) ≤ dvConsistencyIntegrand π ℓ w g θ) ∧
        (∀ θ, dvConsistencyIntegrand π ℓ w g θ ≤ Real.log (unshiftedGibbsPartition π ℓ w))) ↔
      g = maxBayesUpdate π (temperedEvidence w ℓ) := by
  rw [← dv_lowerBound_optimality_iff hπ hπ_pos hℓ hw hg_pos,
    ← dv_upperBound_optimality_iff hπ hπ_pos hℓ hw hg_pos]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- **Donsker–Varadhan lower variational bound (`inf_θ` form, `main.tex:649`)**: for every
positive possibility function `g` whose consistency integrand is bounded below, the infimum of
the consistency integrand is bounded above by `log Z_max`. -/
theorem sInf_dvConsistencyIntegrand_le_log_unshiftedGibbsPartition {π ℓ g : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hπ_pos : ∀ θ, 0 < π θ) (hℓ : BddBelow (Set.range ℓ))
    {w : ℝ} (hw : 0 ≤ w) (hg : IsPossibilityFunction g) (hg_pos : ∀ θ, 0 < g θ)
    (hbdd : BddBelow (Set.range (dvConsistencyIntegrand π ℓ w g))) :
    sInf (Set.range (dvConsistencyIntegrand π ℓ w g)) ≤
      Real.log (unshiftedGibbsPartition π ℓ w) := by
  have hZ := temperedConsistency_pos hπ hℓ zero_le_one hw
  rw [temperedConsistency_def, temperPossibility_one] at hZ
  have hℓ' : BddBelow (Set.range fun ϑ ↦ ℓ ϑ - lossInf ℓ) := ⟨0, by
    rintro _ ⟨ϑ, rfl⟩; exact sub_nonneg.mpr (csInf_le hℓ (Set.mem_range_self ϑ))⟩
  have hpost : IsPossibilityFunction (maxBayesUpdate π (temperedEvidence w ℓ)) :=
    isPossibilityFunction_maxBayesUpdate_exp_neg_mul hπ hℓ' hw
  by_contra hgt; push Not at hgt
  set δ := sInf (Set.range (dvConsistencyIntegrand π ℓ w g)) -
    Real.log (unshiftedGibbsPartition π ℓ w)
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hexp_lt : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1m : 0 < 1 - Real.exp (-δ) := sub_pos.mpr hexp_lt
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 - Real.exp (-δ))⁻¹)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_lt : ((n : ℝ) + 1)⁻¹ < 1 - Real.exp (-δ) := by
    rw [inv_lt_comm₀ hn_pos h1m]; linarith
  have hlt1 : 1 - ((n : ℝ) + 1)⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr hn_pos)
  have hpos1 : 0 < 1 - ((n : ℝ) + 1)⁻¹ := by linarith [Real.exp_pos (-δ)]
  obtain ⟨θ, hθ⟩ := hg.exists_gt hlt1
  have hpost_pos : 0 < maxBayesUpdate π (temperedEvidence w ℓ) θ :=
    div_pos (mul_pos (hπ_pos θ) (temperedEvidence_pos w ℓ θ)) hZ
  have hratio : maxBayesUpdate π (temperedEvidence w ℓ) θ / g θ ≤
      1 / (1 - ((n : ℝ) + 1)⁻¹) :=
    div_le_div₀ zero_le_one (hpost.le_one θ) hpos1 hθ.le
  have hlog : Real.log (maxBayesUpdate π (temperedEvidence w ℓ) θ / g θ) < δ := by
    calc Real.log (maxBayesUpdate π (temperedEvidence w ℓ) θ / g θ)
        ≤ Real.log (1 / (1 - ((n : ℝ) + 1)⁻¹)) :=
          Real.log_le_log (div_pos hpost_pos (hg_pos θ)) hratio
      _ = -Real.log (1 - ((n : ℝ) + 1)⁻¹) := by
          rw [Real.log_div one_ne_zero hpos1.ne', Real.log_one, zero_sub]
      _ < -Real.log (Real.exp (-δ)) :=
          neg_lt_neg (Real.log_lt_log (Real.exp_pos _) (by linarith))
      _ = δ := by rw [Real.log_exp, neg_neg]
  have heq : dvConsistencyIntegrand π ℓ w g θ =
      Real.log (unshiftedGibbsPartition π ℓ w) +
        Real.log (maxBayesUpdate π (temperedEvidence w ℓ) θ / g θ) := by
    have h1 := possibilisticInfoImbalance_eq_log_zMax_sub hπ hℓ hw (hπ_pos θ) (hg_pos θ)
    rw [possibilisticInfoImbalance_eq_log_div (hπ_pos θ) (temperedEvidence_pos w ℓ θ) (hg_pos θ) hZ,
      ← inv_div (maxBayesUpdate π (temperedEvidence w ℓ) θ) (g θ), Real.log_inv] at h1
    linear_combination h1
  have hcs := csInf_le hbdd (Set.mem_range_self θ)
  rw [heq] at hcs
  have hδ_def : δ = sInf (Set.range (dvConsistencyIntegrand π ℓ w g)) -
      Real.log (unshiftedGibbsPartition π ℓ w) := rfl
  linarith [hδ_def, hlog, hcs]

/-- **Donsker–Varadhan upper variational bound (`sup_θ` form, `main.tex:656`)**: for every
positive possibility function `g` whose consistency integrand is bounded above, `log Z_max` is
bounded above by the supremum of the consistency integrand. -/
theorem log_unshiftedGibbsPartition_le_sSup_dvConsistencyIntegrand {π ℓ g : Θ → ℝ}
    (hπ : IsPossibilityFunction π) (hπ_pos : ∀ θ, 0 < π θ) (hℓ : BddBelow (Set.range ℓ))
    {w : ℝ} (hw : 0 ≤ w) (hg : IsPossibilityFunction g) (hg_pos : ∀ θ, 0 < g θ)
    (hbdd : BddAbove (Set.range (dvConsistencyIntegrand π ℓ w g))) :
    Real.log (unshiftedGibbsPartition π ℓ w) ≤
      sSup (Set.range (dvConsistencyIntegrand π ℓ w g)) := by
  have hZ := temperedConsistency_pos hπ hℓ zero_le_one hw
  rw [temperedConsistency_def, temperPossibility_one] at hZ
  have hℓ' : BddBelow (Set.range fun ϑ ↦ ℓ ϑ - lossInf ℓ) := ⟨0, by
    rintro _ ⟨ϑ, rfl⟩; exact sub_nonneg.mpr (csInf_le hℓ (Set.mem_range_self ϑ))⟩
  have hpost : IsPossibilityFunction (maxBayesUpdate π (temperedEvidence w ℓ)) :=
    isPossibilityFunction_maxBayesUpdate_exp_neg_mul hπ hℓ' hw
  by_contra hlt; push Not at hlt
  set δ := Real.log (unshiftedGibbsPartition π ℓ w) -
    sSup (Set.range (dvConsistencyIntegrand π ℓ w g))
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hexp_lt : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1m : 0 < 1 - Real.exp (-δ) := sub_pos.mpr hexp_lt
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 - Real.exp (-δ))⁻¹)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_lt : ((n : ℝ) + 1)⁻¹ < 1 - Real.exp (-δ) := by
    rw [inv_lt_comm₀ hn_pos h1m]; linarith
  have hlt1 : 1 - ((n : ℝ) + 1)⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr hn_pos)
  have hpos1 : 0 < 1 - ((n : ℝ) + 1)⁻¹ := by linarith [Real.exp_pos (-δ)]
  obtain ⟨θ, hθ⟩ := hpost.exists_gt hlt1
  have hratio : 1 - ((n : ℝ) + 1)⁻¹ ≤
      maxBayesUpdate π (temperedEvidence w ℓ) θ / g θ := by
    calc 1 - ((n : ℝ) + 1)⁻¹ ≤ maxBayesUpdate π (temperedEvidence w ℓ) θ := hθ.le
      _ = maxBayesUpdate π (temperedEvidence w ℓ) θ / 1 := (div_one _).symm
      _ ≤ maxBayesUpdate π (temperedEvidence w ℓ) θ / g θ :=
        div_le_div_of_nonneg_left (hpost.nonneg θ) (hg_pos θ) (hg.le_one θ)
  have hlog : -δ < Real.log (maxBayesUpdate π (temperedEvidence w ℓ) θ / g θ) := by
    calc -δ = Real.log (Real.exp (-δ)) := (Real.log_exp _).symm
      _ < Real.log (1 - ((n : ℝ) + 1)⁻¹) := Real.log_lt_log (Real.exp_pos _) (by linarith)
      _ ≤ Real.log (maxBayesUpdate π (temperedEvidence w ℓ) θ / g θ) :=
        Real.log_le_log hpos1 hratio
  have heq : dvConsistencyIntegrand π ℓ w g θ =
      Real.log (unshiftedGibbsPartition π ℓ w) +
        Real.log (maxBayesUpdate π (temperedEvidence w ℓ) θ / g θ) := by
    have h1 := possibilisticInfoImbalance_eq_log_zMax_sub hπ hℓ hw (hπ_pos θ) (hg_pos θ)
    rw [possibilisticInfoImbalance_eq_log_div (hπ_pos θ) (temperedEvidence_pos w ℓ θ) (hg_pos θ) hZ,
      ← inv_div (maxBayesUpdate π (temperedEvidence w ℓ) θ) (g θ), Real.log_inv] at h1
    linear_combination h1
  have hcs := le_csSup hbdd (Set.mem_range_self θ)
  rw [heq] at hcs
  have hδ_def : δ = Real.log (unshiftedGibbsPartition π ℓ w) -
      sSup (Set.range (dvConsistencyIntegrand π ℓ w g)) := rfl
  linarith [hδ_def, hlog, hcs]

end MaxitiveDonskerVaradhan

/-! ### 4. Probabilistic Zellner ICP contrast (`Δ_prob(IPR) = KL(q ‖ π_add) ≥ 0`) -/

section ProbabilisticZellnerICP
variable {Θ : Type*} [MeasurableSpace Θ]

/-- Zellner's scalar probabilistic information loss
`Δ_prob(IPR) = (𝔼_Q[-log π] + 𝔼_Q[-log L]) - (𝔼_Q[-log q] + (-log Z))`
for postdata density `q`, prior density `π`, likelihood `L`, and marginal evidence `Z`. -/
noncomputable def zellnerProbInfoLoss (Q : Measure Θ) (π L q : Θ → ℝ) (Z : ℝ) : ℝ :=
  ((∫ θ, -Real.log (π θ) ∂Q) + (∫ θ, -Real.log (L θ) ∂Q)) -
    ((∫ θ, -Real.log (q θ) ∂Q) + (-Real.log Z))

/-- Algebraic decomposition of `zellnerProbInfoLoss` into cross-entropy and log-likelihood-ratio
terms. -/
theorem zellnerProbInfoLoss_eq_integral_add {Q : Measure Θ}
    {π q : Θ → ℝ} (L : Θ → ℝ) (Z : ℝ)
    (hπ : Integrable (fun θ ↦ -Real.log (π θ)) Q)
    (hq : Integrable (fun θ ↦ -Real.log (q θ)) Q) :
    zellnerProbInfoLoss Q π L q Z =
      (∫ θ, -Real.log (L θ) ∂Q) + (∫ θ, (Real.log (q θ) - Real.log (π θ)) ∂Q) + Real.log Z := by
  have hsub : (∫ θ, -Real.log (π θ) ∂Q) - (∫ θ, -Real.log (q θ) ∂Q) =
      ∫ θ, (Real.log (q θ) - Real.log (π θ)) ∂Q := by
    rw [← integral_sub hπ hq]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ by ring)
  rw [zellnerProbInfoLoss]
  linarith

/-- **Zellner's Probabilistic Information Conservation Theorem** (Section 4.1, eq. (3) &
Appendix C, lines 602–628): for a prior probability measure `P₀` and postdata probability measure
`Q` with `Q ≪ P₀`, Zellner's scalar functional `(𝔼_Q[-log L] + KL(Q ‖ P₀).toReal + log Z)` equals
the Kullback–Leibler divergence `KL(Q ‖ P₀.tilted (log ∘ L)).toReal` to the Bayesian posterior
`π_add = P₀.tilted (log ∘ L)`. -/
theorem zellnerProbInfoLoss_eq_toReal_klDiv_tilted
    {P₀ Q : Measure Θ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P₀) {L : Θ → ℝ} (hL_pos : ∀ θ, 0 < L θ)
    (hlogL_Q : Integrable (fun θ ↦ Real.log (L θ)) Q)
    (hL_P : Integrable L P₀) (hllr_Q : Integrable (llr Q P₀) Q) :
    (∫ θ, -Real.log (L θ) ∂Q) + (klDiv Q P₀).toReal + Real.log (∫ θ, L θ ∂P₀) =
      (klDiv Q (P₀.tilted (fun θ ↦ Real.log (L θ)))).toReal := by
  have hexp_eq : (fun θ ↦ Real.exp (Real.log (L θ))) = L := funext fun θ ↦ Real.exp_log (hL_pos θ)
  have hexp_int : Integrable (fun θ ↦ Real.exp (Real.log (L θ))) P₀ := by rwa [hexp_eq]
  have htilted_prob : IsProbabilityMeasure (P₀.tilted (fun θ ↦ Real.log (L θ))) :=
    isProbabilityMeasure_tilted hexp_int
  have hP_tilted : P₀ ≪ P₀.tilted (fun θ ↦ Real.log (L θ)) :=
    absolutelyContinuous_tilted hexp_int
  have hQ_tilted : Q ≪ P₀.tilted (fun θ ↦ Real.log (L θ)) :=
    hQP.trans hP_tilted
  rw [toReal_klDiv_of_measure_eq hQP (by simp),
    toReal_klDiv_of_measure_eq hQ_tilted (by simp),
    integral_llr_tilted_right hQP hlogL_Q hexp_int hllr_Q, integral_neg, hexp_eq]
  ring

/-- **No probabilistic IPR creates extraneous information** (Section 4.1, line 210):
`𝔼_Q[-log L] + KL(Q ‖ P₀).toReal + log Z ≥ 0` for every candidate postdata probability measure `Q`.
-/
theorem zellnerProbInfoLoss_nonneg
    {P₀ Q : Measure Θ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P₀) {L : Θ → ℝ} (hL_pos : ∀ θ, 0 < L θ)
    (hlogL_Q : Integrable (fun θ ↦ Real.log (L θ)) Q)
    (hL_P : Integrable L P₀) (hllr_Q : Integrable (llr Q P₀) Q) :
    0 ≤ (∫ θ, -Real.log (L θ) ∂Q) + (klDiv Q P₀).toReal + Real.log (∫ θ, L θ ∂P₀) := by
  rw [zellnerProbInfoLoss_eq_toReal_klDiv_tilted hQP hL_pos hlogL_Q hL_P hllr_Q]
  exact ENNReal.toReal_nonneg

/-- **Uniqueness of the Bayesian posterior under probabilistic ICP** (Section 4.1, line 210 &
Appendix C, line 628): when `klDiv Q (P₀.tilted (log ∘ L)) ≠ ⊤`, Zellner's information loss
vanishes if and only if `Q` equals the Bayesian posterior `P₀.tilted (log ∘ L)`. -/
theorem zellnerProbInfoLoss_eq_zero_iff
    {P₀ Q : Measure Θ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P₀) {L : Θ → ℝ} (hL_pos : ∀ θ, 0 < L θ)
    (hlogL_Q : Integrable (fun θ ↦ Real.log (L θ)) Q)
    (hL_P : Integrable L P₀) (hllr_Q : Integrable (llr Q P₀) Q)
    (hkl_ne_top : klDiv Q (P₀.tilted (fun θ ↦ Real.log (L θ))) ≠ ⊤) :
    (∫ θ, -Real.log (L θ) ∂Q) + (klDiv Q P₀).toReal + Real.log (∫ θ, L θ ∂P₀) = 0 ↔
      Q = P₀.tilted (fun θ ↦ Real.log (L θ)) := by
  have hexp_int : Integrable (fun θ ↦ Real.exp (Real.log (L θ))) P₀ := by
    simpa [funext fun θ ↦ Real.exp_log (hL_pos θ)] using hL_P
  have htilted_prob : IsProbabilityMeasure (P₀.tilted (fun θ ↦ Real.log (L θ))) :=
    isProbabilityMeasure_tilted hexp_int
  rw [zellnerProbInfoLoss_eq_toReal_klDiv_tilted hQP hL_pos hlogL_Q hL_P hllr_Q,
    ENNReal.toReal_eq_zero_iff]
  simp only [hkl_ne_top, or_false]
  exact klDiv_eq_zero_iff

/-- **Variational formulation of probabilistic Bayes' rule** (Appendix C, line 635):
`P₀.tilted (log ∘ L)` uniquely minimizes the free-energy objective `𝔼_Q[-log L] + KL(Q ‖ P₀).toReal`
with minimum `-log Z`. -/
theorem zellner_variational_optimality_iff
    {P₀ Q : Measure Θ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P₀) {L : Θ → ℝ} (hL_pos : ∀ θ, 0 < L θ)
    (hlogL_Q : Integrable (fun θ ↦ Real.log (L θ)) Q)
    (hL_P : Integrable L P₀) (hllr_Q : Integrable (llr Q P₀) Q)
    (hkl_ne_top : klDiv Q (P₀.tilted (fun θ ↦ Real.log (L θ))) ≠ ⊤) :
    ((∫ θ, -Real.log (L θ) ∂Q) + (klDiv Q P₀).toReal = -Real.log (∫ θ, L θ ∂P₀)) ↔
      Q = P₀.tilted (fun θ ↦ Real.log (L θ)) := by
  have h0 := zellnerProbInfoLoss_eq_zero_iff hQP hL_pos hlogL_Q hL_P hllr_Q hkl_ne_top
  constructor
  · intro h; exact h0.mp (by linarith)
  · intro h; have := h0.mpr h; linarith

end ProbabilisticZellnerICP

end Papers.arxiv_2607_08019
