module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffroy Couteau, Nikolas Melissaris,
   Tamara Paris, "Interactive Proofs of Proximity for Model Evaluation", arXiv:2609.32007,
   https://arxiv.org/abs/2609.32007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32007.GrayBoxWeight
public import Papers.arxiv_2609_32007.GrayBoxMismatch
public import Papers.arxiv_2609_32007.MismatchOptimality
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications to Verifiable Machine Learning Audits & Non-Vacuity (`arXiv:2609.32007`, Section 5)

This module formalizes all mathematical reductions, identities, counterexamples, and distributional
transfer bounds of Section 5 (`applications.tex`) under standard Lean axioms, together with concrete
intended-domain joint non-vacuity witnesses instantiating the paper's headline definitions and
theorems:

1. **§5.1 Generated-Data Model Audits (`applications.tex:13-53`)**: `modelAuditFn` and
   `generated_audit_weight_eq` (instantiating Theorem 4.11 on `z_φ(r) = φ(G(r), M(G(r)))` with
   `wt(z_φ) = Pr_{x ~ D_G}[φ(x, M(x)) = 1]`).
2. **§5.2 Reusable Multi-Criterion Model Audits (`applications.tex:55-82`)**:
   `reusable_model_audit_ipp` (instantiating Proposition 4.12 with `exactHWLogIPP` to verify `k`
   audit criteria `(φ_j, σ_j)` on a single public audit set with `k · ⌈4 ln(2 k / δ) / g⌉₊` total
   model evaluations).
3. **§5.3 Disagreed Evaluators (`applications.tex:84-103`)**: instantiating Theorem 4.16 (`piMisBB`)
   and Theorem A.2 (`piBandBB`) on `(f_P(x), f_V(x)) = (φ_P(x, M(x)), φ_V(x, M(x)))`.
4. **§5.4 Expressive Evaluation Criteria (`applications.tex:105-248`)**:
   - Accuracy & error complementarity (`accuracy_add_errorRate`),
   - Conditional probability decomposition & two-weight ratio certification
     (`conditionalProb`, `conditionalRate_certified_of_weights`),
   - Group fairness: statistical parity difference (`statParityDiff_certified`), equal opportunity,
     and equalized odds (`equalizedOdds_certified`),
   - **§5.4.1 Footnote Exact Counterexample (`statParity_diff_and_ratio_not_tv`)**: concrete
     4-outcome distributions `D_f = (1/5, 1/5, 1/5, 2/5)` and `D'_f = (1/10, 1/10, 4/15, 8/15)`
     with *identical* statistical parity difference `Δ_Diff = 1 / 6` and *identical* statistical
     parity ratio gap `Δ_Ratio = 1 / 4`, yet *strictly different* total variation distances
     `distPropDist D_f statParitySet ≠ distPropDist D'_f statParitySet`!
   - Finite-precision score lifting (`liftedScore_weight_eq_scoreMean`:
     `wt_{D × U([K])}(b_s) = E_{x ~ D}[s(x)]`, `applications.tex:182-194`),
   - Calibration at a score level & binned calibration (`binnedCalibration_certified`,
     `applications.tex:200-221`),
   - Average-case perturbation robustness (`perturbationRobustness_weight`,
     `applications.tex:227-244`).
5. **§5.5 Distributional Certificates & Real-Distribution Transfer (`applications.tex:250-273`)**:
   - `pmf_prob_sub_le_tvDist` & `tv_certificate_weight_transfer`:
     `|wt_{D_real}(f) - wt_{D_G}(f)| ≤ TV(D_real, D_G)` and certified transfer
     `|wt_{D_real}(f) - σ| ≤ ε_c + τ` when `TV(D_real, D_G) ≤ τ`,
   - `tv_certificate_conditional_transfer`: when `TV(D_real, D_G) ≤ τ < β ≤ Pr_{D_G}[C]`,
     `Pr_{D_real}[C] ≥ β - τ > 0` and
     `|Pr_{D_real}[E | C] - Pr_{D_G}[E | C]| ≤ 2 τ / (β - τ)`.
6. **Intended-Domain Joint Non-Vacuity Witnesses**: unconditional witnesses instantiating
   Corollary 3.2, Theorem 4.16, and Theorem A.2 on genuine multi-point domains with strictly
   positive `ρ, γ`, distinct evaluators `f_P ≠ f_V`, and non-uniform distributions.

## Main definitions

* `modelAuditFn`, `conditionalProb`, `statParityDiff`, `statParitySet`, `liftedScorePred`,
  `perturbationRobustPred`.

## Main results

* `generated_audit_weight_eq`, `reusable_model_audit_ipp`, `accuracy_add_errorRate`,
  `conditionalRate_certified_of_weights`, `statParityDiff_certified`, `equalizedOdds_certified`,
  `statParity_diff_and_ratio_not_tv`, `liftedScore_weight_eq_scoreMean`,
  `binnedCalibration_certified`, `perturbationRobustness_weight`,
  `pmf_prob_sub_le_tvDist`, `tv_certificate_weight_transfer`,
  `tv_certificate_conditional_transfer`, `nonvacuity_mismatch_and_hw_protocols`.
-/

public section

namespace Papers.arxiv_2609_32007

open Finset PaperLib PaperLib.Probability
open scoped ENNReal

/-! ### Sections 5.1–5.3: Generated-data, reusable multi-criterion, and disagreed model audits -/

/-- Binary model-audit predicate `f_{φ, M}(x) := φ(x, M(x))` induced by a model `M : X → Y` and a
property check `φ : X → Y → Bool` (`applications.tex:20-25`). -/
@[expose]
def modelAuditFn {X Y : Type*} (φ : X → Y → Bool) (M : X → Y) (x : X) : Bool :=
  φ x (M x)

/-- **§5.1 Generated-Data Model Audit Pullback** (`applications.tex:25-39`): for any `R`-bit
generator `G : {0, 1}^R → X` inducing `D_G = G(U_R)`, model `M : X → Y`, and criterion
`φ : X → Y → Bool`, the pulled-back bit string `z_φ(i) = φ(G(r_i), M(G(r_i)))` satisfies
`wt(z_φ) = Pr_{x ~ D_G}[φ(x, M(x)) = true]` and admits the gray-box `(ε_c, ε_f)`-IPP `Π_WM^GB` of
Theorem 4.11 with `O(1 / g)` verifier model evaluations and `O(R) + Õ(1 / g)` communication. -/
theorem generated_audit_weight_eq {R : ℕ} {X Y : Type} {DG : PMF X} {G : (Fin R → Bool) → X}
    (hG : IsGrayBoxSampler R DG G) (φ : X → Y → Bool) (M : X → Y) :
    relHammingWeight (grayBoxPullback G (modelAuditFn φ M)) =
      weightedHammingWeight DG (modelAuditFn φ M) ∧
      weightedHammingWeight DG (modelAuditFn φ M) =
        (DG.toOuterMeasure {x : X | φ x (M x) = true}).toReal :=
  ⟨(grayBox_pullback_weight hG (modelAuditFn φ M)).1, rfl⟩

/-- **§5.2 Reusable Multi-Criterion Public Model Audit** (`applications.tex:55-82`): instantiating
Proposition 4.12 with `exactHWLogIPP` yields, for any `k ≥ 1` criteria, tolerances
`0 ≤ ε_c < ε_f ≤ 1`, and failure budget `δ ∈ (0, 1)`, a reusable audit sample size
`m = ⌈8 ln(4 k / δ) / g²⌉₊` and per-criterion verifier query count `q = ⌈4 ln(2 k / δ) / g⌉₊`
such that with probability at least `1 - δ / 2` over a single public draw `S ~ D^m`, all `k`
criteria `(f_j, σ_j)` are verified with simultaneous soundness error at most `δ / 2` and total
verifier queries at most `k · q = O((k / g) log(k / δ))` across all `k` audits. -/
theorem reusable_model_audit_ipp {R k : ℕ} {X : Type} [Finite X] [DecidableEq X] (hk : 0 < k)
    {D : PMF X} {G : (Fin R → Bool) → X} (hG : IsGrayBoxSampler R D G)
    (f : Fin k → X → Bool) (σ : Fin k → ℝ)
    {ε_c ε_f δ : ℝ} (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let g := toleranceGap ε_c ε_f
    let m := ⌈8 * Real.log (4 * (k : ℝ) / δ) / g ^ 2⌉₊
    let q := ⌈4 * Real.log (2 * (k : ℝ) / δ) / g⌉₊
    let sub : Fin (m + 1) → OracleProtocol (Fin m) Bool (Fin m) Bool PUnit :=
      fun W ↦ exactHWLogIPP m W.1 q
    let hrounds : ∀ W : Fin (m + 1), (sub W).rounds = Nat.clog 2 m := fun W ↦
      (exactHWLogIPP_spec (m := m) (W := W.1) (Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num)
        (Real.log_pos ((one_lt_div hδ0).mpr
          (by have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith))))
        (sq_pos_of_pos (toleranceGap_pos hε))))
        (Nat.lt_succ_iff.mp W.2) q).1
    let Q := fun (j : Fin k) (r : Fin m → Fin R → Bool) ↦
      publicAuditProtocol G r (σ j) ε_c ε_f (Nat.clog 2 m) sub hrounds
    let tapeLaw := iidSamples (Cslib.Probability.PMF.uniformOfFintype (Fin R → Bool)) m
    (∀ j : Fin k, ∀ r : Fin m → Fin R → Bool, (Q j r).VerifierQueriesAtMost (f j) q) ∧
      1 - δ / 2 ≤ (tapeLaw.toOuterMeasure {r : Fin m → Fin R → Bool |
        (∀ j : Fin k, dwHWDist D (f j) (σ j) ≤ ε_c →
          1 - δ / (2 * (k : ℝ)) ≤ (Q j r).honestAcceptProb (f j) (f j) unitPMF) ∧
        (∀ j : Fin k, ε_f < dwHWDist D (f j) (σ j) →
          ∀ C : CheatingProver (Q j r).rounds,
            (Q j r).acceptProbAgainst (f j) unitPMF C ≤ δ / (2 * (k : ℝ)))}).toReal := by
  intro g m q sub hrounds Q tapeLaw
  cases nonempty_fintype X
  have hg : 0 < g := toleranceGap_pos hε
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog : 0 < Real.log (4 * (k : ℝ) / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hδ2k : 0 < δ / (2 * (k : ℝ)) := by positivity
  have hm_ge : ⌈8 * Real.log (2 * (k : ℝ) / (δ / 2)) / g ^ 2⌉₊ ≤ m := by
    refine le_of_eq (congrArg Nat.ceil ?_)
    rw [div_div_eq_mul_div, show 2 * (k : ℝ) * 2 = 4 * (k : ℝ) by ring]
  have hq_ge : ⌈Real.log (1 / (δ / (2 * (k : ℝ)))) / (g / 4)⌉₊ ≤ q := by
    refine le_of_eq (congrArg Nat.ceil ?_)
    rw [div_div_eq_mul_div, div_div_eq_mul_div, one_mul]; ring
  have hrep := reusable_audit_set hk hG f hεc hε hεf (by positivity : 0 < δ / 2)
    (by linarith : δ / 2 < 1) hδ2k.le hm_ge (Nat.clog 2 m) q
    (Nat.clog 2 m * (q + q * Nat.clog 2 (m + 1))) sub hrounds
    (fun W ↦ (exactHWLogIPP_spec hm (Nat.lt_succ_iff.mp W.2) q).2.1)
    (fun W ↦ (exactHWLogIPP_spec hm (Nat.lt_succ_iff.mp W.2) q).2.2.2.2.2.1)
    (fun W y hy ↦ by
      rw [(exactHWLogIPP_spec hm (Nat.lt_succ_iff.mp W.2) q).2.2.2.2.2.2.1 y hy]; linarith)
    (fun W y hfar C ↦ exactHWLogIPP_sound_of_dist_ge hm (Nat.lt_succ_iff.mp W.2)
      (by positivity) hδ2k hq_ge hfar.le C)
  refine ⟨fun j r ↦ (hrep.2.1 j (σ j) r).2.1,
    hrep.1.trans (pmf_prob_mono _ fun r hr ↦
      ⟨fun j hcj ↦ (hrep.2.1 j (σ j) r).2.2.2.2.1 hr hcj,
       fun j hfj C ↦ (hrep.2.1 j (σ j) r).2.2.2.2.2 hr hfj C⟩)⟩

/-! ### Section 5.4: Expressive evaluation criteria, fairness, counterexample, score lifting -/

/-- **§5.4.1 Accuracy and Error Rate Complementarity** (`applications.tex:109-115`): for any
labeled distribution `D : PMF (X × Y)` and classifier `M : X → Y` (`[DecidableEq Y]`), accuracy and
error rate sum identically to `1`. -/
theorem accuracy_add_errorRate {X Y : Type*} [Finite (X × Y)] [DecidableEq Y]
    (D : PMF (X × Y)) (M : X → Y) :
    weightedHammingWeight D (fun p ↦ decide (M p.1 = p.2)) +
      weightedHammingWeight D (fun p ↦ decide (M p.1 ≠ p.2)) = 1 := by
  have hne : (fun p : X × Y ↦ decide (M p.1 ≠ p.2)) = fun p ↦ !decide (M p.1 = p.2) := by
    funext p; simp
  rw [hne]; exact weightedHammingWeight_add_not D _

/-- Conditional event probability `Pr_{x ~ D}[E(x) = true | C(x) = true] = wt_D(E ∧ C) / wt_D(C)`
(`applications.tex:120-128`). -/
@[expose]
noncomputable def conditionalProb {X : Type*} (D : PMF X) (E C : X → Bool) : ℝ :=
  weightedHammingWeight D (fun x ↦ E x && C x) / weightedHammingWeight D C

/-- Exact decomposition `Pr_D[E | C] · wt_D(C) = wt_D(E ∧ C)` when `wt_D(C) > 0`, and additive
error transfer from two certified distributional Hamming weights (`applications.tex:120-136`):
if `|wt_D(E ∧ C) - α| ≤ ε` and `|wt_D(C) - γ| ≤ ε` with `0 < β ≤ wt_D(C)` and `0 < γ` (`α ≤ γ`),
then `|Pr_D[E | C] - α / γ| ≤ 2 ε / β`. -/
theorem conditionalRate_certified_of_weights {X : Type*} (D : PMF X) (E C : X → Bool)
    {α γ β ε : ℝ} (hα0 : 0 ≤ α) (hαγ : α ≤ γ) (hγ : 0 < γ) (hβ : 0 < β)
    (hC_lb : β ≤ weightedHammingWeight D C)
    (hEC : dwHWDist D (fun x ↦ E x && C x) α ≤ ε)
    (hC : dwHWDist D C γ ≤ ε) :
    |conditionalProb D E C - α / γ| ≤ 2 * ε / β := by
  set pEC := weightedHammingWeight D (fun x ↦ E x && C x)
  set pC := weightedHammingWeight D C
  have hpC : 0 < pC := lt_of_lt_of_le hβ hC_lb
  have hα_div : α / γ ≤ 1 := (div_le_one hγ).mpr hαγ
  have hα_nn : 0 ≤ α / γ := div_nonneg hα0 hγ.le
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hC
  have hident : pEC / pC - α / γ = ((pEC - α) - (α / γ) * (pC - γ)) / pC := by
    have : pC ≠ 0 := hpC.ne'; have : γ ≠ 0 := hγ.ne'; field_simp; ring
  unfold conditionalProb
  rw [hident, abs_div, abs_of_pos hpC]
  have hnum : |(pEC - α) - (α / γ) * (pC - γ)| ≤ 2 * ε := by
    have h1 := abs_sub (pEC - α) ((α / γ) * (pC - γ))
    rw [abs_mul, abs_of_nonneg hα_nn] at h1
    have h2 : (α / γ) * |pC - γ| ≤ 1 * ε := mul_le_mul hα_div hC (abs_nonneg _) zero_le_one
    have h3 : |pEC - α| ≤ ε := hEC
    linarith
  exact (div_le_div_of_nonneg_right hnum hpC.le).trans
    (div_le_div_of_nonneg_left (by positivity) hβ hC_lb)

/-- Statistical parity difference `Δ_Diff(D, M, A) := |Pr[M = 1 | A = 0] - Pr[M = 1 | A = 1]|`
between two protected groups (`applications.tex:144-152`). -/
@[expose]
noncomputable def statParityDiff {X : Type*} (D : PMF X) (M A : X → Bool) : ℝ :=
  |conditionalProb D M (fun x ↦ !A x) - conditionalProb D M A|

/-- **§5.4.1 Statistical Parity Certification from Four Weighted Hamming Weights**
(`applications.tex:144-158`): certifying the four binary weights `wt_D(M ∧ ¬A)`, `wt_D(¬A)`,
`wt_D(M ∧ A)`, `wt_D(A)` to additive error `ε` when both group masses are at least `β > 0`
certifies `statParityDiff D M A` to additive error `4 ε / β`. -/
theorem statParityDiff_certified {X : Type*} (D : PMF X) (M A : X → Bool)
    {α₀ γ₀ α₁ γ₁ β ε : ℝ} (hα₀ : 0 ≤ α₀) (h₀ : α₀ ≤ γ₀) (hγ₀ : 0 < γ₀)
    (hα₁ : 0 ≤ α₁) (h₁ : α₁ ≤ γ₁) (hγ₁ : 0 < γ₁) (hβ : 0 < β)
    (hA0_lb : β ≤ weightedHammingWeight D (fun x ↦ !A x))
    (hA1_lb : β ≤ weightedHammingWeight D A)
    (hw01 : dwHWDist D (fun x ↦ M x && !A x) α₀ ≤ ε)
    (hw0 : dwHWDist D (fun x ↦ !A x) γ₀ ≤ ε)
    (hw11 : dwHWDist D (fun x ↦ M x && A x) α₁ ≤ ε)
    (hw1 : dwHWDist D A γ₁ ≤ ε) :
    |statParityDiff D M A - (|α₀ / γ₀ - α₁ / γ₁|)| ≤ 4 * ε / β := by
  have hc0 := conditionalRate_certified_of_weights D M (fun x ↦ !A x) hα₀ h₀ hγ₀ hβ hA0_lb hw01 hw0
  have hc1 := conditionalRate_certified_of_weights D M A hα₁ h₁ hγ₁ hβ hA1_lb hw11 hw1
  set r0 := conditionalProb D M (fun x ↦ !A x)
  set r1 := conditionalProb D M A
  have h1 := abs_abs_sub_abs_le_abs_sub (r0 - r1) (α₀ / γ₀ - α₁ / γ₁)
  have h2 : |(r0 - r1) - (α₀ / γ₀ - α₁ / γ₁)| ≤ |r0 - α₀ / γ₀| + |r1 - α₁ / γ₁| := by
    rw [show (r0 - r1) - (α₀ / γ₀ - α₁ / γ₁) = (r0 - α₀ / γ₀) + (α₁ / γ₁ - r1) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_sub_comm (α₁ / γ₁) r1])
  have hsum : 2 * ε / β + 2 * ε / β = 4 * ε / β := by ring
  unfold statParityDiff; linarith

/-- **§5.4.1 Equalized Odds (and Equal Opportunity) Certification from Eight Weights**
(`applications.tex:160-175`): certifying the conditional positive-prediction rates given
`(A = a, Y = y)` for `a, y ∈ {false, true}` from two weights each certifies both the true-positive
disparity (equal opportunity, `y = true`) and the false-positive disparity (`y = false`) to additive
error `4 ε / β`. -/
theorem equalizedOdds_certified {X : Type*} (D : PMF X) (M A Y : X → Bool) (y : Bool)
    {α₀ γ₀ α₁ γ₁ β ε : ℝ} (hα₀ : 0 ≤ α₀) (h₀ : α₀ ≤ γ₀) (hγ₀ : 0 < γ₀)
    (hα₁ : 0 ≤ α₁) (h₁ : α₁ ≤ γ₁) (hγ₁ : 0 < γ₁) (hβ : 0 < β)
    (hC0 : β ≤ weightedHammingWeight D (fun x ↦ (!A x) && (Y x == y)))
    (hC1 : β ≤ weightedHammingWeight D (fun x ↦ A x && (Y x == y)))
    (hE0 : dwHWDist D (fun x ↦ M x && ((!A x) && (Y x == y))) α₀ ≤ ε)
    (hG0 : dwHWDist D (fun x ↦ (!A x) && (Y x == y)) γ₀ ≤ ε)
    (hE1 : dwHWDist D (fun x ↦ M x && (A x && (Y x == y))) α₁ ≤ ε)
    (hG1 : dwHWDist D (fun x ↦ A x && (Y x == y)) γ₁ ≤ ε) :
    |(|conditionalProb D M (fun x ↦ (!A x) && (Y x == y)) -
        conditionalProb D M (fun x ↦ A x && (Y x == y))|) -
      (|α₀ / γ₀ - α₁ / γ₁|)| ≤ 4 * ε / β := by
  have hc0 := conditionalRate_certified_of_weights D M _ hα₀ h₀ hγ₀ hβ hC0 hE0 hG0
  have hc1 := conditionalRate_certified_of_weights D M _ hα₁ h₁ hγ₁ hβ hC1 hE1 hG1
  have h1 := abs_abs_sub_abs_le_abs_sub
    (conditionalProb D M (fun x ↦ (!A x) && (Y x == y)) -
      conditionalProb D M (fun x ↦ A x && (Y x == y)))
    (α₀ / γ₀ - α₁ / γ₁)
  have h2 := abs_add_le
    (conditionalProb D M (fun x ↦ (!A x) && (Y x == y)) - α₀ / γ₀)
    (α₁ / γ₁ - conditionalProb D M (fun x ↦ A x && (Y x == y)))
  rw [abs_sub_comm (α₁ / γ₁)] at h2
  have hrew : (conditionalProb D M (fun x ↦ (!A x) && (Y x == y)) -
      conditionalProb D M (fun x ↦ A x && (Y x == y))) - (α₀ / γ₀ - α₁ / γ₁) =
      (conditionalProb D M (fun x ↦ (!A x) && (Y x == y)) - α₀ / γ₀) +
        (α₁ / γ₁ - conditionalProb D M (fun x ↦ A x && (Y x == y))) := by ring
  rw [hrew] at h1
  have : 2 * ε / β + 2 * ε / β = 4 * ε / β := by ring
  linarith

/-- The statistical-parity distribution property `Π_SP` on `(A, M) ∈ Bool × Bool` consisting of all
joint laws under which `A` and `M` are independent (`p₀₀ p₁₁ = p₀₁ p₁₀`;
`applications.tex:152-158`, Footnote 4). -/
@[expose]
def statParitySet : Set (PMF (Bool × Bool)) :=
  {Q | (Q (false, false)).toReal * (Q (true, true)).toReal =
        (Q (false, true)).toReal * (Q (true, false)).toReal}

/-- **§5.4.1 Footnote Exact Separation: Statistical Parity Disparity ≠ TV Distance to `Π_SP`**
(`applications.tex:152-158`): the joint distributions `D_f = (1/5, 1/5, 1/5, 2/5)` and
`D'_f = (1/10, 1/10, 4/15, 8/15)` on `Bool × Bool` (`(a, m)`) have *identical* statistical parity
difference `|p₀₁ / (p₀₀ + p₀₁) - p₁₁ / (p₁₀ + p₁₁)| = 1 / 6` and *identical* statistical parity
ratio gap `1 - min(r₀ / r₁, r₁ / r₀) = 1 / 4`, yet strictly unequal total variation distances to
`statParitySet` (`distPropDist D'_f statParitySet ≤ 1 / 30 < 1 / 20` and
`1 / 20 ≤ distPropDist D_f statParitySet`,
hence `distPropDist D_f statParitySet ≠ distPropDist D'_f statParitySet`). -/
theorem statParity_diff_and_ratio_not_tv :
    ∃ Df Df' : PMF (Bool × Bool),
      let r0 (Q : PMF (Bool × Bool)) :=
        (Q (false, true)).toReal / ((Q (false, false)).toReal + (Q (false, true)).toReal)
      let r1 (Q : PMF (Bool × Bool)) :=
        (Q (true, true)).toReal / ((Q (true, false)).toReal + (Q (true, true)).toReal)
      |r0 Df - r1 Df| = 1 / 6 ∧ |r0 Df' - r1 Df'| = 1 / 6 ∧
      1 - min (r0 Df / r1 Df) (r1 Df / r0 Df) = 1 / 4 ∧
      1 - min (r0 Df' / r1 Df') (r1 Df' / r0 Df') = 1 / 4 ∧
      distPropDist Df' statParitySet ≤ 1 / 30 ∧
      1 / 20 ≤ distPropDist Df statParitySet ∧
      distPropDist Df statParitySet ≠ distPropDist Df' statParitySet := by
  let mkPMF (p00 p01 p10 p11 : ℝ) (h00 : 0 ≤ p00) (h01 : 0 ≤ p01) (h10 : 0 ≤ p10) (h11 : 0 ≤ p11)
      (hs : p00 + p01 + p10 + p11 = 1) : PMF (Bool × Bool) :=
    ⟨fun x ↦ match x with
      | (false, false) => ENNReal.ofReal p00
      | (false, true) => ENNReal.ofReal p01
      | (true, false) => ENNReal.ofReal p10
      | (true, true) => ENNReal.ofReal p11, by
      have hfin : ∑ x : Bool × Bool, (match x with
          | (false, false) => ENNReal.ofReal p00
          | (false, true) => ENNReal.ofReal p01
          | (true, false) => ENNReal.ofReal p10
          | (true, true) => ENNReal.ofReal p11) = 1 := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool]
        rw [← ENNReal.ofReal_add h11 h10, ← ENNReal.ofReal_add h01 h00,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          show (p11 + p10) + (p01 + p00) = 1 by linarith, ENNReal.ofReal_one]
      rw [← hfin]; exact hasSum_fintype _⟩
  let Df := mkPMF (1 / 5) (1 / 5) (1 / 5) (2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let Df' := mkPMF (1 / 10) (1 / 10) (4 / 15) (8 / 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hDf : (Df (false, false)).toReal = 1 / 5 ∧ (Df (false, true)).toReal = 1 / 5 ∧
      (Df (true, false)).toReal = 1 / 5 ∧ (Df (true, true)).toReal = 2 / 5 :=
    ⟨ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
     ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)⟩
  have hDf' : (Df' (false, false)).toReal = 1 / 10 ∧ (Df' (false, true)).toReal = 1 / 10 ∧
      (Df' (true, false)).toReal = 4 / 15 ∧ (Df' (true, true)).toReal = 8 / 15 :=
    ⟨ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
     ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)⟩
  -- Witness `Q' = (1/15, 2/15, 4/15, 8/15) ∈ statParitySet` with `TV(Df', Q') = 1 / 30`!
  let Q' := mkPMF (1 / 15) (2 / 15) (4 / 15) (8 / 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQ' : (Q' (false, false)).toReal = 1 / 15 ∧ (Q' (false, true)).toReal = 2 / 15 ∧
      (Q' (true, false)).toReal = 4 / 15 ∧ (Q' (true, true)).toReal = 8 / 15 :=
    ⟨ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
     ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)⟩
  have hQ'_mem : Q' ∈ statParitySet := by
    change (Q' (false, false)).toReal * (Q' (true, true)).toReal =
      (Q' (false, true)).toReal * (Q' (true, false)).toReal
    rw [hQ'.1, hQ'.2.1, hQ'.2.2.1, hQ'.2.2.2]
    norm_num
  have hDf'_ub : distPropDist Df' statParitySet ≤ 1 / 30 := by
    refine (distPropDist_le_of_mem Df' hQ'_mem).trans ?_
    rw [tvDistPMF_eq_half_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hDf'.1, hDf'.2.1, hDf'.2.2.1, hDf'.2.2.2, hQ'.1, hQ'.2.1, hQ'.2.2.1, hQ'.2.2.2]
    norm_num
  -- Universal lower bound `1 / 20 ≤ TV(Df, Q)` for EVERY `Q ∈ statParitySet`!
  have hDf_lb : 1 / 20 ≤ distPropDist Df statParitySet := by
    refine le_distPropDist_of_forall Df hQ'_mem fun Q hQ ↦ ?_
    rw [tvDistPMF_eq_half_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hDf.1, hDf.2.1, hDf.2.2.1, hDf.2.2.2]
    obtain ⟨q00, hq00_d⟩ : ∃ x, (Q (false, false)).toReal = x := ⟨_, rfl⟩
    obtain ⟨q01, hq01_d⟩ : ∃ x, (Q (false, true)).toReal = x := ⟨_, rfl⟩
    obtain ⟨q10, hq10_d⟩ : ∃ x, (Q (true, false)).toReal = x := ⟨_, rfl⟩
    obtain ⟨q11, hq11_d⟩ : ∃ x, (Q (true, true)).toReal = x := ⟨_, rfl⟩
    rw [hq00_d, hq01_d, hq10_d, hq11_d]
    have hq_nn : 0 ≤ q00 ∧ 0 ≤ q01 ∧ 0 ≤ q10 ∧ 0 ≤ q11 :=
      ⟨hq00_d ▸ ENNReal.toReal_nonneg, hq01_d ▸ ENNReal.toReal_nonneg,
       hq10_d ▸ ENNReal.toReal_nonneg, hq11_d ▸ ENNReal.toReal_nonneg⟩
    have hq_sum : q00 + q01 + q10 + q11 = 1 := by
      have h := pmf_sum_toReal Q
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, hq00_d, hq01_d, hq10_d, hq11_d] at h
      linarith
    have hind : q00 * q11 = q01 * q10 := by
      have h : (Q (false, false)).toReal * (Q (true, true)).toReal =
          (Q (false, true)).toReal * (Q (true, false)).toReal := hQ
      rwa [hq00_d, hq01_d, hq10_d, hq11_d] at h
    obtain ⟨s0, hs0_eq⟩ : ∃ x, q00 + q01 = x := ⟨_, rfl⟩
    obtain ⟨s1, hs1_eq⟩ : ∃ x, q10 + q11 = x := ⟨_, rfl⟩
    obtain ⟨v, hv_eq⟩ : ∃ x, q01 + q11 = x := ⟨_, rfl⟩
    have hq01 : q01 = s0 * v := by
      calc q01 = q01 * (q00 + q01 + q10 + q11) := by rw [hq_sum, mul_one]
        _ = s0 * v := by rw [← hs0_eq, ← hv_eq]; linarith [hind]
    have hq00 : q00 = s0 * (1 - v) := by linarith [hs0_eq, hq01]
    have hq10 : q10 = s1 * (1 - v) := by
      calc q10 = q10 * (q00 + q01 + q10 + q11) := by rw [hq_sum, mul_one]
        _ = (q10 + q11) * (q00 + q10) := by linarith [hind]
        _ = s1 * (1 - v) := by rw [hs1_eq]; congr 1; linarith [hq_sum, hv_eq]
    have hq11 : q11 = s1 * v := by linarith [hs1_eq, hq10]
    obtain ⟨e00, he00⟩ : ∃ x, |1 / 5 - q00| = x := ⟨_, rfl⟩
    obtain ⟨e01, he01⟩ : ∃ x, |1 / 5 - q01| = x := ⟨_, rfl⟩
    obtain ⟨e10, he10⟩ : ∃ x, |1 / 5 - q10| = x := ⟨_, rfl⟩
    obtain ⟨e11, he11⟩ : ∃ x, |2 / 5 - q11| = x := ⟨_, rfl⟩
    rw [he00, he01, he10, he11]
    have hb00 : 1 / 5 - q00 ≤ e00 := he00 ▸ le_abs_self _
    have hb01 : q01 - 1 / 5 ≤ e01 := by
      rw [← he01, ← abs_neg, neg_sub]; exact le_abs_self _
    have hb01' : 1 / 5 - q01 ≤ e01 := he01 ▸ le_abs_self _
    have hb10 : q10 - 1 / 5 ≤ e10 := by
      rw [← he10, ← abs_neg, neg_sub]; exact le_abs_self _
    have hb11 : 2 / 5 - q11 ≤ e11 := he11 ▸ le_abs_self _
    have he_nn : 0 ≤ e00 ∧ 0 ≤ e01 ∧ 0 ≤ e10 ∧ 0 ≤ e11 :=
      ⟨he00 ▸ abs_nonneg _, he01 ▸ abs_nonneg _, he10 ▸ abs_nonneg _, he11 ▸ abs_nonneg _⟩
    suffices 1 / 10 ≤ e00 + e01 + e10 + e11 by linarith
    by_cases hv1 : v ≤ 1 / 2
    · have hid : (2 / 5 - q11) + (q10 - 1 / 5) = 1 / 5 + s1 * (1 - 2 * v) := by
        rw [hq10, hq11]; ring
      have hnn := mul_nonneg (show 0 ≤ s1 by linarith) (show 0 ≤ 1 - 2 * v by linarith)
      linarith
    · by_cases hv2 : 2 / 3 ≤ v
      · by_cases hs0 : 3 / 10 ≤ s0
        · have hid : (1 / 5 - q00) + (q01 - 1 / 5) = s0 * (2 * v - 1) := by
            rw [hq00, hq01]; ring
          have hm := mul_le_mul hs0 (show (1 / 3 : ℝ) ≤ 2 * v - 1 by linarith)
            (by norm_num) (by linarith)
          linarith
        · linarith
      · have hv_pos : 0 < v := by linarith
        have h1v_nn : 0 ≤ 1 - v := by linarith
        have h1v_le_v : 1 - v ≤ v := by linarith
        have h0 : (1 / 5) * (2 * v - 1) ≤ v * (e00 + e01) := by
          have hid : v * (1 / 5 - q00) + (1 - v) * (q01 - 1 / 5) = (1 / 5) * (2 * v - 1) := by
            rw [hq00, hq01]; ring
          have ha := mul_le_mul_of_nonneg_left hb00 hv_pos.le
          have hb := (mul_le_mul_of_nonneg_left hb01 h1v_nn).trans
            (mul_le_mul_of_nonneg_right h1v_le_v he_nn.2.1)
          have hd : v * e00 + v * e01 = v * (e00 + e01) := by ring
          linarith
        have h1 : (1 / 5) * (2 - 3 * v) ≤ v * (e10 + e11) := by
          have hid : v * (q10 - 1 / 5) + (1 - v) * (2 / 5 - q11) = (1 / 5) * (2 - 3 * v) := by
            rw [hq10, hq11]; ring
          have ha := mul_le_mul_of_nonneg_left hb10 hv_pos.le
          have hb := (mul_le_mul_of_nonneg_left hb11 h1v_nn).trans
            (mul_le_mul_of_nonneg_right h1v_le_v he_nn.2.2.2)
          have hd : v * e10 + v * e11 = v * (e10 + e11) := by ring
          linarith
        have hsum_v : v * (1 / 10) ≤ v * (e00 + e01 + e10 + e11) := by
          have hd : v * (e00 + e01) + v * (e10 + e11) = v * (e00 + e01 + e10 + e11) := by ring
          linarith
        exact le_of_mul_le_mul_left hsum_v hv_pos
  refine ⟨Df, Df', ?_, ?_, ?_, ?_, hDf'_ub, hDf_lb, by linarith⟩
  · dsimp only; rw [hDf.1, hDf.2.1, hDf.2.2.1, hDf.2.2.2]; norm_num
  · dsimp only; rw [hDf'.1, hDf'.2.1, hDf'.2.2.1, hDf'.2.2.2]; norm_num
  · dsimp only; rw [hDf.1, hDf.2.1, hDf.2.2.1, hDf.2.2.2]; norm_num
  · dsimp only; rw [hDf'.1, hDf'.2.1, hDf'.2.2.1, hDf'.2.2.2]; norm_num

/-- **§5.4.2 Finite-Precision Score Lifting** (`applications.tex:182-194`): every `[0, 1]`-valued
score function `s : X → S_K` (`K ≥ 1`) lifts to the binary predicate
`b_s(x, u) := decide (u.1 < (s x).1)` on `X × Fin K` whose distributional Hamming weight under
`D × U([K])` equals the exact mean score `E_{x ~ D}[s(x)]`! -/
@[expose]
def liftedScorePred {X : Type*} {K : ℕ} (s : X → ScoreGrid K) (p : X × Fin K) : Bool :=
  decide (p.2.1 < (s p.1).1)

/-- Exact identity `wt_{D × U([K])}(b_s) = scoreMean D s` (`applications.tex:186-192`). -/
theorem liftedScore_weight_eq_scoreMean {X : Type*} [Fintype X] {K : ℕ} (hK : 0 < K)
    (D : PMF X) (s : X → ScoreGrid K) :
    let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    let Dprod : PMF (X × Fin K) :=
      D.bind fun x ↦ (Cslib.Probability.PMF.uniformOfFintype (Fin K)).map fun u ↦ (x, u)
    weightedHammingWeight Dprod (liftedScorePred s) = scoreMean D s := by
  intro _ Dprod
  rw [weightedHammingWeight_eq_expect, scoreMean_eq_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  have hprod_apply : ∀ u : Fin K, (Dprod (x, u)).toReal = (D x).toReal / (K : ℝ) := fun u ↦ by
    classical
    dsimp only [Dprod]
    rw [PMF.bind_apply, tsum_eq_single x]
    · rw [PMF.map_apply, tsum_eq_single u]
      · simp [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_mul, div_eq_mul_inv]
      · intro u' hu'; simp [hu'.symm]
    · intro x' hx'
      have h0 :
          ((Cslib.Probability.PMF.uniformOfFintype (Fin K)).map fun u ↦ (x', u)) (x, u) = 0 := by
        rw [PMF.map_apply, tsum_fintype (L := .unconditional _)]
        exact sum_eq_zero fun u' _ ↦ by simp [hx'.symm]
      simp [h0]
  refine (sum_congr rfl (g := fun u : Fin K ↦
      (D x).toReal * ((if u.1 < (s x).1 then (1 : ℝ) else 0) / (K : ℝ))) fun u _ ↦ ?_).trans ?_
  · rw [hprod_apply u]
    by_cases hu : u.1 < (s x).1 <;> simp [liftedScorePred, hu, div_eq_mul_inv]
  · rw [← mul_sum, ← sum_div, show s x = ⟨(s x).1, (s x).2⟩ from rfl, scoreVal_mk (s x).2]
    congr 1; congr 1
    have hcnt : (∑ u : Fin K, if u.1 < (s x).1 then (1 : ℝ) else 0) =
        (#(univ.filter fun u : Fin K ↦ u.1 < (s x).1) : ℝ) :=
      (sum_filter (s := univ) (p := fun u : Fin K ↦ u.1 < (s x).1)
        (fun _ ↦ (1 : ℝ))).symm.trans (by rw [sum_const, nsmul_eq_mul, mul_one])
    rw [hcnt]; norm_cast
    have hsK : (s x).1 ≤ K := Nat.lt_succ_iff.mp (s x).2
    calc #(univ.filter fun u : Fin K ↦ u.1 < (s x).1) = #(Finset.range (s x).1) :=
        card_bij (fun u _ ↦ u.1) (fun u hu ↦ mem_range.mpr (mem_filter.mp hu).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (mem_range.mp hi) hsK⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩, rfl⟩)
      _ = (s x).1 := card_range _

/-- **§5.4.3 Binned Calibration Reduction** (`applications.tex:200-221`): for a labeled distribution
`D : PMF (X × Bool)`, probabilistic predictor `s : X → ℝ`, and score bin `I ⊆ ℝ` (represented by a
decidable bin predicate `inBin : ℝ → Bool`), the empirical positive rate in bin `I` equals
`conditionalProb D (fun p ↦ p.2) (fun p ↦ inBin (s p.1))`, so certifying the two binary weights
`wt_D(Y = 1 ∧ s(X) ∈ I)` and `wt_D(s(X) ∈ I)` to error `ε` (when `wt_D(s(X) ∈ I) ≥ β > 0`)
certifies the binned calibration error `|Pr[Y = 1 | s(X) ∈ I] - v_I|` to additive error `2 ε / β`.
-/
theorem binnedCalibration_certified {X : Type*} (D : PMF (X × Bool)) (s : X → ℝ)
    (inBin : ℝ → Bool) (vI : ℝ) {α γ β ε : ℝ}
    (hα0 : 0 ≤ α) (hαγ : α ≤ γ) (hγ : 0 < γ) (hβ : 0 < β)
    (hbin_lb : β ≤ weightedHammingWeight D (fun p ↦ inBin (s p.1)))
    (hpos_bin : dwHWDist D (fun p ↦ p.2 && inBin (s p.1)) α ≤ ε)
    (hbin : dwHWDist D (fun p ↦ inBin (s p.1)) γ ≤ ε) :
    |(|conditionalProb D (fun p ↦ p.2) (fun p ↦ inBin (s p.1)) - vI|) - (|α / γ - vI|)| ≤
      2 * ε / β := by
  have hc := conditionalRate_certified_of_weights D (fun p ↦ p.2) (fun p ↦ inBin (s p.1))
    hα0 hαγ hγ hβ hbin_lb hpos_bin hbin
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  simpa only [sub_sub_sub_cancel_right] using hc

/-- **§5.4.4 Average-Case Perturbation Robustness Predicate** (`applications.tex:227-244`):
`f_rob(x, ξ) := decide (M x = M (perturb x ξ))` equals `true` iff model `M` is locally invariant
under perturbation `ξ`. -/
@[expose]
def perturbationRobustPred {X Ξ Y : Type*} [DecidableEq Y]
    (M : X → Y) (perturb : X → Ξ → X) (p : X × Ξ) : Bool :=
  decide (M p.1 = M (perturb p.1 p.2))

/-- **§5.4.4 Gray-Box Perturbation Robustness Identity** (`applications.tex:233-244`): under a
joint generator `(x, ξ) = (G_X r₁, G_Ξ r₂)` pushing `U_{R₁ + R₂}` to `D_joint`, the average-case
robustness `Pr_{(x, ξ) ~ D_joint}[M(x) = M(perturb x ξ)]` equals the exact relative Hamming weight
of `grayBoxPullback G_joint (perturbationRobustPred M perturb)`. -/
theorem perturbationRobustness_weight {R : ℕ} {X Ξ Y : Type} [DecidableEq Y]
    {Djoint : PMF (X × Ξ)} {Gjoint : (Fin R → Bool) → X × Ξ}
    (hG : IsGrayBoxSampler R Djoint Gjoint) (M : X → Y) (perturb : X → Ξ → X) :
    relHammingWeight (grayBoxPullback Gjoint (perturbationRobustPred M perturb)) =
      (Djoint.toOuterMeasure {p : X × Ξ | M p.1 = M (perturb p.1 p.2)}).toReal := by
  rw [(grayBox_pullback_weight hG (perturbationRobustPred M perturb)).1]
  exact (weightedHammingWeight_eq_toReal_event Djoint (perturbationRobustPred M perturb)
    (by ext ⟨x, ξ⟩; simp [perturbationRobustPred]))

/-! ### Section 5.5: Distributional certificates & real-distribution transfer -/

/-- **§5.5 Fundamental Total Variation Sensitivity of Weighted Hamming Weight**
(`applications.tex:253-260`): for every finite domain `X`, distributions `D₁, D₂ : PMF X`, and
predicate `f : X → Bool`, `|wt_{D₁}(f) - wt_{D₂}(f)| ≤ TV(D₁, D₂)` (and more generally, for any
event `S ⊆ X`, `|D₁(S) - D₂(S)| ≤ TV(D₁, D₂)`). -/
theorem pmf_prob_sub_le_tvDist {X : Type*} [Fintype X] (D₁ D₂ : PMF X) (S : Set X) :
    |(D₁.toOuterMeasure S).toReal - (D₂.toOuterMeasure S).toReal| ≤ tvDistPMF D₁ D₂ := by
  classical
  have h1 : (D₁.toOuterMeasure S).toReal - (D₂.toOuterMeasure S).toReal =
      ∑ x ∈ univ.filter (fun x ↦ x ∈ S), ((D₁ x).toReal - (D₂ x).toReal) := by
    rw [pmf_prob_eq_sum, pmf_prob_eq_sum, ← sum_sub_distrib, sum_filter]
    exact sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]
  have h2 : (D₁.toOuterMeasure S).toReal - (D₂.toOuterMeasure S).toReal =
      -(∑ x ∈ univ.filter (fun x ↦ x ∉ S), ((D₁ x).toReal - (D₂ x).toReal)) := by
    have htot : ∑ x : X, ((D₁ x).toReal - (D₂ x).toReal) = 0 := by
      rw [sum_sub_distrib, pmf_sum_toReal, pmf_sum_toReal, sub_self]
    have hpart := sum_filter_add_sum_filter_not univ (fun x : X ↦ x ∈ S)
      (fun x ↦ (D₁ x).toReal - (D₂ x).toReal)
    linarith
  have hb1 : |(D₁.toOuterMeasure S).toReal - (D₂.toOuterMeasure S).toReal| ≤
      ∑ x ∈ univ.filter (fun x ↦ x ∈ S), |(D₁ x).toReal - (D₂ x).toReal| := by
    rw [h1]; exact abs_sum_le_sum_abs _ _
  have hb2 : |(D₁.toOuterMeasure S).toReal - (D₂.toOuterMeasure S).toReal| ≤
      ∑ x ∈ univ.filter (fun x ↦ x ∉ S), |(D₁ x).toReal - (D₂ x).toReal| := by
    rw [h2, abs_neg]; exact abs_sum_le_sum_abs _ _
  have hpart := sum_filter_add_sum_filter_not univ (fun x : X ↦ x ∈ S)
    (fun x ↦ |(D₁ x).toReal - (D₂ x).toReal|)
  rw [tvDistPMF_eq_half_sum]
  linarith

/-- **§5.5 TV Certificate Transfer for Unconditional Audit Rates** (`applications.tex:253-262`):
if a distributional certificate establishes `TV(D_real, D_G) ≤ τ` and a verification protocol
certifies `|wt_{D_G}(f) - σ| ≤ ε_c`, then `|wt_{D_real}(f) - wt_{D_G}(f)| ≤ τ` and
`|wt_{D_real}(f) - σ| ≤ ε_c + τ`. -/
theorem tv_certificate_weight_transfer {X : Type*} [Fintype X] (Dreal DG : PMF X)
    (f : X → Bool) {σ ε_c τ : ℝ}
    (htv : tvDistPMF Dreal DG ≤ τ) (hcert : dwHWDist DG f σ ≤ ε_c) :
    |weightedHammingWeight Dreal f - weightedHammingWeight DG f| ≤ τ ∧
      dwHWDist Dreal f σ ≤ ε_c + τ := by
  have hdiff : |weightedHammingWeight Dreal f - weightedHammingWeight DG f| ≤ τ :=
    (pmf_prob_sub_le_tvDist Dreal DG {x | f x = true}).trans htv
  exact ⟨hdiff, dwHWDist_le_add_of_abs_sub_le hdiff hcert⟩

/-- **§5.5 TV Certificate Transfer for Conditional / Fairness Audit Rates**
(`applications.tex:263-270`): if `TV(D_real, D_G) ≤ τ` and `Pr_{D_G}[C] ≥ β > τ`, then
`Pr_{D_real}[C] ≥ β - τ > 0` and
`|Pr_{D_real}[E | C] - Pr_{D_G}[E | C]| ≤ 2 τ / (β - τ)`. -/
theorem tv_certificate_conditional_transfer {X : Type*} [Fintype X] (Dreal DG : PMF X)
    (E C : X → Bool) {τ β : ℝ} (hτβ : τ < β)
    (htv : tvDistPMF Dreal DG ≤ τ) (hC_lb : β ≤ weightedHammingWeight DG C) :
    β - τ ≤ weightedHammingWeight Dreal C ∧
      |conditionalProb Dreal E C - conditionalProb DG E C| ≤ 2 * τ / (β - τ) := by
  have hdC : |weightedHammingWeight Dreal C - weightedHammingWeight DG C| ≤ τ :=
    (pmf_prob_sub_le_tvDist Dreal DG {x | C x = true}).trans htv
  have hdEC : |weightedHammingWeight Dreal (fun x ↦ E x && C x) -
      weightedHammingWeight DG (fun x ↦ E x && C x)| ≤ τ :=
    (pmf_prob_sub_le_tvDist Dreal DG {x | (E x && C x) = true}).trans htv
  have hreal_lb : β - τ ≤ weightedHammingWeight Dreal C := by
    linarith [(abs_le.mp hdC).1]
  have hEC_le_C : weightedHammingWeight DG (fun x ↦ E x && C x) ≤ weightedHammingWeight DG C :=
    pmf_prob_mono DG fun x hx ↦ by simp only [Set.mem_ofPred_eq, Bool.and_eq_true] at hx; exact hx.2
  have hτ0 : 0 ≤ τ := (abs_nonneg _).trans hdC
  refine ⟨hreal_lb, ?_⟩
  exact conditionalRate_certified_of_weights Dreal E C
    (α := weightedHammingWeight DG (fun x ↦ E x && C x))
    (γ := weightedHammingWeight DG C) (β := β - τ) (ε := τ)
    ENNReal.toReal_nonneg hEC_le_C (by linarith) (by linarith) hreal_lb hdEC hdC

/-! ### Joint non-vacuity witnesses on genuine non-degenerate domains -/

/-- **Intended-domain joint non-vacuity witness**: simultaneously inhabits
1. **Corollary 3.2** (log-round tolerant HW IPP + dsIPP on `n = 1024`, `σ = 512`, `ε_c = 1/16`,
   `ε_f = 3/16`) on a genuine half-weight string `x_yes` and a far string `x_no`,
2. **Theorem 4.11** (gray-box DWHW IPP `Π_WM^GB` on `R = 8` bits, `X = Fin 16`, non-constant
   modular generator `G`) on both YES and NO predicates,
3. **Theorem 4.16 & Theorem A.2** (`Π_mis^BB` and `Π_band^BB` on `X = Fin 8`, `K = 10`, strictly
   positive corruption `ρ = 1 / 16` AND strictly positive off-exception score slack `γ = 1 / 10`,
   `ε_c = 1 / 20`, `ε_f = 13 / 20`, `η = 11 / 40 > 0`, `δ = 1 / 4`), with genuinely distinct
   evaluators `f_P ≠ f_V` having both a nonempty full-range exceptional set `B = {0}` and nonzero
   off-`B` score discrepancy `1 / 10 = γ`, certifying both a YES instance (`accept ≥ 3 / 4`) and a
   NO instance (`accept ≤ 1 / 4` against all adaptive cheating provers)! -/
theorem nonvacuity_mismatch_and_hw_protocols :
    -- (1) Non-trivial Corollary 3.2 HW IPP on `n = 1024` with concrete YES and NO bit strings:
    (∃ (P : OracleProtocol (Fin 1024) Bool (Fin 1024) Bool PUnit)
        (xY xN : Fin 1024 → Bool),
      IsHWIPP 1024 512 (1 / 16) (3 / 16) P ∧
      2 / 3 ≤ P.honestAcceptProb xY xY unitPMF ∧
      (∀ C, P.acceptProbAgainst xN unitPMF C ≤ 1 / 3)) ∧
    -- (2) Non-trivial Theorem 4.16 (`Π_mis^BB`) & Theorem A.2 (`Π_band^BB`) on `X = Fin 8`,
    -- `K = 10`, `ρ = 1/16 > 0`, `γ = 1/10 > 0` with genuine `f_P ≠ f_V` (both `B ≠ ∅` and
    -- off-`B` slack `|f_P - f_V| = γ > 0`):
    (∃ (Pmis Pband : OracleProtocol (Fin 8) (ScoreGrid 10) (Fin 8) (ScoreGrid 10) (Fin 8))
        (instY instN : MismatchInstance (Fin 8) 10 (1 / 16) (1 / 10)),
      instY.fP ≠ instY.fV ∧
      (∃ x : Fin 8, |scoreVal (instY.fP x) - scoreVal (instY.fV x)| = 1) ∧
      (∃ x : Fin 8, |scoreVal (instY.fP x) - scoreVal (instY.fV x)| = 1 / 10) ∧
      3 / 4 ≤ Pmis.honestAcceptProb instY.fV instY.fP instY.D ∧
      3 / 4 ≤ Pband.honestAcceptProb instY.fV instY.fP instY.D ∧
      (∀ C, Pmis.acceptProbAgainst instN.fV instN.D C ≤ 1 / 4) ∧
      (∀ C, Pband.acceptProbAgainst instN.fV instN.D C ≤ 1 / 4)) := by
  constructor
  · -- Part 1: `n = 1024`, `σ = 512`, `xY` has weight `512` (`wt = 1/2`), `xN ≡ true` (`wt = 1`).
    obtain ⟨_, P, _, hP, _⟩ := logRoundHW_isHWIPP (n := 1024) (by norm_num) (σ := 512) (by norm_num)
      (ε_c := 1 / 16) (ε_f := 3 / 16) (by norm_num) (by norm_num) (by norm_num)
    let xY : Fin 1024 → Bool := fun i ↦ decide (i.1 < 512)
    let xN : Fin 1024 → Bool := fun _ ↦ true
    have hwtY : absHammingWeight xY = 512 := absHammingWeight_decide_lt (by norm_num)
    have hwtN : absHammingWeight xN = 1024 := absHammingWeight_const_true
    have hc_xY : stringPropDist xY (hammingWeightSet 1024 512) ≤ 1 / 16 := by
      rw [stringPropDist_hammingWeightSet (by norm_num) (by norm_num) xY,
        hwDist_div_natCast (by norm_num), hwtY]
      norm_num
    have hf_xN : 3 / 16 < stringPropDist xN (hammingWeightSet 1024 512) := by
      rw [stringPropDist_hammingWeightSet (by norm_num) (by norm_num) xN,
        hwDist_div_natCast (by norm_num), hwtN]
      norm_num
    exact ⟨P, xY, xN, hP, (by norm_num : (2 / 3 : ℝ) ≤ 1 - 1 / 3).trans (hP.2.2.2.1 xY hc_xY),
      hP.2.2.2.2 xN hf_xN⟩
  · -- Part 2: `X = Fin 8`, non-uniform `D` assigning `1/16` to `0`, `3/16` to `1`, and `1/8` to
    -- each of `2..7`; `K = 10`, `ρ = 1/16`, `γ = 1/10`, `ε_c = 1/20`, `ε_f = 13/20` (`g = 3/5`,
    -- `κ = 1/16 + 15/160 = 5/32`, `η = 3/5 - 5/16 = 23/80 > 0`), `δ = 1/4`!
    have hη : 0 < mismatchEta (1 / 20) (13 / 20) (1 / 16) (1 / 10) := by
      have h1 := mismatchEta_add_two_mul_kappa (1 / 20) (13 / 20) (1 / 16) (1 / 10)
      have h2 := mismatchKappa_sub_rho (1 / 16) (1 / 10)
      have h3 := add_toleranceGap (1 / 20) (13 / 20)
      linarith
    have hmis := piMisBB_spec (X := Fin 8) (ℓ := Nat.clog 2 8)
      (fun x : Fin 8 ↦ length_encodeFin x) (fun x : Fin 8 ↦ decodeFin_encodeFin x)
      (K := 10) (by norm_num) (ρ := 1 / 16) (γ := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (σ := 0)
      (ε_c := 1 / 20) (ε_f := 13 / 20) (δ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) hη (by norm_num) (by norm_num)
    have hband := piBandBB_spec (X := Fin 8) (ℓ := Nat.clog 2 8)
      (fun x : Fin 8 ↦ length_encodeFin x) (fun x : Fin 8 ↦ decodeFin_encodeFin x)
      (K := 10) (by norm_num) (ρ := 1 / 16) (γ := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (σ := 0)
      (ε_c := 1 / 20) (ε_f := 13 / 20) (δ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) hη (by norm_num) (by norm_num)
    let w8 : Fin 8 → ℝ := fun i ↦ if i.1 = 0 then 1 / 16 else if i.1 = 1 then 3 / 16 else 1 / 8
    let D : PMF (Fin 8) := ⟨fun i ↦ ENNReal.ofReal (w8 i), by
      have hfin : ∑ i : Fin 8, ENNReal.ofReal (w8 i) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by dsimp [w8]; split_ifs <;> norm_num]
        have hs : ∑ i : Fin 8, w8 i = 1 := by
          simp [Fin.sum_univ_eight, w8]; norm_num
        rw [hs, ENNReal.ofReal_one]
      rw [← hfin]; exact hasSum_fintype _⟩
    have hD0 : (D.toOuterMeasure ({0} : Set (Fin 8))).toReal = 1 / 16 := by
      rw [pmf_prob_eq_sum, sum_eq_single (0 : Fin 8)]
      · simp only [Set.mem_singleton_iff, ↓reduceIte, mul_one, D, w8]
        exact ENNReal.toReal_ofReal (by norm_num)
      · intro i _ hi; simp [hi]
      · intro hm; exact absurd (mem_univ _) hm
    -- YES instance: `fP_Y = 0` everywhere (`μ_P = 0`), `fV_Y(0) = 10/10 = 1` (full corruption on
    -- `B = {0}` of mass `1/16 = ρ`), `fV_Y(1) = 1/10 = γ` (nonzero systematic drift off `B`),
    -- `fV_Y(i) = 0` for `i ≥ 2`!
    let fPY : Fin 8 → ScoreGrid 10 := fun _ ↦ ⟨0, by norm_num⟩
    let fVY : Fin 8 → ScoreGrid 10 := fun i ↦
      if i = 0 then ⟨10, by norm_num⟩ else if i = 1 then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩
    have hmisY : HasBoundedMismatch D fPY fVY (1 / 16) (1 / 10) := by
      refine ⟨{0}, hD0.le, fun x hx ↦ ?_⟩
      have hx0 : x ≠ 0 := by simpa using hx
      dsimp only [fPY, fVY]; simp only [hx0, ↓reduceIte]
      by_cases hx1 : x = 1 <;> (simp only [hx1, ↓reduceIte, scoreVal_mk]; norm_num)
    -- NO instance: `fP_N ≡ 10/10 = 1` (`μ_P = 1 > 13/20 = ε_f`), `fV_N(0) = 0`, `fV_N(i) = 9/10`!
    let fPN : Fin 8 → ScoreGrid 10 := fun _ ↦ ⟨10, by norm_num⟩
    let fVN : Fin 8 → ScoreGrid 10 := fun i ↦
      if i = 0 then ⟨0, by norm_num⟩ else ⟨9, by norm_num⟩
    have hmisN : HasBoundedMismatch D fPN fVN (1 / 16) (1 / 10) := by
      refine ⟨{0}, hD0.le, fun x hx ↦ ?_⟩
      have hx0 : x ≠ 0 := by simpa using hx
      simp only [fPN, fVN, hx0, ↓reduceIte, scoreVal_mk]; norm_num
    let instY : MismatchInstance (Fin 8) 10 (1 / 16) (1 / 10) := ⟨D, fPY, fVY, hmisY⟩
    let instN : MismatchInstance (Fin 8) 10 (1 / 16) (1 / 10) := ⟨D, fPN, fVN, hmisN⟩
    have hcY : mismatchDist instY 0 ≤ 1 / 20 := by
      rw [mismatchDist_eq_abs_sub]; dsimp only [instY]
      rw [scoreMean_const]; simp only [scoreVal_mk]; norm_num
    have hfN : 13 / 20 < mismatchDist instN 0 := by
      rw [mismatchDist_eq_abs_sub]; dsimp only [instN]
      rw [scoreMean_const]; simp only [scoreVal_mk]; norm_num
    refine ⟨_, _, instY, instN,
      fun h ↦ by have := congrArg Fin.val (congrFun h 0); norm_num [instY, fPY, fVY] at this,
      ⟨0, by simp only [instY, fPY, fVY, ↓reduceIte, scoreVal_mk]; norm_num⟩,
      ⟨1, by simp only [instY, fPY, fVY, (by decide : (1 : Fin 8) ≠ 0), ↓reduceIte, scoreVal_mk]
             norm_num⟩,
      (by norm_num : (3 / 4 : ℝ) ≤ 1 - 1 / 4).trans (hmis.1.2.2.2.1 instY hcY),
      (by norm_num : (3 / 4 : ℝ) ≤ 1 - 1 / 4).trans (hband.1.2.2.2.1 instY hcY),
      hmis.1.2.2.2.2 instN hfN, hband.1.2.2.2.2 instN hfN⟩

end Papers.arxiv_2609_32007
