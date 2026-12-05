module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sucheol Lee, Donghwan Kim, "Accelerated
   Algorithms for Stochastic Monotone Inclusions with Fixed Queries", arXiv:2609.35631,
   https://arxiv.org/abs/2609.35631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2609_35631.RRSEGCore

import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Independence.InfinitePi

/-!
# RRSEG Power-Law Tracking, Traversal, Finite-Horizon Certificate, and Equation Bound

Formalization under standard Lean axioms of the stochastic sample stream, one-step tracking,
power-law regularization schedule, envelope closure, traversal criterion, finite-horizon
forward-backward certificate, and equation-case last-iterate bound for Recentered Regularized
Stochastic Extragradient (RRSEG) from *Accelerated Algorithms for Stochastic Monotone Inclusions
with Fixed Queries* (`arXiv:2609.35631`):
1. Interleaved RRSEG sample stream `rrsegInterleave`, `IsRRSEGSampleSeq`, canonical product-space
   realization `isRRSEGSampleSeq_infinitePi`, adaptedness to `prefixFiltration`, $L^2(P)$
   stability, and one-step tracking + distance transport.
2. Power-law schedule `rrsegPowerA`, `rrsegPowerEta`, `rrsegPowerLam` and step-size invariants.
3. One-step envelope closure (Lemma D.5), tracking bounds (Lemma D.6), traversal condition for
   $a_N = L$ (Lemma D.7), Riemann-sum telescoping helpers, core finite-horizon certificate and
   quartic specialization (Proposition D.8), and equation-case last-iterate bound (Corollary D.9).

## Source correspondence

Anchored to `sections/rrseg_fbf_main.tex` (lines 36–127) and
`appendices/rrseg_fbf_proof.tex` (lines 315–623):
- `\label{rr:eq:power-schedule}`, `\label{rr:eq:stepsize-bounds}`: `rrsegPowerA`, `rrsegPowerEta`,
  `rrsegPowerLam`, `rrsegPowerEta_mul_add_le`, `rrsegPowerEta_mul_a_le`.
- `\label{rr:lem:power-closure}` (`\label{rr:eq:power-det}`, `\label{rr:eq:power-noise}`):
  `rrsegPower_det_closure`, `rrsegPower_noise_closure`.
- `\label{rr:lem:power-tracking}` (`\label{rr:eq:power-tracking}`,
  `\label{rr:eq:power-pretransport}`): `rrsegPower_tracking_bound`,
  `rrsegPower_pretransport_bound`.
- `\label{rr:lem:traversal}` (`\label{rr:eq:traversal-condition}`): `rrsegPowerA_eq_of_traversal`.
- `\label{rr:prop:power-certificate}` (`\label{rr:eq:power-core}`, `\label{rr:eq:fb-final}`):
  `rrsegPower_root_residual_bound`, `rrsegPower_core_bound`, `rrsegPower_quartic_fb_bound`.
- `\label{rr:cor:equation}` (`\label{rr:eq:equation-general}`):
  `rrsegPower_equation_last_iterate_bound`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2609_35631

/-! ### 1. Interleaved RRSEG Sample Stream, Adaptedness, $L^2$ Stability, and One-Step Tracking -/

section SampleStream

/-- Interleaved sample stream placing $\xi_k$ at even indices $2k$ and $\zeta_k$ at odd indices
$2k + 1$. -/
def rrsegInterleave {Ω Ξ : Type*} (ξ ζ : ℕ → Ω → Ξ) : ℕ → Ω → Ξ :=
  fun n ω ↦ if n % 2 = 0 then ξ (n / 2) ω else ζ (n / 2) ω

/-- Definitional unfolding of `rrsegInterleave`. -/
theorem rrsegInterleave_def {Ω Ξ : Type*} (ξ ζ : ℕ → Ω → Ξ) :
    rrsegInterleave ξ ζ = fun n ω ↦ if n % 2 = 0 then ξ (n / 2) ω else ζ (n / 2) ω := by
  unfold rrsegInterleave; rfl

/-- Even-index evaluation of `rrsegInterleave`: `rrsegInterleave ξ ζ (2 * k) = ξ k`. -/
@[simp, grind =]
theorem rrsegInterleave_two_mul {Ω Ξ : Type*} (ξ ζ : ℕ → Ω → Ξ) (k : ℕ) :
    rrsegInterleave ξ ζ (2 * k) = ξ k := by
  funext ω
  simp [rrsegInterleave_def]

/-- Odd-index evaluation of `rrsegInterleave`: `rrsegInterleave ξ ζ (2 * k + 1) = ζ k`. -/
@[simp, grind =]
theorem rrsegInterleave_two_mul_add_one {Ω Ξ : Type*} (ξ ζ : ℕ → Ω → Ξ) (k : ℕ) :
    rrsegInterleave ξ ζ (2 * k + 1) = ζ k := by
  funext ω
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [rrsegInterleave_def, hdiv]

/-- Measurability of the interleaved RRSEG sample stream. -/
theorem measurable_rrsegInterleave {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ξ ζ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (hζ : ∀ k, Measurable (ζ k)) (n : ℕ) :
    Measurable (rrsegInterleave ξ ζ n) := by
  rw [rrsegInterleave_def]
  by_cases h : n % 2 = 0
  · simpa [h] using hξ (n / 2)
  · simpa [h] using hζ (n / 2)

/-- An i.i.d. pair of RRSEG sample streams $(\xi_k, \zeta_k)_{k \ge 0}$ with common marginal law
$P_\xi$, realized via joint independence of the interleaved stream `rrsegInterleave ξ ζ`. -/
def IsRRSEGSampleSeq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Pξ : Measure Ξ) (ξ ζ : ℕ → Ω → Ξ) : Prop :=
  (∀ k, Measurable (ξ k)) ∧ (∀ k, Measurable (ζ k)) ∧
    (∀ k, P.map (ξ k) = Pξ) ∧ (∀ k, P.map (ζ k) = Pξ) ∧
    ProbabilityTheory.iIndepFun (rrsegInterleave ξ ζ) P

/-- Definitional unfolding of `IsRRSEGSampleSeq`. -/
theorem isRRSEGSampleSeq_def {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Pξ : Measure Ξ) (ξ ζ : ℕ → Ω → Ξ) :
    IsRRSEGSampleSeq P Pξ ξ ζ ↔
      (∀ k, Measurable (ξ k)) ∧ (∀ k, Measurable (ζ k)) ∧
        (∀ k, P.map (ξ k) = Pξ) ∧ (∀ k, P.map (ζ k) = Pξ) ∧
        ProbabilityTheory.iIndepFun (rrsegInterleave ξ ζ) P := Iff.rfl

/-- Unfolding characterization of `IsRRSEGSampleSeq`. -/
@[simp, grind =]
theorem isRRSEGSampleSeq_iff {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Pξ : Measure Ξ} {ξ ζ : ℕ → Ω → Ξ} :
    IsRRSEGSampleSeq P Pξ ξ ζ ↔
      (∀ k, Measurable (ξ k)) ∧ (∀ k, Measurable (ζ k)) ∧
        (∀ k, P.map (ξ k) = Pξ) ∧ (∀ k, P.map (ζ k) = Pξ) ∧
        ProbabilityTheory.iIndepFun (rrsegInterleave ξ ζ) P := Iff.rfl

/-- Canonical realization of `IsRRSEGSampleSeq` on the countable product probability space
`Measure.infinitePi (fun _ : ℕ ↦ Pξ)` via even and odd coordinate projections. -/
theorem isRRSEGSampleSeq_infinitePi {Ξ : Type*} [MeasurableSpace Ξ]
    (Pξ : Measure Ξ) [IsProbabilityMeasure Pξ] :
    IsRRSEGSampleSeq (Measure.infinitePi fun _ : ℕ ↦ Pξ) Pξ
      (fun k (ω : ℕ → Ξ) ↦ ω (2 * k)) (fun k (ω : ℕ → Ξ) ↦ ω (2 * k + 1)) := by
  rw [isRRSEGSampleSeq_iff]
  refine ⟨fun k ↦ measurable_pi_apply (2 * k), fun k ↦ measurable_pi_apply (2 * k + 1),
    fun k ↦ Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ Pξ) (2 * k),
    fun k ↦ Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ Pξ) (2 * k + 1), ?_⟩
  have hinter : rrsegInterleave (fun k (ω : ℕ → Ξ) ↦ ω (2 * k))
      (fun k (ω : ℕ → Ξ) ↦ ω (2 * k + 1)) = fun n (ω : ℕ → Ξ) ↦ ω n := by
    funext n ω
    rw [rrsegInterleave_def]
    dsimp only
    split_ifs with h
    · congr 1; omega
    · congr 1; omega
  rw [hinter]
  exact iIndepFun_infinitePi (X := fun _ : ℕ ↦ id) fun _ ↦ measurable_id

end SampleStream

section AdaptednessAndL2

variable {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma stronglyMeasurable_rrsegState_pair {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {Fξ : Ξ → H → H} (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ)
    (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    {ξ ζ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (hζ : ∀ k, Measurable (ζ k)) (k : ℕ) :
    let ℱ := prefixFiltration (rrsegInterleave ξ ζ) (measurable_rrsegInterleave hξ hζ)
    StronglyMeasurable[ℱ (2 * k)]
        (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) ∧
      StronglyMeasurable[ℱ (2 * k)]
        (fun ω ↦ rrsegC A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) := by
  let ℱ := prefixFiltration (rrsegInterleave ξ ζ) (measurable_rrsegInterleave hξ hζ)
  change StronglyMeasurable[ℱ (2 * k)] _ ∧ StronglyMeasurable[ℱ (2 * k)] _
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [rrsegZ_zero]; exact stronglyMeasurable_const
    · simp only [rrsegC_zero]; exact stronglyMeasurable_const
  | succ k ih =>
    have hle1 : ℱ (2 * k) ≤ ℱ (2 * k + 1) := ℱ.mono (Nat.le_succ _)
    have hle2 : ℱ (2 * k + 1) ≤ ℱ (2 * (k + 1)) := ℱ.mono (by omega)
    have hzk1 := ih.1.mono hle1
    have hck1 := ih.2.mono hle1
    have hξk : Measurable[ℱ (2 * k + 1)] (ξ k) := by
      simpa only [rrsegInterleave_two_mul] using
        measurable_prefixFiltration_succ (rrsegInterleave ξ ζ)
          (measurable_rrsegInterleave hξ hζ) (2 * k)
    have hf1_sm : StronglyMeasurable[ℱ (2 * k + 1)]
        (fun ω ↦ Fξ (ξ k ω) (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) +
          rrsegA a₀ lam k • (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k -
            rrsegC A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k)) :=
      (stronglyMeasurable_eval_oracle hFξ hξk hzk1).add
        ((hzk1.sub hck1).const_smul (rrsegA a₀ lam k))
    have hres_cont : Continuous (MonotoneOperator.resolvent A (η k)) :=
      (hA.isFirmlyNonexpansive_resolvent (hη k)).lipschitzWith_one.continuous
    have hyk_sm : StronglyMeasurable[ℱ (2 * k + 1)]
        (fun ω ↦ rrsegY A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) :=
      hres_cont.comp_stronglyMeasurable (hzk1.sub (hf1_sm.const_smul (η k)))
    have hζk : Measurable[ℱ (2 * (k + 1))] (ζ k) := by
      have h := measurable_prefixFiltration_succ (rrsegInterleave ξ ζ)
        (measurable_rrsegInterleave hξ hζ) (2 * k + 1)
      simpa only [rrsegInterleave_two_mul_add_one, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
        using h
    have hyk2 := hyk_sm.mono hle2
    have hck2 := hck1.mono hle2
    have hzk1_sm : StronglyMeasurable[ℱ (2 * (k + 1))]
        (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1)) := by
      simp only [rrsegZ_succ]
      have hFζ := stronglyMeasurable_eval_oracle hFξ hζk hyk2
      exact hyk2.sub (((hFζ.add ((hyk2.sub hck2).const_smul (rrsegA a₀ lam k))).sub
        (hf1_sm.mono hle2)).const_smul (η k))
    refine ⟨hzk1_sm, ?_⟩
    simp only [rrsegC_succ]
    exact ((hck2.const_smul (rrsegA a₀ lam k)).add
      (hzk1_sm.const_smul (lam k))).const_smul (rrsegA a₀ lam (k + 1))⁻¹

/-- Adaptedness of `rrsegZ ... k` to `prefixFiltration (rrsegInterleave ξ ζ) ... (2 * k)`. -/
theorem stronglyMeasurable_rrsegZ {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {Fξ : Ξ → H → H} (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ)
    (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    {ξ ζ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (hζ : ∀ k, Measurable (ζ k)) (k : ℕ) :
    StronglyMeasurable[prefixFiltration (rrsegInterleave ξ ζ)
        (measurable_rrsegInterleave hξ hζ) (2 * k)]
      (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) :=
  (stronglyMeasurable_rrsegState_pair hA hFξ z₀ a₀ η lam hη hξ hζ k).1

/-- Adaptedness of `rrsegC ... k` to `prefixFiltration (rrsegInterleave ξ ζ) ... (2 * k)`. -/
theorem stronglyMeasurable_rrsegC {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {Fξ : Ξ → H → H} (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ)
    (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    {ξ ζ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (hζ : ∀ k, Measurable (ζ k)) (k : ℕ) :
    StronglyMeasurable[prefixFiltration (rrsegInterleave ξ ζ)
        (measurable_rrsegInterleave hξ hζ) (2 * k)]
      (fun ω ↦ rrsegC A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) :=
  (stronglyMeasurable_rrsegState_pair hA hFξ z₀ a₀ η lam hη hξ hζ k).2

/-- Adaptedness of `rrsegRoot ... k` to `prefixFiltration (rrsegInterleave ξ ζ) ... (2 * k)`. -/
theorem stronglyMeasurable_rrsegRoot {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {Fξ : Ξ → H → H} (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ)
    (z₀ : H) {a₀ : ℝ} (ha₀ : 0 < a₀) (η lam : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    (hlam : ∀ k, 0 ≤ lam k)
    {ξ ζ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (hζ : ∀ k, Measurable (ζ k)) (k : ℕ) :
    StronglyMeasurable[prefixFiltration (rrsegInterleave ξ ζ)
        (measurable_rrsegInterleave hξ hζ) (2 * k)]
      (fun ω ↦ rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) :=
  (continuous_regZero hF_mono hF_lip hA (rrsegA_pos ha₀ hlam k)).comp_stronglyMeasurable
    (stronglyMeasurable_rrsegC hA hFξ z₀ a₀ η lam hη hξ hζ k)

/-- Adaptedness of `rrsegY ... k` to `prefixFiltration (rrsegInterleave ξ ζ) ... (2 * k + 1)`. -/
theorem stronglyMeasurable_rrsegY {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {Fξ : Ξ → H → H} (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ)
    (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    {ξ ζ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (hζ : ∀ k, Measurable (ζ k)) (k : ℕ) :
    StronglyMeasurable[prefixFiltration (rrsegInterleave ξ ζ)
        (measurable_rrsegInterleave hξ hζ) (2 * k + 1)]
      (fun ω ↦ rrsegY A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) := by
  let ℱ := prefixFiltration (rrsegInterleave ξ ζ) (measurable_rrsegInterleave hξ hζ)
  have hle : ℱ (2 * k) ≤ ℱ (2 * k + 1) := ℱ.mono (Nat.le_succ _)
  have hzk := (stronglyMeasurable_rrsegZ hA hFξ z₀ a₀ η lam hη hξ hζ k).mono hle
  have hck := (stronglyMeasurable_rrsegC hA hFξ z₀ a₀ η lam hη hξ hζ k).mono hle
  have hξk : Measurable[ℱ (2 * k + 1)] (ξ k) := by
    simpa only [rrsegInterleave_two_mul] using
      measurable_prefixFiltration_succ (rrsegInterleave ξ ζ)
        (measurable_rrsegInterleave hξ hζ) (2 * k)
  have hres_cont : Continuous (MonotoneOperator.resolvent A (η k)) :=
    (hA.isFirmlyNonexpansive_resolvent (hη k)).lipschitzWith_one.continuous
  exact hres_cont.comp_stronglyMeasurable (hzk.sub
    (((stronglyMeasurable_eval_oracle hFξ hξk hzk).add
      ((hzk.sub hck).const_smul (rrsegA a₀ lam k))).const_smul (η k)))

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma memLp_comp_lip {P : Measure Ω} [IsFiniteMeasure P] {g : H → H} {M : ℝ}
    (hg_cont : Continuous g) (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ M * ‖x - y‖)
    {Z : Ω → H} (hZ_sm : StronglyMeasurable Z) (hZ_lp : MemLp Z 2 P) :
    MemLp (fun ω ↦ g (Z ω)) 2 P := by
  have hsub_sm : StronglyMeasurable (fun ω ↦ g (Z ω) - g 0) :=
    (hg_cont.comp_stronglyMeasurable hZ_sm).sub stronglyMeasurable_const
  have hsub_lp : MemLp (fun ω ↦ g (Z ω) - g 0) 2 P :=
    hZ_lp.of_le_mul (c := M) hsub_sm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa only [sub_zero] using hg_lip (Z ω) 0)
  rw [show (fun ω ↦ g (Z ω)) = fun ω ↦ g 0 + (g (Z ω) - g 0) by ext ω; abel]
  exact (memLp_const (g 0)).add hsub_lp

private lemma memLp_rrsegY_and_f1 {P : Measure Ω} [IsProbabilityMeasure P]
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (a₀ : ℝ) (η lam : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) (k : ℕ)
    (hzk_lp : MemLp (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) 2 P)
    (hck_lp : MemLp (fun ω ↦ rrsegC A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) 2 P) :
    MemLp (fun ω ↦ Fξ (ξ k ω) (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) +
        rrsegA a₀ lam k • (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k -
          rrsegC A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k)) 2 P ∧
      MemLp (fun ω ↦ rrsegY A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) 2 P := by
  obtain ⟨hξ_meas, hζ_meas, hξ_law, -, hindep⟩ := isRRSEGSampleSeq_iff.mp hsamp
  have hA := hprob.2.2.2.2.1
  let ℱ := prefixFiltration (rrsegInterleave ξ ζ) (measurable_rrsegInterleave hξ_meas hζ_meas)
  have hzk_sm := stronglyMeasurable_rrsegZ hA hor.2.1 z₀ a₀ η lam hη hξ_meas hζ_meas k
  have hck_sm := stronglyMeasurable_rrsegC hA hor.2.1 z₀ a₀ η lam hη hξ_meas hζ_meas k
  have hle0 := ℱ.le (2 * k)
  have hind0 : Indep (ℱ (2 * k)) (MeasurableSpace.comap (ξ k) inferInstance) P := by
    simpa only [rrsegInterleave_two_mul] using
      hindep.indep_prefixFiltration (measurable_rrsegInterleave hξ_meas hζ_meas) (2 * k)
  have hFzk_lp := memLp_comp_lip hprob.continuous_F hprob.norm_sub_le (hzk_sm.mono hle0) hzk_lp
  have hδξ_lp := memLp_oracleNoise_comp hle0 hprob.continuous_F hor (hξ_meas k) (hξ_law k) hind0
    hzk_sm
  have hFξzk_lp : MemLp (fun ω ↦ Fξ (ξ k ω)
      (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k)) 2 P := by
    rw [show (fun ω ↦ Fξ (ξ k ω)
        (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k)) =
        fun ω ↦ F (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) +
          oracleNoise F Fξ (ξ k ω)
            (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) by
      ext ω; exact oracle_eq_add_oracleNoise F Fξ _ _]
    exact hFzk_lp.add hδξ_lp
  have hf1_lp := hFξzk_lp.add ((hzk_lp.sub hck_lp).const_smul (rrsegA a₀ lam k))
  have hres_lip := (hA.isFirmlyNonexpansive_resolvent (hη k)).lipschitzWith_one
  have harg_sm : StronglyMeasurable (fun ω ↦
      rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k -
      η k • (Fξ (ξ k ω) (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) +
        rrsegA a₀ lam k • (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k -
          rrsegC A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k))) :=
    (hzk_sm.mono hle0).sub (((stronglyMeasurable_eval_oracle hor.2.1 (hξ_meas k)
      (hzk_sm.mono hle0)).add (((hzk_sm.mono hle0).sub (hck_sm.mono hle0)).const_smul
        (rrsegA a₀ lam k))).const_smul (η k))
  exact ⟨hf1_lp, memLp_comp_lip hres_lip.continuous (fun x y ↦ by
      simpa only [dist_eq_norm, NNReal.coe_one] using hres_lip.dist_le_mul x y)
    harg_sm (hzk_lp.sub (hf1_lp.const_smul (η k)))⟩

private lemma memLp_rrsegState_pair {P : Measure Ω} [IsProbabilityMeasure P]
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (a₀ : ℝ) (η lam : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) (k : ℕ) :
    MemLp (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) 2 P ∧
      MemLp (fun ω ↦ rrsegC A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) 2 P := by
  obtain ⟨hξ_meas, hζ_meas, -, hζ_law, hindep⟩ := isRRSEGSampleSeq_iff.mp hsamp
  let ℱ := prefixFiltration (rrsegInterleave ξ ζ) (measurable_rrsegInterleave hξ_meas hζ_meas)
  induction k with
  | zero =>
    exact ⟨by simp only [rrsegZ_zero]; exact memLp_const z₀,
      by simp only [rrsegC_zero]; exact memLp_const z₀⟩
  | succ k ih =>
    obtain ⟨hf1_lp, hyk_lp⟩ := memLp_rrsegY_and_f1 hprob hor a₀ η lam hη hsamp k ih.1 ih.2
    have hyk_sm := stronglyMeasurable_rrsegY hprob.2.2.2.2.1 hor.2.1 z₀ a₀ η lam hη
      hξ_meas hζ_meas k
    have hle1 := ℱ.le (2 * k + 1)
    have hind1 : Indep (ℱ (2 * k + 1)) (MeasurableSpace.comap (ζ k) inferInstance) P := by
      simpa only [rrsegInterleave_two_mul_add_one] using
        hindep.indep_prefixFiltration (measurable_rrsegInterleave hξ_meas hζ_meas) (2 * k + 1)
    have hFyk_lp := memLp_comp_lip hprob.continuous_F hprob.norm_sub_le (hyk_sm.mono hle1) hyk_lp
    have hδζ_lp := memLp_oracleNoise_comp hle1 hprob.continuous_F hor (hζ_meas k) (hζ_law k) hind1
      hyk_sm
    have hFζyk_lp : MemLp (fun ω ↦ Fξ (ζ k ω)
        (rrsegY A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k)) 2 P := by
      rw [show (fun ω ↦ Fξ (ζ k ω)
          (rrsegY A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k)) =
          fun ω ↦ F (rrsegY A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) +
            oracleNoise F Fξ (ζ k ω)
              (rrsegY A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) by
        ext ω; exact oracle_eq_add_oracleNoise F Fξ _ _]
      exact hFyk_lp.add hδζ_lp
    have hzk1_lp : MemLp (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam
        (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1)) 2 P := by
      simp only [rrsegZ_succ]
      exact hyk_lp.sub (((hFζyk_lp.add ((hyk_lp.sub ih.2).const_smul (rrsegA a₀ lam k))).sub
        hf1_lp).const_smul (η k))
    refine ⟨hzk1_lp, ?_⟩
    simp only [rrsegC_succ]
    exact ((ih.2.const_smul (rrsegA a₀ lam k)).add
      (hzk1_lp.const_smul (lam k))).const_smul (rrsegA a₀ lam (k + 1))⁻¹

/-- $L^2(P)$ integrability of `rrsegZ ... k`. -/
theorem memLp_rrsegZ {P : Measure Ω} [IsProbabilityMeasure P]
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (a₀ : ℝ) (η lam : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) (k : ℕ) :
    MemLp (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) 2 P :=
  (memLp_rrsegState_pair hprob hor a₀ η lam hη hsamp k).1

/-- $L^2(P)$ integrability of `rrsegC ... k`. -/
theorem memLp_rrsegC {P : Measure Ω} [IsProbabilityMeasure P]
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (a₀ : ℝ) (η lam : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) (k : ℕ) :
    MemLp (fun ω ↦ rrsegC A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) 2 P :=
  (memLp_rrsegState_pair hprob hor a₀ η lam hη hsamp k).2

/-- $L^2(P)$ integrability of `rrsegY ... k`. -/
theorem memLp_rrsegY {P : Measure Ω} [IsProbabilityMeasure P]
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (a₀ : ℝ) (η lam : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) (k : ℕ) :
    MemLp (fun ω ↦ rrsegY A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) 2 P :=
  (memLp_rrsegY_and_f1 hprob hor a₀ η lam hη hsamp k
    (memLp_rrsegZ hprob hor a₀ η lam hη hsamp k)
    (memLp_rrsegC hprob hor a₀ η lam hη hsamp k)).2

/-- $L^2(P)$ integrability of `rrsegRoot ... k`. -/
theorem memLp_rrsegRoot {P : Measure Ω} [IsProbabilityMeasure P]
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (η lam : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hlam : ∀ k, 0 ≤ lam k)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) (k : ℕ) :
    MemLp (fun ω ↦ rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) 2 P := by
  obtain ⟨hξ_meas, hζ_meas, -, -, -⟩ := isRRSEGSampleSeq_iff.mp hsamp
  have hlip := lipschitzWith_one_regZero hprob.2.2.1 hprob.2.2.2.1 hprob.2.2.2.2.1
    (rrsegA_pos ha₀ hlam k)
  let ℱ := prefixFiltration (rrsegInterleave ξ ζ) (measurable_rrsegInterleave hξ_meas hζ_meas)
  have hck_sm := (stronglyMeasurable_rrsegC hprob.2.2.2.2.1 hor.2.1 z₀ a₀ η lam hη
    hξ_meas hζ_meas k).mono (ℱ.le (2 * k))
  exact memLp_comp_lip hlip.continuous (fun x y ↦ by
      simpa only [dist_eq_norm, NNReal.coe_one] using hlip.dist_le_mul x y)
    hck_sm (memLp_rrsegC hprob hor a₀ η lam hη hsamp k)

/-- $L^2(P)$ integrability of `z_k - r_k`. -/
theorem memLp_rrsegZ_sub_rrsegRoot {P : Measure Ω} [IsProbabilityMeasure P]
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (η lam : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hlam : ∀ k, 0 ≤ lam k)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) (k : ℕ) :
    MemLp (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k -
      rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) 2 P :=
  (memLp_rrsegZ hprob hor a₀ η lam hη hsamp k).sub
    (memLp_rrsegRoot hprob hor ha₀ η lam hη hlam hsamp k)

/-- $L^2(P)$ integrability of `z_{k+1} - r_k`. -/
theorem memLp_rrsegZ_succ_sub_rrsegRoot {P : Measure Ω} [IsProbabilityMeasure P]
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (η lam : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hlam : ∀ k, 0 ≤ lam k)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) (k : ℕ) :
    MemLp (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) -
      rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) 2 P :=
  (memLp_rrsegZ hprob hor a₀ η lam hη hsamp (k + 1)).sub
    (memLp_rrsegRoot hprob hor ha₀ η lam hη hlam hsamp k)

/-- One-step RRSEG tracking inequality (`rr:eq:fbf-tracking`):
$\mathbb{E}\|z_{k+1} - r_k\|^2 \le (1 - \frac{4}{3}\eta_k a_k)\mathbb{E}\|z_k - r_k\|^2 +
\frac{5}{2}\eta_k^2 \sigma^2$. -/
theorem integral_rrsegZ_succ_sub_rrsegRoot_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (η lam : ℕ → ℝ) (hη : ∀ j, 0 < η j) (hlam : ∀ j, 0 ≤ lam j)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) {k : ℕ}
    (hak_le : rrsegA a₀ lam k ≤ L) (hηM : η k * (L + rrsegA a₀ lam k) ≤ 1 / 3) :
    ∫ ω, ‖rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) -
        rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖ ^ 2 ∂P ≤
      (1 - (4 / 3 : ℝ) * η k * rrsegA a₀ lam k) *
        ∫ ω, ‖rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k -
          rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖ ^ 2 ∂P +
        (5 / 2 : ℝ) * η k ^ 2 * σ ^ 2 := by
  obtain ⟨hξ_meas, hζ_meas, hξ_law, hζ_law, hindep⟩ := isRRSEGSampleSeq_iff.mp hsamp
  have hA := hprob.2.2.2.2.1
  have hF_cont := hprob.continuous_F
  have hak_pos : 0 < rrsegA a₀ lam k := rrsegA_pos ha₀ hlam k
  let ℱ := prefixFiltration (rrsegInterleave ξ ζ) (measurable_rrsegInterleave hξ_meas hζ_meas)
  have hm₀₁ : ℱ (2 * k) ≤ ℱ (2 * k + 1) := ℱ.mono (Nat.le_succ _)
  have hm₁Ω : ℱ (2 * k + 1) ≤ (inferInstance : MeasurableSpace Ω) := ℱ.le (2 * k + 1)
  have hm₀Ω : ℱ (2 * k) ≤ (inferInstance : MeasurableSpace Ω) := ℱ.le (2 * k)
  let B : Ω → H → H := fun ω ↦
    regOp F (rrsegA a₀ lam k) (rrsegC A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k)
  let x : Ω → H := fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k
  let r : Ω → H := fun ω ↦ rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k
  let y : Ω → H := fun ω ↦ rrsegY A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k
  let ε : Ω → H := fun ω ↦ oracleNoise F Fξ (ξ k ω) (x ω)
  let ζn : Ω → H := fun ω ↦ oracleNoise F Fξ (ζ k ω) (y ω)
  have hx_sm : StronglyMeasurable[ℱ (2 * k)] x :=
    stronglyMeasurable_rrsegZ hA hor.2.1 z₀ a₀ η lam hη hξ_meas hζ_meas k
  have hc_sm : StronglyMeasurable[ℱ (2 * k)]
      (fun ω ↦ rrsegC A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) :=
    stronglyMeasurable_rrsegC hA hor.2.1 z₀ a₀ η lam hη hξ_meas hζ_meas k
  have hr_sm : StronglyMeasurable[ℱ (2 * k)] r :=
    stronglyMeasurable_rrsegRoot hprob.2.2.1 hprob.2.2.2.1 hA hor.2.1 z₀ ha₀ η lam hη hlam
      hξ_meas hζ_meas k
  have hy_sm : StronglyMeasurable[ℱ (2 * k + 1)] y :=
    stronglyMeasurable_rrsegY hA hor.2.1 z₀ a₀ η lam hη hξ_meas hζ_meas k
  have hBx_sm : StronglyMeasurable[ℱ (2 * k)] (fun ω ↦ B ω (x ω)) :=
    (hF_cont.comp_stronglyMeasurable hx_sm).add ((hx_sm.sub hc_sm).const_smul (rrsegA a₀ lam k))
  have hξk : Measurable[ℱ (2 * k + 1)] (ξ k) := by
    simpa only [rrsegInterleave_two_mul] using
      measurable_prefixFiltration_succ (rrsegInterleave ξ ζ)
        (measurable_rrsegInterleave hξ_meas hζ_meas) (2 * k)
  have hε_sm : StronglyMeasurable[ℱ (2 * k + 1)] ε :=
    (stronglyMeasurable_eval_oracle hor.2.1 hξk (hx_sm.mono hm₀₁)).sub
      (hF_cont.comp_stronglyMeasurable (hx_sm.mono hm₀₁))
  have hBy_sm : StronglyMeasurable[ℱ (2 * k + 1)]
      (fun ω ↦ B ω (fbfMid A (B ω) (η k) (x ω) (ε ω))) := by
    have heq : (fun ω ↦ B ω (fbfMid A (B ω) (η k) (x ω) (ε ω))) = fun ω ↦ B ω (y ω) :=
      funext fun ω ↦ congrArg (B ω)
        (rrsegY_eq_fbfMid F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k).symm
    rw [heq]
    exact (hF_cont.comp_stronglyMeasurable hy_sm).add
      ((hy_sm.sub (hc_sm.mono hm₀₁)).const_smul (rrsegA a₀ lam k))
  have hind0 : Indep (ℱ (2 * k)) (MeasurableSpace.comap (ξ k) inferInstance) P := by
    simpa only [rrsegInterleave_two_mul] using
      hindep.indep_prefixFiltration (measurable_rrsegInterleave hξ_meas hζ_meas) (2 * k)
  have hind1 : Indep (ℱ (2 * k + 1)) (MeasurableSpace.comap (ζ k) inferInstance) P := by
    simpa only [rrsegInterleave_two_mul_add_one] using
      hindep.indep_prefixFiltration (measurable_rrsegInterleave hξ_meas hζ_meas) (2 * k + 1)
  have hstep := integral_fbfNext_sub_sq_le_of_condExp hm₀₁ hm₁Ω hA hak_pos.le
    (fun ω ↦ isStronglyMonotoneOperator_regOp hprob.2.2.1 (rrsegA a₀ lam k) _)
    (fun ω ↦ lipschitzWith_regOp hprob.1.le hak_pos.le hprob.2.2.2.1 _)
    (by linarith) (hη k) hηM hx_sm hr_sm hBx_sm hε_sm hBy_sm
    (fun ω ↦ regZero_mem_zeroSet hprob.2.2.1 hprob.2.2.2.1 hA hak_pos _)
    (memLp_rrsegZ_sub_rrsegRoot hprob hor ha₀ η lam hη hlam hsamp k)
    (memLp_oracleNoise_comp hm₀Ω hF_cont hor (hξ_meas k) (hξ_law k) hind0 hx_sm)
    (memLp_oracleNoise_comp hm₁Ω hF_cont hor (hζ_meas k) (hζ_law k) hind1 hy_sm)
    (condExp_norm_oracleNoise_comp_sq_ae_le hm₀Ω hF_cont hor (hξ_meas k) (hξ_law k) hind0 hx_sm)
    (condExp_oracleNoise_comp_ae_eq_zero hm₁Ω hF_cont hor (hζ_meas k) (hζ_law k) hind1 hy_sm)
    (condExp_norm_oracleNoise_comp_sq_ae_le hm₁Ω hF_cont hor (hζ_meas k) (hζ_law k) hind1 hy_sm)
  have hnext : (fun ω ↦ ‖rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) -
        rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖ ^ 2) =
      fun ω ↦ ‖fbfNext A (B ω) (η k) (x ω) (ε ω) (ζn ω) - r ω‖ ^ 2 :=
    funext fun ω ↦ by
      rw [rrsegZ_succ_eq_fbfNext F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k]
  rw [hnext]
  exact hstep

/-- Integrated distance transport (`rr:eq:distance-transport`):
$\mathbb{E}\|z_{k+1} - r_{k+1}\|^2 \le \mathbb{E}\|z_{k+1} - r_k\|^2$. -/
theorem integral_rrsegZ_succ_sub_rrsegRoot_succ_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (η lam : ℕ → ℝ) (hη : ∀ j, 0 < η j) (hlam : ∀ j, 0 ≤ lam j)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) (k : ℕ) :
    ∫ ω, ‖rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) -
        rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1)‖ ^ 2 ∂P ≤
      ∫ ω, ‖rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) -
        rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖ ^ 2 ∂P := by
  have hlp := memLp_rrsegZ_succ_sub_rrsegRoot hprob hor ha₀ η lam hη hlam hsamp k
  have hint := (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp
  refine integral_mono_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) hint (ae_of_all P fun ω ↦ ?_)
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_rrsegZ_succ_sub_rrsegRoot_succ_le hprob.2.2.1 hprob.2.2.2.1 hprob.2.2.2.2.1
      Fξ z₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω)
      (rrsegA_pos ha₀ hlam k) (rrsegA_pos ha₀ hlam (k + 1)) (hlam k)) 2

end AdaptednessAndL2

/-! ### 2. Power-Law Regularization Schedule and Step-Size Invariants -/

section PowerSchedule

/-- Power-law regularization sequence $a_k$ (`rr:eq:power-schedule`):
$a_0$ given and $a_{k+1} = \min\{L,\, a_k / (1 - \gamma \eta_k a_k)\}$ with
$\eta_k = \frac{1}{3(L + Q a_k)}$. -/
noncomputable def rrsegPowerA (L Q γ a₀ : ℝ) : ℕ → ℝ
  | 0 => a₀
  | k + 1 =>
    let a := rrsegPowerA L Q γ a₀ k
    let η := 1 / (3 * (L + Q * a))
    min L (a / (1 - γ * η * a))

/-- Power-law step-size sequence $\eta_k := \frac{1}{3(L + Q a_k)}$ (`rr:eq:power-schedule`). -/
noncomputable def rrsegPowerEta (L Q γ a₀ : ℝ) (k : ℕ) : ℝ :=
  1 / (3 * (L + Q * rrsegPowerA L Q γ a₀ k))

/-- Power-law regularization increment $\lambda_k := a_{k+1} - a_k$ (`rr:eq:power-schedule`). -/
noncomputable def rrsegPowerLam (L Q γ a₀ : ℝ) (k : ℕ) : ℝ :=
  rrsegPowerA L Q γ a₀ (k + 1) - rrsegPowerA L Q γ a₀ k

/-- Stepwise definitional equation for `rrsegPowerA`. -/
theorem rrsegPowerA_def (L Q γ a₀ : ℝ) :
    ∀ k : ℕ,
      rrsegPowerA L Q γ a₀ k =
        match k with
        | 0 => a₀
        | m + 1 =>
          let a := rrsegPowerA L Q γ a₀ m
          let η := 1 / (3 * (L + Q * a))
          min L (a / (1 - γ * η * a))
  | 0 => by simp [rrsegPowerA]
  | m + 1 => by conv_lhs => unfold rrsegPowerA

/-- Initial value `rrsegPowerA L Q γ a₀ 0 = a₀`. -/
@[simp, grind =]
theorem rrsegPowerA_zero (L Q γ a₀ : ℝ) : rrsegPowerA L Q γ a₀ 0 = a₀ := by
  rw [rrsegPowerA_def]

/-- Successor formula for `rrsegPowerA`. -/
@[simp, grind =]
theorem rrsegPowerA_succ (L Q γ a₀ : ℝ) (k : ℕ) :
    rrsegPowerA L Q γ a₀ (k + 1) =
      min L (rrsegPowerA L Q γ a₀ k /
        (1 - γ * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k)) := by
  rw [rrsegPowerA_def]; rfl

/-- Definitional unfolding of `rrsegPowerEta`. -/
theorem rrsegPowerEta_def (L Q γ a₀ : ℝ) (k : ℕ) :
    rrsegPowerEta L Q γ a₀ k = 1 / (3 * (L + Q * rrsegPowerA L Q γ a₀ k)) := by
  unfold rrsegPowerEta; rfl

/-- Pointwise evaluation formula for `rrsegPowerEta`. -/
@[simp, grind =]
theorem rrsegPowerEta_apply (L Q γ a₀ : ℝ) (k : ℕ) :
    rrsegPowerEta L Q γ a₀ k = 1 / (3 * (L + Q * rrsegPowerA L Q γ a₀ k)) :=
  rrsegPowerEta_def L Q γ a₀ k

/-- Definitional unfolding of `rrsegPowerLam`. -/
theorem rrsegPowerLam_def (L Q γ a₀ : ℝ) (k : ℕ) :
    rrsegPowerLam L Q γ a₀ k = rrsegPowerA L Q γ a₀ (k + 1) - rrsegPowerA L Q γ a₀ k := by
  unfold rrsegPowerLam; rfl

/-- Pointwise evaluation formula for `rrsegPowerLam`. -/
@[simp, grind =]
theorem rrsegPowerLam_apply (L Q γ a₀ : ℝ) (k : ℕ) :
    rrsegPowerLam L Q γ a₀ k = rrsegPowerA L Q γ a₀ (k + 1) - rrsegPowerA L Q γ a₀ k :=
  rrsegPowerLam_def L Q γ a₀ k

/-- Accumulated regularization `rrsegA` for `rrsegPowerLam` equals `rrsegPowerA`. -/
@[simp, grind =]
theorem rrsegA_rrsegPowerLam (L Q γ a₀ : ℝ) (k : ℕ) :
    rrsegA a₀ (rrsegPowerLam L Q γ a₀) k = rrsegPowerA L Q γ a₀ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [rrsegA_succ, ih, rrsegPowerLam_apply]; ring

private lemma rrsegPowerA_pos_and_le {L Q γ a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L) (hQ : 0 ≤ Q)
    (hγ : 0 ≤ γ) (hγ_lt : γ < 3 * (Q + 1)) (k : ℕ) :
    0 < rrsegPowerA L Q γ a₀ k ∧ rrsegPowerA L Q γ a₀ k ≤ L := by
  induction k with
  | zero => exact ⟨ha₀, ha₀L⟩
  | succ k ih =>
    have hL_pos : 0 < L := lt_of_lt_of_le ha₀ ha₀L
    have hden_pos : 0 < 3 * (L + Q * rrsegPowerA L Q γ a₀ k) := by nlinarith [ih.1]
    have hηa_le : rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k ≤ 1 / (3 * (Q + 1)) := by
      rw [rrsegPowerEta_apply]
      have h1 : 1 / (3 * (L + Q * rrsegPowerA L Q γ a₀ k)) * rrsegPowerA L Q γ a₀ k =
          rrsegPowerA L Q γ a₀ k / (3 * (L + Q * rrsegPowerA L Q γ a₀ k)) := by ring
      rw [h1, div_le_div_iff₀ hden_pos (by linarith)]
      nlinarith [ih.2]
    have h1sub_pos : 0 < 1 - γ * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k := by
      have hprod : γ * (rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k) ≤
          γ * (1 / (3 * (Q + 1))) := mul_le_mul_of_nonneg_left hηa_le hγ
      have hlt : γ * (1 / (3 * (Q + 1))) < 1 := by
        rw [mul_one_div, div_lt_one (by linarith)]; exact hγ_lt
      linarith [show γ * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k =
        γ * (rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k) by ring]
    rw [rrsegPowerA_succ]
    exact ⟨lt_min hL_pos (div_pos ih.1 h1sub_pos), min_le_left _ _⟩

/-- Positivity $0 < a_k$ of the power-law regularization sequence. -/
theorem rrsegPowerA_pos {L Q γ a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L) (hQ : 0 ≤ Q)
    (hγ : 0 ≤ γ) (hγ_lt : γ < 3 * (Q + 1)) (k : ℕ) :
    0 < rrsegPowerA L Q γ a₀ k :=
  (rrsegPowerA_pos_and_le ha₀ ha₀L hQ hγ hγ_lt k).1

/-- Upper bound $a_k \le L$ of the power-law regularization sequence. -/
theorem rrsegPowerA_le {L Q γ a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L) (hQ : 0 ≤ Q)
    (hγ : 0 ≤ γ) (hγ_lt : γ < 3 * (Q + 1)) (k : ℕ) :
    rrsegPowerA L Q γ a₀ k ≤ L :=
  (rrsegPowerA_pos_and_le ha₀ ha₀L hQ hγ hγ_lt k).2

/-- Positivity $0 < \eta_k$ of the power-law step-size sequence. -/
theorem rrsegPowerEta_pos {L Q γ a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L) (hQ : 0 ≤ Q)
    (hγ : 0 ≤ γ) (hγ_lt : γ < 3 * (Q + 1)) (k : ℕ) :
    0 < rrsegPowerEta L Q γ a₀ k := by
  have hak := rrsegPowerA_pos ha₀ ha₀L hQ hγ hγ_lt k
  have hL : 0 < L := lt_of_lt_of_le ha₀ ha₀L
  rw [rrsegPowerEta_apply]
  have : 0 < 3 * (L + Q * rrsegPowerA L Q γ a₀ k) := by nlinarith
  positivity

/-- Step-size bound $\eta_k (L + a_k) \le 1/3$ (`rr:eq:stepsize-bounds` part 1). -/
theorem rrsegPowerEta_mul_add_le {L Q γ a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L) (hQ : 1 ≤ Q)
    (hγ : 0 ≤ γ) (hγ_lt : γ < 3 * (Q + 1)) (k : ℕ) :
    rrsegPowerEta L Q γ a₀ k * (L + rrsegPowerA L Q γ a₀ k) ≤ 1 / 3 := by
  have hak := rrsegPowerA_pos ha₀ ha₀L (by linarith) hγ hγ_lt k
  have hL : 0 < L := lt_of_lt_of_le ha₀ ha₀L
  rw [rrsegPowerEta_apply, one_div_mul_eq_div, div_le_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith

/-- Step-size bound $\eta_k a_k \le \frac{1}{3(Q + 1)}$ (`rr:eq:stepsize-bounds` part 2). -/
theorem rrsegPowerEta_mul_a_le {L Q γ a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L) (hQ : 0 ≤ Q)
    (hγ : 0 ≤ γ) (hγ_lt : γ < 3 * (Q + 1)) (k : ℕ) :
    rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k ≤ 1 / (3 * (Q + 1)) := by
  have hak := rrsegPowerA_pos ha₀ ha₀L hQ hγ hγ_lt k
  have hakL := rrsegPowerA_le ha₀ ha₀L hQ hγ hγ_lt k
  have hL : 0 < L := lt_of_lt_of_le ha₀ ha₀L
  rw [rrsegPowerEta_apply, one_div_mul_eq_div, div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

/-- Positivity $0 < 1 - \gamma \eta_k a_k$. -/
theorem one_sub_gamma_mul_eta_mul_a_pos {L Q γ a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L) (hQ : 0 ≤ Q)
    (hγ : 0 ≤ γ) (hγ_lt : γ < 3 * (Q + 1)) (k : ℕ) :
    0 < 1 - γ * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k := by
  have hηa := rrsegPowerEta_mul_a_le ha₀ ha₀L hQ hγ hγ_lt k
  have hprod : γ * (rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k) ≤
      γ * (1 / (3 * (Q + 1))) := mul_le_mul_of_nonneg_left hηa hγ
  have hlt : γ * (1 / (3 * (Q + 1))) < 1 := by
    rw [mul_one_div, div_lt_one (by linarith)]; exact hγ_lt
  linarith [show γ * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k =
    γ * (rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k) by ring]

/-- Nonnegativity $\lambda_k = a_{k+1} - a_k \ge 0$ of the power-law increments. -/
theorem rrsegPowerLam_nonneg {L Q γ a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L) (hQ : 0 ≤ Q)
    (hγ : 0 ≤ γ) (hγ_lt : γ < 3 * (Q + 1)) (k : ℕ) :
    0 ≤ rrsegPowerLam L Q γ a₀ k := by
  rw [rrsegPowerLam_apply, sub_nonneg, rrsegPowerA_succ]
  have hak := rrsegPowerA_pos ha₀ ha₀L hQ hγ hγ_lt k
  have hakL := rrsegPowerA_le ha₀ ha₀L hQ hγ hγ_lt k
  have hη := rrsegPowerEta_pos ha₀ ha₀L hQ hγ hγ_lt k
  have h1 := one_sub_gamma_mul_eta_mul_a_pos ha₀ ha₀L hQ hγ hγ_lt k
  refine le_min hakL ?_
  rw [le_div_iff₀ h1]
  nlinarith [mul_nonneg (mul_nonneg hγ hη.le) hak.le]

/-- Monotonicity of the power-law regularization sequence $a_k$. -/
theorem monotone_rrsegPowerA {L Q γ a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L) (hQ : 0 ≤ Q)
    (hγ : 0 ≤ γ) (hγ_lt : γ < 3 * (Q + 1)) :
    Monotone (rrsegPowerA L Q γ a₀) :=
  monotone_nat_of_le_succ fun k ↦ by
    have h := rrsegPowerLam_nonneg ha₀ ha₀L hQ hγ hγ_lt k
    rw [rrsegPowerLam_apply] at h; linarith

/-- Ratio lower bound $1 - \gamma \eta_k a_k \le a_k / a_{k+1}$. -/
theorem rrsegPowerA_div_succ_ge {L Q γ a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L) (hQ : 0 ≤ Q)
    (hγ : 0 ≤ γ) (hγ_lt : γ < 3 * (Q + 1)) (k : ℕ) :
    1 - γ * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k ≤
      rrsegPowerA L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1) := by
  have h1 := one_sub_gamma_mul_eta_mul_a_pos ha₀ ha₀L hQ hγ hγ_lt k
  have hak1 := rrsegPowerA_pos ha₀ ha₀L hQ hγ hγ_lt (k + 1)
  have hle : rrsegPowerA L Q γ a₀ (k + 1) ≤
      rrsegPowerA L Q γ a₀ k / (1 - γ * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k) := by
    rw [rrsegPowerA_succ]; exact min_le_right _ _
  rw [le_div_iff₀ hak1]
  have hmul := (le_div_iff₀ h1).mp hle
  linarith

end PowerSchedule

/-! ### 3. Lemmas D.5, D.6, and D.7: Envelope Closure, Tracking, and Traversal -/

section EnvelopeAndTracking

private lemma one_sub_mul_le_rpow_of_ge_one {x p : ℝ} (hx1 : x < 1) (hp : 1 ≤ p) :
    1 - p * x ≤ (1 - x) ^ p := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hp_pos : 0 < p := by linarith
  have hw1 : 0 ≤ 1 / p := by positivity
  have hw2 : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one_of_le₀ hp hp_pos.le)
  have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg h1x.le p) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, ← Real.rpow_mul h1x.le, mul_one_div_cancel hp_pos.ne',
    Real.rpow_one, mul_one] at ham
  have hmul := mul_le_mul_of_nonneg_left ham hp_pos.le
  have hEq : p * (1 / p * (1 - x) ^ p + (1 - 1 / p)) = (1 - x) ^ p + p - 1 := by
    field_simp [hp_pos.ne']; ring
  linarith

/-- **Lemma D.5 (`rr:lem:power-closure`, deterministic envelope `rr:eq:power-det`)**:
for $p > 2$, $0 < \gamma < 2/3$, $p \gamma \le 4/3$, $Q \ge 1$, and $0 < a_0 \le L$,
$(1 - \frac{4}{3}\eta_k a_k)(a_0 / a_k)^p \le (a_0 / a_{k+1})^p$. -/
theorem rrsegPower_det_closure {L Q γ a₀ p : ℝ} (hp : 2 < p) (hγ : 0 < γ) (hγ23 : γ < 2 / 3)
    (hpγ : p * γ ≤ 4 / 3) (hQ : 1 ≤ Q) (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L) (k : ℕ) :
    (1 - (4 / 3 : ℝ) * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k) *
        (a₀ / rrsegPowerA L Q γ a₀ k) ^ p ≤
      (a₀ / rrsegPowerA L Q γ a₀ (k + 1)) ^ p := by
  have hQ0 : 0 ≤ Q := by linarith
  have hγ_lt : γ < 3 * (Q + 1) := by linarith
  have hak := rrsegPowerA_pos ha₀ ha₀L hQ0 hγ.le hγ_lt k
  have hak1 := rrsegPowerA_pos ha₀ ha₀L hQ0 hγ.le hγ_lt (k + 1)
  have hη := rrsegPowerEta_pos ha₀ ha₀L hQ0 hγ.le hγ_lt k
  have h1pos := one_sub_gamma_mul_eta_mul_a_pos ha₀ ha₀L hQ0 hγ.le hγ_lt k
  have hratio := rrsegPowerA_div_succ_ge ha₀ ha₀L hQ0 hγ.le hγ_lt k
  set x := γ * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k
  have hbern : 1 - p * x ≤ (1 - x) ^ p :=
    one_sub_mul_le_rpow_of_ge_one (by dsimp only [x]; linarith) (by linarith)
  have hstep1 :
      1 - (4 / 3 : ℝ) * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k ≤ 1 - p * x := by
    have hmul := mul_le_mul_of_nonneg_right hpγ (by positivity :
      0 ≤ rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k)
    dsimp only [x]; linarith
  have hchain : 1 - (4 / 3 : ℝ) * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k ≤
      (rrsegPowerA L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1)) ^ p :=
    hstep1.trans (hbern.trans (Real.rpow_le_rpow (by linarith) hratio (by linarith)))
  refine (mul_le_mul_of_nonneg_right hchain
    (Real.rpow_nonneg (div_nonneg ha₀.le hak.le) p)).trans_eq ?_
  rw [← Real.mul_rpow (div_nonneg hak.le hak1.le) (div_nonneg ha₀.le hak.le)]
  congr 1; field_simp [hak.ne', hak1.ne']

/-- **Lemma D.5 (`rr:lem:power-closure`, stochastic envelope `rr:eq:power-noise`)**:
for $0 < \gamma < 2/3$, $Q \ge 1$, and $0 < a_0 \le L$,
$(1 - \frac{4}{3}\eta_k a_k) \frac{5}{4(2 - 3\gamma)(Q + 1)a_k^2} + \frac{5}{2}\eta_k^2 \le
\frac{5}{4(2 - 3\gamma)(Q + 1)a_{k+1}^2}$. -/
theorem rrsegPower_noise_closure {L Q γ a₀ : ℝ} (hγ : 0 < γ) (hγ23 : γ < 2 / 3) (hQ : 1 ≤ Q)
    (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L) (k : ℕ) :
    (1 - (4 / 3 : ℝ) * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k) *
        (5 / (4 * (2 - 3 * γ) * (Q + 1) * rrsegPowerA L Q γ a₀ k ^ 2)) +
      (5 / 2 : ℝ) * rrsegPowerEta L Q γ a₀ k ^ 2 ≤
      5 / (4 * (2 - 3 * γ) * (Q + 1) * rrsegPowerA L Q γ a₀ (k + 1) ^ 2) := by
  have hQ0 : 0 ≤ Q := by linarith
  have hγ_lt : γ < 3 * (Q + 1) := by linarith
  have hak := rrsegPowerA_pos ha₀ ha₀L hQ0 hγ.le hγ_lt k
  have hak1 := rrsegPowerA_pos ha₀ ha₀L hQ0 hγ.le hγ_lt (k + 1)
  have hη := rrsegPowerEta_pos ha₀ ha₀L hQ0 hγ.le hγ_lt k
  have hηa := rrsegPowerEta_mul_a_le ha₀ ha₀L hQ0 hγ.le hγ_lt k
  have hratio := rrsegPowerA_div_succ_ge ha₀ ha₀L hQ0 hγ.le hγ_lt k
  have h23 : 0 < 2 - 3 * γ := by linarith
  have hQ1 : 0 < Q + 1 := by linarith
  set a := rrsegPowerA L Q γ a₀ k
  set a1 := rrsegPowerA L Q γ a₀ (k + 1)
  set η := rrsegPowerEta L Q γ a₀ k
  set u := 1 - a / a1
  have hu_le : u ≤ γ * η * a := by dsimp only [u]; linarith
  have hdiff : (4 / 3 - 2 * γ) * η * a ≤ (a / a1) ^ 2 - (1 - (4 / 3 : ℝ) * η * a) := by
    have hid : (a / a1) ^ 2 - (1 - (4 / 3 : ℝ) * η * a) = (4 / 3 : ℝ) * η * a - 2 * u + u ^ 2 := by
      dsimp only [u]; ring
    rw [hid]; nlinarith [sq_nonneg u]
  have hstep1 : 5 * η / (6 * (Q + 1) * a) ≤
      5 / (4 * (2 - 3 * γ) * (Q + 1) * a1 ^ 2) -
        (1 - (4 / 3 : ℝ) * η * a) * (5 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2)) := by
    have hfactor : 5 / (4 * (2 - 3 * γ) * (Q + 1) * a1 ^ 2) -
        (1 - (4 / 3 : ℝ) * η * a) * (5 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2)) =
        (5 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2)) * ((a / a1) ^ 2 - (1 - (4 / 3 : ℝ) * η * a)) := by
      field_simp [h23.ne', hQ1.ne', hak.ne', hak1.ne']
    have hrhs : (5 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2)) * ((4 / 3 - 2 * γ) * η * a) =
        5 * η / (6 * (Q + 1) * a) := by
      field_simp [h23.ne', hQ1.ne', hak.ne']; ring
    rw [hfactor, ← hrhs]
    exact mul_le_mul_of_nonneg_left hdiff (by positivity)
  have hstep2 : (5 / 2 : ℝ) * η ^ 2 ≤ 5 * η / (6 * (Q + 1) * a) := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : η * a * (3 * (Q + 1)) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at hηa
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (5 / 2 : ℝ) * η)]
  linarith

private lemma rrsegPower_one_step_combine {L Q γ a₀ p D σ : ℝ} {e₀ e₁ : ℝ}
    (hp : 2 < p) (hγ : 0 < γ) (hγ23 : γ < 2 / 3) (hpγ : p * γ ≤ 4 / 3)
    (hQ : 1 ≤ Q) (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L) (k : ℕ)
    (he₀ : e₀ ≤ (a₀ / rrsegPowerA L Q γ a₀ k) ^ p * D ^ 2 +
      5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * rrsegPowerA L Q γ a₀ k ^ 2))
    (hstep : e₁ ≤ (1 - (4 / 3 : ℝ) * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k) * e₀ +
      (5 / 2 : ℝ) * rrsegPowerEta L Q γ a₀ k ^ 2 * σ ^ 2) :
    e₁ ≤ (a₀ / rrsegPowerA L Q γ a₀ (k + 1)) ^ p * D ^ 2 +
      5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * rrsegPowerA L Q γ a₀ (k + 1) ^ 2) := by
  have hQ0 : 0 ≤ Q := by linarith
  have hγ_lt : γ < 3 * (Q + 1) := by linarith
  have hc_nn : 0 ≤ 1 - (4 / 3 : ℝ) * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k := by
    have hηa := rrsegPowerEta_mul_a_le ha₀ ha₀L hQ0 hγ.le hγ_lt k
    have h16 : (4 / 3 : ℝ) * (rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k) ≤
        4 / 3 * (1 / (3 * (Q + 1))) := mul_le_mul_of_nonneg_left hηa (by norm_num)
    have hQ1 : (1 : ℝ) / (3 * (Q + 1)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith [show (4 / 3 : ℝ) * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k =
      (4 / 3 : ℝ) * (rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k) by ring]
  have hdet := rrsegPower_det_closure hp hγ hγ23 hpγ hQ ha₀ ha₀L k
  have hnoi := rrsegPower_noise_closure hγ hγ23 hQ ha₀ ha₀L k
  have h1 := mul_le_mul_of_nonneg_left he₀ hc_nn
  have h2 := mul_le_mul_of_nonneg_right hdet (sq_nonneg D)
  have h3 := mul_le_mul_of_nonneg_right hnoi (sq_nonneg σ)
  set η := rrsegPowerEta L Q γ a₀
  set a := rrsegPowerA L Q γ a₀
  have halg1 : (1 - (4 / 3 : ℝ) * η k * a k) *
      ((a₀ / a k) ^ p * D ^ 2 + 5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a k ^ 2)) +
      (5 / 2 : ℝ) * η k ^ 2 * σ ^ 2 =
      ((1 - (4 / 3 : ℝ) * η k * a k) * (a₀ / a k) ^ p) * D ^ 2 +
      ((1 - (4 / 3 : ℝ) * η k * a k) * (5 / (4 * (2 - 3 * γ) * (Q + 1) * a k ^ 2)) +
        (5 / 2 : ℝ) * η k ^ 2) * σ ^ 2 := by ring
  have halg2 : (5 / (4 * (2 - 3 * γ) * (Q + 1) * a (k + 1) ^ 2)) * σ ^ 2 =
      5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a (k + 1) ^ 2) := by ring
  linarith

/-- **Lemma D.6 (`rr:lem:power-tracking`, tracking bound `rr:eq:power-tracking`)**:
$\mathbb{E}\|z_k - r_k\|^2 \le (a_0 / a_k)^p D^2 + \frac{5\sigma^2}{4(2 - 3\gamma)(Q + 1)a_k^2}$.
-/
theorem rrsegPower_tracking_bound {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {Q γ a₀ p : ℝ} (hp : 2 < p) (hγ : 0 < γ) (hγ23 : γ < 2 / 3) (hpγ : p * γ ≤ 4 / 3)
    (hQ : 1 ≤ Q) (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) (k : ℕ) :
    ∫ ω, ‖rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k -
        rrsegRoot F A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖ ^ 2 ∂P ≤
      (a₀ / rrsegPowerA L Q γ a₀ k) ^ p * D ^ 2 +
        5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * rrsegPowerA L Q γ a₀ k ^ 2) := by
  have hQ0 : 0 ≤ Q := by linarith
  have hγ_lt : γ < 3 * (Q + 1) := by linarith
  have hη_pos : ∀ j, 0 < rrsegPowerEta L Q γ a₀ j :=
    fun j ↦ rrsegPowerEta_pos ha₀ ha₀L hQ0 hγ.le hγ_lt j
  have hlam_nn : ∀ j, 0 ≤ rrsegPowerLam L Q γ a₀ j :=
    fun j ↦ rrsegPowerLam_nonneg ha₀ ha₀L hQ0 hγ.le hγ_lt j
  induction k with
  | zero =>
    have h0 : ∀ ω, ‖rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) 0 -
        rrsegRoot F A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) 0‖ ^ 2 ≤ D ^ 2 := fun ω ↦ by
      simp only [rrsegZ_zero]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_z₀_sub_rrsegRoot_zero_le hprob.2.2.1 hprob.2.2.2.1 hprob.2.2.2.2.1 Fξ
          hprob.2.2.2.2.2.1 ha₀ _ _ (fun j ↦ ξ j ω) (fun j ↦ ζ j ω)).trans hprob.2.2.2.2.2.2) 2
    have hint : ∫ ω, ‖rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) 0 -
        rrsegRoot F A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) 0‖ ^ 2 ∂P ≤ D ^ 2 := by
      calc ∫ ω, _ ∂P ≤ ∫ _ : Ω, D ^ 2 ∂P :=
            integral_mono_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) (integrable_const _)
              (ae_of_all P h0)
        _ = D ^ 2 := by simp
    rw [rrsegPowerA_zero, div_self ha₀.ne', Real.one_rpow, one_mul]
    have h23 : 0 < 2 - 3 * γ := by linarith
    have hQ1 : 0 < Q + 1 := by linarith
    have hnoise_nn : 0 ≤ 5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a₀ ^ 2) := by positivity
    linarith
  | succ k ih =>
    have hak_le : rrsegA a₀ (rrsegPowerLam L Q γ a₀) k ≤ L := by
      rw [rrsegA_rrsegPowerLam]; exact rrsegPowerA_le ha₀ ha₀L hQ0 hγ.le hγ_lt k
    have hηM : rrsegPowerEta L Q γ a₀ k * (L + rrsegA a₀ (rrsegPowerLam L Q γ a₀) k) ≤ 1 / 3 := by
      rw [rrsegA_rrsegPowerLam]; exact rrsegPowerEta_mul_add_le ha₀ ha₀L hQ hγ.le hγ_lt k
    have htrack := integral_rrsegZ_succ_sub_rrsegRoot_sq_le hprob hor ha₀
      (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀) hη_pos hlam_nn hsamp hak_le hηM
    rw [rrsegA_rrsegPowerLam] at htrack
    have htrans := integral_rrsegZ_succ_sub_rrsegRoot_succ_sq_le hprob hor ha₀
      (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀) hη_pos hlam_nn hsamp k
    exact rrsegPower_one_step_combine hp hγ hγ23 hpγ hQ ha₀ ha₀L k ih (htrans.trans htrack)

/-- **Lemma D.6 (`rr:lem:power-tracking`, pre-transport bound `rr:eq:power-pretransport`)**:
$\mathbb{E}\|z_{k+1} - r_k\|^2 \le (a_0 / a_{k+1})^p D^2 +
\frac{5\sigma^2}{4(2 - 3\gamma)(Q + 1)a_{k+1}^2}$. -/
theorem rrsegPower_pretransport_bound {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {Q γ a₀ p : ℝ} (hp : 2 < p) (hγ : 0 < γ) (hγ23 : γ < 2 / 3) (hpγ : p * γ ≤ 4 / 3)
    (hQ : 1 ≤ Q) (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) (k : ℕ) :
    ∫ ω, ‖rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) -
        rrsegRoot F A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖ ^ 2 ∂P ≤
      (a₀ / rrsegPowerA L Q γ a₀ (k + 1)) ^ p * D ^ 2 +
        5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * rrsegPowerA L Q γ a₀ (k + 1) ^ 2) := by
  have hQ0 : 0 ≤ Q := by linarith
  have hγ_lt : γ < 3 * (Q + 1) := by linarith
  have hη_pos : ∀ j, 0 < rrsegPowerEta L Q γ a₀ j :=
    fun j ↦ rrsegPowerEta_pos ha₀ ha₀L hQ0 hγ.le hγ_lt j
  have hlam_nn : ∀ j, 0 ≤ rrsegPowerLam L Q γ a₀ j :=
    fun j ↦ rrsegPowerLam_nonneg ha₀ ha₀L hQ0 hγ.le hγ_lt j
  have hak_le : rrsegA a₀ (rrsegPowerLam L Q γ a₀) k ≤ L := by
    rw [rrsegA_rrsegPowerLam]; exact rrsegPowerA_le ha₀ ha₀L hQ0 hγ.le hγ_lt k
  have hηM : rrsegPowerEta L Q γ a₀ k * (L + rrsegA a₀ (rrsegPowerLam L Q γ a₀) k) ≤ 1 / 3 := by
    rw [rrsegA_rrsegPowerLam]; exact rrsegPowerEta_mul_add_le ha₀ ha₀L hQ hγ.le hγ_lt k
  have htrack := integral_rrsegZ_succ_sub_rrsegRoot_sq_le hprob hor ha₀
    (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀) hη_pos hlam_nn hsamp hak_le hηM
  rw [rrsegA_rrsegPowerLam] at htrack
  exact rrsegPower_one_step_combine hp hγ hγ23 hpγ hQ ha₀ ha₀L k
    (rrsegPower_tracking_bound hprob hor hp hγ hγ23 hpγ hQ ha₀ ha₀L hsamp k) htrack

/-- **Lemma D.7 (`rr:lem:traversal`, traversal condition `rr:eq:traversal-condition`)**:
if $\frac{3}{\gamma}\left(\frac{L}{a_0} - 1 + Q \log\frac{L}{a_0}\right) \le N$, then $a_N = L$.
-/
theorem rrsegPowerA_eq_of_traversal {L Q γ a₀ : ℝ} {N : ℕ} (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L)
    (hQ : 0 ≤ Q) (hγ : 0 < γ) (hγ_lt : γ < 3 * (Q + 1))
    (htrav : (3 / γ) * (L / a₀ - 1 + Q * Real.log (L / a₀)) ≤ (N : ℝ)) :
    rrsegPowerA L Q γ a₀ N = L := by
  have hle : rrsegPowerA L Q γ a₀ N ≤ L := rrsegPowerA_le ha₀ ha₀L hQ hγ.le hγ_lt N
  by_contra hne
  have haN_lt : rrsegPowerA L Q γ a₀ N < L := lt_of_le_of_ne hle hne
  have hmono := monotone_rrsegPowerA ha₀ ha₀L hQ hγ.le hγ_lt
  have hstep : ∀ k < N,
      (1 : ℝ) ≤ (3 / γ) * (L * (1 / rrsegPowerA L Q γ a₀ k - 1 / rrsegPowerA L Q γ a₀ (k + 1)) +
        Q * Real.log (rrsegPowerA L Q γ a₀ (k + 1) / rrsegPowerA L Q γ a₀ k)) := fun k hk ↦ by
    have hak := rrsegPowerA_pos ha₀ ha₀L hQ hγ.le hγ_lt k
    have h1pos := one_sub_gamma_mul_eta_mul_a_pos ha₀ ha₀L hQ hγ.le hγ_lt k
    have hak1_lt : rrsegPowerA L Q γ a₀ (k + 1) < L := lt_of_le_of_lt (hmono hk) haN_lt
    have hunclip : rrsegPowerA L Q γ a₀ (k + 1) =
        rrsegPowerA L Q γ a₀ k /
          (1 - γ * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k) := by
      rw [rrsegPowerA_succ] at hak1_lt ⊢
      have hlt : rrsegPowerA L Q γ a₀ k /
          (1 - γ * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k) < L := by
        rcases min_cases L (rrsegPowerA L Q γ a₀ k /
            (1 - γ * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k)) with ⟨h, _⟩ | ⟨h, _⟩
        · linarith
        · linarith
      exact min_eq_right hlt.le
    set a := rrsegPowerA L Q γ a₀ k
    set a1 := rrsegPowerA L Q γ a₀ (k + 1)
    set η := rrsegPowerEta L Q γ a₀ k
    have hinv : 1 / a - 1 / a1 = γ * η := by
      rw [hunclip]; field_simp [hak.ne', h1pos.ne']; ring
    have hratio : a1 / a = (1 - γ * η * a)⁻¹ := by
      rw [hunclip]; field_simp [hak.ne', h1pos.ne']
    have hlog_ge : γ * η * a ≤ Real.log (a1 / a) := by
      rw [hratio, Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos h1pos]
    have hmul_log : 3 * Q * η * a ≤ (3 / γ) * (Q * Real.log (a1 / a)) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ (3 / γ) * Q)
      have hL1 : (3 / γ) * Q * (γ * η * a) = 3 * Q * η * a := by field_simp [hγ.ne']
      have hR1 : (3 / γ) * Q * Real.log (a1 / a) = (3 / γ) * (Q * Real.log (a1 / a)) := by ring
      linarith
    have hmul_L : (3 / γ) * (L * (1 / a - 1 / a1)) = 3 * L * η := by
      rw [hinv]; field_simp [hγ.ne']
    have hsum_eq : 3 * L * η + 3 * Q * η * a = 1 := by
      have hη_eq : η = 1 / (3 * (L + Q * a)) := rrsegPowerEta_apply L Q γ a₀ k
      have hden : L + Q * a ≠ 0 := by
        have hL : 0 < L := lt_of_lt_of_le ha₀ ha₀L; nlinarith
      rw [hη_eq]; field_simp [hden]
    linarith [show (3 / γ) * (L * (1 / a - 1 / a1) + Q * Real.log (a1 / a)) =
      (3 / γ) * (L * (1 / a - 1 / a1)) + (3 / γ) * (Q * Real.log (a1 / a)) by ring]
  have hsum_ge : (N : ℝ) ≤ ∑ k ∈ Finset.range N,
      (3 / γ) * (L * (1 / rrsegPowerA L Q γ a₀ k - 1 / rrsegPowerA L Q γ a₀ (k + 1)) +
        Q * Real.log (rrsegPowerA L Q γ a₀ (k + 1) / rrsegPowerA L Q γ a₀ k)) := by
    have hcard : (N : ℝ) = ∑ _k ∈ Finset.range N, (1 : ℝ) := by simp
    rw [hcard]; exact Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.mp hk)
  have htel_inv : ∑ k ∈ Finset.range N,
      (1 / rrsegPowerA L Q γ a₀ k - 1 / rrsegPowerA L Q γ a₀ (k + 1)) =
      1 / a₀ - 1 / rrsegPowerA L Q γ a₀ N := by
    simpa [rrsegPowerA_zero] using Finset.sum_range_sub' (fun k ↦ 1 / rrsegPowerA L Q γ a₀ k) N
  have htel_log : ∑ k ∈ Finset.range N,
      Real.log (rrsegPowerA L Q γ a₀ (k + 1) / rrsegPowerA L Q γ a₀ k) =
      Real.log (rrsegPowerA L Q γ a₀ N / a₀) := by
    have hrewrite : ∀ k ∈ Finset.range N,
        Real.log (rrsegPowerA L Q γ a₀ (k + 1) / rrsegPowerA L Q γ a₀ k) =
          Real.log (rrsegPowerA L Q γ a₀ (k + 1)) - Real.log (rrsegPowerA L Q γ a₀ k) := fun k _ ↦
      Real.log_div (rrsegPowerA_pos ha₀ ha₀L hQ hγ.le hγ_lt (k + 1)).ne'
        (rrsegPowerA_pos ha₀ ha₀L hQ hγ.le hγ_lt k).ne'
    rw [Finset.sum_congr rfl hrewrite,
      Finset.sum_range_sub (fun k ↦ Real.log (rrsegPowerA L Q γ a₀ k)) N,
      rrsegPowerA_zero, Real.log_div (rrsegPowerA_pos ha₀ ha₀L hQ hγ.le hγ_lt N).ne' ha₀.ne']
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    htel_inv, htel_log] at hsum_ge
  have haN_pos : 0 < rrsegPowerA L Q γ a₀ N := rrsegPowerA_pos ha₀ ha₀L hQ hγ.le hγ_lt N
  have hL_pos : 0 < L := lt_of_lt_of_le ha₀ ha₀L
  have hstrict_inv : L * (1 / a₀ - 1 / rrsegPowerA L Q γ a₀ N) < L / a₀ - 1 := by
    have h1 : 1 / L < 1 / rrsegPowerA L Q γ a₀ N := one_div_lt_one_div_of_lt haN_pos haN_lt
    have h2 : L * (1 / L) = 1 := by field_simp [hL_pos.ne']
    have h3 : L * (1 / a₀) = L / a₀ := by ring
    nlinarith
  have hle_log : Q * Real.log (rrsegPowerA L Q γ a₀ N / a₀) ≤ Q * Real.log (L / a₀) :=
    mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos haN_pos ha₀) (div_le_div_of_nonneg_right haN_lt.le ha₀.le)) hQ
  have hstrict : (3 / γ) * (L * (1 / a₀ - 1 / rrsegPowerA L Q γ a₀ N) +
      Q * Real.log (rrsegPowerA L Q γ a₀ N / a₀)) <
      (3 / γ) * (L / a₀ - 1 + Q * Real.log (L / a₀)) :=
    mul_lt_mul_of_pos_left (by linarith) (div_pos (by norm_num) hγ)
  linarith

end EnvelopeAndTracking

/-! ### 4. Riemann-Sum Telescoping, Proposition D.8, and Corollary D.9 -/

section CertificateAndEquation

private lemma sub_div_rpow_le_rpow_sub {x y q : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hq : 1 < q) :
    (y - x) / y ^ q ≤ (x ^ (1 - q) - y ^ (1 - q)) / (q - 1) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq_pos : 0 < q := by linarith
  set s := x / y
  have hs_pos : 0 < s := div_pos hx hy
  have ham := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ (q - 1) / q)
    (by positivity : 0 ≤ 1 / q) hs_pos.le (Real.rpow_nonneg hs_pos.le (1 - q))
    (by field_simp [hq_pos.ne']; ring)
  have hgeom : s ^ ((q - 1) / q) * (s ^ (1 - q)) ^ (1 / q) = 1 := by
    rw [← Real.rpow_mul hs_pos.le, ← Real.rpow_add hs_pos,
      show (q - 1) / q + (1 - q) * (1 / q) = 0 by field_simp [hq_pos.ne']; ring, Real.rpow_zero]
  rw [hgeom] at ham
  have hmulq := mul_le_mul_of_nonneg_left ham hq_pos.le
  have hstep : (q - 1) * (1 - s) ≤ s ^ (1 - q) - 1 := by
    have hr : q * ((q - 1) / q * s + 1 / q * s ^ (1 - q)) = (q - 1) * s + s ^ (1 - q) := by
      field_simp [hq_pos.ne']
    linarith
  have hscale := mul_le_mul_of_nonneg_right hstep (Real.rpow_pos_of_pos hy (1 - q)).le
  have hLHS : (q - 1) * (1 - s) * y ^ (1 - q) = (q - 1) * ((y - x) / y ^ q) := by
    have h1s : 1 - s = (y - x) / y := by dsimp only [s]; field_simp [hy.ne']
    have hyp : y ^ (1 - q) / y = (y ^ q)⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one y, ← Real.rpow_add hy,
        show 1 - q + -1 = -q by ring, Real.rpow_neg hy.le]
    rw [h1s]
    calc (q - 1) * ((y - x) / y) * y ^ (1 - q)
        = (q - 1) * (y - x) * (y ^ (1 - q) / y) := by ring
      _ = (q - 1) * (y - x) * (y ^ q)⁻¹ := by rw [hyp]
      _ = (q - 1) * ((y - x) / y ^ q) := by ring
  have hRHS : (s ^ (1 - q) - 1) * y ^ (1 - q) = x ^ (1 - q) - y ^ (1 - q) := by
    have hsy : s ^ (1 - q) * y ^ (1 - q) = x ^ (1 - q) := by
      dsimp only [s]; rw [← Real.mul_rpow (div_nonneg hx.le hy.le) hy.le, div_mul_cancel₀ x hy.ne']
    linarith
  rw [le_div_iff₀ hq1]; linarith

/-- Riemann-sum telescoping bound for $q > 1$:
$a_0^q \sum_{k=0}^{N-1} \frac{\lambda_k}{a_{k+1}^q} \le
\frac{a_0^q (a_0^{1 - q} - a_N^{1 - q})}{q - 1}$. -/
theorem sum_rrsegPowerLam_div_rpow_le {L Q γ a₀ q : ℝ} (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L) (hQ : 0 ≤ Q)
    (hγ : 0 ≤ γ) (hγ_lt : γ < 3 * (Q + 1)) (hq : 1 < q) (N : ℕ) :
    a₀ ^ q * ∑ k ∈ Finset.range N,
        rrsegPowerLam L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1) ^ q ≤
      a₀ ^ q * (a₀ ^ (1 - q) - rrsegPowerA L Q γ a₀ N ^ (1 - q)) / (q - 1) := by
  have hsum : ∑ k ∈ Finset.range N,
      rrsegPowerLam L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1) ^ q ≤
      (a₀ ^ (1 - q) - rrsegPowerA L Q γ a₀ N ^ (1 - q)) / (q - 1) := by
    calc ∑ k ∈ Finset.range N, rrsegPowerLam L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1) ^ q
        ≤ ∑ k ∈ Finset.range N,
            (rrsegPowerA L Q γ a₀ k ^ (1 - q) - rrsegPowerA L Q γ a₀ (k + 1) ^ (1 - q)) /
              (q - 1) := Finset.sum_le_sum fun k _ ↦ by
          rw [rrsegPowerLam_apply]
          exact sub_div_rpow_le_rpow_sub (rrsegPowerA_pos ha₀ ha₀L hQ hγ hγ_lt k)
            (monotone_rrsegPowerA ha₀ ha₀L hQ hγ hγ_lt (Nat.le_succ k)) hq
      _ = (a₀ ^ (1 - q) - rrsegPowerA L Q γ a₀ N ^ (1 - q)) / (q - 1) := by
          rw [← Finset.sum_div]; congr 1
          simpa [rrsegPowerA_zero] using
            Finset.sum_range_sub' (fun k ↦ rrsegPowerA L Q γ a₀ k ^ (1 - q)) N
  have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg ha₀.le q)
  rwa [← mul_div_assoc] at hmul

/-- Specialized Riemann-sum telescoping bound when $a_N = L$ and $q = p / 2$ ($p > 2$):
$a_0^{p/2} \sum_{k=0}^{N-1} \frac{\lambda_k}{a_{k+1}^{p/2}} \le
\frac{2L}{p - 2} \left(\frac{a_0}{L} - \left(\frac{a_0}{L}\right)^{p/2}\right)$. -/
theorem sum_rrsegPowerLam_div_rpow_half_le {L Q γ a₀ p : ℝ} (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L)
    (hQ : 0 ≤ Q) (hγ : 0 ≤ γ) (hγ_lt : γ < 3 * (Q + 1)) (hp : 2 < p) {N : ℕ}
    (haN : rrsegPowerA L Q γ a₀ N = L) :
    a₀ ^ (p / 2) * ∑ k ∈ Finset.range N,
        rrsegPowerLam L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1) ^ (p / 2) ≤
      (2 * L / (p - 2)) * (a₀ / L - (a₀ / L) ^ (p / 2)) := by
  have hbase := sum_rrsegPowerLam_div_rpow_le ha₀ ha₀L hQ hγ hγ_lt (by linarith : 1 < p / 2) N
  rw [haN] at hbase
  refine hbase.trans_eq ?_
  have hL : 0 < L := lt_of_lt_of_le ha₀ ha₀L
  have hp2 : p - 2 ≠ 0 := by linarith
  have ha1 : a₀ ^ (p / 2) * a₀ ^ (1 - p / 2) = a₀ := by
    rw [← Real.rpow_add ha₀, show p / 2 + (1 - p / 2) = 1 by ring, Real.rpow_one]
  have hL1 : L ^ (1 - p / 2) = L / L ^ (p / 2) := by rw [Real.rpow_sub hL, Real.rpow_one]
  have hnum : a₀ ^ (p / 2) * (a₀ ^ (1 - p / 2) - L ^ (1 - p / 2)) =
      L * (a₀ / L - (a₀ / L) ^ (p / 2)) := by
    rw [mul_sub, ha1, hL1, Real.div_rpow ha₀.le hL.le (p / 2)]
    have hLp : L ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos hL (p / 2)).ne'
    field_simp [hL.ne', hLp]
  rw [hnum]; field_simp [hp2]

/-- Logarithmic Riemann-sum telescoping bound:
$\sum_{k=0}^{N-1} \frac{\lambda_k}{a_{k+1}} \le \log\frac{a_N}{a_0}$. -/
theorem sum_rrsegPowerLam_div_le {L Q γ a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀L : a₀ ≤ L) (hQ : 0 ≤ Q)
    (hγ : 0 ≤ γ) (hγ_lt : γ < 3 * (Q + 1)) (N : ℕ) :
    ∑ k ∈ Finset.range N, rrsegPowerLam L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1) ≤
      Real.log (rrsegPowerA L Q γ a₀ N / a₀) := by
  calc ∑ k ∈ Finset.range N, rrsegPowerLam L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1)
      ≤ ∑ k ∈ Finset.range N,
          (Real.log (rrsegPowerA L Q γ a₀ (k + 1)) - Real.log (rrsegPowerA L Q γ a₀ k)) :=
        Finset.sum_le_sum fun k _ ↦ by
          have hak := rrsegPowerA_pos ha₀ ha₀L hQ hγ hγ_lt k
          have hak1 := rrsegPowerA_pos ha₀ ha₀L hQ hγ hγ_lt (k + 1)
          rw [rrsegPowerLam_apply]
          have hlog := Real.log_le_sub_one_of_pos (div_pos hak hak1)
          rw [Real.log_div hak.ne' hak1.ne'] at hlog
          have heq : (rrsegPowerA L Q γ a₀ (k + 1) - rrsegPowerA L Q γ a₀ k) /
              rrsegPowerA L Q γ a₀ (k + 1) =
              1 - rrsegPowerA L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1) := by
            field_simp [hak1.ne']
          linarith
    _ = Real.log (rrsegPowerA L Q γ a₀ N / a₀) := by
        rw [Finset.sum_range_sub (fun k ↦ Real.log (rrsegPowerA L Q γ a₀ k)) N,
          rrsegPowerA_zero, Real.log_div (rrsegPowerA_pos ha₀ ha₀L hQ hγ hγ_lt N).ne' ha₀.ne']

private lemma sqrt_tracking_rhs_le {a₀ a p D σ γ Q : ℝ} (ha₀ : 0 < a₀) (ha : 0 < a)
    (hD : 0 < D) (hσ : 0 ≤ σ) (hγ23 : γ < 2 / 3) (hQ : 1 ≤ Q) :
    Real.sqrt ((a₀ / a) ^ p * D ^ 2 + 5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2)) ≤
      (a₀ / a) ^ (p / 2) * D +
        σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) / a := by
  have h1_nn : 0 ≤ (a₀ / a) ^ p * D ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg ha₀.le ha.le) p) (sq_nonneg D)
  have h23 : 0 < 2 - 3 * γ := by linarith
  have hQ1 : 0 < Q + 1 := by linarith
  have h2_nn : 0 ≤ 5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2) := by positivity
  have hsplit : Real.sqrt ((a₀ / a) ^ p * D ^ 2 +
      5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2)) ≤
      Real.sqrt ((a₀ / a) ^ p * D ^ 2) +
        Real.sqrt (5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2)) := by
    rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt h1_nn, Real.sq_sqrt h2_nn]
    nlinarith [Real.sqrt_nonneg ((a₀ / a) ^ p * D ^ 2),
      Real.sqrt_nonneg (5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2))]
  have hsq1 : Real.sqrt ((a₀ / a) ^ p * D ^ 2) = (a₀ / a) ^ (p / 2) * D := by
    rw [Real.sqrt_mul (Real.rpow_nonneg (div_nonneg ha₀.le ha.le) p), Real.sqrt_sq hD.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg ha₀.le ha.le),
      show p * (1 / 2 : ℝ) = p / 2 by ring]
  have hsq2 : Real.sqrt (5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2)) =
      σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) / a := by
    rw [show 5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2) =
        (σ / a) ^ 2 * (5 / (4 * (2 - 3 * γ) * (Q + 1))) by
      field_simp [h23.ne', hQ1.ne', ha.ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hσ ha.le)]
    ring
  linarith

private lemma rrsegPower_traversal_invariants {L Q γ a₀ : ℝ} {N : ℕ}
    (hγ : 0 < γ) (hγ23 : γ < 2 / 3) (hQ : 1 ≤ Q) (ha₀ : 0 < a₀) (ha₀L : a₀ < L)
    (htrav : (3 / γ) * (L / a₀ - 1 + Q * Real.log (L / a₀)) ≤ (N : ℝ)) :
    (0 ≤ Q) ∧ (γ < 3 * (Q + 1)) ∧
      (∀ j, 0 < rrsegPowerEta L Q γ a₀ j) ∧
      (∀ j, 0 ≤ rrsegPowerLam L Q γ a₀ j) ∧
      rrsegPowerA L Q γ a₀ N = L := by
  have hQ0 : 0 ≤ Q := by linarith
  have hγ_lt : γ < 3 * (Q + 1) := by linarith
  exact ⟨hQ0, hγ_lt, fun j ↦ rrsegPowerEta_pos ha₀ ha₀L.le hQ0 hγ.le hγ_lt j,
    fun j ↦ rrsegPowerLam_nonneg ha₀ ha₀L.le hQ0 hγ.le hγ_lt j,
    rrsegPowerA_eq_of_traversal ha₀ ha₀L.le hQ0 hγ hγ_lt htrav⟩

/-- **Proposition D.8 (root residual intermediate bound, lines 521–529)**:
$\left(\mathbb{E}\|F(r_N) + h_N\|^2\right)^{1/2} \le L D \left[\frac{p}{p-2}\frac{a_0}{L} -
\frac{2}{p-2}\left(\frac{a_0}{L}\right)^{p/2}\right] +
\sigma \sqrt{\frac{5}{4(2-3\gamma)(Q+1)}}\log\frac{L}{a_0}$. -/
theorem rrsegPower_root_residual_bound {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {Q γ a₀ p : ℝ} (hp : 2 < p) (hγ : 0 < γ) (hγ23 : γ < 2 / 3) (hpγ : p * γ ≤ 4 / 3)
    (hQ : 1 ≤ Q) (ha₀ : 0 < a₀) (ha₀L : a₀ < L)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) {N : ℕ}
    (htrav : (3 / γ) * (L / a₀ - 1 + Q * Real.log (L / a₀)) ≤ (N : ℝ)) :
    Real.sqrt (∫ ω, ‖F (rrsegRoot F A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀)
            (rrsegPowerLam L Q γ a₀) (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N) +
          rrsegSelection F A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
            (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N‖ ^ 2 ∂P) ≤
      L * D * ((p / (p - 2)) * (a₀ / L) - (2 / (p - 2)) * (a₀ / L) ^ (p / 2)) +
        σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) * Real.log (L / a₀) := by
  obtain ⟨hQ0, hγ_lt, hη_pos, hlam_nn, haN⟩ :=
    rrsegPower_traversal_invariants hγ hγ23 hQ ha₀ ha₀L htrav
  have hsf := sqrt_integral_F_rrsegRoot_add_rrsegSelection_sq_le z₀ zStar hprob Fξ ha₀
    (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀) hlam_nn ξ ζ N
    (fun k _ ↦ memLp_rrsegZ_succ_sub_rrsegRoot hprob hor ha₀ _ _ hη_pos hlam_nn hsamp k)
  set Cσ : ℝ := σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1)))
  have hterm : ∀ k ∈ Finset.range N,
      rrsegPowerLam L Q γ a₀ k * Real.sqrt (∫ ω, ‖rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀)
          (rrsegPowerLam L Q γ a₀) (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) -
        rrsegRoot F A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖ ^ 2 ∂P) ≤
      a₀ ^ (p / 2) * D * (rrsegPowerLam L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1) ^ (p / 2)) +
        Cσ * (rrsegPowerLam L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1)) := fun k _ ↦ by
    have hak1 := rrsegPowerA_pos ha₀ ha₀L.le hQ0 hγ.le hγ_lt (k + 1)
    have hpre := rrsegPower_pretransport_bound hprob hor hp hγ hγ23 hpγ hQ ha₀ ha₀L.le hsamp k
    have hsq := (Real.sqrt_le_sqrt hpre).trans
      (sqrt_tracking_rhs_le ha₀ hak1 hprob.2.1 hor.1 hγ23 hQ)
    refine (mul_le_mul_of_nonneg_left hsq (hlam_nn k)).trans_eq ?_
    rw [Real.div_rpow ha₀.le hak1.le (p / 2)]; dsimp only [Cσ]; ring
  have hsum_le : ∑ k ∈ Finset.range N,
      rrsegPowerLam L Q γ a₀ k * Real.sqrt (∫ ω, ‖rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀)
          (rrsegPowerLam L Q γ a₀) (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) -
        rrsegRoot F A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖ ^ 2 ∂P) ≤
      D * (a₀ ^ (p / 2) * ∑ k ∈ Finset.range N,
          rrsegPowerLam L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1) ^ (p / 2)) +
        Cσ * ∑ k ∈ Finset.range N,
          rrsegPowerLam L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1) := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hriem1 := mul_le_mul_of_nonneg_left
    (sum_rrsegPowerLam_div_rpow_half_le ha₀ ha₀L.le hQ0 hγ.le hγ_lt hp haN) hprob.2.1.le
  have hriem2 : Cσ * ∑ k ∈ Finset.range N,
      rrsegPowerLam L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1) ≤ Cσ * Real.log (L / a₀) := by
    have hlog := sum_rrsegPowerLam_div_le ha₀ ha₀L.le hQ0 hγ.le hγ_lt N
    rw [haN] at hlog
    exact mul_le_mul_of_nonneg_left hlog (mul_nonneg hor.1 (Real.sqrt_nonneg _))
  have hdet_eq : a₀ * D + D * ((2 * L / (p - 2)) * (a₀ / L - (a₀ / L) ^ (p / 2))) =
      L * D * ((p / (p - 2)) * (a₀ / L) - (2 / (p - 2)) * (a₀ / L) ^ (p / 2)) := by
    have hL : L ≠ 0 := hprob.1.ne'
    have hp2 : p - 2 ≠ 0 := by linarith
    field_simp [hL, hp2]; ring
  linarith

/-- **Proposition D.8 (`rr:prop:power-certificate`, core finite-horizon bound `rr:eq:power-core`)**:
for $p > 2$, $0 < \gamma < 2/3$, $p\gamma \le 4/3$, $Q \ge 1$, $0 < a_0 < L$, and the traversal
condition, with $p_N := J_{L^{-1} A}(z_N - L^{-1} F(z_N))$,
$L (\mathbb{E}\|z_N - p_N\|^2)^{1/2} \le L D [\frac{p}{p-2}\frac{a_0}{L} +
(\sqrt{2} - \frac{2}{p-2})(\frac{a_0}{L})^{p/2}] +
\sigma\sqrt{\frac{5}{4(2-3\gamma)(Q+1)}}(\log\frac{L}{a_0} + \sqrt{2})$. -/
theorem rrsegPower_core_bound {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {Q γ a₀ p : ℝ} (hp : 2 < p) (hγ : 0 < γ) (hγ23 : γ < 2 / 3) (hpγ : p * γ ≤ 4 / 3)
    (hQ : 1 ≤ Q) (ha₀ : 0 < a₀) (ha₀L : a₀ < L)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) {N : ℕ}
    (htrav : (3 / γ) * (L / a₀ - 1 + Q * Real.log (L / a₀)) ≤ (N : ℝ)) :
    L * Real.sqrt (∫ ω, ‖rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
            (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N -
          MonotoneOperator.resolvent A (1 / L)
            (rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
                (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N -
              (1 / L) • F (rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
                (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N))‖ ^ 2 ∂P) ≤
      L * D * ((p / (p - 2)) * (a₀ / L) +
          (Real.sqrt 2 - 2 / (p - 2)) * (a₀ / L) ^ (p / 2)) +
        σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) * (Real.log (L / a₀) + Real.sqrt 2) := by
  obtain ⟨hξ_meas, hζ_meas, -, -, -⟩ := isRRSEGSampleSeq_iff.mp hsamp
  obtain ⟨-, -, hη_pos, hlam_nn, haN⟩ :=
    rrsegPower_traversal_invariants hγ hγ23 hQ ha₀ ha₀L htrav
  let ℱ := prefixFiltration (rrsegInterleave ξ ζ) (measurable_rrsegInterleave hξ_meas hζ_meas)
  have hc_sm := (stronglyMeasurable_rrsegC hprob.2.2.2.2.1 hor.2.1 z₀ a₀
    (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀) hη_pos hξ_meas hζ_meas N).mono
    (ℱ.le (2 * N))
  have hfb := mul_sqrt_integral_sub_fb_sq_le z₀ zStar hprob hprob.1 Fξ ha₀
    (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀) hlam_nn ξ ζ N hc_sm
    (memLp_rrsegZ_sub_rrsegRoot hprob hor ha₀ _ _ hη_pos hlam_nn hsamp N)
    (fun k _ ↦ memLp_rrsegZ_succ_sub_rrsegRoot hprob hor ha₀ _ _ hη_pos hlam_nn hsamp k)
  have htrN := rrsegPower_tracking_bound hprob hor hp hγ hγ23 hpγ hQ ha₀ ha₀L.le hsamp N
  rw [haN] at htrN
  have htrN_sq : L * Real.sqrt (∫ ω, ‖rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀)
          (rrsegPowerLam L Q γ a₀) (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N -
        rrsegRoot F A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N‖ ^ 2 ∂P) ≤
      L * D * (a₀ / L) ^ (p / 2) + σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) := by
    refine (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt htrN).trans (sqrt_tracking_rhs_le ha₀ hprob.1 hprob.2.1 hor.1 hγ23 hQ))
      hprob.1.le).trans_eq ?_
    field_simp [hprob.1.ne']
  have hres := rrsegPower_root_residual_bound hprob hor hp hγ hγ23 hpγ hQ ha₀ ha₀L hsamp htrav
  have hmul_rt2 := mul_le_mul_of_nonneg_left htrN_sq (Real.sqrt_nonneg 2)
  linarith [show Real.sqrt 2 * L * Real.sqrt (∫ ω, ‖rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀)
          (rrsegPowerLam L Q γ a₀) (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N -
        rrsegRoot F A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N‖ ^ 2 ∂P) =
      Real.sqrt 2 * (L * Real.sqrt (∫ ω, ‖rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀)
          (rrsegPowerLam L Q γ a₀) (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N -
        rrsegRoot F A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N‖ ^ 2 ∂P)) by ring]

/-- **Proposition D.8 (quartic specialization `rr:eq:fb-final`)**: for $p = 4$ and
$0 < \gamma \le 1/3$,
$L (\mathbb{E}\|z_N - p_N\|^2)^{1/2} \le (2 a_0 + (\sqrt{2} - 1)\frac{a_0^2}{L}) D +
\sigma \sqrt{\frac{5}{4(2 - 3\gamma)(Q + 1)}}(\log\frac{L}{a_0} + \sqrt{2})$. -/
theorem rrsegPower_quartic_fb_bound {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {Q γ a₀ : ℝ} (hγ : 0 < γ) (hγ13 : γ ≤ 1 / 3) (hQ : 1 ≤ Q) (ha₀ : 0 < a₀) (ha₀L : a₀ < L)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) {N : ℕ}
    (htrav : (3 / γ) * (L / a₀ - 1 + Q * Real.log (L / a₀)) ≤ (N : ℝ)) :
    L * Real.sqrt (∫ ω, ‖rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
            (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N -
          MonotoneOperator.resolvent A (1 / L)
            (rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
                (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N -
              (1 / L) • F (rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
                (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N))‖ ^ 2 ∂P) ≤
      (2 * a₀ + (Real.sqrt 2 - 1) * (a₀ ^ 2 / L)) * D +
        σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) * (Real.log (L / a₀) + Real.sqrt 2) := by
  refine (rrsegPower_core_bound (p := 4) hprob hor (by norm_num) hγ (by linarith)
    (by linarith) hQ ha₀ ha₀L hsamp htrav).trans_eq ?_
  rw [show (a₀ / L) ^ ((4 : ℝ) / 2) = (a₀ / L) ^ (2 : ℕ) by
    rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]]
  field_simp [hprob.1.ne']; ring

/-- **Corollary D.9 (`rr:cor:equation`, equation-case bound `rr:eq:equation-general`)**:
when $A = 0$ (`MonotoneOperator.ofFun 0`), $0 < \gamma \le 1/3$, $Q \ge 1$, $0 < a_0 < L$, and the
traversal condition holds,
$(\mathbb{E}\|F(z_N)\|^2)^{1/2} \le 2 a_0 D +
\sigma \sqrt{\frac{5}{4(2 - 3\gamma)(Q + 1)}} (\log\frac{L}{a_0} + 1)$. -/
theorem rrsegPower_equation_last_iterate_bound {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    [IsProbabilityMeasure Pξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F (MonotoneOperator.ofFun (0 : H → H)) z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {Q γ a₀ : ℝ} (hγ : 0 < γ) (hγ13 : γ ≤ 1 / 3) (hQ : 1 ≤ Q) (ha₀ : 0 < a₀) (ha₀L : a₀ < L)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) {N : ℕ}
    (htrav : (3 / γ) * (L / a₀ - 1 + Q * Real.log (L / a₀)) ≤ (N : ℝ)) :
    Real.sqrt (∫ ω, ‖F (rrsegZ (MonotoneOperator.ofFun (0 : H → H)) Fξ z₀ a₀
        (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
        (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N)‖ ^ 2 ∂P) ≤
      2 * a₀ * D +
        σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) * (Real.log (L / a₀) + 1) := by
  obtain ⟨hξ_meas, hζ_meas, -, -, -⟩ := isRRSEGSampleSeq_iff.mp hsamp
  obtain ⟨-, -, hη_pos, hlam_nn, haN⟩ :=
    rrsegPower_traversal_invariants hγ (by linarith) hQ ha₀ ha₀L htrav
  let A₀ : H → Set H := MonotoneOperator.ofFun (0 : H → H)
  let zN : Ω → H := fun ω ↦ rrsegZ A₀ Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
    (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N
  let rN : Ω → H := fun ω ↦ rrsegRoot F A₀ Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀)
    (rrsegPowerLam L Q γ a₀) (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N
  have hsel0 : ∀ ω, rrsegSelection F A₀ Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
      (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N = 0 := fun ω ↦ by
    have hmem := (rrseg_root_selection_spec hprob.2.2.1 hprob.2.2.2.1 hprob.2.2.2.2.1 Fξ z₀
      (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀) (fun j ↦ ξ j ω) (fun j ↦ ζ j ω)
      (rrsegA_pos ha₀ hlam_nn N)).1
    simpa only [A₀, MonotoneOperator.mem_ofFun_iff, Pi.zero_apply] using hmem
  have hFrN : Real.sqrt (∫ ω, ‖F (rN ω)‖ ^ 2 ∂P) ≤
      (2 * a₀ - a₀ ^ 2 / L) * D +
        σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) * Real.log (L / a₀) := by
    have hres := rrsegPower_root_residual_bound (p := 4) hprob hor (by norm_num) hγ (by linarith)
      (by linarith) hQ ha₀ ha₀L hsamp htrav
    have hrew : (fun ω ↦ ‖F (rN ω) + rrsegSelection F A₀ Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀)
          (rrsegPowerLam L Q γ a₀) (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N‖ ^ 2) =
        fun ω ↦ ‖F (rN ω)‖ ^ 2 := funext fun ω ↦ by rw [hsel0 ω, add_zero]
    rw [hrew] at hres
    refine hres.trans_eq ?_
    rw [show (a₀ / L) ^ ((4 : ℝ) / 2) = (a₀ / L) ^ (2 : ℕ) by
      rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]]
    field_simp [hprob.1.ne']; ring
  let ℱ := prefixFiltration (rrsegInterleave ξ ζ) (measurable_rrsegInterleave hξ_meas hζ_meas)
  have hzN_sm := (stronglyMeasurable_rrsegZ hprob.2.2.2.2.1 hor.2.1 z₀ a₀
    (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀) hη_pos hξ_meas hζ_meas N).mono (ℱ.le (2 * N))
  have hrN_sm := (stronglyMeasurable_rrsegRoot hprob.2.2.1 hprob.2.2.2.1 hprob.2.2.2.2.1 hor.2.1
    z₀ ha₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀) hη_pos hlam_nn hξ_meas hζ_meas N).mono
    (ℱ.le (2 * N))
  have hFzN_lp := memLp_comp_lip hprob.continuous_F hprob.norm_sub_le hzN_sm
    (memLp_rrsegZ hprob hor a₀ _ _ hη_pos hsamp N)
  have hFrN_lp := memLp_comp_lip hprob.continuous_F hprob.norm_sub_le hrN_sm
    (memLp_rrsegRoot hprob hor ha₀ _ _ hη_pos hlam_nn hsamp N)
  have htri : Real.sqrt (∫ ω, ‖F (zN ω)‖ ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, ‖F (rN ω)‖ ^ 2 ∂P) + Real.sqrt (∫ ω, ‖F (zN ω) - F (rN ω)‖ ^ 2 ∂P) := by
    have h := sqrt_integral_norm_add_le (X := fun ω ↦ F (rN ω))
      (Y := fun ω ↦ F (zN ω) - F (rN ω)) hFrN_lp (hFzN_lp.sub hFrN_lp)
    have h1 : (fun ω ↦ ‖F (rN ω) + (F (zN ω) - F (rN ω))‖ ^ 2) = fun ω ↦ ‖F (zN ω)‖ ^ 2 :=
      funext fun ω ↦ by rw [add_sub_cancel]
    rwa [h1] at h
  have hlip_sq : Real.sqrt (∫ ω, ‖F (zN ω) - F (rN ω)‖ ^ 2 ∂P) ≤
      L * Real.sqrt (∫ ω, ‖zN ω - rN ω‖ ^ 2 ∂P) := by
    have hzr_lp := memLp_rrsegZ_sub_rrsegRoot hprob hor ha₀
      (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀) hη_pos hlam_nn hsamp N
    have hzr_int := ((memLp_two_iff_integrable_sq_norm hzr_lp.aestronglyMeasurable).mp
      hzr_lp).const_mul (L ^ 2)
    have hmono : ∫ ω, ‖F (zN ω) - F (rN ω)‖ ^ 2 ∂P ≤ L ^ 2 * ∫ ω, ‖zN ω - rN ω‖ ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) hzr_int
        (ae_of_all P fun ω ↦ ?_)
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hprob.norm_sub_le (zN ω) (rN ω)) 2
    exact (Real.sqrt_le_sqrt hmono).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hprob.1.le])
  have htrN := rrsegPower_tracking_bound (p := 4) hprob hor (by norm_num) hγ (by linarith)
    (by linarith) hQ ha₀ ha₀L.le hsamp N
  rw [haN] at htrN
  have hdiff_bd : L * Real.sqrt (∫ ω, ‖zN ω - rN ω‖ ^ 2 ∂P) ≤
      (a₀ ^ 2 / L) * D + σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) := by
    refine (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt htrN).trans
        (sqrt_tracking_rhs_le ha₀ hprob.1 hprob.2.1 hor.1 (by linarith) hQ))
      hprob.1.le).trans_eq ?_
    rw [show (a₀ / L) ^ ((4 : ℝ) / 2) = (a₀ / L) ^ (2 : ℕ) by
      rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]]
    field_simp [hprob.1.ne']
  linarith

end CertificateAndEquation

end Papers.arxiv_2609_35631
