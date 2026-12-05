module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Duality
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Analysis.ODE.NagumoViability
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Entropic Optimal Transport Transfer Preliminaries, Tilt Relation, and Regularity Assumptions

This module formalizes in Lean with standard axioms the foundational objects, spatial $C^1$/$C^2$
norms, entropic optimal transport shared-cost tilt identities, one-shot support-mismatch
obstructions, standing regularity assumptions, and non-degenerate intended-domain witnesses for
generative transfer of entropic optimal transport under unknown ground costs.

## Main declarations

- `Papers.«arxiv-2605.11944».Euclid`, `Papers.«arxiv-2605.11944».paperTVDist`,
  `Papers.«arxiv-2605.11944».norm_integral_sub_le_two_mul_paperTVDist`,
  `Papers.«arxiv-2605.11944».wassersteinEDist_one_toReal_le_diam_mul_paperTVDist_of_support`.
- `Papers.«arxiv-2605.11944».supNormOn`, `Papers.«arxiv-2605.11944».lipConstOn`,
  `Papers.«arxiv-2605.11944».divergence`, `Papers.«arxiv-2605.11944».c1VecNormOn`,
  `Papers.«arxiv-2605.11944».c2VecNormOn`, `Papers.«arxiv-2605.11944».c2ScalarNormOn`.
- `Papers.«arxiv-2605.11944».eot_foc_log_ratio`, `Papers.«arxiv-2605.11944».eot_foc_tilt_relation`,
  `Papers.«arxiv-2605.11944».isCoupling_tilt_minimizes_klDiv`,
  `Papers.«arxiv-2605.11944».shared_cost_tilt_minimizes_entropicTransportCost`,
  `Papers.«arxiv-2605.11944».exists_disjoint_balls_no_tilted_coupling`.
- `Papers.«arxiv-2605.11944».CompactStateSpace`, `Papers.«arxiv-2605.11944».ReferenceCoupling`,
  `Papers.«arxiv-2605.11944».MarginalVelocityFields`,
  `Papers.«arxiv-2605.11944».TransferAssumptions`,
  `Papers.«arxiv-2605.11944».unitBallTransferAssumptions`.

## Source correspondence

- `main.tex`: Sections 3.1, 4.1 (`\eqref{eq:tilt-relation}`),
  Remark 4.1 (`\label{rem:one-shot-fails}`), Section 6 (`\label{ass:combined_regularity}`), and
  Appendices A and B (`\label{ass:compact_X}`--`\label{ass:initial_regularity}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory MeasureTheory Metric Real Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_11944

/-! ### 1. Ambient Euclidean space, total variation normalization, and `W₁` bridge -/

/-- Ambient `d`-dimensional Euclidean space `ℝ^d` with its standard `L²` inner product. -/
abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev eVec {d : ℕ} (i : Fin d) : Euclid d := EuclideanSpace.single i (1 : ℝ)
private lemma norm_euclid_single_one {d : ℕ} (i : Fin d) : ‖eVec i‖ = 1 := by
  simp [eVec, EuclideanSpace.single, PiLp.norm_single]

section TVDist
variable {α : Type*} [MeasurableSpace α]

/-- Half-variation total variation distance `(1 / 2) * tvDist P Q`. -/
def paperTVDist (P Q : Measure α) : ℝ := (1 / 2 : ℝ) * MeasureTheory.tvDist P Q
/-- Unfolding identity for `paperTVDist`. -/
theorem paperTVDist_def (P Q : Measure α) :
    paperTVDist P Q = (1 / 2 : ℝ) * MeasureTheory.tvDist P Q := rfl
/-- The normalized total variation distance from a measure to itself vanishes. -/
@[simp, grind =] theorem paperTVDist_self (P : Measure α) : paperTVDist P P = 0 := by
  simp [paperTVDist]
/-- Symmetry of `paperTVDist`. -/
theorem paperTVDist_comm (P Q : Measure α) : paperTVDist P Q = paperTVDist Q P := by
  rw [paperTVDist, MeasureTheory.tvDist_comm, ← paperTVDist]
/-- Nonnegativity of `paperTVDist`. -/
theorem paperTVDist_nonneg (P Q : Measure α) : 0 ≤ paperTVDist P Q :=
  mul_nonneg (by positivity) MeasureTheory.tvDist_nonneg
/-- For finite measures, `paperTVDist P Q = 0` if and only if `P = Q`. -/
@[simp] theorem paperTVDist_eq_zero_iff {P Q : Measure α} [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    paperTVDist P Q = 0 ↔ P = Q := by simp [paperTVDist]
/-- Triangle inequality for `paperTVDist` through an intermediate finite measure. -/
theorem paperTVDist_triangle (P Q R : Measure α) [IsFiniteMeasure Q] :
    paperTVDist P R ≤ paperTVDist P Q + paperTVDist Q R := by
  linarith [MeasureTheory.tvDist_triangle P Q R, paperTVDist_def P R,
    paperTVDist_def P Q, paperTVDist_def Q R]
/-- Mutually singular probability measures sit at maximal normalized TV distance `1`. -/
@[simp] theorem paperTVDist_eq_one_of_mutuallySingular {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P ⟂ₘ Q) : paperTVDist P Q = 1 := by
  rw [paperTVDist, MeasureTheory.tvDist_of_mutuallySingular h]; simp; norm_num
/-- On probability measures, `paperTVDist` is bounded above by `1`. -/
theorem paperTVDist_le_one (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    paperTVDist P Q ≤ 1 := by
  have hr := ENNReal.toReal_mono ENNReal.ofNat_ne_top
    (MeasureTheory.etvDist_le_add.trans_eq (by simp [one_add_one_eq_two]) :
      MeasureTheory.etvDist P Q ≤ 2)
  simp only [ENNReal.toReal_ofNat] at hr; simp only [paperTVDist, MeasureTheory.tvDist]; linarith

private lemma restrict_le_of_rnDeriv_toReal_le {P Q μ : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ)
    {s : Set α} (hs : MeasurableSet s)
    (hle : ∀ x ∈ s, (P.rnDeriv μ x).toReal ≤ (Q.rnDeriv μ x).toReal) :
    P.restrict s ≤ Q.restrict s := Measure.le_iff.mpr fun A hA ↦ by
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
    ← P.setLIntegral_rnDeriv hP, ← Q.setLIntegral_rnDeriv hQ]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (hA.inter hs),
    ae_restrict_of_ae ((P.rnDeriv_lt_top μ).mono fun _ h ↦ h.ne),
    ae_restrict_of_ae ((Q.rnDeriv_lt_top μ).mono fun _ h ↦ h.ne)] with x hx hpt hqt
  exact (ENNReal.toReal_le_toReal hpt hqt).mp (hle x hx.2)

private lemma tvDist_eq_integral_abs_rnDeriv_sub {P Q μ : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    MeasureTheory.tvDist P Q =
      ∫ x, |(P.rnDeriv μ x).toReal - (Q.rnDeriv μ x).toReal| ∂μ := by
  set p : α → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  set q : α → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  set s : Set α := {x | p x ≤ q x}
  have hs : MeasurableSet s :=
    measurableSet_le (P.measurable_rnDeriv μ).ennreal_toReal (Q.measurable_rnDeriv μ).ennreal_toReal
  have hp_int : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have hmass (R : Measure α) [IsFiniteMeasure R] (hR : R ≪ μ) (t : Set α) (ht : MeasurableSet t) :
      (R.restrict t).real Set.univ = ∫ x in t, (R.rnDeriv μ x).toReal ∂μ := by
    have h1 := setIntegral_rnDeriv_smul hR ht (f := fun _ : α ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one, setIntegral_const] at h1; simp [Measure.real, h1]
  have heq1 : ∫ x in s, (q x - p x) ∂μ = ∫ x in s, |p x - q x| ∂μ :=
    setIntegral_congr_fun hs fun x hx ↦ by rw [abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]
  have heq2 : ∫ x in sᶜ, (p x - q x) ∂μ = ∫ x in sᶜ, |p x - q x| ∂μ :=
    setIntegral_congr_fun hs.compl fun x hx ↦
      (abs_of_nonneg (sub_nonneg.mpr (not_le.mp hx).le)).symm
  rw [← MeasureTheory.tvDist_restrict_add_compl (μ := P) (ν := Q) hs,
    MeasureTheory.tvDist_of_le (restrict_le_of_rnDeriv_toReal_le hP hQ hs fun _ hx ↦ hx),
    MeasureTheory.tvDist_of_ge (restrict_le_of_rnDeriv_toReal_le hQ hP hs.compl
      fun _ hx ↦ (not_le.mp hx).le),
    hmass Q hQ s hs, hmass P hP s hs, hmass P hP sᶜ hs.compl, hmass Q hQ sᶜ hs.compl,
    ← integral_sub hq_int.integrableOn hp_int.integrableOn,
    ← integral_sub hp_int.integrableOn hq_int.integrableOn, heq1, heq2]
  exact integral_add_compl (f := fun x ↦ |p x - q x|) hs (hp_int.sub hq_int).abs
/-- Exact `L¹` Radon--Nikodym representation of `paperTVDist` against any sigma-finite `μ`. -/
theorem paperTVDist_eq_half_integral_abs_rnDeriv_sub {P Q μ : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    paperTVDist P Q =
      (1 / 2 : ℝ) * ∫ x, |(P.rnDeriv μ x).toReal - (Q.rnDeriv μ x).toReal| ∂μ := by
  rw [paperTVDist, tvDist_eq_integral_abs_rnDeriv_sub hP hQ]
/-- **Banach-space signed-integral duality bound for `paperTVDist`**. -/
theorem norm_integral_sub_le_two_mul_paperTVDist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f : α → E} {M : ℝ} (hfP : AEStronglyMeasurable f P) (hfQ : AEStronglyMeasurable f Q)
    (hM : ∀ x, ‖f x‖ ≤ M) : ‖∫ x, f x ∂P - ∫ x, f x ∂Q‖ ≤ 2 * M * paperTVDist P Q := by
  by_cases hne : Nonempty α
  · set μ := P + Q
    have hPμ : P ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
    have hQμ : Q ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
    set p : α → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
    set q : α → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
    have hpq : Integrable (fun x ↦ |p x - q x|) μ :=
      (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs
    have hpf : Integrable (fun x ↦ p x • f x) μ :=
      (integrable_rnDeriv_smul_iff hPμ).mpr (Integrable.of_bound hfP M (ae_of_all _ hM))
    have hqf : Integrable (fun x ↦ q x • f x) μ :=
      (integrable_rnDeriv_smul_iff hQμ).mpr (Integrable.of_bound hfQ M (ae_of_all _ hM))
    rw [← integral_rnDeriv_smul hPμ, ← integral_rnDeriv_smul hQμ, ← integral_sub hpf hqf]
    calc ‖∫ x, (p x • f x - q x • f x) ∂μ‖
      _ ≤ ∫ x, |p x - q x| * ‖f x‖ ∂μ :=
          (norm_integral_le_integral_norm _).trans_eq
            (by congr 1; ext x; rw [← sub_smul, norm_smul, Real.norm_eq_abs])
      _ ≤ ∫ x, |p x - q x| * M ∂μ :=
          integral_mono ((hpq.mul_const M).mono'
            (hpq.aestronglyMeasurable.mul (hfP.add_measure hfQ).norm)
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_norm]
              exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)))
            (hpq.mul_const M) fun x ↦ mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)
      _ = 2 * M * paperTVDist P Q := by
          rw [integral_mul_const, ← tvDist_eq_integral_abs_rnDeriv_sub hPμ hQμ, paperTVDist]; ring
  · have : IsEmpty α := not_nonempty_iff.mp hne
    simp [Subsingleton.elim P 0, Subsingleton.elim Q 0]
/-- Scalar signed-integral duality bound for `paperTVDist`. -/
theorem abs_integral_sub_le_two_mul_paperTVDist (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {f : α → ℝ} {M : ℝ}
    (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ 2 * M * paperTVDist P Q := by
  simpa only [Real.norm_eq_abs] using
    norm_integral_sub_le_two_mul_paperTVDist P Q hf.aestronglyMeasurable hf.aestronglyMeasurable
      (fun x ↦ by simpa only [Real.norm_eq_abs] using hM x)

private lemma abs_integral_sub_le_osc_mul_paperTVDist (P Q : Measure α) [IsFiniteMeasure P]
    (hPQ : P Set.univ = Q Set.univ) {f : α → ℝ} {m M : ℝ} (hf : Measurable f)
    (hm : ∀ x, m ≤ f x) (hM : ∀ x, f x ≤ M) :
    |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ (M - m) * paperTVDist P Q := by
  have : IsFiniteMeasure Q := ⟨hPQ ▸ measure_lt_top P Set.univ⟩
  have hband (x : α) : |f x - (m + M) / 2| ≤ (M - m) / 2 :=
    abs_le.mpr ⟨by linarith [hm x, hM x], by linarith [hm x, hM x]⟩
  have hint (R : Measure α) [IsFiniteMeasure R] : Integrable f R :=
    Integrable.of_bound hf.aestronglyMeasurable (max |m| |M|) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hm x, le_max_left |m| |M|, neg_abs_le m],
        by linarith [hM x, le_max_right |m| |M|, le_abs_self M]⟩)
  have hshift : ∫ x, f x ∂P - ∫ x, f x ∂Q =
      ∫ x, (f x - (m + M) / 2) ∂P - ∫ x, (f x - (m + M) / 2) ∂Q := by
    rw [integral_sub (hint P) (integrable_const _), integral_sub (hint Q) (integrable_const _)]
    simp only [integral_const, Measure.real, hPQ, smul_eq_mul]; ring
  rw [hshift]
  exact (abs_integral_sub_le_two_mul_paperTVDist P Q (hf.sub measurable_const) hband).trans_eq
    (by ring)
/-- Eventwise mass difference bound for finite measures of equal total mass. -/
theorem abs_measureReal_sub_le_paperTVDist {P Q : Measure α} [IsFiniteMeasure P]
    (hPQ : P Set.univ = Q Set.univ) {A : Set α} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ paperTVDist P Q := by
  have h := abs_integral_sub_le_osc_mul_paperTVDist P Q hPQ (measurable_one.indicator hA)
    (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x)
  rwa [integral_indicator_one hA, integral_indicator_one hA, sub_zero, one_mul] at h

end TVDist

private lemma wassersteinEDist_one_le_ofReal_diam_mul_paperTVDist {K : Type*} [PseudoMetricSpace K]
    [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] (P Q : Measure K)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    TauCeti.wassersteinEDist 1 P Q ≤
      ENNReal.ofReal (Metric.diam (Set.univ : Set K) * paperTVDist P Q) := by
  have : Nonempty K := P.nonempty_of_neZero
  rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
  refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
  have hSc : IsCompact (Set.range f) := isCompact_range hf.continuous
  obtain ⟨xmin, hxmin⟩ := hSc.sInf_mem (Set.range_nonempty f)
  obtain ⟨xmax, hxmax⟩ := hSc.sSup_mem (Set.range_nonempty f)
  have hosc : sSup (Set.range f) - sInf (Set.range f) ≤ Metric.diam (Set.univ : Set K) := by
    rw [← hxmax, ← hxmin]
    exact (le_abs_self _).trans ((Real.dist_eq _ _ ▸ hf.dist_le_mul xmax xmin).trans
      (by rw [NNReal.coe_one, one_mul]
          exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial))
  exact (le_abs_self _).trans ((abs_integral_sub_le_osc_mul_paperTVDist P Q (by simp)
    hf.continuous.measurable (fun x ↦ csInf_le hSc.bddBelow ⟨x, rfl⟩)
    (fun x ↦ le_csSup hSc.bddAbove ⟨x, rfl⟩)).trans
    (mul_le_mul_of_nonneg_right hosc (paperTVDist_nonneg P Q)))
/-- **Compact Kantorovich--Rubinstein `W₁ ≤ diam * TV` bridge** (real-valued form). -/
theorem wassersteinEDist_one_toReal_le_diam_mul_paperTVDist {K : Type*} [PseudoMetricSpace K]
    [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] (P Q : Measure K)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (TauCeti.wassersteinEDist 1 P Q).toReal ≤
      Metric.diam (Set.univ : Set K) * paperTVDist P Q := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_one_le_ofReal_diam_mul_paperTVDist P Q)
  rwa [ENNReal.toReal_ofReal (mul_nonneg Metric.diam_nonneg (paperTVDist_nonneg P Q))] at h
/-- **Ambient compact-support `W₁ ≤ diam X * TV` bridge** for probability measures supported on a
compact set `X : Set Y`. -/
theorem wassersteinEDist_one_toReal_le_diam_mul_paperTVDist_of_support {Y : Type*}
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {X : Set Y} (hX : IsCompact X) (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPX : P Xᶜ = 0) (hQX : Q Xᶜ = 0) :
    (TauCeti.wassersteinEDist 1 P Q).toReal ≤ Metric.diam X * paperTVDist P Q := by
  have hemb : MeasurableEmbedding (Subtype.val : X → Y) :=
    MeasurableEmbedding.subtype_coe hX.isClosed.measurableSet
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  set PX : Measure X := P.comap Subtype.val; set QX : Measure X := Q.comap Subtype.val
  have hmap_eq (R : Measure Y) (hR : R Xᶜ = 0) :
      (R.comap (Subtype.val : X → Y)).map Subtype.val = R := by
    rw [hemb.map_comap, Measure.restrict_eq_self_of_ae_mem]
    rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ae_iff]
  have hprob (R : Measure Y) [IsProbabilityMeasure R] (hR : R Xᶜ = 0) :
      IsProbabilityMeasure (R.comap (Subtype.val : X → Y)) := ⟨by
    have h1 := Measure.map_apply measurable_subtype_coe MeasurableSet.univ
      (μ := R.comap (Subtype.val : X → Y))
    rw [hmap_eq R hR, Set.preimage_univ, measure_univ] at h1; exact h1.symm⟩
  have := hprob P hPX; have := hprob Q hQX
  have hw_le : TauCeti.wassersteinEDist 1 P Q ≤ TauCeti.wassersteinEDist 1 PX QX := by
    rw [← hmap_eq P hPX, ← hmap_eq Q hQX]
    simpa using TauCeti.wassersteinEDist_map_le_mul measurable_edist measurable_subtype_coe
      isometry_subtype_coe.lipschitzWith PX QX (p := 1)
  have htv_le : paperTVDist PX QX ≤ paperTVDist P Q := by
    have hetv : MeasureTheory.etvDist PX QX ≤ MeasureTheory.etvDist P Q := by
      rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub (by simp),
        MeasureTheory.etvDist_eq_two_mul_iSup_sub (by simp)]
      gcongr; refine iSup₂_le fun A hA ↦ ?_
      rw [hemb.comap_apply, hemb.comap_apply]
      exact le_iSup₂ (f := fun (B : Set Y) (_ : MeasurableSet B) ↦ P B - Q B)
        (Subtype.val '' A) (hemb.measurableSet_image.mpr hA)
    have htr := ENNReal.toReal_mono (MeasureTheory.etvDist_ne_top P Q) hetv
    simp only [paperTVDist, MeasureTheory.tvDist]; linarith
  have hdiam : Metric.diam (Set.univ : Set X) = Metric.diam X := by
    rw [← isometry_subtype_coe.diam_image, Subtype.coe_image_univ]
  have hw_fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (wassersteinEDist_one_le_ofReal_diam_mul_paperTVDist PX QX)
  exact (ENNReal.toReal_mono hw_fin hw_le).trans
    ((wassersteinEDist_one_toReal_le_diam_mul_paperTVDist PX QX).trans
      (hdiam ▸ mul_le_mul_of_nonneg_left htv_le Metric.diam_nonneg))
/-- Under Mathlib's product sup-metric, `Metric.diam (X ×ˢ X) = Metric.diam X` for bounded `X`. -/
theorem diam_prod_self {α : Type*} [PseudoMetricSpace α] {X : Set α}
    (hb : Bornology.IsBounded X) : Metric.diam (X ×ˢ X) = Metric.diam X := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun p hp q hq ↦ by
      rw [Prod.dist_eq]; exact max_le (Metric.dist_le_diam_of_mem hb hp.1 hq.1)
        (Metric.dist_le_diam_of_mem hb hp.2 hq.2))
    (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun x hx y hy ↦ by
      rw [show dist x y = dist (x, x) (y, y) by simp [Prod.dist_eq]]
      exact Metric.dist_le_diam_of_mem (hb.prod hb) ⟨hx, hx⟩ ⟨hy, hy⟩)

/-! ### 2. Spatial supremum, Lipschitz, divergence, and coordinate-summed `C¹`/`C²` norms -/

/-- Uniform supremum norm `sup_{x ∈ X} ‖f x‖` on `X`. -/
def supNormOn {α β : Type*} [Norm β] (X : Set α) (f : α → β) : ℝ := sSup ((fun x ↦ ‖f x‖) '' X)
/-- Unfolding identity for `supNormOn`. -/
theorem supNormOn_def {α β : Type*} [Norm β] (X : Set α) (f : α → β) :
    supNormOn X f = sSup ((fun x ↦ ‖f x‖) '' X) := rfl
/-- `supNormOn` is nonnegative on any seminormed additive group. -/
theorem supNormOn_nonneg {α β : Type*} [SeminormedAddCommGroup β] (X : Set α) (f : α → β) :
    0 ≤ supNormOn X f := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
/-- Pointwise norm bound by `supNormOn` for a continuous map on a compact set. -/
theorem norm_le_supNormOn_of_continuousOn {α β : Type*} [TopologicalSpace α]
    [SeminormedAddCommGroup β] {X : Set α} (hX : IsCompact X) {f : α → β}
    (hf : ContinuousOn f X) {x : α} (hx : x ∈ X) : ‖f x‖ ≤ supNormOn X f :=
  le_csSup (hX.image_of_continuousOn hf.norm).bddAbove ⟨x, hx, rfl⟩
/-- Upper-bound criterion for `supNormOn`. -/
theorem supNormOn_le_of_forall_le {α β : Type*} [SeminormedAddCommGroup β] {X : Set α}
    {f : α → β} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ X, ‖f x‖ ≤ M) : supNormOn X f ≤ M := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simpa [supNormOn] using hM0
  · exact csSup_le (hne.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ hM x hx

private lemma supNormOn_const_smul_le {α β : Type*} [TopologicalSpace α] [SeminormedAddCommGroup β]
    [NormedSpace ℝ β] {X : Set α} (hX : IsCompact X) (c : ℝ) {f : α → β} (hf : ContinuousOn f X) :
    supNormOn X (fun x ↦ c • f x) ≤ |c| * supNormOn X f :=
  supNormOn_le_of_forall_le (mul_nonneg (abs_nonneg c) (supNormOn_nonneg X f)) fun x hx ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_supNormOn_of_continuousOn hX hf hx) (abs_nonneg c)
/-- Set of nonnegative difference quotients `dist (f x) (f y) / dist x y` (`x ≠ y` in `X`). -/
def lipQuotientSet {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (X : Set α) (f : α → β) : Set ℝ :=
  {L : ℝ | 0 ≤ L ∧ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ L = dist (f x) (f y) / dist x y}
/-- Minimal Lipschitz seminorm of `f` on `X`, defined as `sSup (lipQuotientSet X f)`. -/
def lipConstOn {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (X : Set α) (f : α → β) : ℝ := sSup (lipQuotientSet X f)
/-- Unfolding identity for `lipConstOn`. -/
theorem lipConstOn_def {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (X : Set α) (f : α → β) : lipConstOn X f = sSup (lipQuotientSet X f) := rfl
/-- `lipConstOn` is nonnegative. -/
theorem lipConstOn_nonneg {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (X : Set α) (f : α → β) : 0 ≤ lipConstOn X f := Real.sSup_nonneg fun _ hL ↦ hL.1
/-- An explicit Lipschitz bound on `X` (`0 ≤ K`) guarantees `BddAbove (lipQuotientSet X f)` and
bounds `lipConstOn X f` by `K`. -/
theorem bddAbove_and_lipConstOn_le {α β : Type*} [MetricSpace α] [PseudoMetricSpace β]
    {X : Set α} {f : α → β} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x ∈ X, ∀ y ∈ X, dist (f x) (f y) ≤ K * dist x y) :
    BddAbove (lipQuotientSet X f) ∧ lipConstOn X f ≤ K := by
  have hmem : ∀ L ∈ lipQuotientSet X f, L ≤ K := fun _ ⟨_, x, hx, y, hy, hxy, hL⟩ ↦
    hL ▸ (div_le_iff₀ (dist_pos.mpr hxy)).mpr (hlip x hx y hy)
  refine ⟨⟨K, hmem⟩, ?_⟩
  rcases (lipQuotientSet X f).eq_empty_or_nonempty with he | hne
  · simpa [lipConstOn, he] using hK
  · exact csSup_le hne hmem
/-- When `lipQuotientSet X f` is bounded above on a metric space, `lipConstOn X f` bounds all
pairwise distance ratios on `X`. -/
theorem dist_le_lipConstOn_mul_dist {α β : Type*} [MetricSpace α] [PseudoMetricSpace β]
    {X : Set α} {f : α → β} (hbdd : BddAbove (lipQuotientSet X f))
    {x y : α} (hx : x ∈ X) (hy : y ∈ X) : dist (f x) (f y) ≤ lipConstOn X f * dist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hpos : 0 < dist x y := dist_pos.mpr hxy
    exact (div_le_iff₀ hpos).mp
      (le_csSup hbdd ⟨div_nonneg dist_nonneg hpos.le, x, hx, y, hy, hxy, rfl⟩)

section SpatialNorms
variable {d : ℕ}

/-- Euclidean divergence `∇ · u(x) = tr(Du(x))` of `u : Euclid d → Euclid d`. -/
def divergence (u : Euclid d → Euclid d) (x : Euclid d) : ℝ :=
  LinearMap.trace ℝ (Euclid d) (fderiv ℝ u x).toLinearMap
/-- Unfolding identity for `divergence`. -/
theorem divergence_def (u : Euclid d → Euclid d) (x : Euclid d) :
    divergence u x = LinearMap.trace ℝ (Euclid d) (fderiv ℝ u x).toLinearMap := rfl
/-- Coordinate expansion of `divergence u x` along the standard orthonormal basis of `Euclid d`. -/
theorem divergence_eq_sum_single (u : Euclid d → Euclid d) (x : Euclid d) :
    divergence u x = ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ),
      fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ := by
  rw [divergence, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [EuclideanSpace.basisFun_apply]
/-- Product rule `∇ · (ρ u) = ρ (∇ · u) + ⟨∇ρ, u⟩` for differentiable `ρ` and `u`. -/
theorem divergence_smul {ρ : Euclid d → ℝ} {u : Euclid d → Euclid d} {x : Euclid d}
    (hρ : DifferentiableAt ℝ ρ x) (hu : DifferentiableAt ℝ u x) :
    divergence (fun y ↦ ρ y • u y) x = ρ x * divergence u x + ⟪gradient ρ x, u x⟫_ℝ := by
  have hf : fderiv ℝ (fun y ↦ ρ y • u y) x =
      ρ x • fderiv ℝ u x + (fderiv ℝ ρ x).smulRight (u x) :=
    (hρ.hasFDerivAt.smul hu.hasFDerivAt).fderiv
  rw [divergence_eq_sum_single, divergence_eq_sum_single, hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_right,
    inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1; set b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [← b.sum_inner_mul_inner (gradient ρ x) (u x)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← EuclideanSpace.basisFun_apply (Fin d) ℝ i, inner_gradient_left]

private lemma opNorm_le_sum_single {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Euclid d →L[ℝ] E) : ‖L‖ ≤ ∑ i : Fin d, ‖L (eVec i)‖ := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  conv_lhs => rw [← b.sum_repr' v]
  rw [map_sum]; simp_rw [map_smul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [← Finset.mul_sum, mul_comm]))
  have hb_norm : |⟪b i, v⟫_ℝ| ≤ ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [b.orthonormal.1 i, one_mul])
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hb_norm (norm_nonneg _)).trans_eq
    (by rw [EuclideanSpace.basisFun_apply])
private lemma norm_multilinear_two_apply_fst_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Euclid d) E)
    (w u : Euclid d) : ‖B ![w, u]‖ ≤ (∑ j : Fin d, ‖B ![eVec j, u]‖) * ‖w‖ := by
  set m : Fin 2 → Euclid d := ![w, u]; have hm0 : m 0 = w := rfl
  rw [show B m = (B.toContinuousLinearMap m 0) w by simp [← hm0]]
  refine ((B.toContinuousLinearMap m 0).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right ((opNorm_le_sum_single _).trans_eq ?_) (norm_nonneg _))
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun v ↦ ‖B v‖) (by ext k; fin_cases k <;> rfl)
private lemma opNorm_multilinear_two_le_sum_single {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Euclid d) E) :
    ‖B‖ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖B ![eVec i, eVec j]‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun w ↦ ?_
  rw [Fin.prod_univ_two, show B w = B ![w 0, w 1] from congrArg B (by ext k; fin_cases k <;> rfl)]
  refine (norm_multilinear_two_apply_fst_le B (w 0) (w 1)).trans ?_
  have h1 (i : Fin d) : ‖B ![eVec i, w 1]‖ ≤ (∑ j : Fin d, ‖B ![eVec i, eVec j]‖) * ‖w 1‖ := by
    set u : Fin 2 → Euclid d := ![eVec i, w 1]; have hu1 : u 1 = w 1 := rfl
    rw [show B u = (B.toContinuousLinearMap u 1) (w 1) by simp [← hu1]]
    refine ((B.toContinuousLinearMap u 1).le_opNorm (w 1)).trans
      (mul_le_mul_of_nonneg_right ((opNorm_le_sum_single _).trans_eq ?_) (norm_nonneg _))
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun m ↦ ‖B m‖) (by ext k; fin_cases k <;> rfl)
  exact (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ h1 i) (norm_nonneg _)).trans_eq
    (by rw [← Finset.sum_mul]; ring)
/-- Coordinate-summed `C¹` norm of `u : Euclid d → Euclid d` on `X`. -/
def c1VecNormOn (X : Set (Euclid d)) (u : Euclid d → Euclid d) : ℝ :=
  supNormOn X u +
    ∑ i : Fin d, supNormOn X (fun x ↦ fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)))
/-- Unfolding identity for `c1VecNormOn`. -/
theorem c1VecNormOn_def (X : Set (Euclid d)) (u : Euclid d → Euclid d) :
    c1VecNormOn X u = supNormOn X u +
      ∑ i : Fin d, supNormOn X (fun x ↦ fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))) := rfl
/-- Coordinate-summed `C²` norm of `u : Euclid d → Euclid d` on `X`. -/
def c2VecNormOn (X : Set (Euclid d)) (u : Euclid d → Euclid d) : ℝ :=
  c1VecNormOn X u + ∑ i : Fin d, ∑ j : Fin d, supNormOn X (fun x ↦
    iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)])
/-- Unfolding identity for `c2VecNormOn`. -/
theorem c2VecNormOn_def (X : Set (Euclid d)) (u : Euclid d → Euclid d) :
    c2VecNormOn X u = c1VecNormOn X u + ∑ i : Fin d, ∑ j : Fin d, supNormOn X (fun x ↦
      iteratedFDeriv ℝ 2 u x
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]) := rfl
/-- Scalar `C²` norm `‖g‖_{L^∞(X)} + ‖∇g‖_{L^∞(X)} + ‖D(∇g)‖_{L^∞(X)}` on `X`. -/
def c2ScalarNormOn (X : Set (Euclid d)) (g : Euclid d → ℝ) : ℝ :=
  supNormOn X g + supNormOn X (gradient g) + supNormOn X (fderiv ℝ (gradient g))
/-- Unfolding identity for `c2ScalarNormOn`. -/
theorem c2ScalarNormOn_def (X : Set (Euclid d)) (g : Euclid d → ℝ) :
    c2ScalarNormOn X g =
      supNormOn X g + supNormOn X (gradient g) + supNormOn X (fderiv ℝ (gradient g)) := rfl
/-- Nonnegativity of `c1VecNormOn`. -/
theorem c1VecNormOn_nonneg (X : Set (Euclid d)) (u : Euclid d → Euclid d) : 0 ≤ c1VecNormOn X u :=
  add_nonneg (supNormOn_nonneg X u) (Finset.sum_nonneg fun _ _ ↦ supNormOn_nonneg X _)
/-- Monotonicity `c1VecNormOn X u ≤ c2VecNormOn X u`. -/
theorem c1VecNormOn_le_c2VecNormOn (X : Set (Euclid d)) (u : Euclid d → Euclid d) :
    c1VecNormOn X u ≤ c2VecNormOn X u :=
  le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ supNormOn_nonneg X _)
/-- Nonnegativity of `c2VecNormOn`. -/
theorem c2VecNormOn_nonneg (X : Set (Euclid d)) (u : Euclid d → Euclid d) : 0 ≤ c2VecNormOn X u :=
  (c1VecNormOn_nonneg X u).trans (c1VecNormOn_le_c2VecNormOn X u)
/-- Nonnegativity of `c2ScalarNormOn`. -/
theorem c2ScalarNormOn_nonneg (X : Set (Euclid d)) (g : Euclid d → ℝ) : 0 ≤ c2ScalarNormOn X g :=
  add_nonneg (add_nonneg (supNormOn_nonneg X g) (supNormOn_nonneg X _)) (supNormOn_nonneg X _)

private lemma cont_iterated2 {u : Euclid d → Euclid d} (hu : ContDiff ℝ 2 u) (i j : Fin d) :
    Continuous (fun y ↦ iteratedFDeriv ℝ 2 u y ![eVec i, eVec j]) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euclid d) (Euclid d)
    ![eVec i, eVec j]).continuous.comp (hu.continuous_iteratedFDeriv (by norm_num))
private lemma c1VecNormOn_const_smul_le {X : Set (Euclid d)} (hX : IsCompact X) (c : ℝ)
    {u : Euclid d → Euclid d} (hu : ContDiff ℝ 1 u) :
    c1VecNormOn X (fun x ↦ c • u x) ≤ |c| * c1VecNormOn X u := by
  have hd : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hf (i : Fin d) : (fun x ↦ fderiv ℝ (fun y ↦ c • u y) x (eVec i)) =
      fun x ↦ c • fderiv ℝ u x (eVec i) := funext fun x ↦ by
    change (fderiv ℝ (c • u) x) _ = _; rw [fderiv_const_smul (hd x), smul_apply]
  rw [c1VecNormOn, c1VecNormOn, mul_add, Finset.mul_sum]
  refine add_le_add (supNormOn_const_smul_le hX c hu.continuous.continuousOn)
    (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [hf i]
  exact supNormOn_const_smul_le hX c
    (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn)
private lemma c2VecNormOn_const_smul_le {X : Set (Euclid d)} (hX : IsCompact X) (c : ℝ)
    {u : Euclid d → Euclid d} (hu : ContDiff ℝ 2 u) :
    c2VecNormOn X (fun x ↦ c • u x) ≤ |c| * c2VecNormOn X u := by
  have h2 (i j : Fin d) : (fun x ↦ iteratedFDeriv ℝ 2 (fun y ↦ c • u y) x ![eVec i, eVec j]) =
      fun x ↦ c • iteratedFDeriv ℝ 2 u x ![eVec i, eVec j] := funext fun x ↦ by
    rw [iteratedFDeriv_const_smul_apply' (hu.contDiffAt.of_le le_rfl), smul_apply]
  rw [c2VecNormOn, c2VecNormOn, mul_add, Finset.mul_sum]
  refine add_le_add (c1VecNormOn_const_smul_le hX c (hu.of_le (by norm_num)))
    (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [h2 i j]; exact supNormOn_const_smul_le hX c (cont_iterated2 hu i j).continuousOn
/-- Pointwise vector norm bound `‖u x‖ ≤ c1VecNormOn X u` for a `C¹` field on compact `X`. -/
theorem norm_le_c1VecNormOn {X : Set (Euclid d)} (hX : IsCompact X)
    {u : Euclid d → Euclid d} (hu : ContDiff ℝ 1 u) {x : Euclid d} (hx : x ∈ X) :
    ‖u x‖ ≤ c1VecNormOn X u :=
  (norm_le_supNormOn_of_continuousOn hX hu.continuous.continuousOn hx).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ supNormOn_nonneg X _))
/-- Pointwise operator-norm bound `‖fderiv ℝ u x‖ ≤ c1VecNormOn X u` with factor `1`. -/
theorem norm_fderiv_le_c1VecNormOn {X : Set (Euclid d)} (hX : IsCompact X)
    {u : Euclid d → Euclid d} (hu : ContDiff ℝ 1 u) {x : Euclid d} (hx : x ∈ X) :
    ‖fderiv ℝ u x‖ ≤ c1VecNormOn X u :=
  (opNorm_le_sum_single (fderiv ℝ u x)).trans ((Finset.sum_le_sum fun _ _ ↦
    norm_le_supNormOn_of_continuousOn hX
      (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn) hx).trans
    (le_add_of_nonneg_left (supNormOn_nonneg X u)))
/-- Pointwise divergence bound `|divergence u x| ≤ c1VecNormOn X u` with factor `1`. -/
theorem abs_divergence_le_c1VecNormOn {X : Set (Euclid d)} (hX : IsCompact X)
    {u : Euclid d → Euclid d} (hu : ContDiff ℝ 1 u) {x : Euclid d} (hx : x ∈ X) :
    |divergence u x| ≤ c1VecNormOn X u := by
  rw [divergence_eq_sum_single]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
    (le_add_of_nonneg_left (supNormOn_nonneg X u)))
  exact (abs_real_inner_le_norm _ _).trans
    ((by rw [norm_euclid_single_one, one_mul] : _ = ‖fderiv ℝ u x _‖).trans_le
      (norm_le_supNormOn_of_continuousOn hX
        (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn) hx))
/-- Pointwise second-derivative operator-norm bound `‖iteratedFDeriv ℝ 2 u x‖ ≤ c2VecNormOn X u`. -/
theorem norm_iteratedFDeriv_two_le_c2VecNormOn {X : Set (Euclid d)} (hX : IsCompact X)
    {u : Euclid d → Euclid d} (hu : ContDiff ℝ 2 u) {x : Euclid d} (hx : x ∈ X) :
    ‖iteratedFDeriv ℝ 2 u x‖ ≤ c2VecNormOn X u :=
  (opNorm_multilinear_two_le_sum_single (iteratedFDeriv ℝ 2 u x)).trans
    ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      norm_le_supNormOn_of_continuousOn hX (cont_iterated2 hu i j).continuousOn hx).trans
      (le_add_of_nonneg_left (c1VecNormOn_nonneg X u)))
/-- For a `C²` vector field `u`, `divergence u` is `C¹`. -/
theorem contDiff_divergence {u : Euclid d → Euclid d} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (divergence u) := by
  rw [funext (divergence_eq_sum_single u)]
  exact ContDiff.sum fun i _ ↦ contDiff_const.inner ℝ
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
/-- Pointwise bound `‖gradient (divergence u) x‖ ≤ c2VecNormOn X u` on compact `X`. -/
theorem norm_gradient_divergence_le_c2VecNormOn {X : Set (Euclid d)} (hX : IsCompact X)
    {u : Euclid d → Euclid d} (hu : ContDiff ℝ 2 u) {x : Euclid d} (hx : x ∈ X) :
    ‖gradient (divergence u) x‖ ≤ c2VecNormOn X u := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (c2VecNormOn_nonneg X u) fun w ↦ ?_
  have hdu : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have htot := HasFDerivAt.sum (u := Finset.univ)
    (A := fun (i : Fin d) (y : Euclid d) ↦ ⟪eVec i, fderiv ℝ u y (eVec i)⟫_ℝ)
    fun i _ ↦ (InnerProductSpace.toDual ℝ (Euclid d) (eVec i)).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ (Euclid d) (eVec i)).hasFDerivAt.comp x (hdu x).hasFDerivAt)
  have hdiv_eq : divergence u = ∑ i ∈ Finset.univ, fun y ↦ ⟪eVec i, fderiv ℝ u y (eVec i)⟫_ℝ := by
    ext y; simp [divergence_eq_sum_single]
  have hf_sum : fderiv ℝ (divergence u) x w =
      ∑ i : Fin d, ⟪eVec i, fderiv ℝ (fun y ↦ fderiv ℝ u y) x w (eVec i)⟫_ℝ := by
    rw [hdiv_eq, htot.fderiv]; simp [InnerProductSpace.toDual_apply_apply]
  rw [hf_sum, Real.norm_eq_abs]
  have hstep (i : Fin d) : |⟪eVec i, fderiv ℝ (fun y ↦ fderiv ℝ u y) x w (eVec i)⟫_ℝ| ≤
      (∑ j : Fin d, supNormOn X (fun y ↦ iteratedFDeriv ℝ 2 u y ![eVec j, eVec i])) * ‖w‖ := by
    have hm : iteratedFDeriv ℝ 2 u x ![w, eVec i] =
        fderiv ℝ (fun y ↦ fderiv ℝ u y) x w (eVec i) := by
      simpa [Fin.tail] using iteratedFDeriv_two_apply u x ![w, eVec i]
    rw [← hm]
    refine ((abs_real_inner_le_norm _ _).trans_eq
      (by rw [norm_euclid_single_one, one_mul])).trans
      ((norm_multilinear_two_apply_fst_le (iteratedFDeriv ℝ 2 u x) w _).trans ?_)
    exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦
      norm_le_supNormOn_of_continuousOn hX (cont_iterated2 hu j i).continuousOn hx) (norm_nonneg _)
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hstep i)).trans
    ((by rw [← Finset.sum_mul, Finset.sum_comm] : _ =
      (∑ j : Fin d, ∑ i : Fin d, supNormOn X
        (fun y ↦ iteratedFDeriv ℝ 2 u y ![eVec j, eVec i])) * ‖w‖).trans_le
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (c1VecNormOn_nonneg X u))
        (norm_nonneg _)))
/-- Pointwise bounds for `g`, `gradient g`, and `fderiv ℝ (gradient g)` from `c2ScalarNormOn`. -/
theorem c2ScalarNormOn_bounds {X : Set (Euclid d)} (hX : IsCompact X)
    {g : Euclid d → ℝ} (hg : ContDiff ℝ 2 g) {x : Euclid d} (hx : x ∈ X) :
    |g x| ≤ c2ScalarNormOn X g ∧ ‖gradient g x‖ ≤ c2ScalarNormOn X g ∧
      ‖fderiv ℝ (gradient g) x‖ ≤ c2ScalarNormOn X g := by
  have hgrad_c1 : ContDiff ℝ 1 (gradient g) :=
    (InnerProductSpace.toDual ℝ (Euclid d)).symm.contDiff.comp
      (hg.fderiv_right (m := 1) (by norm_num))
  have h1 : |g x| ≤ supNormOn X g := by
    simpa only [Real.norm_eq_abs] using
      norm_le_supNormOn_of_continuousOn hX hg.continuous.continuousOn hx
  have h2 := norm_le_supNormOn_of_continuousOn hX hgrad_c1.continuous.continuousOn hx
  have h3 := norm_le_supNormOn_of_continuousOn hX
    (hgrad_c1.continuous_fderiv one_ne_zero).continuousOn hx
  refine ⟨?_, ?_, ?_⟩ <;> simp only [c2ScalarNormOn]
  · linarith [supNormOn_nonneg X (gradient g), supNormOn_nonneg X (fderiv ℝ (gradient g))]
  · linarith [supNormOn_nonneg X g, supNormOn_nonneg X (fderiv ℝ (gradient g))]
  · linarith [supNormOn_nonneg X g, supNormOn_nonneg X (gradient g)]

end SpatialNorms

/-! ### 3. Entropic OT shared-cost tilt relation and one-shot support mismatch -/

/-- **Shared-cost log-FOC cancellation**: subtracting the log-form first-order optimality
conditions of two EOT problems with the same unknown ground cost `c` (`ε > 0`) eliminates `c`. -/
theorem eot_foc_log_ratio {X Y : Type*} {c : X × Y → ℝ} {ε C_ref C_star : ℝ} (hε : 0 < ε)
    {π_ref π_star : X × Y → ℝ} {f_ref f_star : X → ℝ} {g_ref g_star : Y → ℝ}
    (h_ref_pos : ∀ z, 0 < π_ref z) (h_star_pos : ∀ z, 0 < π_star z)
    (hfoc_ref : ∀ z, Real.log (π_ref z) + (c z - f_ref z.1 - g_ref z.2) / ε = C_ref)
    (hfoc_star : ∀ z, Real.log (π_star z) + (c z - f_star z.1 - g_star z.2) / ε = C_star)
    (z : X × Y) :
    Real.log (π_star z / π_ref z) =
      (f_star z.1 - f_ref z.1) / ε + (g_star z.2 - g_ref z.2) / ε + (C_star - C_ref) := by
  have hε0 : ε ≠ 0 := hε.ne'
  rw [Real.log_div (h_star_pos z).ne' (h_ref_pos z).ne', show Real.log (π_star z) -
    Real.log (π_ref z) = C_star - C_ref - ((c z - f_star z.1 - g_star z.2) / ε -
      (c z - f_ref z.1 - g_ref z.2) / ε) by linarith [hfoc_ref z, hfoc_star z]]
  field_simp; ring
/-- **Multiplicative shared-cost tilt relation** under the same unknown ground cost `c`. -/
theorem eot_foc_tilt_relation {X Y : Type*} {c : X × Y → ℝ} {ε C_ref C_star : ℝ} (hε : 0 < ε)
    {π_ref π_star : X × Y → ℝ} {f_ref f_star : X → ℝ} {g_ref g_star : Y → ℝ}
    (h_ref_pos : ∀ z, 0 < π_ref z) (h_star_pos : ∀ z, 0 < π_star z)
    (hfoc_ref : ∀ z, Real.log (π_ref z) + (c z - f_ref z.1 - g_ref z.2) / ε = C_ref)
    (hfoc_star : ∀ z, Real.log (π_star z) + (c z - f_star z.1 - g_star z.2) / ε = C_star)
    (z : X × Y) :
    π_star z = Real.exp (C_star - C_ref) *
      (π_ref z * Real.exp ((f_star z.1 - f_ref z.1) / ε + (g_star z.2 - g_ref z.2) / ε)) := by
  have hlog := eot_foc_log_ratio hε h_ref_pos h_star_pos hfoc_ref hfoc_star z
  have hdiv : π_star z / π_ref z = Real.exp ((f_star z.1 - f_ref z.1) / ε +
      (g_star z.2 - g_ref z.2) / ε + (C_star - C_ref)) := by
    rw [← hlog, Real.exp_log (div_pos (h_star_pos z) (h_ref_pos z))]
  rw [(div_eq_iff (h_ref_pos z).ne').mp hdiv, Real.exp_add]; ring
/-- **Static Schrödinger optimality and uniqueness of additive tilts**. -/
theorem isCoupling_tilt_minimizes_klDiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π_ref π_star : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure π_ref]
    {φ : X → ℝ} {ψ : Y → ℝ} (hπ : TauCeti.IsCoupling π_star μ ν)
    (hπ_tilt : π_star = π_ref.withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2)))
    (hφ : Measurable φ) (hψ : Measurable ψ) (hφi : Integrable φ μ) (hψi : Integrable ψ ν) :
    klDiv π_star π_ref = TauCeti.schroedingerValue π_ref μ ν ∧
      ∀ γ : Measure (X × Y), TauCeti.IsCoupling γ μ ν →
        klDiv γ π_ref = TauCeti.schroedingerValue π_ref μ ν → γ = π_star := by
  have hmin := hπ.klDiv_eq_schroedingerValue_of_eq_withDensity hπ_tilt hφ hψ hφi hψi
  have hfin : TauCeti.schroedingerValue π_ref μ ν ≠ ⊤ := by
    rw [TauCeti.schroedingerValue_eq_ofReal_of_eq_withDensity hπ hπ_tilt hφ hψ hφi hψi]
    exact ENNReal.ofReal_ne_top
  exact ⟨hmin, fun γ hγ hγval ↦ hγ.eq_of_klDiv_eq_schroedingerValue hπ hγval hmin hfin⟩
/-- **Shared-cost entropic OT and dual optimality of additive tilts**: tilting a Gibbs reference
`π_ref` by `exp (φ x + ψ y)` without evaluating the unknown cost `c` yields a coupling `π_star`
that minimizes `TauCeti.entropicTransportCost c ε μ ν` and closes strong entropic duality. -/
theorem shared_cost_tilt_minimizes_entropicTransportCost {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {mX : Measure X} {mY : Measure Y}
    [SFinite mY] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    {π_ref π_star : Measure (X × Y)} {c : X × Y → ℝ≥0∞} {ε : ℝ≥0}
    {f' φ ρμ : X → ℝ} {g' ψ ρν : Y → ℝ}
    (hc : Measurable c) (hc_fin : ∀ z, c z ≠ ⊤) (hε : ε ≠ 0)
    (hf' : Measurable f') (hg' : Measurable g') (hφ : Measurable φ) (hψ : Measurable ψ)
    (hρμ : Measurable ρμ) (hρν : Measurable ρν)
    (hρμ_pos : ∀ x, 0 < ρμ x) (hρν_pos : ∀ y, 0 < ρν y)
    (hμ_eq : μ = mX.withDensity fun x ↦ ENNReal.ofReal (ρμ x))
    (hν_eq : ν = mY.withDensity fun y ↦ ENNReal.ofReal (ρν y))
    (hπ_ref : π_ref = (mX.prod mY).withDensity fun z ↦
      ENNReal.ofReal (Real.exp ((f' z.1 + g' z.2 - (c z).toReal) / ε)))
    (hπ_tilt : π_star = π_ref.withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2)))
    (hπ : TauCeti.IsCoupling π_star μ ν)
    (hf_int : Integrable (fun x ↦ f' x + (ε : ℝ) * φ x - (ε : ℝ) * Real.log (ρμ x)) μ)
    (hg_int : Integrable (fun y ↦ g' y + (ε : ℝ) * ψ y - (ε : ℝ) * Real.log (ρν y)) ν)
    (hG_int : Integrable (TauCeti.entropicGibbsFactor c ε
      (fun x ↦ f' x + (ε : ℝ) * φ x - (ε : ℝ) * Real.log (ρμ x))
      (fun y ↦ g' y + (ε : ℝ) * ψ y - (ε : ℝ) * Real.log (ρν y))) (μ.prod ν)) :
    ∫⁻ z, c z ∂π_star + ε * klDiv π_star (μ.prod ν) =
        TauCeti.entropicTransportCost c ε μ ν ∧
      TauCeti.entropicTransportCost c ε μ ν = ENNReal.ofReal (TauCeti.entropicDualValue c ε μ ν
        (fun x ↦ f' x + (ε : ℝ) * φ x - (ε : ℝ) * Real.log (ρμ x))
        (fun y ↦ g' y + (ε : ℝ) * ψ y - (ε : ℝ) * Real.log (ρν y))) := by
  set f_star : X → ℝ := fun x ↦ f' x + (ε : ℝ) * φ x - (ε : ℝ) * Real.log (ρμ x)
  set g_star : Y → ℝ := fun y ↦ g' y + (ε : ℝ) * ψ y - (ε : ℝ) * Real.log (ρν y)
  have hε0 : (ε : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hε
  have hprod_eq : μ.prod ν = (mX.prod mY).withDensity fun z ↦
      ENNReal.ofReal (ρμ z.1) * ENNReal.ofReal (ρν z.2) := by
    rw [hμ_eq, hν_eq, prod_withDensity (by fun_prop) (by fun_prop)]
  have hπ_gibbs : π_star = (μ.prod ν).withDensity fun z ↦
      ENNReal.ofReal (Real.exp ((f_star z.1 + g_star z.2 - (c z).toReal) / ε)) := by
    rw [hπ_tilt, hπ_ref, hprod_eq, ← withDensity_mul (mX.prod mY) (by fun_prop) (by fun_prop),
      ← withDensity_mul (mX.prod mY) (by fun_prop) (by fun_prop)]
    congr 1; funext z
    simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hρμ_pos z.1).le,
      ← ENNReal.ofReal_mul (mul_nonneg (hρμ_pos z.1).le (hρν_pos z.2).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; conv_rhs => rw [← Real.exp_log (hρμ_pos z.1), ← Real.exp_log (hρν_pos z.2)]
    simp only [← Real.exp_add]; congr 1; simp only [f_star, g_star]; field_simp; ring
  have hopt := hπ.lintegral_add_mul_klDiv_eq_entropicTransportCost_of_eq_withDensity
    hc.aemeasurable (ae_of_all _ hc_fin) hε hπ_gibbs hf_int hg_int
  have hval := TauCeti.entropicTransportCost_eq_ofReal_of_eq_withDensity
    hπ hc.aemeasurable (ae_of_all _ hc_fin) hε hπ_gibbs hf_int hg_int
  have hπ_factor : π_star = (μ.prod ν).withDensity fun z ↦
      ENNReal.ofReal (TauCeti.entropicGibbsFactor c ε f_star g_star z) := by
    rw [TauCeti.entropicGibbsFactor_eq_exp_of_forall_ne_top hc_fin]; exact hπ_gibbs
  rw [← hπ.entropicDualValue_eq_of_eq_withDensity hπ_factor hG_int] at hval
  exact ⟨hopt, hval⟩
/-- **Support mismatch implies infinite relative entropy** against `π_ref` and every tilt. -/
theorem klDiv_eq_top_of_not_ac_tilt {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π_ref π_star : Measure (X × Y)} (hnot : ¬ π_star ≪ π_ref) (w : X × Y → ℝ≥0∞) :
    klDiv π_star π_ref = ⊤ ∧ klDiv π_star (π_ref.withDensity w) = ⊤ :=
  ⟨klDiv_of_not_ac hnot,
    klDiv_of_not_ac fun hac ↦ hnot (hac.trans (withDensity_absolutelyContinuous π_ref w))⟩
/-- **Support mismatch forces strictly positive total variation error** for every finite tilt. -/
theorem paperTVDist_pos_of_not_ac_tilt {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π_ref π_star : Measure (X × Y)} [IsFiniteMeasure π_star] (hnot : ¬ π_star ≪ π_ref)
    (w : X × Y → ℝ≥0∞) [IsFiniteMeasure (π_ref.withDensity w)] :
    0 < paperTVDist π_star (π_ref.withDensity w) :=
  lt_of_le_of_ne (paperTVDist_nonneg _ _) fun heq ↦
    hnot ((paperTVDist_eq_zero_iff.mp heq.symm) ▸ withDensity_absolutelyContinuous π_ref w)
/-- **Singular support mismatch forces maximal TV error `1`** for every probability tilt. -/
theorem paperTVDist_eq_one_of_mutuallySingular_tilt {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {π_ref π_star : Measure (X × Y)} [IsProbabilityMeasure π_star]
    (hsing : π_star ⟂ₘ π_ref) (w : X × Y → ℝ≥0∞) [IsProbabilityMeasure (π_ref.withDensity w)] :
    paperTVDist π_star (π_ref.withDensity w) = 1 :=
  paperTVDist_eq_one_of_mutuallySingular
    (hsing.mono_ac Measure.AbsolutelyContinuous.rfl (withDensity_absolutelyContinuous π_ref w))
/-- **Concrete disjoint-ball support-mismatch obstruction on `Euclid d` (`0 < d`)**. -/
theorem exists_disjoint_balls_no_tilted_coupling {d : ℕ} (hd : 0 < d) :
    ∃ (μ_ref μ_tgt : Measure (Euclid d)) (π_ref π_star : Measure (Euclid d × Euclid d)),
      IsProbabilityMeasure μ_ref ∧ IsProbabilityMeasure μ_tgt ∧
      IsProbabilityMeasure π_ref ∧ IsProbabilityMeasure π_star ∧
      TauCeti.IsCoupling π_ref μ_ref μ_ref ∧ TauCeti.IsCoupling π_star μ_tgt μ_tgt ∧
      klDiv π_star π_ref = ⊤ ∧
      (∀ w : Euclid d × Euclid d → ℝ≥0∞, ¬ TauCeti.IsCoupling (π_ref.withDensity w) μ_tgt μ_tgt) ∧
      (∀ w : Euclid d × Euclid d → ℝ≥0∞, IsProbabilityMeasure (π_ref.withDensity w) →
        paperTVDist π_star (π_ref.withDensity w) = 1) := by
  set c₁ : Euclid d := (3 : ℝ) • eVec ⟨0, hd⟩
  set B₀ : Set (Euclid d) := Metric.ball 0 1; set B₁ : Set (Euclid d) := Metric.ball c₁ 1
  have hB₁m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hdisj : Disjoint B₀ B₁ := Set.disjoint_left.mpr fun x hx₀ hx₁ ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx₀
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hx₁
    have hc₁ : ‖c₁‖ = 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_euclid_single_one, mul_one]
    linarith [show ‖c₁‖ ≤ ‖c₁ - x‖ + ‖x‖ by simpa [sub_add_cancel] using norm_add_le (c₁ - x) x]
  have hv₀ : 0 < volume B₀ := Metric.measure_ball_pos volume (0 : Euclid d) zero_lt_one
  have hv₁ : 0 < volume B₁ := Metric.measure_ball_pos volume c₁ zero_lt_one
  set μ₀ : Measure (Euclid d) := (volume B₀)⁻¹ • volume.restrict B₀
  set μ₁ : Measure (Euclid d) := (volume B₁)⁻¹ • volume.restrict B₁
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    ⟨by simp [μ₀, ENNReal.inv_mul_cancel hv₀.ne' measure_ball_lt_top.ne]⟩
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    ⟨by simp [μ₁, ENNReal.inv_mul_cancel hv₁.ne' measure_ball_lt_top.ne]⟩
  set π_ref := μ₀.prod μ₀; set π_star := μ₁.prod μ₁
  have hμ₁_B₁ : μ₁ B₁ = 1 := by simp [μ₁, ENNReal.inv_mul_cancel hv₁.ne' measure_ball_lt_top.ne]
  have hπ_ref_cyl : π_ref (B₁ ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod]
    have h0 : μ₀ B₁ = 0 := by
      change ((volume B₀)⁻¹ • volume.restrict B₀) B₁ = 0
      rw [smul_apply, Measure.restrict_apply hB₁m, hdisj.symm.inter_eq, measure_empty, smul_zero]
    rw [h0, zero_mul]
  have hπ_star_compl : π_star (B₁ ×ˢ Set.univ)ᶜ = 0 :=
    prob_compl_eq_zero_iff (hB₁m.prod MeasurableSet.univ) |>.mpr
      (by rw [Measure.prod_prod, hμ₁_B₁, measure_univ, mul_one])
  have hsing : π_star ⟂ₘ π_ref :=
    ⟨(B₁ ×ˢ Set.univ)ᶜ, (hB₁m.prod MeasurableSet.univ).compl, hπ_star_compl,
      by simpa only [compl_compl] using hπ_ref_cyl⟩
  have hnot_ac : ¬ π_star ≪ π_ref := fun hac ↦ by
    have h0 := hac hπ_ref_cyl
    rw [Measure.prod_prod, hμ₁_B₁, measure_univ, mul_one] at h0; exact one_ne_zero h0
  refine ⟨μ₀, μ₁, π_ref, π_star, hprob₀, hprob₁, inferInstance, inferInstance,
    TauCeti.isCoupling_prod μ₀ μ₀, TauCeti.isCoupling_prod μ₁ μ₁,
    (klDiv_eq_top_of_not_ac_tilt hnot_ac (fun _ ↦ 1)).1, fun w hC ↦ ?_,
    fun w hw ↦ by have := hw; exact paperTVDist_eq_one_of_mutuallySingular_tilt hsing w⟩
  have h1 : (π_ref.withDensity w) (B₁ ×ˢ Set.univ) = 1 := by
    rw [hC.measure_prod_univ hB₁m, hμ₁_B₁]
  exact one_ne_zero (h1.symm.trans (withDensity_absolutelyContinuous π_ref w hπ_ref_cyl))

/-! ### 4. Standing regularity structures and probability-coupling verification -/

/-- Compact convex state space `X ⊂ ℝ^d` with nonempty interior. -/
structure CompactStateSpace (d : ℕ) where
  /-- Underlying subset `X ⊂ Euclid d`. -/
  carrier : Set (Euclid d)
  /-- Compactness of `carrier`. -/
  isCompact : IsCompact carrier
  /-- Convexity of `carrier`. -/
  convex : Convex ℝ carrier
  /-- Nonempty interior ensuring positive finite Lebesgue measure. -/
  interior_nonempty : (interior carrier).Nonempty

namespace CompactStateSpace
variable {d : ℕ} (Ω : CompactStateSpace d)

/-- `Ω.carrier` is nonempty. -/
theorem nonempty : Ω.carrier.Nonempty := Ω.interior_nonempty.mono interior_subset
/-- `Ω.carrier` is Borel measurable. -/
theorem measurableSet : MeasurableSet Ω.carrier := Ω.isCompact.isClosed.measurableSet
/-- Lebesgue measure restricted to `Ω.carrier`. -/
def vol : Measure (Euclid d) := volume.restrict Ω.carrier
/-- Unfolding identity for `CompactStateSpace.vol`. -/
theorem vol_def : Ω.vol = volume.restrict Ω.carrier := rfl
/-- Strictly positive Lebesgue volume of `Ω.carrier`. -/
theorem volume_pos : 0 < volume Ω.carrier :=
  (IsOpen.measure_pos volume isOpen_interior Ω.interior_nonempty).trans_le
    (measure_mono interior_subset)
/-- Finite Lebesgue volume of `Ω.carrier`. -/
theorem volume_lt_top : volume Ω.carrier < ⊤ := Ω.isCompact.measure_lt_top
/-- Restricted Lebesgue measure `Ω.vol` is finite. -/
instance instIsFiniteMeasureVol : IsFiniteMeasure Ω.vol :=
  ⟨by rw [vol, Measure.restrict_apply_univ]; exact Ω.volume_lt_top⟩
/-- Strictly positive real total mass of `Ω.vol`. -/
theorem vol_univ_pos : 0 < Ω.vol.real Set.univ := by
  rw [Measure.real, vol, Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos Ω.volume_pos.ne' Ω.volume_lt_top.ne
/-- Metric diameter `D = diam(Ω.carrier)`. -/
def diam : ℝ := Metric.diam Ω.carrier
/-- Pairwise distance bound inside `Ω.carrier`. -/
theorem dist_le_diam {x y : Euclid d} (hx : x ∈ Ω.carrier) (hy : y ∈ Ω.carrier) :
    dist x y ≤ Ω.diam := Metric.dist_le_diam_of_mem Ω.isCompact.isBounded hx hy
/-- By convexity, the boundary `frontier Ω.carrier` has Lebesgue measure zero. -/
theorem frontier_volume_zero : volume (frontier Ω.carrier) = 0 :=
  Ω.convex.addHaar_frontier volume

end CompactStateSpace

/-- Initial reference coupling and marginal density regularity on `Ω : CompactStateSpace d`. -/
structure ReferenceCoupling {d : ℕ} (Ω : CompactStateSpace d) where
  /-- Joint Lebesgue density of the initial reference coupling `π'` on `Ω.carrier ×ˢ Ω.carrier`. -/
  π0Density : Euclid d × Euclid d → ℝ
  /-- Initial source Lebesgue density `μ₀` on `Ω.carrier`. -/
  μ0Density : Euclid d → ℝ
  /-- Initial target Lebesgue density `ν₀` on `Ω.carrier`. -/
  ν0Density : Euclid d → ℝ
  /-- Combined `L^∞ + Lip` bound constant for `log π'`. -/
  C_OT : ℝ
  /-- Nonnegativity of `C_OT`. -/
  hC_OT_nonneg : 0 ≤ C_OT
  /-- `C²` bound constant for `log μ₀` and `log ν₀`. -/
  C_μν : ℝ
  /-- Nonnegativity of `C_μν`. -/
  hC_μν_nonneg : 0 ≤ C_μν
  /-- Strict positivity of `π0Density` on `Ω.carrier ×ˢ Ω.carrier`. -/
  π0_pos : ∀ x ∈ Ω.carrier, ∀ y ∈ Ω.carrier, 0 < π0Density (x, y)
  /-- Joint Borel measurability of `π0Density`. -/
  π0_measurable : Measurable π0Density
  /-- Combined `L^∞` and Lipschitz bound `‖log π'‖_{L^∞(X×X)} + Lip_{X×X}(log π') ≤ C_OT`. -/
  log_π0_bound_lip : ∃ L : ℝ, 0 ≤ L ∧
    (∀ z ∈ Ω.carrier ×ˢ Ω.carrier, |Real.log (π0Density z)| ≤ C_OT - L) ∧
    ∀ z₁ ∈ Ω.carrier ×ˢ Ω.carrier, ∀ z₂ ∈ Ω.carrier ×ˢ Ω.carrier,
      |Real.log (π0Density z₁) - Real.log (π0Density z₂)| ≤ L * dist z₁ z₂
  /-- First marginal density identity on `Ω.carrier`. -/
  marginal_fst : ∀ x ∈ Ω.carrier, ∫ y in Ω.carrier, π0Density (x, y) = μ0Density x
  /-- Second marginal density identity on `Ω.carrier`. -/
  marginal_snd : ∀ y ∈ Ω.carrier, ∫ x in Ω.carrier, π0Density (x, y) = ν0Density y
  /-- Unit total mass of `μ0Density` on `Ω.carrier`. -/
  μ0_mass_one : ∫ x in Ω.carrier, μ0Density x = 1
  /-- Strict positivity of `μ0Density` on `Ω.carrier`. -/
  μ0_pos : ∀ x ∈ Ω.carrier, 0 < μ0Density x
  /-- Strict positivity of `ν0Density` on `Ω.carrier`. -/
  ν0_pos : ∀ y ∈ Ω.carrier, 0 < ν0Density y
  /-- Global `C²` regularity of `log μ0Density`. -/
  log_μ0_contDiff : ContDiff ℝ 2 (fun x ↦ Real.log (μ0Density x))
  /-- Global `C²` regularity of `log ν0Density`. -/
  log_ν0_contDiff : ContDiff ℝ 2 (fun y ↦ Real.log (ν0Density y))
  /-- Uniform `C²` norm bound on `log μ0Density` over `Ω.carrier`. -/
  log_μ0_c2_le : c2ScalarNormOn Ω.carrier (fun x ↦ Real.log (μ0Density x)) ≤ C_μν
  /-- Uniform `C²` norm bound on `log ν0Density` over `Ω.carrier`. -/
  log_ν0_c2_le : c2ScalarNormOn Ω.carrier (fun y ↦ Real.log (ν0Density y)) ≤ C_μν

namespace ReferenceCoupling
variable {d : ℕ} {Ω : CompactStateSpace d} (ref : ReferenceCoupling Ω)

/-- Pointwise bound `|log π'(z)| ≤ C_OT` on `Ω.carrier ×ˢ Ω.carrier`. -/
theorem abs_log_π0_le {z : Euclid d × Euclid d} (hz : z ∈ Ω.carrier ×ˢ Ω.carrier) :
    |Real.log (ref.π0Density z)| ≤ ref.C_OT := by
  obtain ⟨L, hL0, hsup, -⟩ := ref.log_π0_bound_lip; linarith [hsup z hz]
/-- Pointwise Lipschitz bound `|log π'(z₁) - log π'(z₂)| ≤ C_OT * dist z₁ z₂`. -/
theorem abs_log_π0_sub_le {z₁ z₂ : Euclid d × Euclid d}
    (hz₁ : z₁ ∈ Ω.carrier ×ˢ Ω.carrier) (hz₂ : z₂ ∈ Ω.carrier ×ˢ Ω.carrier) :
    |Real.log (ref.π0Density z₁) - Real.log (ref.π0Density z₂)| ≤ ref.C_OT * dist z₁ z₂ := by
  obtain ⟨L, -, hsup, hlip⟩ := ref.log_π0_bound_lip
  have hLC : L ≤ ref.C_OT := by linarith [hsup z₁ hz₁, abs_nonneg (Real.log (ref.π0Density z₁))]
  exact (hlip z₁ hz₁ z₂ hz₂).trans (mul_le_mul_of_nonneg_right hLC dist_nonneg)
/-- Norm-form `L^∞ + Lip` inequality `supNormOn + lipConstOn ≤ C_OT` for `log π'`. -/
theorem supNormOn_log_π0_add_lipConstOn_le :
    supNormOn (Ω.carrier ×ˢ Ω.carrier) (fun z ↦ Real.log (ref.π0Density z)) +
      lipConstOn (Ω.carrier ×ˢ Ω.carrier) (fun z ↦ Real.log (ref.π0Density z)) ≤ ref.C_OT := by
  obtain ⟨L, hL0, hsup, hlip⟩ := ref.log_π0_bound_lip; obtain ⟨x₀, hx₀⟩ := Ω.nonempty
  have h1 := supNormOn_le_of_forall_le (X := Ω.carrier ×ˢ Ω.carrier)
    (f := fun z ↦ Real.log (ref.π0Density z)) ((abs_nonneg _).trans (hsup (x₀, x₀) ⟨hx₀, hx₀⟩))
    fun z hz ↦ by simpa [Real.norm_eq_abs] using hsup z hz
  have h2 := (bddAbove_and_lipConstOn_le (X := Ω.carrier ×ˢ Ω.carrier)
    (f := fun z ↦ Real.log (ref.π0Density z)) hL0 fun z₁ hz₁ z₂ hz₂ ↦ by
      simpa [Real.dist_eq] using hlip z₁ hz₁ z₂ hz₂).2
  linarith
/-- Two-sided exponential density bounds `exp (-C_OT) ≤ π'(x, y) ≤ exp C_OT` on `Ω.carrier`. -/
theorem exp_neg_le_π0_and_le_exp {x y : Euclid d} (hx : x ∈ Ω.carrier) (hy : y ∈ Ω.carrier) :
    Real.exp (-ref.C_OT) ≤ ref.π0Density (x, y) ∧ ref.π0Density (x, y) ≤ Real.exp ref.C_OT := by
  have habs := abs_le.mp (ref.abs_log_π0_le (z := (x, y)) ⟨hx, hy⟩)
  rw [← Real.exp_log (ref.π0_pos x hx y hy)]
  exact ⟨Real.exp_le_exp.mpr habs.1, Real.exp_le_exp.mpr habs.2⟩
/-- Continuity of `π0Density` on `Ω.carrier ×ˢ Ω.carrier`. -/
theorem continuousOn_π0 : ContinuousOn ref.π0Density (Ω.carrier ×ˢ Ω.carrier) := by
  have hlip : LipschitzOnWith (Real.toNNReal ref.C_OT) (fun z ↦ Real.log (ref.π0Density z))
      (Ω.carrier ×ˢ Ω.carrier) :=
    LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by
      simpa [Real.dist_eq, Real.coe_toNNReal _ ref.hC_OT_nonneg] using
        ref.abs_log_π0_sub_le hz₁ hz₂
  exact (Real.continuous_exp.comp_continuousOn hlip.continuousOn).congr fun z hz ↦
    (Real.exp_log (ref.π0_pos z.1 hz.1 z.2 hz.2)).symm
/-- Integrability of `π0Density` against `Ω.vol.prod Ω.vol`. -/
theorem integrable_π0 : Integrable ref.π0Density (Ω.vol.prod Ω.vol) := by
  refine Integrable.of_bound ref.π0_measurable.aestronglyMeasurable (Real.exp ref.C_OT) ?_
  rw [CompactStateSpace.vol, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (Ω.measurableSet.prod Ω.measurableSet)] with z hz
  rw [Real.norm_eq_abs, abs_of_pos (ref.π0_pos z.1 hz.1 z.2 hz.2)]
  exact (ref.exp_neg_le_π0_and_le_exp hz.1 hz.2).2
/-- Unit total mass of `ν0Density` on `Ω.carrier`, derived via Fubini's theorem. -/
theorem ν0_mass_one : ∫ y in Ω.carrier, ref.ν0Density y = 1 := by
  have hfub : ∫ y in Ω.carrier, ∫ x in Ω.carrier, ref.π0Density (x, y) =
      ∫ x in Ω.carrier, ∫ y in Ω.carrier, ref.π0Density (x, y) :=
    (integral_prod_symm ref.π0Density ref.integrable_π0).symm.trans
      (integral_prod ref.π0Density ref.integrable_π0)
  calc ∫ y in Ω.carrier, ref.ν0Density y
    _ = ∫ y in Ω.carrier, ∫ x in Ω.carrier, ref.π0Density (x, y) :=
        setIntegral_congr_fun Ω.measurableSet fun y hy ↦ (ref.marginal_snd y hy).symm
    _ = ∫ x in Ω.carrier, ∫ y in Ω.carrier, ref.π0Density (x, y) := hfub
    _ = ∫ x in Ω.carrier, ref.μ0Density x :=
        setIntegral_congr_fun Ω.measurableSet fun x hx ↦ ref.marginal_fst x hx
    _ = 1 := ref.μ0_mass_one
/-- Initial reference coupling measure `π'` on `Euclid d × Euclid d`. -/
def π0Measure : Measure (Euclid d × Euclid d) :=
  (Ω.vol.prod Ω.vol).withDensity fun z ↦ ENNReal.ofReal (ref.π0Density z)

/-- Initial source measure `μ₀` on `Euclid d`. -/
def μ0Measure : Measure (Euclid d) := Ω.vol.withDensity fun x ↦ ENNReal.ofReal (ref.μ0Density x)

/-- Initial target measure `ν₀` on `Euclid d`. -/
def ν0Measure : Measure (Euclid d) := Ω.vol.withDensity fun y ↦ ENNReal.ofReal (ref.ν0Density y)

private lemma isProb_withDensity_of_mass_one {ρ : Euclid d → ℝ}
    (hpos : ∀ x ∈ Ω.carrier, 0 < ρ x) (hlog : Continuous (fun x ↦ Real.log (ρ x)))
    (hmass : ∫ x in Ω.carrier, ρ x = 1) :
    IsProbabilityMeasure (Ω.vol.withDensity fun x ↦ ENNReal.ofReal (ρ x)) := ⟨by
  have hae : ρ =ᵐ[Ω.vol] fun x ↦ Real.exp (Real.log (ρ x)) := by
    filter_upwards [ae_restrict_mem Ω.measurableSet] with x hx using (Real.exp_log (hpos x hx)).symm
  have hint : Integrable ρ Ω.vol :=
    ((Real.continuous_exp.comp hlog).continuousOn.integrableOn_compact Ω.isCompact).congr hae.symm
  have hnn : 0 ≤ᵐ[Ω.vol] ρ := by
    filter_upwards [ae_restrict_mem Ω.measurableSet] with x hx using (hpos x hx).le
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  simp [CompactStateSpace.vol, hmass]⟩

/-- `ref.μ0Measure` is a probability measure on `Euclid d`. -/
instance instIsProbabilityMeasureμ0 : IsProbabilityMeasure ref.μ0Measure :=
  isProb_withDensity_of_mass_one ref.μ0_pos ref.log_μ0_contDiff.continuous ref.μ0_mass_one

/-- `ref.ν0Measure` is a probability measure on `Euclid d`. -/
instance instIsProbabilityMeasureν0 : IsProbabilityMeasure ref.ν0Measure :=
  isProb_withDensity_of_mass_one ref.ν0_pos ref.log_ν0_contDiff.continuous ref.ν0_mass_one

private lemma lintegral_slice_eq_ofReal_integral {g : Euclid d → ℝ}
    (hg : Measurable g) (hpos : ∀ z ∈ Ω.carrier, 0 < g z) {B : ℝ}
    (hB : ∀ z ∈ Ω.carrier, g z ≤ B) :
    ∫⁻ z, ENNReal.ofReal (g z) ∂Ω.vol = ENNReal.ofReal (∫ z in Ω.carrier, g z) := by
  have hint : Integrable g Ω.vol := by
    refine Integrable.of_bound hg.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem Ω.measurableSet] with z hz
    rw [Real.norm_eq_abs, abs_of_pos (hpos z hz)]; exact hB z hz
  have hnn : 0 ≤ᵐ[Ω.vol] g := by
    filter_upwards [ae_restrict_mem Ω.measurableSet] with z hz using (hpos z hz).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]; rfl

/-- `ref.π0Measure` is a coupling (`TauCeti.IsCoupling`) of `ref.μ0Measure` and
`ref.ν0Measure`. -/
theorem isCoupling_π0 : TauCeti.IsCoupling ref.π0Measure ref.μ0Measure ref.ν0Measure := by
  have hf_meas := ref.π0_measurable.ennreal_ofReal
  refine TauCeti.isCoupling_of_measure_prod_univ_of_measure_univ_prod
    (fun s hs ↦ ?_) (fun t ht ↦ ?_)
  · rw [π0Measure, μ0Measure, withDensity_apply _ (hs.prod MeasurableSet.univ),
      withDensity_apply _ hs, setLIntegral_prod _ hf_meas.aemeasurable.restrict]
    simp_rw [Measure.restrict_univ]; refine setLIntegral_congr_fun_ae hs ?_
    filter_upwards [ae_restrict_mem Ω.measurableSet] with x hx _
    have hm : Measurable fun y ↦ ref.π0Density (x, y) :=
      ref.π0_measurable.comp (Measurable.prodMk measurable_const measurable_id)
    rw [lintegral_slice_eq_ofReal_integral hm (ref.π0_pos x hx)
      (fun y hy ↦ (ref.exp_neg_le_π0_and_le_exp hx hy).2), ref.marginal_fst x hx]
  · rw [π0Measure, ν0Measure, withDensity_apply _ (MeasurableSet.univ.prod ht),
      withDensity_apply _ ht, setLIntegral_prod_symm _ hf_meas.aemeasurable.restrict]
    simp_rw [Measure.restrict_univ]; refine setLIntegral_congr_fun_ae ht ?_
    filter_upwards [ae_restrict_mem Ω.measurableSet] with y hy _
    have hm : Measurable fun x ↦ ref.π0Density (x, y) :=
      ref.π0_measurable.comp (Measurable.prodMk measurable_id measurable_const)
    rw [lintegral_slice_eq_ofReal_integral hm (fun x hx ↦ ref.π0_pos x hx y hy)
      (fun x hx ↦ (ref.exp_neg_le_π0_and_le_exp hx hy).2), ref.marginal_snd y hy]

/-- `ref.π0Measure` is a probability measure on `Euclid d × Euclid d`. -/
instance instIsProbabilityMeasureπ0 : IsProbabilityMeasure ref.π0Measure :=
  ref.isCoupling_π0.isProbabilityMeasure

/-- `ref.π0Measure` assigns zero mass outside `Ω.carrier ×ˢ Ω.carrier`. -/
theorem π0Measure_compl_eq_zero : ref.π0Measure (Ω.carrier ×ˢ Ω.carrier)ᶜ = 0 := by
  rw [π0Measure, CompactStateSpace.vol, Measure.prod_restrict,
    withDensity_apply _ (Ω.measurableSet.prod Ω.measurableSet).compl,
    Measure.restrict_restrict (Ω.measurableSet.prod Ω.measurableSet).compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

end ReferenceCoupling

/-- Regularity and domain-invariance hypotheses on the marginal velocity fields `(u_t, v_t)` on
`Ω : CompactStateSpace d`. -/
structure MarginalVelocityFields {d : ℕ} (Ω : CompactStateSpace d) where
  /-- Source marginal velocity field `u : ℝ → Euclid d → Euclid d`. -/
  u : ℝ → Euclid d → Euclid d
  /-- Target marginal velocity field `v : ℝ → Euclid d → Euclid d`. -/
  v : ℝ → Euclid d → Euclid d
  /-- Uniform `C²(Ω)` bound constant for `u_t` and `v_t`. -/
  C_uv : ℝ
  /-- Nonnegativity of `C_uv`. -/
  hC_uv_nonneg : 0 ≤ C_uv
  /-- Time-Lipschitz constant of `u_t, v_t` in the `C¹(Ω)` norm. -/
  L_uv : ℝ
  /-- Nonnegativity of `L_uv`. -/
  hL_uv_nonneg : 0 ≤ L_uv
  /-- Joint continuity of `u` on `ℝ × Euclid d`. -/
  u_cont : Continuous (Function.uncurry u)
  /-- Joint continuity of `v` on `ℝ × Euclid d`. -/
  v_cont : Continuous (Function.uncurry v)
  /-- Spatial `C²` regularity of `u t` for `t ∈ [0, 1]`. -/
  u_contDiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (u t)
  /-- Spatial `C²` regularity of `v t` for `t ∈ [0, 1]`. -/
  v_contDiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (v t)
  /-- Joint continuity of spatial derivatives of `u` up to order `2` on `[0, 1] × Euclid d`. -/
  u_iterated_cont : ∀ r : ℕ, r ≤ 2 →
    ContinuousOn (fun p : ℝ × Euclid d ↦ iteratedFDeriv ℝ r (u p.1) p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)
  /-- Joint continuity of spatial derivatives of `v` up to order `2` on `[0, 1] × Euclid d`. -/
  v_iterated_cont : ∀ r : ℕ, r ≤ 2 →
    ContinuousOn (fun p : ℝ × Euclid d ↦ iteratedFDeriv ℝ r (v p.1) p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)
  /-- Global spatial Lipschitz and first/second derivative bounds on the ambient extension. -/
  global_spatial_bound : ∃ K_lip : ℝ, 0 ≤ K_lip ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
    (∀ x y : Euclid d,
      ‖u t x - u t y‖ ≤ K_lip * ‖x - y‖ ∧ ‖v t x - v t y‖ ≤ K_lip * ‖x - y‖) ∧
    ∀ x : Euclid d,
      ‖fderiv ℝ (u t) x‖ ≤ K_lip ∧ ‖iteratedFDeriv ℝ 2 (u t) x‖ ≤ K_lip ∧
      ‖fderiv ℝ (v t) x‖ ≤ K_lip ∧ ‖iteratedFDeriv ℝ 2 (v t) x‖ ≤ K_lip
  /-- Uniform `C²(Ω)` bound `‖u_t‖_{C²(Ω)} + ‖v_t‖_{C²(Ω)} ≤ C_uv` for `t ∈ [0, 1]`. -/
  c2_bound :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, c2VecNormOn Ω.carrier (u t) + c2VecNormOn Ω.carrier (v t) ≤ C_uv
  /-- Time-Lipschitz continuity `‖u_t - u_s‖_{C¹(Ω)} + ‖v_t - v_s‖_{C¹(Ω)} ≤ L_uv |t - s|`. -/
  time_lip_c1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    c1VecNormOn Ω.carrier (fun x ↦ u t x - u s x) +
      c1VecNormOn Ω.carrier (fun x ↦ v t x - v s x) ≤ L_uv * |t - s|
  /-- Forward and backward Bouligand tangency of `u t` on `frontier Ω.carrier`. -/
  u_tangent : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω.carrier,
    u t x ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧ -u t x ∈ tangentConeAt ℝ≥0 Ω.carrier x
  /-- Forward and backward Bouligand tangency of `v t` on `frontier Ω.carrier`. -/
  v_tangent : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω.carrier,
    v t x ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧ -v t x ∈ tangentConeAt ℝ≥0 Ω.carrier x

namespace MarginalVelocityFields
variable {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)

/-- Individual `C²(Ω)` bound `c2VecNormOn Ω.carrier (vel.u t) ≤ vel.C_uv` for `t ∈ [0, 1]`. -/
theorem u_c2_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : c2VecNormOn Ω.carrier (vel.u t) ≤ vel.C_uv :=
  (le_add_of_nonneg_right (c2VecNormOn_nonneg Ω.carrier (vel.v t))).trans (vel.c2_bound t ht)

/-- Individual `C²(Ω)` bound `c2VecNormOn Ω.carrier (vel.v t) ≤ vel.C_uv` for `t ∈ [0, 1]`. -/
theorem v_c2_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : c2VecNormOn Ω.carrier (vel.v t) ≤ vel.C_uv :=
  (le_add_of_nonneg_left (c2VecNormOn_nonneg Ω.carrier (vel.u t))).trans (vel.c2_bound t ht)

private lemma tangent_of_mem_aux {w : Euclid d} {x : Euclid d} (hx : x ∈ Ω.carrier)
    (hf : x ∈ frontier Ω.carrier →
      w ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧ -w ∈ tangentConeAt ℝ≥0 Ω.carrier x) :
    w ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧ -w ∈ tangentConeAt ℝ≥0 Ω.carrier x := by
  by_cases hxint : x ∈ interior Ω.carrier
  · rw [ODE.tangentConeAt_eq_univ_of_mem_interior hxint]; exact ⟨trivial, trivial⟩
  · exact hf ⟨subset_closure hx, hxint⟩

/-- Forward and backward Bouligand tangency of `u t` at **every** point `x ∈ Ω.carrier`. -/
theorem u_tangent_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : Euclid d} (hx : x ∈ Ω.carrier) :
    vel.u t x ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧ -vel.u t x ∈ tangentConeAt ℝ≥0 Ω.carrier x :=
  tangent_of_mem_aux hx (vel.u_tangent t ht x)

/-- Forward and backward Bouligand tangency of `v t` at **every** point `x ∈ Ω.carrier`. -/
theorem v_tangent_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : Euclid d} (hx : x ∈ Ω.carrier) :
    vel.v t x ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧ -vel.v t x ∈ tangentConeAt ℝ≥0 Ω.carrier x :=
  tangent_of_mem_aux hx (vel.v_tangent t ht x)

end MarginalVelocityFields

/-- Combined regularity and boundedness assumptions bundling `Ω`, `ref`, and `vel`. -/
structure TransferAssumptions (d : ℕ) where
  /-- Compact convex state space `X ⊂ ℝ^d`. -/
  Ω : CompactStateSpace d
  /-- Regularity and coupling axioms for `(π', μ₀, ν₀)`. -/
  ref : ReferenceCoupling Ω
  /-- Smoothness, time-Lipschitz, and boundary-tangency axioms for `(u_t, v_t)`. -/
  vel : MarginalVelocityFields Ω

/-! ### 5. Non-degenerate intended-domain witness (`unitBallTransferAssumptions`) -/

/-- The closed Euclidean unit ball `Metric.closedBall 0 1` as a `CompactStateSpace d`. -/
def closedUnitBall (d : ℕ) : CompactStateSpace d where
  carrier := Metric.closedBall (0 : Euclid d) 1
  isCompact := by exact isCompact_closedBall (0 : Euclid d) 1
  convex := by exact convex_closedBall (0 : Euclid d) 1
  interior_nonempty := by
    exact ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)⟩

/-- For every positive dimension `0 < d`, `(closedUnitBall d).diam = 2`. -/
theorem closedUnitBall_diam {d : ℕ} (hd : 0 < d) : (closedUnitBall d).diam = 2 := by
  have he₀ : ‖(eVec ⟨0, hd⟩ : Euclid d)‖ = 1 := norm_euclid_single_one ⟨0, hd⟩
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ by
      calc dist x y ≤ dist x 0 + dist y 0 := by rw [dist_comm y 0]; exact dist_triangle x 0 y
        _ ≤ 1 + 1 := add_le_add (Metric.mem_closedBall.mp hx) (Metric.mem_closedBall.mp hy)
        _ = 2 := one_add_one_eq_two) ?_
  calc (2 : ℝ) = ‖(2 : ℝ) • (eVec ⟨0, hd⟩ : Euclid d)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
    _ = dist (eVec ⟨0, hd⟩) (-eVec ⟨0, hd⟩) := by rw [dist_eq_norm, sub_neg_eq_add, two_smul]
    _ ≤ (closedUnitBall d).diam :=
        (closedUnitBall d).dist_le_diam (by simp [closedUnitBall, he₀])
          (by simp [closedUnitBall, he₀])

/-- Non-product bilinear interaction kernel `1 + (1/2) ⟪x, e₀⟫ ⟪y, e₀⟫` on `Euclid d × Euclid d`. -/
def unitBallKer (d : ℕ) (hd : 0 < d) (z : Euclid d × Euclid d) : ℝ :=
  1 + (1 / 2 : ℝ) * ⟪z.1, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)⟫_ℝ *
    ⟪z.2, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)⟫_ℝ

private lemma abs_log_sub_le_two_mul_of_half_le {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |Real.log a - Real.log b| ≤ 2 * |a - b| := by
  have haux (u v : ℝ) (hv : 1 / 2 ≤ v) (hvu : v ≤ u) : Real.log u - Real.log v ≤ 2 * (u - v) := by
    have hv_pos : 0 < v := by linarith
    have hu_pos : 0 < u := lt_of_lt_of_le hv_pos hvu
    exact (Real.log_div hu_pos.ne' hv_pos.ne').symm.trans_le
      ((Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)).trans
        ((by field_simp : u / v - 1 = (u - v) / v).trans_le
          ((div_le_div_of_nonneg_left (sub_nonneg.mpr hvu) (by positivity) hv).trans_eq (by ring))))
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]; exact haux a b hb hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]; exact haux b a ha hab
private lemma setIntegral_closedUnitBall_inner_zero {d : ℕ} (v : Euclid d) :
    ∫ x in (closedUnitBall d).carrier, ⟪x, v⟫_ℝ = 0 := by
  set B := (closedUnitBall d).carrier
  have hpre : Neg.neg ⁻¹' B = B := by ext x; simp [B, closedUnitBall]
  have hcoe : ⇑(MeasurableEquiv.neg (Euclid d)) = Neg.neg := rfl
  have hmap : (volume.restrict B).map (MeasurableEquiv.neg (Euclid d)) = volume.restrict B :=
    Measure.ext fun A hA ↦ by
      rw [MeasurableEquiv.map_apply, hcoe, Measure.restrict_apply (hA.preimage measurable_neg),
        Measure.restrict_apply hA,
        show Neg.neg ⁻¹' A ∩ B = Neg.neg ⁻¹' (A ∩ B) by rw [Set.preimage_inter, hpre],
        ← Measure.map_apply measurable_neg (hA.inter (closedUnitBall d).measurableSet),
        Measure.map_neg_eq_self (volume : Measure (Euclid d))]
  have hint : ∫ x, ⟪x, v⟫_ℝ ∂(volume.restrict B) = ∫ x, ⟪-x, v⟫_ℝ ∂(volume.restrict B) := by
    conv_lhs => rw [← hmap]
    rw [integral_map_equiv]; rfl
  simp only [inner_neg_left, integral_neg] at hint; linarith
private lemma c2ScalarNormOn_const_le {d : ℕ} (X : Set (Euclid d)) (c : ℝ) :
    c2ScalarNormOn X (fun _ : Euclid d ↦ c) ≤ |c| := by
  have hg : gradient (fun _ : Euclid d ↦ c) = 0 := by ext x i; simp [gradient]
  have hf : fderiv ℝ (gradient (fun _ : Euclid d ↦ c)) = 0 := by rw [hg]; ext x w i; simp
  have h1 := supNormOn_le_of_forall_le (X := X) (f := fun _ : Euclid d ↦ c) (abs_nonneg c)
    fun _ _ ↦ by simp
  have h2 : supNormOn X (gradient (fun _ : Euclid d ↦ c)) ≤ 0 :=
    hg ▸ supNormOn_le_of_forall_le le_rfl fun _ _ ↦ by simp
  have h3 : supNormOn X (fderiv ℝ (gradient (fun _ : Euclid d ↦ c))) ≤ 0 :=
    hf ▸ supNormOn_le_of_forall_le le_rfl fun _ _ ↦ by simp
  simp only [c2ScalarNormOn]; linarith
private lemma abs_inner_single_le_one {d : ℕ} (hd : 0 < d) {x : Euclid d}
    (hx : x ∈ (closedUnitBall d).carrier) : |⟪x, eVec ⟨0, hd⟩⟫_ℝ| ≤ 1 :=
  (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (by simpa [closedUnitBall] using hx) (norm_euclid_single_one ⟨0, hd⟩).le
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
private lemma unitBall_ker_bounds {d : ℕ} (hd : 0 < d) {z : Euclid d × Euclid d}
    (hz : z ∈ (closedUnitBall d).carrier ×ˢ (closedUnitBall d).carrier) :
    1 / 2 ≤ unitBallKer d hd z ∧ unitBallKer d hd z ≤ 2 := by
  have habs : |⟪z.1, eVec ⟨0, hd⟩⟫_ℝ * ⟪z.2, eVec ⟨0, hd⟩⟫_ℝ| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul (abs_inner_single_le_one hd hz.1)
      (abs_inner_single_le_one hd hz.2) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  exact ⟨by dsimp [unitBallKer]; linarith [(abs_le.mp habs).1],
    by dsimp [unitBallKer]; linarith [(abs_le.mp habs).2]⟩
private lemma unitBallKer_pos {d : ℕ} (hd : 0 < d) {z : Euclid d × Euclid d}
    (hz : z ∈ (closedUnitBall d).carrier ×ˢ (closedUnitBall d).carrier) :
    0 < unitBallKer d hd z := lt_of_lt_of_le (by positivity) (unitBall_ker_bounds hd hz).1
private lemma marginal_closedUnitBall_eq_inv {d : ℕ} (hd : 0 < d) (s : ℝ) :
    ∫ y in (closedUnitBall d).carrier,
      ((closedUnitBall d).vol.real Set.univ)⁻¹ * ((closedUnitBall d).vol.real Set.univ)⁻¹ *
        (1 + (1 / 2 : ℝ) * s * ⟪y, eVec ⟨0, hd⟩⟫_ℝ) =
      ((closedUnitBall d).vol.real Set.univ)⁻¹ := by
  set B := (closedUnitBall d).carrier; set V := (closedUnitBall d).vol.real Set.univ
  have hV : 0 < V := (closedUnitBall d).vol_univ_pos
  have hVB : volume.real B = V := by simp [B, V, CompactStateSpace.vol, Measure.real]
  have hint_lin : IntegrableOn (fun y : Euclid d ↦ ⟪y, eVec ⟨0, hd⟩⟫_ℝ) B volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact (closedUnitBall d).isCompact
  have heq : (fun y : Euclid d ↦ V⁻¹ * V⁻¹ * (1 + (1 / 2 : ℝ) * s * ⟪y, eVec ⟨0, hd⟩⟫_ℝ)) =
      fun y ↦ (V⁻¹ * V⁻¹) + (V⁻¹ * V⁻¹ * ((1 / 2 : ℝ) * s)) * ⟪y, eVec ⟨0, hd⟩⟫_ℝ := by ext y; ring
  rw [heq, integral_add (integrableOn_const (hs := (closedUnitBall d).volume_lt_top.ne))
    (hint_lin.const_mul _), setIntegral_const, integral_const_mul,
    setIntegral_closedUnitBall_inner_zero _, hVB, smul_eq_mul, mul_zero, add_zero]
  field_simp [hV.ne']
private lemma unitBall_log_π0_bound_lip {d : ℕ} (hd : 0 < d) {V : ℝ} (hV : 0 < V) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ z ∈ (closedUnitBall d).carrier ×ˢ (closedUnitBall d).carrier,
        |Real.log (V⁻¹ * V⁻¹ * unitBallKer d hd z)| ≤
          (|Real.log (V⁻¹ * V⁻¹)| + Real.log 2 + 2) - L) ∧
      ∀ z₁ ∈ (closedUnitBall d).carrier ×ˢ (closedUnitBall d).carrier,
        ∀ z₂ ∈ (closedUnitBall d).carrier ×ˢ (closedUnitBall d).carrier,
          |Real.log (V⁻¹ * V⁻¹ * unitBallKer d hd z₁) -
            Real.log (V⁻¹ * V⁻¹ * unitBallKer d hd z₂)| ≤ L * dist z₁ z₂ := by
  set e₀ : Euclid d := eVec ⟨0, hd⟩; have he₀ : ‖e₀‖ = 1 := norm_euclid_single_one ⟨0, hd⟩
  have hposV : 0 < V⁻¹ * V⁻¹ := mul_pos (inv_pos.mpr hV) (inv_pos.mpr hV)
  refine ⟨2, by positivity, fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := unitBall_ker_bounds hd hz; have hposK := unitBallKer_pos hd hz
    rw [Real.log_mul hposV.ne' hposK.ne']
    have hlogK : |Real.log (unitBallKer d hd z)| ≤ Real.log 2 := abs_le.mpr ⟨by
      calc -Real.log 2 = Real.log (1 / 2) := by rw [← Real.log_inv]; norm_num
        _ ≤ _ := Real.log_le_log (by positivity) hlo, Real.log_le_log hposK hhi⟩
    linarith [abs_add_le (Real.log (V⁻¹ * V⁻¹)) (Real.log (unitBallKer d hd z))]
  · rw [Real.log_mul hposV.ne' (unitBallKer_pos hd hz₁).ne',
      Real.log_mul hposV.ne' (unitBallKer_pos hd hz₂).ne', add_sub_add_left_eq_sub]
    refine (abs_log_sub_le_two_mul_of_half_le (unitBall_ker_bounds hd hz₁).1
      (unitBall_ker_bounds hd hz₂).1).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hdiff : unitBallKer d hd z₁ - unitBallKer d hd z₂ =
        (1 / 2 : ℝ) * (⟪z₁.1 - z₂.1, e₀⟫_ℝ * ⟪z₁.2, e₀⟫_ℝ +
          ⟪z₂.1, e₀⟫_ℝ * ⟪z₁.2 - z₂.2, e₀⟫_ℝ) := by
      simp only [unitBallKer, e₀, eVec, inner_sub_left]; ring
    have hcs (a b : Euclid d) (hb : b ∈ (closedUnitBall d).carrier) :
        |⟪a, e₀⟫_ℝ * ⟪b, e₀⟫_ℝ| ≤ ‖a‖ := by
      rw [abs_mul]; exact (mul_le_mul (abs_real_inner_le_norm _ _) (abs_inner_single_le_one hd hb)
        (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
        (by rw [he₀, mul_one, mul_one])
    have hd1 : |⟪z₁.1 - z₂.1, e₀⟫_ℝ * ⟪z₁.2, e₀⟫_ℝ| ≤ dist z₁ z₂ :=
      (hcs (z₁.1 - z₂.1) z₁.2 hz₁.2).trans
        (by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _)
    have hd2 : |⟪z₂.1, e₀⟫_ℝ * ⟪z₁.2 - z₂.2, e₀⟫_ℝ| ≤ dist z₁ z₂ := by
      rw [mul_comm]; exact (hcs (z₁.2 - z₂.2) z₂.1 hz₂.1).trans
        (by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _)
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    linarith [abs_add_le (⟪z₁.1 - z₂.1, e₀⟫_ℝ * ⟪z₁.2, e₀⟫_ℝ)
      (⟪z₂.1, e₀⟫_ℝ * ⟪z₁.2 - z₂.2, e₀⟫_ℝ)]

/-- Non-product smooth reference coupling `π'(x, y) = V⁻² unitBallKer(x, y)` on
`closedUnitBall d`. -/
def unitBallReferenceCoupling (d : ℕ) (hd : 0 < d) : ReferenceCoupling (closedUnitBall d) where
  π0Density z := ((closedUnitBall d).vol.real Set.univ)⁻¹ *
    ((closedUnitBall d).vol.real Set.univ)⁻¹ * unitBallKer d hd z
  μ0Density _ := ((closedUnitBall d).vol.real Set.univ)⁻¹
  ν0Density _ := ((closedUnitBall d).vol.real Set.univ)⁻¹
  C_OT := |Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹ *
    ((closedUnitBall d).vol.real Set.univ)⁻¹)| + Real.log 2 + 2
  hC_OT_nonneg := by
    exact add_nonneg (add_nonneg (abs_nonneg _) (Real.log_nonneg one_le_two)) zero_le_two
  C_μν := |Real.log ((closedUnitBall d).vol.real Set.univ)⁻¹|
  hC_μν_nonneg := by exact abs_nonneg _
  π0_pos := by
    intro x hx y hy; have hV := inv_pos.mpr (closedUnitBall d).vol_univ_pos
    exact mul_pos (mul_pos hV hV) (unitBallKer_pos hd ⟨hx, hy⟩)
  π0_measurable := by unfold unitBallKer; exact Continuous.measurable (by fun_prop)
  log_π0_bound_lip := by exact unitBall_log_π0_bound_lip hd (closedUnitBall d).vol_univ_pos
  marginal_fst := by
    intro x _; simpa only [unitBallKer, eVec] using
      marginal_closedUnitBall_eq_inv hd ⟪x, eVec ⟨0, hd⟩⟫_ℝ
  marginal_snd := by
    intro y _; unfold unitBallKer; simpa only [mul_assoc, mul_comm ⟪_, _⟫_ℝ ⟪y, _⟫_ℝ] using
      marginal_closedUnitBall_eq_inv hd ⟪y, eVec ⟨0, hd⟩⟫_ℝ
  μ0_mass_one := by
    rw [setIntegral_const]
    have hVB : volume.real (closedUnitBall d).carrier = (closedUnitBall d).vol.real Set.univ := by
      simp [CompactStateSpace.vol, Measure.real]
    rw [hVB, smul_eq_mul]; exact mul_inv_cancel₀ (closedUnitBall d).vol_univ_pos.ne'
  μ0_pos := by exact fun _ _ ↦ inv_pos.mpr (closedUnitBall d).vol_univ_pos
  ν0_pos := by exact fun _ _ ↦ inv_pos.mpr (closedUnitBall d).vol_univ_pos
  log_μ0_contDiff := by exact contDiff_const
  log_ν0_contDiff := by exact contDiff_const
  log_μ0_c2_le := by exact c2ScalarNormOn_const_le _ _
  log_ν0_c2_le := by exact c2ScalarNormOn_const_le _ _

/-- Radial smooth bump function supported in `Metric.ball 0 (1 / 2)`. -/
def unitBallBump (d : ℕ) : ContDiffBump (0 : Euclid d) :=
  { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by positivity, rIn_lt_rOut := by norm_num }

/-- Smooth spatial bump vector field `χ(x) e₀` supported strictly inside `closedUnitBall d`. -/
def unitBallSpatialField (d : ℕ) (hd : 0 < d) (x : Euclid d) : Euclid d :=
  (unitBallBump d x : ℝ) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)

private lemma contDiff_unitBallSpatialField {d : ℕ} (hd : 0 < d) :
    ContDiff ℝ 3 (unitBallSpatialField d hd) :=
  ((unitBallBump d).contDiff (n := 3)).smul contDiff_const
private lemma unitBallSpatialField_eq_zero_of_half_le_norm {d : ℕ} (hd : 0 < d) {x : Euclid d}
    (hx : (1 / 2 : ℝ) ≤ ‖x‖) : unitBallSpatialField d hd x = 0 := by
  have hzero := (unitBallBump d).zero_of_le_dist (by simpa [unitBallBump, dist_zero_right] using hx)
  simp [unitBallSpatialField, hzero]
private lemma exists_global_bound_iteratedFDeriv_unitBallSpatialField {d : ℕ} (hd : 0 < d)
    (r : ℕ) (hr : r ≤ 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Euclid d, ‖iteratedFDeriv ℝ r (unitBallSpatialField d hd) x‖ ≤ M := by
  have hr3 : (r : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (hr.trans (by norm_num))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euclid d) 1).exists_bound_of_continuousOn
    ((contDiff_unitBallSpatialField hd).continuous_iteratedFDeriv hr3).continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : Euclid d) 1
  · exact (hC x hx).trans (le_max_left C 0)
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hmem : x ∈ (Metric.closedBall (0 : Euclid d) (1 / 2))ᶜ := by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith
    have hev : unitBallSpatialField d hd =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hmem] with y hy
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
      exact unitBallSpatialField_eq_zero_of_half_le_norm hd hy.le
    rw [(hev.iteratedFDeriv ℝ r).self_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact le_max_right C 0
private lemma continuousOn_iteratedFDeriv_smul_spatialField {d : ℕ} (hd : 0 < d)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (r : ℕ) (hr : r ≤ 2) :
    ContinuousOn (fun p : ℝ × Euclid d ↦
      iteratedFDeriv ℝ r (fun x ↦ φ p.1 • unitBallSpatialField d hd x) p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  have hr3 : (r : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (hr.trans (by norm_num))
  have heq : (fun p : ℝ × Euclid d ↦
      iteratedFDeriv ℝ r (fun x ↦ φ p.1 • unitBallSpatialField d hd x) p.2) =
      fun p ↦ φ p.1 • iteratedFDeriv ℝ r (unitBallSpatialField d hd) p.2 :=
    funext fun p ↦ iteratedFDeriv_const_smul_apply'
      ((contDiff_unitBallSpatialField hd).contDiffAt.of_le hr3)
  rw [heq]; exact ((hφ.comp continuous_fst).smul
    (((contDiff_unitBallSpatialField hd).continuous_iteratedFDeriv hr3).comp
      continuous_snd)).continuousOn
private lemma exists_unitBallSpatialField_lip_and_deriv_bound {d : ℕ} (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ x y : Euclid d,
        ‖unitBallSpatialField d hd x - unitBallSpatialField d hd y‖ ≤ K * ‖x - y‖) ∧
      ∀ x : Euclid d,
        ‖iteratedFDeriv ℝ 1 (unitBallSpatialField d hd) x‖ ≤ K ∧
        ‖iteratedFDeriv ℝ 2 (unitBallSpatialField d hd) x‖ ≤ K := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_global_bound_iteratedFDeriv_unitBallSpatialField hd 1 (by decide)
  obtain ⟨M₂, _, hM₂⟩ := exists_global_bound_iteratedFDeriv_unitBallSpatialField hd 2 le_rfl
  have hw_diff : Differentiable ℝ (unitBallSpatialField d hd) :=
    ((contDiff_unitBallSpatialField hd).of_le (m := 1) (by norm_num)).differentiable one_ne_zero
  have hfd (z : Euclid d) : ‖fderiv ℝ (unitBallSpatialField d hd) z‖ ≤ max M₁ M₂ := by
    rw [← norm_iteratedFDeriv_one]; exact (hM₁ z).trans (le_max_left M₁ M₂)
  exact ⟨max M₁ M₂, hM₁0.trans (le_max_left M₁ M₂), fun x y ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hw_diff z) (fun z _ ↦ hfd z)
      (mem_univ y) (mem_univ x),
    fun x ↦ ⟨(hM₁ x).trans (le_max_left M₁ M₂), (hM₂ x).trans (le_max_right M₁ M₂)⟩⟩
private lemma frontier_smul_spatialField_tangent {d : ℕ} (hd : 0 < d) (c : ℝ) {x : Euclid d}
    (hx : x ∈ frontier (closedUnitBall d).carrier) :
    c • unitBallSpatialField d hd x ∈ tangentConeAt ℝ≥0 (closedUnitBall d).carrier x ∧
      -(c • unitBallSpatialField d hd x) ∈ tangentConeAt ℝ≥0 (closedUnitBall d).carrier x := by
  have hx_mem := (closedUnitBall d).isCompact.isClosed.frontier_subset hx
  have hnorm : (1 / 2 : ℝ) ≤ ‖x‖ := by
    by_contra hlt; push Not at hlt
    exact hx.2 (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (by rw [Metric.mem_ball, dist_zero_right]; linarith))
  have hw0 := unitBallSpatialField_eq_zero_of_half_le_norm hd hnorm
  have h0cone : (0 : Euclid d) ∈ tangentConeAt ℝ≥0 (closedUnitBall d).carrier x := by
    simpa using ODE.sub_mem_tangentConeAt_of_convex (closedUnitBall d).convex hx_mem hx_mem
  simp [hw0, h0cone]

/-- Smooth, compactly supported, genuinely time-varying velocity fields
`u_t(x) = sin t • χ(x) e₀` and `v_t(x) = cos t • χ(x) e₀` on `closedUnitBall d` (`0 < d`). -/
def unitBallVelocityFields (d : ℕ) (hd : 0 < d) : MarginalVelocityFields (closedUnitBall d) where
  u t x := Real.sin t • unitBallSpatialField d hd x
  v t x := Real.cos t • unitBallSpatialField d hd x
  C_uv := 2 * c2VecNormOn (closedUnitBall d).carrier (unitBallSpatialField d hd)
  hC_uv_nonneg := by exact mul_nonneg (by positivity) (c2VecNormOn_nonneg _ _)
  L_uv := 2 * c1VecNormOn (closedUnitBall d).carrier (unitBallSpatialField d hd)
  hL_uv_nonneg := by exact mul_nonneg (by positivity) (c1VecNormOn_nonneg _ _)
  u_cont := by
    exact (Real.continuous_sin.comp continuous_fst).smul
      ((contDiff_unitBallSpatialField hd).continuous.comp continuous_snd)
  v_cont := by
    exact (Real.continuous_cos.comp continuous_fst).smul
      ((contDiff_unitBallSpatialField hd).continuous.comp continuous_snd)
  u_contDiff := by
    exact fun t _ ↦ ((contDiff_unitBallSpatialField hd).of_le (by norm_num)).const_smul (Real.sin t)
  v_contDiff := by
    exact fun t _ ↦ ((contDiff_unitBallSpatialField hd).of_le (by norm_num)).const_smul (Real.cos t)
  u_iterated_cont := by
    exact fun r hr ↦ continuousOn_iteratedFDeriv_smul_spatialField hd Real.continuous_sin r hr
  v_iterated_cont := by
    exact fun r hr ↦ continuousOn_iteratedFDeriv_smul_spatialField hd Real.continuous_cos r hr
  global_spatial_bound := by
    obtain ⟨K, hK0, hlip, hder⟩ := exists_unitBallSpatialField_lip_and_deriv_bound hd
    have hsm_lip (c : ℝ) (hc : |c| ≤ 1) (x y : Euclid d) :
        ‖c • unitBallSpatialField d hd x - c • unitBallSpatialField d hd y‖ ≤ K * ‖x - y‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hc (hlip x y) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hit (r : ℕ) (hr3 : (r : WithTop ℕ∞) ≤ 3)
        (hr : ∀ x, ‖iteratedFDeriv ℝ r (unitBallSpatialField d hd) x‖ ≤ K)
        (c : ℝ) (hc : |c| ≤ 1) (x : Euclid d) :
        ‖iteratedFDeriv ℝ r (fun y ↦ c • unitBallSpatialField d hd y) x‖ ≤ K := by
      rw [iteratedFDeriv_const_smul_apply'
        ((contDiff_unitBallSpatialField hd).contDiffAt.of_le hr3), norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hc (hr x) (norm_nonneg _) zero_le_one).trans_eq (one_mul K)
    have hfd (c : ℝ) (hc : |c| ≤ 1) (x : Euclid d) :
        ‖fderiv ℝ (fun y ↦ c • unitBallSpatialField d hd y) x‖ ≤ K := by
      rw [← norm_iteratedFDeriv_one]; exact hit 1 (by norm_num) (fun z ↦ (hder z).1) c hc x
    have hit2 := hit 2 (by norm_num) (fun z ↦ (hder z).2)
    exact ⟨K, hK0, fun t _ ↦ ⟨fun x y ↦ ⟨hsm_lip _ (Real.abs_sin_le_one t) x y,
        hsm_lip _ (Real.abs_cos_le_one t) x y⟩,
      fun x ↦ ⟨hfd _ (Real.abs_sin_le_one t) x, hit2 _ (Real.abs_sin_le_one t) x,
        hfd _ (Real.abs_cos_le_one t) x, hit2 _ (Real.abs_cos_le_one t) x⟩⟩⟩
  c2_bound := by
    intro t _; set B := (closedUnitBall d).carrier; set w := unitBallSpatialField d hd
    have hw2 : ContDiff ℝ 2 w := (contDiff_unitBallSpatialField hd).of_le (by norm_num)
    exact (add_le_add (c2VecNormOn_const_smul_le (closedUnitBall d).isCompact (Real.sin t) hw2)
      (c2VecNormOn_const_smul_le (closedUnitBall d).isCompact (Real.cos t) hw2)).trans
      ((by rw [← add_mul] : _ = (|Real.sin t| + |Real.cos t|) * c2VecNormOn B w).trans_le
        (mul_le_mul_of_nonneg_right
          (by linarith [Real.abs_sin_le_one t, Real.abs_cos_le_one t]) (c2VecNormOn_nonneg B w)))
  time_lip_c1 := by
    intro t _ s _; set B := (closedUnitBall d).carrier; set w := unitBallSpatialField d hd
    have hw1 : ContDiff ℝ 1 w := (contDiff_unitBallSpatialField hd).of_le (by norm_num)
    have hsub (φ : ℝ → ℝ) : (fun x ↦ φ t • w x - φ s • w x) = fun x ↦ (φ t - φ s) • w x := by
      ext x; simp [sub_smul]
    rw [hsub Real.sin, hsub Real.cos]
    exact (add_le_add (c1VecNormOn_const_smul_le (closedUnitBall d).isCompact _ hw1)
      (c1VecNormOn_const_smul_le (closedUnitBall d).isCompact _ hw1)).trans
      ((by rw [← add_mul] : _ = _ * c1VecNormOn B w).trans_le
        ((mul_le_mul_of_nonneg_right
          (add_le_add (Real.abs_sin_sub_sin_le t s) (Real.abs_cos_sub_cos_le t s))
          (c1VecNormOn_nonneg B w)).trans_eq (by ring)))
  u_tangent := by exact fun t _ _ hx ↦ frontier_smul_spatialField_tangent hd (Real.sin t) hx
  v_tangent := by exact fun t _ _ hx ↦ frontier_smul_spatialField_tangent hd (Real.cos t) hx

/-- Complete, non-degenerate intended-domain `TransferAssumptions d` witness on the closed
Euclidean unit ball for every positive dimension `0 < d`. -/
def unitBallTransferAssumptions (d : ℕ) (hd : 0 < d) : TransferAssumptions d :=
  ⟨closedUnitBall d, unitBallReferenceCoupling d hd, unitBallVelocityFields d hd⟩

/-- Joint non-degeneracy verification for `unitBallTransferAssumptions d hd`: diameter `2 > 0`,
strictly non-product `π'`, and non-stationary `u_t` (`u 0 0 = 0` whereas `u (1/2) 0 ≠ 0`). -/
theorem unitBallTransferAssumptions_nondegenerate {d : ℕ} (hd : 0 < d) :
    (unitBallTransferAssumptions d hd).Ω.diam = 2 ∧
      (∃ x ∈ (unitBallTransferAssumptions d hd).Ω.carrier,
        ∃ y ∈ (unitBallTransferAssumptions d hd).Ω.carrier,
          (unitBallTransferAssumptions d hd).ref.π0Density (x, y) ≠
            (unitBallTransferAssumptions d hd).ref.μ0Density x *
              (unitBallTransferAssumptions d hd).ref.ν0Density y) ∧
      (unitBallTransferAssumptions d hd).vel.u 0 0 = 0 ∧
      (unitBallTransferAssumptions d hd).vel.u (1 / 2) 0 ≠ 0 := by
  have he₀_norm : ‖(eVec ⟨0, hd⟩ : Euclid d)‖ = 1 := norm_euclid_single_one ⟨0, hd⟩
  have he₀_mem : eVec ⟨0, hd⟩ ∈ (unitBallTransferAssumptions d hd).Ω.carrier := by
    simp [unitBallTransferAssumptions, closedUnitBall, he₀_norm]
  refine ⟨closedUnitBall_diam hd, ⟨eVec ⟨0, hd⟩, he₀_mem, eVec ⟨0, hd⟩, he₀_mem, ?_⟩,
    by simp [unitBallTransferAssumptions, unitBallVelocityFields], ?_⟩
  · have hV := inv_pos.mpr (closedUnitBall d).vol_univ_pos; have hpos := mul_pos hV hV
    have hinner : ⟪(eVec ⟨0, hd⟩ : Euclid d), eVec ⟨0, hd⟩⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    simp only [unitBallTransferAssumptions, unitBallReferenceCoupling, unitBallKer,
      eVec] at hinner ⊢
    rw [hinner]; intro heq; linarith
  · have hchi : unitBallBump d 0 = 1 :=
      (unitBallBump d).one_of_mem_closedBall (by simp [unitBallBump])
    have hsin : 0 < Real.sin (1 / 2 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.two_le_pi])
    intro hzero; have hnorm := congrArg norm hzero
    simp only [unitBallTransferAssumptions, unitBallVelocityFields, unitBallSpatialField, hchi,
      one_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hsin, norm_zero] at hnorm
    rw [show ‖(EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : Euclid d)‖ = 1 from he₀_norm,
      mul_one] at hnorm
    linarith

end Papers.arxiv_2605_11944
