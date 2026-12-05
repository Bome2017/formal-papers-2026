module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, "Thread Scaling of
   Hexaly on the TDVRPTW across Two Model Encodings. An Experimental Report: Binding Choice,
   Slice-Count Choice, and Two Thread Ladders", arXiv:2608.10079 (v3),
   https://arxiv.org/abs/2608.10079. Original paper copyright (c) 2026 Florian Rascoussier,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Anytime Squeezed-Gap Scoring, Normalized Primal Integral, and Seed Dispersion

Formalizes under standard Lean axioms the anytime performance and seed-dispersion methodology of
Florian Rascoussier, *"Thread Scaling of Hexaly on the TDVRPTW across Two Model Encodings. An
Experimental Report: Binding Choice, Slice-Count Choice, and Two Thread Ladders"*,
`arXiv:2608.10079v3`:

1. **Squeezed gap $\varrho$ versus classic relative gap $g$**: bounded range $(-1, 1)$ (extended to
   $(-1, 1]$ with washout value $1$ when no checker-accepted route is recorded), sign and strict
   monotonicity properties, scale invariance, exact Möbius order isomorphism
   $(-1, \infty) \simeq_o (-1, 1)$, asymptotic washout limit versus unboundedness of $g$,
   reciprocal-ratio antisymmetry $\varrho(cz^*, z^*) = -\varrho(z^*/c, z^*)$ versus classic
   asymmetry, and strict convexity of $r \mapsto 2r / (1 - r)$ on $(-1, 1)$.
2. **Checker-accepted best-so-far envelope and normalized primal integral $\Lambda(\Gamma)$**:
   sampled trajectories tested by the reference checker, antitone instantaneous gap envelope and
   unconditional interval integrability, range $(-1, 1]$ and endpoint sandwich bounds, washout
   characterization, exact single-incumbent step formula, invariance under rejected routes and
   non-improving terminal routes, pre-incumbent Lebesgue divergence of the classic gap, and strict
   Jensen convexity gap between $g(\Lambda(\Gamma))$ and the time-averaged classic gap.
3. **Bessel-unbiased seed standard deviation versus seed range**: `n - 1` sample variance
   `unbiasedSampleVar` and standard deviation `unbiasedSampleStd`, shift/scale/reindexing laws,
   unbiasedness across arbitrary finite seed grids (`Fin 3` vs `Fin 10`), subset monotonicity and
   strict expected growth $1 - (1/2)^{m-1}$ of `seedRange` on uniform Bernoulli seed grids while
   expected `unbiasedSampleVar` stays invariant at $1/4$, and two-endpoint recoverability of
   `seedRange` under `squeezedToGap` versus non-uniqueness of `unbiasedSampleStd` witnessed on two
   explicit 10-seed configurations sharing minimum, maximum, mean, and standard deviation on the
   $\varrho$ scale.

## Main declarations

- `Papers.«arxiv-2608.10079».squeezedGap`, `Papers.«arxiv-2608.10079».finalSqueezedGap`,
  `Papers.«arxiv-2608.10079».classicGap`, `Papers.«arxiv-2608.10079».gapToSqueezed`,
  `Papers.«arxiv-2608.10079».squeezedToGap`,
  `Papers.«arxiv-2608.10079».classicToSqueezedOrderIso`: squeezed and classic gaps and their exact
  Möbius order isomorphism.
- `Papers.«arxiv-2608.10079».tendsto_squeezedGap_atTop`,
  `Papers.«arxiv-2608.10079».tendsto_classicGap_atTop`,
  `Papers.«arxiv-2608.10079».squeezedGap_mul_eq_neg_squeezedGap_div`,
  `Papers.«arxiv-2608.10079».strictConvexOn_squeezedToGap`: asymptotic washout, reciprocal-ratio
  antisymmetry, and strict convexity separating $\varrho$ from $g$.
- `Papers.«arxiv-2608.10079».IncumbentSample`,
  `Papers.«arxiv-2608.10079».acceptedDurationsUpTo`,
  `Papers.«arxiv-2608.10079».bestAcceptedDurationAt`,
  `Papers.«arxiv-2608.10079».instantSqueezedGap`,
  `Papers.«arxiv-2608.10079».anytimeScore`,
  `Papers.«arxiv-2608.10079».extendedClassicGapPlusOne`: trajectory envelope, normalized primal
  integral $\Lambda(\Gamma)$, invariance theorems, pre-incumbent classic-gap divergence, and strict
  Jensen gap.
- `Papers.«arxiv-2608.10079».unbiasedSampleVar`, `Papers.«arxiv-2608.10079».unbiasedSampleStd`,
  `Papers.«arxiv-2608.10079».integral_unbiasedSampleVar_eq_variance`,
  `Papers.«arxiv-2608.10079».finsetSeedRange`, `Papers.«arxiv-2608.10079».seedRange`,
  `Papers.«arxiv-2608.10079».bernoulliSeedVec`,
  `Papers.«arxiv-2608.10079».seedRange_squeezedToGap_comp`,
  `Papers.«arxiv-2608.10079».tenSeedWitnessLeft`,
  `Papers.«arxiv-2608.10079».tenSeedWitnessRight`,
  `Papers.«arxiv-2608.10079».unbiasedSampleStd_squeezedToGap_tenSeedWitness_ne`: Bessel seed
  dispersion, range growth across seed counts, and nonlinear conversion non-uniqueness.

## Source correspondence

From `main.tex` (`\label{sec:metrics}`, lines 224–244, together with
the methodology notes reflected in lines 227–244):

- Lines 231–236 (`\sgap`, $g$, display equation lines 232–234): `squeezedGap`, `finalSqueezedGap`,
  `classicGap`, `gapToSqueezed`, `squeezedToGap`, `squeezedGap_eq_gapToSqueezed_classicGap`,
  `classicGap_eq_squeezedToGap_squeezedGap`, `classicToSqueezedOrderIso`.
- Line 237 (bounded washout, unboundedness of $g$, reciprocal-ratio antisymmetry at $c = 2$ and in
  general): `tendsto_squeezedGap_atTop`, `tendsto_classicGap_atTop`,
  `squeezedGap_mul_eq_neg_squeezedGap_div`, `classicGap_two_mul`, `classicGap_half`,
  `squeezedGap_two_mul`, `squeezedGap_half`, `strictConvexOn_squeezedToGap`.
- Lines 229 & 239–244 (`\ascore(\Gamma)` display equation line 241, rejected and terminal route
  invariance, pre-incumbent divergence of $g$, non-commutativity of $g$ with time averaging):
  `IncumbentSample`, `bestAcceptedDurationAt`, `instantSqueezedGap`, `anytimeScore`,
  `antitone_instantSqueezedGap`, `anytimeScore_mem_Ioc`, `anytimeScore_eq_one_iff`,
  `anytimeScore_singleton`, `anytimeScore_filter_accepted`, `anytimeScore_append_rejected`,
  `instantSqueezedGap_append_terminal_nonimproving`, `anytimeScore_append_at_deadline`,
  `lintegral_extendedClassicGapPlusOne_eq_top`, `squeezedToGap_anytimeScore_lt_avg_classicGap`.
- Lines 227–228 & 243 (Bessel `n - 1` seed standard deviation vs max-minus-min seed range across
  3-seed and 10-seed grids, and non-uniqueness of standard-deviation conversion under
  $r \mapsto g$): `unbiasedSampleVar`, `unbiasedSampleStd`,
  `integral_unbiasedSampleVar_eq_variance`, `integral_unbiasedSampleVar_fin3_eq_fin10`,
  `finsetSeedRange_mono`, `sampleMean_seedRange_bernoulliSeedVec`,
  `sampleMean_unbiasedSampleVar_bernoulliSeedVec`,
  `bernoulliSeedRange_fin3_lt_fin10_and_unbiasedVar_eq`, `seedRange_squeezedToGap_comp`,
  `unbiasedSampleStd_squeezedToGap_tenSeedWitness_ne`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_10079

/-! ### 1. Squeezed Gap $\varrho$ versus Classic Relative Gap $g$ -/

/-- Squeezed relative gap $\varrho(z, z^*) = (z - z^*) / (z + z^*)$. -/
def squeezedGap (z zRef : ℝ) : ℝ := (z - zRef) / (z + zRef)
/-- Unfolding lemma for `squeezedGap`. -/
lemma squeezedGap_def (z zRef : ℝ) : squeezedGap z zRef = (z - zRef) / (z + zRef) := rfl
/-- Pointwise evaluation of `squeezedGap`. -/
@[simp, grind =]
lemma squeezedGap_apply (z zRef : ℝ) : squeezedGap z zRef = (z - zRef) / (z + zRef) := rfl

/-- End-of-run squeezed gap on an optional best checker-accepted duration, assigning the intrinsic
washout value $1$ when no checker-accepted route was recorded (`none`). -/
def finalSqueezedGap (zOpt : Option ℝ) (zRef : ℝ) : ℝ :=
  match zOpt with | none => 1 | some z => squeezedGap z zRef
/-- Unfolding lemma for `finalSqueezedGap`. -/
lemma finalSqueezedGap_def (zOpt : Option ℝ) (zRef : ℝ) :
    finalSqueezedGap zOpt zRef = match zOpt with | none => 1 | some z => squeezedGap z zRef := rfl
/-- Washout value of `finalSqueezedGap` when no route is accepted by the checker. -/
@[simp, grind =]
lemma finalSqueezedGap_none (zRef : ℝ) : finalSqueezedGap none zRef = 1 := rfl
/-- Evaluation of `finalSqueezedGap` on an accepted route of duration `z`. -/
@[simp, grind =]
lemma finalSqueezedGap_some (z zRef : ℝ) :
    finalSqueezedGap (some z) zRef = squeezedGap z zRef := rfl

/-- Classic relative gap $g(z, z^*) = (z - z^*) / z^*$. -/
def classicGap (z zRef : ℝ) : ℝ := (z - zRef) / zRef
/-- Unfolding lemma for `classicGap`. -/
lemma classicGap_def (z zRef : ℝ) : classicGap z zRef = (z - zRef) / zRef := rfl
/-- Pointwise evaluation of `classicGap`. -/
@[simp, grind =]
lemma classicGap_apply (z zRef : ℝ) : classicGap z zRef = (z - zRef) / zRef := rfl

/-- Forward Möbius rescaling $g \mapsto g / (g + 2)$ from classic gap $g > -1$ to $(-1, 1)$. -/
def gapToSqueezed (g : ℝ) : ℝ := g / (g + 2)
/-- Unfolding lemma for `gapToSqueezed`. -/
lemma gapToSqueezed_def (g : ℝ) : gapToSqueezed g = g / (g + 2) := rfl
/-- Pointwise evaluation of `gapToSqueezed`. -/
@[simp, grind =]
lemma gapToSqueezed_apply (g : ℝ) : gapToSqueezed g = g / (g + 2) := rfl

/-- Inverse Möbius rescaling $r \mapsto 2r / (1 - r)$ from squeezed gap $r \in (-1, 1)$ to
$(-1, \infty)$. -/
def squeezedToGap (r : ℝ) : ℝ := 2 * r / (1 - r)
/-- Unfolding lemma for `squeezedToGap`. -/
lemma squeezedToGap_def (r : ℝ) : squeezedToGap r = 2 * r / (1 - r) := rfl
/-- Pointwise evaluation of `squeezedToGap`. -/
@[simp, grind =]
lemma squeezedToGap_apply (r : ℝ) : squeezedToGap r = 2 * r / (1 - r) := rfl

/-- Lower bound $-1 < \varrho(z, z^*)$ for $z, z^* > 0$. -/
theorem neg_one_lt_squeezedGap {z zRef : ℝ} (hz : 0 < z) (hzRef : 0 < zRef) :
    -1 < squeezedGap z zRef := by
  rw [squeezedGap_def, lt_div_iff₀ (by linarith)]; linarith

/-- Upper bound $\varrho(z, z^*) < 1$ for $z, z^* > 0$. -/
theorem squeezedGap_lt_one {z zRef : ℝ} (hz : 0 < z) (hzRef : 0 < zRef) :
    squeezedGap z zRef < 1 := by
  rw [squeezedGap_def, div_lt_iff₀ (by linarith)]; linarith

/-- For $z, z^* > 0$, $\varrho(z, z^*) \in (-1, 1)$. -/
theorem squeezedGap_mem_Ioo {z zRef : ℝ} (hz : 0 < z) (hzRef : 0 < zRef) :
    squeezedGap z zRef ∈ Ioo (-1) 1 :=
  ⟨neg_one_lt_squeezedGap hz hzRef, squeezedGap_lt_one hz hzRef⟩

/-- With optional washout, `finalSqueezedGap zOpt zRef` lies in $(-1, 1]$ whenever $z^* > 0$ and any
recorded duration is positive. -/
theorem finalSqueezedGap_mem_Ioc {zOpt : Option ℝ} {zRef : ℝ}
    (hzOpt : ∀ z ∈ zOpt, 0 < z) (hzRef : 0 < zRef) :
    finalSqueezedGap zOpt zRef ∈ Ioc (-1) 1 := by
  cases zOpt with
  | none => simp only [finalSqueezedGap_none, mem_Ioc, le_refl, and_true]; norm_num
  | some z =>
    exact ⟨neg_one_lt_squeezedGap (hzOpt z rfl) hzRef,
      (squeezedGap_lt_one (hzOpt z rfl) hzRef).le⟩

/-- Matching the reference duration yields zero squeezed gap. -/
@[grind =]
lemma squeezedGap_self (zRef : ℝ) : squeezedGap zRef zRef = 0 := by simp

/-- For $z, z^* > 0$, $\varrho(z, z^*) = 0 \iff z = z^*$. -/
theorem squeezedGap_eq_zero_iff {z zRef : ℝ} (hz : 0 < z) (hzRef : 0 < zRef) :
    squeezedGap z zRef = 0 ↔ z = zRef := by
  have hsum : z + zRef ≠ 0 := by linarith
  rw [squeezedGap_def, div_eq_zero_iff, sub_eq_zero]; simp [hsum]

/-- For $z, z^* > 0$, $\varrho(z, z^*) < 0 \iff z < z^*$. -/
theorem squeezedGap_lt_zero_iff {z zRef : ℝ} (hz : 0 < z) (hzRef : 0 < zRef) :
    squeezedGap z zRef < 0 ↔ z < zRef := by
  rw [squeezedGap_def, div_lt_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

/-- For $z, z^* > 0$, $0 < \varrho(z, z^*) \iff z^* < z$. -/
theorem squeezedGap_pos_iff {z zRef : ℝ} (hz : 0 < z) (hzRef : 0 < zRef) :
    0 < squeezedGap z zRef ↔ zRef < z := by
  rw [squeezedGap_def, lt_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

/-- Common positive unit rescaling leaves `squeezedGap` invariant. -/
theorem squeezedGap_mul_left {c z zRef : ℝ} (hc : 0 < c) :
    squeezedGap (c * z) (c * zRef) = squeezedGap z zRef := by
  calc
    squeezedGap (c * z) (c * zRef) = (c * (z - zRef)) / (c * (z + zRef)) := by
      rw [squeezedGap_def]; ring_nf
    _ = squeezedGap z zRef := mul_div_mul_left (z - zRef) (z + zRef) hc.ne'

/-- Order equivalence of `squeezedGap` in $z > 0$ for fixed $z^* > 0$. -/
theorem squeezedGap_le_squeezedGap_iff {z₁ z₂ zRef : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hzRef : 0 < zRef) :
    squeezedGap z₁ zRef ≤ squeezedGap z₂ zRef ↔ z₁ ≤ z₂ := by
  rw [squeezedGap_def, squeezedGap_def, div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- Strict order equivalence of `squeezedGap` in $z > 0$ for fixed $z^* > 0$. -/
theorem squeezedGap_lt_squeezedGap_iff {z₁ z₂ zRef : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hzRef : 0 < zRef) :
    squeezedGap z₁ zRef < squeezedGap z₂ zRef ↔ z₁ < z₂ := by
  rw [squeezedGap_def, squeezedGap_def, div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- For fixed $z^* > 0$, $z \mapsto \varrho(z, z^*)$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_squeezedGap {zRef : ℝ} (hzRef : 0 < zRef) :
    StrictMonoOn (fun z ↦ squeezedGap z zRef) (Ioi 0) :=
  fun _ hz₁ _ hz₂ hlt ↦ (squeezedGap_lt_squeezedGap_iff hz₁ hz₂ hzRef).mpr hlt

/-- Lower bound $-1 < g(z, z^*)$ on the classic relative gap for $z, z^* > 0$. -/
theorem neg_one_lt_classicGap {z zRef : ℝ} (hz : 0 < z) (hzRef : 0 < zRef) :
    -1 < classicGap z zRef := by
  rw [classicGap_def, lt_div_iff₀ hzRef]; linarith

/-- Forward Möbius identity $\varrho(z, z^*) = g(z, z^*) / (g(z, z^*) + 2)$ for $z, z^* > 0$. -/
theorem squeezedGap_eq_gapToSqueezed_classicGap {z zRef : ℝ} (hz : 0 < z) (hzRef : 0 < zRef) :
    squeezedGap z zRef = gapToSqueezed (classicGap z zRef) := by
  have hzRef' : zRef ≠ 0 := hzRef.ne'
  have hsum : z + zRef ≠ 0 := (add_pos hz hzRef).ne'
  have hden : (z - zRef) / zRef + 2 = (z + zRef) / zRef := by field_simp [hzRef']; ring
  rw [squeezedGap_def, gapToSqueezed_def, classicGap_def, hden,
    div_eq_div_iff hsum (div_ne_zero hsum hzRef')]
  ring

/-- `gapToSqueezed` maps $(-1, \infty)$ into $(-1, 1)$. -/
theorem gapToSqueezed_mem_Ioo {g : ℝ} (hg : -1 < g) : gapToSqueezed g ∈ Ioo (-1) 1 := by
  rw [gapToSqueezed_def]
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
    (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

/-- `squeezedToGap` maps $(-1, 1)$ into $(-1, \infty)$. -/
theorem neg_one_lt_squeezedToGap {r : ℝ} (hr : r ∈ Ioo (-1) 1) : -1 < squeezedToGap r := by
  rw [squeezedToGap_def, lt_div_iff₀ (by linarith [hr.2])]; linarith [hr.1]

/-- Left-inverse identity `squeezedToGap (gapToSqueezed g) = g` for $g > -1$. -/
theorem squeezedToGap_gapToSqueezed {g : ℝ} (hg : -1 < g) :
    squeezedToGap (gapToSqueezed g) = g := by
  have hg2 : g + 2 ≠ 0 := by linarith
  rw [squeezedToGap_def, gapToSqueezed_def]; field_simp [hg2]; ring

/-- Right-inverse identity `gapToSqueezed (squeezedToGap r) = r` for $r < 1$. -/
theorem gapToSqueezed_squeezedToGap {r : ℝ} (hr : r < 1) :
    gapToSqueezed (squeezedToGap r) = r := by
  have hr1 : 1 - r ≠ 0 := by linarith
  rw [gapToSqueezed_def, squeezedToGap_def]; field_simp [hr1]; ring

/-- Inverse Möbius identity $g(z, z^*) = 2\varrho(z, z^*) / (1 - \varrho(z, z^*))$ for
$z, z^* > 0$. -/
theorem classicGap_eq_squeezedToGap_squeezedGap {z zRef : ℝ} (hz : 0 < z) (hzRef : 0 < zRef) :
    classicGap z zRef = squeezedToGap (squeezedGap z zRef) := by
  rw [squeezedGap_eq_gapToSqueezed_classicGap hz hzRef,
    squeezedToGap_gapToSqueezed (neg_one_lt_classicGap hz hzRef)]

/-- Order equivalence of `gapToSqueezed` on $(-1, \infty)$. -/
theorem gapToSqueezed_le_gapToSqueezed_iff {g₁ g₂ : ℝ} (hg₁ : -1 < g₁) (hg₂ : -1 < g₂) :
    gapToSqueezed g₁ ≤ gapToSqueezed g₂ ↔ g₁ ≤ g₂ := by
  rw [gapToSqueezed_def, gapToSqueezed_def, div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- `gapToSqueezed` is strictly increasing on $(-1, \infty)$. -/
theorem strictMonoOn_gapToSqueezed : StrictMonoOn gapToSqueezed (Ioi (-1)) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  rw [gapToSqueezed_def, gapToSqueezed_def,
    div_lt_div_iff₀ (by linarith [mem_Ioi.mp hg₁]) (by linarith [mem_Ioi.mp hg₂])]
  nlinarith

/-- `squeezedToGap` is strictly increasing on $(-1, 1)$. -/
theorem strictMonoOn_squeezedToGap : StrictMonoOn squeezedToGap (Ioo (-1) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [squeezedToGap_def, squeezedToGap_def,
    div_lt_div_iff₀ (by linarith [hr₁.2]) (by linarith [hr₂.2])]
  nlinarith

/-- Exact Möbius order isomorphism between $(-1, \infty)$ and $(-1, 1)$. -/
def classicToSqueezedOrderIso : Ioi (-1 : ℝ) ≃o Ioo (-1 : ℝ) 1 where
  toFun g := ⟨gapToSqueezed g.1, gapToSqueezed_mem_Ioo g.2⟩
  invFun r := ⟨squeezedToGap r.1, neg_one_lt_squeezedToGap r.2⟩
  left_inv g := by ext; exact squeezedToGap_gapToSqueezed g.2
  right_inv r := by ext; exact gapToSqueezed_squeezedToGap r.2.2
  map_rel_iff' := by intro a b; exact gapToSqueezed_le_gapToSqueezed_iff a.2 b.2

/-- Underlying coercion of `classicToSqueezedOrderIso`. -/
@[simp, grind =]
lemma classicToSqueezedOrderIso_coe_apply (g : Ioi (-1 : ℝ)) :
    (classicToSqueezedOrderIso g : ℝ) = gapToSqueezed g.1 := rfl

/-- Underlying coercion of `classicToSqueezedOrderIso.symm`. -/
@[simp, grind =]
lemma classicToSqueezedOrderIso_symm_coe_apply (r : Ioo (-1 : ℝ) 1) :
    (classicToSqueezedOrderIso.symm r : ℝ) = squeezedToGap r.1 := rfl

/-- As $z \to +\infty$, $\varrho(z, z^*)$ converges to the intrinsic washout ceiling $1$. -/
theorem tendsto_squeezedGap_atTop {zRef : ℝ} (hzRef : 0 < zRef) :
    Tendsto (fun z ↦ squeezedGap z zRef) atTop (nhds 1) := by
  have hshift : Tendsto (fun z : ℝ ↦ z + zRef) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun z : ℝ ↦ (2 * zRef) * (z + zRef)⁻¹) atTop (nhds ((2 * zRef) * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hshift)
  have hlim : Tendsto (fun z : ℝ ↦ 1 - (2 * zRef) * (z + zRef)⁻¹) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hsum : z + zRef ≠ 0 := by linarith
  rw [squeezedGap_def]; field_simp [hsum]; ring

/-- As $z \to +\infty$ for fixed $z^* > 0$, $g(z, z^*)$ diverges to $+\infty$. -/
theorem tendsto_classicGap_atTop {zRef : ℝ} (hzRef : 0 < zRef) :
    Tendsto (fun z ↦ classicGap z zRef) atTop atTop := by
  have hlin : Tendsto (fun z : ℝ ↦ zRef⁻¹ * z + (-1)) atTop atTop :=
    (tendsto_id.const_mul_atTop (inv_pos.mpr hzRef)).atTop_add tendsto_const_nhds
  refine hlin.congr fun z ↦ ?_
  have hzRef' : zRef ≠ 0 := hzRef.ne'
  rw [classicGap_def]; field_simp [hzRef']; ring

/-- Reciprocal-ratio antisymmetry: $\varrho(cz^*, z^*) = -\varrho(z^*/c, z^*)$ for $c, z^* > 0$. -/
theorem squeezedGap_mul_eq_neg_squeezedGap_div {c zRef : ℝ} (hc : 0 < c) (hzRef : 0 < zRef) :
    squeezedGap (c * zRef) zRef = -squeezedGap (zRef / c) zRef := by
  have hc' : c ≠ 0 := hc.ne'
  have hzRef' : zRef ≠ 0 := hzRef.ne'
  have hsum₁ : c * zRef + zRef ≠ 0 := by positivity
  have hsum₂ : zRef / c + zRef ≠ 0 := by positivity
  rw [squeezedGap_def, squeezedGap_def]; field_simp [hc', hzRef', hsum₁, hsum₂]; ring

/-- At twice the reference duration, the classic relative gap equals $1$. -/
theorem classicGap_two_mul {zRef : ℝ} (hzRef : 0 < zRef) : classicGap (2 * zRef) zRef = 1 := by
  have hzRef' : zRef ≠ 0 := hzRef.ne'; rw [classicGap_def]; field_simp [hzRef']; ring

/-- At half the reference duration, the classic relative gap equals $-1 / 2$ rather than $-1$. -/
theorem classicGap_half {zRef : ℝ} (hzRef : 0 < zRef) : classicGap (zRef / 2) zRef = -1 / 2 := by
  have hzRef' : zRef ≠ 0 := hzRef.ne'; rw [classicGap_def]; field_simp [hzRef']; ring

/-- At twice the reference duration, the squeezed gap equals $1 / 3$. -/
theorem squeezedGap_two_mul {zRef : ℝ} (hzRef : 0 < zRef) :
    squeezedGap (2 * zRef) zRef = 1 / 3 := by
  have hzRef' : zRef ≠ 0 := hzRef.ne'
  have hsum : 2 * zRef + zRef ≠ 0 := by positivity
  rw [squeezedGap_def]; field_simp [hzRef', hsum]; ring

/-- At half the reference duration, the squeezed gap equals $-1 / 3$, symmetric to $2 z^*$. -/
theorem squeezedGap_half {zRef : ℝ} (hzRef : 0 < zRef) :
    squeezedGap (zRef / 2) zRef = -1 / 3 := by
  have hzRef' : zRef ≠ 0 := hzRef.ne'
  have hsum : zRef / 2 + zRef ≠ 0 := by positivity
  rw [squeezedGap_def]; field_simp [hzRef', hsum]; ring

/-- Strict convexity of `squeezedToGap` ($r \mapsto 2r / (1 - r)$) on $(-1, 1)$. -/
theorem strictConvexOn_squeezedToGap : StrictConvexOn ℝ (Ioo (-1) 1) squeezedToGap := by
  refine ⟨convex_Ioo (-1) 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hu : 0 < 1 - x := sub_pos.mpr hx.2
  have hv : 0 < 1 - y := sub_pos.mpr hy.2
  have huv : 0 < 1 - (a * x + b * y) := by
    have h1 : a * x + b * y < a * 1 + b * 1 :=
      add_lt_add (mul_lt_mul_of_pos_left hx.2 ha) (mul_lt_mul_of_pos_left hy.2 hb)
    linarith
  have hsq_pos : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  suffices hpos :
      0 < a * squeezedToGap x + b * squeezedToGap y - squeezedToGap (a * x + b * y) by linarith
  have hb_eq : b = 1 - a := by linarith
  have hident :
      a * squeezedToGap x + b * squeezedToGap y - squeezedToGap (a * x + b * y) =
        2 * a * b * (x - y) ^ 2 / ((1 - x) * (1 - y) * (1 - (a * x + b * y))) := by
    simp only [squeezedToGap_def]; field_simp [hu.ne', hv.ne', huv.ne']; subst hb_eq; ring
  rw [hident]; positivity

/-! ### 2. Checker-Accepted Envelope and Normalized Primal Integral $\Lambda(\Gamma)$ -/

/-- A sampled route recorded during a solver run: wall-clock `timestamp`, original-function
`duration`, and `accepted` flag indicating acceptance by the reference checker. -/
@[ext]
structure IncumbentSample where
  /-- Wall-clock time (in seconds) at which the route was sampled. -/
  timestamp : ℝ
  /-- Route duration evaluated under the original continuous travel-time functions. -/
  duration : ℝ
  /-- Whether the route was accepted as feasible by the reference checker. -/
  accepted : Bool

private lemma foldl_min_mem_and_le (x : ℝ) (xs : List ℝ) :
    xs.foldl min x ∈ x :: xs ∧ ∀ y ∈ x :: xs, xs.foldl min x ≤ y := by
  induction xs generalizing x with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨hmem, hle⟩ := ih (min x z)
    simp only [List.foldl_cons]
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rcases List.mem_cons.mp hmem with hmin | hzs
      · rcases min_choice x z with hxz | hxz
        · rw [hmin, hxz]; exact List.mem_cons_self
        · rw [hmin, hxz]; exact List.mem_cons_of_mem x List.mem_cons_self
      · exact List.mem_cons_of_mem x (List.mem_cons_of_mem z hzs)
    · rcases List.mem_cons.mp hy with hyx | hy'
      · rw [hyx]; exact le_trans (hle (min x z) List.mem_cons_self) (min_le_left x z)
      · rcases List.mem_cons.mp hy' with hyz | hzs
        · rw [hyz]; exact le_trans (hle (min x z) List.mem_cons_self) (min_le_right x z)
        · exact hle y (List.mem_cons_of_mem (min x z) hzs)

private lemma list_min?_eq_some_iff {xs : List ℝ} {m : ℝ} :
    xs.min? = some m ↔ m ∈ xs ∧ ∀ y ∈ xs, m ≤ y := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.min?_cons', Option.some.injEq]
    obtain ⟨hmem, hle⟩ := foldl_min_mem_and_le x xs
    exact ⟨fun h ↦ h ▸ ⟨hmem, hle⟩, fun ⟨hm_mem, hm_le⟩ ↦ le_antisymm (hle m hm_mem) (hm_le _ hmem)⟩

/-- List of durations of all checker-accepted samples in `traj` recorded at or before time `t`. -/
def acceptedDurationsUpTo (traj : List IncumbentSample) (t : ℝ) : List ℝ :=
  (traj.filter fun s ↦ s.accepted && @decide (s.timestamp ≤ t) (Classical.propDecidable _)).map
    IncumbentSample.duration
/-- Unfolding lemma for `acceptedDurationsUpTo`. -/
lemma acceptedDurationsUpTo_def (traj : List IncumbentSample) (t : ℝ) :
    acceptedDurationsUpTo traj t =
      (traj.filter fun s ↦ s.accepted && @decide (s.timestamp ≤ t) (Classical.propDecidable _)).map
        IncumbentSample.duration := rfl
/-- On an empty trajectory, `acceptedDurationsUpTo` is empty. -/
@[simp, grind =]
lemma acceptedDurationsUpTo_nil (t : ℝ) : acceptedDurationsUpTo [] t = [] := rfl
/-- Membership characterization for `acceptedDurationsUpTo`. -/
@[simp, grind =]
theorem mem_acceptedDurationsUpTo (traj : List IncumbentSample) (t z : ℝ) :
    z ∈ acceptedDurationsUpTo traj t ↔
      ∃ s ∈ traj, (s.accepted = true ∧ s.timestamp ≤ t) ∧ s.duration = z := by
  simp [acceptedDurationsUpTo_def, and_assoc]

/-- Best (minimum) checker-accepted route duration available at time `t`, or `none` prior to the
first checker-accepted sample. -/
def bestAcceptedDurationAt (traj : List IncumbentSample) (t : ℝ) : Option ℝ :=
  (acceptedDurationsUpTo traj t).min?
/-- Unfolding lemma for `bestAcceptedDurationAt`. -/
lemma bestAcceptedDurationAt_def (traj : List IncumbentSample) (t : ℝ) :
    bestAcceptedDurationAt traj t = (acceptedDurationsUpTo traj t).min? := rfl
/-- On an empty trajectory, `bestAcceptedDurationAt` is `none`. -/
@[simp, grind =]
lemma bestAcceptedDurationAt_nil (t : ℝ) : bestAcceptedDurationAt [] t = none := rfl

/-- `bestAcceptedDurationAt traj t = none` holds iff no accepted sample in `traj` has timestamp
`≤ t`. -/
@[simp, grind =]
theorem bestAcceptedDurationAt_eq_none_iff (traj : List IncumbentSample) (t : ℝ) :
    bestAcceptedDurationAt traj t = none ↔
      ∀ s ∈ traj, s.accepted = true → t < s.timestamp := by
  rw [bestAcceptedDurationAt_def, List.min?_eq_none_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h s hs hacc
    by_contra hle; push Not at hle
    exact h s.duration ((mem_acceptedDurationsUpTo traj t s.duration).mpr ⟨s, hs, ⟨hacc, hle⟩, rfl⟩)
  · intro h z hz
    obtain ⟨s, hs, ⟨hacc, hle⟩, _⟩ := (mem_acceptedDurationsUpTo traj t z).mp hz
    exact (not_lt_of_ge hle) (h s hs hacc)

/-- `bestAcceptedDurationAt traj t = some z` characterizes `z` as the minimum duration among all
accepted samples recorded up to time `t`. -/
theorem bestAcceptedDurationAt_eq_some_iff (traj : List IncumbentSample) (t z : ℝ) :
    bestAcceptedDurationAt traj t = some z ↔
      (∃ s ∈ traj, (s.accepted = true ∧ s.timestamp ≤ t) ∧ s.duration = z) ∧
        ∀ s ∈ traj, s.accepted = true → s.timestamp ≤ t → z ≤ s.duration := by
  rw [bestAcceptedDurationAt_def, list_min?_eq_some_iff, mem_acceptedDurationsUpTo]
  refine and_congr_right fun _ ↦ ⟨fun h s hs hacc hle ↦ ?_, fun h y hy ↦ ?_⟩
  · exact h s.duration ((mem_acceptedDurationsUpTo traj t s.duration).mpr
      ⟨s, hs, ⟨hacc, hle⟩, rfl⟩)
  · obtain ⟨s, hs, ⟨hacc, hle⟩, rfl⟩ := (mem_acceptedDurationsUpTo traj t y).mp hy
    exact h s hs hacc hle

/-- Instantaneous squeezed gap $\varrho(z_{\mathrm{best}}(t), z^*)$ of the checker-accepted
best-so-far envelope, held at $1$ before the first checker-accepted incumbent. -/
def instantSqueezedGap (traj : List IncumbentSample) (zRef t : ℝ) : ℝ :=
  finalSqueezedGap (bestAcceptedDurationAt traj t) zRef
/-- Unfolding lemma for `instantSqueezedGap`. -/
lemma instantSqueezedGap_def (traj : List IncumbentSample) (zRef t : ℝ) :
    instantSqueezedGap traj zRef t = finalSqueezedGap (bestAcceptedDurationAt traj t) zRef := rfl
/-- Pointwise evaluation of `instantSqueezedGap`. -/
@[simp, grind =]
lemma instantSqueezedGap_apply (traj : List IncumbentSample) (zRef t : ℝ) :
    instantSqueezedGap traj zRef t = finalSqueezedGap (bestAcceptedDurationAt traj t) zRef := rfl

/-- Instantaneous squeezed gap lies in $(-1, 1]$ at every time $t$ whenever $z^* > 0$ and all
accepted route durations are positive. -/
theorem instantSqueezedGap_mem_Ioc {traj : List IncumbentSample} {zRef : ℝ}
    (hzRef : 0 < zRef) (hpos : ∀ s ∈ traj, s.accepted = true → 0 < s.duration) (t : ℝ) :
    instantSqueezedGap traj zRef t ∈ Ioc (-1) 1 := by
  refine finalSqueezedGap_mem_Ioc (fun z hz ↦ ?_) hzRef
  obtain ⟨⟨s, hs, ⟨hacc, _⟩, rfl⟩, _⟩ := (bestAcceptedDurationAt_eq_some_iff traj t z).mp hz
  exact hpos s hs hacc

/-- Because the set of checker-accepted samples up to time $t$ can only grow with $t$ and positive
durations have squeezed gaps strictly below $1$, `instantSqueezedGap traj zRef` is antitone. -/
theorem antitone_instantSqueezedGap {traj : List IncumbentSample} {zRef : ℝ}
    (hzRef : 0 < zRef) (hpos : ∀ s ∈ traj, s.accepted = true → 0 < s.duration) :
    Antitone (instantSqueezedGap traj zRef) := by
  intro t₁ t₂ ht
  rw [instantSqueezedGap_def, instantSqueezedGap_def]
  cases h₁ : bestAcceptedDurationAt traj t₁ with
  | none =>
    simp only [finalSqueezedGap_none]; exact (instantSqueezedGap_mem_Ioc hzRef hpos t₂).2
  | some z₁ =>
    obtain ⟨⟨s₁, hs₁, ⟨hacc₁, hle₁⟩, rfl⟩, _⟩ :=
      (bestAcceptedDurationAt_eq_some_iff traj t₁ z₁).mp h₁
    have hle₁' : s₁.timestamp ≤ t₂ := le_trans hle₁ ht
    cases h₂ : bestAcceptedDurationAt traj t₂ with
    | none =>
      exfalso
      exact (not_lt_of_ge hle₁') ((bestAcceptedDurationAt_eq_none_iff traj t₂).mp h₂ s₁ hs₁ hacc₁)
    | some z₂ =>
      obtain ⟨⟨s₂, hs₂, ⟨hacc₂, _⟩, rfl⟩, hmin₂⟩ :=
        (bestAcceptedDurationAt_eq_some_iff traj t₂ z₂).mp h₂
      simp only [finalSqueezedGap_some]
      exact (squeezedGap_le_squeezedGap_iff (hpos s₂ hs₂ hacc₂) (hpos s₁ hs₁ hacc₁) hzRef).mpr
        (hmin₂ s₁ hs₁ hacc₁ hle₁')

/-- Unconditional interval integrability of `instantSqueezedGap`. -/
theorem intervalIntegrable_instantSqueezedGap {traj : List IncumbentSample} {zRef : ℝ}
    (hzRef : 0 < zRef) (hpos : ∀ s ∈ traj, s.accepted = true → 0 < s.duration) (a b : ℝ) :
    IntervalIntegrable (instantSqueezedGap traj zRef) volume a b :=
  (antitone_instantSqueezedGap hzRef hpos).intervalIntegrable

/-- Normalized primal integral
$\Lambda(\Gamma) = \frac{1}{\Gamma} \int_0^\Gamma \varrho(z_{\mathrm{best}}(t), z^*)\,\mathrm{d}t$.
-/
def anytimeScore (traj : List IncumbentSample) (zRef deadline : ℝ) : ℝ :=
  (1 / deadline) * ∫ t in (0 : ℝ)..deadline, instantSqueezedGap traj zRef t
/-- Unfolding lemma for `anytimeScore`. -/
lemma anytimeScore_def (traj : List IncumbentSample) (zRef deadline : ℝ) :
    anytimeScore traj zRef deadline =
      (1 / deadline) * ∫ t in (0 : ℝ)..deadline, instantSqueezedGap traj zRef t := rfl
/-- Pointwise evaluation of `anytimeScore`. -/
@[simp, grind =]
lemma anytimeScore_apply (traj : List IncumbentSample) (zRef deadline : ℝ) :
    anytimeScore traj zRef deadline =
      (1 / deadline) * ∫ t in (0 : ℝ)..deadline, instantSqueezedGap traj zRef t := rfl

private lemma integral_two_step {f : ℝ → ℝ} {t₁ d c₀ c₁ : ℝ}
    (ht₁₀ : 0 ≤ t₁) (ht₁d : t₁ ≤ d)
    (h₀ : EqOn f (fun _ ↦ c₀) (Ioo 0 t₁)) (h₁ : EqOn f (fun _ ↦ c₁) (Ioo t₁ d)) :
    ∫ t in (0 : ℝ)..d, f t = t₁ * c₀ + (d - t₁) * c₁ := by
  have hint₀ : IntervalIntegrable f volume 0 t₁ :=
    intervalIntegrable_const.congr_uIoo (by rwa [uIoo_of_le ht₁₀, eqOn_comm])
  have hint₁ : IntervalIntegrable f volume t₁ d :=
    intervalIntegrable_const.congr_uIoo (by rwa [uIoo_of_le ht₁d, eqOn_comm])
  rw [← intervalIntegral.integral_add_adjacent_intervals hint₀ hint₁,
    intervalIntegral.integral_congr_Ioo_of_le ht₁₀ h₀,
    intervalIntegral.integral_congr_Ioo_of_le ht₁d h₁]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Lower sandwich bound: `anytimeScore` at `deadline > 0` is at least the final squeezed gap. -/
theorem instantSqueezedGap_deadline_le_anytimeScore {traj : List IncumbentSample}
    {zRef deadline : ℝ} (hdead : 0 < deadline) (hzRef : 0 < zRef)
    (hpos : ∀ s ∈ traj, s.accepted = true → 0 < s.duration) :
    instantSqueezedGap traj zRef deadline ≤ anytimeScore traj zRef deadline := by
  have hint := intervalIntegrable_instantSqueezedGap hzRef hpos 0 deadline
  have hanti := antitone_instantSqueezedGap hzRef hpos
  have hmono :
      ∫ _ in (0 : ℝ)..deadline, instantSqueezedGap traj zRef deadline ≤
        ∫ t in (0 : ℝ)..deadline, instantSqueezedGap traj zRef t :=
    intervalIntegral.integral_mono_on hdead.le intervalIntegrable_const hint fun _ ht ↦ hanti ht.2
  rw [anytimeScore_def]
  calc
    instantSqueezedGap traj zRef deadline =
        (1 / deadline) * ∫ _ in (0 : ℝ)..deadline, instantSqueezedGap traj zRef deadline := by
      simp [intervalIntegral.integral_const, hdead.ne']
    _ ≤ (1 / deadline) * ∫ t in (0 : ℝ)..deadline, instantSqueezedGap traj zRef t :=
      mul_le_mul_of_nonneg_left hmono (by positivity)

/-- Upper sandwich bound: `anytimeScore` at `deadline > 0` never exceeds the initial squeezed gap at
$t = 0$. -/
theorem anytimeScore_le_instantSqueezedGap_zero {traj : List IncumbentSample}
    {zRef deadline : ℝ} (hdead : 0 < deadline) (hzRef : 0 < zRef)
    (hpos : ∀ s ∈ traj, s.accepted = true → 0 < s.duration) :
    anytimeScore traj zRef deadline ≤ instantSqueezedGap traj zRef 0 := by
  have hint := intervalIntegrable_instantSqueezedGap hzRef hpos 0 deadline
  have hanti := antitone_instantSqueezedGap hzRef hpos
  have hmono :
      ∫ t in (0 : ℝ)..deadline, instantSqueezedGap traj zRef t ≤
        ∫ _ in (0 : ℝ)..deadline, instantSqueezedGap traj zRef 0 :=
    intervalIntegral.integral_mono_on hdead.le hint intervalIntegrable_const fun _ ht ↦ hanti ht.1
  rw [anytimeScore_def]
  calc
    (1 / deadline) * ∫ t in (0 : ℝ)..deadline, instantSqueezedGap traj zRef t ≤
        (1 / deadline) * ∫ _ in (0 : ℝ)..deadline, instantSqueezedGap traj zRef 0 :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = instantSqueezedGap traj zRef 0 := by simp [intervalIntegral.integral_const, hdead.ne']

/-- For `deadline > 0`, `zRef > 0`, and positive accepted durations, `anytimeScore` lies in
$(-1, 1]$. -/
theorem anytimeScore_mem_Ioc {traj : List IncumbentSample} {zRef deadline : ℝ}
    (hdead : 0 < deadline) (hzRef : 0 < zRef)
    (hpos : ∀ s ∈ traj, s.accepted = true → 0 < s.duration) :
    anytimeScore traj zRef deadline ∈ Ioc (-1) 1 :=
  ⟨lt_of_lt_of_le (instantSqueezedGap_mem_Ioc hzRef hpos deadline).1
      (instantSqueezedGap_deadline_le_anytimeScore hdead hzRef hpos),
    le_trans (anytimeScore_le_instantSqueezedGap_zero hdead hzRef hpos)
      (instantSqueezedGap_mem_Ioc hzRef hpos 0).2⟩

/-- If no checker-accepted route arrives strictly before `deadline`, `anytimeScore` equals $1$. -/
theorem anytimeScore_eq_one_of_no_accepted_before {traj : List IncumbentSample}
    {zRef deadline : ℝ} (hdead : 0 < deadline)
    (hnone : ∀ s ∈ traj, s.accepted = true → deadline ≤ s.timestamp) :
    anytimeScore traj zRef deadline = 1 := by
  have heq : EqOn (instantSqueezedGap traj zRef) (fun _ ↦ (1 : ℝ)) (Ioo 0 deadline) := by
    intro t ht
    have hnone_t : bestAcceptedDurationAt traj t = none :=
      (bestAcceptedDurationAt_eq_none_iff traj t).mpr fun s hs hacc ↦
        lt_of_lt_of_le ht.2 (hnone s hs hacc)
    simp [hnone_t]
  rw [anytimeScore_def, intervalIntegral.integral_congr_Ioo_of_le hdead.le heq]
  simp [hdead.ne']

/-- If at least one checker-accepted route with positive duration arrives strictly before
`deadline`, `anytimeScore` is strictly below $1$. -/
theorem anytimeScore_lt_one_of_exists_accepted_before {traj : List IncumbentSample}
    {zRef deadline : ℝ} (hdead : 0 < deadline) (hzRef : 0 < zRef)
    (hpos : ∀ s ∈ traj, s.accepted = true → 0 < s.duration)
    (hex : ∃ s ∈ traj, s.accepted = true ∧ s.timestamp < deadline) :
    anytimeScore traj zRef deadline < 1 := by
  obtain ⟨s, hs, hacc, hlt⟩ := hex
  let tStar : ℝ := max 0 s.timestamp
  have ht₀ : 0 ≤ tStar := le_max_left 0 s.timestamp
  have htd : tStar < deadline := max_lt hdead hlt
  have hint₁ := intervalIntegrable_instantSqueezedGap hzRef hpos 0 tStar
  have hint₂ := intervalIntegrable_instantSqueezedGap hzRef hpos tStar deadline
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
  have hle₁ : ∫ t in (0 : ℝ)..tStar, instantSqueezedGap traj zRef t ≤ tStar := by
    calc
      ∫ t in (0 : ℝ)..tStar, instantSqueezedGap traj zRef t ≤ ∫ _ in (0 : ℝ)..tStar, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht₀ hint₁ intervalIntegrable_const
          fun t _ ↦ (instantSqueezedGap_mem_Ioc hzRef hpos t).2
      _ = tStar := by simp
  have hgap_lt : squeezedGap s.duration zRef < 1 := squeezedGap_lt_one (hpos s hs hacc) hzRef
  have hle₂ :
      ∫ t in tStar..deadline, instantSqueezedGap traj zRef t ≤
        (deadline - tStar) * squeezedGap s.duration zRef := by
    calc
      ∫ t in tStar..deadline, instantSqueezedGap traj zRef t ≤
          ∫ _ in tStar..deadline, squeezedGap s.duration zRef :=
        intervalIntegral.integral_mono_on htd.le hint₂ intervalIntegrable_const fun t ht ↦ by
          have hts : s.timestamp ≤ t := le_trans (le_max_right 0 s.timestamp) ht.1
          cases hb : bestAcceptedDurationAt traj t with
          | none =>
            exfalso
            exact (not_lt_of_ge hts)
              ((bestAcceptedDurationAt_eq_none_iff traj t).mp hb s hs hacc)
          | some z =>
            obtain ⟨⟨s', hs', ⟨hacc', _⟩, rfl⟩, hmin⟩ :=
              (bestAcceptedDurationAt_eq_some_iff traj t z).mp hb
            simp only [instantSqueezedGap_def, finalSqueezedGap_some, hb]
            exact (squeezedGap_le_squeezedGap_iff (hpos s' hs' hacc') (hpos s hs hacc) hzRef).mpr
              (hmin s hs hacc hts)
      _ = (deadline - tStar) * squeezedGap s.duration zRef := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hsum_lt : ∫ t in (0 : ℝ)..deadline, instantSqueezedGap traj zRef t < deadline := by
    rw [← hsplit]
    have hstrict : (deadline - tStar) * squeezedGap s.duration zRef < (deadline - tStar) * 1 :=
      mul_lt_mul_of_pos_left hgap_lt (sub_pos.mpr htd)
    linarith
  rw [anytimeScore_def, one_div_mul_eq_div, div_lt_one hdead]; exact hsum_lt

/-- Exact washout characterization: for `deadline > 0`, `zRef > 0`, and positive accepted
durations, $\Lambda(\Gamma) = 1$ iff no accepted route arrives strictly before $\Gamma$. -/
theorem anytimeScore_eq_one_iff {traj : List IncumbentSample} {zRef deadline : ℝ}
    (hdead : 0 < deadline) (hzRef : 0 < zRef)
    (hpos : ∀ s ∈ traj, s.accepted = true → 0 < s.duration) :
    anytimeScore traj zRef deadline = 1 ↔
      ∀ s ∈ traj, s.accepted = true → deadline ≤ s.timestamp := by
  refine ⟨fun heq s hs hacc ↦ ?_, anytimeScore_eq_one_of_no_accepted_before hdead⟩
  by_contra hlt; push Not at hlt
  exact (ne_of_lt (anytimeScore_lt_one_of_exists_accepted_before hdead hzRef hpos
    ⟨s, hs, hacc, hlt⟩)) heq

/-- Closed-form step formula for a single accepted incumbent arriving at $t_1 \in [0, \Gamma]$:
$\Lambda(\Gamma) = (t_1 + (\Gamma - t_1)\varrho(z_1, z^*)) / \Gamma$. -/
theorem anytimeScore_singleton {t₁ z₁ zRef deadline : ℝ}
    (ht₁₀ : 0 ≤ t₁) (ht₁d : t₁ ≤ deadline) :
    anytimeScore [⟨t₁, z₁, true⟩] zRef deadline =
      (t₁ + (deadline - t₁) * squeezedGap z₁ zRef) / deadline := by
  have heq₁ : EqOn (instantSqueezedGap [⟨t₁, z₁, true⟩] zRef) (fun _ ↦ (1 : ℝ)) (Ioo 0 t₁) := by
    intro t ht
    have hnone : bestAcceptedDurationAt [⟨t₁, z₁, true⟩] t = none :=
      (bestAcceptedDurationAt_eq_none_iff [⟨t₁, z₁, true⟩] t).mpr fun s hs _ ↦ by
        simp only [List.mem_singleton] at hs; subst hs; exact ht.2
    simp [hnone]
  have heq₂ : EqOn (instantSqueezedGap [⟨t₁, z₁, true⟩] zRef)
      (fun _ ↦ squeezedGap z₁ zRef) (Ioo t₁ deadline) := by
    intro t ht
    have hsome : bestAcceptedDurationAt [⟨t₁, z₁, true⟩] t = some z₁ :=
      (bestAcceptedDurationAt_eq_some_iff [⟨t₁, z₁, true⟩] t z₁).mpr
        ⟨⟨⟨t₁, z₁, true⟩, List.mem_singleton_self _, ⟨rfl, ht.1.le⟩, rfl⟩, fun s hs _ _ ↦ by
          simp only [List.mem_singleton] at hs; subst hs; exact le_refl _⟩
    simp [hsome]
  rw [anytimeScore_def, integral_two_step ht₁₀ ht₁d heq₁ heq₂]; ring

/-- Filtering a trajectory to its checker-accepted samples leaves `acceptedDurationsUpTo`
unchanged at every time `t`. -/
@[simp, grind =]
theorem acceptedDurationsUpTo_filter_accepted (traj : List IncumbentSample) (t : ℝ) :
    acceptedDurationsUpTo (traj.filter IncumbentSample.accepted) t =
      acceptedDurationsUpTo traj t := by
  simp only [acceptedDurationsUpTo_def, List.filter_filter]
  congr 2; ext s; cases s.accepted <;> simp

/-- Filtering out checker-rejected routes leaves `instantSqueezedGap` identically unchanged. -/
@[grind =]
theorem instantSqueezedGap_filter_accepted (traj : List IncumbentSample) (zRef t : ℝ) :
    instantSqueezedGap (traj.filter IncumbentSample.accepted) zRef t =
      instantSqueezedGap traj zRef t := by simp [bestAcceptedDurationAt_def]

/-- Filtering out checker-rejected routes leaves `anytimeScore` unchanged. -/
@[grind =]
theorem anytimeScore_filter_accepted (traj : List IncumbentSample) (zRef deadline : ℝ) :
    anytimeScore (traj.filter IncumbentSample.accepted) zRef deadline =
      anytimeScore traj zRef deadline := by
  simp only [anytimeScore_def, instantSqueezedGap_filter_accepted]

/-- Appending a checker-rejected sample leaves `instantSqueezedGap` unchanged at every time `t`. -/
theorem instantSqueezedGap_append_rejected (traj : List IncumbentSample)
    {s : IncumbentSample} (hrej : s.accepted = false) (zRef t : ℝ) :
    instantSqueezedGap (traj ++ [s]) zRef t = instantSqueezedGap traj zRef t := by
  simp [bestAcceptedDurationAt_def, acceptedDurationsUpTo_def, List.filter_append, hrej]

/-- Appending a checker-rejected sample leaves `anytimeScore` unchanged. -/
theorem anytimeScore_append_rejected (traj : List IncumbentSample)
    {s : IncumbentSample} (hrej : s.accepted = false) (zRef deadline : ℝ) :
    anytimeScore (traj ++ [s]) zRef deadline = anytimeScore traj zRef deadline := by
  simp only [anytimeScore_def, instantSqueezedGap_append_rejected traj hrej]

/-- Appending any sample stamped at `deadline` leaves `anytimeScore` over `[0, deadline]`
(`0 ≤ deadline`) invariant, since `instantSqueezedGap` is unchanged on `(0, deadline)`. -/
theorem anytimeScore_append_at_deadline (traj : List IncumbentSample)
    {sTerm : IncumbentSample} {zRef deadline : ℝ} (hdead : 0 ≤ deadline)
    (hterm : sTerm.timestamp = deadline) :
    anytimeScore (traj ++ [sTerm]) zRef deadline = anytimeScore traj zRef deadline := by
  rw [anytimeScore_def, anytimeScore_def]; congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le hdead fun t ht ↦ ?_
  have hnotle : ¬ sTerm.timestamp ≤ t := not_le_of_gt (hterm ▸ ht.2)
  have hacc_eq : acceptedDurationsUpTo (traj ++ [sTerm]) t = acceptedDurationsUpTo traj t := by
    simp [acceptedDurationsUpTo_def, List.filter_append, hnotle]
  simp [bestAcceptedDurationAt_def, hacc_eq]

/-- Appending an accepted terminal route at `deadline` that does not strictly improve the
preceding checker-accepted envelope leaves `bestAcceptedDurationAt` unchanged at every time `t`
(including `t = deadline`). -/
theorem bestAcceptedDurationAt_append_terminal_nonimproving (traj : List IncumbentSample)
    {deadline zTerm : ℝ}
    (hprev : ∃ s ∈ traj, s.accepted = true ∧ s.timestamp ≤ deadline ∧ s.duration ≤ zTerm)
    (t : ℝ) :
    bestAcceptedDurationAt (traj ++ [⟨deadline, zTerm, true⟩]) t =
      bestAcceptedDurationAt traj t := by
  by_cases htd : deadline ≤ t
  · obtain ⟨s₀, hs₀, hacc₀, hts₀, hdur₀⟩ := hprev
    have hts₀' : s₀.timestamp ≤ t := le_trans hts₀ htd
    cases hb : bestAcceptedDurationAt traj t with
    | none =>
      exfalso
      exact (not_lt_of_ge hts₀') ((bestAcceptedDurationAt_eq_none_iff traj t).mp hb s₀ hs₀ hacc₀)
    | some m =>
      obtain ⟨⟨sm, hsm, ⟨haccm, htsm⟩, rfl⟩, hmin⟩ :=
        (bestAcceptedDurationAt_eq_some_iff traj t m).mp hb
      have hm_le_term : sm.duration ≤ zTerm := le_trans (hmin s₀ hs₀ hacc₀ hts₀') hdur₀
      refine (bestAcceptedDurationAt_eq_some_iff (traj ++ [⟨deadline, zTerm, true⟩]) t
        sm.duration).mpr ⟨⟨sm, List.mem_append_left _ hsm, ⟨haccm, htsm⟩, rfl⟩, ?_⟩
      intro s hs hacc hts
      rcases List.mem_append.mp hs with h_in | h_end
      · exact hmin s h_in hacc hts
      · simp only [List.mem_singleton] at h_end; subst h_end; exact hm_le_term
  · have hacc_eq :
        acceptedDurationsUpTo (traj ++ [⟨deadline, zTerm, true⟩]) t =
          acceptedDurationsUpTo traj t := by
      simp [acceptedDurationsUpTo_def, List.filter_append, htd]
    simp [bestAcceptedDurationAt_def, hacc_eq]

/-- Appending a non-improving accepted terminal route at `deadline` leaves `instantSqueezedGap`
identically unchanged everywhere (including the final gap at `t = deadline`). -/
theorem instantSqueezedGap_append_terminal_nonimproving (traj : List IncumbentSample)
    {deadline zTerm : ℝ}
    (hprev : ∃ s ∈ traj, s.accepted = true ∧ s.timestamp ≤ deadline ∧ s.duration ≤ zTerm)
    (zRef t : ℝ) :
    instantSqueezedGap (traj ++ [⟨deadline, zTerm, true⟩]) zRef t =
      instantSqueezedGap traj zRef t := by
  simp [bestAcceptedDurationAt_append_terminal_nonimproving traj hprev t]

/-- Extended-real shifted classic gap $1 + g(z_{\mathrm{best}}(t), z^*) = z_{\mathrm{best}}(t)/z^*$
valued in $[0, +\infty]$, equal to $\top$ prior to the first checker-accepted incumbent. -/
def extendedClassicGapPlusOne (traj : List IncumbentSample) (zRef t : ℝ) : ℝ≥0∞ :=
  match bestAcceptedDurationAt traj t with
  | none => ⊤
  | some z => ENNReal.ofReal (classicGap z zRef + 1)
/-- Unfolding lemma for `extendedClassicGapPlusOne`. -/
lemma extendedClassicGapPlusOne_def (traj : List IncumbentSample) (zRef t : ℝ) :
    extendedClassicGapPlusOne traj zRef t =
      match bestAcceptedDurationAt traj t with
      | none => ⊤
      | some z => ENNReal.ofReal (classicGap z zRef + 1) := rfl
/-- Before any accepted route arrives, `extendedClassicGapPlusOne` takes value `⊤`. -/
@[simp, grind =]
lemma extendedClassicGapPlusOne_of_none {traj : List IncumbentSample} {zRef t : ℝ}
    (h : bestAcceptedDurationAt traj t = none) :
    extendedClassicGapPlusOne traj zRef t = ⊤ := by simp [extendedClassicGapPlusOne_def, h]

/-- Whenever the first checker-accepted incumbent arrives at $t_1 \in (0, \Gamma]$, the Lebesgue
integral of `extendedClassicGapPlusOne` over $[0, \Gamma]$ diverges to $+\infty$ (`⊤`), proving no
finite time-averaged classic gap exists. -/
theorem lintegral_extendedClassicGapPlusOne_eq_top {traj : List IncumbentSample}
    {zRef t₁ deadline : ℝ} (ht₁_pos : 0 < t₁) (ht₁_le : t₁ ≤ deadline)
    (hfirst : ∀ s ∈ traj, s.accepted = true → t₁ ≤ s.timestamp) :
    ∫⁻ t in Icc 0 deadline, extendedClassicGapPlusOne traj zRef t = ⊤ := by
  have hsub : Ico 0 t₁ ⊆ Icc 0 deadline := fun t ht ↦ ⟨ht.1, le_trans ht.2.le ht₁_le⟩
  have htop_on : ∀ t ∈ Ico 0 t₁, extendedClassicGapPlusOne traj zRef t = ⊤ := fun t ht ↦
    extendedClassicGapPlusOne_of_none <|
      (bestAcceptedDurationAt_eq_none_iff traj t).mpr fun s hs hacc ↦
        lt_of_lt_of_le ht.2 (hfirst s hs hacc)
  have hvol_pos : (0 : ℝ≥0∞) < volume (Ico 0 t₁) := by
    rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_pos.mpr ht₁_pos
  have hsub_int : ∫⁻ t in Ico 0 t₁, extendedClassicGapPlusOne traj zRef t = ⊤ := by
    rw [setLIntegral_congr_fun measurableSet_Ico htop_on, lintegral_const,
      Measure.restrict_apply_univ, ENNReal.top_mul hvol_pos.ne']
  exact top_unique (hsub_int ▸ lintegral_mono_set hsub)

/-- Even when an accepted route is already available at $t = 0$ and strictly improves from $z_0$ to
$z_1$ at $t = \Gamma / 2$ ($0 < z_1 < z_0$), `squeezedToGap` strictly underestimates the
time-averaged classic gap by strict Jensen convexity. -/
theorem squeezedToGap_anytimeScore_lt_avg_classicGap {z₀ z₁ zRef deadline : ℝ}
    (hdead : 0 < deadline) (hzRef : 0 < zRef) (hz₁ : 0 < z₁) (hz₁₀ : z₁ < z₀) :
    let traj : List IncumbentSample := [⟨0, z₀, true⟩, ⟨deadline / 2, z₁, true⟩]
    squeezedToGap (anytimeScore traj zRef deadline) <
      (1 / deadline) *
        ∫ t in (0 : ℝ)..deadline, squeezedToGap (instantSqueezedGap traj zRef t) := by
  intro traj
  have hz₀ : 0 < z₀ := lt_trans hz₁ hz₁₀
  have hhalf_le : deadline / 2 ≤ deadline := by linarith
  have hhalf_nonneg : 0 ≤ deadline / 2 := by positivity
  have hd : deadline ≠ 0 := hdead.ne'
  have heq₁ : EqOn (instantSqueezedGap traj zRef)
      (fun _ ↦ squeezedGap z₀ zRef) (Ioo 0 (deadline / 2)) := by
    intro t ht
    have hsome : bestAcceptedDurationAt traj t = some z₀ := by
      refine (bestAcceptedDurationAt_eq_some_iff traj t z₀).mpr
        ⟨⟨⟨0, z₀, true⟩, by simp [traj], ⟨rfl, ht.1.le⟩, rfl⟩, fun s hs _ hts ↦ ?_⟩
      simp only [traj, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact le_refl _
      · exfalso; linarith [ht.2]
    simp [hsome]
  have heq₂ : EqOn (instantSqueezedGap traj zRef)
      (fun _ ↦ squeezedGap z₁ zRef) (Ioo (deadline / 2) deadline) := by
    intro t ht
    have hsome : bestAcceptedDurationAt traj t = some z₁ := by
      refine (bestAcceptedDurationAt_eq_some_iff traj t z₁).mpr
        ⟨⟨⟨deadline / 2, z₁, true⟩, by simp [traj], ⟨rfl, ht.1.le⟩, rfl⟩, fun s hs _ _ ↦ ?_⟩
      simp only [traj, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hz₁₀.le
      · exact le_refl _
    simp [hsome]
  have hscore :
      anytimeScore traj zRef deadline =
        (1 / 2 : ℝ) * squeezedGap z₀ zRef + (1 / 2 : ℝ) * squeezedGap z₁ zRef := by
    rw [anytimeScore_def, integral_two_step hhalf_nonneg hhalf_le heq₁ heq₂]; field_simp [hd]; ring
  have havg_g :
      (1 / deadline) * ∫ t in (0 : ℝ)..deadline, squeezedToGap (instantSqueezedGap traj zRef t) =
        (1 / 2 : ℝ) * squeezedToGap (squeezedGap z₀ zRef) +
          (1 / 2 : ℝ) * squeezedToGap (squeezedGap z₁ zRef) := by
    rw [integral_two_step (f := fun t ↦ squeezedToGap (instantSqueezedGap traj zRef t))
      hhalf_nonneg hhalf_le
      (fun t ht ↦ congrArg squeezedToGap (heq₁ ht))
      (fun t ht ↦ congrArg squeezedToGap (heq₂ ht))]
    field_simp [hd]; ring
  have hr₀ : squeezedGap z₀ zRef ∈ Ioo (-1) 1 := squeezedGap_mem_Ioo hz₀ hzRef
  have hr₁ : squeezedGap z₁ zRef ∈ Ioo (-1) 1 := squeezedGap_mem_Ioo hz₁ hzRef
  have hr_ne : squeezedGap z₀ zRef ≠ squeezedGap z₁ zRef :=
    ne_of_gt ((squeezedGap_lt_squeezedGap_iff hz₁ hz₀ hzRef).mpr hz₁₀)
  rw [hscore, havg_g]
  exact strictConvexOn_squeezedToGap.2 hr₀ hr₁ hr_ne (by norm_num) (by norm_num) (by norm_num)

/-! ### 3. Seed Standard Deviation versus Seed Range -/

section SeedDispersion

variable {ι : Type*} [Fintype ι]

/-- Bessel-corrected (`ddof = 1`) sample variance
$\frac{1}{|\iota| - 1} \sum_{i \in \iota} (x_i - \bar{x})^2$, built on
`ProbabilityTheory.sampleSumSqDev`. -/
def unbiasedSampleVar (x : ι → ℝ) : ℝ :=
  ProbabilityTheory.sampleSumSqDev x / ((Fintype.card ι : ℝ) - 1)
/-- Unfolding lemma for `unbiasedSampleVar`. -/
lemma unbiasedSampleVar_def (x : ι → ℝ) :
    unbiasedSampleVar x = ProbabilityTheory.sampleSumSqDev x / ((Fintype.card ι : ℝ) - 1) := rfl
/-- Pointwise evaluation of `unbiasedSampleVar`. -/
@[simp, grind =]
lemma unbiasedSampleVar_apply (x : ι → ℝ) :
    unbiasedSampleVar x = ProbabilityTheory.sampleSumSqDev x / ((Fintype.card ι : ℝ) - 1) := rfl

/-- Bessel-corrected (`ddof = 1`) sample standard deviation $\sqrt{\mathrm{unbiasedSampleVar}(x)}$
across seeds. -/
def unbiasedSampleStd (x : ι → ℝ) : ℝ := √(unbiasedSampleVar x)
/-- Unfolding lemma for `unbiasedSampleStd`. -/
lemma unbiasedSampleStd_def (x : ι → ℝ) : unbiasedSampleStd x = √(unbiasedSampleVar x) := rfl
/-- Pointwise evaluation of `unbiasedSampleStd`. -/
@[simp, grind =]
lemma unbiasedSampleStd_apply (x : ι → ℝ) : unbiasedSampleStd x = √(unbiasedSampleVar x) := rfl

/-- `unbiasedSampleVar` is nonnegative on every finite index type. -/
theorem unbiasedSampleVar_nonneg (x : ι → ℝ) : 0 ≤ unbiasedSampleVar x := by
  rw [unbiasedSampleVar_def]
  rcases lt_or_ge (Fintype.card ι) 2 with hlt | hge
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hzero : ProbabilityTheory.sampleSumSqDev x = 0 :=
      (ProbabilityTheory.sampleSumSqDev_eq_zero_iff_eq x).mpr fun i j ↦
        congrArg x (Subsingleton.elim i j)
    rw [hzero, zero_div]
  · have hden : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hge
      linarith
    exact div_nonneg (ProbabilityTheory.sampleSumSqDev_nonneg x) hden

/-- `unbiasedSampleStd` is nonnegative on every finite index type. -/
theorem unbiasedSampleStd_nonneg (x : ι → ℝ) : 0 ≤ unbiasedSampleStd x := Real.sqrt_nonneg _

/-- Squaring `unbiasedSampleStd` recovers `unbiasedSampleVar`. -/
@[grind =]
theorem sq_unbiasedSampleStd (x : ι → ℝ) : unbiasedSampleStd x ^ 2 = unbiasedSampleVar x :=
  Real.sq_sqrt (unbiasedSampleVar_nonneg x)

/-- Shift invariance of `unbiasedSampleVar`. -/
theorem unbiasedSampleVar_add_const (x : ι → ℝ) (c : ℝ) :
    unbiasedSampleVar (fun i ↦ x i + c) = unbiasedSampleVar x := by
  rw [unbiasedSampleVar_def, ProbabilityTheory.sampleSumSqDev_add_const, ← unbiasedSampleVar_def]

/-- Shift invariance of `unbiasedSampleStd`. -/
theorem unbiasedSampleStd_add_const (x : ι → ℝ) (c : ℝ) :
    unbiasedSampleStd (fun i ↦ x i + c) = unbiasedSampleStd x := by
  rw [unbiasedSampleStd_def, unbiasedSampleVar_add_const, ← unbiasedSampleStd_def]

/-- Quadratic scale equivariance of `unbiasedSampleVar`. -/
theorem unbiasedSampleVar_const_mul (c : ℝ) (x : ι → ℝ) :
    unbiasedSampleVar (fun i ↦ c * x i) = c ^ 2 * unbiasedSampleVar x := by
  rw [unbiasedSampleVar_def, ProbabilityTheory.sampleSumSqDev_const_mul, mul_div_assoc,
    ← unbiasedSampleVar_def]

/-- Absolute-homogeneous scale equivariance of `unbiasedSampleStd`. -/
theorem unbiasedSampleStd_const_mul (c : ℝ) (x : ι → ℝ) :
    unbiasedSampleStd (fun i ↦ c * x i) = |c| * unbiasedSampleStd x := by
  rw [unbiasedSampleStd_def, unbiasedSampleVar_const_mul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← unbiasedSampleStd_def]

/-- Reindexing invariance of `unbiasedSampleVar` along `ι' ≃ ι`. -/
theorem unbiasedSampleVar_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (x : ι → ℝ) :
    unbiasedSampleVar (x ∘ e) = unbiasedSampleVar x := by
  rw [unbiasedSampleVar_def, ProbabilityTheory.sampleSumSqDev_comp_equiv,
    Fintype.card_congr e, ← unbiasedSampleVar_def]

/-- Reindexing invariance of `unbiasedSampleStd` along `ι' ≃ ι`. -/
theorem unbiasedSampleStd_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (x : ι → ℝ) :
    unbiasedSampleStd (x ∘ e) = unbiasedSampleStd x := by
  rw [unbiasedSampleStd_def, unbiasedSampleVar_comp_equiv, ← unbiasedSampleStd_def]

/-- For $|\iota| > 1$, `unbiasedSampleVar x = 0` holds iff all seed values are equal. -/
theorem unbiasedSampleVar_eq_zero_iff (hcard : 1 < Fintype.card ι) (x : ι → ℝ) :
    unbiasedSampleVar x = 0 ↔ ∀ i j, x i = x j := by
  have hden : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  rw [unbiasedSampleVar_def, div_eq_zero_iff, or_iff_left hden,
    ProbabilityTheory.sampleSumSqDev_eq_zero_iff_eq]

/-- For $|\iota| > 1$, `unbiasedSampleStd x = 0` holds iff all seed values are equal. -/
theorem unbiasedSampleStd_eq_zero_iff (hcard : 1 < Fintype.card ι) (x : ι → ℝ) :
    unbiasedSampleStd x = 0 ↔ ∀ i j, x i = x j := by
  rw [unbiasedSampleStd_def, Real.sqrt_eq_zero (unbiasedSampleVar_nonneg x),
    unbiasedSampleVar_eq_zero_iff hcard]

/-- For $|\iota| > 1$, `0 < unbiasedSampleStd x` holds iff at least two seeds differ. -/
theorem unbiasedSampleStd_pos_iff (hcard : 1 < Fintype.card ι) (x : ι → ℝ) :
    0 < unbiasedSampleStd x ↔ ∃ i j, x i ≠ x j := by
  have hne : unbiasedSampleStd x ≠ 0 ↔ ∃ i j, x i ≠ x j := by
    have h := not_congr (unbiasedSampleStd_eq_zero_iff hcard x); push Not at h; exact h
  rw [← hne]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (unbiasedSampleStd_nonneg x) h.symm⟩

/-- Bessel unbiasedness across seed grids: for any probability space $(\Omega, P)$, any finite seed
index set $\iota$ with $|\iota| > 1$, and pairwise independent $L^2(P)$ random variables $X_i$
sharing expectation $\mu$ and variance $v$, the expected `unbiasedSampleVar` equals $v$,
independently of the seed count $|\iota|$. -/
theorem integral_unbiasedSampleVar_eq_variance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hcard : 1 < Fintype.card ι)
    (X : ι → Ω → ℝ) (μ v : ℝ)
    (hX : ∀ i, MemLp (X i) 2 P)
    (hindep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (X i) (X j) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hvar : ∀ i, ProbabilityTheory.variance (X i) P = v) :
    ∫ ω, unbiasedSampleVar (fun i ↦ X i ω) ∂P = v := by
  have hn_gt_one : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hden_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hterm_int : ∀ i : ι, Integrable (fun ω ↦ (X i ω - μ) ^ 2) P :=
    fun i ↦ ((hX i).sub (memLp_const μ)).integrable_sq
  have hterm_eq : ∀ i : ι, ∫ ω, (X i ω - μ) ^ 2 ∂P = v := by
    intro i
    have hv := ProbabilityTheory.variance_eq_integral (hX i).aemeasurable
    rw [hmean i, hvar i] at hv; exact hv.symm
  let S : Ω → ℝ := ∑ i : ι, X i
  have hS_mem : MemLp S 2 P :=
    Finset.sum_induction X (fun g ↦ MemLp g 2 P) (fun _ _ hg hh ↦ hg.add hh)
      MemLp.zero fun i _ ↦ hX i
  have hS_apply : ∀ ω, S ω = ∑ i : ι, X i ω := fun ω ↦ Finset.sum_apply ω Finset.univ X
  have hS_mean : ∫ ω, S ω ∂P = (Fintype.card ι : ℝ) * μ := by
    simp_rw [hS_apply]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hX i).integrable one_le_two]
    simp [hmean]
  have hS_var : ProbabilityTheory.variance S P = (Fintype.card ι : ℝ) * v := by
    have hpw : Set.Pairwise (↑(Finset.univ : Finset ι))
        fun i j ↦ ProbabilityTheory.IndepFun (X i) (X j) P := fun i _ j _ hij ↦ hindep hij
    rw [ProbabilityTheory.IndepFun.variance_sum (fun i _ ↦ hX i) hpw]; simp [hvar]
  have hS_sq_int : Integrable (fun ω ↦ (S ω - (Fintype.card ι : ℝ) * μ) ^ 2) P :=
    (hS_mem.sub (memLp_const _)).integrable_sq
  have hS_sq_eq : ∫ ω, (S ω - (Fintype.card ι : ℝ) * μ) ^ 2 ∂P = (Fintype.card ι : ℝ) * v := by
    have hv := ProbabilityTheory.variance_eq_integral hS_mem.aemeasurable
    rw [hS_mean, hS_var] at hv; exact hv.symm
  have hdecomp : ∀ ω,
      ProbabilityTheory.sampleSumSqDev (fun i ↦ X i ω) =
        (∑ i : ι, (X i ω - μ) ^ 2) -
          (1 / (Fintype.card ι : ℝ)) * (S ω - (Fintype.card ι : ℝ) * μ) ^ 2 := by
    intro ω
    have hpa := ProbabilityTheory.sum_sq_sub_const_eq_sampleSumSqDev_add (fun i ↦ X i ω) μ
    have hmean_alg :
        (Fintype.card ι : ℝ) * (ProbabilityTheory.sampleMean (fun i ↦ X i ω) - μ) ^ 2 =
          (1 / (Fintype.card ι : ℝ)) * (S ω - (Fintype.card ι : ℝ) * μ) ^ 2 := by
      rw [ProbabilityTheory.sampleMean_apply, ← hS_apply ω]; field_simp [hn_ne]
    linarith
  have hsum_int : Integrable (fun ω ↦ ∑ i : ι, (X i ω - μ) ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i
  have hssq_eq : ∫ ω, ProbabilityTheory.sampleSumSqDev (fun i ↦ X i ω) ∂P =
      ((Fintype.card ι : ℝ) - 1) * v := by
    simp_rw [hdecomp]
    rw [integral_sub hsum_int (hS_sq_int.const_mul _),
      integral_finsetSum Finset.univ (fun i _ ↦ hterm_int i), integral_const_mul, hS_sq_eq]
    simp only [hterm_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hn_ne]
  simp_rw [unbiasedSampleVar_def]
  rw [integral_div, hssq_eq, mul_div_cancel_left₀ v hden_ne]

/-- Direct 3-seed versus 10-seed invariance corollary: pairwise independent $L^2(P)$ seed vectors on
`Fin 3` and `Fin 10` with common variance $v$ have identical expected `unbiasedSampleVar`. -/
theorem integral_unbiasedSampleVar_fin3_eq_fin10 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X₃ : Fin 3 → Ω → ℝ) (X₁₀ : Fin 10 → Ω → ℝ) (μ₃ μ₁₀ v : ℝ)
    (hX₃ : ∀ i, MemLp (X₃ i) 2 P)
    (hindep₃ : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (X₃ i) (X₃ j) P)
    (hmean₃ : ∀ i, ∫ ω, X₃ i ω ∂P = μ₃)
    (hvar₃ : ∀ i, ProbabilityTheory.variance (X₃ i) P = v)
    (hX₁₀ : ∀ i, MemLp (X₁₀ i) 2 P)
    (hindep₁₀ : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (X₁₀ i) (X₁₀ j) P)
    (hmean₁₀ : ∀ i, ∫ ω, X₁₀ i ω ∂P = μ₁₀)
    (hvar₁₀ : ∀ i, ProbabilityTheory.variance (X₁₀ i) P = v) :
    ∫ ω, unbiasedSampleVar (fun i ↦ X₃ i ω) ∂P =
      ∫ ω, unbiasedSampleVar (fun i ↦ X₁₀ i ω) ∂P := by
  rw [integral_unbiasedSampleVar_eq_variance P (by decide) X₃ μ₃ v hX₃ hindep₃ hmean₃ hvar₃,
    integral_unbiasedSampleVar_eq_variance P (by decide) X₁₀ μ₁₀ v hX₁₀ hindep₁₀ hmean₁₀ hvar₁₀]

end SeedDispersion

/-- Max-minus-min range $\max_{i \in s} x_i - \min_{i \in s} x_i$ over a finite seed subset `s`,
returning `0` on the empty subset. -/
def finsetSeedRange {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ :=
  if hs : s.Nonempty then s.sup' hs x - s.inf' hs x else 0
/-- Unfolding lemma for `finsetSeedRange`. -/
lemma finsetSeedRange_def {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    finsetSeedRange s x = if hs : s.Nonempty then s.sup' hs x - s.inf' hs x else 0 := rfl
/-- Evaluation of `finsetSeedRange` on a nonempty finset. -/
@[simp, grind =]
lemma finsetSeedRange_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    finsetSeedRange s x = s.sup' hs x - s.inf' hs x := by simp [finsetSeedRange_def, hs]
/-- On the empty finset, `finsetSeedRange` equals `0`. -/
@[simp, grind =]
lemma finsetSeedRange_empty {ι : Type*} (x : ι → ℝ) : finsetSeedRange (∅ : Finset ι) x = 0 := by
  simp [finsetSeedRange_def]

/-- Nonnegativity of `finsetSeedRange`. -/
theorem finsetSeedRange_nonneg {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    0 ≤ finsetSeedRange s x := by
  rw [finsetSeedRange_def]
  split_ifs with hs
  · obtain ⟨i, hi⟩ := hs; linarith [le_trans (Finset.inf'_le x hi) (Finset.le_sup' x hi)]
  · exact le_refl 0

/-- Subset monotonicity: enlarging a nonempty seed set `s₁ ⊆ s₂` can only increase or preserve
`finsetSeedRange`. -/
theorem finsetSeedRange_mono {ι : Type*} {s₁ s₂ : Finset ι}
    (hs₁ : s₁.Nonempty) (hsub : s₁ ⊆ s₂) (x : ι → ℝ) :
    finsetSeedRange s₁ x ≤ finsetSeedRange s₂ x := by
  have hs₂ : s₂.Nonempty := hs₁.mono hsub
  rw [finsetSeedRange_of_nonempty hs₁, finsetSeedRange_of_nonempty hs₂]
  linarith [Finset.sup'_mono x hsub hs₁, Finset.inf'_mono x hsub hs₁]

/-- Full-grid max-minus-min seed range over `[Fintype ι]`. -/
def seedRange {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := finsetSeedRange Finset.univ x
/-- Unfolding lemma for `seedRange`. -/
lemma seedRange_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    seedRange x = finsetSeedRange Finset.univ x := rfl
/-- Evaluation of `seedRange` on a nonempty finite seed type. -/
@[simp, grind =]
lemma seedRange_of_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    seedRange x =
      Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x := by
  simp [seedRange_def]
/-- Nonnegativity of `seedRange`. -/
theorem seedRange_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ seedRange x :=
  finsetSeedRange_nonneg Finset.univ x

/-- $\{0, 1\}$-valued Bernoulli seed vector attached to an $m$-seed boolean outcome
$\omega : \mathrm{Fin}\,m \to \mathrm{Bool}$. -/
def bernoulliSeedVec {m : ℕ} (ω : Fin m → Bool) : Fin m → ℝ := fun i ↦ if ω i then 1 else 0
/-- Unfolding lemma for `bernoulliSeedVec`. -/
lemma bernoulliSeedVec_def {m : ℕ} (ω : Fin m → Bool) :
    bernoulliSeedVec ω = fun i ↦ if ω i then 1 else 0 := rfl
/-- Coordinatewise evaluation of `bernoulliSeedVec`. -/
@[simp, grind =]
lemma bernoulliSeedVec_apply {m : ℕ} (ω : Fin m → Bool) (i : Fin m) :
    bernoulliSeedVec ω i = if ω i then 1 else 0 := rfl

private lemma seedRange_bernoulliSeedVec_eq {m : ℕ} (hm : 0 < m) (ω : Fin m → Bool) :
    seedRange (bernoulliSeedVec ω) =
      if ω = (fun _ ↦ false) ∨ ω = (fun _ ↦ true) then 0 else 1 := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  split_ifs with hconst
  · rcases hconst with rfl | rfl <;> simp [seedRange_of_nonempty, bernoulliSeedVec_def]
  · push Not at hconst
    obtain ⟨hne_false, hne_true⟩ := hconst
    have hex_true : ∃ i : Fin m, ω i = true := by
      by_contra hall; push Not at hall; apply hne_false; ext i
      cases hω : ω i
      · rfl
      · exact False.elim (hall i hω)
    have hex_false : ∃ j : Fin m, ω j = false := by
      by_contra hall; push Not at hall; apply hne_true; ext j
      cases hω : ω j
      · exact False.elim (hall j hω)
      · rfl
    obtain ⟨i₁, hi₁⟩ := hex_true
    obtain ⟨i₀, hi₀⟩ := hex_false
    have hsup : Finset.univ.sup' Finset.univ_nonempty (bernoulliSeedVec ω) = 1 := by
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_) ?_
      · cases h : ω k <;> simp [bernoulliSeedVec_apply, h]
      · exact le_trans (by simp [bernoulliSeedVec_apply, hi₁])
          (Finset.le_sup' (bernoulliSeedVec ω) (Finset.mem_univ i₁))
    have hinf : Finset.univ.inf' Finset.univ_nonempty (bernoulliSeedVec ω) = 0 := by
      refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_)
      · exact le_trans (Finset.inf'_le (bernoulliSeedVec ω) (Finset.mem_univ i₀))
          (by simp [bernoulliSeedVec_apply, hi₀])
      · cases h : ω k <;> simp [bernoulliSeedVec_apply, h]
    rw [seedRange_of_nonempty, hsup, hinf, sub_zero]

/-- Exact uniform expectation of `seedRange` across i.i.d. uniform $\{0, 1\}$ outcomes on $m \ge 1$
seeds: $\mathbb{E}[\mathrm{seedRange}] = 1 - (1 / 2)^{m - 1}$. -/
theorem sampleMean_seedRange_bernoulliSeedVec {m : ℕ} (hm : 0 < m) :
    ProbabilityTheory.sampleMean (fun ω : Fin m → Bool ↦ seedRange (bernoulliSeedVec ω)) =
      1 - (1 / 2 : ℝ) ^ (m - 1) := by
  classical
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  have hdistinct : (fun _ : Fin m ↦ false) ≠ (fun _ : Fin m ↦ true) := fun heq ↦ by
    have h0 := congrFun heq ⟨0, hm⟩; simp at h0
  let sConst : Finset (Fin m → Bool) := {(fun _ ↦ false), (fun _ ↦ true)}
  have hsConst_card : sConst.card = 2 := Finset.card_pair hdistinct
  have hsum : (∑ ω : Fin m → Bool, seedRange (bernoulliSeedVec ω)) = (2 : ℝ) ^ m - 2 := by
    simp_rw [seedRange_bernoulliSeedVec_eq hm]
    have hite : ∀ ω : Fin m → Bool,
        (if ω = (fun _ ↦ false) ∨ ω = (fun _ ↦ true) then (0 : ℝ) else 1) =
          1 - if ω ∈ sConst then 1 else 0 := by
      intro ω
      by_cases hω : ω ∈ sConst
      · have hor : ω = (fun _ ↦ false) ∨ ω = (fun _ ↦ true) := by simpa [sConst] using hω
        simp [hω, hor]
      · have hnor : ¬ (ω = (fun _ ↦ false) ∨ ω = (fun _ ↦ true)) := by simpa [sConst] using hω
        simp [hω, hnor]
    simp_rw [hite]
    rw [Finset.sum_sub_distrib, Finset.sum_boole]
    simp [hcard, hsConst_card]
  rw [ProbabilityTheory.sampleMean_apply, hsum, hcard]
  push_cast
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hsub : k + 1 - 1 = k := rfl
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [hsub, pow_succ, one_div, inv_pow]; field_simp [h2k]

/-- Expected `seedRange` on i.i.d. uniform Bernoulli outcomes grows strictly with the number of
seeds $1 \le m_1 < m_2$. -/
theorem sampleMean_seedRange_bernoulliSeedVec_strictMono {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hlt : m₁ < m₂) :
    ProbabilityTheory.sampleMean (fun ω : Fin m₁ → Bool ↦ seedRange (bernoulliSeedVec ω)) <
      ProbabilityTheory.sampleMean (fun ω : Fin m₂ → Bool ↦ seedRange (bernoulliSeedVec ω)) := by
  rw [sampleMean_seedRange_bernoulliSeedVec hm₁,
    sampleMean_seedRange_bernoulliSeedVec (lt_trans hm₁ hlt)]
  have hexp : m₁ - 1 < m₂ - 1 := by omega
  linarith [pow_lt_pow_right_of_lt_one₀ (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hexp]

private lemma sum_bernoulli_centered_mul_eq_zero {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (∑ ω : Fin m → Bool,
      (bernoulliSeedVec ω i - 1 / 2) * (bernoulliSeedVec ω j - 1 / 2)) = 0 := by
  classical
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun ω ↦ Function.update ω i (!ω i)
      invFun := fun ω ↦ Function.update ω i (!ω i)
      left_inv := fun ω ↦ by ext k; by_cases hk : k = i <;> [subst hk; skip] <;> simp [*]
      right_inv := fun ω ↦ by ext k; by_cases hk : k = i <;> [subst hk; skip] <;> simp [*] }
  have hneg :
      (∑ ω : Fin m → Bool,
        (bernoulliSeedVec (flip ω) i - 1 / 2) * (bernoulliSeedVec (flip ω) j - 1 / 2)) =
      -(∑ ω : Fin m → Bool,
        (bernoulliSeedVec ω i - 1 / 2) * (bernoulliSeedVec ω j - 1 / 2)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hfi : flip ω i = !ω i := Function.update_self i (!ω i) ω
    have hfj : flip ω j = ω j := Function.update_of_ne hij.symm (!ω i) ω
    simp only [bernoulliSeedVec_apply, hfi, hfj]
    cases ω i
    · change ((if true = true then (1 : ℝ) else 0) - 1 / 2) *
          ((if ω j = true then 1 else 0) - 1 / 2) =
        -(((if false = true then 1 else 0) - 1 / 2) *
          ((if ω j = true then 1 else 0) - 1 / 2))
      norm_num
    · change ((if false = true then (1 : ℝ) else 0) - 1 / 2) *
          ((if ω j = true then 1 else 0) - 1 / 2) =
        -(((if true = true then 1 else 0) - 1 / 2) *
          ((if ω j = true then 1 else 0) - 1 / 2))
      norm_num
  have heq := flip.sum_comp
    (fun ω : Fin m → Bool ↦ (bernoulliSeedVec ω i - 1 / 2) * (bernoulliSeedVec ω j - 1 / 2))
  linarith

/-- Exact uniform expectation of `unbiasedSampleVar` across i.i.d. uniform $\{0, 1\}$ outcomes on
$m > 1$ seeds: $\mathbb{E}[\mathrm{unbiasedSampleVar}] = 1 / 4$ for every $m > 1$. -/
theorem sampleMean_unbiasedSampleVar_bernoulliSeedVec {m : ℕ} (hm : 1 < m) :
    ProbabilityTheory.sampleMean
        (fun ω : Fin m → Bool ↦ unbiasedSampleVar (bernoulliSeedVec ω)) = 1 / 4 := by
  have hm_real : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  have hden_ne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by simp
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hunit_sq : ∀ (ω : Fin m → Bool) (i : Fin m),
      (bernoulliSeedVec ω i - 1 / 2) ^ 2 = 1 / 4 := by
    intro ω i; cases h : ω i <;> simp [bernoulliSeedVec_apply, h] <;> norm_num
  have hdecomp : ∀ ω : Fin m → Bool,
      ProbabilityTheory.sampleSumSqDev (bernoulliSeedVec ω) =
        (m : ℝ) / 4 -
          (1 / (m : ℝ)) * (∑ i : Fin m, (bernoulliSeedVec ω i - 1 / 2)) ^ 2 := by
    intro ω
    have hpa := ProbabilityTheory.sum_sq_sub_const_eq_sampleSumSqDev_add (bernoulliSeedVec ω)
      (1 / 2)
    have h1 : (∑ i : Fin m, (bernoulliSeedVec ω i - 1 / 2) ^ 2) = (m : ℝ) / 4 := by
      simp_rw [hunit_sq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h2 : (m : ℝ) * (ProbabilityTheory.sampleMean (bernoulliSeedVec ω) - 1 / 2) ^ 2 =
        (1 / (m : ℝ)) * (∑ i : Fin m, (bernoulliSeedVec ω i - 1 / 2)) ^ 2 := by
      have hsum_sub :
          (∑ i : Fin m, (bernoulliSeedVec ω i - 1 / 2)) =
            (∑ i : Fin m, bernoulliSeedVec ω i) - (m : ℝ) / 2 := by
        rw [Finset.sum_sub_distrib]; simp; ring
      rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, hsum_sub]; field_simp [hm_ne]
    rw [Fintype.card_fin] at hpa; linarith
  have hsum_sq_sum :
      (∑ ω : Fin m → Bool, (∑ i : Fin m, (bernoulliSeedVec ω i - 1 / 2)) ^ 2) =
        (m : ℝ) * (2 : ℝ) ^ m / 4 := by
    have hexpand : ∀ ω : Fin m → Bool,
        (∑ i : Fin m, (bernoulliSeedVec ω i - 1 / 2)) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m,
            (bernoulliSeedVec ω i - 1 / 2) * (bernoulliSeedVec ω j - 1 / 2) :=
      fun _ ↦ by rw [sq, Finset.sum_mul_sum]
    simp_rw [hexpand]; rw [Finset.sum_comm]
    have hinner : ∀ i : Fin m,
        (∑ ω : Fin m → Bool, ∑ j : Fin m,
          (bernoulliSeedVec ω i - 1 / 2) * (bernoulliSeedVec ω j - 1 / 2)) =
        (2 : ℝ) ^ m / 4 := by
      intro i; rw [Finset.sum_comm]
      have hterm : ∀ j : Fin m,
          (∑ ω : Fin m → Bool,
            (bernoulliSeedVec ω i - 1 / 2) * (bernoulliSeedVec ω j - 1 / 2)) =
          if j = i then (2 : ℝ) ^ m / 4 else 0 := by
        intro j; split_ifs with hji
        · subst hji
          have hsq : ∀ ω : Fin m → Bool,
              (bernoulliSeedVec ω j - 1 / 2) * (bernoulliSeedVec ω j - 1 / 2) = 1 / 4 :=
            fun ω ↦ by simpa [sq] using hunit_sq ω j
          simp_rw [hsq]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
        · exact sum_bernoulli_centered_mul_eq_zero (Ne.symm hji)
      simp_rw [hterm]; simp
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [ProbabilityTheory.sampleMean_apply]
  simp_rw [unbiasedSampleVar_def, Fintype.card_fin, ← Finset.sum_div, hdecomp]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_sq_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  field_simp [hm_ne, hden_ne, h2m_ne]

/-- Concrete 3-seed versus 10-seed contrast: on uniform Bernoulli outcomes, expected `seedRange`
jumps strictly from $3 / 4$ on `Fin 3` to $511 / 512$ on `Fin 10`, whereas expected
`unbiasedSampleVar` equals $1 / 4$ on both grids. -/
theorem bernoulliSeedRange_fin3_lt_fin10_and_unbiasedVar_eq :
    ProbabilityTheory.sampleMean (fun ω : Fin 3 → Bool ↦ seedRange (bernoulliSeedVec ω)) = 3 / 4 ∧
    ProbabilityTheory.sampleMean (fun ω : Fin 10 → Bool ↦ seedRange (bernoulliSeedVec ω)) =
      511 / 512 ∧
    ProbabilityTheory.sampleMean (fun ω : Fin 3 → Bool ↦ seedRange (bernoulliSeedVec ω)) <
      ProbabilityTheory.sampleMean (fun ω : Fin 10 → Bool ↦ seedRange (bernoulliSeedVec ω)) ∧
    ProbabilityTheory.sampleMean
        (fun ω : Fin 3 → Bool ↦ unbiasedSampleVar (bernoulliSeedVec ω)) = 1 / 4 ∧
    ProbabilityTheory.sampleMean
        (fun ω : Fin 10 → Bool ↦ unbiasedSampleVar (bernoulliSeedVec ω)) = 1 / 4 := by
  refine ⟨?_, ?_, sampleMean_seedRange_bernoulliSeedVec_strictMono (by decide) (by decide),
    sampleMean_unbiasedSampleVar_bernoulliSeedVec (by decide),
    sampleMean_unbiasedSampleVar_bernoulliSeedVec (by decide)⟩
  · rw [sampleMean_seedRange_bernoulliSeedVec (by decide)]; norm_num
  · rw [sampleMean_seedRange_bernoulliSeedVec (by decide)]; norm_num

/-- Because `squeezedToGap` is strictly increasing on $(-1, 1)$, the classic-gap `seedRange` is
uniquely recoverable from the two extreme squeezed-gap endpoints $\min_i r_i$ and $\max_i r_i$. -/
theorem seedRange_squeezedToGap_comp {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} (hr : ∀ i, r i ∈ Ioo (-1) 1) :
    seedRange (fun i ↦ squeezedToGap (r i)) =
      squeezedToGap (Finset.univ.sup' Finset.univ_nonempty r) -
        squeezedToGap (Finset.univ.inf' Finset.univ_nonempty r) := by
  have hmono := strictMonoOn_squeezedToGap.monotoneOn
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
  obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ squeezedToGap (r i)) =
        squeezedToGap (Finset.univ.sup' Finset.univ_nonempty r) := by
    rw [himax]
    refine le_antisymm ?_ (Finset.le_sup' (fun i ↦ squeezedToGap (r i)) (Finset.mem_univ imax))
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      hmono (hr i) (hr imax) (himax ▸ Finset.le_sup' r (Finset.mem_univ i))
  have hinf :
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ squeezedToGap (r i)) =
        squeezedToGap (Finset.univ.inf' Finset.univ_nonempty r) := by
    rw [himin]
    refine le_antisymm (Finset.inf'_le (fun i ↦ squeezedToGap (r i)) (Finset.mem_univ imin)) ?_
    exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      hmono (hr imin) (hr i) (himin ▸ Finset.inf'_le r (Finset.mem_univ i))
  rw [seedRange_of_nonempty, hsup, hinf]

/-- First 10-seed squeezed-gap configuration in $(-1, 1)$ with minimum $-1 / 2$, maximum $1 / 2$,
mean $0$, and Bessel standard deviation $4 / 15$. -/
def tenSeedWitnessLeft : Fin 10 → ℝ :=
  ![-1 / 2, 1 / 2, -3 / 10, 1 / 10, 2 / 10, 0, 0, 0, 0, 0]

/-- Second 10-seed squeezed-gap configuration in $(-1, 1)$ sharing minimum $-1 / 2$, maximum
$1 / 2$, mean $0$, and Bessel standard deviation $4 / 15$, but with distinct classic-gap standard
deviation. -/
def tenSeedWitnessRight : Fin 10 → ℝ :=
  ![-1 / 2, 1 / 2, -2 / 10, -1 / 10, 3 / 10, 0, 0, 0, 0, 0]

/-- All entries of `tenSeedWitnessLeft` and `tenSeedWitnessRight` lie in $(-1, 1)$. -/
theorem tenSeedWitness_mem_Ioo (i : Fin 10) :
    tenSeedWitnessLeft i ∈ Ioo (-1) 1 ∧ tenSeedWitnessRight i ∈ Ioo (-1) 1 := by
  fin_cases i <;> simp [tenSeedWitnessLeft, tenSeedWitnessRight] <;> norm_num

private lemma sum_fin_ten (f : Fin 10 → ℝ) :
    (∑ i : Fin 10, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_one]
  rfl

/-- `tenSeedWitnessLeft` and `tenSeedWitnessRight` share the exact same minimum $-1 / 2$, maximum
$1 / 2$, `seedRange` ($1$), `sampleMean` ($0$), and `unbiasedSampleStd` ($4 / 15$) on the squeezed
$\varrho$ scale, as well as the same classic-gap `seedRange` ($8 / 3$), yet have strictly unequal
classic-gap `unbiasedSampleStd` under `squeezedToGap`. -/
theorem unbiasedSampleStd_squeezedToGap_tenSeedWitness_ne :
    Finset.univ.inf' Finset.univ_nonempty tenSeedWitnessLeft = -1 / 2 ∧
    Finset.univ.inf' Finset.univ_nonempty tenSeedWitnessRight = -1 / 2 ∧
    Finset.univ.sup' Finset.univ_nonempty tenSeedWitnessLeft = 1 / 2 ∧
    Finset.univ.sup' Finset.univ_nonempty tenSeedWitnessRight = 1 / 2 ∧
    seedRange tenSeedWitnessLeft = seedRange tenSeedWitnessRight ∧
    ProbabilityTheory.sampleMean tenSeedWitnessLeft = 0 ∧
    ProbabilityTheory.sampleMean tenSeedWitnessRight = 0 ∧
    unbiasedSampleStd tenSeedWitnessLeft = 4 / 15 ∧
    unbiasedSampleStd tenSeedWitnessRight = 4 / 15 ∧
    seedRange (squeezedToGap ∘ tenSeedWitnessLeft) =
      seedRange (squeezedToGap ∘ tenSeedWitnessRight) ∧
    unbiasedSampleStd (squeezedToGap ∘ tenSeedWitnessLeft) ≠
      unbiasedSampleStd (squeezedToGap ∘ tenSeedWitnessRight) := by
  have hinfL : Finset.univ.inf' Finset.univ_nonempty tenSeedWitnessLeft = -1 / 2 :=
    le_antisymm (le_trans (Finset.inf'_le _ (Finset.mem_univ 0)) (by norm_num [tenSeedWitnessLeft]))
      (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by
        fin_cases i <;> simp [tenSeedWitnessLeft] <;> norm_num)
  have hinfR : Finset.univ.inf' Finset.univ_nonempty tenSeedWitnessRight = -1 / 2 :=
    le_antisymm (le_trans (Finset.inf'_le _ (Finset.mem_univ 0))
        (by norm_num [tenSeedWitnessRight]))
      (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by
        fin_cases i <;> simp [tenSeedWitnessRight] <;> norm_num)
  have hsupL : Finset.univ.sup' Finset.univ_nonempty tenSeedWitnessLeft = 1 / 2 :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
        fin_cases i <;> simp [tenSeedWitnessLeft] <;> norm_num)
      (le_trans (by norm_num [tenSeedWitnessLeft]) (Finset.le_sup' _ (Finset.mem_univ 1)))
  have hsupR : Finset.univ.sup' Finset.univ_nonempty tenSeedWitnessRight = 1 / 2 :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
        fin_cases i <;> simp [tenSeedWitnessRight] <;> norm_num)
      (le_trans (by norm_num [tenSeedWitnessRight]) (Finset.le_sup' _ (Finset.mem_univ 1)))
  have hrange : seedRange tenSeedWitnessLeft = seedRange tenSeedWitnessRight := by
    rw [seedRange_of_nonempty, seedRange_of_nonempty, hsupL, hinfL, hsupR, hinfR]
  have hmeanL : ProbabilityTheory.sampleMean tenSeedWitnessLeft = 0 := by
    rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, sum_fin_ten]
    norm_num [tenSeedWitnessLeft]
  have hmeanR : ProbabilityTheory.sampleMean tenSeedWitnessRight = 0 := by
    rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, sum_fin_ten]
    norm_num [tenSeedWitnessRight]
  have hvarL : unbiasedSampleVar tenSeedWitnessLeft = 16 / 225 := by
    rw [unbiasedSampleVar_def, ProbabilityTheory.sampleSumSqDev_apply, hmeanL, Fintype.card_fin,
      sum_fin_ten]; norm_num [tenSeedWitnessLeft]
  have hvarR : unbiasedSampleVar tenSeedWitnessRight = 16 / 225 := by
    rw [unbiasedSampleVar_def, ProbabilityTheory.sampleSumSqDev_apply, hmeanR, Fintype.card_fin,
      sum_fin_ten]; norm_num [tenSeedWitnessRight]
  have hstdL : unbiasedSampleStd tenSeedWitnessLeft = 4 / 15 := by
    rw [unbiasedSampleStd_def, hvarL,
      show (16 / 225 : ℝ) = (4 / 15 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hstdR : unbiasedSampleStd tenSeedWitnessRight = 4 / 15 := by
    rw [unbiasedSampleStd_def, hvarR,
      show (16 / 225 : ℝ) = (4 / 15 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgrange :
      seedRange (squeezedToGap ∘ tenSeedWitnessLeft) =
        seedRange (squeezedToGap ∘ tenSeedWitnessRight) := by
    change seedRange (fun i ↦ squeezedToGap (tenSeedWitnessLeft i)) =
      seedRange (fun i ↦ squeezedToGap (tenSeedWitnessRight i))
    rw [seedRange_squeezedToGap_comp (fun i ↦ (tenSeedWitness_mem_Ioo i).1),
      seedRange_squeezedToGap_comp (fun i ↦ (tenSeedWitness_mem_Ioo i).2),
      hsupL, hinfL, hsupR, hinfR]
  have hgvar_ne :
      unbiasedSampleVar (squeezedToGap ∘ tenSeedWitnessLeft) ≠
        unbiasedSampleVar (squeezedToGap ∘ tenSeedWitnessRight) := by
    rw [unbiasedSampleVar_def, unbiasedSampleVar_def, ProbabilityTheory.sampleSumSqDev_apply,
      ProbabilityTheory.sampleSumSqDev_apply, ProbabilityTheory.sampleMean_apply,
      ProbabilityTheory.sampleMean_apply, Fintype.card_fin, sum_fin_ten, sum_fin_ten,
      sum_fin_ten, sum_fin_ten]
    norm_num [Function.comp_apply, tenSeedWitnessLeft, tenSeedWitnessRight, squeezedToGap]
  have hgstd_ne :
      unbiasedSampleStd (squeezedToGap ∘ tenSeedWitnessLeft) ≠
        unbiasedSampleStd (squeezedToGap ∘ tenSeedWitnessRight) := by
    intro heq; apply hgvar_ne
    rw [← sq_unbiasedSampleStd, ← sq_unbiasedSampleStd (squeezedToGap ∘ tenSeedWitnessRight), heq]
  exact ⟨hinfL, hinfR, hsupL, hsupR, hrange, hmeanL, hmeanR, hstdL, hstdR, hgrange, hgstd_ne⟩

end Papers.arxiv_2608_10079

end
