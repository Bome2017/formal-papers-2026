module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. Schneider, Lukas Looser, Antoine
   Garin, Shuhan Liu, Daniel Kuhn, "Adversarial Training for Deep Hedging in Nonstationary
   Markets", arXiv:2610.07162 (v1), https://arxiv.org/abs/2610.07162v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Papers.arxiv_2610_07162.Defs
public import Papers.arxiv_2610_07162.DualGeometry
public import Papers.arxiv_2610_07162.TwoBudgetSet

/-!
# Uniform Optimal-Transport Sensitivity Expansion Under Small Reweightings

Uniform first-order optimal-transport sensitivity expansion under small reweightings and
perturbed-trajectory loss expansion for `arXiv:2610.07162v1` under standard Lean axioms, without
assuming Borel measurability of $\Xi$.

## Main declarations

* `supportSmallReweightSet`, `transportSensitivity_mul_bounds_of_mem_supportSmallReweightSet`
* `innerSliceObjective_nonempty`, `bddAbove_innerSliceObjective`, `innerTransportValue_zero`
* `transportPerturbedPath`, `perturbation_loss_expansion`
* `uniform_ot_supportSmallReweight_expansion`, `uniform_ot_reweighted_expansion`

## Source correspondence

* `arxiv-main-v1.tex` (`arXiv:2610.07162v1`):
  `\label{lem:uniform_ot_reweighted}`, `\label{eq:structured_two_budget_OT}`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2610_07162

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

variable {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ} {Param : Type*}
  {Ξ : Set (WeightedTrajectory κ lam p)} {X : Fin N → WeightedTrajectory κ lam p}
  {L : Param → WeightedTrajectory κ lam p → ℝ}

/-! ### 1. Small-Reweighting Neighborhoods and Transport Sensitivity Bounds -/

/-- Support-restricted small-reweighting neighborhood $\widetilde A_\delta$. -/
def supportSmallReweightSet {N : ℕ} (w : Fin N → ℝ) (δ : ℝ) : Set (Fin N → ℝ) :=
  {a | (∀ n, 0 ≤ a n) ∧ ∑ n, w n * a n = 1 ∧ ∀ n, 0 < w n → |a n - 1| ≤ δ}

@[simp, grind =]
theorem mem_supportSmallReweightSet_iff {N : ℕ} {w : Fin N → ℝ} {δ : ℝ} {a : Fin N → ℝ} :
    a ∈ supportSmallReweightSet w δ ↔
      (∀ n, 0 ≤ a n) ∧ ∑ n, w n * a n = 1 ∧ ∀ n, 0 < w n → |a n - 1| ≤ δ := Iff.rfl

/-- Inclusion `smallReweightSet w δ ⊆ supportSmallReweightSet w δ`. -/
theorem smallReweightSet_subset_supportSmallReweightSet {N : ℕ} (w : Fin N → ℝ) (δ : ℝ) :
    smallReweightSet w δ ⊆ supportSmallReweightSet w δ :=
  fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun n _ ↦ h3 n⟩

/-- The unit vector $\mathbf{1}$ lies in `smallReweightSet w δ` for $\delta \ge 0$. -/
theorem ones_mem_smallReweightSet {N : ℕ} {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w)
    {δ : ℝ} (hδ : 0 ≤ δ) : (fun _ : Fin N ↦ (1 : ℝ)) ∈ smallReweightSet w δ :=
  ⟨fun _ ↦ zero_le_one, by simp [hw.sum_eq_one], fun _ ↦ by simpa using hδ⟩

/-- Reweighting $w \in \Delta_N$ by $a \in \widetilde A_\delta$ preserves `IsWeightVec`. -/
theorem isWeightVec_mul_of_mem_supportSmallReweightSet {N : ℕ} {w a : Fin N → ℝ} {δ : ℝ}
    (hw : MeasureTheory.IsWeightVec w) (ha : a ∈ supportSmallReweightSet w δ) :
    MeasureTheory.IsWeightVec (fun n ↦ w n * a n) :=
  ⟨fun n ↦ mul_nonneg (hw.nonneg n) (ha.1 n), ha.2.1⟩

/-- Nonnegativity of `transportSensitivity κ lam p w X f` for $w_n \ge 0$. -/
theorem transportSensitivity_nonneg (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i) {w : Fin N → ℝ}
    (hw : ∀ n, 0 ≤ w n) (X : Fin N → WeightedTrajectory κ lam p)
    (f : WeightedTrajectory κ lam p → ℝ) : 0 ≤ transportSensitivity κ lam p w X f :=
  Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦
    mul_nonneg (hw n) (Real.rpow_nonneg (pathDualNorm_nonneg hκ hlam p _) _)) _

/-- Power identity $\Upsilon_w^q = \sum_n w_n \|\nabla_X f(X_n)\|_{\kappa,\lambda,p}^{\ast q}$. -/
theorem sum_mul_pathDualNorm_rpow_eq_transportSensitivity_rpow (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) {w : Fin N → ℝ} (hw : ∀ n, 0 ≤ w n)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) :
    ∑ n : Fin N, w n * (pathDualNorm κ lam p (pathGrad f (X n))) ^ conjugateExp p =
      (transportSensitivity κ lam p w X f) ^ conjugateExp p := by
  have hs : 0 ≤ ∑ n : Fin N, w n * (pathDualNorm κ lam p (pathGrad f (X n))) ^ conjugateExp p :=
    Finset.sum_nonneg fun n _ ↦
      mul_nonneg (hw n) (Real.rpow_nonneg (pathDualNorm_nonneg hκ hlam p _) _)
  rw [transportSensitivity_def, ← Real.rpow_mul hs,
    one_div_mul_cancel (zero_lt_one.trans (conjugateExp_gt_one hp)).ne', Real.rpow_one]

private lemma transportSensitivity_const_mul (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i) {c : ℝ}
    (hc : 0 ≤ c) {w : Fin N → ℝ} (hw : ∀ n, 0 ≤ w n) {f : WeightedTrajectory κ lam p → ℝ} :
    transportSensitivity κ lam p (fun n ↦ c * w n) X f =
      c ^ (1 / conjugateExp p) * transportSensitivity κ lam p w X f := by
  simp only [transportSensitivity_def, mul_assoc, ← Finset.mul_sum]
  exact Real.mul_rpow hc (Finset.sum_nonneg fun n _ ↦
    mul_nonneg (hw n) (Real.rpow_nonneg (pathDualNorm_nonneg hκ hlam p _) _))

private lemma transportSensitivity_mono_weights (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) {u v : Fin N → ℝ} (hu : ∀ n, 0 ≤ u n) (huv : ∀ n, u n ≤ v n)
    {f : WeightedTrajectory κ lam p → ℝ} :
    transportSensitivity κ lam p u X f ≤ transportSensitivity κ lam p v X f := by
  have hg (n) := Real.rpow_nonneg (pathDualNorm_nonneg hκ hlam p (pathGrad f (X n)))
    (conjugateExp p)
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun n _ ↦ mul_nonneg (hu n) (hg n))
    (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right (huv n) (hg n))
    (one_div_nonneg.mpr (zero_lt_one.trans (conjugateExp_gt_one hp)).le)

/-- Lower multiplicative bound $(1 - \delta)^{1/q} \Upsilon_w \le \Upsilon_{\widehat w}$. -/
theorem le_transportSensitivity_mul_of_mem_supportSmallReweightSet (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {a : Fin N → ℝ} (ha : a ∈ supportSmallReweightSet w δ)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) :
    (1 - δ) ^ (1 / conjugateExp p) * transportSensitivity κ lam p w X f ≤
      transportSensitivity κ lam p (fun n ↦ w n * a n) X f := by
  rw [← transportSensitivity_const_mul hκ hlam (sub_nonneg.mpr hδ.2.le) hw.nonneg]
  refine transportSensitivity_mono_weights hp hκ hlam
    (fun n ↦ mul_nonneg (sub_nonneg.mpr hδ.2.le) (hw.nonneg n)) fun n ↦ ?_
  rcases eq_or_lt_of_le (hw.nonneg n) with h0 | hpos; · simp [← h0]
  exact (mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (ha.2.2 n hpos)).1]) hpos.le)

/-- Upper multiplicative bound $\Upsilon_{\widehat w} \le (1 + \delta)^{1/q} \Upsilon_w$. -/
theorem transportSensitivity_mul_le_of_mem_supportSmallReweightSet (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {a : Fin N → ℝ} (ha : a ∈ supportSmallReweightSet w δ)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) :
    transportSensitivity κ lam p (fun n ↦ w n * a n) X f ≤
      (1 + δ) ^ (1 / conjugateExp p) * transportSensitivity κ lam p w X f := by
  rw [← transportSensitivity_const_mul hκ hlam (by linarith [hδ.1]) hw.nonneg]
  refine transportSensitivity_mono_weights hp hκ hlam
    (fun n ↦ mul_nonneg (hw.nonneg n) (ha.1 n)) fun n ↦ ?_
  rcases eq_or_lt_of_le (hw.nonneg n) with h0 | hpos; · simp [← h0]
  exact (mul_le_mul_of_nonneg_left
    (by linarith [(abs_le.mp (ha.2.2 n hpos)).2]) hpos.le).trans_eq (mul_comm _ _)

/-- Two-sided multiplicative sandwich bounds on `transportSensitivity`. -/
theorem transportSensitivity_mul_bounds_of_mem_supportSmallReweightSet (hp : 1 < p)
    (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i) {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {a : Fin N → ℝ} (ha : a ∈ supportSmallReweightSet w δ)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) :
    (1 - δ) ^ (1 / conjugateExp p) * transportSensitivity κ lam p w X f ≤
        transportSensitivity κ lam p (fun n ↦ w n * a n) X f ∧
      transportSensitivity κ lam p (fun n ↦ w n * a n) X f ≤
        (1 + δ) ^ (1 / conjugateExp p) * transportSensitivity κ lam p w X f :=
  ⟨le_transportSensitivity_mul_of_mem_supportSmallReweightSet hp hκ hlam hw hδ ha X f,
   transportSensitivity_mul_le_of_mem_supportSmallReweightSet hp hκ hlam hw hδ ha X f⟩

/-! ### 2. Inner Conditional Transport Well-Posedness and Zero-Budget Value -/

/-- Point mass `Measure.dirac x` belongs to $\mathcal{P}(S)$ whenever $x \in S$. -/
theorem isProbOn_dirac {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {S : Set E} {x : E} (hx : x ∈ S) : IsProbOn S (Measure.dirac x) :=
  ⟨Measure.dirac.isProbabilityMeasure, by simp [Measure.dirac_apply, hx]⟩

/-- Outer-measure integrability of bounded Borel functions against $\nu \in \mathcal{P}(S)$. -/
theorem integrable_of_isProbOn_of_bdd {E : Type*} [MeasurableSpace E] {S : Set E} {ν : Measure E}
    (hν : IsProbOn S ν) {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x ∈ S, |f x| ≤ B) :
    Integrable f ν := by
  have _ : IsProbabilityMeasure ν := hν.1
  have hae : ∀ᵐ y ∂ν, ‖f y‖ ≤ B :=
    hν.ae_mem.mono fun y hy ↦ by simpa [Real.norm_eq_abs] using hB y hy
  simpa using (integrable_const (1 : ℝ)).bdd_mul hf.aestronglyMeasurable hae

/-- Expectation bound $|\int f\,d\nu| \le B$ for $\nu \in \mathcal{P}(S)$ and $|f| \le B$ on $S$. -/
theorem abs_integral_le_of_isProbOn_of_bdd {E : Type*} [MeasurableSpace E] {S : Set E}
    {ν : Measure E} (hν : IsProbOn S ν) {f : E → ℝ} {B : ℝ} (hB : ∀ x ∈ S, |f x| ≤ B) :
    |∫ y, f y ∂ν| ≤ B := by
  have _ : IsProbabilityMeasure ν := hν.1
  have hae : ∀ᵐ y ∂ν, ‖f y‖ ≤ B :=
    hν.ae_mem.mono fun y hy ↦ by simpa [Real.norm_eq_abs] using hB y hy
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hae

private lemma dirac_mem_innerSliceFeasibleSet (hp : 0 < p) (hX : ∀ n, X n ∈ Ξ) (w a : Fin N → ℝ)
    (ε : ℝ) : (fun n ↦ Measure.dirac (X n)) ∈ innerSliceFeasibleSet p Ξ X w a ε :=
  ⟨fun n ↦ isProbOn_dirac (hX n), by
    rw [Finset.sum_eq_zero fun n _ ↦ by
      rw [lintegral_dirac, edist_self, ENNReal.zero_rpow_of_pos hp, mul_zero]]
    exact zero_le⟩

/-- Nonemptiness of the objective image of `innerSliceFeasibleSet` under `LossRegularity`. -/
theorem innerSliceObjective_nonempty (hp : 1 < p) (hreg_loss : LossRegularity Ξ X L)
    (w a : Fin N → ℝ) (ϑ : Param) (ε : ℝ) :
    ((fun ν' : Fin N → Measure (WeightedTrajectory κ lam p) ↦
      ∑ n, w n * a n * ∫ y, L ϑ y ∂(ν' n)) '' innerSliceFeasibleSet p Ξ X w a ε).Nonempty :=
  Set.Nonempty.image _ ⟨_, dirac_mem_innerSliceFeasibleSet (zero_lt_one.trans hp)
    (fun n ↦ interior_subset (hreg_loss.mem_interior n)) w a ε⟩

/-- Upper boundedness of the objective image of `innerSliceFeasibleSet` under `LossRegularity`. -/
theorem bddAbove_innerSliceObjective {w a : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w)
    (ha : ∀ n, 0 ≤ a n) (hreg_loss : LossRegularity Ξ X L) (ϑ : Param) (ε : ℝ) :
    BddAbove ((fun ν' : Fin N → Measure (WeightedTrajectory κ lam p) ↦
      ∑ n, w n * a n * ∫ y, L ϑ y ∂(ν' n)) '' innerSliceFeasibleSet p Ξ X w a ε) := by
  obtain ⟨B, hB⟩ := hreg_loss.bdd_on_pathSpace ϑ
  exact ⟨∑ n, w n * a n * B, fun _ ⟨ν', hν', h⟩ ↦ h ▸ Finset.sum_le_sum fun n _ ↦
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_integral_le_of_isProbOn_of_bdd (hν'.1 n)
      hB)) (mul_nonneg (hw.nonneg n) (ha n))⟩

/-- Nominal lower bound $T_a(\varepsilon) \ge \sum_n w_n a_n L_\vartheta(X_n)$. -/
theorem sum_le_innerTransportValue {w a : Fin N → ℝ} (hp : 1 < p)
    (hw : MeasureTheory.IsWeightVec w) (ha : ∀ n, 0 ≤ a n) (hreg_loss : LossRegularity Ξ X L)
    (ϑ : Param) (ε : ℝ) :
    ∑ n, w n * a n * L ϑ (X n) ≤ innerTransportValue p Ξ X w a (L ϑ) ε :=
  le_csSup (bddAbove_innerSliceObjective hw ha hreg_loss ϑ ε)
    ⟨fun n ↦ Measure.dirac (X n), dirac_mem_innerSliceFeasibleSet (zero_lt_one.trans hp)
      (fun n ↦ interior_subset (hreg_loss.mem_interior n)) w a ε, by simp⟩

/-- Exact zero-budget evaluation $T_a(0) = \sum_n w_n a_n L_\vartheta(X_n)$. -/
theorem innerTransportValue_zero {w a : Fin N → ℝ} (hp : 1 < p) (hw : MeasureTheory.IsWeightVec w)
    (ha : ∀ n, 0 ≤ a n) (hreg_loss : LossRegularity Ξ X L) (ϑ : Param) :
    innerTransportValue p Ξ X w a (L ϑ) 0 = ∑ n, w n * a n * L ϑ (X n) := by
  refine le_antisymm (csSup_le (innerSliceObjective_nonempty hp hreg_loss w a ϑ 0)
    fun _ ⟨ν', ⟨hpr, hc⟩, h⟩ ↦ ?_) (sum_le_innerTransportValue hp hw ha hreg_loss ϑ 0)
  rw [Real.zero_rpow (zero_lt_one.trans hp).ne', ENNReal.ofReal_zero, nonpos_iff_eq_zero,
    Finset.sum_eq_zero_iff] at hc
  refine h ▸ le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
  rcases eq_or_lt_of_le (mul_nonneg (hw.nonneg n) (ha n)) with hwa | hwa; · simp [← hwa]
  have hlint : ∫⁻ y, edist (X n) y ^ p ∂(ν' n) = 0 :=
    (mul_eq_zero.mp (hc n (Finset.mem_univ n))).resolve_left (ENNReal.ofReal_pos.mpr hwa).ne'
  have _ : IsProbabilityMeasure (ν' n) := (hpr n).1
  rw [integral_eq_const (((lintegral_eq_zero_iff
    ((measurable_const.edist measurable_id).pow_const p)).mp hlint).mono fun y hy ↦ by
      rw [← edist_eq_zero.mp (by_contra fun hne ↦
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) (edist_ne_top (X n) y)).ne' hy)])]

/-! ### 3. Explicit Dual-Maximizer Perturbations and Perturbed-Point Loss Expansion -/

private lemma sum_mul_le_rpow_sum_mul_rpow (hp : 1 < p) {wHat u v : Fin N → ℝ}
    (hwHat : ∀ n, 0 ≤ wHat n) (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n) :
    ∑ n : Fin N, wHat n * (u n * v n) ≤
      (∑ n : Fin N, wHat n * u n ^ conjugateExp p) ^ (1 / conjugateExp p) *
        (∑ n : Fin N, wHat n * v n ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < conjugateExp p := zero_lt_one.trans (conjugateExp_gt_one hp)
  have hsp (n : Fin N) : wHat n * (u n * v n) =
      (wHat n ^ (1 / conjugateExp p) * u n) * (wHat n ^ (1 / p) * v n) := by
    have hw_eq : wHat n = wHat n ^ (1 / conjugateExp p) * wHat n ^ (1 / p) := by
      rcases eq_or_lt_of_le (hwHat n) with h0 | hpos
      · rw [← h0, Real.zero_rpow (one_div_ne_zero hq0.ne'), zero_mul]
      · rw [← Real.rpow_add hpos, add_comm, inv_add_inv_conjugateExp hp, Real.rpow_one]
    conv_lhs => rw [hw_eq]
    ring
  simp_rw [hsp]
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (holderConjugate_conjugateExp hp).symm
    (fun n _ ↦ mul_nonneg (Real.rpow_nonneg (hwHat n) _) (hu n))
    (fun n _ ↦ mul_nonneg (Real.rpow_nonneg (hwHat n) _) (hv n))).trans_eq ?_
  congr 2 <;> refine Finset.sum_congr rfl fun n _ ↦ ?_
  · rw [Real.mul_rpow (Real.rpow_nonneg (hwHat n) _) (hu n), ← Real.rpow_mul (hwHat n),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  · rw [Real.mul_rpow (Real.rpow_nonneg (hwHat n) _) (hv n), ← Real.rpow_mul (hwHat n),
      one_div_mul_cancel hp0.ne', Real.rpow_one]

private lemma sum_mul_le_of_sum_rpow_le (hp : 1 < p) {wHat v : Fin N → ℝ}
    (hwHat : MeasureTheory.IsWeightVec wHat) (hv : ∀ n, 0 ≤ v n) {ε : ℝ} (hε : 0 ≤ ε)
    (hle : ∑ n : Fin N, wHat n * v n ^ p ≤ ε ^ p) : ∑ n : Fin N, wHat n * v n ≤ ε := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hj : ∑ n, wHat n * v n ≤ (∑ n, wHat n * v n ^ p) ^ (1 / p) := by
    simpa [hwHat.sum_eq_one] using
      sum_mul_le_rpow_sum_mul_rpow hp hwHat.nonneg (fun _ : Fin N ↦ zero_le_one) hv
  exact hj.trans ((Real.rpow_le_rpow
    (Finset.sum_nonneg fun n _ ↦ mul_nonneg (hwHat.nonneg n) (Real.rpow_nonneg (hv n) p)) hle
    (one_div_nonneg.mpr hp0.le)).trans_eq
      (by rw [← Real.rpow_mul hε, mul_one_div_cancel hp0.ne', Real.rpow_one]))

/-- Deterministic steepest-ascent trajectory perturbation under scenario weights `wHat`. -/
def transportPerturbedPath {d T N : ℕ} (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (wHat : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (f : WeightedTrajectory κ lam p → ℝ) (ε : ℝ) (n : Fin N) : WeightedTrajectory κ lam p :=
  let ΥHat := transportSensitivity κ lam p wHat X f
  if 0 < ΥHat then
    X n + (ε * (pathDualNorm κ lam p (pathGrad f (X n))) ^ (conjugateExp p - 1) *
      ΥHat ^ (1 - conjugateExp p)) • pathDualMaximizer κ lam p (pathGrad f (X n))
  else X n

/-- Definitional equality between `structuredPaths` and `transportPerturbedPath`. -/
theorem structuredPaths_eq_transportPerturbedPath (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (f : WeightedTrajectory κ lam p → ℝ) (ε τ : ℝ) :
    structuredPaths κ lam p ϕ w X f ε τ =
      transportPerturbedPath κ lam p (structuredWeights ϕ w X f τ) X f ε := rfl

private lemma transportPerturbedPath_of_pos {wHat : Fin N → ℝ} {f : WeightedTrajectory κ lam p → ℝ}
    (hΥ : 0 < transportSensitivity κ lam p wHat X f) (ε : ℝ) (n : Fin N) :
    transportPerturbedPath κ lam p wHat X f ε n = X n +
      (ε * (pathDualNorm κ lam p (pathGrad f (X n))) ^ (conjugateExp p - 1) *
        (transportSensitivity κ lam p wHat X f) ^ (1 - conjugateExp p)) •
        pathDualMaximizer κ lam p (pathGrad f (X n)) := by
  dsimp only [transportPerturbedPath]; exact ite_eq_left_iff.mpr fun h ↦ absurd hΥ h

private lemma transportPerturbedPath_of_nonpos {wHat : Fin N → ℝ}
    {f : WeightedTrajectory κ lam p → ℝ} (hΥ : ¬ 0 < transportSensitivity κ lam p wHat X f)
    (ε : ℝ) (n : Fin N) : transportPerturbedPath κ lam p wHat X f ε n = X n := by
  dsimp only [transportPerturbedPath]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hΥ

/-- Anchor-to-perturbation distance when $\Upsilon_{\widehat w} > 0$ and $\varepsilon \ge 0$. -/
theorem dist_transportPerturbedPath_of_pos (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    {wHat : Fin N → ℝ} {f : WeightedTrajectory κ lam p → ℝ}
    (hΥ : 0 < transportSensitivity κ lam p wHat X f) {ε : ℝ} (hε : 0 ≤ ε) (n : Fin N) :
    dist (X n) (transportPerturbedPath κ lam p wHat X f ε n) =
      ε * (pathDualNorm κ lam p (pathGrad f (X n))) ^ (conjugateExp p - 1) *
        (transportSensitivity κ lam p wHat X f) ^ (1 - conjugateExp p) := by
  have hsc := mul_nonneg (mul_nonneg hε (Real.rpow_nonneg (pathDualNorm_nonneg hκ hlam p
    (pathGrad f (X n))) (conjugateExp p - 1))) (Real.rpow_nonneg hΥ.le (1 - conjugateExp p))
  rw [transportPerturbedPath_of_pos hΥ, dist_eq_norm, sub_add_eq_sub_sub, sub_self, zero_sub,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc]
  by_cases hgn : pathGrad f (X n) = 0
  · rw [hgn, pathDualMaximizer_zero, norm_zero, mul_zero, pathDualNorm_zero hp,
      Real.zero_rpow (sub_pos.mpr (conjugateExp_gt_one hp)).ne', mul_zero, zero_mul]
  · rw [norm_pathDualMaximizer hp hκ hlam hgn, mul_one]

/-- Transport budget bound $\sum_n \widehat w_n d(X_n, \widehat X_n)^p \le \varepsilon^p$. -/
theorem sum_mul_dist_transportPerturbedPath_rpow_le (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) {wHat : Fin N → ℝ} (hwHat : ∀ n, 0 ≤ wHat n)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ n : Fin N, wHat n * dist (X n) (transportPerturbedPath κ lam p wHat X f ε n) ^ p ≤ ε ^ p := by
  let ΥHat := transportSensitivity κ lam p wHat X f
  by_cases hΥ : 0 < ΥHat
  · have hexp : (1 - conjugateExp p) * p = -conjugateExp p :=
      (by ring : (1 - conjugateExp p) * p = -((conjugateExp p - 1) * p)).trans
        (congrArg Neg.neg (sub_one_mul_eq_conjugateExp hp))
    have hsum : ∑ n, wHat n * dist (X n) (transportPerturbedPath κ lam p wHat X f ε n) ^ p =
        (ε ^ p * ΥHat ^ (-conjugateExp p)) *
          ∑ n, wHat n * (pathDualNorm κ lam p (pathGrad f (X n))) ^ conjugateExp p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hg0 := pathDualNorm_nonneg hκ hlam p (pathGrad f (X n))
      rw [dist_transportPerturbedPath_of_pos hp hκ hlam hΥ hε n,
        (by ring : ε * (pathDualNorm κ lam p (pathGrad f (X n))) ^ (conjugateExp p - 1) *
          ΥHat ^ (1 - conjugateExp p) = (ε * ΥHat ^ (1 - conjugateExp p)) *
            (pathDualNorm κ lam p (pathGrad f (X n))) ^ (conjugateExp p - 1)),
        Real.mul_rpow (mul_nonneg hε (Real.rpow_nonneg hΥ.le _)) (Real.rpow_nonneg hg0 _),
        Real.mul_rpow hε (Real.rpow_nonneg hΥ.le _), ← Real.rpow_mul hΥ.le, hexp,
        ← Real.rpow_mul hg0, sub_one_mul_eq_conjugateExp hp]; ring
    exact le_of_eq (by rw [hsum,
      sum_mul_pathDualNorm_rpow_eq_transportSensitivity_rpow hp hκ hlam hwHat X f,
      mul_assoc, ← Real.rpow_add hΥ, neg_add_cancel, Real.rpow_zero, mul_one])
  · simp_rw [transportPerturbedPath_of_nonpos hΥ, dist_self,
      Real.zero_rpow (zero_lt_one.trans hp).ne', mul_zero, Finset.sum_const_zero]
    exact Real.rpow_nonneg hε p

/-- Exact weighted gradient pairing $\sum_n \widehat w_n \langle g_n, \widehat X_n - X_n \rangle =
\varepsilon \Upsilon_{\widehat w}$. -/
theorem sum_mul_pathInner_transportPerturbedPath (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) {wHat : Fin N → ℝ} (hwHat : ∀ n, 0 ≤ wHat n)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) (ε : ℝ) :
    ∑ n : Fin N, wHat n *
        pathInner (pathGrad f (X n)) (transportPerturbedPath κ lam p wHat X f ε n - X n) =
      ε * transportSensitivity κ lam p wHat X f := by
  have hq_pos : 0 < conjugateExp p := zero_lt_one.trans (conjugateExp_gt_one hp)
  let ΥHat := transportSensitivity κ lam p wHat X f
  by_cases hΥ : 0 < ΥHat
  · have hsum : ∑ n, wHat n *
        pathInner (pathGrad f (X n)) (transportPerturbedPath κ lam p wHat X f ε n - X n) =
          (ε * ΥHat ^ (1 - conjugateExp p)) *
            ∑ n, wHat n * (pathDualNorm κ lam p (pathGrad f (X n))) ^ conjugateExp p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      let g_n := pathGrad f (X n)
      rw [transportPerturbedPath_of_pos hΥ, add_sub_cancel_left, pathInner_smul_right,
        pathInner_pathDualMaximizer hp hκ hlam _]
      have hpow : (pathDualNorm κ lam p g_n) ^ (conjugateExp p - 1) * pathDualNorm κ lam p g_n =
          (pathDualNorm κ lam p g_n) ^ conjugateExp p := by
        rcases eq_or_lt_of_le (pathDualNorm_nonneg hκ hlam p g_n) with hg0 | hg_pos
        · simp [← hg0, Real.zero_rpow hq_pos.ne']
        · rw [← Real.rpow_add_one hg_pos.ne', sub_add_cancel]
      linear_combination wHat n * (ε * ΥHat ^ (1 - conjugateExp p)) * hpow
    rw [hsum, sum_mul_pathDualNorm_rpow_eq_transportSensitivity_rpow hp hκ hlam hwHat X f,
      mul_assoc, ← Real.rpow_add hΥ, one_sub_conjugateExp_add_conjugateExp, Real.rpow_one]
  · simp [ΥHat, le_antisymm (not_lt.mp hΥ) (transportSensitivity_nonneg hκ hlam hwHat X f),
      transportPerturbedPath_of_nonpos hΥ]

/-- Uniform positive radius $r > 0$ across anchors ensuring $\overline B(X_n, r) \subseteq \Xi$ and
the first-order Taylor bound with slope $\zeta > 0$. -/
theorem exists_uniform_taylor_radius (hreg_loss : LossRegularity Ξ X L) (ϑ : Param)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ r > (0 : ℝ), (∀ n : Fin N, Metric.closedBall (X n) r ⊆ Ξ) ∧
      ∀ (n : Fin N) (y : WeightedTrajectory κ lam p), dist (X n) y ≤ r →
        |L ϑ y - L ϑ (X n) - pathInner (pathGrad (L ϑ) (X n)) (y - X n)| ≤ ζ * dist (X n) y := by
  have hpt (n : Fin N) : ∃ rn > (0 : ℝ), Metric.closedBall (X n) rn ⊆ Ξ ∧ ∀ y, dist (X n) y ≤ rn →
      |L ϑ y - L ϑ (X n) - pathInner (pathGrad (L ϑ) (X n)) (y - X n)| ≤ ζ * dist (X n) y := by
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp (hreg_loss.mem_interior n))
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhds_iff.mp ((hreg_loss.taylor_at_sample ϑ n).bound hζ)
    refine ⟨min r₁ r₂ / 2, half_pos (lt_min hr₁ hr₂), fun y hy ↦ hb₁ (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hy).trans_lt ((half_lt_self (lt_min hr₁ hr₂)).trans_le
        (min_le_left _ _)))), fun y hy ↦ ?_⟩
    have hb : ‖L ϑ (X n + (y - X n)) - L ϑ (X n) -
        pathInner (pathGrad (L ϑ) (X n)) (y - X n)‖ ≤ ζ * ‖‖y - X n‖‖ := hb₂ (by
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm]
      exact hy.trans_lt ((half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _)))
    rw [add_sub_cancel, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm, ← dist_eq_norm,
      dist_comm] at hb; exact hb
  choose r_fn hr_pos hr_sub hr_tay using hpt
  by_cases hN : Nonempty (Fin N)
  · let _ := hN
    exact ⟨Finset.univ.inf' Finset.univ_nonempty r_fn,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun n _ ↦ hr_pos n,
      fun n y hy ↦ hr_sub n (Metric.closedBall_subset_closedBall
        (Finset.inf'_le r_fn (Finset.mem_univ n)) hy),
      fun n y hy ↦ hr_tay n y (hy.trans (Finset.inf'_le r_fn (Finset.mem_univ n)))⟩
  · rw [not_nonempty_iff] at hN; exact ⟨1, zero_lt_one, fun n ↦ hN.elim n, fun n ↦ hN.elim n⟩

/-- **Uniform perturbed-point admissibility and loss expansion (`perturbation_loss_expansion`).** -/
theorem perturbation_loss_expansion {w : Fin N → ℝ} (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) (hw : MeasureTheory.IsWeightVec w)
    (hreg_loss : LossRegularity Ξ X L) (ϑ : Param) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ ε : ℝ in 𝓝[≥] (0 : ℝ), ∀ a ∈ supportSmallReweightSet w δ,
      (∀ n : Fin N, transportPerturbedPath κ lam p (fun m ↦ w m * a m) X (L ϑ) ε n ∈ Ξ) ∧
      |(∑ n : Fin N, w n * a n *
          L ϑ (transportPerturbedPath κ lam p (fun m ↦ w m * a m) X (L ϑ) ε n)) -
        ∑ n : Fin N, w n * a n * L ϑ (X n) -
        ε * transportSensitivity κ lam p (fun m ↦ w m * a m) X (L ϑ)| ≤ ζ * ε := by
  obtain ⟨r, hr, hsub, htaylor⟩ := exists_uniform_taylor_radius hreg_loss ϑ hζ
  let q := conjugateExp p
  have hq1 : 0 < q - 1 := sub_pos.mpr (conjugateExp_gt_one hp)
  let Υ_min := (1 - δ) ^ (1 / q) * transportSensitivity κ lam p w X (L ϑ)
  let G_max := ∑ m : Fin N, (pathDualNorm κ lam p (pathGrad (L ϑ) (X m))) ^ (q - 1)
  have hG_nn : 0 ≤ G_max :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (pathDualNorm_nonneg hκ hlam p _) _
  let M := G_max * Υ_min ^ (1 - q) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (mul_nonneg hG_nn (Real.rpow_nonneg
    (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hδ.2.le) _)
      (transportSensitivity_nonneg hκ hlam hw.nonneg X (L ϑ))) _)) zero_lt_one
  refine eventually_nhdsWithin_iff.mpr (Filter.mem_of_superset
    (Metric.ball_mem_nhds 0 (div_pos hr hM_pos)) fun ε hε (hε0 : 0 ≤ ε) a ha ↦ ?_)
  have hε_le : ε ≤ r / M := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hε0] at hε; exact hε.le
  let XHat := transportPerturbedPath κ lam p (fun m ↦ w m * a m) X (L ϑ) ε
  have hdist (n : Fin N) : dist (X n) (XHat n) ≤ r := by
    by_cases hΥ_pos : 0 < transportSensitivity κ lam p (fun m ↦ w m * a m) X (L ϑ)
    · have hΥ_w : 0 < transportSensitivity κ lam p w X (L ϑ) := by_contra fun hle ↦ hΥ_pos.not_ge
        ((transportSensitivity_mul_le_of_mem_supportSmallReweightSet hp hκ hlam hw hδ ha
          X (L ϑ)).trans (by rw [le_antisymm (not_lt.mp hle)
            (transportSensitivity_nonneg hκ hlam hw.nonneg X (L ϑ)), mul_zero]))
      have hgn : (pathDualNorm κ lam p (pathGrad (L ϑ) (X n))) ^ (q - 1) ≤ G_max :=
        Finset.single_le_sum (f := fun m ↦ (pathDualNorm κ lam p (pathGrad (L ϑ) (X m))) ^ (q - 1))
          (fun _ _ ↦ Real.rpow_nonneg (pathDualNorm_nonneg hκ hlam p _) _) (Finset.mem_univ n)
      have hΥ_rp := Real.rpow_le_rpow_of_nonpos
        (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hδ.2) _) hΥ_w)
        (le_transportSensitivity_mul_of_mem_supportSmallReweightSet hp hκ hlam hw hδ ha X (L ϑ))
        (by linarith [hq1] : 1 - q ≤ 0)
      rw [dist_transportPerturbedPath_of_pos hp hκ hlam hΥ_pos hε0 n]
      exact ((mul_le_mul (mul_le_mul_of_nonneg_left hgn hε0) hΥ_rp
        (Real.rpow_nonneg hΥ_pos.le _) (mul_nonneg hε0 hG_nn)).trans
        ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right zero_le_one : G_max * Υ_min ^ (1 - q) ≤ M) hε0))).trans
        ((mul_le_mul_of_nonneg_right hε_le hM_pos.le).trans_eq (div_mul_cancel₀ r hM_pos.ne'))
    · rw [show XHat n = X n from transportPerturbedPath_of_nonpos hΥ_pos ε n, dist_self]
      exact hr.le
  have hwHat := isWeightVec_mul_of_mem_supportSmallReweightSet hw ha
  refine ⟨fun n ↦ hsub n (Metric.mem_closedBall.mpr (by simpa [dist_comm] using hdist n)), ?_⟩
  have hrew : (∑ n, w n * a n * L ϑ (XHat n)) - ∑ n, w n * a n * L ϑ (X n) -
      ε * transportSensitivity κ lam p (fun m ↦ w m * a m) X (L ϑ) = ∑ n, (w n * a n) *
        (L ϑ (XHat n) - L ϑ (X n) - pathInner (pathGrad (L ϑ) (X n)) (XHat n - X n)) := by
    rw [← sum_mul_pathInner_transportPerturbedPath hp hκ hlam hwHat.nonneg X (L ϑ) ε,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hL1 := sum_mul_le_of_sum_rpow_le hp hwHat (fun _ ↦ dist_nonneg) hε0
    (sum_mul_dist_transportPerturbedPath_rpow_le hp hκ hlam hwHat.nonneg X (L ϑ) hε0)
  rw [hrew]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (g := fun n ↦ (w n * a n) * (ζ * dist (X n) (XHat n))) fun n _ ↦ ?_)).trans ?_
  · rw [abs_mul, abs_of_nonneg (hwHat.nonneg n)]
    exact mul_le_mul_of_nonneg_left (htaylor n (XHat n) (hdist n)) (hwHat.nonneg n)
  · exact (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring :
      ∑ n, (w n * a n) * (ζ * dist (X n) (XHat n)) =
        ζ * ∑ n, (w n * a n) * dist (X n) (XHat n)).trans_le (mul_le_mul_of_nonneg_left hL1 hζ.le)

/-! ### 4. Uniform OT First-Order Expansion Under Small Reweightings -/

private lemma innerTransportValue_le_upper_bound {w a : Fin N → ℝ} (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) (hw : MeasureTheory.IsWeightVec w) (ha : ∀ n, 0 ≤ a n)
    (hsum : ∑ n, w n * a n = 1) (hreg_loss : LossRegularity Ξ X L) (ϑ : Param) {B r ζ ε : ℝ}
    (hB : ∀ x ∈ Ξ, |L ϑ x| ≤ B) (hr : 0 < r) (hζ : 0 < ζ) (hε : 0 ≤ ε)
    (htaylor : ∀ n y, dist (X n) y ≤ r →
      |L ϑ y - L ϑ (X n) - pathInner (pathGrad (L ϑ) (X n)) (y - X n)| ≤ ζ * dist (X n) y) :
    innerTransportValue p Ξ X w a (L ϑ) ε ≤ ∑ n, w n * a n * L ϑ (X n) +
      ε * transportSensitivity κ lam p (fun n ↦ w n * a n) X (L ϑ) +
      ζ * ε + 2 * B * r ^ (-p) * ε ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let wHat : Fin N → ℝ := fun n ↦ w n * a n
  have hwHat : MeasureTheory.IsWeightVec wHat := ⟨fun n ↦ mul_nonneg (hw.nonneg n) (ha n), hsum⟩
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans
    (hB (X hw.nonempty.some) (interior_subset (hreg_loss.mem_interior hw.nonempty.some)))
  refine csSup_le (innerSliceObjective_nonempty hp hreg_loss w a ϑ ε) fun _ ⟨ν', ⟨hpr, hbg⟩, h⟩ ↦ ?_
  rw [← h]
  let M : Fin N → ℝ := fun n ↦ (∫⁻ y, edist (X n) y ^ p ∂(ν' n)).toReal
  have hM_nn (n : Fin N) : 0 ≤ M n := ENNReal.toReal_nonneg
  have hfin_p (n : Fin N) (hwn : 0 < wHat n) : ∫⁻ y, edist (X n) y ^ p ∂(ν' n) ≠ ⊤ := fun htop ↦ by
    have hlt := (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ n)).trans_lt
      (hbg.trans_lt ENNReal.ofReal_lt_top)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hwn).ne'] at hlt; exact hlt.false
  have hM_sum : ∑ n, wHat n * M n ≤ ε ^ p := by
    rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hε p),
      ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ mul_nonneg (hwHat.nonneg n) (hM_nn n))]
    refine (Finset.sum_le_sum fun n _ ↦ ?_).trans hbg
    rcases eq_or_lt_of_le (hwHat.nonneg n) with h0 | hpos; · simp [wHat, ← h0]
    rw [ENNReal.ofReal_mul hpos.le, ENNReal.ofReal_toReal (hfin_p n hpos)]
  have hM_root : (∑ n, wHat n * M n) ^ (1 / p) ≤ ε :=
    (Real.rpow_le_rpow (Finset.sum_nonneg fun n _ ↦ mul_nonneg (hwHat.nonneg n) (hM_nn n))
      hM_sum (one_div_nonneg.mpr hp_pos.le)).trans_eq
      (by rw [← Real.rpow_mul hε, mul_one_div_cancel hp_pos.ne', Real.rpow_one])
  have hslice (n : Fin N) : wHat n * ∫ y, L ϑ y ∂(ν' n) ≤ wHat n * L ϑ (X n) +
      wHat n * (pathDualNorm κ lam p (pathGrad (L ϑ) (X n)) * M n ^ (1 / p)) +
      ζ * (wHat n * M n ^ (1 / p)) + 2 * B * r ^ (-p) * (wHat n * M n) := by
    rcases eq_or_lt_of_le (hwHat.nonneg n) with hwn0 | hwn_pos; · simp [← hwn0]
    have _ : IsProbabilityMeasure (ν' n) := (hpr n).1
    have hed_m : Measurable (fun y ↦ edist (X n) y) := measurable_const.edist measurable_id
    have hL1_enn : ∫⁻ y, edist (X n) y ∂(ν' n) ≤ (∫⁻ y, edist (X n) y ^ p ∂(ν' n)) ^ (1 / p) := by
      simpa [ENNReal.one_rpow] using ENNReal.lintegral_mul_le_Lp_mul_Lq (ν' n)
        (holderConjugate_conjugateExp hp) hed_m.aemeasurable (aemeasurable_const (b := 1))
    have hLp_lt := ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp_pos.le) (hfin_p n hwn_pos)
    have hd_int : Integrable (fun y ↦ dist (X n) y) (ν' n) := by
      simp_rw [dist_edist]
      exact integrable_toReal_of_lintegral_ne_top hed_m.aemeasurable (hL1_enn.trans_lt hLp_lt).ne
    have hd_le : ∫ y, dist (X n) y ∂(ν' n) ≤ M n ^ (1 / p) := by
      simp_rw [dist_edist]
      rw [integral_toReal hed_m.aemeasurable (Eventually.of_forall fun y ↦ edist_lt_top (X n) y)]
      exact (ENNReal.toReal_mono hLp_lt.ne hL1_enn).trans_eq (ENNReal.toReal_rpow _ _).symm
    let Bn : Set (WeightedTrajectory κ lam p) := Metric.closedBall (X n) r
    have hBn_m : MeasurableSet Bnᶜ := Metric.isClosed_closedBall.measurableSet.compl
    have htail : (ν' n Bnᶜ).toReal ≤ r ^ (-p) * M n := by
      have hsub : Bnᶜ ⊆ {y | ENNReal.ofReal (r ^ p) ≤ edist (X n) y ^ p} := fun y hy ↦ by
        have hr_lt : r < dist (X n) y := by simpa [Bn, Metric.mem_closedBall, dist_comm] using hy
        change ENNReal.ofReal (r ^ p) ≤ edist (X n) y ^ p
        rw [← ENNReal.ofReal_rpow_of_pos hr, edist_dist]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hr_lt.le) hp_pos.le
      have hmr := ENNReal.toReal_mono (hfin_p n hwn_pos) ((mul_le_mul_of_nonneg_left
        (measure_mono hsub) zero_le).trans (mul_meas_ge_le_lintegral (hed_m.pow_const p) _))
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hr p).le] at hmr
      exact (by rw [← mul_assoc, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul] :
        (ν' n Bnᶜ).toReal = r ^ (-p) * (r ^ p * (ν' n Bnᶜ).toReal)).trans_le
          (mul_le_mul_of_nonneg_left hmr (Real.rpow_pos_of_pos hr (-p)).le)
    let cn := pathDualNorm κ lam p (pathGrad (L ϑ) (X n)) + ζ
    have hcn : 0 ≤ cn := add_nonneg (pathDualNorm_nonneg hκ hlam p _) hζ.le
    let ind : WeightedTrajectory κ lam p → ℝ := Bnᶜ.indicator (fun _ ↦ 2 * B)
    have hind_int : Integrable ind (ν' n) := (integrable_const (2 * B)).indicator hBn_m
    have hlin_int : Integrable (fun y ↦ L ϑ (X n) + cn * dist (X n) y) (ν' n) :=
      (integrable_const _).fun_add (hd_int.const_mul cn)
    have hae_le : ∀ᵐ y ∂(ν' n), L ϑ y ≤ (L ϑ (X n) + cn * dist (X n) y) + ind y := by
      have hXn : X n ∈ Ξ := interior_subset (hreg_loss.mem_interior n)
      refine (hpr n).ae_mem.mono fun y hy ↦ ?_
      by_cases hyB : y ∈ Bn
      · have hy_d : dist (X n) y ≤ r := by simpa [Bn, Metric.mem_closedBall, dist_comm] using hyB
        have hp_in : pathInner (pathGrad (L ϑ) (X n)) (y - X n) ≤
            pathDualNorm κ lam p (pathGrad (L ϑ) (X n)) * dist (X n) y := by
          simpa [← dist_eq_norm, dist_comm (X n) y, mul_comm] using
            pathInner_le_mul_pathDualNorm hp hκ hlam (pathGrad (L ϑ) (X n)) (y - X n)
        have hi0 : ind y = 0 := by simp [ind, hyB]
        dsimp only [cn]; linarith [(abs_le.mp (htaylor n y hy_d)).2]
      · have hi1 : ind y = 2 * B := Set.indicator_of_mem hyB _
        linarith [(abs_le.mp (hB y hy)).2, (abs_le.mp (hB (X n) hXn)).1,
          mul_nonneg hcn (dist_nonneg (x := X n) (y := y))]
    have hmono := integral_mono_ae
      (integrable_of_isProbOn_of_bdd (hpr n) (hreg_loss.measurable_loss ϑ) hB)
      (hlin_int.fun_add hind_int) hae_le
    rw [integral_add hlin_int hind_int, integral_add (integrable_const _) (hd_int.const_mul cn),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      show ∫ y, ind y ∂(ν' n) = 2 * B * (ν' n Bnᶜ).toReal by
        dsimp only [ind]; rw [integral_indicator_const _ hBn_m, Measure.real_def,
          smul_eq_mul, mul_comm]] at hmono
    have hexp := mul_le_mul_of_nonneg_left
      (hmono.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd_le hcn))
        (mul_le_mul_of_nonneg_left htail (by positivity)))) hwn_pos.le
    dsimp only [wHat, cn] at hexp ⊢; linarith
  have hMp (n : Fin N) : (M n ^ (1 / p)) ^ p = M n := by
    rw [← Real.rpow_mul (hM_nn n), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hgrad : ∑ n, wHat n * (pathDualNorm κ lam p (pathGrad (L ϑ) (X n)) * M n ^ (1 / p)) ≤
      ε * transportSensitivity κ lam p wHat X (L ϑ) := by
    have hh := sum_mul_le_rpow_sum_mul_rpow hp hwHat.nonneg
      (fun n ↦ pathDualNorm_nonneg hκ hlam p (pathGrad (L ϑ) (X n)))
      (fun n ↦ Real.rpow_nonneg (hM_nn n) (1 / p))
    simp_rw [hMp] at hh; rw [← transportSensitivity_def] at hh; rw [mul_comm ε]
    exact hh.trans (mul_le_mul_of_nonneg_left hM_root
      (transportSensitivity_nonneg hκ hlam hwHat.nonneg X (L ϑ)))
  have hlin := sum_mul_le_of_sum_rpow_le hp hwHat (fun n ↦ Real.rpow_nonneg (hM_nn n) (1 / p)) hε
    (by simp_rw [hMp]; exact hM_sum)
  exact ((Finset.sum_le_sum fun n _ ↦ hslice n).trans_eq
    (by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, wHat])).trans
    (add_le_add (add_le_add (add_le_add le_rfl hgrad) (mul_le_mul_of_nonneg_left hlin hζ.le))
      (mul_le_mul_of_nonneg_left hM_sum
        (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hr (-p)).le)))

/-- Upper boundedness of the OT sensitivity error image over `supportSmallReweightSet w δ`. -/
theorem bddAbove_abs_innerTransportValue_error_supportSmallReweightSet {w : Fin N → ℝ}
    (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (hw : MeasureTheory.IsWeightVec w) (hreg_loss : LossRegularity Ξ X L) (ϑ : Param)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (ε : ℝ) :
    BddAbove ((fun a ↦ |innerTransportValue p Ξ X w a (L ϑ) ε - ∑ n, w n * a n * L ϑ (X n) -
      ε * transportSensitivity κ lam p (fun n ↦ w n * a n) X (L ϑ)|) ''
        supportSmallReweightSet w δ) := by
  obtain ⟨B, hB⟩ := hreg_loss.bdd_on_pathSpace ϑ
  refine ⟨2 * B + |ε| * ((1 + δ) ^ (1 / conjugateExp p) * transportSensitivity κ lam p w X (L ϑ)),
    fun _ ⟨a, ha, h⟩ ↦ h ▸ ?_⟩
  have hwHat := isWeightVec_mul_of_mem_supportSmallReweightSet hw ha
  have hnom : |∑ n, w n * a n * L ϑ (X n)| ≤ B :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun n ↦ (w n * a n) * B)
      fun n _ ↦ by
        rw [abs_mul, abs_of_nonneg (hwHat.nonneg n)]
        exact mul_le_mul_of_nonneg_left (hB (X n) (interior_subset (hreg_loss.mem_interior n)))
          (hwHat.nonneg n)).trans_eq (by rw [← Finset.sum_mul, hwHat.sum_eq_one, one_mul]))
  have hT_le : innerTransportValue p Ξ X w a (L ϑ) ε ≤ B :=
    csSup_le (innerSliceObjective_nonempty hp hreg_loss w a ϑ ε) fun _ ⟨ν', hν', h'⟩ ↦ h' ▸
      (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_integral_le_of_isProbOn_of_bdd (hν'.1 n) hB))
        (hwHat.nonneg n)).trans_eq (by rw [← Finset.sum_mul, hwHat.sum_eq_one, one_mul])
  have hT_ge := (abs_le.mp hnom).1.trans (sum_le_innerTransportValue hp hw ha.1 hreg_loss ϑ ε)
  have hsens : |ε * transportSensitivity κ lam p (fun n ↦ w n * a n) X (L ϑ)| ≤
      |ε| * ((1 + δ) ^ (1 / conjugateExp p) * transportSensitivity κ lam p w X (L ϑ)) := by
    rw [abs_mul, abs_of_nonneg (transportSensitivity_nonneg hκ hlam hwHat.nonneg X (L ϑ))]
    exact mul_le_mul_of_nonneg_left
      (transportSensitivity_mul_le_of_mem_supportSmallReweightSet hp hκ hlam hw hδ ha X (L ϑ))
      (abs_nonneg ε)
  exact (abs_sub _ _).trans (add_le_add (abs_sub_le_iff.mpr
    ⟨by linarith [(abs_le.mp hnom).1], by linarith [(abs_le.mp hnom).2]⟩) hsens)

/-- **Uniform OT expansion over `supportSmallReweightSet` on $\mathcal{N}_{\ge 0}(0)$.** -/
theorem uniform_ot_supportSmallReweight_expansion {w : Fin N → ℝ} (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) (hw : MeasureTheory.IsWeightVec w) (hreg_loss : LossRegularity Ξ X L)
    (ϑ : Param) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (fun ε : ℝ ↦ sSup ((fun a ↦ |innerTransportValue p Ξ X w a (L ϑ) ε - ∑ n, w n * a n * L ϑ (X n)
      - ε * transportSensitivity κ lam p (fun n ↦ w n * a n) X (L ϑ)|) ''
        supportSmallReweightSet w δ)) =o[𝓝[≥] (0 : ℝ)] id := by
  rw [isLittleO_iff]; intro c hc
  obtain ⟨r, hr, -, htaylor⟩ := exists_uniform_taylor_radius hreg_loss ϑ (half_pos hc)
  obtain ⟨B, hB⟩ := hreg_loss.bdd_on_pathSpace ϑ
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans
    (hB (X hw.nonempty.some) (interior_subset (hreg_loss.mem_interior hw.nonempty.some)))
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let K := 2 * B * r ^ (-p) + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos
    (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hr (-p)).le) zero_lt_one
  let ε₁ := (c / (2 * K)) ^ (1 / (p - 1))
  have hε₁ : 0 < ε₁ := Real.rpow_pos_of_pos (div_pos hc (by positivity)) (1 / (p - 1))
  have htail_ev : ∀ᶠ ε : ℝ in 𝓝[≥] (0 : ℝ), 0 ≤ ε ∧ 2 * B * r ^ (-p) * ε ^ p ≤ (c / 2) * ε := by
    refine eventually_nhdsWithin_iff.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hε₁)
      fun ε hε (hε0 : 0 ≤ ε) ↦ ⟨hε0, ?_⟩)
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos; · simp [Real.zero_rpow hp_pos.ne']
    have hε_le : ε ≤ ε₁ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hε0] at hε; exact hε.le
    have hpow : ε ^ (p - 1) ≤ c / (2 * K) := (Real.rpow_le_rpow hε0 hε_le hp1.le).trans_eq
      (by dsimp only [ε₁]; rw [← Real.rpow_mul (div_pos hc (by positivity)).le,
        one_div_mul_cancel hp1.ne', Real.rpow_one])
    have hsp : ε ^ p = ε ^ (p - 1) * ε := by rw [← Real.rpow_add_one hε_pos.ne', sub_add_cancel]
    have hKle : 2 * B * r ^ (-p) ≤ K := le_add_of_nonneg_right zero_le_one
    exact (by rw [hsp, mul_assoc] : 2 * B * r ^ (-p) * ε ^ p =
      (2 * B * r ^ (-p)) * (ε ^ (p - 1) * ε)).trans_le ((mul_le_mul hKle
        (mul_le_mul_of_nonneg_right hpow hε0) (mul_nonneg (Real.rpow_nonneg hε0 _) hε0)
        hK.le).trans_eq (by field_simp [hK.ne']))
  filter_upwards [htail_ev,
    perturbation_loss_expansion hp hκ hlam hw hreg_loss ϑ hδ (half_pos hc)] with ε ⟨hε0, htail⟩ hpt₀
  let err : (Fin N → ℝ) → ℝ := fun a ↦ |innerTransportValue p Ξ X w a (L ϑ) ε -
    ∑ n, w n * a n * L ϑ (X n) - ε * transportSensitivity κ lam p (fun n ↦ w n * a n) X (L ϑ)|
  have hpt (a : Fin N → ℝ) (ha : a ∈ supportSmallReweightSet w δ) : err a ≤ c * ε := by
    have hup := innerTransportValue_le_upper_bound hp hκ hlam hw ha.1 ha.2.1 hreg_loss ϑ
      hB hr (half_pos hc) hε0 htaylor
    obtain ⟨hmem_Ξ, hlow_pert⟩ := hpt₀ a ha
    let XHat := transportPerturbedPath κ lam p (fun m ↦ w m * a m) X (L ϑ) ε
    have hwHat := isWeightVec_mul_of_mem_supportSmallReweightSet hw ha
    have hfeas : (fun n ↦ Measure.dirac (XHat n)) ∈ innerSliceFeasibleSet p Ξ X w a ε :=
      ⟨fun n ↦ isProbOn_dirac (hmem_Ξ n), by
        rw [show ∑ n, ENNReal.ofReal (w n * a n) *
            (∫⁻ y, edist (X n) y ^ p ∂Measure.dirac (XHat n)) =
            ENNReal.ofReal (∑ n, (w n * a n) * dist (X n) (XHat n) ^ p) by
          rw [ENNReal.ofReal_sum_of_nonneg
            (fun n _ ↦ mul_nonneg (hwHat.nonneg n) (Real.rpow_nonneg dist_nonneg p))]
          exact Finset.sum_congr rfl fun n _ ↦ by
            rw [lintegral_dirac, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le,
              ← ENNReal.ofReal_mul (hwHat.nonneg n)]]
        exact ENNReal.ofReal_le_ofReal
          (sum_mul_dist_transportPerturbedPath_rpow_le hp hκ hlam hwHat.nonneg X (L ϑ) hε0)⟩
    have hT_ge : ∑ n, w n * a n * L ϑ (XHat n) ≤ innerTransportValue p Ξ X w a (L ϑ) ε :=
      le_csSup (bddAbove_innerSliceObjective hw ha.1 hreg_loss ϑ ε)
        ⟨fun n ↦ Measure.dirac (XHat n), hfeas, by simp⟩
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hlow_pert).1], by linarith⟩
  have h1 := smallReweightSet_subset_supportSmallReweightSet w δ (ones_mem_smallReweightSet hw
    hδ.1.le)
  have hsup_nn : 0 ≤ sSup (err '' supportSmallReweightSet w δ) := (abs_nonneg _).trans (le_csSup
    (bddAbove_abs_innerTransportValue_error_supportSmallReweightSet hp hκ hlam hw hreg_loss ϑ hδ ε)
    (Set.mem_image_of_mem err h1))
  have hsup_le : sSup (err '' supportSmallReweightSet w δ) ≤ c * ε :=
    csSup_le ⟨_, Set.mem_image_of_mem err h1⟩ (by rintro _ ⟨a, ha, rfl⟩; exact hpt a ha)
  dsimp only [err] at hsup_nn hsup_le
  rw [Real.norm_eq_abs, abs_of_nonneg hsup_nn, id_eq, Real.norm_eq_abs, abs_of_nonneg hε0]
  exact hsup_le

/-- **Uniform OT expansion over `supportSmallReweightSet` on $\mathcal{N}_{> 0}(0)$.** -/
theorem uniform_ot_supportSmallReweight_expansion_nhdsGT {w : Fin N → ℝ} (hp : 1 < p)
    (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i) (hw : MeasureTheory.IsWeightVec w)
    (hreg_loss : LossRegularity Ξ X L) (ϑ : Param) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (fun ε : ℝ ↦ sSup ((fun a ↦ |innerTransportValue p Ξ X w a (L ϑ) ε - ∑ n, w n * a n * L ϑ (X n)
      - ε * transportSensitivity κ lam p (fun n ↦ w n * a n) X (L ϑ)|) ''
        supportSmallReweightSet w δ)) =o[𝓝[>] (0 : ℝ)] id :=
  (uniform_ot_supportSmallReweight_expansion hp hκ hlam hw hreg_loss ϑ hδ).mono
    (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- **Uniform first-order OT expansion under small reweightings on $\mathcal{N}_{\ge 0}(0)$.** -/
theorem uniform_ot_reweighted_expansion {w : Fin N → ℝ} (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) (hw : MeasureTheory.IsWeightVec w) (hreg_loss : LossRegularity Ξ X L)
    (ϑ : Param) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (fun ε : ℝ ↦ sSup ((fun a ↦ |innerTransportValue p Ξ X w a (L ϑ) ε - ∑ n, w n * a n * L ϑ (X n)
      - ε * transportSensitivity κ lam p (fun n ↦ w n * a n) X (L ϑ)|) ''
        smallReweightSet w δ)) =o[𝓝[≥] (0 : ℝ)] id := by
  have hmain := uniform_ot_supportSmallReweight_expansion hp hκ hlam hw hreg_loss ϑ hδ
  rw [isLittleO_iff] at hmain ⊢; exact fun c hc ↦ (hmain hc).mono fun ε hε ↦ by
    let err : (Fin N → ℝ) → ℝ := fun a ↦ |innerTransportValue p Ξ X w a (L ϑ) ε -
      ∑ n, w n * a n * L ϑ (X n) - ε * transportSensitivity κ lam p (fun n ↦ w n * a n) X (L ϑ)|
    have hbdd := bddAbove_abs_innerTransportValue_error_supportSmallReweightSet
      hp hκ hlam hw hreg_loss ϑ hδ ε
    have hsub := Set.image_mono (f := err) (smallReweightSet_subset_supportSmallReweightSet w δ)
    have h1 := Set.mem_image_of_mem err (ones_mem_smallReweightSet hw hδ.1.le)
    have hnn := (abs_nonneg _).trans (le_csSup (hbdd.mono hsub) h1)
    have hmono := csSup_le_csSup hbdd ⟨_, h1⟩ hsub
    dsimp only [err] at hnn hmono
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn.trans hmono)] at hε; exact hmono.trans hε

/-- **Uniform first-order OT expansion under small reweightings on $\mathcal{N}_{> 0}(0)$.** -/
theorem uniform_ot_reweighted_expansion_nhdsGT {w : Fin N → ℝ} (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) (hw : MeasureTheory.IsWeightVec w) (hreg_loss : LossRegularity Ξ X L)
    (ϑ : Param) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (fun ε : ℝ ↦ sSup ((fun a ↦ |innerTransportValue p Ξ X w a (L ϑ) ε - ∑ n, w n * a n * L ϑ (X n)
      - ε * transportSensitivity κ lam p (fun n ↦ w n * a n) X (L ϑ)|) ''
        smallReweightSet w δ)) =o[𝓝[>] (0 : ℝ)] id :=
  (uniform_ot_reweighted_expansion hp hκ hlam hw hreg_loss ϑ hδ).mono
    (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

end Papers.arxiv_2610_07162
