module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Milanian, Alex Dytso, Martina
   Cardone, "$α$-Mutual Information for the Gaussian Noise Channel", arXiv:2604.10922 (v3),
   https://arxiv.org/abs/2604.10922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10922.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.MeanInequalities

/-!
# Rényi Entropy Moment and Quantizer Bounds (`arXiv:2604.10922v3`)

Discrete and differential Rényi entropy properties, sharp moment-based finiteness criteria and
critical-exponent counterexamples on non-negative integers, standard Gaussian differential Rényi
entropy, and two-sided uniform-quantizer Rényi entropy bounds for Milanian, Dytso, and Cardone,
*"$\alpha$-Mutual Information for the Gaussian Noise Channel"* (`arXiv:2604.10922v3`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_10922.renyiEntropyRV_ne_top_of_one_lt`,
  `Papers.arxiv_2604_10922.renyiEntropyRV_lt_top_of_one_lt`:
  finiteness of discrete Rényi entropy $H_\alpha(\mathsf{X}) < \infty$ for every $\alpha > 1$.
- `Papers.arxiv_2604_10922.renyiEntropyRV_lt_top_of_moment_summable`,
  `Papers.arxiv_2604_10922.summable_rpow_inv_of_pos_int_support`:
  general Markov-inequality finiteness of $H_\alpha(\mathsf{W})$ for $\alpha \in (0, 1)$ under
  moment and inverse-power summability conditions.
- `Papers.arxiv_2604_10922.renyiEntropyRV_lt_top_of_nat_support`,
  `Papers.arxiv_2604_10922.renyiEntropyRV_nat_lt_top_of_moment`,
  `Papers.arxiv_2604_10922.renyiEntropyRV_id_lt_top_of_nat_support`,
  `Papers.arxiv_2604_10922.renyiEntropyRV_floor_lt_top_of_moment`:
  sharp Hölder-inequality finiteness of $H_\alpha(\mathsf{W})$ for non-negative integer random
  variables when $\alpha \in (0, 1)$ and $\mathbb{E}[\mathsf{W}^k] < \infty$ for
  $k > (1 - \alpha) / \alpha$, and deduction of $H_\beta(\lfloor \mathsf{X} \rfloor) < \infty$
  from $\mathbb{E}[|\mathsf{X}|^k] < \infty$ for $k > (1 - \beta) / \beta$.
- `Papers.arxiv_2604_10922.summable_inv_mul_log_rpow_iff`,
  `Papers.arxiv_2604_10922.exists_nat_moment_lt_top_renyiEntropyRV_eq_top`:
  Bertrand series convergence criterion and existence of a non-negative integer random variable
  with $\mathbb{E}[\mathsf{W}^{(1 - \alpha) / \alpha}] < \infty$ and
  $H_\alpha(\mathsf{W}) = \infty$ for every $\alpha \in (0, 1)$.
- `Papers.arxiv_2604_10922.renyiDiffEntropy_stdGaussian`,
  `Papers.arxiv_2604_10922.diffRenyiEntropyMeasure_gaussianReal_std`:
  closed-form differential Rényi entropy
  $h_\alpha(\mathsf{Z}) = \frac{1}{2(\alpha - 1)}\log\alpha + \frac{1}{2}\log(2\pi)$ of
  $\mathsf{Z} \sim \mathcal{N}(0, 1)$ for $\alpha \in (0, 1) \cup (1, \infty)$.
- `Papers.arxiv_2604_10922.renyiEntropyRV_floor_le_uniformQuantizer`,
  `Papers.arxiv_2604_10922.renyiEntropyRV_uniformQuantizer_le_floor_add_log`:
  two-sided uniform-quantizer Rényi entropy bounds
  $H_\alpha(\lfloor \mathsf{X} \rfloor) \le H_\alpha(\langle \mathsf{X} \rangle_m) \le
  H_\alpha(\lfloor \mathsf{X} \rfloor) + \log m$ for all $\alpha > 0$ and $m \ge 1$.

## Source correspondence

- `\label{rem:HalphaFinitealphaGreater1}` (`ArXiv_Revision_v2.tex:152-157`):
  `renyiEntropyRV_ne_top_of_one_lt`, `renyiEntropyRV_lt_top_of_one_lt`.
- `\label{lem:bounds_on_renyi_entorpy}` (`ArXiv_Revision_v2.tex:159-167`) and Appendix A
  `\label{app:proof_entropy_moments}` (`ArXiv_Revision_v2.tex:1326-1366`):
  `renyiEntropyRV_lt_top_of_nat_support`, `renyiEntropyRV_nat_lt_top_of_moment`,
  `renyiEntropyRV_id_lt_top_of_nat_support`, `renyiEntropyRV_floor_lt_top_of_moment`,
  `exists_nat_moment_lt_top_renyiEntropyRV_eq_top`.
- `\label{eq:diff_renyi_entropy_Gaussian}` (`ArXiv_Revision_v2.tex:182-185`):
  `renyiDiffEntropy_stdGaussian`, `diffRenyiEntropyMeasure_gaussianReal_std`.
- `\label{lemma:UBLBHalpha}`, `\label{eq:LBUBQuantizedX}` (`ArXiv_Revision_v2.tex:246-254`) and
  Appendix B `\label{app:lemma:UBLBHalpha}` (`ArXiv_Revision_v2.tex:1370-1402`):
  `renyiEntropyRV_floor_le_uniformQuantizer`, `renyiEntropyRV_uniformQuantizer_le_floor_add_log`.
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Finiteness of Discrete Rényi Entropy for $\alpha > 1$ -/

/-- Discrete Rényi entropy `renyiEntropyRV α Y P` is never `∞` when `1 < α`. -/
theorem renyiEntropyRV_ne_top_of_one_lt {Ω E : Type*} [MeasurableSpace Ω] {α : ℝ≥0∞}
    (hα : 1 < α) (Y : Ω → E) (P : Measure Ω) : renyiEntropyRV α Y P ≠ ∞ := by
  rw [renyiEntropyRV_def]; split_ifs with h
  · exact pmfRenyiEntropy_ne_top_of_one_lt hα _
  · exact ENNReal.zero_ne_top

/-- Discrete Rényi entropy `renyiEntropyRV α Y P` is strictly less than `∞` when `1 < α`. -/
theorem renyiEntropyRV_lt_top_of_one_lt {Ω E : Type*} [MeasurableSpace Ω] {α : ℝ≥0∞}
    (hα : 1 < α) (Y : Ω → E) (P : Measure Ω) : renyiEntropyRV α Y P < ∞ :=
  (renyiEntropyRV_ne_top_of_one_lt hα Y P).lt_top

/-! ### Moment Bounds and Sharpness for Discrete Rényi Entropy ($\alpha \in (0, 1)$) -/

private lemma ofReal_ne_zero_of_pos {α : ℝ} (hα : 0 < α) : ENNReal.ofReal α ≠ 0 :=
  (ENNReal.ofReal_pos.mpr hα).ne'

private lemma ofReal_ne_one_of_ne_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    ENNReal.ofReal α ≠ 1 :=
  fun h ↦ hα1 (by simpa [hα0.le] using congrArg ENNReal.toReal h)

private lemma pmf_tsum_rpow_pos {ι : Type*} (p : PMF ι) (α : ℝ) : 0 < ∑' i : ι, (p i) ^ α := by
  obtain ⟨i0, hi0⟩ := p.support_nonempty
  exact (ENNReal.rpow_pos ((p.apply_pos_iff i0).mpr hi0) (p.apply_ne_top i0)).trans_le
    (le_tsum (fun i ↦ (p i) ^ α) i0)

/-- For a positive discrete random variable `W` and order `α ∈ (0, 1)`, finiteness of a positive
moment `∫⁻ ω, ENNReal.ofReal (W ω ^ k) ∂P < ∞` together with summability of `w ↦ (w ^ (α * k))⁻¹`
over the support `{w : ℝ // P {ω | W ω = w} ≠ 0}` implies `renyiEntropyRV (ENNReal.ofReal α) W P <
∞`. -/
theorem renyiEntropyRV_lt_top_of_moment_summable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {W : Ω → ℝ} (hW : AEMeasurable W P)
    (hdisc : HasSum (fun w : ℝ ↦ P {ω | W ω = w}) 1)
    (hpos : ∀ w : ℝ, P {ω | W ω = w} ≠ 0 → 0 < w) {α k : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hk : 0 < k) (hmom : (∫⁻ ω, ENNReal.ofReal (W ω ^ k) ∂P) < ∞)
    (hsum : Summable (fun w : {w : ℝ // P {ω | W ω = w} ≠ 0} ↦ ((w : ℝ) ^ (α * k))⁻¹)) :
    renyiEntropyRV (ENNReal.ofReal α) W P < ∞ := by
  let p : PMF ℝ := ⟨fun w ↦ P {ω | W ω = w}, hdisc⟩
  have hrv : renyiEntropyRV (ENNReal.ofReal α) W P = pmfRenyiEntropy (ENNReal.ofReal α) p :=
    renyiEntropyRV_of_hasSum _ hdisc
  rw [hrv, pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hα0)
    (ofReal_ne_one_of_ne_one hα0 hα1.ne) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hα0.le]
  set M : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (W ω ^ k) ∂P
  have hf_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (W ω ^ k)) P :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const k)).comp_aemeasurable hW
  have hterm_le : ∀ w : {w : ℝ // P {ω | W ω = w} ≠ 0},
      (P {ω | W ω = (w : ℝ)}) ^ α ≤ M ^ α * ENNReal.ofReal (((w : ℝ) ^ (α * k))⁻¹) := fun w ↦ by
    have hw_pos : 0 < (w : ℝ) := hpos w.1 w.2
    have hwk_pos : 0 < (w : ℝ) ^ k := Real.rpow_pos_of_pos hw_pos k
    have hsub : {ω | W ω = (w : ℝ)} ⊆
        {ω | ENNReal.ofReal ((w : ℝ) ^ k) ≤ ENNReal.ofReal (W ω ^ k)} :=
      fun _ hω ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hw_pos.le (le_of_eq hω.symm) hk.le)
    have hmarkov : ENNReal.ofReal ((w : ℝ) ^ k) * P {ω | W ω = (w : ℝ)} ≤ M :=
      (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
        (mul_meas_ge_le_lintegral₀ hf_meas (ENNReal.ofReal ((w : ℝ) ^ k)))
    have hP_le : P {ω | W ω = (w : ℝ)} ≤ M * ENNReal.ofReal (((w : ℝ) ^ k)⁻¹) := by
      have hdiv := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hwk_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (mul_comm (ENNReal.ofReal ((w : ℝ) ^ k)) _ ▸ hmarkov)
      rwa [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hwk_pos] at hdiv
    exact ((ENNReal.rpow_le_rpow hP_le hα0.le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ hα0.le)).trans_eq (by
        rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hwk_pos.le) hα0.le,
          Real.inv_rpow hwk_pos.le, ← Real.rpow_mul hw_pos.le, mul_comm k α])
  have hS_lt : (∑' w : ℝ, (p w) ^ α) < ∞ := by
    set C : ℝ := ∑' w : {w : ℝ // P {ω | W ω = w} ≠ 0}, ((w : ℝ) ^ (α * k))⁻¹
    refine (?_ : (∑' w : ℝ, (p w) ^ α) ≤ M ^ α * ENNReal.ofReal C).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hα0.le hmom.ne) ENNReal.ofReal_lt_top)
    rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    classical
    let s' : Finset {w : ℝ // P {ω | W ω = w} ≠ 0} := s.subtype fun w ↦ P {ω | W ω = w} ≠ 0
    have hfilt : ∑ w ∈ s, (p w) ^ α =
        ∑ w ∈ s.filter (fun w ↦ P {ω | W ω = w} ≠ 0), (P {ω | W ω = w}) ^ α :=
      (Finset.sum_subset (Finset.filter_subset _ s) fun w hws hw ↦ by
        rw [Finset.mem_filter, not_and, not_not] at hw
        exact (hw hws).symm ▸ ENNReal.zero_rpow_of_pos hα0).symm
    have hsub_eq : ∑ w ∈ s, (p w) ^ α = ∑ w ∈ s', (P {ω | W ω = (w : ℝ)}) ^ α :=
      hfilt.trans (Finset.sum_bij (fun (a : {w : ℝ // P {ω | W ω = w} ≠ 0}) _ ↦ a.1)
        (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp ha, a.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩,
          Finset.mem_subtype.mpr (Finset.mem_filter.mp hb).1, rfl⟩) (fun _ _ ↦ rfl)).symm
    rw [hsub_eq]
    refine ((Finset.sum_le_sum fun w _ ↦ hterm_le w).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hsum.sum_le_tsum s' fun w _ ↦
        inv_nonneg.mpr (Real.rpow_nonneg (hpos w.1 w.2).le _))) zero_le)
    rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun w _ ↦
      inv_nonneg.mpr (Real.rpow_nonneg (hpos w.1 w.2).le _)]
  rw [ENNReal.log_pos_real (pmf_tsum_rpow_pos p α).ne' hS_lt.ne, ← EReal.coe_mul,
    EReal.real_coe_toENNReal]
  exact ENNReal.ofReal_lt_top

/-- If all positive-mass atoms of `W` are positive integers and `1 / α < k` (`0 < α`), then
`w ↦ (w ^ (α * k))⁻¹` is summable over `{w : ℝ // P {ω | W ω = w} ≠ 0}`. -/
theorem summable_rpow_inv_of_pos_int_support {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {W : Ω → ℝ} (hsupp : ∀ w : ℝ, P {ω | W ω = w} ≠ 0 → ∃ n : ℕ, 0 < n ∧ w = (n : ℝ))
    {α k : ℝ} (hα0 : 0 < α) (hk : 1 / α < k) :
    Summable (fun w : {w : ℝ // P {ω | W ω = w} ≠ 0} ↦ ((w : ℝ) ^ (α * k))⁻¹) := by
  have hαk : 1 < α * k := by
    rw [← mul_one_div_cancel hα0.ne']
    exact mul_lt_mul_of_pos_left hk hα0
  let idx : {w : ℝ // P {ω | W ω = w} ≠ 0} → ℕ := fun w ↦ (hsupp w.1 w.2).choose
  have hidx_eq : ∀ w : {w : ℝ // P {ω | W ω = w} ≠ 0}, ((idx w : ℕ) : ℝ) = w.1 :=
    fun w ↦ (hsupp w.1 w.2).choose_spec.2.symm
  have hidx_inj : Function.Injective idx := fun a b hab ↦
    Subtype.ext (by rw [← hidx_eq a, ← hidx_eq b, hab])
  exact ((Real.summable_nat_rpow_inv.mpr hαk).comp_injective hidx_inj).congr
    fun w ↦ by simp [Function.comp_apply, hidx_eq w]

/-- **Lemma 1, Part 1** (`\label{lem:bounds_on_renyi_entorpy}`, `ArXiv_Revision_v2.tex:159-167`,
Appendix A `ArXiv_Revision_v2.tex:1328-1343`): for a discrete random variable `W` supported on
non-negative integers, `0 < α < 1`, `(1 - α) / α < k`, and
`∫⁻ ω, ENNReal.ofReal (W ω ^ k) ∂P < ∞`, the discrete Rényi entropy
`renyiEntropyRV (ENNReal.ofReal α) W P` is finite. -/
theorem renyiEntropyRV_lt_top_of_nat_support {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {W : Ω → ℝ} (hW : AEMeasurable W P)
    (hdisc : HasSum (fun w : ℝ ↦ P {ω | W ω = w}) 1)
    (hsupp : ∀ w : ℝ, P {ω | W ω = w} ≠ 0 → ∃ n : ℕ, w = (n : ℝ)) {α k : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hk : (1 - α) / α < k)
    (hmom : (∫⁻ ω, ENNReal.ofReal (W ω ^ k) ∂P) < ∞) :
    renyiEntropyRV (ENNReal.ofReal α) W P < ∞ := by
  have hsub : 0 < 1 - α := sub_pos.mpr hα1
  let p : PMF ℝ := ⟨fun w ↦ P {ω | W ω = w}, hdisc⟩
  have hrv : renyiEntropyRV (ENNReal.ofReal α) W P = pmfRenyiEntropy (ENNReal.ofReal α) p :=
    renyiEntropyRV_of_hasSum _ hdisc
  rw [hrv, pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hα0)
    (ofReal_ne_one_of_ne_one hα0 hα1.ne) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hα0.le]
  let W' : Ω → ℝ := hW.mk W
  have hW'_meas : Measurable W' := hW.measurable_mk
  have hW_ae : W =ᵐ[P] W' := hW.ae_eq_mk
  have hmeas_eq : ∀ w : ℝ, P {ω | W ω = w} = P {ω | W' ω = w} := fun w ↦
    measure_congr (hW_ae.mono fun ω hω ↦ by change W ω = w ↔ W' ω = w; rw [hω])
  have hmom' : (∫⁻ ω, ENNReal.ofReal (W' ω ^ k) ∂P) = ∫⁻ ω, ENNReal.ofReal (W ω ^ k) ∂P :=
    lintegral_congr_ae (hW_ae.mono fun ω hω ↦ by
      change ENNReal.ofReal (W' ω ^ k) = ENNReal.ofReal (W ω ^ k); rw [hω])
  set M : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (W ω ^ k) ∂P
  have hnat_sum : (∑' w : ℝ, (p w) ^ α) = ∑' n : ℕ, (P {ω | W ω = (n : ℝ)}) ^ α :=
    (Nat.cast_injective.tsum_eq (f := fun w : ℝ ↦ (p w) ^ α) fun w hw ↦ by
      have hpw : P {ω | W ω = w} ≠ 0 := fun h0 ↦ hw (by
        change (P {ω | W ω = w}) ^ α = 0; rw [h0, ENNReal.zero_rpow_of_pos hα0])
      obtain ⟨n, rfl⟩ := hsupp w hpw
      exact ⟨n, rfl⟩).symm
  have hpq : (1 / α).HolderConjugate (1 / (1 - α)) := Real.holderConjugate_iff.mpr
    ⟨one_lt_one_div hα0 hα1, by field_simp [hα0.ne', hsub.ne']; ring⟩
  have hq_gt : 1 < k * α / (1 - α) := by
    rw [one_lt_div hsub]
    have := mul_lt_mul_of_pos_right hk hα0
    rwa [div_mul_cancel₀ _ hα0.ne'] at this
  have hzeta : Summable (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) ^ (k * α / (1 - α)))⁻¹)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hq_gt)
  set Z : ℝ := ∑' n : ℕ, ((((n + 1 : ℕ) : ℝ) ^ (k * α / (1 - α)))⁻¹)
  have htail_le : (∑' n : ℕ, (P {ω | W ω = ((n + 1 : ℕ) : ℝ)}) ^ α) ≤
      M ^ α * (ENNReal.ofReal Z) ^ (1 - α) := by
    let u : ℕ → ℝ≥0∞ := fun n ↦
      (ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ k) * P {ω | W ω = ((n + 1 : ℕ) : ℝ)}) ^ α
    let v : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) ^ (k * α))⁻¹)
    have huv : ∀ n : ℕ, (P {ω | W ω = ((n + 1 : ℕ) : ℝ)}) ^ α = u n * v n := fun n ↦ by
      have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      dsimp [u, v]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hn.le k) hα0.le, ← Real.rpow_mul hn.le,
        mul_comm (ENNReal.ofReal _), mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hn _).ne', ENNReal.ofReal_one, mul_one]
    simp_rw [huv]
    have hhold := ENNReal.inner_le_Lp_mul_Lq_tsum u v hpq
    rw [one_div_one_div, one_div_one_div] at hhold
    have hu_le : ∑' n : ℕ, u n ^ (1 / α) ≤ M := by
      have hterm : ∀ n : ℕ, u n ^ (1 / α) =
          ∫⁻ ω in {ω | W' ω = ((n + 1 : ℕ) : ℝ)}, ENNReal.ofReal (W' ω ^ k) ∂P := fun n ↦ by
        dsimp [u]
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne', ENNReal.rpow_one, hmeas_eq,
          ← setLIntegral_const]
        exact setLIntegral_congr_fun (hW'_meas (measurableSet_singleton _)) fun ω hω ↦ by
          rw [show W' ω = ((n + 1 : ℕ) : ℝ) from hω]
      simp_rw [hterm]
      rw [← lintegral_iUnion (s := fun n : ℕ ↦ {ω | W' ω = ((n + 1 : ℕ) : ℝ)})
        (fun n ↦ hW'_meas (measurableSet_singleton _))
        (fun i j hij ↦ Set.disjoint_left.mpr fun ω hi hj ↦ hij (by
          have h1 : W' ω = ((i + 1 : ℕ) : ℝ) := hi
          have h2 : W' ω = ((j + 1 : ℕ) : ℝ) := hj
          exact Nat.add_right_cancel (Nat.cast_injective (h1.symm.trans h2))))]
      exact (setLIntegral_le_lintegral _ _).trans_eq hmom'
    have hv_le : (∑' n : ℕ, v n ^ (1 / (1 - α))) ^ (1 - α) ≤
        (ENNReal.ofReal Z) ^ (1 - α) := by
      refine ENNReal.rpow_le_rpow (le_of_eq ?_) hsub.le
      have hv_pow : (fun n : ℕ ↦ v n ^ (1 / (1 - α))) = fun n : ℕ ↦
          ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) ^ (k * α / (1 - α)))⁻¹) := funext fun n ↦ by
        dsimp [v]; have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hsub.le),
          Real.inv_rpow (by positivity), ← Real.rpow_mul hn.le, mul_one_div]
      rw [hv_pow, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hzeta]
    exact hhold.trans (mul_le_mul (ENNReal.rpow_le_rpow hu_le hα0.le) hv_le zero_le zero_le)
  have hp0_le : (P {ω | W ω = (0 : ℝ)}) ^ α ≤ 1 := by
    have hle1 : P {ω | W ω = (0 : ℝ)} ≤ 1 := p.coe_le_one 0
    simpa using ENNReal.rpow_le_rpow hle1 hα0.le
  have hS_lt : (∑' w : ℝ, (p w) ^ α) < ∞ := by
    rw [hnat_sum, tsum_eq_add_tsum_ite 0, Nat.cast_zero]
    refine (add_le_add hp0_le ((?_ : _ = _).trans_le htail_le)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hα0.le hmom.ne)
          (ENNReal.rpow_lt_top_of_nonneg hsub.le ENNReal.ofReal_ne_top)⟩)
    refine (Nat.succ_injective.tsum_eq fun n hn ↦ ?_).symm.trans (tsum_congr fun m ↦ by simp)
    cases n with
    | zero => simp at hn
    | succ m => exact ⟨m, rfl⟩
  rw [ENNReal.log_pos_real (pmf_tsum_rpow_pos p α).ne' hS_lt.ne, ← EReal.coe_mul,
    EReal.real_coe_toENNReal]
  exact ENNReal.ofReal_lt_top

/-- **Lemma 1, Part 1** (`\label{lem:bounds_on_renyi_entorpy}`, `ArXiv_Revision_v2.tex:159-167`):
direct `ℕ`-valued random variable formulation. If `W : Ω → ℕ`, `0 < α < 1`, `(1 - α) / α < k`,
and `∫⁻ ω, ENNReal.ofReal ((W ω : ℝ) ^ k) ∂P < ∞`, then
`renyiEntropyRV (ENNReal.ofReal α) W P < ∞`. -/
theorem renyiEntropyRV_nat_lt_top_of_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → ℕ} (hW : AEMeasurable W P)
    {α k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hk : (1 - α) / α < k)
    (hmom : (∫⁻ ω, ENNReal.ofReal ((W ω : ℝ) ^ k) ∂P) < ∞) :
    renyiEntropyRV (ENNReal.ofReal α) W P < ∞ := by
  let W' : Ω → ℕ := hW.mk W
  have hW'_meas : Measurable W' := hW.measurable_mk
  have hW_ae : W =ᵐ[P] W' := hW.ae_eq_mk
  have hN_sum : HasSum (fun n : ℕ ↦ P {ω | W ω = n}) 1 := by
    refine (hasSum_fiber_of_countable hW'_meas P).congr_fun fun n ↦
      measure_congr (hW_ae.mono fun ω hω ↦ by change W ω = n ↔ W' ω = n; rw [hω])
  have hcast_sum : HasSum (fun w : ℝ ↦ P {ω | (W ω : ℝ) = w}) 1 := by
    have hcomp : ((fun w : ℝ ↦ P {ω | (W ω : ℝ) = w}) ∘ (Nat.cast : ℕ → ℝ)) =
        fun n : ℕ ↦ P {ω | W ω = n} := by ext n; simp
    refine (Nat.cast_injective.hasSum_iff fun w hw ↦ ?_).mp (hcomp.symm ▸ hN_sum)
    have hempty : {ω | (W ω : ℝ) = w} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hω ↦ hw ⟨W ω, hω⟩
    simp [hempty]
  have hcast_supp : ∀ w : ℝ, P {ω | (W ω : ℝ) = w} ≠ 0 → ∃ n : ℕ, w = (n : ℝ) := fun w hw ↦ by
    obtain ⟨ω, hω⟩ := (Set.nonempty_iff_ne_empty (s := {ω | (W ω : ℝ) = w})).mpr fun he ↦
      hw (by rw [he, measure_empty])
    exact ⟨W ω, hω.symm⟩
  rw [← renyiEntropyRV_comp_of_injective (Nat.cast_injective (R := ℝ))]
  exact renyiEntropyRV_lt_top_of_nat_support P
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable hW)
    hcast_sum hcast_supp hα0 hα1 hk hmom

/-- Purely atomic Borel probability measure specialization of Lemma 1, Part 1: if
`P.diffusePart = 0`, all atoms of `P` lie in `ℕ`, `0 < α < 1`, `(1 - α) / α < k`, and
`∫⁻ x, ENNReal.ofReal (x ^ k) ∂P < ∞`, then `renyiEntropyRV (ENNReal.ofReal α) id P < ∞`. -/
theorem renyiEntropyRV_id_lt_top_of_nat_support (P : Measure ℝ) [IsProbabilityMeasure P]
    (hdiff : P.diffusePart = 0)
    (hsupp : ∀ x : ℝ, P {x} ≠ 0 → ∃ n : ℕ, x = (n : ℝ)) {α k : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hk : (1 - α) / α < k)
    (hmom : (∫⁻ x, ENNReal.ofReal (x ^ k) ∂P) < ∞) :
    renyiEntropyRV (ENNReal.ofReal α) id P < ∞ :=
  renyiEntropyRV_lt_top_of_nat_support P aemeasurable_id
    (by simpa [Set.ofPred_eq_eq_singleton] using
      (diffusePart_eq_zero_iff_hasSum_singleton P).mp hdiff)
    (fun x hx ↦ hsupp x (by simpa [Set.ofPred_eq_eq_singleton] using hx)) hα0 hα1 hk hmom

/-- Sharp finiteness of `renyiEntropyRV (ENNReal.ofReal β) Int.floor P` for any Borel probability
measure `P` on `ℝ`, `0 < β < 1`, and `(1 - β) / β < k` with finite absolute `k`-th moment
`∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂P < ∞`. -/
theorem renyiEntropyRV_floor_lt_top_of_moment (P : Measure ℝ) [IsProbabilityMeasure P]
    {β k : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hk : (1 - β) / β < k)
    (hmom : (∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂P) < ∞) :
    renyiEntropyRV (ENNReal.ofReal β) Int.floor P < ∞ := by
  have hk_pos : 0 < k := (div_pos (sub_pos.mpr hβ1) hβ0).trans hk
  let Nmap : ℝ → ℕ := fun x ↦ ⌊x⌋.natAbs
  have hN_meas : Measurable Nmap :=
    (measurable_of_countable fun z : ℤ ↦ z.natAbs).comp Int.measurable_floor
  have hN_sum : HasSum (fun n : ℕ ↦ P {x | Nmap x = n}) 1 := hasSum_fiber_of_countable hN_meas P
  have hN_mom : (∫⁻ x, ENNReal.ofReal ((Nmap x : ℝ) ^ k) ∂P) < ∞ := by
    have hpt : ∀ x : ℝ, ENNReal.ofReal ((Nmap x : ℝ) ^ k) ≤
        ENNReal.ofReal (2 ^ k) * ENNReal.ofReal (|x| ^ k) + ENNReal.ofReal (2 ^ k) := fun x ↦ by
      have habs_fl : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := abs_le.mpr
        ⟨by linarith [Int.lt_floor_add_one x, neg_abs_le x],
          by linarith [Int.floor_le x, le_abs_self x]⟩
      have hNx_le : (Nmap x : ℝ) ≤ 2 * max |x| 1 := by
        have hcast : (Nmap x : ℝ) = |(⌊x⌋ : ℝ)| := by
          change ((⌊x⌋.natAbs : ℕ) : ℝ) = |(⌊x⌋ : ℝ)|
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [hcast]; rcases le_total |x| 1 with hx1 | hx1
        · rw [max_eq_right hx1]; linarith
        · rw [max_eq_left hx1]; linarith
      have hmax_pow : (max |x| 1) ^ k ≤ |x| ^ k + 1 := by
        rcases le_total |x| 1 with hx1 | hx1
        · rw [max_eq_right hx1, Real.one_rpow]; linarith [Real.rpow_nonneg (abs_nonneg x) k]
        · rw [max_eq_left hx1]; linarith
      have hrpow : (Nmap x : ℝ) ^ k ≤ 2 ^ k * |x| ^ k + 2 ^ k :=
        ((Real.rpow_le_rpow (Nat.cast_nonneg _) hNx_le hk_pos.le).trans_eq
          (Real.mul_rpow (by positivity) (by positivity))).trans
          ((mul_le_mul_of_nonneg_left hmax_pow (Real.rpow_nonneg (by positivity) k)).trans_eq
            (by ring))
      have h2k : 0 ≤ (2 : ℝ) ^ k := Real.rpow_nonneg (by positivity) k
      exact (ENNReal.ofReal_le_ofReal hrpow).trans_eq (by
        rw [ENNReal.ofReal_add (mul_nonneg h2k (Real.rpow_nonneg (abs_nonneg x) k)) h2k,
          ENNReal.ofReal_mul h2k])
    have hm0 : Measurable fun x : ℝ ↦ ENNReal.ofReal (|x| ^ k) := by fun_prop
    refine ((lintegral_mono hpt).trans_eq ?_).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := 2 ^ k)) hmom,
        ENNReal.ofReal_lt_top (r := 2 ^ k)⟩)
    rw [lintegral_add_left (hm0.const_mul _), lintegral_const_mul _ hm0,
      lintegral_const, measure_univ, mul_one]
  have hHN_lt : renyiEntropyRV (ENNReal.ofReal β) Nmap P < ∞ :=
    renyiEntropyRV_nat_lt_top_of_moment P hN_meas.aemeasurable hβ0 hβ1 hk hN_mom
  have hNS_lt : (∑' n : ℕ, (P {x | Nmap x = n}) ^ β) < ∞ := by
    let pN : PMF ℕ := ⟨fun n ↦ P {x | Nmap x = n}, hN_sum⟩
    have hrvN : renyiEntropyRV (ENNReal.ofReal β) Nmap P = pmfRenyiEntropy (ENNReal.ofReal β) pN :=
      renyiEntropyRV_of_hasSum _ hN_sum
    rw [hrvN, pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hβ0)
      (ofReal_ne_one_of_ne_one hβ0 hβ1.ne) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hβ0.le] at hHN_lt
    by_contra htop; rw [not_lt, top_le_iff] at htop
    change ((((1 - β)⁻¹ : ℝ) * ENNReal.log (∑' n : ℕ, (P {x | Nmap x = n}) ^ β)).toENNReal) < ∞
      at hHN_lt
    rw [htop, ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr (sub_pos.mpr hβ1)),
      EReal.toENNReal_top] at hHN_lt
    exact lt_irrefl ∞ hHN_lt
  have hfl_sum : HasSum (fun z : ℤ ↦ P {x : ℝ | ⌊x⌋ = z}) 1 :=
    hasSum_fiber_of_countable Int.measurable_floor P
  have hZS_lt : (∑' z : ℤ, (P {x : ℝ | ⌊x⌋ = z}) ^ β) < ∞ := by
    refine (?_ : (∑' z : ℤ, (P {x : ℝ | ⌊x⌋ = z}) ^ β) ≤
      2 * ∑' m : ℕ, (P {x | Nmap x = m}) ^ β).trans_lt (ENNReal.mul_lt_top (by simp) hNS_lt)
    rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    classical
    rw [← Finset.sum_filter_add_sum_filter_not s (fun z : ℤ ↦ 0 ≤ z), two_mul]
    have hterm : ∀ z : ℤ, (P {x : ℝ | ⌊x⌋ = z}) ^ β ≤ (P {x | Nmap x = z.natAbs}) ^ β :=
      fun z ↦ ENNReal.rpow_le_rpow (measure_mono fun x hx ↦ by
        dsimp only [Set.mem_ofPred_eq, Nmap] at hx ⊢; rw [hx]) hβ0.le
    have hinj1 : Set.InjOn (fun z : ℤ ↦ z.natAbs) (s.filter fun z : ℤ ↦ 0 ≤ z) :=
      fun a ha b hb hab ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb; dsimp only at hab; omega
    have hinj2 : Set.InjOn (fun z : ℤ ↦ z.natAbs) (s.filter fun z : ℤ ↦ ¬0 ≤ z) :=
      fun a ha b hb hab ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb; dsimp only at hab; omega
    have hub : ∀ t : Finset ℤ, Set.InjOn (fun z : ℤ ↦ z.natAbs) t →
        ∑ z ∈ t, (P {x : ℝ | ⌊x⌋ = z}) ^ β ≤ ∑' m : ℕ, (P {x | Nmap x = m}) ^ β :=
      fun t htinj ↦ by
        rw [tsum_eq_iSup_sum]
        exact ((Finset.sum_le_sum fun z _ ↦ hterm z).trans_eq
          (Finset.sum_image (f := fun m : ℕ ↦ (P {x | Nmap x = m}) ^ β) htinj).symm).trans
          (le_iSup (fun u : Finset ℕ ↦ ∑ m ∈ u, (P {x | Nmap x = m}) ^ β) _)
    exact add_le_add (hub _ hinj1) (hub _ hinj2)
  let pZ : PMF ℤ := ⟨fun z ↦ P {x : ℝ | ⌊x⌋ = z}, hfl_sum⟩
  have hrvZ : renyiEntropyRV (ENNReal.ofReal β) Int.floor P =
      pmfRenyiEntropy (ENNReal.ofReal β) pZ := renyiEntropyRV_of_hasSum _ hfl_sum
  rw [hrvZ, pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hβ0)
    (ofReal_ne_one_of_ne_one hβ0 hβ1.ne) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβ0.le,
    ENNReal.log_pos_real (pmf_tsum_rpow_pos pZ β).ne' hZS_lt.ne, ← EReal.coe_mul,
    EReal.real_coe_toENNReal]
  exact ENNReal.ofReal_lt_top

/-- Bertrand series convergence criterion via Cauchy condensation: for `0 < p`,
`∑ n, ((n + 2) * (log (n + 2)) ^ p)⁻¹` converges iff `1 < p`. -/
theorem summable_inv_mul_log_rpow_iff {p : ℝ} (hp : 0 < p) :
    Summable (fun n : ℕ ↦ ((((n + 2 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ p)⁻¹)) ↔ 1 < p := by
  let f : ℕ → ℝ := fun n ↦ if n < 2 then 0 else ((n : ℝ) * (Real.log (n : ℝ)) ^ p)⁻¹
  rw [show (fun n : ℕ ↦ ((((n + 2 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ p)⁻¹)) =
    fun n ↦ f (n + 2) from funext fun n ↦ by simp [f], summable_nat_add_iff 2]
  have hnn : 0 ≤ᶠ[atTop] f := (eventually_ge_atTop 2).mono fun n hn ↦ by
    have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    simp only [f, show ¬ n < 2 by omega, ↓reduceIte]; positivity
  have hmono : ∀ᶠ k in atTop, f (k + 1) ≤ f k := (eventually_ge_atTop 2).mono fun k hk ↦ by
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
    simp only [f, show ¬ k < 2 by omega, show ¬ k + 1 < 2 by omega, ↓reduceIte]
    exact inv_anti₀ (by positivity) (mul_le_mul (by exact_mod_cast Nat.le_succ k)
      (Real.rpow_le_rpow hlogk.le (Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.le_succ k)) hp.le) (by positivity) (by positivity))
  rw [← summable_condensed_iff_of_eventually_nonneg hnn hmono, ← summable_nat_add_iff 1]
  have hcond : (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) * f (2 ^ (k + 1))) =
      fun k : ℕ ↦ ((Real.log 2) ^ p)⁻¹ * (((k + 1 : ℕ) : ℝ) ^ p)⁻¹ := funext fun k ↦ by
    have h2 : ¬ 2 ^ (k + 1) < 2 := by
      have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp only [f, h2, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      Real.mul_rpow (Nat.cast_nonneg (k + 1)) hlog2.le]
    field_simp [(pow_pos (two_pos : (0 : ℝ) < 2) (k + 1)).ne',
      (Real.rpow_pos_of_pos hlog2 p).ne',
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) p).ne']
  rw [hcond,
    summable_mul_left_iff (inv_ne_zero (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) p).ne')]
  exact (summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ p)⁻¹) 1).trans Real.summable_nat_rpow_inv

/-- **Lemma 1, Part 2** (`\label{lem:bounds_on_renyi_entorpy}`, `ArXiv_Revision_v2.tex:159-167`,
Appendix A `ArXiv_Revision_v2.tex:1345-1366`): for every `α ∈ (0, 1)`, there exists a purely
atomic Borel probability measure `P` on `ℝ` supported on non-negative integers `ℕ` with finite
`((1 - α) / α)`-th moment and infinite discrete Rényi entropy
`renyiEntropyRV (ENNReal.ofReal α) id P = ∞`. -/
theorem exists_nat_moment_lt_top_renyiEntropyRV_eq_top {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P.diffusePart = 0 ∧
      (∀ x : ℝ, P {x} ≠ 0 → ∃ n : ℕ, x = (n : ℝ)) ∧
      (∫⁻ x, ENNReal.ofReal (x ^ ((1 - α) / α)) ∂P) < ∞ ∧
      (∫⁻ x, ENNReal.ofReal (|x| ^ ((1 - α) / α)) ∂P) < ∞ ∧
      renyiEntropyRV (ENNReal.ofReal α) id P = ∞ := by
  have hsub : 0 < 1 - α := sub_pos.mpr hα1
  have h1α : 1 < 1 / α := one_lt_one_div hα0 hα1
  have hk_pos : 0 < (1 - α) / α := div_pos hsub hα0
  let u : ℕ → ℝ := fun n ↦
    ((((n + 2 : ℕ) : ℝ) ^ (1 / α) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (1 / α))⁻¹)
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by
    have : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega))
    dsimp [u]; positivity
  have hu_mom : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ ((1 - α) / α) * u n) := by
    refine ((summable_inv_mul_log_rpow_iff (one_div_pos.mpr hα0)).mpr h1α).congr fun n ↦ ?_
    have hn : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
    have hlog : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega))
    dsimp [u]
    rw [show ((n + 2 : ℕ) : ℝ) ^ (1 / α) = ((n + 2 : ℕ) : ℝ) ^ ((1 - α) / α) * ((n + 2 : ℕ) : ℝ)
      by conv_lhs => rw [show 1 / α = (1 - α) / α + 1 by field_simp [hα0.ne']; ring]
         rw [Real.rpow_add hn, Real.rpow_one]]
    field_simp [(Real.rpow_pos_of_pos hn ((1 - α) / α)).ne', hn.ne',
      (Real.rpow_pos_of_pos hlog (1 / α)).ne']
  have hu_sum : Summable u := Summable.of_nonneg_of_le (fun n ↦ (hu_pos n).le) (fun n ↦
    (one_mul (u n)).symm.trans_le (mul_le_mul_of_nonneg_right
      (Real.one_le_rpow (by exact_mod_cast (by omega)) hk_pos.le) (hu_pos n).le)) hu_mom
  let S : ℝ := ∑' n : ℕ, u n
  have hS_pos : 0 < S := (hu_pos 0).trans_le (hu_sum.le_tsum 0 fun k _ ↦ (hu_pos k).le)
  have hp_enn : HasSum (fun n : ℕ ↦ ENNReal.ofReal (u n / S)) 1 := by
    have hp_real : HasSum (fun n : ℕ ↦ u n / S) 1 :=
      div_self hS_pos.ne' ▸ hu_sum.hasSum.div_const S
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.tendsto_ofReal hp_real).congr fun s ↦ by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (hu_pos i).le hS_pos.le]
  let qPMF : PMF ℕ := ⟨fun n ↦ ENNReal.ofReal (u n / S), hp_enn⟩
  let w : ℕ → ℝ := fun n ↦ ((n + 2 : ℕ) : ℝ)
  have hw_inj : Function.Injective w := fun a b hab ↦ by
    have hnat : a + 2 = b + 2 := Nat.cast_injective hab
    omega
  let pPMF : PMF ℝ := qPMF.map w
  let P : Measure ℝ := pPMF.toMeasure
  have hsingle : ∀ x : ℝ, P {x} = pPMF x := fun x ↦
    PMF.toMeasure_apply_singleton pPMF x (measurableSet_singleton x)
  have hP_hasSum : HasSum (fun x : ℝ ↦ P {x}) 1 := pPMF.hasSum_coe_one.congr_fun hsingle
  have hdiff : P.diffusePart = 0 := (diffusePart_eq_zero_iff_hasSum_singleton P).mpr hP_hasSum
  have hnat_supp : ∀ x : ℝ, P {x} ≠ 0 → ∃ n : ℕ, x = (n : ℝ) := fun x hx ↦ by
    rw [hsingle] at hx
    have hmem : x ∈ pPMF.support := (PMF.mem_support_iff pPMF x).mpr hx
    rw [PMF.support_map] at hmem
    obtain ⟨n, _, rfl⟩ := hmem
    exact ⟨n + 2, rfl⟩
  have hP_map : P = qPMF.toMeasure.map w :=
    (PMF.toMeasure_map w qPMF (measurable_of_countable w)).symm
  have hmom_pos : (∫⁻ x, ENNReal.ofReal (x ^ ((1 - α) / α)) ∂P) < ∞ := by
    rw [hP_map, lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ ((1 - α) / α))) (by fun_prop)
      (measurable_of_countable w), lintegral_countable']
    have hterm : (fun n : ℕ ↦ ENNReal.ofReal ((w n) ^ ((1 - α) / α)) * qPMF.toMeasure {n}) =
        fun n : ℕ ↦ ENNReal.ofReal (S⁻¹ * (((n + 2 : ℕ) : ℝ) ^ ((1 - α) / α) * u n)) := by
      ext n; rw [PMF.toMeasure_apply_singleton qPMF n (measurableSet_singleton n)]
      change ENNReal.ofReal (((n + 2 : ℕ) : ℝ) ^ ((1 - α) / α)) * ENNReal.ofReal (u n / S) = _
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le)
      (mul_nonneg (by positivity) (hu_pos n).le)) (hu_mom.mul_left S⁻¹)]
    exact ENNReal.ofReal_lt_top
  have hmom_abs : (∫⁻ x, ENNReal.ofReal (|x| ^ ((1 - α) / α)) ∂P) < ∞ := by
    have hIoi : P (Set.Ioi 0) = 1 := by
      rw [PMF.toMeasure_apply_eq_one_iff pPMF measurableSet_Ioi]
      intro x hx; rw [PMF.support_map] at hx; obtain ⟨n, _, rfl⟩ := hx
      exact Nat.cast_pos.mpr (by omega)
    have hcompl : P {x : ℝ | ¬ (0 : ℝ) < x} = 0 := by
      change P (Set.Ioi (0 : ℝ))ᶜ = 0
      rw [measure_compl measurableSet_Ioi (measure_ne_top P _), measure_univ, hIoi, tsub_self]
    exact (lintegral_congr_ae ((ae_iff.mpr hcompl).mono fun x hx ↦ by
      rw [abs_of_pos hx])).trans_lt hmom_pos
  have hH_top : renyiEntropyRV (ENNReal.ofReal α) id P = ∞ := by
    have hid_sum : HasSum (fun x : ℝ ↦ P {ω | id ω = x}) 1 := by
      simpa [Set.ofPred_eq_eq_singleton] using hP_hasSum
    let pid : PMF ℝ := ⟨fun x ↦ P {ω | id ω = x}, hid_sum⟩
    have hrvid : renyiEntropyRV (ENNReal.ofReal α) id P = pmfRenyiEntropy (ENNReal.ofReal α) pid :=
      renyiEntropyRV_of_hasSum _ hid_sum
    rw [hrvid, pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hα0)
      (ofReal_ne_one_of_ne_one hα0 hα1.ne) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hα0.le]
    have htsum_top : (∑' x : ℝ, (P {ω | id ω = x}) ^ α) = ∞ := by
      by_contra hne_top
      apply (show ¬ Summable (fun n : ℕ ↦ (S ^ α)⁻¹ *
          ((((n + 2 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (1 : ℝ))⁻¹)) by
        rw [summable_mul_left_iff (inv_ne_zero (Real.rpow_pos_of_pos hS_pos α).ne'),
          summable_inv_mul_log_rpow_iff one_pos]; exact not_lt.mpr le_rfl)
      have hq_le : ∀ n : ℕ, ENNReal.ofReal ((S ^ α)⁻¹ *
          ((((n + 2 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (1 : ℝ))⁻¹)) ≤
          (P {ω | id ω = w n}) ^ α := fun n ↦ by
        have hn : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        have hlog : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega))
        have hq_eq : (qPMF n) ^ α = ENNReal.ofReal ((S ^ α)⁻¹ *
            ((((n + 2 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (1 : ℝ))⁻¹)) := by
          change (ENNReal.ofReal (u n / S)) ^ α = _
          rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hu_pos n).le hS_pos.le) hα0.le]
          congr 1; dsimp only [u]
          rw [div_rpow (hu_pos n).le hS_pos.le, Real.inv_rpow (by positivity),
            Real.mul_rpow (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hlog.le _),
            ← Real.rpow_mul hn.le, ← Real.rpow_mul hlog.le, one_div_mul_cancel hα0.ne',
            Real.rpow_one, Real.rpow_one, div_eq_inv_mul]
        rw [← hq_eq]; refine ENNReal.rpow_le_rpow ?_ hα0.le
        change qPMF n ≤ P {w n}; rw [hsingle (w n), PMF.map_apply]
        simpa using le_tsum (fun m ↦ if w n = w m then qPMF m else 0) n
      have hnn_term : ∀ n : ℕ, 0 ≤ (S ^ α)⁻¹ *
          ((((n + 2 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (1 : ℝ))⁻¹) := fun n ↦ by
        have : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega))
        positivity
      refine summable_of_sum_le (c := (∑' x : ℝ, (P {ω | id ω = x}) ^ α).toReal)
        hnn_term fun s ↦ ?_
      rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hnn_term n)]
      refine ENNReal.toReal_mono hne_top ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hnn_term n, tsum_eq_iSup_sum]
      exact ((Finset.sum_le_sum fun n _ ↦ hq_le n).trans_eq
        (Finset.sum_image (f := fun x : ℝ ↦ (P {ω | id ω = x}) ^ α) hw_inj.injOn).symm).trans
        (le_iSup (fun u : Finset ℝ ↦ ∑ x ∈ u, (P {ω | id ω = x}) ^ α) _)
    change ((((1 - α)⁻¹ : ℝ) * ENNReal.log (∑' x : ℝ, (P {ω | id ω = x}) ^ α)).toENNReal) = ∞
    rw [htsum_top, ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr (sub_pos.mpr hα1)),
      EReal.toENNReal_top]
  exact ⟨P, inferInstance, hdiff, hnat_supp, hmom_pos, hmom_abs, hH_top⟩

/-! ### Standard Gaussian Differential Rényi Entropy -/

private lemma gaussianPDFReal_zero_one_eq_isotropicGaussianPDF :
    gaussianPDFReal 0 1 = (isotropicGaussianPDF 1 : ℝ → ℝ) := by
  ext x; rw [gaussianPDFReal_def, isotropicGaussianPDF_apply one_pos, Module.finrank_self,
    Nat.cast_one, Real.norm_eq_abs, sq_abs]
  have hpre : (2 * Real.pi * 1) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by
    rw [NNReal.coe_one, mul_one, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  rw [hpre]; simp

/-- Closed-form differential Rényi entropy of the standard Gaussian density
`gaussianPDFReal 0 1` for order `α > 0` with `α ≠ 1`:
`renyiDiffEntropy α (gaussianPDFReal 0 1) = (2 * (α - 1))⁻¹ * log α + 2⁻¹ * log (2 * π)`. -/
theorem renyiDiffEntropy_stdGaussian {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    renyiDiffEntropy α (gaussianPDFReal 0 1) =
      (2 * (α - 1))⁻¹ * Real.log α + 2⁻¹ * Real.log (2 * Real.pi) := by
  rw [gaussianPDFReal_zero_one_eq_isotropicGaussianPDF,
    renyiDiffEntropy_isotropicGaussianPDF one_pos hα0 hα1,
    Module.finrank_self, Nat.cast_one, mul_one]
  field_simp [sub_ne_zero.mpr hα1, sub_ne_zero.mpr hα1.symm]; ring

/-- Measure-level differential Rényi entropy `diffRenyiEntropyMeasure` of the standard normal
measure `gaussianReal 0 1` for order `α > 0` with `α ≠ 1`. -/
theorem diffRenyiEntropyMeasure_gaussianReal_std {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    diffRenyiEntropyMeasure (ENNReal.ofReal α) (gaussianReal 0 1) =
      (((2 * (α - 1))⁻¹ * Real.log α + 2⁻¹ * Real.log (2 * Real.pi) : ℝ) : EReal) := by
  have hmeas : AEMeasurable (gaussianPDFReal 0 1) volume :=
    gaussianPDFReal_zero_one_eq_isotropicGaussianPDF ▸
      (contDiff_isotropicGaussianPDF 1 (k := ⊤)).continuous.measurable.aemeasurable
  have hint : Integrable (fun x : ℝ ↦ (gaussianPDFReal 0 1 x) ^ α) volume :=
    gaussianPDFReal_zero_one_eq_isotropicGaussianPDF ▸
      integrable_rpow_isotropicGaussianPDF one_pos hα0
  have hpos : 0 < ∫ x : ℝ, (gaussianPDFReal 0 1 x) ^ α := by
    rw [gaussianPDFReal_zero_one_eq_isotropicGaussianPDF,
      integral_rpow_isotropicGaussianPDF one_pos hα0]; positivity
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    diffRenyiEntropyMeasure_withDensity_ofReal _ hmeas,
    extendedDiffRenyiEntropy_ofReal_eq_renyiDiffEntropy hα0 hα1
      (fun x ↦ gaussianPDFReal_nonneg 0 1 x) hint hpos,
    renyiDiffEntropy_stdGaussian hα0 hα1]

/-! ### Uniform Quantizer Rényi Entropy Bounds -/

private def quantizerDivModEquiv {m : ℕ} (hm : 0 < m) : ℤ × Fin m ≃ ℤ where
  toFun p := (m : ℤ) * p.1 + (p.2.1 : ℤ)
  invFun l := (l / (m : ℤ), ⟨(l % (m : ℤ)).toNat, by
    have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
    have hlt := Int.emod_lt_of_pos l hmZ; have hnn := Int.emod_nonneg l hmZ.ne'; omega⟩)
  left_inv := fun ⟨k, j, hj⟩ ↦ by
    have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
    ext
    · dsimp only
      rw [add_comm, mul_comm (m : ℤ) k, Int.add_mul_ediv_right _ _ hmZ.ne',
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg j) (by exact_mod_cast hj), zero_add]
    · have hmod : ((m : ℤ) * k + (j : ℤ)) % (m : ℤ) = (j : ℤ) := by
        rw [add_comm, mul_comm (m : ℤ) k, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (Int.natCast_nonneg j) (by exact_mod_cast hj)]
      dsimp only; omega
  right_inv l := by
    have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
    dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg l hmZ.ne')]
    exact Int.mul_ediv_add_emod l (m : ℤ)

private lemma floor_fiber_eq_biUnion_quantizer {m : ℕ} (hm : 0 < m) (k : ℤ) :
    {x : ℝ | ⌊x⌋ = k} =
      ⋃ j ∈ (Finset.univ : Finset (Fin m)),
        {x : ℝ | ⌊(m : ℝ) * x⌋ = quantizerDivModEquiv hm (k, j)} := by
  ext x; simp only [Set.mem_ofPred_eq, Finset.mem_univ, Set.mem_iUnion, exists_true_left]
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  constructor
  · intro hxk
    have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
    let p := (quantizerDivModEquiv hm).symm ⌊(m : ℝ) * x⌋
    have hp : quantizerDivModEquiv hm p = ⌊(m : ℝ) * x⌋ :=
      (quantizerDivModEquiv hm).apply_symm_apply _
    have hx1 : (k : ℝ) ≤ x := hxk ▸ Int.floor_le x
    have hx2 : x < (k : ℝ) + 1 := hxk ▸ Int.lt_floor_add_one x
    have hlo : (m : ℤ) * k ≤ ⌊(m : ℝ) * x⌋ :=
      Int.le_floor.mpr (by push_cast; exact mul_le_mul_of_nonneg_left hx1 hmR.le)
    have hhi : ⌊(m : ℝ) * x⌋ < (m : ℤ) * (k + 1) := by
      by_contra hge; push Not at hge
      have hgeR : ((m : ℤ) * (k + 1) : ℝ) ≤ (⌊(m : ℝ) * x⌋ : ℝ) := by exact_mod_cast hge
      linarith [Int.floor_le ((m : ℝ) * x), mul_lt_mul_of_pos_left hx2 hmR,
        show ((m : ℤ) * (k + 1) : ℝ) = (m : ℝ) * ((k : ℝ) + 1) by push_cast; ring]
    have hp1 : p.1 = k := by
      dsimp only [p, quantizerDivModEquiv, Equiv.coe_fn_symm_mk]; set z := ⌊(m : ℝ) * x⌋
      nlinarith [Int.mul_ediv_add_emod z (m : ℤ), Int.emod_nonneg z hmZ.ne',
        Int.emod_lt_of_pos z hmZ]
    exact ⟨p.2, by rw [← hp1]; exact hp.symm⟩
  · rintro ⟨j, hj⟩
    have hfl := floor_uniformQuantizer hm x; rw [uniformQuantizer_def, hj] at hfl
    have hval : ((quantizerDivModEquiv hm (k, j) : ℤ) : ℝ) / (m : ℝ) =
        (k : ℝ) + (j.1 : ℝ) / (m : ℝ) := by
      dsimp only [quantizerDivModEquiv, Equiv.coe_fn_mk]; push_cast; field_simp [hmR.ne']
    rw [hval] at hfl
    exact hfl.symm.trans (Int.floor_eq_iff.mpr ⟨le_add_of_nonneg_right (by positivity), by
      rw [add_lt_add_iff_left, div_lt_one hmR]; exact_mod_cast j.2⟩)

private lemma measure_floor_eq_sum_quantizer {m : ℕ} (hm : 0 < m) (P : Measure ℝ) (k : ℤ) :
    P {x : ℝ | ⌊x⌋ = k} =
      ∑ j : Fin m, P {x : ℝ | ⌊(m : ℝ) * x⌋ = quantizerDivModEquiv hm (k, j)} := by
  rw [floor_fiber_eq_biUnion_quantizer hm k, measure_biUnion_finset]
  · exact fun i _ j _ hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦
      hij (Prod.mk.inj ((quantizerDivModEquiv hm).injective (hxi.symm.trans hxj))).2
  · exact fun _ _ ↦ (Int.measurable_floor.comp (measurable_const.mul measurable_id))
      (measurableSet_singleton _)

private lemma ennreal_rpow_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) : (∑ i ∈ s, f i) ^ α ≤ ∑ i ∈ s, f i ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hα0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hα0.le hα1).trans (add_le_add_right ih _)

private lemma ennreal_finset_sum_rpow_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {α : ℝ}
    (hα1 : 1 ≤ α) : ∑ i ∈ s, f i ^ α ≤ (∑ i ∈ s, f i) ^ α := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  by_cases htop : ∃ i ∈ s, f i = ∞
  · obtain ⟨i, hi, hfi⟩ := htop
    have hsum_top : ∑ j ∈ s, f j = ∞ :=
      top_unique (hfi ▸ Finset.single_le_sum (f := f) (fun _ _ ↦ zero_le) hi)
    rw [hsum_top, ENNReal.top_rpow_of_pos hα0]
    exact le_top
  · push Not at htop
    by_cases h0 : ∑ j ∈ s, f j = 0
    · rw [Finset.sum_eq_zero_iff] at h0
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [h0 i hi, ENNReal.zero_rpow_of_pos hα0],
        Finset.sum_eq_zero h0, ENNReal.zero_rpow_of_pos hα0]
    · let S := ∑ j ∈ s, f j
      have hS_ne_top : S ≠ ∞ := (ENNReal.sum_lt_top.mpr fun i hi ↦ (htop i hi).lt_top).ne
      refine ((Finset.sum_le_sum (g := fun i ↦ f i * S ^ (α - 1)) fun i hi ↦ ?_).trans_eq
        (Finset.sum_mul _ _ _).symm).trans_eq ?_
      · by_cases hfi0 : f i = 0
        · simp [hfi0, ENNReal.zero_rpow_of_pos hα0]
        · conv_lhs => rw [show α = 1 + (α - 1) by ring]
          rw [ENNReal.rpow_add 1 (α - 1) hfi0 (htop i hi), ENNReal.rpow_one]
          exact mul_le_mul_of_nonneg_left
            (ENNReal.rpow_le_rpow (Finset.single_le_sum (fun _ _ ↦ zero_le) hi)
              (sub_nonneg.mpr hα1)) zero_le
      · change S * S ^ (α - 1) = S ^ α
        nth_rw 1 [← ENNReal.rpow_one S]
        rw [← ENNReal.rpow_add 1 (α - 1) h0 hS_ne_top]; dsimp only [S]; ring_nf

private lemma tsum_quantizerDivModEquiv {m : ℕ} (hm : 0 < m) (f : ℤ → ℝ≥0∞) :
    (∑' l : ℤ, f l) = ∑' k : ℤ, ∑ j : Fin m, f (quantizerDivModEquiv hm (k, j)) := by
  rw [← (quantizerDivModEquiv hm).tsum_eq f]
  exact (tsum_prod (f := fun k j ↦ f (quantizerDivModEquiv hm (k, j)))).trans
    (by simp_rw [tsum_fintype])

private lemma ennreal_finset_sum_rpow_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∑ i ∈ s, f i ^ α ≤ (s.card : ℝ≥0∞) ^ (1 - α) * (∑ i ∈ s, f i) ^ α := by
  have hpq : (1 / α).HolderConjugate (1 / (1 - α)) := Real.holderConjugate_iff.mpr
    ⟨one_lt_one_div hα0 hα1, by field_simp [hα0.ne', (sub_pos.mpr hα1).ne']; ring⟩
  have h1 : ∀ i, (f i ^ α) ^ (1 / α) = f i := fun i ↦ by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne', ENNReal.rpow_one]
  refine ((by simp : ∑ i ∈ s, f i ^ α = ∑ i ∈ s, f i ^ α * 1).trans_le
    (ENNReal.inner_le_Lp_mul_Lq s _ _ hpq)).trans_eq ?_
  simp_rw [h1, one_div_one_div, ENNReal.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one,
    mul_comm]

private lemma pmf_neg_mul_log_nonneg {α : Type*} (p : PMF α) (a : α) :
    0 ≤ -(p a).toReal * Real.log (p a).toReal := by
  nlinarith [ENNReal.toReal_nonneg (a := p a),
    Real.log_nonpos (ENNReal.toReal_nonneg (a := p a))
      (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a))]

private lemma pmf_one_le_tsum_rpow {ι : Type*} (p : PMF ι) {α : ℝ} (hα : α ≤ 1) :
    1 ≤ ∑' i : ι, (p i) ^ α :=
  p.tsum_coe ▸ tsum_le_tsum fun i ↦ by
    simpa using ENNReal.rpow_le_rpow_of_exponent_ge (p.coe_le_one i) hα

private lemma pmf_tsum_rpow_le_one {ι : Type*} (p : PMF ι) {α : ℝ} (hα : 1 ≤ α) :
    (∑' i : ι, (p i) ^ α) ≤ 1 :=
  p.tsum_coe ▸ tsum_le_tsum fun i ↦ by
    simpa using ENNReal.rpow_le_rpow_of_exponent_ge (p.coe_le_one i) hα

private lemma floor_and_quantizer_pmf_eq {m : ℕ} (hm : 0 < m) (α : ℝ) (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ p q : PMF ℤ,
      renyiEntropyRV (ENNReal.ofReal α) Int.floor P = pmfRenyiEntropy (ENNReal.ofReal α) p ∧
      renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P =
        pmfRenyiEntropy (ENNReal.ofReal α) q ∧
      ∀ k : ℤ, p k = ∑ j : Fin m, q (quantizerDivModEquiv hm (k, j)) := by
  have hp : HasSum (fun k : ℤ ↦ P {x : ℝ | ⌊x⌋ = k}) 1 :=
    hasSum_fiber_of_countable Int.measurable_floor P
  have hq : HasSum (fun l : ℤ ↦ P {x : ℝ | ⌊(m : ℝ) * x⌋ = l}) 1 :=
    hasSum_fiber_of_countable (Int.measurable_floor.comp (measurable_const.mul measurable_id)) P
  refine ⟨⟨_, hp⟩, ⟨_, hq⟩, renyiEntropyRV_of_hasSum _ hp, ?_, measure_floor_eq_sum_quantizer hm P⟩
  rw [renyiEntropyRV_uniformQuantizer_eq hm]
  exact renyiEntropyRV_of_hasSum _ hq

/-- Lower uniform-quantizer Rényi entropy bound
`renyiEntropyRV (ENNReal.ofReal α) Int.floor P ≤
renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P` for every `m > 0` and `α > 0`. -/
theorem renyiEntropyRV_floor_le_uniformQuantizer {m : ℕ} (hm : 0 < m) {α : ℝ} (hα : 0 < α)
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    renyiEntropyRV (ENNReal.ofReal α) Int.floor P ≤
      renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P := by
  obtain ⟨p, q, hrv_p, hrv_q, hp_eq⟩ := floor_and_quantizer_pmf_eq hm α P
  rw [hrv_p, hrv_q]
  rcases lt_trichotomy α 1 with hα_lt | rfl | hα_gt
  · rw [pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hα)
        (ofReal_ne_one_of_ne_one hα hα_lt.ne) ENNReal.ofReal_ne_top,
      pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hα)
        (ofReal_ne_one_of_ne_one hα hα_lt.ne) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hα.le]
    have htsum_le : (∑' k : ℤ, (p k) ^ α) ≤ ∑' l : ℤ, (q l) ^ α := by
      rw [tsum_quantizerDivModEquiv hm (fun l ↦ (q l) ^ α)]
      exact tsum_le_tsum fun k ↦ hp_eq k ▸ ennreal_rpow_finset_sum_le Finset.univ _ hα hα_lt.le
    exact EReal.toENNReal_le_toENNReal (mul_le_mul_of_nonneg_left (ENNReal.log_monotone htsum_le)
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_nonneg.mpr hα_lt.le))))
  · rw [ENNReal.ofReal_one, pmfRenyiEntropy_one, pmfRenyiEntropy_one, pmfShannonEntropy_def,
      pmfShannonEntropy_def, tsum_quantizerDivModEquiv hm
        (fun l ↦ ENNReal.ofReal (-(q l).toReal * Real.log (q l).toReal))]
    refine tsum_le_tsum fun k ↦ ?_
    have hp_real : (p k).toReal = ∑ j : Fin m, (q (quantizerDivModEquiv hm (k, j))).toReal := by
      rw [hp_eq k, ENNReal.toReal_sum fun j _ ↦ q.apply_ne_top _]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ pmf_neg_mul_log_nonneg q _]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_eq : -(p k).toReal * Real.log (p k).toReal =
        ∑ j : Fin m, -(q (quantizerDivModEquiv hm (k, j))).toReal * Real.log (p k).toReal := by
      nth_rw 1 [hp_real]; rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    rw [hsum_eq]; refine Finset.sum_le_sum fun j _ ↦ ?_
    let qj := (q (quantizerDivModEquiv hm (k, j))).toReal
    have hqj_nn : 0 ≤ qj := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hqj_nn with hqj0 | hqj_pos
    · change -qj * Real.log (p k).toReal ≤ -qj * Real.log qj; simp [← hqj0]
    · have hqj_le : qj ≤ (p k).toReal := hp_real ▸ Finset.single_le_sum
        (f := fun i : Fin m ↦ (q (quantizerDivModEquiv hm (k, i))).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j)
      nlinarith [Real.log_le_log hqj_pos hqj_le]
  · rw [pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hα)
        (ofReal_ne_one_of_ne_one hα hα_gt.ne') ENNReal.ofReal_ne_top,
      pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hα)
        (ofReal_ne_one_of_ne_one hα hα_gt.ne') ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hα.le]
    have htsum_ge : (∑' l : ℤ, (q l) ^ α) ≤ ∑' k : ℤ, (p k) ^ α := by
      rw [tsum_quantizerDivModEquiv hm (fun l ↦ (q l) ^ α)]
      exact tsum_le_tsum fun k ↦ hp_eq k ▸ ennreal_finset_sum_rpow_le Finset.univ _ hα_gt.le
    have hSp_pos := pmf_tsum_rpow_pos p α
    have hSq_pos := pmf_tsum_rpow_pos q α
    have hSp_ne_top : (∑' k : ℤ, (p k) ^ α) ≠ ∞ :=
      ((pmf_tsum_rpow_le_one p hα_gt.le).trans_lt ENNReal.one_lt_top).ne
    have hSq_ne_top : (∑' l : ℤ, (q l) ^ α) ≠ ∞ := (htsum_ge.trans_lt hSp_ne_top.lt_top).ne
    rw [ENNReal.log_pos_real hSp_pos.ne' hSp_ne_top, ENNReal.log_pos_real hSq_pos.ne' hSq_ne_top,
      ← EReal.coe_mul, ← EReal.coe_mul, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonpos_left
      (Real.log_le_log (ENNReal.toReal_pos hSq_pos.ne' hSq_ne_top)
        (ENNReal.toReal_mono hSp_ne_top htsum_ge))
      (inv_nonpos.mpr (sub_nonpos.mpr hα_gt.le)))

/-- Upper uniform-quantizer Rényi entropy bound
`renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P ≤
renyiEntropyRV (ENNReal.ofReal α) Int.floor P + ENNReal.ofReal (Real.log m)` for every `m > 0`
and `α > 0`. -/
theorem renyiEntropyRV_uniformQuantizer_le_floor_add_log {m : ℕ} (hm : 0 < m) {α : ℝ}
    (hα : 0 < α) (P : Measure ℝ) [IsProbabilityMeasure P] :
    renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P ≤
      renyiEntropyRV (ENNReal.ofReal α) Int.floor P + ENNReal.ofReal (Real.log m) := by
  obtain ⟨p, q, hrv_p, hrv_q, hp_eq⟩ := floor_and_quantizer_pmf_eq hm α P
  rw [hrv_p, hrv_q]
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  rcases lt_trichotomy α 1 with hα_lt | rfl | hα_gt
  · rw [pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hα)
        (ofReal_ne_one_of_ne_one hα hα_lt.ne) ENNReal.ofReal_ne_top,
      pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hα)
        (ofReal_ne_one_of_ne_one hα hα_lt.ne) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hα.le]
    have htsum_le : (∑' l : ℤ, (q l) ^ α) ≤ (m : ℝ≥0∞) ^ (1 - α) * ∑' k : ℤ, (p k) ^ α := by
      rw [tsum_quantizerDivModEquiv hm (fun l ↦ (q l) ^ α), ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun k ↦ hp_eq k ▸ (by
        simpa using ennreal_finset_sum_rpow_le_card_mul Finset.univ
          (fun j : Fin m ↦ q (quantizerDivModEquiv hm (k, j))) hα hα_lt)
    by_cases hSp_top : (∑' k : ℤ, (p k) ^ α) = ∞
    · rw [hSp_top, ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr (sub_pos.mpr hα_lt)),
        EReal.toENNReal_top, top_add]; exact le_top
    · have hSp_pos := pmf_tsum_rpow_pos p α
      have hSq_pos := pmf_tsum_rpow_pos q α
      have hm_pow_lt : (m : ℝ≥0∞) ^ (1 - α) < ∞ :=
        ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hα_lt.le) (ENNReal.natCast_ne_top m)
      have hSq_lt : (∑' l : ℤ, (q l) ^ α) < ∞ :=
        htsum_le.trans_lt (ENNReal.mul_lt_top hm_pow_lt (lt_top_iff_ne_top.mpr hSp_top))
      rw [ENNReal.log_pos_real hSq_pos.ne' hSq_lt.ne, ENNReal.log_pos_real hSp_pos.ne' hSp_top,
        ← EReal.coe_mul, ← EReal.coe_mul, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
        ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hα_lt.le))
          (Real.log_nonneg (by
            simpa using ENNReal.toReal_mono hSp_top (pmf_one_le_tsum_rpow p hα_lt.le)))) hlogm_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have htoReal_le : (∑' l : ℤ, (q l) ^ α).toReal ≤
          (m : ℝ) ^ (1 - α) * (∑' k : ℤ, (p k) ^ α).toReal := by
        have h := ENNReal.toReal_mono
          (ENNReal.mul_lt_top hm_pow_lt (lt_top_iff_ne_top.mpr hSp_top)).ne htsum_le
        rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast] at h
      have hlog_le : Real.log (∑' l : ℤ, (q l) ^ α).toReal ≤
          (1 - α) * Real.log (m : ℝ) + Real.log (∑' k : ℤ, (p k) ^ α).toReal :=
        (Real.log_le_log (ENNReal.toReal_pos hSq_pos.ne' hSq_lt.ne) htoReal_le).trans_eq (by
          rw [Real.log_mul (Real.rpow_pos_of_pos hmR _).ne'
            (ENNReal.toReal_pos hSp_pos.ne' hSp_top).ne', Real.log_rpow hmR])
      exact (mul_le_mul_of_nonneg_left hlog_le
        (inv_nonneg.mpr (sub_nonneg.mpr hα_lt.le))).trans_eq (by
          field_simp [(sub_pos.mpr hα_lt).ne']; ring)
  · rw [ENNReal.ofReal_one, pmfRenyiEntropy_one, pmfRenyiEntropy_one, pmfShannonEntropy_def,
      pmfShannonEntropy_def, tsum_quantizerDivModEquiv hm
        (fun l ↦ ENNReal.ofReal (-(q l).toReal * Real.log (q l).toReal))]
    refine ((tsum_le_tsum fun k ↦ ?_ : _ ≤ ∑' k : ℤ,
      (ENNReal.ofReal (-(p k).toReal * Real.log (p k).toReal) +
        p k * ENNReal.ofReal (Real.log (m : ℝ))))).trans_eq
      (by rw [tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul])
    have hp_real : (p k).toReal = ∑ j : Fin m, (q (quantizerDivModEquiv hm (k, j))).toReal := by
      rw [hp_eq k, ENNReal.toReal_sum fun j _ ↦ q.apply_ne_top _]
    have hpk_mul : p k * ENNReal.ofReal (Real.log (m : ℝ)) =
        ENNReal.ofReal ((p k).toReal * Real.log (m : ℝ)) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top k)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ pmf_neg_mul_log_nonneg q _, hpk_mul,
      ← ENNReal.ofReal_add (pmf_neg_mul_log_nonneg p k) (mul_nonneg ENNReal.toReal_nonneg hlogm_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p k).toReal) with hpk0 | hpk_pos
    · have hqj0 : ∀ j : Fin m, (q (quantizerDivModEquiv hm (k, j))).toReal = 0 := fun j ↦
        le_antisymm ((Finset.single_le_sum
          (f := fun i : Fin m ↦ (q (quantizerDivModEquiv hm (k, i))).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans (hp_real ▸ hpk0.symm).le)
          ENNReal.toReal_nonneg
      simp [← hpk0, hqj0]
    · have hdiff_le : ∀ j : Fin m,
          -(q (quantizerDivModEquiv hm (k, j))).toReal *
              Real.log (q (quantizerDivModEquiv hm (k, j))).toReal +
            (q (quantizerDivModEquiv hm (k, j))).toReal * Real.log ((p k).toReal / (m : ℝ)) ≤
            (p k).toReal / (m : ℝ) - (q (quantizerDivModEquiv hm (k, j))).toReal := fun j ↦ by
        set qj := (q (quantizerDivModEquiv hm (k, j))).toReal
        have hqj_nn : 0 ≤ qj := ENNReal.toReal_nonneg
        rcases eq_or_lt_of_le hqj_nn with hqj0 | hqj_pos
        · rw [← hqj0]; simp [div_nonneg hpk_pos.le hmR.le]
        · have hmul := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos (div_pos hpk_pos hmR) hqj_pos)) hqj_pos.le
          have hrhs : qj * ((p k).toReal / (m : ℝ) / qj - 1) = (p k).toReal / (m : ℝ) - qj := by
            rw [mul_sub, mul_div_cancel₀ _ hqj_pos.ne', mul_one]
          rw [Real.log_div (div_pos hpk_pos hmR).ne' hqj_pos.ne', mul_sub, hrhs] at hmul
          linarith
      have hsum_diff := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hdiff_le j
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hp_real, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hmR.ne', ← hp_real, sub_self, Real.log_div hpk_pos.ne' hmR.ne']
        at hsum_diff
      linarith
  · rw [pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hα)
        (ofReal_ne_one_of_ne_one hα hα_gt.ne') ENNReal.ofReal_ne_top,
      pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hα)
        (ofReal_ne_one_of_ne_one hα hα_gt.ne') ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hα.le]
    have htsum_le : (∑' k : ℤ, (p k) ^ α) ≤ (m : ℝ≥0∞) ^ (α - 1) * ∑' l : ℤ, (q l) ^ α := by
      rw [tsum_quantizerDivModEquiv hm (fun l ↦ (q l) ^ α), ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun k ↦ hp_eq k ▸ (by
        simpa using ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
          (f := fun j : Fin m ↦ q (quantizerDivModEquiv hm (k, j))) hα_gt.le)
    have hSp_pos := pmf_tsum_rpow_pos p α
    have hSq_pos := pmf_tsum_rpow_pos q α
    have hSp_le1 := pmf_tsum_rpow_le_one p hα_gt.le
    have hSq_le1 := pmf_tsum_rpow_le_one q hα_gt.le
    have hSp_ne_top : (∑' k : ℤ, (p k) ^ α) ≠ ∞ := (hSp_le1.trans_lt ENNReal.one_lt_top).ne
    have hSq_ne_top : (∑' l : ℤ, (q l) ^ α) ≠ ∞ := (hSq_le1.trans_lt ENNReal.one_lt_top).ne
    have hm_pow_lt : (m : ℝ≥0∞) ^ (α - 1) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hα_gt.le) (ENNReal.natCast_ne_top m)
    rw [ENNReal.log_pos_real hSq_pos.ne' hSq_ne_top, ENNReal.log_pos_real hSp_pos.ne' hSp_ne_top,
      ← EReal.coe_mul, ← EReal.coe_mul, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
      ← ENNReal.ofReal_add (mul_nonneg_of_nonpos_of_nonpos
        (inv_nonpos.mpr (sub_nonpos.mpr hα_gt.le))
        (Real.log_nonpos ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top hSp_le1)))
        hlogm_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have htoReal_le : (∑' k : ℤ, (p k) ^ α).toReal ≤
        (m : ℝ) ^ (α - 1) * (∑' l : ℤ, (q l) ^ α).toReal := by
      have h := ENNReal.toReal_mono
        (ENNReal.mul_lt_top hm_pow_lt (lt_top_iff_ne_top.mpr hSq_ne_top)).ne htsum_le
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast] at h
    have hlog_le : Real.log (∑' k : ℤ, (p k) ^ α).toReal ≤
        (α - 1) * Real.log (m : ℝ) + Real.log (∑' l : ℤ, (q l) ^ α).toReal :=
      (Real.log_le_log (ENNReal.toReal_pos hSp_pos.ne' hSp_ne_top) htoReal_le).trans_eq (by
        rw [Real.log_mul (Real.rpow_pos_of_pos hmR _).ne'
          (ENNReal.toReal_pos hSq_pos.ne' hSq_ne_top).ne', Real.log_rpow hmR])
    calc (1 - α)⁻¹ * Real.log (∑' l : ℤ, (q l) ^ α).toReal
        = (1 - α)⁻¹ * ((α - 1) * Real.log (m : ℝ) + Real.log (∑' l : ℤ, (q l) ^ α).toReal) +
            Real.log (m : ℝ) := by field_simp [sub_ne_zero.mpr hα_gt.ne]; ring
      _ ≤ (1 - α)⁻¹ * Real.log (∑' k : ℤ, (p k) ^ α).toReal + Real.log (m : ℝ) :=
          add_le_add_left (mul_le_mul_of_nonpos_left hlog_le
            (inv_nonpos.mpr (sub_nonpos.mpr hα_gt.le))) _

end

end Papers.arxiv_2604_10922
