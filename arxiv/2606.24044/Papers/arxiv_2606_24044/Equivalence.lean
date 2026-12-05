module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovick Bouthat, Pierre-Olivier Parisé,
   "Weighted Hardy Inequalities for Nested Averages", arXiv:2606.24044 (v1),
   https://arxiv.org/abs/2606.24044. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24044.Section1

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Count

/-!
# Measure-Space to Discrete Equivalence and Discrete Muckenhoupt–Bradley Criterion

Equivalence under standard Lean axioms between measure-theoretic weighted nested-average Hardy
inequalities and discrete weighted Hardy inequalities across `1 ≤ p ≤ q ≤ ∞`, endpoint essential
supremum formulas at `p = ∞` and `q = ∞`, optimal-constant identity between the measure-space and
discrete problems, and the discrete two-weight Muckenhoupt–Bradley characterization with sharp
`p = 1` simplification.

## Main declarations

- `Papers.«arxiv-2606.24044».eHardyDiscreteLHS`,
  `Papers.«arxiv-2606.24044».weightBradleyConst`,
  `Papers.«arxiv-2606.24044».weightBradleyConst_eq_tsum`: discrete nested-average seminorm and
  Muckenhoupt–Bradley testing constant `β`.
- `Papers.«arxiv-2606.24044».integrableOn_mul_of_eHardyMeasureRHS_lt_top`: Bochner integrability
  guard for `m * f` on `nestedUnion X_set n` when `eHardyMeasureRHS μ X_set b p f < ∞`.
- `Papers.«arxiv-2606.24044».eHardyMeasureLHS_le_of_discrete`,
  `Papers.«arxiv-2606.24044».prop_equiv_of_rho`,
  `Papers.«arxiv-2606.24044».prop_equiv`,
  `Papers.«arxiv-2606.24044».eHardyMeasure_forall_measurable_iff_aeStronglyMeasurable`:
  measure-to-discrete equivalence across `1 ≤ p ≤ q ≤ ∞`.
- `Papers.«arxiv-2606.24044».measureOptConst`,
  `Papers.«arxiv-2606.24044».discreteNestedOptConst`,
  `Papers.«arxiv-2606.24044».measureOptConst_eq_discreteNestedOptConst`,
  `Papers.«arxiv-2606.24044».rem_explain`: equality of optimal constants and `∞`-endpoint formulas.
- `Papers.«arxiv-2606.24044».discreteTwoWeightOptConst`,
  `Papers.«arxiv-2606.24044».prop_old`,
  `Papers.«arxiv-2606.24044».prop_old_optConst_bounds`,
  `Papers.«arxiv-2606.24044».rem_beta_one`: discrete Muckenhoupt–Bradley criterion, optimal
  constant bounds `β ≤ C_opt ≤ p^{1/q} (p')^{1/p'} β`, and `p = 1` identity `C_opt = β = β'`.

## Source correspondence

- `arXiv:2606.24044v1`:
  Section 2 (Proposition 1, Remark 1, Proposition 2, and Remark 2).
-/

public section

namespace Papers.arxiv_2606_24044

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Discrete Nested-Average Seminorms and Muckenhoupt–Bradley Constant -/

/-- Discrete weighted nested-average `ℓ^q(b)` seminorm
`(∑_n b_n |M_n^{-1} ∑_{k ≤ n} w_k a_k|^q)^{1/q}`, interpreted via the supremum over `{n | b_n > 0}`
when `q = ∞`. -/
noncomputable def eHardyDiscreteLHS (b M w : ℕ → ℝ≥0∞) (q : ℝ≥0∞) (a : ℕ → ℂ) : ℝ≥0∞ :=
  weightedSeqELpNorm b
    (fun n ↦ (M n)⁻¹ * ‖∑ k ∈ Finset.Iic n, ((w k).toReal : ℂ) * a k‖ₑ) q

/-- Definitional expansion of `eHardyDiscreteLHS`. -/
theorem eHardyDiscreteLHS_def (b M w : ℕ → ℝ≥0∞) (q : ℝ≥0∞) (a : ℕ → ℂ) :
    eHardyDiscreteLHS b M w q a =
      weightedSeqELpNorm b
        (fun n ↦ (M n)⁻¹ * ‖∑ k ∈ Finset.Iic n, ((w k).toReal : ℂ) * a k‖ₑ) q := by rfl

/-- Muckenhoupt–Bradley testing constant `β` associated with a measurable family `(X_n)`, weights
`(b_n), (M_n)`, exponents `(p, q)`, and multiplier `m`. -/
noncomputable def weightBradleyConst {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) (b M : ℕ → ℝ≥0∞) (p q : ℝ≥0∞) (m : X → 𝕜) : ℝ≥0∞ :=
  discreteBradleyConst p q (fun n ↦ weightScale b q n * (M n)⁻¹)
    (fun n ↦ weightScale b p n * (weightSeq μ X_set m p n)⁻¹)

/-- Definitional expansion of `weightBradleyConst`. -/
theorem weightBradleyConst_def {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) (b M : ℕ → ℝ≥0∞) (p q : ℝ≥0∞) (m : X → 𝕜) :
    weightBradleyConst μ X_set b M p q m =
      discreteBradleyConst p q (fun n ↦ weightScale b q n * (M n)⁻¹)
        (fun n ↦ weightScale b p n * (weightSeq μ X_set m p n)⁻¹) := by rfl

/-- Series expansion of `weightBradleyConst` in the interior exponent range `1 < p ≤ q < ∞` for
positive finite weights `b_n`:
`β = sup_N (∑_{n ≥ N} b_n / M_n^q)^{1/q} (∑_{k ≤ N} w_k^{p'} / b_k^{p'/p})^{1/p'}`. -/
theorem weightBradleyConst_eq_tsum {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) {b M : ℕ → ℝ≥0∞}
    (hb : ∀ n, 0 < b n ∧ b n < ∞) {p q : ℝ≥0∞} (hp1 : 1 < p) (hpq : p ≤ q)
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (m : X → 𝕜) :
    weightBradleyConst μ X_set b M p q m =
      ⨆ N : ℕ,
        (∑' n : ℕ, if N ≤ n then b n / M n ^ q.toReal else 0) ^ (1 / q.toReal) *
        (∑ k ∈ Finset.Iic N, weightSeq μ X_set m p k ^ (ENNReal.conjExponent p).toReal /
          b k ^ ((ENNReal.conjExponent p).toReal / p.toReal)) ^
            (1 / (ENNReal.conjExponent p).toReal) := by
  classical
  set p' := ENNReal.conjExponent p
  have hc : p.HolderConjugate p' := .conjExponent hp1.le
  have hp't : p' ≠ ∞ := fun h ↦
    hp1.ne' (inv_involutive.injective (by simpa [p', h] using hc.inv_add_inv_eq_one))
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans hpr
  have hcr : p.toReal.HolderConjugate p'.toReal := hc.toReal hpr
  have hp'0 : 0 < p'.toReal := hcr.symm.pos
  have hq0 : 0 < q.toReal :=
    zero_lt_one.trans (by simpa using ENNReal.toReal_strict_mono hq_top (hp1.trans_le hpq))
  rw [weightBradleyConst_def, discreteBradleyConst_def]
  refine iSup_congr fun N ↦ ?_
  congr 1
  · rw [seqELpNorm_indicator_eq_tsum _ _ hq_top]
    congr 1
    refine tsum_congr fun n ↦ ?_
    by_cases hn : N ≤ n
    · simp only [mem_Ici, hn, indicator_of_mem, ↓reduceIte, weightScale_def, hq_top]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ENNReal.inv_rpow, div_eq_mul_inv]
    · simp [hn]
  · rw [seqELpNorm_indicator_eq_tsum _ _ hp't,
      tsum_eq_sum (s := Finset.Iic N) fun k hk ↦ indicator_of_notMem (by simpa using hk) _]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ∈ Iic N := mem_Iic.mpr (Finset.mem_Iic.mp hk)
    rw [indicator_of_mem hkN]
    simp only [weightScale_def, hp_top, ↓reduceIte]
    rw [ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos (hb k).1 (hb k).2.ne).ne')
        (Or.inl (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le (hb k).2.ne).ne),
      inv_inv, ENNReal.mul_rpow_of_nonneg _ _ hp'0.le, ENNReal.inv_rpow, ← ENNReal.rpow_mul,
      one_div_mul_eq_div, mul_comm, ← div_eq_mul_inv]

/-! ### Measure-Space to Discrete Equivalence (Proposition 1, Remark 1) -/

private lemma lintegral_enorm_mul_le {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) {S : Set X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {m f : X → 𝕜} (hm : AEStronglyMeasurable m (μ.restrict S))
    (hf : AEStronglyMeasurable f (μ.restrict S)) :
    ∫⁻ x in S, ‖m x * f x‖ₑ ∂μ ≤
      eLpNorm m (ENNReal.conjExponent p) (μ.restrict S) * eLpNorm f p (μ.restrict S) := by
  simp_rw [eNorm_mul]
  rcases eq_or_lt_of_le hp with rfl | hp1
  · have hconj : ENNReal.conjExponent 1 = ∞ := by simp [ENNReal.conjExponent]
    rw [hconj, eLpNorm_one_eq_lintegral_eNorm hf, ← lintegral_const_mul'' _ hf.eNorm]
    refine lintegral_mono_ae ?_
    rw [eLpNorm_exponent_top hm]
    filter_upwards [ae_le_eLpNormEssSup (f := m) (μ := μ.restrict S)] with x hx
    gcongr
  rcases eq_or_ne p ∞ with rfl | hp_top
  · have hconj : ENNReal.conjExponent ∞ = 1 := by simp [ENNReal.conjExponent]
    rw [hconj, eLpNorm_one_eq_lintegral_eNorm hm, ← lintegral_mul_const'' _ hm.eNorm]
    refine lintegral_mono_ae ?_
    rw [eLpNorm_exponent_top hf]
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ.restrict S)] with x hx
    gcongr
  · set p' := ENNReal.conjExponent p
    have hc : p.HolderConjugate p' := .conjExponent hp1.le
    have hp't : p' ≠ ∞ := fun h ↦
      hp1.ne' (inv_involutive.injective (by simpa [p', h] using hc.inv_add_inv_eq_one))
    have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hc.symm.ne_zero hp't hm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (one_pos.trans hp1).ne' hp_top hf]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) (hc.toReal hpr).symm hm.eNorm hf.eNorm

private lemma weightScale_pos_of_pos {b : ℕ → ℝ≥0∞} {k : ℕ} (hbk : 0 < b k)
    {r : ℝ≥0∞} (hr : 1 ≤ r) :
    0 < weightScale b r k := by
  rcases eq_or_ne r ∞ with rfl | hrt
  · simp [weightScale_def, hbk.ne']
  · have hr0 : 0 < r.toReal := one_pos.trans_le (by simpa using ENNReal.toReal_mono hrt hr)
    simp only [weightScale_def, hrt, ↓reduceIte]
    rcases eq_or_ne (b k) ∞ with hbkt | hbkt
    · rw [hbkt, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr0)]
      exact ENNReal.coe_lt_top
    · exact ENNReal.rpow_pos hbk hbkt

/-- Non-totalization integrability guard for the nested-average operator: when `1 ≤ p`, `b_k > 0`,
`weightSeq μ X_set m p k < ∞` for `k ≤ n`, and `eHardyMeasureRHS μ X_set b p f < ∞`, the product
`m * f` is Bochner integrable on `nestedUnion X_set n`. -/
theorem integrableOn_mul_of_eHardyMeasureRHS_lt_top {X 𝕜 : Type*} [MeasurableSpace X]
    [RCLike 𝕜] (μ : Measure X) {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j)) {b : ℕ → ℝ≥0∞}
    (hb : ∀ n, 0 < b n) {p : ℝ≥0∞} (hp : 1 ≤ p) {m f : X → 𝕜}
    (hm : AEStronglyMeasurable m μ) (hf : AEStronglyMeasurable f μ) {n : ℕ}
    (hw : ∀ k ≤ n, weightSeq μ X_set m p k < ∞)
    (hR : eHardyMeasureRHS μ X_set b p f < ∞) :
    IntegrableOn (fun x ↦ m x * f x) (nestedUnion X_set n) μ := by
  have hf_lt (k : ℕ) : eLpNorm f p (μ.restrict (X_set k)) < ∞ := by
    by_contra! htop
    have hfk : eLpNorm f p (μ.restrict (X_set k)) = ∞ := top_unique htop
    have hle := single_le_seqELpNorm
      (fun j ↦ weightScale b p j * eLpNorm f p (μ.restrict (X_set j))) hp k
    rw [← weightedSeqELpNorm_eq_seqELpNorm b _ hp, ← eHardyMeasureRHS_def] at hle
    have hscale := weightScale_pos_of_pos (hb k) hp
    rw [hfk, ENNReal.mul_top hscale.ne'] at hle
    exact hR.ne (top_unique hle)
  refine ⟨(hm.mul hf).restrict, ?_⟩
  change ∫⁻ x in nestedUnion X_set n, ‖m x * f x‖ₑ ∂μ < ∞
  rw [setLIntegral_nestedUnion μ hXm hXd n]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun k _ ↦
    lintegral_enorm_mul_le μ hp hm.restrict hf.restrict) ?_
  refine ENNReal.sum_lt_top.mpr fun k hk ↦ ?_
  rw [← weightSeq_def]
  exact ENNReal.mul_lt_top (hw k (Finset.mem_Iic.mp hk)) (hf_lt k)

/-- Any discrete nested Hardy bound for nonnegative sequences yields the corresponding
measure-space nested Hardy bound across all `1 ≤ p ≤ q ≤ ∞`. -/
theorem eHardyMeasureLHS_le_of_discrete {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j)) (b M : ℕ → ℝ≥0∞)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) {m f : X → 𝕜}
    (hm : AEStronglyMeasurable m μ) (hf : AEStronglyMeasurable f μ)
    {C : ℝ≥0∞}
    (hdisc : ∀ a : ℕ → ℝ≥0∞,
      weightedSeqELpNorm b (fun n ↦ (M n)⁻¹ * ∑ k ∈ Finset.Iic n,
        weightSeq μ X_set m p k * a k) q ≤
        C * weightedSeqELpNorm b a p) :
    eHardyMeasureLHS μ X_set b M q m f ≤ C * eHardyMeasureRHS μ X_set b p f := by
  have hq : 1 ≤ q := hp.trans hpq
  let a : ℕ → ℝ≥0∞ := fun k ↦ eLpNorm f p (μ.restrict (X_set k))
  have hLHS : eHardyMeasureLHS μ X_set b M q m f ≤
      weightedSeqELpNorm b (fun n ↦ (M n)⁻¹ * ∑ k ∈ Finset.Iic n,
        weightSeq μ X_set m p k * a k) q := by
    rw [eHardyMeasureLHS_def]
    refine weightedSeqELpNorm_mono b (fun n ↦ ?_) hq
    gcongr
    calc ‖∫ x in nestedUnion X_set n, m x * f x ∂μ‖ₑ
        ≤ ∫⁻ x in nestedUnion X_set n, ‖m x * f x‖ₑ ∂μ :=
          eNorm_integral_le_lintegral_eNorm _
      _ = ∑ k ∈ Finset.Iic n, ∫⁻ x in X_set k, ‖m x * f x‖ₑ ∂μ :=
          setLIntegral_nestedUnion μ hXm hXd n _
      _ ≤ ∑ k ∈ Finset.Iic n, weightSeq μ X_set m p k * a k :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [weightSeq_def]
            exact lintegral_enorm_mul_le μ hp hm.restrict hf.restrict
  rw [eHardyMeasureRHS_def]
  exact hLHS.trans (hdisc a)

/-- Quantifying the measure-space nested Hardy inequality over `Measurable f` is equivalent to
quantifying over `AEStronglyMeasurable f μ`. -/
theorem eHardyMeasure_forall_measurable_iff_aeStronglyMeasurable
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (X_set : ℕ → Set X)
    (b M : ℕ → ℝ≥0∞) (p q : ℝ≥0∞) (m : X → ℂ) (C : ℝ≥0∞) :
    (∀ f : X → ℂ, Measurable f →
      eHardyMeasureLHS μ X_set b M q m f ≤ C * eHardyMeasureRHS μ X_set b p f) ↔
    (∀ f : X → ℂ, AEStronglyMeasurable f μ →
      eHardyMeasureLHS μ X_set b M q m f ≤ C * eHardyMeasureRHS μ X_set b p f) := by
  refine ⟨fun h f hf ↦ ?_, fun h f hf ↦ h f hf.aestronglyMeasurable⟩
  let g : X → ℂ := hf.mk f
  have hg_meas : Measurable g := hf.stronglyMeasurable_mk.measurable
  have hae : f =ᵐ[μ] g := hf.ae_eq_mk
  have hLHS : eHardyMeasureLHS μ X_set b M q m f = eHardyMeasureLHS μ X_set b M q m g := by
    rw [eHardyMeasureLHS_def, eHardyMeasureLHS_def]
    congr 1
    ext n
    congr 2
    exact integral_congr_ae ((ae_restrict_of_ae hae).mono fun x hx ↦ congrArg (m x * ·) hx)
  have hRHS : eHardyMeasureRHS μ X_set b p f = eHardyMeasureRHS μ X_set b p g := by
    rw [eHardyMeasureRHS_def, eHardyMeasureRHS_def]
    congr 1
    ext n
    exact eLpNorm_congr_ae (ae_restrict_of_ae hae)
  rw [hLHS, hRHS]
  exact h g hg_meas

/-- Fixed-constant equivalence between the measure-space and discrete nested-average Hardy
inequalities across `1 ≤ p ≤ q ≤ ∞` under blockwise weight finiteness `weightSeq μ X_set m p k < ∞`.
-/
theorem prop_equiv_of_weightSeq_lt_top {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hsemif : p = 1 → IsSemifinite μ)
    {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j))
    (b M : ℕ → ℝ≥0∞) (hb : ∀ n, 0 < b n ∧ b n < ∞) (hM : ∀ n, 0 < M n ∧ M n < ∞)
    {m : X → ℂ} (hm_meas : AEStronglyMeasurable m μ)
    (hw_fin : ∀ k, weightSeq μ X_set m p k < ∞) (ρ : ℝ≥0∞) :
    (∀ f : X → ℂ, Measurable f →
      eHardyMeasureLHS μ X_set b M q m f ≤ ρ * eHardyMeasureRHS μ X_set b p f) ↔
    (∀ a : ℕ → ℂ,
      eHardyDiscreteLHS b M (weightSeq μ X_set m p) q a ≤
        ρ * weightedSeqELpNorm b (fun k ↦ ‖a k‖ₑ) p) := by
  have hq : 1 ≤ q := hp.trans hpq
  let w : ℕ → ℝ≥0∞ := weightSeq μ X_set m p
  have hw_fin (k : ℕ) : w k < ∞ := hw_fin k
  constructor
  · intro hmeas a
    have hj1 (j : ℕ) : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left 1 (j + 1)
    let rseq : ℕ → ℕ → ℝ≥0 := fun j k ↦
      if p = 1 then
        if w k = 0 then 0
        else ⟨(1 - ((j + 2 : ℕ) : ℝ)⁻¹) * (w k).toReal,
          mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (hj1 j))) ENNReal.toReal_nonneg⟩
      else ⟨(w k).toReal, ENNReal.toReal_nonneg⟩
    have hr_le (j k : ℕ) : ((rseq j k : ℝ≥0) : ℝ≥0∞) ≤ w k := by
      rw [← ENNReal.ofReal_coe_nnreal]
      by_cases hp1 : p = 1
      · by_cases hwk0 : w k = 0
        · simp [rseq, hp1, hwk0]
        · simp only [rseq, hp1, hwk0, ↓reduceIte]
          change ENNReal.ofReal ((1 - ((j + 2 : ℕ) : ℝ)⁻¹) * (w k).toReal) ≤ w k
          exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left ENNReal.toReal_nonneg
            (sub_le_self _ (by positivity)))).trans ENNReal.ofReal_toReal_le
      · simp only [rseq, hp1, ↓reduceIte]
        exact ENNReal.ofReal_toReal_le
    have hr1 (j k : ℕ) (hp1 : p = 1) (hwpos : 0 < eLpNorm m ∞ (μ.restrict (X_set k))) :
        ((rseq j k : ℝ≥0) : ℝ≥0∞) < eLpNorm m ∞ (μ.restrict (X_set k)) := by
      have hconj : ENNReal.conjExponent 1 = ∞ := by simp [ENNReal.conjExponent]
      have hwk_eq : w k = eLpNorm m ∞ (μ.restrict (X_set k)) := by
        simp [w, weightSeq_def, hp1, hconj]
      have hwk0 : w k ≠ 0 := (hwk_eq ▸ hwpos).ne'
      have hwk_pos : 0 < (w k).toReal := ENNReal.toReal_pos hwk0 (hw_fin k).ne
      rw [← ENNReal.ofReal_coe_nnreal, ← hwk_eq, ← ENNReal.ofReal_toReal (hw_fin k).ne]
      simp only [rseq, hp1, hwk0, ↓reduceIte]
      change ENNReal.ofReal ((1 - ((j + 2 : ℕ) : ℝ)⁻¹) * (w k).toReal) <
        ENNReal.ofReal (w k).toReal
      refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr
        (inv_le_one_of_one_le₀ (hj1 j))) hwk_pos.le)).mpr ?_
      have hjpos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ)⁻¹ := by positivity
      nlinarith
    have hstep (j : ℕ) :
        weightedSeqELpNorm b (fun n ↦ (M n)⁻¹ *
          ‖∑ k ∈ Finset.Iic n, (((rseq j k : ℝ) : ℂ)) * a k‖ₑ) q ≤
          ρ * weightedSeqELpNorm b (fun k ↦ ‖a k‖ₑ) p := by
      have hwitness (k : ℕ) := exists_dual_witness_on_measurableSet (X := X) (𝕜 := ℂ) (hXm k) hp
        hsemif hm_meas.restrict (fun _ ↦ by rw [← weightSeq_def]; exact hw_fin k)
        (by rw [← weightSeq_def]; exact hr_le j k) (fun hp1 hpos ↦ hr1 j k hp1 hpos)
      choose φ hφ_meas hφ_supp hφ_norm hφ_int hφ_eq using hwitness
      let g : ℕ → X → ℂ := fun k x ↦ a k * φ k x
      have hg_meas (k : ℕ) : Measurable (g k) := measurable_const.mul (hφ_meas k)
      have hg_supp (k : ℕ) : ∀ x ∉ X_set k, g k x = 0 := fun x hx ↦ by
        simp [g, hφ_supp k x hx]
      let f : X → ℂ := gluePartition g
      have hf_meas : Measurable f := measurable_gluePartition hXd hg_meas hg_supp
      have hbd := hmeas f hf_meas
      have hRHS_le : eHardyMeasureRHS μ X_set b p f ≤
          weightedSeqELpNorm b (fun k ↦ ‖a k‖ₑ) p := by
        rw [eHardyMeasureRHS_def]
        refine weightedSeqELpNorm_mono b (fun k ↦ ?_) hp
        have hae : f =ᵐ[μ.restrict (X_set k)] g k := by
          rw [EventuallyEq, ae_restrict_iff' (hXm k)]
          exact ae_of_all _ fun x hx ↦ gluePartition_eq_on hXd hg_supp hx
        rw [eLpNorm_congr_ae hae, show g k = a k • φ k from rfl,
          eLpNorm_const_smul (a k) (φ k) p (μ.restrict (X_set k))]
        exact mul_le_of_le_one_right' (hφ_norm k)
      have hLHS_eq : eHardyMeasureLHS μ X_set b M q m f =
          weightedSeqELpNorm b (fun n ↦ (M n)⁻¹ *
            ‖∑ k ∈ Finset.Iic n, (((rseq j k : ℝ) : ℂ)) * a k‖ₑ) q := by
        rw [eHardyMeasureLHS_def]
        congr 1
        ext n
        congr 2
        have hint_piece (k : ℕ) : IntegrableOn (fun x ↦ m x * f x) (X_set k) μ := by
          have hae : (fun x ↦ m x * f x) =ᵐ[μ.restrict (X_set k)]
              fun x ↦ a k * (m x * φ k x) := by
            rw [EventuallyEq, ae_restrict_iff' (hXm k)]
            exact ae_of_all _ fun x hx ↦ by
              simp only [f, gluePartition_eq_on hXd hg_supp hx, g]; ring
          exact (integrable_congr hae).mpr ((hφ_int k).const_mul (a k))
        rw [nestedUnion_def, integral_biUnion_finset (Finset.Iic n) (fun k _ ↦ hXm k)
          (fun _ _ _ _ hij ↦ hXd hij) fun k _ ↦ hint_piece k]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcongr : ∫ x in X_set k, m x * f x ∂μ = ∫ x in X_set k, a k * (m x * φ k x) ∂μ :=
          setIntegral_congr_fun (hXm k) fun x hx ↦ by
            simp only [f, gluePartition_eq_on hXd hg_supp hx, g]; ring
        rw [hcongr, integral_const_mul, hφ_eq k, RCLike.ofReal_eq_complex_ofReal, mul_comm]
      rw [hLHS_eq] at hbd
      exact hbd.trans (by gcongr)
    have hr_tend (k : ℕ) :
        Tendsto (fun j ↦ ((rseq j k : ℝ) : ℂ)) atTop (𝓝 (((w k).toReal : ℝ) : ℂ)) := by
      by_cases hp1 : p = 1
      · by_cases hwk0 : w k = 0
        · simp [rseq, hp1, hwk0]
        · simp only [rseq, hp1, hwk0, ↓reduceIte]
          change Tendsto (fun j : ℕ ↦ (((1 - ((j + 2 : ℕ) : ℝ)⁻¹) * (w k).toReal : ℝ) : ℂ))
            atTop (𝓝 (((w k).toReal : ℝ) : ℂ))
          refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
          have hinv : Tendsto (fun j : ℕ ↦ 1 - ((j + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
          simpa using hinv.mul_const (w k).toReal
      · simp only [rseq, hp1, ↓reduceIte]
        exact tendsto_const_nhds
    have hsum_tend (s : Finset ℕ) :
        Tendsto (fun j ↦ ∑ k ∈ s, (((rseq j k : ℝ) : ℂ)) * a k)
          atTop (𝓝 (∑ k ∈ s, ((w k).toReal : ℂ) * a k)) := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons k s hk ih =>
        simp_rw [Finset.sum_cons]
        exact ((hr_tend k).mul_const (a k)).add ih
    have hterm_tend (n : ℕ) :
        Tendsto (fun j ↦ (M n)⁻¹ * ‖∑ k ∈ Finset.Iic n, (((rseq j k : ℝ) : ℂ)) * a k‖ₑ)
          atTop (𝓝 ((M n)⁻¹ * ‖∑ k ∈ Finset.Iic n, ((w k).toReal : ℂ) * a k‖ₑ)) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.inv_ne_top.mpr (hM n).1.ne'))
      refine ENNReal.continuous_coe.continuousAt.tendsto.comp ?_
      refine (Continuous.continuousAt continuous_nnNorm).tendsto.comp ?_
      exact hsum_tend (Finset.Iic n)
    rw [eHardyDiscreteLHS_def]
    rcases eq_or_ne q ∞ with rfl | hqt
    · simp only [weightedSeqELpNorm_top]
      refine iSup_le fun n ↦ ?_
      by_cases hbn : b n = 0
      · simp [hbn]
      · simp only [hbn, ↓reduceIte]
        refine le_of_tendsto (hterm_tend n) (Filter.Eventually.of_forall fun j ↦ ?_)
        have hj := hstep j
        simp only [weightedSeqELpNorm_top] at hj
        exact le_trans (by simp [hbn]) ((le_iSup _ n).trans hj)
    · have hq0 : 0 < q.toReal := one_pos.trans_le (by simpa using ENNReal.toReal_mono hqt hq)
      rw [weightedSeqELpNorm_of_ne_top _ _ hqt, one_div, ENNReal.rpow_inv_le_iff hq0]
      have hpow_tend (n : ℕ) : Tendsto (fun j ↦ b n * ((M n)⁻¹ *
            ‖∑ k ∈ Finset.Iic n, (((rseq j k : ℝ) : ℂ)) * a k‖ₑ) ^ q.toReal)
          atTop (𝓝 (b n * ((M n)⁻¹ *
            ‖∑ k ∈ Finset.Iic n, ((w k).toReal : ℂ) * a k‖ₑ) ^ q.toReal)) :=
        ENNReal.Tendsto.const_mul
          ((ENNReal.continuous_rpow_const).continuousAt.tendsto.comp (hterm_tend n))
          (Or.inr (hb n).2.ne)
      have hliminf : ∑' n : ℕ, b n * ((M n)⁻¹ *
            ‖∑ k ∈ Finset.Iic n, ((w k).toReal : ℂ) * a k‖ₑ) ^ q.toReal ≤
          liminf (fun j ↦ ∑' n : ℕ, b n * ((M n)⁻¹ *
            ‖∑ k ∈ Finset.Iic n, (((rseq j k : ℝ) : ℂ)) * a k‖ₑ) ^ q.toReal) atTop := by
        simp_rw [← lintegral_count]
        exact (lintegral_mono fun n ↦ (hpow_tend n).liminf_eq.symm.le).trans
          (lintegral_liminf_le fun _ ↦ Measurable.of_discrete)
      refine hliminf.trans (Filter.liminf_le_of_frequently_le'
        (Filter.Eventually.frequently (Filter.Eventually.of_forall fun j ↦ ?_)))
      have hj := hstep j
      rw [weightedSeqELpNorm_of_ne_top _ _ hqt, one_div, ENNReal.rpow_inv_le_iff hq0] at hj
      exact hj
  · intro hdisc f hf_meas
    refine eHardyMeasureLHS_le_of_discrete μ hXm hXd b M hp hpq hm_meas
      hf_meas.aestronglyMeasurable fun a ↦ ?_
    let aC : ℕ → ℂ := fun k ↦ ((a k).toReal : ℂ)
    rcases eq_or_ne ρ 0 with rfl | hρ0
    · have hw0 (k : ℕ) : w k = 0 := by
        by_contra hwk0
        have hwk_pos : 0 < (w k).toReal := ENNReal.toReal_pos hwk0 (hw_fin k).ne
        let e : ℕ → ℂ := Pi.single k 1
        have he := hdisc e
        simp only [zero_mul, nonpos_iff_eq_zero, eHardyDiscreteLHS_def] at he
        have hterm0 : (M k)⁻¹ * ‖∑ j ∈ Finset.Iic k, ((w j).toReal : ℂ) * e j‖ₑ = 0 := by
          rcases eq_or_ne q ∞ with rfl | hqt
          · simp only [weightedSeqELpNorm_top] at he
            have hle := le_iSup (fun n ↦ if b n = 0 then (0 : ℝ≥0∞) else
              (M n)⁻¹ * ‖∑ j ∈ Finset.Iic n, ((w j).toReal : ℂ) * e j‖ₑ) k
            rw [he] at hle
            simpa [(hb k).1.ne'] using hle
          · have hq0 : 0 < q.toReal :=
              one_pos.trans_le (by simpa using ENNReal.toReal_mono hqt hq)
            have hqinv : 0 < 1 / q.toReal := one_div_pos.mpr hq0
            rw [weightedSeqELpNorm_of_ne_top _ _ hqt, ENNReal.rpow_eq_zero_iff] at he
            rcases he with ⟨hsum0, _⟩ | ⟨_, hneg⟩
            · rw [tsum_eq_zero_iff] at hsum0
              rcases mul_eq_zero.mp (hsum0 k) with hbk0 | hpow0
              · exact absurd hbk0 (hb k).1.ne'
              · rcases ENNReal.rpow_eq_zero_iff.mp hpow0 with ⟨h0, _⟩ | ⟨_, hqneg⟩
                · exact h0
                · linarith
            · linarith
        have hsum_e : ∑ j ∈ Finset.Iic k, ((w j).toReal : ℂ) * e j = ((w k).toReal : ℂ) := by
          rw [Finset.sum_eq_single_of_mem k (Finset.mem_Iic.mpr le_rfl)
            (fun j _ hj ↦ by simp [e, Pi.single_eq_of_ne hj])]
          simp [e]
        rw [hsum_e, mul_eq_zero] at hterm0
        rcases hterm0 with hMk0 | hnorm0
        · rw [ENNReal.inv_eq_zero] at hMk0
          exact (hM k).2.ne hMk0
        · rw [eNorm_eq_zero, Complex.ofReal_eq_zero] at hnorm0
          exact hwk_pos.ne' hnorm0
      have hLHS0 :
          weightedSeqELpNorm b (fun n ↦ (M n)⁻¹ * ∑ k ∈ Finset.Iic n, w k * a k) q = 0 := by
        have hfn0 : (fun n ↦ (M n)⁻¹ * ∑ k ∈ Finset.Iic n, w k * a k) = 0 := by
          ext n
          simp [hw0]
        rw [hfn0, weightedSeqELpNorm_eq_seqELpNorm _ _ hq]
        have hfn0' : (fun n ↦ weightScale b q n * (0 : ℕ → ℝ≥0∞) n) = 0 := by
          ext n
          simp
        rw [hfn0', seqELpNorm_zero hq]
      rw [zero_mul, hLHS0]
    rcases eq_or_ne (weightedSeqELpNorm b a p) ∞ with hRtop | hRfin
    · rw [hRtop, ENNReal.mul_top hρ0]
      exact le_top
    have ha_fin (k : ℕ) : a k < ∞ := by
      by_contra! hatop
      have hak_top : a k = ∞ := top_unique hatop
      have hle := single_le_seqELpNorm (fun j ↦ weightScale b p j * a j) hp k
      rw [← weightedSeqELpNorm_eq_seqELpNorm b a hp] at hle
      have hscale := weightScale_pos_of_pos (hb k).1 hp
      rw [hak_top, ENNReal.mul_top hscale.ne'] at hle
      exact hRfin (top_unique hle)
    have hnorm_a (k : ℕ) : ‖aC k‖ₑ = a k := by
      simp only [aC, ← eNorm_norm (((a k).toReal : ℝ) : ℂ), Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_fin k).ne]
    have hsum_eq (n : ℕ) :
        ‖∑ k ∈ Finset.Iic n, ((w k).toReal : ℂ) * aC k‖ₑ = ∑ k ∈ Finset.Iic n, w k * a k := by
      have hcast : ∑ k ∈ Finset.Iic n, ((w k).toReal : ℂ) * aC k =
          (((∑ k ∈ Finset.Iic n, (w k).toReal * (a k).toReal : ℝ) : ℝ) : ℂ) := by
        simp [aC, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [hcast, ← eNorm_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        Real.eNorm_eq_ofReal (Finset.sum_nonneg fun k _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hw_fin k).ne,
        ENNReal.ofReal_toReal (ha_fin k).ne]
    have hd := hdisc aC
    rw [eHardyDiscreteLHS_def] at hd
    dsimp only [w] at hsum_eq
    simpa only [hsum_eq, hnorm_a] using hd

/-- Fixed-constant equivalence between the measure-space and discrete nested-average Hardy
inequalities across `1 ≤ p ≤ q ≤ ∞` when `m ∈ L^{p'}(μ)`. -/
theorem prop_equiv_of_rho {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hsemif : p = 1 → IsSemifinite μ)
    {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j))
    (b M : ℕ → ℝ≥0∞) (hb : ∀ n, 0 < b n ∧ b n < ∞) (hM : ∀ n, 0 < M n ∧ M n < ∞)
    {m : X → ℂ} (hm_meas : AEStronglyMeasurable m μ)
    (hm_lp : eLpNorm m (ENNReal.conjExponent p) μ < ∞) (ρ : ℝ≥0∞) :
    (∀ f : X → ℂ, Measurable f →
      eHardyMeasureLHS μ X_set b M q m f ≤ ρ * eHardyMeasureRHS μ X_set b p f) ↔
    (∀ a : ℕ → ℂ,
      eHardyDiscreteLHS b M (weightSeq μ X_set m p) q a ≤
        ρ * weightedSeqELpNorm b (fun k ↦ ‖a k‖ₑ) p) :=
  prop_equiv_of_weightSeq_lt_top μ hp hpq hsemif hXm hXd b M hb hM hm_meas
    (fun k ↦ by
      rw [weightSeq_def]
      exact (eLpNorm_mono_measure m Measure.restrict_le_self).trans_lt hm_lp) ρ

/-- Existence equivalence between the measure-space and discrete nested-average Hardy inequalities
across `1 ≤ p ≤ q ≤ ∞`, assuming `[IsSemifinite μ]` when `p = 1`, positive finite weights
`(b_n), (M_n)`, and `m ∈ L^{p'}(μ)`. -/
theorem prop_equiv {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hsemif : p = 1 → IsSemifinite μ)
    {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j))
    (b M : ℕ → ℝ≥0∞) (hb : ∀ n, 0 < b n ∧ b n < ∞) (hM : ∀ n, 0 < M n ∧ M n < ∞)
    {m : X → ℂ} (hm_meas : AEStronglyMeasurable m μ)
    (hm_lp : eLpNorm m (ENNReal.conjExponent p) μ < ∞) :
    (∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ f : X → ℂ, Measurable f →
      eHardyMeasureLHS μ X_set b M q m f ≤ ρ * eHardyMeasureRHS μ X_set b p f) ↔
    (∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ a : ℕ → ℂ,
      eHardyDiscreteLHS b M (weightSeq μ X_set m p) q a ≤
        ρ * weightedSeqELpNorm b (fun k ↦ ‖a k‖ₑ) p) :=
  exists_congr fun ρ ↦ and_congr_right fun _ ↦
    prop_equiv_of_rho μ hp hpq hsemif hXm hXd b M hb hM hm_meas hm_lp ρ

/-- Optimal multiplicative constant `C_opt` for the measure-space weighted nested-average Hardy
inequality across measurable functions `f : X → ℂ`. -/
noncomputable def measureOptConst {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (X_set : ℕ → Set X) (b M : ℕ → ℝ≥0∞) (p q : ℝ≥0∞) (m : X → ℂ) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ∀ f : X → ℂ, Measurable f →
    eHardyMeasureLHS μ X_set b M q m f ≤ C * eHardyMeasureRHS μ X_set b p f}

/-- Definitional expansion of `measureOptConst`. -/
theorem measureOptConst_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (X_set : ℕ → Set X) (b M : ℕ → ℝ≥0∞) (p q : ℝ≥0∞) (m : X → ℂ) :
    measureOptConst μ X_set b M p q m =
      sInf {C : ℝ≥0∞ | ∀ f : X → ℂ, Measurable f →
        eHardyMeasureLHS μ X_set b M q m f ≤ C * eHardyMeasureRHS μ X_set b p f} := by
  rfl

/-- Optimal multiplicative constant `C_opt` for the discrete weighted nested-average Hardy
inequality across sequences `a : ℕ → ℂ`. -/
noncomputable def discreteNestedOptConst (b M w : ℕ → ℝ≥0∞) (p q : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ∀ a : ℕ → ℂ,
    eHardyDiscreteLHS b M w q a ≤ C * weightedSeqELpNorm b (fun k ↦ ‖a k‖ₑ) p}

/-- Definitional expansion of `discreteNestedOptConst`. -/
theorem discreteNestedOptConst_def (b M w : ℕ → ℝ≥0∞) (p q : ℝ≥0∞) :
    discreteNestedOptConst b M w p q =
      sInf {C : ℝ≥0∞ | ∀ a : ℕ → ℂ,
        eHardyDiscreteLHS b M w q a ≤ C * weightedSeqELpNorm b (fun k ↦ ‖a k‖ₑ) p} := by
  rfl

/-- Under the hypotheses of the measure-to-discrete equivalence, the measure-space and discrete
nested-average Hardy inequalities share the exact same optimal constant. -/
theorem measureOptConst_eq_discreteNestedOptConst {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hsemif : p = 1 → IsSemifinite μ)
    {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j))
    (b M : ℕ → ℝ≥0∞) (hb : ∀ n, 0 < b n ∧ b n < ∞) (hM : ∀ n, 0 < M n ∧ M n < ∞)
    {m : X → ℂ} (hm_meas : AEStronglyMeasurable m μ)
    (hm_lp : eLpNorm m (ENNReal.conjExponent p) μ < ∞) :
    measureOptConst μ X_set b M p q m =
      discreteNestedOptConst b M (weightSeq μ X_set m p) p q := by
  rw [measureOptConst_def, discreteNestedOptConst_def]
  congr 1
  ext ρ
  exact prop_equiv_of_rho μ hp hpq hsemif hXm hXd b M hb hM hm_meas hm_lp ρ

private lemma weightedSeqELpNorm_top_eq_biSup (b x : ℕ → ℝ≥0∞) :
    weightedSeqELpNorm b x ∞ = ⨆ n ∈ {k | 0 < b k}, x n := by
  rw [weightedSeqELpNorm_top]
  refine iSup_congr fun n ↦ ?_
  by_cases hbn : b n = 0
  · simp [hbn]
  · simp [hbn, pos_iff_ne_zero.mpr hbn]

/-- Explicit endpoint evaluation of `eHardyMeasureLHS`, `eHardyMeasureRHS`, `eHardyDiscreteLHS`,
and the discrete right-hand norm at `p = ∞` and `q = ∞`, including the essential supremum identity
over `⋃_{b_n > 0} X_n`. -/
theorem rem_explain {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (b M w : ℕ → ℝ≥0∞) (m : X → ℂ) {f : X → ℂ} (hf : AEStronglyMeasurable f μ) (a : ℕ → ℂ) :
    (eHardyMeasureLHS μ X_set b M ∞ m f =
      ⨆ n ∈ {k | 0 < b k}, (M n)⁻¹ * ‖∫ x in nestedUnion X_set n, m x * f x ∂μ‖ₑ) ∧
    (eHardyMeasureRHS μ X_set b ∞ f =
      eLpNormEssSup f (μ.restrict (⋃ n ∈ {k | 0 < b k}, X_set n))) ∧
    (eHardyDiscreteLHS b M w ∞ a =
      ⨆ n ∈ {k | 0 < b k}, (M n)⁻¹ * ‖∑ k ∈ Finset.Iic n, ((w k).toReal : ℂ) * a k‖ₑ) ∧
    (weightedSeqELpNorm b (fun k ↦ ‖a k‖ₑ) ∞ = ⨆ k ∈ {n | 0 < b n}, ‖a k‖ₑ) := by
  refine ⟨weightedSeqELpNorm_top_eq_biSup _ _, ?_, weightedSeqELpNorm_top_eq_biSup _ _,
    weightedSeqELpNorm_top_eq_biSup _ _⟩
  set U : Set X := ⋃ n ∈ {k | 0 < b k}, X_set n
  have hUm : MeasurableSet U := MeasurableSet.biUnion (to_countable _) fun n _ ↦ hXm n
  rw [eHardyMeasureRHS_def, weightedSeqELpNorm_top_eq_biSup]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun n hn ↦ ?_
    rw [← eLpNorm_exponent_top (hf.mono_measure Measure.restrict_le_self)]
    exact eLpNorm_mono_measure f
      (Measure.restrict_mono (subset_biUnion_of_mem (u := X_set) hn) le_rfl)
  · refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    rw [ae_restrict_iff' hUm, ae_iff]
    let B : ℕ → Set X := fun n ↦
      if b n = 0 then ∅
      else {x | ¬ (x ∈ X_set n → ‖f x‖ₑ ≤ ⨆ m ∈ {k | 0 < b k}, eLpNorm f ∞ (μ.restrict (X_set m)))}
    refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null (s := B) fun n ↦ ?_)
    · obtain ⟨hxU, hxgt⟩ := not_imp.mp hx
      obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp hxU
      refine mem_iUnion.mpr ⟨n, ?_⟩
      have hbn0 : b n ≠ 0 := pos_iff_ne_zero.mp hn
      simp only [B, hbn0, ↓reduceIte, mem_ofPred_eq]
      exact fun hle ↦ hxgt (hle hxn)
    · by_cases hbn0 : b n = 0
      · simp [B, hbn0]
      · have hn : n ∈ {k | 0 < b k} := pos_iff_ne_zero.mpr hbn0
        have hn_ae : ∀ᵐ x ∂μ.restrict (X_set n),
            ‖f x‖ₑ ≤ eLpNorm f ∞ (μ.restrict (X_set n)) := by
          rw [eLpNorm_exponent_top (hf.mono_measure Measure.restrict_le_self)]
          exact ae_le_eLpNormEssSup
        rw [ae_restrict_iff' (hXm n), ae_iff] at hn_ae
        refine measure_mono_null (s := B n) (fun x hx ↦ ?_) hn_ae
        simp only [B, hbn0, ↓reduceIte, mem_ofPred_eq] at hx ⊢
        exact fun hle ↦ hx fun hxn ↦
          (hle hxn).trans (le_biSup (fun m ↦ eLpNorm f ∞ (μ.restrict (X_set m))) hn)

/-! ### Discrete Muckenhoupt–Bradley Criterion (Proposition 2, Remark 2) -/

private lemma complex_ofReal_enorm (x : ℝ) : ‖(x : ℂ)‖ₑ = ‖x‖ₑ := by
  rw [← eNorm_norm (x : ℂ), Complex.norm_real, eNorm_norm]

/-- Optimal multiplicative constant `C_opt` for the discrete two-weight Hardy inequality across
complex sequences `a : ℕ → ℂ`. -/
noncomputable def discreteTwoWeightOptConst (p q : ℝ≥0∞) (u v : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ∀ a : ℕ → ℂ,
    seqELpNorm (fun n ↦ u n * ‖∑ k ∈ Finset.Iic n, a k‖ₑ) q ≤
      C * seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p}

/-- Definitional expansion of `discreteTwoWeightOptConst`. -/
theorem discreteTwoWeightOptConst_def (p q : ℝ≥0∞) (u v : ℕ → ℝ≥0∞) :
    discreteTwoWeightOptConst p q u v =
      sInf {C : ℝ≥0∞ | ∀ a : ℕ → ℂ,
        seqELpNorm (fun n ↦ u n * ‖∑ k ∈ Finset.Iic n, a k‖ₑ) q ≤
          C * seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p} := by
  rfl

/-- Optimal-constant bounds and attainment for the discrete Muckenhoupt–Bradley inequality:
`β ≤ C_opt ≤ p^{1/q} (p')^{1/p'} β`, with attainment on `ℓ^p(v)` whenever `C_opt < ∞` (and for all
complex sequences whenever `v_k < ∞` for every `k`). -/
theorem prop_old_optConst_bounds {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (u v : ℕ → ℝ≥0∞) :
    discreteBradleyConst p q u v ≤ discreteTwoWeightOptConst p q u v ∧
    discreteTwoWeightOptConst p q u v ≤
      discreteHardyFactor p q * discreteBradleyConst p q u v ∧
    (discreteTwoWeightOptConst p q u v < ∞ → ∀ a : ℕ → ℂ,
      seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p < ∞ →
      seqELpNorm (fun n ↦ u n * ‖∑ k ∈ Finset.Iic n, a k‖ₑ) q ≤
        discreteTwoWeightOptConst p q u v * seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p) ∧
    ((∀ k, v k < ∞) → discreteTwoWeightOptConst p q u v < ∞ → ∀ a : ℕ → ℂ,
      seqELpNorm (fun n ↦ u n * ‖∑ k ∈ Finset.Iic n, a k‖ₑ) q ≤
        discreteTwoWeightOptConst p q u v * seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p) := by
  have hq : 1 ≤ q := hp.trans hpq
  have hlow : discreteBradleyConst p q u v ≤ discreteTwoWeightOptConst p q u v := by
    rw [discreteTwoWeightOptConst_def]
    refine le_sInf fun C hC ↦ discreteBradleyConst_le_of_norm_bound hp hpq fun a _ ↦ ?_
    simpa [complex_ofReal_enorm, ← Complex.ofReal_sum] using hC fun k ↦ (a k : ℂ)
  have hup : discreteTwoWeightOptConst p q u v ≤
      discreteHardyFactor p q * discreteBradleyConst p q u v := by
    rcases eq_or_ne (discreteBradleyConst p q u v) ∞ with hBt | hBfin
    · rw [hBt, ENNReal.mul_top (pos_iff_ne_zero.mp
        (lt_of_lt_of_le zero_lt_one (one_le_discreteHardyFactor hp hpq)))]
      exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [discreteTwoWeightOptConst_def]
      refine sInf_le fun a ↦ ?_
      rcases eq_or_ne (seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p) ∞ with hRtop | hRfin
      · have hpos : 0 < discreteHardyFactor p q * discreteBradleyConst p q u v + (ε : ℝ≥0∞) :=
          lt_of_lt_of_le (ENNReal.coe_pos.mpr hε) le_add_self
        rw [hRtop, ENNReal.mul_top hpos.ne']
        exact le_top
      · refine (seqELpNorm_norm_discreteHardy_le hp hpq u v a (lt_top_iff_ne_top.mpr hBfin)
          (lt_top_iff_ne_top.mpr hRfin)).trans ?_
        have hadd : discreteHardyFactor p q * discreteBradleyConst p q u v ≤
            discreteHardyFactor p q * discreteBradleyConst p q u v + (ε : ℝ≥0∞) := le_self_add
        gcongr
  have hatt_fin (hCopt : discreteTwoWeightOptConst p q u v < ∞) (a : ℕ → ℂ)
      (hR : seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p < ∞) :
      seqELpNorm (fun n ↦ u n * ‖∑ k ∈ Finset.Iic n, a k‖ₑ) q ≤
        discreteTwoWeightOptConst p q u v * seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p := by
    set R := seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p
    rcases eq_or_ne R 0 with hR0 | hRpos
    · obtain ⟨C, hCmem, _⟩ := sInf_lt_iff.mp hCopt
      exact (hCmem a).trans (by simp [R, hR0])
    · rw [discreteTwoWeightOptConst_def, ← ENNReal.div_le_iff_le_mul (Or.inl hRpos) (Or.inl hR.ne)]
      exact le_sInf fun C hC ↦ (ENNReal.div_le_iff_le_mul (Or.inl hRpos) (Or.inl hR.ne)).mpr (hC a)
  refine ⟨hlow, hup, hatt_fin, fun hv_fin hCopt a ↦ ?_⟩
  rcases eq_or_ne (seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p) ∞ with hRtop | hRfin
  · rcases eq_or_ne (discreteTwoWeightOptConst p q u v) 0 with hC0 | hCpos
    · have hB0 : discreteBradleyConst p q u v = 0 := le_antisymm (hlow.trans_eq hC0) bot_le
      have hu0 (n : ℕ) : u n = 0 := by
        have hmul := (mul_le_discreteBradleyConst p q u v n).trans_eq hB0
        rw [nonpos_iff_eq_zero, mul_eq_zero] at hmul
        rcases hmul with hun | hvn
        · have h1 : u n ≤ seqELpNorm ((Ici n).indicator u) q := by
            simpa using single_le_seqELpNorm ((Ici n).indicator u) hq n
          exact le_antisymm (h1.trans hun.le) bot_le
        · have hvinv_pos : 0 < (v n)⁻¹ := ENNReal.inv_pos.mpr (hv_fin n).ne
          have hle := single_le_seqELpNorm ((Iic n).indicator (fun k ↦ (v k)⁻¹))
            (ENNReal.HolderConjugate.conjExponent hp).symm.one_le n
          rw [indicator_of_mem (mem_Iic.mpr le_rfl), hvn] at hle
          exact absurd hle hvinv_pos.not_ge
      have hfn0 : (fun n ↦ u n * ‖∑ k ∈ Finset.Iic n, a k‖ₑ) = 0 := by ext n; simp [hu0 n]
      simp [hfn0, seqELpNorm_zero hq]
    · rw [hRtop, ENNReal.mul_top hCpos]
      exact le_top
  · exact hatt_fin hCopt a (lt_top_iff_ne_top.mpr hRfin)

/-- Discrete Muckenhoupt–Bradley criterion: for `1 ≤ p ≤ q ≤ ∞` and weight sequences
`u, v : ℕ → ℝ≥0∞`, the discrete two-weight Hardy inequality holds with some finite constant if and
only if `discreteBradleyConst p q u v < ∞`. -/
theorem prop_old {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (u v : ℕ → ℝ≥0∞) :
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ a : ℕ → ℂ,
      seqELpNorm (fun n ↦ u n * ‖∑ k ∈ Finset.Iic n, a k‖ₑ) q ≤
        C * seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p) ↔
      discreteBradleyConst p q u v < ∞ := by
  obtain ⟨hlow, hup, _, _⟩ := prop_old_optConst_bounds hp hpq u v
  constructor
  · rintro ⟨C, hCtop, hC⟩
    exact (hlow.trans (by rw [discreteTwoWeightOptConst_def]; exact sInf_le hC)).trans_lt hCtop
  · intro hB
    have hCt : discreteTwoWeightOptConst p q u v < ∞ := hup.trans_lt
      (ENNReal.mul_lt_top (lt_of_le_of_lt (discreteHardyFactor_le_two hp hpq) (by norm_num)) hB)
    rw [discreteTwoWeightOptConst_def, sInf_lt_iff] at hCt
    obtain ⟨C, hC, hCt⟩ := hCt
    exact ⟨C, hCt, hC⟩

/-- At `p = 1` and `1 ≤ q`, the discrete Muckenhoupt–Bradley factor equals `1`, the optimal
two-weight constant equals `discreteBradleyConst 1 q u v`, and `discreteBradleyConst 1 q u v`
simplifies from `sup_N (‖1_{≥ N} u‖_{ℓ^q} * sup_{k ≤ N} v_k⁻¹)` to
`sup_N (‖1_{≥ N} u‖_{ℓ^q} * v_N⁻¹)`. -/
theorem rem_beta_one {q : ℝ≥0∞} (hq : 1 ≤ q) (u v : ℕ → ℝ≥0∞) :
    discreteHardyFactor 1 q = 1 ∧
    discreteTwoWeightOptConst 1 q u v = discreteBradleyConst 1 q u v ∧
    discreteBradleyConst 1 q u v =
      ⨆ N : ℕ, seqELpNorm ((Ici N).indicator u) q * (⨆ k ∈ Iic N, (v k)⁻¹) ∧
    discreteBradleyConst 1 q u v =
      ⨆ N : ℕ, seqELpNorm ((Ici N).indicator u) q * (v N)⁻¹ := by
  have hfac1 : discreteHardyFactor 1 q = 1 := by
    refine le_antisymm ?_ (one_le_discreteHardyFactor le_rfl hq)
    rw [discreteHardyFactor_def]
    simp [ENNReal.conjExponent]
  obtain ⟨hlow, hup, _, _⟩ := prop_old_optConst_bounds le_rfl hq u v
  refine ⟨hfac1, le_antisymm (hup.trans_eq (by rw [hfac1, one_mul])) hlow, ?_,
    discreteBradleyConst_one_eq q u v⟩
  rw [discreteBradleyConst_def]
  have hconj : ENNReal.conjExponent 1 = ∞ := by simp [ENNReal.conjExponent]
  refine iSup_congr fun N ↦ ?_
  rw [hconj, seqELpNorm_indicator_eq_iSup]

end Papers.arxiv_2606_24044
