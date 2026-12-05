module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhada Agrawal, Aaditya Ramdas, "Cover
   meets Robbins while Betting on Bounded Data: $\ln n$ Regret and Almost Sure $\ln\ln n$
   Regret", arXiv:2604.20172 (v3), https://arxiv.org/abs/2604.20172v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20172.RobbinsLargeDrift
public import PaperLib.InformationTheory.KullbackLeibler.BoundedMeanProjection
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.StrongLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Honda–Takemura Interior Dual Formula, Weak Continuity, and Empirical KL-inf Convergence

Establishes the unified interior Honda–Takemura dual supremum representation of
`(InformationTheory.klInfEq p m₀).toReal` over `betIntervalInterior m₀`, the exact finite-sample
identity linking `Real.log (optimalWealth X m₀ n)` to the empirical `klInfEq` projection, weak
continuity of `Q ↦ (klInfEq (Q : Measure ℝ) m₀).toReal` on `[0, 1]`-supported probability
measures, and almost-sure empirical convergence under `Measure.infinitePi` (`arXiv:2604.20172v3`).

## Main declarations

* Interior Honda–Takemura duality and Pinsker positivity:
  `klInfEq_eq_zero_of_integral_eq`, `toReal_klInfEq_eq_zero_of_integral_eq`,
  `two_mul_sq_sub_le_toReal_klInfEq`, `toReal_klInfEq_pos_of_integral_ne`,
  `toReal_klInfEq_eq_sSup_betIntervalInterior`.
* Empirical hindsight log-wealth identity:
  `probMeasuresOnIcc`, `probMeasuresOnIcc_def`, `mem_probMeasuresOnIcc_iff`,
  `empiricalMeasure_mem_probMeasuresOnIcc`,
  `log_optimalWealth_eq_mul_toReal_klInfEq_empiricalMeasure`.
* Weak continuity and almost-sure empirical convergence:
  `continuousOn_toReal_klInfEq`, `ae_tendsto_empiricalMeasure_of_infinitePi`,
  `ae_tendsto_toReal_klInfEq_empiricalMeasure`,
  `ae_tendsto_toReal_klInfEq_empiricalMeasure_sub_one`.

## Source correspondence (`Bounded_CR_content_revised.tex`)

* Section 2 (`\label{eq:klinf}`, lines 79–85): `klInfEq_eq_zero_of_integral_eq`,
  `toReal_klInfEq_eq_zero_of_integral_eq`, `toReal_klInfEq_eq_sSup_betIntervalInterior`,
  `continuousOn_toReal_klInfEq`, `ae_tendsto_empiricalMeasure_of_infinitePi`, and
  `ae_tendsto_toReal_klInfEq_empiricalMeasure`.
* Section 5 (`\label{sec:growthrate}`, lines 239–254):
  `log_optimalWealth_eq_mul_toReal_klInfEq_empiricalMeasure`.
-/

public section

namespace Papers.arxiv_2604_20172

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Unified interior Honda–Takemura dual supremum formula -/

private lemma integrable_id_of_ae_mem_Icc {p : Measure ℝ} [IsFiniteMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : ℝ ↦ x) p := by
  refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [hp] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

private lemma integrable_log_one_sub_of_interior {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m₀ lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hlam : lam ∈ betIntervalInterior m₀) :
    Integrable (fun x : ℝ ↦ Real.log (1 - lam * (x - m₀))) p := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.log (1 - lam * (x - m₀))) (Set.Icc 0 1) :=
    ContinuousOn.log (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const))) fun x hx ↦
      (one_sub_mul_pos_of_interior hm0 hm1 hlam hx).ne'
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) C ?_
  filter_upwards [hp] with x hx
  exact hC x hx

private lemma integral_log_one_sub_le_neg_mul {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m₀ lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hlam : lam ∈ betIntervalInterior m₀) :
    ∫ x, Real.log (1 - lam * (x - m₀)) ∂p ≤ -lam * (∫ x, x ∂p - m₀) := by
  have hint_log := integrable_log_one_sub_of_interior hp hm0 hm1 hlam
  have hint_id := integrable_id_of_ae_mem_Icc hp
  have hint_lin : Integrable (fun x : ℝ ↦ -(lam * (x - m₀))) p :=
    ((hint_id.sub (integrable_const m₀)).const_mul lam).neg
  have hle : ∫ x, Real.log (1 - lam * (x - m₀)) ∂p ≤ ∫ x, -(lam * (x - m₀)) ∂p := by
    refine integral_mono_ae hint_log hint_lin ?_
    filter_upwards [hp] with x hx
    exact log_one_sub_le (sub_pos.mp (one_sub_mul_pos_of_interior hm0 hm1 hlam hx))
  have hrhs : ∫ x, -(lam * (x - m₀)) ∂p = -lam * (∫ x, x ∂p - m₀) := by
    have heq : (fun x : ℝ ↦ -(lam * (x - m₀))) = fun x ↦ (-lam) * (x - m₀) := by ext x; ring
    rw [heq, integral_const_mul, integral_sub hint_id (integrable_const m₀), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  exact hle.trans_eq hrhs

private lemma bddAbove_klDual_betIntervalInterior {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    BddAbove ((fun lam ↦ ∫ x, Real.log (1 - lam * (x - m₀)) ∂p) '' betIntervalInterior m₀) := by
  have hbl := betaLow_pos hm0 hm1
  refine ⟨1 / betaLow m₀, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  have h1 := integral_log_one_sub_le_neg_mul hp hm0 hm1 hlam
  have hμ_lo : 0 ≤ ∫ x, x ∂p := integral_nonneg_of_ae (hp.mono fun _ hx ↦ hx.1)
  have hμ_hi : ∫ x, x ∂p ≤ 1 := by
    calc ∫ x, x ∂p ≤ ∫ _, (1 : ℝ) ∂p :=
          integral_mono_ae (integrable_id_of_ae_mem_Icc hp) (integrable_const 1)
            (hp.mono fun _ hx ↦ hx.2)
      _ = 1 := by simp
  have habs_μ : |∫ x, x ∂p - m₀| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_lam : |lam| ≤ 1 / betaLow m₀ := by
    rw [mem_betIntervalInterior_iff] at hlam
    refine abs_le.mpr ⟨?_, ?_⟩
    · have := one_div_le_one_div_of_le hbl (betaLow_le_left m₀)
      linarith [hlam.1]
    · have := one_div_le_one_div_of_le hbl (betaLow_le_one_sub m₀)
      linarith [hlam.2]
  calc ∫ x, Real.log (1 - lam * (x - m₀)) ∂p
      ≤ -lam * (∫ x, x ∂p - m₀) := h1
    _ ≤ |-lam * (∫ x, x ∂p - m₀)| := le_abs_self _
    _ = |lam| * |∫ x, x ∂p - m₀| := by rw [abs_mul, abs_neg]
    _ ≤ (1 / betaLow m₀) * 1 :=
      mul_le_mul habs_lam habs_μ (abs_nonneg _) (one_div_nonneg.mpr hbl.le)
    _ = 1 / betaLow m₀ := mul_one _

/-- If `p` is a probability measure supported on `[0, 1]` with mean `m₀`, then its
equality-constrained Kullback–Leibler projection `klInfEq p m₀` vanishes. -/
theorem klInfEq_eq_zero_of_integral_eq {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m₀ : ℝ} (hm : ∫ x, x ∂p = m₀) :
    klInfEq p m₀ = 0 :=
  le_antisymm ((klInfEq_le_klDiv hp hm).trans_eq (klDiv_self p)) zero_le

/-- Real-valued vanishing of `(klInfEq p m₀).toReal` when `∫ x, x ∂p = m₀`, together with
attainment of the zero dual value at `lam = 0`. -/
theorem toReal_klInfEq_eq_zero_of_integral_eq {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m₀ : ℝ} (hm : ∫ x, x ∂p = m₀) :
    (klInfEq p m₀).toReal = 0 ∧
      ∫ x, Real.log (1 - (0 : ℝ) * (x - m₀)) ∂p = 0 := by
  rw [klInfEq_eq_zero_of_integral_eq hp hm]
  simp

/-- Pinsker lower bound `2 * (∫ x, x ∂p - m₀) ^ 2 ≤ (klInfEq p m₀).toReal` for any probability
measure `p` supported on `[0, 1]` and `m₀ ∈ (0, 1)`. -/
theorem two_mul_sq_sub_le_toReal_klInfEq {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    2 * (∫ x, x ∂p - m₀) ^ 2 ≤ (klInfEq p m₀).toReal := by
  have hfin : klInfEq p m₀ ≠ ⊤ := klInfEq_ne_top_of_mem_Ioo hp ⟨hm0, hm1⟩
  have hle : ENNReal.ofReal (2 * (∫ x, x ∂p - m₀) ^ 2) ≤ klInfEq p m₀ := by
    rcases le_total (∫ x, x ∂p) m₀ with hμ | hμ
    · rw [show (∫ x, x ∂p - m₀) ^ 2 = (m₀ - ∫ x, x ∂p) ^ 2 by ring]
      exact (ofReal_two_mul_sq_sub_le_klInfGe hp hμ).trans (klInfGe_le_klInfEq p m₀)
    · exact (ofReal_two_mul_sq_sub_le_klInfLe hp hμ).trans (klInfLe_le_klInfEq p m₀)
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle

/-- Strict positivity of `(klInfEq p m₀).toReal` whenever `m₀ ∈ (0, 1)` and `∫ x, x ∂p ≠ m₀`. -/
theorem toReal_klInfEq_pos_of_integral_ne {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hne : ∫ x, x ∂p ≠ m₀) :
    0 < (klInfEq p m₀).toReal := by
  have hpos : 0 < 2 * (∫ x, x ∂p - m₀) ^ 2 :=
    mul_pos two_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  exact hpos.trans_le (two_mul_sq_sub_le_toReal_klInfEq hp hm0 hm1)

/-- Unified interior Honda–Takemura dual supremum representation of `(klInfEq p m₀).toReal` over
`betIntervalInterior m₀ = (-1 / m₀, 1 / (1 - m₀))` for any probability measure `p` supported on
`[0, 1]` and `m₀ ∈ (0, 1)`. -/
theorem toReal_klInfEq_eq_sSup_betIntervalInterior {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    (klInfEq p m₀).toReal =
      sSup ((fun lam ↦ ∫ x, Real.log (1 - lam * (x - m₀)) ∂p) '' betIntervalInterior m₀) := by
  let g : ℝ → ℝ := fun lam ↦ ∫ x, Real.log (1 - lam * (x - m₀)) ∂p
  have hg0 : g 0 = 0 := by simp [g]
  have h0_int : (0 : ℝ) ∈ betIntervalInterior m₀ := zero_mem_betIntervalInterior hm0 hm1
  have hbdd := bddAbove_klDual_betIntervalInterior hp hm0 hm1
  have hne_img : (g '' betIntervalInterior m₀).Nonempty := ⟨g 0, 0, h0_int, rfl⟩
  rcases lt_trichotomy (∫ x, x ∂p) m₀ with hlt | heq | hgt
  · rw [klInfEq_eq_ofReal_klDualSup hp hlt hm1, ENNReal.toReal_ofReal (klDualSup_nonneg hp hm1),
      klDualSup_def]
    have hobj_eq : ∀ lam : ℝ, klDualObj p m₀ lam = g lam := fun lam ↦ by
      rw [klDualObj_def]
      congr 1; ext x; ring_nf
    have himg_eq : klDualObj p m₀ '' Set.Ico 0 (1 / (1 - m₀)) =
        g '' Set.Ico 0 (1 / (1 - m₀)) := by
      ext y; simp [hobj_eq]
    rw [himg_eq]
    have hsub : Set.Ico (0 : ℝ) (1 / (1 - m₀)) ⊆ betIntervalInterior m₀ := fun t ht ↦
      ⟨(neg_lt_zero.mpr (one_div_pos.mpr hm0)).trans_le ht.1, ht.2⟩
    have h0_Ico : (0 : ℝ) ∈ Set.Ico 0 (1 / (1 - m₀)) :=
      ⟨le_rfl, one_div_pos.mpr (sub_pos.mpr hm1)⟩
    have h0_le : 0 ≤ sSup (g '' Set.Ico 0 (1 / (1 - m₀))) := by
      calc (0 : ℝ) = g 0 := hg0.symm
        _ ≤ sSup (g '' Set.Ico 0 (1 / (1 - m₀))) :=
          le_csSup (hbdd.mono (Set.image_mono hsub)) ⟨0, h0_Ico, rfl⟩
    refine le_antisymm (csSup_le_csSup hbdd ⟨g 0, 0, h0_Ico, rfl⟩ (Set.image_mono hsub)) ?_
    refine csSup_le hne_img ?_
    rintro _ ⟨lam, hlam, rfl⟩
    rcases le_or_gt 0 lam with h0l | hl0
    · exact le_csSup (hbdd.mono (Set.image_mono hsub)) ⟨lam, ⟨h0l, hlam.2⟩, rfl⟩
    · have hle0 : g lam ≤ 0 :=
        (integral_log_one_sub_le_neg_mul hp hm0 hm1 hlam).trans (by nlinarith)
      exact hle0.trans h0_le
  · rw [(toReal_klInfEq_eq_zero_of_integral_eq hp heq).1]
    have h0_le : 0 ≤ sSup (g '' betIntervalInterior m₀) := by
      calc (0 : ℝ) = g 0 := hg0.symm
        _ ≤ sSup (g '' betIntervalInterior m₀) := le_csSup hbdd ⟨0, h0_int, rfl⟩
    refine le_antisymm h0_le ?_
    refine csSup_le hne_img ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact (integral_log_one_sub_le_neg_mul hp hm0 hm1 hlam).trans (by rw [heq]; ring_nf; rfl)
  · rw [(klInfLe_eq_ofReal_klDualSup_neg hp hm0 hgt).2]
    have hsub_neg : Set.Ioc (-(1 / m₀)) 0 ⊆ betIntervalInterior m₀ := fun t ht ↦
      ⟨ht.1, ht.2.trans_lt (one_div_pos.mpr (sub_pos.mpr hm1))⟩
    have h0_Ioc : (0 : ℝ) ∈ Set.Ioc (-(1 / m₀)) 0 :=
      ⟨neg_lt_zero.mpr (one_div_pos.mpr hm0), le_rfl⟩
    have himg_neg :
        ((fun t ↦ ∫ x, Real.log (1 + t * (x - m₀)) ∂p) '' Set.Ico 0 (1 / m₀)) =
          g '' Set.Ioc (-(1 / m₀)) 0 := by
      ext y
      simp only [Set.mem_image, Set.mem_Ico, Set.mem_Ioc]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨-t, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only [g]; congr 1; ext x; ring_nf
      · rintro ⟨lam, ⟨hl1, hl2⟩, rfl⟩
        refine ⟨-lam, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only [g]; congr 1; ext x; ring_nf
    rw [himg_neg]
    have hbdd_neg : BddAbove (g '' Set.Ioc (-(1 / m₀)) 0) :=
      hbdd.mono (Set.image_mono hsub_neg)
    have hsup_nn : 0 ≤ sSup (g '' Set.Ioc (-(1 / m₀)) 0) := by
      calc (0 : ℝ) = g 0 := hg0.symm
        _ ≤ sSup (g '' Set.Ioc (-(1 / m₀)) 0) := le_csSup hbdd_neg ⟨0, h0_Ioc, rfl⟩
    rw [ENNReal.toReal_ofReal hsup_nn]
    refine le_antisymm (csSup_le_csSup hbdd ⟨g 0, 0, h0_Ioc, rfl⟩ (Set.image_mono hsub_neg)) ?_
    refine csSup_le hne_img ?_
    rintro _ ⟨lam, hlam, rfl⟩
    rcases le_or_gt lam 0 with hl0 | h0l
    · exact le_csSup hbdd_neg ⟨lam, ⟨hlam.1, hl0⟩, rfl⟩
    · have hle0 : g lam ≤ 0 :=
        (integral_log_one_sub_le_neg_mul hp hm0 hm1 hlam).trans (by nlinarith)
      exact hle0.trans hsup_nn

/-! ### Empirical probability measures on `[0, 1]` and hindsight log-wealth identity -/

/-- Set of Borel probability measures on `ℝ` supported almost everywhere in `[0, 1]`. -/
@[expose]
def probMeasuresOnIcc : Set (ProbabilityMeasure ℝ) :=
  {Q : ProbabilityMeasure ℝ | ∀ᵐ x ∂(Q : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `probMeasuresOnIcc`. -/
theorem probMeasuresOnIcc_def :
    probMeasuresOnIcc =
      {Q : ProbabilityMeasure ℝ | ∀ᵐ x ∂(Q : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization for `probMeasuresOnIcc`. -/
theorem mem_probMeasuresOnIcc_iff {Q : ProbabilityMeasure ℝ} :
    Q ∈ probMeasuresOnIcc ↔ ∀ᵐ x ∂(Q : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Equivalent characterization of `probMeasuresOnIcc` via vanishing outer mass `(Icc 0 1)ᶜ`. -/
theorem mem_probMeasuresOnIcc_iff_compl_zero {Q : ProbabilityMeasure ℝ} :
    Q ∈ probMeasuresOnIcc ↔ (Q : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [mem_probMeasuresOnIcc_iff, ae_iff]; rfl

/-- Every finite-sample empirical probability measure of `[0, 1]`-valued observations belongs to
`probMeasuresOnIcc`. -/
theorem empiricalMeasure_mem_probMeasuresOnIcc {X : ℕ → ℝ} {k : ℕ}
    (hX : ∀ i < k + 1, X i ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.Probability.empiricalMeasure X k ∈ probMeasuresOnIcc := by
  rw [mem_probMeasuresOnIcc_iff_compl_zero,
    TauCeti.Probability.empiricalMeasure_apply measurableSet_Icc.compl]
  have hsum : ∑ i ∈ Finset.range (k + 1), (Set.Icc (0 : ℝ) 1)ᶜ.indicator (1 : ℝ → ℝ≥0∞) (X i) =
      0 :=
    Finset.sum_eq_zero fun i hi ↦
      Set.indicator_of_notMem (by simp [hX i (Finset.mem_range.mp hi)]) _
  rw [hsum, mul_zero]

/-- Exact finite-sample duality identity: for `n ≥ 1`, `m₀ ∈ (0, 1)`, and `X_0, ..., X_{n-1}` in
`[0, 1]`, the hindsight-optimal log-wealth equals `n` times the empirical `klInfEq` projection at
`m₀`. -/
theorem log_optimalWealth_eq_mul_toReal_klInfEq_empiricalMeasure {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    Real.log (optimalWealth X m₀ n) =
      (n : ℝ) *
        (klInfEq (TauCeti.Probability.empiricalMeasure X (n - 1) : Measure ℝ) m₀).toReal := by
  have hn_sub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set Qhat : ProbabilityMeasure ℝ := TauCeti.Probability.empiricalMeasure X (n - 1)
  have hQhat : Qhat ∈ probMeasuresOnIcc :=
    empiricalMeasure_mem_probMeasuresOnIcc (by rwa [hn_sub])
  rw [toReal_klInfEq_eq_sSup_betIntervalInterior hQhat hm0 hm1]
  have hint_emp : ∀ lam ∈ betIntervalInterior m₀,
      ∫ x, Real.log (1 - lam * (x - m₀)) ∂(Qhat : Measure ℝ) =
        Real.log (singleBetWealth X m₀ lam n) / (n : ℝ) := fun lam hlam ↦ by
    have hmeas : StronglyMeasurable (fun x : ℝ ↦ Real.log (1 - lam * (x - m₀))) :=
      (Measurable.log (measurable_const.sub
        (measurable_const.mul (measurable_id.sub measurable_const)))).stronglyMeasurable
    rw [TauCeti.Probability.integral_empiricalMeasure hmeas, hn_sub, smul_eq_mul, inv_mul_eq_div,
      log_singleBetWealth_eq_sum fun i hi ↦ one_sub_mul_pos_of_interior hm0 hm1 hlam (hX i hi)]
  have himg_eq :
      ((fun lam ↦ ∫ x, Real.log (1 - lam * (x - m₀)) ∂(Qhat : Measure ℝ)) ''
          betIntervalInterior m₀) =
        ((fun lam ↦ Real.log (singleBetWealth X m₀ lam n) / (n : ℝ)) ''
          betIntervalInterior m₀) :=
    Set.image_congr hint_emp
  rw [himg_eq]
  suffices hsSup :
      sSup ((fun lam ↦ Real.log (singleBetWealth X m₀ lam n) / (n : ℝ)) ''
        betIntervalInterior m₀) = Real.log (optimalWealth X m₀ n) / (n : ℝ) by
    rw [hsSup, mul_div_cancel₀ _ hn_pos.ne']
  have hbdd : BddAbove ((fun lam ↦ Real.log (singleBetWealth X m₀ lam n) / (n : ℝ)) ''
      betIntervalInterior m₀) := by
    refine ⟨Real.log (optimalWealth X m₀ n) / (n : ℝ), ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (singleBetWealth_pos_of_interior hm0 hm1 hX hlam)
        (singleBetWealth_le_optimalWealth (betIntervalInterior_subset_betInterval m₀ hlam)))
      hn_pos.le
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, zero_mem_betIntervalInterior hm0 hm1, by simp⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (singleBetWealth_pos_of_interior hm0 hm1 hX hlam)
        (singleBetWealth_le_optimalWealth (betIntervalInterior_subset_betInterval m₀ hlam)))
      hn_pos.le
  · set lamStar := optimalBet X m₀ n
    have hmem : lamStar ∈ betInterval m₀ := optimalBet_mem hm0 hm1 n
    let seq : ℕ → ℝ := fun k ↦ ((k : ℝ) / ((k : ℝ) + 1)) * lamStar
    have hseq_int : ∀ k : ℕ, seq k ∈ betIntervalInterior m₀ := fun k ↦ by
      have hk0 : 0 ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
      have hk1 : (k : ℝ) / ((k : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      rw [mem_betInterval_iff] at hmem
      rw [mem_betIntervalInterior_iff]
      rcases le_or_gt 0 lamStar with h0l | hl0
      · refine ⟨(neg_lt_zero.mpr (one_div_pos.mpr hm0)).trans_le (mul_nonneg hk0 h0l), ?_⟩
        calc ((k : ℝ) / ((k : ℝ) + 1)) * lamStar
            ≤ ((k : ℝ) / ((k : ℝ) + 1)) * (1 / (1 - m₀)) := mul_le_mul_of_nonneg_left hmem.2 hk0
          _ < 1 * (1 / (1 - m₀)) :=
            mul_lt_mul_of_pos_right hk1 (one_div_pos.mpr (sub_pos.mpr hm1))
          _ = 1 / (1 - m₀) := one_mul _
      · refine ⟨?_, (mul_nonpos_of_nonneg_of_nonpos hk0 hl0.le).trans_lt
            (one_div_pos.mpr (sub_pos.mpr hm1))⟩
        have hneg : -lamStar ≤ 1 / m₀ := by linarith [hmem.1]
        have hlt : ((k : ℝ) / ((k : ℝ) + 1)) * (-lamStar) < 1 / m₀ :=
          (mul_le_mul_of_nonneg_left hneg hk0).trans_lt
            ((mul_lt_mul_of_pos_right hk1 (one_div_pos.mpr hm0)).trans_eq (one_mul _))
        linarith
    have hratio : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [sub_zero] at h1
      refine h1.congr fun k ↦ ?_
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk]; ring
    have hseq_lim : Tendsto seq atTop (𝓝 lamStar) := by
      simpa [seq, one_mul] using hratio.mul_const lamStar
    have hw_lim : Tendsto (fun k : ℕ ↦ singleBetWealth X m₀ (seq k) n) atTop
        (𝓝 (optimalWealth X m₀ n)) := by
      rw [← singleBetWealth_optimalBet_eq hm0 hm1 n]
      exact ((continuous_singleBetWealth X m₀ n).tendsto lamStar).comp hseq_lim
    have hlog_lim : Tendsto
        (fun k : ℕ ↦ Real.log (singleBetWealth X m₀ (seq k) n) / (n : ℝ)) atTop
        (𝓝 (Real.log (optimalWealth X m₀ n) / (n : ℝ))) :=
      ((Real.continuousAt_log (optimalWealth_pos hm0 hm1 n).ne').tendsto.comp hw_lim).div_const _
    exact le_of_tendsto hlog_lim (Eventually.of_forall fun k ↦
      le_csSup hbdd ⟨seq k, hseq_int k, rfl⟩)

/-! ### Weak continuity of `klInfEq` on `probMeasuresOnIcc` -/

private def clampIcc (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma clampIcc_mem_Icc (x : ℝ) : clampIcc x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

private lemma clampIcc_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clampIcc x = x := by
  simp [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

private lemma continuous_clampIcc : Continuous clampIcc :=
  continuous_const.max (continuous_const.min continuous_id)

private noncomputable def klClampedBCF {m₀ lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hlam : lam ∈ betIntervalInterior m₀) : BoundedContinuousFunction ℝ ℝ :=
  let g : ℝ → ℝ := fun x ↦ Real.log (1 - lam * (clampIcc x - m₀))
  let M : ℝ := max |Real.log (1 + lam * m₀)| |Real.log (1 - lam * (1 - m₀))|
  BoundedContinuousFunction.mkOfBound
    ⟨g, Continuous.log (continuous_const.sub (continuous_const.mul
      (continuous_clampIcc.sub continuous_const))) fun x ↦
        (one_sub_mul_pos_of_interior hm0 hm1 hlam (clampIcc_mem_Icc x)).ne'⟩
    (2 * M)
    (fun x y ↦ by
      have hbound : ∀ z : ℝ, |g z| ≤ M := fun z ↦ by
        have hz := clampIcc_mem_Icc z
        have hpos := one_sub_mul_pos_of_interior hm0 hm1 hlam hz
        have h0_pos := one_sub_mul_pos_of_interior hm0 hm1 hlam ⟨le_rfl, zero_le_one⟩
        have h1_pos := one_sub_mul_pos_of_interior hm0 hm1 hlam ⟨zero_le_one, le_rfl⟩
        have h0_pos' : 0 < 1 + lam * m₀ := by linarith
        rcases le_or_gt 0 lam with h0l | hl0
        · have hlo : Real.log (1 - lam * (1 - m₀)) ≤ g z :=
            Real.log_le_log h1_pos (by nlinarith [hz.2])
          have hhi : g z ≤ Real.log (1 + lam * m₀) :=
            Real.log_le_log hpos (by nlinarith [hz.1])
          exact abs_le.mpr
            ⟨by linarith [neg_abs_le (Real.log (1 - lam * (1 - m₀))),
                le_max_right |Real.log (1 + lam * m₀)| |Real.log (1 - lam * (1 - m₀))|],
             by linarith [le_abs_self (Real.log (1 + lam * m₀)),
                le_max_left |Real.log (1 + lam * m₀)| |Real.log (1 - lam * (1 - m₀))|]⟩
        · have hlo : Real.log (1 + lam * m₀) ≤ g z :=
            Real.log_le_log h0_pos' (by nlinarith [hz.1])
          have hhi : g z ≤ Real.log (1 - lam * (1 - m₀)) :=
            Real.log_le_log hpos (by nlinarith [hz.2])
          exact abs_le.mpr
            ⟨by linarith [neg_abs_le (Real.log (1 + lam * m₀)),
                le_max_left |Real.log (1 + lam * m₀)| |Real.log (1 - lam * (1 - m₀))|],
             by linarith [le_abs_self (Real.log (1 - lam * (1 - m₀))),
                le_max_right |Real.log (1 + lam * m₀)| |Real.log (1 - lam * (1 - m₀))|]⟩
      change dist (g x) (g y) ≤ 2 * M
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [hbound x, hbound y]))

private lemma integral_klClampedBCF_eq {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ probMeasuresOnIcc)
    {m₀ lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hlam : lam ∈ betIntervalInterior m₀) :
    ∫ x, (klClampedBCF hm0 hm1 hlam : ℝ → ℝ) x ∂(Q : Measure ℝ) =
      ∫ x, Real.log (1 - lam * (x - m₀)) ∂(Q : Measure ℝ) := by
  refine integral_congr_ae ?_
  filter_upwards [hQ] with x hx
  simp [klClampedBCF, clampIcc_of_mem_Icc hx]

private lemma continuous_integral_bcf (f : BoundedContinuousFunction ℝ ℝ) :
    Continuous (fun Q : ProbabilityMeasure ℝ ↦ ∫ x, (f : ℝ → ℝ) x ∂(Q : Measure ℝ)) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id f

private lemma scaled_bet_mem_and_floor {m₀ δ μ x : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hμ : μ ∈ Set.Icc (-((1 - δ) / m₀)) ((1 - δ) / (1 - m₀))) :
    μ ∈ betIntervalInterior m₀ ∧ δ ≤ 1 - μ * (clampIcc x - m₀) := by
  have hy := clampIcc_mem_Icc x
  have h1m : 0 < 1 - m₀ := sub_pos.mpr hm1
  have hlo : -(1 / m₀) < -((1 - δ) / m₀) :=
    neg_lt_neg ((div_lt_div_iff_of_pos_right hm0).mpr (by linarith))
  have hhi : (1 - δ) / (1 - m₀) < 1 / (1 - m₀) :=
    (div_lt_div_iff_of_pos_right h1m).mpr (by linarith)
  refine ⟨⟨hlo.trans_le hμ.1, hμ.2.trans_lt hhi⟩, ?_⟩
  rcases le_or_gt 0 μ with h0μ | hμ0
  · rcases le_total 0 (clampIcc x - m₀) with hxm | hxm
    · have h1 : μ * (clampIcc x - m₀) ≤ ((1 - δ) / (1 - m₀)) * (1 - m₀) :=
        mul_le_mul hμ.2 (by linarith [hy.2]) hxm (by positivity)
      rw [div_mul_cancel₀ _ h1m.ne'] at h1
      linarith
    · have : μ * (clampIcc x - m₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0μ hxm
      linarith
  · rcases le_total (clampIcc x - m₀) 0 with hxm | hxm
    · have hneg : -μ ≤ (1 - δ) / m₀ := by linarith [hμ.1]
      have h1 : (-μ) * (m₀ - clampIcc x) ≤ ((1 - δ) / m₀) * m₀ :=
        mul_le_mul hneg (by linarith [hy.1]) (by linarith) (by positivity)
      rw [div_mul_cancel₀ _ hm0.ne'] at h1
      linarith
    · have : μ * (clampIcc x - m₀) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hμ0.le hxm
      linarith

private lemma abs_log_sub_log_le_of_ge {δ a b : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / δ := by
  have ha0 : 0 < a := hδ.trans_le ha
  have hb0 : 0 < b := hδ.trans_le hb
  rcases le_total b a with hba | hab
  · have hnn : 0 ≤ Real.log a - Real.log b := sub_nonneg.mpr (Real.log_le_log hb0 hba)
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hba), ← Real.log_div ha0.ne' hb0.ne']
    calc Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
      _ = (a - b) / b := by field_simp [hb0.ne']
      _ ≤ (a - b) / δ := div_le_div_of_nonneg_left (sub_nonneg.mpr hba) hδ hb
  · have hnp : Real.log a - Real.log b ≤ 0 := sub_nonpos.mpr (Real.log_le_log ha0 hab)
    rw [abs_of_nonpos hnp, neg_sub, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub,
      ← Real.log_div hb0.ne' ha0.ne']
    calc Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
      _ = (b - a) / a := by field_simp [ha0.ne']
      _ ≤ (b - a) / δ := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hδ ha

/-- Weak continuity of `Q ↦ (klInfEq (Q : Measure ℝ) m₀).toReal` on `probMeasuresOnIcc` for
`m₀ ∈ (0, 1)`. -/
theorem continuousOn_toReal_klInfEq {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    ContinuousOn (fun Q : ProbabilityMeasure ℝ ↦ (klInfEq (Q : Measure ℝ) m₀).toReal)
      probMeasuresOnIcc := by
  let F : ProbabilityMeasure ℝ → ℝ := fun Q ↦ (klInfEq (Q : Measure ℝ) m₀).toReal
  intro Q hQ
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  have h0_int : (0 : ℝ) ∈ betIntervalInterior m₀ := zero_mem_betIntervalInterior hm0 hm1
  have hFQ_eq := toReal_klInfEq_eq_sSup_betIntervalInterior hQ hm0 hm1
  have hne_Q :
      ((fun lam ↦ ∫ x, Real.log (1 - lam * (x - m₀)) ∂(Q : Measure ℝ)) ''
        betIntervalInterior m₀).Nonempty := ⟨0, 0, h0_int, by simp⟩
  obtain ⟨y₀, ⟨lam₀, hlam₀, rfl⟩, hlam₀_gt⟩ := exists_lt_of_lt_csSup hne_Q
    (show F Q - ε / 2 < _ by rw [← hFQ_eq]; linarith)
  have hlsc : ∀ᶠ Q' : ProbabilityMeasure ℝ in 𝓝[probMeasuresOnIcc] Q, F Q - ε < F Q' := by
    have hcont0 := (continuous_integral_bcf (klClampedBCF hm0 hm1 hlam₀)).continuousWithinAt
      (s := probMeasuresOnIcc) (x := Q)
    filter_upwards [self_mem_nhdsWithin,
      (Metric.tendsto_nhds.mp hcont0) (ε / 2) (by positivity)] with Q' hQ' hdist
    rw [Real.dist_eq, integral_klClampedBCF_eq hQ' hm0 hm1 hlam₀,
      integral_klClampedBCF_eq hQ hm0 hm1 hlam₀] at hdist
    have hle_sup : ∫ x, Real.log (1 - lam₀ * (x - m₀)) ∂(Q' : Measure ℝ) ≤ F Q' := by
      rw [show F Q' = _ from toReal_klInfEq_eq_sSup_betIntervalInterior hQ' hm0 hm1]
      exact le_csSup (bddAbove_klDual_betIntervalInterior hQ' hm0 hm1) ⟨lam₀, hlam₀, rfl⟩
    linarith [(abs_lt.mp hdist).1]
  set δ : ℝ := min (1 / 2) (ε / 8)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ1 : δ < 1 := hδ_half.trans_lt (by norm_num)
  have hneg_log_δ : -Real.log (1 - δ) ≤ ε / 4 := by
    have h1 : 1 - (1 - δ)⁻¹ ≤ Real.log (1 - δ) :=
      Real.one_sub_inv_le_log_of_pos (by linarith)
    have h2 : (1 - δ)⁻¹ - 1 ≤ 2 * δ := by
      rw [inv_eq_one_div, div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      nlinarith
    have h3 : δ ≤ ε / 8 := min_le_right _ _
    linarith
  set K : Set ℝ := Set.Icc (-((1 - δ) / m₀)) ((1 - δ) / (1 - m₀))
  have hr_pos : 0 < (ε / 4) * δ := by positivity
  obtain ⟨T, hTK, hTcov⟩ := isCompact_Icc.elim_nhds_subcover (s := K)
    (fun μ ↦ Metric.ball μ ((ε / 4) * δ)) fun μ _ ↦ Metric.ball_mem_nhds μ hr_pos
  have hT_ev : ∀ᶠ Q' : ProbabilityMeasure ℝ in 𝓝[probMeasuresOnIcc] Q,
      ∀ μ (hμ : μ ∈ T), ∫ x, (klClampedBCF hm0 hm1
        (scaled_bet_mem_and_floor (x := 0) hm0 hm1 hδ0 hδ1 (hTK μ hμ)).1 : ℝ → ℝ) x
        ∂(Q' : Measure ℝ) < F Q + ε / 4 := by
    let p : ℝ → ProbabilityMeasure ℝ → Prop := fun μ Q' ↦
      if hμ : μ ∈ T then
        ∫ x, (klClampedBCF hm0 hm1
          (scaled_bet_mem_and_floor (x := 0) hm0 hm1 hδ0 hδ1 (hTK μ hμ)).1 : ℝ → ℝ) x
          ∂(Q' : Measure ℝ) < F Q + ε / 4
      else True
    suffices h : ∀ᶠ Q' : ProbabilityMeasure ℝ in 𝓝[probMeasuresOnIcc] Q, ∀ μ ∈ T, p μ Q' from
      h.mono fun Q' hQ' μ hμ ↦ by simpa [p, hμ] using hQ' μ hμ
    rw [Finset.eventually_all]
    intro μ hμT
    simp only [p, hμT, ↓reduceDIte]
    have hμ_int := (scaled_bet_mem_and_floor (x := 0) hm0 hm1 hδ0 hδ1 (hTK μ hμT)).1
    have hcont_μ := (continuous_integral_bcf (klClampedBCF hm0 hm1 hμ_int)).continuousWithinAt
      (s := probMeasuresOnIcc) (x := Q)
    filter_upwards [(Metric.tendsto_nhds.mp hcont_μ) (ε / 4) (by positivity)] with Q' hdist
    rw [Real.dist_eq, integral_klClampedBCF_eq hQ hm0 hm1 hμ_int] at hdist
    have hle_FQ : ∫ x, Real.log (1 - μ * (x - m₀)) ∂(Q : Measure ℝ) ≤ F Q := by
      dsimp only [F]; rw [hFQ_eq]
      exact le_csSup (bddAbove_klDual_betIntervalInterior hQ hm0 hm1) ⟨μ, hμ_int, rfl⟩
    linarith [(abs_lt.mp hdist).2]
  have husc : ∀ᶠ Q' : ProbabilityMeasure ℝ in 𝓝[probMeasuresOnIcc] Q, F Q' < F Q + ε := by
    filter_upwards [self_mem_nhdsWithin, hT_ev] with Q' hQ' hQ'T
    have hle_sup : F Q' ≤ F Q + (3 / 4) * ε := by
      rw [show F Q' = _ from toReal_klInfEq_eq_sSup_betIntervalInterior hQ' hm0 hm1]
      refine csSup_le ⟨0, 0, h0_int, by simp⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩
      set μ : ℝ := (1 - δ) * lam
      have hμK : μ ∈ K := by
        rw [mem_betIntervalInterior_iff] at hlam
        refine ⟨?_, ?_⟩
        · have hmul := mul_le_mul_of_nonneg_left hlam.1.le (by linarith : 0 ≤ 1 - δ)
          linarith [show (1 - δ) * -(1 / m₀) = -((1 - δ) / m₀) by ring]
        · have hmul := mul_le_mul_of_nonneg_left hlam.2.le (by linarith : 0 ≤ 1 - δ)
          linarith [show (1 - δ) * (1 / (1 - m₀)) = (1 - δ) / (1 - m₀) by ring]
      have hμ_int := (scaled_bet_mem_and_floor (x := 0) hm0 hm1 hδ0 hδ1 hμK).1
      have hscale : ∫ x, Real.log (1 - lam * (x - m₀)) ∂(Q' : Measure ℝ) ≤
          ∫ x, (klClampedBCF hm0 hm1 hμ_int : ℝ → ℝ) x ∂(Q' : Measure ℝ) - Real.log (1 - δ) := by
        rw [integral_klClampedBCF_eq hQ' hm0 hm1 hμ_int]
        have hint1 := integrable_log_one_sub_of_interior hQ' hm0 hm1 hlam
        have hint2 := (integrable_log_one_sub_of_interior hQ' hm0 hm1 hμ_int).sub
          (integrable_const (Real.log (1 - δ)))
        have hmono : ∫ x, Real.log (1 - lam * (x - m₀)) ∂(Q' : Measure ℝ) ≤
            ∫ x, (Real.log (1 - μ * (x - m₀)) - Real.log (1 - δ)) ∂(Q' : Measure ℝ) := by
          refine integral_mono_ae hint1 hint2 ?_
          filter_upwards [hQ'] with x hx
          have hpos_lam := one_sub_mul_pos_of_interior hm0 hm1 hlam hx
          have hpos_δ : 0 < 1 - δ := by linarith
          have hle_arg : (1 - δ) * (1 - lam * (x - m₀)) ≤ 1 - μ * (x - m₀) := by
            dsimp only [μ]; linarith
          have hlog := Real.log_le_log (mul_pos hpos_δ hpos_lam) hle_arg
          rw [Real.log_mul hpos_δ.ne' hpos_lam.ne'] at hlog
          linarith
        rw [integral_sub (integrable_log_one_sub_of_interior hQ' hm0 hm1 hμ_int)
          (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
        exact hmono
      obtain ⟨μ₀, hμ₀T, hμ₀_ball⟩ := Set.mem_iUnion₂.mp (hTcov hμK)
      have hμ₀_int := (scaled_bet_mem_and_floor (x := 0) hm0 hm1 hδ0 hδ1 (hTK μ₀ hμ₀T)).1
      have hlip : ∫ x, (klClampedBCF hm0 hm1 hμ_int : ℝ → ℝ) x ∂(Q' : Measure ℝ) ≤
          ∫ x, (klClampedBCF hm0 hm1 hμ₀_int : ℝ → ℝ) x ∂(Q' : Measure ℝ) + ε / 4 := by
        have hpt : ∀ x : ℝ, (klClampedBCF hm0 hm1 hμ_int : ℝ → ℝ) x ≤
            (klClampedBCF hm0 hm1 hμ₀_int : ℝ → ℝ) x + ε / 4 := fun x ↦ by
          have hf1 := (scaled_bet_mem_and_floor (x := x) hm0 hm1 hδ0 hδ1 hμK).2
          have hf2 := (scaled_bet_mem_and_floor (x := x) hm0 hm1 hδ0 hδ1 (hTK μ₀ hμ₀T)).2
          have habs := abs_log_sub_log_le_of_ge hδ0 hf1 hf2
          have hy := clampIcc_mem_Icc x
          have hxm : |clampIcc x - m₀| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have hdiff : |(1 - μ * (clampIcc x - m₀)) - (1 - μ₀ * (clampIcc x - m₀))| ≤
              |μ - μ₀| := by
            rw [show (1 - μ * (clampIcc x - m₀)) - (1 - μ₀ * (clampIcc x - m₀)) =
              -(μ - μ₀) * (clampIcc x - m₀) by ring, abs_mul, abs_neg]
            exact mul_le_of_le_one_right (abs_nonneg _) hxm
          rw [Metric.mem_ball, Real.dist_eq] at hμ₀_ball
          have hdiv : |Real.log (1 - μ * (clampIcc x - m₀)) -
              Real.log (1 - μ₀ * (clampIcc x - m₀))| ≤ ε / 4 :=
            habs.trans ((div_le_iff₀ hδ0).mpr (hdiff.trans hμ₀_ball.le))
          simp only [klClampedBCF, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
          linarith [(abs_le.mp hdiv).2]
        calc ∫ x, (klClampedBCF hm0 hm1 hμ_int : ℝ → ℝ) x ∂(Q' : Measure ℝ)
            ≤ ∫ x, ((klClampedBCF hm0 hm1 hμ₀_int : ℝ → ℝ) x + ε / 4) ∂(Q' : Measure ℝ) :=
              integral_mono ((klClampedBCF hm0 hm1 hμ_int).integrable _)
                (((klClampedBCF hm0 hm1 hμ₀_int).integrable _).add (integrable_const _)) hpt
          _ = ∫ x, (klClampedBCF hm0 hm1 hμ₀_int : ℝ → ℝ) x ∂(Q' : Measure ℝ) + ε / 4 := by
              rw [integral_add ((klClampedBCF hm0 hm1 hμ₀_int).integrable _) (integrable_const _),
                integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hT_bound := hQ'T μ₀ hμ₀T
      linarith
    linarith
  filter_upwards [hlsc, husc] with Q' h1 h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Almost-sure weak convergence of empirical measures and empirical `klInfEq` -/

/-- Almost-sure weak convergence (Varadarajan's theorem on `ℝ`) of empirical probability measures
`empiricalMeasure ω n` under the product law `Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure ℝ))`. -/
theorem ae_tendsto_empiricalMeasure_of_infinitePi (Q : ProbabilityMeasure ℝ) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure ℝ)),
      Tendsto (fun n ↦ TauCeti.Probability.empiricalMeasure ω n) atTop (𝓝 Q) := by
  let S : Set (Set ℝ) := {s : Set ℝ | ∃ q : ℚ × ℚ, s = Set.Ioo (q.1 : ℝ) (q.2 : ℝ)}
  have hS_pi : IsPiSystem S := by
    rintro s₁ ⟨⟨a₁, b₁⟩, rfl⟩ s₂ ⟨⟨a₂, b₂⟩, rfl⟩ _
    exact ⟨(max a₁ a₂, min b₁ b₂), by simp [Set.Ioo_inter_Ioo, Rat.cast_max, Rat.cast_min]⟩
  have hS_meas : ∀ s ∈ S, MeasurableSet s := by rintro _ ⟨_, rfl⟩; exact measurableSet_Ioo
  have hS_basis : ∀ u : Set ℝ, IsOpen u → ∀ x ∈ u, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u := by
    intro u hu x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu x hx
    rw [Real.ball_eq_Ioo] at hball
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (by linarith : x - r < x)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (by linarith : x < x + r)
    refine ⟨Set.Ioo (q₁ : ℝ) (q₂ : ℝ), ⟨(q₁, q₂), rfl⟩, Ioo_mem_nhds hq₁_hi hq₂_lo, ?_⟩
    exact (Set.Ioo_subset_Ioo hq₁_lo.le hq₂_hi.le).trans hball
  have hae_rat : ∀ q : ℚ × ℚ, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure ℝ)),
      Tendsto (fun n ↦ TauCeti.Probability.empiricalMeasure ω n (Set.Ioo (q.1 : ℝ) (q.2 : ℝ)))
        atTop (𝓝 (Q (Set.Ioo (q.1 : ℝ) (q.2 : ℝ)))) := fun q ↦ by
    let s : Set ℝ := Set.Ioo (q.1 : ℝ) (q.2 : ℝ)
    let f : ℝ → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
    have hf_int : Integrable f (Q : Measure ℝ) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Ioo
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi (Q : Measure ℝ) hf_int]
      with ω hω
    have hω_shift := hω.comp (Filter.tendsto_add_atTop_nat 1)
    have hint_eq : ∫ y, f y ∂(Q : Measure ℝ) = (Q s : ℝ) := by
      dsimp only [f]
      rw [integral_indicator_const (1 : ℝ) measurableSet_Ioo, smul_eq_mul, mul_one,
        ProbabilityMeasure.measureReal_eq_coe_coeFn]
    rw [hint_eq] at hω_shift
    refine NNReal.tendsto_coe.mp (hω_shift.congr fun n ↦ ?_)
    simp only [Function.comp_apply, smul_eq_mul]
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, Measure.real,
      TauCeti.Probability.empiricalMeasure_apply_toReal measurableSet_Ioo]
    rfl
  filter_upwards [ae_all_iff.mpr hae_rat] with ω hω
  refine hS_pi.tendsto_probabilityMeasure_of_tendsto_of_mem hS_meas hS_basis ?_
  rintro s ⟨q, rfl⟩
  exact hω q

/-- Under `Measure.infinitePi` of a distribution `Q ∈ probMeasuresOnIcc`, almost every sample path
stays in `[0, 1]` at every coordinate. -/
theorem ae_forall_mem_Icc_of_probMeasuresOnIcc {Q : ProbabilityMeasure ℝ}
    (hQ : Q ∈ probMeasuresOnIcc) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure ℝ)),
      ∀ i : ℕ, ω i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (Q : Measure ℝ))
    i).quasiMeasurePreserving.ae hQ

/-- Almost-sure convergence `(klInfEq (empiricalMeasure ω n) x).toReal → (klInfEq Q x).toReal`
for every `Q ∈ probMeasuresOnIcc` and `x ∈ (0, 1)`. -/
theorem ae_tendsto_toReal_klInfEq_empiricalMeasure {Q : ProbabilityMeasure ℝ}
    (hQ : Q ∈ probMeasuresOnIcc) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure ℝ)),
      Tendsto
        (fun n ↦ (klInfEq (TauCeti.Probability.empiricalMeasure ω n : Measure ℝ) x).toReal)
        atTop (𝓝 ((klInfEq (Q : Measure ℝ) x).toReal)) := by
  have hcont := (continuousOn_toReal_klInfEq hx.1 hx.2) Q hQ
  filter_upwards [ae_tendsto_empiricalMeasure_of_infinitePi Q,
    ae_forall_mem_Icc_of_probMeasuresOnIcc hQ] with ω hω_lim hω_Icc
  have hmem : ∀ n : ℕ, TauCeti.Probability.empiricalMeasure ω n ∈ probMeasuresOnIcc :=
    fun n ↦ empiricalMeasure_mem_probMeasuresOnIcc fun i _ ↦ hω_Icc i
  exact hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hω_lim (Eventually.of_forall hmem))

/-- Indexed-by-sample-size (`n ↦ empiricalMeasure ω (n - 1)`) almost-sure convergence of
`(klInfEq (empiricalMeasure ω (n - 1)) x).toReal` to `(klInfEq Q x).toReal`. -/
theorem ae_tendsto_toReal_klInfEq_empiricalMeasure_sub_one {Q : ProbabilityMeasure ℝ}
    (hQ : Q ∈ probMeasuresOnIcc) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure ℝ)),
      Tendsto
        (fun n ↦ (klInfEq (TauCeti.Probability.empiricalMeasure ω (n - 1) : Measure ℝ) x).toReal)
        atTop (𝓝 ((klInfEq (Q : Measure ℝ) x).toReal)) := by
  filter_upwards [ae_tendsto_toReal_klInfEq_empiricalMeasure hQ hx] with ω hω
  exact hω.comp (tendsto_sub_atTop_nat 1)

end Papers.arxiv_2604_20172
