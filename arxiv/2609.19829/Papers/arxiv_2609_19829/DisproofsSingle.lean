module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gopal Datt, Ritesh Pal, "On φ-Normality
   of Harmonic Mappings and Their Families", arXiv:2609.19829 (v1),
   https://arxiv.org/abs/2609.19829. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19829.Defs
public import PaperLib.Analysis.HarmonicMapping.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Papers.arxiv_2609_19829.SingleCounterexample

/-!
# Refutations of Single-Function Criteria for `arXiv:2609.19829v1`

This module formalizes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
only, the non-vacuity of the standing single-function hypotheses and explicit counterexample
refutations of the compiled single-function normality criteria in Gopal Datt and Ritesh Pal,
*On φ-Normality of Harmonic Mappings and Their Families* (`arXiv:2609.19829v1`):

* `standing_hypotheses_single_inhabited`: witnesses `(phiEx, fEx, hEx, gEx)` satisfies all
  standing single-function hypotheses, together with finite test sets of every cardinality
  having nonempty preimages in the unit disc.
* `standing_hypotheses_phiNormal_inhabited`: witnesses `(phiEx, (id : ℂ → ℂ))` satisfies the
  standing hypotheses of `Lemma 2.1 (⇒)` (`not_exists_rescaling_of_isPhiNormalHarmonic`).
* `disproof_result_1_1` and `disproof_result_1_1_pos` (`Result 1.1`, `Bharatik2`,
  `Results_on_harmonic.tex:264-280`)
* `disproof_result_1_2` (`Result 1.2`, `threevaluefunction`, `Results_on_harmonic.tex:292-308`)
* `disproof_theorem_1_1` and `disproof_theorem_1_1_pos` (`Theorem 1.1`, `Mainfunction`,
  `Results_on_harmonic.tex:321-347`)
* `disproof_theorem_1_3` (`Theorem 1.3`, `twovaluefunction`, `Results_on_harmonic.tex:428-453`)
* `disproof_theorem_1_5` (`Theorem 1.5`, `K: twovaluefunction`,
  `Results_on_harmonic.tex:540-573`)
* `disproof_theorem_1_7` and `disproof_theorem_1_7_nonneg` (`Theorem 1.7`, `threevaluepoly`,
  `Results_on_harmonic.tex:621-635`)
* `disproof_lemma_2_1_converse` (`Lemma 2.1 ⇐`, `zalharfun`,
  `Results_on_harmonic.tex:653-663`)

Every disproof retains all standing and local hypotheses of the corresponding statement and
is derived directly from `SingleCounterexample` without importing any Nevanlinna or external
axiomatic module.
-/

namespace Papers.arxiv_2609_19829

open Filter Metric Set Topology InnerProductSpace

public section

/-! ### Private test-set and representation-invariance helpers for `fEx` -/

private noncomputable def testSetEx (m : ℕ) : Finset ℂ :=
  (Finset.range m).image (fun i : ℕ ↦ ((i : ℝ) : ℂ))

private lemma testSetEx_card (m : ℕ) : (testSetEx m).card = m := by
  have hinj : Function.Injective (fun i : ℕ ↦ ((i : ℝ) : ℂ)) :=
    Complex.ofReal_injective.comp Nat.cast_injective
  rw [testSetEx, Finset.card_image_of_injective _ hinj, Finset.card_range]

private lemma testSetEx_preimage_nonempty (m : ℕ) :
    ∀ a ∈ testSetEx m, (ball (0 : ℂ) 1 ∩ fEx ⁻¹' {a}).Nonempty := by
  intro a ha
  rw [testSetEx, Finset.mem_image] at ha
  rcases ha with ⟨i, _, rfl⟩
  obtain ⟨x, _, hx_ball, hx_eq⟩ := exists_mem_ball_fEx_eq_ofReal (Nat.cast_nonneg i)
  exact ⟨(x : ℂ), hx_ball, by simpa using hx_eq⟩

private lemma zero_mem_ball_inter_fEx_preimage_zero :
    (ball (0 : ℂ) 1 ∩ fEx ⁻¹' ({0} : Set ℂ)).Nonempty :=
  ⟨0, mem_ball_self one_pos, fEx_zero⟩

private lemma fEx_eventuallyEq_add_conj {h g : ℂ → ℂ} {z : ℂ}
    (hfg : ∀ w ∈ ball (0 : ℂ) 1, fEx w = h w + starRingEnd ℂ (g w))
    (hz : z ∈ ball (0 : ℂ) 1) :
    fEx =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w) := by
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact hfg w hw

private lemma iteratedDeriv_eq_harmonicAnalyticDeriv_fEx {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ w ∈ ball (0 : ℂ) 1, fEx w = h w + starRingEnd ℂ (g w))
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k h z = harmonicAnalyticDeriv fEx k z :=
  (harmonicAnalyticDeriv_add_conj (hh z hz) (hg z hz)
    (fEx_eventuallyEq_add_conj hfg hz) hk).symm

private lemma iteratedDeriv_eq_harmonicCoanalyticDeriv_fEx {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ w ∈ ball (0 : ℂ) 1, fEx w = h w + starRingEnd ℂ (g w))
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k g z = harmonicCoanalyticDeriv fEx k z :=
  (harmonicCoanalyticDeriv_add_conj (hh z hz) (hg z hz)
    (fEx_eventuallyEq_add_conj hfg hz) hk).symm

private lemma deriv_eq_harmonicAnalyticDeriv_fEx {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ w ∈ ball (0 : ℂ) 1, fEx w = h w + starRingEnd ℂ (g w))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv h z = harmonicAnalyticDeriv fEx 1 z := by
  rw [← iteratedDeriv_one]
  exact iteratedDeriv_eq_harmonicAnalyticDeriv_fEx hh hg hfg le_rfl hz

private lemma deriv_eq_harmonicCoanalyticDeriv_fEx {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ w ∈ ball (0 : ℂ) 1, fEx w = h w + starRingEnd ℂ (g w))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv g z = harmonicCoanalyticDeriv fEx 1 z := by
  rw [← iteratedDeriv_one]
  exact iteratedDeriv_eq_harmonicCoanalyticDeriv_fEx hh hg hfg le_rfl hz

private lemma add_conj_iteratedDeriv_eq_harmonicIteratedDeriv_fEx {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ w ∈ ball (0 : ℂ) 1, fEx w = h w + starRingEnd ℂ (g w))
    (i : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv i h z + starRingEnd ℂ (iteratedDeriv i g z) =
      harmonicIteratedDeriv fEx i z :=
  (harmonicIteratedDeriv_add_conj (hh z hz) (hg z hz)
    (fEx_eventuallyEq_add_conj hfg hz) i).symm

private lemma bddAbove_iteratedDeriv_zero_preimage_of_eq_fEx {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ w ∈ ball (0 : ℂ) 1, fEx w = h w + starRingEnd ℂ (g w)) (k : ℕ) :
    BddAbove {r : ℝ | ∃ z ∈ ball (0 : ℂ) 1 ∩ fEx ⁻¹' ({0} : Set ℂ),
      ∃ i < k, r = ‖iteratedDeriv i h z + starRingEnd ℂ (iteratedDeriv i g z)‖} := by
  obtain ⟨M, hM⟩ := bddAbove_norm_harmonicIteratedDeriv_of_zero_preimage k
  refine ⟨M, ?_⟩
  rintro r ⟨z, hz, i, hi, rfl⟩
  rw [add_conj_iteratedDeriv_eq_harmonicIteratedDeriv_fEx hh hg hfg i hz.1]
  exact hM ⟨z, hz, i, hi, rfl⟩

private lemma bddAbove_higherDerivRatio_of_eq_fEx {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ w ∈ ball (0 : ℂ) 1, fEx w = h w + starRingEnd ℂ (g w))
    (E : Finset ℂ) {k : ℕ} (hk : 1 ≤ k) :
    BddAbove ((fun z ↦
      (‖iteratedDeriv (k + 1) h z‖ + ‖iteratedDeriv (k + 1) g z‖) /
        (1 + (‖iteratedDeriv k h z‖ + ‖iteratedDeriv k g z‖) ^ (k + 1))) ''
      (ball (0 : ℂ) 1 ∩ fEx ⁻¹' (E : Set ℂ))) := by
  obtain ⟨M, hM⟩ := bddAbove_higherDerivRatio_preimage E k
  refine ⟨M, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  dsimp only
  rw [iteratedDeriv_eq_harmonicAnalyticDeriv_fEx hh hg hfg (Nat.le_succ_of_le hk) hz.1,
    iteratedDeriv_eq_harmonicCoanalyticDeriv_fEx hh hg hfg (Nat.le_succ_of_le hk) hz.1,
    iteratedDeriv_eq_harmonicAnalyticDeriv_fEx hh hg hfg hk hz.1,
    iteratedDeriv_eq_harmonicCoanalyticDeriv_fEx hh hg hfg hk hz.1]
  exact hM ⟨z, hz, rfl⟩

private lemma bddAbove_secondDerivRatio_of_eq_fEx {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ w ∈ ball (0 : ℂ) 1, fEx w = h w + starRingEnd ℂ (g w)) (E : Finset ℂ) :
    BddAbove ((fun z ↦
      (‖iteratedDeriv 2 h z‖ + ‖iteratedDeriv 2 g z‖) /
        (1 + (‖deriv h z‖ + ‖deriv g z‖) ^ 2)) ''
      (ball (0 : ℂ) 1 ∩ fEx ⁻¹' (E : Set ℂ))) := by
  obtain ⟨M, hM⟩ := bddAbove_higherDerivRatio_preimage E 1
  refine ⟨M, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  dsimp only
  rw [iteratedDeriv_eq_harmonicAnalyticDeriv_fEx hh hg hfg (by norm_num) hz.1,
    iteratedDeriv_eq_harmonicCoanalyticDeriv_fEx hh hg hfg (by norm_num) hz.1,
    deriv_eq_harmonicAnalyticDeriv_fEx hh hg hfg hz.1,
    deriv_eq_harmonicCoanalyticDeriv_fEx hh hg hfg hz.1]
  exact hM ⟨z, hz, rfl⟩

private lemma fEx_exists_normalized_decomp :
    ∃ h g : ℂ → ℂ,
      AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      g 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, fEx z = h z + starRingEnd ℂ (g z) :=
  ⟨hEx, gEx, analyticOnNhd_hEx, analyticOnNhd_gEx, gEx_zero, fun z _ ↦ fEx_apply z⟩

/-! ### Standing-hypothesis non-vacuity witness -/

/-- Non-vacuity witness: there exists a smoothly increasing weight `φ` and a non-constant
sense-preserving harmonic mapping `f = h + conj ∘ g` on `ball (0 : ℂ) 1` (witnessed by
`(phiEx, fEx, hEx, gEx)`) satisfying all standing single-function hypotheses, including `g 0 = 0`,
nonempty zero preimage, and finite test sets of every cardinality with nonempty preimages. -/
theorem standing_hypotheses_single_inhabited :
    ∃ (φ : ℝ → ℝ) (f h g : ℂ → ℂ),
      IsSmoothlyIncreasing φ ∧
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
      Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      g 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, f z = h z + starRingEnd ℂ (g z)) ∧
      (¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) ∧
      (ball (0 : ℂ) 1 ∩ f ⁻¹' ({0} : Set ℂ)).Nonempty ∧
      (∀ m : ℕ, ∃ E : Finset ℂ, E.card = m ∧
        ∀ a ∈ E, (ball (0 : ℂ) 1 ∩ f ⁻¹' {a}).Nonempty) := by
  refine ⟨phiEx, fEx, hEx, gEx, isSmoothlyIncreasing_phiEx, harmonicOnNhd_fEx,
    isSensePreservingOn_fEx, analyticOnNhd_hEx, analyticOnNhd_gEx, gEx_zero,
    fun z _ ↦ fEx_apply z, not_const_fEx, zero_mem_ball_inter_fEx_preimage_zero, ?_⟩
  intro m
  exact ⟨testSetEx m, testSetEx_card m, testSetEx_preimage_nonempty m⟩

/-- Non-vacuity witness for `Lemma 2.1 (⇒)` (`not_exists_rescaling_of_isPhiNormalHarmonic`):
there exist a smoothly increasing weight `φ` and a non-constant sense-preserving `φ`-normal
harmonic mapping `f` on `ball (0 : ℂ) 1` (witnessed by `(phiEx, id)`). -/
theorem standing_hypotheses_phiNormal_inhabited :
    ∃ (φ : ℝ → ℝ) (f : ℂ → ℂ),
      IsSmoothlyIncreasing φ ∧
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
      Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
      (¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) ∧
      IsPhiNormalHarmonic φ f := by
  have hid_harm : HarmonicOnNhd (id : ℂ → ℂ) (ball (0 : ℂ) 1) := by
    have heq : (id : ℂ → ℂ) = fun z ↦ id z + starRingEnd ℂ (0 : ℂ) := by
      funext z; simp
    rw [heq]
    exact Complex.harmonicOnNhd_add_conj_of_analyticOnNhd analyticOnNhd_id analyticOnNhd_const
  have hid_nonconst : ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, (id : ℂ → ℂ) z = c := by
    rintro ⟨c, hc⟩
    have h0 : (0 : ℂ) = c := hc 0 (mem_ball_self one_pos)
    have h1 : ((1 / 2 : ℝ) : ℂ) = c := hc ((1 / 2 : ℝ) : ℂ) (by
      rw [mem_ball_zero_iff, Complex.norm_real]
      norm_num)
    have hre := congrArg Complex.re (h0.trans h1.symm)
    simp only [Complex.zero_re, Complex.ofReal_re] at hre
    norm_num at hre
  have hid_norm : IsPhiNormalHarmonic phiEx (id : ℂ → ℂ) := by
    refine (isPhiNormalHarmonic_iff phiEx id).mpr ⟨hid_harm, ⟨1, ?_⟩⟩
    rintro _ ⟨z, hz, rfl⟩
    have hφ : 1 ≤ phiEx ‖z‖ :=
      one_le_phiEx_of_mem_Ico ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
    have hsph_le : harmonicSphericalDeriv (id : ℂ → ℂ) z ≤ 1 := by
      rw [harmonicSphericalDeriv_apply, Complex.planarWirtingerDeriv_id',
        Complex.planarWirtingerDerivBar_id']
      simp only [norm_one, norm_zero, add_zero, id_eq]
      exact div_le_self zero_le_one (by linarith [sq_nonneg ‖z‖])
    exact (div_le_self (harmonicSphericalDeriv_nonneg _ _) hφ).trans hsph_le
  exact ⟨phiEx, id, isSmoothlyIncreasing_phiEx, hid_harm, Complex.isSensePreservingOn_id _,
    hid_nonconst, hid_norm⟩

/-! ### Refutations of compiled single-function normality criteria -/

/-- Counterexample refutation of Result 1.1 (`\label{Bharatik2}`,
`Results_on_harmonic.tex:264-280`): for every `k : ℕ`, control of the iterated derivatives on
`f⁻¹({0})` and of `f^{\#(k)} / φ(|z|)^k` on `f⁻¹(E)` for `E.card = k + 4` does not imply
`φ`-normality of `f`, even under all standing hypotheses. -/
theorem disproof_result_1_1 (k : ℕ) :
    ¬ (∀ (φ : ℝ → ℝ) (f h g : ℂ → ℂ) (E : Finset ℂ),
      IsSmoothlyIncreasing φ →
      HarmonicOnNhd f (ball (0 : ℂ) 1) →
      Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) →
      AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) →
      AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) →
      g 0 = 0 →
      (∀ z ∈ ball (0 : ℂ) 1, f z = h z + starRingEnd ℂ (g z)) →
      (¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      (ball (0 : ℂ) 1 ∩ f ⁻¹' ({0} : Set ℂ)).Nonempty →
      E.card = k + 4 →
      (∀ a ∈ E, (ball (0 : ℂ) 1 ∩ f ⁻¹' {a}).Nonempty) →
      BddAbove {r : ℝ | ∃ z ∈ ball (0 : ℂ) 1 ∩ f ⁻¹' ({0} : Set ℂ),
        ∃ i < k, r = ‖harmonicIteratedDeriv f i z‖} →
      BddAbove ((fun z ↦ harmonicExtendedSphericalDeriv f k z / φ ‖z‖ ^ k) ''
        (ball (0 : ℂ) 1 ∩ f ⁻¹' (E : Set ℂ))) →
      IsPhiNormalHarmonic φ f) := by
  intro H
  exact not_isPhiNormalHarmonic_fEx (H phiEx fEx hEx gEx (testSetEx (k + 4))
    isSmoothlyIncreasing_phiEx harmonicOnNhd_fEx isSensePreservingOn_fEx
    analyticOnNhd_hEx analyticOnNhd_gEx gEx_zero (fun z _ ↦ fEx_apply z) not_const_fEx
    zero_mem_ball_inter_fEx_preimage_zero (testSetEx_card (k + 4))
    (testSetEx_preimage_nonempty (k + 4))
    (bddAbove_norm_harmonicIteratedDeriv_of_zero_preimage k)
    (bddAbove_harmonicExtendedSphericalDeriv_div_phiEx_preimage (testSetEx (k + 4)) k))

/-- Quantified `1 ≤ k` refutation of Result 1.1 (`\label{Bharatik2}`,
`Results_on_harmonic.tex:264-280`). -/
theorem disproof_result_1_1_pos :
    ¬ (∀ (k : ℕ), 1 ≤ k →
      ∀ (φ : ℝ → ℝ) (f h g : ℂ → ℂ) (E : Finset ℂ),
        IsSmoothlyIncreasing φ →
        HarmonicOnNhd f (ball (0 : ℂ) 1) →
        Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) →
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) →
        AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) →
        g 0 = 0 →
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + starRingEnd ℂ (g z)) →
        (¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
        (ball (0 : ℂ) 1 ∩ f ⁻¹' ({0} : Set ℂ)).Nonempty →
        E.card = k + 4 →
        (∀ a ∈ E, (ball (0 : ℂ) 1 ∩ f ⁻¹' {a}).Nonempty) →
        BddAbove {r : ℝ | ∃ z ∈ ball (0 : ℂ) 1 ∩ f ⁻¹' ({0} : Set ℂ),
          ∃ i < k, r = ‖harmonicIteratedDeriv f i z‖} →
        BddAbove ((fun z ↦ harmonicExtendedSphericalDeriv f k z / φ ‖z‖ ^ k) ''
          (ball (0 : ℂ) 1 ∩ f ⁻¹' (E : Set ℂ))) →
        IsPhiNormalHarmonic φ f) := by
  intro H
  exact disproof_result_1_1 1 (H 1 le_rfl)

/-- Counterexample refutation of Result 1.2 (`\label{threevaluefunction}`,
`Results_on_harmonic.tex:292-308`): boundedness of `f^#(z) / φ(|z|)` on the preimage of `3`
distinct test values does not imply `φ`-normality of `f`, even under all standing hypotheses. -/
theorem disproof_result_1_2 :
    ¬ (∀ (φ : ℝ → ℝ) (f h g : ℂ → ℂ) (E : Finset ℂ),
      IsSmoothlyIncreasing φ →
      HarmonicOnNhd f (ball (0 : ℂ) 1) →
      Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) →
      AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) →
      AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) →
      g 0 = 0 →
      (∀ z ∈ ball (0 : ℂ) 1, f z = h z + starRingEnd ℂ (g z)) →
      (¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      E.card = 3 →
      (∀ a ∈ E, (ball (0 : ℂ) 1 ∩ f ⁻¹' {a}).Nonempty) →
      BddAbove ((fun z ↦ harmonicSphericalDeriv f z / φ ‖z‖) ''
        (ball (0 : ℂ) 1 ∩ f ⁻¹' (E : Set ℂ))) →
      IsPhiNormalHarmonic φ f) := by
  intro H
  exact not_isPhiNormalHarmonic_fEx (H phiEx fEx hEx gEx (testSetEx 3)
    isSmoothlyIncreasing_phiEx harmonicOnNhd_fEx isSensePreservingOn_fEx
    analyticOnNhd_hEx analyticOnNhd_gEx gEx_zero (fun z _ ↦ fEx_apply z) not_const_fEx
    (testSetEx_card 3) (testSetEx_preimage_nonempty 3)
    (bddAbove_harmonicSphericalDeriv_div_phiEx_preimage (testSetEx 3)))

/-- Counterexample refutation of Theorem 1.1 (`\label{Mainfunction}`,
`Results_on_harmonic.tex:321-347`): for every `k : ℕ`, control of `f^{(i)}` for `i < k` on
`f⁻¹({0})` and of `f^{\#(k)} / φ(|z|)^k` on `f⁻¹(E)` for `E.card = k + 2` does not imply
`φ`-normality of `f`, even under all standing hypotheses. -/
theorem disproof_theorem_1_1 (k : ℕ) :
    ¬ (∀ (φ : ℝ → ℝ) (f h g : ℂ → ℂ) (E : Finset ℂ),
      IsSmoothlyIncreasing φ →
      HarmonicOnNhd f (ball (0 : ℂ) 1) →
      Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) →
      AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) →
      AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) →
      g 0 = 0 →
      (∀ z ∈ ball (0 : ℂ) 1, f z = h z + starRingEnd ℂ (g z)) →
      (¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      (ball (0 : ℂ) 1 ∩ f ⁻¹' ({0} : Set ℂ)).Nonempty →
      E.card = k + 2 →
      (∀ a ∈ E, (ball (0 : ℂ) 1 ∩ f ⁻¹' {a}).Nonempty) →
      BddAbove {r : ℝ | ∃ z ∈ ball (0 : ℂ) 1 ∩ f ⁻¹' ({0} : Set ℂ),
        ∃ i < k, r = ‖harmonicIteratedDeriv f i z‖} →
      BddAbove ((fun z ↦ harmonicExtendedSphericalDeriv f k z / φ ‖z‖ ^ k) ''
        (ball (0 : ℂ) 1 ∩ f ⁻¹' (E : Set ℂ))) →
      IsPhiNormalHarmonic φ f) := by
  intro H
  exact not_isPhiNormalHarmonic_fEx (H phiEx fEx hEx gEx (testSetEx (k + 2))
    isSmoothlyIncreasing_phiEx harmonicOnNhd_fEx isSensePreservingOn_fEx
    analyticOnNhd_hEx analyticOnNhd_gEx gEx_zero (fun z _ ↦ fEx_apply z) not_const_fEx
    zero_mem_ball_inter_fEx_preimage_zero (testSetEx_card (k + 2))
    (testSetEx_preimage_nonempty (k + 2))
    (bddAbove_norm_harmonicIteratedDeriv_of_zero_preimage k)
    (bddAbove_harmonicExtendedSphericalDeriv_div_phiEx_preimage (testSetEx (k + 2)) k))

/-- Quantified `1 ≤ k` refutation of Theorem 1.1 (`\label{Mainfunction}`,
`Results_on_harmonic.tex:321-347`). -/
theorem disproof_theorem_1_1_pos :
    ¬ (∀ (k : ℕ), 1 ≤ k →
      ∀ (φ : ℝ → ℝ) (f h g : ℂ → ℂ) (E : Finset ℂ),
        IsSmoothlyIncreasing φ →
        HarmonicOnNhd f (ball (0 : ℂ) 1) →
        Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) →
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) →
        AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) →
        g 0 = 0 →
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + starRingEnd ℂ (g z)) →
        (¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
        (ball (0 : ℂ) 1 ∩ f ⁻¹' ({0} : Set ℂ)).Nonempty →
        E.card = k + 2 →
        (∀ a ∈ E, (ball (0 : ℂ) 1 ∩ f ⁻¹' {a}).Nonempty) →
        BddAbove {r : ℝ | ∃ z ∈ ball (0 : ℂ) 1 ∩ f ⁻¹' ({0} : Set ℂ),
          ∃ i < k, r = ‖harmonicIteratedDeriv f i z‖} →
        BddAbove ((fun z ↦ harmonicExtendedSphericalDeriv f k z / φ ‖z‖ ^ k) ''
          (ball (0 : ℂ) 1 ∩ f ⁻¹' (E : Set ℂ))) →
        IsPhiNormalHarmonic φ f) := by
  intro H
  exact disproof_theorem_1_1 1 (H 1 le_rfl)

/-- Counterexample refutation of Theorem 1.3 (`\label{twovaluefunction}`,
`Results_on_harmonic.tex:428-453`): boundedness of `f^#(z) / φ(|z|)` and of
`(|h''(z)| + |g''(z)|) / (1 + (|h'(z)| + |g'(z)|)^2)` on `f⁻¹(E)` for `E.card = 2` (even
quantified over all analytic representations `f = h + conj ∘ g` on `𝔻`) does not imply
`φ`-normality of `f`. -/
theorem disproof_theorem_1_3 :
    ¬ (∀ (φ : ℝ → ℝ) (f : ℂ → ℂ) (E : Finset ℂ),
      IsSmoothlyIncreasing φ →
      HarmonicOnNhd f (ball (0 : ℂ) 1) →
      Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) →
      (∃ h₀ g₀ : ℂ → ℂ, AnalyticOnNhd ℂ h₀ (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g₀ (ball (0 : ℂ) 1) ∧ g₀ 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h₀ z + starRingEnd ℂ (g₀ z)) →
      (¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      E.card = 2 →
      (∀ a ∈ E, (ball (0 : ℂ) 1 ∩ f ⁻¹' {a}).Nonempty) →
      BddAbove ((fun z ↦ harmonicSphericalDeriv f z / φ ‖z‖) ''
        (ball (0 : ℂ) 1 ∩ f ⁻¹' (E : Set ℂ))) →
      (∀ h g : ℂ → ℂ,
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) →
        AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) →
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + starRingEnd ℂ (g z)) →
        BddAbove ((fun z ↦
          (‖iteratedDeriv 2 h z‖ + ‖iteratedDeriv 2 g z‖) /
            (1 + (‖deriv h z‖ + ‖deriv g z‖) ^ 2)) ''
          (ball (0 : ℂ) 1 ∩ f ⁻¹' (E : Set ℂ)))) →
      IsPhiNormalHarmonic φ f) := by
  intro H
  exact not_isPhiNormalHarmonic_fEx (H phiEx fEx (testSetEx 2)
    isSmoothlyIncreasing_phiEx harmonicOnNhd_fEx isSensePreservingOn_fEx
    fEx_exists_normalized_decomp not_const_fEx (testSetEx_card 2)
    (testSetEx_preimage_nonempty 2)
    (bddAbove_harmonicSphericalDeriv_div_phiEx_preimage (testSetEx 2))
    fun h g hh hg hfg ↦ bddAbove_secondDerivRatio_of_eq_fEx hh hg hfg (testSetEx 2))

/-- Counterexample refutation of Theorem 1.5 (`\label{K: twovaluefunction}`,
`Results_on_harmonic.tex:540-573`): for every `k ≥ 1`, control of `f^{(i)}` for `i < k` on
`f⁻¹({0})`, of `f^{\#(k)} / φ(|z|)^k` on `f⁻¹(E)`, and of the `(k + 1)`-st order derivative
quotient (even quantified over all analytic representations `f = h + conj ∘ g` on `𝔻`) for
`E.card = k / 2 + 2` does not imply `φ`-normality of `f`. -/
theorem disproof_theorem_1_5 (k : ℕ) (hk : 1 ≤ k) :
    ¬ (∀ (φ : ℝ → ℝ) (f : ℂ → ℂ) (E : Finset ℂ),
      IsSmoothlyIncreasing φ →
      HarmonicOnNhd f (ball (0 : ℂ) 1) →
      Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) →
      (∃ h₀ g₀ : ℂ → ℂ, AnalyticOnNhd ℂ h₀ (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g₀ (ball (0 : ℂ) 1) ∧ g₀ 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h₀ z + starRingEnd ℂ (g₀ z)) →
      (¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      (ball (0 : ℂ) 1 ∩ f ⁻¹' ({0} : Set ℂ)).Nonempty →
      E.card = k / 2 + 2 →
      (∀ a ∈ E, (ball (0 : ℂ) 1 ∩ f ⁻¹' {a}).Nonempty) →
      BddAbove {r : ℝ | ∃ z ∈ ball (0 : ℂ) 1 ∩ f ⁻¹' ({0} : Set ℂ),
        ∃ i < k, r = ‖harmonicIteratedDeriv f i z‖} →
      BddAbove ((fun z ↦ harmonicExtendedSphericalDeriv f k z / φ ‖z‖ ^ k) ''
        (ball (0 : ℂ) 1 ∩ f ⁻¹' (E : Set ℂ))) →
      (∀ h g : ℂ → ℂ,
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) →
        AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) →
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + starRingEnd ℂ (g z)) →
        BddAbove ((fun z ↦
          (‖iteratedDeriv (k + 1) h z‖ + ‖iteratedDeriv (k + 1) g z‖) /
            (1 + (‖iteratedDeriv k h z‖ + ‖iteratedDeriv k g z‖) ^ (k + 1))) ''
          (ball (0 : ℂ) 1 ∩ f ⁻¹' (E : Set ℂ)))) →
      IsPhiNormalHarmonic φ f) := by
  intro H
  exact not_isPhiNormalHarmonic_fEx (H phiEx fEx (testSetEx (k / 2 + 2))
    isSmoothlyIncreasing_phiEx harmonicOnNhd_fEx isSensePreservingOn_fEx
    fEx_exists_normalized_decomp not_const_fEx zero_mem_ball_inter_fEx_preimage_zero
    (testSetEx_card (k / 2 + 2)) (testSetEx_preimage_nonempty (k / 2 + 2))
    (bddAbove_norm_harmonicIteratedDeriv_of_zero_preimage k)
    (bddAbove_harmonicExtendedSphericalDeriv_div_phiEx_preimage (testSetEx (k / 2 + 2)) k)
    fun h g hh hg hfg ↦ bddAbove_higherDerivRatio_of_eq_fEx hh hg hfg (testSetEx (k / 2 + 2)) hk)

/-- Counterexample refutation of Theorem 1.7 (`\label{threevaluepoly}`,
`Results_on_harmonic.tex:621-635`): for every real polynomial `P`, boundedness of
`P(f^#(z)) / φ(|z|)` on `f⁻¹(E)` for `E.card = 3` does not imply `φ`-normality of `f`, even
under all standing hypotheses. -/
theorem disproof_theorem_1_7 (P : Polynomial ℝ) :
    ¬ (∀ (φ : ℝ → ℝ) (f h g : ℂ → ℂ) (E : Finset ℂ),
      IsSmoothlyIncreasing φ →
      HarmonicOnNhd f (ball (0 : ℂ) 1) →
      Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) →
      AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) →
      AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) →
      g 0 = 0 →
      (∀ z ∈ ball (0 : ℂ) 1, f z = h z + starRingEnd ℂ (g z)) →
      (¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      E.card = 3 →
      (∀ a ∈ E, (ball (0 : ℂ) 1 ∩ f ⁻¹' {a}).Nonempty) →
      BddAbove ((fun z ↦ P.eval (harmonicSphericalDeriv f z) / φ ‖z‖) ''
        (ball (0 : ℂ) 1 ∩ f ⁻¹' (E : Set ℂ))) →
      IsPhiNormalHarmonic φ f) := by
  intro H
  exact not_isPhiNormalHarmonic_fEx (H phiEx fEx hEx gEx (testSetEx 3)
    isSmoothlyIncreasing_phiEx harmonicOnNhd_fEx isSensePreservingOn_fEx
    analyticOnNhd_hEx analyticOnNhd_gEx gEx_zero (fun z _ ↦ fEx_apply z) not_const_fEx
    (testSetEx_card 3) (testSetEx_preimage_nonempty 3)
    (bddAbove_poly_harmonicSphericalDeriv_div_phiEx_preimage (testSetEx 3) P))

/-- Quantified refutation of Theorem 1.7 (`\label{threevaluepoly}`,
`Results_on_harmonic.tex:621-635`) over all non-constant real polynomials `P` with non-negative
coefficients. -/
theorem disproof_theorem_1_7_nonneg :
    ¬ (∀ (P : Polynomial ℝ),
      1 ≤ P.natDegree →
      (∀ i : ℕ, 0 ≤ P.coeff i) →
      ∀ (φ : ℝ → ℝ) (f h g : ℂ → ℂ) (E : Finset ℂ),
        IsSmoothlyIncreasing φ →
        HarmonicOnNhd f (ball (0 : ℂ) 1) →
        Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) →
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) →
        AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) →
        g 0 = 0 →
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + starRingEnd ℂ (g z)) →
        (¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
        E.card = 3 →
        (∀ a ∈ E, (ball (0 : ℂ) 1 ∩ f ⁻¹' {a}).Nonempty) →
        BddAbove ((fun z ↦ P.eval (harmonicSphericalDeriv f z) / φ ‖z‖) ''
          (ball (0 : ℂ) 1 ∩ f ⁻¹' (E : Set ℂ))) →
        IsPhiNormalHarmonic φ f) := by
  intro H
  exact disproof_theorem_1_7 Polynomial.X
    (H Polynomial.X (by simp) (fun i ↦ by rw [Polynomial.coeff_X]; split_ifs <;> norm_num))

/-- Counterexample refutation of the converse (`⇐`) direction of Lemma 2.1 (`\label{zalharfun}`,
`Results_on_harmonic.tex:653-663`): non-existence of a non-constant entire harmonic rescaling
limit under the `φ`-normalization does not imply that `f` is `φ`-normal, even when `φ` is
smoothly increasing and `f` is a non-constant sense-preserving harmonic mapping on `𝔻`. -/
theorem disproof_lemma_2_1_converse :
    ¬ (∀ (φ : ℝ → ℝ) (f h g : ℂ → ℂ),
      IsSmoothlyIncreasing φ →
      HarmonicOnNhd f (ball (0 : ℂ) 1) →
      Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) →
      AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) →
      AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) →
      g 0 = 0 →
      (∀ z ∈ ball (0 : ℂ) 1, f z = h z + starRingEnd ℂ (g z)) →
      (¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) →
      (¬ ∃ (z : ℕ → ℂ) (ρ : ℕ → ℝ) (F : ℂ → ℂ),
        (∀ n, z n ∈ ball (0 : ℂ) 1) ∧
        (∀ n, 0 < ρ n) ∧
        Tendsto ρ atTop (𝓝 0) ∧
        HarmonicOnNhd F univ ∧
        (¬ ∃ c : ℂ, ∀ ζ, F ζ = c) ∧
        TendstoLocallyUniformlyOn
          (fun n ζ ↦ f (z n + (ρ n : ℂ) * ζ / (φ ‖z n‖ : ℂ))) F atTop univ) →
      IsPhiNormalHarmonic φ f) := by
  intro H
  exact not_isPhiNormalHarmonic_fEx (H phiEx fEx hEx gEx
    isSmoothlyIncreasing_phiEx harmonicOnNhd_fEx isSensePreservingOn_fEx
    analyticOnNhd_hEx analyticOnNhd_gEx gEx_zero (fun z _ ↦ fEx_apply z) not_const_fEx
    not_exists_rescaling_fEx)

end

end Papers.arxiv_2609_19829
