module

public import PaperLib.MeasureTheory.Function.BoundedLowerOscillation.Basic
public import PaperLib.MeasureTheory.Function.BoundedLowerOscillation.CoifmanRochberg
public import PaperLib.MeasureTheory.Function.BoundedLowerOscillation.JohnNirenberg
public import PaperLib.MeasureTheory.Function.BoundedLowerOscillation.RisingSun

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rising-Sun Proof of the Sharp One-Sided John--Nirenberg Inequality for $\mathrm{BLO}$

This module formalizes the Riesz rising-sun stopping-time proof of the sharp one-dimensional
one-sided John--Nirenberg distribution inequality for functions of bounded lower oscillation
($\mathrm{BLO}$) from Section 2.1 of Chao Zhang, *Sharp constants in the One-sided John--Nirenberg
inequality for functions of bounded lower oscillation* (`arXiv:2608.10892`):

1. **Unconditional real affine covariance**: positive affine scaling and constant translation
   invariance of the real-valued localized $\mathrm{BLO}$ seminorm `MeasureTheory.bloSeminormOnReal`
   without membership side conditions.
2. **Normalized admissible class $\mathcal{A}$ and extremal tail $\Phi(\lambda)$**: the normalized
   admissible pair predicate `IsNormalizedBLOAdmissible`, its real-seminorm characterization, the
   upper-level ratio set `normalizedBLOTailSet`, and the extremal distribution function
   `bloExtremalTail`.
3. **Stopping-time lower bound and recursion**: essential-infimum lower bound $\mathrm{ess\,inf}_J g
   \ge \delta$ and renormalization admissibility of $g - \delta$ on rising-sun stopping intervals of
   average $1 + \delta$, yielding the functional recursion
   $\Phi(t) \le (1 + \delta)^{-1} \Phi(t - \delta)$ for $t \ge 1 + \delta$.
4. **Normalized and rescaled sharp upper bounds**: discrete step iteration at
   $n_\delta = \lfloor (t - 1) / \delta \rfloor$, passage to the limit $\delta \downarrow 0$ to
   obtain $\Phi(t) \le \min\{1, e^{1 - t}\}$ for $t \ge 0$, and affine renormalization to establish
   the sharp one-sided John--Nirenberg inequality with optimal constants $(c_1^*, c_2^*) = (e, 1)$
   including the vanishing-seminorm boundary case.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2608_10892`:

* `bloSeminormOnReal_affine_of_pos`, `bloSeminormOnReal_add_const`,
  `bloSeminormOnReal_sub_const`.
* `IsNormalizedBLOAdmissible`, `isNormalizedBLOAdmissible_iff_real`,
  `isNormalizedBLOAdmissible_zero`, `normalizedBLOTailSet`,
  `bloExtremalTail`, `div_volumeReal_gt_le_bloExtremalTail`,
  `bloExtremalTail_le_iff`.
* `le_essInf_and_isNormalizedBLOAdmissible_sub`,
  `bloExtremalTail_le_div_one_add`.
* `bloExtremalTail_le_inv_one_add_pow_floor`,
  `bloExtremalTail_le_min_one_exp`, `normalized_blo_tail_le`.
* `bloOneSidedBound`,
  `volume_gt_sub_essInf_eq_zero_of_bloSeminormOn_eq_zero`,
  `one_sided_john_nirenberg_blo_of_pos`,
  `one_sided_john_nirenberg_blo`,
  `one_sided_john_nirenberg_blo_exp`.

## Source correspondence

Corresponds to Section 2.1 of `arXiv:2608.10892`:

* Proposition 2.1: `MeasureTheory.bloSeminormOn_mono` and
  `MeasureTheory.MemBLOOn.bloSeminormOnReal_mono` (from
  `PaperLib.MeasureTheory.Function.BoundedLowerOscillation`).
* Proposition 2.2: `bloSeminormOnReal_affine_of_pos`,
  `bloSeminormOnReal_add_const`, `bloSeminormOnReal_sub_const`
  (with `ℝ≥0∞` counterpart `MeasureTheory.bloSeminormOn_const_mul_add_of_pos`).
* Lemma 2.3: `MeasureTheory.exists_risingSun_subintervals` and
  `MeasureTheory.exists_risingSun_indexed` (from
  `PaperLib.MeasureTheory.Function.BoundedLowerOscillation`).
* Definition 2.4 & Eq. (5)–(6):
  `IsNormalizedBLOAdmissible`, `isNormalizedBLOAdmissible_def`,
  `isNormalizedBLOAdmissible_iff`, `isNormalizedBLOAdmissible_iff_real`,
  `isNormalizedBLOAdmissible_zero`, `normalizedBLOTailSet`,
  `normalizedBLOTailSet_def`, `bloExtremalTail`,
  `bloExtremalTail_def`, `normalizedBLOTailSet_nonempty`,
  `bddAbove_normalizedBLOTailSet`, `bloExtremalTail_nonneg`,
  `bloExtremalTail_le_one`, `div_volumeReal_gt_le_bloExtremalTail`,
  `bloExtremalTail_le_iff`.
* Lemma 2.5 & Eq. (7)–(9):
  `le_essInf_and_isNormalizedBLOAdmissible_sub`,
  `bloExtremalTail_le_div_one_add` (using
  `MeasureTheory.summable_and_mul_tsum_volumeReal_le_of_disjoint_setAverage` for Eq. (8)).
* Theorem 2.6 & Eq. (10)–(11):
  `bloExtremalTail_le_inv_one_add_pow_floor`,
  `bloExtremalTail_le_min_one_exp`, `normalized_blo_tail_le`.
* Theorem 2.7 & Eq. (3)–(4):
  `bloOneSidedBound`, `bloOneSidedBound_def`,
  `bloOneSidedBound_of_nonpos`, `bloOneSidedBound_of_pos`,
  `volume_gt_sub_essInf_eq_zero_of_bloSeminormOn_eq_zero`,
  `one_sided_john_nirenberg_blo_of_pos`,
  `one_sided_john_nirenberg_blo`,
  `one_sided_john_nirenberg_blo_exp`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_10892

/-! ### 1. Unconditional Real Affine Covariance of `bloSeminormOnReal` -/

section AffineInvariance

/-- Positive affine covariance of the real-valued localized $\mathrm{BLO}$ seminorm: for every
`a > 0`, `b : ℝ`, `f : ℝ → ℝ`, and `I₀ : Set ℝ`,
`bloSeminormOnReal (fun x ↦ a * f x + b) I₀ = a * bloSeminormOnReal f I₀`. -/
theorem bloSeminormOnReal_affine_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) (f : ℝ → ℝ)
    (I₀ : Set ℝ) :
    bloSeminormOnReal (fun x ↦ a * f x + b) I₀ = a * bloSeminormOnReal f I₀ := by
  rw [bloSeminormOnReal_def, bloSeminormOn_const_mul_add_of_pos ha b f I₀,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, ← bloSeminormOnReal_def]

/-- Adding a constant leaves `MeasureTheory.bloSeminormOnReal` unchanged. -/
@[simp]
theorem bloSeminormOnReal_add_const (f : ℝ → ℝ) (b : ℝ) (I₀ : Set ℝ) :
    bloSeminormOnReal (fun x ↦ f x + b) I₀ = bloSeminormOnReal f I₀ := by
  simpa using bloSeminormOnReal_affine_of_pos zero_lt_one b f I₀

/-- Subtracting a constant leaves `MeasureTheory.bloSeminormOnReal` unchanged. -/
@[simp]
theorem bloSeminormOnReal_sub_const (f : ℝ → ℝ) (b : ℝ) (I₀ : Set ℝ) :
    bloSeminormOnReal (fun x ↦ f x - b) I₀ = bloSeminormOnReal f I₀ := by
  simpa only [sub_eq_add_neg] using bloSeminormOnReal_add_const f (-b) I₀

end AffineInvariance

/-! ### 2. Normalized Admissible Class and Extremal Tail Distribution -/

section NormalizedAdmissibleClass

/-- Normalized admissible pair `(I, g)` for the one-dimensional $\mathrm{BLO}$ stopping-time
argument: `I` is a nondegenerate bounded interval, `g` is integrable and almost everywhere
nonnegative on `I`, its set average on `I` is at most `1`, and `bloSeminormOn g I ≤ 1`. -/
def IsNormalizedBLOAdmissible (I : Set ℝ) (g : ℝ → ℝ) : Prop :=
  IsBoundedInterval I ∧ IntegrableOn g I volume ∧
    (0 ≤ᵐ[volume.restrict I] g) ∧ (⨍ x in I, g x ≤ 1) ∧ bloSeminormOn g I ≤ 1

/-- Definitional unfolding of `IsNormalizedBLOAdmissible`. -/
theorem isNormalizedBLOAdmissible_def (I : Set ℝ) (g : ℝ → ℝ) :
    IsNormalizedBLOAdmissible I g =
      (IsBoundedInterval I ∧ IntegrableOn g I volume ∧
        (0 ≤ᵐ[volume.restrict I] g) ∧ (⨍ x in I, g x ≤ 1) ∧ bloSeminormOn g I ≤ 1) := rfl

@[simp, grind =]
theorem isNormalizedBLOAdmissible_iff {I : Set ℝ} {g : ℝ → ℝ} :
    IsNormalizedBLOAdmissible I g ↔
      IsBoundedInterval I ∧ IntegrableOn g I volume ∧
        (0 ≤ᵐ[volume.restrict I] g) ∧ (⨍ x in I, g x ≤ 1) ∧ bloSeminormOn g I ≤ 1 := Iff.rfl

/-- Real-seminorm characterization of `IsNormalizedBLOAdmissible` in terms of
`MeasureTheory.MemBLOOn` and `MeasureTheory.bloSeminormOnReal`. -/
theorem isNormalizedBLOAdmissible_iff_real {I : Set ℝ} {g : ℝ → ℝ} :
    IsNormalizedBLOAdmissible I g ↔
      IsBoundedInterval I ∧ MemBLOOn g I ∧ (0 ≤ᵐ[volume.restrict I] g) ∧
        (⨍ x in I, g x ≤ 1) ∧ bloSeminormOnReal g I ≤ 1 := by
  rw [isNormalizedBLOAdmissible_iff]
  refine ⟨fun ⟨hI, hg_int, hnonneg, havg, hblo⟩ ↦ ?_,
    fun ⟨hI, hmem, hnonneg, havg, hblo_real⟩ ↦ ?_⟩
  · refine ⟨hI, memBLOOn_iff.mpr ⟨hg_int, hblo.trans_lt ENNReal.one_lt_top⟩,
      hnonneg, havg, ?_⟩
    rw [bloSeminormOnReal_def]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hblo
  · refine ⟨hI, hmem.integrableOn, hnonneg, havg, ?_⟩
    rw [← ofReal_bloSeminormOnReal hmem]
    exact (ENNReal.ofReal_le_ofReal hblo_real).trans_eq ENNReal.ofReal_one

/-- For every nondegenerate bounded interval `I`, the zero function belongs to
`IsNormalizedBLOAdmissible I`. -/
theorem isNormalizedBLOAdmissible_zero {I : Set ℝ} (hI : IsBoundedInterval I) :
    IsNormalizedBLOAdmissible I 0 := by
  refine isNormalizedBLOAdmissible_iff.mpr
    ⟨hI, integrableOn_zero, ae_of_all _ fun _ ↦ le_rfl, ?_, by simp⟩
  simp

/-- Set of relative upper-level measures `volume.real {x ∈ I | t < g x} / volume.real I` ranged
over all normalized admissible pairs `(I, g)` at threshold `t`. -/
noncomputable def normalizedBLOTailSet (t : ℝ) : Set ℝ :=
  (fun p : Set ℝ × (ℝ → ℝ) ↦ volume.real {x ∈ p.1 | t < p.2 x} / volume.real p.1) ''
    {p : Set ℝ × (ℝ → ℝ) | IsNormalizedBLOAdmissible p.1 p.2}

/-- Definitional unfolding of `normalizedBLOTailSet`. -/
theorem normalizedBLOTailSet_def (t : ℝ) :
    normalizedBLOTailSet t =
      (fun p : Set ℝ × (ℝ → ℝ) ↦ volume.real {x ∈ p.1 | t < p.2 x} / volume.real p.1) ''
        {p : Set ℝ × (ℝ → ℝ) | IsNormalizedBLOAdmissible p.1 p.2} := rfl

/-- Extremal tail distribution function `Φ(t) = sSup (normalizedBLOTailSet t)` over all normalized
admissible pairs `(I, g)`. -/
noncomputable def bloExtremalTail (t : ℝ) : ℝ :=
  sSup (normalizedBLOTailSet t)

/-- Definitional unfolding of `bloExtremalTail`. -/
theorem bloExtremalTail_def (t : ℝ) :
    bloExtremalTail t = sSup (normalizedBLOTailSet t) := rfl

private lemma div_volumeReal_gt_le_one_of_isBoundedInterval {I : Set ℝ} (hI : IsBoundedInterval I)
    (g : ℝ → ℝ) (t : ℝ) :
    volume.real {x ∈ I | t < g x} / volume.real I ≤ 1 := by
  have hle : volume.real {x ∈ I | t < g x} ≤ volume.real I := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono hI.volume_lt_top.ne (measure_mono fun _ hx ↦ hx.1)
  exact (div_le_one hI.volumeReal_pos).mpr hle

/-- For every threshold `t`, `normalizedBLOTailSet t` is nonempty. -/
theorem normalizedBLOTailSet_nonempty (t : ℝ) : (normalizedBLOTailSet t).Nonempty :=
  ⟨_, (Ioo 0 1, 0), isNormalizedBLOAdmissible_zero (isBoundedInterval_Ioo zero_lt_one), rfl⟩

/-- For every threshold `t`, `normalizedBLOTailSet t` is bounded above. -/
theorem bddAbove_normalizedBLOTailSet (t : ℝ) : BddAbove (normalizedBLOTailSet t) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨I, g⟩, hg, rfl⟩
  exact div_volumeReal_gt_le_one_of_isBoundedInterval (isNormalizedBLOAdmissible_iff.mp hg).1 g t

/-- For every threshold `t`, `0 ≤ bloExtremalTail t`. -/
theorem bloExtremalTail_nonneg (t : ℝ) : 0 ≤ bloExtremalTail t := by
  rw [bloExtremalTail_def]
  obtain ⟨y, ⟨⟨I, g⟩, hg, rfl⟩⟩ := normalizedBLOTailSet_nonempty t
  exact (div_nonneg measureReal_nonneg measureReal_nonneg).trans
    (le_csSup (bddAbove_normalizedBLOTailSet t) ⟨(I, g), hg, rfl⟩)

/-- For every threshold `t`, `bloExtremalTail t ≤ 1`. -/
theorem bloExtremalTail_le_one (t : ℝ) : bloExtremalTail t ≤ 1 := by
  rw [bloExtremalTail_def]
  refine csSup_le (normalizedBLOTailSet_nonempty t) ?_
  rintro _ ⟨⟨I, g⟩, hg, rfl⟩
  exact div_volumeReal_gt_le_one_of_isBoundedInterval (isNormalizedBLOAdmissible_iff.mp hg).1 g t

/-- Every normalized admissible pair `(I, g)` has relative upper-level measure at threshold `t`
at most `bloExtremalTail t`. -/
theorem div_volumeReal_gt_le_bloExtremalTail {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsNormalizedBLOAdmissible I g) (t : ℝ) :
    volume.real {x ∈ I | t < g x} / volume.real I ≤ bloExtremalTail t := by
  rw [bloExtremalTail_def]
  exact le_csSup (bddAbove_normalizedBLOTailSet t) ⟨(I, g), hg, rfl⟩

/-- For `0 ≤ c`, `bloExtremalTail t ≤ c` holds if and only if every normalized admissible pair
`(I, g)` satisfies `volume.real {x ∈ I | t < g x} / volume.real I ≤ c`. -/
theorem bloExtremalTail_le_iff {t c : ℝ} (hc : 0 ≤ c) :
    bloExtremalTail t ≤ c ↔
      ∀ ⦃I : Set ℝ⦄ ⦃g : ℝ → ℝ⦄, IsNormalizedBLOAdmissible I g →
        volume.real {x ∈ I | t < g x} / volume.real I ≤ c := by
  refine ⟨fun hle I g hg ↦ (div_volumeReal_gt_le_bloExtremalTail hg t).trans hle, fun h ↦ ?_⟩
  rw [bloExtremalTail_def]
  refine Real.sSup_le ?_ hc
  rintro _ ⟨⟨I, g⟩, hg, rfl⟩
  exact h hg

end NormalizedAdmissibleClass

/-! ### 3. Stopping-Time Renormalization and Functional Recursion -/

section StoppingTimeRecursion

private lemma restrict_ne_zero_of_isBoundedInterval {J : Set ℝ} (hJ : IsBoundedInterval J) :
    volume.restrict J ≠ 0 := fun h0 ↦
  hJ.volume_pos.ne' (by simpa using congrArg (fun ν : Measure ℝ ↦ ν univ) h0)

private lemma setIntegral_eq_mul_setAverage_of_isBoundedInterval {J : Set ℝ}
    (hJ : IsBoundedInterval J) (g : ℝ → ℝ) :
    ∫ x in J, g x = volume.real J * ⨍ x in J, g x := by
  rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hJ.volumeReal_pos.ne', one_mul]

/-- On any bounded subinterval `J ⊆ I` where an admissible function `g` has exact average `1 + δ`
(`0 < δ`), one has `δ ≤ essInf g (volume.restrict J)` and the shifted function `x ↦ g x - δ` is
again normalized admissible on `J`. -/
theorem le_essInf_and_isNormalizedBLOAdmissible_sub {I J : Set ℝ} {g : ℝ → ℝ} {δ : ℝ}
    (hg : IsNormalizedBLOAdmissible I g) (hδ : 0 < δ) (hsub : J ⊆ I)
    (hJ : IsBoundedInterval J) (havg : ⨍ x in J, g x = 1 + δ) :
    δ ≤ essInf g (volume.restrict J) ∧
      IsNormalizedBLOAdmissible J (fun x ↦ g x - δ) := by
  obtain ⟨_, hg_int, hnonneg, _, hblo⟩ := isNormalizedBLOAdmissible_iff.mp hg
  have hgJ : IntegrableOn g J volume := hg_int.mono_set hsub
  have hnonnegJ : 0 ≤ᵐ[volume.restrict J] g := ae_restrict_of_ae_restrict_of_subset hsub hnonneg
  have hbddJ : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict J, m ≤ g x := ⟨0, hnonnegJ⟩
  let mJ : ℝ := essInf g (volume.restrict J)
  have hmJ_nonneg : 0 ≤ mJ :=
    (le_essInf_iff_ae_le (restrict_ne_zero_of_isBoundedInterval hJ) hbddJ).mpr hnonnegJ
  have hmJ_le_avg : mJ ≤ 1 + δ :=
    havg ▸ essInf_le_setAverage hJ.volume_pos.ne' hJ.volume_lt_top.ne hgJ hbddJ
  have hosc_le : ENNReal.ofReal ((1 + δ) - mJ) ≤ 1 := by
    rw [← havg, ← bloOscillation_eq_ofReal_setAverage_sub_essInf hJ.volume_pos.ne'
      hJ.volume_lt_top.ne hgJ hbddJ]
    exact (bloOscillation_le_bloSeminormOn hsub hJ).trans hblo
  have hadd_le : 1 + ENNReal.ofReal δ ≤ 1 + ENNReal.ofReal mJ := by
    calc (1 : ℝ≥0∞) + ENNReal.ofReal δ
        = ENNReal.ofReal (1 + δ) := by
          rw [ENNReal.ofReal_add zero_le_one hδ.le, ENNReal.ofReal_one]
      _ = ENNReal.ofReal (((1 + δ) - mJ) + mJ) := by ring_nf
      _ = ENNReal.ofReal ((1 + δ) - mJ) + ENNReal.ofReal mJ :=
          ENNReal.ofReal_add (sub_nonneg.mpr hmJ_le_avg) hmJ_nonneg
      _ ≤ 1 + ENNReal.ofReal mJ := add_le_add_left hosc_le _
  have hδ_le_mJ : δ ≤ mJ :=
    (ENNReal.ofReal_le_ofReal_iff hmJ_nonneg).mp
      ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hadd_le)
  refine ⟨hδ_le_mJ, isNormalizedBLOAdmissible_iff.mpr ⟨hJ, ?_, ?_, ?_, ?_⟩⟩
  · exact hgJ.sub (integrableOn_const hJ.volume_lt_top.ne)
  · exact (ae_essInf_le_of_bddBelow hbddJ).mono fun x hx ↦ sub_nonneg.mpr (hδ_le_mJ.trans hx)
  · have hδ_int : IntegrableOn (fun _ : ℝ ↦ δ) J volume := integrableOn_const hJ.volume_lt_top.ne
    rw [setAverage_eq, integral_sub hgJ hδ_int, smul_sub, ← setAverage_eq, ← setAverage_eq,
      setAverage_const hJ.volume_pos.ne' hJ.volume_lt_top.ne δ, havg]
    linarith
  · rw [bloSeminormOn_sub_const]
    exact (bloSeminormOn_mono hsub).trans hblo

/-- **Stopping-Time Recursion**: for every `δ > 0` and every `t ≥ 1 + δ`,
`bloExtremalTail t ≤ 1 / (1 + δ) * bloExtremalTail (t - δ)`. -/
theorem bloExtremalTail_le_div_one_add {δ t : ℝ} (hδ : 0 < δ) (ht : 1 + δ ≤ t) :
    bloExtremalTail t ≤ 1 / (1 + δ) * bloExtremalTail (t - δ) := by
  have ha_pos : 0 < 1 + δ := by linarith
  have hrhs_nonneg : 0 ≤ 1 / (1 + δ) * bloExtremalTail (t - δ) :=
    mul_nonneg (one_div_nonneg.mpr ha_pos.le) (bloExtremalTail_nonneg (t - δ))
  rw [bloExtremalTail_le_iff hrhs_nonneg]
  intro I g hg
  obtain ⟨hI, hg_int, hnonneg, havg_le, _⟩ := isNormalizedBLOAdmissible_iff.mp hg
  obtain ⟨ι, hcount, J, hdisj, hJ, _, hae_cov⟩ :=
    exists_risingSun_indexed hI hg_int (a := 1 + δ) (havg_le.trans (by linarith))
  have : Countable ι := hcount
  obtain ⟨hsum_J, hlen_le⟩ :=
    summable_and_mul_tsum_volumeReal_le_of_disjoint_setAverage hI hg_int hnonneg ha_pos hdisj
      (fun j ↦ ⟨(hJ j).1, (hJ j).2.1, (hJ j).2.2.2⟩)
  have hint_le_vol : ∫ x in I, g x ≤ volume.real I := by
    rw [setIntegral_eq_mul_setAverage_of_isBoundedInterval hI g]
    exact (mul_le_mul_of_nonneg_left havg_le hI.volumeReal_pos.le).trans_eq (mul_one _)
  have htsum_J_le : ∑' j : ι, volume.real (J j) ≤ 1 / (1 + δ) * volume.real I := by
    rw [one_div_mul_eq_div, le_div_iff₀' ha_pos]
    exact hlen_le.trans hint_le_vol
  let h : ℝ → ℝ := fun x ↦ g x - δ
  have htail_le_j : ∀ j : ι,
      volume.real {x ∈ J j | t < g x} ≤ bloExtremalTail (t - δ) * volume.real (J j) := by
    intro j
    have hadm_j : IsNormalizedBLOAdmissible (J j) h :=
      (le_essInf_and_isNormalizedBLOAdmissible_sub hg hδ (hJ j).2.1 (hJ j).1 (hJ j).2.2.2).2
    have hset_eq : {x ∈ J j | t < g x} = {x ∈ J j | t - δ < h x} := by
      ext x
      simp [h, sub_lt_sub_iff_right]
    rw [hset_eq, ← div_le_iff₀ (hJ j).1.volumeReal_pos]
    exact div_volumeReal_gt_le_bloExtremalTail hadm_j (t - δ)
  have htail_le_vol_j : ∀ j : ι, volume.real {x ∈ J j | t < g x} ≤ volume.real (J j) := fun j ↦ by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (hJ j).1.volume_lt_top.ne (measure_mono (sep_subset _ _))
  have hsum_tail : Summable (fun j : ι ↦ volume.real {x ∈ J j | t < g x}) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) htail_le_vol_j hsum_J
  have hae_sub : {x ∈ I | t < g x} ≤ᵐ[volume] ⋃ j : ι, {x ∈ J j | t < g x} := by
    refine hae_cov.mono fun x hx hxt ↦ ?_
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hx ⟨hxt.1, ht.trans_lt hxt.2⟩)
    exact mem_iUnion.mpr ⟨j, hj, hxt.2⟩
  have hvol_le_tsum : volume.real {x ∈ I | t < g x} ≤
      ∑' j : ι, volume.real {x ∈ J j | t < g x} := by
    have hvol_enn : volume {x ∈ I | t < g x} ≤
        ENNReal.ofReal (∑' j : ι, volume.real {x ∈ J j | t < g x}) := by
      calc volume {x ∈ I | t < g x}
          ≤ volume (⋃ j : ι, {x ∈ J j | t < g x}) := measure_mono_ae hae_sub
        _ ≤ ∑' j : ι, volume {x ∈ J j | t < g x} := measure_iUnion_le _
        _ = ∑' j : ι, ENNReal.ofReal (volume.real {x ∈ J j | t < g x}) := by
            refine tsum_congr fun j ↦ ?_
            have hfin : volume {x ∈ J j | t < g x} ≠ ∞ :=
              ((measure_mono (sep_subset _ _)).trans_lt (hJ j).1.volume_lt_top).ne
            rw [measureReal_def, ENNReal.ofReal_toReal hfin]
        _ = ENNReal.ofReal (∑' j : ι, volume.real {x ∈ J j | t < g x}) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_tail).symm
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_enn).trans_eq
      (ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg))
  have hvol_bound : volume.real {x ∈ I | t < g x} ≤
      (1 / (1 + δ) * bloExtremalTail (t - δ)) * volume.real I := by
    calc volume.real {x ∈ I | t < g x}
        ≤ ∑' j : ι, volume.real {x ∈ J j | t < g x} := hvol_le_tsum
      _ ≤ ∑' j : ι, (bloExtremalTail (t - δ) * volume.real (J j)) :=
          hsum_tail.tsum_le_tsum htail_le_j (hsum_J.mul_left _)
      _ = bloExtremalTail (t - δ) * ∑' j : ι, volume.real (J j) := tsum_mul_left
      _ ≤ bloExtremalTail (t - δ) * (1 / (1 + δ) * volume.real I) :=
          mul_le_mul_of_nonneg_left htsum_J_le (bloExtremalTail_nonneg (t - δ))
      _ = (1 / (1 + δ) * bloExtremalTail (t - δ)) * volume.real I := by ring
  exact (div_le_iff₀ hI.volumeReal_pos).mpr hvol_bound

end StoppingTimeRecursion

/-! ### 4. Normalized Distribution Estimate -/

section NormalizedDistributionEstimate

private lemma bloExtremalTail_le_inv_one_add_pow_mul {δ : ℝ} (hδ : 0 < δ) :
    ∀ (n : ℕ) {t : ℝ}, 1 ≤ t - (n : ℝ) * δ →
      bloExtremalTail t ≤ ((1 + δ)⁻¹) ^ n * bloExtremalTail (t - (n : ℝ) * δ)
  | 0, t, _ => by simp
  | n + 1, t, ht => by
    have hstep_t : 1 + δ ≤ t - (n : ℝ) * δ := by
      push_cast at ht
      linarith
    have hprev : 1 ≤ t - (n : ℝ) * δ := by linarith
    have hih := bloExtremalTail_le_inv_one_add_pow_mul hδ n hprev
    have hrec := bloExtremalTail_le_div_one_add hδ hstep_t
    have hsub_eq : t - (n : ℝ) * δ - δ = t - ((n + 1 : ℕ) : ℝ) * δ := by
      push_cast
      ring
    rw [one_div, hsub_eq] at hrec
    have hpow_nonneg : 0 ≤ ((1 + δ)⁻¹) ^ n := pow_nonneg (inv_nonneg.mpr (by linarith)) n
    calc bloExtremalTail t
        ≤ ((1 + δ)⁻¹) ^ n * bloExtremalTail (t - (n : ℝ) * δ) := hih
      _ ≤ ((1 + δ)⁻¹) ^ n * ((1 + δ)⁻¹ * bloExtremalTail (t - ((n + 1 : ℕ) : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left hrec hpow_nonneg
      _ = ((1 + δ)⁻¹) ^ (n + 1) * bloExtremalTail (t - ((n + 1 : ℕ) : ℝ) * δ) := by
          rw [pow_succ, mul_assoc]

/-- Discrete stopping-step estimate: for `0 < δ` and `1 ≤ t`, setting `n = ⌊(t - 1) / δ⌋₊` yields
`1 ≤ t - n * δ < 1 + δ` and `bloExtremalTail t ≤ ((1 + δ)⁻¹) ^ ⌊(t - 1) / δ⌋₊`. -/
theorem bloExtremalTail_le_inv_one_add_pow_floor {δ t : ℝ} (hδ : 0 < δ) (ht : 1 ≤ t) :
    (1 ≤ t - (⌊(t - 1) / δ⌋₊ : ℝ) * δ ∧ t - (⌊(t - 1) / δ⌋₊ : ℝ) * δ < 1 + δ) ∧
      bloExtremalTail t ≤ ((1 + δ)⁻¹) ^ ⌊(t - 1) / δ⌋₊ := by
  let n : ℕ := ⌊(t - 1) / δ⌋₊
  have hn_le : (n : ℝ) * δ ≤ t - 1 :=
    ( le_div_iff₀ hδ ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hδ.le))
  have hn_lt : t - 1 < ((n : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((t - 1) / δ))
  have hlo : 1 ≤ t - (n : ℝ) * δ := by linarith
  have hhi : t - (n : ℝ) * δ < 1 + δ := by linarith
  refine ⟨⟨hlo, hhi⟩, ?_⟩
  calc bloExtremalTail t
      ≤ ((1 + δ)⁻¹) ^ n * bloExtremalTail (t - (n : ℝ) * δ) :=
        bloExtremalTail_le_inv_one_add_pow_mul hδ n hlo
    _ ≤ ((1 + δ)⁻¹) ^ n * 1 :=
        mul_le_mul_of_nonneg_left (bloExtremalTail_le_one _)
          (pow_nonneg (inv_nonneg.mpr (by linarith)) n)
    _ = ((1 + δ)⁻¹) ^ n := mul_one _

private lemma bloExtremalTail_le_exp_one_sub {t : ℝ} (ht : 1 ≤ t) :
    bloExtremalTail t ≤ Real.exp (1 - t) := by
  have htend_floor :
      Tendsto (fun δ : ℝ ↦ (⌊(t - 1) / δ⌋₊ : ℝ) * δ) (𝓝[>] 0) (𝓝 (t - 1)) := by
    have htend_lo : Tendsto (fun δ : ℝ ↦ t - 1 - δ) (𝓝[>] 0) (𝓝 (t - 1)) := by
      have hcont : Continuous (fun δ : ℝ ↦ t - 1 - δ) := by fun_prop
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hhi := (bloExtremalTail_le_inv_one_add_pow_floor hδ ht).1.2
      linarith
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hlo := (bloExtremalTail_le_inv_one_add_pow_floor hδ ht).1.1
      linarith
  have htend_log : Tendsto (fun δ : ℝ ↦ δ⁻¹ * Real.log (1 + δ)) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul] using (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero_right
  have htend_rhs :
      Tendsto (fun δ : ℝ ↦
        Real.exp (-(((⌊(t - 1) / δ⌋₊ : ℝ) * δ) * (δ⁻¹ * Real.log (1 + δ)))))
        (𝓝[>] 0) (𝓝 (Real.exp (1 - t))) := by
    have hexp :=
      (Real.continuous_exp.tendsto (-((t - 1) * 1))).comp (htend_floor.mul htend_log).neg
    simpa only [Function.comp_def, show -((t - 1) * 1) = 1 - t by ring] using hexp
  refine ge_of_tendsto htend_rhs ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hstep := (bloExtremalTail_le_inv_one_add_pow_floor hδ ht).2
  have h1δ : 0 < 1 + δ := by linarith
  have hpow_pos : 0 < ((1 + δ)⁻¹) ^ ⌊(t - 1) / δ⌋₊ := pow_pos (inv_pos.mpr h1δ) _
  refine hstep.trans_eq ?_
  rw [← Real.exp_log hpow_pos, Real.log_pow, Real.log_inv]
  congr 1
  field_simp [hδ.ne']

/-- **Normalized Extremal Tail Bound**: for every `t ≥ 0`,
`bloExtremalTail t ≤ min 1 (Real.exp (1 - t))`. -/
theorem bloExtremalTail_le_min_one_exp {t : ℝ} (ht : 0 ≤ t) :
    bloExtremalTail t ≤ min 1 (Real.exp (1 - t)) := by
  refine le_min (bloExtremalTail_le_one t) ?_
  rcases Nat.eq_zero_or_pos ⌊t⌋₊ with hfloor0 | hfloor_pos
  · have ht1 : t < 1 := by
      simpa [hfloor0] using Nat.lt_floor_add_one t
    exact (bloExtremalTail_le_one t).trans (Real.one_le_exp (by linarith))
  · have ht1 : 1 ≤ t :=
      (Nat.one_le_cast.mpr hfloor_pos).trans (Nat.floor_le ht)
    exact bloExtremalTail_le_exp_one_sub ht1

/-- **Normalized $\mathrm{BLO}$ Tail Estimate**: for every normalized admissible pair `(I, g)` and
every `t ≥ 0`, `volume.real {x ∈ I | t < g x} / volume.real I ≤ min 1 (Real.exp (1 - t))`. -/
theorem normalized_blo_tail_le {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsNormalizedBLOAdmissible I g) {t : ℝ} (ht : 0 ≤ t) :
    volume.real {x ∈ I | t < g x} / volume.real I ≤ min 1 (Real.exp (1 - t)) :=
  (div_volumeReal_gt_le_bloExtremalTail hg t).trans (bloExtremalTail_le_min_one_exp ht)

end NormalizedDistributionEstimate

/-! ### 5. Sharp One-Sided John--Nirenberg Inequality for $\mathrm{BLO}$ -/

section OneSidedJohnNirenberg

/-- Sharp one-sided John--Nirenberg upper-bound profile at localized $\mathrm{BLO}$ seminorm `B`
and threshold `t`: `0` when `B ≤ 0`, and `min 1 (Real.exp (1 - t / B))` when `0 < B`. -/
noncomputable def bloOneSidedBound (B t : ℝ) : ℝ :=
  if B ≤ 0 then 0 else min 1 (Real.exp (1 - t / B))

/-- Definitional unfolding of `bloOneSidedBound`. -/
theorem bloOneSidedBound_def (B t : ℝ) :
    bloOneSidedBound B t = if B ≤ 0 then 0 else min 1 (Real.exp (1 - t / B)) := rfl

@[simp]
theorem bloOneSidedBound_of_nonpos {B : ℝ} (hB : B ≤ 0) (t : ℝ) :
    bloOneSidedBound B t = 0 := by
  simp [bloOneSidedBound_def, hB]

/-- When `0 < B`, `bloOneSidedBound B t` equals `min 1 (Real.exp (1 - t / B))`. -/
theorem bloOneSidedBound_of_pos {B : ℝ} (hB : 0 < B) (t : ℝ) :
    bloOneSidedBound B t = min 1 (Real.exp (1 - t / B)) := by
  simp [bloOneSidedBound_def, not_le.mpr hB]

/-- When `bloSeminormOn f I₀ = 0`, for every bounded subinterval `I ⊆ I₀` and every `t > 0`, the
upper-level set `{x ∈ I | t < f x - essInf f (volume.restrict I)}` has Lebesgue measure zero. -/
theorem volume_gt_sub_essInf_eq_zero_of_bloSeminormOn_eq_zero {I₀ : Set ℝ}
    {f : ℝ → ℝ} (h0 : bloSeminormOn f I₀ = 0) {I : Set ℝ} (hsub : I ⊆ I₀)
    (hI : IsBoundedInterval I) {t : ℝ} (ht : 0 < t) :
    volume {x ∈ I | t < f x - essInf f (volume.restrict I)} = 0 := by
  have hae : ∀ᵐ x ∂volume, x ∈ I → f x = essInf f (volume.restrict I) :=
    (ae_restrict_iff' hI.measurableSet).mp
      (ae_eq_essInf_of_bloSeminormOn_eq_zero h0 hsub hI)
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae] with x hx hmem
  have heq : f x = essInf f (volume.restrict I) := hx hmem.1
  linarith [hmem.2, ht]

/-- **Sharp One-Sided John--Nirenberg Inequality for $\mathrm{BLO}$ (Positive Seminorm Form)**:
for every nondegenerate bounded interval `I₀`, every `f ∈ BLO(I₀)` with
`0 < bloSeminormOnReal f I₀`, every bounded subinterval `I ⊆ I₀`, and every `t > 0`,
`volume.real {x ∈ I | t < f x - essInf f (volume.restrict I)} / volume.real I ≤
min 1 (Real.exp (1 - t / bloSeminormOnReal f I₀))`. -/
theorem one_sided_john_nirenberg_blo_of_pos {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) (hpos : 0 < bloSeminormOnReal f I₀)
    {I : Set ℝ} (hsub : I ⊆ I₀) (hI : IsBoundedInterval I) {t : ℝ} (ht : 0 < t) :
    volume.real {x ∈ I | t < f x - essInf f (volume.restrict I)} / volume.real I ≤
      min 1 (Real.exp (1 - t / bloSeminormOnReal f I₀)) := by
  let B : ℝ := bloSeminormOnReal f I₀
  have hB_pos : 0 < B := hpos
  let m : ℝ := essInf f (volume.restrict I)
  let g : ℝ → ℝ := fun x ↦ B⁻¹ * f x + (-B⁻¹ * m)
  have hB_inv_pos : 0 < B⁻¹ := inv_pos.mpr hB_pos
  have hg_I₀ : MemBLOOn g I₀ :=
    hf.const_mul_add_of_nonneg hB_inv_pos.le (-B⁻¹ * m) hI₀
  have hg_I : MemBLOOn g I := hg_I₀.mono hsub
  have hg_eq : ∀ x : ℝ, g x = (f x - m) / B := fun x ↦ by
    dsimp [g]
    field_simp [hB_pos.ne']
    ring
  have hg_nonneg : 0 ≤ᵐ[volume.restrict I] g := by
    refine (hf.ae_essInf_le hsub hI).mono fun x hx ↦ ?_
    rw [hg_eq]
    exact div_nonneg (sub_nonneg.mpr hx) hB_pos.le
  have hg_avg_le : ⨍ x in I, g x ≤ 1 := by
    have hfI : IntegrableOn f I volume := hf.integrableOn_subset hsub
    have hm_int : IntegrableOn (fun _ : ℝ ↦ -B⁻¹ * m) I volume :=
      integrableOn_const hI.volume_lt_top.ne
    have havg_eq : ⨍ x in I, g x = B⁻¹ * ((⨍ x in I, f x) - m) := by
      dsimp [g]
      rw [setAverage_eq, integral_add (hfI.const_mul B⁻¹) hm_int, integral_const_mul,
        smul_add, smul_eq_mul, smul_eq_mul, setIntegral_const, smul_eq_mul,
        inv_mul_cancel_left₀ hI.volumeReal_pos.ne', setAverage_eq, smul_eq_mul]
      ring
    rw [havg_eq]
    exact (mul_le_mul_of_nonneg_left (hf.setAverage_sub_essInf_le hsub hI) hB_inv_pos.le).trans_eq
      (inv_mul_cancel₀ hB_pos.ne')
  have hg_blo_le : bloSeminormOnReal g I ≤ 1 := by
    refine (hg_I₀.bloSeminormOnReal_mono hsub).trans ?_
    dsimp [g]
    rw [bloSeminormOnReal_affine_of_pos hB_inv_pos (-B⁻¹ * m) f I₀]
    exact (inv_mul_cancel₀ hB_pos.ne').le
  have hg_adm : IsNormalizedBLOAdmissible I g :=
    isNormalizedBLOAdmissible_iff_real.mpr ⟨hI, hg_I, hg_nonneg, hg_avg_le, hg_blo_le⟩
  have hset_eq : {x ∈ I | t < f x - m} = {x ∈ I | t / B < g x} := by
    ext x
    simp only [mem_sep_iff, hg_eq, div_lt_div_iff_of_pos_right hB_pos]
  rw [hset_eq]
  exact normalized_blo_tail_le hg_adm (div_nonneg ht.le hB_pos.le)

/-- **Sharp One-Sided John--Nirenberg Inequality for $\mathrm{BLO}$**: for every nondegenerate
bounded interval `I₀`, every `f ∈ BLO(I₀)`, every bounded subinterval `I ⊆ I₀`, and every `t > 0`,
`volume.real {x ∈ I | t < f x - essInf f (volume.restrict I)} / volume.real I ≤
bloOneSidedBound (bloSeminormOnReal f I₀) t`. -/
theorem one_sided_john_nirenberg_blo {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) {I : Set ℝ} (hsub : I ⊆ I₀)
    (hI : IsBoundedInterval I) {t : ℝ} (ht : 0 < t) :
    volume.real {x ∈ I | t < f x - essInf f (volume.restrict I)} / volume.real I ≤
      bloOneSidedBound (bloSeminormOnReal f I₀) t := by
  rcases le_or_gt (bloSeminormOnReal f I₀) 0 with hnonpos | hpos
  · rw [bloOneSidedBound_of_nonpos hnonpos]
    have hreal0 : bloSeminormOnReal f I₀ = 0 :=
      le_antisymm hnonpos (bloSeminormOnReal_nonneg f I₀)
    have hblo0 : bloSeminormOn f I₀ = 0 := by
      rw [← ofReal_bloSeminormOnReal hf, hreal0, ENNReal.ofReal_zero]
    have hvol0 : volume {x ∈ I | t < f x - essInf f (volume.restrict I)} = 0 :=
      volume_gt_sub_essInf_eq_zero_of_bloSeminormOn_eq_zero hblo0 hsub hI ht
    simp [measureReal_def, hvol0]
  · rw [bloOneSidedBound_of_pos hpos]
    exact one_sided_john_nirenberg_blo_of_pos hI₀ hf hpos hsub hI ht

/-- **Exponential $(e, 1)$ Form of the One-Sided John--Nirenberg Inequality for $\mathrm{BLO}$**:
for every nondegenerate bounded interval `I₀`, every `f ∈ BLO(I₀)` with
`0 < bloSeminormOnReal f I₀`, every bounded subinterval `I ⊆ I₀`, and every `t > 0`,
`volume.real {x ∈ I | t < f x - essInf f (volume.restrict I)} / volume.real I ≤
Real.exp 1 * Real.exp (-t / bloSeminormOnReal f I₀)`. -/
theorem one_sided_john_nirenberg_blo_exp {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) (hpos : 0 < bloSeminormOnReal f I₀)
    {I : Set ℝ} (hsub : I ⊆ I₀) (hI : IsBoundedInterval I) {t : ℝ} (ht : 0 < t) :
    volume.real {x ∈ I | t < f x - essInf f (volume.restrict I)} / volume.real I ≤
      Real.exp 1 * Real.exp (-t / bloSeminormOnReal f I₀) := by
  refine (one_sided_john_nirenberg_blo_of_pos hI₀ hf hpos hsub hI ht).trans ?_
  refine (min_le_right 1 _).trans_eq ?_
  rw [sub_eq_add_neg, Real.exp_add, neg_div]

end OneSidedJohnNirenberg

end Papers.arxiv_2608_10892
