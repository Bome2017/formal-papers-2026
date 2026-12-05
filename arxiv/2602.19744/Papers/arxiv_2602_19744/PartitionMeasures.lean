module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Schweiger, "Invariant measures for
   piecewise fractional linear maps", arXiv:2602.19744 (v1), https://arxiv.org/abs/2602.19744.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19744.MobiusMaps

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partition Pushforward Measures and Normalized Dual Interval Densities

Generic measure-theoretic infrastructure for piecewise fractional linear maps on $[0, 1]$
following Fritz Schweiger, *Invariant measures for piecewise fractional linear maps*
(`arXiv:2602.19744v1`). All results in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.19744».normDualDensity`,
  `Papers.«arxiv-2602.19744».abs_dualIntervalDensity_eq_mul_normDualDensity`,
  `Papers.«arxiv-2602.19744».normDualMeasure_pos_and_finite`,
  `Papers.«arxiv-2602.19744».dualIntervalMeasure_eq_smul_normDualMeasure`,
  `Papers.«arxiv-2602.19744».dualIntervalMeasure_pos_and_finite`:
  normalized dual interval density $1 / ((1 + \eta x)(1 + \theta x))$ and positivity/finiteness
  of the associated dual interval measures on $[0, 1]$.
- `Papers.«arxiv-2602.19744».measurePreserving_of_kuzmin_twoBranch`,
  `Papers.«arxiv-2602.19744».measurePreserving_of_kuzmin_fourBranch`,
  `Papers.«arxiv-2602.19744».withDensity_map_natBranch`,
  `Papers.«arxiv-2602.19744».measurePreserving_of_kuzmin_natBranch`:
  Kuzmin pushforward and measure-invariance theorems for two-branch, four-branch, and
  countably-many-branch piecewise Möbius maps on $[0, 1]$.
- `Papers.«arxiv-2602.19744».oneStepExtensionMeasure_pos`:
  strict positivity of the infinite-pole invariant measure of the $1$-step extension map.

## Source correspondence

- `InvariantMeasures.tex` (Section 0, lines 42–71):
  integral densities over dual intervals, Kuzmin equations on finite and countable partitions
  of $[0, 1]$, and positivity of the $1$-step extension measure.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_19744

open MeasureTheory Set Filter Function
open scoped Topology Interval Matrix ENNReal

section NormalizedDualDensity

/-- Normalized dual interval density $1 / ((1 + \eta x)(1 + \theta x))$ associated to a dual
interval $[\eta, \theta]$ with $\eta, \theta > -1$. -/
@[expose] noncomputable def normDualDensity (η θ x : ℝ) : ℝ :=
  1 / ((1 + η * x) * (1 + θ * x))

lemma normDualDensity_def (η θ x : ℝ) :
    normDualDensity η θ x = 1 / ((1 + η * x) * (1 + θ * x)) := rfl

lemma normDualDensity_comm (η θ x : ℝ) :
    normDualDensity η θ x = normDualDensity θ η x := by
  simp only [normDualDensity_def, mul_comm (1 + η * x)]

@[simp]
lemma normDualDensity_zero_zero (x : ℝ) :
    normDualDensity 0 0 x = 1 := by
  simp [normDualDensity_def]

/-- Factorization of the absolute dual interval density as the product of $\lvert \theta - \eta
\rvert$ and `normDualDensity`. -/
theorem abs_dualIntervalDensity_eq_mul_normDualDensity {η θ x : ℝ}
    (hη : 0 < 1 + η * x) (hθ : 0 < 1 + θ * x) :
    |dualIntervalDensity η θ x| = |θ - η| * normDualDensity η θ x := by
  rw [dualIntervalDensity_eq_sub_div η θ x (ne_of_gt hη) (ne_of_gt hθ),
    normDualDensity_def, abs_div, abs_of_pos (mul_pos hθ hη)]
  ring

/-- Measurability of the normalized dual interval density `normDualDensity η θ`. -/
lemma measurable_normDualDensity (η θ : ℝ) : Measurable (normDualDensity η θ) := by
  unfold normDualDensity
  exact measurable_const.div
    ((measurable_const.add (measurable_const.mul measurable_id)).mul
      (measurable_const.add (measurable_const.mul measurable_id)))

private lemma one_add_mul_bounds {a x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    min 1 (1 + a) ≤ 1 + a * x ∧ 1 + a * x ≤ max 1 (1 + a) := by
  have heq : 1 + a * x = (1 - x) * 1 + x * (1 + a) := by ring
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  rw [heq]
  constructor
  · calc min 1 (1 + a) = (1 - x) * min 1 (1 + a) + x * min 1 (1 + a) := by ring
      _ ≤ (1 - x) * 1 + x * (1 + a) :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hx1)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hx0)
  · calc (1 - x) * 1 + x * (1 + a)
        ≤ (1 - x) * max 1 (1 + a) + x * max 1 (1 + a) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hx1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hx0)
      _ = max 1 (1 + a) := by ring

private lemma one_add_mul_pos {a x : ℝ} (ha : -1 < a) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < 1 + a * x := by
  have hmin : 0 < min 1 (1 + a) := lt_min zero_lt_one (by linarith)
  exact lt_of_lt_of_le hmin (one_add_mul_bounds hx).1

/-- For $\eta, \theta > -1$, the measure with density `normDualDensity η θ` on $[0, 1]$ is
strictly positive and finite. -/
theorem normDualMeasure_pos_and_finite {η θ : ℝ} (hη : -1 < η) (hθ : -1 < θ) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (normDualDensity η θ x))
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ := by
  intro μ
  have hμ_eq : μ (Icc 0 1) =
      ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (normDualDensity η θ x) := by
    simp only [μ, withDensity_apply _ measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_self]
  rw [hμ_eq]
  set mη : ℝ := min 1 (1 + η)
  set mθ : ℝ := min 1 (1 + θ)
  set Mη : ℝ := max 1 (1 + η)
  set Mθ : ℝ := max 1 (1 + θ)
  have hmη : 0 < mη := lt_min zero_lt_one (by linarith)
  have hmθ : 0 < mθ := lt_min zero_lt_one (by linarith)
  have hMη : 0 < Mη := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMθ : 0 < Mθ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hvol : volume (Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  constructor
  · have hlower : ∀ x ∈ Icc (0 : ℝ) 1,
        ENNReal.ofReal (1 / (Mη * Mθ)) ≤ ENNReal.ofReal (normDualDensity η θ x) := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal ?_
      rw [normDualDensity_def]
      refine one_div_le_one_div_of_le
        (mul_pos (one_add_mul_pos hη hx) (one_add_mul_pos hθ hx)) ?_
      exact mul_le_mul (one_add_mul_bounds hx).2 (one_add_mul_bounds hx).2
        (le_of_lt (one_add_mul_pos hθ hx)) (le_of_lt hMη)
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (Mη * Mθ)) :=
          ENNReal.ofReal_pos.mpr (by positivity)
      _ = ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (1 / (Mη * Mθ)) := by
          rw [setLIntegral_const, hvol, mul_one]
      _ ≤ ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (normDualDensity η θ x) :=
          setLIntegral_mono' measurableSet_Icc hlower
  · have hupper : ∀ x ∈ Icc (0 : ℝ) 1,
        ENNReal.ofReal (normDualDensity η θ x) ≤ ENNReal.ofReal (1 / (mη * mθ)) := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal ?_
      rw [normDualDensity_def]
      refine one_div_le_one_div_of_le (mul_pos hmη hmθ) ?_
      exact mul_le_mul (one_add_mul_bounds hx).1 (one_add_mul_bounds hx).1
        (le_of_lt hmθ) (le_of_lt (one_add_mul_pos hη hx))
    calc ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (normDualDensity η θ x)
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (1 / (mη * mθ)) :=
          setLIntegral_mono' measurableSet_Icc hupper
      _ = ENNReal.ofReal (1 / (mη * mθ)) := by
          rw [setLIntegral_const, hvol, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top

/-- At $\eta = \theta = 0$, the normalized dual measure reduces to Lebesgue measure on $[0, 1]$. -/
theorem normDualMeasure_zero_zero :
    (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (normDualDensity 0 0 x)) =
      volume.restrict (Icc (0 : ℝ) 1) := by
  simp [normDualDensity_zero_zero]

/-- For $\eta, \theta > -1$, the dual interval measure on $[0, 1]$ is the scalar multiple of the
normalized dual measure by $\lvert \theta - \eta \rvert$. -/
theorem dualIntervalMeasure_eq_smul_normDualMeasure {η θ : ℝ} (hη : -1 < η) (hθ : -1 < θ) :
    (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal |dualIntervalDensity η θ x|) =
      ENNReal.ofReal |θ - η| • (volume.restrict (Icc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (normDualDensity η θ x)) := by
  refine Measure.ext fun E hE ↦ ?_
  simp only [smul_apply, smul_eq_mul, withDensity_apply _ hE, Measure.restrict_restrict hE]
  have hmeas : Measurable fun x ↦ ENNReal.ofReal (normDualDensity η θ x) :=
    ENNReal.measurable_ofReal.comp (measurable_normDualDensity η θ)
  rw [← lintegral_const_mul _ hmeas]
  refine setLIntegral_congr_fun (hE.inter measurableSet_Icc) fun x hx ↦ ?_
  rw [abs_dualIntervalDensity_eq_mul_normDualDensity
    (one_add_mul_pos hη hx.2) (one_add_mul_pos hθ hx.2), ENNReal.ofReal_mul (abs_nonneg _)]

/-- For distinct $\eta, \theta > -1$, the dual interval measure on $[0, 1]$ is strictly positive
and finite. -/
theorem dualIntervalMeasure_pos_and_finite {η θ : ℝ} (hne : η ≠ θ) (hη : -1 < η) (hθ : -1 < θ) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal |dualIntervalDensity η θ x|)
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ := by
  intro μ
  have hsmul := dualIntervalMeasure_eq_smul_normDualMeasure hη hθ
  have hnorm := normDualMeasure_pos_and_finite hη hθ
  have hdiff : 0 < |θ - η| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hc_pos : 0 < ENNReal.ofReal |θ - η| := ENNReal.ofReal_pos.mpr hdiff
  have hc_ne : ENNReal.ofReal |θ - η| ≠ 0 := ne_of_gt hc_pos
  have hc_top : ENNReal.ofReal |θ - η| ≠ ⊤ := ENNReal.ofReal_ne_top
  simp only [μ, hsmul, smul_apply, smul_eq_mul]
  exact ⟨ENNReal.mul_pos hc_ne (ne_of_gt hnorm.1),
    ENNReal.mul_lt_top hc_top.lt_top hnorm.2⟩

end NormalizedDualDensity

section BranchPushforward

private lemma lintegral_mobiusBranch_eq (ϕ : ℝ → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    {I E : Set ℝ} {h : ℝ → ℝ} (hE : MeasurableSet E)
    (hIsub : I ⊆ Ioo (0 : ℝ) 1)
    (hhnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
    (hmap : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M x ∈ I ∧ ϕ (mobiusEval M x) = x)
    (hsurj : ∀ y ∈ I, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M x = y)
    (hden : ∀ x ∈ Ioo (0 : ℝ) 1, M 0 0 + M 0 1 * x ≠ 0) :
    ∫⁻ y in (ϕ ⁻¹' E) ∩ I, ENNReal.ofReal (h y) =
      ∫⁻ x in E ∩ Ioo 0 1, ENNReal.ofReal (h (mobiusEval M x) * mobiusJacobian M x) := by
  have hinj : InjOn (mobiusEval M) (E ∩ Ioo 0 1) := by
    intro x hx y hy hxy
    have hx' := (hmap x hx.2).2
    have hy' := (hmap y hy.2).2
    rw [← hx', ← hy', hxy]
  have himg : mobiusEval M '' (E ∩ Ioo 0 1) = (ϕ ⁻¹' E) ∩ I := by
    ext y
    simp only [mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨x, ⟨hxE, hx01⟩, rfl⟩
      exact ⟨(hmap x hx01).2.symm ▸ hxE, (hmap x hx01).1⟩
    · rintro ⟨hyϕE, hyI⟩
      obtain ⟨x, hx01, rfl⟩ := hsurj y hyI
      exact ⟨x, ⟨(hmap x hx01).2 ▸ hyϕE, hx01⟩, rfl⟩
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul (hE.inter measurableSet_Ioo)
    (fun x hx ↦ (hasDerivAt_mobiusEval M x (hden x hx.2)).hasDerivWithinAt) hinj]
  refine setLIntegral_congr_fun (hE.inter measurableSet_Ioo) fun x hx ↦ ?_
  have hx01 : x ∈ Ioo (0 : ℝ) 1 := hx.2
  have hV01 : mobiusEval M x ∈ Icc (0 : ℝ) 1 :=
    Ioo_subset_Icc_self (hIsub (hmap x hx01).1)
  have hden_sq : 0 ≤ (M 0 0 + M 0 1 * x) ^ 2 := sq_nonneg _
  have hderiv_abs : |M.det / (M 0 0 + M 0 1 * x) ^ 2| = mobiusJacobian M x := by
    rw [mobiusJacobian_def, abs_div, abs_of_nonneg hden_sq]
  rw [hderiv_abs, ENNReal.ofReal_mul (hhnonneg _ hV01), mul_comm]

private lemma measurable_ofReal_mul_mobiusJacobian (M : Matrix (Fin 2) (Fin 2) ℝ)
    {h : ℝ → ℝ} (hhmeas : Measurable h) :
    Measurable fun x ↦ ENNReal.ofReal (h (mobiusEval M x) * mobiusJacobian M x) := by
  refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
  · exact hhmeas.comp ((measurable_const.add (measurable_const.mul measurable_id)).div
      (measurable_const.add (measurable_const.mul measurable_id)))
  · exact measurable_const.div
      ((measurable_const.add (measurable_const.mul measurable_id)).pow_const 2)

private lemma setLIntegral_inter_Icc_eq_Ioo (E : Set ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in E ∩ Icc (0 : ℝ) 1, f x = ∫⁻ x in E ∩ Ioo 0 1, f x := by
  have hae : (E ∩ Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] E ∩ Ioo 0 1 := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null (measure_singleton (0 : ℝ)) (measure_singleton (1 : ℝ)))
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_Ioo, mem_union,
      mem_singleton_iff] at hx ⊢
    by_contra! hne
    apply hx
    constructor
    · rintro ⟨hxE, hx0', hx1'⟩
      exact ⟨hxE, lt_of_le_of_ne hx0' (Ne.symm hne.1), lt_of_le_of_ne hx1' hne.2⟩
    · rintro ⟨hxE, hx0', hx1'⟩
      exact ⟨hxE, le_of_lt hx0', le_of_lt hx1'⟩
  rw [Measure.restrict_congr_set hae]

private lemma setLIntegral_inter_Ioo_split {E : Set ℝ} (hE : MeasurableSet E)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in E ∩ Ioo a c, f x =
      (∫⁻ x in E ∩ Ioo a b, f x) + ∫⁻ x in E ∩ Ioo b c, f x := by
  have hae : (E ∩ Ioo a c : Set ℝ) =ᵐ[volume] (E ∩ Ioo a b) ∪ (E ∩ Ioo b c) := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) (measure_singleton b)
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_Ioo, mem_singleton_iff] at hy ⊢
    by_contra! hne
    apply hy
    constructor
    · rintro ⟨hyE, ha, hc⟩
      rcases lt_trichotomy y b with hlt | rfl | hgt
      · left; exact ⟨hyE, ha, hlt⟩
      · exact False.elim (hne rfl)
      · right; exact ⟨hyE, hgt, hc⟩
    · rintro (⟨hyE, ha, hb⟩ | ⟨hyE, hb, hc⟩)
      · exact ⟨hyE, ha, lt_trans hb hbc⟩
      · exact ⟨hyE, lt_trans hab hb, hc⟩
  have hdisj : Disjoint (E ∩ Ioo a b) (E ∩ Ioo b c) :=
    Disjoint.mono inter_subset_right inter_subset_right
      (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1)
  rw [Measure.restrict_congr_set hae, lintegral_union (hE.inter measurableSet_Ioo) hdisj]

/-- Measure invariance on $[0, 1]$ from Kuzmin's equation for a two-branch map $T : \mathbb{R}
\to \mathbb{R}$ with inverse branches $V_0, V_1$ partitioning $(0, 1)$ at $0 < p < 1$. -/
theorem measurePreserving_of_kuzmin_twoBranch
    (T : ℝ → ℝ) (M₀ M₁ : Matrix (Fin 2) (Fin 2) ℝ) {p : ℝ} (h : ℝ → ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hTmeas : Measurable T) (hhmeas : Measurable h) (hhnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
    (hbranch₀ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₀ x ∈ Ioo 0 p ∧ T (mobiusEval M₀ x) = x)
    (hbranch₁ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₁ x ∈ Ioo p 1 ∧ T (mobiusEval M₁ x) = x)
    (hsurj₀ : ∀ y ∈ Ioo 0 p, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₀ x = y)
    (hsurj₁ : ∀ y ∈ Ioo p 1, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₁ x = y)
    (hden₀ : ∀ x ∈ Ioo (0 : ℝ) 1, M₀ 0 0 + M₀ 0 1 * x ≠ 0)
    (hden₁ : ∀ x ∈ Ioo (0 : ℝ) 1, M₁ 0 0 + M₁ 0 1 * x ≠ 0)
    (hkuzmin : ∀ x ∈ Ioo (0 : ℝ) 1,
      h (mobiusEval M₀ x) * mobiusJacobian M₀ x +
        h (mobiusEval M₁ x) * mobiusJacobian M₁ x = h x) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h x))
    MeasurePreserving T μ μ := by
  intro μ
  refine ⟨hTmeas, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hTmeas hE]
  simp only [μ, withDensity_apply _ (hTmeas hE), withDensity_apply _ hE,
    Measure.restrict_restrict (hTmeas hE), Measure.restrict_restrict hE]
  rw [setLIntegral_inter_Icc_eq_Ioo (T ⁻¹' E), setLIntegral_inter_Icc_eq_Ioo E,
    setLIntegral_inter_Ioo_split (hTmeas hE) hp0 hp1,
    lintegral_mobiusBranch_eq T M₀ hE (Ioo_subset_Ioo_right (le_of_lt hp1))
      hhnonneg hbranch₀ hsurj₀ hden₀,
    lintegral_mobiusBranch_eq T M₁ hE (Ioo_subset_Ioo_left (le_of_lt hp0))
      hhnonneg hbranch₁ hsurj₁ hden₁,
    ← lintegral_add_left (measurable_ofReal_mul_mobiusJacobian M₀ hhmeas)]
  refine setLIntegral_congr_fun (hE.inter measurableSet_Ioo) fun x hx ↦ ?_
  have hx01 : x ∈ Ioo (0 : ℝ) 1 := hx.2
  have h0_nn : 0 ≤ h (mobiusEval M₀ x) * mobiusJacobian M₀ x :=
    mul_nonneg (hhnonneg _ ⟨le_of_lt (hbranch₀ x hx01).1.1, by linarith [(hbranch₀ x hx01).1.2]⟩)
      (mobiusJacobian_nonneg M₀ x)
  have h1_nn : 0 ≤ h (mobiusEval M₁ x) * mobiusJacobian M₁ x :=
    mul_nonneg (hhnonneg _ ⟨by linarith [(hbranch₁ x hx01).1.1], le_of_lt (hbranch₁ x hx01).1.2⟩)
      (mobiusJacobian_nonneg M₁ x)
  rw [← ENNReal.ofReal_add h0_nn h1_nn, hkuzmin x hx01]

/-- Measure invariance on $[0, 1]$ from Kuzmin's equation for a four-branch map $T : \mathbb{R}
\to \mathbb{R}$ with inverse branches $V_1, V_2, V_3, V_4$ partitioning $(0, 1)$ at
$0 < p_1 < p_2 < p_3 < 1$. -/
theorem measurePreserving_of_kuzmin_fourBranch
    (T : ℝ → ℝ) (M₁ M₂ M₃ M₄ : Matrix (Fin 2) (Fin 2) ℝ) {p₁ p₂ p₃ : ℝ} (h : ℝ → ℝ)
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂₃ : p₂ < p₃) (hp₃ : p₃ < 1)
    (hTmeas : Measurable T) (hhmeas : Measurable h) (hhnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
    (hbranch₁ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₁ x ∈ Ioo 0 p₁ ∧ T (mobiusEval M₁ x) = x)
    (hbranch₂ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₂ x ∈ Ioo p₁ p₂ ∧ T (mobiusEval M₂ x) = x)
    (hbranch₃ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₃ x ∈ Ioo p₂ p₃ ∧ T (mobiusEval M₃ x) = x)
    (hbranch₄ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₄ x ∈ Ioo p₃ 1 ∧ T (mobiusEval M₄ x) = x)
    (hsurj₁ : ∀ y ∈ Ioo 0 p₁, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₁ x = y)
    (hsurj₂ : ∀ y ∈ Ioo p₁ p₂, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₂ x = y)
    (hsurj₃ : ∀ y ∈ Ioo p₂ p₃, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₃ x = y)
    (hsurj₄ : ∀ y ∈ Ioo p₃ 1, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₄ x = y)
    (hden₁ : ∀ x ∈ Ioo (0 : ℝ) 1, M₁ 0 0 + M₁ 0 1 * x ≠ 0)
    (hden₂ : ∀ x ∈ Ioo (0 : ℝ) 1, M₂ 0 0 + M₂ 0 1 * x ≠ 0)
    (hden₃ : ∀ x ∈ Ioo (0 : ℝ) 1, M₃ 0 0 + M₃ 0 1 * x ≠ 0)
    (hden₄ : ∀ x ∈ Ioo (0 : ℝ) 1, M₄ 0 0 + M₄ 0 1 * x ≠ 0)
    (hkuzmin : ∀ x ∈ Ioo (0 : ℝ) 1,
      h (mobiusEval M₁ x) * mobiusJacobian M₁ x +
        h (mobiusEval M₂ x) * mobiusJacobian M₂ x +
        h (mobiusEval M₃ x) * mobiusJacobian M₃ x +
        h (mobiusEval M₄ x) * mobiusJacobian M₄ x = h x) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h x))
    MeasurePreserving T μ μ := by
  intro μ
  refine ⟨hTmeas, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hTmeas hE]
  simp only [μ, withDensity_apply _ (hTmeas hE), withDensity_apply _ hE,
    Measure.restrict_restrict (hTmeas hE), Measure.restrict_restrict hE]
  rw [setLIntegral_inter_Icc_eq_Ioo (T ⁻¹' E), setLIntegral_inter_Icc_eq_Ioo E,
    setLIntegral_inter_Ioo_split (hTmeas hE) (lt_trans (lt_trans hp₁ hp₁₂) hp₂₃) hp₃,
    setLIntegral_inter_Ioo_split (hTmeas hE) (lt_trans hp₁ hp₁₂) hp₂₃,
    setLIntegral_inter_Ioo_split (hTmeas hE) hp₁ hp₁₂,
    lintegral_mobiusBranch_eq T M₁ hE (Ioo_subset_Ioo_right (by linarith))
      hhnonneg hbranch₁ hsurj₁ hden₁,
    lintegral_mobiusBranch_eq T M₂ hE (Ioo_subset_Ioo (le_of_lt hp₁) (by linarith))
      hhnonneg hbranch₂ hsurj₂ hden₂,
    lintegral_mobiusBranch_eq T M₃ hE (Ioo_subset_Ioo (by linarith) (le_of_lt hp₃))
      hhnonneg hbranch₃ hsurj₃ hden₃,
    lintegral_mobiusBranch_eq T M₄ hE (Ioo_subset_Ioo_left (by linarith))
      hhnonneg hbranch₄ hsurj₄ hden₄]
  have hm₁ := measurable_ofReal_mul_mobiusJacobian M₁ hhmeas
  have hm₂ := measurable_ofReal_mul_mobiusJacobian M₂ hhmeas
  have hm₃ := measurable_ofReal_mul_mobiusJacobian M₃ hhmeas
  have hm12 : Measurable fun x ↦
      ENNReal.ofReal (h (mobiusEval M₁ x) * mobiusJacobian M₁ x) +
        ENNReal.ofReal (h (mobiusEval M₂ x) * mobiusJacobian M₂ x) := hm₁.add hm₂
  have hm123 : Measurable fun x ↦
      ENNReal.ofReal (h (mobiusEval M₁ x) * mobiusJacobian M₁ x) +
        ENNReal.ofReal (h (mobiusEval M₂ x) * mobiusJacobian M₂ x) +
        ENNReal.ofReal (h (mobiusEval M₃ x) * mobiusJacobian M₃ x) := hm12.add hm₃
  rw [← lintegral_add_left hm₁, ← lintegral_add_left hm12, ← lintegral_add_left hm123]
  refine setLIntegral_congr_fun (hE.inter measurableSet_Ioo) fun x hx ↦ ?_
  have hx01 : x ∈ Ioo (0 : ℝ) 1 := hx.2
  have h1_nn : 0 ≤ h (mobiusEval M₁ x) * mobiusJacobian M₁ x :=
    mul_nonneg (hhnonneg _ ⟨le_of_lt (hbranch₁ x hx01).1.1, by linarith [(hbranch₁ x hx01).1.2]⟩)
      (mobiusJacobian_nonneg M₁ x)
  have h2_nn : 0 ≤ h (mobiusEval M₂ x) * mobiusJacobian M₂ x :=
    mul_nonneg (hhnonneg _ ⟨by linarith [(hbranch₂ x hx01).1.1],
      by linarith [(hbranch₂ x hx01).1.2]⟩)
      (mobiusJacobian_nonneg M₂ x)
  have h3_nn : 0 ≤ h (mobiusEval M₃ x) * mobiusJacobian M₃ x :=
    mul_nonneg (hhnonneg _ ⟨by linarith [(hbranch₃ x hx01).1.1],
      by linarith [(hbranch₃ x hx01).1.2]⟩)
      (mobiusJacobian_nonneg M₃ x)
  have h4_nn : 0 ≤ h (mobiusEval M₄ x) * mobiusJacobian M₄ x :=
    mul_nonneg (hhnonneg _ ⟨by linarith [(hbranch₄ x hx01).1.1], le_of_lt (hbranch₄ x hx01).1.2⟩)
      (mobiusJacobian_nonneg M₄ x)
  rw [← ENNReal.ofReal_add h1_nn h2_nn,
    ← ENNReal.ofReal_add (add_nonneg h1_nn h2_nn) h3_nn,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg h1_nn h2_nn) h3_nn) h4_nn,
    hkuzmin x hx01]

/-- Pushforward of an absolutely continuous measure on $[0, 1]$ under a countable-branch
piecewise fractional linear map $\phi$ whose inverse branches $V_{M_k}$ partition $[0, 1]$ up to
a null set. -/
theorem withDensity_map_natBranch
    (ϕ : ℝ → ℝ) (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (I : ℕ → Set ℝ) (h g : ℝ → ℝ)
    (hϕmeas : Measurable ϕ) (hhmeas : Measurable h)
    (hhnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
    (hImeas : ∀ k, MeasurableSet (I k))
    (hIsub : ∀ k, I k ⊆ Ioo (0 : ℝ) 1)
    (hIdisj : Pairwise (Disjoint on I))
    (hIae : (Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] ⋃ k : ℕ, I k)
    (hbranch : ∀ k, ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval (M k) x ∈ I k ∧ ϕ (mobiusEval (M k) x) = x)
    (hsurj : ∀ k, ∀ y ∈ I k, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (M k) x = y)
    (hden : ∀ k, ∀ x ∈ Ioo (0 : ℝ) 1, M k 0 0 + M k 0 1 * x ≠ 0)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasSum (fun k ↦ h (mobiusEval (M k) x) * mobiusJacobian (M k) x) (g x)) :
    Measure.map ϕ ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h x))) =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply hϕmeas hE, withDensity_apply _ (hϕmeas hE), withDensity_apply _ hE,
    Measure.restrict_restrict (hϕmeas hE), Measure.restrict_restrict hE]
  have hae : ((ϕ ⁻¹' E) ∩ Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] ⋃ k : ℕ, (ϕ ⁻¹' E) ∩ I k := by
    rw [← inter_iUnion]
    exact Filter.eventuallyEqSet_iff.mpr
      ((Filter.eventuallyEqSet_iff.mp hIae).mono fun _ hx ↦ and_congr_right' hx)
  have hdisj : Pairwise (Disjoint on fun k ↦ (ϕ ⁻¹' E) ∩ I k) :=
    fun i j hij ↦ Disjoint.mono inter_subset_right inter_subset_right (hIdisj hij)
  rw [Measure.restrict_congr_set hae,
    lintegral_iUnion (fun k ↦ (hϕmeas hE).inter (hImeas k)) hdisj,
    setLIntegral_inter_Icc_eq_Ioo]
  have hbranch_int : ∀ k : ℕ,
      ∫⁻ y in (ϕ ⁻¹' E) ∩ I k, ENNReal.ofReal (h y) =
        ∫⁻ x in E ∩ Ioo 0 1, ENNReal.ofReal (h (mobiusEval (M k) x) * mobiusJacobian (M k) x) :=
    fun k ↦ lintegral_mobiusBranch_eq ϕ (M k) hE (hIsub k) hhnonneg
      (hbranch k) (hsurj k) (hden k)
  simp_rw [hbranch_int]
  rw [← lintegral_tsum fun k ↦ (measurable_ofReal_mul_mobiusJacobian (M k) hhmeas).aemeasurable]
  refine setLIntegral_congr_fun (hE.inter measurableSet_Ioo) fun x hx ↦ ?_
  have hx01 : x ∈ Ioo (0 : ℝ) 1 := hx.2
  have hnn : ∀ k, 0 ≤ h (mobiusEval (M k) x) * mobiusJacobian (M k) x := fun k ↦
    mul_nonneg (hhnonneg _ (Ioo_subset_Icc_self (hIsub k (hbranch k x hx01).1)))
      (mobiusJacobian_nonneg (M k) x)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsum x hx01).summable, (hsum x hx01).tsum_eq]

/-- Measure invariance on $[0, 1]$ from Kuzmin's equation for a countable-branch piecewise
fractional linear map $T$. -/
theorem measurePreserving_of_kuzmin_natBranch
    (T : ℝ → ℝ) (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (I : ℕ → Set ℝ) (h : ℝ → ℝ)
    (hTmeas : Measurable T) (hhmeas : Measurable h)
    (hhnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
    (hImeas : ∀ k, MeasurableSet (I k))
    (hIsub : ∀ k, I k ⊆ Ioo (0 : ℝ) 1)
    (hIdisj : Pairwise (Disjoint on I))
    (hIae : (Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] ⋃ k : ℕ, I k)
    (hbranch : ∀ k, ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval (M k) x ∈ I k ∧ T (mobiusEval (M k) x) = x)
    (hsurj : ∀ k, ∀ y ∈ I k, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (M k) x = y)
    (hden : ∀ k, ∀ x ∈ Ioo (0 : ℝ) 1, M k 0 0 + M k 0 1 * x ≠ 0)
    (hkuzmin : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasSum (fun k ↦ h (mobiusEval (M k) x) * mobiusJacobian (M k) x) (h x)) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h x))
    MeasurePreserving T μ μ :=
  ⟨hTmeas, withDensity_map_natBranch T M I h h hTmeas hhmeas hhnonneg
    hImeas hIsub hIdisj hIae hbranch hsurj hden hkuzmin⟩

end BranchPushforward

section OneStepExtensionPositivity

/-- Strict positivity of the infinite-pole invariant measure of the $1$-step extension map on
$[0, 1]$, obtained by bounding `oneStepExtensionDensity x` below by its $j = 0$ summand
$1 / (1 + x) \ge 1 / 2$ on $(0, 1)$. -/
theorem oneStepExtensionMeasure_pos :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (oneStepExtensionDensity x))
    0 < μ (Icc 0 1) := by
  intro μ
  have hμ_eq : μ (Icc 0 1) =
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (oneStepExtensionDensity x) := by
    simp only [μ, withDensity_apply _ measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_self]
    have h := setLIntegral_inter_Icc_eq_Ioo univ
      (fun x ↦ ENNReal.ofReal (oneStepExtensionDensity x))
    simpa only [univ_inter] using h
  rw [hμ_eq]
  have hlower : ∀ x ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (oneStepExtensionDensity x) := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    have h0_le : 1 / (1 + x) ≤ oneStepExtensionDensity x := by
      have hterm0 : 1 / ((1 + 2 * ((0 : ℕ) : ℝ) * x) * (1 + (2 * ((0 : ℕ) : ℝ) + 1) * x)) =
          1 / (1 + x) := by
        simp
      have hle := (summable_oneStepExtensionDensity hx.1).le_tsum 0 fun j _ ↦ by
        have hx0 : 0 < x := hx.1
        positivity
      rw [hterm0] at hle
      exact hle
    have hhalf : (1 / 2 : ℝ) ≤ 1 / (1 + x) :=
      one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith [hx.2])
    exact le_trans hhalf h0_le
  have hvol : volume (Ioo (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Ioo]
    norm_num
  calc (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
    _ = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / 2) := by
        rw [setLIntegral_const, hvol, mul_one]
    _ ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (oneStepExtensionDensity x) :=
        setLIntegral_mono' measurableSet_Ioo hlower

end OneStepExtensionPositivity

end Papers.arxiv_2602_19744
