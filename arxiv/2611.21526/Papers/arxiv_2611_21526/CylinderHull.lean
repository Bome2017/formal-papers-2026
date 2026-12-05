module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Juan M. Morales, "Second-Order Cone Valid Inequalities for Set-Point Tracking with Energy
Storage", arXiv:2611.21526 (v1), https://arxiv.org/abs/2611.21526. Original paper copyright (c)
2026 Juan M. Morales, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Papers.arxiv_2611_21526.Formulation

/-!
# Convex Hull of the Single-Period Tracking Epigraph

Formalization of Section 3 ("The Convex Hull of the Epigraph", up to Section 3.1) of
Juan M. Morales, *Second-Order Cone Valid Inequalities for Set-Point Tracking with Energy Storage*
(`arXiv:2611.21526v1`):

1. **Two branches of the single-period epigraph**: decomposition of `singlePeriodEpigraph` into
   the convex pure-discharge branch `pureDischargeBranch` (`pc = 0`) and pure-charge branch
   `pureChargeBranch` (`pd = 0`).
2. **Parabolic cylinder and SOC representability**: the quadratic cylinder function
   `cylinderQuad` (`g_{\mathcal{C}}`), its penalty identity `(pd - pc - ps)^2 + 4 * pd * pc`,
   convexity on `ℝ × ℝ`, epigraph set `cylinderHullSet` (`\mathcal{K}`), and equivalences with
   membership in `ProperCone.rotatedSecondOrderCone` and `ProperCone.secondOrderCone`.
3. **Convex hull characterization**: proof that `convexHull ℝ (singlePeriodEpigraph ps)` equals
   `cylinderHullSet ps`.
4. **Multi-period SOC relaxation objective**: `cylinderObj`, equivalence of the epigraph relaxation
   `cylinderRelaxEpigraphSet` with the convex quadratic program over `naturalRelaxationSet`, and
   lower-bound relation to the operational problem.
5. **Pencil of quadrics**: the one-parameter family `pencilQuad` (`g_\lambda`) passing through
   both branches, its Hessian matrix `pencilHessian`, positive semidefiniteness and convexity
   characterization `|lam| ≤ 2`, cylinder rulings at `lam = ±2`, monotonicity in `lam`, and
   uniqueness of `lam = 2` as the convex hull generator.
6. **Non-vacuity and sharpness witnesses**: concrete interior and exterior points distinguishing
   `singlePeriodEpigraph 1`, `cylinderHullSet 1`, and the paraboloid member `lam = 0`.

## Main declarations

- **Branches**: `Optimization.SetPointTracking.pureDischargeBranch`,
  `Optimization.SetPointTracking.pureChargeBranch`,
  `Optimization.SetPointTracking.convex_pureDischargeBranch`,
  `Optimization.SetPointTracking.convex_pureChargeBranch`,
  `Optimization.SetPointTracking.singlePeriodEpigraph_eq_union_branches`.
- **Parabolic cylinder & SOC representation**: `Optimization.SetPointTracking.cylinderQuad`,
  `Optimization.SetPointTracking.cylinderQuad_eq_penalty`,
  `Optimization.SetPointTracking.cylinderQuad_nonneg`,
  `Optimization.SetPointTracking.convexOn_cylinderQuad`,
  `Optimization.SetPointTracking.cylinderHullSet`,
  `Optimization.SetPointTracking.convex_cylinderHullSet`,
  `Optimization.SetPointTracking.cylinderQuad_le_iff_mem_rotatedSecondOrderCone`,
  `Optimization.SetPointTracking.cylinderQuad_le_iff_mem_secondOrderCone`.
- **Convex hull**: `Optimization.SetPointTracking.singlePeriodEpigraph_subset_cylinderHullSet`,
  `Optimization.SetPointTracking.convexHull_singlePeriodEpigraph_eq`.
- **Multi-period relaxation**: `Optimization.SetPointTracking.cylinderObj`,
  `Optimization.SetPointTracking.cylinderObj_eq_trackingObj_add_penalty`,
  `Optimization.SetPointTracking.cylinderObj_eq_trackingObj_of_mem_operationalSet`,
  `Optimization.SetPointTracking.trackingObj_le_cylinderObj_of_mem_naturalRelaxationSet`,
  `Optimization.SetPointTracking.cylinderObj_eq_trackingObj_iff_of_mem_naturalRelaxationSet`,
  `Optimization.SetPointTracking.cylinderRelaxEpigraphSet`,
  `Optimization.SetPointTracking.sInf_cylinderObj_eq_sInf_cylinderRelaxEpigraph`,
  `Optimization.SetPointTracking.isMinOn_cylinderObj_iff_cylinderRelaxEpigraph`,
  `Optimization.SetPointTracking.sInf_cylinderObj_le_sInf_trackingObj`.
- **Pencil of quadrics**: `Optimization.SetPointTracking.pencilQuad`,
  `Optimization.SetPointTracking.pencilQuad_eq_on_pd_zero`,
  `Optimization.SetPointTracking.pencilQuad_eq_on_pc_zero`,
  `Optimization.SetPointTracking.pencilQuad_two`,
  `Optimization.SetPointTracking.pencilQuad_neg_two`,
  `Optimization.SetPointTracking.pencilQuad_expanded`,
  `Optimization.SetPointTracking.pencilHessian`,
  `Optimization.SetPointTracking.pencilHessian_quadraticForm`,
  `Optimization.SetPointTracking.pencilHessian_det`,
  `Optimization.SetPointTracking.pencilHessian_det_eq_zero_iff`,
  `Optimization.SetPointTracking.pencilHessian_posSemidef_iff`,
  `Optimization.SetPointTracking.convexOn_pencilQuad_iff`,
  `Optimization.SetPointTracking.cylinderQuad_ruling`,
  `Optimization.SetPointTracking.pencilQuad_neg_two_ruling`,
  `Optimization.SetPointTracking.pencilQuad_mono_lam`,
  `Optimization.SetPointTracking.pencilQuad_bounds_of_abs_le`,
  `Optimization.SetPointTracking.pencilEpigraph_eq_convexHull_iff`.
- **Witnesses**: `Optimization.SetPointTracking.not_mem_cylinderHullSet_witness`,
  `Optimization.SetPointTracking.mem_cylinderHullSet_diff_singlePeriodEpigraph_witness`,
  `Optimization.SetPointTracking.pencilQuad_paraboloid_witness`.

## Source correspondence

Corresponds to `main_STP_Letter.tex` (`arXiv:2611.21526v1`,
Section 3, `\label{sec:hull}`, up to Section 3.1): `\label{eq:cylinder}`,
`\label{Thm:convex_hull}`, `\label{eq:SOC_cylinder}`, and `\label{eq:pencil}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Optimization.SetPointTracking

/-! ### 1. Two branches of the single-period epigraph -/

section Branches

/-- Pure-discharge branch of the single-period tracking epigraph (`pc = 0`):
triples `(z, pd, pc)` with `0 ≤ pd`, `pc = 0`, and `(pd - ps) ^ 2 ≤ z`. -/
def pureDischargeBranch (ps : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.2.1 ∧ p.2.2 = 0 ∧ (p.2.1 - ps) ^ 2 ≤ p.1}

lemma pureDischargeBranch_def (ps : ℝ) :
    pureDischargeBranch ps =
      {p : ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ p.2.2 = 0 ∧ (p.2.1 - ps) ^ 2 ≤ p.1} := rfl

@[simp, grind =]
lemma mem_pureDischargeBranch_iff {ps : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ pureDischargeBranch ps ↔ 0 ≤ p.2.1 ∧ p.2.2 = 0 ∧ (p.2.1 - ps) ^ 2 ≤ p.1 := Iff.rfl

/-- Pure-charge branch of the single-period tracking epigraph (`pd = 0`):
triples `(z, pd, pc)` with `pd = 0`, `0 ≤ pc`, and `(pc + ps) ^ 2 ≤ z`. -/
def pureChargeBranch (ps : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 = 0 ∧ 0 ≤ p.2.2 ∧ (p.2.2 + ps) ^ 2 ≤ p.1}

lemma pureChargeBranch_def (ps : ℝ) :
    pureChargeBranch ps =
      {p : ℝ × ℝ × ℝ | p.2.1 = 0 ∧ 0 ≤ p.2.2 ∧ (p.2.2 + ps) ^ 2 ≤ p.1} := rfl

@[simp, grind =]
lemma mem_pureChargeBranch_iff {ps : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ pureChargeBranch ps ↔ p.2.1 = 0 ∧ 0 ≤ p.2.2 ∧ (p.2.2 + ps) ^ 2 ≤ p.1 := Iff.rfl

/-- The pure-discharge branch `pureDischargeBranch ps` is convex over `ℝ`. -/
theorem convex_pureDischargeBranch (ps : ℝ) : Convex ℝ (pureDischargeBranch ps) := by
  rw [convex_iff_forall_pos]
  intro p hp q hq a b ha hb hab
  rw [mem_pureDischargeBranch_iff] at hp hq ⊢
  rcases hp with ⟨hp1, hp2, hp3⟩
  rcases hq with ⟨hq1, hq2, hq3⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine ⟨by nlinarith, by rw [hp2, hq2]; ring, ?_⟩
  have h1 : (a + b) * (a * (p.2.1 - ps) ^ 2 + b * (q.2.1 - ps) ^ 2) -
      (a * (p.2.1 - ps) + b * (q.2.1 - ps)) ^ 2 =
      a * b * (p.2.1 - q.2.1) ^ 2 := by ring
  rw [hab, one_mul] at h1
  have h2 : a * p.2.1 + b * q.2.1 - ps = a * (p.2.1 - ps) + b * (q.2.1 - ps) := by
    calc a * p.2.1 + b * q.2.1 - ps
        = a * p.2.1 + b * q.2.1 - (a + b) * ps := by rw [hab, one_mul]
      _ = a * (p.2.1 - ps) + b * (q.2.1 - ps) := by ring
  rw [h2]
  nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (p.2.1 - q.2.1))]

/-- The pure-charge branch `pureChargeBranch ps` is convex over `ℝ`. -/
theorem convex_pureChargeBranch (ps : ℝ) : Convex ℝ (pureChargeBranch ps) := by
  rw [convex_iff_forall_pos]
  intro p hp q hq a b ha hb hab
  rw [mem_pureChargeBranch_iff] at hp hq ⊢
  rcases hp with ⟨hp1, hp2, hp3⟩
  rcases hq with ⟨hq1, hq2, hq3⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine ⟨by rw [hp1, hq1]; ring, by nlinarith, ?_⟩
  have h1 : (a + b) * (a * (p.2.2 + ps) ^ 2 + b * (q.2.2 + ps) ^ 2) -
      (a * (p.2.2 + ps) + b * (q.2.2 + ps)) ^ 2 =
      a * b * (p.2.2 - q.2.2) ^ 2 := by ring
  rw [hab, one_mul] at h1
  have h2 : a * p.2.2 + b * q.2.2 + ps = a * (p.2.2 + ps) + b * (q.2.2 + ps) := by
    calc a * p.2.2 + b * q.2.2 + ps
        = a * p.2.2 + b * q.2.2 + (a + b) * ps := by rw [hab, one_mul]
      _ = a * (p.2.2 + ps) + b * (q.2.2 + ps) := by ring
  rw [h2]
  nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (p.2.2 - q.2.2))]

/-- The single-period tracking epigraph is the union of the pure-discharge and pure-charge
branches. -/
theorem singlePeriodEpigraph_eq_union_branches (ps : ℝ) :
    singlePeriodEpigraph ps = pureDischargeBranch ps ∪ pureChargeBranch ps := by
  ext p
  simp only [mem_singlePeriodEpigraph_iff, Set.mem_union, mem_pureDischargeBranch_iff,
    mem_pureChargeBranch_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases mul_eq_zero.mp h4 with hpd | hpc
    · right
      refine ⟨hpd, h2, ?_⟩
      have heq : (p.2.2 + ps) ^ 2 = (p.2.1 - p.2.2 - ps) ^ 2 := by rw [hpd]; ring
      linarith
    · left
      refine ⟨h1, hpc, ?_⟩
      have heq : (p.2.1 - ps) ^ 2 = (p.2.1 - p.2.2 - ps) ^ 2 := by rw [hpc]; ring
      linarith
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨h1, h2.ge, ?_, by simp [h2]⟩
      have heq : (p.2.1 - p.2.2 - ps) ^ 2 = (p.2.1 - ps) ^ 2 := by rw [h2]; ring
      linarith
    · refine ⟨h1.ge, h2, ?_, by simp [h1]⟩
      have heq : (p.2.1 - p.2.2 - ps) ^ 2 = (p.2.2 + ps) ^ 2 := by rw [h1]; ring
      linarith

end Branches

/-! ### 2. Parabolic cylinder and second-order cone representability -/

section CylinderAndSOC

/-- Parabolic cylinder function `g_C(pd, pc) = (pd + pc)^2 - 2 * ps * (pd - pc) + ps^2`
forming the lower envelope of `singlePeriodEpigraph ps`. -/
def cylinderQuad (ps pd pc : ℝ) : ℝ :=
  (pd + pc) ^ 2 - 2 * ps * (pd - pc) + ps ^ 2

lemma cylinderQuad_def (ps pd pc : ℝ) :
    cylinderQuad ps pd pc = (pd + pc) ^ 2 - 2 * ps * (pd - pc) + ps ^ 2 := rfl

@[simp, grind =]
lemma cylinderQuad_apply (ps pd pc : ℝ) :
    cylinderQuad ps pd pc = (pd + pc) ^ 2 - 2 * ps * (pd - pc) + ps ^ 2 := rfl

/-- Penalty decomposition of the parabolic cylinder:
`cylinderQuad ps pd pc = (pd - pc - ps) ^ 2 + 4 * pd * pc`. -/
theorem cylinderQuad_eq_penalty (ps pd pc : ℝ) :
    cylinderQuad ps pd pc = (pd - pc - ps) ^ 2 + 4 * pd * pc := by
  rw [cylinderQuad_apply]
  ring

/-- The parabolic cylinder is nonnegative on the nonnegative quadrant `0 ≤ pd`, `0 ≤ pc`. -/
theorem cylinderQuad_nonneg {ps pd pc : ℝ} (hpd : 0 ≤ pd) (hpc : 0 ≤ pc) :
    0 ≤ cylinderQuad ps pd pc := by
  rw [cylinderQuad_eq_penalty]
  positivity

/-- The parabolic cylinder `fun x : ℝ × ℝ ↦ cylinderQuad ps x.1 x.2` is convex on `ℝ × ℝ`. -/
theorem convexOn_cylinderQuad (ps : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ × ℝ ↦ cylinderQuad ps x.1 x.2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    cylinderQuad_apply]
  have h1 : (a + b) * (a * (x.1 + x.2) ^ 2 + b * (y.1 + y.2) ^ 2) -
      (a * (x.1 + x.2) + b * (y.1 + y.2)) ^ 2 =
      a * b * ((x.1 + x.2) - (y.1 + y.2)) ^ 2 := by ring
  rw [hab, one_mul] at h1
  have hsq : (a * x.1 + b * y.1 + (a * x.2 + b * y.2)) ^ 2 ≤
      a * (x.1 + x.2) ^ 2 + b * (y.1 + y.2) ^ 2 := by
    have hnn : 0 ≤ a * b * ((x.1 + x.2) - (y.1 + y.2)) ^ 2 := by positivity
    linarith [show a * x.1 + b * y.1 + (a * x.2 + b * y.2) =
      a * (x.1 + x.2) + b * (y.1 + y.2) by ring]
  have hlin : -2 * ps * (a * x.1 + b * y.1 - (a * x.2 + b * y.2)) + ps ^ 2 =
      a * (-2 * ps * (x.1 - x.2) + ps ^ 2) + b * (-2 * ps * (y.1 - y.2) + ps ^ 2) := by
    calc -2 * ps * (a * x.1 + b * y.1 - (a * x.2 + b * y.2)) + ps ^ 2
        = -2 * ps * (a * x.1 + b * y.1 - (a * x.2 + b * y.2)) + (a + b) * ps ^ 2 := by
            rw [hab, one_mul]
      _ = a * (-2 * ps * (x.1 - x.2) + ps ^ 2) +
            b * (-2 * ps * (y.1 - y.2) + ps ^ 2) := by ring
  linarith

/-- Epigraph set `\mathcal{K}` of the parabolic cylinder on the nonnegative orthant:
triples `(z, pd, pc)` with `0 ≤ pd`, `0 ≤ pc`, and `cylinderQuad ps pd pc ≤ z`. -/
def cylinderHullSet (ps : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ cylinderQuad ps p.2.1 p.2.2 ≤ p.1}

lemma cylinderHullSet_def (ps : ℝ) :
    cylinderHullSet ps =
      {p : ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ cylinderQuad ps p.2.1 p.2.2 ≤ p.1} := rfl

@[simp, grind =]
lemma mem_cylinderHullSet_iff {ps : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ cylinderHullSet ps ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ cylinderQuad ps p.2.1 p.2.2 ≤ p.1 := Iff.rfl

/-- The parabolic cylinder epigraph `cylinderHullSet ps` is convex over `ℝ`. -/
theorem convex_cylinderHullSet (ps : ℝ) : Convex ℝ (cylinderHullSet ps) := by
  rw [convex_iff_forall_pos]
  intro p hp q hq a b ha hb hab
  rw [mem_cylinderHullSet_iff] at hp hq ⊢
  rcases hp with ⟨hp1, hp2, hp3⟩
  rcases hq with ⟨hq1, hq2, hq3⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have hConv := (convexOn_cylinderQuad ps).2 (Set.mem_univ (p.2.1, p.2.2))
    (Set.mem_univ (q.2.1, q.2.2)) ha.le hb.le hab
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hConv
  exact hConv.trans (by nlinarith)

/-- Rotated second-order cone representation of the parabolic cylinder inequality:
`cylinderQuad ps pd pc ≤ z` holds if and only if
`((1 / 2, z + 2 * ps * (pd - pc) - ps ^ 2), pd + pc)` lies in
`ProperCone.rotatedSecondOrderCone ℝ`. -/
theorem cylinderQuad_le_iff_mem_rotatedSecondOrderCone (ps z pd pc : ℝ) :
    cylinderQuad ps pd pc ≤ z ↔
      WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), z + 2 * ps * (pd - pc) - ps ^ 2), pd + pc) ∈
        ProperCone.rotatedSecondOrderCone ℝ := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_fst,
    WithLp.toLp_snd, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, cylinderQuad_apply]
  constructor
  · intro h
    have hle : (pd + pc) ^ 2 ≤ z + 2 * ps * (pd - pc) - ps ^ 2 := by linarith
    refine ⟨by norm_num, (sq_nonneg (pd + pc)).trans hle, ?_⟩
    linarith
  · rintro ⟨_, _, h⟩
    linarith

/-- Standard Lorentz second-order cone representation of the parabolic cylinder inequality via
`ProperCone.rotatedSecondOrderEquiv`. -/
theorem cylinderQuad_le_iff_mem_secondOrderCone (ps z pd pc : ℝ) :
    cylinderQuad ps pd pc ≤ z ↔
      ProperCone.rotatedSecondOrderEquiv ℝ
        (WithLp.toLp 2
          (WithLp.toLp 2 ((1 / 2 : ℝ), z + 2 * ps * (pd - pc) - ps ^ 2), pd + pc)) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) :=
  (cylinderQuad_le_iff_mem_rotatedSecondOrderCone ps z pd pc).trans
    ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff.symm

end CylinderAndSOC

/-! ### 3. Convex hull of the single-period epigraph -/

section ConvexHull

/-- Every point of `singlePeriodEpigraph ps` belongs to `cylinderHullSet ps`. -/
theorem singlePeriodEpigraph_subset_cylinderHullSet (ps : ℝ) :
    singlePeriodEpigraph ps ⊆ cylinderHullSet ps := by
  intro p hp
  rw [mem_singlePeriodEpigraph_iff] at hp
  rw [mem_cylinderHullSet_iff]
  rcases hp with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, ?_⟩
  rw [cylinderQuad_eq_penalty, mul_assoc, h4, mul_zero, add_zero]
  exact h3

/-- The convex hull of `singlePeriodEpigraph ps` equals the parabolic cylinder epigraph
`cylinderHullSet ps`. -/
theorem convexHull_singlePeriodEpigraph_eq (ps : ℝ) :
    convexHull ℝ (singlePeriodEpigraph ps) = cylinderHullSet ps := by
  refine le_antisymm ?_ ?_
  · exact convexHull_min
      (singlePeriodEpigraph_subset_cylinderHullSet ps) (convex_cylinderHullSet ps)
  · rintro ⟨z, pd, pc⟩ hp
    rw [mem_cylinderHullSet_iff] at hp
    rcases hp with ⟨hpd, hpc, hz⟩
    dsimp only at hpd hpc hz
    set r : ℝ := pd + pc
    set δ : ℝ := z - cylinderQuad ps pd pc
    have hδ : 0 ≤ δ := sub_nonneg.mpr hz
    by_cases hr : r = 0
    · have hpd0 : pd = 0 := by linarith
      have hpc0 : pc = 0 := by linarith
      have hmem : (z, pd, pc) ∈ singlePeriodEpigraph ps := by
        rw [mem_singlePeriodEpigraph_iff]
        refine ⟨hpd, hpc, ?_, by simp [hpd0]⟩
        rw [cylinderQuad_eq_penalty, hpd0, hpc0] at hz
        simpa [hpd0, hpc0] using hz
      exact subset_convexHull ℝ (singlePeriodEpigraph ps) hmem
    · have hrPos : 0 < r := lt_of_le_of_ne (add_nonneg hpd hpc) (Ne.symm hr)
      set θ : ℝ := pd / r
      have hθ0 : 0 ≤ θ := div_nonneg hpd hrPos.le
      have hθ1 : 0 ≤ 1 - θ := by
        rw [sub_nonneg]
        exact (div_le_one hrPos).mpr (by dsimp [r]; linarith)
      let A : ℝ × ℝ × ℝ := ((r - ps) ^ 2 + δ, r, 0)
      let B : ℝ × ℝ × ℝ := ((r + ps) ^ 2 + δ, 0, r)
      have hA : A ∈ singlePeriodEpigraph ps := by
        rw [mem_singlePeriodEpigraph_iff]
        refine ⟨hrPos.le, le_rfl, ?_, by simp [A]⟩
        dsimp [A]
        linarith
      have hB : B ∈ singlePeriodEpigraph ps := by
        rw [mem_singlePeriodEpigraph_iff]
        refine ⟨le_rfl, hrPos.le, ?_, by simp [B]⟩
        dsimp [B]
        have heq : (0 - r - ps) ^ 2 = (r + ps) ^ 2 := by ring
        linarith
      have h1m : 1 - θ = pc / r := by
        dsimp [θ]
        rw [one_sub_div hrPos.ne']
        congr 1
        dsimp [r]
        ring
      have hComb : θ • A + (1 - θ) • B = (z, pd, pc) := by
        ext
        · simp only [A, B, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          rw [h1m]
          dsimp [θ]
          have hNum : pd * ((r - ps) ^ 2 + δ) + pc * ((r + ps) ^ 2 + δ) = r * z := by
            dsimp [δ, r]
            ring
          calc pd / r * ((r - ps) ^ 2 + δ) + pc / r * ((r + ps) ^ 2 + δ)
              = (pd * ((r - ps) ^ 2 + δ) + pc * ((r + ps) ^ 2 + δ)) / r := by ring
            _ = (r * z) / r := by rw [hNum]
            _ = z := mul_div_cancel_left₀ z hrPos.ne'
        · simp only [A, B, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
            mul_zero, add_zero]
          exact div_mul_cancel₀ pd hrPos.ne'
        · simp only [A, B, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
          rw [h1m]
          exact div_mul_cancel₀ pc hrPos.ne'
      rw [← hComb]
      exact (convex_convexHull ℝ (singlePeriodEpigraph ps))
        (subset_convexHull ℝ _ hA) (subset_convexHull ℝ _ hB) hθ0 hθ1 (add_sub_cancel θ 1)

end ConvexHull

/-! ### 4. Multi-period SOC relaxation objective and epigraph equivalence -/

section MultiPeriodRelaxation

/-- Multi-period parabolic cylinder objective `∑ t, cylinderQuad (ps t) (pd t) (pc t)`. -/
def cylinderObj {T : ℕ} (ps pd pc : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, cylinderQuad (ps t) (pd t) (pc t)

lemma cylinderObj_def {T : ℕ} (ps pd pc : Fin T → ℝ) :
    cylinderObj ps pd pc = ∑ t : Fin T, cylinderQuad (ps t) (pd t) (pc t) := rfl

@[simp, grind =]
lemma cylinderObj_apply {T : ℕ} (ps pd pc : Fin T → ℝ) :
    cylinderObj ps pd pc = ∑ t : Fin T, cylinderQuad (ps t) (pd t) (pc t) := rfl

/-- The parabolic cylinder objective is nonnegative when `pd` and `pc` are componentwise
nonnegative. -/
theorem cylinderObj_nonneg {T : ℕ} (ps : Fin T → ℝ) {pd pc : Fin T → ℝ}
    (hpd : ∀ t, 0 ≤ pd t) (hpc : ∀ t, 0 ≤ pc t) :
    0 ≤ cylinderObj ps pd pc :=
  Finset.sum_nonneg fun t _ ↦ cylinderQuad_nonneg (hpd t) (hpc t)

/-- Penalty identity for the multi-period parabolic cylinder objective:
`cylinderObj ps pd pc = trackingObj ps pd pc + 4 * ∑ t, pd t * pc t`. -/
theorem cylinderObj_eq_trackingObj_add_penalty {T : ℕ} (ps pd pc : Fin T → ℝ) :
    cylinderObj ps pd pc = trackingObj ps pd pc + 4 * ∑ t : Fin T, pd t * pc t := by
  simp only [cylinderObj_apply, trackingObj_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [cylinderQuad_eq_penalty]
  ring

/-- On any operational schedule `x ∈ operationalSet`, the parabolic cylinder objective equals the
set-point tracking objective. -/
theorem cylinderObj_eq_trackingObj_of_mem_operationalSet {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    {x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)}
    (hx : x ∈ operationalSet PbarD PbarC sLo sHi etaD etaC delta s0) :
    cylinderObj ps x.1 x.2.1 = trackingObj ps x.1 x.2.1 := by
  rw [mem_operationalSet_iff] at hx
  rw [cylinderObj_eq_trackingObj_add_penalty]
  have hsum : ∑ t : Fin T, x.1 t * x.2.1 t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ (hx t).2.2.2.2.2.2.2.2
  rw [hsum, mul_zero, add_zero]

/-- On any point `x` of the natural relaxation set, the tracking objective is bounded above by the
parabolic cylinder objective. -/
theorem trackingObj_le_cylinderObj_of_mem_naturalRelaxationSet {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    {x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)}
    (hx : x ∈ naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0) :
    trackingObj ps x.1 x.2.1 ≤ cylinderObj ps x.1 x.2.1 := by
  rw [mem_naturalRelaxationSet_iff] at hx
  rw [cylinderObj_eq_trackingObj_add_penalty]
  have hpen : 0 ≤ 4 * ∑ t : Fin T, x.1 t * x.2.1 t := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ ↦ ?_)
    exact mul_nonneg (hx t).1 (hx t).2.2.1
  linarith

/-- On any point `x` of the natural relaxation set,
`cylinderObj ps x.1 x.2.1 = trackingObj ps x.1 x.2.1` if and only if `x` satisfies
complementarity `x.1 t * x.2.1 t = 0` for all `t`. -/
theorem cylinderObj_eq_trackingObj_iff_of_mem_naturalRelaxationSet {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    {x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)}
    (hx : x ∈ naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0) :
    cylinderObj ps x.1 x.2.1 = trackingObj ps x.1 x.2.1 ↔
      ∀ t : Fin T, x.1 t * x.2.1 t = 0 := by
  rw [mem_naturalRelaxationSet_iff] at hx
  rw [cylinderObj_eq_trackingObj_add_penalty]
  constructor
  · intro heq t
    have hsum : ∑ i : Fin T, x.1 i * x.2.1 i = 0 := by linarith
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin T)), 0 ≤ x.1 i * x.2.1 i := fun i _ ↦
      mul_nonneg (hx i).1 (hx i).2.2.1
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum t (Finset.mem_univ t)
  · intro hcomp
    have hsum : ∑ t : Fin T, x.1 t * x.2.1 t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ hcomp t
    rw [hsum, mul_zero, add_zero]

/-- Feasible set of the multi-period SOC epigraph relaxation pairing a naturally relaxed schedule
`x = (pd, pc, s)` with auxiliary per-period epigraph variables `z` satisfying
`(z t, pd t, pc t) ∈ cylinderHullSet (ps t)`. -/
def cylinderRelaxEpigraphSet {T : ℕ} (PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ)
    (ps : Fin T → ℝ) :
    Set (((Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) × (Fin T → ℝ)) :=
  {q | q.1 ∈ naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0 ∧
    ∀ t : Fin T, (q.2 t, q.1.1 t, q.1.2.1 t) ∈ cylinderHullSet (ps t)}

lemma cylinderRelaxEpigraphSet_def {T : ℕ} (PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ)
    (ps : Fin T → ℝ) :
    cylinderRelaxEpigraphSet PbarD PbarC sLo sHi etaD etaC delta s0 ps =
      {q : ((Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) × (Fin T → ℝ) |
        q.1 ∈ naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0 ∧
        ∀ t : Fin T, (q.2 t, q.1.1 t, q.1.2.1 t) ∈ cylinderHullSet (ps t)} := rfl

@[simp, grind =]
lemma mem_cylinderRelaxEpigraphSet_iff {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    {q : ((Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) × (Fin T → ℝ)} :
    q ∈ cylinderRelaxEpigraphSet PbarD PbarC sLo sHi etaD etaC delta s0 ps ↔
      q.1 ∈ naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0 ∧
      ∀ t : Fin T, (q.2 t, q.1.1 t, q.1.2.1 t) ∈ cylinderHullSet (ps t) := Iff.rfl

/-- Any point `(x, z)` in `cylinderRelaxEpigraphSet` has epigraph sum at least
`cylinderObj ps x.1 x.2.1`. -/
theorem cylinderObj_le_sum_cylinderRelaxEpigraph {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    {x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)} {z : Fin T → ℝ}
    (hq : (x, z) ∈ cylinderRelaxEpigraphSet PbarD PbarC sLo sHi etaD etaC delta s0 ps) :
    cylinderObj ps x.1 x.2.1 ≤ ∑ t : Fin T, z t :=
  Finset.sum_le_sum fun t _ ↦ (hq.2 t).2.2

/-- Lifting a naturally relaxed schedule `x` with its periodwise parabolic cylinder values
produces a feasible point of `cylinderRelaxEpigraphSet`. -/
theorem mem_cylinderRelaxEpigraphSet_cylinder {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    {x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)}
    (hx : x ∈ naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0) :
    (x, fun t ↦ cylinderQuad (ps t) (x.1 t) (x.2.1 t)) ∈
      cylinderRelaxEpigraphSet PbarD PbarC sLo sHi etaD etaC delta s0 ps := by
  refine ⟨hx, fun t ↦ ?_⟩
  rw [mem_naturalRelaxationSet_iff] at hx
  exact ⟨(hx t).1, (hx t).2.2.1, le_rfl⟩

/-- Equality of infimal objective values between minimizing `cylinderObj` over
`naturalRelaxationSet` and minimizing the epigraph sum over `cylinderRelaxEpigraphSet` whenever
`naturalRelaxationSet` is nonempty. -/
theorem sInf_cylinderObj_eq_sInf_cylinderRelaxEpigraph {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    (hNe : (naturalRelaxationSet (T := T) PbarD PbarC sLo sHi etaD etaC delta s0).Nonempty) :
    sInf ((fun x ↦ cylinderObj ps x.1 x.2.1) ''
        naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0) =
      sInf ((fun q ↦ ∑ t : Fin T, q.2 t) ''
        cylinderRelaxEpigraphSet PbarD PbarC sLo sHi etaD etaC delta s0 ps) := by
  have hNonneg : ∀ x ∈ naturalRelaxationSet (T := T) PbarD PbarC sLo sHi etaD etaC delta s0,
      0 ≤ cylinderObj ps x.1 x.2.1 := by
    intro x hx
    rw [mem_naturalRelaxationSet_iff] at hx
    exact cylinderObj_nonneg ps (fun t ↦ (hx t).1) (fun t ↦ (hx t).2.2.1)
  have hBddCyl : BddBelow ((fun x ↦ cylinderObj ps x.1 x.2.1) ''
      naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hNonneg x hx⟩
  have hBddEpi : BddBelow ((fun q ↦ ∑ t : Fin T, q.2 t) ''
      cylinderRelaxEpigraphSet PbarD PbarC sLo sHi etaD etaC delta s0 ps) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨x, z⟩, hq, rfl⟩
    exact (hNonneg x hq.1).trans (cylinderObj_le_sum_cylinderRelaxEpigraph hq)
  rcases hNe with ⟨x₀, hx₀⟩
  have hNeEpi : ((fun q ↦ ∑ t : Fin T, q.2 t) ''
      cylinderRelaxEpigraphSet PbarD PbarC sLo sHi etaD etaC delta s0 ps).Nonempty :=
    ⟨_, ⟨x₀, fun t ↦ cylinderQuad (ps t) (x₀.1 t) (x₀.2.1 t)⟩,
      mem_cylinderRelaxEpigraphSet_cylinder hx₀, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hNeEpi ?_
    rintro _ ⟨⟨x, z⟩, hq, rfl⟩
    exact (csInf_le hBddCyl ⟨x, hq.1, rfl⟩).trans (cylinderObj_le_sum_cylinderRelaxEpigraph hq)
  · refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact csInf_le hBddEpi
      ⟨(x, fun t ↦ cylinderQuad (ps t) (x.1 t) (x.2.1 t)),
        mem_cylinderRelaxEpigraphSet_cylinder hx, rfl⟩

/-- Minimizer equivalence between the quadratic cylinder program over `naturalRelaxationSet` and
the SOC epigraph relaxation over `cylinderRelaxEpigraphSet`. -/
theorem isMinOn_cylinderObj_iff_cylinderRelaxEpigraph {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    {x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)} :
    (x ∈ naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0 ∧
      IsMinOn (fun y ↦ cylinderObj ps y.1 y.2.1)
        (naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0) x) ↔
      (x ∈ naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0 ∧
        IsMinOn (fun q ↦ ∑ t : Fin T, q.2 t)
          (cylinderRelaxEpigraphSet PbarD PbarC sLo sHi etaD etaC delta s0 ps)
          (x, fun t ↦ cylinderQuad (ps t) (x.1 t) (x.2.1 t))) := by
  constructor
  · rintro ⟨hx, hMin⟩
    refine ⟨hx, ?_⟩
    rintro ⟨y, z⟩ hq
    exact (hMin hq.1).trans (cylinderObj_le_sum_cylinderRelaxEpigraph hq)
  · rintro ⟨hx, hMin⟩
    refine ⟨hx, ?_⟩
    intro y hy
    exact hMin (mem_cylinderRelaxEpigraphSet_cylinder hy)

/-- The infimal value of the parabolic cylinder relaxation on `naturalRelaxationSet` is a lower
bound on the infimal tracking error over `operationalSet` whenever `operationalSet` is nonempty. -/
theorem sInf_cylinderObj_le_sInf_trackingObj {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    (hNe : (operationalSet (T := T) PbarD PbarC sLo sHi etaD etaC delta s0).Nonempty) :
    sInf ((fun x ↦ cylinderObj ps x.1 x.2.1) ''
        naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0) ≤
      sInf ((fun x ↦ trackingObj ps x.1 x.2.1) ''
        operationalSet PbarD PbarC sLo sHi etaD etaC delta s0) := by
  have hBddCyl : BddBelow ((fun x ↦ cylinderObj ps x.1 x.2.1) ''
      naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_naturalRelaxationSet_iff] at hx
    exact cylinderObj_nonneg ps (fun t ↦ (hx t).1) (fun t ↦ (hx t).2.2.1)
  rcases hNe with ⟨x₀, hx₀⟩
  refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [← cylinderObj_eq_trackingObj_of_mem_operationalSet hx]
  exact csInf_le hBddCyl ⟨x, operationalSet_subset_naturalRelaxationSet _ _ _ _ _ _ _ _ hx, rfl⟩

/-- The infimal value of the parabolic cylinder relaxation dominates the natural relaxation value
whenever `naturalRelaxationSet` is nonempty. -/
theorem sInf_trackingObj_naturalRelax_le_sInf_cylinderObj {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    (hNe : (naturalRelaxationSet (T := T) PbarD PbarC sLo sHi etaD etaC delta s0).Nonempty) :
    sInf ((fun x ↦ trackingObj ps x.1 x.2.1) ''
        naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0) ≤
      sInf ((fun x ↦ cylinderObj ps x.1 x.2.1) ''
        naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0) := by
  have hBddTrack : BddBelow ((fun x ↦ trackingObj ps x.1 x.2.1) ''
      naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact trackingObj_nonneg ps x.1 x.2.1⟩
  rcases hNe with ⟨x₀, hx₀⟩
  refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le hBddTrack ⟨x, hx, rfl⟩).trans
    (trackingObj_le_cylinderObj_of_mem_naturalRelaxationSet hx)

end MultiPeriodRelaxation

/-! ### 5. Pencil of quadrics through the two branches -/

section PencilOfQuadrics

open scoped Matrix

/-- One-parameter pencil of quadrics `g_λ(pd, pc) = (pd - pc - ps)^2 + (2 + λ) * (pd * pc)`
containing both branches of `singlePeriodEpigraph ps`. -/
def pencilQuad (ps lam pd pc : ℝ) : ℝ :=
  (pd - pc - ps) ^ 2 + (2 + lam) * (pd * pc)

lemma pencilQuad_def (ps lam pd pc : ℝ) :
    pencilQuad ps lam pd pc = (pd - pc - ps) ^ 2 + (2 + lam) * (pd * pc) := rfl

@[simp, grind =]
lemma pencilQuad_apply (ps lam pd pc : ℝ) :
    pencilQuad ps lam pd pc = (pd - pc - ps) ^ 2 + (2 + lam) * (pd * pc) := rfl

/-- Every member of the pencil agrees with the tracking error on `pd = 0`. -/
theorem pencilQuad_eq_on_pd_zero {ps lam pd pc : ℝ} (hpd : pd = 0) :
    pencilQuad ps lam pd pc = (pd - pc - ps) ^ 2 := by
  simp [hpd]

/-- Every member of the pencil agrees with the tracking error on `pc = 0`. -/
theorem pencilQuad_eq_on_pc_zero {ps lam pd pc : ℝ} (hpc : pc = 0) :
    pencilQuad ps lam pd pc = (pd - pc - ps) ^ 2 := by
  simp [hpc]

/-- The `λ = 2` member of the pencil is the parabolic cylinder `cylinderQuad`. -/
theorem pencilQuad_two (ps pd pc : ℝ) :
    pencilQuad ps 2 pd pc = cylinderQuad ps pd pc := by
  rw [pencilQuad_apply, cylinderQuad_eq_penalty]
  ring

/-- The `λ = -2` member of the pencil is the tracking error `(pd - pc - ps)^2`. -/
theorem pencilQuad_neg_two (ps pd pc : ℝ) :
    pencilQuad ps (-2) pd pc = (pd - pc - ps) ^ 2 := by
  rw [pencilQuad_apply]
  ring

/-- Expanded polynomial form of `pencilQuad`:
`pd^2 + pc^2 + lam * pd * pc - 2 * ps * (pd - pc) + ps^2`. -/
theorem pencilQuad_expanded (ps lam pd pc : ℝ) :
    pencilQuad ps lam pd pc =
      pd ^ 2 + pc ^ 2 + lam * pd * pc - 2 * ps * (pd - pc) + ps ^ 2 := by
  rw [pencilQuad_apply]
  ring

/-- Hessian matrix of `fun (pd, pc) ↦ pencilQuad ps lam pd pc`, with diagonal entries `2` and
off-diagonal entries `lam`. -/
def pencilHessian (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else lam

lemma pencilHessian_def (lam : ℝ) :
    pencilHessian lam = Matrix.of (fun i j : Fin 2 ↦ if i = j then 2 else lam) := rfl

@[simp, grind =]
lemma pencilHessian_apply (lam : ℝ) (i j : Fin 2) :
    pencilHessian lam i j = if i = j then 2 else lam := rfl

/-- `pencilHessian lam` is Hermitian (real symmetric) for every `lam : ℝ`. -/
theorem pencilHessian_isHermitian (lam : ℝ) : (pencilHessian lam).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Quadratic form associated to `pencilHessian lam`:
`v ⬝ᵥ (pencilHessian lam *ᵥ v) = 2 * v 0 ^ 2 + 2 * lam * v 0 * v 1 + 2 * v 1 ^ 2`. -/
theorem pencilHessian_quadraticForm (lam : ℝ) (v : Fin 2 → ℝ) :
    dotProduct v (pencilHessian lam *ᵥ v) =
      2 * v 0 ^ 2 + 2 * lam * v 0 * v 1 + 2 * v 1 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, pencilHessian_apply]
  norm_num
  ring

/-- Determinant of `pencilHessian lam` equals `4 - lam ^ 2`. -/
theorem pencilHessian_det (lam : ℝ) : (pencilHessian lam).det = 4 - lam ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [pencilHessian_apply]
  norm_num
  ring

/-- `pencilHessian lam` is singular if and only if `lam = 2 ∨ lam = -2`. -/
theorem pencilHessian_det_eq_zero_iff (lam : ℝ) :
    (pencilHessian lam).det = 0 ↔ lam = 2 ∨ lam = -2 := by
  rw [pencilHessian_det, sub_eq_zero, eq_comm,
    show (4 : ℝ) = 2 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg]

/-- `pencilHessian lam` is positive semidefinite if and only if `|lam| ≤ 2`. -/
theorem pencilHessian_posSemidef_iff (lam : ℝ) :
    (pencilHessian lam).PosSemidef ↔ |lam| ≤ 2 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hq⟩
    have h1 := hq ![1, -1]
    have h2 := hq ![1, 1]
    simp only [star_trivial] at h1 h2
    rw [pencilHessian_quadraticForm] at h1 h2
    norm_num at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hlam
    refine ⟨pencilHessian_isHermitian lam, fun v ↦ ?_⟩
    simp only [star_trivial]
    rw [pencilHessian_quadraticForm]
    rcases abs_le.mp hlam with ⟨hlo, hhi⟩
    rcases le_total 0 lam with h0 | h0
    · have hid : 2 * v 0 ^ 2 + 2 * lam * v 0 * v 1 + 2 * v 1 ^ 2 =
          (2 - lam) * (v 0 ^ 2 + v 1 ^ 2) + lam * (v 0 + v 1) ^ 2 := by ring
      rw [hid]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 0 + v 1)]
    · have hid : 2 * v 0 ^ 2 + 2 * lam * v 0 * v 1 + 2 * v 1 ^ 2 =
          (2 + lam) * (v 0 ^ 2 + v 1 ^ 2) + (-lam) * (v 0 - v 1) ^ 2 := by ring
      rw [hid]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 0 - v 1)]

/-- `fun x : ℝ × ℝ ↦ pencilQuad ps lam x.1 x.2` is convex on `ℝ × ℝ` if and only if `|lam| ≤ 2`. -/
theorem convexOn_pencilQuad_iff (ps lam : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ × ℝ ↦ pencilQuad ps lam x.1 x.2) ↔ |lam| ≤ 2 := by
  constructor
  · intro hConv
    have h1 := hConv.2 (Set.mem_univ ((1 : ℝ), (0 : ℝ))) (Set.mem_univ ((0 : ℝ), (1 : ℝ)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h2 := hConv.2 (Set.mem_univ ((1 : ℝ), (0 : ℝ))) (Set.mem_univ ((0 : ℝ), (-1 : ℝ)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      pencilQuad_apply] at h1 h2
    have hid1 : (1 / 2 * 1 + 1 / 2 * 0 - (1 / 2 * 0 + 1 / 2 * 1) - ps) ^ 2 +
        (2 + lam) * ((1 / 2 * 1 + 1 / 2 * 0) * (1 / 2 * 0 + 1 / 2 * 1)) =
        ps ^ 2 + (2 + lam) / 4 := by ring
    have hid1r : 1 / 2 * ((1 - 0 - ps) ^ 2 + (2 + lam) * (1 * 0)) +
        1 / 2 * ((0 - 1 - ps) ^ 2 + (2 + lam) * (0 * 1)) = ps ^ 2 + 1 := by ring
    have hid2 : (1 / 2 * 1 + 1 / 2 * 0 - (1 / 2 * 0 + 1 / 2 * -1) - ps) ^ 2 +
        (2 + lam) * ((1 / 2 * 1 + 1 / 2 * 0) * (1 / 2 * 0 + 1 / 2 * -1)) =
        (1 - ps) ^ 2 - (2 + lam) / 4 := by ring
    have hid2r : 1 / 2 * ((1 - 0 - ps) ^ 2 + (2 + lam) * (1 * 0)) +
        1 / 2 * ((0 - -1 - ps) ^ 2 + (2 + lam) * (0 * -1)) = (1 - ps) ^ 2 := by ring
    rw [hid1, hid1r] at h1
    rw [hid2, hid2r] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hlam
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      pencilQuad_expanded]
    set dx : ℝ := x.1 - y.1
    set dy : ℝ := x.2 - y.2
    have hid :
        a * (x.1 ^ 2 + x.2 ^ 2 + lam * x.1 * x.2 - 2 * ps * (x.1 - x.2) + ps ^ 2) +
          b * (y.1 ^ 2 + y.2 ^ 2 + lam * y.1 * y.2 - 2 * ps * (y.1 - y.2) + ps ^ 2) -
          ((a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 +
            lam * (a * x.1 + b * y.1) * (a * x.2 + b * y.2) -
            2 * ps * (a * x.1 + b * y.1 - (a * x.2 + b * y.2)) + ps ^ 2) =
          a * b * (dx ^ 2 + lam * dx * dy + dy ^ 2) := by
      have hid0 :
          (a + b) * (a * (x.1 ^ 2 + x.2 ^ 2 + lam * x.1 * x.2) +
            b * (y.1 ^ 2 + y.2 ^ 2 + lam * y.1 * y.2)) -
            ((a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 +
              lam * (a * x.1 + b * y.1) * (a * x.2 + b * y.2)) =
            a * b * ((x.1 - y.1) ^ 2 + lam * (x.1 - y.1) * (x.2 - y.2) + (x.2 - y.2) ^ 2) := by
        ring
      rw [hab, one_mul] at hid0
      have haff :
          a * (-2 * ps * (x.1 - x.2) + ps ^ 2) + b * (-2 * ps * (y.1 - y.2) + ps ^ 2) -
            (-2 * ps * (a * x.1 + b * y.1 - (a * x.2 + b * y.2)) + ps ^ 2) = 0 := by
        calc a * (-2 * ps * (x.1 - x.2) + ps ^ 2) + b * (-2 * ps * (y.1 - y.2) + ps ^ 2) -
              (-2 * ps * (a * x.1 + b * y.1 - (a * x.2 + b * y.2)) + ps ^ 2)
            = a * (-2 * ps * (x.1 - x.2) + ps ^ 2) + b * (-2 * ps * (y.1 - y.2) + ps ^ 2) -
                (-2 * ps * (a * x.1 + b * y.1 - (a * x.2 + b * y.2)) + (a + b) * ps ^ 2) := by
                rw [hab, one_mul]
          _ = 0 := by ring
      dsimp [dx, dy]
      linarith
    have hquad : 0 ≤ dx ^ 2 + lam * dx * dy + dy ^ 2 := by
      rcases abs_le.mp hlam with ⟨hlo, hhi⟩
      rcases le_total 0 lam with h0 | h0
      · have hsplit : dx ^ 2 + lam * dx * dy + dy ^ 2 =
            (1 - lam / 2) * (dx ^ 2 + dy ^ 2) + (lam / 2) * (dx + dy) ^ 2 := by ring
        rw [hsplit]
        nlinarith [sq_nonneg dx, sq_nonneg dy, sq_nonneg (dx + dy)]
      · have hsplit : dx ^ 2 + lam * dx * dy + dy ^ 2 =
            (1 + lam / 2) * (dx ^ 2 + dy ^ 2) + (-lam / 2) * (dx - dy) ^ 2 := by ring
        rw [hsplit]
        nlinarith [sq_nonneg dx, sq_nonneg dy, sq_nonneg (dx - dy)]
    nlinarith [mul_nonneg ha hb]

/-- Ruling identity for the parabolic cylinder (`λ = 2`): translating `(pd, pc)` along `(1, -1)`
changes `cylinderQuad` linearly by `-4 * ps * t`, corresponding to rulings parallel to
`(-4 * ps, 1, -1)`. -/
theorem cylinderQuad_ruling (ps pd pc t : ℝ) :
    cylinderQuad ps (pd + t) (pc - t) = cylinderQuad ps pd pc - 4 * ps * t := by
  rw [cylinderQuad_apply, cylinderQuad_apply]
  ring

/-- Ruling identity for the natural relaxation (`λ = -2`): shifting `(pd, pc)` along `(1, 1)`
leaves `pencilQuad ps (-2)` invariant, corresponding to rulings parallel to `(0, 1, 1)`. -/
theorem pencilQuad_neg_two_ruling (ps pd pc t : ℝ) :
    pencilQuad ps (-2) (pd + t) (pc + t) = pencilQuad ps (-2) pd pc := by
  rw [pencilQuad_neg_two, pencilQuad_neg_two]
  ring_nf

/-- On the nonnegative quadrant `0 ≤ pd`, `0 ≤ pc`, the pencil `pencilQuad ps lam pd pc` is
nondecreasing in `lam`. -/
theorem pencilQuad_mono_lam {ps lam₁ lam₂ pd pc : ℝ}
    (hpd : 0 ≤ pd) (hpc : 0 ≤ pc) (hlam : lam₁ ≤ lam₂) :
    pencilQuad ps lam₁ pd pc ≤ pencilQuad ps lam₂ pd pc := by
  rw [pencilQuad_apply, pencilQuad_apply]
  nlinarith [mul_nonneg hpd hpc]

/-- For every convex member `|lam| ≤ 2` of the pencil, on the nonnegative quadrant `0 ≤ pd`,
`0 ≤ pc`, `pencilQuad ps lam pd pc` lies between the natural relaxation (`lam = -2`) and the
parabolic cylinder (`lam = 2`). -/
theorem pencilQuad_bounds_of_abs_le {ps lam pd pc : ℝ}
    (hlam : |lam| ≤ 2) (hpd : 0 ≤ pd) (hpc : 0 ≤ pc) :
    pencilQuad ps (-2) pd pc ≤ pencilQuad ps lam pd pc ∧
      pencilQuad ps lam pd pc ≤ cylinderQuad ps pd pc := by
  rcases abs_le.mp hlam with ⟨hlo, hhi⟩
  refine ⟨pencilQuad_mono_lam hpd hpc hlo, ?_⟩
  rw [← pencilQuad_two]
  exact pencilQuad_mono_lam hpd hpc hhi

/-- Among all members of the pencil `pencilQuad ps lam`, the nonnegative-quadrant epigraph equals
`convexHull ℝ (singlePeriodEpigraph ps)` if and only if `lam = 2`. -/
theorem pencilEpigraph_eq_convexHull_iff (ps lam : ℝ) :
    {p : ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ pencilQuad ps lam p.2.1 p.2.2 ≤ p.1} =
      convexHull ℝ (singlePeriodEpigraph ps) ↔ lam = 2 := by
  rw [convexHull_singlePeriodEpigraph_eq]
  constructor
  · intro heq
    have hmem1 : (pencilQuad ps lam 1 1, (1 : ℝ), (1 : ℝ)) ∈ cylinderHullSet ps := by
      rw [← heq]
      exact ⟨zero_le_one, zero_le_one, le_rfl⟩
    have hmem2 : (cylinderQuad ps 1 1, (1 : ℝ), (1 : ℝ)) ∈
        {p : ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ pencilQuad ps lam p.2.1 p.2.2 ≤ p.1} := by
      rw [heq]
      exact ⟨zero_le_one, zero_le_one, le_rfl⟩
    rw [mem_cylinderHullSet_iff, cylinderQuad_eq_penalty] at hmem1
    rw [Set.mem_ofPred_eq, ← pencilQuad_two, pencilQuad_apply] at hmem2
    have h1 := hmem1.2.2
    have h2 := hmem2.2.2
    rw [pencilQuad_apply] at h1 h2
    dsimp only at h1 h2
    linarith
  · rintro rfl
    ext p
    simp only [Set.mem_ofPred_eq, mem_cylinderHullSet_iff, pencilQuad_two]

end PencilOfQuadrics

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- At `ps = 1`, `(1, 1, 1)` lies strictly outside `cylinderHullSet 1` since
`cylinderQuad 1 1 1 = 5 > 1`. -/
theorem not_mem_cylinderHullSet_witness :
    ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ∉ cylinderHullSet 1 := by
  rw [mem_cylinderHullSet_iff, cylinderQuad_apply]
  norm_num

/-- At `ps = 1`, `(5, 1, 1)` lies in `cylinderHullSet 1 \ singlePeriodEpigraph 1`, witnessing that
the convex hull strictly contains `singlePeriodEpigraph 1`. -/
theorem mem_cylinderHullSet_diff_singlePeriodEpigraph_witness :
    ((5 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ cylinderHullSet 1 \ singlePeriodEpigraph 1 := by
  refine ⟨?_, ?_⟩
  · rw [mem_cylinderHullSet_iff, cylinderQuad_apply]
    norm_num
  · rw [mem_singlePeriodEpigraph_iff]
    norm_num

/-- Sharpness of the cylinder relative to the paraboloid (`lam = 0`): at `ps = 1, pd = 1, pc = 1`,
the paraboloid epigraph admits `(3, 1, 1)` whereas `cylinderQuad 1 1 1 = 5 > 3`, so
`(3, 1, 1) ∉ cylinderHullSet 1`. -/
theorem pencilQuad_paraboloid_witness :
    pencilQuad 1 0 1 1 ≤ 3 ∧ 3 < cylinderQuad 1 1 1 ∧
      ((3 : ℝ), (1 : ℝ), (1 : ℝ)) ∉ cylinderHullSet 1 := by
  rw [pencilQuad_apply, mem_cylinderHullSet_iff, cylinderQuad_apply]
  norm_num

end Witnesses

end Optimization.SetPointTracking
