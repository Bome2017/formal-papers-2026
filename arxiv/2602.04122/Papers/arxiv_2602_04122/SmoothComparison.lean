/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, He-Yi Liu, Bo Zeng, "New Outer
   Approximation Algorithms for Nonsmooth Convex MINLP Problems", arXiv:2602.04122,
   https://arxiv.org/abs/2602.04122. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_04122/README.md.
-/

public import Papers.arxiv_2602_04122.IllustrativeExample
public import Papers.arxiv_2602_04122.SmoothAlgorithms

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Polyhedral Comparisons, `\eqref{3.33-251030}` Erratum, and Example 3.1 (`arXiv:2602.04122v1`)

Formalization of the polyhedral comparison, parameter `\eqref{3.33-251030}` erratum, and smooth
Example 3.1 link in Section 3.4 (`Compared with Classic OA for Convex MINLP`, lines 1020–1237) of
`arXiv:2602.04122v1` under standard Lean axioms.

## Main declarations

- Polyhedral & LP-relaxation comparison: `Papers.arxiv_2602_04122.active_cut_iff_of_pos`,
  `Papers.arxiv_2602_04122.classicOAMPSet_subset_smoothNewMPSet`,
  `Papers.arxiv_2602_04122.smoothNewMPSet_eq_classicOAMPSet_of_one_le_rho`,
  `Papers.arxiv_2602_04122.smoothLPRelaxSet`,
  `Papers.arxiv_2602_04122.smoothLPRelaxSet_subset_of_le`.
- Strict separation witnesses:
  `Papers.arxiv_2602_04122.exists_strict_tightening_lp_relax_of_smoothRhoParam`,
  `Papers.arxiv_2602_04122.exists_strict_loosening_smoothNewMPSet_of_rho_lt_one`.
- Erratum witnesses (`\eqref{3.33-251030}`, `\eqref{3.23-251030}`):
  `Papers.arxiv_2602_04122.erratum_smooth_pi_zero_div_counterexample`,
  `Papers.arxiv_2602_04122.erratum_unbounded_piSet_of_infinite_intSubset`.
- Example 3.1 smooth connection: `Papers.arxiv_2602_04122.ex31_isSmoothMINLPStanding`,
  `Papers.arxiv_2602_04122.ex31_iter2_isSmoothFeasibleKKT`,
  `Papers.arxiv_2602_04122.ex31_iter2_smoothPiParam_eq`,
  `Papers.arxiv_2602_04122.ex31_iter2_smoothRhoParam_eq`.

## Source correspondence

Formalizes lines 1027–1035 and 1169–1237 of
`New_OA_for_convex_MINLP-WLZ-v1.tex` (`arXiv:2602.04122v1`),
linking `\eqref{3.33-251030}`, `\eqref{3.35-251030}`, `\eqref{3.34-251030}`, and Example 3.1
(`\eqref{3.36-251216}`).

## Formalization Notes

See `README.md#formalization-notes` for `\eqref{3.33-251030}` (`Π_k ≥ 0` allowing division
by zero when `Π_k = 0`), missing finiteness of `Y ∩ ℤ^p` in `\eqref{3.23-251030}`, and Figure 4
caption parameter mismatch.
-/

public section

open Filter Set TauCeti Optimization VariationalAnalysis
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2602_04122

private lemma sub_toLp_pair {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (z : WithLp 2 (E × F)) (x : E) (y : F) :
    z - WithLp.toLp 2 (x, y) = WithLp.toLp 2 (z.fst - x, z.snd - y) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ E F).injective
  simp only [map_sub, WithLp.prodContinuousLinearEquiv_apply]; ext <;> rfl

/-! ### 1. Polyhedral Comparisons and Continuous LP Relaxations -/

/-- Active constraints (`g_i(x_j, y_j) = 0`) yield the exact same cut hyperplane for every positive
scaling parameter `r > 0` as for classical OA (`r = 1`). -/
theorem active_cut_iff_of_pos {n p : ℕ} {φ : JointSpace n p → ℝ} {z₀ z : JointSpace n p}
    (hact : φ z₀ = 0) {r : ℝ} (hr : 0 < r) :
    φ z₀ + r * ⟪gradient φ z₀, z - z₀⟫_ℝ ≤ 0 ↔ φ z₀ + ⟪gradient φ z₀, z - z₀⟫_ℝ ≤ 0 := by
  rw [hact, zero_add, zero_add]
  exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hr, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hr.le h⟩

private lemma scaled_cut_le_of_rho_le {n p : ℕ} {φ : JointSpace n p → ℝ} {z₀ z : JointSpace n p}
    (hnonpos : φ z₀ ≤ 0) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (h2 : φ z₀ + r₂ * ⟪gradient φ z₀, z - z₀⟫_ℝ ≤ 0) :
    φ z₀ + r₁ * ⟪gradient φ z₀, z - z₀⟫_ℝ ≤ 0 := by
  rcases le_total 0 ⟪gradient φ z₀, z - z₀⟫_ℝ with hd | hd
  · linarith [mul_le_mul_of_nonneg_right h12 hd]
  · linarith [mul_nonpos_of_nonneg_of_nonpos hr₁ hd]

/-- On `X × (Y ∩ ℤ^p)`, every feasible point of `classicOAMPSet` satisfies the smooth New OA cuts
in `smoothNewMPSet` (because active cuts are scale-invariant and inactive cuts hold on all of
`X × (Y ∩ ℤ^p)` under `smoothRhoParam`). -/
theorem classicOAMPSet_subset_smoothNewMPSet {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hX_bd : Bornology.IsBounded X)
    (hYfin : (intSubset Y).Finite) {Tk Sk : Finset (EuclideanSpace ℝ (Fin p))}
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (hxT : ∀ yJ ∈ Tk, xT yJ ∈ nlpFeasibleSet g X yJ) :
    classicOAMPSet f g X Y Tk Sk xT xS ⊆ smoothNewMPSet f g X Y Tk Sk xT xS := by
  intro q hq
  obtain ⟨hqX, hqY, hlt, hobj, hconT, hconS⟩ := mem_classicOAMPSet_iff.1 hq
  refine mem_smoothNewMPSet_iff.2 ⟨hqX, hqY, hlt, hobj, fun yJ hyJ i ↦ ?_, hconS⟩
  by_cases hact : g i (WithLp.toLp 2 (xT yJ, yJ)) = 0
  · exact (active_cut_iff_of_pos hact (smoothRhoParam_pos (hxT yJ hyJ))).2 (hconT yJ hyJ i)
  · have hi := mem_inactiveIndices_iff.2 hact
    have hmem : ⟪gradient (g i) (WithLp.toLp 2 (xT yJ, yJ)),
        q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ∈
        piSet g X Y (xT yJ) yJ (fun j ↦ (gradient (g j) (WithLp.toLp 2 (xT yJ, yJ))).fst)
          (fun j ↦ (gradient (g j) (WithLp.toLp 2 (xT yJ, yJ))).snd) := by
      rw [mem_piSet_iff]
      refine ⟨i, hi, q.1.fst, hqX, q.1.snd, hqY, ?_⟩
      rw [← sub_toLp_pair]; rfl
    have hle_pi := le_piParam_of_mem hX_bd hYfin hmem
    rw [smoothRhoParam_def, rhoParam_def]; dsimp only
    split_ifs with hcond
    · set J := inactiveIndices g (xT yJ) yJ
      set M := J.sup' hcond.1 fun k ↦ g k (WithLp.toLp 2 (xT yJ, yJ))
      set piV := piParam g X Y (xT yJ) yJ
        (fun k ↦ (gradient (g k) (WithLp.toLp 2 (xT yJ, yJ))).fst)
        (fun k ↦ (gradient (g k) (WithLp.toLp 2 (xT yJ, yJ))).snd)
      have hxfeas := (mem_nlpFeasibleSet_iff.1 (hxT yJ hyJ)).2
      have hM_nonpos : M ≤ 0 := Finset.sup'_le hcond.1 _ fun k _ ↦ hxfeas k
      have hrho_nn : 0 ≤ (-M) / piV := div_nonneg (neg_nonneg.2 hM_nonpos) hcond.2.le
      have hmul : ((-M) / piV) * ⟪gradient (g i) (WithLp.toLp 2 (xT yJ, yJ)),
          q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ -M :=
        (mul_le_mul_of_nonneg_left hle_pi hrho_nn).trans_eq (div_mul_cancel₀ _ hcond.2.ne')
      have hgi_le : g i (WithLp.toLp 2 (xT yJ, yJ)) ≤ M :=
        Finset.le_sup' (fun k ↦ g k (WithLp.toLp 2 (xT yJ, yJ))) hi
      linarith
    · rw [one_mul]; exact hconT yJ hyJ i

/-- Whenever `1 ≤ smoothRhoParam g X Y (xT yJ) yJ` for all `yJ ∈ Tk`, the integer-constrained
master feasible sets `smoothNewMPSet` and `classicOAMPSet` coincide identically. -/
theorem smoothNewMPSet_eq_classicOAMPSet_of_one_le_rho {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hX_bd : Bornology.IsBounded X)
    (hYfin : (intSubset Y).Finite) {Tk Sk : Finset (EuclideanSpace ℝ (Fin p))}
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (hxT : ∀ yJ ∈ Tk, xT yJ ∈ nlpFeasibleSet g X yJ)
    (hrho : ∀ yJ ∈ Tk, 1 ≤ smoothRhoParam g X Y (xT yJ) yJ) :
    smoothNewMPSet f g X Y Tk Sk xT xS = classicOAMPSet f g X Y Tk Sk xT xS := by
  refine Set.Subset.antisymm (fun q hq ↦ ?_)
    (classicOAMPSet_subset_smoothNewMPSet hX_bd hYfin hxT)
  obtain ⟨hqX, hqY, hlt, hobj, hconT, hconS⟩ := mem_smoothNewMPSet_iff.1 hq
  refine mem_classicOAMPSet_iff.2 ⟨hqX, hqY, hlt, hobj, fun yJ hyJ i ↦ ?_, hconS⟩
  simpa only [one_mul] using scaled_cut_le_of_rho_le
    ((mem_nlpFeasibleSet_iff.1 (hxT yJ hyJ)).2 i) zero_le_one (hrho yJ hyJ) (hconT yJ hyJ i)

/-- Continuous LP relaxation of the outer-approximating polyhedron over `(x, y) ∈ X × Y` (without
integrality `y ∈ ℤ^p`, matching the shaded polyhedral regions in Figures 2–4). -/
noncomputable def smoothLPRelaxSet {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) (Tk Sk : Finset (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ) : Set (JointSpace n p × ℝ) :=
  {q | q.1.fst ∈ X ∧ q.1.snd ∈ Y ∧ (q.2 : EReal) < ubdVal f xT Tk ∧
    (∀ yJ ∈ Tk,
      f (WithLp.toLp 2 (xT yJ, yJ)) +
        ⟪gradient f (WithLp.toLp 2 (xT yJ, yJ)), q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ q.2) ∧
    (∀ yJ ∈ Tk, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xT yJ, yJ)) +
        rho yJ * ⟪gradient (g i) (WithLp.toLp 2 (xT yJ, yJ)),
          q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ 0) ∧
    (∀ yL ∈ Sk, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xS yL, yL)) +
        ⟪gradient (g i) (WithLp.toLp 2 (xS yL, yL)),
          q.1 - WithLp.toLp 2 (xS yL, yL)⟫_ℝ ≤ 0)}

@[simp]
lemma mem_smoothLPRelaxSet_iff {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} {Tk Sk : Finset (EuclideanSpace ℝ (Fin p))}
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {rho : EuclideanSpace ℝ (Fin p) → ℝ} {q : JointSpace n p × ℝ} :
    q ∈ smoothLPRelaxSet f g X Y Tk Sk xT xS rho ↔
      q.1.fst ∈ X ∧ q.1.snd ∈ Y ∧ (q.2 : EReal) < ubdVal f xT Tk ∧
      (∀ yJ ∈ Tk,
        f (WithLp.toLp 2 (xT yJ, yJ)) +
          ⟪gradient f (WithLp.toLp 2 (xT yJ, yJ)), q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ q.2) ∧
      (∀ yJ ∈ Tk, ∀ i : Fin m,
        g i (WithLp.toLp 2 (xT yJ, yJ)) +
          rho yJ * ⟪gradient (g i) (WithLp.toLp 2 (xT yJ, yJ)),
            q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ 0) ∧
      (∀ yL ∈ Sk, ∀ i : Fin m,
        g i (WithLp.toLp 2 (xS yL, yL)) +
          ⟪gradient (g i) (WithLp.toLp 2 (xS yL, yL)),
            q.1 - WithLp.toLp 2 (xS yL, yL)⟫_ℝ ≤ 0) :=
  Iff.rfl

/-- Monotonicity of the continuous outer-approximating polyhedron `smoothLPRelaxSet` in `rho`:
whenever `0 ≤ rho₁ yJ ≤ rho₂ yJ` for all `yJ ∈ Tk`, `rho₂` yields a tighter polyhedral
relaxation than `rho₁` (`rho₂ ⊆ rho₁`). In particular, `1 ≤ smoothRhoParam` tightens the
classical OA polyhedral relaxation (`rho = 1`) over `X × Y`. -/
theorem smoothLPRelaxSet_subset_of_le {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} {Tk Sk : Finset (EuclideanSpace ℝ (Fin p))}
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {rho₁ rho₂ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hxT : ∀ yJ ∈ Tk, xT yJ ∈ nlpFeasibleSet g X yJ)
    (hnn : ∀ yJ ∈ Tk, 0 ≤ rho₁ yJ) (hle : ∀ yJ ∈ Tk, rho₁ yJ ≤ rho₂ yJ) :
    smoothLPRelaxSet f g X Y Tk Sk xT xS rho₂ ⊆
      smoothLPRelaxSet f g X Y Tk Sk xT xS rho₁ := by
  intro q hq
  obtain ⟨hqX, hqY, hlt, hobj, hconT, hconS⟩ := mem_smoothLPRelaxSet_iff.1 hq
  exact mem_smoothLPRelaxSet_iff.2 ⟨hqX, hqY, hlt, hobj, fun yJ hyJ i ↦ scaled_cut_le_of_rho_le
    ((mem_nlpFeasibleSet_iff.1 (hxT yJ hyJ)).2 i) (hnn yJ hyJ) (hle yJ hyJ) (hconT yJ hyJ i),
    hconS⟩

/-! ### 2. Strict Separation Witnesses and Section 3.4 `\eqref{3.33-251030}` Erratum -/

private noncomputable def aff1d (c d : ℝ) : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ where
  toFun x := c * x 0 + d
  linear := ⟨⟨fun x ↦ c * x 0, fun _ _ ↦ by simp only [PiLp.add_apply]; ring⟩,
    fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩
  map_vadd' _ _ := by
    simp only [vadd_eq_add, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
  cont := (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add continuous_const

private lemma aff1d_apply (c d : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : aff1d c d x = c * x 0 + d :=
  rfl

private lemma ex31Vec_zero : ex31Vec 0 = 0 := by
  ext i; simp [ex31Vec_apply]

private lemma toLp_zero_pair :
    WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) = 0 := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  ext <;> rfl

private lemma icc1_poly_bd' (a b : ℝ) :
    IsConvexPolyhedron ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b}) ∧
    Bornology.IsBounded ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b}) := by
  let φ : Fin 2 → (EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ) := ![aff1d (-1) a, aff1d 1 (-b)]
  refine ⟨?_, (Metric.isBounded_closedBall : Bornology.IsBounded
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (|a| + |b|))).subset fun x hx ↦ ?_⟩
  · rw [show {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} = {x | ∀ i : Fin 2, φ i x ≤ 0}
      from Set.ext fun x ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, Fin.forall_fin_two, φ, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, aff1d_apply]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]
    exact isConvexPolyhedron_setOf_forall φ
  · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simpa only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] using abs_le.2 ⟨by
      linarith [hx.1, neg_abs_le a, abs_nonneg b], by linarith [hx.2, le_abs_self b, abs_nonneg a]⟩

private lemma aff1_smooth (a b c : ℝ) :
    ContDiff ℝ 1 (fun z : JointSpace 1 1 ↦ a * z.fst 0 + b * z.snd 0 + c) ∧
    ConvexOn ℝ Set.univ (fun z : JointSpace 1 1 ↦ a * z.fst 0 + b * z.snd 0 + c) ∧
    ∀ z : JointSpace 1 1, gradient (fun w : JointSpace 1 1 ↦ a * w.fst 0 + b * w.snd 0 + c) z =
      WithLp.toLp 2 (ex31Vec a, ex31Vec b) := by
  let L : JointSpace 1 1 →L[ℝ] ℝ :=
    a • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) _).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap)) +
    b • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) _).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))
  have hL_eq : (fun z : JointSpace 1 1 ↦ a * z.fst 0 + b * z.snd 0 + c) =
      fun z ↦ L z + c := by
    ext z
    change a * z.fst 0 + b * z.snd 0 + c = (a * z.fst 0 + b * z.snd 0) + c
    ring
  refine ⟨contDiff_one_iff_fderiv.2
      ⟨fun _ ↦ by rw [hL_eq]; exact (L.hasFDerivAt.add_const c).differentiableAt, by
        have hfderiv :
            fderiv ℝ (fun z : JointSpace 1 1 ↦ a * z.fst 0 + b * z.snd 0 + c) = fun _ ↦ L :=
          funext fun z ↦ by rw [hL_eq]; exact (L.hasFDerivAt.add_const c).fderiv
        rw [hfderiv]
        exact continuous_const⟩,
    ⟨convex_univ, fun z₁ _ z₂ _ u v _ _ huv ↦ ?_⟩, fun z ↦ ?_⟩
  · change a * (u * z₁.fst 0 + v * z₂.fst 0) + b * (u * z₁.snd 0 + v * z₂.snd 0) + c ≤ _
    linear_combination -c * huv
  · have hg : HasGradientAt (fun w : JointSpace 1 1 ↦ a * w.fst 0 + b * w.snd 0 + c)
        (WithLp.toLp 2 (ex31Vec a, ex31Vec b)) z := by
      rw [hasGradientAt_iff_hasFDerivAt, hL_eq, show InnerProductSpace.toDual ℝ (JointSpace 1 1)
          (WithLp.toLp 2 (ex31Vec a, ex31Vec b)) = L by
        ext w; rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
          PiLp.inner_apply, PiLp.inner_apply]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          ex31Vec_apply, RCLike.inner_apply, conj_trivial]
        change w.fst 0 * a + w.snd 0 * b = a * w.fst 0 + b * w.snd 0
        ring]
      exact L.hasFDerivAt.add_const c
    exact hg.gradient

/-- Strict polyhedral tightening over the continuous LP relaxation `X × Y`: for a smooth convex
MINLP satisfying `IsSmoothMINLPStanding` and Slater `(A1)`, `smoothRhoParam > 1` strictly tightens
`smoothLPRelaxSet` compared to the classical OA polyhedral relaxation (`ρ = 1`). -/
theorem exists_strict_tightening_lp_relax_of_smoothRhoParam :
    ∃ (f : JointSpace 1 1 → ℝ) (g : Fin 1 → JointSpace 1 1 → ℝ)
      (X Y : Set (EuclideanSpace ℝ (Fin 1)))
      (xT xS : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Tk Sk : Finset (EuclideanSpace ℝ (Fin 1))),
      IsSmoothMINLPStanding f g X Y ∧ HasMINLPSlater g X Y ∧ (intSubset Y).Finite ∧
      (∀ yJ ∈ Tk, yJ ∈ feasibleYSet g X Y ∧ IsNLPOptimal f g X yJ (xT yJ)) ∧
      (∀ yJ ∈ Tk, 1 < smoothRhoParam g X Y (xT yJ) yJ) ∧
      smoothLPRelaxSet f g X Y Tk Sk xT xS (fun yJ ↦ smoothRhoParam g X Y (xT yJ) yJ) ⊂
        smoothLPRelaxSet f g X Y Tk Sk xT xS (fun _ ↦ 1) := by
  let f : JointSpace 1 1 → ℝ := fun z ↦ 0 * z.fst 0 + (-1) * z.snd 0 + 0
  let g : Fin 1 → JointSpace 1 1 → ℝ := fun _ z ↦ 0 * z.fst 0 + 1 * z.snd 0 + (-3 / 2)
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Icc (0 : ℝ) (3 / 2)}
  have hf_sm := aff1_smooth 0 (-1) 0; have hg_sm := aff1_smooth 0 1 (-3 / 2)
  have hX_pb := icc1_poly_bd' 0 1; have hY_pb := icc1_poly_bd' 0 (3 / 2)
  have h0_int : (0 : EuclideanSpace ℝ (Fin 1)) ∈ intSubset Y :=
    mem_intSubset_iff.2 ⟨⟨le_rfl, by norm_num⟩, isIntegralVec_iff.2 fun _ ↦ ⟨0, by simp⟩⟩
  have h1_int : ex31Vec 1 ∈ intSubset Y :=
    mem_intSubset_iff.2 ⟨⟨by simp, by norm_num⟩, isIntegralVec_iff.2 fun _ ↦ ⟨1, by simp⟩⟩
  have hintY : ∀ y ∈ intSubset Y, y = 0 ∨ y = ex31Vec 1 := fun y hy ↦ by
    obtain ⟨k, hk⟩ := (isIntegralVec_iff.1 (mem_intSubset_iff.1 hy).2) 0
    have hy01 : (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 3 / 2 := (mem_intSubset_iff.1 hy).1
    have : k = 0 ∨ k = 1 := by
      have : (0 : ℤ) ≤ k := by exact_mod_cast hk ▸ hy01.1
      have : (k : ℝ) ≤ 3 / 2 := hk ▸ hy01.2
      have hk1 : k ≤ 1 := by
        by_contra hgt; have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
        linarith
      omega
    rcases this with rfl | rfl <;> [left; right] <;>
      apply PiLp.ext <;> intro i <;> fin_cases i <;> simpa [ex31Vec_apply] using hk
  have hgrad_g : ∀ z : JointSpace 1 1, gradient (g 0) z = WithLp.toLp 2 (0, ex31Vec 1) :=
    fun z ↦ (hg_sm.2.2 z).trans (by rw [ex31Vec_zero])
  have hpi0 : smoothPiParam g X Y 0 0 = 1 := by
    rw [smoothPiParam_def, piParam_def]
    have hmem : (1 : ℝ) ∈ piSet g X Y 0 0
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (0, 0))).fst)
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (0, 0))).snd) := by
      rw [mem_piSet_iff]
      refine ⟨0, mem_inactiveIndices_iff.2 (by simp [g]), 0, ⟨le_rfl, zero_le_one⟩,
        ex31Vec 1, h1_int, ?_⟩
      rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, hgrad_g]
      simp [ex31Vec_apply]
    refine le_antisymm (csSup_le ⟨1, hmem⟩ fun v hv ↦ ?_) (le_csSup ⟨1, fun v hv ↦ ?_⟩ hmem)
    · rcases mem_piSet_iff.1 hv with ⟨_, _, x, _, y, hyY, rfl⟩
      rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, hgrad_g]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        WithLp.toLp_fst, WithLp.toLp_snd, PiLp.zero_apply, mul_zero, sub_zero, ex31Vec_apply,
        RCLike.inner_apply, conj_trivial, zero_add]
      rcases hintY y hyY with rfl | rfl <;> simp [ex31Vec_apply]
    · rcases mem_piSet_iff.1 hv with ⟨_, _, x, _, y, hyY, rfl⟩
      rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, hgrad_g]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        WithLp.toLp_fst, WithLp.toLp_snd, PiLp.zero_apply, mul_zero, sub_zero, ex31Vec_apply,
        RCLike.inner_apply, conj_trivial, zero_add]
      rcases hintY y hyY with rfl | rfl <;> simp [ex31Vec_apply]
  have hrho0 : smoothRhoParam g X Y 0 0 = 3 / 2 := by
    rw [smoothRhoParam_def, rhoParam_def]; dsimp only
    have hpi' : piParam g X Y 0 0 (fun i ↦ (gradient (g i) (WithLp.toLp 2 (0, 0))).fst)
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (0, 0))).snd) = 1 := by
      simpa [smoothPiParam_def] using hpi0
    rw [hpi']
    have hJ : (inactiveIndices g 0 0).Nonempty := ⟨0, mem_inactiveIndices_iff.2 (by simp [g])⟩
    split_ifs with hcond
    · have : (inactiveIndices g 0 0).sup' hcond.1 (fun i ↦ g i (WithLp.toLp 2 (0, 0))) =
          -3 / 2 := by simp [g]
      rw [this]; norm_num
    · exact absurd ⟨hJ, one_pos⟩ hcond
  let xT : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let xS : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hx_feas : ∀ y ∈ intSubset Y, (0 : EuclideanSpace ℝ (Fin 1)) ∈ nlpFeasibleSet g X y :=
    fun y hy ↦ mem_nlpFeasibleSet_iff.2 ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ by
      rcases hintY y hy with rfl | rfl <;> simp [g, ex31Vec_apply] <;> norm_num⟩
  have hsub : smoothLPRelaxSet f g X Y {0} ∅ xT xS (fun yJ ↦ smoothRhoParam g X Y (xT yJ) yJ) ⊆
      smoothLPRelaxSet f g X Y {0} ∅ xT xS (fun _ ↦ 1) :=
    smoothLPRelaxSet_subset_of_le (fun yJ hyJ ↦ by
        obtain rfl : yJ = 0 := by simpa using hyJ
        exact hx_feas 0 h0_int)
      (fun _ _ ↦ zero_le_one) (fun yJ hyJ ↦ by
        obtain rfl : yJ = 0 := by simpa using hyJ
        simp [xT, hrho0]; norm_num)
  have hq_in : (WithLp.toLp 2 (0, ex31Vec (3 / 2)), (-1 : ℝ)) ∈
      smoothLPRelaxSet f g X Y {0} ∅ xT xS (fun _ ↦ 1) := by
    rw [mem_smoothLPRelaxSet_iff]
    refine ⟨⟨le_rfl, zero_le_one⟩, ⟨by simp [ex31Vec_apply]; norm_num, by simp [ex31Vec_apply]⟩,
      lt_ubdVal_iff.2 fun yJ hyJ ↦ by
        obtain rfl : yJ = 0 := by simpa using hyJ
        simp [xT, f],
      fun yJ hyJ ↦ by
        obtain rfl : yJ = 0 := by simpa using hyJ
        rw [show xT 0 = 0 from rfl, toLp_zero_pair, sub_zero, hf_sm.2.2,
          WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
        simp [f, ex31Vec_apply]; norm_num,
      fun yJ hyJ i ↦ by
        obtain rfl : yJ = 0 := by simpa using hyJ
        fin_cases i; rw [show xT 0 = 0 from rfl, toLp_zero_pair, sub_zero, one_mul, hgrad_g,
          WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
        simp [g, ex31Vec_apply]; norm_num,
      fun _ hyL ↦ False.elim (by simp at hyL)⟩
  have hq_not : (WithLp.toLp 2 (0, ex31Vec (3 / 2)), (-1 : ℝ)) ∉
      smoothLPRelaxSet f g X Y {0} ∅ xT xS (fun yJ ↦ smoothRhoParam g X Y (xT yJ) yJ) := by
    intro hmem
    have hc := (mem_smoothLPRelaxSet_iff.1 hmem).2.2.2.2.1 0 (Finset.mem_singleton_self 0) 0
    rw [show xT 0 = 0 from rfl, hrho0, toLp_zero_pair, sub_zero, hgrad_g,
      WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply] at hc
    simp [g, ex31Vec_apply] at hc; norm_num at hc
  refine ⟨f, g, X, Y, xT, xS, {0}, ∅,
    isSmoothMINLPStanding_iff.2 ⟨isMINLPStanding_iff.2 ⟨hf_sm.2.1, hf_sm.1.continuous,
        fun _ ↦ hg_sm.2.1, fun _ ↦ hg_sm.1.continuous, hX_pb.1, ⟨0, ⟨le_rfl, zero_le_one⟩⟩,
        hX_pb.2, hY_pb.1⟩,
      hf_sm.1, fun _ ↦ hg_sm.1⟩,
    hasMINLPSlater_iff.2 fun y hy ↦ hasSlaterCondition_iff.2 ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ ↦ by
      rcases hintY y (mem_feasibleYSet_iff.1 hy).1 with rfl | rfl <;>
        simp [g, ex31Vec_apply] <;> norm_num⟩,
    ((Set.finite_singleton 0).insert (ex31Vec 1)).subset fun y hy ↦ by
      rcases hintY y hy with rfl | rfl <;> simp,
    fun yJ hyJ ↦ by
      obtain rfl : yJ = 0 := by simpa using hyJ
      exact ⟨mem_feasibleYSet_iff.2 ⟨h0_int, ⟨0, hx_feas 0 h0_int⟩⟩,
        isNLPOptimal_iff.2 ⟨hx_feas 0 h0_int, fun x _ ↦ by simp [xT, f]⟩⟩,
    fun yJ hyJ ↦ by
      obtain rfl : yJ = 0 := by simpa using hyJ
      simp [xT, hrho0]; norm_num,
    Set.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ hq_not (heq ▸ hq_in)⟩⟩

/-- Strict polyhedral difference over integer points `X × (Y ∩ ℤ^p)` when `0 < smoothRhoParam < 1`:
`classicOAMPSet` is strictly contained in `smoothNewMPSet` (the exact mechanism allowing
Algorithm 2 in Example 3.1 Iteration 1 to explore a different integer relaxation point than
classical OA). -/
theorem exists_strict_loosening_smoothNewMPSet_of_rho_lt_one :
    ∃ (f : JointSpace 1 1 → ℝ) (g : Fin 1 → JointSpace 1 1 → ℝ)
      (X Y : Set (EuclideanSpace ℝ (Fin 1)))
      (xT xS : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Tk Sk : Finset (EuclideanSpace ℝ (Fin 1))),
      IsSmoothMINLPStanding f g X Y ∧ HasMINLPSlater g X Y ∧ (intSubset Y).Finite ∧
      (∀ yJ ∈ Tk, yJ ∈ feasibleYSet g X Y ∧ IsNLPOptimal f g X yJ (xT yJ)) ∧
      (∀ yJ ∈ Tk, 0 < smoothRhoParam g X Y (xT yJ) yJ ∧
        smoothRhoParam g X Y (xT yJ) yJ < 1) ∧
      classicOAMPSet f g X Y Tk Sk xT xS ⊂ smoothNewMPSet f g X Y Tk Sk xT xS := by
  let f : JointSpace 1 1 → ℝ := fun z ↦ 0 * z.fst 0 + (-1) * z.snd 0 + 0
  let g : Fin 1 → JointSpace 1 1 → ℝ := fun _ z ↦ 1 * z.fst 0 + 1 * z.snd 0 + (-3 / 2)
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Icc (0 : ℝ) 2}
  have hf_sm := aff1_smooth 0 (-1) 0; have hg_sm := aff1_smooth 1 1 (-3 / 2)
  have hX_pb := icc1_poly_bd' 0 1; have hY_pb := icc1_poly_bd' 0 2
  have hintY : ∀ y ∈ intSubset Y, y = 0 ∨ y = ex31Vec 1 ∨ y = ex31Vec 2 := fun y hy ↦ by
    obtain ⟨k, hk⟩ := (isIntegralVec_iff.1 (mem_intSubset_iff.1 hy).2) 0
    have hy02 : (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2 := (mem_intSubset_iff.1 hy).1
    have : (0 : ℤ) ≤ k ∧ k ≤ 2 := ⟨by exact_mod_cast hk ▸ hy02.1,
      by exact_mod_cast hk ▸ hy02.2⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · left; apply PiLp.ext; intro i; fin_cases i; simpa using hk
    · right; left; apply PiLp.ext; intro i; fin_cases i; simpa [ex31Vec_apply] using hk
    · right; right; apply PiLp.ext; intro i; fin_cases i; simpa [ex31Vec_apply] using hk
  have h0_int : (0 : EuclideanSpace ℝ (Fin 1)) ∈ intSubset Y :=
    mem_intSubset_iff.2 ⟨⟨le_rfl, by norm_num⟩, isIntegralVec_iff.2 fun _ ↦ ⟨0, by simp⟩⟩
  have h2_int : ex31Vec 2 ∈ intSubset Y :=
    mem_intSubset_iff.2 ⟨⟨by simp, by norm_num⟩, isIntegralVec_iff.2 fun _ ↦ ⟨2, by simp⟩⟩
  have hgrad_g : ∀ z : JointSpace 1 1,
      gradient (g 0) z = WithLp.toLp 2 (ex31Vec 1, ex31Vec 1) := hg_sm.2.2
  have hpi0 : smoothPiParam g X Y 0 0 = 3 := by
    rw [smoothPiParam_def, piParam_def]
    have hmem : (3 : ℝ) ∈ piSet g X Y 0 0
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (0, 0))).fst)
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (0, 0))).snd) := by
      rw [mem_piSet_iff]
      refine ⟨0, mem_inactiveIndices_iff.2 (by simp [g]),
        ex31Vec 1, ⟨by simp, by simp⟩, ex31Vec 2, h2_int, ?_⟩
      rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, hgrad_g]
      simp [ex31Vec_apply]; norm_num
    refine le_antisymm (csSup_le ⟨3, hmem⟩ fun v hv ↦ ?_) (le_csSup ⟨3, fun v hv ↦ ?_⟩ hmem)
    · rcases mem_piSet_iff.1 hv with ⟨_, _, x, hxX, y, hyY, rfl⟩
      rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, hgrad_g]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        WithLp.toLp_fst, WithLp.toLp_snd, sub_zero, ex31Vec_apply, RCLike.inner_apply, conj_trivial]
      have hx1 : x 0 ≤ 1 := hxX.2
      have hy2 : y 0 ≤ 2 := (mem_intSubset_iff.1 hyY).1.2
      linarith
    · rcases mem_piSet_iff.1 hv with ⟨_, _, x, hxX, y, hyY, rfl⟩
      rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, hgrad_g]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        WithLp.toLp_fst, WithLp.toLp_snd, sub_zero, ex31Vec_apply, RCLike.inner_apply, conj_trivial]
      have hx1 : x 0 ≤ 1 := hxX.2
      have hy2 : y 0 ≤ 2 := (mem_intSubset_iff.1 hyY).1.2
      linarith
  have hrho0 : smoothRhoParam g X Y 0 0 = 1 / 2 := by
    rw [smoothRhoParam_def, rhoParam_def]; dsimp only
    have hpi' : piParam g X Y 0 0 (fun i ↦ (gradient (g i) (WithLp.toLp 2 (0, 0))).fst)
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (0, 0))).snd) = 3 := by
      simpa [smoothPiParam_def] using hpi0
    rw [hpi']
    have hJ : (inactiveIndices g 0 0).Nonempty :=
      ⟨0, mem_inactiveIndices_iff.2 (by simp [g])⟩
    split_ifs with hcond
    · have : (inactiveIndices g 0 0).sup' hcond.1 (fun i ↦ g i (WithLp.toLp 2 (0, 0))) =
          -3 / 2 := by simp [g]
      rw [this]; norm_num
    · exact absurd ⟨hJ, by norm_num⟩ hcond
  let xT : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let xS : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 1)) ∈ nlpFeasibleSet g X 0 :=
    mem_nlpFeasibleSet_iff.2 ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp [g]; norm_num⟩
  have hYfin : (intSubset Y).Finite :=
    (((Set.finite_singleton 0).insert (ex31Vec 1)).insert (ex31Vec 2)).subset fun y hy ↦ by
      rcases hintY y hy with rfl | rfl | rfl <;> simp
  have hsub : classicOAMPSet f g X Y {0} ∅ xT xS ⊆ smoothNewMPSet f g X Y {0} ∅ xT xS :=
    classicOAMPSet_subset_smoothNewMPSet hX_pb.2 hYfin fun yJ hyJ ↦ by
      obtain rfl : yJ = 0 := by simpa using hyJ
      exact h0_feas
  have hq_in : (WithLp.toLp 2 (0, ex31Vec 2), (-1 : ℝ)) ∈
      smoothNewMPSet f g X Y {0} ∅ xT xS := by
    rw [mem_smoothNewMPSet_iff]
    refine ⟨⟨le_rfl, zero_le_one⟩, h2_int, lt_ubdVal_iff.2 fun yJ hyJ ↦ by
        obtain rfl : yJ = 0 := by simpa using hyJ
        simp [xT, f],
      fun yJ hyJ ↦ by
        obtain rfl : yJ = 0 := by simpa using hyJ
        rw [show xT 0 = 0 from rfl, toLp_zero_pair, sub_zero, hf_sm.2.2,
          WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
        simp [f, ex31Vec_apply],
      fun yJ hyJ i ↦ by
        obtain rfl : yJ = 0 := by simpa using hyJ
        fin_cases i; rw [show xT 0 = 0 from rfl, hrho0, toLp_zero_pair, sub_zero, hgrad_g,
          WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
        simp [g, ex31Vec_apply]; norm_num,
      fun _ hyL ↦ False.elim (by simp at hyL)⟩
  have hq_not : (WithLp.toLp 2 (0, ex31Vec 2), (-1 : ℝ)) ∉
      classicOAMPSet f g X Y {0} ∅ xT xS := by
    intro hmem
    have hc := (mem_classicOAMPSet_iff.1 hmem).2.2.2.2.1 0 (Finset.mem_singleton_self 0) 0
    rw [show xT 0 = 0 from rfl, toLp_zero_pair, sub_zero, hgrad_g,
      WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply] at hc
    simp [g, ex31Vec_apply] at hc; norm_num at hc
  refine ⟨f, g, X, Y, xT, xS, {0}, ∅,
    isSmoothMINLPStanding_iff.2 ⟨isMINLPStanding_iff.2 ⟨hf_sm.2.1, hf_sm.1.continuous,
        fun _ ↦ hg_sm.2.1, fun _ ↦ hg_sm.1.continuous, hX_pb.1, ⟨0, ⟨le_rfl, zero_le_one⟩⟩,
        hX_pb.2, hY_pb.1⟩,
      hf_sm.1, fun _ ↦ hg_sm.1⟩,
    hasMINLPSlater_iff.2 fun y hy ↦ by
      have hfeas_y : y = 0 ∨ y = ex31Vec 1 := by
        rcases hintY y (mem_feasibleYSet_iff.1 hy).1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso; obtain ⟨x, hx⟩ := (mem_feasibleYSet_iff.1 hy).2
          have h0 := (mem_nlpFeasibleSet_iff.1 hx).2 0; simp [g, ex31Vec_apply] at h0
          linarith [(mem_nlpFeasibleSet_iff.1 hx).1.1]
      exact hasSlaterCondition_iff.2 ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ ↦ by
        rcases hfeas_y with rfl | rfl <;> simp [g, ex31Vec_apply] <;> norm_num⟩,
    hYfin,
    fun yJ hyJ ↦ by
      obtain rfl : yJ = 0 := by simpa using hyJ
      exact ⟨mem_feasibleYSet_iff.2 ⟨h0_int, ⟨0, h0_feas⟩⟩,
        isNLPOptimal_iff.2 ⟨h0_feas, fun x _ ↦ by simp [xT, f]⟩⟩,
    fun yJ hyJ ↦ by
      obtain rfl : yJ = 0 := by simpa using hyJ
      exact ⟨by simp [xT, hrho0], by simp [xT, hrho0]; norm_num⟩,
    Set.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ hq_not (heq ▸ hq_in)⟩⟩

/-- **Erratum witness (`\eqref{3.33-251030}`, line 1030)**: the misstated guard `Π_k ≥ 0` in
`\eqref{3.33-251030}` permits `Π_k = 0` with `J(x_k).Nonempty` and a strictly positive numerator
`-max_{i ∈ J(x_k)} g_i(x_k, y_k) > 0`, making the ratio in `\eqref{3.33-251030}` undefined
(`¬ ∃ r, r * Π_k = -max g_i`). Changing `Π_k ≥ 0` to `Π_k > 0` matches `\eqref{3.24-251030}`. -/
theorem erratum_smooth_pi_zero_div_counterexample :
    ∃ (f : JointSpace 1 1 → ℝ) (g : Fin 1 → JointSpace 1 1 → ℝ)
      (X Y : Set (EuclideanSpace ℝ (Fin 1)))
      (x₀ : EuclideanSpace ℝ (Fin 1)) (y₀ : EuclideanSpace ℝ (Fin 1)),
      IsSmoothMINLPStanding f g X Y ∧ HasMINLPSlater g X Y ∧ (intSubset Y).Finite ∧
      y₀ ∈ feasibleYSet g X Y ∧ IsNLPOptimal f g X y₀ x₀ ∧
      ∃ hJ : (inactiveIndices g x₀ y₀).Nonempty,
        smoothPiParam g X Y x₀ y₀ = 0 ∧
        0 < -((inactiveIndices g x₀ y₀).sup' hJ fun i ↦ g i (WithLp.toLp 2 (x₀, y₀))) ∧
        (¬ ∃ r : ℝ, r * smoothPiParam g X Y x₀ y₀ =
          -((inactiveIndices g x₀ y₀).sup' hJ fun i ↦ g i (WithLp.toLp 2 (x₀, y₀)))) := by
  let f : JointSpace 1 1 → ℝ := fun z ↦ (-1) * z.fst 0 + 0 * z.snd 0 + 0
  let g : Fin 1 → JointSpace 1 1 → ℝ := fun _ z ↦ 1 * z.fst 0 + 0 * z.snd 0 + (-1)
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 0}
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Icc (0 : ℝ) 0}
  have hf_sm := aff1_smooth (-1) 0 0; have hg_sm := aff1_smooth 1 0 (-1)
  have hX_pb := icc1_poly_bd' (-1) 0; have hY_pb := icc1_poly_bd' 0 0
  have hY0 : ∀ y ∈ intSubset Y, y = 0 := fun y hy ↦ PiLp.ext fun i ↦ by
    fin_cases i; simp; linarith [(mem_intSubset_iff.1 hy).1.1, (mem_intSubset_iff.1 hy).1.2]
  have h0_int : (0 : EuclideanSpace ℝ (Fin 1)) ∈ intSubset Y :=
    mem_intSubset_iff.2 ⟨⟨le_rfl, le_rfl⟩, isIntegralVec_iff.2 fun _ ↦ ⟨0, by simp⟩⟩
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 1)) ∈ nlpFeasibleSet g X 0 :=
    mem_nlpFeasibleSet_iff.2 ⟨⟨by norm_num, le_rfl⟩, fun _ ↦ by simp [g]⟩
  have hgrad_g : ∀ z : JointSpace 1 1,
      gradient (g 0) z = WithLp.toLp 2 (ex31Vec 1, 0) := fun z ↦
    (hg_sm.2.2 z).trans (by rw [ex31Vec_zero])
  have hJ : (inactiveIndices g 0 0).Nonempty := ⟨0, mem_inactiveIndices_iff.2 (by simp [g])⟩
  have hpi : smoothPiParam g X Y 0 0 = 0 := by
    rw [smoothPiParam_def, piParam_def]
    have hmem : (0 : ℝ) ∈ piSet g X Y 0 0
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (0, 0))).fst)
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (0, 0))).snd) :=
      mem_piSet_iff.2 ⟨0, mem_inactiveIndices_iff.2 (by simp [g]), 0, ⟨by norm_num, le_rfl⟩,
        0, h0_int, by simp⟩
    refine le_antisymm (csSup_le ⟨0, hmem⟩ fun v hv ↦ ?_) (le_csSup ⟨0, fun v hv ↦ ?_⟩ hmem)
    · rcases mem_piSet_iff.1 hv with ⟨_, _, x, hxX, y, hyY, rfl⟩
      rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, hgrad_g]
      have hx0 : x 0 ≤ 0 := hxX.2
      simp [ex31Vec_apply]; linarith
    · rcases mem_piSet_iff.1 hv with ⟨_, _, x, hxX, y, hyY, rfl⟩
      rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, hgrad_g]
      have hx0 : x 0 ≤ 0 := hxX.2
      simp [ex31Vec_apply]; linarith
  have hnum : -((inactiveIndices g 0 0).sup' hJ fun i ↦ g i (WithLp.toLp 2 (0, 0))) = 1 := by
    simp [g]
  refine ⟨f, g, X, Y, 0, 0,
    isSmoothMINLPStanding_iff.2 ⟨isMINLPStanding_iff.2 ⟨hf_sm.2.1, hf_sm.1.continuous,
        fun _ ↦ hg_sm.2.1, fun _ ↦ hg_sm.1.continuous, hX_pb.1, ⟨0, ⟨by norm_num, le_rfl⟩⟩,
        hX_pb.2, hY_pb.1⟩,
      hf_sm.1, fun _ ↦ hg_sm.1⟩,
    hasMINLPSlater_iff.2 fun y hy ↦ by
      rw [hY0 y (mem_feasibleYSet_iff.1 hy).1]
      exact hasSlaterCondition_iff.2 ⟨0, ⟨by norm_num, le_rfl⟩, fun _ ↦ by simp [g]⟩,
    (Set.finite_singleton 0).subset fun y hy ↦ hY0 y hy,
    mem_feasibleYSet_iff.2 ⟨h0_int, ⟨0, h0_feas⟩⟩,
    isNLPOptimal_iff.2 ⟨h0_feas, fun x hx ↦ by
      simp only [f, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.zero_apply, mul_zero,
        add_zero, neg_mul, one_mul, neg_le_neg_iff]
      exact (mem_nlpFeasibleSet_iff.1 hx).1.2⟩,
    hJ, hpi, by linarith, fun ⟨r, hr⟩ ↦ by rw [hpi, mul_zero, hnum] at hr; norm_num at hr⟩

/-- **Erratum witness (`\eqref{3.23-251030}`, lines 409, 550–552, 605, 806)**: the standing
assumptions of Section 3 (`IsMINLPStanding`, Slater CQ `(A1)`, and even `IsSmoothMINLPStanding`)
permit unbounded polyhedral sets `Y = [0, ∞)` with infinite `Y ∩ ℤ^p`, for which `piSet` fails
to be bounded above (`¬ BddAbove`) so the maximum defining `Π_j` in `\eqref{3.23-251030}` does
not exist. -/
theorem erratum_unbounded_piSet_of_infinite_intSubset :
    ∃ (f : JointSpace 1 1 → ℝ) (g : Fin 1 → JointSpace 1 1 → ℝ)
      (X Y : Set (EuclideanSpace ℝ (Fin 1)))
      (x₀ y₀ : EuclideanSpace ℝ (Fin 1)),
      IsSmoothMINLPStanding f g X Y ∧ HasMINLPSlater g X Y ∧
      ¬ (intSubset Y).Finite ∧
      y₀ ∈ feasibleYSet g X Y ∧ IsNLPOptimal f g X y₀ x₀ ∧
      (inactiveIndices g x₀ y₀).Nonempty ∧
      ¬ BddAbove (piSet g X Y x₀ y₀
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (x₀, y₀))).fst)
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (x₀, y₀))).snd)) := by
  let f : JointSpace 1 1 → ℝ := fun z ↦ 1 * z.fst 0 + 0 * z.snd 0 + 0
  let g : Fin 1 → JointSpace 1 1 → ℝ := fun _ z ↦ 0 * z.fst 0 + 1 * z.snd 0 + (-1 / 2)
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := {y | (0 : ℝ) ≤ y 0}
  have hf_sm := aff1_smooth 1 0 0
  have hg_sm := aff1_smooth 0 1 (-1 / 2)
  have hX_pb := icc1_poly_bd' 0 1
  have hY_poly : IsConvexPolyhedron Y := by
    let φ : Fin 1 → (EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ) := ![aff1d (-1) 0]
    rw [show Y = {y | ∀ i : Fin 1, φ i y ≤ 0} from Set.ext fun y ↦ by
      refine ⟨fun hy i ↦ ?_, fun h ↦ ?_⟩
      · fin_cases i
        change -1 * y 0 + 0 ≤ 0
        rw [Set.mem_ofPred_eq] at hy
        linarith
      · have h0 := h 0
        change -1 * y 0 + 0 ≤ 0 at h0
        change (0 : ℝ) ≤ y 0
        linarith]
    exact isConvexPolyhedron_setOf_forall φ
  have hk_mem : ∀ k : ℕ, ex31Vec (k : ℝ) ∈ intSubset Y := fun k ↦
    mem_intSubset_iff.2 ⟨by simp [Y, ex31Vec_apply],
      isIntegralVec_iff.2 fun _ ↦ ⟨(k : ℤ), by simp [ex31Vec_apply]⟩⟩
  have hY_inf : ¬ (intSubset Y).Finite := by
    have hinj : Function.Injective (fun k : ℕ ↦ ex31Vec (k : ℝ)) :=
      fun _ _ hab ↦ Nat.cast_injective (ex31Vec_inj.1 hab)
    exact (Set.infinite_univ.image hinj.injOn).mono (Set.image_subset_iff.2 fun k _ ↦ hk_mem k)
  have h0_int : (0 : EuclideanSpace ℝ (Fin 1)) ∈ intSubset Y := by
    simpa [ex31Vec_zero] using hk_mem 0
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 1)) ∈ nlpFeasibleSet g X 0 :=
    mem_nlpFeasibleSet_iff.2 ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp [g]; norm_num⟩
  have hT_eq : ∀ y ∈ feasibleYSet g X Y, y = 0 := fun y hy ↦ by
    obtain ⟨hy_int, x, hx⟩ := mem_feasibleYSet_iff.1 hy
    obtain ⟨k, hk⟩ := (isIntegralVec_iff.1 (mem_intSubset_iff.1 hy_int).2) 0
    have hy0 : (0 : ℝ) ≤ y 0 := (mem_intSubset_iff.1 hy_int).1
    have hg0 : y 0 - 1 / 2 ≤ 0 := by
      have h := (mem_nlpFeasibleSet_iff.1 hx).2 0
      simp [g] at h; linarith
    have hk0 : k = 0 := by
      have : (0 : ℤ) ≤ k := by exact_mod_cast hk ▸ hy0
      have : (k : ℝ) ≤ 1 / 2 := by linarith
      have hk_le : k ≤ 0 := by
        by_contra hpos
        have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        linarith
      omega
    exact PiLp.ext fun i ↦ by fin_cases i; simpa [hk0] using hk
  have hgrad_g : ∀ z : JointSpace 1 1, gradient (g 0) z = WithLp.toLp 2 (0, ex31Vec 1) :=
    fun z ↦ (hg_sm.2.2 z).trans (by rw [ex31Vec_zero])
  refine ⟨f, g, X, Y, 0, 0,
    isSmoothMINLPStanding_iff.2 ⟨isMINLPStanding_iff.2 ⟨hf_sm.2.1, hf_sm.1.continuous,
        fun _ ↦ hg_sm.2.1, fun _ ↦ hg_sm.1.continuous, hX_pb.1, ⟨0, ⟨le_rfl, zero_le_one⟩⟩,
        hX_pb.2, hY_poly⟩,
      hf_sm.1, fun _ ↦ hg_sm.1⟩,
    hasMINLPSlater_iff.2 fun y hy ↦ by
      rw [hT_eq y hy]
      exact hasSlaterCondition_iff.2 ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp [g]; norm_num⟩,
    hY_inf,
    mem_feasibleYSet_iff.2 ⟨h0_int, ⟨0, h0_feas⟩⟩,
    isNLPOptimal_iff.2 ⟨h0_feas, fun x hx ↦ by
      simp only [f, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.zero_apply, mul_zero,
        add_zero, one_mul]
      exact (mem_nlpFeasibleSet_iff.1 hx).1.1⟩,
    ⟨0, mem_inactiveIndices_iff.2 (by simp [g])⟩, fun ⟨B, hB⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have hmem : (k : ℝ) ∈ piSet g X Y 0 0
      (fun i ↦ (gradient (g i) (WithLp.toLp 2 (0, 0))).fst)
      (fun i ↦ (gradient (g i) (WithLp.toLp 2 (0, 0))).snd) := by
    rw [mem_piSet_iff]
    refine ⟨0, mem_inactiveIndices_iff.2 (by simp [g]), 0, ⟨le_rfl, zero_le_one⟩,
      ex31Vec (k : ℝ), hk_mem k, ?_⟩
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, hgrad_g]
    simp [ex31Vec_apply]
  linarith [hB hmem]

/-! ### 3. Connecting Example 3.1 to the Smooth Section 3.4 Framework -/

private lemma continuous_ex31Vec : Continuous ex31Vec := by
  rw [show ex31Vec = fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t) from funext ex31Vec_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

/-- Example 3.1 satisfies the smooth standing assumptions `IsSmoothMINLPStanding`. -/
theorem ex31_isSmoothMINLPStanding : IsSmoothMINLPStanding ex31f ex31g ex31X ex31Y := by
  refine isSmoothMINLPStanding_iff.2 ⟨ex31_isMINLPStanding, ?_, fun i ↦ ?_⟩
  · exact contDiff_one_iff_fderiv.2 ⟨fun z ↦ (ex31f_hasGradientAt z).hasFDerivAt.differentiableAt,
      by
        have heq : fderiv ℝ ex31f = fun z ↦ InnerProductSpace.toDual ℝ (JointSpace 1 1)
            (ex31GradF z) := funext fun z ↦ (ex31f_hasGradientAt z).hasFDerivAt.fderiv
        rw [heq]
        refine (InnerProductSpace.toDual ℝ (JointSpace 1 1)).continuous.comp ?_
        have hcontF : Continuous ex31GradF := by
          have he : ex31GradF = fun z : JointSpace 1 1 ↦
              WithLp.toLp 2 (ex31Vec (z.fst 0 / 5), ex31Vec (-(2 / 9) + z.snd 0 / 500)) :=
            funext ex31GradF_def
          rw [he]
          exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
            ((continuous_ex31Vec.comp (((PiLp.continuous_apply 2 _ 0).comp
              (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst).div_const 5)).prodMk
             (continuous_ex31Vec.comp (continuous_const.add (((PiLp.continuous_apply 2 _ 0).comp
              (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.snd).div_const 500))))
        exact hcontF⟩
  · refine contDiff_one_iff_fderiv.2
      ⟨fun z ↦ (ex31g_hasGradientAt i z).hasFDerivAt.differentiableAt, by
        have heq : fderiv ℝ (ex31g i) = fun z ↦ InnerProductSpace.toDual ℝ (JointSpace 1 1)
            (ex31GradG i z) := funext fun z ↦ (ex31g_hasGradientAt i z).hasFDerivAt.fderiv
        rw [heq]
        refine (InnerProductSpace.toDual ℝ (JointSpace 1 1)).continuous.comp ?_
        have hxf : Continuous (fun z : JointSpace 1 1 ↦ z.fst 0) :=
          (PiLp.continuous_apply 2 _ 0).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst
        have hyf : Continuous (fun z : JointSpace 1 1 ↦ z.snd 0) :=
          (PiLp.continuous_apply 2 _ 0).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.snd
        fin_cases i <;> dsimp only
        · change Continuous (ex31GradG 0)
          have he : ex31GradG 0 = fun z : JointSpace 1 1 ↦
              WithLp.toLp 2 (ex31Vec (z.fst 0 / 10), ex31Vec 1) := funext ex31GradG_zero
          rw [he]
          exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
            ((continuous_ex31Vec.comp (hxf.div_const 10)).prodMk continuous_const)
        · change Continuous (ex31GradG 1)
          have he : ex31GradG 1 = fun z : JointSpace 1 1 ↦
              WithLp.toLp 2 (ex31Vec ((z.fst 0 - 1) / 20), ex31Vec (-1)) := funext ex31GradG_one
          rw [he]
          exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
            ((continuous_ex31Vec.comp ((hxf.sub continuous_const).div_const 20)).prodMk
              continuous_const)
        · change Continuous (ex31GradG 2)
          have he : ex31GradG 2 = fun z : JointSpace 1 1 ↦ WithLp.toLp 2
              (ex31Vec (-5 / Real.sqrt (max 0 (z.fst 0) + 1 / 10)),
               ex31Vec ((33 / 80) * Real.sqrt (max 0 (z.snd 0)))) := by
            funext z
            apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
            refine Prod.ext (PiLp.ext fun j ↦ ?_) (PiLp.ext fun j ↦ ?_) <;>
              fin_cases j <;> simp only [WithLp.prodContinuousLinearEquiv_apply, ex31GradG_two,
                ex31Vec_apply]
            · split_ifs with h
              · rw [max_eq_right h]
              · rw [max_eq_left (not_le.1 h).le, zero_add]
            · split_ifs with h
              · rw [max_eq_right h]
              · rw [max_eq_left (not_le.1 h).le, Real.sqrt_zero, mul_zero]
          rw [he]
          have hsqx : Continuous (fun t : ℝ ↦ -5 / Real.sqrt (max 0 t + 1 / 10)) :=
            continuous_const.div (((continuous_const.max continuous_id).add continuous_const).sqrt)
              fun t ↦ (Real.sqrt_pos.2 (by linarith [le_max_left (0 : ℝ) t])).ne'
          have hsqy : Continuous (fun t : ℝ ↦ (33 / 80) * Real.sqrt (max 0 t)) :=
            continuous_const.mul (continuous_const.max continuous_id).sqrt
          exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
            ((continuous_ex31Vec.comp (hsqx.comp hxf)).prodMk
              (continuous_ex31Vec.comp (hsqy.comp hyf))) ⟩

/-- Exact smooth KKT satisfaction at Iteration 2 `(x₂, 17)` of Example 3.1. -/
theorem ex31_iter2_isSmoothFeasibleKKT :
    let lam : Fin 3 → ℝ := ![0, 0, ex31Iter2X * Real.sqrt (ex31Iter2X + 1 / 10) / 25]
    IsSmoothFeasibleKKT ex31f ex31g ex31X (ex31Vec ex31Iter2X) (ex31Vec 17) lam := by
  intro lam
  have hstand := isMINLPStanding_iff.1 ex31_isMINLPStanding
  rw [isSmoothFeasibleKKT_iff_isFeasibleKKT hstand.1 hstand.2.2.1
    (ex31_isSmoothMINLPStanding.differentiable_f _)
    (fun i ↦ ex31_isSmoothMINLPStanding.differentiable_g i _)]
  have hgf : gradient ex31f ex31Iter2Z = ex31GradF ex31Iter2Z :=
    (ex31f_hasGradientAt ex31Iter2Z).gradient
  have hgg : ∀ i : Fin 3, gradient (ex31g i) ex31Iter2Z = ex31GradG i ex31Iter2Z := fun i ↦
    (ex31g_hasGradientAt i ex31Iter2Z).gradient
  rw [← ex31Iter2Z_def]
  dsimp only [lam]
  simpa [hgf, hgg] using ex31_iter2_isFeasibleKKT

/-- Exact value of `smoothPiParam` at Iteration 2 `(x₂, 17)` of Example 3.1. -/
theorem ex31_iter2_smoothPiParam_eq :
    smoothPiParam ex31g ex31X ex31Y (ex31Vec ex31Iter2X) (ex31Vec 17) =
      9801038268271 / 512000000000 := by
  have hgg : ∀ i : Fin 3, gradient (ex31g i) ex31Iter2Z = ex31GradG i ex31Iter2Z := fun i ↦
    (ex31g_hasGradientAt i ex31Iter2Z).gradient
  rw [smoothPiParam_def]
  have hpt : (fun i : Fin 3 ↦
      (gradient (ex31g i) (WithLp.toLp 2 (ex31Vec ex31Iter2X, ex31Vec 17))).fst) =
        fun i ↦ (ex31GradG i ex31Iter2Z).fst := by
    funext i; rw [← ex31Iter2Z_def, hgg]
  have hps : (fun i : Fin 3 ↦
      (gradient (ex31g i) (WithLp.toLp 2 (ex31Vec ex31Iter2X, ex31Vec 17))).snd) =
        fun i ↦ (ex31GradG i ex31Iter2Z).snd := by
    funext i; rw [← ex31Iter2Z_def, hgg]
  rw [hpt, hps]
  exact ex31_iter2_piParam_eq

/-- Exact value of `smoothRhoParam` at Iteration 2 `(x₂, 17)` of Example 3.1. -/
theorem ex31_iter2_smoothRhoParam_eq :
    smoothRhoParam ex31g ex31X ex31Y (ex31Vec ex31Iter2X) (ex31Vec 17) =
      1201368988271 / 9801038268271 := by
  have hgg : ∀ i : Fin 3, gradient (ex31g i) ex31Iter2Z = ex31GradG i ex31Iter2Z := fun i ↦
    (ex31g_hasGradientAt i ex31Iter2Z).gradient
  rw [smoothRhoParam_def]
  have hpt : (fun i : Fin 3 ↦
      (gradient (ex31g i) (WithLp.toLp 2 (ex31Vec ex31Iter2X, ex31Vec 17))).fst) =
        fun i ↦ (ex31GradG i ex31Iter2Z).fst := by
    funext i; rw [← ex31Iter2Z_def, hgg]
  have hps : (fun i : Fin 3 ↦
      (gradient (ex31g i) (WithLp.toLp 2 (ex31Vec ex31Iter2X, ex31Vec 17))).snd) =
        fun i ↦ (ex31GradG i ex31Iter2Z).snd := by
    funext i; rw [← ex31Iter2Z_def, hgg]
  rw [hpt, hps]
  exact ex31_iter2_rhoParam_eq

end Papers.arxiv_2602_04122
