module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Salil Parth Tripathi, Bertrand Chapron,
Fabrice Collard, Nicolas Courty, and Ronan Fablet, "Take It or Leave It: Intent-Controlled
Partial Optimal Transport", arXiv:2605.20030 (v1), https://arxiv.org/abs/2605.20030.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2605_20030.AugmentedSupport
public import PaperLib.Optimization.FirstOrder.EntropicMirror

/-!
# Limitations of Augmented Entropic Regularization and Weighted KL-UOT Comparison

This module formalizes Appendix L (`\label{app:entropy-limitations}`, "Why the slack model is not a
standard Sinkhorn problem") of `arXiv:2605.20030v1`, using the augmented marginals and cost matrix
from Appendix C.3, the canonical balanced coupling polytope
`Matrix.transportPolytope`, and the canonical scalar KL divergence
`Optimization.klDivergenceScalar`.
While the linear IC-POT slack formulation is exactly equivalent to balanced Kantorovich optimal
transport on an augmented support with one dummy point per marginal (Proposition 6), this
equivalence breaks down under standard entropic regularization:

1. **Objective and minimizer non-equivalence (Proposition 8)**:
   Entropically regularizing the augmented balanced transport plan `P̄ = toAugmentedPlan P u v`
   adds the extra nonlinear transported-mass penalty `ε * entropicPenalty (∑ i, ∑ j, P i j)` coming
   from the dummy-dummy corner entry `e = ∑ i, ∑ j, P i j`. Moreover, for every `ε > 0`, on a
   unit-mass `1 × 1` instance with zero costs, the unique augmented entropic minimizer extracts a
   slack triplet that does not minimize `icpotEntropicSlackObj`.
2. **Macroscopic dummy-marginal scale mismatch (Proposition 9)**:
   The dummy source and dummy target carry total marginal masses `‖ν‖₁` and `‖μ‖₁`; for uniform
   unit-mass empirical measures on `n` source points and `m` target points, the dummy points carry
   mass `1`, making them `m` and `n` times heavier than individual real points.
3. **Strict positivity, Gibbs kernel scaling form, and high-entropy limit (Proposition 10)**:
   For `ε > 0`, the augmented entropic objective is strictly convex on `Matrix.transportPolytope`
   and admits a unique minimizer `P̄^(ε) = augmentedEntropicOpt ε C c_s c_t μ ν`. When `μ, ν > 0`,
   every entry of `P̄^(ε)` is strictly positive and admits the exponential Gibbs form
   `P̄^(ε)_{ab} = exp ((α_a + β_b - C̄_{ab}) / ε)`. As `ε → +∞`, `P̄^(ε)` converges to the
   independent coupling `P̄^(∞) = M⁻¹ μ̄ ν̄ᵀ` (`augmentedIndepPlan μ ν`), routing macroscopic,
   geometry-independent mass through the dummy row and column.
4. **Weighted KL-UOT comparison**:
   Expressing the marginal KL penalty `τ_i * Optimization.klDivergenceScalar (μ_i - u_i) μ_i` in
   terms of the rejected source mass `u_i` yields `τ_i * ((μ_i - u_i) * log (1 - u_i / μ_i) + u_i)`,
   which is strictly convex in `u_i ∈ [0, μ_i)` and anchored to the local reference mass `μ_i`, in
   contrast to the linear pointwise rejection pricing `c_s(i) * u_i` of IC-POT.

## Main declarations

- **Entropic Penalty and Regularized Objectives** (Appendix L, `\eqref{eq:entropic-slack}`):
  `entropicPenalty`, `hasDerivAt_entropicPenalty`, `continuous_entropicPenalty`,
  `strictConvexOn_entropicPenalty`, `convexOn_entropicPenalty`, `icpotEntropicSlackObj`,
  `augmentedEntropicObj`, `continuous_augmentedEntropicObj`, `strictConvexOn_sum_entropicPenalty`,
  `strictConvexOn_augmentedEntropicObj`.
- **Proposition 8**:
  `sum_entropicPenalty_toAugmentedPlan`, `augmentedEntropicObj_toAugmentedPlan`,
  `augmentedEntropicObj_toAugmentedPlan_eq_iff`, `augmentedEntropicOpt_zero_cost`,
  `augmentedEntropicOpt_zero_unit`,
  `not_isMinOn_icpotEntropicSlackObj_of_augmentedEntropicOpt_unit`.
- **Proposition 9**:
  `augmentedMarginal_dummy_masses`, `augmentedMarginal_dummy_scale_of_uniform`.
- **Proposition 10 and Gibbs Kernel Form**:
  `augmentedTotalMass`, `augmentedIndepPlan`, `augmentedIndepPlan_some_none`,
  `augmentedIndepPlan_none_some`, `augmentedIndepPlan_none_none`,
  `augmentedIndepPlan_some_none_of_sum_eq`, `augmentedIndepPlan_none_some_of_sum_eq`,
  `augmentedIndepPlan_none_none_of_sum_eq`, `mem_transportPolytope_augmentedIndepPlan`,
  `existsUnique_isMinOn_augmentedEntropicObj`, `augmentedEntropicOpt`,
  `mem_transportPolytope_augmentedEntropicOpt`, `isMinOn_augmentedEntropicOpt`,
  `augmentedEntropicObj_eq_mul_relEntropy_sub`, `relEntropy_augmentedEntropicOpt_le`,
  `augmentedEntropicOpt_pos`, `exists_exp_eq_augmentedEntropicOpt`,
  `relEntropy_augmentedIndepPlan_eq`, `sum_entropicPenalty_sub_augmentedIndepPlan_eq_relEntropy`,
  `unique_isMinOn_sum_entropicPenalty_augmentedIndepPlan`, `tendsto_augmentedEntropicOpt_atTop`.
- **Weighted KL-UOT Comparison** (Appendix L):
  `weightedKLUOTObj`, `mul_klDivergenceScalar_sub_eq`, `weightedKLUOTObj_eq_rejected_form`,
  `strictConvexOn_klRejectedPenalty`.

## Source correspondence

- `main.tex` (`arXiv:2605.20030v1`), Appendix L
  (`\label{app:entropy-limitations}`, lines 1265–1450) and Appendix C.3:
  - Lines 1270–1286, `\eqref{eq:entropic-slack}`: `entropicPenalty`, `icpotEntropicSlackObj`,
    `augmentedEntropicObj`.
  - Lines 1288–1327, Proposition 8:
    `sum_entropicPenalty_toAugmentedPlan`, `augmentedEntropicObj_toAugmentedPlan`,
    `augmentedEntropicObj_toAugmentedPlan_eq_iff`,
    `not_isMinOn_icpotEntropicSlackObj_of_augmentedEntropicOpt_unit`.
  - Lines 1333–1354, Proposition 9:
    `augmentedMarginal_dummy_masses`, `augmentedMarginal_dummy_scale_of_uniform`.
  - Lines 1358–1366 (strictly positive Gibbs kernel representation of `P̄^(ε)`):
    `existsUnique_isMinOn_augmentedEntropicObj`, `augmentedEntropicOpt`,
    `augmentedEntropicOpt_pos`, `exists_exp_eq_augmentedEntropicOpt`.
  - Lines 1370–1431, Proposition 10:
    `augmentedTotalMass`, `augmentedIndepPlan`, `mem_transportPolytope_augmentedIndepPlan`,
    `relEntropy_augmentedIndepPlan_eq`, `sum_entropicPenalty_sub_augmentedIndepPlan_eq_relEntropy`,
    `unique_isMinOn_sum_entropicPenalty_augmentedIndepPlan`, `tendsto_augmentedEntropicOpt_atTop`.
  - Lines 1435–1450 (weighted KL-UOT rejected-mass penalty):
    `weightedKLUOTObj`, `mul_klDivergenceScalar_sub_eq`, `weightedKLUOTObj_eq_rejected_form`,
    `strictConvexOn_klRejectedPenalty`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_2605_20030

/-! ### Entropic Penalty `φ(t) = t (log t - 1)` -/

section EntropicPenalty

/-- The scalar entropic penalty `φ(t) = t * (log t - 1)`, satisfying `φ(0) = 0` under Mathlib's
convention `0 * log 0 = 0`. -/
noncomputable def entropicPenalty (t : ℝ) : ℝ :=
  t * (Real.log t - 1)

/-- Definitional unfolding lemma for `entropicPenalty`. -/
theorem entropicPenalty_def (t : ℝ) :
    entropicPenalty t = t * (Real.log t - 1) := by rfl

/-- At `t = 0`, the entropic penalty satisfies `φ(0) = 0`. -/
@[simp, grind =]
theorem entropicPenalty_zero : entropicPenalty 0 = 0 := by
  simp [entropicPenalty_def]

/-- At `t = 1`, the entropic penalty takes value `φ(1) = -1`. -/
@[simp, grind =]
theorem entropicPenalty_one : entropicPenalty 1 = -1 := by
  simp [entropicPenalty_def]

/-- At `t = exp 1`, the entropic penalty vanishes (`φ(e) = 0`). -/
@[simp, grind =]
theorem entropicPenalty_exp_one : entropicPenalty (Real.exp 1) = 0 := by
  simp [entropicPenalty_def]

/-- For `0 < t`, the scalar entropic penalty `φ(t) = t * (log t - 1)` has derivative `log t`. -/
theorem hasDerivAt_entropicPenalty {t : ℝ} (ht : 0 < t) :
    HasDerivAt entropicPenalty (Real.log t) t := by
  have hfun : entropicPenalty = (fun s : ℝ ↦ s * Real.log s) - id := by
    ext s
    simp only [entropicPenalty_def, Pi.sub_apply, id_eq]
    ring
  have hmul : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
  have hderiv : 1 * Real.log t + t * t⁻¹ - 1 = Real.log t := by
    field_simp [ht.ne']
    ring
  rw [hfun, ← hderiv]
  exact hmul.sub (hasDerivAt_id t)

/-- The scalar entropic penalty `φ(t) = t * (log t - 1)` is continuous on `ℝ`. -/
theorem continuous_entropicPenalty : Continuous entropicPenalty := by
  have hfun : entropicPenalty = fun t : ℝ ↦ t * Real.log t - t := by
    ext t
    rw [entropicPenalty_def]
    ring
  rw [hfun]
  exact Real.continuous_mul_log.sub continuous_id

/-- The scalar entropic penalty `φ(t) = t * (log t - 1)` is strictly convex on `[0, +∞)`. -/
theorem strictConvexOn_entropicPenalty : StrictConvexOn ℝ (Set.Ici 0) entropicPenalty := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := Real.strictConvexOn_mul_log.2 hx hy hxy ha hb hab
  simp only [entropicPenalty_def, smul_eq_mul] at h ⊢
  linarith

/-- The scalar entropic penalty `φ(t) = t * (log t - 1)` is convex on `[0, +∞)`. -/
theorem convexOn_entropicPenalty : ConvexOn ℝ (Set.Ici 0) entropicPenalty :=
  strictConvexOn_entropicPenalty.convexOn

end EntropicPenalty

attribute [local fun_prop] continuous_entropicPenalty

/-! ### Entropically Regularized Slack and Augmented Objectives -/

section EntropicObjectives

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The entropically regularized IC-POT slack objective (`\eqref{eq:entropic-slack}`):
`icpotSlackObj C c_s c_t P u v + ε * (∑ i, ∑ j, φ(P i j) + ∑ i, φ(u i) + ∑ j, φ(v j))`. -/
noncomputable def icpotEntropicSlackObj (ε : ℝ) (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) : ℝ :=
  icpotSlackObj C c_s c_t P u v +
    ε * ((∑ i, ∑ j, entropicPenalty (P i j)) +
      (∑ i, entropicPenalty (u i)) +
      (∑ j, entropicPenalty (v j)))

/-- Definitional unfolding lemma for `icpotEntropicSlackObj`. -/
theorem icpotEntropicSlackObj_def (ε : ℝ) (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    icpotEntropicSlackObj ε C c_s c_t P u v =
      icpotSlackObj C c_s c_t P u v +
        ε * ((∑ i, ∑ j, entropicPenalty (P i j)) +
          (∑ i, entropicPenalty (u i)) +
          (∑ j, entropicPenalty (v j))) := by rfl

/-- At `ε = 0`, the entropically regularized slack objective reduces to `icpotSlackObj`. -/
@[simp, grind =]
theorem icpotEntropicSlackObj_zero_eps (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    icpotEntropicSlackObj 0 C c_s c_t P u v = icpotSlackObj C c_s c_t P u v := by
  simp [icpotEntropicSlackObj_def]

/-- The standard entropically regularized balanced optimal transport objective on the augmented
support: `kantorovichObj Cbar Pbar + ε * ∑ a, ∑ b, φ(Pbar a b)`. -/
noncomputable def augmentedEntropicObj (ε : ℝ)
    (Cbar Pbar : Matrix (Option ι) (Option κ) ℝ) : ℝ :=
  kantorovichObj Cbar Pbar + ε * (∑ a, ∑ b, entropicPenalty (Pbar a b))

/-- Definitional unfolding lemma for `augmentedEntropicObj`. -/
theorem augmentedEntropicObj_def (ε : ℝ)
    (Cbar Pbar : Matrix (Option ι) (Option κ) ℝ) :
    augmentedEntropicObj ε Cbar Pbar =
      kantorovichObj Cbar Pbar + ε * (∑ a, ∑ b, entropicPenalty (Pbar a b)) := by rfl

/-- At `ε = 0`, the augmented entropic objective reduces to `kantorovichObj`. -/
@[simp, grind =]
theorem augmentedEntropicObj_zero_eps (Cbar Pbar : Matrix (Option ι) (Option κ) ℝ) :
    augmentedEntropicObj 0 Cbar Pbar = kantorovichObj Cbar Pbar := by
  simp [augmentedEntropicObj_def]

/-- Continuity of the augmented entropic objective `Pbar ↦ augmentedEntropicObj ε Cbar Pbar`. -/
theorem continuous_augmentedEntropicObj (ε : ℝ) (Cbar : Matrix (Option ι) (Option κ) ℝ) :
    Continuous (augmentedEntropicObj ε Cbar) := by
  have hfun : augmentedEntropicObj ε Cbar =
      fun Pbar ↦ kantorovichObj Cbar Pbar + ε * (∑ a, ∑ b, entropicPenalty (Pbar a b)) := by
    ext Pbar
    exact augmentedEntropicObj_def ε Cbar Pbar
  rw [hfun]
  refine (continuous_kantorovichObj Cbar).add ?_
  fun_prop

/-- The total entropic penalty `Pbar ↦ ∑ a, ∑ b, entropicPenalty (Pbar a b)` is strictly convex on
the canonical balanced coupling polytope `Matrix.transportPolytope μbar νbar`. -/
theorem strictConvexOn_sum_entropicPenalty (μbar : Option ι → ℝ) (νbar : Option κ → ℝ) :
    StrictConvexOn ℝ (Matrix.transportPolytope μbar νbar)
      (fun Pbar ↦ ∑ a, ∑ b, entropicPenalty (Pbar a b)) := by
  refine ⟨convex_transportPolytope μbar νbar, fun P hP Q hQ hPQ t s ht hs hts ↦ ?_⟩
  have hP0 : ∀ a b, 0 ≤ P a b := (Matrix.mem_transportPolytope.mp hP).1
  have hQ0 : ∀ a b, 0 ≤ Q a b := (Matrix.mem_transportPolytope.mp hQ).1
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hPQ
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp ha₀
  have hle : ∀ a b,
      entropicPenalty (t * P a b + s * Q a b) ≤
        t * entropicPenalty (P a b) + s * entropicPenalty (Q a b) := fun a b ↦ by
    simpa only [smul_eq_mul] using
      convexOn_entropicPenalty.2 (Set.mem_Ici.mpr (hP0 a b))
        (Set.mem_Ici.mpr (hQ0 a b)) ht.le hs.le hts
  have hlt₀ :
      entropicPenalty (t * P a₀ b₀ + s * Q a₀ b₀) <
        t * entropicPenalty (P a₀ b₀) + s * entropicPenalty (Q a₀ b₀) := by
    simpa only [smul_eq_mul] using
      strictConvexOn_entropicPenalty.2 (Set.mem_Ici.mpr (hP0 a₀ b₀))
        (Set.mem_Ici.mpr (hQ0 a₀ b₀)) hb₀ ht hs hts
  have hsum :
      (∑ a, ∑ b, entropicPenalty (t * P a b + s * Q a b)) <
        ∑ a, ∑ b, (t * entropicPenalty (P a b) + s * entropicPenalty (Q a b)) := by
    refine Finset.sum_lt_sum (fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hle a b)
      ⟨a₀, Finset.mem_univ a₀, ?_⟩
    exact Finset.sum_lt_sum (fun b _ ↦ hle a₀ b) ⟨b₀, Finset.mem_univ b₀, hlt₀⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  exact hsum

/-- For `0 < ε`, the augmented entropic objective `augmentedEntropicObj ε Cbar` is strictly convex
on the augmented balanced coupling polytope
`Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)`. -/
theorem strictConvexOn_augmentedEntropicObj {ε : ℝ} (hε : 0 < ε)
    (Cbar : Matrix (Option ι) (Option κ) ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    StrictConvexOn ℝ
      (Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν))
      (augmentedEntropicObj ε Cbar) := by
  refine ⟨convex_transportPolytope _ _, fun P hP Q hQ hPQ t s ht hs hts ↦ ?_⟩
  have hstrict :=
    (strictConvexOn_sum_entropicPenalty (augmentedSourceMarginal μ ν)
      (augmentedTargetMarginal μ ν)).2 hP hQ hPQ ht hs hts
  have hlin :
      kantorovichObj Cbar (t • P + s • Q) =
        t * kantorovichObj Cbar P + s * kantorovichObj Cbar Q := by
    simp only [kantorovichObj_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp only [augmentedEntropicObj_def, smul_eq_mul] at hstrict ⊢
  rw [hlin]
  nlinarith [mul_lt_mul_of_pos_left hstrict hε]

/-! ### Proposition 8: Objective Gap Between Entropic Slack and Augmented Entropic OT -/

/-- Block decomposition of the entropic penalty of `toAugmentedPlan P u v`: the sum of `φ` over all
entries of `toAugmentedPlan P u v` equals the slack entropic penalty on `(P, u, v)` plus the extra
corner term `entropicPenalty (∑ i, ∑ j, P i j)`. -/
theorem sum_entropicPenalty_toAugmentedPlan (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    (∑ a, ∑ b, entropicPenalty (toAugmentedPlan P u v a b)) =
      (∑ i, ∑ j, entropicPenalty (P i j)) +
        (∑ i, entropicPenalty (u i)) +
        (∑ j, entropicPenalty (v j)) +
        entropicPenalty (∑ i, ∑ j, P i j) := by
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [Fintype.sum_option, toAugmentedPlan_none_none, toAugmentedPlan_none_some,
    toAugmentedPlan_some_none, toAugmentedPlan_some_some, Finset.sum_add_distrib]
  ring

/-- **Proposition 8** (`\label{prop:entropic-not-equivalent}`, Appendix L): Evaluating the augmented
entropic objective on `toAugmentedPlan P u v` yields the entropically regularized slack objective
`icpotEntropicSlackObj ε C c_s c_t P u v` plus the extra nonlinear transported-mass penalty
`ε * entropicPenalty (∑ i, ∑ j, P i j)`. -/
theorem augmentedEntropicObj_toAugmentedPlan (ε : ℝ) (C : Matrix ι κ ℝ) (c_s : ι → ℝ)
    (c_t : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    augmentedEntropicObj ε (augmentedCostMatrix C c_s c_t) (toAugmentedPlan P u v) =
      icpotEntropicSlackObj ε C c_s c_t P u v + ε * entropicPenalty (∑ i, ∑ j, P i j) := by
  rw [augmentedEntropicObj_def, kantorovichObj_augmentedCostMatrix_toAugmentedPlan,
    sum_entropicPenalty_toAugmentedPlan, icpotEntropicSlackObj_def]
  ring

/-- **Proposition 8** (`\label{prop:entropic-not-equivalent}`, non-equivalence criterion,
Appendix L): When `entropicPenalty (∑ i, ∑ j, P i j) ≠ 0`, the augmented entropic objective on
`toAugmentedPlan P u v` coincides with `icpotEntropicSlackObj ε C c_s c_t P u v` if and only if
`ε = 0`. -/
theorem augmentedEntropicObj_toAugmentedPlan_eq_iff {ε : ℝ} (C : Matrix ι κ ℝ) (c_s : ι → ℝ)
    (c_t : κ → ℝ) {P : Matrix ι κ ℝ} (u : ι → ℝ) (v : κ → ℝ)
    (he : entropicPenalty (∑ i, ∑ j, P i j) ≠ 0) :
    augmentedEntropicObj ε (augmentedCostMatrix C c_s c_t) (toAugmentedPlan P u v) =
      icpotEntropicSlackObj ε C c_s c_t P u v ↔ ε = 0 := by
  rw [augmentedEntropicObj_toAugmentedPlan, add_eq_left, mul_eq_zero, or_iff_left he]

/-! ### Proposition 9: Dummy Marginal Scale Mismatch -/

/-- **Proposition 9** (`\label{prop:entropic-dummy-scale}`, general form, Appendix L): Using the
augmented marginals of Appendix C.3, the dummy source point `none` carries mass `∑ j, ν j` and the
dummy target point `none` carries mass `∑ i, μ i`. -/
theorem augmentedMarginal_dummy_masses (μ : ι → ℝ) (ν : κ → ℝ) :
    augmentedSourceMarginal μ ν none = (∑ j, ν j) ∧
      augmentedTargetMarginal μ ν none = ∑ i, μ i :=
  ⟨augmentedSourceMarginal_none μ ν, augmentedTargetMarginal_none μ ν⟩

/-- **Proposition 9** (`\label{prop:entropic-dummy-scale}`, uniform empirical measures,
Appendix L): When `μ` is uniform on `ι` (`μ i = 1 / card ι`) and `ν` is uniform on `κ`
(`ν j = 1 / card κ`), both dummy marginals equal `1`, so the dummy source is `card κ` times heavier
than each real target point and the dummy target is `card ι` times heavier than each real source
point. -/
theorem augmentedMarginal_dummy_scale_of_uniform [Nonempty ι] [Nonempty κ]
    {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, μ i = 1 / (Fintype.card ι : ℝ))
    (hν : ∀ j, ν j = 1 / (Fintype.card κ : ℝ)) :
    augmentedSourceMarginal μ ν none = 1 ∧
      augmentedTargetMarginal μ ν none = 1 ∧
      (∀ j, augmentedSourceMarginal μ ν none = (Fintype.card κ : ℝ) * ν j) ∧
      (∀ i, augmentedTargetMarginal μ ν none = (Fintype.card ι : ℝ) * μ i) := by
  have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_ν : (∑ j, ν j) = 1 := by
    simp only [hν, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hκ
  have hsum_μ : (∑ i, μ i) = 1 := by
    simp only [hμ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hι
  refine ⟨by rw [augmentedSourceMarginal_none, hsum_ν],
    by rw [augmentedTargetMarginal_none, hsum_μ],
    fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [augmentedSourceMarginal_none, hsum_ν, hν j, mul_one_div_cancel hκ]
  · rw [augmentedTargetMarginal_none, hsum_μ, hμ i, mul_one_div_cancel hι]

/-! ### Augmented Total Mass and Independent Coupling `P̄^(∞)` -/

/-- The common total mass `M = (∑ i, μ i) + (∑ j, ν j)` of the augmented marginals `μ̄` and `ν̄`. -/
def augmentedTotalMass (μ : ι → ℝ) (ν : κ → ℝ) : ℝ :=
  (∑ i, μ i) + (∑ j, ν j)

/-- Definitional unfolding lemma for `augmentedTotalMass`. -/
theorem augmentedTotalMass_def (μ : ι → ℝ) (ν : κ → ℝ) :
    augmentedTotalMass μ ν = (∑ i, μ i) + (∑ j, ν j) := by rfl

/-- The total mass of `augmentedSourceMarginal μ ν` equals `augmentedTotalMass μ ν`. -/
theorem sum_augmentedSourceMarginal_eq_augmentedTotalMass (μ : ι → ℝ) (ν : κ → ℝ) :
    (∑ a : Option ι, augmentedSourceMarginal μ ν a) = augmentedTotalMass μ ν := by
  rw [sum_augmentedSourceMarginal, augmentedTotalMass_def]

/-- The total mass of `augmentedTargetMarginal μ ν` equals `augmentedTotalMass μ ν`. -/
theorem sum_augmentedTargetMarginal_eq_augmentedTotalMass (μ : ι → ℝ) (ν : κ → ℝ) :
    (∑ b : Option κ, augmentedTargetMarginal μ ν b) = augmentedTotalMass μ ν := by
  rw [sum_augmentedTargetMarginal, augmentedTotalMass_def, add_comm]

/-- For nonnegative marginals `μ` and `ν`, `augmentedTotalMass μ ν` is nonnegative. -/
theorem augmentedTotalMass_nonneg {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    0 ≤ augmentedTotalMass μ ν := by
  rw [augmentedTotalMass_def]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ hμ i) (Finset.sum_nonneg fun j _ ↦ hν j)

omit [Fintype ι] in
/-- For nonnegative marginals `μ` and `ν`, `augmentedSourceMarginal μ ν` is pointwise
nonnegative. -/
theorem augmentedSourceMarginal_nonneg {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (a : Option ι) :
    0 ≤ augmentedSourceMarginal μ ν a := by
  cases a with
  | none =>
    rw [augmentedSourceMarginal_none]
    exact Finset.sum_nonneg fun j _ ↦ hν j
  | some i =>
    rw [augmentedSourceMarginal_some]
    exact hμ i

omit [Fintype κ] in
/-- For nonnegative marginals `μ` and `ν`, `augmentedTargetMarginal μ ν` is pointwise
nonnegative. -/
theorem augmentedTargetMarginal_nonneg {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (b : Option κ) :
    0 ≤ augmentedTargetMarginal μ ν b := by
  cases b with
  | none =>
    rw [augmentedTargetMarginal_none]
    exact Finset.sum_nonneg fun i _ ↦ hμ i
  | some j =>
    rw [augmentedTargetMarginal_some]
    exact hν j

omit [Fintype ι] in
/-- For strictly positive marginals `μ` and `ν` on nonempty finite types, every entry of
`augmentedSourceMarginal μ ν` is strictly positive. -/
theorem augmentedSourceMarginal_pos [Nonempty κ] {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) (a : Option ι) :
    0 < augmentedSourceMarginal μ ν a := by
  cases a with
  | none =>
    rw [augmentedSourceMarginal_none]
    exact Finset.sum_pos (fun j _ ↦ hν j) Finset.univ_nonempty
  | some i =>
    rw [augmentedSourceMarginal_some]
    exact hμ i

omit [Fintype κ] in
/-- For strictly positive marginals `μ` and `ν` on nonempty finite types, every entry of
`augmentedTargetMarginal μ ν` is strictly positive. -/
theorem augmentedTargetMarginal_pos [Nonempty ι] {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) (b : Option κ) :
    0 < augmentedTargetMarginal μ ν b := by
  cases b with
  | none =>
    rw [augmentedTargetMarginal_none]
    exact Finset.sum_pos (fun i _ ↦ hμ i) Finset.univ_nonempty
  | some j =>
    rw [augmentedTargetMarginal_some]
    exact hν j

/-- The high-entropy limit independent coupling `P̄^(∞) = M⁻¹ μ̄ ν̄ᵀ` on the augmented support
(Proposition 10, Appendix L). -/
noncomputable def augmentedIndepPlan (μ : ι → ℝ) (ν : κ → ℝ) :
    Matrix (Option ι) (Option κ) ℝ :=
  Matrix.of fun a b ↦
    (augmentedTotalMass μ ν)⁻¹ * augmentedSourceMarginal μ ν a * augmentedTargetMarginal μ ν b

/-- Definitional unfolding lemma for `augmentedIndepPlan`. -/
theorem augmentedIndepPlan_def (μ : ι → ℝ) (ν : κ → ℝ) :
    augmentedIndepPlan μ ν =
      Matrix.of fun a b ↦
        (augmentedTotalMass μ ν)⁻¹ * augmentedSourceMarginal μ ν a *
          augmentedTargetMarginal μ ν b := by rfl

/-- Entrywise evaluation lemma for `augmentedIndepPlan`. -/
@[simp, grind =]
theorem augmentedIndepPlan_apply (μ : ι → ℝ) (ν : κ → ℝ) (a : Option ι) (b : Option κ) :
    augmentedIndepPlan μ ν a b =
      (augmentedTotalMass μ ν)⁻¹ * augmentedSourceMarginal μ ν a *
        augmentedTargetMarginal μ ν b := by rfl

/-- Closed-form dummy-column entry
`P̄^(∞)_{i, m+1} = (μ_i * ∑ i', μ i') / (∑ i', μ i' + ∑ j', ν j')`
of the high-entropy limit plan (Proposition 10, Appendix L). -/
theorem augmentedIndepPlan_some_none (μ : ι → ℝ) (ν : κ → ℝ) (i : ι) :
    augmentedIndepPlan μ ν (some i) none =
      (μ i * ∑ i', μ i') / ((∑ i', μ i') + (∑ j', ν j')) := by
  simp only [augmentedIndepPlan_apply, augmentedSourceMarginal_some, augmentedTargetMarginal_none,
    augmentedTotalMass_def]
  ring

/-- Closed-form dummy-row entry
`P̄^(∞)_{n+1, j} = ((∑ j', ν j') * ν_j) / (∑ i', μ i' + ∑ j', ν j')`
of the high-entropy limit plan (Proposition 10, Appendix L). -/
theorem augmentedIndepPlan_none_some (μ : ι → ℝ) (ν : κ → ℝ) (j : κ) :
    augmentedIndepPlan μ ν none (some j) =
      ((∑ j', ν j') * ν j) / ((∑ i', μ i') + (∑ j', ν j')) := by
  simp only [augmentedIndepPlan_apply, augmentedSourceMarginal_none, augmentedTargetMarginal_some,
    augmentedTotalMass_def]
  ring

/-- Closed-form dummy-dummy entry
`P̄^(∞)_{n+1, m+1} = ((∑ i', μ i') * (∑ j', ν j')) / (∑ i', μ i' + ∑ j', ν j')`
of the high-entropy limit plan (Proposition 10, Appendix L). -/
theorem augmentedIndepPlan_none_none (μ : ι → ℝ) (ν : κ → ℝ) :
    augmentedIndepPlan μ ν none none =
      ((∑ i', μ i') * (∑ j', ν j')) / ((∑ i', μ i') + (∑ j', ν j')) := by
  simp only [augmentedIndepPlan_apply, augmentedSourceMarginal_none, augmentedTargetMarginal_none,
    augmentedTotalMass_def]
  ring

/-- Equal-mass specialization of `P̄^(∞)_{i, m+1}`: when `∑ i', μ i' = m` and `∑ j', ν j' = m`
with `m ≠ 0`, half of each source mass `μ i / 2` is routed to the dummy target
(Proposition 10, Appendix L). -/
theorem augmentedIndepPlan_some_none_of_sum_eq {μ : ι → ℝ} {ν : κ → ℝ} {m : ℝ}
    (hμ : (∑ i', μ i') = m) (hν : (∑ j', ν j') = m) (hm : m ≠ 0) (i : ι) :
    augmentedIndepPlan μ ν (some i) none = μ i / 2 := by
  rw [augmentedIndepPlan_some_none, hμ, hν]
  have h2m : m + m = 2 * m := by ring
  rw [h2m, mul_div_mul_right (μ i) 2 hm]

/-- Equal-mass specialization of `P̄^(∞)_{n+1, j}`: when `∑ i', μ i' = m` and `∑ j', ν j' = m`
with `m ≠ 0`, half of each target mass `ν j / 2` is routed from the dummy source
(Proposition 10, Appendix L). -/
theorem augmentedIndepPlan_none_some_of_sum_eq {μ : ι → ℝ} {ν : κ → ℝ} {m : ℝ}
    (hμ : (∑ i', μ i') = m) (hν : (∑ j', ν j') = m) (hm : m ≠ 0) (j : κ) :
    augmentedIndepPlan μ ν none (some j) = ν j / 2 := by
  rw [augmentedIndepPlan_none_some, hμ, hν]
  have h2m : m + m = m * 2 := by ring
  rw [h2m, mul_div_mul_left (ν j) 2 hm]

/-- Equal-mass specialization of `P̄^(∞)_{n+1, m+1}`: when `∑ i', μ i' = m` and `∑ j', ν j' = m`
with `m ≠ 0`, the dummy-dummy entry equals `m / 2` (Proposition 10, Appendix L). -/
theorem augmentedIndepPlan_none_none_of_sum_eq {μ : ι → ℝ} {ν : κ → ℝ} {m : ℝ}
    (hμ : (∑ i', μ i') = m) (hν : (∑ j', ν j') = m) (hm : m ≠ 0) :
    augmentedIndepPlan μ ν none none = m / 2 := by
  rw [augmentedIndepPlan_none_none, hμ, hν]
  have h2m : m + m = 2 * m := by ring
  rw [h2m, mul_div_mul_right m 2 hm]

/-- When `μ, ν ≥ 0` and `0 < augmentedTotalMass μ ν`, the independent coupling
`augmentedIndepPlan μ ν` lies in the canonical balanced coupling polytope
`Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)`. -/
theorem mem_transportPolytope_augmentedIndepPlan {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (hM : 0 < augmentedTotalMass μ ν) :
    augmentedIndepPlan μ ν ∈
      Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν) := by
  rw [Matrix.mem_transportPolytope]
  refine ⟨fun a b ↦ ?_, (Matrix.hasMarginals_def _ _ _).mpr ⟨fun a ↦ ?_, fun b ↦ ?_⟩⟩
  · rw [augmentedIndepPlan_apply]
    exact mul_nonneg
      (mul_nonneg (inv_nonneg.mpr hM.le) (augmentedSourceMarginal_nonneg hμ hν a))
      (augmentedTargetMarginal_nonneg hμ hν b)
  · simp only [augmentedIndepPlan_apply, ← Finset.mul_sum,
      sum_augmentedTargetMarginal_eq_augmentedTotalMass]
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
  · simp only [augmentedIndepPlan_apply, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_augmentedSourceMarginal_eq_augmentedTotalMass]
    rw [inv_mul_cancel₀ hM.ne', one_mul]

/-! ### Unique Entropic Augmented Minimizer and Strictly Positive Gibbs Kernel Form -/

/-- For `0 < ε` and nonnegative marginals `μ, ν ≥ 0`, the entropically regularized augmented
problem has a unique minimizer `Pbar` over the canonical balanced coupling polytope
`Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)`. -/
theorem existsUnique_isMinOn_augmentedEntropicObj {ε : ℝ} (C : Matrix ι κ ℝ) (c_s : ι → ℝ)
    (c_t : κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ} (hε : 0 < ε)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    ∃! Pbar : Matrix (Option ι) (Option κ) ℝ,
      Pbar ∈ Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν) ∧
        IsMinOn (augmentedEntropicObj ε (augmentedCostMatrix C c_s c_t))
          (Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν))
          Pbar := by
  set S : Set (Matrix (Option ι) (Option κ) ℝ) :=
    Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)
  set f : Matrix (Option ι) (Option κ) ℝ → ℝ :=
    augmentedEntropicObj ε (augmentedCostMatrix C c_s c_t)
  have hfeas : IsICPOTSlackFeasible μ ν 0 μ ν :=
    (isICPOTSlackFeasible_zero μ ν).mpr ⟨hμ, hν⟩
  have hne : S.Nonempty :=
    ⟨toAugmentedPlan 0 μ ν, (mem_transportPolytope_toAugmentedPlan_iff μ ν 0 μ ν).mpr hfeas⟩
  obtain ⟨Pbar, hPbarS, hPbarMin⟩ :=
    (isCompact_transportPolytope (augmentedSourceMarginal μ ν)
      (augmentedTargetMarginal μ ν)).exists_isMinOn hne
      (continuous_augmentedEntropicObj ε (augmentedCostMatrix C c_s c_t)).continuousOn
  refine ⟨Pbar, ⟨hPbarS, hPbarMin⟩, fun Q ⟨hQS, hQMin⟩ ↦ ?_⟩
  by_contra hne_PQ
  have hstrict :=
    (strictConvexOn_augmentedEntropicObj hε (augmentedCostMatrix C c_s c_t) μ ν).2
      hQS hPbarS hne_PQ (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2)
      (by norm_num)
  have hmidS : (1 / 2 : ℝ) • Q + (1 / 2 : ℝ) • Pbar ∈ S :=
    (convex_transportPolytope (augmentedSourceMarginal μ ν)
      (augmentedTargetMarginal μ ν)) hQS hPbarS (by positivity) (by positivity) (by norm_num)
  have hle1 : f Pbar ≤ f ((1 / 2 : ℝ) • Q + (1 / 2 : ℝ) • Pbar) := isMinOn_iff.mp hPbarMin _ hmidS
  have hle2 : f Pbar ≤ f Q := isMinOn_iff.mp hPbarMin Q hQS
  have hle3 : f Q ≤ f Pbar := isMinOn_iff.mp hQMin Pbar hPbarS
  simp only [smul_eq_mul] at hstrict
  linarith

/-- The unique minimizer `P̄^(ε)` of the entropically regularized augmented optimal transport
problem for `0 < ε` and nonnegative marginals `μ, ν ≥ 0` (and `0` outside that domain). -/
noncomputable def augmentedEntropicOpt (ε : ℝ) (C : Matrix ι κ ℝ) (c_s : ι → ℝ)
    (c_t : κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) : Matrix (Option ι) (Option κ) ℝ :=
  if h : 0 < ε ∧ (∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ ν j) then
    (existsUnique_isMinOn_augmentedEntropicObj C c_s c_t h.1 h.2.1 h.2.2).exists.choose
  else
    0

/-- Definitional unfolding lemma for `augmentedEntropicOpt`. -/
theorem augmentedEntropicOpt_def (ε : ℝ) (C : Matrix ι κ ℝ) (c_s : ι → ℝ)
    (c_t : κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    augmentedEntropicOpt ε C c_s c_t μ ν =
      if h : 0 < ε ∧ (∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ ν j) then
        (existsUnique_isMinOn_augmentedEntropicObj C c_s c_t h.1 h.2.1 h.2.2).exists.choose
      else
        0 := by rfl

/-- For `0 < ε` and `μ, ν ≥ 0`, `augmentedEntropicOpt ε C c_s c_t μ ν` lies in
`Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)`. -/
theorem mem_transportPolytope_augmentedEntropicOpt {ε : ℝ} (C : Matrix ι κ ℝ) (c_s : ι → ℝ)
    (c_t : κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ} (hε : 0 < ε)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    augmentedEntropicOpt ε C c_s c_t μ ν ∈
      Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν) := by
  have h : 0 < ε ∧ (∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ ν j) := ⟨hε, hμ, hν⟩
  rw [augmentedEntropicOpt_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (existsUnique_isMinOn_augmentedEntropicObj C c_s c_t hε hμ hν).exists.choose_spec.1

/-- For `0 < ε` and `μ, ν ≥ 0`, `augmentedEntropicOpt ε C c_s c_t μ ν` minimizes
`augmentedEntropicObj ε (augmentedCostMatrix C c_s c_t)` on the balanced coupling polytope
`Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)`. -/
theorem isMinOn_augmentedEntropicOpt {ε : ℝ} (C : Matrix ι κ ℝ) (c_s : ι → ℝ)
    (c_t : κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ} (hε : 0 < ε)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    IsMinOn (augmentedEntropicObj ε (augmentedCostMatrix C c_s c_t))
      (Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν))
      (augmentedEntropicOpt ε C c_s c_t μ ν) := by
  have h : 0 < ε ∧ (∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ ν j) := ⟨hε, hμ, hν⟩
  rw [augmentedEntropicOpt_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (existsUnique_isMinOn_augmentedEntropicObj C c_s c_t hε hμ hν).exists.choose_spec.2

/-- For any balanced coupling `Pbar` in
`Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)` and any
`ε ≠ 0`, the augmented entropic objective decomposes in terms of the relative entropy against the
Gibbs kernel `K_{ab} = exp (-Cbar_{ab} / ε)`:
`augmentedEntropicObj ε Cbar Pbar = ε * Matrix.relEntropy Pbar K - ε * augmentedTotalMass μ ν`. -/
theorem augmentedEntropicObj_eq_mul_relEntropy_sub {ε : ℝ} (hε : ε ≠ 0)
    (Cbar : Matrix (Option ι) (Option κ) ℝ) {μ : ι → ℝ} {ν : κ → ℝ}
    {Pbar : Matrix (Option ι) (Option κ) ℝ}
    (hP : Pbar ∈
      Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)) :
    augmentedEntropicObj ε Cbar Pbar =
      ε * Matrix.relEntropy Pbar (Matrix.of fun a b ↦ Real.exp (-Cbar a b / ε)) -
        ε * augmentedTotalMass μ ν := by
  have hsum : (∑ a, ∑ b, Pbar a b) = augmentedTotalMass μ ν := by
    rw [(Matrix.mem_transportPolytope.mp hP).2.sum_sum_eq,
      sum_augmentedSourceMarginal_eq_augmentedTotalMass]
  rw [augmentedEntropicObj_def, kantorovichObj_def, Matrix.relEntropy_def, ← hsum]
  simp only [entropicPenalty_def, Matrix.of_apply, Real.log_exp, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  field_simp
  ring

/-- When `μ, ν ≥ 0` and `0 < ε`, the unique entropic augmented minimizer
`augmentedEntropicOpt ε C c_s c_t μ ν` minimizes `Matrix.relEntropy` against the strictly positive
Gibbs kernel `K_{ab} = exp (-C̄_{ab} / ε)`. -/
theorem relEntropy_augmentedEntropicOpt_le {ε : ℝ} (C : Matrix ι κ ℝ) (c_s : ι → ℝ)
    (c_t : κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ} (hε : 0 < ε)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    {Q : Matrix (Option ι) (Option κ) ℝ}
    (hQ : Q ∈
      Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)) :
    Matrix.relEntropy (augmentedEntropicOpt ε C c_s c_t μ ν)
        (Matrix.of fun a b ↦ Real.exp (-augmentedCostMatrix C c_s c_t a b / ε)) ≤
      Matrix.relEntropy Q
        (Matrix.of fun a b ↦ Real.exp (-augmentedCostMatrix C c_s c_t a b / ε)) := by
  have hP := mem_transportPolytope_augmentedEntropicOpt C c_s c_t hε hμ hν
  have hmin := isMinOn_iff.mp (isMinOn_augmentedEntropicOpt C c_s c_t hε hμ hν) Q hQ
  rw [augmentedEntropicObj_eq_mul_relEntropy_sub hε.ne' _ hP,
    augmentedEntropicObj_eq_mul_relEntropy_sub hε.ne' _ hQ] at hmin
  exact le_of_mul_le_mul_left (by linarith) hε

/-- For `0 < ε` and strictly positive marginals `μ, ν > 0` on nonempty finite types, every entry
of the entropic augmented minimizer `P̄^(ε) = augmentedEntropicOpt ε C c_s c_t μ ν` is strictly
positive (`P̄^(ε)_{ab} > 0` for all `a, b`, Appendix L). -/
theorem augmentedEntropicOpt_pos [Nonempty ι] [Nonempty κ] {ε : ℝ}
    (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ}
    (hε : 0 < ε) (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j)
    (a : Option ι) (b : Option κ) :
    0 < augmentedEntropicOpt ε C c_s c_t μ ν a b := by
  have hμ0 : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  have hν0 : ∀ j, 0 ≤ ν j := fun j ↦ (hν j).le
  have hP := Matrix.mem_transportPolytope.mp
    (mem_transportPolytope_augmentedEntropicOpt C c_s c_t hε hμ0 hν0)
  exact Matrix.pos_of_relEntropy_minOn
    (Matrix.of fun a' b' ↦ Real.exp (-augmentedCostMatrix C c_s c_t a' b' / ε))
    (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)
    (augmentedSourceMarginal_pos hμ hν) (augmentedTargetMarginal_pos hμ hν)
    hP.1 hP.2
    (fun Q hQ0 hQm ↦ relEntropy_augmentedEntropicOpt_le C c_s c_t hε hμ0 hν0
      (Matrix.mem_transportPolytope.mpr ⟨hQ0, hQm⟩))
    a b

/-- For `0 < ε` and strictly positive marginals `μ, ν > 0` on nonempty finite types, the entropic
augmented minimizer `P̄^(ε) = augmentedEntropicOpt ε C c_s c_t μ ν` has the exponential Gibbs
kernel form `P̄^(ε)_{ab} = exp ((α_a + β_b - C̄_{ab}) / ε)` for dual potentials `α` and `β`
(Appendix L). -/
theorem exists_exp_eq_augmentedEntropicOpt [Nonempty ι] [Nonempty κ] {ε : ℝ}
    (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ}
    (hε : 0 < ε) (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) :
    ∃ (α : Option ι → ℝ) (β : Option κ → ℝ),
      ∀ a b, augmentedEntropicOpt ε C c_s c_t μ ν a b =
        Real.exp ((α a + β b - augmentedCostMatrix C c_s c_t a b) / ε) := by
  have hμ0 : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  have hν0 : ∀ j, 0 ≤ ν j := fun j ↦ (hν j).le
  have hP := Matrix.mem_transportPolytope.mp
    (mem_transportPolytope_augmentedEntropicOpt C c_s c_t hε hμ0 hν0)
  set K : Matrix (Option ι) (Option κ) ℝ :=
    Matrix.of fun a b ↦ Real.exp (-augmentedCostMatrix C c_s c_t a b / ε)
  have hK : ∀ a b, 0 < K a b := fun a b ↦ Real.exp_pos _
  obtain ⟨u, v, hu, hv, hscale⟩ :=
    Matrix.exists_isDiagonalScaling_of_relEntropy_minOn hK
      (augmentedSourceMarginal_pos hμ hν) (augmentedTargetMarginal_pos hμ hν)
      hP.1 hP.2
      (fun Q hQ0 hQm ↦ relEntropy_augmentedEntropicOpt_le C c_s c_t hε hμ0 hν0
        (Matrix.mem_transportPolytope.mpr ⟨hQ0, hQm⟩))
  refine ⟨fun a ↦ ε * Real.log (u a), fun b ↦ ε * Real.log (v b), fun a b ↦ ?_⟩
  rw [(Matrix.isDiagonalScaling_def _ _ _ _).mp hscale a b]
  have hexp :
      (ε * Real.log (u a) + ε * Real.log (v b) - augmentedCostMatrix C c_s c_t a b) / ε =
        Real.log (u a) + (-augmentedCostMatrix C c_s c_t a b / ε) + Real.log (v b) := by
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp
    ring
  rw [hexp, Real.exp_add, Real.exp_add, Real.exp_log (hu a), Real.exp_log (hv b)]
  rfl

/-! ### Proposition 10: KL Decomposition and High-Entropy Convergence `P̄^(ε) → P̄^(∞)` -/

/-- For any balanced coupling `Pbar` on the augmented support, if
`augmentedSourceMarginal μ ν a = 0` then `Pbar a b = 0`. -/
theorem eq_zero_of_augmentedSourceMarginal_eq_zero {μ : ι → ℝ} {ν : κ → ℝ}
    {Pbar : Matrix (Option ι) (Option κ) ℝ}
    (hP : Pbar ∈
      Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν))
    {a : Option ι} (ha : augmentedSourceMarginal μ ν a = 0) (b : Option κ) :
    Pbar a b = 0 := by
  have hP' := Matrix.mem_transportPolytope.mp hP
  have hle := (hP'.2.apply_le hP'.1 a b).1
  rw [ha] at hle
  exact le_antisymm hle (hP'.1 a b)

/-- For any balanced coupling `Pbar` on the augmented support, if
`augmentedTargetMarginal μ ν b = 0` then `Pbar a b = 0`. -/
theorem eq_zero_of_augmentedTargetMarginal_eq_zero {μ : ι → ℝ} {ν : κ → ℝ}
    {Pbar : Matrix (Option ι) (Option κ) ℝ}
    (hP : Pbar ∈
      Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν))
    (a : Option ι) {b : Option κ} (hb : augmentedTargetMarginal μ ν b = 0) :
    Pbar a b = 0 := by
  have hP' := Matrix.mem_transportPolytope.mp hP
  have hle := (hP'.2.apply_le hP'.1 a b).2
  rw [hb] at hle
  exact le_antisymm hle (hP'.1 a b)

/-- **Proposition 10** (`\label{prop:entropic-high-eps}`, KL decomposition, Appendix L): For any
balanced coupling `Pbar ∈ Matrix.transportPolytope μ̄ ν̄` with `0 < M = augmentedTotalMass μ ν`,
the relative entropy of `Pbar` against the independent coupling `augmentedIndepPlan μ ν`
decomposes into `(∑ a, ∑ b, Pbar a b * log (Pbar a b)) - (∑ a, μ̄ a * log (μ̄ a)) -
(∑ b, ν̄ b * log (ν̄ b)) + M * log M`. -/
theorem relEntropy_augmentedIndepPlan_eq {μ : ι → ℝ} {ν : κ → ℝ}
    {Pbar : Matrix (Option ι) (Option κ) ℝ}
    (hM : 0 < augmentedTotalMass μ ν)
    (hP : Pbar ∈
      Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)) :
    Matrix.relEntropy Pbar (augmentedIndepPlan μ ν) =
      (∑ a, ∑ b, Pbar a b * Real.log (Pbar a b)) -
        (∑ a, augmentedSourceMarginal μ ν a * Real.log (augmentedSourceMarginal μ ν a)) -
        (∑ b, augmentedTargetMarginal μ ν b * Real.log (augmentedTargetMarginal μ ν b)) +
        augmentedTotalMass μ ν * Real.log (augmentedTotalMass μ ν) := by
  have hPm := (Matrix.mem_transportPolytope.mp hP).2
  obtain ⟨hProw, hPcol⟩ := (Matrix.hasMarginals_def _ _ _).mp hPm
  have hcell : ∀ a b,
      Pbar a b * Real.log (augmentedIndepPlan μ ν a b) =
        Pbar a b * Real.log (augmentedSourceMarginal μ ν a) +
          Pbar a b * Real.log (augmentedTargetMarginal μ ν b) -
          Pbar a b * Real.log (augmentedTotalMass μ ν) := by
    intro a b
    by_cases ha : augmentedSourceMarginal μ ν a = 0
    · simp [eq_zero_of_augmentedSourceMarginal_eq_zero hP ha b]
    by_cases hb : augmentedTargetMarginal μ ν b = 0
    · simp [eq_zero_of_augmentedTargetMarginal_eq_zero hP a hb]
    rw [augmentedIndepPlan_apply,
      Real.log_mul (mul_ne_zero (inv_ne_zero hM.ne') ha) hb,
      Real.log_mul (inv_ne_zero hM.ne') ha, Real.log_inv]
    ring
  have hrow :
      (∑ a, ∑ b, Pbar a b * Real.log (augmentedSourceMarginal μ ν a)) =
        ∑ a, augmentedSourceMarginal μ ν a * Real.log (augmentedSourceMarginal μ ν a) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_mul, hProw a]
  have hcol :
      (∑ a, ∑ b, Pbar a b * Real.log (augmentedTargetMarginal μ ν b)) =
        ∑ b, augmentedTargetMarginal μ ν b * Real.log (augmentedTargetMarginal μ ν b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul, hPcol b]
  have htot :
      (∑ a, ∑ b, Pbar a b * Real.log (augmentedTotalMass μ ν)) =
        augmentedTotalMass μ ν * Real.log (augmentedTotalMass μ ν) := by
    simp only [← Finset.sum_mul]
    rw [hPm.sum_sum_eq, sum_augmentedSourceMarginal_eq_augmentedTotalMass]
  rw [Matrix.relEntropy_def]
  simp only [Finset.sum_sub_distrib, hcell, Finset.sum_add_distrib, hrow, hcol, htot]
  ring

/-- For any balanced coupling `Pbar ∈ Matrix.transportPolytope μ̄ ν̄`, the difference between the
total entropic penalty of `Pbar` and that of `augmentedIndepPlan μ ν` equals the relative entropy
`Matrix.relEntropy Pbar (augmentedIndepPlan μ ν)`. -/
theorem sum_entropicPenalty_sub_augmentedIndepPlan_eq_relEntropy {μ : ι → ℝ} {ν : κ → ℝ}
    {Pbar : Matrix (Option ι) (Option κ) ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (hM : 0 < augmentedTotalMass μ ν)
    (hP : Pbar ∈
      Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)) :
    (∑ a, ∑ b, entropicPenalty (Pbar a b)) -
      (∑ a, ∑ b, entropicPenalty (augmentedIndepPlan μ ν a b)) =
      Matrix.relEntropy Pbar (augmentedIndepPlan μ ν) := by
  have hPinf := mem_transportPolytope_augmentedIndepPlan hμ hν hM
  have hrelP := relEntropy_augmentedIndepPlan_eq hM hP
  have hrelInf := relEntropy_augmentedIndepPlan_eq hM hPinf
  rw [Matrix.relEntropy_self] at hrelInf
  have hpen : ∀ Q : Matrix (Option ι) (Option κ) ℝ,
      Q ∈ Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν) →
        (∑ a, ∑ b, entropicPenalty (Q a b)) =
          (∑ a, ∑ b, Q a b * Real.log (Q a b)) - augmentedTotalMass μ ν := by
    intro Q hQ
    simp only [entropicPenalty_def, mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [(Matrix.mem_transportPolytope.mp hQ).2.sum_sum_eq,
      sum_augmentedSourceMarginal_eq_augmentedTotalMass]
  rw [hpen Pbar hP, hpen (augmentedIndepPlan μ ν) hPinf, hrelP]
  linarith

/-- The independent coupling `augmentedIndepPlan μ ν` is the unique minimizer of the total entropic
penalty `Q ↦ ∑ a, ∑ b, entropicPenalty (Q a b)` over
`Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)`. -/
theorem unique_isMinOn_sum_entropicPenalty_augmentedIndepPlan {μ : ι → ℝ} {ν : κ → ℝ}
    {Pbar : Matrix (Option ι) (Option κ) ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (hM : 0 < augmentedTotalMass μ ν) :
    Pbar ∈ Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν) ∧
      IsMinOn (fun Q : Matrix (Option ι) (Option κ) ℝ ↦ ∑ a, ∑ b, entropicPenalty (Q a b))
        (Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν))
        Pbar ↔
      Pbar = augmentedIndepPlan μ ν := by
  set S : Set (Matrix (Option ι) (Option κ) ℝ) :=
    Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)
  set H : Matrix (Option ι) (Option κ) ℝ → ℝ :=
    fun Q ↦ ∑ a, ∑ b, entropicPenalty (Q a b)
  have hPinf : augmentedIndepPlan μ ν ∈ S := mem_transportPolytope_augmentedIndepPlan hμ hν hM
  have hPinf' := Matrix.mem_transportPolytope.mp hPinf
  have hMinInf : IsMinOn H S (augmentedIndepPlan μ ν) := by
    rw [isMinOn_iff]
    intro Q hQ
    have hQ' := Matrix.mem_transportPolytope.mp hQ
    have hdiff := sum_entropicPenalty_sub_augmentedIndepPlan_eq_relEntropy hμ hν hM hQ
    have hnonneg : 0 ≤ Matrix.relEntropy Q (augmentedIndepPlan μ ν) := by
      refine Matrix.relEntropy_nonneg_of_nonneg hQ'.1 hPinf'.1 (fun a b h0 ↦ ?_) ?_
      · rw [augmentedIndepPlan_apply, mul_eq_zero, mul_eq_zero,
          or_iff_right (inv_ne_zero hM.ne')] at h0
        rcases h0 with ha | hb
        · exact eq_zero_of_augmentedSourceMarginal_eq_zero hQ ha b
        · exact eq_zero_of_augmentedTargetMarginal_eq_zero hQ a hb
      · rw [hQ'.2.sum_sum_eq, hPinf'.2.sum_sum_eq]
    linarith
  constructor
  · rintro ⟨hPbar, hMinPbar⟩
    by_contra hne
    have hstrict :=
      (strictConvexOn_sum_entropicPenalty (augmentedSourceMarginal μ ν)
        (augmentedTargetMarginal μ ν)).2
        hPbar hPinf hne (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2)
        (by norm_num)
    have hmidS : (1 / 2 : ℝ) • Pbar + (1 / 2 : ℝ) • augmentedIndepPlan μ ν ∈ S :=
      (convex_transportPolytope (augmentedSourceMarginal μ ν)
        (augmentedTargetMarginal μ ν)) hPbar hPinf (by positivity) (by positivity) (by norm_num)
    have hle1 : H (augmentedIndepPlan μ ν) ≤
        H ((1 / 2 : ℝ) • Pbar + (1 / 2 : ℝ) • augmentedIndepPlan μ ν) :=
      isMinOn_iff.mp hMinInf _ hmidS
    have hle2 : H Pbar ≤ H (augmentedIndepPlan μ ν) :=
      isMinOn_iff.mp hMinPbar _ hPinf
    simp only [smul_eq_mul] at hstrict
    linarith
  · rintro rfl
    exact ⟨hPinf, hMinInf⟩

/-- **Proposition 10** (`\label{prop:entropic-high-eps}`, high-entropy convergence, Appendix L):
For nonnegative marginals `μ, ν ≥ 0` with `0 < augmentedTotalMass μ ν`, as `ε → +∞`, the entropic
augmented minimizer `augmentedEntropicOpt ε C c_s c_t μ ν` converges to the independent coupling
`augmentedIndepPlan μ ν = M⁻¹ μ̄ ν̄ᵀ`. -/
theorem tendsto_augmentedEntropicOpt_atTop (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hM : 0 < augmentedTotalMass μ ν) :
    Filter.Tendsto (fun ε : ℝ ↦ augmentedEntropicOpt ε C c_s c_t μ ν)
      Filter.atTop (nhds (augmentedIndepPlan μ ν)) := by
  set S : Set (Matrix (Option ι) (Option κ) ℝ) :=
    Matrix.transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)
  set Pinf : Matrix (Option ι) (Option κ) ℝ := augmentedIndepPlan μ ν
  set Cbar : Matrix (Option ι) (Option κ) ℝ := augmentedCostMatrix C c_s c_t
  set L : Matrix (Option ι) (Option κ) ℝ → ℝ := kantorovichObj Cbar
  set H : Matrix (Option ι) (Option κ) ℝ → ℝ :=
    fun Q ↦ ∑ a, ∑ b, entropicPenalty (Q a b)
  have hS_compact : IsCompact S :=
    isCompact_transportPolytope (augmentedSourceMarginal μ ν) (augmentedTargetMarginal μ ν)
  have hPinf_mem : Pinf ∈ S := mem_transportPolytope_augmentedIndepPlan hμ hν hM
  have hPinf_min : IsMinOn H S Pinf :=
    ((unique_isMinOn_sum_entropicPenalty_augmentedIndepPlan hμ hν hM).mpr rfl).2
  have hH_cont : Continuous H := by fun_prop
  have hL_cont : Continuous L := continuous_kantorovichObj Cbar
  rw [tendsto_nhds]
  intro U hU_open hPinf_U
  set K : Set (Matrix (Option ι) (Option κ) ℝ) := S \ U
  have hK_compact : IsCompact K := hS_compact.diff hU_open
  by_cases hK_ne : K.Nonempty
  · obtain ⟨Q₀, hQ₀_K, hQ₀_min⟩ := hK_compact.exists_isMinOn hK_ne hH_cont.continuousOn
    have hQ₀_S : Q₀ ∈ S := hQ₀_K.1
    have hQ₀_ne : Q₀ ≠ Pinf := fun h ↦ hQ₀_K.2 (h ▸ hPinf_U)
    have hH_lt : H Pinf < H Q₀ := by
      refine lt_of_le_of_ne (isMinOn_iff.mp hPinf_min Q₀ hQ₀_S) fun heq ↦ hQ₀_ne ?_
      refine (unique_isMinOn_sum_entropicPenalty_augmentedIndepPlan hμ hν hM).mp ⟨hQ₀_S, ?_⟩
      rw [isMinOn_iff]
      intro Q hQ
      linarith [isMinOn_iff.mp hPinf_min Q hQ]
    have hδ : 0 < H Q₀ - H Pinf := sub_pos.mpr hH_lt
    obtain ⟨Q₁, _, hQ₁_min⟩ := hS_compact.exists_isMinOn ⟨Pinf, hPinf_mem⟩ hL_cont.continuousOn
    set B : ℝ := L Pinf - L Q₁
    have hB_bound : ∀ Q ∈ S, L Pinf - L Q ≤ B := fun Q hQ ↦
      sub_le_sub_left (isMinOn_iff.mp hQ₁_min Q hQ) (L Pinf)
    filter_upwards [Filter.eventually_gt_atTop (max 0 (B / (H Q₀ - H Pinf)))] with ε hε_max
    have hε : 0 < ε := lt_of_le_of_lt (le_max_left 0 _) hε_max
    have hε_div : B / (H Q₀ - H Pinf) < ε := lt_of_le_of_lt (le_max_right 0 _) hε_max
    have hB_lt : B < ε * (H Q₀ - H Pinf) := (div_lt_iff₀ hδ).mp hε_div
    set Pε := augmentedEntropicOpt ε C c_s c_t μ ν
    have hPε_S : Pε ∈ S := mem_transportPolytope_augmentedEntropicOpt C c_s c_t hε hμ hν
    have hPε_min : augmentedEntropicObj ε Cbar Pε ≤ augmentedEntropicObj ε Cbar Pinf :=
      isMinOn_iff.mp (isMinOn_augmentedEntropicOpt C c_s c_t hε hμ hν) Pinf hPinf_mem
    rw [augmentedEntropicObj_def, augmentedEntropicObj_def] at hPε_min
    have hH_Pε : ε * (H Pε - H Pinf) < ε * (H Q₀ - H Pinf) := by
      have h1 : ε * (H Pε - H Pinf) ≤ L Pinf - L Pε := by linarith
      exact lt_of_le_of_lt (h1.trans (hB_bound Pε hPε_S)) hB_lt
    have hH_Pε_lt : H Pε < H Q₀ := by
      have := lt_of_mul_lt_mul_left hH_Pε hε.le
      linarith
    by_contra hPε_not_U
    have hPε_K : Pε ∈ K := ⟨hPε_S, hPε_not_U⟩
    linarith [isMinOn_iff.mp hQ₀_min Pε hPε_K]
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hK_ne
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε hε
    exact hK_ne (mem_transportPolytope_augmentedEntropicOpt C c_s c_t hε hμ hν)

/-! ### Proposition 8: Minimizer Non-Equivalence on a Unit-Mass Instance -/

/-- When all transport and unmatched costs vanish (`C = 0`, `c_s = 0`, `c_t = 0`), for every
`0 < ε` and nonnegative marginals `μ, ν` with positive total mass, the unique augmented entropic
minimizer coincides with the independent coupling `augmentedIndepPlan μ ν`. -/
theorem augmentedEntropicOpt_zero_cost {ε : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    (hε : 0 < ε) (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hM : 0 < augmentedTotalMass μ ν) :
    augmentedEntropicOpt ε (0 : Matrix ι κ ℝ) 0 0 μ ν = augmentedIndepPlan μ ν := by
  have hC0 : augmentedCostMatrix (0 : Matrix ι κ ℝ) (0 : ι → ℝ) (0 : κ → ℝ) = 0 := by
    ext (_ | i) (_ | j) <;> simp
  have hPmem := mem_transportPolytope_augmentedEntropicOpt (0 : Matrix ι κ ℝ) 0 0 hε hμ hν
  have hPmin := isMinOn_augmentedEntropicOpt (0 : Matrix ι κ ℝ) 0 0 hε hμ hν
  refine (unique_isMinOn_sum_entropicPenalty_augmentedIndepPlan hμ hν hM).mp ⟨hPmem, ?_⟩
  rw [isMinOn_iff]
  intro Q hQ
  have hle := isMinOn_iff.mp hPmin Q hQ
  rw [augmentedEntropicObj_def, augmentedEntropicObj_def, hC0, kantorovichObj_zero_left,
    kantorovichObj_zero_left, zero_add, zero_add] at hle
  exact le_of_mul_le_mul_left hle hε

/-- On the unit-mass `1 × 1` instance with zero costs, for every `0 < ε`, the unique augmented
entropic minimizer is the independent coupling `augmentedIndepPlan (fun _ ↦ 1) (fun _ ↦ 1)`
(whose entries all equal `1 / 2`). -/
theorem augmentedEntropicOpt_zero_unit {ε : ℝ} (hε : 0 < ε) :
    augmentedEntropicOpt ε (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (fun _ ↦ 1) (fun _ ↦ 1) =
      augmentedIndepPlan (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) := by
  refine augmentedEntropicOpt_zero_cost hε (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) ?_
  simp [augmentedTotalMass_def]

/-- **Proposition 8** (`\label{prop:entropic-not-equivalent}`, minimizer non-equivalence,
Appendix L): For every `0 < ε`, on the unit-mass `1 × 1` instance with zero costs, the slack
triplet `ofAugmentedPlan (augmentedEntropicOpt ε 0 0 0 (fun _ ↦ 1) (fun _ ↦ 1))` extracted from the
unique augmented entropic minimizer does not minimize the entropic slack objective
`icpotEntropicSlackObj ε 0 0 0` over the slack-feasible set. -/
theorem not_isMinOn_icpotEntropicSlackObj_of_augmentedEntropicOpt_unit {ε : ℝ} (hε : 0 < ε) :
    ¬ IsMinOn
        (fun q : Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
          icpotEntropicSlackObj ε 0 0 0 q.1 q.2.1 q.2.2)
        {q | IsICPOTSlackFeasible (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) q.1 q.2.1 q.2.2}
        (ofAugmentedPlan
          (augmentedEntropicOpt ε (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
            (fun _ ↦ 1) (fun _ ↦ 1))) := by
  intro hmin
  rw [augmentedEntropicOpt_zero_unit hε] at hmin
  let f : ℝ → ℝ := fun t ↦ entropicPenalty t + 2 * entropicPenalty (1 - t)
  have hf : HasDerivAt f (Real.log 2) (1 / 2) := by
    have h1 : HasDerivAt entropicPenalty (Real.log (1 / 2)) (1 / 2) :=
      hasDerivAt_entropicPenalty (by norm_num)
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ entropicPenalty (1 - t)) (-Real.log (1 / 2)) (1 / 2) := by
      have hcomp := (hasDerivAt_entropicPenalty (t := 1 - (1 / 2 : ℝ)) (by norm_num)).comp
        (1 / 2 : ℝ) hsub
      norm_num at hcomp
      exact hcomp
    have hadd := h1.add (h2.const_mul 2)
    have hval : Real.log (1 / 2) + 2 * -Real.log (1 / 2) = Real.log 2 := by
      rw [one_div, Real.log_inv]
      ring
    rw [hval] at hadd
    exact hadd
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hslope :
      Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * (f (1 / 2 + h) - f (1 / 2)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (Real.log 2)) := by
    simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hf
  have hev_ne : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 0 < h⁻¹ * (f (1 / 2 + h) - f (1 / 2)) :=
    (tendsto_order.mp hslope).1 0 hlog2
  have hev_lt : ∀ᶠ h in 𝓝[<] (0 : ℝ), 0 < h⁻¹ * (f (1 / 2 + h) - f (1 / 2)) :=
    nhdsWithin_mono (0 : ℝ) (s := Set.Iio (0 : ℝ)) (t := {(0 : ℝ)}ᶜ)
      (fun _ hx ↦ ne_of_lt hx) hev_ne
  have hIoo : ∀ᶠ h in 𝓝[<] (0 : ℝ), h ∈ Set.Ioo (-1 / 2 : ℝ) 0 :=
    Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 0)
  obtain ⟨h, hh, hpos⟩ := (hIoo.and hev_lt).exists
  set t : ℝ := 1 / 2 + h with ht_def
  have ht0 : 0 ≤ t := by linarith [ht_def, hh.1]
  have ht1 : 0 ≤ 1 - t := by linarith [ht_def, hh.2]
  have hflt : f t < f (1 / 2) := by
    by_contra hge
    push Not at hge
    have hinv : h⁻¹ < 0 := inv_lt_zero.mpr hh.2
    have hnonpos : h⁻¹ * (f t - f (1 / 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hinv.le (sub_nonneg.mpr hge)
    linarith
  let q : Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    (Matrix.of (fun _ _ ↦ t), fun _ ↦ 1 - t, fun _ ↦ 1 - t)
  have hq : IsICPOTSlackFeasible (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) q.1 q.2.1 q.2.2 := by
    simp only [isICPOTSlackFeasible_iff, q, Matrix.of_apply, Fin.sum_univ_one]
    exact ⟨fun _ ↦ by ring, fun _ ↦ by ring, fun _ _ ↦ ht0, fun _ ↦ ht1, fun _ ↦ ht1⟩
  have hle := isMinOn_iff.mp hmin q hq
  have hlhs :
      icpotEntropicSlackObj ε 0 0 0
          (ofAugmentedPlan (augmentedIndepPlan (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1))).1
          (ofAugmentedPlan (augmentedIndepPlan (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1))).2.1
          (ofAugmentedPlan (augmentedIndepPlan (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1))).2.2 =
        ε * f (1 / 2) := by
    have hhalf : ((1 : ℝ) + 1)⁻¹ * 1 * 1 = 1 / 2 := by norm_num
    have hhalf' : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    simp only [icpotEntropicSlackObj_def, icpotSlackObj_def, Matrix.zero_apply, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, Fin.sum_univ_one,
      ofAugmentedPlan_fst_apply, ofAugmentedPlan_snd_fst_apply, ofAugmentedPlan_snd_snd_apply,
      augmentedIndepPlan_apply, augmentedSourceMarginal_some, augmentedSourceMarginal_none,
      augmentedTargetMarginal_some, augmentedTargetMarginal_none, augmentedTotalMass_def, f,
      hhalf, hhalf']
    ring
  have hrhs : icpotEntropicSlackObj ε 0 0 0 q.1 q.2.1 q.2.2 = ε * f t := by
    simp only [icpotEntropicSlackObj_def, icpotSlackObj_def, Matrix.zero_apply, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, Fin.sum_univ_one, q,
      Matrix.of_apply, f]
    ring
  rw [hlhs, hrhs] at hle
  linarith [mul_lt_mul_of_pos_left hflt hε]

end EntropicObjectives

/-! ### Weighted KL-UOT Comparison -/

section WeightedKLUOT

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The weighted KL-regularized unbalanced optimal transport objective (Appendix L):
`⟨C, P⟩ + ∑ i, τ i * KL((P 1)_i | μ_i) + ∑ j, σ j * KL((Pᵀ 1)_j | ν_j)`, stated on the canonical
scalar KL divergence `Optimization.klDivergenceScalar`. -/
noncomputable def weightedKLUOTObj (C : Matrix ι κ ℝ) (τ : ι → ℝ) (σ : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) : ℝ :=
  kantorovichObj C P +
    (∑ i, τ i * Optimization.klDivergenceScalar (∑ j, P i j) (μ i)) +
    (∑ j, σ j * Optimization.klDivergenceScalar (∑ i, P i j) (ν j))

/-- Definitional unfolding lemma for `weightedKLUOTObj`. -/
theorem weightedKLUOTObj_def (C : Matrix ι κ ℝ) (τ : ι → ℝ) (σ : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) :
    weightedKLUOTObj C τ σ μ ν P =
      kantorovichObj C P +
        (∑ i, τ i * Optimization.klDivergenceScalar (∑ j, P i j) (μ i)) +
        (∑ j, σ j * Optimization.klDivergenceScalar (∑ i, P i j) (ν j)) := by rfl

/-- Expressing the source-side weighted KL penalty
`τ_i * Optimization.klDivergenceScalar (μ_i - u_i) μ_i` in terms of the rejected mass `u_i` yields
`τ_i * ((μ_i - u_i) * log (1 - u_i / μ_i) + u_i)` (Appendix L). -/
theorem mul_klDivergenceScalar_sub_eq (τ_i μ_i u_i : ℝ) (hμ : 0 < μ_i) (hu : u_i < μ_i) :
    τ_i * Optimization.klDivergenceScalar (μ_i - u_i) μ_i =
      τ_i * ((μ_i - u_i) * Real.log (1 - u_i / μ_i) + u_i) := by
  have hpos : 0 < μ_i - u_i := sub_pos.mpr hu
  have hdiv : (μ_i - u_i) / μ_i = 1 - u_i / μ_i := by
    rw [sub_div, div_self hμ.ne']
  rw [Optimization.klDivergenceScalar_def, ← hdiv, Real.log_div hpos.ne' hμ.ne']
  ring

/-- Rewriting the full weighted KL-UOT objective `weightedKLUOTObj C τ σ μ ν P` in terms of the
rejected source and target slack vectors `sourceSlack μ P` and `targetSlack ν P` when all
reference marginals and plan marginals are strictly positive (Appendix L). -/
theorem weightedKLUOTObj_eq_rejected_form (C : Matrix ι κ ℝ) (τ : ι → ℝ) (σ : κ → ℝ)
    {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j)
    (hrow : ∀ i, 0 < ∑ j, P i j) (hcol : ∀ j, 0 < ∑ i, P i j) :
    weightedKLUOTObj C τ σ μ ν P =
      kantorovichObj C P +
        (∑ i, τ i * ((μ i - sourceSlack μ P i) *
          Real.log (1 - sourceSlack μ P i / μ i) + sourceSlack μ P i)) +
        (∑ j, σ j * ((ν j - targetSlack ν P j) *
          Real.log (1 - targetSlack ν P j / ν j) + targetSlack ν P j)) := by
  rw [weightedKLUOTObj_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : μ i - sourceSlack μ P i = ∑ j, P i j := by
      simp [sourceSlack_apply]
    have hu : sourceSlack μ P i < μ i := by
      rw [sourceSlack_apply]
      linarith [hrow i]
    rw [← hsub, mul_klDivergenceScalar_sub_eq (τ i) (μ i) (sourceSlack μ P i) (hμ i) hu]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : ν j - targetSlack ν P j = ∑ i, P i j := by
      simp [targetSlack_apply]
    have hv : targetSlack ν P j < ν j := by
      rw [targetSlack_apply]
      linarith [hcol j]
    rw [← hsub, mul_klDivergenceScalar_sub_eq (σ j) (ν j) (targetSlack ν P j) (hν j) hv]

/-- For `0 < μ_i` and `0 < τ_i`, the weighted KL-UOT rejected-mass penalty
`u_i ↦ τ_i * ((μ_i - u_i) * log (1 - u_i / μ_i) + u_i)` is strictly convex on `[0, μ_i)`
(Appendix L). -/
theorem strictConvexOn_klRejectedPenalty {μ_i τ_i : ℝ} (hμ : 0 < μ_i) (hτ : 0 < τ_i) :
    StrictConvexOn ℝ (Set.Ico 0 μ_i)
      (fun u_i ↦ τ_i * ((μ_i - u_i) * Real.log (1 - u_i / μ_i) + u_i)) := by
  have hrew : ∀ u ∈ Set.Ico 0 μ_i,
      (μ_i - u) * Real.log (1 - u / μ_i) + u =
        (μ_i - u) * Real.log (μ_i - u) - (μ_i - u) * Real.log μ_i + u := by
    intro u hu
    have hpos : 0 < μ_i - u := sub_pos.mpr hu.2
    have hdiv : 1 - u / μ_i = (μ_i - u) / μ_i := by
      rw [sub_div, div_self hμ.ne']
    rw [hdiv, Real.log_div hpos.ne' hμ.ne']
    ring
  refine ⟨convex_Ico 0 μ_i, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hxy_mem : a • x + b • y ∈ Set.Ico 0 μ_i := (convex_Ico 0 μ_i) hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hxy_mem ⊢
  rw [hrew x hx, hrew y hy, hrew (a * x + b * y) hxy_mem]
  have hx' : μ_i - x ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (sub_pos.mpr hx.2).le
  have hy' : μ_i - y ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (sub_pos.mpr hy.2).le
  have hxy' : μ_i - x ≠ μ_i - y := fun h ↦ hxy (by linarith)
  have hstrict := Real.strictConvexOn_mul_log.2 hx' hy' hxy' ha hb hab
  simp only [smul_eq_mul] at hstrict
  have hcomb : a * (μ_i - x) + b * (μ_i - y) = μ_i - (a * x + b * y) := by
    calc a * (μ_i - x) + b * (μ_i - y)
        = (a + b) * μ_i - (a * x + b * y) := by ring
      _ = μ_i - (a * x + b * y) := by rw [hab, one_mul]
  rw [hcomb] at hstrict
  have hlin :
      -((μ_i - (a * x + b * y)) * Real.log μ_i) + (a * x + b * y) =
        a * (-((μ_i - x) * Real.log μ_i) + x) + b * (-((μ_i - y) * Real.log μ_i) + y) := by
    rw [← hcomb]
    ring
  nlinarith [mul_lt_mul_of_pos_left hstrict hτ]

end WeightedKLUOT

end Papers.arxiv_2605_20030
