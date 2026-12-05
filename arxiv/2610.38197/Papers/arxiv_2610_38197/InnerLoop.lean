module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Zhu, Xiaochen Zhang, Qingchun Hou,
   "Convex-SKM-Net: Low-Latency Block Halfspace Corrections for Neural Convex Constraint
   Satisfaction", arXiv:2610.38197 (v1), https://arxiv.org/abs/2610.38197. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38197.Defs
public import Papers.arxiv_2610_38197.DualPGD
public import Papers.arxiv_2610_38197.MobilityOracles

/-!
# Frozen-Linearization Inner Loop, Algorithm 1, Top-`b` Capture, and Fixed Points

Formalizes the multiple block corrections under a frozen linearization (`innerLoop`,
`innerLoopRelaxed`), the outer correction map (`outerStep`, `outerIter`), Algorithm 1
(`convexSKMRepair`) with prescribed diagonal mobility and early stopping, Proposition
`prop:inner-composition` (including its relaxed-step variant), the top-`b` violation-energy capture
inequalities (`τ_k ≥ min{1, b / p_k} ≥ b / m`), and the exact fixed-point characterization
`Fix(𝒯) = Ω`.

## Main declarations

- **Frozen-linearization inner loop**: `shiftedResidual`, `innerLoopRelaxed`, `innerLoop`,
  `innerStepIdx`, `innerStepMatrix`, `innerStepResidual`, `innerStepDual`, `innerStepDisp`,
  `innerStepProgress`, `innerProgressSum`.
- **Composition of inner corrections**:
  `shifted_containment_mem_blockPolyhedron`, `innerStepProgress_nonneg`,
  `inner_composition_relaxed_descent`, `inner_composition_descent`,
  `innerProgress_zero_le_sum_le_infDist_sq`.
- **Outer iteration & Algorithm 1**: `outerStep`, `outerIter`,
  `outerIter_const_eq_iterate`, `nativeViolation`, `convexSKMRepair`,
  `convexSKMRepair_eq_feasible_and_status`, `mul_rectFactor_eq`,
  `rectFactor_transpose_mulVec_transpose`, `convexOn_liftCoord_rect`,
  `mem_hilbertSubdiff_liftCoord_rect`, `exists_mem_feasibleSet_liftCoord_rect`.
- **Top-`b` energy capture**: `posScoreCount`, `topB_sq_sum_ge_min_div_posCount`,
  `topB_sq_sum_ge_div_card`, `firstBlock_energy_eq_sum_sq`.
- **Feasible-point invariance & fixed points**: `outerStep_eq_self_of_mem_feasibleSet`,
  `outerIter_eq_self_of_mem_feasibleSet`, `fixedPoints_outerStep_eq_feasibleSet`.

## Source correspondence

Formalizes `sections/04_method.tex`,
`sections/app_b_training.tex` (`J N R = (J N Nᵀ) P^{1/2}`, line 218), and
`sections/app_a_theory.tex` Sections `app:inner-composition` and
`app:block-gain` (top-`b` constants and fixed points, lines 306–331) of `arXiv:2610.38197v1`:

- `\label{alg:layer}` & column-scaling (`app_b_training.tex` L218): `outerStep`, `outerIter`,
  `nativeViolation`, `convexSKMRepair`, `mul_rectFactor_eq`, `mem_hilbertSubdiff_liftCoord_rect`,
  `exists_mem_feasibleSet_liftCoord_rect`.
- `\label{prop:inner-composition}`: `inner_composition_descent`,
  `inner_composition_relaxed_descent`, `innerProgress_zero_le_sum_le_infDist_sq`.
- Top-`b` capture (`app_a_theory.tex` L308): `topB_sq_sum_ge_min_div_posCount`,
  `topB_sq_sum_ge_div_card`.
- Fixed points (`app_a_theory.tex` L330–331): `fixedPoints_outerStep_eq_feasibleSet`.

## Formalization Notes

None.
-/

public section

open Set BigOperators Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2610_38197

section InnerLoopDefs

variable {q m b : ℕ}

/-- Correctly shifted frozen-linearization residuals `s^{k,t} = s̄ + Ū (w - z)`. -/
def shiftedResidual (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z w : EuclideanSpace ℝ (Fin q)) : Fin m → ℝ :=
  fun i ↦ sbar i + (Ubar *ᵥ (w - z).ofLp) i

/-- Definitional unfolding of `shiftedResidual`. -/
theorem shiftedResidual_def (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z w : EuclideanSpace ℝ (Fin q)) :
    shiftedResidual Ubar sbar z w = fun i ↦ sbar i + (Ubar *ᵥ (w - z).ofLp) i := by rfl

@[simp]
theorem shiftedResidual_apply (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z w : EuclideanSpace ℝ (Fin q)) (i : Fin m) :
    shiftedResidual Ubar sbar z w i = sbar i + (Ubar *ᵥ (w - z).ofLp) i := by rfl

@[simp]
theorem shiftedResidual_self (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) :
    shiftedResidual Ubar sbar z z = sbar := by
  ext i
  simp [shiftedResidual_apply, sub_self, Matrix.mulVec_zero]

/-- Frozen-linearization inner loop with per-step relaxation `relax t = η_{k,t}` starting from
`w^{k,0} = z`. -/
noncomputable def innerLoopRelaxed (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q))
    (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ)
    (depth : ℕ → ℕ) (relax : ℕ → ℝ) : ℕ → EuclideanSpace ℝ (Fin q)
  | 0 => z
  | t + 1 =>
    let w := innerLoopRelaxed Ubar sbar z select stepSize depth relax t
    let st := shiftedResidual Ubar sbar z w
    let idx := select t (posPart st)
    let U := blockMatrix Ubar idx
    let s := blockVec st idx
    let lam := dualPGD U s (stepSize t U) (depth t)
    w + relax t • primalDisp U lam

@[simp]
theorem innerLoopRelaxed_zero (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) :
    innerLoopRelaxed Ubar sbar z select stepSize depth relax 0 = z := by rfl

/-- Selected block index map `B_{k,t}` at inner step `t`. -/
noncomputable def innerStepIdx (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) (t : ℕ) :
    Fin b → Fin m :=
  select t (posPart (shiftedResidual Ubar sbar z
    (innerLoopRelaxed Ubar sbar z select stepSize depth relax t)))

/-- Definitional unfolding of `innerStepIdx`. -/
theorem innerStepIdx_def (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) (t : ℕ) :
    innerStepIdx Ubar sbar z select stepSize depth relax t =
      select t (posPart (shiftedResidual Ubar sbar z
        (innerLoopRelaxed Ubar sbar z select stepSize depth relax t))) := by rfl

/-- Selected block row matrix `U_{k,t}` at inner step `t`. -/
noncomputable def innerStepMatrix (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) (t : ℕ) :
    Matrix (Fin b) (Fin q) ℝ :=
  blockMatrix Ubar (innerStepIdx Ubar sbar z select stepSize depth relax t)

/-- Definitional unfolding of `innerStepMatrix`. -/
theorem innerStepMatrix_def (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) (t : ℕ) :
    innerStepMatrix Ubar sbar z select stepSize depth relax t =
      blockMatrix Ubar (innerStepIdx Ubar sbar z select stepSize depth relax t) := by rfl

/-- Selected block shifted residual vector `s_{k,t}` at inner step `t`. -/
noncomputable def innerStepResidual (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) (t : ℕ) :
    Fin b → ℝ :=
  blockVec (shiftedResidual Ubar sbar z
      (innerLoopRelaxed Ubar sbar z select stepSize depth relax t))
    (innerStepIdx Ubar sbar z select stepSize depth relax t)

/-- Definitional unfolding of `innerStepResidual`. -/
theorem innerStepResidual_def (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) (t : ℕ) :
    innerStepResidual Ubar sbar z select stepSize depth relax t =
      blockVec (shiftedResidual Ubar sbar z
          (innerLoopRelaxed Ubar sbar z select stepSize depth relax t))
        (innerStepIdx Ubar sbar z select stepSize depth relax t) := by rfl

/-- Dual PGD output `λ^{k,t}` at inner step `t`. -/
noncomputable def innerStepDual (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) (t : ℕ) :
    Fin b → ℝ :=
  let U := innerStepMatrix Ubar sbar z select stepSize depth relax t
  let s := innerStepResidual Ubar sbar z select stepSize depth relax t
  dualPGD U s (stepSize t U) (depth t)

/-- Definitional unfolding of `innerStepDual`. -/
theorem innerStepDual_def (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) (t : ℕ) :
    innerStepDual Ubar sbar z select stepSize depth relax t =
      dualPGD (innerStepMatrix Ubar sbar z select stepSize depth relax t)
        (innerStepResidual Ubar sbar z select stepSize depth relax t)
        (stepSize t (innerStepMatrix Ubar sbar z select stepSize depth relax t))
        (depth t) := by rfl

/-- Primal displacement `Δ^{k,t} = -U_{k,t}ᵀ λ^{k,t}` at inner step `t`. -/
noncomputable def innerStepDisp (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin q) :=
  primalDisp (innerStepMatrix Ubar sbar z select stepSize depth relax t)
    (innerStepDual Ubar sbar z select stepSize depth relax t)

/-- Definitional unfolding of `innerStepDisp`. -/
theorem innerStepDisp_def (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) (t : ℕ) :
    innerStepDisp Ubar sbar z select stepSize depth relax t =
      primalDisp (innerStepMatrix Ubar sbar z select stepSize depth relax t)
        (innerStepDual Ubar sbar z select stepSize depth relax t) := by rfl

theorem innerLoopRelaxed_succ (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) (t : ℕ) :
    innerLoopRelaxed Ubar sbar z select stepSize depth relax (t + 1) =
      innerLoopRelaxed Ubar sbar z select stepSize depth relax t +
        relax t • innerStepDisp Ubar sbar z select stepSize depth relax t := by rfl

/-- Per-step dual progress `c_{k,t} = 2 φ_{k,t}(λ^{k,t})`. -/
noncomputable def innerStepProgress (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) (t : ℕ) : ℝ :=
  dualProgress (innerStepMatrix Ubar sbar z select stepSize depth relax t)
    (innerStepResidual Ubar sbar z select stepSize depth relax t)
    (innerStepDual Ubar sbar z select stepSize depth relax t)

/-- Definitional unfolding of `innerStepProgress`. -/
theorem innerStepProgress_def (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) (t : ℕ) :
    innerStepProgress Ubar sbar z select stepSize depth relax t =
      dualProgress (innerStepMatrix Ubar sbar z select stepSize depth relax t)
        (innerStepResidual Ubar sbar z select stepSize depth relax t)
        (innerStepDual Ubar sbar z select stepSize depth relax t) := by rfl

/-- Total inner progress `C_k = ∑_{t < S} c_{k,t}` across `S` inner block corrections. -/
noncomputable def innerProgressSum (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) (S : ℕ) : ℝ :=
  ∑ t ∈ Finset.range S, innerStepProgress Ubar sbar z select stepSize depth relax t

/-- Definitional unfolding of `innerProgressSum`. -/
theorem innerProgressSum_def (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) (S : ℕ) :
    innerProgressSum Ubar sbar z select stepSize depth relax S =
      ∑ t ∈ Finset.range S, innerStepProgress Ubar sbar z select stepSize depth relax t := by rfl

/-- Full-step (`η = 1`) frozen-linearization inner loop `w^{k,t}`. -/
noncomputable def innerLoop (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (t : ℕ) :
    EuclideanSpace ℝ (Fin q) :=
  innerLoopRelaxed Ubar sbar z select stepSize depth (fun _ ↦ 1) t

/-- Definitional unfolding of `innerLoop`. -/
theorem innerLoop_def (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (t : ℕ) :
    innerLoop Ubar sbar z select stepSize depth t =
      innerLoopRelaxed Ubar sbar z select stepSize depth (fun _ ↦ 1) t := by rfl

@[simp]
theorem innerLoop_zero (Ubar : Matrix (Fin m) (Fin q) ℝ) (sbar : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) :
    innerLoop Ubar sbar z select stepSize depth 0 = z := by
  rw [innerLoop_def, innerLoopRelaxed_zero]

end InnerLoopDefs

section InnerComposition

variable {q m b : ℕ}

/-- Shifted affine residuals preserve containment: if `s̄_i + (Ū (z⋆ - z))_i ≤ 0` for all `i`,
then `z⋆ - w ∈ C_B(w)` for every selected block `idx` and any point `w`. -/
theorem shifted_containment_mem_blockPolyhedron {Ubar : Matrix (Fin m) (Fin q) ℝ}
    {sbar : Fin m → ℝ} {z w zStar : EuclideanSpace ℝ (Fin q)} (idx : Fin b → Fin m)
    (hcont : ∀ i, sbar i + (Ubar *ᵥ (zStar - z).ofLp) i ≤ 0) :
    zStar - w ∈ blockPolyhedron (blockMatrix Ubar idx)
      (blockVec (shiftedResidual Ubar sbar z w) idx) := by
  rw [mem_blockPolyhedron_iff]
  intro r
  have hrow : (blockMatrix Ubar idx *ᵥ (zStar - w).ofLp) r =
      (Ubar *ᵥ (zStar - w).ofLp) (idx r) := by
    simp [mulVec, dotProduct, blockMatrix_apply]
  have hadd : (Ubar *ᵥ (zStar - w).ofLp) (idx r) + (Ubar *ᵥ (w - z).ofLp) (idx r) =
      (Ubar *ᵥ (zStar - z).ofLp) (idx r) := by
    have hv : (zStar - w).ofLp + (w - z).ofLp = (zStar - z).ofLp := by
      ext k; change (zStar k - w k) + (w k - z k) = zStar k - z k; ring
    rw [← Pi.add_apply, ← Matrix.mulVec_add, hv]
  rw [hrow, blockVec_apply, shiftedResidual_apply]
  linarith [hcont (idx r)]

/-- Every inner step has nonnegative dual progress `c_{k,t} ≥ 0` under safe step sizes. -/
theorem innerStepProgress_nonneg [NeZero b] {Ubar : Matrix (Fin m) (Fin q) ℝ}
    {sbar : Fin m → ℝ} {z : EuclideanSpace ℝ (Fin q)}
    {select : ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ} {depth : ℕ → ℕ} {relax : ℕ → ℝ} {t : ℕ}
    (hsafe : let U := innerStepMatrix Ubar sbar z select stepSize depth relax t
      gramMatrix U ≠ 0 → 0 < stepSize t U ∧ stepSize t U < 2 / gramMaxEig U) :
    0 ≤ innerStepProgress Ubar sbar z select stepSize depth relax t := by
  rw [innerStepProgress_def, innerStepDual_def]
  set U := innerStepMatrix Ubar sbar z select stepSize depth relax t
  set s := innerStepResidual Ubar sbar z select stepSize depth relax t
  by_cases hG : gramMatrix U = 0
  · rw [dualPGD_of_gram_eq_zero hG, dualProgress_zero]
  · obtain ⟨hα₀, hα₂⟩ := hsafe hG
    have hρ : 0 < gramMaxEig U := gramMaxEig_pos_of_ne_zero hG
    have hmul : stepSize t U * gramMaxEig U ≤ 2 := ((lt_div_iff₀ hρ).mp hα₂).le
    exact dualProgress_dualPGD_nonneg U s hα₀ hmul (depth t)

/-- **Composition of inner corrections (relaxed variant, `app_a_theory.tex` L244)**: with
external relaxations `0 ≤ η_{k,t} ≤ 1` and safe PGD step sizes on nonzero blocks,
`‖w^{k,S} - z⋆‖^2 ≤ ‖z^k - z⋆‖^2 - ∑_{t < S} (η_{k,t} c_{k,t} + η_{k,t}(1-η_{k,t}) ‖Δ^{k,t}‖^2)`. -/
theorem inner_composition_relaxed_descent [NeZero b] {Ubar : Matrix (Fin m) (Fin q) ℝ}
    {sbar : Fin m → ℝ} {z zStar : EuclideanSpace ℝ (Fin q)}
    {select : ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ} {depth : ℕ → ℕ} {relax : ℕ → ℝ} (S : ℕ)
    (hcont : ∀ i, sbar i + (Ubar *ᵥ (zStar - z).ofLp) i ≤ 0)
    (hsafe : ∀ t < S, let U := innerStepMatrix Ubar sbar z select stepSize depth relax t
      gramMatrix U ≠ 0 → 0 < stepSize t U ∧ stepSize t U < 2 / gramMaxEig U)
    (hη : ∀ t < S, 0 ≤ relax t) :
    (∀ t < S, 0 ≤ innerStepProgress Ubar sbar z select stepSize depth relax t) ∧
    ‖innerLoopRelaxed Ubar sbar z select stepSize depth relax S - zStar‖ ^ 2 ≤
      ‖z - zStar‖ ^ 2 - ∑ t ∈ Finset.range S,
        (relax t * innerStepProgress Ubar sbar z select stepSize depth relax t +
          relax t * (1 - relax t) *
            ‖innerStepDisp Ubar sbar z select stepSize depth relax t‖ ^ 2) := by
  refine ⟨fun t ht ↦ innerStepProgress_nonneg (hsafe t ht), ?_⟩
  induction S with
  | zero => simp
  | succ S ih =>
    have hih := ih (fun t ht ↦ hsafe t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hη t (Nat.lt_succ_of_lt ht))
    rw [innerLoopRelaxed_succ, Finset.sum_range_succ]
    set w := innerLoopRelaxed Ubar sbar z select stepSize depth relax S
    set U := innerStepMatrix Ubar sbar z select stepSize depth relax S
    set s := innerStepResidual Ubar sbar z select stepSize depth relax S
    set lam := innerStepDual Ubar sbar z select stepSize depth relax S
    have hlam : ∀ j, 0 ≤ lam j := by
      intro j
      rw [show lam = innerStepDual Ubar sbar z select stepSize depth relax S from rfl,
        innerStepDual_def]
      exact dualPGD_nonneg U s (stepSize S U) (depth S) j
    have hpoly : zStar - w ∈ blockPolyhedron U s :=
      shifted_containment_mem_blockPolyhedron
        (innerStepIdx Ubar sbar z select stepSize depth relax S) hcont
    have hstep := norm_sq_add_smul_primalDisp_sub_le hlam (hη S (Nat.lt_succ_self S)) hpoly
    rw [show primalDisp U lam = innerStepDisp Ubar sbar z select stepSize depth relax S by
      rw [innerStepDisp_def]] at hstep
    have hprog : 2 * relax S * dualObj U s lam =
        relax S * innerStepProgress Ubar sbar z select stepSize depth relax S := by
      rw [innerStepProgress_def, dualProgress_def]
      ring
    linarith

/-- **Proposition `prop:inner-composition` (Composition of inner corrections)**:
under frozen linearization containment `s̄_i + (Ū (z⋆ - z))_i ≤ 0`, safe PGD step sizes
`0 < α_{k,t} < 2 / ρ_{k,t}` on nonzero blocks, and full updates `w^{k,t+1} = w^{k,t} + Δ^{k,t}`,
every `c_{k,t} ≥ 0` and `‖w^{k,S} - z⋆‖^2 ≤ ‖z^k - z⋆‖^2 - ∑_{t < S} c_{k,t}`. -/
theorem inner_composition_descent [NeZero b] {Ubar : Matrix (Fin m) (Fin q) ℝ}
    {sbar : Fin m → ℝ} {z zStar : EuclideanSpace ℝ (Fin q)}
    {select : ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ} {depth : ℕ → ℕ} (S : ℕ)
    (hcont : ∀ i, sbar i + (Ubar *ᵥ (zStar - z).ofLp) i ≤ 0)
    (hsafe : ∀ t < S, let U := innerStepMatrix Ubar sbar z select stepSize depth (fun _ ↦ 1) t
      gramMatrix U ≠ 0 → 0 < stepSize t U ∧ stepSize t U < 2 / gramMaxEig U) :
    (∀ t < S, 0 ≤ innerStepProgress Ubar sbar z select stepSize depth (fun _ ↦ 1) t) ∧
    ‖innerLoop Ubar sbar z select stepSize depth S - zStar‖ ^ 2 ≤
      ‖z - zStar‖ ^ 2 - innerProgressSum Ubar sbar z select stepSize depth (fun _ ↦ 1) S := by
  have h := inner_composition_relaxed_descent S hcont hsafe (fun _ _ ↦ zero_le_one)
  refine ⟨h.1, ?_⟩
  rw [innerLoop_def, innerProgressSum_def]
  simpa only [one_mul, sub_self, zero_mul, add_zero] using h.2

/-- Total inner progress satisfies `c_{k,0} ≤ C_k ≤ dist(z, Ω)^2` and decreases squared distance
to `Ω`: `dist(w^{k,S}, Ω)^2 ≤ dist(z, Ω)^2 - C_k ≤ dist(z, Ω)^2 - c_{k,0}` (`app_a_theory.tex`
L242). -/
theorem innerProgress_zero_le_sum_le_infDist_sq [NeZero b]
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ} {Ubar : Matrix (Fin m) (Fin q) ℝ}
    {sbar : Fin m → ℝ} {z : EuclideanSpace ℝ (Fin q)}
    {select : ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ} {depth : ℕ → ℕ} {S : ℕ} (hS : 1 ≤ S)
    (hne : (feasibleSet h).Nonempty)
    (hcont : ∀ zStar ∈ feasibleSet h, ∀ i, sbar i + (Ubar *ᵥ (zStar - z).ofLp) i ≤ 0)
    (hsafe : ∀ t < S, let U := innerStepMatrix Ubar sbar z select stepSize depth (fun _ ↦ 1) t
      gramMatrix U ≠ 0 → 0 < stepSize t U ∧ stepSize t U < 2 / gramMaxEig U) :
    let c0 := innerStepProgress Ubar sbar z select stepSize depth (fun _ ↦ 1) 0
    let C := innerProgressSum Ubar sbar z select stepSize depth (fun _ ↦ 1) S
    let wS := innerLoop Ubar sbar z select stepSize depth S
    c0 ≤ C ∧ C ≤ (Metric.infDist z (feasibleSet h)) ^ 2 ∧
    (Metric.infDist wS (feasibleSet h)) ^ 2 ≤ (Metric.infDist z (feasibleSet h)) ^ 2 - C := by
  dsimp only
  set c0 := innerStepProgress Ubar sbar z select stepSize depth (fun _ ↦ 1) 0
  set C := innerProgressSum Ubar sbar z select stepSize depth (fun _ ↦ 1) S
  set wS := innerLoop Ubar sbar z select stepSize depth S
  have hnonneg : ∀ t < S, 0 ≤ innerStepProgress Ubar sbar z select stepSize depth (fun _ ↦ 1) t :=
    fun t ht ↦ innerStepProgress_nonneg (hsafe t ht)
  have hc0_le_C : c0 ≤ C := by
    rw [show C = ∑ t ∈ Finset.range S,
      innerStepProgress Ubar sbar z select stepSize depth (fun _ ↦ 1) t from
        innerProgressSum_def _ _ _ _ _ _ _ _]
    exact Finset.single_le_sum (fun t ht ↦ hnonneg t (Finset.mem_range.mp ht))
      (Finset.mem_range.mpr hS)
  have hpt : ∀ zStar ∈ feasibleSet h, ‖wS - zStar‖ ^ 2 ≤ ‖z - zStar‖ ^ 2 - C := fun zStar hz ↦
    (inner_composition_descent S (hcont zStar hz) hsafe).2
  have hdist_le : ∀ zStar ∈ feasibleSet h,
      (Metric.infDist wS (feasibleSet h)) ^ 2 + C ≤ ‖z - zStar‖ ^ 2 := fun zStar hz ↦ by
    have hinf : Metric.infDist wS (feasibleSet h) ≤ ‖wS - zStar‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hz
    have hsq : (Metric.infDist wS (feasibleSet h)) ^ 2 ≤ ‖wS - zStar‖ ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg hinf 2
    linarith [hpt zStar hz]
  have hC_and_d : (Metric.infDist wS (feasibleSet h)) ^ 2 + C ≤
      (Metric.infDist z (feasibleSet h)) ^ 2 := by
    have hsqrt : Real.sqrt ((Metric.infDist wS (feasibleSet h)) ^ 2 + C) ≤
        Metric.infDist z (feasibleSet h) := by
      refine (Metric.le_infDist hne).mpr fun zStar hz ↦ ?_
      rw [dist_eq_norm]
      calc
        Real.sqrt ((Metric.infDist wS (feasibleSet h)) ^ 2 + C)
            ≤ Real.sqrt (‖z - zStar‖ ^ 2) := Real.sqrt_le_sqrt (hdist_le zStar hz)
        _ = ‖z - zStar‖ := Real.sqrt_sq (norm_nonneg _)
    have hnn : 0 ≤ (Metric.infDist wS (feasibleSet h)) ^ 2 + C := by
      have hC0 : 0 ≤ C := (hnonneg 0 hS).trans hc0_le_C
      positivity
    calc
      (Metric.infDist wS (feasibleSet h)) ^ 2 + C
          = (Real.sqrt ((Metric.infDist wS (feasibleSet h)) ^ 2 + C)) ^ 2 :=
            (Real.sq_sqrt hnn).symm
      _ ≤ (Metric.infDist z (feasibleSet h)) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  refine ⟨hc0_le_C, ?_, by linarith⟩
  nlinarith [sq_nonneg (Metric.infDist wS (feasibleSet h))]

end InnerComposition

section OuterIterAndAlgorithm

variable {q m b : ℕ}

/-- One complete outer correction `𝒯(z)` forming the normalized linearization at `z` and running
`S` full-step inner block corrections under that frozen linearization. -/
noncomputable def outerStep (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (S : ℕ)
    (z : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  innerLoop (fullRowMatrix ε (fun i ↦ a i z)) (fullResidual ε h (fun i ↦ a i z) z) z
    select stepSize depth S

/-- Definitional unfolding of `outerStep`. -/
theorem outerStep_def (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (S : ℕ)
    (z : EuclideanSpace ℝ (Fin q)) :
    outerStep ε h a select stepSize depth S z =
      innerLoop (fullRowMatrix ε (fun i ↦ a i z)) (fullResidual ε h (fun i ↦ a i z) z) z
        select stepSize depth S := by rfl

/-- Outer iterate sequence `z^k` allowing per-outer-step selection, step-size, depth, and inner-
step-count schedules. -/
noncomputable def outerIter (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ)
    (depth : ℕ → ℕ → ℕ) (S : ℕ → ℕ) (z0 : EuclideanSpace ℝ (Fin q)) :
    ℕ → EuclideanSpace ℝ (Fin q)
  | 0 => z0
  | k + 1 => outerStep ε h a (select k) (stepSize k) (depth k) (S k)
      (outerIter ε h a select stepSize depth S z0 k)

@[simp]
theorem outerIter_zero (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ)
    (depth : ℕ → ℕ → ℕ) (S : ℕ → ℕ) (z0 : EuclideanSpace ℝ (Fin q)) :
    outerIter ε h a select stepSize depth S z0 0 = z0 := by rfl

@[simp]
theorem outerIter_succ (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ)
    (depth : ℕ → ℕ → ℕ) (S : ℕ → ℕ) (z0 : EuclideanSpace ℝ (Fin q)) (k : ℕ) :
    outerIter ε h a select stepSize depth S z0 (k + 1) =
      outerStep ε h a (select k) (stepSize k) (depth k) (S k)
        (outerIter ε h a select stepSize depth S z0 k) := by rfl

/-- Constant-schedule `outerIter` equals `Function.iterate` of `outerStep`. -/
theorem outerIter_const_eq_iterate (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (S : ℕ)
    (z0 : EuclideanSpace ℝ (Fin q)) (k : ℕ) :
    outerIter ε h a (fun _ ↦ select) (fun _ ↦ stepSize) (fun _ ↦ depth) (fun _ ↦ S) z0 k =
      (outerStep ε h a select stepSize depth S)^[k] z0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [outerIter_succ, ih, Function.iterate_succ_apply']

/-- Containment of full normalized rows at `z` whenever `a i ∈ ∂h_i(z)`. -/
theorem fullRowMatrix_containment {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q)} {z zStar : EuclideanSpace ℝ (Fin q)} (ε : ℝ)
    (hsub : ∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z) (hzStar : zStar ∈ feasibleSet h)
    (i : Fin m) :
    fullResidual ε h a z i + (fullRowMatrix ε a *ᵥ (zStar - z).ofLp) i ≤ 0 := by
  have hdot : (fullRowMatrix ε a *ᵥ (zStar - z).ofLp) i =
      ⟪normalizedRow ε (a i), zStar - z⟫_ℝ := by
    simp only [mulVec, dotProduct, fullRowMatrix_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, mul_comm]
  rw [hdot, fullResidual_apply]
  exact normalizedResidual_add_inner_le_zero ε (hsub i) hzStar

/-- Native-coordinate constraint violation `v(x, y) = max{‖C y - d‖_∞, max_i [g_i(y)]_+}`
(`04_method.tex` L97, `app_c_oracles.tex` L73). -/
def nativeViolation {p n m : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (d : Fin p → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let eqViol : ℝ :=
    if hp : (Finset.univ : Finset (Fin p)).Nonempty then
      Finset.univ.sup' hp (fun j : Fin p ↦ |(C *ᵥ y.ofLp) j - d j|)
    else 0
  max eqViol (maxViolation g y)

/-- Definitional unfolding of `nativeViolation`. -/
theorem nativeViolation_def {p n m : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (d : Fin p → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    nativeViolation C d g y =
      max (if hp : (Finset.univ : Finset (Fin p)).Nonempty then
          Finset.univ.sup' hp (fun j : Fin p ↦ |(C *ᵥ y.ofLp) j - d j|)
        else 0) (maxViolation g y) := by rfl

theorem nativeViolation_eq_maxViolation_of_eq {p n m : ℕ} {C : Matrix (Fin p) (Fin n) ℝ}
    {d : Fin p → ℝ} (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hCy : C *ᵥ y.ofLp = d) :
    nativeViolation C d g y = maxViolation g y := by
  rw [nativeViolation_def]
  have heq0 : (if hp : (Finset.univ : Finset (Fin p)).Nonempty then
      Finset.univ.sup' hp (fun j : Fin p ↦ |(C *ᵥ y.ofLp) j - d j|) else 0) = 0 := by
    split_ifs with hp
    · apply le_antisymm
      · refine Finset.sup'_le hp _ fun j _ ↦ ?_
        rw [congrFun hCy j, sub_self, abs_zero]
      · rcases hp with ⟨j, hj⟩
        exact (abs_nonneg _).trans (Finset.le_sup' (fun k ↦ |(C *ᵥ y.ofLp) k - d k|) hj)
    · rfl
  rw [heq0, max_eq_right (maxViolation_nonneg g y)]

/-- Recursive outer loop of Algorithm 1 (`alg:layer`) with early stopping on `r ≤ tol` or reaching
outer cap `K`. -/
noncomputable def convexSKMRepairLoop {p n q m b : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (d : Fin p → ℝ)
    (yEq : EuclideanSpace ℝ (Fin n)) (N : Matrix (Fin n) (Fin q) ℝ) (R : Matrix (Fin q) (Fin n) ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (aOrig : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε_norm : ℝ) (hb : b ≤ m) (stepSize : Matrix (Fin b) (Fin n) ℝ → ℝ)
    (S T : ℕ) (tol : ℝ) : ℕ → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) × ℝ × Prop
  | 0, ν =>
    let y := liftCoord yEq N (WithLp.toLp 2 (R *ᵥ ν.ofLp))
    let r := nativeViolation C d g y
    (y, r, r ≤ tol)
  | k + 1, ν =>
    let y := liftCoord yEq N (WithLp.toLp 2 (R *ᵥ ν.ofLp))
    let r := nativeViolation C d g y
    if r ≤ tol then
      (y, r, True)
    else
      let hTilde : Fin m → EuclideanSpace ℝ (Fin n) → ℝ :=
        fun i u ↦ g i (liftCoord yEq N (WithLp.toLp 2 (R *ᵥ u.ofLp)))
      let aTilde : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun i u ↦ WithLp.toLp 2
          (Rᵀ *ᵥ (Nᵀ *ᵥ (aOrig i (liftCoord yEq N (WithLp.toLp 2 (R *ᵥ u.ofLp)))).ofLp))
      let νNext := outerStep ε_norm hTilde aTilde (fun _ δ ↦ topBSelection δ hb)
        (fun _ U ↦ stepSize U) (fun _ ↦ T) S ν
      convexSKMRepairLoop C d yEq N R g aOrig ε_norm hb stepSize S T tol k νNext

/-- **Algorithm 1 (`\label{alg:layer}`, Convex-SKM-Net repair with prescribed mobility)**:
initializes `R = Nᵀ P^{1/2}` and `ν = 0`, runs up to `K` outer iterations with `S` inner top-`b`
block corrections and dual depth `T`, and returns `(y, r, r ≤ tol)`. -/
noncomputable def convexSKMRepair {p n q m b : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (d : Fin p → ℝ)
    (yEq : EuclideanSpace ℝ (Fin n)) (N : Matrix (Fin n) (Fin q) ℝ) (mob : Fin n → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (aOrig : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε_norm : ℝ) (hb : b ≤ m) (stepSize : Matrix (Fin b) (Fin n) ℝ → ℝ)
    (K S T : ℕ) (tol : ℝ) : EuclideanSpace ℝ (Fin n) × ℝ × Prop :=
  convexSKMRepairLoop C d yEq N (rectFactor N mob) g aOrig ε_norm hb stepSize S T tol K 0

/-- Definitional unfolding of `convexSKMRepair`. -/
theorem convexSKMRepair_def {p n q m b : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (d : Fin p → ℝ)
    (yEq : EuclideanSpace ℝ (Fin n)) (N : Matrix (Fin n) (Fin q) ℝ) (mob : Fin n → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (aOrig : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε_norm : ℝ) (hb : b ≤ m) (stepSize : Matrix (Fin b) (Fin n) ℝ → ℝ)
    (K S T : ℕ) (tol : ℝ) :
    convexSKMRepair C d yEq N mob g aOrig ε_norm hb stepSize K S T tol =
      convexSKMRepairLoop C d yEq N (rectFactor N mob) g aOrig ε_norm hb stepSize S T tol K 0 := by
  rfl

private lemma convexSKMRepairLoop_spec {p n q m b : ℕ}
    {C : Matrix (Fin p) (Fin n) ℝ} {d : Fin p → ℝ}
    {yEq : EuclideanSpace ℝ (Fin n)} {N : Matrix (Fin n) (Fin q) ℝ}
    (R : Matrix (Fin q) (Fin n) ℝ)
    (hyEq : C *ᵥ yEq.ofLp = d) (hCN : C * N = 0)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (aOrig : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε_norm : ℝ) (hb : b ≤ m) (stepSize : Matrix (Fin b) (Fin n) ℝ → ℝ)
    (S T : ℕ) (tol : ℝ) (K : ℕ) (ν : EuclideanSpace ℝ (Fin n)) :
    let out := convexSKMRepairLoop C d yEq N R g aOrig ε_norm hb stepSize S T tol K ν
    C *ᵥ out.1.ofLp = d ∧ out.2.1 = nativeViolation C d g out.1 ∧
      (out.2.2 ↔ out.2.1 ≤ tol) := by
  induction K generalizing ν with
  | zero =>
    dsimp only [convexSKMRepairLoop]
    exact ⟨mulVec_liftCoord_eq hyEq hCN _, rfl, Iff.rfl⟩
  | succ K ih =>
    dsimp only [convexSKMRepairLoop]
    split_ifs with hr
    · exact ⟨mulVec_liftCoord_eq hyEq hCN _, rfl, by simp [hr]⟩
    · exact ih _

/-- Every output `(y, r, ok)` of Algorithm 1 (`convexSKMRepair`) satisfies the affine equality
constraints `C y = d`, reports the exact native violation `r = v(x, y)`, and sets `ok ↔ r ≤ tol`. -/
theorem convexSKMRepair_eq_feasible_and_status {p n q m b : ℕ}
    {C : Matrix (Fin p) (Fin n) ℝ} {d : Fin p → ℝ}
    {yEq : EuclideanSpace ℝ (Fin n)} {N : Matrix (Fin n) (Fin q) ℝ} (mob : Fin n → ℝ)
    (hyEq : C *ᵥ yEq.ofLp = d) (hCN : C * N = 0)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (aOrig : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε_norm : ℝ) (hb : b ≤ m) (stepSize : Matrix (Fin b) (Fin n) ℝ → ℝ)
    (K S T : ℕ) (tol : ℝ) :
    let out := convexSKMRepair C d yEq N mob g aOrig ε_norm hb stepSize K S T tol
    C *ᵥ out.1.ofLp = d ∧ out.2.1 = nativeViolation C d g out.1 ∧
      (out.2.2 ↔ out.2.1 ≤ tol) := by
  rw [convexSKMRepair_def]
  exact convexSKMRepairLoop_spec (rectFactor N mob) hyEq hCN g aOrig ε_norm hb stepSize S T tol K 0

/-- Column-scaling Jacobian identity for mobility-transformed coordinates (`app_b_training.tex`
L218): `J N R = (J N Nᵀ) P^{1/2}` for `R = Nᵀ P^{1/2}`, avoiding explicit formation or Cholesky
factorization of `P_z = Nᵀ P N`. -/
theorem mul_rectFactor_eq {m n q : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin q) ℝ)
    (mob : Fin n → ℝ) :
    J * N * rectFactor N mob = (J * N * Nᵀ) * Matrix.diagonal (fun j ↦ Real.sqrt (mob j)) := by
  rw [rectFactor_def]
  simp only [Matrix.mul_assoc]

/-- Vector-level column-scaling identity `Rᵀ (Nᵀ a) = P^{1/2} (N Nᵀ a)` used at each outer step
of Algorithm 1 (`convexSKMRepairLoop`, `app_b_training.tex` L218). -/
theorem rectFactor_transpose_mulVec_transpose {n q : ℕ} (N : Matrix (Fin n) (Fin q) ℝ)
    (mob v : Fin n → ℝ) :
    (rectFactor N mob)ᵀ *ᵥ (Nᵀ *ᵥ v) =
      Matrix.diagonal (fun j ↦ Real.sqrt (mob j)) *ᵥ ((N * Nᵀ) *ᵥ v) := by
  rw [rectFactor_def, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]

/-- The mobility-lifted objective `ν ↦ g (y_eq + N (R ν))` preserves convexity on `ℝ^n`. -/
theorem convexOn_liftCoord_rect {n q : ℕ} (yEq : EuclideanSpace ℝ (Fin n))
    (N : Matrix (Fin n) (Fin q) ℝ) (R : Matrix (Fin q) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin n) ↦
      g (liftCoord yEq N (WithLp.toLp 2 (R *ᵥ u.ofLp)))) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ c d hc hd hcd ↦ ?_⟩
  have hlift : liftCoord yEq N (WithLp.toLp 2 (R *ᵥ (c • u₁ + d • u₂).ofLp)) =
      c • liftCoord yEq N (WithLp.toLp 2 (R *ᵥ u₁.ofLp)) +
        d • liftCoord yEq N (WithLp.toLp 2 (R *ᵥ u₂.ofLp)) := by
    ext j
    have hy : c * yEq j + d * yEq j = yEq j := by rw [← add_mul, hcd, one_mul]
    simp only [liftCoord_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change yEq j + (N *ᵥ (R *ᵥ (c • u₁.ofLp + d • u₂.ofLp))) j =
      c * (yEq j + (N *ᵥ (R *ᵥ u₁.ofLp)) j) + d * (yEq j + (N *ᵥ (R *ᵥ u₂.ofLp)) j)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  dsimp only
  rw [hlift]
  exact hg.2 (Set.mem_univ _) (Set.mem_univ _) hc hd hcd

/-- Subgradient soundness for `convexSKMRepairLoop`'s `aTilde`: if
`aOrig ∈ ∂g(y_eq + N (R ν))`, then `Rᵀ Nᵀ aOrig ∈ ∂(ν ↦ g(y_eq + N (R ν)))(ν)`. -/
theorem mem_hilbertSubdiff_liftCoord_rect {n q : ℕ} (yEq : EuclideanSpace ℝ (Fin n))
    (N : Matrix (Fin n) (Fin q) ℝ) (R : Matrix (Fin q) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {aOrig : EuclideanSpace ℝ (Fin n)}
    (ha : aOrig ∈ Optimization.hilbertSubdiff g (liftCoord yEq N (WithLp.toLp 2 (R *ᵥ u.ofLp)))) :
    WithLp.toLp 2 (Rᵀ *ᵥ (Nᵀ *ᵥ aOrig.ofLp)) ∈
      Optimization.hilbertSubdiff (fun ν : EuclideanSpace ℝ (Fin n) ↦
        g (liftCoord yEq N (WithLp.toLp 2 (R *ᵥ ν.ofLp)))) u := by
  have hred := mem_hilbertSubdiff_reducedConstraint (yEq := yEq) (N := N) ha
  rw [Optimization.mem_hilbertSubdiff_iff] at hred ⊢
  intro u'
  have hstep := hred (WithLp.toLp 2 (R *ᵥ u'.ofLp))
  have hinner : ⟪WithLp.toLp 2 (Rᵀ *ᵥ (Nᵀ *ᵥ aOrig.ofLp)), u' - u⟫_ℝ =
      ⟪WithLp.toLp 2 (Nᵀ *ᵥ aOrig.ofLp),
        WithLp.toLp 2 (R *ᵥ u'.ofLp) - WithLp.toLp 2 (R *ᵥ u.ofLp)⟫_ℝ := by
    have hdiff : (WithLp.toLp 2 (R *ᵥ u'.ofLp) : EuclideanSpace ℝ (Fin q)) -
        WithLp.toLp 2 (R *ᵥ u.ofLp) = WithLp.toLp 2 (R *ᵥ (u' - u).ofLp) := by
      ext j
      change (R *ᵥ u'.ofLp) j - (R *ᵥ u.ofLp) j = (R *ᵥ (u'.ofLp - u.ofLp)) j
      rw [Matrix.mulVec_sub, Pi.sub_apply]
    rw [hdiff]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    calc ∑ j : Fin n, (u' - u).ofLp j * (Rᵀ *ᵥ (Nᵀ *ᵥ aOrig.ofLp)) j
        = (Rᵀ *ᵥ (Nᵀ *ᵥ aOrig.ofLp)) ⬝ᵥ (u' - u).ofLp :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = (Nᵀ *ᵥ aOrig.ofLp) ⬝ᵥ (R *ᵥ (u' - u).ofLp) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      _ = ∑ j : Fin q, (R *ᵥ (u' - u).ofLp) j * (Nᵀ *ᵥ aOrig.ofLp) j :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simpa only [reducedConstraint_apply, hinner] using hstep

/-- Surjectivity of `ν ↦ y_eq + N (R ν)` onto `{y | C y = d}` when `N` spans `ker C` with
`Nᵀ N = I_q` and `mob > 0`: any native-feasible point `yStar` lifts to a feasible point of
`hTilde` in `convexSKMRepair`. -/
theorem exists_mem_feasibleSet_liftCoord_rect {p n q m : ℕ}
    {C : Matrix (Fin p) (Fin n) ℝ} {d : Fin p → ℝ}
    {yEq : EuclideanSpace ℝ (Fin n)} {N : Matrix (Fin n) (Fin q) ℝ} {mob : Fin n → ℝ}
    (hyEq : C *ᵥ yEq.ofLp = d) (hN : Nᵀ * N = 1)
    (hker : ∀ v : Fin n → ℝ, C *ᵥ v = 0 → ∃ z : Fin q → ℝ, N *ᵥ z = v)
    (hmob : ∀ j, 0 < mob j)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {yStar : EuclideanSpace ℝ (Fin n)}
    (hyStar_eq : C *ᵥ yStar.ofLp = d) (hyStar_ineq : ∀ i, g i yStar ≤ 0) :
    ∃ νStar : EuclideanSpace ℝ (Fin n),
      liftCoord yEq N (WithLp.toLp 2 (rectFactor N mob *ᵥ νStar.ofLp)) = yStar ∧
      νStar ∈ feasibleSet (fun i (u : EuclideanSpace ℝ (Fin n)) ↦
        g i (liftCoord yEq N (WithLp.toLp 2 (rectFactor N mob *ᵥ u.ofLp)))) := by
  have hCdiff : C *ᵥ (yStar.ofLp - yEq.ofLp) = 0 := by
    rw [Matrix.mulVec_sub, hyStar_eq, hyEq, sub_self]
  obtain ⟨zStar, hzStar⟩ := hker (yStar.ofLp - yEq.ofLp) hCdiff
  have hPz : (reducedMobility N mob).PosDef := reducedMobility_posDef hN hmob
  have hR : rectFactor N mob * (rectFactor N mob)ᵀ = reducedMobility N mob :=
    rectFactor_mul_transpose N fun j ↦ (hmob j).le
  set νStar : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (minNormRepVec (rectFactor N mob) (reducedMobility N mob) zStar)
  have hRν : rectFactor N mob *ᵥ νStar.ofLp = zStar := mulVec_minNormRepVec hR hPz zStar
  have hlift : liftCoord yEq N (WithLp.toLp 2 (rectFactor N mob *ᵥ νStar.ofLp)) = yStar := by
    ext j
    rw [liftCoord_apply]
    change yEq j + (N *ᵥ (rectFactor N mob *ᵥ νStar.ofLp)) j = yStar j
    rw [hRν]
    have hdiff_j := congrFun hzStar j
    rw [Pi.sub_apply] at hdiff_j
    change yEq j + (N *ᵥ zStar) j = yStar j
    rw [hdiff_j]
    ring
  refine ⟨νStar, hlift, mem_feasibleSet_iff.mpr fun i ↦ ?_⟩
  dsimp only
  rw [hlift]
  exact hyStar_ineq i

end OuterIterAndAlgorithm

section TopBCapture

variable {q m b : ℕ}

/-- Number of strictly positive normalized violation scores `p = #{i | δ_i > 0}`. -/
noncomputable def posScoreCount (δ : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ 0 < δ i).card

/-- Definitional unfolding of `posScoreCount`. -/
theorem posScoreCount_def (δ : Fin m → ℝ) :
    posScoreCount δ = (Finset.univ.filter fun i : Fin m ↦ 0 < δ i).card := by rfl

/-- **Sharp top-`b` energy capture (`app_a_theory.tex` L308)**: if `p_k = posScoreCount δ > 0`
and `idx : Fin b → Fin m` selects the `b` largest nonnegative scores `δ_i`, then
`∑_{r : Fin b} δ(idx r)^2 ≥ min(1, b / p_k) * ∑_i δ_i^2`. -/
theorem topB_sq_sum_ge_min_div_posCount {δ : Fin m → ℝ} {idx : Fin b → Fin m}
    (hδ : ∀ i, 0 ≤ δ i) (htop : IsTopBSelection δ idx) (hp : 0 < posScoreCount δ) :
    min (1 : ℝ) ((b : ℝ) / (posScoreCount δ : ℝ)) * (∑ i : Fin m, (δ i) ^ 2) ≤
      ∑ r : Fin b, (δ (idx r)) ^ 2 := by
  classical
  rw [isTopBSelection_def] at htop
  set B : Finset (Fin m) := Finset.univ.image idx
  set P : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ 0 < δ i)
  have hBcard : B.card = b := by
    rw [Finset.card_image_of_injective _ htop.1, Finset.card_univ, Fintype.card_fin]
  have hsumB : ∑ r : Fin b, (δ (idx r)) ^ 2 = ∑ i ∈ B, (δ i) ^ 2 :=
    (Finset.sum_image (f := fun i ↦ (δ i) ^ 2) fun x _ y _ hxy ↦ htop.1 hxy).symm
  have hsumP : ∑ i : Fin m, (δ i) ^ 2 = ∑ i ∈ P, (δ i) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ P)]
    intro i _ hiP
    have hle : δ i ≤ 0 := by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiP
      exact hiP
    rw [le_antisymm hle (hδ i), zero_pow (by norm_num)]
  have hp_eq : posScoreCount δ = P.card := by
    rw [posScoreCount_def]
  rw [hsumB, hsumP, hp_eq]
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by
    rw [← hp_eq]; exact Nat.cast_pos.mpr hp
  by_cases hpb : P.card ≤ b
  · have hsub : P ⊆ B := by
      intro j hjP
      by_contra hjB
      have hcard_lt : (B ∩ P).card < B.card := by
        have h1 : (B ∩ P).card < P.card := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.inter_subset_right, fun heq ↦ hjB ?_⟩
          have : j ∈ B ∩ P := heq.symm ▸ hjP
          exact (Finset.mem_inter.mp this).1
        omega
      have hnonempty : (B \ P).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hBP : B ⊆ P := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hinter : (B ∩ P).card = B.card := congrArg Finset.card (Finset.inter_eq_left.mpr hBP)
        omega
      rcases hnonempty with ⟨i, hi⟩
      rw [Finset.mem_sdiff] at hi
      rcases Finset.mem_image.mp hi.1 with ⟨r, _, rfl⟩
      have hnotrange : j ∉ Set.range idx := by
        rintro ⟨r', rfl⟩
        exact hjB (Finset.mem_image_of_mem idx (Finset.mem_univ r'))
      have hle := htop.2 r j hnotrange
      have hpos_j : 0 < δ j := (Finset.mem_filter.mp hjP).2
      have hnonpos_i : δ (idx r) ≤ 0 := by
        have hnotP := hi.2
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotP
        exact hnotP
      linarith
    have hle1 : min (1 : ℝ) ((b : ℝ) / (P.card : ℝ)) ≤ 1 := min_le_left _ _
    have hsum_le : ∑ i ∈ P, (δ i) ^ 2 ≤ ∑ i ∈ B, (δ i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hnn : 0 ≤ ∑ i ∈ P, (δ i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact (mul_le_of_le_one_left hnn hle1).trans hsum_le
  · push Not at hpb
    have hBsubP : B ⊆ P := by
      intro i hiB
      by_contra hiP
      have hnonpos_i : δ i ≤ 0 := by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiP
        exact hiP
      have hnonempty : (P \ B).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        omega
      rcases hnonempty with ⟨j, hj⟩
      rw [Finset.mem_sdiff] at hj
      rcases Finset.mem_image.mp hiB with ⟨r, _, rfl⟩
      have hnotrange : j ∉ Set.range idx := by
        rintro ⟨r', rfl⟩
        exact hj.2 (Finset.mem_image_of_mem idx (Finset.mem_univ r'))
      have hle := htop.2 r j hnotrange
      have hpos_j : 0 < δ j := (Finset.mem_filter.mp hj.1).2
      linarith
    have hpair : ∀ i ∈ B, ∀ j ∈ P \ B, (δ j) ^ 2 ≤ (δ i) ^ 2 := by
      intro i hiB j hj
      rcases Finset.mem_image.mp hiB with ⟨r, _, rfl⟩
      have hnotrange : j ∉ Set.range idx := by
        rintro ⟨r', rfl⟩
        exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_image_of_mem idx (Finset.mem_univ r'))
      exact pow_le_pow_left₀ (hδ j) (htop.2 r j hnotrange) 2
    have hdouble : (B.card : ℝ) * ∑ j ∈ P \ B, (δ j) ^ 2 ≤
        ((P \ B).card : ℝ) * ∑ i ∈ B, (δ i) ^ 2 := by
      calc
        (B.card : ℝ) * ∑ j ∈ P \ B, (δ j) ^ 2
            = ∑ _i ∈ B, ∑ j ∈ P \ B, (δ j) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ B, ∑ _j ∈ P \ B, (δ i) ^ 2 := by
              refine Finset.sum_le_sum fun i hiB ↦ Finset.sum_le_sum fun j hj ↦ hpair i hiB j hj
        _ = ((P \ B).card : ℝ) * ∑ i ∈ B, (δ i) ^ 2 := by
              simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hsplit : ∑ i ∈ P, (δ i) ^ 2 = ∑ i ∈ B, (δ i) ^ 2 + ∑ j ∈ P \ B, (δ j) ^ 2 :=
      (Finset.sum_sdiff hBsubP).symm.trans (add_comm _ _)
    have hcards : (P \ B).card + B.card = P.card := Finset.card_sdiff_add_card_eq_card hBsubP
    have hcards_real : ((P \ B).card : ℝ) + (b : ℝ) = (P.card : ℝ) := by
      rw [← hBcard]; exact_mod_cast hcards
    have hmain : (b : ℝ) * ∑ i ∈ P, (δ i) ^ 2 ≤ (P.card : ℝ) * ∑ i ∈ B, (δ i) ^ 2 := by
      rw [hBcard] at hdouble
      have h1 : (b : ℝ) * ∑ i ∈ P, (δ i) ^ 2 =
          (b : ℝ) * ∑ i ∈ B, (δ i) ^ 2 + (b : ℝ) * ∑ j ∈ P \ B, (δ j) ^ 2 := by
        rw [hsplit, mul_add]
      have h2 : (P.card : ℝ) * ∑ i ∈ B, (δ i) ^ 2 =
          (b : ℝ) * ∑ i ∈ B, (δ i) ^ 2 + ((P \ B).card : ℝ) * ∑ i ∈ B, (δ i) ^ 2 := by
        rw [← hcards_real, add_mul, add_comm]
      linarith
    have hdiv : ((b : ℝ) / (P.card : ℝ)) * ∑ i ∈ P, (δ i) ^ 2 ≤ ∑ i ∈ B, (δ i) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hPpos]
      exact hmain.trans_eq (mul_comm _ _)
    have hmin_le : min (1 : ℝ) ((b : ℝ) / (P.card : ℝ)) ≤ (b : ℝ) / (P.card : ℝ) :=
      min_le_right _ _
    have hnn : 0 ≤ ∑ i ∈ P, (δ i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact (mul_le_mul_of_nonneg_right hmin_le hnn).trans hdiv

/-- **Uniform top-`b` energy capture**: for any nonnegative scores `δ : Fin m → ℝ` and top-`b`
selection `idx : Fin b → Fin m`, `∑_{r : Fin b} δ(idx r)^2 ≥ (b / m) ∑_i δ_i^2`. -/
theorem topB_sq_sum_ge_div_card [NeZero m] {δ : Fin m → ℝ} {idx : Fin b → Fin m}
    (hδ : ∀ i, 0 ≤ δ i) (htop : IsTopBSelection δ idx) :
    ((b : ℝ) / (m : ℝ)) * (∑ i : Fin m, (δ i) ^ 2) ≤ ∑ r : Fin b, (δ (idx r)) ^ 2 := by
  by_cases hp : 0 < posScoreCount δ
  · have hsharp := topB_sq_sum_ge_min_div_posCount hδ htop hp
    have hp_le_m : posScoreCount δ ≤ m := by
      rw [posScoreCount_def]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    have hb_le_m : b ≤ m := by
      have hinj := Fintype.card_le_of_injective idx ((isTopBSelection_def _ _).mp htop).1
      simpa only [Fintype.card_fin] using hinj
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    have hp_pos : (0 : ℝ) < (posScoreCount δ : ℝ) := Nat.cast_pos.mpr hp
    have hbm_le_min : (b : ℝ) / (m : ℝ) ≤ min (1 : ℝ) ((b : ℝ) / (posScoreCount δ : ℝ)) := by
      refine le_min ?_ ?_
      · exact (div_le_one hm_pos).mpr (Nat.cast_le.mpr hb_le_m)
      · exact div_le_div_of_nonneg_left (Nat.cast_nonneg b) hp_pos (Nat.cast_le.mpr hp_le_m)
    have hnn : 0 ≤ ∑ i : Fin m, (δ i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact (mul_le_mul_of_nonneg_right hbm_le_min hnn).trans hsharp
  · have hzero : ∀ i : Fin m, δ i = 0 := fun i ↦ by
      by_contra hne
      have hpos : 0 < δ i := lt_of_le_of_ne (hδ i) (Ne.symm hne)
      have hcard : 0 < posScoreCount δ := by
        rw [posScoreCount_def]
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩⟩
      exact hp hcard
    simp [hzero]

/-- At `t = 0`, the block energy of the first inner step equals the sum of squared selected
normalized violations at `z`. -/
theorem firstBlock_energy_eq_sum_sq (ε : ℝ) (h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q))
    (select : ℕ → (Fin m → ℝ) → (Fin b → Fin m))
    (stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ) (depth : ℕ → ℕ) (relax : ℕ → ℝ) :
    let Ubar := fullRowMatrix ε a
    let sbar := fullResidual ε h a z
    let idx := innerStepIdx Ubar sbar z select stepSize depth relax 0
    blockEnergy (innerStepResidual Ubar sbar z select stepSize depth relax 0) =
      ∑ r : Fin b, (normViolation ε h a z (idx r)) ^ 2 := by
  dsimp only
  rw [blockEnergy_eq_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [innerStepResidual_def, innerLoopRelaxed_zero, shiftedResidual_self, blockVec_apply,
    fullResidual_apply, normViolation_def]

end TopBCapture

section FixedPointsAndInvariance

variable {q m b : ℕ}

/-- If `s̄ ≤ 0` and all step sizes are nonnegative, every inner iterate remains fixed at `z`. -/
theorem innerLoop_eq_self_of_nonpos {Ubar : Matrix (Fin m) (Fin q) ℝ} {sbar : Fin m → ℝ}
    {z : EuclideanSpace ℝ (Fin q)} {select : ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ} {depth : ℕ → ℕ}
    (hsbar : ∀ i, sbar i ≤ 0)
    (hstep : ∀ t, 0 ≤ stepSize t (innerStepMatrix Ubar sbar z select stepSize depth (fun _ ↦ 1) t))
    (S : ℕ) :
    innerLoop Ubar sbar z select stepSize depth S = z := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [innerLoop_def, innerLoopRelaxed_succ, one_smul]
    have hw : innerLoopRelaxed Ubar sbar z select stepSize depth (fun _ ↦ 1) S = z := by
      rwa [← innerLoop_def]
    have hE0 : blockEnergy (innerStepResidual Ubar sbar z select stepSize depth (fun _ ↦ 1) S) =
        0 := by
      rw [blockEnergy_eq_zero_iff]
      intro r
      rw [innerStepResidual_def, hw, shiftedResidual_self, blockVec_apply]
      exact hsbar _
    have hlam0 : innerStepDual Ubar sbar z select stepSize depth (fun _ ↦ 1) S = 0 := by
      rw [innerStepDual_def]
      exact dualPGD_eq_zero_of_energy_eq_zero _ (hstep S) hE0 (depth S)
    rw [innerStepDisp_def, hlam0, primalDisp_zero, add_zero, hw]

/-- A feasible point `z ∈ Ω` stays fixed under `outerStep`. -/
theorem outerStep_eq_self_of_mem_feasibleSet {ε : ℝ} {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {select : ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ} {depth : ℕ → ℕ} {S : ℕ}
    {z : EuclideanSpace ℝ (Fin q)} (hz : z ∈ feasibleSet h)
    (hstep : ∀ t, 0 ≤ stepSize t
      (innerStepMatrix (fullRowMatrix ε (fun i ↦ a i z))
        (fullResidual ε h (fun i ↦ a i z) z) z select stepSize depth (fun _ ↦ 1) t)) :
    outerStep ε h a select stepSize depth S z = z := by
  rw [outerStep_def]
  refine innerLoop_eq_self_of_nonpos (fun i ↦ ?_) hstep S
  rw [fullResidual_apply, normalizedResidual_def]
  split_ifs with h0
  · exact le_rfl
  · exact div_nonpos_of_nonpos_of_nonneg ((mem_feasibleSet_iff.mp hz) i)
      (normDenom_nonneg ε (a i z))

/-- A feasible start `z^0 ∈ Ω` stays fixed for all outer iterations `k`. -/
theorem outerIter_eq_self_of_mem_feasibleSet {ε : ℝ} {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {select : ℕ → ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ}
    {depth : ℕ → ℕ → ℕ} {S : ℕ → ℕ} {z0 : EuclideanSpace ℝ (Fin q)}
    (hz0 : z0 ∈ feasibleSet h)
    (hstep : ∀ k t, 0 ≤ stepSize k t
      (innerStepMatrix (fullRowMatrix ε (fun i ↦ a i z0))
        (fullResidual ε h (fun i ↦ a i z0) z0) z0 (select k) (stepSize k) (depth k) (fun _ ↦ 1) t))
    (k : ℕ) :
    outerIter ε h a select stepSize depth S z0 k = z0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [outerIter_succ, ih]
    exact outerStep_eq_self_of_mem_feasibleSet hz0 (hstep k)

/-- **Fixed points of one outer correction (`app_a_theory.tex` L330–331)**:
at zero tolerance with fixed top-`b` selection (`1 ≤ b ≤ m`), `S ≥ 1`, positive first-block dual
depth `depth 0 ≥ 1`, zero PGD initialization, and safe step sizes `0 < α < 2 / ρ` on nonzero
selected blocks, `Fix(𝒯) = Ω`. -/
theorem fixedPoints_outerStep_eq_feasibleSet [NeZero b] [NeZero m] {ε : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin q) → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {select : ℕ → (Fin m → ℝ) → (Fin b → Fin m)}
    {stepSize : ℕ → Matrix (Fin b) (Fin q) ℝ → ℝ} {depth : ℕ → ℕ} {S : ℕ}
    (hne : (feasibleSet h).Nonempty)
    (hsub : ∀ z i, a i z ∈ Optimization.hilbertSubdiff (h i) z)
    (htop : ∀ δ, IsTopBSelection δ (select 0 δ))
    (hsafe : ∀ (z : EuclideanSpace ℝ (Fin q)) (t : ℕ),
      let U := innerStepMatrix (fullRowMatrix ε (fun i ↦ a i z))
        (fullResidual ε h (fun i ↦ a i z) z) z select stepSize depth (fun _ ↦ 1) t
      0 ≤ stepSize t U ∧ (gramMatrix U ≠ 0 → 0 < stepSize t U ∧ stepSize t U < 2 / gramMaxEig U))
    (hS : 1 ≤ S) (hT0 : 1 ≤ depth 0) :
    Function.fixedPoints (outerStep ε h a select stepSize depth S) = feasibleSet h := by
  ext z
  simp only [Function.mem_fixedPoints, Function.IsFixedPt]
  constructor
  · intro hfix
    by_contra hnotmem
    rw [mem_feasibleSet_iff] at hnotmem
    push Not at hnotmem
    rcases hnotmem with ⟨i0, hi0⟩
    have ha0 : a i0 z ≠ 0 := subgradient_ne_zero_of_pos hi0 (hsub z i0) hne
    have hdenom_pos : 0 < normDenom ε (a i0 z) := normDenom_pos_of_ne_zero ε ha0
    have hδ0_pos : 0 < normViolation ε h (fun i ↦ a i z) z i0 := by
      rw [normViolation_def, normalizedResidual_of_pos (h i0 z) hdenom_pos]
      exact lt_max_of_lt_right (div_pos hi0 hdenom_pos)
    have hΨ_pos : 0 < totalNormViolationSq ε h (fun i ↦ a i z) z := by
      rw [totalNormViolationSq_def]
      exact lt_of_lt_of_le (sq_pos_of_pos hδ0_pos)
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i0))
    set Ubar := fullRowMatrix ε (fun i ↦ a i z)
    set sbar := fullResidual ε h (fun i ↦ a i z) z
    have htop0 : IsTopBSelection (normViolation ε h (fun i ↦ a i z) z)
        (innerStepIdx Ubar sbar z select stepSize depth (fun _ ↦ 1) 0) := by
      rw [innerStepIdx_def, innerLoopRelaxed_zero, shiftedResidual_self]
      have hpos_eq : posPart sbar = normViolation ε h (fun i ↦ a i z) z := by
        ext i
        rw [posPart_apply, show sbar i = fullResidual ε h (fun i ↦ a i z) z i from rfl,
          fullResidual_apply, normViolation_def]
      rw [hpos_eq]
      exact htop _
    have hE0_ge : ((b : ℝ) / (m : ℝ)) * totalNormViolationSq ε h (fun i ↦ a i z) z ≤
        blockEnergy (innerStepResidual Ubar sbar z select stepSize depth (fun _ ↦ 1) 0) := by
      rw [firstBlock_energy_eq_sum_sq, totalNormViolationSq_def]
      exact topB_sq_sum_ge_div_card (fun i ↦ normViolation_nonneg ε h _ z i) htop0
    have hbm_pos : (0 : ℝ) < (b : ℝ) / (m : ℝ) :=
      div_pos (Nat.cast_pos.mpr (NeZero.pos b)) (Nat.cast_pos.mpr (NeZero.pos m))
    have hE0_pos : 0 < blockEnergy
        (innerStepResidual Ubar sbar z select stepSize depth (fun _ ↦ 1) 0) :=
      lt_of_lt_of_le (mul_pos hbm_pos hΨ_pos) hE0_ge
    rcases hne with ⟨zStar, hzStar⟩
    have hcont : ∀ i, sbar i + (Ubar *ᵥ (zStar - z).ofLp) i ≤ 0 :=
      fullRowMatrix_containment ε (hsub z) hzStar
    have hpoly0 : zStar - z ∈ blockPolyhedron
        (innerStepMatrix Ubar sbar z select stepSize depth (fun _ ↦ 1) 0)
        (innerStepResidual Ubar sbar z select stepSize depth (fun _ ↦ 1) 0) := by
      rw [innerStepMatrix_def, innerStepResidual_def, innerLoopRelaxed_zero]
      exact shifted_containment_mem_blockPolyhedron
        (innerStepIdx Ubar sbar z select stepSize depth (fun _ ↦ 1) 0) hcont
    have hG0 : gramMatrix
        (innerStepMatrix Ubar sbar z select stepSize depth (fun _ ↦ 1) 0) ≠ 0 :=
      gramMatrix_ne_zero_of_energy_pos ⟨zStar - z, hpoly0⟩ hE0_pos
    obtain ⟨hα0, hα2⟩ := (hsafe z 0).2 hG0
    have hc0_pos : 0 < innerStepProgress Ubar sbar z select stepSize depth (fun _ ↦ 1) 0 := by
      rw [innerStepProgress_def, innerStepDual_def]
      have hprog := dualProgress_ge_of_stable_step hG0 hα0 hα2 hE0_pos hT0
      linarith [hprog.1, hprog.2.1, hprog.2.2]
    have hdesc := inner_composition_descent (select := select) (depth := depth) S hcont
      (fun t _ ↦ (hsafe z t).2)
    have hC_pos : 0 < innerProgressSum Ubar sbar z select stepSize depth (fun _ ↦ 1) S := by
      rw [innerProgressSum_def]
      exact lt_of_lt_of_le hc0_pos
        (Finset.single_le_sum (fun t ht ↦ hdesc.1 t (Finset.mem_range.mp ht))
          (Finset.mem_range.mpr hS))
    have hne_desc : ‖outerStep ε h a select stepSize depth S z - zStar‖ ^ 2 < ‖z - zStar‖ ^ 2 := by
      rw [outerStep_def]
      linarith [hdesc.2]
    rw [hfix] at hne_desc
    exact lt_irrefl _ hne_desc
  · intro hz
    exact outerStep_eq_self_of_mem_feasibleSet hz (fun t ↦ (hsafe z t).1)

end FixedPointsAndInvariance

end Papers.arxiv_2610_38197
