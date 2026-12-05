module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Xinze Li, Yize Jiang, Luan
   Yang, Minkai Xu, Junhong Liu, "Lyapunov Guidance: A Unified Framework for Stabilizing
   Generative Flows", arXiv:2607.14272 (v1), https://arxiv.org/abs/2607.14272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14272.Scenarios

import TauCeti.Analysis.Calculus.Gradient

/-!
# Explicit Stabilization Algorithms and 2D Few-Shot Witness (`arXiv:2607.14272v1`)

Formalization of the explicit finite-dimensional stabilization update rules (`LyaGuide-ES`,
`LyaGuide-AS`, and `LyaGuide-CS`) in Appendix A and a concrete 4-point 2D few-shot witness on
`EuclideanSpace ℝ (Fin 2)` for Jingdong Zhang, Xinze Li, Yize Jiang, Luan Yang, Minkai Xu, and
Junhong Liu, *Lyapunov Guidance: A Unified Framework for Stabilizing Generative Flows*
(`arXiv:2607.14272v1`).

## Main declarations

- **Stabilization algorithms (`LyaGuide-ES`, `LyaGuide-AS`, `LyaGuide-CS`)**:
  - `lyaGuideESUpdate`, `lyaGuideESUpdate_def`, `lyaGuideESUpdate_apply`, `lyaGuideASUpdate`,
    `lyaGuideASUpdate_def`, `lyaGuideASUpdate_apply`, `lyaGuideASUpdate_eq_lyaGuideESUpdate`,
    `lyaGuideCSUpdateLiteral`, `lyaGuideCSUpdateLiteral_def`, `lyaGuideCSUpdateLiteral_apply`,
    `lyaGuideCSUpdateRepaired`, `lyaGuideCSUpdateRepaired_def`, `lyaGuideCSUpdateRepaired_apply`.
  - `lyaGuideCSUpdateLiteral_fin_one`, `inner_gradient_add_lyaGuideCSUpdateLiteral`,
    `inner_gradient_add_lyaGuideCSUpdateRepaired_le`, `exists_lyaGuideCSUpdateLiteral_not_le`.
- **Concrete non-degenerate 2D witness**:
  - `witnessPotential`, `witnessPotential_def`, `witnessPotential_apply`,
    `gradient_witnessPotential`, `witnessDrift`, `witnessDrift_def`, `witnessDrift_apply`,
    `witnessCandidateCtrl`, `witnessCandidateCtrl_def`, `witnessCandidateCtrl_apply`.
  - `witnessSamplePoints`, `witnessTargetScores`, `witnessTargetScores_strictMono`,
    `witnessSample_weight_concentration`, `witnessSample_weight_sum_eq_one`,
    `witnessPotential_eq_witnessTargetScores`, `weightedLyapunovLoss_witnessPotential_eq_zero`,
    `empiricalLyapunovLoss_witnessPotential_eq_zero`, `witnessCSPoint`,
    `gradient_witnessCSPoint_ne_zero`, `inner_gradient_add_lyaGuideCSUpdateRepaired_witness`,
    `inner_gradient_add_lyaGuideCSUpdateRepaired_witness_eq`.

## Source correspondence

- `main.tex` (`arXiv:2607.14272v1`), Appendix A, Algorithms 1 and 2
  (`\label{algo1}` and `\label{algo2}`, lines 825–870).

## Formalization Notes

In Algorithms 1 and 2 (`\label{algo1}`, lines 825–870), the coordinate-wise
`LyaGuide-CS` update divides by the global squared norm `‖∇ V x‖ ^ 2` with unscaled target
`δ * V x`, which coincides with `LyaGuide-ES` for `d = 1` (`lyaGuideCSUpdateLiteral_fin_one`) but
can violate `⟪∇ V x, u x + c*(x)⟫_ℝ ≤ -δ * V x` when `d ≥ 2`
(`exists_lyaGuideCSUpdateLiteral_not_le` and `erratum_algo_lyaguide_cs_dimension_two` in
`Papers.arxiv_2607_14272.Errata`).
`lyaGuideCSUpdateRepaired` divides by `(∇ V x i) ^ 2` with scaled target `(δ / d) * V x`, restoring
`⟪∇ V x, u x + lyaGuideCSUpdateRepaired u c V δ x⟫_ℝ ≤ -δ * V x`
(`inner_gradient_add_lyaGuideCSUpdateRepaired_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14272

open Filter Metric Set Topology
open scoped Gradient InnerProductSpace

/-! ### 1. Stabilization Algorithms (`LyaGuide-ES`, `LyaGuide-AS`, `LyaGuide-CS`) -/

section Algorithms

/-- Exponentially stabilizing `LyaGuide-ES` update on `EuclideanSpace ℝ (Fin d)`. -/
def lyaGuideESUpdate {d : ℕ}
    (u c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  pseudoProjection u c V δ x

/-- Definitional equation for `lyaGuideESUpdate`. -/
theorem lyaGuideESUpdate_def {d : ℕ}
    (u c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) :
    lyaGuideESUpdate u c V δ = pseudoProjection u c V δ := by
  rfl

@[simp, grind =]
theorem lyaGuideESUpdate_apply {d : ℕ}
    (u c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lyaGuideESUpdate u c V δ x =
      c x - (max 0 (⟪∇ V x, u x + c x⟫_ℝ + δ * V x) / ‖∇ V x‖ ^ 2) • ∇ V x := by
  rw [lyaGuideESUpdate, pseudoProjection_apply]

/-- Asymptotically stabilizing `LyaGuide-AS` update on `EuclideanSpace ℝ (Fin d)` (corresponding to
`δ = 0`). -/
def lyaGuideASUpdate {d : ℕ}
    (u c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  c x - (max 0 ⟪∇ V x, u x + c x⟫_ℝ / ‖∇ V x‖ ^ 2) • ∇ V x

/-- Definitional equation for `lyaGuideASUpdate`. -/
theorem lyaGuideASUpdate_def {d : ℕ}
    (u c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    lyaGuideASUpdate u c V = fun x ↦
      c x - (max 0 ⟪∇ V x, u x + c x⟫_ℝ / ‖∇ V x‖ ^ 2) • ∇ V x := by
  rfl

@[simp, grind =]
theorem lyaGuideASUpdate_apply {d : ℕ}
    (u c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lyaGuideASUpdate u c V x =
      c x - (max 0 ⟪∇ V x, u x + c x⟫_ℝ / ‖∇ V x‖ ^ 2) • ∇ V x := by
  rfl

/-- Identification of `lyaGuideASUpdate` with `lyaGuideESUpdate` at decay rate `δ = 0`. -/
theorem lyaGuideASUpdate_eq_lyaGuideESUpdate {d : ℕ}
    (u c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lyaGuideASUpdate u c V x = lyaGuideESUpdate u c V 0 x := by
  simp

/-- Literal component-wise `LyaGuide-CS` update with global denominator `‖∇ V x‖ ^ 2` and unscaled
target `δ * V x`. -/
def lyaGuideCSUpdateLiteral {d : ℕ}
    (u c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    c x i - (max 0 (∇ V x i * (u x i + c x i) + δ * V x) / ‖∇ V x‖ ^ 2) * ∇ V x i

/-- Definitional equation for `lyaGuideCSUpdateLiteral`. -/
theorem lyaGuideCSUpdateLiteral_def {d : ℕ}
    (u c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) :
    lyaGuideCSUpdateLiteral u c V δ = fun x ↦
      WithLp.toLp 2 fun i : Fin d ↦
        c x i - (max 0 (∇ V x i * (u x i + c x i) + δ * V x) / ‖∇ V x‖ ^ 2) * ∇ V x i := by
  rfl

@[simp, grind =]
theorem lyaGuideCSUpdateLiteral_apply {d : ℕ}
    (u c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lyaGuideCSUpdateLiteral u c V δ x =
      WithLp.toLp 2 fun i : Fin d ↦
        c x i - (max 0 (∇ V x i * (u x i + c x i) + δ * V x) / ‖∇ V x‖ ^ 2) * ∇ V x i := by
  rfl

/-- Repaired component-wise `LyaGuide-CS` update using coordinate denominator `(∇ V x i) ^ 2` and
dimension-scaled target `(δ / (d : ℝ)) * V x`. -/
def lyaGuideCSUpdateRepaired {d : ℕ}
    (u c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    c x i -
      (max 0 (∇ V x i * (u x i + c x i) + (δ / (d : ℝ)) * V x) / (∇ V x i) ^ 2) * ∇ V x i

/-- Definitional equation for `lyaGuideCSUpdateRepaired`. -/
theorem lyaGuideCSUpdateRepaired_def {d : ℕ}
    (u c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) :
    lyaGuideCSUpdateRepaired u c V δ = fun x ↦
      WithLp.toLp 2 fun i : Fin d ↦
        c x i -
          (max 0 (∇ V x i * (u x i + c x i) + (δ / (d : ℝ)) * V x) / (∇ V x i) ^ 2) * ∇ V x i := by
  rfl

@[simp, grind =]
theorem lyaGuideCSUpdateRepaired_apply {d : ℕ}
    (u c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lyaGuideCSUpdateRepaired u c V δ x =
      WithLp.toLp 2 fun i : Fin d ↦
        c x i -
          (max 0 (∇ V x i * (u x i + c x i) + (δ / (d : ℝ)) * V x) / (∇ V x i) ^ 2) * ∇ V x i := by
  rfl

/-- In dimension `d = 1`, `lyaGuideCSUpdateLiteral` agrees with `lyaGuideESUpdate`. -/
theorem lyaGuideCSUpdateLiteral_fin_one
    (u c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (V : EuclideanSpace ℝ (Fin 1) → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    lyaGuideCSUpdateLiteral u c V δ x = lyaGuideESUpdate u c V δ x := by
  ext i
  fin_cases i
  change (lyaGuideCSUpdateLiteral u c V δ x) 0 = (lyaGuideESUpdate u c V δ x) 0
  rw [lyaGuideCSUpdateLiteral_apply, lyaGuideESUpdate_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_one]
  simp only [Fin.isValue, PiLp.add_apply, RCLike.inner_apply, conj_trivial]
  rw [mul_comm (u x 0 + c x 0) (∇ V x 0)]

/-- Exact algebraic Lie derivative identity for the literal `LyaGuide-CS` update on
`EuclideanSpace ℝ (Fin d)`. -/
theorem inner_gradient_add_lyaGuideCSUpdateLiteral {d : ℕ}
    (u c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪∇ V x, u x + lyaGuideCSUpdateLiteral u c V δ x⟫_ℝ =
      ⟪∇ V x, u x + c x⟫_ℝ -
        (∑ i : Fin d,
          (∇ V x i) ^ 2 * max 0 (∇ V x i * (u x i + c x i) + δ * V x)) / ‖∇ V x‖ ^ 2 := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [lyaGuideCSUpdateLiteral_apply, PiLp.add_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- Pointwise exponential Lyapunov descent guarantee for the repaired `LyaGuide-CS` update
whenever `0 < d` and every coordinate of `∇ V x` is nonzero. -/
theorem inner_gradient_add_lyaGuideCSUpdateRepaired_le {d : ℕ} (hd : 0 < d)
    {u c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ i, ∇ V x i ≠ 0) :
    ⟪∇ V x, u x + lyaGuideCSUpdateRepaired u c V δ x⟫_ℝ ≤ -δ * V x := by
  rw [PiLp.inner_apply]
  have hcoord : ∀ i : Fin d,
      ⟪∇ V x i, (u x + lyaGuideCSUpdateRepaired u c V δ x) i⟫_ℝ ≤
        -(δ / (d : ℝ)) * V x := by
    intro i
    have hi2 : (∇ V x i) ^ 2 ≠ 0 := pow_ne_zero 2 (hgrad i)
    simp only [lyaGuideCSUpdateRepaired_apply, PiLp.add_apply, RCLike.inner_apply, conj_trivial]
    have hid :
        (u x i + (c x i -
          max 0 (∇ V x i * (u x i + c x i) + δ / (d : ℝ) * V x) / (∇ V x i) ^ 2 * ∇ V x i)) *
          ∇ V x i =
        ∇ V x i * (u x i + c x i) -
          max 0 (∇ V x i * (u x i + c x i) + δ / (d : ℝ) * V x) := by
      have hmul :
          max 0 (∇ V x i * (u x i + c x i) + δ / (d : ℝ) * V x) / (∇ V x i) ^ 2 * ∇ V x i *
            ∇ V x i =
          max 0 (∇ V x i * (u x i + c x i) + δ / (d : ℝ) * V x) := by
        rw [mul_assoc, ← sq, div_mul_cancel₀ _ hi2]
      linarith
    rw [hid]
    linarith [le_max_right (0 : ℝ) (∇ V x i * (u x i + c x i) + δ / (d : ℝ) * V x)]
  calc ∑ i : Fin d, ⟪∇ V x i, (u x + lyaGuideCSUpdateRepaired u c V δ x) i⟫_ℝ
      ≤ ∑ _i : Fin d, -(δ / (d : ℝ)) * V x := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (d : ℝ) * (-(δ / (d : ℝ)) * V x) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = -δ * V x := by
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        rw [← mul_assoc, mul_neg, mul_div_cancel₀ δ hd_ne]

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing that `lyaGuideCSUpdateLiteral` can fail
the Lyapunov descent inequality `⟪∇ V x, u x + c*(x)⟫_ℝ ≤ -δ * V x` in dimension `d = 2` even
for a strictly convex quadratic potential `V` with `V x > 0`, `δ > 0`, and nonvanishing gradient
coordinates. -/
theorem exists_lyaGuideCSUpdateLiteral_not_le :
    ∃ (u c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (V : EuclideanSpace ℝ (Fin 2) → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      0 < δ ∧ 0 < V x ∧ (∀ i : Fin 2, ∇ V x i ≠ 0) ∧
      -δ * V x < ⟪∇ V x, u x + lyaGuideCSUpdateLiteral u c V δ x⟫_ℝ := by
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ WithLp.toLp 2 ![-(1 / 3 : ℝ), 1]
  let c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
  have hgrad : ∇ V x = x := by
    have hV : V = fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0 := by
      ext z; simp [V]
    rw [hV, TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x]
    simp
  have hx_norm_sq : ‖x‖ ^ 2 = 10 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [x, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hVx : V x = 5 := by
    simp only [V, hx_norm_sq]
    norm_num
  refine ⟨u, c, V, 1, x, zero_lt_one, by linarith, fun i ↦ ?_, ?_⟩
  · rw [hgrad]
    fin_cases i <;> simp [x]
  · rw [inner_gradient_add_lyaGuideCSUpdateLiteral, hgrad, hx_norm_sq, hVx, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [x, u, c, PiLp.zero_apply, add_zero, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end Algorithms

/-! ### 2. Concrete Non-Degenerate 2D Witness -/

section Witness2D

/-- Anisotropic quadratic Lyapunov potential `V x = x 0 ^ 2 + 2 * x 1 ^ 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
def witnessPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 ^ 2 + 2 * x 1 ^ 2

/-- Definitional equation for `witnessPotential`. -/
theorem witnessPotential_def :
    witnessPotential = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + 2 * x 1 ^ 2 := by
  rfl

@[simp, grind =]
theorem witnessPotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessPotential x = x 0 ^ 2 + 2 * x 1 ^ 2 := by
  rfl

/-- Explicit gradient formula `∇ witnessPotential x = WithLp.toLp 2 ![2 * x 0, 4 * x 1]`. -/
theorem gradient_witnessPotential (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ witnessPotential x = WithLp.toLp 2 ![2 * x 0, 4 * x 1] := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf := ((p0.hasFDerivAt (x := x)).pow 2).add (((p1.hasFDerivAt (x := x)).pow 2).const_mul 2)
  have hg : HasGradientAt witnessPotential (WithLp.toLp 2 ![2 * x 0, 4 * x 1]) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hf.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, p0, p1, PiLp.proj_apply, nsmul_eq_mul, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  exact hg.gradient

/-- Anisotropic repelling base drift `u x = WithLp.toLp 2 ![x 0, 2 * x 1]` on
`EuclideanSpace ℝ (Fin 2)`. -/
def witnessDrift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, 2 * x 1]

/-- Definitional equation for `witnessDrift`. -/
theorem witnessDrift_def :
    witnessDrift = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 0, 2 * x 1] := by
  rfl

@[simp, grind =]
theorem witnessDrift_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessDrift x = WithLp.toLp 2 ![x 0, 2 * x 1] := by
  rfl

/-- Zero nominal candidate controller on `EuclideanSpace ℝ (Fin 2)`. -/
def witnessCandidateCtrl (_x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  0

/-- Definitional equation for `witnessCandidateCtrl`. -/
theorem witnessCandidateCtrl_def :
    witnessCandidateCtrl = fun _x : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
  rfl

@[simp, grind =]
theorem witnessCandidateCtrl_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessCandidateCtrl x = 0 := by
  rfl

/-- Four non-degenerate sample points on `EuclideanSpace ℝ (Fin 2)`. -/
def witnessSamplePoints : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![0, 1]
  | ⟨2, _⟩ => WithLp.toLp 2 ![2, 0]
  | ⟨3, _⟩ => WithLp.toLp 2 ![0, 2]

/-- Strictly increasing target energy scores `![1, 2, 4, 8]` evaluated at `witnessSamplePoints`. -/
def witnessTargetScores : Fin 4 → ℝ :=
  ![1, 2, 4, 8]

/-- Strict ordering of the 4-point target scores `1 < 2 < 4 < 8`. -/
theorem witnessTargetScores_strictMono : StrictMono witnessTargetScores := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [witnessTargetScores] <;> norm_num

/-- Strict low-energy softmax weight concentration `w 3 < w 2 < w 1 < w 0` across the 4 sample
points for every positive inverse temperature `0 < α`. -/
theorem witnessSample_weight_concentration {α : ℝ} (hα : 0 < α) :
    let w := softmaxImportanceWeight witnessTargetScores Finset.univ α
    w 3 < w 2 ∧ w 2 < w 1 ∧ w 1 < w 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact softmaxImportanceWeight_strictAnti Finset.univ_nonempty hα
      (witnessTargetScores_strictMono (by decide : (2 : Fin 4) < 3))
  · exact softmaxImportanceWeight_strictAnti Finset.univ_nonempty hα
      (witnessTargetScores_strictMono (by decide : (1 : Fin 4) < 2))
  · exact softmaxImportanceWeight_strictAnti Finset.univ_nonempty hα
      (witnessTargetScores_strictMono (by decide : (0 : Fin 4) < 1))

/-- Simplex normalization `∑ i : Fin 4, w i = 1` of the softmax importance weights on the 4-point
sample set. -/
theorem witnessSample_weight_sum_eq_one (α : ℝ) :
    ∑ i : Fin 4, softmaxImportanceWeight witnessTargetScores Finset.univ α i = 1 :=
  sum_softmaxImportanceWeight_eq_one Finset.univ_nonempty α

/-- Exact agreement of the anisotropic quadratic potential `witnessPotential` with
`witnessTargetScores` at all 4 sample points. -/
theorem witnessPotential_eq_witnessTargetScores (i : Fin 4) :
    witnessPotential (witnessSamplePoints i) = witnessTargetScores i := by
  fin_cases i <;> simp [witnessSamplePoints, witnessTargetScores] <;> norm_num

/-- Vanishing of `weightedLyapunovLoss` at the true anisotropic quadratic potential
`witnessPotential` for every inverse temperature `α : ℝ`. -/
theorem weightedLyapunovLoss_witnessPotential_eq_zero (α : ℝ) :
    weightedLyapunovLoss witnessPotential witnessSamplePoints witnessTargetScores Finset.univ α =
      0 :=
  (weightedLyapunovLoss_eq_zero_iff Finset.univ_nonempty).mpr
    fun i _ ↦ witnessPotential_eq_witnessTargetScores i

/-- Vanishing of `empiricalLyapunovLoss` at the true anisotropic quadratic potential
`witnessPotential`. -/
theorem empiricalLyapunovLoss_witnessPotential_eq_zero :
    empiricalLyapunovLoss witnessPotential witnessSamplePoints witnessTargetScores Finset.univ =
      0 :=
  (empiricalLyapunovLoss_eq_zero_iff Finset.univ_nonempty).mpr
    fun i _ ↦ witnessPotential_eq_witnessTargetScores i

/-- Non-degenerate 2D state `(1, 1) : EuclideanSpace ℝ (Fin 2)` with nonvanishing gradient
coordinates under `witnessPotential`. -/
def witnessCSPoint : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- Every coordinate of `∇ witnessPotential witnessCSPoint` is nonzero (`(2, 4)`). -/
theorem gradient_witnessCSPoint_ne_zero (i : Fin 2) :
    ∇ witnessPotential witnessCSPoint i ≠ 0 := by
  rw [gradient_witnessPotential]
  fin_cases i <;> simp [witnessCSPoint]

/-- Explicit 2D `lyaGuideCSUpdateRepaired` Lyapunov descent guarantee at `witnessCSPoint` for
every decay rate `δ : ℝ`. -/
theorem inner_gradient_add_lyaGuideCSUpdateRepaired_witness (δ : ℝ) :
    ⟪∇ witnessPotential witnessCSPoint,
      witnessDrift witnessCSPoint +
        lyaGuideCSUpdateRepaired witnessDrift witnessCandidateCtrl witnessPotential δ
          witnessCSPoint⟫_ℝ ≤
      -δ * witnessPotential witnessCSPoint :=
  inner_gradient_add_lyaGuideCSUpdateRepaired_le (by decide : 0 < 2)
    gradient_witnessCSPoint_ne_zero

/-- Exact numerical Lie derivative value `-3` achieved by `lyaGuideCSUpdateRepaired` at
`witnessCSPoint = (1, 1)` with `δ = 1`. -/
theorem inner_gradient_add_lyaGuideCSUpdateRepaired_witness_eq :
    ⟪∇ witnessPotential witnessCSPoint,
      witnessDrift witnessCSPoint +
        lyaGuideCSUpdateRepaired witnessDrift witnessCandidateCtrl witnessPotential 1
          witnessCSPoint⟫_ℝ = -3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [lyaGuideCSUpdateRepaired_apply, witnessCSPoint, witnessDrift_apply,
    witnessCandidateCtrl_apply, witnessPotential_apply, gradient_witnessPotential, PiLp.add_apply,
    PiLp.zero_apply, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end Witness2D

end Papers.arxiv_2607_14272

end
