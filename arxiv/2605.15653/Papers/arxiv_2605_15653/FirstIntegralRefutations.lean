module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Hamblin, Victor Calo, Klaus
   Regenauer-Lieb, "Thermodynamic Invariants of Coupled Channels: A Many-Channel
   Tolman-Ehrenfest Effect", arXiv:2605.15653 (v1), https://arxiv.org/abs/2605.15653v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15653.DecoupledAndFlatRefutations
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# First-Integral Uniqueness Refutations

Formalizes the Case-2 refutations of the first-integral uniqueness claims in `main.tex:54-60` and
SM S1 Eqs. (S1)--(S2) under standard Lean axioms only:

1. Any differentiable function $F(\beta)$ on the open positive orthant $(0, \infty)^2$ that is
   constant along every level-set trajectory of every strictly concave entropy surface must be
   globally constant (`const_of_universal_first_integral` and
   `refute_universal_first_integral_nontrivial`).
2. Any $C^1$ solution $F$ on $(0, \infty)^n$ ($n \ge 2$) of the separated SM S1 PDE system
   Eqs. (S1)--(S2) must be globally constant (`const_of_sm1_pde_system` and
   `refute_sm1_pde_system_nontrivial`).
3. Even for a fixed strictly concave entropy surface (`decoupledQuadEntropy` on
   `Metric.ball 0 1`), non-constant $C^1$ first integrals $F(\beta)$ are not unique up to overall
   scalar rescaling (`decoupled_first_integral_nonunique_witness` and
   `refute_first_integral_unique_up_to_scaling`).

## Main declarations
- `Papers.arxiv_2605_15653.posOrthant`, `Papers.arxiv_2605_15653.isOpen_posOrthant`,
  `Papers.arxiv_2605_15653.convex_posOrthant`: Open positive orthant $(0, \infty)^n$.
- `Papers.arxiv_2605_15653.paramQuadSurface`, `Papers.arxiv_2605_15653.paramQuadLevelCurve`:
  Parametric decoupled quadratic entropy surface and explicit origin-based level-set curve.
- `Papers.arxiv_2605_15653.const_of_universal_first_integral`,
  `Papers.arxiv_2605_15653.refute_universal_first_integral_nontrivial`: Refutation of
  nontrivial universal first integrals across all strictly concave entropy surfaces.
- `Papers.arxiv_2605_15653.const_of_sm1_pde_system`,
  `Papers.arxiv_2605_15653.refute_sm1_pde_system_nontrivial`: Refutation of nontrivial $C^1$
  solutions to SM S1 Eqs. (S1)--(S2) for all $n \ge 2$.
- `Papers.arxiv_2605_15653.decoupled_first_integral_nonunique_witness`,
  `Papers.arxiv_2605_15653.refute_first_integral_unique_up_to_scaling`: Refutation of
  uniqueness up to overall scalar rescaling on a fixed concave entropy surface.

## Source correspondence
- `main.tex:54-60`: claim that $F = \zeta_i \beta_i^{-1}$ is the unique first integral of the
  level-set flow across all Ruppeiner metrics (refuted).
- SM S1 Eqs. (S1)--(S2): separated PDE system and uniqueness up to overall rescaling (refuted).
-/

namespace Papers.arxiv_2605_15653

public section

noncomputable section

open Matrix
open scoped RealInnerProductSpace

/-! ### Open positive orthant -/

/-- Open positive orthant $(0, \infty)^n \subset \mathbb{R}^n$. -/
def posOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ))

theorem posOrthant_def (n : ℕ) :
    posOrthant n = Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)) := by
  rw [posOrthant]

@[simp]
theorem mem_posOrthant_iff {n : ℕ} {β : Fin n → ℝ} :
    β ∈ posOrthant n ↔ ∀ i : Fin n, 0 < β i := by
  simp [posOrthant_def]

/-- The open positive orthant $(0, \infty)^n$ is an open subset of $\mathbb{R}^n$. -/
theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := by
  rw [posOrthant_def]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- The open positive orthant $(0, \infty)^n$ is convex over $\mathbb{R}$. -/
theorem convex_posOrthant (n : ℕ) : Convex ℝ (posOrthant n) := by
  rw [posOrthant_def]
  exact convex_pi fun _ _ ↦ convex_Ioi 0

/-! ### Parametric decoupled quadratic surface and level-set curve -/

/-- Parametric decoupled quadratic entropy surface
$S_{p,a,b}(q_0, q_1) = p_0 q_0 + p_1 q_1 - \frac{a^2}{2} q_0^2 - \frac{b^2}{2} q_1^2$. -/
def paramQuadSurface (p : Fin 2 → ℝ) (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 * q 0 + p 1 * q 1 - (a ^ 2 / 2) * (q 0) ^ 2 - (b ^ 2 / 2) * (q 1) ^ 2

theorem paramQuadSurface_def (p : Fin 2 → ℝ) (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    paramQuadSurface p a b q =
      p 0 * q 0 + p 1 * q 1 - (a ^ 2 / 2) * (q 0) ^ 2 - (b ^ 2 / 2) * (q 1) ^ 2 := by
  rw [paramQuadSurface]

private lemma paramQuadSurface_hasFDerivAt (p : Fin 2 → ℝ) (a b : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (paramQuadSurface p a b)
      ((p 0 - a ^ 2 * q 0) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (p 1 - b ^ 2 * q 1) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p0 q := by
    simpa [p0] using p0.hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p1 q := by
    simpa [p1] using p1.hasFDerivAt
  have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2)
      ((2 * q 0) • p0) q := by
    simpa [mul_comm, smul_smul] using h0.pow 2
  have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 2)
      ((2 * q 1) • p1) q := by
    simpa [mul_comm, smul_smul] using h1.pow 2
  have hS := (((h0.const_mul (p 0)).add (h1.const_mul (p 1))).sub
    (hp0.const_mul (a ^ 2 / 2))).sub (hp1.const_mul (b ^ 2 / 2))
  have hS' : HasFDerivAt (paramQuadSurface p a b) _ q :=
    hS.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      rw [paramQuadSurface_def]; simp)
  convert hS' using 1
  ext v
  simp [p0, p1]
  ring

private lemma paramQuadSurface_contDiff (p : Fin 2 → ℝ) (a b : ℝ) :
    ContDiff ℝ 2 (paramQuadSurface p a b) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hc0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
    simpa [p0] using p0.contDiff (𝕜 := ℝ) (n := 2)
  have hc1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := by
    simpa [p1] using p1.contDiff (𝕜 := ℝ) (n := 2)
  have hfun : paramQuadSurface p a b = fun x : EuclideanSpace ℝ (Fin 2) ↦
      p 0 * x 0 + p 1 * x 1 - (a ^ 2 / 2) * (x 0) ^ 2 - (b ^ 2 / 2) * (x 1) ^ 2 := by
    ext x; rw [paramQuadSurface_def]
  rw [hfun]
  exact (((contDiff_const.mul hc0).add (contDiff_const.mul hc1)).sub
    (contDiff_const.mul (hc0.pow 2))).sub (contDiff_const.mul (hc1.pow 2))

@[simp]
theorem beta_paramQuadSurface_zero (p : Fin 2 → ℝ) (a b : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    beta (paramQuadSurface p a b) 0 q = p 0 - a ^ 2 * q 0 := by
  rw [beta_def, (paramQuadSurface_hasFDerivAt p a b q).fderiv]
  simp

@[simp]
theorem beta_paramQuadSurface_one (p : Fin 2 → ℝ) (a b : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    beta (paramQuadSurface p a b) 1 q = p 1 - b ^ 2 * q 1 := by
  rw [beta_def, (paramQuadSurface_hasFDerivAt p a b q).fderiv]
  simp

theorem beta_paramQuadSurface_at_zero (p : Fin 2 → ℝ) (a b : ℝ) :
    (fun i : Fin 2 ↦ beta (paramQuadSurface p a b) i 0) = p := by
  ext i
  fin_cases i <;> simp

theorem ruppeinerMetric_paramQuadSurface (p : Fin 2 → ℝ) (a b : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    ruppeinerMetric (paramQuadSurface p a b) q = Matrix.diagonal ![a ^ 2, b ^ 2] := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hfd : fderiv ℝ (paramQuadSurface p a b) = fun x ↦
      (p 0 - a ^ 2 * x 0) • p0 + (p 1 - b ^ 2 * x 1) • p1 := by
    ext x v
    rw [(paramQuadSurface_hasFDerivAt p a b x).fderiv]
  have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p0 q := by
    simpa [p0] using p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p1 q := by
    simpa [p1] using p1.hasFDerivAt
  have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ p 0 - a ^ 2 * x 0)
      ((-(a ^ 2)) • p0) q := by
    convert (hasFDerivAt_const (p 0) q).sub (hp0.const_mul (a ^ 2)) using 1
    ext v; simp
  have hf1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ p 1 - b ^ 2 * x 1)
      ((-(b ^ 2)) • p1) q := by
    convert (hasFDerivAt_const (p 1) q).sub (hp1.const_mul (b ^ 2)) using 1
    ext v; simp
  have hfd2 : HasFDerivAt (fderiv ℝ (paramQuadSurface p a b))
      (((-(a ^ 2)) • p0).smulRight p0 + ((-(b ^ 2)) • p1).smulRight p1) q := by
    rw [hfd]
    exact (hf0.smul_const p0).add (hf1.smul_const p1)
  ext i j
  rw [ruppeinerMetric_apply, hfd2.fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [p0, p1, ContinuousLinearMap.smulRight_apply]

/-- For $p \in (0, \infty)^2$ and $a, b > 0$, `paramQuadSurface p a b` defines a strictly
concave entropy surface on `Metric.ball 0 (min (p 0 / (2 * a ^ 2)) (p 1 / (2 * b ^ 2)))` with
positive radius. -/
theorem isConcaveEntropyOn_paramQuadSurface {p : Fin 2 → ℝ} (hp : p ∈ posOrthant 2)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < min (p 0 / (2 * a ^ 2)) (p 1 / (2 * b ^ 2)) ∧
      IsConcaveEntropyOn (paramQuadSurface p a b)
        (Metric.ball 0 (min (p 0 / (2 * a ^ 2)) (p 1 / (2 * b ^ 2)))) := by
  rw [mem_posOrthant_iff] at hp
  let R : ℝ := min (p 0 / (2 * a ^ 2)) (p 1 / (2 * b ^ 2))
  have hR : 0 < R := lt_min (div_pos (hp 0) (by positivity)) (div_pos (hp 1) (by positivity))
  refine ⟨hR, ?_⟩
  rw [isConcaveEntropyOn_iff]
  refine ⟨Metric.isOpen_ball, (paramQuadSurface_contDiff p a b).contDiffOn, fun q hq ↦ ⟨?_, ?_⟩⟩
  · have hq_norm : ‖q‖ < R := by
      rw [Metric.mem_ball, dist_zero_right] at hq
      exact hq
    have hnorm0 : |q 0| < R := by
      have h := PiLp.norm_apply_le (p := (2 : ENNReal)) q 0
      rw [Real.norm_eq_abs] at h
      exact lt_of_le_of_lt h hq_norm
    have hnorm1 : |q 1| < R := by
      have h := PiLp.norm_apply_le (p := (2 : ENNReal)) q 1
      rw [Real.norm_eq_abs] at h
      exact lt_of_le_of_lt h hq_norm
    have hb0 := (abs_lt.mp hnorm0).2
    have hb1 := (abs_lt.mp hnorm1).2
    have hR0 : R ≤ p 0 / (2 * a ^ 2) := min_le_left _ _
    have hR1 : R ≤ p 1 / (2 * b ^ 2) := min_le_right _ _
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
    intro i
    fin_cases i <;> dsimp
    · rw [beta_paramQuadSurface_zero]
      have hq0 : a ^ 2 * q 0 < p 0 / 2 := by
        calc a ^ 2 * q 0 < a ^ 2 * (p 0 / (2 * a ^ 2)) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le hb0 hR0) ha2
          _ = p 0 / 2 := by field_simp
      linarith [hp 0]
    · rw [beta_paramQuadSurface_one]
      have hq1 : b ^ 2 * q 1 < p 1 / 2 := by
        calc b ^ 2 * q 1 < b ^ 2 * (p 1 / (2 * b ^ 2)) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le hb1 hR1) hb2
          _ = p 1 / 2 := by field_simp
      linarith [hp 1]
  · rw [ruppeinerMetric_paramQuadSurface]
    refine Matrix.PosDef.diagonal (fun i ↦ ?_)
    fin_cases i
    · exact sq_pos_of_pos ha
    · exact sq_pos_of_pos hb

/-- Explicit level-set trajectory through the origin on `paramQuadSurface p a b`. -/
def paramQuadLevelCurve (p : Fin 2 → ℝ) (a b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ((p 0 / a ^ 2) * (1 - Real.cos t) - (p 1 / (a * b)) * Real.sin t) •
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
    ((p 1 / b ^ 2) * (1 - Real.cos t) + (p 0 / (a * b)) * Real.sin t) •
      (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))

theorem paramQuadLevelCurve_def (p : Fin 2 → ℝ) (a b t : ℝ) :
    paramQuadLevelCurve p a b t =
      ((p 0 / a ^ 2) * (1 - Real.cos t) - (p 1 / (a * b)) * Real.sin t) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        ((p 1 / b ^ 2) * (1 - Real.cos t) + (p 0 / (a * b)) * Real.sin t) •
          (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
  rw [paramQuadLevelCurve]

@[simp]
theorem paramQuadLevelCurve_apply_zero (p : Fin 2 → ℝ) (a b t : ℝ) :
    paramQuadLevelCurve p a b t 0 =
      (p 0 / a ^ 2) * (1 - Real.cos t) - (p 1 / (a * b)) * Real.sin t := by
  simp [paramQuadLevelCurve_def]

@[simp]
theorem paramQuadLevelCurve_apply_one (p : Fin 2 → ℝ) (a b t : ℝ) :
    paramQuadLevelCurve p a b t 1 =
      (p 1 / b ^ 2) * (1 - Real.cos t) + (p 0 / (a * b)) * Real.sin t := by
  simp [paramQuadLevelCurve_def]

@[simp]
theorem paramQuadLevelCurve_zero (p : Fin 2 → ℝ) (a b : ℝ) :
    paramQuadLevelCurve p a b 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- `paramQuadLevelCurve p a b` lies identically on the zero level set of
`paramQuadSurface p a b`. -/
theorem paramQuadSurface_paramQuadLevelCurve (p : Fin 2 → ℝ) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    paramQuadSurface p a b (paramQuadLevelCurve p a b t) = 0 := by
  rw [paramQuadSurface_def, paramQuadLevelCurve_apply_zero, paramQuadLevelCurve_apply_one]
  have htrig : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 :=
    eq_sub_of_add_eq (Real.cos_sq_add_sin_sq t)
  field_simp
  ring_nf
  rw [htrig]
  ring

private lemma paramQuadLevelCurve_hasDerivAt (p : Fin 2 → ℝ) (a b t : ℝ) :
    HasDerivAt (paramQuadLevelCurve p a b)
      (((p 0 / a ^ 2) * Real.sin t - (p 1 / (a * b)) * Real.cos t) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        ((p 1 / b ^ 2) * Real.sin t + (p 0 / (a * b)) * Real.cos t) •
          (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) t := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hc : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s) (Real.sin t) t := by
    simpa using (Real.hasDerivAt_cos t).const_sub (1 : ℝ)
  have h0 : HasDerivAt
      (fun s : ℝ ↦ ((p 0 / a ^ 2) * (1 - Real.cos s) - (p 1 / (a * b)) * Real.sin s) • e0)
      (((p 0 / a ^ 2) * Real.sin t - (p 1 / (a * b)) * Real.cos t) • e0) t := by
    have hd : HasDerivAt
        (fun s : ℝ ↦ (p 0 / a ^ 2) * (1 - Real.cos s) - (p 1 / (a * b)) * Real.sin s)
        ((p 0 / a ^ 2) * Real.sin t - (p 1 / (a * b)) * Real.cos t) t :=
      ((hc.const_mul (p 0 / a ^ 2)).sub
        ((Real.hasDerivAt_sin t).const_mul (p 1 / (a * b)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hd.smul_const e0
  have h1 : HasDerivAt
      (fun s : ℝ ↦ ((p 1 / b ^ 2) * (1 - Real.cos s) + (p 0 / (a * b)) * Real.sin s) • e1)
      (((p 1 / b ^ 2) * Real.sin t + (p 0 / (a * b)) * Real.cos t) • e1) t := by
    have hd : HasDerivAt
        (fun s : ℝ ↦ (p 1 / b ^ 2) * (1 - Real.cos s) + (p 0 / (a * b)) * Real.sin s)
        ((p 1 / b ^ 2) * Real.sin t + (p 0 / (a * b)) * Real.cos t) t :=
      ((hc.const_mul (p 1 / b ^ 2)).add
        ((Real.hasDerivAt_sin t).const_mul (p 0 / (a * b)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hd.smul_const e1
  have heq : (fun s : ℝ ↦
      ((p 0 / a ^ 2) * (1 - Real.cos s) - (p 1 / (a * b)) * Real.sin s) • e0 +
      ((p 1 / b ^ 2) * (1 - Real.cos s) + (p 0 / (a * b)) * Real.sin s) • e1) =
      paramQuadLevelCurve p a b := by
    ext s i
    rw [paramQuadLevelCurve_def]
  rw [← heq]
  exact h0.add h1

private lemma paramQuadLevelCurve_continuous (p : Fin 2 → ℝ) (a b : ℝ) :
    Continuous (paramQuadLevelCurve p a b) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (paramQuadLevelCurve_hasDerivAt p a b t).differentiableAt.continuousAt

private lemma paramQuadLevelCurve_contDeriv (p : Fin 2 → ℝ) (a b : ℝ) :
    Continuous (deriv (paramQuadLevelCurve p a b)) := by
  have hd : deriv (paramQuadLevelCurve p a b) = fun t : ℝ ↦
      ((p 0 / a ^ 2) * Real.sin t - (p 1 / (a * b)) * Real.cos t) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        ((p 1 / b ^ 2) * Real.sin t + (p 0 / (a * b)) * Real.cos t) •
          (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
    funext t
    exact (paramQuadLevelCurve_hasDerivAt p a b t).deriv
  rw [hd]
  continuity

/-- For any $R > 0$, `paramQuadLevelCurve p a b t` remains inside `Metric.ball 0 R` on a
symmetric closed interval `[-\delta, \delta]` with $\delta > 0$. -/
theorem paramQuadLevelCurve_mem_ball (p : Fin 2 → ℝ) (a b : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (-δ) δ, paramQuadLevelCurve p a b t ∈ Metric.ball 0 R := by
  have hopen : IsOpen {t : ℝ | paramQuadLevelCurve p a b t ∈ Metric.ball 0 R} :=
    Metric.isOpen_ball.preimage (paramQuadLevelCurve_continuous p a b)
  have hmem0 : (0 : ℝ) ∈ {t : ℝ | paramQuadLevelCurve p a b t ∈ Metric.ball 0 R} := by
    simp [hR]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem0)
  refine ⟨ε / 2, by positivity, fun t ht ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Derivative of channel-`0` conjugate intensity along `paramQuadLevelCurve p a b` at $t = 0$.
-/
theorem hasDerivAt_beta_paramQuadLevelCurve_zero (p : Fin 2 → ℝ) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    HasDerivAt (fun t ↦ beta (paramQuadSurface p a b) 0 (paramQuadLevelCurve p a b t))
      ((a / b) * p 1) 0 := by
  have hfun : (fun t ↦ beta (paramQuadSurface p a b) 0 (paramQuadLevelCurve p a b t)) =
      fun t ↦ p 0 * Real.cos t + ((a / b) * p 1) * Real.sin t := by
    ext t
    rw [beta_paramQuadSurface_zero, paramQuadLevelCurve_apply_zero]
    field_simp
    ring
  rw [hfun]
  have hd : HasDerivAt (fun t ↦ p 0 * Real.cos t + ((a / b) * p 1) * Real.sin t)
      (p 0 * (-Real.sin 0) + ((a / b) * p 1) * Real.cos 0) 0 :=
    (((Real.hasDerivAt_cos 0).const_mul (p 0)).add
      ((Real.hasDerivAt_sin 0).const_mul ((a / b) * p 1))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  simpa using hd

/-- Derivative of channel-`1` conjugate intensity along `paramQuadLevelCurve p a b` at $t = 0$.
-/
theorem hasDerivAt_beta_paramQuadLevelCurve_one (p : Fin 2 → ℝ) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    HasDerivAt (fun t ↦ beta (paramQuadSurface p a b) 1 (paramQuadLevelCurve p a b t))
      (-(b / a) * p 0) 0 := by
  have hfun : (fun t ↦ beta (paramQuadSurface p a b) 1 (paramQuadLevelCurve p a b t)) =
      fun t ↦ p 1 * Real.cos t - ((b / a) * p 0) * Real.sin t := by
    ext t
    rw [beta_paramQuadSurface_one, paramQuadLevelCurve_apply_one]
    field_simp
    ring
  rw [hfun]
  have hd : HasDerivAt (fun t ↦ p 1 * Real.cos t - ((b / a) * p 0) * Real.sin t)
      (p 1 * (-Real.sin 0) - ((b / a) * p 0) * Real.cos 0) 0 :=
    (((Real.hasDerivAt_cos 0).const_mul (p 1)).sub
      ((Real.hasDerivAt_sin 0).const_mul ((b / a) * p 0))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  simpa [neg_mul] using hd

/-! ### Refutation of nontrivial universal first integrals -/

/-- Any differentiable function $F(\beta)$ on $(0, \infty)^2$ whose pullback along every
level-set trajectory of every strictly concave entropy surface has vanishing derivative must be
constant on $(0, \infty)^2$. -/
theorem const_of_universal_first_integral {F : (Fin 2 → ℝ) → ℝ}
    (hF : DifferentiableOn ℝ F (posOrthant 2))
    (hFI : ∀ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
        a < b →
        IsConcaveEntropyOn S Ω →
        (∀ t ∈ Set.Icc a b, γ t ∈ Ω) →
        (∀ t ∈ Set.Icc a b, DifferentiableAt ℝ γ t) →
        ContinuousOn (deriv γ) (Set.Icc a b) →
        (∀ t ∈ Set.Icc a b, HasDerivAt (fun u ↦ S (γ u)) 0 t) →
        ∀ t ∈ Set.Ioo a b,
          HasDerivAt (fun u ↦ F (fun i ↦ beta S i (γ u))) 0 t) :
    ∀ p₁ ∈ posOrthant 2, ∀ p₂ ∈ posOrthant 2, F p₁ = F p₂ := by
  have hfderiv_zero : ∀ p ∈ posOrthant 2, fderiv ℝ F p = 0 := by
    intro p hp
    have hrel : ∀ {a b : ℝ}, 0 < a → 0 < b →
        ((a / b) * p 1) * fderiv ℝ F p (Pi.single 0 1) +
          (-(b / a) * p 0) * fderiv ℝ F p (Pi.single 1 1) = 0 := by
      intro a b ha hb
      obtain ⟨hR, hS⟩ := isConcaveEntropyOn_paramQuadSurface hp ha hb
      obtain ⟨δ, hδ, hball⟩ := paramQuadLevelCurve_mem_ball p a b hR
      have hconst : ∀ t ∈ Set.Icc (-δ) δ,
          HasDerivAt (fun u ↦ paramQuadSurface p a b (paramQuadLevelCurve p a b u)) 0 t := by
        intro t _
        have hzero : (fun u ↦ paramQuadSurface p a b (paramQuadLevelCurve p a b u)) =
            fun _ ↦ 0 := by
          ext u
          exact paramQuadSurface_paramQuadLevelCurve p ha.ne' hb.ne' u
        rw [hzero]
        exact hasDerivAt_const t 0
      have h0_FI := hFI (paramQuadSurface p a b) _ (paramQuadLevelCurve p a b) (-δ) δ
        (by linarith) hS hball
        (fun t _ ↦ (paramQuadLevelCurve_hasDerivAt p a b t).differentiableAt)
        (paramQuadLevelCurve_contDeriv p a b).continuousOn hconst 0
        ⟨neg_lt_zero.mpr hδ, hδ⟩
      have hv_deriv : HasDerivAt
          (fun u i ↦ beta (paramQuadSurface p a b) i (paramQuadLevelCurve p a b u))
          (((a / b) * p 1) • Pi.single 0 (1 : ℝ) + (-(b / a) * p 0) • Pi.single 1 (1 : ℝ))
          0 := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · simpa [Pi.single_apply] using
            hasDerivAt_beta_paramQuadLevelCurve_zero p ha.ne' hb.ne'
        · simpa [Pi.single_apply] using
            hasDerivAt_beta_paramQuadLevelCurve_one p ha.ne' hb.ne'
      have hFat : DifferentiableAt ℝ F p :=
        hF.differentiableAt ((isOpen_posOrthant 2).mem_nhds hp)
      have hcomp := hFat.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv_deriv
        (by simp [beta_paramQuadSurface_at_zero])
      have heq := hcomp.unique h0_FI
      simpa [map_add, map_smul, smul_eq_mul] using heq
    have h11 := hrel (a := 1) (b := 1) one_pos one_pos
    have h21 := hrel (a := 2) (b := 1) (by norm_num) one_pos
    have hp0 : 0 < p 0 := (mem_posOrthant_iff.mp hp) 0
    have hp1 : 0 < p 1 := (mem_posOrthant_iff.mp hp) 1
    have hd1 : fderiv ℝ F p (Pi.single 1 1) = 0 := by
      have hmul : p 0 * fderiv ℝ F p (Pi.single 1 1) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hp0.ne'
    have hd0 : fderiv ℝ F p (Pi.single 0 1) = 0 := by
      have hmul : p 1 * fderiv ℝ F p (Pi.single 0 1) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hp1.ne'
    ext w
    have hw : w = w 0 • Pi.single 0 (1 : ℝ) + w 1 • Pi.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hw]
    simp [map_add, map_smul, hd0, hd1]
  intro p₁ hp₁ p₂ hp₂
  refine (convex_posOrthant 2).is_const_of_fderivWithin_eq_zero
    (hF.mono subset_rfl) (fun p hp ↦ ?_) hp₁ hp₂
  rw [fderivWithin_of_isOpen (isOpen_posOrthant 2) hp]
  exact hfderiv_zero p hp

/-- No non-constant $C^1$ function $F(\beta)$ on $(0, \infty)^2$ can be a first integral of the
entropy level-set flow for every strictly concave entropy surface. -/
theorem refute_universal_first_integral_nontrivial :
    ¬ ∃ F : (Fin 2 → ℝ) → ℝ,
      ContDiffOn ℝ 1 F (posOrthant 2) ∧
      (∀ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
          (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
          a < b →
          IsConcaveEntropyOn S Ω →
          (∀ t ∈ Set.Icc a b, γ t ∈ Ω) →
          (∀ t ∈ Set.Icc a b, DifferentiableAt ℝ γ t) →
          ContinuousOn (deriv γ) (Set.Icc a b) →
          (∀ t ∈ Set.Icc a b, HasDerivAt (fun u ↦ S (γ u)) 0 t) →
          ∀ t ∈ Set.Ioo a b,
            HasDerivAt (fun u ↦ F (fun i ↦ beta S i (γ u))) 0 t) ∧
      ∃ p₁ ∈ posOrthant 2, ∃ p₂ ∈ posOrthant 2, F p₁ ≠ F p₂ := by
  rintro ⟨F, hF, hFI, p₁, hp₁, p₂, hp₂, hne⟩
  exact hne (const_of_universal_first_integral
    (hF.differentiableOn one_ne_zero) hFI p₁ hp₁ p₂ hp₂)

/-! ### Refutation of SM S1 separated PDE system Eqs. (S1)--(S2) -/

/-- Any $C^1$ solution $F$ on $(0, \infty)^n$ ($n \ge 2$) of the separated PDE system
$\beta_j \partial_i F = \beta_i \partial_j F$ ($i \neq j$) and
$\partial_i F = \lambda(\beta) F / \beta_i$ must be constant on $(0, \infty)^n$. -/
theorem const_of_sm1_pde_system {n : ℕ} (hn : 2 ≤ n) {F : (Fin n → ℝ) → ℝ}
    (hF : ContDiffOn ℝ 1 F (posOrthant n))
    (hS1 : ∀ p ∈ posOrthant n, ∀ i j : Fin n, i ≠ j →
      fderiv ℝ F p (Pi.single i 1) * p j = fderiv ℝ F p (Pi.single j 1) * p i)
    (hS2 : ∀ p ∈ posOrthant n, ∃ lam : ℝ, ∀ i : Fin n,
      fderiv ℝ F p (Pi.single i 1) = lam * F p / p i) :
    ∀ p₁ ∈ posOrthant n, ∀ p₂ ∈ posOrthant n, F p₁ = F p₂ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hf_ne : ∀ p ∈ posOrthant n, p i0 ≠ p i1 → fderiv ℝ F p = 0 := by
    intro p hp hp01
    obtain ⟨lam, hlam⟩ := hS2 p hp
    have hp_pos := mem_posOrthant_iff.mp hp
    have hp0_ne : p i0 ≠ 0 := (hp_pos i0).ne'
    have hp1_ne : p i1 ≠ 0 := (hp_pos i1).ne'
    have hcross := hS1 p hp i0 i1 hi01
    rw [hlam i0, hlam i1] at hcross
    have hmul : lam * F p * (p i1 ^ 2 - p i0 ^ 2) = 0 := by
      have h1 : lam * F p / p i0 * p i1 * (p i0 * p i1) = lam * F p * p i1 ^ 2 := by
        field_simp
      have h2 : lam * F p / p i1 * p i0 * (p i0 * p i1) = lam * F p * p i0 ^ 2 := by
        field_simp
      have h12 : lam * F p * p i1 ^ 2 = lam * F p * p i0 ^ 2 := by
        rw [← h1, ← h2, hcross]
      linarith
    have hsq_ne : p i1 ^ 2 - p i0 ^ 2 ≠ 0 := by
      rw [sq_sub_sq]
      exact mul_ne_zero (by linarith [hp_pos i0, hp_pos i1]) (sub_ne_zero.mpr hp01.symm)
    have hlamF : lam * F p = 0 := (mul_eq_zero.mp hmul).resolve_right hsq_ne
    have hpartial : ∀ k : Fin n, fderiv ℝ F p (Pi.single k 1) = 0 := by
      intro k
      rw [hlam k, hlamF, zero_div]
    ext v
    have hv : v = ∑ k : Fin n, v k • Pi.single k (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, hpartial]
  have hf_all : ∀ p ∈ posOrthant n, fderiv ℝ F p = 0 := by
    intro p hp
    by_cases hp01 : p i0 = p i1
    · let q : ℝ → (Fin n → ℝ) := fun t ↦ p + t • Pi.single i0 (1 : ℝ)
      have hq_mem : ∀ t ∈ Set.Ioi (0 : ℝ), q t ∈ posOrthant n := by
        intro t ht
        rw [mem_posOrthant_iff]
        intro k
        by_cases hk : k = i0
        · have hpk : 0 < p i0 := mem_posOrthant_iff.mp hp i0
          have ht0 : 0 < t := ht
          rw [hk]
          simp only [q, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          linarith
        · have hpk : 0 < p k := mem_posOrthant_iff.mp hp k
          simpa [q, Pi.single_eq_of_ne hk] using hpk
      have hq_ne : ∀ t ∈ Set.Ioi (0 : ℝ), q t i0 ≠ q t i1 := by
        intro t ht
        have ht0 : 0 < t := ht
        simp only [q, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hi01.symm, smul_eq_mul, mul_one, mul_zero, add_zero]
        linarith
      have hfq : ∀ t ∈ Set.Ioi (0 : ℝ), fderiv ℝ F (q t) = 0 :=
        fun t ht ↦ hf_ne (q t) (hq_mem t ht) (hq_ne t ht)
      have hcont : ContinuousOn (fderiv ℝ F) (posOrthant n) :=
        hF.continuousOn_fderiv_of_isOpen (isOpen_posOrthant n) le_rfl
      have hq_cont : Continuous q :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hq0 : q 0 = p := by simp [q]
      have htend_q : Filter.Tendsto q (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhdsWithin p (posOrthant n)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin hq_mem⟩
        simpa [hq0] using
          (hq_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have htend1 : Filter.Tendsto (fun t ↦ fderiv ℝ F (q t))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (fderiv ℝ F p)) :=
        (hcont.continuousWithinAt hp).tendsto.comp htend_q
      have htend2 : Filter.Tendsto (fun t ↦ fderiv ℝ F (q t))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
        tendsto_const_nhds.congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hfq t ht).symm)
      exact tendsto_nhds_unique htend1 htend2
    · exact hf_ne p hp hp01
  intro p₁ hp₁ p₂ hp₂
  refine (convex_posOrthant n).is_const_of_fderivWithin_eq_zero
    (hF.differentiableOn one_ne_zero) (fun p hp ↦ ?_) hp₁ hp₂
  rw [fderivWithin_of_isOpen (isOpen_posOrthant n) hp]
  exact hf_all p hp

/-- For every $n \ge 2$, the separated PDE system has no non-constant $C^1$ solution on
$(0, \infty)^n$. -/
theorem refute_sm1_pde_system_nontrivial (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∃ F : (Fin n → ℝ) → ℝ,
      ContDiffOn ℝ 1 F (posOrthant n) ∧
      (∀ p ∈ posOrthant n, ∀ i j : Fin n, i ≠ j →
        fderiv ℝ F p (Pi.single i 1) * p j = fderiv ℝ F p (Pi.single j 1) * p i) ∧
      (∀ p ∈ posOrthant n, ∃ lam : ℝ, ∀ i : Fin n,
        fderiv ℝ F p (Pi.single i 1) = lam * F p / p i) ∧
      ∃ p₁ ∈ posOrthant n, ∃ p₂ ∈ posOrthant n, F p₁ ≠ F p₂ := by
  rintro ⟨F, hF, hS1, hS2, p₁, hp₁, p₂, hp₂, hne⟩
  exact hne (const_of_sm1_pde_system hn hF hS1 hS2 p₁ hp₁ p₂ hp₂)

/-! ### Refutation of uniqueness up to overall scalar rescaling on a fixed surface -/

private lemma decoupledQuadEntropy_beta_norm_sq (q : EuclideanSpace ℝ (Fin 2)) :
    (beta decoupledQuadEntropy 0 q) ^ 2 + (beta decoupledQuadEntropy 1 q) ^ 2 =
      200 - 4 * decoupledQuadEntropy q := by
  rw [beta_decoupledQuadEntropy_zero, beta_decoupledQuadEntropy_one, decoupledQuadEntropy_def]
  ring

/-- Explicit witness on the fixed strictly concave surface `decoupledQuadEntropy` over
`Metric.ball 0 1`: both $F_1(\beta) = \beta_0^2 + \beta_1^2$ and
$F_2(\beta) = (\beta_0^2 + \beta_1^2)^2$ are $C^1$, non-constant on the image of $\beta$, and
have vanishing derivative along every level-set trajectory, yet $F_2$ is not an overall scalar
multiple of $F_1$. -/
theorem decoupled_first_integral_nonunique_witness :
    ∃ (F₁ F₂ : (Fin 2 → ℝ) → ℝ),
      ContDiff ℝ 1 F₁ ∧ ContDiff ℝ 1 F₂ ∧
      (∀ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        γ t ∈ Metric.ball 0 1 →
        DifferentiableAt ℝ γ t →
        HasDerivAt (fun u ↦ decoupledQuadEntropy (γ u)) 0 t →
        HasDerivAt (fun u ↦ F₁ (fun i ↦ beta decoupledQuadEntropy i (γ u))) 0 t ∧
        HasDerivAt (fun u ↦ F₂ (fun i ↦ beta decoupledQuadEntropy i (γ u))) 0 t) ∧
      (∃ q₁ ∈ Metric.ball 0 1, ∃ q₂ ∈ Metric.ball 0 1,
        F₁ (fun i ↦ beta decoupledQuadEntropy i q₁) ≠
          F₁ (fun i ↦ beta decoupledQuadEntropy i q₂)) ∧
      (∃ q₁ ∈ Metric.ball 0 1, ∃ q₂ ∈ Metric.ball 0 1,
        F₂ (fun i ↦ beta decoupledQuadEntropy i q₁) ≠
          F₂ (fun i ↦ beta decoupledQuadEntropy i q₂)) ∧
      ¬ ∃ c : ℝ, ∀ q ∈ Metric.ball 0 1,
        F₂ (fun i ↦ beta decoupledQuadEntropy i q) =
          c * F₁ (fun i ↦ beta decoupledQuadEntropy i q) := by
  let F₁ : (Fin 2 → ℝ) → ℝ := fun β ↦ β 0 ^ 2 + β 1 ^ 2
  let F₂ : (Fin 2 → ℝ) → ℝ := fun β ↦ (β 0 ^ 2 + β 1 ^ 2) ^ 2
  have hc0 : ContDiff ℝ 1 (fun β : Fin 2 → ℝ ↦ β 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff (𝕜 := ℝ) (n := 1)
  have hc1 : ContDiff ℝ 1 (fun β : Fin 2 → ℝ ↦ β 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff (𝕜 := ℝ) (n := 1)
  have hF1_cd : ContDiff ℝ 1 F₁ := (hc0.pow 2).add (hc1.pow 2)
  have hF2_cd : ContDiff ℝ 1 F₂ := hF1_cd.pow 2
  let q₁ : EuclideanSpace ℝ (Fin 2) := 0
  let q₂ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hq₁ : q₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.mem_ball_self zero_lt_one
  have hq₂ : q₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    simp only [q₂, norm_smul, Real.norm_eq_abs, PiLp.norm_single]
    norm_num
  have hv₁ : F₁ (fun i ↦ beta decoupledQuadEntropy i q₁) = 200 := by
    simp [F₁, q₁]
    norm_num
  have hv₂ : F₁ (fun i ↦ beta decoupledQuadEntropy i q₂) = 181 := by
    simp [F₁, q₂]
    norm_num
  have hw₁ : F₂ (fun i ↦ beta decoupledQuadEntropy i q₁) = 40000 := by
    change (F₁ (fun i ↦ beta decoupledQuadEntropy i q₁)) ^ 2 = 40000
    rw [hv₁]
    norm_num
  have hw₂ : F₂ (fun i ↦ beta decoupledQuadEntropy i q₂) = 32761 := by
    change (F₁ (fun i ↦ beta decoupledQuadEntropy i q₂)) ^ 2 = 32761
    rw [hv₂]
    norm_num
  refine ⟨F₁, F₂, hF1_cd, hF2_cd, ?_, ⟨q₁, hq₁, q₂, hq₂, ?_⟩, ⟨q₁, hq₁, q₂, hq₂, ?_⟩, ?_⟩
  · intro γ t _ _ hlev
    have heq1 : (fun u ↦ F₁ (fun i ↦ beta decoupledQuadEntropy i (γ u))) =
        fun u ↦ 200 - 4 * decoupledQuadEntropy (γ u) := by
      ext u
      exact decoupledQuadEntropy_beta_norm_sq (γ u)
    have hd1 : HasDerivAt (fun u ↦ F₁ (fun i ↦ beta decoupledQuadEntropy i (γ u))) 0 t := by
      rw [heq1]
      simpa using (hlev.const_mul 4).const_sub (200 : ℝ)
    have hd2 : HasDerivAt (fun u ↦ F₂ (fun i ↦ beta decoupledQuadEntropy i (γ u))) 0 t := by
      have heq2 : (fun u ↦ F₂ (fun i ↦ beta decoupledQuadEntropy i (γ u))) =
          fun u ↦ (F₁ (fun i ↦ beta decoupledQuadEntropy i (γ u))) ^ 2 := rfl
      rw [heq2]
      convert HasDerivAt.pow hd1 2 using 1
      ring
    exact ⟨hd1, hd2⟩
  · rw [hv₁, hv₂]; norm_num
  · rw [hw₁, hw₂]; norm_num
  · rintro ⟨c, hc⟩
    have hc1 := hc q₁ hq₁
    have hc2 := hc q₂ hq₂
    rw [hw₁, hv₁] at hc1
    rw [hw₂, hv₂] at hc2
    linarith

/-- Even for a fixed strictly concave entropy surface on a convex open domain, non-constant $C^1$
first integrals $F(\beta)$ of the entropy level-set flow are not unique up to overall scalar
rescaling. -/
theorem refute_first_integral_unique_up_to_scaling :
    ¬ ∀ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        (F₁ F₂ : (Fin 2 → ℝ) → ℝ),
        IsConcaveEntropyOn S Ω → Convex ℝ Ω →
        ContDiff ℝ 1 F₁ → ContDiff ℝ 1 F₂ →
        (∀ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
          γ t ∈ Ω → DifferentiableAt ℝ γ t →
          HasDerivAt (fun u ↦ S (γ u)) 0 t →
          HasDerivAt (fun u ↦ F₁ (fun i ↦ beta S i (γ u))) 0 t) →
        (∀ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
          γ t ∈ Ω → DifferentiableAt ℝ γ t →
          HasDerivAt (fun u ↦ S (γ u)) 0 t →
          HasDerivAt (fun u ↦ F₂ (fun i ↦ beta S i (γ u))) 0 t) →
        (∃ q₁ ∈ Ω, ∃ q₂ ∈ Ω, F₁ (fun i ↦ beta S i q₁) ≠ F₁ (fun i ↦ beta S i q₂)) →
        (∃ q₁ ∈ Ω, ∃ q₂ ∈ Ω, F₂ (fun i ↦ beta S i q₁) ≠ F₂ (fun i ↦ beta S i q₂)) →
        ∃ c : ℝ, ∀ q ∈ Ω, F₂ (fun i ↦ beta S i q) = c * F₁ (fun i ↦ beta S i q) := by
  intro h
  obtain ⟨F₁, F₂, hF1, hF2, hder, hne1, hne2, hscale⟩ :=
    decoupled_first_integral_nonunique_witness
  exact hscale (h decoupledQuadEntropy (Metric.ball 0 1) F₁ F₂
    isConcaveEntropyOn_decoupledQuadEntropy (convex_ball 0 1) hF1 hF2
    (fun γ t hγ hγd hlev ↦ (hder γ t hγ hγd hlev).1)
    (fun γ t hγ hγd hlev ↦ (hder γ t hγ hγd hlev).2) hne1 hne2)

end

end

end Papers.arxiv_2605_15653
