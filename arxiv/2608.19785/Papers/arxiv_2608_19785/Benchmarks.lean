module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Murari, Erik Jansson, Chris Budd OBE,
   and Carola-Bibiane Schönlieb, "Learning piecewise-smooth dynamical systems", arXiv:2608.19785,
   https://arxiv.org/abs/2608.19785. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.JumpRelu
public import Papers.arxiv_2608_19785.PiecewiseSystems

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Benchmark Piecewise-Smooth Dynamical Systems

Formalizes the Figure 3 toy Filippov system and Benchmarks A, B, and C from Sections 2 and 5 of
Davide Murari, Erik Jansson, Chris Budd OBE, and Carola-Bibiane Schönlieb, *Learning
piecewise-smooth dynamical systems* (`arXiv:2608.19785`, dated `2026-08-20`).

## Main declarations

- **Figure 3 toy Filippov system**: `Papers.arxiv_2608_19785.toySwitching`,
  `Papers.arxiv_2608_19785.toy_attracting_iff`, `Papers.arxiv_2608_19785.toy_slidingField_eq`.
- **Benchmark A (piecewise-linear oscillator)**: `Papers.arxiv_2608_19785.benchmarkAPartition`,
  `Papers.arxiv_2608_19785.benchmarkAPartition_isPartitionCover`,
  `Papers.arxiv_2608_19785.benchmarkAField`, `Papers.arxiv_2608_19785.benchmarkAFExt`,
  `Papers.arxiv_2608_19785.benchmarkA_isPiecewiseC1`.
- **Benchmark B (dry-friction oscillator)**: `Papers.arxiv_2608_19785.dryFrictionSwitching`,
  `Papers.arxiv_2608_19785.dryFriction_attracting_iff`,
  `Papers.arxiv_2608_19785.dryFriction_slidingField_eq_zero`.
- **Benchmark C (PP04 ice-age climate model)**: `Papers.arxiv_2608_19785.PP04Coefficients`,
  `Papers.arxiv_2608_19785.pp04PaperCoefficients`, `Papers.arxiv_2608_19785.pp04Hyperplane`,
  `Papers.arxiv_2608_19785.pp04Switching`, `Papers.arxiv_2608_19785.pp04Field`,
  `Papers.arxiv_2608_19785.pp04Partition`, `Papers.arxiv_2608_19785.pp04FExt`,
  `Papers.arxiv_2608_19785.pp04_isPiecewiseC1`,
  `Papers.arxiv_2608_19785.pp04PaperCoefficients_nondegenerate`.

## Source correspondence

From `arXiv:2608.19785` (`arXiv:2608.19785`, dated `2026-08-20`):
- `\label{fig:switching-geometry}` (`mainArxiv.tex:279`): `toySwitching`, `toy_attracting_iff`,
  `toy_slidingField_eq`.
- `\label{eq:pw-oscillator}` (`mainArxiv.tex:900-917, 1154-1164`): `benchmarkAPartition`,
  `benchmarkAPartition_isPartitionCover`, `benchmarkAField`, `benchmarkAFExt`,
  `benchmarkA_isPiecewiseC1`.
- `\label{eq:dry-friction}` (`mainArxiv.tex:927-945`): `dryFrictionSwitching`,
  `dryFriction_attracting_iff`, `dryFriction_slidingField_eq_zero`.
- `\label{eq:pp04}` (`mainArxiv.tex:950-972`): `PP04Coefficients`, `pp04PaperCoefficients`,
  `pp04Hyperplane`, `pp04Switching`, `pp04Field`, `pp04Partition`, `pp04FExt`,
  `pp04_isPiecewiseC1`, `pp04PaperCoefficients_nondegenerate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_19785

open Filter MeasureTheory Set
open scoped InnerProductSpace

/-! ### 1. Figure 3 Toy Filippov System -/

section ToyFilippov

/-- **Figure 3 Toy Filippov System** (`fig:switching-geometry`, `mainArxiv.tex:279`):
`q' = p`, `p' = -q + sign(1 - p)` across `Σ = {p = 1}` (`s(q, p) = p - 1`). -/
def toySwitching : HyperplaneSwitching 2 where
  hyperplane := ⟨vec2 0 1, -1⟩
  fPlus := fun x _ ↦ vec2 (x.ofLp 1) (-x.ofLp 0 - 1)
  fMinus := fun x _ ↦ vec2 (x.ofLp 1) (-x.ofLp 0 + 1)

/-- For the toy system on `Σ = {p = 1}`, attracting sliding holds iff `-1 < q < 1`
(`mainArxiv.tex:279`). -/
theorem toy_attracting_iff (q t : ℝ) :
    IsAttractingAt toySwitching (vec2 q 1) t ↔ -1 < q ∧ q < 1 := by
  simp only [isAttractingAt_iff, normalVelPlus_def, normalVelMinus_def, toySwitching, inner_vec2,
    vec2_zero, vec2_one, zero_mul, zero_add, one_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- On `Σ = {p = 1}`, the toy system's Filippov sliding vector field is `(1, 0)`
(`mainArxiv.tex:279`). -/
theorem toy_slidingField_eq (q t : ℝ) :
    slidingField toySwitching (vec2 q 1) t = vec2 1 0 := by
  have hvp : normalVelPlus toySwitching (vec2 q 1) t = -q - 1 := by
    simp [normalVelPlus_def, toySwitching, inner_vec2]
  have hvm : normalVelMinus toySwitching (vec2 q 1) t = -q + 1 := by
    simp [normalVelMinus_def, toySwitching, inner_vec2]
  have hα : slidingAlpha toySwitching (vec2 q 1) t = (1 - q) / 2 := by
    rw [slidingAlpha_def, hvp, hvm]
    field_simp
    ring
  ext i
  fin_cases i
  · rw [slidingField_def, hα]; simp [toySwitching]
  · rw [slidingField_def, hα]; simp [toySwitching]; ring

end ToyFilippov

/-! ### 2. Benchmark A: Piecewise-Linear Oscillator -/

section BenchmarkA

/-- **Benchmark A Partition** (`eq:pw-oscillator`, `mainArxiv.tex:900-917, 1154-1164`):
three open cells `P_0 = {q < -1}`, `P_1 = {-1 < q < 1}`, `P_2 = {q > 1}` in `ℝ^2`. -/
def benchmarkAPartition : PolyhedralPartition 2 3 where
  cells k := match k with
    | ⟨0, _⟩ => ⟨1, Matrix.of fun _ j ↦ if j.val = 0 then 1 else 0, fun _ ↦ -1⟩
    | ⟨1, _⟩ => ⟨2, Matrix.of fun i j ↦ if j.val = 0 then (if i.val = 0 then -1 else 1) else 0,
        fun _ ↦ 1⟩
    | ⟨2, _⟩ => ⟨1, Matrix.of fun _ j ↦ if j.val = 0 then -1 else 0, fun _ ↦ -1⟩

lemma benchmarkAPartition_cell_zero :
    benchmarkAPartition.cells 0 =
      ⟨1, Matrix.of fun _ j ↦ if j.val = 0 then 1 else 0, fun _ ↦ -1⟩ := rfl

lemma benchmarkAPartition_cell_one :
    benchmarkAPartition.cells 1 =
      ⟨2, Matrix.of fun i j ↦ if j.val = 0 then (if i.val = 0 then -1 else 1) else 0,
        fun _ ↦ 1⟩ := rfl

lemma benchmarkAPartition_cell_two :
    benchmarkAPartition.cells 2 =
      ⟨1, Matrix.of fun _ j ↦ if j.val = 0 then -1 else 0, fun _ ↦ -1⟩ := rfl

/-- Cell `0` membership characterization `{x | x 0 < -1}` for Benchmark A. -/
@[grind =]
theorem mem_benchmarkACell_zero_iff (x : Fin 2 → ℝ) :
    x ∈ (benchmarkAPartition.cells 0).region ↔ x 0 < -1 := by
  simp [PolyhedralCell.mem_region_iff, benchmarkAPartition, Matrix.mulVec, dotProduct]

/-- Cell `1` membership characterization `{x | -1 < x 0 ∧ x 0 < 1}` for Benchmark A. -/
@[grind =]
theorem mem_benchmarkACell_one_iff (x : Fin 2 → ℝ) :
    x ∈ (benchmarkAPartition.cells 1).region ↔ -1 < x 0 ∧ x 0 < 1 := by
  simp only [PolyhedralCell.mem_region_iff, benchmarkAPartition, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fin.forall_fin_two, Fin.isValue, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, ↓reduceIte, one_ne_zero, zero_mul, add_zero, neg_mul, one_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Cell `2` membership characterization `{x | 1 < x 0}` for Benchmark A. -/
@[grind =]
theorem mem_benchmarkACell_two_iff (x : Fin 2 → ℝ) :
    x ∈ (benchmarkAPartition.cells 2).region ↔ 1 < x 0 := by
  simp only [PolyhedralCell.mem_region_iff, benchmarkAPartition, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte,
    one_ne_zero, zero_mul, add_zero, neg_mul, one_mul, Fin.forall_fin_one]
  constructor <;> intro h <;> linarith

/-- `benchmarkAPartition` is a genuine disjoint partition cover of `ℝ^2`. -/
theorem benchmarkAPartition_isPartitionCover : IsPartitionCover benchmarkAPartition := by
  refine ⟨?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j
    · exact hij rfl
    · have h0 : x ∈ (benchmarkAPartition.cells 0).region := hxi
      have h1 : x ∈ (benchmarkAPartition.cells 1).region := hxj
      rw [mem_benchmarkACell_zero_iff] at h0; rw [mem_benchmarkACell_one_iff] at h1; linarith
    · have h0 : x ∈ (benchmarkAPartition.cells 0).region := hxi
      have h2 : x ∈ (benchmarkAPartition.cells 2).region := hxj
      rw [mem_benchmarkACell_zero_iff] at h0; rw [mem_benchmarkACell_two_iff] at h2; linarith
    · have h1 : x ∈ (benchmarkAPartition.cells 1).region := hxi
      have h0 : x ∈ (benchmarkAPartition.cells 0).region := hxj
      rw [mem_benchmarkACell_one_iff] at h1; rw [mem_benchmarkACell_zero_iff] at h0; linarith
    · exact hij rfl
    · have h1 : x ∈ (benchmarkAPartition.cells 1).region := hxi
      have h2 : x ∈ (benchmarkAPartition.cells 2).region := hxj
      rw [mem_benchmarkACell_one_iff] at h1; rw [mem_benchmarkACell_two_iff] at h2; linarith
    · have h2 : x ∈ (benchmarkAPartition.cells 2).region := hxi
      have h0 : x ∈ (benchmarkAPartition.cells 0).region := hxj
      rw [mem_benchmarkACell_two_iff] at h2; rw [mem_benchmarkACell_zero_iff] at h0; linarith
    · have h2 : x ∈ (benchmarkAPartition.cells 2).region := hxi
      have h1 : x ∈ (benchmarkAPartition.cells 1).region := hxj
      rw [mem_benchmarkACell_two_iff] at h2; rw [mem_benchmarkACell_one_iff] at h1; linarith
    · exact hij rfl
  · rcases lt_trichotomy (x 0) (-1) with hlt1 | heq1 | hgt1
    · exact Set.mem_iUnion.mpr ⟨0, subset_closure (mem_benchmarkACell_zero_iff x |>.mpr hlt1)⟩
    · refine Set.mem_iUnion.mpr ⟨0, mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
      let y : Fin 2 → ℝ := ![x 0 - r / 2, x 1]
      refine ⟨y, hball ?_, mem_benchmarkACell_zero_iff y |>.mpr (by simp [y]; linarith)⟩
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i
      fin_cases i
      · dsimp only [y]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, dist_self_add_left,
          sub_eq_add_neg, norm_neg, Real.norm_of_nonneg (half_pos hr).le]
        linarith
      · simp [y, hr]
    · rcases lt_trichotomy (x 0) 1 with hlt2 | heq2 | hgt2
      · exact Set.mem_iUnion.mpr
          ⟨1, subset_closure (mem_benchmarkACell_one_iff x |>.mpr ⟨hgt1, hlt2⟩)⟩
      · refine Set.mem_iUnion.mpr ⟨2, mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
        let y : Fin 2 → ℝ := ![x 0 + r / 2, x 1]
        refine ⟨y, hball ?_, mem_benchmarkACell_two_iff y |>.mpr (by simp [y]; linarith)⟩
        rw [Metric.mem_ball, dist_pi_lt_iff hr]
        intro i
        fin_cases i
        · dsimp only [y]
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, dist_self_add_left,
            Real.norm_of_nonneg (half_pos hr).le]
          linarith
        · simp [y, hr]
      · exact Set.mem_iUnion.mpr ⟨2, subset_closure (mem_benchmarkACell_two_iff x |>.mpr hgt2)⟩

/-- **Benchmark A Vector Field** (`eq:pw-oscillator`, `mainArxiv.tex:900-913`). -/
noncomputable def benchmarkAField (x : Fin 2 → ℝ) (_t : ℝ) : Fin 2 → ℝ :=
  let α : ℝ := if x 0 < -1 then 9 / 10 else if x 0 < 1 then -(9 / 10) else 9 / 10
  ![x 1, -x 0 - α * x 1]

lemma benchmarkAField_def (x : Fin 2 → ℝ) (t : ℝ) :
    benchmarkAField x t =
      let α : ℝ := if x 0 < -1 then 9 / 10 else if x 0 < 1 then -(9 / 10) else 9 / 10
      ![x 1, -x 0 - α * x 1] := rfl

/-- Smooth cell extensions of Benchmark A on each of the three polyhedral cells. -/
noncomputable def benchmarkAFExt (k : Fin 3) (xt : (Fin 2 → ℝ) × ℝ) : Fin 2 → ℝ :=
  let α : ℝ := match k.val with | 0 => 9 / 10 | 1 => -(9 / 10) | _ => 9 / 10
  ![xt.1 1, -xt.1 0 - α * xt.1 1]

lemma benchmarkAFExt_def (k : Fin 3) (xt : (Fin 2 → ℝ) × ℝ) :
    benchmarkAFExt k xt =
      let α : ℝ := match k.val with | 0 => 9 / 10 | 1 => -(9 / 10) | _ => 9 / 10
      ![xt.1 1, -xt.1 0 - α * xt.1 1] := rfl

/-- Each smooth cell extension of Benchmark A is `C^∞`. -/
theorem benchmarkAFExt_contDiff (k : Fin 3) : ContDiff ℝ ⊤ (benchmarkAFExt k) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ ⊤ (fun xt : (Fin 2 → ℝ) × ℝ ↦ xt.1 1)
    fun_prop
  · let α : ℝ := match k.val with | 0 => 9 / 10 | 1 => -(9 / 10) | _ => 9 / 10
    change ContDiff ℝ ⊤ (fun xt : (Fin 2 → ℝ) × ℝ ↦ -xt.1 0 - α * xt.1 1)
    fun_prop

/-- Benchmark A defines a piecewise-`C^1` system on `benchmarkAPartition`. -/
theorem benchmarkA_isPiecewiseC1 :
    IsPiecewiseC1System benchmarkAPartition benchmarkAField benchmarkAFExt := by
  refine ⟨fun k ↦ (benchmarkAFExt_contDiff k).of_le le_top, fun k x hx t ↦ ?_⟩
  fin_cases k
  · change x ∈ (benchmarkAPartition.cells 0).region at hx
    rw [mem_benchmarkACell_zero_iff] at hx
    simp [benchmarkAField, benchmarkAFExt, hx]
  · change x ∈ (benchmarkAPartition.cells 1).region at hx
    rw [mem_benchmarkACell_one_iff] at hx
    have hnot : ¬ x 0 < -1 := not_lt.mpr hx.1.le
    simp [benchmarkAField, benchmarkAFExt, hnot, hx.2]
  · change x ∈ (benchmarkAPartition.cells 2).region at hx
    rw [mem_benchmarkACell_two_iff] at hx
    have hnot1 : ¬ x 0 < -1 := not_lt.mpr (by linarith)
    have hnot2 : ¬ x 0 < 1 := not_lt.mpr hx.le
    simp [benchmarkAField, benchmarkAFExt, hnot1, hnot2]

end BenchmarkA

/-! ### 3. Benchmark B: Dry-Friction Oscillator -/

section BenchmarkB

/-- **Benchmark B: Dry-Friction Oscillator** (`eq:dry-friction`, `mainArxiv.tex:927-945`):
`q' = p`, `p' = -q - c * p + A * cos(ω t) - μ * sign(p)` across `Σ = {p = 0}`. -/
noncomputable def dryFrictionSwitching (c mu A omega : ℝ) : HyperplaneSwitching 2 where
  hyperplane := ⟨vec2 0 1, 0⟩
  fPlus := fun x t ↦ vec2 (x.ofLp 1) (-x.ofLp 0 - c * x.ofLp 1 + A * Real.cos (omega * t) - mu)
  fMinus := fun x t ↦ vec2 (x.ofLp 1) (-x.ofLp 0 - c * x.ofLp 1 + A * Real.cos (omega * t) + mu)

/-- On the sticking surface `p = 0`, attracting sliding for dry friction holds iff
`|q - A cos(ω t)| < μ`. -/
theorem dryFriction_attracting_iff {c mu A omega : ℝ} (q t : ℝ) :
    IsAttractingAt (dryFrictionSwitching c mu A omega) (vec2 q 0) t ↔
      |q - A * Real.cos (omega * t)| < mu := by
  simp only [isAttractingAt_iff, normalVelPlus_def, normalVelMinus_def, dryFrictionSwitching,
    inner_vec2, vec2_zero, vec2_one, mul_zero, sub_zero, zero_add, one_mul, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- On the attracting sticking region `p = 0`, the dry-friction Filippov sliding field vanishes
identically (`(0, 0)`). -/
theorem dryFriction_slidingField_eq_zero {c mu A omega : ℝ} (hmu : mu ≠ 0) (q t : ℝ) :
    slidingField (dryFrictionSwitching c mu A omega) (vec2 q 0) t = 0 := by
  have hvp : normalVelPlus (dryFrictionSwitching c mu A omega) (vec2 q 0) t =
      -q + A * Real.cos (omega * t) - mu := by
    simp [normalVelPlus_def, dryFrictionSwitching, inner_vec2]
  have hvm : normalVelMinus (dryFrictionSwitching c mu A omega) (vec2 q 0) t =
      -q + A * Real.cos (omega * t) + mu := by
    simp [normalVelMinus_def, dryFrictionSwitching, inner_vec2]
  have hα : slidingAlpha (dryFrictionSwitching c mu A omega) (vec2 q 0) t =
      (-q + A * Real.cos (omega * t) + mu) / (2 * mu) := by
    rw [slidingAlpha_def, hvp, hvm]
    congr 1
    ring
  ext i
  fin_cases i
  · rw [slidingField_def, hα]; simp [dryFrictionSwitching]
  · rw [slidingField_def, hα]
    simp only [dryFrictionSwitching, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, Fin.mk_one, vec2_one, vec2_zero, mul_zero, sub_zero]
    field_simp [hmu]
    ring

end BenchmarkB

/-! ### 4. Benchmark C: PP04 Ice-Age Climate Model -/

section BenchmarkC

/-- Physical coefficients of the **PP04 ice-age climate model** (`eq:pp04`,
`mainArxiv.tex:950-972`). -/
@[ext]
structure PP04Coefficients where
  /-- Switching coefficient `a` on ice volume `V`. -/
  a : ℝ
  /-- Switching coefficient `b` on Antarctic ice cover `A` (`s = a V - b A + d`). -/
  b : ℝ
  /-- Switching offset `d`. -/
  d : ℝ
  /-- `x` coefficient in `dV/dt`. -/
  x : ℝ
  /-- `y` insolation coefficient in `dV/dt`. -/
  y : ℝ
  /-- `z` constant in `dV/dt`. -/
  z : ℝ
  /-- `α` insolation coefficient in `dC/dt`. -/
  alpha : ℝ
  /-- `β` ice-volume coefficient in `dC/dt`. -/
  beta : ℝ
  /-- `γ` jump amplitude in `dC/dt`. -/
  gamma : ℝ
  /-- `δ` constant in `dC/dt`. -/
  delta : ℝ
  /-- Relaxation timescale `τ_V`. -/
  tauV : ℝ
  /-- Relaxation timescale `τ_A`. -/
  tauA : ℝ
  /-- Relaxation timescale `τ_C`. -/
  tauC : ℝ
  /-- Insolation amplitude `μ`. -/
  mu : ℝ
  /-- Milankovitch forcing frequency `ω`. -/
  omega : ℝ

/-- Paper experiment coefficients for PP04 (`mainArxiv.tex:955, 971`). -/
noncomputable def pp04PaperCoefficients : PP04Coefficients where
  a := 0.3
  b := 0.7
  d := 0.27
  x := 1.3
  y := 0.5
  z := 0.8
  alpha := 0.15
  beta := 0.5
  gamma := 0.7
  delta := 0.4
  tauV := 15
  tauA := 12
  tauC := 5
  mu := 0.467
  omega := 0.1532

/-- Switching plane `s(V, A, C) = a V - b A + d = 0` for PP04 (`mainArxiv.tex:953-960`). -/
def pp04Hyperplane (p : PP04Coefficients) : AffineHyperplane 3 :=
  ⟨vec3 p.a (-p.b) 0, p.d⟩

lemma pp04Hyperplane_evalVec (p : PP04Coefficients) (st : Fin 3 → ℝ) :
    (pp04Hyperplane p).evalVec st = p.a * st 0 - p.b * st 1 + p.d := by
  rw [AffineHyperplane.evalVec_def]
  simp only [pp04Hyperplane, dotProduct, Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two]
  ring

/-- Single-hyperplane Filippov switching model for PP04 (`eq:pp04`, `mainArxiv.tex:963-970`). -/
noncomputable def pp04Switching (p : PP04Coefficients) : HyperplaneSwitching 3 where
  hyperplane := pp04Hyperplane p
  fPlus := fun st t ↦
    let I65 := p.mu * Real.sin (p.omega * t)
    vec3 ((-p.x * st.ofLp 2 - p.y * I65 + p.z - st.ofLp 0) / p.tauV)
      ((st.ofLp 0 - st.ofLp 1) / p.tauA)
      ((p.alpha * I65 - p.beta * st.ofLp 0 + p.delta - st.ofLp 2) / p.tauC)
  fMinus := fun st t ↦
    let I65 := p.mu * Real.sin (p.omega * t)
    vec3 ((-p.x * st.ofLp 2 - p.y * I65 + p.z - st.ofLp 0) / p.tauV)
      ((st.ofLp 0 - st.ofLp 1) / p.tauA)
      ((p.alpha * I65 - p.beta * st.ofLp 0 + p.gamma + p.delta - st.ofLp 2) / p.tauC)

/-- Exact PP04 vector field (`eq:pp04`, `mainArxiv.tex:963-971`) with right-continuous Heaviside
term `γ H(-s(V, A, C))` active on `s ≤ 0`. -/
noncomputable def pp04Field (p : PP04Coefficients) (st : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  let I65 := p.mu * Real.sin (p.omega * t)
  let s := (pp04Hyperplane p).evalVec st
  ![(-p.x * st 2 - p.y * I65 + p.z - st 0) / p.tauV,
    (st 0 - st 1) / p.tauA,
    (p.alpha * I65 - p.beta * st 0 + p.gamma * NeuralNetwork.heaviside (-s) + p.delta - st 2) /
      p.tauC]

/-- Two-cell polyhedral partition `{s > 0}`, `{s < 0}` for PP04. -/
def pp04Partition (p : PP04Coefficients) : PolyhedralPartition 3 2 where
  cells k := match k with
    | ⟨0, _⟩ => ⟨1, Matrix.of fun _ j ↦ -(pp04Hyperplane p).normal.ofLp j, fun _ ↦ p.d⟩
    | ⟨1, _⟩ => ⟨1, Matrix.of fun _ j ↦ (pp04Hyperplane p).normal.ofLp j, fun _ ↦ -p.d⟩

lemma pp04Partition_cell_zero (p : PP04Coefficients) :
    (pp04Partition p).cells 0 =
      ⟨1, Matrix.of fun _ j ↦ -(pp04Hyperplane p).normal.ofLp j, fun _ ↦ p.d⟩ := rfl

lemma pp04Partition_cell_one (p : PP04Coefficients) :
    (pp04Partition p).cells 1 =
      ⟨1, Matrix.of fun _ j ↦ (pp04Hyperplane p).normal.ofLp j, fun _ ↦ -p.d⟩ := rfl

/-- Cell `0` membership characterization `{st | 0 < s(st)}` for PP04. -/
@[grind =]
theorem mem_pp04Cell_zero_iff (p : PP04Coefficients) (st : Fin 3 → ℝ) :
    st ∈ ((pp04Partition p).cells 0).region ↔ 0 < (pp04Hyperplane p).evalVec st := by
  simp only [PolyhedralCell.mem_region_iff, pp04Partition, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fin.sum_univ_three, pp04Hyperplane, vec3_zero, vec3_one, vec3_two,
    AffineHyperplane.evalVec_def, Fin.forall_fin_one]
  constructor <;> intro h <;> linarith

/-- Cell `1` membership characterization `{st | s(st) < 0}` for PP04. -/
@[grind =]
theorem mem_pp04Cell_one_iff (p : PP04Coefficients) (st : Fin 3 → ℝ) :
    st ∈ ((pp04Partition p).cells 1).region ↔ (pp04Hyperplane p).evalVec st < 0 := by
  simp only [PolyhedralCell.mem_region_iff, pp04Partition, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fin.sum_univ_three, pp04Hyperplane, vec3_zero, vec3_one, vec3_two,
    AffineHyperplane.evalVec_def, Fin.forall_fin_one]
  constructor <;> intro h <;> linarith

/-- Smooth cell extensions of PP04 on `{s > 0}` and `{s < 0}`. -/
noncomputable def pp04FExt (p : PP04Coefficients) (k : Fin 2) (xt : (Fin 3 → ℝ) × ℝ) : Fin 3 → ℝ :=
  match k with
  | ⟨0, _⟩ => ((pp04Switching p).fPlus (WithLp.toLp 2 xt.1) xt.2).ofLp
  | ⟨1, _⟩ => ((pp04Switching p).fMinus (WithLp.toLp 2 xt.1) xt.2).ofLp

/-- Each smooth cell extension of PP04 is `C^∞`. -/
theorem pp04FExt_contDiff (p : PP04Coefficients) (k : Fin 2) : ContDiff ℝ ⊤ (pp04FExt p k) := by
  rw [contDiff_pi]
  intro i
  fin_cases k <;> fin_cases i
  · change ContDiff ℝ ⊤ (fun xt : (Fin 3 → ℝ) × ℝ ↦
      (-p.x * xt.1 2 - p.y * (p.mu * Real.sin (p.omega * xt.2)) + p.z - xt.1 0) / p.tauV)
    fun_prop
  · change ContDiff ℝ ⊤ (fun xt : (Fin 3 → ℝ) × ℝ ↦ (xt.1 0 - xt.1 1) / p.tauA)
    fun_prop
  · change ContDiff ℝ ⊤ (fun xt : (Fin 3 → ℝ) × ℝ ↦
      (p.alpha * (p.mu * Real.sin (p.omega * xt.2)) - p.beta * xt.1 0 + p.delta - xt.1 2) / p.tauC)
    fun_prop
  · change ContDiff ℝ ⊤ (fun xt : (Fin 3 → ℝ) × ℝ ↦
      (-p.x * xt.1 2 - p.y * (p.mu * Real.sin (p.omega * xt.2)) + p.z - xt.1 0) / p.tauV)
    fun_prop
  · change ContDiff ℝ ⊤ (fun xt : (Fin 3 → ℝ) × ℝ ↦ (xt.1 0 - xt.1 1) / p.tauA)
    fun_prop
  · change ContDiff ℝ ⊤ (fun xt : (Fin 3 → ℝ) × ℝ ↦
      (p.alpha * (p.mu * Real.sin (p.omega * xt.2)) - p.beta * xt.1 0 + p.gamma + p.delta -
        xt.1 2) / p.tauC)
    fun_prop

/-- PP04 defines a piecewise-`C^1` system on `pp04Partition p`. -/
theorem pp04_isPiecewiseC1 (p : PP04Coefficients) :
    IsPiecewiseC1System (pp04Partition p) (pp04Field p) (pp04FExt p) := by
  refine ⟨fun k ↦ (pp04FExt_contDiff p k).of_le le_top, fun k st hst t ↦ ?_⟩
  fin_cases k
  · change st ∈ ((pp04Partition p).cells 0).region at hst
    rw [mem_pp04Cell_zero_iff] at hst
    have hneg : -(pp04Hyperplane p).evalVec st < 0 := neg_lt_zero.mpr hst
    ext i; fin_cases i <;> simp [pp04Field, pp04FExt, pp04Switching, vec3_def,
      NeuralNetwork.heaviside_of_neg hneg]
  · change st ∈ ((pp04Partition p).cells 1).region at hst
    rw [mem_pp04Cell_one_iff] at hst
    have hnonneg : 0 ≤ -(pp04Hyperplane p).evalVec st := neg_nonneg.mpr hst.le
    ext i; fin_cases i <;> simp [pp04Field, pp04FExt, pp04Switching, vec3_def,
      NeuralNetwork.heaviside_of_nonneg hnonneg]

/-- The paper's PP04 coefficients produce a nondegenerate switching plane `(0.3, -0.7, 0) ≠ 0`
and nonzero relaxation timescales. -/
theorem pp04PaperCoefficients_nondegenerate :
    (pp04Hyperplane pp04PaperCoefficients).normal ≠ 0 ∧
      pp04PaperCoefficients.tauV ≠ 0 ∧ pp04PaperCoefficients.tauA ≠ 0 ∧
      pp04PaperCoefficients.tauC ≠ 0 := by
  refine ⟨fun h ↦ ?_, by norm_num [pp04PaperCoefficients], by norm_num [pp04PaperCoefficients],
    by norm_num [pp04PaperCoefficients]⟩
  have h0 : (pp04Hyperplane pp04PaperCoefficients).normal.ofLp 0 = 0 := by simp [h]
  simp [pp04Hyperplane, pp04PaperCoefficients, vec3_zero] at h0
  norm_num at h0

end BenchmarkC

end Papers.arxiv_2608_19785
