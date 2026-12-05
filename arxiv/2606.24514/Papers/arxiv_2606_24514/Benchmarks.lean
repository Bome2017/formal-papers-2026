module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Dahlqvist, Mohamed Hamza Bandukara,
   Niki Omidvari, "Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic
   Decomposition", arXiv:2606.24514 (v1), https://arxiv.org/abs/2606.24514v1, DOI:
   https://doi.org/10.1007/978-3-032-35298-9_5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.CDF
public import Papers.arxiv_2606_24514.Distributions
public import Papers.arxiv_2606_24514.Preliminaries
public import Papers.arxiv_2606_24514.StochasticPrograms

/-!
# Benchmark Programs and Exact Closed-Form Output CDF Evaluations

This module formalizes the benchmark programs and closed-form output cumulative distribution
function evaluations of Section 1 (`sections/intro.tex`), Section 5 (`sections/experiment.tex`,
`tableResults.tex`), and the Appendix (`sections/appendix.tex`) of *Exact Evaluation of
Probabilistic Programs with Cylindrical Algebraic Decomposition* (`arXiv:2606.24514v1`) in Lean
with standard axioms, building on the canonical input distributions
(`TauCeti.Probability.uniformMeasure`, `TauCeti.Probability.triangularMeasure`,
`ProbabilityTheory.fourParamBetaMeasure`) and Kolmogorov–Smirnov distance API in
`Papers.arxiv_2606_24514.Distributions`:

1. **Benchmark suite**:
   All 14 benchmark programs from the Taylor approximation suite (`taylorExpProg`, `taylorSinProg`,
   `taylorCosProg`, `taylorLogProg`), the FPBench suite (`sumProg`, `xbyxyProg`, `nonlin1Prog`,
   `bspline3Prog`, `cav10Prog`, `dopplerProg`, `rigidBody1Prog`), and the IMU sensor library suite
   (`vectorNormProg`, `changeGyroProg`, `getMeasProg`), together with their deterministic evaluation
   lemmas (`cav10Prog` with guard $x^2 - x \ge 0$ and `getMeasProg` with guard $a_z / r \ge 0$).
2. **CDF bridge for atomless laws**:
   `cdf_eq_real_Iio_of_noAtoms`, connecting `ProbabilityTheory.cdf μ t = μ.real (Set.Iic t)` to the
   strict sublevel probability `μ.real (Set.Iio t)` when `[NullSingletonClass μ]`.
3. **Exact closed-form output CDF evaluations**:
   Single-variable pushforward characterization (`Prog.psem_pi_fin_one`,
   `Prog.psem_uniformMeasure_real_Iio`) and complete closed-form verification of the output
   cumulative distribution functions of `bspline3Prog` under
   `TauCeti.Probability.uniformMeasure 0 1`, `nonlin1Prog` under
   `TauCeti.Probability.uniformMeasure 0 999`, and `cav10Prog` under
   `TauCeti.Probability.uniformMeasure 0 10`.

## Main declarations

- `Papers.arxiv_2606_24514.taylorExpProg`, `Papers.arxiv_2606_24514.taylorSinProg`,
  `Papers.arxiv_2606_24514.taylorCosProg`, `Papers.arxiv_2606_24514.taylorLogProg`,
  `Papers.arxiv_2606_24514.sumProg`, `Papers.arxiv_2606_24514.xbyxyProg`,
  `Papers.arxiv_2606_24514.nonlin1Prog`, `Papers.arxiv_2606_24514.bspline3Prog`,
  `Papers.arxiv_2606_24514.cav10Prog`, `Papers.arxiv_2606_24514.dopplerProg`,
  `Papers.arxiv_2606_24514.rigidBody1Prog`, `Papers.arxiv_2606_24514.vectorNormProg`,
  `Papers.arxiv_2606_24514.changeGyroProg`, `Papers.arxiv_2606_24514.getMeasProg`: benchmark
  programs.
- `Papers.arxiv_2606_24514.cdf_eq_real_Iio_of_noAtoms`,
  `Papers.arxiv_2606_24514.Prog.psem_pi_fin_one`,
  `Papers.arxiv_2606_24514.Prog.psem_uniformMeasure_real_Iio`: CDF bridge for atomless measures
  and 1D uniform pushforward evaluation.
- `Papers.arxiv_2606_24514.bspline3UniformCdf`,
  `Papers.arxiv_2606_24514.bspline3Prog_psem_uniformMeasure_Iio`,
  `Papers.arxiv_2606_24514.nonlin1UniformCdf`,
  `Papers.arxiv_2606_24514.nonlin1Prog_psem_uniformMeasure_Iio`,
  `Papers.arxiv_2606_24514.cav10UniformCdf`,
  `Papers.arxiv_2606_24514.cav10Prog_psem_uniformMeasure_Iio`: exact closed-form output CDF
  theorems.

## Source correspondence

- Section 1 (`\label{sec:intro}` in `sections/intro.tex`, lines 7–11): `getMeasProg`.
- Section 5 (`\label{sec:experiments}` in `sections/experiment.tex` and `tableResults.tex`):
  - Table 1 (`\label{tab:benchmarks}` in `tableResults.tex`) and Table 2
    (`\label{tab:cdf_pdf_sample}` in `sections/experiment.tex`, lines 26–52): benchmark programs
    and `cav10Prog_psem_uniformMeasure_Iio`.
- Appendix (`\label{sec:appendix}` in `sections/appendix.tex`, Table 3 `\label{tab:cdf_pdf}`):
  benchmark definitions and exact output CDF evaluations.

## Formalization Notes

None (the triangular split-point erratum in `sections/experiment.tex` is formalized in
`Papers.arxiv_2606_24514.Distributions`).
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2606_24514

/-! ### Benchmark Programs (Taylor, FPBench, and IMU Suites) -/

/-- Natural-number power $e^n$ of an expression `e : Expr k`, defined by iterated multiplication
so that deterministic evaluation produces `(e.dsem x) ^ n`. -/
noncomputable def Expr.powNat {k : ℕ} (e : Expr k) : ℕ → Expr k
  | 0 => .const 1
  | n + 1 => .mul (e.powNat n) e

/-- Deterministic evaluation of `e.powNat n` is `(e.dsem x) ^ n`. -/
@[simp]
theorem Expr.dsem_powNat {k : ℕ} (e : Expr k) (n : ℕ) (x : Fin k → ℝ) :
    (e.powNat n).dsem x = e.dsem x ^ n := by
  induction n with
  | zero => simp [Expr.powNat]
  | succ n ih => simp [Expr.powNat, ih, pow_succ]

/-- Degree-5 Taylor approximation of $\exp(x)$:
$1 + x + \frac{x^2}{2} + \frac{x^3}{6} + \frac{x^4}{24} + \frac{x^5}{120}$. -/
noncomputable def taylorExpProg : Prog 1 :=
  let x : Expr 1 := .var 0
  .expr
    (.add
      (.add
        (.add
          (.add (.add (.const 1) x) (.div (x.powNat 2) (.const 2)))
          (.div (x.powNat 3) (.const 6)))
        (.div (x.powNat 4) (.const 24)))
      (.div (x.powNat 5) (.const 120)))

/-- Deterministic evaluation of `taylorExpProg`. -/
@[simp]
theorem taylorExpProg_dsem (x : Fin 1 → ℝ) :
    taylorExpProg.dsem x =
      1 + x 0 + x 0 ^ 2 / 2 + x 0 ^ 3 / 6 + x 0 ^ 4 / 24 + x 0 ^ 5 / 120 := by
  simp [taylorExpProg]

/-- Degree-5 Taylor approximation of $\sin(x)$:
$\frac{x^5}{120} - \frac{x^3}{6} + x$. -/
noncomputable def taylorSinProg : Prog 1 :=
  let x : Expr 1 := .var 0
  .expr (.add (.sub (.div (x.powNat 5) (.const 120)) (.div (x.powNat 3) (.const 6))) x)

/-- Deterministic evaluation of `taylorSinProg`. -/
@[simp]
theorem taylorSinProg_dsem (x : Fin 1 → ℝ) :
    taylorSinProg.dsem x = x 0 ^ 5 / 120 - x 0 ^ 3 / 6 + x 0 := by
  simp [taylorSinProg]

/-- Degree-4 Taylor approximation of $\cos(x)$:
$\frac{x^4}{24} - \frac{x^2}{2} + 1$. -/
noncomputable def taylorCosProg : Prog 1 :=
  let x : Expr 1 := .var 0
  .expr (.add (.sub (.div (x.powNat 4) (.const 24)) (.div (x.powNat 2) (.const 2))) (.const 1))

/-- Deterministic evaluation of `taylorCosProg`. -/
@[simp]
theorem taylorCosProg_dsem (x : Fin 1 → ℝ) :
    taylorCosProg.dsem x = x 0 ^ 4 / 24 - x 0 ^ 2 / 2 + 1 := by
  simp [taylorCosProg]

/-- Degree-5 Taylor approximation of $\log(x)$ around $x = 1$:
$\frac{1}{5}(x - 1)^5 - \frac{1}{4}(x - 1)^4 + \frac{1}{3}(x - 1)^3 - \frac{1}{2}(x - 1)^2 +
x - 1$. -/
noncomputable def taylorLogProg : Prog 1 :=
  let x : Expr 1 := .var 0
  let xm1 : Expr 1 := .sub x (.const 1)
  .expr
    (.sub
      (.add
        (.sub
          (.add
            (.sub
              (.mul (.div (.const 1) (.const 5)) (xm1.powNat 5))
              (.mul (.div (.const 1) (.const 4)) (xm1.powNat 4)))
            (.mul (.div (.const 1) (.const 3)) (xm1.powNat 3)))
          (.mul (.div (.const 1) (.const 2)) (xm1.powNat 2)))
        x)
      (.const 1))

/-- Deterministic evaluation of `taylorLogProg`. -/
@[simp]
theorem taylorLogProg_dsem (x : Fin 1 → ℝ) :
    taylorLogProg.dsem x =
      1 / 5 * (x 0 - 1) ^ 5 - 1 / 4 * (x 0 - 1) ^ 4 + 1 / 3 * (x 0 - 1) ^ 3 -
        1 / 2 * (x 0 - 1) ^ 2 + x 0 - 1 := by
  simp [taylorLogProg]

/-- FPBench `sum` benchmark: $x_0 + x_1 + x_2$. -/
def sumProg : Prog 3 :=
  .expr (.add (.add (.var 0) (.var 1)) (.var 2))

/-- Deterministic evaluation of `sumProg`. -/
@[simp]
theorem sumProg_dsem (x : Fin 3 → ℝ) :
    sumProg.dsem x = x 0 + x 1 + x 2 := by
  simp [sumProg]

/-- FPBench `xbyxy` (`x_by_xy`) benchmark: $\frac{x}{x + y}$. -/
def xbyxyProg : Prog 2 :=
  .expr (.div (.var 0) (.add (.var 0) (.var 1)))

/-- Deterministic evaluation of `xbyxyProg`. -/
@[simp]
theorem xbyxyProg_dsem (x : Fin 2 → ℝ) :
    xbyxyProg.dsem x = x 0 / (x 0 + x 1) := by
  simp [xbyxyProg]

/-- FPBench `nonlin1` benchmark: $\frac{z}{z + 1}$. -/
noncomputable def nonlin1Prog : Prog 1 :=
  .expr (.div (.var 0) (.add (.var 0) (.const 1)))

/-- Deterministic evaluation of `nonlin1Prog`. -/
@[simp]
theorem nonlin1Prog_dsem (x : Fin 1 → ℝ) :
    nonlin1Prog.dsem x = x 0 / (x 0 + 1) := by
  simp [nonlin1Prog]

/-- FPBench `bspline3` benchmark: $-\frac{u^3}{6}$. -/
noncomputable def bspline3Prog : Prog 1 :=
  .expr (.div (.sub (.const 0) ((Expr.var 0).powNat 3)) (.const 6))

/-- Deterministic evaluation of `bspline3Prog`. -/
@[simp]
theorem bspline3Prog_dsem (x : Fin 1 → ℝ) :
    bspline3Prog.dsem x = -(x 0 ^ 3) / 6 := by
  simp [bspline3Prog]

/-- FPBench `cav10` conditional benchmark:
$\mathrm{If}[x^2 - x \ge 0, x / 10, x^2 + 2]$. -/
noncomputable def cav10Prog : Prog 1 :=
  let x : Expr 1 := .var 0
  .ite (.not (.gtZero (.sub x (x.powNat 2))))
    (.expr (.div x (.const 10)))
    (.expr (.add (x.powNat 2) (.const 2)))

/-- Deterministic evaluation of `cav10Prog`. -/
@[simp]
theorem cav10Prog_dsem (x : Fin 1 → ℝ) :
    cav10Prog.dsem x = if 0 ≤ x 0 ^ 2 - x 0 then x 0 / 10 else x 0 ^ 2 + 2 := by
  classical
  simp only [cav10Prog, Prog.dsem_ite, Prog.dsem_expr, Test.dsem_not, Test.dsem_gtZero,
    Set.mem_compl_iff, Set.mem_ofPred_eq, Expr.dsem_sub, Expr.dsem_var, Expr.dsem_powNat,
    Expr.dsem_div, Expr.dsem_const, Expr.dsem_add, not_lt, sub_nonpos, sub_nonneg]

/-- FPBench `doppler` (`doppler1`, `doppler2`, `doppler3`) benchmark over $(u, v, T)$:
$\frac{(-\frac{3T}{5} - \frac{1657}{5}) v}{(\frac{3T}{5} + u + \frac{1657}{5})^2}$. -/
noncomputable def dopplerProg : Prog 3 :=
  let u : Expr 3 := .var 0
  let v : Expr 3 := .var 1
  let T : Expr 3 := .var 2
  let threeTFifths : Expr 3 := .div (.mul (.const 3) T) (.const 5)
  let c1657Fifths : Expr 3 := .div (.const 1657) (.const 5)
  let num : Expr 3 := .mul (.sub (.sub (.const 0) threeTFifths) c1657Fifths) v
  let den : Expr 3 := (Expr.add (.add threeTFifths u) c1657Fifths).powNat 2
  .expr (.div num den)

/-- Deterministic evaluation of `dopplerProg`. -/
@[simp]
theorem dopplerProg_dsem (x : Fin 3 → ℝ) :
    dopplerProg.dsem x =
      (-(3 * x 2 / 5) - 1657 / 5) * x 1 / (3 * x 2 / 5 + x 0 + 1657 / 5) ^ 2 := by
  simp [dopplerProg]

/-- FPBench `rigidBody1` benchmark:
$-x_1 - x_1 x_2 - x_3 - 2 x_2 x_3$. -/
noncomputable def rigidBody1Prog : Prog 3 :=
  let x1 : Expr 3 := .var 0
  let x2 : Expr 3 := .var 1
  let x3 : Expr 3 := .var 2
  .expr
    (.sub
      (.sub
        (.sub (.sub (.const 0) x1) (.mul x1 x2))
        x3)
      (.mul (.mul (.const 2) x2) x3))

/-- Deterministic evaluation of `rigidBody1Prog`. -/
@[simp]
theorem rigidBody1Prog_dsem (x : Fin 3 → ℝ) :
    rigidBody1Prog.dsem x = -x 0 - x 0 * x 1 - x 2 - 2 * x 1 * x 2 := by
  simp [rigidBody1Prog]

/-- IMU `vector_norm` (`v_norm`) benchmark:
$\frac{x}{\sqrt{x^2 + y^2 + z^2}}$. -/
noncomputable def vectorNormProg : Prog 3 :=
  let x : Expr 3 := .var 0
  let y : Expr 3 := .var 1
  let z : Expr 3 := .var 2
  .expr (.div x (.sqrt (.add (.add (x.powNat 2) (y.powNat 2)) (z.powNat 2))))

/-- Deterministic evaluation of `vectorNormProg`. -/
@[simp]
theorem vectorNormProg_dsem (x : Fin 3 → ℝ) :
    vectorNormProg.dsem x = x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  simp [vectorNormProg]

/-- IMU `change_gyro` benchmark over $(q_1, q_2, q_3, g_x, g_y, g_z)$:
$0.5 \cdot (-q_1 g_x - q_2 g_y - q_3 g_z)$. -/
noncomputable def changeGyroProg : Prog 6 :=
  let q1 : Expr 6 := .var 0
  let q2 : Expr 6 := .var 1
  let q3 : Expr 6 := .var 2
  let gx : Expr 6 := .var 3
  let gy : Expr 6 := .var 4
  let gz : Expr 6 := .var 5
  .expr
    (.mul (.const (1 / 2))
      (.sub
        (.sub (.sub (.const 0) (.mul q1 gx)) (.mul q2 gy))
        (.mul q3 gz)))

/-- Deterministic evaluation of `changeGyroProg`. -/
@[simp]
theorem changeGyroProg_dsem (x : Fin 6 → ℝ) :
    changeGyroProg.dsem x = (1 / 2) * (-(x 0 * x 3) - x 1 * x 4 - x 2 * x 5) := by
  simp [changeGyroProg]

/-- IMU `get_meas` (`getMeasurement`) conditional benchmark over $(a_x, a_y, a_z)$: after
normalizing by $r = \sqrt{a_x^2 + a_y^2 + a_z^2}$,
$\mathrm{If}[a_z / r \ge 0, \sqrt{(a_z / r + 1) \cdot 0.5},
-(a_y / r) / (2 \cdot \sqrt{(1 - a_z / r) \cdot 0.5})]$. -/
noncomputable def getMeasProg : Prog 3 :=
  let ax : Expr 3 := .var 0
  let ay : Expr 3 := .var 1
  let az : Expr 3 := .var 2
  let r : Expr 3 := .sqrt (.add (.add (ax.powNat 2) (ay.powNat 2)) (az.powNat 2))
  let ayNorm : Expr 3 := .div ay r
  let azNorm : Expr 3 := .div az r
  .ite (.not (.gtZero (.sub (.const 0) azNorm)))
    (.expr (.sqrt (.mul (.add azNorm (.const 1)) (.const (1 / 2)))))
    (.expr
      (.div (.sub (.const 0) ayNorm)
        (.mul (.const 2) (.sqrt (.mul (.sub (.const 1) azNorm) (.const (1 / 2)))))))

/-- Deterministic evaluation of `getMeasProg`. -/
@[simp]
theorem getMeasProg_dsem (x : Fin 3 → ℝ) :
    getMeasProg.dsem x =
      let r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
      if 0 ≤ x 2 / r then Real.sqrt ((x 2 / r + 1) * (1 / 2))
      else -(x 1 / r) / (2 * Real.sqrt ((1 - x 2 / r) * (1 / 2))) := by
  classical
  dsimp only [getMeasProg]
  simp only [Prog.dsem_ite, Prog.dsem_expr, Test.dsem_not, Test.dsem_gtZero, Set.mem_compl_iff,
    Set.mem_ofPred_eq, Expr.dsem_sub, Expr.dsem_const, Expr.dsem_div, Expr.dsem_var,
    Expr.dsem_sqrt, Expr.dsem_add, Expr.dsem_powNat, Expr.dsem_mul, zero_sub,
    not_lt, Left.neg_nonpos_iff]

/-! ### Exact Closed-Form Output CDF Evaluations -/

/-- For any atomless probability measure `μ` on $\mathbb{R}$, `ProbabilityTheory.cdf μ t` agrees
with the strict sublevel probability `μ.real (Set.Iio t)`. -/
theorem cdf_eq_real_Iio_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (t : ℝ) :
    ProbabilityTheory.cdf μ t = μ.real (Set.Iio t) := by
  rw [ProbabilityTheory.cdf_eq_real, Measure.real, Measure.real, ← measure_congr Iio_ae_eq_Iic]

/-- For any single-variable program `p : Prog 1` and input law `μ` on $\mathbb{R}$,
the pushforward distribution `p.psem (Measure.pi fun _ : Fin 1 ↦ μ)` coincides with the
1D pushforward of `μ` along `fun u : ℝ ↦ p.dsem (fun _ ↦ u)`. -/
theorem Prog.psem_pi_fin_one (p : Prog 1) (μ : Measure ℝ) :
    p.psem (Measure.pi fun _ : Fin 1 ↦ μ) = μ.map (fun u : ℝ ↦ p.dsem (fun _ ↦ u)) := by
  have hmeas : Measurable (fun u : ℝ ↦ p.dsem (fun _ ↦ u)) :=
    p.measurable_dsem.comp (by fun_prop)
  have hmp := (MeasureTheory.measurePreserving_funUnique μ (Fin 1)).map_eq
  calc
    p.psem (Measure.pi fun _ : Fin 1 ↦ μ) =
        (Measure.pi fun _ : Fin 1 ↦ μ).map p.dsem :=
      p.psem_eq_map_dsem _
    _ = ((Measure.pi fun _ : Fin 1 ↦ μ).map (MeasurableEquiv.funUnique (Fin 1) ℝ)).map
          (fun u : ℝ ↦ p.dsem (fun _ ↦ u)) := by
      rw [Measure.map_map hmeas (MeasurableEquiv.funUnique (Fin 1) ℝ).measurable]
      congr 1
      ext x
      congr 1
      ext i
      rw [Subsingleton.elim i 0]
      rfl
    _ = μ.map (fun u : ℝ ↦ p.dsem (fun _ ↦ u)) :=
      congrArg (Measure.map (fun u : ℝ ↦ p.dsem (fun _ ↦ u))) hmp

/-- For any single-variable program `p : Prog 1` and $a < b$, the output cumulative distribution
function of `p` under `TauCeti.Probability.uniformMeasure a b` at $t \in \mathbb{R}$ equals the
normalized Lebesgue measure of the sublevel set
$\{u \in (a, b] \mid p.\mathrm{dsem}(\lambda \_, u) < t\}$. -/
theorem Prog.psem_uniformMeasure_real_Iio (p : Prog 1) {a b : ℝ} (hab : a < b) (t : ℝ) :
    (p.psem (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure a b)).real
        (Set.Iio t) =
      (volume (Set.Ioc a b ∩ {u : ℝ | p.dsem (fun _ ↦ u) < t})).toReal / (b - a) := by
  have hmeas : Measurable (fun u : ℝ ↦ p.dsem (fun _ ↦ u)) :=
    p.measurable_dsem.comp (by fun_prop)
  rw [p.psem_pi_fin_one (TauCeti.Probability.uniformMeasure a b), Measure.real,
    Measure.map_apply hmeas measurableSet_Iio, ← Measure.real,
    uniformMeasure_real_apply hab (hmeas measurableSet_Iio)]
  rfl

/-- Closed-form cumulative distribution function of the `bspline3` benchmark ($-u^3 / 6$) for
$u \sim \mathrm{U}(0, 1)$. -/
noncomputable def bspline3UniformCdf (t : ℝ) : ℝ :=
  if t ≤ -1 / 6 then 0
  else if t < 0 then 1 - (-6 * t) ^ ((1 : ℝ) / 3)
  else 1

/-- Explicit definitional formula for `bspline3UniformCdf`. -/
theorem bspline3UniformCdf_def (t : ℝ) :
    bspline3UniformCdf t =
      if t ≤ -1 / 6 then 0
      else if t < 0 then 1 - (-6 * t) ^ ((1 : ℝ) / 3)
      else 1 := by rfl

/-- Exact output cumulative distribution function of `bspline3Prog` under
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem bspline3Prog_psem_uniformMeasure_Iio (t : ℝ) :
    (bspline3Prog.psem
        (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 0 1)).real (Set.Iio t) =
      bspline3UniformCdf t := by
  rw [bspline3Prog.psem_uniformMeasure_real_Iio (by norm_num : (0 : ℝ) < 1) t]
  simp only [bspline3Prog_dsem, bspline3UniformCdf]
  split_ifs with h1 h2
  · have hemp : Set.Ioc (0 : ℝ) 1 ∩ {u : ℝ | -(u ^ 3) / 6 < t} = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]
      rintro ⟨hu0, hu1⟩
      have hu3 : u ^ 3 ≤ 1 := by
        nlinarith [sq_nonneg u]
      linarith
    rw [hemp, measure_empty, ENNReal.toReal_zero, zero_div]
  · push Not at h1
    set c : ℝ := (-6 * t) ^ ((1 : ℝ) / 3)
    have h6t_pos : 0 < -6 * t := by linarith
    have h6t_lt : -6 * t < 1 := by linarith
    have hc_nonneg : 0 ≤ c := Real.rpow_nonneg h6t_pos.le _
    have hc_cubed : c ^ 3 = -6 * t := by
      calc
        c ^ (3 : ℕ) = c ^ (3 : ℝ) := (Real.rpow_natCast c 3).symm
        _ = (-6 * t) ^ ((1 : ℝ) / 3 * 3) := (Real.rpow_mul h6t_pos.le _ _).symm
        _ = -6 * t := by norm_num
    have hc_le_one : c ≤ 1 := by
      nlinarith [sq_nonneg c]
    have hset : Set.Ioc (0 : ℝ) 1 ∩ {u : ℝ | -(u ^ 3) / 6 < t} = Set.Ioc c 1 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hu0, hu1⟩, hut⟩
        refine ⟨?_, hu1⟩
        nlinarith [sq_nonneg (u - c), mul_nonneg hu0.le hc_nonneg]
      · rintro ⟨hcu, hu1⟩
        have hu0 : 0 < u := lt_of_le_of_lt hc_nonneg hcu
        have hquad : 0 < u ^ 2 + u * c + c ^ 2 := by
          nlinarith [sq_nonneg u, sq_nonneg c, mul_nonneg hu0.le hc_nonneg]
        have hdiff : 0 < (u - c) * (u ^ 2 + u * c + c ^ 2) :=
          mul_pos (sub_pos.mpr hcu) hquad
        refine ⟨⟨hu0, hu1⟩, ?_⟩
        linarith
    rw [hset, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hc_le_one), sub_zero, div_one]
  · push Not at h1 h2
    have hset : Set.Ioc (0 : ℝ) 1 ∩ {u : ℝ | -(u ^ 3) / 6 < t} = Set.Ioc 0 1 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      rintro ⟨hu0, _⟩
      have hu3 : 0 < u ^ 3 := pow_pos hu0 3
      linarith
    rw [hset, Real.volume_Ioc]
    norm_num

/-- Closed-form cumulative distribution function of the `nonlin1` benchmark ($z / (z + 1)$) for
$z \sim \mathrm{U}(0, 999)$. -/
noncomputable def nonlin1UniformCdf (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t < 999 / 1000 then t / (999 * (1 - t))
  else 1

/-- Explicit definitional formula for `nonlin1UniformCdf`. -/
theorem nonlin1UniformCdf_def (t : ℝ) :
    nonlin1UniformCdf t =
      if t ≤ 0 then 0
      else if t < 999 / 1000 then t / (999 * (1 - t))
      else 1 := by rfl

/-- Exact output cumulative distribution function of `nonlin1Prog` under
`TauCeti.Probability.uniformMeasure 0 999`. -/
theorem nonlin1Prog_psem_uniformMeasure_Iio (t : ℝ) :
    (nonlin1Prog.psem
        (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 0 999)).real (Set.Iio t) =
      nonlin1UniformCdf t := by
  rw [nonlin1Prog.psem_uniformMeasure_real_Iio (by norm_num : (0 : ℝ) < 999) t]
  simp only [nonlin1Prog_dsem, nonlin1UniformCdf]
  split_ifs with h1 h2
  · have hemp : Set.Ioc (0 : ℝ) 999 ∩ {z : ℝ | z / (z + 1) < t} = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]
      rintro ⟨hz0, _⟩
      have hpos : 0 < z / (z + 1) := div_pos hz0 (by linarith)
      linarith
    rw [hemp, measure_empty, ENNReal.toReal_zero, zero_div]
  · push Not at h1
    have h1t : 0 < 1 - t := by linarith
    have hset : Set.Ioc (0 : ℝ) 999 ∩ {z : ℝ | z / (z + 1) < t} = Set.Ioo 0 (t / (1 - t)) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨hz0, _⟩, hzt⟩
        refine ⟨hz0, ?_⟩
        rw [lt_div_iff₀ h1t]
        have hzt' : z < t * (z + 1) := (div_lt_iff₀ (by linarith)).mp hzt
        linarith
      · rintro ⟨hz0, hzt⟩
        have hzt' : z * (1 - t) < t := (lt_div_iff₀ h1t).mp hzt
        have hz999 : z ≤ 999 := by
          have : t / (1 - t) < 999 := by
            rw [div_lt_iff₀ h1t]
            linarith
          linarith
        refine ⟨⟨hz0, hz999⟩, ?_⟩
        rw [div_lt_iff₀ (by linarith)]
        linarith
    have hpos : 0 ≤ t / (1 - t) := div_nonneg h1.le h1t.le
    rw [hset, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hpos, sub_zero, div_div, mul_comm]
  · push Not at h1 h2
    have hsub1 : Set.Ioo (0 : ℝ) 999 ⊆ Set.Ioc (0 : ℝ) 999 ∩ {z : ℝ | z / (z + 1) < t} := by
      intro z hz
      rcases hz with ⟨hz0, hz999⟩
      refine ⟨⟨hz0, hz999.le⟩, ?_⟩
      simp only [Set.mem_ofPred_eq]
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have hvol : volume (Set.Ioc (0 : ℝ) 999 ∩ {z : ℝ | z / (z + 1) < t}) =
        ENNReal.ofReal 999 := by
      apply le_antisymm
      · refine (measure_mono Set.inter_subset_left).trans ?_
        rw [Real.volume_Ioc, sub_zero]
      · refine (by rw [Real.volume_Ioo, sub_zero] :
          ENNReal.ofReal 999 ≤ volume (Set.Ioo (0 : ℝ) 999)).trans (measure_mono hsub1)
    rw [hvol]
    norm_num

/-- Closed-form cumulative distribution function of the `cav10` conditional benchmark
($\mathrm{If}[x^2 - x \ge 0, x / 10, x^2 + 2]$) for $x \sim \mathrm{U}(0, 10)$. -/
noncomputable def cav10UniformCdf (t : ℝ) : ℝ :=
  if t ≤ 1 / 10 then 0
  else if t ≤ 1 then (10 * t - 1) / 10
  else if t ≤ 2 then 9 / 10
  else if t < 3 then (9 + Real.sqrt (t - 2)) / 10
  else 1

/-- Explicit definitional formula for `cav10UniformCdf`. -/
theorem cav10UniformCdf_def (t : ℝ) :
    cav10UniformCdf t =
      if t ≤ 1 / 10 then 0
      else if t ≤ 1 then (10 * t - 1) / 10
      else if t ≤ 2 then 9 / 10
      else if t < 3 then (9 + Real.sqrt (t - 2)) / 10
      else 1 := by rfl

/-- Exact output cumulative distribution function of `cav10Prog` under
`TauCeti.Probability.uniformMeasure 0 10`. -/
theorem cav10Prog_psem_uniformMeasure_Iio (t : ℝ) :
    (cav10Prog.psem
        (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 0 10)).real (Set.Iio t) =
      cav10UniformCdf t := by
  rw [cav10Prog.psem_uniformMeasure_real_Iio (by norm_num : (0 : ℝ) < 10) t]
  simp only [cav10Prog_dsem, cav10UniformCdf]
  split_ifs with h1 h2 h3 h4
  · have hemp : Set.Ioc (0 : ℝ) 10 ∩
        {u : ℝ | (if 0 ≤ u ^ 2 - u then u / 10 else u ^ 2 + 2) < t} = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]
      rintro ⟨hu0, _⟩
      split_ifs with hcond
      · have hu1 : 1 ≤ u := by nlinarith
        linarith
      · nlinarith [sq_nonneg u]
    rw [hemp, measure_empty, ENNReal.toReal_zero, zero_div]
  · push Not at h1
    have hset : Set.Ioc (0 : ℝ) 10 ∩
        {u : ℝ | (if 0 ≤ u ^ 2 - u then u / 10 else u ^ 2 + 2) < t} = Set.Ico 1 (10 * t) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_Ico]
      constructor
      · rintro ⟨⟨hu0, _⟩, hut⟩
        split_ifs at hut with hcond
        · refine ⟨by nlinarith, by linarith⟩
        · exfalso
          nlinarith [sq_nonneg u]
      · rintro ⟨hu1, hut⟩
        have hcond : 0 ≤ u ^ 2 - u := by nlinarith
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        simp only [hcond, ↓reduceIte]
        linarith
    have hpos : 0 ≤ 10 * t - 1 := by linarith
    rw [hset, Real.volume_Ico, ENNReal.toReal_ofReal hpos, sub_zero]
  · push Not at h1 h2
    have hset : Set.Ioc (0 : ℝ) 10 ∩
        {u : ℝ | (if 0 ≤ u ^ 2 - u then u / 10 else u ^ 2 + 2) < t} = Set.Icc 1 10 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨⟨hu0, hu10⟩, hut⟩
        split_ifs at hut with hcond
        · exact ⟨by nlinarith, hu10⟩
        · exfalso
          nlinarith [sq_pos_of_pos hu0]
      · rintro ⟨hu1, hu10⟩
        have hcond : 0 ≤ u ^ 2 - u := by nlinarith
        refine ⟨⟨by linarith, hu10⟩, ?_⟩
        simp only [hcond, ↓reduceIte]
        linarith
    rw [hset, Real.volume_Icc]
    norm_num
  · push Not at h1 h2 h3
    set s : ℝ := Real.sqrt (t - 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = t - 2 := Real.sq_sqrt (by linarith)
    have hs_lt_one : s < 1 := by nlinarith
    have hset : Set.Ioc (0 : ℝ) 10 ∩
        {u : ℝ | (if 0 ≤ u ^ 2 - u then u / 10 else u ^ 2 + 2) < t} =
          Set.Ioo 0 s ∪ Set.Icc 1 10 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo,
        Set.mem_Icc]
      constructor
      · rintro ⟨⟨hu0, hu10⟩, hut⟩
        by_cases hu1 : 1 ≤ u
        · exact Or.inr ⟨hu1, hu10⟩
        · push Not at hu1
          have hcond : ¬ (0 ≤ u ^ 2 - u) := by nlinarith
          simp only [hcond, ↓reduceIte] at hut
          refine Or.inl ⟨hu0, ?_⟩
          nlinarith [mul_pos hu0 hs_pos]
      · rintro (⟨hu0, hus⟩ | ⟨hu1, hu10⟩)
        · have hu1 : u < 1 := by linarith
          have hcond : ¬ (0 ≤ u ^ 2 - u) := by nlinarith
          refine ⟨⟨hu0, by linarith⟩, ?_⟩
          simp only [hcond, ↓reduceIte]
          nlinarith [sq_nonneg (s - u)]
        · have hcond : 0 ≤ u ^ 2 - u := by nlinarith
          refine ⟨⟨by linarith, hu10⟩, ?_⟩
          simp only [hcond, ↓reduceIte]
          linarith
    have hdisj : Disjoint (Set.Ioo 0 s) (Set.Icc 1 10) := by
      rw [Set.disjoint_iff]
      rintro u ⟨⟨_, hus⟩, ⟨hu1, _⟩⟩
      linarith
    rw [hset, measure_union hdisj measurableSet_Icc, Real.volume_Ioo, Real.volume_Icc,
      sub_zero, ← ENNReal.ofReal_add hs_pos.le (by norm_num),
      ENNReal.toReal_ofReal (by linarith)]
    ring
  · push Not at h1 h2 h3 h4
    have hset : Set.Ioc (0 : ℝ) 10 ∩
        {u : ℝ | (if 0 ≤ u ^ 2 - u then u / 10 else u ^ 2 + 2) < t} = Set.Ioc 0 10 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      rintro ⟨hu0, hu10⟩
      split_ifs with hcond
      · linarith
      · have hu1 : u < 1 := by nlinarith
        nlinarith [sq_nonneg u]
    rw [hset, Real.volume_Ioc]
    norm_num

end Papers.arxiv_2606_24514
