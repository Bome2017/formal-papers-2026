module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang-Kang Zhang, Emilia Fridman, Pengfei
   Wang, "Fixed-time stabilization of systems with nilpotent matrices in the presence of large
   unknown delays", arXiv:2607.24595 (v3), https://arxiv.org/abs/2607.24595. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2607_24595.Common

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Weights, Fixed-Time ISS, Controller Blocks, Solution Predicate, and Constants

Admissible weighting functions, continuous-time fixed-time ISS,
continuous-time controller components parameterized by `S : ℝ → ℝ`, Carathéodory solution
predicate with variation-of-constants bridge, and perturbed stability constants for
`arXiv:2607.24595v3` (*Fixed-time stabilization of systems with nilpotent matrices in the presence
of large unknown delays*), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* **Weights & fixed-time ISS**:
  `Papers.arxiv_2607_24595.IsAdmissibleWeight`, `Papers.arxiv_2607_24595.ctWeightMax`,
  `Papers.arxiv_2607_24595.ctWeight`, `Papers.arxiv_2607_24595.isAdmissibleWeight_ctWeight`,
  and `Papers.arxiv_2607_24595.IsCtFixedTimeISS`.
* **Controller building blocks**: `Papers.arxiv_2607_24595.ctSwitch`,
  `Papers.arxiv_2607_24595.ctGramian`, `Papers.arxiv_2607_24595.ctGainBlock`,
  `Papers.arxiv_2607_24595.ctGain`, `Papers.arxiv_2607_24595.ctMeasConst`,
  `Papers.arxiv_2607_24595.ctMeasVarying`, and `Papers.arxiv_2607_24595.ctControl`.
* **Solution predicate & variation of constants**: `Papers.arxiv_2607_24595.IsCtSol`,
  `Papers.arxiv_2607_24595.IsCtSol.of_hasDerivAt`,
  `Papers.arxiv_2607_24595.IsCtSol.eq_variationOfConstants`, and
  `Papers.arxiv_2607_24595.IsCtSol.eq_variationOfConstants_forced`.
* **Perturbed blocks and constants**: `Papers.arxiv_2607_24595.ctDeltaBlock`,
  `Papers.arxiv_2607_24595.ctDelta`, `Papers.arxiv_2607_24595.ctThetaBlock`,
  `Papers.arxiv_2607_24595.ctTheta`, `Papers.arxiv_2607_24595.ctF`,
  `Papers.arxiv_2607_24595.ctEta`, `Papers.arxiv_2607_24595.ctAlpha1`,
  `Papers.arxiv_2607_24595.ctAlpha2`, `Papers.arxiv_2607_24595.ctRho0`,
  `Papers.arxiv_2607_24595.ctRho1`, `Papers.arxiv_2607_24595.ctRho`, and
  `Papers.arxiv_2607_24595.ctDeltaGain`.
-/

public section

namespace Papers.arxiv_2607_24595

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

section ControllerBlocks

/-- Periodic act-and-wait switching signal $g(t)$ ($0$ on $[3lh, (3l+2)h]$, $1$ on
$((3l+2)h, (3l+3)h)$). -/
noncomputable def ctSwitch (h t : ℝ) : ℝ :=
  let l : ℕ := Nat.floor (t / (3 * h))
  if t ≤ ((3 * l + 2 : ℕ) : ℝ) * h then 0 else 1

/-- Defining equation for `ctSwitch`. -/
theorem ctSwitch_def (h t : ℝ) :
    ctSwitch h t =
      let l : ℕ := Nat.floor (t / (3 * h))
      if t ≤ ((3 * l + 2 : ℕ) : ℝ) * h then 0 else 1 := by rfl

private lemma nat_floor_div_three_mul {h t : ℝ} {l : ℕ} (hh : 0 < h)
    (hl : ((3 * l : ℕ) : ℝ) * h ≤ t) (hr : t < ((3 * l + 3 : ℕ) : ℝ) * h) :
    Nat.floor (t / (3 * h)) = l := by
  have h3h : 0 < 3 * h := by positivity
  refine (Nat.floor_eq_iff (div_nonneg ((mul_nonneg (Nat.cast_nonneg _) hh.le).trans hl)
    h3h.le)).mpr ⟨(le_div_iff₀ h3h).mpr <| by simpa [Nat.cast_mul, mul_assoc, mul_comm,
      mul_left_comm] using hl, (div_lt_iff₀ h3h).mpr <| by
        have : ((l : ℝ) + 1) * (3 * h) = ((3 * l + 3 : ℕ) : ℝ) * h := by push_cast; ring
        linarith⟩

private lemma continuousOn_Ici_of_blocks {E : Type*} [TopologicalSpace E] {f : ℝ → E} {h : ℝ}
    (hh : 0 < h)
    (hblock : ∀ l : ℕ,
      ContinuousOn f (Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h))) :
    ContinuousOn f (Set.Ici 0) := by
  have hprefix : ∀ L : ℕ, ContinuousOn f (Set.Icc 0 (((3 * L : ℕ) : ℝ) * h)) := by
    intro L
    induction L with
    | zero =>
      simp only [mul_zero, Nat.cast_zero, zero_mul, Set.Icc_self]
      exact continuousOn_singleton _ 0
    | succ L ih =>
      have hunion : Set.Icc 0 (((3 * L : ℕ) : ℝ) * h) ∪
          Set.Icc (((3 * L : ℕ) : ℝ) * h) (((3 * L + 3 : ℕ) : ℝ) * h) =
          Set.Icc 0 (((3 * (L + 1) : ℕ) : ℝ) * h) := by
        simpa [Nat.mul_add] using Set.Icc_union_Icc_eq_Icc
          (mul_nonneg (Nat.cast_nonneg (3 * L)) hh.le)
          (show ((3 * L : ℕ) : ℝ) * h ≤ ((3 * L + 3 : ℕ) : ℝ) * h by push_cast; linarith)
      rw [← hunion]
      exact ih.union_of_isClosed (hblock L) isClosed_Icc isClosed_Icc
  intro t₀ ht₀
  let L : ℕ := Nat.floor (t₀ / (3 * h)) + 1
  have h3h : 0 < 3 * h := by positivity
  have ht₀_lt : t₀ < ((3 * L : ℕ) : ℝ) * h := by
    have hfl := (div_lt_iff₀ h3h).mp (Nat.lt_floor_add_one (t₀ / (3 * h)))
    have hcast : ((Nat.floor (t₀ / (3 * h)) : ℝ) + 1) * (3 * h) = ((3 * L : ℕ) : ℝ) * h := by
      simp only [L]; push_cast; ring
    linarith
  have hmem : Set.Icc 0 (((3 * L : ℕ) : ℝ) * h) ∈ nhdsWithin t₀ (Set.Ici 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio (((3 * L : ℕ) : ℝ) * h), isOpen_Iio, ht₀_lt,
      fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩
  exact ((hprefix L) t₀ ⟨ht₀, ht₀_lt.le⟩).mono_of_mem_nhdsWithin hmem

private lemma continuousOn_matrix_mul {p q r : ℕ} {s : Set ℝ}
    {f : ℝ → Matrix (Fin p) (Fin q) ℝ} {g : ℝ → Matrix (Fin q) (Fin r) ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun t ↦ f t * g t) s := by
  let L : Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ]
      (Matrix (Fin q) (Fin r) ℝ →L[ℝ] Matrix (Fin p) (Fin r) ℝ) :=
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap
        { toFun := fun N ↦ M * N
          map_add' := fun _ _ ↦ Matrix.mul_add M _ _
          map_smul' := fun c N ↦ by
            ext i j; simp [Matrix.mul_apply, mul_left_comm, Finset.mul_sum] }
      map_add' := fun M₁ M₂ ↦ ContinuousLinearMap.ext fun N ↦ Matrix.add_mul M₁ M₂ N
      map_smul' := fun c M ↦ ContinuousLinearMap.ext fun N ↦ Matrix.smul_mul c M N }
  exact (L.continuous_of_finiteDimensional.comp_continuousOn hf).clm_apply hg

private lemma continuous_matrix_mul {p q r : ℕ}
    {f : ℝ → Matrix (Fin p) (Fin q) ℝ} {g : ℝ → Matrix (Fin q) (Fin r) ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun s ↦ f s * g s :=
  continuousOn_univ.mp (continuousOn_matrix_mul hf.continuousOn hg.continuousOn)

/-- On $[3lh, (3l+2)h]$, `ctSwitch h t = 0`. -/
theorem ctSwitch_eq_zero_of_mem_Icc {h t : ℝ} {l : ℕ} (hh : 0 < h)
    (ht : t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)) :
    ctSwitch h t = 0 := by
  have hfl := nat_floor_div_three_mul hh ht.1 (ht.2.trans_lt (by push_cast; linarith))
  rw [ctSwitch_def]; dsimp only; rw [hfl]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd ht.2 hnot

/-- On $((3l+2)h, (3l+3)h)$, `ctSwitch h t = 1`. -/
theorem ctSwitch_eq_one_of_mem_Ioo {h t : ℝ} {l : ℕ} (hh : 0 < h)
    (ht : t ∈ Set.Ioo (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    ctSwitch h t = 1 := by
  have hfl := nat_floor_div_three_mul hh ((show ((3 * l : ℕ) : ℝ) * h ≤
    ((3 * l + 2 : ℕ) : ℝ) * h by push_cast; linarith).trans ht.1.le) ht.2
  rw [ctSwitch_def]; dsimp only; rw [hfl]
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr ht.1)

/-- At every switching epoch $3lh$, `ctSwitch h (3lh) = 0`. -/
@[simp] theorem ctSwitch_three_mul {h : ℝ} (hh : 0 < h) (l : ℕ) :
    ctSwitch h (3 * (l : ℝ) * h) = 0 := by
  rw [show 3 * (l : ℝ) * h = ((3 * l : ℕ) : ℝ) * h by push_cast; ring]
  exact ctSwitch_eq_zero_of_mem_Icc hh ⟨le_rfl, by push_cast; linarith⟩

/-- `ctSwitch` only takes values `0` or `1`. -/
theorem ctSwitch_zero_or_one (h t : ℝ) : ctSwitch h t = 0 ∨ ctSwitch h t = 1 := by
  rw [ctSwitch_def]; dsimp only
  by_cases hle : t ≤ ((3 * Nat.floor (t / (3 * h)) + 2 : ℕ) : ℝ) * h
  · exact Or.inl (ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot)
  · exact Or.inr (ite_eq_right_iff.mpr fun hle' ↦ absurd hle' hle)

/-- Nonnegativity of `ctSwitch`. -/
@[simp] theorem ctSwitch_nonneg (h t : ℝ) : 0 ≤ ctSwitch h t := by
  rcases ctSwitch_zero_or_one h t with h0 | h1 <;> linarith

/-- Upper bound `ctSwitch h t ≤ 1`. -/
@[simp] theorem ctSwitch_le_one (h t : ℝ) : ctSwitch h t ≤ 1 := by
  rcases ctSwitch_zero_or_one h t with h0 | h1 <;> linarith

/-- Smooth squared sinusoidal weighting function $\sin^2(\pi s / h)$. -/
noncomputable def ctWeight (h s : ℝ) : ℝ := (Real.sin (Real.pi * s / h)) ^ 2

/-- Defining equation for `ctWeight`. -/
theorem ctWeight_def (h s : ℝ) : ctWeight h s = (Real.sin (Real.pi * s / h)) ^ 2 := by rfl

/-- Nonnegativity of `ctWeight`. -/
@[simp] theorem ctWeight_nonneg (h s : ℝ) : 0 ≤ ctWeight h s := sq_nonneg _

/-- Upper bound `ctWeight h s ≤ 1`. -/
@[simp] theorem ctWeight_le_one (h s : ℝ) : ctWeight h s ≤ 1 := Real.sin_sq_le_one _

/-- Global continuity of `ctWeight h`. -/
@[fun_prop] theorem continuous_ctWeight (h : ℝ) : Continuous (ctWeight h) := by
  rw [show ctWeight h = fun s ↦ (Real.sin (Real.pi * s / h)) ^ 2 from funext (ctWeight_def h)]
  fun_prop

/-- Periodicity of `ctWeight h` under integer multiples of `h`. -/
theorem ctWeight_add_nat_mul {h : ℝ} (hh : h ≠ 0) (s : ℝ) (k : ℕ) :
    ctWeight h (s + (k : ℝ) * h) = ctWeight h s := by
  rw [ctWeight_def, ctWeight_def,
    show Real.pi * (s + (k : ℝ) * h) / h = Real.pi * s / h + (k : ℝ) * Real.pi by field_simp [hh],
    Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow,
    one_mul]

/-- $3h$-periodicity of `ctWeight h`. -/
theorem ctWeight_add_three_mul {h : ℝ} (hh : h ≠ 0) (s : ℝ) (l : ℕ) :
    ctWeight h (s + 3 * (l : ℝ) * h) = ctWeight h s := by
  rw [show 3 * (l : ℝ) * h = ((3 * l : ℕ) : ℝ) * h by push_cast; ring]
  exact ctWeight_add_nat_mul hh s (3 * l)

/-- Vanishing of `ctWeight h` at integer multiples of `h`. -/
@[simp] theorem ctWeight_mul_nat {h : ℝ} (hh : h ≠ 0) (k : ℕ) :
    ctWeight h (((k : ℕ) : ℝ) * h) = 0 := by
  rw [ctWeight_def, show Real.pi * (((k : ℕ) : ℝ) * h) / h = (k : ℝ) * Real.pi by field_simp [hh],
    Real.sin_nat_mul_pi, sq, mul_zero]

/-- Strict positivity of `ctWeight h` at the interior midpoint `5 / 2 * h`. -/
theorem ctWeight_pos_mid {h : ℝ} (hh : h ≠ 0) : 0 < ctWeight h ((5 / 2 : ℝ) * h) := by
  rw [ctWeight_def, show Real.pi * ((5 / 2 : ℝ) * h) / h =
      Real.pi / 2 + ((2 : ℕ) : ℝ) * Real.pi by field_simp [hh]; ring,
    Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
  norm_num

/-- **Definition 1**: admissible $3h$-periodic $C^1$ weighting function
`S : ℝ → ℝ` on `[0, ∞)` supported in positivity on `(2h, 3h)` with vanishing values and
derivatives at `2h` and `3h`. -/
def IsAdmissibleWeight (h : ℝ) (S : ℝ → ℝ) : Prop :=
  0 < h ∧ ContDiffOn ℝ 1 S (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → S (t + 3 * h) = S t) ∧
    (∀ t ∈ Set.Icc (2 * h) (3 * h), 0 ≤ S t) ∧
    (∃ h_star ∈ Set.Ioo (2 * h) (3 * h), 0 < S h_star) ∧
    S (2 * h) = 0 ∧ S (3 * h) = 0 ∧ deriv S (2 * h) = 0 ∧ deriv S (3 * h) = 0

/-- Defining proposition for `IsAdmissibleWeight`. -/
theorem isAdmissibleWeight_def (h : ℝ) (S : ℝ → ℝ) :
    IsAdmissibleWeight h S =
      (0 < h ∧ ContDiffOn ℝ 1 S (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → S (t + 3 * h) = S t) ∧
        (∀ t ∈ Set.Icc (2 * h) (3 * h), 0 ≤ S t) ∧
        (∃ h_star ∈ Set.Ioo (2 * h) (3 * h), 0 < S h_star) ∧
        S (2 * h) = 0 ∧ S (3 * h) = 0 ∧ deriv S (2 * h) = 0 ∧ deriv S (3 * h) = 0) := by rfl

/-- Characterization of `IsAdmissibleWeight`. -/
@[simp] theorem isAdmissibleWeight_iff (h : ℝ) (S : ℝ → ℝ) :
    IsAdmissibleWeight h S ↔
      0 < h ∧ ContDiffOn ℝ 1 S (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → S (t + 3 * h) = S t) ∧
        (∀ t ∈ Set.Icc (2 * h) (3 * h), 0 ≤ S t) ∧
        (∃ h_star ∈ Set.Ioo (2 * h) (3 * h), 0 < S h_star) ∧
        S (2 * h) = 0 ∧ S (3 * h) = 0 ∧ deriv S (2 * h) = 0 ∧ deriv S (3 * h) = 0 := Iff.rfl

/-- Supremum norm $\sup_{s \in [2h, 3h]} |S(s)|$ of a weighting function on the active interval. -/
noncomputable def ctWeightMax (S : ℝ → ℝ) (h : ℝ) : ℝ :=
  sSup ((fun s ↦ |S s|) '' Set.Icc (2 * h) (3 * h))

/-- Defining equation for `ctWeightMax`. -/
theorem ctWeightMax_def (S : ℝ → ℝ) (h : ℝ) :
    ctWeightMax S h = sSup ((fun s ↦ |S s|) '' Set.Icc (2 * h) (3 * h)) := by rfl

/-- Nonnegativity of `ctWeightMax`. -/
@[simp] theorem ctWeightMax_nonneg (S : ℝ → ℝ) (h : ℝ) : 0 ≤ ctWeightMax S h :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

namespace IsAdmissibleWeight

/-- Positivity of `h` from `IsAdmissibleWeight h S`. -/
theorem pos_h {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) : 0 < h := hS.1

/-- `C^1` regularity of `S` on `[0, ∞)` from `IsAdmissibleWeight h S`. -/
theorem contDiffOn {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) :
    ContDiffOn ℝ 1 S (Set.Ici 0) := hS.2.1

/-- Continuity of `S` on `[0, ∞)` from `IsAdmissibleWeight h S`. -/
theorem continuousOn {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) :
    ContinuousOn S (Set.Ici 0) := hS.2.1.continuousOn

/-- Continuity of `S` on the active interval `[2h, 3h]`. -/
theorem continuousOn_act {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) :
    ContinuousOn S (Set.Icc (2 * h) (3 * h)) :=
  hS.continuousOn.mono fun _ ht ↦ (by linarith [hS.pos_h] : (0 : ℝ) ≤ 2 * h).trans ht.1

/-- Nonnegativity of `S` on `[2h, 3h]`. -/
theorem nonneg_on_act {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) :
    ∀ t ∈ Set.Icc (2 * h) (3 * h), 0 ≤ S t := hS.2.2.2.1

/-- Existence of an interior point `h_star ∈ (2h, 3h)` with `0 < S h_star`. -/
theorem exists_pos_act {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) :
    ∃ h_star ∈ Set.Ioo (2 * h) (3 * h), 0 < S h_star := hS.2.2.2.2.1

/-- Vanishing of `S` at `2h`. -/
theorem two_mul {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) : S (2 * h) = 0 := hS.2.2.2.2.2.1

/-- Vanishing of `S` at `3h`. -/
theorem three_mul {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) :
    S (3 * h) = 0 := hS.2.2.2.2.2.2.1

/-- Vanishing of `deriv S` at `2h`. -/
theorem deriv_two_mul {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) :
    deriv S (2 * h) = 0 := hS.2.2.2.2.2.2.2.1

/-- Vanishing of `deriv S` at `3h`. -/
theorem deriv_three_mul {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) :
    deriv S (3 * h) = 0 := hS.2.2.2.2.2.2.2.2

/-- Iterated $3h$-periodicity of `S` on `[0, ∞)`. -/
theorem add_three_mul {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) (l : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : S (t + 3 * (l : ℝ) * h) = S t := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hpos : 0 ≤ t + 3 * (l : ℝ) * h := by have hh := hS.pos_h.le; positivity
    rw [show t + 3 * ((l + 1 : ℕ) : ℝ) * h = (t + 3 * (l : ℝ) * h) + 3 * h by push_cast; ring,
      hS.2.2.1 _ hpos, ih]

/-- Vanishing of `S` at `(3l + 2) * h`. -/
theorem eq_zero_of_two_mul_add {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) (l : ℕ) :
    S (((3 * l + 2 : ℕ) : ℝ) * h) = 0 := by
  rw [show ((3 * l + 2 : ℕ) : ℝ) * h = 2 * h + 3 * (l : ℝ) * h by push_cast; ring,
    hS.add_three_mul l (by linarith [hS.pos_h]), hS.two_mul]

/-- Vanishing of `S` at `(3l + 3) * h`. -/
theorem eq_zero_of_three_mul_add {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) (l : ℕ) :
    S (((3 * l + 3 : ℕ) : ℝ) * h) = 0 := by
  rw [show ((3 * l + 3 : ℕ) : ℝ) * h = 3 * h + 3 * (l : ℝ) * h by push_cast; ring,
    hS.add_three_mul l (by linarith [hS.pos_h]), hS.three_mul]

/-- On $[3lh, (3l+2)h]$, `S t * ctSwitch h t = 0`. -/
theorem mul_ctSwitch_eq_zero_of_mem_Icc {h t : ℝ} {S : ℝ → ℝ} {l : ℕ}
    (hS : IsAdmissibleWeight h S)
    (ht : t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)) :
    S t * ctSwitch h t = 0 := by rw [ctSwitch_eq_zero_of_mem_Icc hS.pos_h ht, mul_zero]

/-- On $[(3l+2)h, (3l+3)h]$, `S t * ctSwitch h t = S t`. -/
theorem mul_ctSwitch_eq_of_mem_Icc {h t : ℝ} {S : ℝ → ℝ} {l : ℕ}
    (hS : IsAdmissibleWeight h S)
    (ht : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    S t * ctSwitch h t = S t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rw [hS.eq_zero_of_two_mul_add l, zero_mul]
  · rcases eq_or_lt_of_le ht.2 with rfl | hgt
    · rw [hS.eq_zero_of_three_mul_add l, zero_mul]
    · rw [ctSwitch_eq_one_of_mem_Ioo hS.pos_h ⟨hlt, hgt⟩, mul_one]

/-- Continuity of `t ↦ S t * ctSwitch h t` on `[0, ∞)`. -/
theorem mul_ctSwitch_continuousOn {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) :
    ContinuousOn (fun t ↦ S t * ctSwitch h t) (Set.Ici 0) := by
  refine continuousOn_Ici_of_blocks hS.pos_h fun l ↦ ?_
  have h1 : ContinuousOn (fun t ↦ S t * ctSwitch h t)
      (Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)) :=
    continuousOn_const.congr fun _ ht ↦ hS.mul_ctSwitch_eq_zero_of_mem_Icc ht
  have h2 : ContinuousOn (fun t ↦ S t * ctSwitch h t)
      (Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :=
    (hS.continuousOn.mono fun _ (ht : _ ∈ Set.Icc _ _) ↦
      (mul_nonneg (Nat.cast_nonneg _) hS.pos_h.le).trans ht.1).congr fun _ ht ↦
      hS.mul_ctSwitch_eq_of_mem_Icc ht
  rw [← Set.Icc_union_Icc_eq_Icc
    (show ((3 * l : ℕ) : ℝ) * h ≤ ((3 * l + 2 : ℕ) : ℝ) * h by push_cast; linarith [hS.pos_h])
    (show ((3 * l + 2 : ℕ) : ℝ) * h ≤ ((3 * l + 3 : ℕ) : ℝ) * h by push_cast; linarith [hS.pos_h])]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

/-- Boundedness above of `|S|` on any compact interval `[a, b] ⊆ [0, ∞)`. -/
theorem bddAbove_Icc {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) {a b : ℝ} (ha : 0 ≤ a) :
    BddAbove ((fun s ↦ |S s|) '' Set.Icc a b) :=
  isCompact_Icc.bddAbove_image
    ((hS.continuousOn.mono fun _ (hs : _ ∈ Set.Icc _ _) ↦ ha.trans hs.1).abs)

/-- Pointwise bound `|S s| ≤ ctWeightMax S h` for `s ∈ [2h, 3h]`. -/
theorem abs_le_ctWeightMax {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) {s : ℝ}
    (hs : s ∈ Set.Icc (2 * h) (3 * h)) : |S s| ≤ ctWeightMax S h :=
  le_csSup (hS.bddAbove_Icc (by linarith [hS.pos_h])) ⟨s, hs, rfl⟩

/-- Pointwise bound `|S s| ≤ ctWeightMax S h` on each excitation interval `[(3l+2)h, (3l+3)h]`. -/
theorem abs_le_ctWeightMax_of_mem_act {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) {l : ℕ}
    {s : ℝ} (hs : s ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    |S s| ≤ ctWeightMax S h := by
  let r : ℝ := s - 3 * (l : ℝ) * h
  have h1 : ((3 * l + 2 : ℕ) : ℝ) * h = 2 * h + 3 * (l : ℝ) * h := by push_cast; ring
  have h2 : ((3 * l + 3 : ℕ) : ℝ) * h = 3 * h + 3 * (l : ℝ) * h := by push_cast; ring
  have hr : r ∈ Set.Icc (2 * h) (3 * h) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [show S s = S r from by
    rw [show s = r + 3 * (l : ℝ) * h by dsimp only [r]; ring]
    exact hS.add_three_mul l (by linarith [hS.pos_h, hr.1])]
  exact hS.abs_le_ctWeightMax hr

/-- Global bound `|S s * ctSwitch h s| ≤ ctWeightMax S h` for `0 ≤ s`. -/
theorem abs_mul_ctSwitch_le_ctWeightMax {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) {s : ℝ}
    (hs : 0 ≤ s) : |S s * ctSwitch h s| ≤ ctWeightMax S h := by
  have h3h : 0 < 3 * h := by positivity [hS.pos_h]
  let l : ℕ := Nat.floor (s / (3 * h))
  have hfl1 : ((3 * l : ℕ) : ℝ) * h ≤ s := by
    have := (le_div_iff₀ h3h).mp (Nat.floor_le (div_nonneg hs h3h.le)); push_cast; linarith
  have hfl2 : s < ((3 * l + 3 : ℕ) : ℝ) * h := by
    have := (div_lt_iff₀ h3h).mp (Nat.lt_floor_add_one (s / (3 * h))); push_cast; linarith
  rcases le_or_gt s (((3 * l + 2 : ℕ) : ℝ) * h) with hle | hgt
  · rw [hS.mul_ctSwitch_eq_zero_of_mem_Icc ⟨hfl1, hle⟩, abs_zero]; exact ctWeightMax_nonneg S h
  · rw [ctSwitch_eq_one_of_mem_Ioo hS.pos_h ⟨hgt, hfl2⟩, mul_one]
    exact hS.abs_le_ctWeightMax_of_mem_act ⟨hgt.le, hfl2.le⟩

/-- Global period-supremum bound `‖S s‖ ≤ sSup ((fun r ↦ |S r|) '' Set.Icc 0 (3 * h))` for
`0 ≤ s` via $3h$-periodicity. -/
theorem norm_S_le {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) {s : ℝ} (hs : 0 ≤ s) :
    ‖S s‖ ≤ sSup ((fun r ↦ |S r|) '' Set.Icc 0 (3 * h)) := by
  have h3h : 0 < 3 * h := by positivity [hS.pos_h]
  let l : ℕ := Nat.floor (s / (3 * h))
  let r : ℝ := s - 3 * (l : ℝ) * h
  have hfl1 := (le_div_iff₀ h3h).mp (Nat.floor_le (div_nonneg hs h3h.le))
  have hfl2 := (div_lt_iff₀ h3h).mp (Nat.lt_floor_add_one (s / (3 * h)))
  have hr : r ∈ Set.Icc 0 (3 * h) := ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
  rw [Real.norm_eq_abs, show S s = S r from by
    rw [show s = r + 3 * (l : ℝ) * h by dsimp only [r]; ring]
    exact hS.add_three_mul l hr.1]
  exact le_csSup (hS.bddAbove_Icc le_rfl) ⟨r, hr, rfl⟩

/-- Strict positivity `0 < ctWeightMax S h` for an admissible weighting function. -/
theorem ctWeightMax_pos {h : ℝ} {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S) :
    0 < ctWeightMax S h := by
  obtain ⟨h_star, hmem, hpos⟩ := hS.exists_pos_act
  exact (abs_pos.mpr hpos.ne').trans_le (hS.abs_le_ctWeightMax (Set.Ioo_subset_Icc_self hmem))

end IsAdmissibleWeight

private lemma hasDerivAt_ctWeight (h t : ℝ) :
    HasDerivAt (ctWeight h)
      (2 * Real.sin (Real.pi * t / h) * (Real.cos (Real.pi * t / h) * (Real.pi / h))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * s / h) (Real.pi / h) t := by
    simpa [div_eq_mul_inv, mul_comm, mul_assoc] using (hasDerivAt_id t).const_mul (Real.pi / h)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s / h))
      (Real.cos (Real.pi * t / h) * (Real.pi / h)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi * t / h)).comp t h1
  rw [show ctWeight h =
      (fun s : ℝ ↦ Real.sin (Real.pi * s / h)) * (fun s : ℝ ↦ Real.sin (Real.pi * s / h)) by
    funext s; simp [ctWeight_def, sq]]
  exact (h2.mul h2).congr_deriv (by ring)

/-- The standard weight `ctWeight h s = sin^2(πs / h)` satisfies `IsAdmissibleWeight h` when
`0 < h`. -/
theorem isAdmissibleWeight_ctWeight {h : ℝ} (hh : 0 < h) : IsAdmissibleWeight h (ctWeight h) := by
  refine ⟨hh, ?_, fun t _ ↦ by simpa using ctWeight_add_three_mul hh.ne' t 1,
    fun t _ ↦ ctWeight_nonneg h t,
    ⟨(5 / 2 : ℝ) * h, ⟨by linarith, by linarith⟩, ctWeight_pos_mid hh.ne'⟩,
    by simpa using ctWeight_mul_nat hh.ne' 2,
    by simpa using ctWeight_mul_nat hh.ne' 3, ?_, ?_⟩
  · have hlin : ContDiff ℝ 1 (fun s : ℝ ↦ Real.pi * s / h) := by
      simp_rw [div_eq_mul_inv]; exact (contDiff_const.mul contDiff_id).mul contDiff_const
    exact (hlin.sin.pow 2).contDiffOn
  · rw [(hasDerivAt_ctWeight h (2 * h)).deriv,
      show Real.pi * (2 * h) / h = ((2 : ℕ) : ℝ) * Real.pi by push_cast; field_simp [hh.ne'],
      Real.sin_nat_mul_pi, mul_zero, zero_mul]
  · rw [(hasDerivAt_ctWeight h (3 * h)).deriv,
      show Real.pi * (3 * h) / h = ((3 : ℕ) : ℝ) * Real.pi by push_cast; field_simp [hh.ne'],
      Real.sin_nat_mul_pi, mul_zero, zero_mul]

/-- On $[3lh, (3l+2)h]$, `ctWeight h t * ctSwitch h t = 0`. -/
theorem ctWeight_mul_ctSwitch_eq_zero_of_mem_Icc {h t : ℝ} {l : ℕ} (hh : 0 < h)
    (ht : t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)) :
    ctWeight h t * ctSwitch h t = 0 :=
  (isAdmissibleWeight_ctWeight hh).mul_ctSwitch_eq_zero_of_mem_Icc ht

/-- On $[(3l+2)h, (3l+3)h]$, `ctWeight h t * ctSwitch h t = ctWeight h t`. -/
theorem ctWeight_mul_ctSwitch_eq_ctWeight_of_mem_Icc {h t : ℝ} {l : ℕ} (hh : 0 < h)
    (ht : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    ctWeight h t * ctSwitch h t = ctWeight h t :=
  (isAdmissibleWeight_ctWeight hh).mul_ctSwitch_eq_of_mem_Icc ht

/-- Global continuity of `t ↦ ctWeight h t * ctSwitch h t` on `[0, ∞)` when `0 < h`. -/
theorem ctWeight_mul_ctSwitch_continuous {h : ℝ} (hh : 0 < h) :
    ContinuousOn (fun t ↦ ctWeight h t * ctSwitch h t) (Set.Ici 0) :=
  (isAdmissibleWeight_ctWeight hh).mul_ctSwitch_continuousOn

/-- Continuity of `t ↦ ctWeight h t * ctSwitch h t` on each period interval $[3lh, (3l+3)h]$. -/
theorem ctWeight_mul_ctSwitch_continuousOn_Icc {h : ℝ} (hh : 0 < h) (l : ℕ) :
    ContinuousOn (fun t ↦ ctWeight h t * ctSwitch h t)
      (Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :=
  (ctWeight_mul_ctSwitch_continuous hh).mono
    fun _ (ht : _ ∈ Set.Icc _ _) ↦ (mul_nonneg (Nat.cast_nonneg _) hh.le).trans ht.1

/-- **Definition 2**: continuous-time fixed-time input-to-state stability (ISS)
over a normed disturbance space `D` and normed state space `E`. -/
def IsCtFixedTimeISS {D E : Type*} [Norm D] [Norm E]
    (AdmissibleInit : E → Prop) (AdmissibleDist : (ℝ → D) → Prop)
    (IsSol : E → (ℝ → D) → (ℝ → E) → Prop) : Prop :=
  ∃ (φ : ℝ → ℝ) (T₁ T₂ : ℝ), ODE.IsClassK φ ∧ 0 ≤ T₂ ∧ T₂ ≤ T₁ ∧
    ∀ x₀ : E, AdmissibleInit x₀ → ∀ δ : ℝ → D, AdmissibleDist δ →
      (∃ x : ℝ → E, x 0 = x₀ ∧ IsSol x₀ δ x) ∧
      (∀ x₁ x₂ : ℝ → E, x₁ 0 = x₀ → x₂ 0 = x₀ → IsSol x₀ δ x₁ → IsSol x₀ δ x₂ →
        Set.EqOn x₁ x₂ (Set.Ici 0)) ∧
      ∀ x : ℝ → E, x 0 = x₀ → IsSol x₀ δ x → ∀ t : ℝ, T₁ ≤ t →
        ‖x t‖ ≤ φ (intervalSupNorm δ (t - T₂) t)

/-- Defining proposition for `IsCtFixedTimeISS`. -/
theorem isCtFixedTimeISS_def {D E : Type*} [Norm D] [Norm E]
    (AdmissibleInit : E → Prop) (AdmissibleDist : (ℝ → D) → Prop)
    (IsSol : E → (ℝ → D) → (ℝ → E) → Prop) :
    IsCtFixedTimeISS AdmissibleInit AdmissibleDist IsSol =
      (∃ (φ : ℝ → ℝ) (T₁ T₂ : ℝ), ODE.IsClassK φ ∧ 0 ≤ T₂ ∧ T₂ ≤ T₁ ∧
        ∀ x₀ : E, AdmissibleInit x₀ → ∀ δ : ℝ → D, AdmissibleDist δ →
          (∃ x : ℝ → E, x 0 = x₀ ∧ IsSol x₀ δ x) ∧
          (∀ x₁ x₂ : ℝ → E, x₁ 0 = x₀ → x₂ 0 = x₀ → IsSol x₀ δ x₁ → IsSol x₀ δ x₂ →
            Set.EqOn x₁ x₂ (Set.Ici 0)) ∧
          ∀ x : ℝ → E, x 0 = x₀ → IsSol x₀ δ x → ∀ t : ℝ, T₁ ≤ t →
            ‖x t‖ ≤ φ (intervalSupNorm δ (t - T₂) t)) := by rfl

/-- Characterization of `IsCtFixedTimeISS`. -/
@[simp]
theorem isCtFixedTimeISS_iff {D E : Type*} [Norm D] [Norm E]
    (AdmissibleInit : E → Prop) (AdmissibleDist : (ℝ → D) → Prop)
    (IsSol : E → (ℝ → D) → (ℝ → E) → Prop) :
    IsCtFixedTimeISS AdmissibleInit AdmissibleDist IsSol ↔
      ∃ (φ : ℝ → ℝ) (T₁ T₂ : ℝ), ODE.IsClassK φ ∧ 0 ≤ T₂ ∧ T₂ ≤ T₁ ∧
        ∀ x₀ : E, AdmissibleInit x₀ → ∀ δ : ℝ → D, AdmissibleDist δ →
          (∃ x : ℝ → E, x 0 = x₀ ∧ IsSol x₀ δ x) ∧
          (∀ x₁ x₂ : ℝ → E, x₁ 0 = x₀ → x₂ 0 = x₀ → IsSol x₀ δ x₁ → IsSol x₀ δ x₂ →
            Set.EqOn x₁ x₂ (Set.Ici 0)) ∧
          ∀ x : ℝ → E, x 0 = x₀ → IsSol x₀ δ x → ∀ t : ℝ, T₁ ≤ t →
            ‖x t‖ ≤ φ (intervalSupNorm δ (t - T₂) t) := Iff.rfl

/-- Weighted continuous-time controllability Gramian $W_{\mathrm{c}}$ on $[2h, 3h]$. -/
noncomputable def ctGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.weightedControllabilityGramian A B₀ S (2 * h) (3 * h)

/-- Defining equation for `ctGramian`. -/
theorem ctGramian_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h : ℝ) :
    ctGramian A B₀ S h = Matrix.weightedControllabilityGramian A B₀ S (2 * h) (3 * h) := by rfl

/-- Symmetry of `ctGramian`. -/
theorem isSymm_ctGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h : ℝ) : (ctGramian A B₀ S h).IsSymm :=
  Matrix.isSymm_weightedControllabilityGramian A B₀ S (2 * h) (3 * h)

/-- Positive definiteness of `ctGramian` under Kalman controllability and `IsAdmissibleWeight`. -/
theorem posDef_ctGramian_of_isControllable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h : ℝ}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S) :
    (ctGramian A B₀ S h).PosDef :=
  Matrix.posDef_weightedControllabilityGramian_of_isControllable hctrl
    (by linarith [hS.pos_h]) hS.continuousOn_act hS.nonneg_on_act hS.exists_pos_act

/-- Invertibility (`IsUnit`) of `ctGramian` under controllability and `IsAdmissibleWeight`. -/
theorem isUnit_ctGramian_of_isControllable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h : ℝ}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S) :
    IsUnit (ctGramian A B₀ S h) := (posDef_ctGramian_of_isControllable hctrl hS).isUnit

/-- Right-inverse identity `ctGramian * (ctGramian)⁻¹ = 1`. -/
theorem ctGramian_mul_inv {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h : ℝ}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S) :
    ctGramian A B₀ S h * (ctGramian A B₀ S h)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_ctGramian_of_isControllable hctrl hS))

/-- Left-inverse identity `(ctGramian)⁻¹ * ctGramian = 1`. -/
theorem inv_mul_ctGramian {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h : ℝ}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S) :
    (ctGramian A B₀ S h)⁻¹ * ctGramian A B₀ S h = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_ctGramian_of_isControllable hctrl hS))

/-- Continuity of the one-parameter matrix exponential flow `s ↦ NormedSpace.exp (s • A)`. -/
@[scoped fun_prop] theorem continuous_exp_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

/-- Local block gain $K_{\mathrm{blk}}(r) = B_0^\top e^{-r A^\top} W_{\mathrm{c}}^{-1}
e^{-(r - h) A}$. -/
noncomputable def ctGainBlock {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h r : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  B₀ᵀ * NormedSpace.exp ((-r) • Aᵀ) * (ctGramian A B₀ S h)⁻¹ * NormedSpace.exp (-(r - h) • A)

/-- Defining equation for `ctGainBlock`. -/
theorem ctGainBlock_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h r : ℝ) : ctGainBlock A B₀ S h r =
      B₀ᵀ * NormedSpace.exp ((-r) • Aᵀ) * (ctGramian A B₀ S h)⁻¹ *
        NormedSpace.exp (-(r - h) • A) := by rfl

/-- Continuity of `ctGainBlock A B₀ S h`. -/
@[fun_prop] theorem continuous_ctGainBlock {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ) :
    Continuous (ctGainBlock A B₀ S h) := by
  rw [show ctGainBlock A B₀ S h = fun r ↦ B₀ᵀ * NormedSpace.exp ((-r) • Aᵀ) *
      (ctGramian A B₀ S h)⁻¹ * NormedSpace.exp (-(r - h) • A) from
    funext (ctGainBlock_def A B₀ S h)]
  have h1 := continuous_matrix_mul (continuous_const (y := B₀ᵀ))
    ((continuous_exp_smul Aᵀ).comp continuous_neg)
  have h2 := continuous_matrix_mul h1 (continuous_const (y := (ctGramian A B₀ S h)⁻¹))
  exact continuous_matrix_mul h2
    ((continuous_exp_smul A).comp (continuous_neg.comp (continuous_id.sub continuous_const)))

/-- Exponential cancellation identity `ctGainBlock A B₀ S h r * exp((r - h - τ₀) • A)`. -/
theorem ctGainBlock_mul_exp {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h r τ₀ : ℝ) :
    ctGainBlock A B₀ S h r * NormedSpace.exp ((r - h - τ₀) • A) =
      B₀ᵀ * NormedSpace.exp ((-r) • Aᵀ) * (ctGramian A B₀ S h)⁻¹ *
        NormedSpace.exp ((-τ₀) • A) := by
  rw [ctGainBlock_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    ← exp_smul_add, show -(r - h) + (r - h - τ₀) = -τ₀ by ring,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- Periodic time-varying controller gain $K(t) = K_{\mathrm{blk}}(t - 3lh)$. -/
noncomputable def ctGain {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h t : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  let l : ℕ := Nat.floor (t / (3 * h)); ctGainBlock A B₀ S h (t - 3 * (l : ℝ) * h)

/-- Defining equation for `ctGain`. -/
theorem ctGain_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h t : ℝ) : ctGain A B₀ S h t =
      let l : ℕ := Nat.floor (t / (3 * h)); ctGainBlock A B₀ S h (t - 3 * (l : ℝ) * h) := by rfl

/-- On $[3lh, (3l+3)h)$, `ctGain` evaluates via `ctGainBlock` at local coordinate `t - 3lh`. -/
theorem ctGain_eq_block {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) {h t : ℝ} {l : ℕ} (hh : 0 < h)
    (ht : t ∈ Set.Ico (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    ctGain A B₀ S h t = ctGainBlock A B₀ S h (t - 3 * (l : ℝ) * h) := by
  have hfl : Nat.floor (t / (3 * h)) = l := nat_floor_div_three_mul hh ht.1 ht.2
  rw [ctGain_def]; dsimp only; rw [hfl]

/-- Continuity of `(S t * ctSwitch h t) • ctGain A B₀ S h t` on `[0, ∞)` for admissible `S`. -/
theorem continuousOn_mul_ctSwitch_smul_ctGain {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (hS : IsAdmissibleWeight h S) :
    ContinuousOn (fun t ↦ (S t * ctSwitch h t) • ctGain A B₀ S h t) (Set.Ici 0) := by
  refine continuousOn_Ici_of_blocks hS.pos_h fun l ↦ ?_
  have h1 : ContinuousOn (fun t ↦ (S t * ctSwitch h t) • ctGain A B₀ S h t)
      (Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)) :=
    continuousOn_const.congr fun t ht ↦ by rw [hS.mul_ctSwitch_eq_zero_of_mem_Icc ht, zero_smul]
  have h2 : ContinuousOn (fun t ↦ (S t * ctSwitch h t) • ctGain A B₀ S h t)
      (Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) := by
    have hS_cont : ContinuousOn S
        (Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :=
      hS.continuousOn.mono fun _ (ht : _ ∈ Set.Icc _ _) ↦
        (mul_nonneg (Nat.cast_nonneg _) hS.pos_h.le).trans ht.1
    have hc : ContinuousOn (fun t : ℝ ↦ S t • ctGainBlock A B₀ S h (t - 3 * (l : ℝ) * h))
        (Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :=
      hS_cont.smul
        ((continuous_ctGainBlock A B₀ S h).comp (continuous_id.sub continuous_const)).continuousOn
    refine hc.congr fun t ht ↦ ?_
    rw [hS.mul_ctSwitch_eq_of_mem_Icc ht]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · dsimp only; rw [hS.eq_zero_of_three_mul_add l, zero_smul, zero_smul]
    · have hIco : t ∈ Set.Ico (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) :=
        ⟨le_trans (by push_cast; linarith [hS.pos_h]) ht.1, hlt⟩
      rw [ctGain_eq_block A B₀ S hS.pos_h hIco]
  rw [← Set.Icc_union_Icc_eq_Icc
    (show ((3 * l : ℕ) : ℝ) * h ≤ ((3 * l + 2 : ℕ) : ℝ) * h by push_cast; linarith [hS.pos_h])
    (show ((3 * l + 2 : ℕ) : ℝ) * h ≤ ((3 * l + 3 : ℕ) : ℝ) * h by push_cast; linarith [hS.pos_h])]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

/-- Constant-delay noisy measurement output $y(t) = x(t - \tau_0) + w_2(t)$ for $t > 0$. -/
noncomputable def ctMeasConst {n : ℕ} (τ₀ : ℝ) (x w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := if t ≤ 0 then 0 else x (t - τ₀) + w₂ t

/-- Defining equation for `ctMeasConst`. -/
theorem ctMeasConst_def {n : ℕ} (τ₀ : ℝ) (x w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ctMeasConst τ₀ x w₂ t = if t ≤ 0 then 0 else x (t - τ₀) + w₂ t := by rfl

/-- Evaluation of `ctMeasConst` for `t ≤ 0`. -/
@[simp] theorem ctMeasConst_of_nonpos {n : ℕ} {τ₀ : ℝ} {x w₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} (ht : t ≤ 0) : ctMeasConst τ₀ x w₂ t = 0 :=
  ctMeasConst_def τ₀ x w₂ t ▸ ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot

/-- Evaluation of `ctMeasConst` for `0 < t`. -/
@[simp] theorem ctMeasConst_of_pos {n : ℕ} {τ₀ : ℝ} {x w₂ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht : 0 < t) : ctMeasConst τ₀ x w₂ t = x (t - τ₀) + w₂ t :=
  ctMeasConst_def τ₀ x w₂ t ▸ ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr ht)

/-- Varying-delay noisy measurement output $y(t) = x(t - \tau(t)) + w_2(t)$ for $t > 0$. -/
noncomputable def ctMeasVarying {n : ℕ} (τ : ℝ → ℝ) (x w₂ : ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) : EuclideanSpace ℝ (Fin n) := if t ≤ 0 then 0 else x (t - τ t) + w₂ t

/-- Defining equation for `ctMeasVarying`. -/
theorem ctMeasVarying_def {n : ℕ} (τ : ℝ → ℝ) (x w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ctMeasVarying τ x w₂ t = if t ≤ 0 then 0 else x (t - τ t) + w₂ t := by rfl

/-- Evaluation of `ctMeasVarying` for `t ≤ 0`. -/
@[simp] theorem ctMeasVarying_of_nonpos {n : ℕ} {τ : ℝ → ℝ} {x w₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} (ht : t ≤ 0) : ctMeasVarying τ x w₂ t = 0 :=
  ctMeasVarying_def τ x w₂ t ▸ ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot

/-- Evaluation of `ctMeasVarying` for `0 < t`. -/
@[simp] theorem ctMeasVarying_of_pos {n : ℕ} {τ : ℝ → ℝ} {x w₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} (ht : 0 < t) : ctMeasVarying τ x w₂ t = x (t - τ t) + w₂ t :=
  ctMeasVarying_def τ x w₂ t ▸ ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr ht)

/-- Continuous-time act-and-wait controller $u(t) = -K(t) S(t) g(t) y(t - h)$. -/
noncomputable def ctControl {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  -(S t * ctSwitch h t) • matMulVec (ctGain A B₀ S h t) (y (t - h))

/-- Defining equation for `ctControl`. -/
theorem ctControl_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ctControl A B₀ S h y t =
      -(S t * ctSwitch h t) • matMulVec (ctGain A B₀ S h t) (y (t - h)) := by rfl

/-- On $[3lh, (3l+2)h]$, `ctControl` vanishes identically. -/
theorem ctControl_eq_zero_of_mem_Icc {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h t : ℝ} {l : ℕ}
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (hh : 0 < h)
    (ht : t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)) :
    ctControl A B₀ S h y t = 0 := by
  rw [ctControl_def, ctSwitch_eq_zero_of_mem_Icc hh ht, mul_zero, neg_zero, zero_smul]

/-- At every epoch $3lh$, `ctControl` vanishes. -/
@[simp] theorem ctControl_three_mul {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h : ℝ} (y : ℝ → EuclideanSpace ℝ (Fin n))
    (hh : 0 < h) (l : ℕ) : ctControl A B₀ S h y (3 * (l : ℝ) * h) = 0 := by
  have hcast : 3 * (l : ℝ) * h = ((3 * l : ℕ) : ℝ) * h := by push_cast; ring
  rw [hcast]; exact ctControl_eq_zero_of_mem_Icc A B₀ S y hh ⟨le_rfl, by push_cast; linarith⟩

/-- On $((3l+2)h, (3l+3)h]$, `ctControl` reduces to the block-gain action with `S t`. -/
theorem ctControl_eq_block {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    {S : ℝ → ℝ} {h t : ℝ} {l : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin n))
    (hS : IsAdmissibleWeight h S)
    (ht : t ∈ Set.Ioc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    ctControl A B₀ S h y t =
      -(S t) • matMulVec (ctGainBlock A B₀ S h (t - 3 * (l : ℝ) * h)) (y (t - h)) := by
  rw [ctControl_def]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [hS.eq_zero_of_three_mul_add l, zero_mul, neg_zero, zero_smul, zero_smul]
  · have hIco : t ∈ Set.Ico (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) :=
      ⟨le_trans (by push_cast; linarith [hS.pos_h]) ht.1.le, hlt⟩
    rw [hS.mul_ctSwitch_eq_of_mem_Icc ⟨ht.1.le, hlt.le⟩, ctGain_eq_block A B₀ S hS.pos_h hIco]

/-- Specialization of `ctControl_eq_block` to `ctMeasConst`. -/
theorem ctControl_eq_block_measConst {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τ₀ t : ℝ} {l : ℕ}
    (x w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (hS : IsAdmissibleWeight h S)
    (ht : t ∈ Set.Ioc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    ctControl A B₀ S h (ctMeasConst τ₀ x w₂) t =
      -(S t) • matMulVec (ctGainBlock A B₀ S h (t - 3 * (l : ℝ) * h))
        (x (t - h - τ₀) + w₂ (t - h)) := by
  have hmin : (0 : ℝ) ≤ (l : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hS.pos_h.le
  have hpos : 0 < t - h := by have := ht.1; push_cast at this; linarith [hS.pos_h]
  rw [ctControl_eq_block A B₀ _ hS ht, ctMeasConst_of_pos hpos]

/-- Specialization of `ctControl_eq_block` to `ctMeasVarying`. -/
theorem ctControl_eq_block_measVarying {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h t : ℝ} {l : ℕ} (τ : ℝ → ℝ)
    (x w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (hS : IsAdmissibleWeight h S)
    (ht : t ∈ Set.Ioc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    ctControl A B₀ S h (ctMeasVarying τ x w₂) t =
      -(S t) • matMulVec (ctGainBlock A B₀ S h (t - 3 * (l : ℝ) * h))
        (x (t - h - τ (t - h)) + w₂ (t - h)) := by
  have hmin : (0 : ℝ) ≤ (l : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hS.pos_h.le
  have hpos : 0 < t - h := by have := ht.1; push_cast at this; linarith [hS.pos_h]
  rw [ctControl_eq_block A B₀ _ hS ht, ctMeasVarying_of_pos hpos]

end ControllerBlocks

section SolutionAndVariationOfConstants

/-- Interval integrability of `s ↦ matMulVec (M s) (g s)` when `M` is continuous on `uIcc a b`
and `g` is interval integrable. -/
theorem intervalIntegrable_continuousOn_matMulVec {m n : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin n) ℝ} {g : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hM : ContinuousOn M (Set.uIcc a b)) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s ↦ matMulVec (M s) (g s)) volume a b := by
  classical
  have heq : (fun s ↦ matMulVec (M s) (g s)) = ∑ i : Fin m, ∑ j : Fin n,
      fun s ↦ M s i j • WithLp.toLp 2 (Pi.single (M := fun _ : Fin m ↦ ℝ) i ((g s).ofLp j)) := by
    ext s i; simp [matMulVec_def, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hMij : ContinuousOn (fun s ↦ M s i j) (Set.uIcc a b) :=
    (LinearMap.continuous_of_finiteDimensional
      { toFun := fun N : Matrix (Fin m) (Fin n) ℝ ↦ N i j
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ by simp
        : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] ℝ }).comp_continuousOn hM
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap.comp
      ((LinearMap.single ℝ (fun _ : Fin m ↦ ℝ) i).comp ((LinearMap.proj (R := ℝ) j).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap))).toContinuousLinearMap
  have hgij : IntervalIntegrable
      (fun s ↦ WithLp.toLp 2 (Pi.single (M := fun _ : Fin m ↦ ℝ) i ((g s).ofLp j)))
      volume a b := ⟨L.integrable_comp hg.1, L.integrable_comp hg.2⟩
  exact hgij.continuousOn_smul hMij

/-- Interval integrability of `ctControl A B₀ S h y` on `[a, b] ⊆ [0, ∞)` whenever
`s ↦ y (s - h)` is interval integrable on `a..b` and `S` is an admissible weight. -/
theorem intervalIntegrable_ctControl {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h a b : ℝ} (y : ℝ → EuclideanSpace ℝ (Fin n))
    (hS : IsAdmissibleWeight h S) (ha : 0 ≤ a) (hab : a ≤ b)
    (hy : IntervalIntegrable (fun s ↦ y (s - h)) volume a b) :
    IntervalIntegrable (ctControl A B₀ S h y) volume a b := by
  have heq : ctControl A B₀ S h y =
      fun s ↦ matMulVec (-((S s * ctSwitch h s) • ctGain A B₀ S h s)) (y (s - h)) := by
    funext s; rw [ctControl_def, ← neg_smul, smul_matMulVec]
  rw [heq]; refine intervalIntegrable_continuousOn_matMulVec ?_ hy
  rw [Set.uIcc_of_le hab]
  exact ((continuousOn_mul_ctSwitch_smul_ctGain A B₀ hS).neg).mono fun s hs ↦ ha.trans hs.1

/-- Continuous-time Carathéodory / integral solution predicate on `[0, ∞)`. -/
def IsCtSol {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w₁ x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧
    (∀ t : ℝ, 0 ≤ t → IntervalIntegrable
      (fun s ↦ matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s) volume 0 t) ∧
    (∀ t : ℝ, 0 ≤ t → x t = x 0 + ∫ s in (0 : ℝ)..t,
      (matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s))

/-- Defining proposition for `IsCtSol`. -/
theorem isCtSol_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w₁ x : ℝ → EuclideanSpace ℝ (Fin n)) : IsCtSol A B u f w₁ x =
      (ContinuousOn x (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → IntervalIntegrable
          (fun s ↦ matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s) volume 0 t) ∧
        (∀ t : ℝ, 0 ≤ t → x t = x 0 + ∫ s in (0 : ℝ)..t,
          (matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s))) := by rfl

/-- Characterization of `IsCtSol`. -/
@[simp] theorem isCtSol_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w₁ x : ℝ → EuclideanSpace ℝ (Fin n)) : IsCtSol A B u f w₁ x ↔
      ContinuousOn x (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → IntervalIntegrable
          (fun s ↦ matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s) volume 0 t) ∧
        (∀ t : ℝ, 0 ≤ t → x t = x 0 + ∫ s in (0 : ℝ)..t,
          (matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s)) := Iff.rfl

/-- Continuity of an `IsCtSol` trajectory on `[0, ∞)`. -/
theorem IsCtSol.continuousOn {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsCtSol A B u f w₁ x) :
    ContinuousOn x (Set.Ici 0) := hx.1

/-- Interval integrability on `0..t` for `t ≥ 0` from `IsCtSol`. -/
theorem IsCtSol.intervalIntegrable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsCtSol A B u f w₁ x) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s ↦ matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s) volume 0 t :=
  hx.2.1 t ht

/-- Integral identity on `0..t` for `t ≥ 0` from `IsCtSol`. -/
theorem IsCtSol.integral_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsCtSol A B u f w₁ x) {t : ℝ} (ht : 0 ≤ t) :
    x t = x 0 + ∫ s in (0 : ℝ)..t,
      (matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s) := hx.2.2 t ht

/-- Interval integrability on `a..b` for `0 ≤ a`, `0 ≤ b` from `IsCtSol`. -/
theorem IsCtSol.intervalIntegrable_on {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsCtSol A B u f w₁ x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable
      (fun s ↦ matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s) volume a b :=
  (hx.intervalIntegrable ha).symm.trans (hx.intervalIntegrable hb)

/-- Restarted integral identity `x t = x a + ∫ s in a..t, ...` for `0 ≤ a`, `0 ≤ t`. -/
theorem IsCtSol.integral_eq_sub {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsCtSol A B u f w₁ x)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : x t = x a + ∫ s in a..t,
      (matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s) := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hx.intervalIntegrable ha) (hx.intervalIntegrable_on ha ht)
  rw [hx.integral_eq ha, add_assoc, hadd, ← hx.integral_eq ht]

/-- Construct an `IsCtSol` witness from continuity, integrability, and `HasDerivAt` for `t > 0`. -/
theorem IsCtSol.of_hasDerivAt {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ContinuousOn x (Set.Ici 0))
    (hint : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable
      (fun s ↦ matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s) volume 0 t)
    (hderiv : ∀ t : ℝ, 0 < t → HasDerivAt x
      (matMulVec A (x t) + matMulVec B (u t) + f t (x t) + w₁ t) t) :
    IsCtSol A B u f w₁ x := by
  refine ⟨hx, hint, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | _
  · simp
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hx.mono Set.Icc_subset_Ici_self)
      (fun s hs ↦ hderiv s hs.1) (hint t ht), add_sub_cancel]

/-- Variation-of-constants formula for an `IsCtSol` solution on `[a, b]` with `0 ≤ a ≤ b`. -/
theorem IsCtSol.eq_variationOfConstants {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsCtSol A B u f w₁ x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hφ : IntervalIntegrable (fun s ↦ matMulVec B (u s) + f s (x s) + w₁ s) volume a b) :
    ∀ t ∈ Set.Icc a b,
      x t = matMulVec (NormedSpace.exp ((t - a) • A)) (x a) +
        ∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A))
          (matMulVec B (u s) + f s (x s) + w₁ s) := by
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ matMulVec B (u s) + f s (x s) + w₁ s
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hsplit_eq : (fun s ↦ matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s) =
      fun s ↦ matMulVec A (x s) + φ s := by funext s; simp only [φ]; abel
  have hx_cont : ContinuousOn (fun s ↦ (x s).ofLp) (Set.Icc a b) :=
    e.continuous.comp_continuousOn (hx.continuousOn.mono fun s hs ↦ ha.trans hs.1)
  have hφ_int : IntervalIntegrable (fun s ↦ (φ s).ofLp) volume a b :=
    ⟨e.toContinuousLinearMap.integrable_comp hφ.1, e.toContinuousLinearMap.integrable_comp hφ.2⟩
  have hint_lp : ∀ t ∈ Set.Icc a b,
      (x t).ofLp = (x a).ofLp + ∫ s in a..t, (A *ᵥ (x s).ofLp + (φ s).ofLp) := by
    intro t ht
    have hxt := hx.integral_eq_sub ha (ha.trans ht.1)
    have hint_t := hx.intervalIntegrable_on ha (ha.trans ht.1)
    rw [hsplit_eq] at hxt hint_t
    rw [show (x t).ofLp = (x a).ofLp + e (∫ s in a..t, (matMulVec A (x s) + φ s)) from
      congr_arg e hxt]
    congr 1
    refine (e.toContinuousLinearMap.intervalIntegral_comp_comm hint_t).symm.trans
      (intervalIntegral.integral_congr fun s _ ↦ ?_)
    change e (matMulVec A (x s) + φ s) = A *ᵥ (x s).ofLp + (φ s).ofLp
    rw [map_add]; exact congrArg (· + (φ s).ofLp) (ofLp_matMulVec A (x s))
  have hvoc := Matrix.eq_linearVariationOfConstants_of_integralEq hab hx_cont hφ_int hint_lp
  intro t ht
  have hvoc_t := hvoc t ht; rw [Matrix.linearVariationOfConstants_def] at hvoc_t
  have hφ_t : IntervalIntegrable φ volume a t :=
    hφ.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
  have hexp_int : IntervalIntegrable
      (fun s ↦ matMulVec (NormedSpace.exp ((t - s) • A)) (φ s)) volume a t :=
    intervalIntegrable_continuousOn_matMulVec
      (((continuous_exp_smul A).comp (continuous_const.sub continuous_id)).continuousOn) hφ_t
  have he_int : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (φ s).ofLp) volume a t := by
    rw [show (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (φ s).ofLp) =
        fun s ↦ e (matMulVec (NormedSpace.exp ((t - s) • A)) (φ s)) from
      funext fun s ↦ (ofLp_matMulVec _ _).symm]
    exact ⟨e.toContinuousLinearMap.integrable_comp hexp_int.1,
      e.toContinuousLinearMap.integrable_comp hexp_int.2⟩
  have hres : e.symm (x t).ofLp = e.symm (NormedSpace.exp ((t - a) • A) *ᵥ (x a).ofLp) +
      ∫ s in a..t, e.symm (NormedSpace.exp ((t - s) • A) *ᵥ (φ s).ofLp) := by
    have h0 : e.symm (x t).ofLp = e.symm (NormedSpace.exp ((t - a) • A) *ᵥ (x a).ofLp) +
        e.symm (∫ s in a..t, NormedSpace.exp ((t - s) • A) *ᵥ (φ s).ofLp) := by
      simpa only [map_add] using congr_arg e.symm hvoc_t
    exact h0.trans
      (congrArg _ (e.symm.toContinuousLinearMap.intervalIntegral_comp_comm he_int).symm)
  refine hres.trans ?_; rw [← matMulVec_def]; congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ (matMulVec_def _ _).symm

/-- Automatic interval integrability of `s ↦ f s (x s) + w₁ s` on `a..b` from `IsCtSol` and
interval integrability of `s ↦ matMulVec B (u s)`. -/
theorem IsCtSol.intervalIntegrable_forcing_of_control {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsCtSol A B u f w₁ x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : IntervalIntegrable (fun s ↦ matMulVec B (u s)) volume a b) :
    IntervalIntegrable (fun s ↦ f s (x s) + w₁ s) volume a b := by
  have hAx : IntervalIntegrable (fun s ↦ matMulVec A (x s)) volume a b :=
    ContinuousOn.intervalIntegrable <| by
      rw [Set.uIcc_of_le hab]
      exact (continuous_matMulVec A).comp_continuousOn
        (hx.continuousOn.mono fun s hs ↦ ha.trans hs.1)
  have hsub := ((hx.intervalIntegrable_on ha (ha.trans hab)).sub hAx).sub hu
  rwa [show (fun s ↦ (matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s) -
    matMulVec A (x s) - matMulVec B (u s)) = fun s ↦ f s (x s) + w₁ s from
      funext fun s ↦ by abel] at hsub

/-- Separated variation-of-constants formula assuming only `IntervalIntegrable` control input. -/
theorem IsCtSol.eq_variationOfConstants_forced {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsCtSol A B u f w₁ x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : IntervalIntegrable (fun s ↦ matMulVec B (u s)) volume a b) :
    ∀ t ∈ Set.Icc a b,
      x t = matMulVec (NormedSpace.exp ((t - a) • A)) (x a) +
        (∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A)) (matMulVec B (u s))) +
        ∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A)) (f s (x s) + w₁ s) := by
  have hfw := hx.intervalIntegrable_forcing_of_control ha hab hu
  have hφ : IntervalIntegrable (fun s ↦ matMulVec B (u s) + f s (x s) + w₁ s) volume a b := by
    rw [← show (fun s ↦ matMulVec B (u s) + (f s (x s) + w₁ s)) =
      fun s ↦ matMulVec B (u s) + f s (x s) + w₁ s from funext fun s ↦ by abel]
    exact hu.add hfw
  have hvoc := hx.eq_variationOfConstants ha hab hφ
  intro t ht
  have hsub : Set.uIcc a t ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab])
  have hM : ContinuousOn (fun s ↦ NormedSpace.exp ((t - s) • A)) (Set.uIcc a t) :=
    ((continuous_exp_smul A).comp (continuous_const.sub continuous_id)).continuousOn
  have h1 := intervalIntegrable_continuousOn_matMulVec hM (hu.mono_set hsub)
  have h2 := intervalIntegrable_continuousOn_matMulVec hM (hfw.mono_set hsub)
  have hsplit : (∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A))
        (matMulVec B (u s) + f s (x s) + w₁ s)) =
      (∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A)) (matMulVec B (u s))) +
        ∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A)) (f s (x s) + w₁ s) := by
    rw [← intervalIntegral.integral_add h1 h2]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [← matMulVec_add, add_assoc]
  rw [hvoc t ht, hsplit, add_assoc]

end SolutionAndVariationOfConstants

section PerturbedBlocksAndConstants

/-- Local transition block $\Delta_{\mathrm{blk}}(r)$. -/
noncomputable def ctDeltaBlock {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ r : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (∫ s in (2 * h)..r, S s •
      (NormedSpace.exp ((-s) • A) * B₀ * B₀ᵀ * NormedSpace.exp ((-s) • Aᵀ))) *
    (ctGramian A B₀ S h)⁻¹ * NormedSpace.exp ((-τ₀) • A)

/-- Defining equation for `ctDeltaBlock`. -/
theorem ctDeltaBlock_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h τ₀ r : ℝ) : ctDeltaBlock A B₀ S h τ₀ r =
      1 - (∫ s in (2 * h)..r, S s •
          (NormedSpace.exp ((-s) • A) * B₀ * B₀ᵀ * NormedSpace.exp ((-s) • Aᵀ))) *
        (ctGramian A B₀ S h)⁻¹ * NormedSpace.exp ((-τ₀) • A) := by rfl

/-- Shifted transition block $\Delta(t) = \Delta_{\mathrm{blk}}(t - 3lh)$. -/
noncomputable def ctDelta {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) (l : ℕ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := ctDeltaBlock A B₀ S h τ₀ (t - 3 * (l : ℝ) * h)

/-- Defining equation for `ctDelta`. -/
theorem ctDelta_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h τ₀ : ℝ) (l : ℕ) (t : ℝ) :
    ctDelta A B₀ S h τ₀ l t = ctDeltaBlock A B₀ S h τ₀ (t - 3 * (l : ℝ) * h) := by rfl

/-- Continuity of `ctDeltaBlock A B₀ S h τ₀` on `[2h, 3h]` for an admissible weight `S`. -/
theorem continuousOn_ctDeltaBlock {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (hS : IsAdmissibleWeight h S)
    (τ₀ : ℝ) : ContinuousOn (ctDeltaBlock A B₀ S h τ₀) (Set.Icc (2 * h) (3 * h)) := by
  have h3 : Continuous fun s : ℝ ↦
      NormedSpace.exp ((-s) • A) * B₀ * B₀ᵀ * NormedSpace.exp ((-s) • Aᵀ) :=
    continuous_matrix_mul (continuous_matrix_mul (continuous_matrix_mul
      ((continuous_exp_smul A).comp continuous_neg) (continuous_const (y := B₀)))
      (continuous_const (y := B₀ᵀ))) ((continuous_exp_smul Aᵀ).comp continuous_neg)
  have hint : IntervalIntegrable
      (fun s ↦ S s • (NormedSpace.exp ((-s) • A) * B₀ * B₀ᵀ * NormedSpace.exp ((-s) • Aᵀ)))
      volume (2 * h) (3 * h) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith [hS.pos_h])]
    exact hS.continuousOn_act.smul h3.continuousOn
  have hprim : ContinuousOn (fun r ↦ ∫ s in (2 * h)..r, S s •
        (NormedSpace.exp ((-s) • A) * B₀ * B₀ᵀ * NormedSpace.exp ((-s) • Aᵀ)))
      (Set.Icc (2 * h) (3 * h)) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' hint
      (Set.left_mem_uIcc : 2 * h ∈ Set.uIcc (2 * h) (3 * h))
    rwa [Set.uIcc_of_le (by linarith [hS.pos_h])] at hp
  rw [show ctDeltaBlock A B₀ S h τ₀ = fun r ↦ 1 -
      (∫ s in (2 * h)..r, S s •
        (NormedSpace.exp ((-s) • A) * B₀ * B₀ᵀ * NormedSpace.exp ((-s) • Aᵀ))) *
      (ctGramian A B₀ S h)⁻¹ * NormedSpace.exp ((-τ₀) • A) from
    funext (ctDeltaBlock_def A B₀ S h τ₀)]
  exact continuousOn_const.sub (continuousOn_matrix_mul
    (continuousOn_matrix_mul hprim continuousOn_const) continuousOn_const)

/-- At `r = 2 * h`, `ctDeltaBlock` equals `1`. -/
@[simp] theorem ctDeltaBlock_two_mul {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) :
    ctDeltaBlock A B₀ S h τ₀ (2 * h) = 1 := by simp [ctDeltaBlock_def]

/-- At `r = 3 * h`, under controllability and `IsAdmissibleWeight`,
`ctDeltaBlock = 1 - exp((-τ₀) • A)`. -/
theorem ctDeltaBlock_three_mul {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h : ℝ} (τ₀ : ℝ)
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S) :
    ctDeltaBlock A B₀ S h τ₀ (3 * h) = 1 - NormedSpace.exp ((-τ₀) • A) := by
  rw [ctDeltaBlock_def, ← Matrix.weightedControllabilityGramian_def, ← ctGramian_def,
    ctGramian_mul_inv hctrl hS, Matrix.one_mul]

/-- Local perturbation block $\Theta_{\mathrm{blk}}(r)$ matching Section 2.2,
Remark 3, Remark 5, and Appendix A1. -/
noncomputable def ctThetaBlock {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ r : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -(∫ s in (2 * h)..r,
    NormedSpace.exp ((r - s) • A) * dB * (S s • ctGainBlock A B₀ S h s) *
      NormedSpace.exp ((s - h - τ₀) • A))

/-- Defining equation for `ctThetaBlock`. -/
theorem ctThetaBlock_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ r : ℝ) :
    ctThetaBlock A B₀ dB S h τ₀ r =
      -(∫ s in (2 * h)..r,
        NormedSpace.exp ((r - s) • A) * dB * (S s • ctGainBlock A B₀ S h s) *
          NormedSpace.exp ((s - h - τ₀) • A)) := by rfl

/-- Shifted perturbation block $\Theta(t) = \Theta_{\mathrm{blk}}(t - 3lh)$. -/
noncomputable def ctTheta {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) (l : ℕ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := ctThetaBlock A B₀ dB S h τ₀ (t - 3 * (l : ℝ) * h)

/-- Defining equation for `ctTheta`. -/
theorem ctTheta_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) (l : ℕ) (t : ℝ) :
    ctTheta A B₀ dB S h τ₀ l t = ctThetaBlock A B₀ dB S h τ₀ (t - 3 * (l : ℝ) * h) := by rfl

private theorem continuousOn_ctThetaIntegrand {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (hS : IsAdmissibleWeight h S)
    (τ₀ : ℝ) :
    ContinuousOn (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) * dB *
      (S s • ctGainBlock A B₀ S h s) * NormedSpace.exp ((s - h - τ₀) • A)) (Set.Ici 0) := by
  have h1 : ContinuousOn (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) * dB) (Set.Ici 0) :=
    continuousOn_matrix_mul ((continuous_exp_smul A).comp continuous_neg).continuousOn
      continuousOn_const
  have h2 := continuousOn_matrix_mul h1
    (hS.continuousOn.smul (continuous_ctGainBlock A B₀ S h).continuousOn)
  exact continuousOn_matrix_mul h2
    ((continuous_exp_smul A).comp
      ((continuous_id.sub continuous_const).sub continuous_const)).continuousOn

private theorem ctThetaBlock_eq_mul_integral {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h r : ℝ} (hS : IsAdmissibleWeight h S)
    (τ₀ : ℝ) (hr : 0 ≤ r) :
    ctThetaBlock A B₀ dB S h τ₀ r =
      -(NormedSpace.exp (r • A) * ∫ s in (2 * h)..r,
          NormedSpace.exp ((-s) • A) * dB * (S s • ctGainBlock A B₀ S h s) *
            NormedSpace.exp ((s - h - τ₀) • A)) := by
  let L := (LinearMap.mulLeft ℝ (NormedSpace.exp (r • A))).toContinuousLinearMap
  have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) * dB *
      (S s • ctGainBlock A B₀ S h s) * NormedSpace.exp ((s - h - τ₀) • A)) volume (2 * h) r :=
    ContinuousOn.intervalIntegrable <| (continuousOn_ctThetaIntegrand A B₀ dB hS τ₀).mono
      fun s hs ↦ show (0 : ℝ) ≤ s by
        rcases Set.mem_uIcc.mp hs with hle | hle <;> linarith [hS.pos_h, hle.1, hr]
  rw [ctThetaBlock_def]
  congr 1; change _ = L _; rw [← L.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change NormedSpace.exp ((r - s) • A) * dB * (S s • ctGainBlock A B₀ S h s) *
      NormedSpace.exp ((s - h - τ₀) • A) = NormedSpace.exp (r • A) *
    (NormedSpace.exp ((-s) • A) * dB * (S s • ctGainBlock A B₀ S h s) *
      NormedSpace.exp ((s - h - τ₀) • A))
  rw [show r - s = r + -s by ring, exp_smul_add,
    Matrix.mul_assoc (NormedSpace.exp (r • A)) (NormedSpace.exp ((-s) • A)),
    Matrix.mul_assoc (NormedSpace.exp (r • A)), Matrix.mul_assoc (NormedSpace.exp (r • A))]

/-- Continuity of `ctThetaBlock A B₀ dB S h τ₀` on `[2h, 3h]` for an admissible weight `S`. -/
theorem continuousOn_ctThetaBlock {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (hS : IsAdmissibleWeight h S)
    (τ₀ : ℝ) : ContinuousOn (ctThetaBlock A B₀ dB S h τ₀) (Set.Icc (2 * h) (3 * h)) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) * dB *
      (S s • ctGainBlock A B₀ S h s) * NormedSpace.exp ((s - h - τ₀) • A))
      volume (2 * h) (3 * h) := ContinuousOn.intervalIntegrable <| by
    rw [Set.uIcc_of_le (by linarith [hS.pos_h])]
    exact (continuousOn_ctThetaIntegrand A B₀ dB hS τ₀).mono
      fun _ (hs : _ ∈ Set.Icc _ _) ↦ (by linarith [hS.pos_h] : (0 : ℝ) ≤ 2 * h).trans hs.1
  have hprim : ContinuousOn (fun r ↦ ∫ s in (2 * h)..r, NormedSpace.exp ((-s) • A) * dB *
      (S s • ctGainBlock A B₀ S h s) * NormedSpace.exp ((s - h - τ₀) • A))
      (Set.Icc (2 * h) (3 * h)) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' hint
      (Set.left_mem_uIcc : 2 * h ∈ Set.uIcc (2 * h) (3 * h))
    rwa [Set.uIcc_of_le (by linarith [hS.pos_h])] at hp
  have hneg : ContinuousOn (fun r ↦ -(NormedSpace.exp (r • A) *
      ∫ s in (2 * h)..r, NormedSpace.exp ((-s) • A) * dB * (S s • ctGainBlock A B₀ S h s) *
        NormedSpace.exp ((s - h - τ₀) • A))) (Set.Icc (2 * h) (3 * h)) :=
    (continuousOn_matrix_mul (continuous_exp_smul A).continuousOn hprim).neg
  exact hneg.congr fun r (hr : r ∈ Set.Icc _ _) ↦ ctThetaBlock_eq_mul_integral A B₀ dB hS τ₀
    ((by linarith [hS.pos_h] : (0 : ℝ) ≤ 2 * h).trans hr.1)

/-- At `r = 2 * h`, `ctThetaBlock` vanishes. -/
@[simp] theorem ctThetaBlock_two_mul {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) :
    ctThetaBlock A B₀ dB S h τ₀ (2 * h) = 0 := by simp [ctThetaBlock_def]

/-- When `dB = 0`, `ctThetaBlock` vanishes identically. -/
@[simp] theorem ctThetaBlock_zero_dB {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ r : ℝ) :
    ctThetaBlock A B₀ 0 S h τ₀ r = 0 := by simp [ctThetaBlock_def]

/-- Explicit identity for `ctThetaBlock` at `r = 3 * h` (`\label{F_def}`, Remark 3). -/
theorem ctThetaBlock_three_mul {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (τ₀ : ℝ)
    (hS : IsAdmissibleWeight h S) :
    ctThetaBlock A B₀ dB S h τ₀ (3 * h) =
      -NormedSpace.exp ((3 * h) • A) *
        (∫ s in (2 * h)..(3 * h), S s •
          (NormedSpace.exp ((-s) • A) * dB * B₀ᵀ * NormedSpace.exp ((-s) • Aᵀ))) *
        (ctGramian A B₀ S h)⁻¹ * NormedSpace.exp ((-τ₀) • A) := by
  rw [ctThetaBlock_eq_mul_integral A B₀ dB hS τ₀ (by linarith [hS.pos_h])]
  let R : Matrix (Fin n) (Fin n) ℝ := (ctGramian A B₀ S h)⁻¹ * NormedSpace.exp ((-τ₀) • A)
  let q : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    S s • (NormedSpace.exp ((-s) • A) * dB * B₀ᵀ * NormedSpace.exp ((-s) • Aᵀ))
  have h3 : Continuous fun s : ℝ ↦
      NormedSpace.exp ((-s) • A) * dB * B₀ᵀ * NormedSpace.exp ((-s) • Aᵀ) :=
    continuous_matrix_mul (continuous_matrix_mul (continuous_matrix_mul
      ((continuous_exp_smul A).comp continuous_neg) (continuous_const (y := dB)))
      (continuous_const (y := B₀ᵀ))) ((continuous_exp_smul Aᵀ).comp continuous_neg)
  have hq_int : IntervalIntegrable q volume (2 * h) (3 * h) := ContinuousOn.intervalIntegrable <|
    by rw [Set.uIcc_of_le (by linarith [hS.pos_h])]; exact hS.continuousOn_act.smul h3.continuousOn
  let L := (LinearMap.mulRight ℝ R).toContinuousLinearMap
  have hint_eq : (∫ s in (2 * h)..(3 * h), NormedSpace.exp ((-s) • A) * dB *
        (S s • ctGainBlock A B₀ S h s) * NormedSpace.exp ((s - h - τ₀) • A)) =
      (∫ s in (2 * h)..(3 * h), q s) * R := by
    change _ = L (∫ s in (2 * h)..(3 * h), q s)
    rw [← L.intervalIntegral_comp_comm hq_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change NormedSpace.exp ((-s) • A) * dB * (S s • ctGainBlock A B₀ S h s) *
        NormedSpace.exp ((s - h - τ₀) • A) = q s * R
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (NormedSpace.exp ((-s) • A) * dB),
      ctGainBlock_mul_exp]
    dsimp only [q, R]; rw [Matrix.smul_mul]; simp only [Matrix.mul_assoc]
  dsimp only [q] at hint_eq
  rw [hint_eq]; simp only [R, ← Matrix.mul_assoc, neg_mul]

/-- Closed-loop period transition matrix $F = e^{3hA}(I_n - e^{-\tau_0 A}) + \Theta(3(l+1)h)$. -/
noncomputable def ctF {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp ((3 * h) • A) * (1 - NormedSpace.exp ((-τ₀) • A)) +
    ctThetaBlock A B₀ dB S h τ₀ (3 * h)

/-- Defining equation for `ctF`. -/
theorem ctF_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ dB : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h τ₀ : ℝ) : ctF A B₀ dB S h τ₀ =
      NormedSpace.exp ((3 * h) • A) * (1 - NormedSpace.exp ((-τ₀) • A)) +
        ctThetaBlock A B₀ dB S h τ₀ (3 * h) := by rfl

/-- When `dB = 0`, `ctF` reduces to $e^{3hA}(I_n - e^{-\tau_0 A})$. -/
@[simp] theorem ctF_zero_dB {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h τ₀ : ℝ) :
    ctF A B₀ 0 S h τ₀ = NormedSpace.exp ((3 * h) • A) * (1 - NormedSpace.exp ((-τ₀) • A)) := by
  rw [ctF_def, ctThetaBlock_zero_dB, add_zero]

/-- Nilpotent vanishing of `(ctF A B₀ 0 S h τ₀) ^ l` for `A ^ q = 0` and `q ≤ l`. -/
theorem ctF_pow_eq_zero_of_zero_dB {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) {l : ℕ}
    (hA : A ^ q = 0) (hl : q ≤ l) : ctF A B₀ 0 S h τ₀ ^ l = 0 := by
  rw [ctF_zero_dB, ← Nat.sub_add_cancel hl, pow_add,
    Matrix.exp_smul_mul_one_sub_exp_smul_pow_eq_zero_of_pow_eq_zero hA (3 * h) (-τ₀), mul_zero]

/-- Period-supremum constant $\eta$ over $r \in [2h, 3h]$ (`paper.tex:415-421`). -/
noncomputable def ctEta {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) : ℝ :=
  sSup ((fun r ↦ Real.exp (3 * ‖A‖ * h) +
      Real.exp (3 * ‖A‖ * h) * ‖ctDeltaBlock A B₀ S h τ₀ r‖ +
      ‖ctThetaBlock A B₀ dB S h τ₀ r‖) '' Set.Icc (2 * h) (3 * h))

/-- Defining equation for `ctEta`. -/
theorem ctEta_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ dB : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h τ₀ : ℝ) : ctEta A B₀ dB S h τ₀ =
      sSup ((fun r ↦ Real.exp (3 * ‖A‖ * h) +
        Real.exp (3 * ‖A‖ * h) * ‖ctDeltaBlock A B₀ S h τ₀ r‖ +
        ‖ctThetaBlock A B₀ dB S h τ₀ r‖) '' Set.Icc (2 * h) (3 * h)) := by rfl

/-- Boundedness above of the image defining `ctEta` for an admissible weight `S`. -/
theorem ctEta_bddAbove {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (τ₀ : ℝ)
    (hS : IsAdmissibleWeight h S) :
    BddAbove ((fun r ↦ Real.exp (3 * ‖A‖ * h) +
        Real.exp (3 * ‖A‖ * h) * ‖ctDeltaBlock A B₀ S h τ₀ r‖ +
        ‖ctThetaBlock A B₀ dB S h τ₀ r‖) '' Set.Icc (2 * h) (3 * h)) :=
  isCompact_Icc.bddAbove_image
    ((continuousOn_const.add (continuousOn_const.mul
      (continuousOn_ctDeltaBlock A B₀ hS τ₀).norm)).add
      (continuousOn_ctThetaBlock A B₀ dB hS τ₀).norm)

/-- Pointwise bound by `ctEta` for every $r \in [2h, 3h]$. -/
theorem norm_delta_theta_le_ctEta {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (τ₀ : ℝ)
    (hS : IsAdmissibleWeight h S) {r : ℝ} (hr : r ∈ Set.Icc (2 * h) (3 * h)) :
    Real.exp (3 * ‖A‖ * h) + Real.exp (3 * ‖A‖ * h) * ‖ctDeltaBlock A B₀ S h τ₀ r‖ +
      ‖ctThetaBlock A B₀ dB S h τ₀ r‖ ≤ ctEta A B₀ dB S h τ₀ :=
  le_csSup (ctEta_bddAbove A B₀ dB τ₀ hS) ⟨r, hr, rfl⟩

/-- Nonnegativity of `ctEta`. -/
@[simp] theorem ctEta_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) : 0 ≤ ctEta A B₀ dB S h τ₀ :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity)

/-- Lower bound `Real.exp (3 * ‖A‖ * h) ≤ ctEta` for an admissible weight `S`. -/
theorem exp_three_mul_le_ctEta {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (τ₀ : ℝ)
    (hS : IsAdmissibleWeight h S) : Real.exp (3 * ‖A‖ * h) ≤ ctEta A B₀ dB S h τ₀ := by
  have h0 := norm_delta_theta_le_ctEta A B₀ dB τ₀ hS ⟨le_rfl, by linarith [hS.pos_h]⟩
  have h1 : 0 ≤ Real.exp (3 * ‖A‖ * h) * ‖ctDeltaBlock A B₀ S h τ₀ (2 * h)‖ +
      ‖ctThetaBlock A B₀ dB S h τ₀ (2 * h)‖ := by positivity
  linarith

/-- Lower bound `1 ≤ ctEta` for an admissible weight `S`. -/
theorem one_le_ctEta {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ dB : Matrix (Fin n) (Fin m) ℝ)
    {S : ℝ → ℝ} {h : ℝ} (τ₀ : ℝ) (hS : IsAdmissibleWeight h S) :
    1 ≤ ctEta A B₀ dB S h τ₀ :=
  (Real.one_le_exp (by have := hS.pos_h.le; positivity)).trans
    (exp_three_mul_le_ctEta A B₀ dB τ₀ hS)

/-- Forcing gain constant $\alpha_1$ (with perturbed input matrix $B$). -/
noncomputable def ctAlpha1 {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) : ℝ :=
  (∫ s in (2 * h)..(3 * h),
    ‖NormedSpace.exp ((-s) • A) * B * (S s • ctGainBlock A B₀ S h s)‖ *
      (∫ r in (0 : ℝ)..(s - h - τ₀), ‖NormedSpace.exp ((s - h - τ₀ - r) • A)‖)) +
    ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)

/-- Defining equation for `ctAlpha1`. -/
theorem ctAlpha1_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ B : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h τ₀ : ℝ) : ctAlpha1 A B₀ B S h τ₀ =
      (∫ s in (2 * h)..(3 * h),
        ‖NormedSpace.exp ((-s) • A) * B * (S s • ctGainBlock A B₀ S h s)‖ *
          (∫ r in (0 : ℝ)..(s - h - τ₀), ‖NormedSpace.exp ((s - h - τ₀ - r) • A)‖)) +
        ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s) := by rfl

/-- Measurement-noise gain constant $\alpha_2$ (with $e^{-(s-h)A}$ inside `ctGainBlock`). -/
noncomputable def ctAlpha2 {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∫ s in (2 * h)..(3 * h), ‖NormedSpace.exp ((-s) • A) * B * (S s • ctGainBlock A B₀ S h s)‖

/-- Defining equation for `ctAlpha2`. -/
theorem ctAlpha2_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ B : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h : ℝ) : ctAlpha2 A B₀ B S h =
      ∫ s in (2 * h)..(3 * h), ‖NormedSpace.exp ((-s) • A) * B * (S s • ctGainBlock A B₀ S h s)‖ :=
  by rfl

private lemma integral_exp_norm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {h : ℝ}
    (hh : 0 ≤ h) : 0 ≤ ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s) :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le

/-- Nonnegativity of `ctAlpha1` when `0 ≤ h` and `τ₀ ≤ h`. -/
theorem ctAlpha1_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ B : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) {h τ₀ : ℝ} (hh : 0 ≤ h) (hτ : τ₀ ≤ h) : 0 ≤ ctAlpha1 A B₀ B S h τ₀ :=
  add_nonneg (intervalIntegral.integral_nonneg (by linarith) fun s hs ↦ mul_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg (by linarith [hs.1]) fun _ _ ↦ norm_nonneg _))
    (integral_exp_norm_nonneg A hh)

/-- Nonnegativity of `ctAlpha2` when `0 ≤ h`. -/
theorem ctAlpha2_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ B : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ ctAlpha2 A B₀ B S h :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _

/-- Contraction term $\rho_0(l) = \eta \|F^l\|$. -/
noncomputable def ctRho0 {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) (l : ℕ) : ℝ :=
  ctEta A B₀ dB S h τ₀ * ‖ctF A B₀ dB S h τ₀ ^ l‖

/-- Defining equation for `ctRho0`. -/
theorem ctRho0_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ dB : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h τ₀ : ℝ) (l : ℕ) :
    ctRho0 A B₀ dB S h τ₀ l = ctEta A B₀ dB S h τ₀ * ‖ctF A B₀ dB S h τ₀ ^ l‖ := by rfl

/-- Nonnegativity of `ctRho0`. -/
@[simp] theorem ctRho0_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) (l : ℕ) :
    0 ≤ ctRho0 A B₀ dB S h τ₀ l := mul_nonneg (ctEta_nonneg A B₀ dB S h τ₀) (norm_nonneg _)

/-- Lipschitz contraction coefficient $\rho_1$. -/
noncomputable def ctRho1 {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) : ℝ :=
  ctAlpha1 A B₀ (B₀ + dB) S h τ₀ * ctEta A B₀ dB S h τ₀ *
      sSup (Set.range fun l : ℕ ↦
        ∑ i ∈ Finset.range l, ‖ctF A B₀ dB S h τ₀ ^ i‖ * Real.exp (3 * ‖A‖ * h)) +
    Real.exp (3 * ‖A‖ * h) * (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) +
    Real.exp (3 * ‖A‖ * h) * ctAlpha1 A B₀ (B₀ + dB) S h τ₀

/-- Defining equation for `ctRho1`. -/
theorem ctRho1_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ dB : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h τ₀ : ℝ) : ctRho1 A B₀ dB S h τ₀ =
      ctAlpha1 A B₀ (B₀ + dB) S h τ₀ * ctEta A B₀ dB S h τ₀ *
          sSup (Set.range fun l : ℕ ↦
            ∑ i ∈ Finset.range l, ‖ctF A B₀ dB S h τ₀ ^ i‖ * Real.exp (3 * ‖A‖ * h)) +
        Real.exp (3 * ‖A‖ * h) * (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) +
        Real.exp (3 * ‖A‖ * h) * ctAlpha1 A B₀ (B₀ + dB) S h τ₀ := by rfl

/-- Nonnegativity of `ctRho1` when `0 ≤ h` and `τ₀ ≤ h`. -/
theorem ctRho1_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ dB : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) {h τ₀ : ℝ} (hh : 0 ≤ h) (hτ : τ₀ ≤ h) : 0 ≤ ctRho1 A B₀ dB S h τ₀ := by
  have ha1 := ctAlpha1_nonneg A B₀ (B₀ + dB) S hh hτ
  have heta := ctEta_nonneg A B₀ dB S h τ₀
  have hint := integral_exp_norm_nonneg A hh
  have hsup : 0 ≤ sSup (Set.range fun l : ℕ ↦
      ∑ i ∈ Finset.range l, ‖ctF A B₀ dB S h τ₀ ^ i‖ * Real.exp (3 * ‖A‖ * h)) :=
    Real.sSup_nonneg <| by rintro _ ⟨l, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [ctRho1_def]; positivity

/-- Contraction rate $\rho(l) = \rho_0(l) + \rho_1 f_0$. -/
noncomputable def ctRho {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) (l : ℕ) (f₀ : ℝ) : ℝ :=
  ctRho0 A B₀ dB S h τ₀ l + ctRho1 A B₀ dB S h τ₀ * f₀

/-- Defining equation for `ctRho`. -/
theorem ctRho_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ dB : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h τ₀ : ℝ) (l : ℕ) (f₀ : ℝ) :
    ctRho A B₀ dB S h τ₀ l f₀ = ctRho0 A B₀ dB S h τ₀ l + ctRho1 A B₀ dB S h τ₀ * f₀ := by rfl

/-- Nonnegativity of `ctRho` when `0 ≤ h`, `τ₀ ≤ h`, and `0 ≤ f₀`. -/
theorem ctRho_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ dB : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) {h τ₀ f₀ : ℝ} (l : ℕ) (hh : 0 ≤ h) (hτ : τ₀ ≤ h) (hf₀ : 0 ≤ f₀) :
    0 ≤ ctRho A B₀ dB S h τ₀ l f₀ :=
  add_nonneg (ctRho0_nonneg A B₀ dB S h τ₀ l) (mul_nonneg (ctRho1_nonneg A B₀ dB S hh hτ) hf₀)

/-- Disturbance gain constant $\delta$. -/
noncomputable def ctDeltaGain {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) : ℝ :=
  ctEta A B₀ dB S h τ₀ *
      sSup (Set.range fun l : ℕ ↦ ∑ i ∈ Finset.range l, ‖ctF A B₀ dB S h τ₀ ^ i‖) *
      Real.exp (3 * ‖A‖ * h) *
      (ctAlpha1 A B₀ (B₀ + dB) S h τ₀ + ctAlpha2 A B₀ (B₀ + dB) S h) +
    Real.exp (3 * ‖A‖ * h) * (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) +
    Real.exp (3 * ‖A‖ * h) * (ctAlpha1 A B₀ (B₀ + dB) S h τ₀ + ctAlpha2 A B₀ (B₀ + dB) S h)

/-- Defining equation for `ctDeltaGain`. -/
theorem ctDeltaGain_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) : ctDeltaGain A B₀ dB S h τ₀ =
      ctEta A B₀ dB S h τ₀ *
          sSup (Set.range fun l : ℕ ↦ ∑ i ∈ Finset.range l, ‖ctF A B₀ dB S h τ₀ ^ i‖) *
          Real.exp (3 * ‖A‖ * h) *
          (ctAlpha1 A B₀ (B₀ + dB) S h τ₀ + ctAlpha2 A B₀ (B₀ + dB) S h) +
        Real.exp (3 * ‖A‖ * h) * (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) +
        Real.exp (3 * ‖A‖ * h) *
          (ctAlpha1 A B₀ (B₀ + dB) S h τ₀ + ctAlpha2 A B₀ (B₀ + dB) S h) := by rfl

/-- Nonnegativity of `ctDeltaGain` when `0 ≤ h` and `τ₀ ≤ h`. -/
theorem ctDeltaGain_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h τ₀ : ℝ} (hh : 0 ≤ h) (hτ : τ₀ ≤ h) :
    0 ≤ ctDeltaGain A B₀ dB S h τ₀ := by
  have ha1 := ctAlpha1_nonneg A B₀ (B₀ + dB) S hh hτ
  have ha2 := ctAlpha2_nonneg A B₀ (B₀ + dB) S hh
  have heta := ctEta_nonneg A B₀ dB S h τ₀
  have hint := integral_exp_norm_nonneg A hh
  have hsup : 0 ≤ sSup (Set.range fun l : ℕ ↦ ∑ i ∈ Finset.range l, ‖ctF A B₀ dB S h τ₀ ^ i‖) :=
    Real.sSup_nonneg <| by rintro _ ⟨l, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [ctDeltaGain_def]; positivity

/-- Strict positivity of `ctDeltaGain` when `0 < h` and `τ₀ ≤ h`. -/
theorem ctDeltaGain_pos {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h τ₀ : ℝ} (hh : 0 < h) (hτ : τ₀ ≤ h) :
    0 < ctDeltaGain A B₀ dB S h τ₀ := by
  have ha1 := ctAlpha1_nonneg A B₀ (B₀ + dB) S hh.le hτ
  have ha2 := ctAlpha2_nonneg A B₀ (B₀ + dB) S hh.le
  have heta := ctEta_nonneg A B₀ dB S h τ₀
  have hsup : 0 ≤ sSup (Set.range fun l : ℕ ↦ ∑ i ∈ Finset.range l, ‖ctF A B₀ dB S h τ₀ ^ i‖) :=
    Real.sSup_nonneg <| by rintro _ ⟨l, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hint : 0 < ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s) :=
    intervalIntegral.integral_pos (by linarith)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, by linarith⟩, Real.exp_pos _⟩
  have hmid : 0 < Real.exp (3 * ‖A‖ * h) * (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) :=
    mul_pos (Real.exp_pos _) hint
  rw [ctDeltaGain_def]; positivity

/-- Under zero perturbations (`dB = 0`, `f₀ = 0`), nilpotency `A ^ q = 0`, and `q ≤ l`,
`ctRho` vanishes identically. -/
theorem ctRho_eq_zero_of_zero_pert {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ f₀ : ℝ} {l : ℕ}
    (hdB : dB = 0) (hf₀ : f₀ = 0) (hA : A ^ q = 0) (hl : q ≤ l) :
    ctRho A B₀ dB S h τ₀ l f₀ = 0 := by
  subst hdB; subst hf₀
  rw [ctRho_def, ctRho0_def, ctF_pow_eq_zero_of_zero_dB B₀ S h τ₀ hA hl, norm_zero, mul_zero,
    mul_zero, zero_add]

end PerturbedBlocksAndConstants

end Papers.arxiv_2607_24595
