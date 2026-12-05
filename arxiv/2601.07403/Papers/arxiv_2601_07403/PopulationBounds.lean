module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Compartmental
public import Papers.arxiv_2601_07403.Model

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Admissible Region, Population Balances, and Asymptotic Bounds (`arXiv:2601.07403`, Section 3)

This module defines the non-negative and admissible state regions for the 14-compartment dengue
model on top of `ODE.nonnegOrthant (Fin 14)` and establishes the total-population differential
identities, differential inequalities, finite-time boundedness, and asymptotic upper bounds from
Section 3.

## Main declarations

- `Papers.arxiv_2601_07403.IsNonnegState`: non-negativity of all 14 compartments, bridged to
  `ODE.nonnegOrthant (Fin 14)`.
- `Papers.arxiv_2601_07403.IsAdmissibleState`, `Papers.arxiv_2601_07403.admissibleSet`:
  non-negativity together with $N(x) > 0$ and $M(x) > 0$.
- `Papers.arxiv_2601_07403.hasDerivAt_humanPop`, `Papers.arxiv_2601_07403.hasDerivAt_vectorPop`,
  `Papers.arxiv_2601_07403.hasDerivAt_humanPop_le`: exact total-population ODEs and inequality.
- `Papers.arxiv_2601_07403.vectorPop_eq_of_solution`,
  `Papers.arxiv_2601_07403.humanPop_le_of_solution`: explicit exponential bounds along solutions.
- `Papers.arxiv_2601_07403.bddAbove_solution_Icc`,
  `Papers.arxiv_2601_07403.limsup_humanPop_le`, `Papers.arxiv_2601_07403.tendsto_vectorPop`,
  `Papers.arxiv_2601_07403.limsup_vectorPop_le`: finite-time boundedness and asymptotic limits.

## Source correspondence

Corresponds to `twostrainbg.tex`, Section `\label{Sec:Prelim}`
(lines 426–436).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_07403

open Filter Set Topology

/-- Predicate asserting that all 14 compartments of a state vector lie in `ODE.nonnegOrthant`. -/
def IsNonnegState (x : DengueState) : Prop := x ∈ ODE.nonnegOrthant (Fin 14)

/-- Definitional unfolding of `IsNonnegState`. -/
lemma isNonnegState_def (x : DengueState) :
    IsNonnegState x = (x ∈ ODE.nonnegOrthant (Fin 14)) := rfl

/-- Coordinatewise characterization of `IsNonnegState`. -/
@[simp]
lemma isNonnegState_iff {x : DengueState} : IsNonnegState x ↔ ∀ i : Fin 14, 0 ≤ x i := Iff.rfl

/-- Predicate asserting that `x` is non-negative and has strictly positive total human and
vector populations (`0 < humanPop x` and `0 < vectorPop x`). -/
def IsAdmissibleState (x : DengueState) : Prop :=
  IsNonnegState x ∧ 0 < humanPop x ∧ 0 < vectorPop x

/-- Definitional unfolding of `IsAdmissibleState`. -/
lemma isAdmissibleState_def (x : DengueState) :
    IsAdmissibleState x = (IsNonnegState x ∧ 0 < humanPop x ∧ 0 < vectorPop x) := rfl

/-- Admissible state region as a set in `DengueState`. -/
def admissibleSet : Set DengueState := {x | IsAdmissibleState x}

/-- Membership characterization for `admissibleSet`. -/
@[simp]
lemma mem_admissibleSet_iff {x : DengueState} :
    x ∈ admissibleSet ↔ IsAdmissibleState x := Iff.rfl

/-- The disease-free equilibrium `p.dfe` is admissible. -/
lemma isAdmissibleState_dfe (p : ModelParams) : IsAdmissibleState p.dfe := by
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> simp [p.dfeS_pos.le, p.dfeU_pos.le]
  · simp [p.dfeS_pos]
  · simp [p.dfeU_pos]

/-- Total human population ODE along any solution `γ` of `vectorField p` at `t`:
$\frac{d}{dt} N(\gamma(t)) = \Lambda_N - \mu N(\gamma(t)) - \delta (I_{12}(t) + I_{21}(t))$. -/
theorem hasDerivAt_humanPop {p : ModelParams} {γ : ℝ → DengueState} {t : ℝ}
    (hγ : HasDerivAt γ (vectorField p (γ t)) t) :
    HasDerivAt (fun s ↦ humanPop (γ s))
      (p.ΛN - p.μ * humanPop (γ t) - p.δ * (γ t 7 + γ t 8)) t := by
  have hc : ∀ j : Fin 14, HasDerivAt (fun s ↦ γ s j) (vectorField p (γ t) j) t := fun j ↦ by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hγ
    simpa [Function.comp_def] using hd
  have hsum : HasDerivAt (fun s ↦ humanPop (γ s)) (humanPop (vectorField p (γ t))) t := by
    simp only [humanPop_def]
    exact (((((((((hc 0).add (hc 1)).add (hc 2)).add (hc 3)).add (hc 4)).add (hc 5)).add
      (hc 6)).add (hc 7)).add (hc 8)).add (hc 9)
  simpa only [humanPop_vectorField] using hsum

/-- Total vector population ODE along any solution `γ` of `vectorField p`:
$\frac{d}{dt} M(\gamma(t)) = \Lambda_M - \kappa M(\gamma(t))$. -/
theorem hasDerivAt_vectorPop {p : ModelParams} {γ : ℝ → DengueState} {t : ℝ}
    (hγ : HasDerivAt γ (vectorField p (γ t)) t) :
    HasDerivAt (fun s ↦ vectorPop (γ s)) (p.ΛM - p.κ * vectorPop (γ t)) t := by
  have hc : ∀ j : Fin 14, HasDerivAt (fun s ↦ γ s j) (vectorField p (γ t) j) t := fun j ↦ by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hγ
    simpa [Function.comp_def] using hd
  have hsum : HasDerivAt (fun s ↦ vectorPop (γ s)) (vectorPop (vectorField p (γ t))) t := by
    simp only [vectorPop_def]
    exact (((hc 10).add (hc 11)).add (hc 12)).add (hc 13)
  simpa only [vectorPop_vectorField] using hsum

/-- Differential inequality for the total human population along any non-negative solution:
$\frac{dN}{dt} \le \Lambda_N - \mu N$. -/
theorem hasDerivAt_humanPop_le {p : ModelParams} {γ : ℝ → DengueState} {t : ℝ}
    (hγ : HasDerivAt γ (vectorField p (γ t)) t) (hnonneg : IsNonnegState (γ t)) :
    deriv (fun s ↦ humanPop (γ s)) t ≤ p.ΛN - p.μ * humanPop (γ t) := by
  rw [(hasDerivAt_humanPop hγ).deriv]
  have h78 : 0 ≤ γ t 7 + γ t 8 := add_nonneg (hnonneg 7) (hnonneg 8)
  nlinarith [p.δ_nonneg]

private lemma eq_of_hasDerivAt_zero_on_Icc {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg_cont : ContinuousOn g (Icc 0 t)) (hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s) :
    g t = g 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos hg_cont hg_deriv
  have hgt : (g t - g 0) / (t - 0) = 0 := hc.symm
  rw [div_eq_zero_iff] at hgt
  rcases hgt with hnum | hden
  · linarith
  · linarith

/-- Exact exponential formula for `vectorPop (γ t)` along a solution continuous on `[0, t]`
and differentiable on `(0, t)`. -/
lemma vectorPop_eq_of_continuousOn {p : ModelParams} {γ : ℝ → DengueState} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn γ (Icc 0 t))
    (hγ : ∀ s ∈ Ioo 0 t, HasDerivAt γ (vectorField p (γ s)) s) :
    vectorPop (γ t) =
      p.ΛM / p.κ + (vectorPop (γ 0) - p.ΛM / p.κ) * Real.exp (-p.κ * t) := by
  let g : ℝ → ℝ := fun s ↦ (vectorPop (γ s) - p.ΛM / p.κ) * Real.exp (p.κ * s)
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    have hM : ContinuousOn (fun s ↦ vectorPop (γ s)) (Icc 0 t) :=
      contDiff_vectorPop.continuous.comp_continuousOn hcont
    exact (hM.sub continuousOn_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := fun s hs ↦ by
    have hM := hasDerivAt_vectorPop (hγ s hs)
    have hexp : HasDerivAt (fun r ↦ Real.exp (p.κ * r)) (p.κ * Real.exp (p.κ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul p.κ).exp
    have hprod := (hM.sub_const (p.ΛM / p.κ)).mul hexp
    convert hprod using 1
    have hκ := p.κ_pos.ne'
    field_simp
    ring
  have hg_eq := eq_of_hasDerivAt_zero_on_Icc ht hg_cont hg_deriv
  simp only [g, mul_zero, Real.exp_zero, mul_one] at hg_eq
  have hval : vectorPop (γ t) - p.ΛM / p.κ =
      (vectorPop (γ 0) - p.ΛM / p.κ) * Real.exp (-p.κ * t) := by
    calc vectorPop (γ t) - p.ΛM / p.κ
        = ((vectorPop (γ t) - p.ΛM / p.κ) * Real.exp (p.κ * t)) * Real.exp (-p.κ * t) := by
            rw [mul_assoc, ← Real.exp_add]
            simp
      _ = (vectorPop (γ 0) - p.ΛM / p.κ) * Real.exp (-p.κ * t) := by rw [hg_eq]
  linarith

/-- Exact exponential formula for `vectorPop (γ t)` along any solution `γ` of `vectorField p`
on `[0, t]`:
$M(\gamma(t)) = \frac{\Lambda_M}{\kappa} +
  \bigl(M(\gamma(0)) - \frac{\Lambda_M}{\kappa}\bigr) e^{-\kappa t}$. -/
theorem vectorPop_eq_of_solution {p : ModelParams} {γ : ℝ → DengueState} {t : ℝ} (ht : 0 ≤ t)
    (hγ : ∀ s ∈ Icc 0 t, HasDerivAt γ (vectorField p (γ s)) s) :
    vectorPop (γ t) =
      p.ΛM / p.κ + (vectorPop (γ 0) - p.ΛM / p.κ) * Real.exp (-p.κ * t) :=
  vectorPop_eq_of_continuousOn ht
    (fun s hs ↦ (hγ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hγ s (Ioo_subset_Icc_self hs))

/-- Explicit exponential upper bound for `humanPop (γ t)` along any non-negative solution `γ`
continuous on `[0, t]` and differentiable on `(0, t)`. -/
lemma humanPop_le_of_continuousOn {p : ModelParams} {γ : ℝ → DengueState} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn γ (Icc 0 t))
    (hγ : ∀ s ∈ Ioo 0 t, HasDerivAt γ (vectorField p (γ s)) s)
    (hnonneg : ∀ s ∈ Ioo 0 t, IsNonnegState (γ s)) :
    humanPop (γ t) ≤
      p.ΛN / p.μ + (humanPop (γ 0) - p.ΛN / p.μ) * Real.exp (-p.μ * t) := by
  let f : ℝ → ℝ := fun s ↦ humanPop (γ s) - p.ΛN / p.μ
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    (contDiff_humanPop.continuous.comp_continuousOn hcont).sub continuousOn_const
  have hf' : ∀ s ∈ Ioo 0 t, HasDerivAt f
      (p.ΛN - p.μ * humanPop (γ s) - p.δ * (γ s 7 + γ s 8)) s := fun s hs ↦
    (hasDerivAt_humanPop (hγ s hs)).sub_const (p.ΛN / p.μ)
  have hineq : ∀ s ∈ Ioo 0 t,
      p.ΛN - p.μ * humanPop (γ s) - p.δ * (γ s 7 + γ s 8) ≤ (-p.μ) * f s := fun s hs ↦ by
    have h78 : 0 ≤ γ s 7 + γ s 8 := add_nonneg (hnonneg s hs 7) (hnonneg s hs 8)
    have hμ := p.μ_pos.ne'
    have hδ := p.δ_nonneg
    have hsub : (-p.μ) * f s = p.ΛN - p.μ * humanPop (γ s) := by
      simp only [f]; field_simp; ring
    rw [hsub]
    nlinarith
  have hgron := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht hf_cont continuousOn_const
    intervalIntegrable_const hf' hineq
  have hint : ∫ _ in (0 : ℝ)..t, (-p.μ) = -p.μ * t := by simp; ring
  rw [hint] at hgron
  simp only [f] at hgron
  linarith

/-- Explicit exponential upper bound for `humanPop (γ t)` along any non-negative solution `γ`
on `[0, t]`:
$N(\gamma(t)) \le \frac{\Lambda_N}{\mu} +
  \bigl(N(\gamma(0)) - \frac{\Lambda_N}{\mu}\bigr) e^{-\mu t}$. -/
theorem humanPop_le_of_solution {p : ModelParams} {γ : ℝ → DengueState} {t : ℝ} (ht : 0 ≤ t)
    (hγ : ∀ s ∈ Icc 0 t, HasDerivAt γ (vectorField p (γ s)) s)
    (hnonneg : ∀ s ∈ Icc 0 t, IsNonnegState (γ s)) :
    humanPop (γ t) ≤
      p.ΛN / p.μ + (humanPop (γ 0) - p.ΛN / p.μ) * Real.exp (-p.μ * t) :=
  humanPop_le_of_continuousOn ht
    (fun s hs ↦ (hγ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hγ s (Ioo_subset_Icc_self hs))
    (fun s hs ↦ hnonneg s (Ioo_subset_Icc_self hs))

/-- **Finite-time boundedness (`Sec:Prelim`)**: along any non-negative solution `γ` on `[0, T]`,
$N(\gamma(t))$, $M(\gamma(t))$, and `‖γ t‖` are bounded above on `[0, T]`. -/
theorem bddAbove_solution_Icc {p : ModelParams} {γ : ℝ → DengueState} {T : ℝ}
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (vectorField p (γ t)) t)
    (hnn : ∀ t ∈ Icc 0 T, IsNonnegState (γ t)) :
    BddAbove ((fun t ↦ humanPop (γ t)) '' Icc 0 T) ∧
      BddAbove ((fun t ↦ vectorPop (γ t)) '' Icc 0 T) ∧
      BddAbove ((fun t ↦ ‖γ t‖) '' Icc 0 T) := by
  refine ⟨⟨max (humanPop (γ 0)) (p.ΛN / p.μ), ?_⟩,
      ⟨max (vectorPop (γ 0)) (p.ΛM / p.κ), ?_⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have hle := humanPop_le_of_solution ht.1 (fun s hs ↦ hγ s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ hnn s ⟨hs.1, hs.2.trans ht.2⟩)
    have hexp_pos : 0 ≤ Real.exp (-p.μ * t) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-p.μ * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [p.μ_pos, ht.1]
    rcases le_total (humanPop (γ 0)) (p.ΛN / p.μ) with h | h
    · have hneg : humanPop (γ 0) - p.ΛN / p.μ ≤ 0 := sub_nonpos.2 h
      have h1 : (humanPop (γ 0) - p.ΛN / p.μ) * Real.exp (-p.μ * t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg hexp_pos
      exact (hle.trans (by linarith)).trans (le_max_right _ _)
    · have hpos : 0 ≤ humanPop (γ 0) - p.ΛN / p.μ := sub_nonneg.2 h
      have h1 : (humanPop (γ 0) - p.ΛN / p.μ) * Real.exp (-p.μ * t) ≤
          (humanPop (γ 0) - p.ΛN / p.μ) * 1 := mul_le_mul_of_nonneg_left hexp_le hpos
      exact (hle.trans (by linarith)).trans (le_max_left _ _)
  · rintro _ ⟨t, ht, rfl⟩
    have heq := vectorPop_eq_of_solution ht.1 (fun s hs ↦ hγ s ⟨hs.1, hs.2.trans ht.2⟩)
    have hexp_pos : 0 ≤ Real.exp (-p.κ * t) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-p.κ * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [p.κ_pos, ht.1]
    dsimp only
    rw [heq]
    rcases le_total (vectorPop (γ 0)) (p.ΛM / p.κ) with h | h
    · have hneg : vectorPop (γ 0) - p.ΛM / p.κ ≤ 0 := sub_nonpos.2 h
      have h1 : (vectorPop (γ 0) - p.ΛM / p.κ) * Real.exp (-p.κ * t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg hexp_pos
      exact (by linarith : p.ΛM / p.κ + (vectorPop (γ 0) - p.ΛM / p.κ) * Real.exp (-p.κ * t) ≤
        p.ΛM / p.κ).trans (le_max_right _ _)
    · have hpos : 0 ≤ vectorPop (γ 0) - p.ΛM / p.κ := sub_nonneg.2 h
      have h1 : (vectorPop (γ 0) - p.ΛM / p.κ) * Real.exp (-p.κ * t) ≤
          (vectorPop (γ 0) - p.ΛM / p.κ) * 1 := mul_le_mul_of_nonneg_left hexp_le hpos
      exact (by linarith : p.ΛM / p.κ + (vectorPop (γ 0) - p.ΛM / p.κ) * Real.exp (-p.κ * t) ≤
        vectorPop (γ 0)).trans (le_max_left _ _)
  · have hcont : ContinuousOn (fun t ↦ ‖γ t‖) (Icc 0 T) := fun t ht ↦
      (hγ t ht).continuousAt.norm.continuousWithinAt
    exact (isCompact_Icc.image_of_continuousOn hcont).bddAbove

/-- **Asymptotic upper bound on total human population (`Sec:Prelim`)**:
$\limsup_{t \to \infty} N(\gamma(t)) \le \Lambda_N / \mu$. -/
theorem limsup_humanPop_le {p : ModelParams} {γ : ℝ → DengueState}
    (hγ : ∀ t ≥ 0, HasDerivAt γ (vectorField p (γ t)) t)
    (hnn : ∀ t ≥ 0, IsNonnegState (γ t)) :
    limsup (fun t ↦ humanPop (γ t)) atTop ≤ p.ΛN / p.μ := by
  let b : ℝ → ℝ := fun t ↦ p.ΛN / p.μ + (humanPop (γ 0) - p.ΛN / p.μ) * Real.exp (-p.μ * t)
  have htend : Tendsto b atTop (𝓝 (p.ΛN / p.μ)) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-p.μ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 p.μ_pos))
    simpa [b] using (tendsto_const_nhds (x := p.ΛN / p.μ)).add
      ((tendsto_const_nhds (x := humanPop (γ 0) - p.ΛN / p.μ)).mul hexp)
  have hle : ∀ᶠ t in atTop, humanPop (γ t) ≤ b t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact humanPop_le_of_solution ht (fun s hs ↦ hγ s hs.1) (fun s hs ↦ hnn s hs.1)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ humanPop (γ t)) :=
    isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact humanPop_nonneg (hnn t ht))
  have hbdd : IsBoundedUnder (· ≤ ·) atTop b := htend.isBoundedUnder_le
  exact (limsup_le_limsup hle hcobdd hbdd).trans_eq htend.limsup_eq

/-- **Asymptotic convergence of total vector population (`Sec:Prelim`)**:
$\lim_{t \to \infty} M(\gamma(t)) = \Lambda_M / \kappa$. -/
theorem tendsto_vectorPop {p : ModelParams} {γ : ℝ → DengueState}
    (hγ : ∀ t ≥ 0, HasDerivAt γ (vectorField p (γ t)) t) :
    Tendsto (fun t ↦ vectorPop (γ t)) atTop (𝓝 (p.ΛM / p.κ)) := by
  let b : ℝ → ℝ := fun t ↦ p.ΛM / p.κ + (vectorPop (γ 0) - p.ΛM / p.κ) * Real.exp (-p.κ * t)
  have htend : Tendsto b atTop (𝓝 (p.ΛM / p.κ)) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-p.κ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 p.κ_pos))
    simpa [b] using (tendsto_const_nhds (x := p.ΛM / p.κ)).add
      ((tendsto_const_nhds (x := vectorPop (γ 0) - p.ΛM / p.κ)).mul hexp)
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (vectorPop_eq_of_solution ht (fun s hs ↦ hγ s hs.1)).symm

/-- **Asymptotic upper bound on total vector population (`Sec:Prelim`)**:
$\limsup_{t \to \infty} M(\gamma(t)) \le \Lambda_M / \kappa$. -/
theorem limsup_vectorPop_le {p : ModelParams} {γ : ℝ → DengueState}
    (hγ : ∀ t ≥ 0, HasDerivAt γ (vectorField p (γ t)) t) :
    limsup (fun t ↦ vectorPop (γ t)) atTop ≤ p.ΛM / p.κ :=
  (tendsto_vectorPop hγ).limsup_eq.le

end Papers.arxiv_2601_07403
