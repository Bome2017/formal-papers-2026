module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, Efe Serbest, "Pöschl-Teller type of Jaynes-Cummings Hamiltonians: SUSY
   transformations", arXiv:2610.39401 (v1), https://arxiv.org/abs/2610.39401v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39401.TrigonometricPT

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Trigonometric Jaynes–Cummings Atomic Inversion and Coherent Evolution

Formalization of §2.3 (`lines 471–602`) of `arXiv:2610.39401v1` under standard Lean axioms:

* Partner detuning `tjcPartnerDetuning`, Fock initial state `tjcInitialFock`, dressed norms
  `tjcDressedNorm` and eigenstates `tjcDressedLp`, dressed decomposition
  `tjcInitialFock_eq_dressed_sub` (`\ref{phys12a}`), and exact Fock evolution
  `tjcFockEvolution` (`\ref{phys12a2}`) with its Schrödinger ODE `tjcSmoothEvolution_hasDerivAt`.
* Exact Fock atomic inversion `tjcAtomicInversion` (`\ref{wn}`, `\ref{wnb}`), generalized Rabi
  frequency `tjcRabiFreq` (`\ref{rabi}`), continuous extension `tjcRabiFreqReal` and exact
  `dΩ/dn` derivative `hasDerivAt_tjcRabiFreqReal`, classical and revival times
  `tjcClassicalTime`, `tjcRevivalTime` at `tptMeanExcitation`, and resonant formulas (`lines
  538–543`).
* Barut–Girardello coherent initial state `tjcCoherentInitial` (`\ref{coht}`), orthonormal
  evolved Fock basis `orthonormal_tjcFockEvolution`, coherent evolution `tjcCoherentEvolution`
  with unit norm, and convergent atomic inversion series `tjcCoherentInversion` (`\ref{wa}`).

## Source correspondence

- Compiled source `26_JC_PT_29octubre_arxiv.tex` (`arXiv:2610.39401v1`), §2.3 (`lines 471–602`).

## Formalization Notes

- On `line 538` of `26_JC_PT_29octubre_arxiv.tex`, the resonant `k = 0, δ = 0` identity ends
  with `\cos 2 \Omega(n, \ell) t`; since `\ref{rabi}` (`line 524`) already defines `\Omega` with
  a factor of `2`, the exact identity proved in `tjcAtomicInversion_resonant_zero_eq_rabiFreq`
  is `cos (tjcRabiFreq ℓ n 0 0 β * t)`.
-/

public section

open Complex Filter Matrix MeasureTheory
open scoped ComplexConjugate ENNReal Topology lp

namespace Papers.arxiv_2610_39401

/-! ### 1. Partner Detuning, Fock Initial States, Dressed Decomposition, and Evolution -/

/-- Partner detuning `δ_{ℓ+k-1}` for the `k`-th SUSY partner of `ℋ_{ℓ-1}` (`\ref{free5g1}`),
preserving negative `δ` when `k = 0`. -/
noncomputable def tjcPartnerDetuning (ℓ : ℕ) (k : ℤ) (δ β : ℝ) : ℝ :=
  if k = 0 then δ else incPartnerDetuning tptHierarchy ((ℓ : ℤ) - 1) δ β k

/-- Defining equality for `tjcPartnerDetuning`. -/
theorem tjcPartnerDetuning_def : tjcPartnerDetuning = fun (ℓ : ℕ) (k : ℤ) (δ β : ℝ) ↦
    if k = 0 then δ else incPartnerDetuning tptHierarchy ((ℓ : ℤ) - 1) δ β k := by
  funext ℓ k δ β; exact tjcPartnerDetuning.eq_1 ℓ k δ β

/-- Pointwise evaluation of `tjcPartnerDetuning`. -/
@[simp] theorem tjcPartnerDetuning_apply (ℓ : ℕ) (k : ℤ) (δ β : ℝ) :
    tjcPartnerDetuning ℓ k δ β =
      if k = 0 then δ else incPartnerDetuning tptHierarchy ((ℓ : ℤ) - 1) δ β k :=
  tjcPartnerDetuning.eq_1 ℓ k δ β

/-- At `k = 0`, `tjcPartnerDetuning` returns `δ` regardless of sign. -/
theorem tjcPartnerDetuning_zero (ℓ : ℕ) (δ β : ℝ) : tjcPartnerDetuning ℓ 0 δ β = δ := by simp

/-- For `k ≠ 0`, `tjcPartnerDetuning` evaluates to `incPartnerDetuning`. -/
theorem tjcPartnerDetuning_of_ne_zero (ℓ : ℕ) {k : ℤ} (hk : k ≠ 0) (δ β : ℝ) :
    tjcPartnerDetuning ℓ k δ β = incPartnerDetuning tptHierarchy ((ℓ : ℤ) - 1) δ β k := by
  simp [hk]

/-- Squared partner detuning `tjcPartnerDetuning ℓ k δ β ^ 2 = δ ^ 2 + β ^ 2 * k (k + 2ℓ - 2)`
whenever the partner radicand is nonnegative. -/
theorem sq_tjcPartnerDetuning (ℓ : ℕ) (k : ℤ) (δ β : ℝ)
    (hdet : 0 ≤ δ ^ 2 + β ^ 2 * (((ℓ : ℝ) + (k : ℝ) - 1) ^ 2 - ((ℓ : ℝ) - 1) ^ 2)) :
    tjcPartnerDetuning ℓ k δ β ^ 2 =
      δ ^ 2 + β ^ 2 * ((k : ℝ) * ((k : ℝ) + 2 * (ℓ : ℝ) - 2)) := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [tjcPartnerDetuning_of_ne_zero ℓ hk, incPartnerDetuning_def, tptHierarchy_lam,
      tptHierarchy_lam]
    have hrad : (((ℓ : ℤ) - 1 + k : ℤ) : ℝ) ^ 2 - (((ℓ : ℤ) - 1 : ℤ) : ℝ) ^ 2 =
        ((ℓ : ℝ) + (k : ℝ) - 1) ^ 2 - ((ℓ : ℝ) - 1) ^ 2 := by push_cast; ring
    have hnonneg : 0 ≤ δ ^ 2 + β ^ 2 *
        ((((ℓ : ℤ) - 1 + k : ℤ) : ℝ) ^ 2 - (((ℓ : ℤ) - 1 : ℤ) : ℝ) ^ 2) := by rwa [hrad]
    rw [Real.sq_sqrt hnonneg, hrad]; ring

/-- Fock initial state `Ψ_ℓ^n = (ψ_ℓ^n, 0)` in `WithLp 2 (Lp ℂ 2 tptMeasure × Lp ℂ 2 tptMeasure)`
(`\ref{phys12a}`). -/
noncomputable def tjcInitialFock (ℓ n : ℕ) :
    WithLp 2 (Lp ℂ 2 tptMeasure × Lp ℂ 2 tptMeasure) :=
  WithLp.toLp 2 (tptEigenLp ℓ n, 0)

/-- Defining equality for `tjcInitialFock`. -/
theorem tjcInitialFock_def :
    tjcInitialFock = fun ℓ n ↦ WithLp.toLp 2 (tptEigenLp ℓ n, (0 : Lp ℂ 2 tptMeasure)) := by
  funext ℓ n; exact tjcInitialFock.eq_1 ℓ n

/-- Pointwise evaluation of `tjcInitialFock`. -/
@[simp] theorem tjcInitialFock_apply (ℓ n : ℕ) :
    tjcInitialFock ℓ n = WithLp.toLp 2 (tptEigenLp ℓ n, (0 : Lp ℂ 2 tptMeasure)) :=
  tjcInitialFock.eq_1 ℓ n

/-- Dressed normalization factor `b_{ℓ,n} = √(δ² + ((ℓ+n)² - (ℓ-1)²) β²)` (`line 488`). -/
noncomputable def tjcDressedNorm (ℓ n : ℕ) (δ β : ℝ) : ℝ :=
  Real.sqrt (δ ^ 2 + (((ℓ + n : ℕ) : ℝ) ^ 2 - ((ℓ - 1 : ℕ) : ℝ) ^ 2) * β ^ 2)

/-- Defining equality for `tjcDressedNorm`. -/
theorem tjcDressedNorm_def : tjcDressedNorm = fun (ℓ n : ℕ) (δ β : ℝ) ↦
    Real.sqrt (δ ^ 2 + (((ℓ + n : ℕ) : ℝ) ^ 2 - ((ℓ - 1 : ℕ) : ℝ) ^ 2) * β ^ 2) := by
  funext ℓ n δ β; exact tjcDressedNorm.eq_1 ℓ n δ β

/-- Pointwise evaluation of `tjcDressedNorm`. -/
@[simp] theorem tjcDressedNorm_apply (ℓ n : ℕ) (δ β : ℝ) : tjcDressedNorm ℓ n δ β =
    Real.sqrt (δ ^ 2 + (((ℓ + n : ℕ) : ℝ) ^ 2 - ((ℓ - 1 : ℕ) : ℝ) ^ 2) * β ^ 2) :=
  tjcDressedNorm.eq_1 ℓ n δ β

private lemma tjcLevelDiff_nonneg (ℓ n : ℕ) :
    0 ≤ (((ℓ + n : ℕ) : ℝ) ^ 2 - ((ℓ - 1 : ℕ) : ℝ) ^ 2) := by
  have hle : ((ℓ - 1 : ℕ) : ℝ) ≤ ((ℓ + n : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  nlinarith [Nat.cast_nonneg (α := ℝ) (ℓ - 1), Nat.cast_nonneg (α := ℝ) (ℓ + n)]

private lemma tjcLevelDiff_pos {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    0 < (((m + n : ℕ) : ℝ) ^ 2 - ((m - 1 : ℕ) : ℝ) ^ 2) := by
  have hlt : ((m - 1 : ℕ) : ℝ) < ((m + n : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  nlinarith [Nat.cast_nonneg (α := ℝ) (m - 1), Nat.cast_nonneg (α := ℝ) (m + n)]

/-- Dressed `L²` eigenstate `Ψ_{ℓ-1}^{(n+1),±}` of `ℋ_{ℓ-1}` in `V_{n+1}` (`\ref{Psipm1}`). -/
noncomputable def tjcDressedLp (ℓ n : ℕ) (δ β sgn : ℝ) :
    WithLp 2 (Lp ℂ 2 tptMeasure × Lp ℂ 2 tptMeasure) :=
  twoStateLp (tptEigenLp ℓ n) (tptEigenLp (ℓ - 1) (n + 1))
    ![((δ + sgn * tjcDressedNorm ℓ n δ β : ℝ) : ℂ),
      ((β * Real.sqrt (((ℓ + n : ℕ) : ℝ) ^ 2 - ((ℓ - 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ)]

/-- Defining equality for `tjcDressedLp`. -/
theorem tjcDressedLp_def : tjcDressedLp = fun (ℓ n : ℕ) (δ β sgn : ℝ) ↦
    twoStateLp (tptEigenLp ℓ n) (tptEigenLp (ℓ - 1) (n + 1))
      ![((δ + sgn * tjcDressedNorm ℓ n δ β : ℝ) : ℂ),
        ((β * Real.sqrt (((ℓ + n : ℕ) : ℝ) ^ 2 - ((ℓ - 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ)] := by
  funext ℓ n δ β sgn; exact tjcDressedLp.eq_1 ℓ n δ β sgn

/-- Componentwise evaluation of `tjcDressedLp`. -/
@[simp] theorem tjcDressedLp_apply (ℓ n : ℕ) (δ β sgn : ℝ) :
    tjcDressedLp ℓ n δ β sgn =
      WithLp.toLp 2 (((δ + sgn * tjcDressedNorm ℓ n δ β : ℝ) : ℂ) • tptEigenLp ℓ n,
        ((β * Real.sqrt (((ℓ + n : ℕ) : ℝ) ^ 2 - ((ℓ - 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) •
          tptEigenLp (ℓ - 1) (n + 1)) := by
  rw [tjcDressedLp.eq_1, twoStateLp_apply]; simp

/-- Dressed decomposition of the Fock initial state (`\ref{phys12a}`, `lines 481–488`). -/
theorem tjcInitialFock_eq_dressed_sub (ℓ n : ℕ) (δ β : ℝ)
    (hb : 0 < δ ^ 2 + (((ℓ + n : ℕ) : ℝ) ^ 2 - ((ℓ - 1 : ℕ) : ℝ) ^ 2) * β ^ 2) :
    tjcInitialFock ℓ n = ((2 * tjcDressedNorm ℓ n δ β)⁻¹ : ℂ) •
      (tjcDressedLp ℓ n δ β 1 - tjcDressedLp ℓ n δ β (-1)) := by
  have hbpos : 0 < tjcDressedNorm ℓ n δ β := by
    rw [tjcDressedNorm_apply]; exact Real.sqrt_pos.mpr hb
  have hcoeff : ((2 * tjcDressedNorm ℓ n δ β)⁻¹ : ℂ) *
      (((δ + 1 * tjcDressedNorm ℓ n δ β : ℝ) : ℂ) -
        ((δ + -1 * tjcDressedNorm ℓ n δ β : ℝ) : ℂ)) = 1 := by
    exact_mod_cast (by field_simp [hbpos.ne']; ring :
      (2 * tjcDressedNorm ℓ n δ β)⁻¹ *
        ((δ + 1 * tjcDressedNorm ℓ n δ β) - (δ + -1 * tjcDressedNorm ℓ n δ β)) = 1)
  apply WithLp.ofLp_injective 2
  rw [tjcInitialFock_apply, tjcDressedLp_apply, tjcDressedLp_apply]
  refine Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Prod.smul_fst, Prod.fst_sub]
    rw [← sub_smul, smul_smul, hcoeff, one_smul]
  · simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Prod.smul_snd, Prod.snd_sub, sub_self,
      smul_zero]

/-- Smooth `SmoothTPT` dressed decomposition (`\ref{phys12a}`), via
`twoStateMap_fst_eq_dressedState_sub` on `tptHierarchy`. -/
theorem tjcSmoothInitialFock_eq_dressed_sub {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) (δ β : ℝ)
    (hb : 0 < δ ^ 2 + (((ℓ + n : ℕ) : ℝ) ^ 2 - ((ℓ - 1 : ℕ) : ℝ) ^ 2) * β ^ 2) :
    (tptEigenSmooth ℓ n, (0 : SmoothTPT)) = ((2 * tjcDressedNorm ℓ n δ β)⁻¹ : ℂ) •
      (dressedState tptHierarchy tptGroundSmooth ((ℓ : ℤ) - 1) δ β (n + 1) 1 -
        dressedState tptHierarchy tptGroundSmooth ((ℓ : ℤ) - 1) δ β (n + 1) (-1)) := by
  have hlam : tptHierarchy.lam (((ℓ : ℤ) - 1) + ((n + 1 : ℕ) : ℤ)) -
      tptHierarchy.lam ((ℓ : ℤ) - 1) = (((ℓ + n : ℕ) : ℝ) ^ 2 - ((ℓ - 1 : ℕ) : ℝ) ^ 2) := by
    rw [tptHierarchy_lam, tptHierarchy_lam,
      show ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 by rw [Nat.cast_sub hℓ, Nat.cast_one]]
    push_cast; ring
  have hb' : 0 < δ ^ 2 + β ^ 2 * (tptHierarchy.lam (((ℓ : ℤ) - 1) + ((n + 1 : ℕ) : ℤ)) -
      tptHierarchy.lam ((ℓ : ℤ) - 1)) := by rw [hlam]; linarith
  have hraw := twoStateMap_fst_eq_dressedState_sub tptHierarchy tptGroundSmooth
    (j := (ℓ : ℤ) - 1) (n := n) δ β hb'
  rwa [show ((ℓ : ℤ) - 1) + 1 = (ℓ : ℤ) by ring, ← tptEigenSmooth_eq_incEigenstate, hlam,
    mul_comm (β ^ 2), ← tjcDressedNorm_apply] at hraw

/-- Exact time evolution `Ψ_{ℓ+k}^n(t)` of the Fock initial state `(ψ_{ℓ+k}^n, 0)` under the
`k`-partner tJC Hamiltonian `ℋ_{ℓ+k-1}(δ_{ℓ+k-1}, β)`. -/
noncomputable def tjcFockEvolution (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) :
    WithLp 2 (Lp ℂ 2 tptMeasure × Lp ℂ 2 tptMeasure) :=
  let m := ((ℓ : ℤ) + k).toNat
  let δ' := tjcPartnerDetuning ℓ k δ β
  let E := ((m + n : ℕ) : ℝ) ^ 2
  let off := β * Real.sqrt (((m + n : ℕ) : ℝ) ^ 2 - ((m - 1 : ℕ) : ℝ) ^ 2)
  twoStateLp (tptEigenLp m n) (tptEigenLp (m - 1) (n + 1)) (twoStateEvolution E δ' off t)

/-- Defining equality for `tjcFockEvolution`. -/
theorem tjcFockEvolution_def : tjcFockEvolution = fun (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) ↦
    let m := ((ℓ : ℤ) + k).toNat
    let δ' := tjcPartnerDetuning ℓ k δ β
    let E := ((m + n : ℕ) : ℝ) ^ 2
    let off := β * Real.sqrt (((m + n : ℕ) : ℝ) ^ 2 - ((m - 1 : ℕ) : ℝ) ^ 2)
    twoStateLp (tptEigenLp m n) (tptEigenLp (m - 1) (n + 1)) (twoStateEvolution E δ' off t) := by
  funext ℓ n k δ β t; exact tjcFockEvolution.eq_1 ℓ n k δ β t

/-- Evaluation of `tjcFockEvolution`. -/
@[simp] theorem tjcFockEvolution_apply (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) :
    tjcFockEvolution ℓ n k δ β t =
      let m := ((ℓ : ℤ) + k).toNat
      let δ' := tjcPartnerDetuning ℓ k δ β
      let E := ((m + n : ℕ) : ℝ) ^ 2
      let off := β * Real.sqrt (((m + n : ℕ) : ℝ) ^ 2 - ((m - 1 : ℕ) : ℝ) ^ 2)
      twoStateLp (tptEigenLp m n) (tptEigenLp (m - 1) (n + 1)) (twoStateEvolution E δ' off t) :=
  tjcFockEvolution.eq_1 ℓ n k δ β t

/-- Initial condition at `t = 0`: `tjcFockEvolution ℓ n k δ β 0 = tjcInitialFock m n`. -/
theorem tjcFockEvolution_zero (ℓ n : ℕ) (k : ℤ) (δ β : ℝ) :
    tjcFockEvolution ℓ n k δ β 0 = tjcInitialFock ((ℓ : ℤ) + k).toNat n := by
  rw [tjcFockEvolution_apply]; simp

/-- Dressed-state superposition formula for `tjcFockEvolution` (`\ref{phys12a2}`, `lines
490–496`). -/
theorem tjcFockEvolution_eq_dressed (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) (hm : 1 ≤ (ℓ : ℤ) + k)
    (hb : 0 < tjcPartnerDetuning ℓ k δ β ^ 2 +
      (((((ℓ : ℤ) + k).toNat + n : ℕ) : ℝ) ^ 2 -
        ((((ℓ : ℤ) + k).toNat - 1 : ℕ) : ℝ) ^ 2) * β ^ 2) :
    let m := ((ℓ : ℤ) + k).toNat
    let δ' := tjcPartnerDetuning ℓ k δ β
    let b := tjcDressedNorm m n δ' β
    tjcFockEvolution ℓ n k δ β t = ((1 / (2 * b : ℝ) : ℝ) : ℂ) •
      (Complex.exp (-I * (t : ℂ) *
          (dressedEnergy tptHierarchy ((m : ℤ) - 1) δ' β (n + 1) 1 : ℂ)) •
        tjcDressedLp m n δ' β 1 -
       Complex.exp (-I * (t : ℂ) *
          (dressedEnergy tptHierarchy ((m : ℤ) - 1) δ' β (n + 1) (-1) : ℂ)) •
        tjcDressedLp m n δ' β (-1)) := by
  intro m δ' b
  have hm1 : 1 ≤ m := by omega
  set E : ℝ := ((m + n : ℕ) : ℝ) ^ 2
  set d : ℝ := ((m + n : ℕ) : ℝ) ^ 2 - ((m - 1 : ℕ) : ℝ) ^ 2
  set off : ℝ := β * Real.sqrt d
  have hoff_sq : off ^ 2 = d * β ^ 2 := by
    rw [show off = β * Real.sqrt d from rfl, mul_pow,
      Real.sq_sqrt (tjcLevelDiff_nonneg m n)]
    ring
  have hpos_off : 0 < δ' ^ 2 + off ^ 2 := by rw [hoff_sq]; exact hb
  have hR : Real.sqrt (δ' ^ 2 + off ^ 2) = b := by rw [hoff_sq, ← tjcDressedNorm_apply]
  have hE (sgn : ℝ) :
      dressedEnergy tptHierarchy ((m : ℤ) - 1) δ' β (n + 1) sgn = E + sgn * b := by
    rw [dressedEnergy_def, tptHierarchy_lam, tptHierarchy_lam,
      show ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) by omega]
    have h1 : ((((m - 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2 = E := by
      simp only [E]
      rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub hm1, Nat.cast_add,
        Nat.cast_one]
      push_cast; ring
    rw [h1, show (((m - 1 : ℕ) : ℤ) : ℝ) ^ 2 = ((m - 1 : ℕ) : ℝ) ^ 2 by push_cast; rfl,
      show δ' ^ 2 + β ^ 2 * (E - ((m - 1 : ℕ) : ℝ) ^ 2) = δ' ^ 2 + d * β ^ 2 by
        simp only [E, d]; ring, ← tjcDressedNorm_apply]
  apply WithLp.ofLp_injective 2
  rw [tjcFockEvolution_apply]; dsimp only
  rw [show twoStateEvolution E δ' off t = _ from
    twoStateEvolution_eq_dressed_superposition E δ' off t hpos_off, hR, hE 1, hE (-1)]
  simp only [twoStateLp_apply, tjcDressedLp_apply, WithLp.ofLp_smul, WithLp.ofLp_sub,
    Pi.smul_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, Prod.fst_sub, smul_sub, smul_smul, ← sub_smul, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_neg]
    rw [show tjcDressedNorm m n δ' β = b from rfl,
      show (E : ℂ) + (1 : ℂ) * (b : ℂ) = (E : ℂ) + (b : ℂ) by ring,
      show (E : ℂ) + (-1 : ℂ) * (b : ℂ) = (E : ℂ) - (b : ℂ) by ring]
    congr 1; ring
  · simp only [Prod.smul_snd, Prod.snd_sub, smul_sub, smul_smul, ← sub_smul, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_neg]
    rw [show (β : ℂ) * (Real.sqrt (((m + n : ℕ) : ℝ) ^ 2 - ((m - 1 : ℕ) : ℝ) ^ 2) : ℂ) =
        (off : ℂ) by rw [← Complex.ofReal_mul],
      show (E : ℂ) + (1 : ℂ) * (b : ℂ) = (E : ℂ) + (b : ℂ) by ring,
      show (E : ℂ) + (-1 : ℂ) * (b : ℂ) = (E : ℂ) - (b : ℂ) by ring]
    congr 1; ring

/-- Hilbert-space Schrödinger derivative for `tjcFockEvolution`. -/
theorem tjcFockEvolution_hasDerivAt (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) :
    let m := ((ℓ : ℤ) + k).toNat
    let δ' := tjcPartnerDetuning ℓ k δ β
    let E := ((m + n : ℕ) : ℝ) ^ 2
    let off := β * Real.sqrt (((m + n : ℕ) : ℝ) ^ 2 - ((m - 1 : ℕ) : ℝ) ^ 2)
    HasDerivAt (tjcFockEvolution ℓ n k δ β)
      (twoStateLp (tptEigenLp m n) (tptEigenLp (m - 1) (n + 1))
        ((-I) • (twoStateMatrix E δ' off *ᵥ twoStateEvolution E δ' off t))) t := by
  intro m δ' E off
  let L : (Fin 2 → ℂ) →L[ℝ] WithLp 2 (Lp ℂ 2 tptMeasure × Lp ℂ 2 tptMeasure) :=
    (twoStateLp (tptEigenLp m n)
      (tptEigenLp (m - 1) (n + 1))).toContinuousLinearMap.restrictScalars ℝ
  have hfun : tjcFockEvolution ℓ n k δ β = fun s ↦ L (twoStateEvolution E δ' off s) := by
    funext s; simp only [L, tjcFockEvolution_apply]; rfl
  rw [hfun]
  exact HasFDerivAt.comp_hasDerivAt t L.hasFDerivAt (hasDerivAt_twoStateEvolution E δ' off t)

/-- Pointwise Schrödinger ODE `∂_t Ψ(t)(x) = -i (ℋ_{m-1}(δ', β) Ψ(t))(x)` for the smooth
`tPT` two-state evolution under `gJCHam tptHierarchy`. -/
theorem tjcSmoothEvolution_hasDerivAt {ℓ : ℕ} (n : ℕ) {k : ℤ} (hm : 1 ≤ (ℓ : ℤ) + k)
    (δ β t x : ℝ) :
    let m := ((ℓ : ℤ) + k).toNat
    let δ' := tjcPartnerDetuning ℓ k δ β
    let E := ((m + n : ℕ) : ℝ) ^ 2
    let off := β * Real.sqrt (((m + n : ℕ) : ℝ) ^ 2 - ((m - 1 : ℕ) : ℝ) ^ 2)
    let Ψ : ℝ → SmoothTPT × SmoothTPT := fun s ↦
      twoStateMap (tptEigenSmooth m n) (tptEigenSmooth (m - 1) (n + 1))
        (twoStateEvolution E δ' off s)
    HasDerivAt (fun s ↦ ((Ψ s).1 x, (Ψ s).2 x))
      ((((-I) • gJCHam tptHierarchy ((m : ℤ) - 1) δ' β (Ψ t)).1 x),
        (((-I) • gJCHam tptHierarchy ((m : ℤ) - 1) δ' β (Ψ t)).2 x)) t := by
  intro m δ' E off Ψ
  have hm1 : 1 ≤ m := by omega
  let u := tptEigenSmooth m n
  let v := tptEigenSmooth (m - 1) (n + 1)
  let eval : (SmoothTPT × SmoothTPT) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun p ↦ (p.1 x, p.2 x), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let L : (Fin 2 → ℂ) →L[ℝ] (ℂ × ℂ) :=
    (eval.comp (twoStateMap u v)).toContinuousLinearMap.restrictScalars ℝ
  have hsub : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by rw [Nat.cast_sub hm1, Nat.cast_one]
  have hu : u = incEigenstate tptHierarchy tptGroundSmooth (((m : ℤ) - 1) + 1) n := by
    rw [show ((m : ℤ) - 1) + 1 = (m : ℤ) by ring]; exact tptEigenSmooth_eq_incEigenstate m n
  have hv : v = incEigenstate tptHierarchy tptGroundSmooth ((m : ℤ) - 1) (n + 1) := by
    rw [hsub]; exact tptEigenSmooth_eq_incEigenstate (m - 1) (n + 1)
  have hlamE : tptHierarchy.lam (((m : ℤ) - 1) + ((n + 1 : ℕ) : ℤ)) = E := by
    rw [tptHierarchy_lam]; simp only [E]; push_cast; ring
  have hlamJ : tptHierarchy.lam ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℝ) ^ 2 := by
    rw [tptHierarchy_lam, hsub]; push_cast; ring
  have hpos : 0 < tptHierarchy.lam (((m : ℤ) - 1) + ((n + 1 : ℕ) : ℤ)) -
      tptHierarchy.lam ((m : ℤ) - 1) := by rw [hlamE, hlamJ]; exact tjcLevelDiff_pos hm1 n
  have hgJC := gJCHam_twoStateMap tptHierarchy tptAMinusSmooth_tptGroundSmooth hpos δ' β
    (twoStateEvolution E δ' off t)
  rw [← hu, ← hv, hlamE, hlamJ, show β * Real.sqrt (E - ((m - 1 : ℕ) : ℝ) ^ 2) = off from rfl]
    at hgJC
  refine (HasFDerivAt.comp_hasDerivAt t L.hasFDerivAt
    (hasDerivAt_twoStateEvolution E δ' off t)).congr_deriv ?_
  change eval (twoStateMap u v
      ((-I) • (twoStateMatrix E δ' off *ᵥ twoStateEvolution E δ' off t))) =
    eval ((-I) • gJCHam tptHierarchy ((m : ℤ) - 1) δ' β (Ψ t))
  rw [map_smul, ← hgJC, map_smul]

private lemma hexp_norm_unit (E t : ℝ) : ‖Complex.exp (-I * (t : ℂ) * (E : ℂ))‖ = 1 := by
  rw [show -I * (t : ℂ) * (E : ℂ) = ((-t * E : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_sq_twoStateEvolution (E δ off t : ℝ) :
    ‖twoStateEvolution E δ off t 0‖ ^ 2 + ‖twoStateEvolution E δ off t 1‖ ^ 2 = 1 := by
  by_cases hpos : 0 < δ ^ 2 + off ^ 2
  · set R := Real.sqrt (δ ^ 2 + off ^ 2)
    have hRsq : R ^ 2 = δ ^ 2 + off ^ 2 := Real.sq_sqrt hpos.le
    have hRne : R ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [twoStateEvolution_of_pos E δ off t hpos, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [norm_mul, norm_mul, hexp_norm_unit, one_mul, one_mul]
    have h0 : ‖(Real.cos (R * t) : ℂ) - I * (((δ / R : ℝ) * Real.sin (R * t) : ℝ) : ℂ)‖ ^ 2 =
        Real.cos (R * t) ^ 2 + (δ / R) ^ 2 * Real.sin (R * t) ^ 2 := by
      have hre : ((Real.cos (R * t) : ℂ) - I * (((δ / R : ℝ) * Real.sin (R * t) : ℝ) : ℂ)) =
          ((Real.cos (R * t) : ℝ) : ℂ) + (((-(δ / R * Real.sin (R * t)) : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [hre, Complex.sq_norm, Complex.normSq_add_mul_I]; ring
    have h1 : ‖-I * (((off / R : ℝ) * Real.sin (R * t) : ℝ) : ℂ)‖ ^ 2 =
        (off / R) ^ 2 * Real.sin (R * t) ^ 2 := by
      rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    rw [h0, h1]
    have htrig := Real.sin_sq_add_cos_sq (R * t)
    field_simp [hRne]; rw [hRsq]; linear_combination (δ ^ 2 + off ^ 2) * htrig
  · have hsum0 : δ ^ 2 + off ^ 2 = 0 := le_antisymm (not_lt.mp hpos) (by positivity)
    have hδ : δ = 0 := by nlinarith [sq_nonneg δ, sq_nonneg off]
    have hoff : off = 0 := by nlinarith [sq_nonneg δ, sq_nonneg off]
    subst hδ hoff; rw [twoStateEvolution_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, hexp_norm_unit, one_pow]

private lemma inner_twoStateLp_tptEigenLp (m n n' : ℕ) (c c' : Fin 2 → ℂ) :
    inner ℂ (twoStateLp (tptEigenLp m n) (tptEigenLp (m - 1) (n + 1)) c)
        (twoStateLp (tptEigenLp m n') (tptEigenLp (m - 1) (n' + 1)) c') =
      if n = n' then star (c 0) * c' 0 + star (c 1) * c' 1 else 0 := by
  rw [twoStateLp_apply, twoStateLp_apply, WithLp.prod_inner_apply]
  simp only [inner_smul_left, inner_smul_right, inner_tptEigenLp]
  by_cases h : n = n'
  · subst h; simp [mul_comm]
  · simp [h]

/-- Unit norm `‖tjcFockEvolution ℓ n k δ β t‖ = 1` for all parameters. -/
theorem norm_tjcFockEvolution (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) :
    ‖tjcFockEvolution ℓ n k δ β t‖ = 1 := by
  have h1 : inner ℂ (tjcFockEvolution ℓ n k δ β t) (tjcFockEvolution ℓ n k δ β t) = (1 : ℂ) := by
    rw [tjcFockEvolution_apply, inner_twoStateLp_tptEigenLp]
    simp only [↓reduceIte, RCLike.star_def, Complex.conj_mul']
    exact_mod_cast norm_sq_twoStateEvolution _ _ _ _
  rw [inner_self_eq_norm_sq_to_K] at h1
  have hsq : ‖tjcFockEvolution ℓ n k δ β t‖ ^ 2 = 1 := by exact_mod_cast congrArg Complex.re h1
  nlinarith [norm_nonneg (tjcFockEvolution ℓ n k δ β t)]

/-! ### 2. Exact Fock Atomic Inversion, Generalized Rabi Frequency, `T_cl`, and `T_rev` -/

/-- Atomic inversion expectation `W_ℓ^n(t, k, δ) = ⟨Ψ_{ℓ+k}^n(t) | σ₃ | Ψ_{ℓ+k}^n(t)⟩.re`
(`\ref{wn}`, `lines 503`, `515`). -/
noncomputable def tjcAtomicInversion (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) : ℝ :=
  (inner ℂ (tjcFockEvolution ℓ n k δ β t) (sigma3Lp _ _ (tjcFockEvolution ℓ n k δ β t))).re

/-- Defining equality for `tjcAtomicInversion`. -/
theorem tjcAtomicInversion_def :
    tjcAtomicInversion = fun (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) ↦
      (inner ℂ (tjcFockEvolution ℓ n k δ β t)
        (sigma3Lp _ _ (tjcFockEvolution ℓ n k δ β t))).re := by
  funext ℓ n k δ β t; exact tjcAtomicInversion.eq_1 ℓ n k δ β t

/-- Evaluation of `tjcAtomicInversion`. -/
@[simp] theorem tjcAtomicInversion_apply (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) :
    tjcAtomicInversion ℓ n k δ β t =
      (inner ℂ (tjcFockEvolution ℓ n k δ β t) (sigma3Lp _ _ (tjcFockEvolution ℓ n k δ β t))).re :=
  tjcAtomicInversion.eq_1 ℓ n k δ β t

/-- The complex inner product `⟪Ψ, σ₃ Ψ⟫` for `tjcFockEvolution` is purely real and equals
`(tjcAtomicInversion ℓ n k δ β t : ℂ)`. -/
theorem inner_sigma3Lp_tjcFockEvolution (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) :
    inner ℂ (tjcFockEvolution ℓ n k δ β t) (sigma3Lp _ _ (tjcFockEvolution ℓ n k δ β t)) =
      (tjcAtomicInversion ℓ n k δ β t : ℂ) := by
  rw [tjcAtomicInversion_apply, inner_sigma3Lp, Complex.ofReal_re]

private lemma tjc_partner_sq_ident (ℓ n : ℕ) (k : ℤ) (δ β : ℝ) (hm : 1 ≤ (ℓ : ℤ) + k)
    (hdet : 0 ≤ δ ^ 2 + β ^ 2 * (((ℓ : ℝ) + (k : ℝ) - 1) ^ 2 - ((ℓ : ℝ) - 1) ^ 2)) :
    let m := ((ℓ : ℤ) + k).toNat
    let δ' := tjcPartnerDetuning ℓ k δ β
    let off := β * Real.sqrt (((m + n : ℕ) : ℝ) ^ 2 - ((m - 1 : ℕ) : ℝ) ^ 2)
    off ^ 2 = β ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1)) ∧
      δ' ^ 2 + off ^ 2 =
        δ ^ 2 + β ^ 2 * (((k : ℝ) + (n : ℝ) + 1) * ((k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1)) := by
  intro m δ' off
  have hm1 : 1 ≤ m := by omega
  have hm_eq : (m : ℝ) = (ℓ : ℝ) + (k : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ (ℓ : ℤ) + k)
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (ℓ : ℝ) + (k : ℝ) - 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one, hm_eq]
  have hoff_sq : off ^ 2 =
      β ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1)) := by
    rw [show off = β * Real.sqrt (((m + n : ℕ) : ℝ) ^ 2 - ((m - 1 : ℕ) : ℝ) ^ 2) from rfl,
      mul_pow, Real.sq_sqrt (tjcLevelDiff_nonneg m n), Nat.cast_add, hm_eq, hm_sub]
    push_cast; ring
  refine ⟨hoff_sq, ?_⟩
  rw [sq_tjcPartnerDetuning ℓ k δ β hdet, hoff_sq]; push_cast; ring

/-- Exact Fock atomic inversion formula (`\ref{wnb}`, `lines 517–521`). -/
theorem tjcAtomicInversion_eq (ℓ n : ℕ) {k : ℤ} (hm : 1 ≤ (ℓ : ℤ) + k) (δ β t : ℝ)
    (hdet : 0 ≤ δ ^ 2 + β ^ 2 * (((ℓ : ℝ) + (k : ℝ) - 1) ^ 2 - ((ℓ : ℝ) - 1) ^ 2))
    (hpos : 0 < δ ^ 2 + β ^ 2 * (((k : ℝ) + (n : ℝ) + 1) *
      ((k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1))) :
    tjcAtomicInversion ℓ n k δ β t =
      (δ ^ 2 + β ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1) *
        Real.cos (2 * t * Real.sqrt (δ ^ 2 + β ^ 2 * (((k : ℝ) + (n : ℝ) + 1) *
          ((k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1)))) +
        (k : ℝ) * ((k : ℝ) + 2 * (ℓ : ℝ) - 2))) /
        (δ ^ 2 + β ^ 2 * (((k : ℝ) + (n : ℝ) + 1) * ((k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1))) := by
  obtain ⟨hoff_sq, hsum_sq⟩ := tjc_partner_sq_ident ℓ n k δ β hm hdet
  have hδsq := sq_tjcPartnerDetuning ℓ k δ β hdet
  set m := ((ℓ : ℤ) + k).toNat
  set δ' := tjcPartnerDetuning ℓ k δ β
  set E : ℝ := ((m + n : ℕ) : ℝ) ^ 2
  set off : ℝ := β * Real.sqrt (((m + n : ℕ) : ℝ) ^ 2 - ((m - 1 : ℕ) : ℝ) ^ 2)
  have hpos' : 0 < δ' ^ 2 + off ^ 2 := by rw [hsum_sq]; exact hpos
  have hre := congrArg Complex.re (twoStateLp_evolution_atomicInversion
    (norm_tptEigenLp m n) (norm_tptEigenLp (m - 1) (n + 1)) E δ' off t hpos')
  simp only [Complex.ofReal_re] at hre
  rw [tjcAtomicInversion_apply, tjcFockEvolution_apply, hre, hsum_sq, hδsq, hoff_sq,
    show 2 * Real.sqrt _ * t = 2 * t * Real.sqrt _ by ring]
  congr 1; ring

/-- Initial Fock atomic inversion at `t = 0`: `tjcAtomicInversion ℓ n k δ β 0 = 1`. -/
theorem tjcAtomicInversion_zero (ℓ n : ℕ) (k : ℤ) (δ β : ℝ) :
    tjcAtomicInversion ℓ n k δ β 0 = 1 := by
  rw [tjcAtomicInversion_apply, tjcFockEvolution_zero, tjcInitialFock_apply, inner_sigma3Lp]
  simp [norm_tptEigenLp]

/-- Universal physical bound `|tjcAtomicInversion ℓ n k δ β t| ≤ 1`. -/
theorem abs_tjcAtomicInversion_le_one (ℓ n : ℕ) (k : ℤ) (δ β t : ℝ) :
    |tjcAtomicInversion ℓ n k δ β t| ≤ 1 := by
  rw [tjcAtomicInversion_apply, tjcFockEvolution_apply]; dsimp only
  set m := ((ℓ : ℤ) + k).toNat
  set δ' := tjcPartnerDetuning ℓ k δ β
  set E : ℝ := ((m + n : ℕ) : ℝ) ^ 2
  set off : ℝ := β * Real.sqrt (((m + n : ℕ) : ℝ) ^ 2 - ((m - 1 : ℕ) : ℝ) ^ 2)
  by_cases hpos : 0 < δ' ^ 2 + off ^ 2
  · have hre := congrArg Complex.re (twoStateLp_evolution_atomicInversion
      (norm_tptEigenLp m n) (norm_tptEigenLp (m - 1) (n + 1)) E δ' off t hpos)
    simp only [Complex.ofReal_re] at hre
    rw [hre, abs_div, abs_of_pos hpos, div_le_one hpos]
    have hcos := Real.abs_cos_le_one (2 * Real.sqrt (δ' ^ 2 + off ^ 2) * t)
    rw [abs_le] at hcos ⊢; constructor <;> nlinarith [sq_nonneg δ', sq_nonneg off]
  · have hsum0 : δ' ^ 2 + off ^ 2 = 0 := le_antisymm (not_lt.mp hpos) (by positivity)
    have hδ' : δ' = 0 := by nlinarith [sq_nonneg δ', sq_nonneg off]
    have hoff : off = 0 := by nlinarith [sq_nonneg δ', sq_nonneg off]
    rw [hδ', hoff, twoStateLp_evolution_atomicInversion_zero
      (norm_tptEigenLp m n) (norm_tptEigenLp (m - 1) (n + 1)) E t]
    simp

/-- Generalized Rabi frequency `Ω(ℓ, n, k, δ) = 2 √(δ² + β² (k+n+1)(k+n+2ℓ-1))`
(`\ref{rabi}`, `line 524`). -/
noncomputable def tjcRabiFreq (ℓ n : ℕ) (k : ℤ) (δ β : ℝ) : ℝ :=
  2 * Real.sqrt (δ ^ 2 + β ^ 2 * (((k : ℝ) + (n : ℝ) + 1) *
    ((k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1)))

/-- Defining equality for `tjcRabiFreq`. -/
theorem tjcRabiFreq_def : tjcRabiFreq = fun (ℓ n : ℕ) (k : ℤ) (δ β : ℝ) ↦
    2 * Real.sqrt (δ ^ 2 + β ^ 2 * (((k : ℝ) + (n : ℝ) + 1) *
      ((k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1))) := by
  funext ℓ n k δ β; exact tjcRabiFreq.eq_1 ℓ n k δ β

/-- Pointwise evaluation of `tjcRabiFreq`. -/
@[simp] theorem tjcRabiFreq_apply (ℓ n : ℕ) (k : ℤ) (δ β : ℝ) : tjcRabiFreq ℓ n k δ β =
    2 * Real.sqrt (δ ^ 2 + β ^ 2 * (((k : ℝ) + (n : ℝ) + 1) *
      ((k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1))) :=
  tjcRabiFreq.eq_1 ℓ n k δ β

/-- Identification of `tjcRabiFreq` with the generic two-level `rabiFreq`. -/
theorem tjcRabiFreq_eq_rabiFreq (ℓ n : ℕ) {k : ℤ} (hm : 1 ≤ (ℓ : ℤ) + k) (δ β : ℝ)
    (hdet : 0 ≤ δ ^ 2 + β ^ 2 * (((ℓ : ℝ) + (k : ℝ) - 1) ^ 2 - ((ℓ : ℝ) - 1) ^ 2)) :
    tjcRabiFreq ℓ n k δ β = rabiFreq (tjcPartnerDetuning ℓ k δ β)
      (β * Real.sqrt ((((((ℓ : ℤ) + k).toNat + n : ℕ) : ℝ) ^ 2 -
        ((((ℓ : ℤ) + k).toNat - 1 : ℕ) : ℝ) ^ 2))) := by
  obtain ⟨_, hsum_sq⟩ := tjc_partner_sq_ident ℓ n k δ β hm hdet
  rw [tjcRabiFreq_apply, rabiFreq_def, hsum_sq]

/-- Resonant `k`-partner atomic inversion formula (`δ = 0`, `lines 542–543`). -/
theorem tjcAtomicInversion_resonant (ℓ n : ℕ) {k : ℤ} (hm : 1 ≤ (ℓ : ℤ) + k)
    {β : ℝ} (hβ : β ≠ 0) (t : ℝ) (hk : 0 ≤ (k : ℝ) * ((k : ℝ) + 2 * (ℓ : ℝ) - 2)) :
    tjcAtomicInversion ℓ n k 0 β t =
      (((n + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1) *
          Real.cos (2 * t * Real.sqrt (β ^ 2 * (((k : ℝ) + (n : ℝ) + 1) *
            ((k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1)))) +
        (k : ℝ) * ((k : ℝ) + 2 * (ℓ : ℝ) - 2)) /
        (((k : ℝ) + (n : ℝ) + 1) * ((k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1)) := by
  have h1 : (1 : ℝ) ≤ (ℓ : ℝ) + (k : ℝ) := by exact_mod_cast hm
  have hlin : 0 < 2 * (k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hprod_pos : 0 < ((k : ℝ) + (n : ℝ) + 1) * ((k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1) := by
    have hsplit : ((k : ℝ) + (n : ℝ) + 1) * ((k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1) =
        ((n + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1) +
        (k : ℝ) * ((k : ℝ) + 2 * (ℓ : ℝ) - 2) := by push_cast; ring
    rw [hsplit]; nlinarith [Nat.cast_pos (α := ℝ).mpr (Nat.succ_pos n)]
  have hdet : 0 ≤ (0 : ℝ) ^ 2 + β ^ 2 * (((ℓ : ℝ) + (k : ℝ) - 1) ^ 2 - ((ℓ : ℝ) - 1) ^ 2) := by
    rw [show ((ℓ : ℝ) + (k : ℝ) - 1) ^ 2 - ((ℓ : ℝ) - 1) ^ 2 =
      (k : ℝ) * ((k : ℝ) + 2 * (ℓ : ℝ) - 2) by ring]
    positivity
  have hpos : 0 < (0 : ℝ) ^ 2 + β ^ 2 * (((k : ℝ) + (n : ℝ) + 1) *
      ((k : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1)) := by positivity
  rw [tjcAtomicInversion_eq ℓ n hm 0 β t hdet hpos]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  field_simp [pow_ne_zero 2 hβ, hprod_pos.ne']

/-- Resonant `k = 0, δ = 0` atomic inversion formula (`line 538`):
`W_ℓ^n(t, 0, 0) = cos (2 t √(β² (n + 1)(2ℓ + n - 1)))`. -/
theorem tjcAtomicInversion_resonant_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) {β : ℝ} (hβ : β ≠ 0)
    (t : ℝ) :
    tjcAtomicInversion ℓ n 0 0 β t =
      Real.cos (2 * t * Real.sqrt (β ^ 2 * (((n + 1 : ℕ) : ℝ) *
        (2 * (ℓ : ℝ) + (n : ℝ) - 1)))) := by
  have hm : 1 ≤ (ℓ : ℤ) + 0 := by omega
  have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlin : 2 * (ℓ : ℝ) + (n : ℝ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hden : ((n : ℝ) + 1) * ((n : ℝ) + 2 * (ℓ : ℝ) - 1) ≠ 0 := by
    rw [show (n : ℝ) + 2 * (ℓ : ℝ) - 1 = 2 * (ℓ : ℝ) + (n : ℝ) - 1 by ring]
    exact mul_ne_zero hn1 hlin
  rw [tjcAtomicInversion_resonant ℓ n hm hβ t (by simp)]
  simp only [Int.cast_zero, zero_mul, add_zero, zero_add, mul_zero]; push_cast
  rw [show 2 * (ℓ : ℝ) + (n : ℝ) - 1 = (n : ℝ) + 2 * (ℓ : ℝ) - 1 by ring,
    mul_div_cancel_left₀ _ hden]

/-- Repair of the `cos (2 Ω t)` typo on `line 538`: the resonant `k = 0, δ = 0` atomic
inversion equals `cos (tjcRabiFreq ℓ n 0 0 β * t)`. -/
theorem tjcAtomicInversion_resonant_zero_eq_rabiFreq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) {β : ℝ}
    (hβ : β ≠ 0) (t : ℝ) :
    tjcAtomicInversion ℓ n 0 0 β t = Real.cos (tjcRabiFreq ℓ n 0 0 β * t) := by
  rw [tjcAtomicInversion_resonant_zero hℓ n hβ t, tjcRabiFreq_apply]
  congr 1
  rw [show (0 : ℝ) ^ 2 + β ^ 2 * ((((0 : ℤ) : ℝ) + (n : ℝ) + 1) *
      (((0 : ℤ) : ℝ) + (n : ℝ) + 2 * (ℓ : ℝ) - 1)) =
      β ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * (ℓ : ℝ) + (n : ℝ) - 1)) by push_cast; ring]
  ring

/-- Continuous extension of `tjcRabiFreq` in the excitation number `ν : ℝ` (`line 530`). -/
noncomputable def tjcRabiFreqReal (ℓ : ℕ) (k : ℤ) (δ β ν : ℝ) : ℝ :=
  2 * Real.sqrt (δ ^ 2 + β ^ 2 * (((k : ℝ) + ν + 1) * ((k : ℝ) + ν + 2 * (ℓ : ℝ) - 1)))

/-- Defining equality for `tjcRabiFreqReal`. -/
theorem tjcRabiFreqReal_def : tjcRabiFreqReal = fun (ℓ : ℕ) (k : ℤ) (δ β ν : ℝ) ↦
    2 * Real.sqrt (δ ^ 2 + β ^ 2 * (((k : ℝ) + ν + 1) * ((k : ℝ) + ν + 2 * (ℓ : ℝ) - 1))) := by
  funext ℓ k δ β ν; exact tjcRabiFreqReal.eq_1 ℓ k δ β ν

/-- Pointwise evaluation of `tjcRabiFreqReal`. -/
@[simp] theorem tjcRabiFreqReal_apply (ℓ : ℕ) (k : ℤ) (δ β ν : ℝ) :
    tjcRabiFreqReal ℓ k δ β ν =
      2 * Real.sqrt (δ ^ 2 + β ^ 2 * (((k : ℝ) + ν + 1) *
        ((k : ℝ) + ν + 2 * (ℓ : ℝ) - 1))) :=
  tjcRabiFreqReal.eq_1 ℓ k δ β ν

/-- Consistency `tjcRabiFreq ℓ n k δ β = tjcRabiFreqReal ℓ k δ β n`. -/
theorem tjcRabiFreq_eq_tjcRabiFreqReal (ℓ n : ℕ) (k : ℤ) (δ β : ℝ) :
    tjcRabiFreq ℓ n k δ β = tjcRabiFreqReal ℓ k δ β n := by
  rw [tjcRabiFreq_apply, tjcRabiFreqReal_apply]

/-- Derivative `dΩ/dn = 2 β² (ℓ + k + ν) / √(δ² + β² (k+ν+1)(k+ν+2ℓ-1))`. -/
noncomputable def tjcRabiFreqDeriv (ℓ : ℕ) (k : ℤ) (δ β ν : ℝ) : ℝ :=
  2 * β ^ 2 * ((ℓ : ℝ) + (k : ℝ) + ν) /
    Real.sqrt (δ ^ 2 + β ^ 2 * (((k : ℝ) + ν + 1) * ((k : ℝ) + ν + 2 * (ℓ : ℝ) - 1)))

/-- Defining equality for `tjcRabiFreqDeriv`. -/
theorem tjcRabiFreqDeriv_def : tjcRabiFreqDeriv = fun (ℓ : ℕ) (k : ℤ) (δ β ν : ℝ) ↦
    2 * β ^ 2 * ((ℓ : ℝ) + (k : ℝ) + ν) /
      Real.sqrt (δ ^ 2 + β ^ 2 * (((k : ℝ) + ν + 1) * ((k : ℝ) + ν + 2 * (ℓ : ℝ) - 1))) := by
  funext ℓ k δ β ν; exact tjcRabiFreqDeriv.eq_1 ℓ k δ β ν

/-- Pointwise evaluation of `tjcRabiFreqDeriv`. -/
@[simp] theorem tjcRabiFreqDeriv_apply (ℓ : ℕ) (k : ℤ) (δ β ν : ℝ) :
    tjcRabiFreqDeriv ℓ k δ β ν = 2 * β ^ 2 * ((ℓ : ℝ) + (k : ℝ) + ν) /
      Real.sqrt (δ ^ 2 + β ^ 2 * (((k : ℝ) + ν + 1) * ((k : ℝ) + ν + 2 * (ℓ : ℝ) - 1))) :=
  tjcRabiFreqDeriv.eq_1 ℓ k δ β ν

/-- Exact derivative `HasDerivAt (tjcRabiFreqReal ℓ k δ β) (tjcRabiFreqDeriv ℓ k δ β ν) ν`. -/
theorem hasDerivAt_tjcRabiFreqReal (ℓ : ℕ) (k : ℤ) (δ β ν : ℝ)
    (hpos : 0 < δ ^ 2 + β ^ 2 * (((k : ℝ) + ν + 1) * ((k : ℝ) + ν + 2 * (ℓ : ℝ) - 1))) :
    HasDerivAt (tjcRabiFreqReal ℓ k δ β) (tjcRabiFreqDeriv ℓ k δ β ν) ν := by
  set g : ℝ → ℝ := fun x ↦
    δ ^ 2 + β ^ 2 * (((k : ℝ) + x + 1) * ((k : ℝ) + x + 2 * (ℓ : ℝ) - 1))
  have hg : HasDerivAt g (2 * β ^ 2 * ((ℓ : ℝ) + (k : ℝ) + ν)) ν := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (k : ℝ) + x + 1) 1 ν := by
      simpa using ((hasDerivAt_id ν).const_add (k : ℝ)).add_const (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ (k : ℝ) + x + 2 * (ℓ : ℝ) - 1) 1 ν := by
      simpa using (((hasDerivAt_id ν).const_add (k : ℝ)).add_const (2 * (ℓ : ℝ))).sub_const 1
    exact (((h1.mul h2).const_mul (β ^ 2)).const_add (δ ^ 2)).congr_deriv (by ring)
  rw [tjcRabiFreqReal_def, tjcRabiFreqDeriv_apply]
  refine ((hg.sqrt hpos.ne').const_mul 2).congr_deriv ?_
  have hs : Real.sqrt (g ν) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [g] at hs ⊢; field_simp [hs]

/-- Classical oscillation period `T_cl = 2π / Ω(ℓ, n̄, k, δ)` (`lines 528–535`). -/
noncomputable def tjcClassicalTime (ℓ : ℕ) (k : ℤ) (z : ℂ) (δ β : ℝ) : ℝ :=
  classicalTime (tjcRabiFreqReal ℓ k δ β (tptMeanExcitation ((ℓ : ℤ) + k).toNat z))

/-- Defining equality for `tjcClassicalTime`. -/
theorem tjcClassicalTime_def : tjcClassicalTime = fun (ℓ : ℕ) (k : ℤ) (z : ℂ) (δ β : ℝ) ↦
    classicalTime (tjcRabiFreqReal ℓ k δ β (tptMeanExcitation ((ℓ : ℤ) + k).toNat z)) := by
  funext ℓ k z δ β; exact tjcClassicalTime.eq_1 ℓ k z δ β

/-- Pointwise evaluation of `tjcClassicalTime`. -/
@[simp] theorem tjcClassicalTime_apply (ℓ : ℕ) (k : ℤ) (z : ℂ) (δ β : ℝ) :
    tjcClassicalTime ℓ k z δ β =
      classicalTime (tjcRabiFreqReal ℓ k δ β (tptMeanExcitation ((ℓ : ℤ) + k).toNat z)) :=
  tjcClassicalTime.eq_1 ℓ k z δ β

/-- Simplified formula `T_cl = π / √(δ² + β² (k+n̄+1)(k+n̄+2ℓ-1))`. -/
theorem tjcClassicalTime_eq (ℓ : ℕ) (k : ℤ) (z : ℂ) (δ β : ℝ) :
    let nbar := tptMeanExcitation ((ℓ : ℤ) + k).toNat z
    tjcClassicalTime ℓ k z δ β = Real.pi / Real.sqrt (δ ^ 2 + β ^ 2 *
      (((k : ℝ) + nbar + 1) * ((k : ℝ) + nbar + 2 * (ℓ : ℝ) - 1))) := by
  rw [tjcClassicalTime_apply, classicalTime_def, tjcRabiFreqReal_apply]; ring

/-- Quantum revival time `T_rev = 2π / (dΩ/dn)|_{n̄}` (`lines 528–535`). -/
noncomputable def tjcRevivalTime (ℓ : ℕ) (k : ℤ) (z : ℂ) (δ β : ℝ) : ℝ :=
  revivalTime (tjcRabiFreqDeriv ℓ k δ β (tptMeanExcitation ((ℓ : ℤ) + k).toNat z))

/-- Defining equality for `tjcRevivalTime`. -/
theorem tjcRevivalTime_def : tjcRevivalTime = fun (ℓ : ℕ) (k : ℤ) (z : ℂ) (δ β : ℝ) ↦
    revivalTime (tjcRabiFreqDeriv ℓ k δ β (tptMeanExcitation ((ℓ : ℤ) + k).toNat z)) := by
  funext ℓ k z δ β; exact tjcRevivalTime.eq_1 ℓ k z δ β

/-- Pointwise evaluation of `tjcRevivalTime`. -/
@[simp] theorem tjcRevivalTime_apply (ℓ : ℕ) (k : ℤ) (z : ℂ) (δ β : ℝ) :
    tjcRevivalTime ℓ k z δ β =
      revivalTime (tjcRabiFreqDeriv ℓ k δ β (tptMeanExcitation ((ℓ : ℤ) + k).toNat z)) :=
  tjcRevivalTime.eq_1 ℓ k z δ β

/-- Characterization `tjcRevivalTime = revivalTime (deriv (tjcRabiFreqReal ...) n̄)`. -/
theorem tjcRevivalTime_eq_deriv (ℓ : ℕ) (k : ℤ) (z : ℂ) (δ β : ℝ)
    (hpos : 0 < δ ^ 2 + β ^ 2 * (((k : ℝ) + tptMeanExcitation ((ℓ : ℤ) + k).toNat z + 1) *
      ((k : ℝ) + tptMeanExcitation ((ℓ : ℤ) + k).toNat z + 2 * (ℓ : ℝ) - 1))) :
    tjcRevivalTime ℓ k z δ β =
      revivalTime (deriv (tjcRabiFreqReal ℓ k δ β)
        (tptMeanExcitation ((ℓ : ℤ) + k).toNat z)) := by
  rw [tjcRevivalTime_apply, (hasDerivAt_tjcRabiFreqReal ℓ k δ β _ hpos).deriv]

/-- Closed-form revival time `T_rev = π √(...) / (β² (ℓ + k + n̄))`. -/
theorem tjcRevivalTime_eq (ℓ : ℕ) (k : ℤ) (z : ℂ) (δ β : ℝ) :
    let nbar := tptMeanExcitation ((ℓ : ℤ) + k).toNat z
    tjcRevivalTime ℓ k z δ β = Real.pi * Real.sqrt (δ ^ 2 + β ^ 2 *
      (((k : ℝ) + nbar + 1) * ((k : ℝ) + nbar + 2 * (ℓ : ℝ) - 1))) /
        (β ^ 2 * ((ℓ : ℝ) + (k : ℝ) + nbar)) := by
  intro nbar
  rw [tjcRevivalTime_apply, revivalTime_def, tjcRabiFreqDeriv_apply, div_div_eq_mul_div,
    show 2 * β ^ 2 * ((ℓ : ℝ) + (k : ℝ) + nbar) = 2 * (β ^ 2 * ((ℓ : ℝ) + (k : ℝ) + nbar)) by
      ring,
    mul_assoc 2 Real.pi, mul_div_mul_left _ _ two_ne_zero]

/-! ### 3. Coherent-State Time Evolution and Atomic Inversion -/

/-- Barut–Girardello coherent initial state `Ψ_ℓ^{tPT} = (ψ_ℓ^{tPT}, 0)` (`\ref{coht}`). -/
noncomputable def tjcCoherentInitial (ℓ : ℕ) (z : ℂ) :
    WithLp 2 (Lp ℂ 2 tptMeasure × Lp ℂ 2 tptMeasure) :=
  WithLp.toLp 2 (tptCoherentState ℓ z, 0)

/-- Defining equality for `tjcCoherentInitial`. -/
theorem tjcCoherentInitial_def : tjcCoherentInitial = fun (ℓ : ℕ) (z : ℂ) ↦
    WithLp.toLp 2 (tptCoherentState ℓ z, (0 : Lp ℂ 2 tptMeasure)) := by
  funext ℓ z; exact tjcCoherentInitial.eq_1 ℓ z

/-- Pointwise evaluation of `tjcCoherentInitial`. -/
@[simp] theorem tjcCoherentInitial_apply (ℓ : ℕ) (z : ℂ) :
    tjcCoherentInitial ℓ z = WithLp.toLp 2 (tptCoherentState ℓ z, (0 : Lp ℂ 2 tptMeasure)) :=
  tjcCoherentInitial.eq_1 ℓ z

private noncomputable def inlLpCLM :
    Lp ℂ 2 tptMeasure →L[ℂ] WithLp 2 (Lp ℂ 2 tptMeasure × Lp ℂ 2 tptMeasure) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (u, 0)
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext <;> simp
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext <;> simp }
    1 (fun u ↦ by
      have h1 : inner ℂ (WithLp.toLp 2 (u, (0 : Lp ℂ 2 tptMeasure)))
          (WithLp.toLp 2 (u, (0 : Lp ℂ 2 tptMeasure))) = inner ℂ u u := by
        rw [WithLp.prod_inner_apply]; simp
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      have hsq : ‖WithLp.toLp 2 (u, (0 : Lp ℂ 2 tptMeasure))‖ ^ 2 = ‖u‖ ^ 2 := by
        exact_mod_cast congrArg Complex.re h1
      have hnorm : ‖WithLp.toLp 2 (u, (0 : Lp ℂ 2 tptMeasure))‖ = ‖u‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (u, (0 : Lp ℂ 2 tptMeasure))), norm_nonneg u]
      simp [hnorm])

/-- Unconditional series expansion of the coherent initial state (`\ref{coht}`, `line 560`). -/
theorem hasSum_tjcCoherentInitial {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ tptCoherentCoeff ℓ z n • tjcInitialFock ℓ n)
      (tjcCoherentInitial ℓ z) := by
  have h := (hasSum_tptCoherentState hℓ z).mapL inlLpCLM
  simpa [inlLpCLM, tjcInitialFock_apply, tjcCoherentInitial_apply] using h

/-- Time evolution `Ψ_{ℓ+k}^C(t) = ∑' n, C_{ℓ+k}^n(z) Ψ_{ℓ+k}^n(t)` of the `k`-partner
Barut–Girardello coherent state (`line 570`). -/
noncomputable def tjcCoherentEvolution (ℓ : ℕ) (k : ℤ) (z : ℂ) (δ β t : ℝ) :
    WithLp 2 (Lp ℂ 2 tptMeasure × Lp ℂ 2 tptMeasure) :=
  ∑' n : ℕ, tptCoherentCoeff ((ℓ : ℤ) + k).toNat z n • tjcFockEvolution ℓ n k δ β t

/-- Defining equality for `tjcCoherentEvolution`. -/
theorem tjcCoherentEvolution_def :
    tjcCoherentEvolution = fun (ℓ : ℕ) (k : ℤ) (z : ℂ) (δ β t : ℝ) ↦
      ∑' n : ℕ, tptCoherentCoeff ((ℓ : ℤ) + k).toNat z n • tjcFockEvolution ℓ n k δ β t := by
  funext ℓ k z δ β t; exact tjcCoherentEvolution.eq_1 ℓ k z δ β t

/-- Series expansion of `tjcCoherentEvolution`. -/
@[simp] theorem tjcCoherentEvolution_apply (ℓ : ℕ) (k : ℤ) (z : ℂ) (δ β t : ℝ) :
    tjcCoherentEvolution ℓ k z δ β t =
      ∑' n : ℕ, tptCoherentCoeff ((ℓ : ℤ) + k).toNat z n • tjcFockEvolution ℓ n k δ β t :=
  tjcCoherentEvolution.eq_1 ℓ k z δ β t

/-- Orthonormality of the evolved Fock states `n ↦ tjcFockEvolution ℓ n k δ β t`. -/
theorem orthonormal_tjcFockEvolution (ℓ : ℕ) (k : ℤ) (δ β t : ℝ) :
    Orthonormal ℂ (fun n : ℕ ↦ tjcFockEvolution ℓ n k δ β t) := by
  rw [orthonormal_iff_ite]; intro m n
  rw [tjcFockEvolution_apply, tjcFockEvolution_apply, inner_twoStateLp_tptEigenLp]
  split_ifs with h
  · subst h
    simp only [RCLike.star_def, Complex.conj_mul']
    exact_mod_cast norm_sq_twoStateEvolution _ _ _ _
  · rfl

/-- `σ₃`-orthogonality across distinct excitation sectors: `⟪Ψ(n), σ₃ Ψ(n')⟫ = 0` for
`n ≠ n'`. -/
theorem sigma3Lp_tjcFockEvolution_inner_eq_zero (ℓ : ℕ) (k : ℤ) (δ β t : ℝ) {n n' : ℕ}
    (hne : n ≠ n') :
    inner ℂ (tjcFockEvolution ℓ n k δ β t)
        (sigma3Lp _ _ (tjcFockEvolution ℓ n' k δ β t)) = 0 := by
  rw [tjcFockEvolution_apply, tjcFockEvolution_apply, twoStateLp_apply, twoStateLp_apply,
    sigma3Lp_apply, WithLp.prod_inner_apply]
  simp [inner_smul_left, inner_smul_right, inner_tptEigenLp, hne]

private noncomputable def tjcCoherentSeq {m : ℕ} (hm : 1 ≤ m) (z : ℂ) : ℓ²(ℕ, ℂ) :=
  ⟨tptCoherentCoeff m z, (memℓp_gen_iff (by norm_num)).mpr (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (hasSum_norm_sq_tptCoherentCoeff hm z).summable)⟩

/-- Unconditional convergence of `tjcCoherentEvolution`. -/
theorem hasSum_tjcCoherentEvolution {ℓ : ℕ} {k : ℤ} (hm : 1 ≤ (ℓ : ℤ) + k)
    (z : ℂ) (δ β t : ℝ) :
    HasSum (fun n : ℕ ↦ tptCoherentCoeff ((ℓ : ℤ) + k).toNat z n • tjcFockEvolution ℓ n k δ β t)
      (tjcCoherentEvolution ℓ k z δ β t) := by
  have hm1 : 1 ≤ ((ℓ : ℤ) + k).toNat := by omega
  have hsum := (orthonormal_tjcFockEvolution ℓ k δ β t).orthogonalFamily.summable_of_lp
    (tjcCoherentSeq hm1 z)
  rw [tjcCoherentEvolution_apply]
  simpa [tjcCoherentSeq, LinearIsometry.toSpanSingleton_apply] using hsum.hasSum

/-- Initial value at `t = 0`: `tjcCoherentEvolution ℓ k z δ β 0 = tjcCoherentInitial (ℓ+k) z`. -/
theorem tjcCoherentEvolution_zero {ℓ : ℕ} {k : ℤ} (hm : 1 ≤ (ℓ : ℤ) + k) (z : ℂ) (δ β : ℝ) :
    tjcCoherentEvolution ℓ k z δ β 0 = tjcCoherentInitial ((ℓ : ℤ) + k).toNat z := by
  have hm1 : 1 ≤ ((ℓ : ℤ) + k).toNat := by omega
  refine (hasSum_tjcCoherentEvolution hm z δ β 0).unique ?_
  simpa [tjcFockEvolution_zero] using hasSum_tjcCoherentInitial hm1 z

/-- Unit norm `‖tjcCoherentEvolution ℓ k z δ β t‖ = 1`. -/
theorem norm_tjcCoherentEvolution {ℓ : ℕ} {k : ℤ} (hm : 1 ≤ (ℓ : ℤ) + k)
    (z : ℂ) (δ β t : ℝ) : ‖tjcCoherentEvolution ℓ k z δ β t‖ = 1 := by
  have hm1 : 1 ≤ ((ℓ : ℤ) + k).toNat := by omega
  have hV := (orthonormal_tjcFockEvolution ℓ k δ β t).orthogonalFamily
  have hlin : hV.linearIsometry (tjcCoherentSeq hm1 z) = tjcCoherentEvolution ℓ k z δ β t := by
    simp [OrthogonalFamily.linearIsometry_apply, tjcCoherentSeq,
      LinearIsometry.toSpanSingleton_apply]
  have hsq : ‖tjcCoherentEvolution ℓ k z δ β t‖ ^ 2 = 1 := by
    rw [← hlin, hV.linearIsometry.norm_map]
    have hl := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (tjcCoherentSeq hm1 z)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hl
    exact hl.unique (hasSum_norm_sq_tptCoherentCoeff hm1 z)
  nlinarith [norm_nonneg (tjcCoherentEvolution ℓ k z δ β t)]

private noncomputable def sigma3LpCLM (E F : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  LinearMap.mkContinuous (sigma3Lp E F) 1 (fun p ↦ by
    have h1 : inner ℂ (sigma3Lp E F p) (sigma3Lp E F p) = inner ℂ p p := by
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, sigma3Lp_def]; simp
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have hsq : ‖sigma3Lp E F p‖ ^ 2 = ‖p‖ ^ 2 := by exact_mod_cast congrArg Complex.re h1
    have hnorm : ‖sigma3Lp E F p‖ = ‖p‖ := by
      nlinarith [norm_nonneg (sigma3Lp E F p), norm_nonneg p]
    simp [hnorm])

private lemma hasSum_inner_clm_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {v : ℕ → E} (hv : Orthonormal ℂ v) {c : ℕ → ℂ}
    (hc : Summable (fun n ↦ ‖c n‖ ^ 2)) {T : E →L[ℂ] E}
    (hT : ∀ m n, m ≠ n → inner ℂ (v m) (T (v n)) = 0) {ψ : E}
    (hψ : HasSum (fun n ↦ c n • v n) ψ) :
    HasSum (fun n ↦ ‖c n‖ ^ 2 * (inner ℂ (v n) (T (v n))).re) (inner ℂ ψ (T ψ)).re := by
  have hs : Summable (fun n ↦ ‖c n‖ ^ 2 * (inner ℂ (v n) (T (v n))).re) := by
    refine Summable.of_norm_bounded (hc.mul_left ‖T‖) fun n ↦ ?_
    have hbd : |(inner ℂ (v n) (T (v n))).re| ≤ ‖T‖ := by
      have h1 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (v n) (T (v n)))
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (T.le_opNorm (v n)) (norm_nonneg _))
      rwa [hv.norm_eq_one n, mul_one, one_mul] at h2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm ‖T‖]
    exact mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
  have ht1 := hs.hasSum.tendsto_sum_nat
  have hcont : Continuous (fun x : E ↦ (inner ℂ x (T x)).re) :=
    Complex.continuous_re.comp (continuous_id.inner T.continuous)
  have ht2 : Tendsto (fun N ↦ (inner ℂ (∑ n ∈ Finset.range N, c n • v n)
      (T (∑ n ∈ Finset.range N, c n • v n))).re) atTop (𝓝 (inner ℂ ψ (T ψ)).re) :=
    (hcont.tendsto ψ).comp hψ.tendsto_sum_nat
  have heq : (fun N ↦ (inner ℂ (∑ n ∈ Finset.range N, c n • v n)
      (T (∑ n ∈ Finset.range N, c n • v n))).re) =
      fun N ↦ ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * (inner ℂ (v n) (T (v n))).re := by
    funext N
    have hinner : inner ℂ (∑ m ∈ Finset.range N, c m • v m)
        (T (∑ n ∈ Finset.range N, c n • v n)) =
        ∑ n ∈ Finset.range N, ((‖c n‖ ^ 2 : ℝ) : ℂ) * inner ℂ (v n) (T (v n)) := by
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [inner_sum, Finset.sum_eq_single m]
      · rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
          Complex.conj_mul', Complex.ofReal_pow]
      · intro n _ hnm; rw [map_smul, inner_smul_left, inner_smul_right, hT m n hnm.symm]; simp
      · intro hm'; exact absurd hm hm'
    rw [hinner, Complex.re_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Complex.re_ofReal_mul]
  rw [heq] at ht2
  rw [← tendsto_nhds_unique ht1 ht2]; exact hs.hasSum

/-- Series convergence of coherent atomic inversion (`\ref{wa}`, `line 574`):
`∑_{n=0}^∞ |C_{ℓ+k}^n(z)|^2 W_ℓ^n(t, k, δ) = ⟨Ψ_{ℓ+k}^C(t) | σ₃ | Ψ_{ℓ+k}^C(t)⟩.re`. -/
theorem hasSum_tjcCoherentInversion {ℓ : ℕ} {k : ℤ} (hm : 1 ≤ (ℓ : ℤ) + k)
    (z : ℂ) (δ β t : ℝ) :
    HasSum (fun n : ℕ ↦ ‖tptCoherentCoeff ((ℓ : ℤ) + k).toNat z n‖ ^ 2 *
        tjcAtomicInversion ℓ n k δ β t)
      (inner ℂ (tjcCoherentEvolution ℓ k z δ β t)
        (sigma3Lp _ _ (tjcCoherentEvolution ℓ k z δ β t))).re := by
  have hm1 : 1 ≤ ((ℓ : ℤ) + k).toNat := by omega
  have hres := hasSum_inner_clm_of_orthonormal (orthonormal_tjcFockEvolution ℓ k δ β t)
    (hasSum_norm_sq_tptCoherentCoeff hm1 z).summable
    (T := sigma3LpCLM (Lp ℂ 2 tptMeasure) (Lp ℂ 2 tptMeasure))
    (fun m n hmn ↦ sigma3Lp_tjcFockEvolution_inner_eq_zero ℓ k δ β t hmn)
    (hasSum_tjcCoherentEvolution hm z δ β t)
  simpa [sigma3LpCLM, tjcAtomicInversion_apply] using hres

/-- Coherent-state atomic inversion `W_ℓ^C(t, k, δ) = ∑' n, |C_{ℓ+k}^n(z)|^2 W_ℓ^n(t, k, δ)`
(`\ref{wa}`, `line 574`). -/
noncomputable def tjcCoherentInversion (ℓ : ℕ) (k : ℤ) (z : ℂ) (δ β t : ℝ) : ℝ :=
  ∑' n : ℕ, ‖tptCoherentCoeff ((ℓ : ℤ) + k).toNat z n‖ ^ 2 * tjcAtomicInversion ℓ n k δ β t

/-- Defining equality for `tjcCoherentInversion`. -/
theorem tjcCoherentInversion_def :
    tjcCoherentInversion = fun (ℓ : ℕ) (k : ℤ) (z : ℂ) (δ β t : ℝ) ↦
      ∑' n : ℕ, ‖tptCoherentCoeff ((ℓ : ℤ) + k).toNat z n‖ ^ 2 *
        tjcAtomicInversion ℓ n k δ β t := by
  funext ℓ k z δ β t; exact tjcCoherentInversion.eq_1 ℓ k z δ β t

/-- Series evaluation of `tjcCoherentInversion`. -/
@[simp] theorem tjcCoherentInversion_apply (ℓ : ℕ) (k : ℤ) (z : ℂ) (δ β t : ℝ) :
    tjcCoherentInversion ℓ k z δ β t =
      ∑' n : ℕ, ‖tptCoherentCoeff ((ℓ : ℤ) + k).toNat z n‖ ^ 2 *
        tjcAtomicInversion ℓ n k δ β t :=
  tjcCoherentInversion.eq_1 ℓ k z δ β t

/-- Exact inner-product identity `W_ℓ^C(t, k, δ) = ⟨Ψ_{ℓ+k}^C(t) | σ₃ | Ψ_{ℓ+k}^C(t)⟩.re`
(`\ref{wa}`). -/
theorem tjcCoherentInversion_eq_inner {ℓ : ℕ} {k : ℤ} (hm : 1 ≤ (ℓ : ℤ) + k)
    (z : ℂ) (δ β t : ℝ) :
    tjcCoherentInversion ℓ k z δ β t =
      (inner ℂ (tjcCoherentEvolution ℓ k z δ β t)
        (sigma3Lp _ _ (tjcCoherentEvolution ℓ k z δ β t))).re := by
  rw [tjcCoherentInversion_apply]; exact (hasSum_tjcCoherentInversion hm z δ β t).tsum_eq

/-- Initial value at `t = 0`: `tjcCoherentInversion ℓ k z δ β 0 = 1`. -/
theorem tjcCoherentInversion_zero {ℓ : ℕ} {k : ℤ} (hm : 1 ≤ (ℓ : ℤ) + k) (z : ℂ) (δ β : ℝ) :
    tjcCoherentInversion ℓ k z δ β 0 = 1 := by
  have hm1 : 1 ≤ ((ℓ : ℤ) + k).toNat := by omega
  rw [tjcCoherentInversion_eq_inner hm, tjcCoherentEvolution_zero hm, tjcCoherentInitial_apply,
    inner_sigma3Lp, Complex.ofReal_re]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  rw [norm_tptCoherentState hm1 z, one_pow]

/-- Universal physical bound `|tjcCoherentInversion ℓ k z δ β t| ≤ 1`. -/
theorem abs_tjcCoherentInversion_le_one {ℓ : ℕ} {k : ℤ} (hm : 1 ≤ (ℓ : ℤ) + k)
    (z : ℂ) (δ β t : ℝ) : |tjcCoherentInversion ℓ k z δ β t| ≤ 1 := by
  rw [tjcCoherentInversion_eq_inner hm, inner_sigma3Lp, Complex.ofReal_re]
  have h1 : inner ℂ (tjcCoherentEvolution ℓ k z δ β t) (tjcCoherentEvolution ℓ k z δ β t) =
      (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, norm_tjcCoherentEvolution hm]; norm_num
  rw [WithLp.prod_inner_apply, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have hsum : ‖(WithLp.ofLp (tjcCoherentEvolution ℓ k z δ β t)).1‖ ^ 2 +
      ‖(WithLp.ofLp (tjcCoherentEvolution ℓ k z δ β t)).2‖ ^ 2 = 1 :=
    by exact_mod_cast congrArg Complex.re h1
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖(WithLp.ofLp (tjcCoherentEvolution ℓ k z δ β t)).1‖,
    sq_nonneg ‖(WithLp.ofLp (tjcCoherentEvolution ℓ k z δ β t)).2‖]

end Papers.arxiv_2610_39401
