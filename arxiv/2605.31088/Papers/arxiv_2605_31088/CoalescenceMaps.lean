module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Bou-Rabee, Sonja Cox, Roy Schieven,
   "On couplings for kinetic Langevin diffusions", arXiv:2605.31088v1,
   https://arxiv.org/abs/2605.31088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Papers.arxiv_2605_31088.DiffeoBounds
public import Papers.arxiv_2605_31088.OBABOScheme
public import Papers.arxiv_2605_31088.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Trajectory-Based Coalescence Maps for the OBABO Scheme

Formalization of the trajectory-based coalescence map construction, total variation bounds, and
Kullback–Leibler divergence bound in Sections 3.2–3.3 of `arXiv:2605.31088` (*On couplings for
kinetic Langevin diffusions* by Nawaf Bou-Rabee, Sonja Cox, and Roy Schieven) under standard Lean
axioms.

## Main declarations

* `trajectoryCoalescenceMapStep`, `trajectoryCoalescenceMap`: explicit step increments and full
  $n$-step coalescence map $\Psi^n_{z, \tilde z}$ parameterized by a deterministic difference
  trajectory $y = (y_0, \dots, y_n)$ with $y_0 = \tilde z - z$ and $y_n = 0$.
* `trajectoryCoalescenceMap_recursive`, `isCoalescenceMap_trajectoryCoalescenceMap`,
  `eq_trajectoryCoalescenceMap`, `existsUnique_coalescenceMap_of_trajectory`: stepwise recursive
  relation, coalescence property, and existence/uniqueness (Lemma/Definition 3.9).
* `trajectoryCoalescenceMap_inv`, `trajectoryCoalescenceMap_bijective`: explicit inversion by
  reversing $(z, \tilde z)$ and negating $y$ (Lemma 3.10).
* `trajectoryCoalescenceMap_step_posPart`, `trajectoryCoalescenceMap_step_velPart`,
  `trajectoryCoalescenceMap_step_posPart_coupled`,
  `trajectoryCoalescenceMap_step_velPart_coupled`: closed-form position and velocity component
  formulas for $\Psi^n_{z, \tilde z}$.
* `trajectoryCoalescenceMap_diffeo`: $C^1$ diffeomorphism property and unit-lower-triangular
  Jacobian structure with vanishing trace defect and unit determinant (Lemma 3.11).
* `dTV_obaboLaw_le_trajectoryCoalescenceMap_lintegral`,
  `dTV_obaboLaw_le_trajectoryCoalescenceMap`: unconditional Lebesgue-integral and Bochner-integral
  $L^2$ total variation upper bounds (Corollary 3.12).
* `klDiv_obaboLaw_le_trajectoryCoalescenceMap`: Kullback–Leibler divergence upper bound for
  trajectory-based coalescence maps (Remark 3.17).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_31088

/-! ### 1. Trajectory-Based Coalescence Map Construction and Inversion -/

section TrajectoryCoalescenceMap

/-- Explicit $k$-th $2d$-dimensional noise step of the trajectory-based coalescence map associated
with initial state $z$ and difference trajectory $y = (y_0, \dots, y_n)$. -/
def trajectoryCoalescenceMapStep {d n : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (z : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d)
    (ξ : NoiseSpace d n) (k : Fin n) : PhaseSpace d :=
  let zk := obaboMultiStep gradU γ h k.1 z (noisePrefix k.1 (Nat.le_of_lt k.2) ξ)
  let zk1 := obaboMultiStep gradU γ h (k.1 + 1) z (noisePrefix (k.1 + 1) k.2 ξ)
  let zTildeK := zk + y k.castSucc
  let zTildeK1 := zk1 + y k.succ
  let dgk := gradU (posPart zTildeK) - gradU (posPart zk)
  let dgk1 := gradU (posPart zTildeK1) - gradU (posPart zk1)
  noiseStep ξ k + (obaboLInv d γ h).toEuclideanLin
    (y k.succ - (obaboA d γ h).toEuclideanLin (y k.castSucc) +
      (h / 2) • mkPhase (h • dgk) (Real.exp (-γ * h / 2) • (dgk + dgk1)))

theorem trajectoryCoalescenceMapStep_def {d n : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (z : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d)
    (ξ : NoiseSpace d n) (k : Fin n) :
    trajectoryCoalescenceMapStep gradU γ h z y ξ k =
      let zk := obaboMultiStep gradU γ h k.1 z (noisePrefix k.1 (Nat.le_of_lt k.2) ξ)
      let zk1 := obaboMultiStep gradU γ h (k.1 + 1) z (noisePrefix (k.1 + 1) k.2 ξ)
      let zTildeK := zk + y k.castSucc
      let zTildeK1 := zk1 + y k.succ
      let dgk := gradU (posPart zTildeK) - gradU (posPart zk)
      let dgk1 := gradU (posPart zTildeK1) - gradU (posPart zk1)
      noiseStep ξ k + (obaboLInv d γ h).toEuclideanLin
        (y k.succ - (obaboA d γ h).toEuclideanLin (y k.castSucc) +
          (h / 2) • mkPhase (h • dgk) (Real.exp (-γ * h / 2) • (dgk + dgk1))) := by rfl

/-- Explicit coalescence map $\Psi^n_{z, \tilde z}$ determined by a difference trajectory
$y = (y_0, \dots, y_n)$ with $y_0 = \tilde z - z$ and $y_n = 0$. -/
def trajectoryCoalescenceMap {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (z _zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (ξ : NoiseSpace d n) : NoiseSpace d n :=
  ofNoiseSteps (trajectoryCoalescenceMapStep gradU γ h z y ξ)

theorem trajectoryCoalescenceMap_def {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (ξ : NoiseSpace d n) :
    trajectoryCoalescenceMap gradU γ h n z zTilde y ξ =
      ofNoiseSteps (trajectoryCoalescenceMapStep gradU γ h z y ξ) := by rfl

@[simp] theorem trajectoryCoalescenceMap_step_eq {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (ξ : NoiseSpace d n) (k : Fin n) :
    noiseStep (trajectoryCoalescenceMap gradU γ h n z zTilde y ξ) k =
      trajectoryCoalescenceMapStep gradU γ h z y ξ k := by
  exact noiseStep_ofNoiseSteps _ k

@[simp] theorem trajectoryCoalescenceMap_apply {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (ξ : NoiseSpace d n)
    (p : Fin n × (Fin d ⊕ Fin d)) :
    trajectoryCoalescenceMap gradU γ h n z zTilde y ξ p =
      trajectoryCoalescenceMapStep gradU γ h z y ξ p.1 p.2 := by rfl

private lemma trajectoryCoalescenceMap_eq_comp_step {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (z zTilde : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d) :
    trajectoryCoalescenceMap gradU γ h n z zTilde y =
      ofNoiseStepsCLM d n ∘
        fun (ξ : NoiseSpace d n) (k : Fin n) ↦
          trajectoryCoalescenceMapStep gradU γ h z y ξ k := by
  ext ξ p
  rw [Function.comp_apply, ofNoiseStepsCLM_apply, trajectoryCoalescenceMap_def]

/-- Recursive trajectory relation satisfied by `trajectoryCoalescenceMap` for all
$k \in \{0, \dots, n\}$. -/
theorem trajectoryCoalescenceMap_recursive {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (hy0 : y 0 = zTilde - z)
    (ξ : NoiseSpace d n) (k : Fin (n + 1)) :
    obaboMultiStep gradU γ h k.1 zTilde
        (noisePrefix k.1 (Nat.lt_succ_iff.mp k.2)
          (trajectoryCoalescenceMap gradU γ h n z zTilde y ξ)) =
      obaboMultiStep gradU γ h k.1 z
        (noisePrefix k.1 (Nat.lt_succ_iff.mp k.2) ξ) + y k := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero =>
    simp only [obaboMultiStep_zero]
    have h0 : (⟨0, hm⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, hy0]; abel
  | succ m ih =>
    have hm_lt : m < n := by omega
    have hm_le : m ≤ n := Nat.le_of_lt hm_lt
    have hm1_le : m + 1 ≤ n := hm_lt
    let ζ := trajectoryCoalescenceMap gradU γ h n z zTilde y ξ
    let kFin : Fin n := ⟨m, hm_lt⟩
    let zk := obaboMultiStep gradU γ h m z (noisePrefix m hm_le ξ)
    let zk1 := obaboMultiStep gradU γ h (m + 1) z (noisePrefix (m + 1) hm1_le ξ)
    let zTildeK := obaboMultiStep gradU γ h m zTilde (noisePrefix m hm_le ζ)
    let dgk := gradU (posPart (zk + y kFin.castSucc)) - gradU (posPart zk)
    let dgk1 := gradU (posPart (zk1 + y kFin.succ)) - gradU (posPart zk1)
    have hih : zTildeK = zk + y kFin.castSucc := ih (Nat.lt_trans (Nat.lt_succ_self m) hm)
    have hζ_step : noiseStep ζ kFin =
        noiseStep ξ kFin + (obaboLInv d γ h).toEuclideanLin
          (y kFin.succ - (obaboA d γ h).toEuclideanLin (y kFin.castSucc) +
            (h / 2) • mkPhase (h • dgk) (Real.exp (-γ * h / 2) • (dgk + dgk1))) := by
      dsimp only [ζ]
      rw [trajectoryCoalescenceMap_step_eq, trajectoryCoalescenceMapStep_def]
    have hLζ : (obaboL d γ h).toEuclideanLin (noiseStep ζ kFin) =
        (obaboL d γ h).toEuclideanLin (noiseStep ξ kFin) +
          (y kFin.succ - (obaboA d γ h).toEuclideanLin (y kFin.castSucc) +
            (h / 2) • mkPhase (h • dgk) (Real.exp (-γ * h / 2) • (dgk + dgk1))) := by
      rw [hζ_step, map_add, obaboL_toEuclideanLin_obaboLInv hγ hh]
    have hpos_zTildeK1 : posPart (obaboStep gradU γ h zTildeK (noiseStep ζ kFin)) =
        posPart (zk1 + y kFin.succ) := by
      have hzk1_pos : posPart zk1 =
          posPart zk + (h * Real.exp (-γ * h / 2)) • velPart zk +
            (h * √(1 - Real.exp (-γ * h))) • posPart (noiseStep ξ kFin) -
            (h ^ 2 / 2) • gradU (posPart zk) := by
        dsimp only [zk1, zk, kFin]
        rw [obaboMultiStep_prefix_succ gradU γ h hm_lt z ξ, obaboStep_posPart]
      have hLζ_pos := congrArg posPart hLζ
      simp only [posPart_add, posPart_sub, posPart_smul, obaboL_toEuclideanLin,
        obaboA_toEuclideanLin, posPart_mkPhase] at hLζ_pos
      rw [obaboStep_posPart, hih, posPart_add, velPart_add,
        mul_comm h √(1 - Real.exp (-γ * h)), hLζ_pos, posPart_add, hzk1_pos]
      dsimp only [dgk]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, posPart_add, smul_eq_mul]
      ring
    have hpos' : posPart (obaboStep gradU γ h (zk + y kFin.castSucc) (noiseStep ζ kFin)) =
        posPart (zk1 + y kFin.succ) := by rw [← hih]; exact hpos_zTildeK1
    have hleft_eq :
        obaboMultiStep gradU γ h (m + 1) zTilde (noisePrefix (m + 1) hm1_le ζ) =
          obaboStep gradU γ h zTildeK (noiseStep ζ kFin) :=
      obaboMultiStep_prefix_succ gradU γ h hm_lt zTilde ζ
    have hright_eq : zk1 = obaboStep gradU γ h zk (noiseStep ξ kFin) :=
      obaboMultiStep_prefix_succ gradU γ h hm_lt z ξ
    change obaboMultiStep gradU γ h (m + 1) zTilde (noisePrefix (m + 1) hm1_le ζ) =
      zk1 + y kFin.succ
    rw [hleft_eq]
    have hlinZTilde := obaboStep_eq_linear_add_grad gradU γ h zTildeK (noiseStep ζ kFin)
    have hlinZ := obaboStep_eq_linear_add_grad gradU γ h zk (noiseStep ξ kFin)
    rw [← hright_eq] at hlinZ
    rw [hlinZTilde, hih, map_add, hLζ, hpos']
    conv_rhs => rw [hlinZ]
    dsimp only [dgk, dgk1]
    apply phaseSpace_ext
    · simp only [posPart_add, posPart_sub, posPart_smul, posPart_mkPhase, smul_sub]
      abel
    · simp only [velPart_add, velPart_sub, velPart_smul, velPart_mkPhase, posPart_add,
        smul_add, smul_sub]
      abel

/-- `trajectoryCoalescenceMap` is a coalescence map whenever $n > 0$, $y_0 = \tilde z - z$, and
$y_n = 0$. -/
theorem isCoalescenceMap_trajectoryCoalescenceMap {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (z zTilde : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d)
    (hy0 : y 0 = zTilde - z) (hyn : y ⟨n, Nat.lt_succ_self n⟩ = 0) :
    IsCoalescenceMap gradU γ h n z zTilde (trajectoryCoalescenceMap gradU γ h n z zTilde y) := by
  rw [isCoalescenceMap_iff]
  refine ⟨hn, fun ξ ↦ ?_⟩
  have hrec := trajectoryCoalescenceMap_recursive gradU hγ hh n z zTilde y hy0 ξ
    ⟨n, Nat.lt_succ_self n⟩
  simpa [hyn] using hrec

/-- Uniqueness of the coalescence map defined by a difference trajectory $y$. -/
theorem eq_trajectoryCoalescenceMap {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d)
    {Φ : NoiseSpace d n → NoiseSpace d n}
    (hΦ : ∀ (ξ : NoiseSpace d n) (k : Fin (n + 1)),
      obaboMultiStep gradU γ h k.1 zTilde (noisePrefix k.1 (Nat.lt_succ_iff.mp k.2) (Φ ξ)) =
        obaboMultiStep gradU γ h k.1 z (noisePrefix k.1 (Nat.lt_succ_iff.mp k.2) ξ) + y k) :
    Φ = trajectoryCoalescenceMap gradU γ h n z zTilde y := by
  ext ξ p
  rcases p with ⟨k, j⟩
  suffices hstep : ∀ k : Fin n,
      noiseStep (Φ ξ) k = trajectoryCoalescenceMapStep gradU γ h z y ξ k by
    rw [trajectoryCoalescenceMap_apply]
    exact congrArg (fun v : PhaseSpace d ↦ v j) (hstep k)
  intro k
  have hk_lt : k.1 < n := k.2
  have hk_le : k.1 ≤ n := Nat.le_of_lt hk_lt
  have hk1_le : k.1 + 1 ≤ n := hk_lt
  let zk := obaboMultiStep gradU γ h k.1 z (noisePrefix k.1 hk_le ξ)
  let zk1 := obaboMultiStep gradU γ h (k.1 + 1) z (noisePrefix (k.1 + 1) hk1_le ξ)
  let zTildeK := obaboMultiStep gradU γ h k.1 zTilde (noisePrefix k.1 hk_le (Φ ξ))
  have hzk : zTildeK = zk + y k.castSucc := hΦ ξ k.castSucc
  have hzk1 :
      obaboStep gradU γ h zTildeK (noiseStep (Φ ξ) k) =
        obaboStep gradU γ h zk (noiseStep ξ k) + y k.succ := by
    have h1 := obaboMultiStep_prefix_succ gradU γ h hk_lt zTilde (Φ ξ)
    have h2 := obaboMultiStep_prefix_succ gradU γ h hk_lt z ξ
    rw [← h1, ← h2]; exact hΦ ξ k.succ
  have hzk1_pos :
      posPart (obaboStep gradU γ h zTildeK (noiseStep (Φ ξ) k)) = posPart (zk1 + y k.succ) := by
    have h2 := obaboMultiStep_prefix_succ gradU γ h hk_lt z ξ
    rw [hzk1, ← h2]
  have hlin1 := obaboStep_eq_linear_add_grad gradU γ h zTildeK (noiseStep (Φ ξ) k)
  have hlin2 := obaboStep_eq_linear_add_grad gradU γ h zk (noiseStep ξ k)
  have h2 : obaboStep gradU γ h zk (noiseStep ξ k) = zk1 :=
    (obaboMultiStep_prefix_succ gradU γ h hk_lt z ξ).symm
  have hstep_eq := hzk1
  rw [h2] at hlin2 hstep_eq
  rw [hlin1, hzk1_pos, hzk, map_add] at hstep_eq
  conv at hstep_eq => rhs; rw [hlin2]
  have hL :
      (obaboL d γ h).toEuclideanLin (noiseStep (Φ ξ) k - noiseStep ξ k) =
        y k.succ - (obaboA d γ h).toEuclideanLin (y k.castSucc) +
          (h / 2) • mkPhase (h • (gradU (posPart (zk + y k.castSucc)) - gradU (posPart zk)))
            (Real.exp (-γ * h / 2) •
              ((gradU (posPart (zk + y k.castSucc)) - gradU (posPart zk)) +
               (gradU (posPart (zk1 + y k.succ)) - gradU (posPart zk1)))) := by
    rw [map_sub]
    have hdiff_eq :
        (obaboL d γ h).toEuclideanLin (noiseStep (Φ ξ) k) =
          (obaboA d γ h).toEuclideanLin zk + (obaboL d γ h).toEuclideanLin (noiseStep ξ k) -
            (h / 2) • mkPhase (h • gradU (posPart zk))
              (Real.exp (-γ * h / 2) • (gradU (posPart zk) + gradU (posPart zk1))) +
            y k.succ - (obaboA d γ h).toEuclideanLin zk -
            (obaboA d γ h).toEuclideanLin (y k.castSucc) +
            (h / 2) • mkPhase (h • gradU (posPart (zk + y k.castSucc)))
              (Real.exp (-γ * h / 2) •
                (gradU (posPart (zk + y k.castSucc)) + gradU (posPart (zk1 + y k.succ)))) := by
      rw [← hstep_eq]; abel
    rw [hdiff_eq]
    apply phaseSpace_ext
    · simp only [posPart_add, posPart_sub, posPart_smul, posPart_mkPhase, smul_sub]
      abel
    · simp only [velPart_add, velPart_sub, velPart_smul, velPart_mkPhase, posPart_add,
        smul_add, smul_sub]
      abel
  have hL' := congrArg (obaboLInv d γ h).toEuclideanLin hL
  rw [obaboLInv_toEuclideanLin_obaboL hγ hh] at hL'
  rw [trajectoryCoalescenceMapStep_def]
  exact eq_add_of_sub_eq' hL'

/-- Existence and uniqueness of the coalescence map prescribed by a difference trajectory $y$
with $y_0 = \tilde z - z$ and $y_n = 0$. -/
theorem existsUnique_coalescenceMap_of_trajectory {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (z zTilde : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d)
    (hy0 : y 0 = zTilde - z) (hyn : y ⟨n, Nat.lt_succ_self n⟩ = 0) :
    ∃! Φ : NoiseSpace d n → NoiseSpace d n,
      IsCoalescenceMap gradU γ h n z zTilde Φ ∧
        ∀ (ξ : NoiseSpace d n) (k : Fin n),
          obaboMultiStep gradU γ h (k.1 + 1) zTilde (noisePrefix (k.1 + 1) k.2 (Φ ξ)) =
            obaboMultiStep gradU γ h (k.1 + 1) z (noisePrefix (k.1 + 1) k.2 ξ) + y k.succ := by
  refine ⟨trajectoryCoalescenceMap gradU γ h n z zTilde y,
    ⟨isCoalescenceMap_trajectoryCoalescenceMap gradU hγ hh hn z zTilde y hy0 hyn,
      fun ξ k ↦ trajectoryCoalescenceMap_recursive gradU hγ hh n z zTilde y hy0 ξ k.succ⟩,
    fun Φ ⟨_, hΦ_step⟩ ↦ eq_trajectoryCoalescenceMap gradU hγ hh n z zTilde y fun ξ k ↦ ?_⟩
  refine Fin.cases ?_ (fun j ↦ hΦ_step ξ j) k
  simp only [Fin.val_zero, obaboMultiStep_zero, hy0]
  abel

/-- Left and right inverse identity for trajectory-based coalescence maps:
the coalescence map associated with $(\tilde z, z, -y)$ is the two-sided inverse of the
coalescence map associated with $(z, \tilde z, y)$. -/
theorem trajectoryCoalescenceMap_inv {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (hy0 : y 0 = zTilde - z) :
    Function.LeftInverse
        (trajectoryCoalescenceMap gradU γ h n zTilde z (-y))
        (trajectoryCoalescenceMap gradU γ h n z zTilde y) ∧
      Function.RightInverse
        (trajectoryCoalescenceMap gradU γ h n zTilde z (-y))
        (trajectoryCoalescenceMap gradU γ h n z zTilde y) := by
  have hcomp_gen : ∀ (a b : PhaseSpace d) (w : Fin (n + 1) → PhaseSpace d) (hw0 : w 0 = b - a)
      (ξ : NoiseSpace d n),
      trajectoryCoalescenceMap gradU γ h n b a (-w)
        (trajectoryCoalescenceMap gradU γ h n a b w ξ) = ξ := by
    intro a b w hw0 ξ
    have hmw0 : (-w) 0 = a - b := by simp [hw0]
    have hid : (id : NoiseSpace d n → NoiseSpace d n) =
        trajectoryCoalescenceMap gradU γ h n a a 0 :=
      eq_trajectoryCoalescenceMap gradU hγ hh n a a 0 fun η k ↦ by simp
    have hcomp_eq :
        (trajectoryCoalescenceMap gradU γ h n b a (-w) ∘
          trajectoryCoalescenceMap gradU γ h n a b w) =
          trajectoryCoalescenceMap gradU γ h n a a 0 := by
      refine eq_trajectoryCoalescenceMap gradU hγ hh n a a 0 fun η k ↦ ?_
      change obaboMultiStep gradU γ h k.1 a
          (noisePrefix k.1 (Nat.lt_succ_iff.mp k.2)
            (trajectoryCoalescenceMap gradU γ h n b a (-w)
              (trajectoryCoalescenceMap gradU γ h n a b w η))) =
        obaboMultiStep gradU γ h k.1 a (noisePrefix k.1 (Nat.lt_succ_iff.mp k.2) η) +
          (0 : Fin (n + 1) → PhaseSpace d) k
      rw [trajectoryCoalescenceMap_recursive gradU hγ hh n b a (-w) hmw0,
        trajectoryCoalescenceMap_recursive gradU hγ hh n a b w hw0]
      simp
    exact congrFun (hcomp_eq.trans hid.symm) ξ
  refine ⟨hcomp_gen z zTilde y hy0, fun ξ ↦ ?_⟩
  have hr := hcomp_gen zTilde z (-y) (by simp [hy0]) ξ
  rwa [neg_neg] at hr

/-- Bijectivity of `trajectoryCoalescenceMap` for $\gamma, h > 0$ and $y_0 = \tilde z - z$. -/
theorem trajectoryCoalescenceMap_bijective {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (hy0 : y 0 = zTilde - z) :
    Function.Bijective (trajectoryCoalescenceMap gradU γ h n z zTilde y) :=
  let hinv := trajectoryCoalescenceMap_inv gradU hγ hh n z zTilde y hy0
  ⟨hinv.1.injective, hinv.2.surjective⟩

/-- Explicit position component of the $k$-th step of `trajectoryCoalescenceMap`. -/
theorem trajectoryCoalescenceMap_step_posPart {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ h : ℝ} (hh : 0 < h) (n : ℕ) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (ξ : NoiseSpace d n) (k : Fin n) :
    let zk := obaboMultiStep gradU γ h k.1 z (noisePrefix k.1 (Nat.le_of_lt k.2) ξ)
    let zTildeK := zk + y k.castSucc
    posPart (noiseStep (trajectoryCoalescenceMap gradU γ h n z zTilde y ξ) k) =
      posPart (noiseStep ξ k) + (√(1 - Real.exp (-γ * h)))⁻¹ •
        (h⁻¹ • (posPart (y k.succ) - posPart (y k.castSucc) -
            (h * Real.exp (-γ * h / 2)) • velPart (y k.castSucc)) +
          (h / 2) • (gradU (posPart zTildeK) - gradU (posPart zk))) := by
  have hh_ne : h ≠ 0 := hh.ne'
  dsimp only
  rw [trajectoryCoalescenceMap_step_eq, trajectoryCoalescenceMapStep_def]
  dsimp only
  rw [posPart_add, obaboLInv_toEuclideanLin, posPart_mkPhase]
  simp only [posPart_add, posPart_sub, posPart_smul, obaboA_toEuclideanLin, posPart_mkPhase]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_inv_rev]
  field_simp
  ring

/-- Explicit velocity component of the $k$-th step of `trajectoryCoalescenceMap`. -/
theorem trajectoryCoalescenceMap_step_velPart {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ h : ℝ} (hh : 0 < h) (n : ℕ) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (ξ : NoiseSpace d n) (k : Fin n) :
    let zk1 := obaboMultiStep gradU γ h (k.1 + 1) z (noisePrefix (k.1 + 1) k.2 ξ)
    let zTildeK1 := zk1 + y k.succ
    velPart (noiseStep (trajectoryCoalescenceMap gradU γ h n z zTilde y ξ) k) =
      velPart (noiseStep ξ k) + (√(1 - Real.exp (-γ * h)))⁻¹ •
        (velPart (y k.succ) - Real.exp (-γ * h) • velPart (y k.castSucc) -
          (h⁻¹ * Real.exp (-γ * h / 2)) • (posPart (y k.succ) - posPart (y k.castSucc) -
            (h * Real.exp (-γ * h / 2)) • velPart (y k.castSucc)) +
          (h / 2 * Real.exp (-γ * h / 2)) • (gradU (posPart zTildeK1) - gradU (posPart zk1))) := by
  have hh_ne : h ≠ 0 := hh.ne'
  dsimp only
  rw [trajectoryCoalescenceMap_step_eq, trajectoryCoalescenceMapStep_def]
  dsimp only
  rw [velPart_add, obaboLInv_toEuclideanLin, velPart_mkPhase]
  simp only [posPart_add, posPart_sub, posPart_smul, velPart_add, velPart_sub, velPart_smul,
    obaboA_toEuclideanLin, posPart_mkPhase, velPart_mkPhase]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Explicit position component of the $k$-th step of `trajectoryCoalescenceMap` expressed in
terms of the coupled iterate $\tilde z_k = \Psi^k_{\tilde z}(\tilde\zeta_1, \dots, \tilde\zeta_k)$.
-/
theorem trajectoryCoalescenceMap_step_posPart_coupled {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (hy0 : y 0 = zTilde - z)
    (ξ : NoiseSpace d n) (k : Fin n) :
    let ζ := trajectoryCoalescenceMap gradU γ h n z zTilde y ξ
    let zk := obaboMultiStep gradU γ h k.1 z (noisePrefix k.1 (Nat.le_of_lt k.2) ξ)
    let zTildeK := obaboMultiStep gradU γ h k.1 zTilde (noisePrefix k.1 (Nat.le_of_lt k.2) ζ)
    posPart (noiseStep ζ k) =
      posPart (noiseStep ξ k) + (√(1 - Real.exp (-γ * h)))⁻¹ •
        (h⁻¹ • (posPart (y k.succ) - posPart (y k.castSucc) -
            (h * Real.exp (-γ * h / 2)) • velPart (y k.castSucc)) +
          (h / 2) • (gradU (posPart zTildeK) - gradU (posPart zk))) := by
  dsimp only
  have hrec := trajectoryCoalescenceMap_recursive gradU hγ hh n z zTilde y hy0 ξ k.castSucc
  simp only [Fin.val_castSucc] at hrec
  rw [hrec]
  exact trajectoryCoalescenceMap_step_posPart gradU hh n z zTilde y ξ k

/-- Explicit velocity component of the $k$-th step of `trajectoryCoalescenceMap` expressed in
terms of the coupled iterate $\tilde z_{k+1} =
\Psi^{k+1}_{\tilde z}(\tilde\zeta_1, \dots, \tilde\zeta_{k+1})$. -/
theorem trajectoryCoalescenceMap_step_velPart_coupled {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (hy0 : y 0 = zTilde - z)
    (ξ : NoiseSpace d n) (k : Fin n) :
    let ζ := trajectoryCoalescenceMap gradU γ h n z zTilde y ξ
    let zk1 := obaboMultiStep gradU γ h (k.1 + 1) z (noisePrefix (k.1 + 1) k.2 ξ)
    let zTildeK1 := obaboMultiStep gradU γ h (k.1 + 1) zTilde (noisePrefix (k.1 + 1) k.2 ζ)
    velPart (noiseStep ζ k) =
      velPart (noiseStep ξ k) + (√(1 - Real.exp (-γ * h)))⁻¹ •
        (velPart (y k.succ) - Real.exp (-γ * h) • velPart (y k.castSucc) -
          (h⁻¹ * Real.exp (-γ * h / 2)) • (posPart (y k.succ) - posPart (y k.castSucc) -
            (h * Real.exp (-γ * h / 2)) • velPart (y k.castSucc)) +
          (h / 2 * Real.exp (-γ * h / 2)) • (gradU (posPart zTildeK1) - gradU (posPart zk1))) := by
  dsimp only
  have hrec := trajectoryCoalescenceMap_recursive gradU hγ hh n z zTilde y hy0 ξ k.succ
  simp only [Fin.val_succ] at hrec
  rw [hrec]
  exact trajectoryCoalescenceMap_step_velPart gradU hh n z zTilde y ξ k

end TrajectoryCoalescenceMap

/-! ### 2. Regularity, Lower-Triangular Jacobian, and Total Variation Bound -/

section DiffeoAndTVBound

/-- Measurability of `trajectoryCoalescenceMap` whenever `gradU` is measurable. -/
theorem measurable_trajectoryCoalescenceMap {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (γ h : ℝ) (n : ℕ)
    (z zTilde : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d) :
    Measurable (trajectoryCoalescenceMap gradU γ h n z zTilde y) := by
  rw [trajectoryCoalescenceMap_eq_comp_step]
  refine (ofNoiseStepsCLM d n).continuous.measurable.comp (measurable_pi_iff.mpr fun k ↦ ?_)
  have hpref : ∀ (m : ℕ) (hm : m ≤ n),
      Measurable (fun ξ : NoiseSpace d n ↦ noisePrefix m hm ξ) :=
    fun m hm ↦ measurable_ofNoiseSteps.comp (measurable_pi_iff.mpr fun j : Fin m ↦
      measurable_noiseStep ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)
  have hzk : Measurable (fun ξ : NoiseSpace d n ↦
      obaboMultiStep gradU γ h k.1 z (noisePrefix k.1 (Nat.le_of_lt k.2) ξ)) :=
    (measurable_obaboMultiStep hgrad γ h k.1 z).comp (hpref k.1 (Nat.le_of_lt k.2))
  have hzk1 : Measurable (fun ξ : NoiseSpace d n ↦
      obaboMultiStep gradU γ h (k.1 + 1) z (noisePrefix (k.1 + 1) k.2 ξ)) :=
    (measurable_obaboMultiStep hgrad γ h (k.1 + 1) z).comp (hpref (k.1 + 1) k.2)
  have hdgk : Measurable (fun ξ : NoiseSpace d n ↦
      gradU (posPart (obaboMultiStep gradU γ h k.1 z (noisePrefix k.1 (Nat.le_of_lt k.2) ξ) +
        y k.castSucc)) -
      gradU (posPart (obaboMultiStep gradU γ h k.1 z (noisePrefix k.1 (Nat.le_of_lt k.2) ξ)))) :=
    (hgrad.comp (measurable_posPart.comp (hzk.add measurable_const))).sub
      (hgrad.comp (measurable_posPart.comp hzk))
  have hdgk1 : Measurable (fun ξ : NoiseSpace d n ↦
      gradU (posPart (obaboMultiStep gradU γ h (k.1 + 1) z (noisePrefix (k.1 + 1) k.2 ξ) +
        y k.succ)) -
      gradU (posPart (obaboMultiStep gradU γ h (k.1 + 1) z (noisePrefix (k.1 + 1) k.2 ξ)))) :=
    (hgrad.comp (measurable_posPart.comp (hzk1.add measurable_const))).sub
      (hgrad.comp (measurable_posPart.comp hzk1))
  have hphase := Measurable.mkPhase (hdgk.const_smul h)
    ((hdgk.add hdgk1).const_smul (Real.exp (-γ * h / 2)))
  have hlin : Measurable ((obaboLInv d γ h).toEuclideanLin) :=
    (obaboLInv d γ h).toEuclideanLin.toContinuousLinearMap.continuous.measurable
  exact (measurable_noiseStep k).add (hlin.comp (measurable_const.add (hphase.const_smul (h / 2))))

/-- $C^1$ regularity of `trajectoryCoalescenceMap` whenever `gradU` is $C^1$. -/
theorem contDiff_trajectoryCoalescenceMap {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : ContDiff ℝ 1 gradU) (γ h : ℝ) (n : ℕ)
    (z zTilde : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d) :
    ContDiff ℝ 1 (trajectoryCoalescenceMap gradU γ h n z zTilde y) := by
  rw [trajectoryCoalescenceMap_eq_comp_step]
  refine (ofNoiseStepsCLM d n).contDiff.comp (contDiff_pi.mpr fun k ↦ ?_)
  let zkFn : NoiseSpace d n → PhaseSpace d :=
    fun ξ ↦ obaboMultiStep gradU γ h k.1 z (noisePrefix k.1 (Nat.le_of_lt k.2) ξ)
  let zk1Fn : NoiseSpace d n → PhaseSpace d :=
    fun ξ ↦ obaboMultiStep gradU γ h (k.1 + 1) z (noisePrefix (k.1 + 1) k.2 ξ)
  have hzk : ContDiff ℝ 1 zkFn :=
    contDiff_obaboMultiStep_prefix hgrad γ h z k.1 (Nat.le_of_lt k.2)
  have hzk1 : ContDiff ℝ 1 zk1Fn :=
    contDiff_obaboMultiStep_prefix hgrad γ h z (k.1 + 1) k.2
  let dgkFn : NoiseSpace d n → EuclideanSpace ℝ (Fin d) :=
    fun ξ ↦ gradU (posPart (zkFn ξ + y k.castSucc)) - gradU (posPart (zkFn ξ))
  let dgk1Fn : NoiseSpace d n → EuclideanSpace ℝ (Fin d) :=
    fun ξ ↦ gradU (posPart (zk1Fn ξ + y k.succ)) - gradU (posPart (zk1Fn ξ))
  have hdgk : ContDiff ℝ 1 dgkFn :=
    (hgrad.comp (contDiff_posPart.comp (hzk.add contDiff_const))).sub
      (hgrad.comp (contDiff_posPart.comp hzk))
  have hdgk1 : ContDiff ℝ 1 dgk1Fn :=
    (hgrad.comp (contDiff_posPart.comp (hzk1.add contDiff_const))).sub
      (hgrad.comp (contDiff_posPart.comp hzk1))
  have hphase : ContDiff ℝ 1 (fun ξ : NoiseSpace d n ↦
      mkPhase (h • dgkFn ξ) (Real.exp (-γ * h / 2) • (dgkFn ξ + dgk1Fn ξ))) :=
    ContDiff.mkPhase (hdgk.const_smul h) ((hdgk.add hdgk1).const_smul (Real.exp (-γ * h / 2)))
  have hlin : ContDiff ℝ 1 ((obaboLInv d γ h).toEuclideanLin.toContinuousLinearMap) :=
    ContinuousLinearMap.contDiff _
  change ContDiff ℝ 1 (fun ξ : NoiseSpace d n ↦
    noiseStep ξ k + (obaboLInv d γ h).toEuclideanLin.toContinuousLinearMap
      (y k.succ - (obaboA d γ h).toEuclideanLin (y k.castSucc) +
        (h / 2) • mkPhase (h • dgkFn ξ) (Real.exp (-γ * h / 2) • (dgkFn ξ + dgk1Fn ξ))))
  exact (contDiff_noiseStep k).add (hlin.comp (contDiff_const.add (hphase.const_smul (h / 2))))

private def noiseCoordRank (d n : ℕ) (p : Fin n × (Fin d ⊕ Fin d)) : ℕ :=
  p.1.1 * (2 * d) + match p.2 with
    | Sum.inl i => i.1
    | Sum.inr i => d + i.1

private lemma noiseCoordRank_step_lt_step {d n : ℕ} {k₁ k₂ : Fin n} (hk : k₁.1 < k₂.1)
    (s₁ s₂ : Fin d ⊕ Fin d) :
    noiseCoordRank d n (k₁, s₁) < noiseCoordRank d n (k₂, s₂) := by
  have hmul : (k₁.1 + 1) * (2 * d) ≤ k₂.1 * (2 * d) := Nat.mul_le_mul_right (2 * d) hk
  have hadd : (k₁.1 + 1) * (2 * d) = k₁.1 * (2 * d) + 2 * d := Nat.succ_mul k₁.1 (2 * d)
  rcases s₁ with i | i <;> rcases s₂ with j | j <;> simp only [noiseCoordRank] <;> omega

private lemma noiseCoordRank_inl_lt_inr {d n : ℕ} (k : Fin n) (i j : Fin d) :
    noiseCoordRank d n (k, Sum.inl i) < noiseCoordRank d n (k, Sum.inr j) := by
  simp only [noiseCoordRank]; omega

private lemma noiseCoordRank_injective (d n : ℕ) :
    Function.Injective (noiseCoordRank d n) := by
  intro p q hpq
  rcases p with ⟨kp, sp⟩; rcases q with ⟨kq, sq⟩
  have hk : kp.1 = kq.1 := by
    rcases lt_trichotomy kp.1 kq.1 with h | h | h
    · exact False.elim ((noiseCoordRank_step_lt_step h sp sq).ne hpq)
    · exact h
    · exact False.elim ((noiseCoordRank_step_lt_step h sq sp).ne hpq.symm)
  rcases sp with ip | ip <;> rcases sq with iq | iq <;>
    simp only [noiseCoordRank, hk] at hpq
  · exact Prod.ext (Fin.ext hk) (congrArg Sum.inl (Fin.ext (by omega)))
  · omega
  · omega
  · exact Prod.ext (Fin.ext hk) (congrArg Sum.inr (Fin.ext (by omega)))

@[instance_reducible]
private def noiseCoordOrder (d n : ℕ) : LinearOrder (Fin n × (Fin d ⊕ Fin d)) :=
  LinearOrder.lift' (noiseCoordRank d n) (noiseCoordRank_injective d n)

private lemma single_apply_self {ι : Type*} [DecidableEq ι] (i : ι) :
    (EuclideanSpace.single i (1 : ℝ)) i = 1 :=
  Pi.single_eq_same (M := fun _ : ι ↦ ℝ) i 1

private lemma single_apply_of_ne {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    (EuclideanSpace.single j (1 : ℝ)) i = 0 :=
  Pi.single_eq_of_ne (M := fun _ : ι ↦ ℝ) hij 1

private lemma toMatrix_basisFun_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (i j : ι) :
    LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis T.toLinearMap i j =
    (T (EuclideanSpace.single j (1 : ℝ))) i := by
  let b := EuclideanSpace.basisFun ι ℝ
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
  have hbj : b j = EuclideanSpace.single j (1 : ℝ) := EuclideanSpace.basisFun_apply ι ℝ j
  rw [hbj]
  change (b.repr (T (EuclideanSpace.single j (1 : ℝ)))) i =
    (T (EuclideanSpace.single j (1 : ℝ))) i
  rw [b.repr_apply_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    map_one, one_mul]

private lemma add_smul_single_apply_of_ne {d n : ℕ} [DecidableEq (Fin n × (Fin d ⊕ Fin d))]
    (ξ : NoiseSpace d n) (t : ℝ) {p q : Fin n × (Fin d ⊕ Fin d)} (hpq : p ≠ q) :
    (ξ + t • EuclideanSpace.single q (1 : ℝ)) p = ξ p := by
  change ξ p + t * (EuclideanSpace.single q (1 : ℝ)) p = ξ p
  rw [single_apply_of_ne hpq, mul_zero, add_zero]

private lemma trajectoryCoalescenceMap_sub_coord_const_of_le {d n : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (z zTilde : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d)
    (ξ : NoiseSpace d n) {p q : Fin n × (Fin d ⊕ Fin d)}
    (hpq : noiseCoordRank d n p ≤ noiseCoordRank d n q) (t : ℝ) :
    let Φ := trajectoryCoalescenceMap gradU γ h n z zTilde y
    (Φ (ξ + t • EuclideanSpace.single q (1 : ℝ)) -
      (ξ + t • EuclideanSpace.single q (1 : ℝ))) p =
    (Φ ξ - ξ) p := by
  classical
  dsimp only
  set ξ' : NoiseSpace d n := ξ + t • EuclideanSpace.single q (1 : ℝ)
  rcases p with ⟨k, s⟩
  have hkq : k.1 ≤ q.1.1 := by
    by_contra hlt; push Not at hlt
    exact absurd (noiseCoordRank_step_lt_step hlt q.2 s) (not_lt_of_ge hpq)
  have hprefix_k :
      noisePrefix k.1 (Nat.le_of_lt k.2) ξ' = noisePrefix k.1 (Nat.le_of_lt k.2) ξ := by
    apply noisePrefix_eq_of_eq_lt (Nat.le_of_lt k.2)
    intro j; ext s'
    have hne : (⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt k.2)⟩, s') ≠ q := by
      intro heq
      have hjq : j.1 = q.1.1 := congrArg Fin.val (congrArg Prod.fst heq)
      omega
    exact add_smul_single_apply_of_ne ξ t hne
  have hzk_eq :
      obaboMultiStep gradU γ h k.1 z (noisePrefix k.1 (Nat.le_of_lt k.2) ξ') =
        obaboMultiStep gradU γ h k.1 z (noisePrefix k.1 (Nat.le_of_lt k.2) ξ) := by
    rw [hprefix_k]
  rcases s with i | i
  · simp only [PiLp.sub_apply, trajectoryCoalescenceMap_apply, trajectoryCoalescenceMapStep_def]
    change (noiseStep ξ' k (Sum.inl i) + ((obaboLInv d γ h).toEuclideanLin _).ofLp (Sum.inl i)) -
        noiseStep ξ' k (Sum.inl i) =
      (noiseStep ξ k (Sum.inl i) + ((obaboLInv d γ h).toEuclideanLin _).ofLp (Sum.inl i)) -
        noiseStep ξ k (Sum.inl i)
    rw [add_sub_cancel_left, add_sub_cancel_left]
    change posPart ((obaboLInv d γ h).toEuclideanLin _) i =
      posPart ((obaboLInv d γ h).toEuclideanLin _) i
    rw [obaboLInv_toEuclideanLin, obaboLInv_toEuclideanLin]
    simp only [posPart_mkPhase, posPart_add, posPart_sub, posPart_smul, obaboA_toEuclideanLin,
      hzk_eq]
  · have hpos_k1 :
        posPart (obaboMultiStep gradU γ h (k.1 + 1) z (noisePrefix (k.1 + 1) k.2 ξ')) =
          posPart (obaboMultiStep gradU γ h (k.1 + 1) z (noisePrefix (k.1 + 1) k.2 ξ)) := by
      rw [obaboMultiStep_prefix_succ gradU γ h k.2 z ξ',
        obaboMultiStep_prefix_succ gradU γ h k.2 z ξ,
        obaboStep_posPart, obaboStep_posPart, hzk_eq]
      have hpos_step : posPart (noiseStep ξ' k) = posPart (noiseStep ξ k) := by
        ext j
        have hne : (k, Sum.inl j) ≠ q := by
          intro heq; subst heq
          exact absurd (noiseCoordRank_inl_lt_inr k j i) (not_lt_of_ge hpq)
        exact add_smul_single_apply_of_ne ξ t hne
      rw [hpos_step]
    simp only [PiLp.sub_apply, trajectoryCoalescenceMap_apply, trajectoryCoalescenceMapStep_def]
    change (noiseStep ξ' k (Sum.inr i) + ((obaboLInv d γ h).toEuclideanLin _).ofLp (Sum.inr i)) -
        noiseStep ξ' k (Sum.inr i) =
      (noiseStep ξ k (Sum.inr i) + ((obaboLInv d γ h).toEuclideanLin _).ofLp (Sum.inr i)) -
        noiseStep ξ k (Sum.inr i)
    rw [add_sub_cancel_left, add_sub_cancel_left]
    change velPart ((obaboLInv d γ h).toEuclideanLin _) i =
      velPart ((obaboLInv d γ h).toEuclideanLin _) i
    rw [obaboLInv_toEuclideanLin, obaboLInv_toEuclideanLin]
    simp only [velPart_mkPhase, velPart_add, velPart_sub, velPart_smul, posPart_add, posPart_sub,
      posPart_smul, obaboA_toEuclideanLin, posPart_mkPhase, hzk_eq, hpos_k1]

private lemma fderiv_trajectoryCoalescenceMap_sub_id_single_eq_zero {d n : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : ContDiff ℝ 1 gradU) (γ h : ℝ) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (ξ : NoiseSpace d n)
    {p q : Fin n × (Fin d ⊕ Fin d)}
    (hpq : noiseCoordRank d n p ≤ noiseCoordRank d n q) :
    let Φ := trajectoryCoalescenceMap gradU γ h n z zTilde y
    ((fderiv ℝ Φ ξ - ContinuousLinearMap.id ℝ (NoiseSpace d n))
      (EuclideanSpace.single q (1 : ℝ))) p = 0 := by
  dsimp only
  set Φ := trajectoryCoalescenceMap gradU γ h n z zTilde y
  have hΦ : ContDiff ℝ 1 Φ :=
    contDiff_trajectoryCoalescenceMap hgrad γ h n z zTilde y
  let lineFn : ℝ → NoiseSpace d n := fun t ↦ ξ + t • EuclideanSpace.single q (1 : ℝ)
  have hline : HasDerivAt lineFn (EuclideanSpace.single q (1 : ℝ)) 0 := by
    simpa [lineFn] using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single q (1 : ℝ))).const_add ξ
  have hg1 : HasFDerivAt (fun η : NoiseSpace d n ↦ Φ η - η)
      (fderiv ℝ Φ ξ - ContinuousLinearMap.id ℝ (NoiseSpace d n)) ξ :=
    (hΦ.differentiable one_ne_zero ξ).hasFDerivAt.sub (hasFDerivAt_id ξ)
  have hg2 := (EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt.comp ξ hg1
  have hline0 : lineFn 0 = ξ := by simp [lineFn]
  rw [← hline0] at hg2
  have hcomp := hg2.comp_hasDerivAt 0 hline
  have hconst_fn :
      (((EuclideanSpace.proj (𝕜 := ℝ) p) ∘ fun η : NoiseSpace d n ↦ Φ η - η) ∘ lineFn) =
      fun _ : ℝ ↦ (Φ ξ - ξ) p :=
    funext (trajectoryCoalescenceMap_sub_coord_const_of_le gradU γ h z zTilde y ξ hpq)
  rw [hconst_fn] at hcomp
  have huniq := hcomp.unique (hasDerivAt_const 0 ((Φ ξ - ξ) p))
  rwa [hline0] at huniq

private lemma det_eq_prod_diag_of_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ord : LinearOrder ι) (M : Matrix ι ι ℝ)
    (hlow : ∀ i j, @LT.lt ι ord.toLT i j → M i j = 0) :
    M.det = ∏ i : ι, M i i := by
  rw [← Matrix.det_transpose]
  exact @Matrix.det_of_isUpperTriangular ι ℝ M.transpose _ _ _ ord
    (fun i j hij ↦ hlow j i hij)

/-- For $U \in C^2$ and $\gamma, h > 0$, the trajectory-based coalescence map
$\Phi = \Psi^n_{z, \tilde z}$ is a $C^1$ diffeomorphism of $\mathbb{R}^{2dn}$ whose Jacobian
$D\Phi(\xi)$ is lower triangular with all diagonal entries equal to $1$,
$\mathrm{tr}(D\Phi(\xi) - I_{2dn}) = 0$, and $\det D\Phi(\xi) = 1$. -/
theorem trajectoryCoalescenceMap_diffeo {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (hy0 : y 0 = zTilde - z) :
    let Φ := trajectoryCoalescenceMap (gradient U) γ h n z zTilde y
    let Φinv := trajectoryCoalescenceMap (gradient U) γ h n zTilde z (-y)
    ContDiff ℝ 1 Φ ∧
      Function.Bijective Φ ∧
      ContDiff ℝ 1 Φinv ∧
      (∀ ξ : NoiseSpace d n, ∀ p q : Fin n × (Fin d ⊕ Fin d),
        p.1 < q.1 ∨ (p.1 = q.1 ∧ ∃ i j, p.2 = Sum.inl i ∧ q.2 = Sum.inr j) →
        ((fderiv ℝ Φ ξ) (EuclideanSpace.single q (1 : ℝ))) p = 0) ∧
      (∀ ξ : NoiseSpace d n, ∀ p : Fin n × (Fin d ⊕ Fin d),
        ((fderiv ℝ Φ ξ) (EuclideanSpace.single p (1 : ℝ))) p = 1) ∧
      (∀ ξ : NoiseSpace d n,
        LinearMap.trace ℝ (NoiseSpace d n)
          ((fderiv ℝ Φ ξ).toLinearMap - LinearMap.id) = 0) ∧
      (∀ ξ : NoiseSpace d n, (fderiv ℝ Φ ξ).det = 1) ∧
      (∀ ξ : NoiseSpace d n, |(fderiv ℝ Φ ξ).det| = 1) := by
  have hgrad : ContDiff ℝ 1 (gradient U) := contDiff_gradient_of_contDiff_two hU
  have hΦ_diff : ContDiff ℝ 1 (trajectoryCoalescenceMap (gradient U) γ h n z zTilde y) :=
    contDiff_trajectoryCoalescenceMap hgrad γ h n z zTilde y
  have hΦ_bij : Function.Bijective (trajectoryCoalescenceMap (gradient U) γ h n z zTilde y) :=
    trajectoryCoalescenceMap_bijective (gradient U) hγ hh n z zTilde y hy0
  have hΦinv_diff :
      ContDiff ℝ 1 (trajectoryCoalescenceMap (gradient U) γ h n zTilde z (-y)) :=
    contDiff_trajectoryCoalescenceMap hgrad γ h n zTilde z (-y)
  have hrank_lt : ∀ ξ : NoiseSpace d n, ∀ p q : Fin n × (Fin d ⊕ Fin d),
      noiseCoordRank d n p < noiseCoordRank d n q →
      ((fderiv ℝ (trajectoryCoalescenceMap (gradient U) γ h n z zTilde y) ξ)
        (EuclideanSpace.single q (1 : ℝ))) p = 0 := by
    intro ξ p q hpq
    have hne : p ≠ q := fun h ↦ absurd (h ▸ hpq) (lt_irrefl _)
    have hsub := fderiv_trajectoryCoalescenceMap_sub_id_single_eq_zero hgrad γ h z zTilde y ξ
      (le_of_lt hpq)
    simp only [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply] at hsub
    rw [single_apply_of_ne hne, sub_zero] at hsub; exact hsub
  have hstrict_upper : ∀ (ξ : NoiseSpace d n) (p q : Fin n × (Fin d ⊕ Fin d)),
      p.1 < q.1 ∨ (p.1 = q.1 ∧ ∃ i j, p.2 = Sum.inl i ∧ q.2 = Sum.inr j) →
      ((fderiv ℝ (trajectoryCoalescenceMap (gradient U) γ h n z zTilde y) ξ)
        (EuclideanSpace.single q (1 : ℝ))) p = 0 := by
    intro ξ p q hpq; refine hrank_lt ξ p q ?_
    rcases hpq with h1 | ⟨h1, i, j, hp2, hq2⟩
    · exact noiseCoordRank_step_lt_step h1 p.2 q.2
    · rw [show p = (p.1, Sum.inl i) from Prod.ext rfl hp2,
        show q = (p.1, Sum.inr j) from Prod.ext h1.symm hq2]
      exact noiseCoordRank_inl_lt_inr p.1 i j
  have hdiag : ∀ (ξ : NoiseSpace d n) (p : Fin n × (Fin d ⊕ Fin d)),
      ((fderiv ℝ (trajectoryCoalescenceMap (gradient U) γ h n z zTilde y) ξ)
        (EuclideanSpace.single p (1 : ℝ))) p = 1 := by
    intro ξ p
    have hsub := fderiv_trajectoryCoalescenceMap_sub_id_single_eq_zero hgrad γ h z zTilde y ξ
      (le_refl (noiseCoordRank d n p))
    simp only [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply] at hsub
    rw [single_apply_self p] at hsub; linarith
  have htrace : ∀ ξ : NoiseSpace d n,
      LinearMap.trace ℝ (NoiseSpace d n)
        ((fderiv ℝ (trajectoryCoalescenceMap (gradient U) γ h n z zTilde y) ξ).toLinearMap -
          LinearMap.id) = 0 := by
    intro ξ
    let T := fderiv ℝ (trajectoryCoalescenceMap (gradient U) γ h n z zTilde y) ξ -
      ContinuousLinearMap.id ℝ (NoiseSpace d n)
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun _ ℝ).toBasis]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hM := toMatrix_basisFun_apply T p p
    change LinearMap.toMatrix (EuclideanSpace.basisFun _ ℝ).toBasis
      (EuclideanSpace.basisFun _ ℝ).toBasis T.toLinearMap p p = 0
    rw [hM]
    exact fderiv_trajectoryCoalescenceMap_sub_id_single_eq_zero hgrad γ h z zTilde y ξ
      (le_refl (noiseCoordRank d n p))
  have hdet : ∀ ξ : NoiseSpace d n,
      (fderiv ℝ (trajectoryCoalescenceMap (gradient U) γ h n z zTilde y) ξ).det = 1 := by
    intro ξ
    let b := EuclideanSpace.basisFun (Fin n × (Fin d ⊕ Fin d)) ℝ
    let T := fderiv ℝ (trajectoryCoalescenceMap (gradient U) γ h n z zTilde y) ξ
    let M : Matrix (Fin n × (Fin d ⊕ Fin d)) (Fin n × (Fin d ⊕ Fin d)) ℝ :=
      LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap
    have hM : ∀ p q, M p q = (T (EuclideanSpace.single q (1 : ℝ))) p :=
      fun p q ↦ toMatrix_basisFun_apply T p q
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
    rw [det_eq_prod_diag_of_lower (noiseCoordOrder d n) M
      (fun p q hpq ↦ by rw [hM]; exact hrank_lt ξ p q hpq)]
    refine Finset.prod_eq_one fun p _ ↦ ?_
    change M p p = 1; rw [hM]; exact hdiag ξ p
  have habs_det : ∀ ξ : NoiseSpace d n,
      |(fderiv ℝ (trajectoryCoalescenceMap (gradient U) γ h n z zTilde y) ξ).det| = 1 :=
    fun ξ ↦ by rw [hdet ξ, abs_one]
  exact ⟨hΦ_diff, hΦ_bij, hΦinv_diff, hstrict_upper, hdiag, htrace, hdet, habs_det⟩

private def coordSliceNoiseEquiv {d n : ℕ} (p : Fin n × (Fin d ⊕ Fin d)) :
    ℝ × ((j : {j : Fin n × (Fin d ⊕ Fin d) // j ≠ p}) → ℝ) ≃ᵐ NoiseSpace d n :=
  let ι := Fin n × (Fin d ⊕ Fin d)
  let e_split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun j ↦ j = p)
  let e_head := MeasurableEquiv.piUnique (fun _ : {j : ι // j = p} ↦ ℝ)
  (e_split.trans (e_head.prodCongr (MeasurableEquiv.refl _))).symm.trans
    (MeasurableEquiv.toLp 2 (ι → ℝ))

private lemma coordSliceNoiseEquiv_apply {d n : ℕ} (p : Fin n × (Fin d ⊕ Fin d))
    (q : ℝ × ((j : {j : Fin n × (Fin d ⊕ Fin d) // j ≠ p}) → ℝ))
    (k : Fin n × (Fin d ⊕ Fin d)) :
    coordSliceNoiseEquiv p q k = if hk : k = p then q.1 else q.2 ⟨k, hk⟩ := by
  rcases q with ⟨t, z⟩
  change ((MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Fin n × (Fin d ⊕ Fin d) ↦ ℝ) (fun j ↦ j = p)).symm
    ((MeasurableEquiv.piUnique
      (fun _ : {j : Fin n × (Fin d ⊕ Fin d) // j = p} ↦ ℝ)).symm t, z)) k = _
  rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  dsimp only; split_ifs with hk <;> simp [hk]

private lemma coordSliceNoiseEquiv_line {d n : ℕ} (p : Fin n × (Fin d ⊕ Fin d))
    (z : (j : {j : Fin n × (Fin d ⊕ Fin d) // j ≠ p}) → ℝ) (t : ℝ) :
    coordSliceNoiseEquiv p (t, z) =
      coordSliceNoiseEquiv p (0, z) + t • EuclideanSpace.single p (1 : ℝ) := by
  ext k; simp only [coordSliceNoiseEquiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change (if hk : k = p then t else z ⟨k, hk⟩) =
    (if hk : k = p then (0 : ℝ) else z ⟨k, hk⟩) +
      t * (@Pi.single (Fin n × (Fin d ⊕ Fin d)) (fun _ ↦ ℝ) _ _ p (1 : ℝ) k)
  split_ifs with hk <;> simp [hk]

private lemma measurePreserving_coordSliceNoiseEquiv {d n : ℕ}
    (p : Fin n × (Fin d ⊕ Fin d)) :
    MeasurePreserving (coordSliceNoiseEquiv p)
      ((gaussianReal 0 1).prod
        (Measure.pi fun _ : {j : Fin n × (Fin d ⊕ Fin d) // j ≠ p} ↦ gaussianReal 0 1))
      (stdGaussian (NoiseSpace d n)) := by
  let ι := Fin n × (Fin d ⊕ Fin d)
  let μ_pi : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let μ_rest : Measure ((j : {j : ι // ¬ (j = p)}) → ℝ) :=
    Measure.pi fun _ : {j : ι // ¬ (j = p)} ↦ gaussianReal 0 1
  have hmp_split := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ gaussianReal 0 1)
    (fun j ↦ j = p)
  have hpi_sub :
      (@Measure.pi {j : ι // j = p} (fun _ ↦ ℝ) (Subtype.fintype _) _
        (fun _ ↦ gaussianReal 0 1)) =
      Measure.pi (fun _ : {j : ι // j = p} ↦ gaussianReal 0 1) := by
    congr 1; exact Subsingleton.elim _ _
  rw [hpi_sub] at hmp_split
  have hmp_p := ((measurePreserving_piUnique
    (fun _ : {j : ι // j = p} ↦ gaussianReal 0 1)).prod (MeasurePreserving.id μ_rest)).comp
    hmp_split
  have hmp_toE : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)) μ_pi
      (stdGaussian (NoiseSpace d n)) :=
    ⟨(MeasurableEquiv.toLp 2 (ι → ℝ)).measurable, ProbabilityTheory.map_pi_eq_stdGaussian⟩
  exact hmp_toE.comp hmp_p.symm

private lemma integral_inner_trajectoryCoalescenceMap_sub_eq_zero {d n : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (z zTilde : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d)
    (hΦ_cont : Continuous (trajectoryCoalescenceMap gradU γ h n z zTilde y))
    (hΦ_sq : Integrable
      (fun ξ ↦ ‖trajectoryCoalescenceMap gradU γ h n z zTilde y ξ - ξ‖ ^ 2)
      (stdGaussian (NoiseSpace d n))) :
    ∫ ξ, ⟪ξ, trajectoryCoalescenceMap gradU γ h n z zTilde y ξ - ξ⟫
      ∂(stdGaussian (NoiseSpace d n)) = 0 := by
  let ι := Fin n × (Fin d ⊕ Fin d)
  let E := NoiseSpace d n
  let μ₀ : Measure E := stdGaussian E
  let Φ := trajectoryCoalescenceMap gradU γ h n z zTilde y
  have hnorm_id : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2) μ₀ := by
    simpa using (IsGaussian.memLp_two_id (E := E)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hl_int : ∀ p : ι, Integrable (fun ξ : E ↦ ξ p * (Φ ξ - ξ) p) μ₀ := fun p ↦ by
    have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ξ p * (Φ ξ - ξ) p) μ₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) p).continuous.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) p).continuous.comp
          (hΦ_cont.sub continuous_id))).aestronglyMeasurable
    refine ((hnorm_id.add hΦ_sq).const_mul (1 / 2 : ℝ)).mono' hmeas (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs]; change |ξ p * (Φ ξ - ξ) p| ≤ (1 / 2 : ℝ) * (‖ξ‖ ^ 2 + ‖Φ ξ - ξ‖ ^ 2)
    rw [abs_mul]
    have h1 := mul_le_mul (PiLp.norm_apply_le ξ p) (PiLp.norm_apply_le (Φ ξ - ξ) p)
      (abs_nonneg _) (norm_nonneg _)
    simp only [Real.norm_eq_abs] at h1
    linarith [two_mul_le_add_sq ‖ξ‖ ‖Φ ξ - ξ‖]
  have hsum : ∫ ξ, ⟪ξ, Φ ξ - ξ⟫ ∂μ₀ = ∑ p : ι, ∫ ξ, ξ p * (Φ ξ - ξ) p ∂μ₀ := by
    rw [show (fun ξ : E ↦ ⟪ξ, Φ ξ - ξ⟫) = fun ξ ↦ ∑ p : ι, ξ p * (Φ ξ - ξ) p from
      funext fun ξ ↦ by
        dsimp only [E, ι]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]]
    exact integral_finsetSum Finset.univ (fun p _ ↦ hl_int p)
  rw [hsum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hmp := measurePreserving_coordSliceNoiseEquiv p
  have hcoord_const : ∀ (z_rest : (j : {j : ι // j ≠ p}) → ℝ) (t : ℝ),
      (Φ (coordSliceNoiseEquiv p (t, z_rest)) - coordSliceNoiseEquiv p (t, z_rest)) p =
        (Φ (coordSliceNoiseEquiv p (0, z_rest)) - coordSliceNoiseEquiv p (0, z_rest)) p := by
    intro z_rest t
    rw [coordSliceNoiseEquiv_line p z_rest t]
    exact trajectoryCoalescenceMap_sub_coord_const_of_le gradU γ h z zTilde y
      (coordSliceNoiseEquiv p (0, z_rest)) (le_refl (noiseCoordRank d n p)) t
  have hzero_slice : ∀ z_rest : (j : {j : ι // j ≠ p}) → ℝ,
      ∫ t : ℝ, coordSliceNoiseEquiv p (t, z_rest) p *
        (Φ (coordSliceNoiseEquiv p (t, z_rest)) - coordSliceNoiseEquiv p (t, z_rest)) p
        ∂(gaussianReal 0 1) = 0 := by
    intro z_rest
    have hfn :
        (fun t : ℝ ↦ coordSliceNoiseEquiv p (t, z_rest) p *
          (Φ (coordSliceNoiseEquiv p (t, z_rest)) - coordSliceNoiseEquiv p (t, z_rest)) p) =
        fun t : ℝ ↦ t *
          (Φ (coordSliceNoiseEquiv p (0, z_rest)) - coordSliceNoiseEquiv p (0, z_rest)) p := by
      ext t; simp [coordSliceNoiseEquiv_apply, hcoord_const z_rest t]
    rw [hfn, integral_mul_const, integral_id_gaussianReal, zero_mul]
  have hcomp :
      ∫ ξ, ξ p * (Φ ξ - ξ) p ∂μ₀ =
        ∫ q, coordSliceNoiseEquiv p q p *
          (Φ (coordSliceNoiseEquiv p q) - coordSliceNoiseEquiv p q) p
          ∂((gaussianReal 0 1).prod
            (Measure.pi fun _ : {j : ι // j ≠ p} ↦ gaussianReal 0 1)) :=
    (hmp.integral_comp' (fun ξ : E ↦ ξ p * (Φ ξ - ξ) p)).symm
  have hprod_int :
      Integrable (fun q ↦ coordSliceNoiseEquiv p q p *
        (Φ (coordSliceNoiseEquiv p q) - coordSliceNoiseEquiv p q) p)
        ((gaussianReal 0 1).prod
          (Measure.pi fun _ : {j : ι // j ≠ p} ↦ gaussianReal 0 1)) := by
    have hlp : Integrable (fun ξ : E ↦ ξ p * (Φ ξ - ξ) p) (stdGaussian E) := hl_int p
    rw [← hmp.map_eq] at hlp
    exact (integrable_map_measure hlp.aestronglyMeasurable
      (coordSliceNoiseEquiv p).measurable.aemeasurable).mp hlp
  rw [hcomp, integral_prod_symm _ hprod_int]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z_rest ↦ ?_)
  exact hzero_slice z_rest

/-- Unconditional Lebesgue-integral (`ℝ≥0∞`) $L^2$ total variation bound for trajectory-based
coalescence maps: for $U \in C^2$, $\gamma, h > 0$, $n > 0$, and $y_0 = \tilde z - z$,
$y_n = 0$, holds without any square-integrability hypothesis on $\Phi(\xi) - \xi$:
$$d_{\mathrm{TV}}\bigl(\pi_n(\delta_z), \pi_n(\delta_{\tilde z})\bigr) \le \frac{1}{2}
\Bigl(\mathbb{E}\bigl[|\Phi(\xi) - \xi|^2\bigr]\Bigr)^{1/2}.$$ -/
theorem dTV_obaboLaw_le_trajectoryCoalescenceMap_lintegral {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (z zTilde : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d)
    (hy0 : y 0 = zTilde - z) (hyn : y ⟨n, Nat.lt_succ_self n⟩ = 0) :
    ENNReal.ofReal (dTV (obaboLaw (gradient U) γ h n z)
        (obaboLaw (gradient U) γ h n zTilde)) ≤
      (1 / 2 : ℝ≥0∞) *
        (∫⁻ ξ, ENNReal.ofReal
          (‖trajectoryCoalescenceMap (gradient U) γ h n z zTilde y ξ - ξ‖ ^ 2)
          ∂(stdGaussian (NoiseSpace d n))) ^ (1 / 2 : ℝ) := by
  have hgrad : ContDiff ℝ 1 (gradient U) := contDiff_gradient_of_contDiff_two hU
  obtain ⟨hΦ_diff, hΦ_bij, _, _, _, _, _, hΦ_abs_det⟩ :=
    trajectoryCoalescenceMap_diffeo hU hγ hh n z zTilde y hy0
  have hcoal :=
    isCoalescenceMap_trajectoryCoalescenceMap (gradient U) hγ hh hn z zTilde y hy0 hyn
  have htv1 := dTV_obaboLaw_le_of_isCoalescenceMap hgrad.continuous.measurable
    hΦ_diff.continuous.measurable hcoal
  exact (ENNReal.ofReal_le_ofReal htv1).trans
    (dTV_stdGaussian_map_unitLowerTriangular_le_lintegral hΦ_diff hΦ_bij hΦ_abs_det
      (integral_inner_trajectoryCoalescenceMap_sub_eq_zero (gradient U) γ h z zTilde y
        hΦ_diff.continuous))

/-- Real Bochner-integral $L^2$ total variation bound for trajectory-based coalescence maps:
for $U \in C^2$, $\gamma, h > 0$, $n > 0$, and $y_0 = \tilde z - z$, $y_n = 0$,
$$d_{\mathrm{TV}}\bigl(\pi_n(\delta_z), \pi_n(\delta_{\tilde z})\bigr) \le \frac{1}{2}
\Bigl(\mathbb{E}\bigl[|\Phi(\xi) - \xi|^2\bigr]\Bigr)^{1/2}.$$ -/
theorem dTV_obaboLaw_le_trajectoryCoalescenceMap {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (z zTilde : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d)
    (hy0 : y 0 = zTilde - z) (hyn : y ⟨n, Nat.lt_succ_self n⟩ = 0)
    (hΦ_sq : Integrable
      (fun ξ ↦ ‖trajectoryCoalescenceMap (gradient U) γ h n z zTilde y ξ - ξ‖ ^ 2)
      (stdGaussian (NoiseSpace d n))) :
    dTV (obaboLaw (gradient U) γ h n z) (obaboLaw (gradient U) γ h n zTilde) ≤
      (1 / 2 : ℝ) * √(∫ ξ,
        ‖trajectoryCoalescenceMap (gradient U) γ h n z zTilde y ξ - ξ‖ ^ 2
        ∂(stdGaussian (NoiseSpace d n))) := by
  have hgrad : ContDiff ℝ 1 (gradient U) := contDiff_gradient_of_contDiff_two hU
  obtain ⟨hΦ_diff, hΦ_bij, _, _, _, _, _, hΦ_abs_det⟩ :=
    trajectoryCoalescenceMap_diffeo hU hγ hh n z zTilde y hy0
  have hcoal :=
    isCoalescenceMap_trajectoryCoalescenceMap (gradient U) hγ hh hn z zTilde y hy0 hyn
  have htv1 := dTV_obaboLaw_le_of_isCoalescenceMap hgrad.continuous.measurable
    hΦ_diff.continuous.measurable hcoal
  have hcross :
      ∫ ξ, ⟪ξ, trajectoryCoalescenceMap (gradient U) γ h n z zTilde y ξ - ξ⟫
        ∂(stdGaussian (NoiseSpace d n)) = 0 :=
    integral_inner_trajectoryCoalescenceMap_sub_eq_zero (gradient U) γ h z zTilde y
      hΦ_diff.continuous hΦ_sq
  exact htv1.trans
    (dTV_stdGaussian_map_unitLowerTriangular_le hΦ_diff hΦ_bij hΦ_abs_det hΦ_sq hcross)

/-- **Remark 3.17** (`\label{rem: KL Renyi extension}`): Kullback–Leibler divergence analogue of
Corollary 3.12 for trajectory-based coalescence maps. By the data-processing inequality for KL
divergence and Lemma 3.11 ($\det D\Psi^n_{z,\tilde z} \equiv 1$,
$\mathrm{tr}(D\Psi^n_{z,\tilde z} - I) \equiv 0$),
$$D_{\mathrm{KL}}\bigl(\pi_n(\delta_z) \,\|\, \pi_n(\delta_{\tilde z})\bigr)
\le \frac{1}{2}\,\mathbb{E}\bigl[|\Psi^n_{z,\tilde z}(\xi) - \xi|^2\bigr].$$ -/
theorem klDiv_obaboLaw_le_trajectoryCoalescenceMap {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (z zTilde : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d)
    (hy0 : y 0 = zTilde - z) (hyn : y ⟨n, Nat.lt_succ_self n⟩ = 0)
    (hΦ_sq : Integrable
      (fun ξ ↦ ‖trajectoryCoalescenceMap (gradient U) γ h n z zTilde y ξ - ξ‖ ^ 2)
      (stdGaussian (NoiseSpace d n))) :
    InformationTheory.klDiv (obaboLaw (gradient U) γ h n z)
        (obaboLaw (gradient U) γ h n zTilde) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ξ,
        ‖trajectoryCoalescenceMap (gradient U) γ h n z zTilde y ξ - ξ‖ ^ 2
        ∂(stdGaussian (NoiseSpace d n))) := by
  set Φ := trajectoryCoalescenceMap (gradient U) γ h n z zTilde y
  set f := obaboMultiStep (gradient U) γ h n zTilde
  have hdiffeo := trajectoryCoalescenceMap_diffeo hU hγ hh n z zTilde y hy0
  have hf_meas : Measurable f :=
    measurable_obaboMultiStep (contDiff_gradient_of_contDiff_two hU).continuous.measurable γ h n
      zTilde
  have hΦ_meas : Measurable Φ := hdiffeo.1.continuous.measurable
  have hlaw_z : obaboLaw (gradient U) γ h n z = ((stdGaussian (NoiseSpace d n)).map Φ).map f := by
    rw [obaboLaw_def, Measure.map_map hf_meas hΦ_meas]
    congr 1
    exact funext fun ξ ↦ (((isCoalescenceMap_iff _ _ _ _ _ _ _).mp
      (isCoalescenceMap_trajectoryCoalescenceMap (gradient U) hγ hh hn z zTilde y hy0 hyn)).2
        ξ).symm
  have : IsProbabilityMeasure ((stdGaussian (NoiseSpace d n)).map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr inferInstance
  rw [hlaw_z, obaboLaw_def]
  exact (InformationTheory.klDiv_map_le ((stdGaussian (NoiseSpace d n)).map Φ)
    (stdGaussian (NoiseSpace d n)) hf_meas).trans_eq
    (klDiv_stdGaussian_map_unitLowerTriangular_eq hdiffeo.1 hdiffeo.2.1 hdiffeo.2.2.2.2.2.2.2 hΦ_sq
      (integral_inner_trajectoryCoalescenceMap_sub_eq_zero (gradient U) γ h z zTilde y
        hdiffeo.1.continuous hΦ_sq))

end DiffeoAndTVBound

end Papers.arxiv_2605_31088
