module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Y. Chitov, "Unwithered Majorana
   fermions in the bulk of a quantum chain", arXiv:2607.29615 (v1),
   https://arxiv.org/abs/2607.29615v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29615.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Disorder Line, Factorized Ground States, and Spin Observables of the Quantum XY Chain

This module formalizes the disorder-line parameterization, Lee–Yang root merging, factorized
spin and Majorana ground states, local Majorana move rules, single-site and two-site spin
observables, and ground-state energy identities for the quantum spin-$1/2$ $XY$ chain on
`QubitSpace N` (`arXiv:2607.29615v1`), proved under standard Lean axioms.

## Source correspondence

- Gennady Y. Chitov, "Unwithered Majorana fermions in the bulk of a quantum chain",
  `Bulk-Majorana-DL.tex` (`arXiv:2607.29615v1`):
  - `\label{DLs}`, `\label{CorrL}`: `isDisorderLine`, `disorderLineGamma`,
    `disorderLineField`, `isDisorderLine_disorderLineParams`,
    `exists_disorderLineParams_of_nonneg`, `exists_disorderLineParams`,
    `cos_two_mul_eq_sqrt_div`, `sin_two_mul_eq_sqrt_div`, `leeYangRootPlus_disorderLine`,
    `leeYangRootMinus_disorderLine`, `invCorrelationLength`
  - `\label{GSpmMaj}`, `\label{AB}`:
    `fockVacuumState`, `majoranaAOp_fockVacuumState_eq_I_smul_majoranaBOp`,
    `disorderLineSpinState`, `majoranaFactorOp`, `disorderLineMajoranaState`,
    `disorderLineMajoranaState_eq_disorderLineSpinState`
  - `\label{NormLoc}`, `\label{BLocAv}`: `inner_disorderLineSpinState_self`,
    `inner_disorderLineSpinState_neg_pos`, `inner_disorderLineSpinState_neg_pos_eq_exp`,
    `tendsto_inner_disorderLineSpinState_neg_pos`, `pauliZOp_disorderLineSpinState`,
    `xyParityOp_disorderLineSpinState`, `inner_xyParityOp_disorderLineSpinState`,
    `majoranaAOp_comp_majoranaFactorOp_of_ne`, `majoranaBOp_comp_majoranaFactorOp_of_ne`,
    `inner_majoranaAOp_zero_disorderLineSpinState`,
    `inner_majoranaAOp_zero_disorderLineSpinState_neg_pos`,
    `inner_majoranaBOp_zero_disorderLineSpinState`,
    `inner_I_smul_majoranaBOp_zero_disorderLineSpinState_neg_pos`,
    `inner_I_smul_majoranaBOp_single_site_neg_pos`
  - `\label{mxDL}`,
    `\label{HPMspin}`: `inner_pauliXOp_disorderLineSpinState`,
    `inner_pauliZOp_disorderLineSpinState`, `inner_pauliYOp_disorderLineSpinState`,
    `inner_pauliXOp_comp_pauliXOp_disorderLineSpinState`,
    `inner_pauliYOp_comp_pauliYOp_disorderLineSpinState`,
    `inner_pauliZOp_comp_pauliZOp_disorderLineSpinState`,
    `xySpinHamiltonianPeriodic_disorderLineSpinState`,
    `inner_xySpinHamiltonianPeriodic_disorderLineSpinState`,
    `inner_xySpinHamiltonianPeriodic_disorderLineSpinState_landau_form`,
    `inner_xySpinHamiltonianOpen_disorderLineSpinState`, `landauEnergyFunctional_ge`,
    `landauEnergyFunctional_eq_at_magnetization`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29615

open scoped InnerProductSpace
open QuantumInformation

section DisorderLineGeometry

/-- The disorder line $\gamma^2 + h^2 = 1$ in the $(\gamma, h)$ parameter plane (`\eqref{DLs}`). -/
def isDisorderLine (γ h : ℝ) : Prop :=
  γ ^ 2 + h ^ 2 = 1

/-- Definitional characterization of `isDisorderLine`. -/
lemma isDisorderLine_iff (γ h : ℝ) : isDisorderLine γ h ↔ γ ^ 2 + h ^ 2 = 1 :=
  Iff.rfl

/-- Anisotropy $\gamma(\theta) = \sin^2(2\theta) / (1 + \cos^2(2\theta))$ on the disorder line. -/
noncomputable def disorderLineGamma (θ : ℝ) : ℝ :=
  Real.sin (2 * θ) ^ 2 / (1 + Real.cos (2 * θ) ^ 2)

/-- Definitional evaluation of `disorderLineGamma`. -/
@[simp, grind =]
lemma disorderLineGamma_apply (θ : ℝ) :
    disorderLineGamma θ = Real.sin (2 * θ) ^ 2 / (1 + Real.cos (2 * θ) ^ 2) := by
  dsimp only [disorderLineGamma]

/-- Transverse field $h(\theta) = 2\cos(2\theta) / (1 + \cos^2(2\theta))$ on the disorder line. -/
noncomputable def disorderLineField (θ : ℝ) : ℝ :=
  2 * Real.cos (2 * θ) / (1 + Real.cos (2 * θ) ^ 2)

/-- Definitional evaluation of `disorderLineField`. -/
@[simp, grind =]
lemma disorderLineField_apply (θ : ℝ) :
    disorderLineField θ = 2 * Real.cos (2 * θ) / (1 + Real.cos (2 * θ) ^ 2) := by
  dsimp only [disorderLineField]

private lemma one_add_cos_sq_pos (θ : ℝ) : 0 < 1 + Real.cos (2 * θ) ^ 2 := by positivity

/-- $(\gamma(\theta), h(\theta))$ lies on the disorder circle $\gamma^2 + h^2 = 1$
(`\eqref{DLs}`). -/
theorem isDisorderLine_disorderLineParams (θ : ℝ) :
    isDisorderLine (disorderLineGamma θ) (disorderLineField θ) := by
  rw [isDisorderLine_iff, disorderLineGamma_apply, disorderLineField_apply,
    eq_sub_of_add_eq (Real.sin_sq_add_cos_sq (2 * θ))]
  field_simp [ne_of_gt (one_add_cos_sq_pos θ)]; ring

/-- Surjectivity onto the $\gamma \ge 0$ disorder semicircle (`\eqref{DLs}`): every $(\gamma, h)$
with $\gamma^2 + h^2 = 1$ and $\gamma \ge 0$ equals $(\gamma(\theta), h(\theta))$ for some
$\theta \in [0, \pi/2]$. -/
theorem exists_disorderLineParams_of_nonneg {γ h : ℝ} (hdl : isDisorderLine γ h) (hγ : 0 ≤ γ) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      disorderLineGamma θ = γ ∧ disorderLineField θ = h := by
  rw [isDisorderLine_iff] at hdl
  have h1γ : 0 < 1 + γ := by linarith
  let c : ℝ := h / (1 + γ)
  have hc_sq : 1 - c ^ 2 = 2 * γ / (1 + γ) := by
    dsimp [c]; field_simp [h1γ.ne']; nlinarith
  have hc_le : c ^ 2 ≤ 1 := by
    have : 0 ≤ 2 * γ / (1 + γ) := div_nonneg (by linarith) h1γ.le
    linarith
  have hc_abs : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  refine ⟨Real.arccos c / 2, ⟨div_nonneg (Real.arccos_nonneg c) (by norm_num),
    div_le_div_of_nonneg_right (Real.arccos_le_pi c) (by norm_num)⟩, ?_⟩
  have hcos : Real.cos (2 * (Real.arccos c / 2)) = c := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos hc_abs.1 hc_abs.2]
  have hsin_sq : Real.sin (2 * (Real.arccos c / 2)) ^ 2 = 2 * γ / (1 + γ) := by
    have := Real.sin_sq_add_cos_sq (2 * (Real.arccos c / 2))
    rw [hcos] at this; linarith
  have hden : 1 + c ^ 2 = 2 / (1 + γ) := by
    dsimp [c]; field_simp [h1γ.ne']; nlinarith
  rw [disorderLineGamma_apply, disorderLineField_apply, hcos, hsin_sq, hden]
  refine ⟨?_, ?_⟩
  · field_simp [h1γ.ne']
  · dsimp [c]; field_simp [h1γ.ne']

/-- Full circle coverage (`\eqref{DLs}`): every point $(\gamma, h)$ on the disorder circle
$\gamma^2 + h^2 = 1$ equals $(\pm\gamma(\theta), h(\theta))$ for some $\theta \in [0, \pi/2]$. -/
theorem exists_disorderLineParams {γ h : ℝ} (hdl : isDisorderLine γ h) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      (disorderLineGamma θ = γ ∨ -disorderLineGamma θ = γ) ∧ disorderLineField θ = h := by
  rcases le_total 0 γ with hγ | hγ
  · obtain ⟨θ, hθ, h1, h2⟩ := exists_disorderLineParams_of_nonneg hdl hγ
    exact ⟨θ, hθ, Or.inl h1, h2⟩
  · have hdl' : isDisorderLine (-γ) h := by
      rw [isDisorderLine_iff] at hdl ⊢; nlinarith
    obtain ⟨θ, hθ, h1, h2⟩ := exists_disorderLineParams_of_nonneg hdl' (by linarith)
    exact ⟨θ, hθ, Or.inr (by linarith), h2⟩

/-- Closed form $1 + \gamma(\theta) = 2 / (1 + \cos^2(2\theta))$. -/
lemma one_add_disorderLineGamma (θ : ℝ) :
    1 + disorderLineGamma θ = 2 / (1 + Real.cos (2 * θ) ^ 2) := by
  rw [disorderLineGamma_apply]
  have hsc := Real.sin_sq_add_cos_sq (2 * θ)
  field_simp [ne_of_gt (one_add_cos_sq_pos θ)]; linarith

/-- Positivity of $1 + \gamma(\theta)$ for all $\theta \in \mathbb{R}$. -/
lemma one_add_disorderLineGamma_pos (θ : ℝ) : 0 < 1 + disorderLineGamma θ := by
  rw [one_add_disorderLineGamma]; exact div_pos two_pos (one_add_cos_sq_pos θ)

/-- Closed form $1 - \gamma(\theta) = 2\cos^2(2\theta) / (1 + \cos^2(2\theta))$. -/
lemma one_sub_disorderLineGamma (θ : ℝ) :
    1 - disorderLineGamma θ = 2 * Real.cos (2 * θ) ^ 2 / (1 + Real.cos (2 * θ) ^ 2) := by
  rw [disorderLineGamma_apply]
  have hsc := Real.sin_sq_add_cos_sq (2 * θ)
  field_simp [ne_of_gt (one_add_cos_sq_pos θ)]; linarith

/-- Ratio identity $\cos(2\theta) = h(\theta) / (1 + \gamma(\theta))$. -/
theorem cos_two_mul_eq_field_div_one_add_gamma (θ : ℝ) :
    Real.cos (2 * θ) = disorderLineField θ / (1 + disorderLineGamma θ) := by
  rw [disorderLineField_apply, one_add_disorderLineGamma]
  field_simp [ne_of_gt (one_add_cos_sq_pos θ)]

/-- Root identity $\cos(2\theta) = \sqrt{(1 - \gamma(\theta)) / (1 + \gamma(\theta))}$
when $\cos(2\theta) \ge 0$ (`\eqref{ThetaLam}`). -/
theorem cos_two_mul_eq_sqrt_div {θ : ℝ} (hθ : 0 ≤ Real.cos (2 * θ)) :
    Real.cos (2 * θ) = Real.sqrt ((1 - disorderLineGamma θ) / (1 + disorderLineGamma θ)) := by
  rw [one_sub_disorderLineGamma, one_add_disorderLineGamma,
    show (2 * Real.cos (2 * θ) ^ 2 / (1 + Real.cos (2 * θ) ^ 2)) /
      (2 / (1 + Real.cos (2 * θ) ^ 2)) = Real.cos (2 * θ) ^ 2 by
      field_simp [ne_of_gt (one_add_cos_sq_pos θ)], Real.sqrt_sq hθ]

/-- Sine identity $\sin(2\theta) = \sqrt{2\gamma(\theta) / (1 + \gamma(\theta))}$
when $\sin(2\theta) \ge 0$. -/
theorem sin_two_mul_eq_sqrt_div {θ : ℝ} (hθ : 0 ≤ Real.sin (2 * θ)) :
    Real.sin (2 * θ) = Real.sqrt (2 * disorderLineGamma θ / (1 + disorderLineGamma θ)) := by
  rw [one_add_disorderLineGamma, disorderLineGamma_apply,
    show 2 * (Real.sin (2 * θ) ^ 2 / (1 + Real.cos (2 * θ) ^ 2)) /
      (2 / (1 + Real.cos (2 * θ) ^ 2)) = Real.sin (2 * θ) ^ 2 by
      field_simp [ne_of_gt (one_add_cos_sq_pos θ)], Real.sqrt_sq hθ]

/-- Upper Lee–Yang root $\lambda_+(\gamma, h) = (h + \sqrt{h^2 + \gamma^2 - 1}) / (1 + \gamma)$. -/
noncomputable def leeYangRootPlus (γ h : ℝ) : ℝ := (h + Real.sqrt (h ^ 2 + γ ^ 2 - 1)) / (1 + γ)

/-- Definitional evaluation of `leeYangRootPlus`. -/
@[simp, grind =]
lemma leeYangRootPlus_apply (γ h : ℝ) :
    leeYangRootPlus γ h = (h + Real.sqrt (h ^ 2 + γ ^ 2 - 1)) / (1 + γ) := by
  dsimp only [leeYangRootPlus]

/-- Lower Lee–Yang root $\lambda_-(\gamma, h) = (h - \sqrt{h^2 + \gamma^2 - 1}) / (1 + \gamma)$. -/
noncomputable def leeYangRootMinus (γ h : ℝ) : ℝ := (h - Real.sqrt (h ^ 2 + γ ^ 2 - 1)) / (1 + γ)

/-- Definitional evaluation of `leeYangRootMinus`. -/
@[simp, grind =]
lemma leeYangRootMinus_apply (γ h : ℝ) :
    leeYangRootMinus γ h = (h - Real.sqrt (h ^ 2 + γ ^ 2 - 1)) / (1 + γ) := by
  dsimp only [leeYangRootMinus]

/-- Coalescence of the upper Lee–Yang root $\lambda_+ = \cos(2\theta)$ on the disorder line
(`\eqref{ThetaLam}`). -/
theorem leeYangRootPlus_disorderLine (θ : ℝ) :
    leeYangRootPlus (disorderLineGamma θ) (disorderLineField θ) = Real.cos (2 * θ) := by
  have h := (isDisorderLine_iff _ _).mp (isDisorderLine_disorderLineParams θ)
  rw [leeYangRootPlus_apply, show disorderLineField θ ^ 2 + disorderLineGamma θ ^ 2 - 1 = 0 by
    linarith, Real.sqrt_zero, add_zero, ← cos_two_mul_eq_field_div_one_add_gamma]

/-- Coalescence of the lower Lee–Yang root $\lambda_- = \cos(2\theta)$ on the disorder line
(`\eqref{ThetaLam}`). -/
theorem leeYangRootMinus_disorderLine (θ : ℝ) :
    leeYangRootMinus (disorderLineGamma θ) (disorderLineField θ) = Real.cos (2 * θ) := by
  have h := (isDisorderLine_iff _ _).mp (isDisorderLine_disorderLineParams θ)
  rw [leeYangRootMinus_apply, show disorderLineField θ ^ 2 + disorderLineGamma θ ^ 2 - 1 = 0 by
    linarith, Real.sqrt_zero, sub_zero, ← cos_two_mul_eq_field_div_one_add_gamma]

/-- Inverse correlation length $\xi^{-1}(\theta) = -\ln \cos(2\theta)$ (`\eqref{CorrL}`). -/
noncomputable def invCorrelationLength (θ : ℝ) : ℝ := -Real.log (Real.cos (2 * θ))

/-- Definitional evaluation of `invCorrelationLength`. -/
@[simp, grind =]
lemma invCorrelationLength_apply (θ : ℝ) :
    invCorrelationLength θ = -Real.log (Real.cos (2 * θ)) := by
  dsimp only [invCorrelationLength]

end DisorderLineGeometry

section FactorizedStates

/-- The Dirac Fock vacuum $|0\rangle = \bigotimes_{i=0}^{N-1} |\downarrow_i\rangle$
(`ket (fun _ ↦ true)`, `\eqref{Vac}`). -/
noncomputable def fockVacuumState (N : ℕ) : QubitSpace N := ket (fun _ : Fin N ↦ true)

/-- Definitional representation of `fockVacuumState N`. -/
lemma fockVacuumState_def (N : ℕ) : fockVacuumState N = ket (fun _ : Fin N ↦ true) := by
  dsimp only [fockVacuumState]

/-- Coordinate evaluation of `fockVacuumState N`. -/
@[simp, grind =]
lemma fockVacuumState_apply (N : ℕ) (x : Fin N → Bool) :
    (fockVacuumState N).ofLp x = if x = fun _ ↦ true then 1 else 0 := by
  simp [fockVacuumState_def]

/-- Majorana vacuum annihilation identity $a_i |0\rangle = i b_i |0\rangle$ (`\eqref{Vac}`). -/
theorem majoranaAOp_fockVacuumState_eq_I_smul_majoranaBOp {N : ℕ} (i : Fin N) :
    majoranaAOp i (fockVacuumState N) = Complex.I • majoranaBOp i (fockVacuumState N) :=
  (I_smul_majoranaBOp_ket_true i).symm

private noncomputable def localDisorderAmp (s : Bool) (θ : ℝ) (b : Bool) : ℂ :=
  if b then (if s then (1 : ℂ) else -1) * (Real.sin θ : ℂ) else (Real.cos θ : ℂ)

private lemma localDisorderAmp_not_sign (s : Bool) (θ : ℝ) (b : Bool) :
    localDisorderAmp (!s) θ b = (bitSpin b : ℂ) * localDisorderAmp s θ b := by
  cases s <;> cases b <;> simp [localDisorderAmp]

private lemma star_localDisorderAmp (s : Bool) (θ : ℝ) (b : Bool) :
    starRingEnd ℂ (localDisorderAmp s θ b) = localDisorderAmp s θ b := by
  cases s <;> cases b <;> simp only [localDisorderAmp, Bool.false_eq_true, ↓reduceIte,
    Complex.conj_ofReal, map_mul, map_one, map_neg]

/-- Factorized spin-basis disorder-line ground state
$|\Psi^\pm(\theta)\rangle = \bigotimes_{i=0}^{N-1} (\cos\theta |\uparrow_i\rangle \pm
\sin\theta |\downarrow_i\rangle)$ (`\eqref{GSpm}`), where `s = true` gives $|\Psi^+\rangle$ and
`s = false` gives $|\Psi^-\rangle$. -/
noncomputable def disorderLineSpinState (N : ℕ) (s : Bool) (θ : ℝ) : QubitSpace N :=
  WithLp.toLp 2 (fun x : Fin N → Bool ↦
    ∏ i : Fin N, if x i then (if s then (1 : ℂ) else -1) * (Real.sin θ : ℂ) else (Real.cos θ : ℂ))

/-- Definitional representation of `disorderLineSpinState N s θ`. -/
lemma disorderLineSpinState_def (N : ℕ) (s : Bool) (θ : ℝ) :
    disorderLineSpinState N s θ =
      WithLp.toLp 2 (fun x : Fin N → Bool ↦
        ∏ i : Fin N,
          if x i then (if s then (1 : ℂ) else -1) * (Real.sin θ : ℂ) else (Real.cos θ : ℂ)) := by
  dsimp only [disorderLineSpinState]

/-- Coordinate evaluation of `disorderLineSpinState N s θ`. -/
@[simp, grind =]
lemma disorderLineSpinState_apply (N : ℕ) (s : Bool) (θ : ℝ) (x : Fin N → Bool) :
    (disorderLineSpinState N s θ).ofLp x =
      ∏ i : Fin N,
        if x i then (if s then (1 : ℂ) else -1) * (Real.sin θ : ℂ) else (Real.cos θ : ℂ) := by
  dsimp only [disorderLineSpinState]

/-- Local Majorana factor operator $\Psi^\pm_i = a_i \cos\theta \pm \sin\theta$ on `QubitSpace N`
(`\eqref{GSpmMaj}`). -/
noncomputable def majoranaFactorOp (N : ℕ) (s : Bool) (θ : ℝ) (i : Fin N) :
    QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (Real.cos θ : ℂ) • majoranaAOp i + ((if s then (1 : ℂ) else -1) * (Real.sin θ : ℂ)) • LinearMap.id

/-- Definitional expansion of `majoranaFactorOp N s θ i`. -/
lemma majoranaFactorOp_def (N : ℕ) (s : Bool) (θ : ℝ) (i : Fin N) :
    majoranaFactorOp N s θ i =
      (Real.cos θ : ℂ) • majoranaAOp i +
        ((if s then (1 : ℂ) else -1) * (Real.sin θ : ℂ)) • LinearMap.id := by
  dsimp only [majoranaFactorOp]

/-- Evaluation of `majoranaFactorOp N s θ i` on a state vector. -/
@[simp, grind =]
lemma majoranaFactorOp_apply (N : ℕ) (s : Bool) (θ : ℝ) (i : Fin N) (ψ : QubitSpace N) :
    majoranaFactorOp N s θ i ψ =
      (Real.cos θ : ℂ) • majoranaAOp i ψ +
        ((if s then (1 : ℂ) else -1) * (Real.sin θ : ℂ)) • ψ := by
  dsimp only [majoranaFactorOp]; rfl

/-- Ordered Majorana product state
$|\Psi^\pm(\theta)\rangle = \Psi^\pm_0 \Psi^\pm_1 \cdots \Psi^\pm_{N-1} |0\rangle$
(`\eqref{GSpmMaj}`). -/
noncomputable def disorderLineMajoranaState (N : ℕ) (s : Bool) (θ : ℝ) : QubitSpace N :=
  (List.ofFn (majoranaFactorOp N s θ)).foldr (· ∘ₗ ·) LinearMap.id (fockVacuumState N)

/-- Definitional expansion of `disorderLineMajoranaState N s θ`. -/
lemma disorderLineMajoranaState_def (N : ℕ) (s : Bool) (θ : ℝ) :
    disorderLineMajoranaState N s θ =
      (List.ofFn (majoranaFactorOp N s θ)).foldr (· ∘ₗ ·) LinearMap.id (fockVacuumState N) := by
  dsimp only [disorderLineMajoranaState]

private noncomputable def headDownEmbed {N : ℕ} (ψ : QubitSpace N) : QubitSpace (N + 1) :=
  WithLp.toLp 2 (fun y : Fin (N + 1) → Bool ↦ if y 0 then ψ.ofLp (fun i ↦ y i.succ) else 0)

private lemma headDownEmbed_fockVacuumState (N : ℕ) :
    headDownEmbed (fockVacuumState N) = fockVacuumState (N + 1) := by
  ext y; simp only [headDownEmbed, fockVacuumState_apply]
  by_cases hy : y = fun _ ↦ true
  · subst hy; simp
  · split_ifs with hy0 hsub
    · exact False.elim (hy (funext fun j ↦ Fin.cases hy0 (congr_fun hsub) j))
    · rfl
    · rfl

private lemma majoranaAOp_succ_headDownEmbed {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    majoranaAOp i.succ (headDownEmbed ψ) = headDownEmbed (majoranaAOp i ψ) := by
  ext y
  simp only [majoranaAOp_apply, jordanWignerStringOp_apply, pauliXOp_apply,
    PiLp.smul_apply, smul_eq_mul, headDownEmbed]
  rw [bitFlip_ne y (Fin.succ_ne_zero i).symm]
  by_cases hy0 : y 0 = true
  · simp only [hy0, ↓reduceIte]
    have htail :
        (fun j : Fin N ↦ bitFlip i.succ y j.succ) = bitFlip i (fun j : Fin N ↦ y j.succ) :=
      funext fun j ↦ by simp [bitFlip_eval]
    have hfin : Finset.univ.filter (fun k : Fin (N + 1) ↦ k.1 < i.succ.1) =
        insert (0 : Fin (N + 1)) ((Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1)).map
          ⟨Fin.succ, Fin.succ_injective N⟩) := by
      ext k; exact Fin.cases (by simp) (fun _ ↦ by simp) k
    rw [htail, hfin, Finset.prod_insert (by simp), Finset.prod_map]
    simp only [hy0, bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one,
      Function.Embedding.coeFn_mk, Fin.val_succ, pow_succ', neg_one_mul]; ring
  · simp [hy0]

private lemma foldr_ofFn_headDownEmbed :
    ∀ {N M : ℕ} (f : Fin N → QubitSpace M →ₗ[ℂ] QubitSpace M)
      (g : Fin N → QubitSpace (M + 1) →ₗ[ℂ] QubitSpace (M + 1)),
      (∀ i ψ, g i (headDownEmbed ψ) = headDownEmbed (f i ψ)) →
      ∀ ψ : QubitSpace M,
        (List.ofFn g).foldr (· ∘ₗ ·) LinearMap.id (headDownEmbed ψ) =
          headDownEmbed ((List.ofFn f).foldr (· ∘ₗ ·) LinearMap.id ψ)
  | 0, _, _, _, _, _ => by simp
  | _ + 1, _, f, g, hfg, ψ => by
    rw [List.ofFn_succ, List.foldr_cons, LinearMap.comp_apply, List.ofFn_succ, List.foldr_cons,
      LinearMap.comp_apply, foldr_ofFn_headDownEmbed (fun i ↦ f i.succ) (fun i ↦ g i.succ)
        (fun i ↦ hfg i.succ), hfg 0]

/-- **Exact Spin–Majorana State Equivalence (`\eqref{GSpmMaj}` = `\eqref{GSpm}`)**: for every chain
length $N \in \mathbb{N}$, sign $s \in \mathrm{Bool}$, and parameter $\theta \in \mathbb{R}$,
$\Psi^\pm_0 \cdots \Psi^\pm_{N-1} |0\rangle = |\Psi^\pm(\theta)\rangle$. -/
theorem disorderLineMajoranaState_eq_disorderLineSpinState (N : ℕ) (s : Bool) (θ : ℝ) :
    disorderLineMajoranaState N s θ = disorderLineSpinState N s θ := by
  induction N with
  | zero =>
    ext x
    simp [disorderLineMajoranaState_def, disorderLineSpinState_apply,
      Subsingleton.elim x (fun _ ↦ true)]
  | succ N ih =>
    have hsucc : ∀ (i : Fin N) (ψ : QubitSpace N),
        majoranaFactorOp (N + 1) s θ i.succ (headDownEmbed ψ) =
          headDownEmbed (majoranaFactorOp N s θ i ψ) := fun i ψ ↦ by
      rw [majoranaFactorOp_apply, majoranaFactorOp_apply, majoranaAOp_succ_headDownEmbed]
      ext y; simp only [headDownEmbed, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    have hfold : (List.ofFn (fun i : Fin N ↦ majoranaFactorOp (N + 1) s θ i.succ)).foldr
          (· ∘ₗ ·) LinearMap.id (fockVacuumState (N + 1)) =
          headDownEmbed (disorderLineSpinState N s θ) := by
      rw [← headDownEmbed_fockVacuumState, ← ih, disorderLineMajoranaState_def]
      exact foldr_ofFn_headDownEmbed (majoranaFactorOp N s θ) _ hsucc (fockVacuumState N)
    rw [disorderLineMajoranaState_def, List.ofFn_succ, List.foldr_cons, LinearMap.comp_apply, hfold]
    ext y
    simp only [majoranaFactorOp_apply, majoranaAOp_apply, jordanWignerStringOp_apply,
      pauliXOp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, headDownEmbed,
      disorderLineSpinState_apply]
    have hempty : Finset.univ.filter (fun k : Fin (N + 1) ↦ k.1 < (0 : Fin (N + 1)).1) = ∅ := by
      ext k; simp
    rw [hempty, Finset.prod_empty, Fin.val_zero, pow_zero, one_mul, one_mul, Fin.prod_univ_succ,
      Finset.prod_congr rfl fun i _ ↦ by rw [bitFlip_ne y (Fin.succ_ne_zero i)]]
    by_cases hy0 : y 0 = true
    · simp [hy0]
    · simp [Bool.eq_false_iff.mpr hy0]

end FactorizedStates

section OverlapsAndMoveRules

private noncomputable def productState {N : ℕ} (f : Fin N → Bool → ℂ) : QubitSpace N :=
  WithLp.toLp 2 (fun x : Fin N → Bool ↦ ∏ i : Fin N, f i (x i))

private lemma disorderLineSpinState_eq_productState (N : ℕ) (s : Bool) (θ : ℝ) :
    disorderLineSpinState N s θ = productState (fun _ b ↦ localDisorderAmp s θ b) := by
  ext x; simp [disorderLineSpinState_apply, productState, localDisorderAmp]

private lemma inner_productState {N : ℕ} (f g : Fin N → Bool → ℂ) :
    ⟪productState f, productState g⟫_ℂ = ∏ i : Fin N,
      (starRingEnd ℂ (f i false) * g i false + starRingEnd ℂ (f i true) * g i true) := by
  rw [PiLp.inner_apply, Finset.sum_congr rfl fun x _ ↦ by
    simp only [productState, RCLike.inner_apply, map_prod]
    rw [mul_comm, ← Finset.prod_mul_distrib]]
  simpa [Fintype.sum_bool, add_comm] using
    (Fintype.prod_sum (fun i b ↦ starRingEnd ℂ (f i b) * g i b)).symm

private lemma inner_single_site_productState {N : ℕ} (f₁ f₂ : Fin N → Bool → ℂ)
    (g : Bool → ℂ) (i : Fin N) (cRest cSelf : ℂ)
    (hself : starRingEnd ℂ (f₁ i false) * g false + starRingEnd ℂ (f₁ i true) * g true = cSelf)
    (hrest : ∀ j, j ≠ i →
      starRingEnd ℂ (f₁ j false) * f₂ j false + starRingEnd ℂ (f₁ j true) * f₂ j true = cRest) :
    ⟪productState f₁, productState (Function.update f₂ i g)⟫_ℂ = cSelf * cRest ^ (N - 1) := by
  rw [inner_productState,
    ← Finset.mul_prod_erase (Finset.univ : Finset (Fin N)) _ (Finset.mem_univ i),
    show starRingEnd ℂ (f₁ i false) * Function.update f₂ i g i false +
        starRingEnd ℂ (f₁ i true) * Function.update f₂ i g i true = cSelf by
      simpa only [Function.update_self] using hself,
    Finset.prod_eq_pow_card fun j hj ↦ by
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [Function.update_of_ne hji]; exact hrest j hji,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma local_norm_sq (s : Bool) (θ : ℝ) :
    starRingEnd ℂ (localDisorderAmp s θ false) * localDisorderAmp s θ false +
      starRingEnd ℂ (localDisorderAmp s θ true) * localDisorderAmp s θ true = 1 := by
  rw [star_localDisorderAmp, star_localDisorderAmp]
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  cases s <;> simp only [localDisorderAmp, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
    linear_combination hsc

private lemma local_overlap_neg_pos (θ : ℝ) :
    starRingEnd ℂ (localDisorderAmp false θ false) * localDisorderAmp true θ false +
      starRingEnd ℂ (localDisorderAmp false θ true) * localDisorderAmp true θ true =
      (Real.cos (2 * θ) : ℂ) := by
  rw [star_localDisorderAmp, star_localDisorderAmp]
  have hcos : (Real.cos (2 * θ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 := by
    exact_mod_cast Real.cos_two_mul' θ
  simp only [localDisorderAmp, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul]
  linear_combination -hcos

/-- **Norm of Disorder-Line States (`\eqref{NormLoc}`, `\eqref{NormGlob}`)**:
$\langle \Psi^\pm(\theta) | \Psi^\pm(\theta) \rangle = 1$ for all $N, s, \theta$. -/
theorem inner_disorderLineSpinState_self (N : ℕ) (s : Bool) (θ : ℝ) :
    ⟪disorderLineSpinState N s θ, disorderLineSpinState N s θ⟫_ℂ = 1 := by
  rw [disorderLineSpinState_eq_productState, inner_productState]
  exact Finset.prod_eq_one fun _ _ ↦ local_norm_sq s θ

/-- `disorderLineSpinState N s θ` is a normalized state (`‖|\Psi^\pm(\theta)\rangle‖ = 1`). -/
theorem isNormalizedState_disorderLineSpinState (N : ℕ) (s : Bool) (θ : ℝ) :
    IsNormalizedState (disorderLineSpinState N s θ) := by
  rw [isNormalizedState_iff]
  have hsq : ((‖disorderLineSpinState N s θ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    simpa [inner_self_eq_norm_sq_to_K] using inner_disorderLineSpinState_self N s θ
  have hsqR : ‖disorderLineSpinState N s θ‖ ^ 2 = 1 := by exact_mod_cast hsq
  nlinarith [norm_nonneg (disorderLineSpinState N s θ)]

/-- **Overlap Between Opposite-Sign Disorder-Line States (`\eqref{NormGlob}`)**:
$\langle \Psi^-(\theta) | \Psi^+(\theta) \rangle = \cos^N(2\theta)$. -/
theorem inner_disorderLineSpinState_neg_pos (N : ℕ) (θ : ℝ) :
    ⟪disorderLineSpinState N false θ, disorderLineSpinState N true θ⟫_ℂ =
      (Real.cos (2 * θ) : ℂ) ^ N := by
  rw [disorderLineSpinState_eq_productState, disorderLineSpinState_eq_productState,
    inner_productState]
  simp only [local_overlap_neg_pos, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exponential correlation-length form $\langle \Psi^-(\theta) | \Psi^+(\theta) \rangle =
\exp(-N / \xi(\theta))$ when $\cos(2\theta) > 0$ (`\eqref{CorrL}`). -/
theorem inner_disorderLineSpinState_neg_pos_eq_exp (N : ℕ) {θ : ℝ} (hθ : 0 < Real.cos (2 * θ)) :
    ⟪disorderLineSpinState N false θ, disorderLineSpinState N true θ⟫_ℂ =
      (Real.exp (-(N : ℝ) * invCorrelationLength θ) : ℂ) := by
  rw [inner_disorderLineSpinState_neg_pos, invCorrelationLength_apply]
  have hre : Real.exp (-(N : ℝ) * -Real.log (Real.cos (2 * θ))) = Real.cos (2 * θ) ^ N := by
    rw [neg_mul_neg, Real.exp_nat_mul, Real.exp_log hθ]
  exact_mod_cast hre.symm

/-- Asymptotic orthogonality
$\lim_{N \to \infty} \langle \Psi^-(\theta) | \Psi^+(\theta) \rangle = 0$
whenever $|\cos(2\theta)| < 1$ (`\eqref{CorrL}`). -/
theorem tendsto_inner_disorderLineSpinState_neg_pos {θ : ℝ} (hθ : |Real.cos (2 * θ)| < 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ ⟪disorderLineSpinState N false θ, disorderLineSpinState N true θ⟫_ℂ)
      Filter.atTop (nhds 0) := by
  rw [show (fun N : ℕ ↦ ⟪disorderLineSpinState N false θ, disorderLineSpinState N true θ⟫_ℂ) =
      fun N : ℕ ↦ ((Real.cos (2 * θ) ^ N : ℝ) : ℂ) from
    funext fun N ↦ by rw [inner_disorderLineSpinState_neg_pos, Complex.ofReal_pow]]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hθ)

private lemma prod_update_apply {N : ℕ} (f : Fin N → Bool → ℂ) (i : Fin N) (g : Bool → ℂ)
    (x : Fin N → Bool) :
    (∏ j : Fin N, Function.update f i g j (x j)) =
      g (x i) * ∏ j ∈ (Finset.univ : Finset (Fin N)).erase i, f j (x j) := by
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
    (fun j : Fin N ↦ Function.update f i g j (x j)) (Finset.mem_univ i), Function.update_self]
  exact congrArg (g (x i) * ·)
    (Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])

private lemma pauliXOp_productState {N : ℕ} (f : Fin N → Bool → ℂ) (i : Fin N) :
    pauliXOp i (productState f) = productState (Function.update f i (fun b ↦ f i (!b))) := by
  ext x; simp only [pauliXOp_apply, productState, bitFlip_eval]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

private lemma pauliYOp_productState {N : ℕ} (f : Fin N → Bool → ℂ) (i : Fin N) :
    pauliYOp i (productState f) =
      productState (Function.update f i (fun b ↦ -Complex.I * (bitSpin b : ℂ) * f i (!b))) := by
  ext x; simp only [pauliYOp_apply, productState]
  rw [prod_update_apply, ← Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
      (fun j : Fin N ↦ f j (bitFlip i x j)) (Finset.mem_univ i), bitFlip_same,
    Finset.prod_congr rfl fun j hj ↦ by rw [bitFlip_ne x (Finset.mem_erase.mp hj).1]]; ring

private lemma pauliZOp_productState {N : ℕ} (f : Fin N → Bool → ℂ) (i : Fin N) :
    pauliZOp i (productState f) =
      productState (Function.update f i (fun b ↦ (bitSpin b : ℂ) * f i b)) := by
  ext x; simp only [pauliZOp_apply, productState]
  rw [prod_update_apply, ← Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
      (fun j : Fin N ↦ f j (x j)) (Finset.mem_univ i), mul_assoc]

/-- **Local Sign Flip (`\eqref{Flip}`)**: applying $Z_i = i b_i a_i$ to
$|\Psi^\pm(\theta)\rangle$ flips the local sign $\pm \mapsto \mp$ at site $i$. -/
theorem pauliZOp_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    pauliZOp i (disorderLineSpinState N s θ) =
      WithLp.toLp 2 (fun x : Fin N → Bool ↦
        ∏ j : Fin N,
          if x j then (if (if j = i then !s else s) then (1 : ℂ) else -1) * (Real.sin θ : ℂ)
          else (Real.cos θ : ℂ)) := by
  rw [disorderLineSpinState_eq_productState, pauliZOp_productState]
  ext x; simp only [productState]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simpa [localDisorderAmp] using (localDisorderAmp_not_sign s θ (x j)).symm
  · simp [hji, localDisorderAmp]

/-- **Global $\mathbb{Z}_2$ Parity Flip (`\eqref{OzPM}`)**:
$O_z(N) |\Psi^\pm(\theta)\rangle = |\Psi^\mp(\theta)\rangle$. -/
theorem xyParityOp_disorderLineSpinState (N : ℕ) (s : Bool) (θ : ℝ) :
    xyParityOp N (disorderLineSpinState N s θ) = disorderLineSpinState N (!s) θ := by
  ext x
  rw [xyParityOp_def, jordanWignerStringOp_apply, disorderLineSpinState_apply,
    disorderLineSpinState_apply]
  have huniv : Finset.univ.filter (fun i : Fin N ↦ i.1 < N) = Finset.univ := by ext i; simp
  rw [huniv, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    simpa [localDisorderAmp] using (localDisorderAmp_not_sign s θ (x i)).symm

/-- **String Parity Overlap (`\eqref{GSProd}`)**:
$\langle \Psi^+(\theta) | O_z(N) | \Psi^+(\theta) \rangle = \cos^N(2\theta)$. -/
theorem inner_xyParityOp_disorderLineSpinState (N : ℕ) (θ : ℝ) :
    ⟪disorderLineSpinState N true θ, xyParityOp N (disorderLineSpinState N true θ)⟫_ℂ =
      (Real.cos (2 * θ) : ℂ) ^ N := by
  rw [xyParityOp_disorderLineSpinState, Bool.not_true, ← inner_conj_symm,
    inner_disorderLineSpinState_neg_pos, map_pow, Complex.conj_ofReal]

/-- **Majorana $a$-Operator Move Rule (`\eqref{Mmove}`)**: for $i \neq j$,
$a_i \Psi^\pm_j = -\Psi^\mp_j a_i$. -/
theorem majoranaAOp_comp_majoranaFactorOp_of_ne {N : ℕ} (s : Bool) (θ : ℝ) {i j : Fin N}
    (hij : i ≠ j) :
    majoranaAOp i ∘ₗ majoranaFactorOp N s θ j =
      -(majoranaFactorOp N (!s) θ j ∘ₗ majoranaAOp i) := by
  rw [majoranaFactorOp_def, majoranaFactorOp_def, LinearMap.comp_add, LinearMap.add_comp,
    LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.smul_comp,
    LinearMap.comp_id, LinearMap.id_comp, majoranaAOp_comp_majoranaAOp_of_ne hij,
    smul_neg, neg_add_rev, add_comm]
  congr 1; cases s <;> simp [neg_smul]

/-- **Majorana $b$-Operator Move Rule (`\eqref{Mmove}`)**: for $i \neq j$,
$b_i \Psi^\pm_j = -\Psi^\mp_j b_i$. -/
theorem majoranaBOp_comp_majoranaFactorOp_of_ne {N : ℕ} (s : Bool) (θ : ℝ) {i j : Fin N}
    (_hij : i ≠ j) :
    majoranaBOp i ∘ₗ majoranaFactorOp N s θ j =
      -(majoranaFactorOp N (!s) θ j ∘ₗ majoranaBOp i) := by
  rw [majoranaFactorOp_def, majoranaFactorOp_def, LinearMap.comp_add, LinearMap.add_comp,
    LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.smul_comp,
    LinearMap.comp_id, LinearMap.id_comp, majoranaBOp_comp_majoranaAOp i j,
    smul_neg, neg_add_rev, add_comm]
  congr 1; cases s <;> simp [neg_smul]

private lemma local_pauliX_exp (s : Bool) (θ : ℝ) :
    starRingEnd ℂ (localDisorderAmp s θ false) * localDisorderAmp s θ true +
      starRingEnd ℂ (localDisorderAmp s θ true) * localDisorderAmp s θ false =
      (if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ) := by
  rw [star_localDisorderAmp, star_localDisorderAmp]
  have hsin : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  cases s <;> simp only [localDisorderAmp, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul]
  · linear_combination hsin
  · linear_combination -hsin

private lemma local_pauliY_exp (s : Bool) (θ : ℝ) :
    starRingEnd ℂ (localDisorderAmp s θ false) *
        (-Complex.I * (bitSpin false : ℂ) * localDisorderAmp s θ true) +
      starRingEnd ℂ (localDisorderAmp s θ true) *
        (-Complex.I * (bitSpin true : ℂ) * localDisorderAmp s θ false) = 0 := by
  rw [star_localDisorderAmp, star_localDisorderAmp]
  cases s <;> simp only [localDisorderAmp, Bool.false_eq_true, ↓reduceIte, bitSpin_false,
    bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg] <;> ring

private lemma local_pauliZ_exp (s : Bool) (θ : ℝ) :
    starRingEnd ℂ (localDisorderAmp s θ false) *
        ((bitSpin false : ℂ) * localDisorderAmp s θ false) +
      starRingEnd ℂ (localDisorderAmp s θ true) *
        ((bitSpin true : ℂ) * localDisorderAmp s θ true) = (Real.cos (2 * θ) : ℂ) := by
  rw [star_localDisorderAmp, star_localDisorderAmp]
  have hcos : (Real.cos (2 * θ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 := by
    exact_mod_cast Real.cos_two_mul' θ
  cases s <;> simp only [localDisorderAmp, Bool.false_eq_true, ↓reduceIte, bitSpin_false,
    bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul] <;>
    linear_combination -hcos

/-- Local $a$-Majorana expectation $\langle \Psi^\pm | a_0 | \Psi^\pm \rangle = \pm\sin(2\theta)$
(`\eqref{ALocAv}`). -/
theorem inner_majoranaAOp_zero_disorderLineSpinState {N : ℕ} (hN : 0 < N) (s : Bool) (θ : ℝ) :
    ⟪disorderLineSpinState N s θ, majoranaAOp ⟨0, hN⟩ (disorderLineSpinState N s θ)⟫_ℂ =
      (if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ) := by
  rw [majoranaAOp_def, jordanWignerStringOp_zero, LinearMap.id_comp, pow_zero, one_smul,
    disorderLineSpinState_eq_productState, pauliXOp_productState,
    inner_single_site_productState _ _ _ ⟨0, hN⟩ 1 _ (local_pauliX_exp s θ)
      (fun _ _ ↦ local_norm_sq s θ), one_pow, mul_one]

/-- Local $a$-Majorana cross-overlap $\langle \Psi^\pm | a_0 | \Psi^\mp \rangle = 0$
(`\eqref{ALocAv}`). -/
theorem inner_majoranaAOp_zero_disorderLineSpinState_neg_pos {N : ℕ} (hN : 0 < N) (s : Bool)
    (θ : ℝ) :
    ⟪disorderLineSpinState N s θ, majoranaAOp ⟨0, hN⟩ (disorderLineSpinState N (!s) θ)⟫_ℂ = 0 := by
  rw [majoranaAOp_def, jordanWignerStringOp_zero, LinearMap.id_comp, pow_zero, one_smul,
    disorderLineSpinState_eq_productState, disorderLineSpinState_eq_productState,
    pauliXOp_productState, inner_single_site_productState _ _ _ ⟨0, hN⟩ (Real.cos (2 * θ) : ℂ) 0
      (by rw [star_localDisorderAmp, star_localDisorderAmp]
          cases s <;> simp only [localDisorderAmp, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            Bool.not_true] <;> ring)
      (fun _ _ ↦ by
        have h := local_overlap_neg_pos θ
        cases s <;> [exact h; simpa [localDisorderAmp, mul_comm] using h]),
    zero_mul]

/-- Local $b$-Majorana expectation $\langle \Psi^\pm | b_0 | \Psi^\pm \rangle = 0$
(`\eqref{BLocAv}`). -/
theorem inner_majoranaBOp_zero_disorderLineSpinState {N : ℕ} (hN : 0 < N) (s : Bool) (θ : ℝ) :
    ⟪disorderLineSpinState N s θ, majoranaBOp ⟨0, hN⟩ (disorderLineSpinState N s θ)⟫_ℂ = 0 := by
  rw [majoranaBOp_def, jordanWignerStringOp_zero, LinearMap.id_comp, pow_zero, one_smul,
    disorderLineSpinState_eq_productState, pauliYOp_productState,
    inner_single_site_productState _ _ _ ⟨0, hN⟩ 1 0 (local_pauliY_exp s θ)
      (fun _ _ ↦ local_norm_sq s θ), zero_mul]

/-- Boundary $b$-Majorana tunneling overlap
$\langle \Psi^- | i b_0 | \Psi^+ \rangle = \sin(2\theta) \cos^{N-1}(2\theta)$ (`\eqref{BLocAv}`,
`\eqref{bN}`). -/
theorem inner_I_smul_majoranaBOp_zero_disorderLineSpinState_neg_pos {N : ℕ} (hN : 0 < N)
    (θ : ℝ) :
    ⟪disorderLineSpinState N false θ,
      (Complex.I • majoranaBOp ⟨0, hN⟩) (disorderLineSpinState N true θ)⟫_ℂ =
      (Real.sin (2 * θ) : ℂ) * (Real.cos (2 * θ) : ℂ) ^ (N - 1) := by
  have hsin : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  rw [LinearMap.smul_apply, inner_smul_right, majoranaBOp_def, jordanWignerStringOp_zero,
    LinearMap.id_comp, pow_zero, one_smul, disorderLineSpinState_eq_productState,
    disorderLineSpinState_eq_productState, pauliYOp_productState,
    inner_single_site_productState _ _ _ ⟨0, hN⟩ (Real.cos (2 * θ) : ℂ)
      (-Complex.I * (Real.sin (2 * θ) : ℂ))
      (by rw [star_localDisorderAmp, star_localDisorderAmp]
          simp only [localDisorderAmp, Bool.false_eq_true, Bool.not_false, Bool.not_true,
            ↓reduceIte, bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg,
            one_mul, neg_one_mul]
          linear_combination Complex.I * hsin)
      (fun _ _ ↦ local_overlap_neg_pos θ), ← mul_assoc, ← mul_assoc, mul_neg, Complex.I_mul_I]
  ring

/-- Single-site local $b$-Majorana overlap $\langle \Psi^-_0 | i b_0 | \Psi^+_0 \rangle =
\sin(2\theta)$ at $N = 1$ (`\eqref{BLocAv}`). -/
theorem inner_I_smul_majoranaBOp_single_site_neg_pos (θ : ℝ) :
    ⟪disorderLineSpinState 1 false θ,
      (Complex.I • majoranaBOp (0 : Fin 1)) (disorderLineSpinState 1 true θ)⟫_ℂ =
      (Real.sin (2 * θ) : ℂ) := by
  simpa using inner_I_smul_majoranaBOp_zero_disorderLineSpinState_neg_pos (N := 1) Nat.zero_lt_one θ

end OverlapsAndMoveRules

section SpinObservablesAndEnergy

/-- **Longitudinal $x$-Magnetization (`\eqref{mxDL}`)**:
$m_x = \langle \Psi^\pm(\theta) | \sigma_i^x | \Psi^\pm(\theta) \rangle = \pm\sin(2\theta)$. -/
theorem inner_pauliXOp_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinState N s θ, pauliXOp i (disorderLineSpinState N s θ)⟫_ℂ =
      (if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ) := by
  rw [disorderLineSpinState_eq_productState, pauliXOp_productState,
    inner_single_site_productState _ _ _ i 1 _ (local_pauliX_exp s θ)
      (fun _ _ ↦ local_norm_sq s θ), one_pow, mul_one]

/-- **Transverse $z$-Magnetization (`\eqref{mzDL}`)**:
$m_z = \langle \Psi^\pm(\theta) | \sigma_i^z | \Psi^\pm(\theta) \rangle = \cos(2\theta)$. -/
theorem inner_pauliZOp_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinState N s θ, pauliZOp i (disorderLineSpinState N s θ)⟫_ℂ =
      (Real.cos (2 * θ) : ℂ) := by
  rw [disorderLineSpinState_eq_productState, pauliZOp_productState,
    inner_single_site_productState _ _ _ i 1 _ (local_pauliZ_exp s θ)
      (fun _ _ ↦ local_norm_sq s θ), one_pow, mul_one]

/-- **Transverse $y$-Magnetization (`\eqref{myDL}`)**:
$m_y = \langle \Psi^\pm(\theta) | \sigma_i^y | \Psi^\pm(\theta) \rangle = 0$. -/
theorem inner_pauliYOp_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinState N s θ, pauliYOp i (disorderLineSpinState N s θ)⟫_ℂ = 0 := by
  rw [disorderLineSpinState_eq_productState, pauliYOp_productState,
    inner_single_site_productState _ _ _ i 1 0 (local_pauliY_exp s θ)
      (fun _ _ ↦ local_norm_sq s θ), zero_mul]

private lemma inner_two_site_productState {N : ℕ} (f : Fin N → Bool → ℂ)
    (g₁ g₂ : Bool → ℂ) {i j : Fin N} (hij : i ≠ j)
    (hnorm : ∀ k, k ≠ i → k ≠ j →
      starRingEnd ℂ (f k false) * f k false + starRingEnd ℂ (f k true) * f k true = 1) :
    ⟪productState f, productState (Function.update (Function.update f j g₂) i g₁)⟫_ℂ =
      (starRingEnd ℂ (f i false) * g₁ false + starRingEnd ℂ (f i true) * g₁ true) *
        (starRingEnd ℂ (f j false) * g₂ false + starRingEnd ℂ (f j true) * g₂ true) := by
  rw [inner_productState,
    ← Finset.mul_prod_erase (Finset.univ : Finset (Fin N)) _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
      (starRingEnd ℂ (f k false) * Function.update (Function.update f j g₂) i g₁ k false +
        starRingEnd ℂ (f k true) * Function.update (Function.update f j g₂) i g₁ k true)) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp only [Function.update_of_ne hki, Function.update_of_ne hkj]; exact hnorm k hki hkj
  simp only [Function.update_self, Function.update_of_ne hij.symm, hrest, mul_one]

/-- **Two-Point $xx$ Spin Correlation (`\eqref{SpinCorr}`)**: for $i \neq j$,
$\langle \Psi^\pm(\theta) | \sigma_i^x \sigma_j^x | \Psi^\pm(\theta) \rangle = \sin^2(2\theta)$. -/
theorem inner_pauliXOp_comp_pauliXOp_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    ⟪disorderLineSpinState N s θ, (pauliXOp i ∘ₗ pauliXOp j) (disorderLineSpinState N s θ)⟫_ℂ =
      (Real.sin (2 * θ) : ℂ) ^ 2 := by
  rw [LinearMap.comp_apply, disorderLineSpinState_eq_productState, pauliXOp_productState,
    pauliXOp_productState, inner_two_site_productState _ _ _ hij (fun _ _ _ ↦ local_norm_sq s θ)]
  simp only [Function.update_of_ne hij, Bool.not_false, Bool.not_true]
  rw [local_pauliX_exp s θ, ← sq]; cases s <;> simp

/-- **Two-Point $yy$ Spin Correlation (`\eqref{SpinCorr}`)**: for $i \neq j$,
$\langle \Psi^\pm(\theta) | \sigma_i^y \sigma_j^y | \Psi^\pm(\theta) \rangle = 0$. -/
theorem inner_pauliYOp_comp_pauliYOp_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    ⟪disorderLineSpinState N s θ,
      (pauliYOp i ∘ₗ pauliYOp j) (disorderLineSpinState N s θ)⟫_ℂ = 0 := by
  rw [LinearMap.comp_apply, disorderLineSpinState_eq_productState, pauliYOp_productState,
    pauliYOp_productState, inner_two_site_productState _ _ _ hij (fun _ _ _ ↦ local_norm_sq s θ)]
  simp only [Function.update_of_ne hij, Bool.not_false, Bool.not_true]
  rw [local_pauliY_exp s θ, zero_mul]

/-- **Two-Point $zz$ Spin Correlation (`\eqref{SpinCorr}`)**: for $i \neq j$,
$\langle \Psi^\pm(\theta) | \sigma_i^z \sigma_j^z | \Psi^\pm(\theta) \rangle = \cos^2(2\theta)$. -/
theorem inner_pauliZOp_comp_pauliZOp_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    ⟪disorderLineSpinState N s θ, (pauliZOp i ∘ₗ pauliZOp j) (disorderLineSpinState N s θ)⟫_ℂ =
      (Real.cos (2 * θ) : ℂ) ^ 2 := by
  rw [LinearMap.comp_apply, disorderLineSpinState_eq_productState, pauliZOp_productState,
    pauliZOp_productState, inner_two_site_productState _ _ _ hij (fun _ _ _ ↦ local_norm_sq s θ)]
  simp only [Function.update_of_ne hij]; rw [local_pauliZ_exp s θ, ← sq]

private lemma disorderLine_complex_trig (θ : ℝ) :
    ((1 + disorderLineGamma θ : ℝ) : ℂ) = 2 / (1 + (Real.cos (2 * θ) : ℂ) ^ 2) ∧
      ((1 - disorderLineGamma θ : ℝ) : ℂ) =
        2 * (Real.cos (2 * θ) : ℂ) ^ 2 / (1 + (Real.cos (2 * θ) : ℂ) ^ 2) ∧
      (disorderLineField θ : ℂ) =
        2 * (Real.cos (2 * θ) : ℂ) / (1 + (Real.cos (2 * θ) : ℂ) ^ 2) ∧
      (Real.sin (2 * θ) : ℂ) ^ 2 = 1 - (Real.cos (2 * θ) : ℂ) ^ 2 ∧
      1 + (Real.cos (2 * θ) : ℂ) ^ 2 ≠ 0 :=
  ⟨by exact_mod_cast one_add_disorderLineGamma θ,
    by exact_mod_cast one_sub_disorderLineGamma θ,
    by exact_mod_cast disorderLineField_apply θ,
    eq_sub_of_add_eq (by exact_mod_cast Real.sin_sq_add_cos_sq (2 * θ)),
    by exact_mod_cast ne_of_gt (one_add_cos_sq_pos θ)⟩

private lemma local_bond_action (s : Bool) (θ : ℝ) (b₁ b₂ : Bool) :
    (((1 + disorderLineGamma θ : ℝ) : ℂ) / 4) *
        (localDisorderAmp s θ (!b₁) * localDisorderAmp s θ (!b₂)) +
      (((1 - disorderLineGamma θ : ℝ) : ℂ) / 4) *
        (-((bitSpin b₁ : ℂ) * (bitSpin b₂ : ℂ)) *
          (localDisorderAmp s θ (!b₁) * localDisorderAmp s θ (!b₂))) +
      (((disorderLineField θ : ℝ) : ℂ) / 2) *
        ((bitSpin b₁ : ℂ) * (localDisorderAmp s θ b₁ * localDisorderAmp s θ b₂)) =
      ((1 / 2 : ℂ) + (((disorderLineField θ : ℝ) : ℂ) / 4) *
          ((bitSpin b₁ : ℂ) - (bitSpin b₂ : ℂ))) *
        (localDisorderAmp s θ b₁ * localDisorderAmp s θ b₂) := by
  rcases disorderLine_complex_trig θ with ⟨hγ1, hγ2, hh, _, hden⟩
  have hcos : (Real.cos (2 * θ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 := by
    exact_mod_cast Real.cos_two_mul' θ
  have hsin_sq : (Real.sin θ : ℂ) ^ 2 = 1 - (Real.cos θ : ℂ) ^ 2 :=
    eq_sub_of_add_eq' (by exact_mod_cast Real.cos_sq_add_sin_sq θ)
  rw [hγ1, hγ2, hh]
  cases s <;> cases b₁ <;> cases b₂ <;>
    simp only [localDisorderAmp, bitSpin_false, bitSpin_true, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true, Complex.ofReal_one, Complex.ofReal_neg] <;>
    field_simp [hden] <;> rw [hcos, hsin_sq] <;> ring

private lemma bond_term_neg {N : ℕ} (s : Bool) (θ : ℝ) {i j : Fin N}
    (hij : i ≠ j) (x : Fin N → Bool) :
    ((-(((1 + disorderLineGamma θ) / 4 : ℂ) • (pauliXOp i ∘ₗ pauliXOp j) +
        ((1 - disorderLineGamma θ) / 4 : ℂ) • (pauliYOp i ∘ₗ pauliYOp j)) -
      ((disorderLineField θ / 2 : ℂ) • pauliZOp i)) (disorderLineSpinState N s θ)).ofLp x =
      -((1 / 2 : ℂ) + (((disorderLineField θ : ℝ) : ℂ) / 4) *
        ((bitSpin (x i) : ℂ) - (bitSpin (x j) : ℂ))) * (disorderLineSpinState N s θ).ofLp x := by
  have hprod : (∏ k : Fin N, localDisorderAmp s θ (x k)) =
      (localDisorderAmp s θ (x i) * localDisorderAmp s θ (x j)) *
        ∏ k ∈ (Finset.univ.erase i).erase j, localDisorderAmp s θ (x k) := by
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin N)) _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), mul_assoc]
  have hflip : (∏ k : Fin N, localDisorderAmp s θ (bitFlip j (bitFlip i x) k)) =
      (localDisorderAmp s θ (!x i) * localDisorderAmp s θ (!x j)) *
        ∏ k ∈ (Finset.univ.erase i).erase j, localDisorderAmp s θ (x k) := by
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
        (fun k ↦ localDisorderAmp s θ (bitFlip j (bitFlip i x) k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i)
        (fun k ↦ localDisorderAmp s θ (bitFlip j (bitFlip i x) k))
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), mul_assoc,
      bitFlip_ne (bitFlip i x) hij, bitFlip_same, bitFlip_same, bitFlip_ne _ hij.symm,
      Finset.prod_congr rfl fun k hk ↦ by
        rw [bitFlip_ne _ (Finset.mem_erase.mp hk).1,
          bitFlip_ne _ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]]
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, pauliXOp_apply, pauliYOp_apply, pauliZOp_apply, PiLp.sub_apply,
    PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, disorderLineSpinState_apply,
    bitFlip_ne _ hij.symm]
  rw [show (∏ k : Fin N, if x k then (if s then (1 : ℂ) else -1) * (Real.sin θ : ℂ)
      else (Real.cos θ : ℂ)) = ∏ k : Fin N, localDisorderAmp s θ (x k) from rfl,
    show (∏ k : Fin N, if bitFlip j (bitFlip i x) k then
        (if s then (1 : ℂ) else -1) * (Real.sin θ : ℂ) else (Real.cos θ : ℂ)) =
      ∏ k : Fin N, localDisorderAmp s θ (bitFlip j (bitFlip i x) k) from rfl,
    hprod, hflip]
  have hI : (-Complex.I * (bitSpin (x i) : ℂ) * (-Complex.I * (bitSpin (x j) : ℂ) *
      ((localDisorderAmp s θ (!x i) * localDisorderAmp s θ (!x j)) *
        ∏ k ∈ (Finset.univ.erase i).erase j, localDisorderAmp s θ (x k)))) =
      (-((bitSpin (x i) : ℂ) * (bitSpin (x j) : ℂ)) *
        (localDisorderAmp s θ (!x i) * localDisorderAmp s θ (!x j))) *
        ∏ k ∈ (Finset.univ.erase i).erase j, localDisorderAmp s θ (x k) := by
    calc -Complex.I * (bitSpin (x i) : ℂ) * (-Complex.I * (bitSpin (x j) : ℂ) * _)
        = (Complex.I * Complex.I) * (((bitSpin (x i) : ℂ) * (bitSpin (x j) : ℂ)) *
            ((localDisorderAmp s θ (!x i) * localDisorderAmp s θ (!x j)) *
              ∏ k ∈ (Finset.univ.erase i).erase j, localDisorderAmp s θ (x k))) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [hI]
  have hc1 : (((1 + disorderLineGamma θ) / 4 : ℂ)) = ((1 + disorderLineGamma θ : ℝ) : ℂ) / 4 := by
    push_cast; ring
  have hc2 : (((1 - disorderLineGamma θ) / 4 : ℂ)) = ((1 - disorderLineGamma θ : ℝ) : ℂ) / 4 := by
    push_cast; ring
  rw [hc1, hc2]
  linear_combination -(∏ k ∈ (Finset.univ.erase i).erase j, localDisorderAmp s θ (x k)) *
    local_bond_action s θ (x i) (x j)

private lemma bitSpin_telescope {M : ℕ} (x : Fin (M + 2) → Bool) :
    (∑ k : Fin (M + 1),
      ((bitSpin (x k.castSucc) : ℂ) - (bitSpin (x ⟨k.1 + 1, by omega⟩) : ℂ))) =
      (bitSpin (x 0) : ℂ) - (bitSpin (x (Fin.last (M + 1))) : ℂ) := by
  let g : ℕ → ℂ := fun k ↦ if hk : k < M + 2 then (bitSpin (x ⟨k, hk⟩) : ℂ) else 0
  have hstep : (∑ k : Fin (M + 1),
      ((bitSpin (x k.castSucc) : ℂ) - (bitSpin (x ⟨k.1 + 1, by omega⟩) : ℂ))) =
      ∑ k ∈ Finset.range (M + 1), (g k - g (k + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g k - g (k + 1)) (M + 1)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [g, show k.1 < M + 2 by omega, show k.1 + 1 < M + 2 by omega]; rfl
  rw [hstep, Finset.sum_range_sub' g (M + 1)]; simp [g, Fin.last]

/-- **Exact Disorder-Line Ground Eigenstate (`\eqref{HPM}`, `\eqref{HPMspin}`)**: for every
$N \ge 2$, $s \in \mathrm{Bool}$, and $\theta \in \mathbb{R}$,
$H_{\mathrm{per}}(\gamma(\theta), h(\theta)) |\Psi^\pm(\theta)\rangle =
-(N/2)|\Psi^\pm(\theta)\rangle$. -/
theorem xySpinHamiltonianPeriodic_disorderLineSpinState {N : ℕ} (hN : 2 ≤ N) (s : Bool) (θ : ℝ) :
    xySpinHamiltonianPeriodic (N := N) (disorderLineGamma θ) (disorderLineField θ)
      (disorderLineSpinState N s θ) = (-(N : ℂ) / 2) • disorderLineSpinState N s θ := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  suffices h : ∀ (K : ℕ) (_ : K = M + 2),
      xySpinHamiltonianPeriodic (N := K) (disorderLineGamma θ) (disorderLineField θ)
        (disorderLineSpinState K s θ) = (-(K : ℂ) / 2) • disorderLineSpinState K s θ from
    h (2 + M) (Nat.add_comm 2 M)
  rintro _ rfl
  rw [xySpinHamiltonianPeriodic_eq_xyMajoranaHamiltonianOpen_add_boundary,
    ← xySpinHamiltonianOpen_eq_xyMajoranaHamiltonianOpen, xySpinHamiltonianOpen_def]
  let bTerm : Fin (M + 2) → Fin (M + 2) → QubitSpace (M + 2) →ₗ[ℂ] QubitSpace (M + 2) :=
    fun i j ↦
      -(((1 + disorderLineGamma θ) / 4 : ℂ) • (pauliXOp i ∘ₗ pauliXOp j) +
        ((1 - disorderLineGamma θ) / 4 : ℂ) • (pauliYOp i ∘ₗ pauliYOp j)) -
      ((disorderLineField θ / 2 : ℂ) • pauliZOp i)
  have hsplit :
      (∑ k : Fin (M + 1),
        -(((1 + disorderLineGamma θ) / 4 : ℂ) •
            (pauliXOp (n := M + 2) ⟨k.1, by omega⟩ ∘ₗ
              pauliXOp (n := M + 2) ⟨k.1 + 1, by omega⟩) +
          ((1 - disorderLineGamma θ) / 4 : ℂ) •
            (pauliYOp (n := M + 2) ⟨k.1, by omega⟩ ∘ₗ
              pauliYOp (n := M + 2) ⟨k.1 + 1, by omega⟩))) -
        (∑ i : Fin (M + 2), ((disorderLineField θ / 2 : ℂ) • pauliZOp (n := M + 2) i)) -
        (((1 + disorderLineGamma θ) / 4 : ℂ) •
            (pauliXOp (n := M + 2) (Fin.last (M + 1)) ∘ₗ pauliXOp (n := M + 2) 0) +
          ((1 - disorderLineGamma θ) / 4 : ℂ) •
            (pauliYOp (n := M + 2) (Fin.last (M + 1)) ∘ₗ pauliYOp (n := M + 2) 0)) =
      (∑ k : Fin (M + 1), bTerm ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) +
        bTerm (Fin.last (M + 1)) 0 := by
    rw [Fin.sum_univ_castSucc (f := fun i : Fin (M + 2) ↦
      ((disorderLineField θ / 2 : ℂ) • pauliZOp (n := M + 2) i)), Finset.sum_sub_distrib]
    dsimp only [bTerm]
    simp_rw [show ∀ k : Fin (M + 1), (⟨k.1, by omega⟩ : Fin (M + 2)) = k.castSucc from fun _ ↦ rfl]
    abel
  refine (DFunLike.congr_fun hsplit (disorderLineSpinState (M + 2) s θ)).trans ?_
  ext x
  simp only [LinearMap.add_apply, LinearMap.sum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum_lp : ∀ (s' : Finset (Fin (M + 1))) (g : Fin (M + 1) → QubitSpace (M + 2)),
      (∑ k ∈ s', g k).ofLp x = ∑ k ∈ s', (g k).ofLp x := fun s' g ↦ by
    induction s' using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hsum_lp,
    Finset.sum_congr rfl fun k _ ↦ bond_term_neg s θ (fun e ↦ by
      have := congr_arg Fin.val e; dsimp at this; omega) x,
    bond_term_neg s θ (fun e ↦ by have := congr_arg Fin.val e; dsimp at this; omega) x,
    ← Finset.sum_mul,
    show (∑ k : Fin (M + 1), -((1 / 2 : ℂ) + (((disorderLineField θ : ℝ) : ℂ) / 4) *
        ((bitSpin (x ⟨k.1, by omega⟩) : ℂ) - (bitSpin (x ⟨k.1 + 1, by omega⟩) : ℂ)))) =
      -((M + 1 : ℕ) : ℂ) / 2 - (((disorderLineField θ : ℝ) : ℂ) / 4) *
        ((bitSpin (x 0) : ℂ) - (bitSpin (x (Fin.last (M + 1))) : ℂ)) by
      simp_rw [show ∀ k : Fin (M + 1),
          (⟨k.1, by omega⟩ : Fin (M + 2)) = k.castSucc from fun _ ↦ rfl]
      simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, bitSpin_telescope x]; ring,
    show ((M + 2 : ℕ) : ℂ) = ((M + 1 : ℕ) : ℂ) + 1 by push_cast; ring]; ring

/-- **Periodic Ground-State Energy (`\eqref{HPM}`, `\eqref{HPMspin}`)**:
$\langle \Psi^\pm(\theta) | H_{\mathrm{per}}(\gamma(\theta), h(\theta)) | \Psi^\pm(\theta) \rangle
= -N / 2$ for all $N \ge 2$. -/
theorem inner_xySpinHamiltonianPeriodic_disorderLineSpinState {N : ℕ} (hN : 2 ≤ N) (s : Bool)
    (θ : ℝ) :
    ⟪disorderLineSpinState N s θ,
      xySpinHamiltonianPeriodic (N := N) (disorderLineGamma θ) (disorderLineField θ)
        (disorderLineSpinState N s θ)⟫_ℂ = -(N : ℂ) / 2 := by
  rw [xySpinHamiltonianPeriodic_disorderLineSpinState hN, inner_smul_right,
    inner_disorderLineSpinState_self, mul_one]

/-- **Landau Energy Decomposition on the Disorder Line (`\eqref{HPM}`, `\eqref{HPMspin}`)**:
$\langle \Psi^\pm(\theta) | H_{\mathrm{per}} | \Psi^\pm(\theta) \rangle =
-\frac{N}{4} \bigl((1 + \gamma(\theta)) m_x^2 + 2 h(\theta) m_z\bigr) = -\frac{N}{2}$. -/
theorem inner_xySpinHamiltonianPeriodic_disorderLineSpinState_landau_form {N : ℕ} (hN : 2 ≤ N)
    (s : Bool) (θ : ℝ) :
    ⟪disorderLineSpinState N s θ,
      xySpinHamiltonianPeriodic (N := N) (disorderLineGamma θ) (disorderLineField θ)
        (disorderLineSpinState N s θ)⟫_ℂ =
      -(N : ℂ) / 4 *
        (((1 + disorderLineGamma θ : ℝ) : ℂ) *
            ((if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ)) ^ 2 +
          2 * (disorderLineField θ : ℂ) * (Real.cos (2 * θ) : ℂ)) := by
  rw [inner_xySpinHamiltonianPeriodic_disorderLineSpinState hN]
  rcases disorderLine_complex_trig θ with ⟨hγ, _, hh, hsin, hden⟩
  have hsign : ((if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ)) ^ 2 =
      (Real.sin (2 * θ) : ℂ) ^ 2 := by cases s <;> simp
  rw [hsign, hγ, hh, hsin]; field_simp [hden]; ring

/-- **Open-Chain Expectation Energy on the Disorder Line**: for $N \ge 1$, the open-chain
expectation equals $-(N - 1)/2$ minus the single boundary-site energy
$\frac{1}{2} h(\theta) \cos(2\theta)$. -/
theorem inner_xySpinHamiltonianOpen_disorderLineSpinState {N : ℕ} (hN : 1 ≤ N) (s : Bool)
    (θ : ℝ) :
    ⟪disorderLineSpinState N s θ,
      xySpinHamiltonianOpen (N := N) (disorderLineGamma θ) (disorderLineField θ)
        (disorderLineSpinState N s θ)⟫_ℂ =
      -((N - 1 : ℕ) : ℂ) / 2 - ((disorderLineField θ * Real.cos (2 * θ) / 2 : ℝ) : ℂ) := by
  rw [xySpinHamiltonianOpen_def, LinearMap.sub_apply, inner_sub_right, LinearMap.sum_apply,
    inner_sum, LinearMap.sum_apply, inner_sum]
  have hbonds :
      (∑ k : Fin (N - 1),
        ⟪disorderLineSpinState N s θ,
          (-(((1 + disorderLineGamma θ) / 4 : ℂ) •
              (pauliXOp (n := N) ⟨k.1, by omega⟩ ∘ₗ pauliXOp (n := N) ⟨k.1 + 1, by omega⟩) +
            ((1 - disorderLineGamma θ) / 4 : ℂ) •
              (pauliYOp (n := N) ⟨k.1, by omega⟩ ∘ₗ pauliYOp (n := N) ⟨k.1 + 1, by omega⟩)))
            (disorderLineSpinState N s θ)⟫_ℂ) =
        -((N - 1 : ℕ) : ℂ) *
          (((1 + disorderLineGamma θ : ℝ) : ℂ) / 4 * (Real.sin (2 * θ) : ℂ) ^ 2) := by
    rw [Finset.sum_congr rfl fun k _ ↦ by
        have hne : (⟨k.1, by omega⟩ : Fin N) ≠ ⟨k.1 + 1, by omega⟩ := fun e ↦ by
          have := congr_arg Fin.val e; dsimp at this; omega
        simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
          inner_neg_right, inner_add_right, inner_smul_right,
          inner_pauliXOp_comp_pauliXOp_disorderLineSpinState s θ hne,
          inner_pauliYOp_comp_pauliYOp_disorderLineSpinState s θ hne]
        change -(((1 + (disorderLineGamma θ : ℂ)) / 4) * (Real.sin (2 * θ) : ℂ) ^ 2 +
            ((1 - (disorderLineGamma θ : ℂ)) / 4) * 0) =
          -(((1 + disorderLineGamma θ : ℝ) : ℂ) / 4 * (Real.sin (2 * θ) : ℂ) ^ 2)
        push_cast; ring,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hfields :
      (∑ i : Fin N,
        ⟪disorderLineSpinState N s θ,
          ((disorderLineField θ / 2 : ℂ) • pauliZOp (n := N) i)
            (disorderLineSpinState N s θ)⟫_ℂ) =
        (N : ℂ) * (((disorderLineField θ : ℝ) : ℂ) / 2 * (Real.cos (2 * θ) : ℂ)) := by
    rw [Finset.sum_congr rfl fun i _ ↦ by
        simp only [LinearMap.smul_apply, inner_smul_right, inner_pauliZOp_disorderLineSpinState]
        rfl,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases disorderLine_complex_trig θ with ⟨hγ, _, hh, hsin, hden⟩
  have hNcast : (N : ℂ) = ((N - 1 : ℕ) : ℂ) + 1 := by exact_mod_cast (by omega : N = (N - 1) + 1)
  rw [hbonds, hfields, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    hNcast, hγ, hh, hsin]; field_simp [hden]; ring

/-- **Global Minimization of the Disorder-Line Landau Energy Functional (`\eqref{HPM}`)**: for every
$N \in \mathbb{N}$, $\theta \in \mathbb{R}$, and magnetization $m \in [-1, 1]$,
$$-\frac{N}{2} \le -\frac{N}{4} \Bigl((1 + \gamma(\theta)) m^2 +
2 h(\theta) \sqrt{1 - m^2}\Bigr).$$ -/
theorem landauEnergyFunctional_ge (N : ℕ) (θ m : ℝ) (hm : m ∈ Set.Icc (-1 : ℝ) 1) :
    -(N : ℝ) / 2 ≤ -(N : ℝ) / 4 *
      ((1 + disorderLineGamma θ) * m ^ 2 + 2 * disorderLineField θ * Real.sqrt (1 - m ^ 2)) := by
  have hm2 : 0 ≤ 1 - m ^ 2 := by rcases hm with ⟨hlo, hhi⟩; nlinarith
  have hsq : Real.sqrt (1 - m ^ 2) ^ 2 = 1 - m ^ 2 := Real.sq_sqrt hm2
  have hden_pos : 0 < 1 + Real.cos (2 * θ) ^ 2 := one_add_cos_sq_pos θ
  have hid :
      2 - ((1 + disorderLineGamma θ) * m ^ 2 + 2 * disorderLineField θ * Real.sqrt (1 - m ^ 2)) =
        2 * (Real.sqrt (1 - m ^ 2) - Real.cos (2 * θ)) ^ 2 / (1 + Real.cos (2 * θ) ^ 2) := by
    rw [one_add_disorderLineGamma, disorderLineField_apply]
    field_simp [ne_of_gt hden_pos]
    nlinarith [hsq, sq_nonneg (Real.sqrt (1 - m ^ 2) - Real.cos (2 * θ))]
  have hnonneg :
      0 ≤ 2 - ((1 + disorderLineGamma θ) * m ^ 2 +
        2 * disorderLineField θ * Real.sqrt (1 - m ^ 2)) := by
    rw [hid]; exact div_nonneg (by positivity) (le_of_lt hden_pos)
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- The Landau energy functional attains its global minimum $-N / 2$ at the disorder-line
magnetizations $m = \pm \sin(2\theta)$ when $\cos(2\theta) \ge 0$ (`\eqref{HPM}`). -/
theorem landauEnergyFunctional_eq_at_magnetization (N : ℕ) (s : Bool) {θ : ℝ}
    (hθ : 0 ≤ Real.cos (2 * θ)) :
    let m : ℝ := (if s then (1 : ℝ) else -1) * Real.sin (2 * θ);
    -(N : ℝ) / 4 *
      ((1 + disorderLineGamma θ) * m ^ 2 + 2 * disorderLineField θ * Real.sqrt (1 - m ^ 2)) =
      -(N : ℝ) / 2 := by
  intro m
  have hm_sq : m ^ 2 = Real.sin (2 * θ) ^ 2 := by dsimp only [m]; cases s <;> simp
  dsimp only [m]
  rw [show ((if s then (1 : ℝ) else -1) * Real.sin (2 * θ)) ^ 2 = Real.sin (2 * θ) ^ 2 from hm_sq,
    show 1 - Real.sin (2 * θ) ^ 2 = Real.cos (2 * θ) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (2 * θ)],
    Real.sqrt_sq hθ, one_add_disorderLineGamma, disorderLineField_apply,
    eq_sub_of_add_eq (Real.sin_sq_add_cos_sq (2 * θ))]
  field_simp [ne_of_gt (one_add_cos_sq_pos θ)]; ring

end SpinObservablesAndEnergy

end Papers.arxiv_2607_29615
