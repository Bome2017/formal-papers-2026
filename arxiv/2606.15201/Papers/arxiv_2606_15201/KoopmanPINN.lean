module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Matthias Ehrhardt, Moulay
   Rchid Sidi Ammi, "A Koopman-PINN Framework for Epidemic Models: Parameter Inference and
   Forecasting", arXiv:2606.15201 (v1), https://arxiv.org/abs/2606.15201. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2606_15201.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Koopman-Enhanced Physics-Informed Neural Network Framework

Formalization of the Koopman-PINN observable dictionary, latent linear Koopman dynamics and
matrix-exponential propagator, decoder state reconstruction and exact Koopman conjugacy
forecasting, physics-informed SEIRSD residual operator, composite training loss, and exponential
parameter reparameterization.

## Main declarations

* `Papers.arxiv_2606_15201.epidemicDictionary`, `dictStateProj`, and `seirsdObservableReadout`:
  17-observable dictionary on `EuclideanSpace ℝ (Fin 5)`, coordinate projection, and exact linear
  representation of `normalizedField`.
* `Papers.arxiv_2606_15201.koopmanPropagator` and
  `eq_koopmanPropagator_iff_isLatentKoopmanSol`: matrix-exponential latent Koopman propagator
  `e^{Kt} z₀` and global existence and uniqueness of solutions to `z' = K z`.
* `Papers.arxiv_2606_15201.reconstructState` and `koopman_conjugacy_forecast`: encoder-decoder
  reconstruction `Ψ(Φ(x))` and exact Koopman conjugacy forecasting identity.
* `Papers.arxiv_2606_15201.physicsResidual` and `physicsResidual_eq_zero_iff_hasDerivAt`:
  normalized SEIRSD residual `x̂' - F(x̂)` and its guarded vanishing characterization.
* `Papers.arxiv_2606_15201.dataLoss`, `koopmanLoss`, `physicsLoss`, `constraintLoss`,
  `compositeLoss`, and `compositeLoss_eq_zero_iff`: K-PINN training losses, nonnegativity, and
  exact zero-loss characterization.
* `Papers.arxiv_2606_15201.expParamEquiv`: componentwise exponential bijection onto strictly
  positive epidemiological rate quadruples.

## Source correspondence

* `paper.tex` (`arXiv:2606.15201v1`), Section 3:
  observable dictionary (Section 3.1, lines 389–411), latent Koopman dynamics (Section 3.2,
  lines 414–430), state reconstruction and forecasting (Sections 3.3 and 4.3, lines 434–445,
  660–662), physics residuals (Section 3.4, lines 449–464), composite loss (Section 3.5,
  lines 467–498), epidemiological constraints (Section 3.6, lines 502–512), and inverse learning
  problem (Section 3.7, lines 515–525).
-/

public section

namespace Papers.arxiv_2606_15201

open Matrix Set
open scoped Matrix.Norms.Operator

/-! ### Section 3.1: 17-observable epidemiological dictionary -/

/-- Seventeen-observable epidemiological lifting dictionary
`Φ(x) = [s, e, i, r, d, si, se, sr, ei, er, ir, si / (1 - d), s², e², i², r², d²]ᵀ`
mapping `EuclideanSpace ℝ (Fin 5)` into `EuclideanSpace ℝ (Fin 17)`. -/
noncomputable def epidemicDictionary (x : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 17) :=
  WithLp.toLp 2 ![x 0, x 1, x 2, x 3, x 4, x 0 * x 2, x 0 * x 1, x 0 * x 3, x 1 * x 2,
    x 1 * x 3, x 2 * x 3, x 0 * x 2 / (1 - x 4), x 0 ^ 2, x 1 ^ 2, x 2 ^ 2, x 3 ^ 2, x 4 ^ 2]

theorem epidemicDictionary_def (x : EuclideanSpace ℝ (Fin 5)) :
    epidemicDictionary x = WithLp.toLp 2 ![x 0, x 1, x 2, x 3, x 4, x 0 * x 2, x 0 * x 1,
      x 0 * x 3, x 1 * x 2, x 1 * x 3, x 2 * x 3, x 0 * x 2 / (1 - x 4),
      x 0 ^ 2, x 1 ^ 2, x 2 ^ 2, x 3 ^ 2, x 4 ^ 2] := by rfl

@[simp] theorem epidemicDictionary_zero (x : EuclideanSpace ℝ (Fin 5)) :
    epidemicDictionary x 0 = x 0 := by rfl
@[simp] theorem epidemicDictionary_one (x : EuclideanSpace ℝ (Fin 5)) :
    epidemicDictionary x 1 = x 1 := by rfl
@[simp] theorem epidemicDictionary_two (x : EuclideanSpace ℝ (Fin 5)) :
    epidemicDictionary x 2 = x 2 := by rfl
@[simp] theorem epidemicDictionary_three (x : EuclideanSpace ℝ (Fin 5)) :
    epidemicDictionary x 3 = x 3 := by rfl
@[simp] theorem epidemicDictionary_four (x : EuclideanSpace ℝ (Fin 5)) :
    epidemicDictionary x 4 = x 4 := by rfl
@[simp] theorem epidemicDictionary_five (x : EuclideanSpace ℝ (Fin 5)) :
    epidemicDictionary x 5 = x 0 * x 2 := by rfl
@[simp] theorem epidemicDictionary_eleven (x : EuclideanSpace ℝ (Fin 5)) :
    epidemicDictionary x 11 = x 0 * x 2 / (1 - x 4) := by rfl

/-- Linear coordinate readout projecting the first five entries of a 17-dimensional observable
vector back to the five epidemic compartments `(s, e, i, r, d)`. -/
noncomputable def dictStateProj (z : EuclideanSpace ℝ (Fin 17)) : EuclideanSpace ℝ (Fin 5) :=
  mkCompartments (z 0) (z 1) (z 2) (z 3) (z 4)

theorem dictStateProj_def (z : EuclideanSpace ℝ (Fin 17)) :
    dictStateProj z = mkCompartments (z 0) (z 1) (z 2) (z 3) (z 4) := by rfl

/-- Projecting the first five coordinates of `epidemicDictionary x` recovers `x` identically. -/
@[simp]
theorem dictStateProj_epidemicDictionary (x : EuclideanSpace ℝ (Fin 5)) :
    dictStateProj (epidemicDictionary x) = x := by
  rw [dictStateProj_def, epidemicDictionary_zero, epidemicDictionary_one,
    epidemicDictionary_two, epidemicDictionary_three, epidemicDictionary_four, mkCompartments_eta]

/-- The 17-observable dictionary `epidemicDictionary` is smooth (`ContDiffOn ℝ ⊤`) on the open
half-space `{x | x 4 < 1}` where `1 - d > 0`. -/
theorem contDiffOn_epidemicDictionary :
    ContDiffOn ℝ ⊤ epidemicDictionary {x | x 4 < 1} := by
  rw [contDiffOn_piLp 2]
  have hc : ∀ k : Fin 5, ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 5) ↦ x k)
      {x | x 4 < 1} := fun _ ↦ contDiffOn_piLp_apply 2
  have hden : ∀ x ∈ ({x : EuclideanSpace ℝ (Fin 5) | x 4 < 1} : Set _), 1 - x 4 ≠ 0 :=
    fun _ hx ↦ sub_ne_zero.mpr (ne_of_gt hx)
  intro j
  fin_cases j <;> simp only [epidemicDictionary_def, WithLp.ofLp_toLp] <;>
    first
    | exact hc _
    | exact (hc _).mul (hc _)
    | exact (hc _).pow 2
    | exact ((hc 0).mul (hc 2)).div (contDiffOn_const.sub (hc 4)) hden

/-- `epidemicDictionary` is smooth (`ContDiffOn ℝ ⊤`) on the normalized simplex `simplexDelta`. -/
theorem contDiffOn_epidemicDictionary_simplexDelta :
    ContDiffOn ℝ ⊤ epidemicDictionary simplexDelta :=
  contDiffOn_epidemicDictionary.mono fun _ hx ↦ (mem_simplexDelta_iff.mp hx).2.2

/-- Explicit `5 × 17` linear readout matrix expressing the normalized SEIRSD vector field as a
linear combination of the entries of `epidemicDictionary`. -/
noncomputable def seirsdObservableReadout (β σ γ μ α : ℝ) : Matrix (Fin 5) (Fin 17) ℝ :=
  Matrix.of ![Pi.single 3 α + Pi.single 11 (-β), Pi.single 1 (-σ) + Pi.single 11 β,
    Pi.single 1 σ + Pi.single 2 (-(γ + μ)), Pi.single 2 γ + Pi.single 3 (-α), Pi.single 2 μ]

theorem seirsdObservableReadout_def (β σ γ μ α : ℝ) :
    seirsdObservableReadout β σ γ μ α = Matrix.of ![Pi.single 3 α + Pi.single 11 (-β),
      Pi.single 1 (-σ) + Pi.single 11 β, Pi.single 1 σ + Pi.single 2 (-(γ + μ)),
      Pi.single 2 γ + Pi.single 3 (-α), Pi.single 2 μ] := by rfl

/-- Exact linear representation of the nonlinear normalized SEIRSD vector field in the lifted
17-observable dictionary space: `(seirsdObservableReadout β σ γ μ α) Φ(x) = F(x)`. -/
theorem toEuclideanLin_seirsdObservableReadout_epidemicDictionary (β σ γ μ α : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    (seirsdObservableReadout β σ γ μ α).toEuclideanLin (epidemicDictionary x) =
      normalizedField β σ γ μ α x := by
  apply compartment_ext <;>
    simp only [seirsdObservableReadout_def, epidemicDictionary_def, toLpLin_apply,
      WithLp.ofLp_toLp, mulVec, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, add_dotProduct, single_dotProduct, normalizedField_zero,
      normalizedField_one, normalizedField_two, normalizedField_three, normalizedField_four] <;>
    ring

/-! ### Section 3.2: Latent Koopman linear ODE and matrix-exponential propagator -/

/-- Matrix-exponential Koopman propagator `z(t) = e^{t K} z₀` acting on latent observables in
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def koopmanPropagator {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (NormedSpace.exp (t • K)).toEuclideanLin z₀

theorem koopmanPropagator_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin m)) :
    koopmanPropagator K t z₀ = (NormedSpace.exp (t • K)).toEuclideanLin z₀ := by rfl

/-- At `t = 0`, the Koopman propagator reduces to the identity on `EuclideanSpace ℝ (Fin m)`. -/
@[simp]
theorem koopmanPropagator_zero {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (z₀ : EuclideanSpace ℝ (Fin m)) : koopmanPropagator K 0 z₀ = z₀ := by
  simp [koopmanPropagator_def, NormedSpace.exp_zero]

/-- One-parameter group property of the Koopman propagator:
`e^{(t + s) K} z₀ = e^{t K} (e^{s K} z₀)`. -/
theorem koopmanPropagator_add {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (t s : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin m)) :
    koopmanPropagator K (t + s) z₀ = koopmanPropagator K t (koopmanPropagator K s z₀) := by
  have hcomm : Commute (t • K) (s • K) := (Commute.refl K).smul_left t |>.smul_right s
  rw [koopmanPropagator_def, add_smul, Matrix.exp_add_of_commute (t • K) (s • K) hcomm,
    toLpLin_mul_same, LinearMap.comp_apply, ← koopmanPropagator_def, ← koopmanPropagator_def]

/-- Propagating forward by `-t` and then by `t` recovers the initial latent vector. -/
@[simp]
theorem koopmanPropagator_add_neg_cancel {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin m)) :
    koopmanPropagator K t (koopmanPropagator K (-t) z₀) = z₀ := by
  rw [← koopmanPropagator_add, add_neg_cancel, koopmanPropagator_zero]

private noncomputable def matrixToEuclideanCLM (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Matrix.toEuclideanLin : Matrix (Fin m) (Fin m) ℝ ≃ₗ[ℝ] _).toLinearMap).toContinuousLinearMap

private lemma matrixToEuclideanCLM_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : matrixToEuclideanCLM m A v = A.toEuclideanLin v := by
  simp [matrixToEuclideanCLM]

/-- Time derivative of the Koopman propagator: `d/dτ (e^{τ K} z₀)|_{τ = t} = K (e^{t K} z₀)`. -/
theorem hasDerivAt_koopmanPropagator {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (z₀ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    HasDerivAt (fun τ ↦ koopmanPropagator K τ z₀)
      (K.toEuclideanLin (koopmanPropagator K t z₀)) t := by
  let evalZ₀ : Matrix (Fin m) (Fin m) ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) z₀).comp (matrixToEuclideanCLM m)
  have hderiv : HasDerivAt (fun τ ↦ evalZ₀ (NormedSpace.exp (τ • K)))
      (evalZ₀ (K * NormedSpace.exp (t • K))) t :=
    evalZ₀.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) K t)
  have hval : evalZ₀ (K * NormedSpace.exp (t • K)) =
      K.toEuclideanLin (koopmanPropagator K t z₀) := by
    simp [evalZ₀, matrixToEuclideanCLM_apply, koopmanPropagator_def]
  simpa only [evalZ₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    matrixToEuclideanCLM_apply, ← koopmanPropagator_def, hval] using hderiv

/-- `deriv` form of the latent Koopman ODE satisfied by `koopmanPropagator`. -/
theorem deriv_koopmanPropagator {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (z₀ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    deriv (fun τ ↦ koopmanPropagator K τ z₀) t =
      K.toEuclideanLin (koopmanPropagator K t z₀) :=
  (hasDerivAt_koopmanPropagator K z₀ t).deriv

/-- Global existence and uniqueness for the autonomous linear Koopman ODE `z'(t) = K z(t)` with
initial condition `z(0) = z₀`: a trajectory `z : ℝ → EuclideanSpace ℝ (Fin m)` solves the initial
value problem on `ℝ` if and only if `z(t) = koopmanPropagator K t z₀` for all `t : ℝ`. -/
theorem eq_koopmanPropagator_iff_isLatentKoopmanSol {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (z₀ : EuclideanSpace ℝ (Fin m)) (z : ℝ → EuclideanSpace ℝ (Fin m)) :
    (z 0 = z₀ ∧ ∀ t : ℝ, HasDerivAt z (K.toEuclideanLin (z t)) t) ↔
      ∀ t : ℝ, z t = koopmanPropagator K t z₀ := by
  constructor
  · rintro ⟨hz0, hderiv⟩ t
    let c : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      fun τ ↦ matrixToEuclideanCLM m (NormedSpace.exp (τ • (-K)))
    have hc : ∀ τ : ℝ, HasDerivAt c
        (matrixToEuclideanCLM m (NormedSpace.exp (τ • (-K)) * (-K))) τ :=
      fun τ ↦ (matrixToEuclideanCLM m).hasFDerivAt.comp_hasDerivAt τ
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-K) τ)
    have hw : ∀ τ : ℝ, HasDerivAt (fun s ↦ c s (z s)) 0 τ := fun τ ↦ by
      have hprod := (hc τ).clm_apply (hderiv τ)
      have hzero : matrixToEuclideanCLM m (NormedSpace.exp (τ • (-K)) * (-K)) (z τ) +
          c τ (K.toEuclideanLin (z τ)) = 0 := by simp [c, matrixToEuclideanCLM_apply]
      rwa [hzero] at hprod
    have hconst : c t (z t) = c 0 (z 0) :=
      is_const_of_deriv_eq_zero (fun τ ↦ (hw τ).differentiableAt) (fun τ ↦ (hw τ).deriv) t 0
    have hct : c t (z t) = koopmanPropagator K (-t) (z t) := by
      simp [c, matrixToEuclideanCLM_apply, koopmanPropagator_def, smul_neg, neg_smul]
    have hc0 : c 0 (z 0) = z₀ := by
      simp [c, matrixToEuclideanCLM_apply, hz0, NormedSpace.exp_zero]
    rw [← koopmanPropagator_add_neg_cancel K t (z t), hct.symm.trans (hconst.trans hc0)]
  · intro h
    refine ⟨(h 0).trans (koopmanPropagator_zero K z₀), fun t ↦ ?_⟩
    rw [funext h]
    exact hasDerivAt_koopmanPropagator K z₀ t

/-! ### Section 3.3: Decoder state reconstruction and exact Koopman conjugacy -/

/-- Full encoder-decoder state reconstruction `x̂ = Ψ(Φ(x))` mapping an epidemic state through
observable lifting `Φ` and latent decoder `Ψ`. -/
def reconstructState {m : ℕ} (Φ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin m))
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 5))
    (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  Ψ (Φ x)

theorem reconstructState_def {m : ℕ} (Φ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin m))
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 5))
    (x : EuclideanSpace ℝ (Fin 5)) : reconstructState Φ Ψ x = Ψ (Φ x) := by rfl

/-- Pairing `epidemicDictionary` with `dictStateProj` yields exact state reconstruction. -/
@[simp]
theorem reconstructState_epidemicDictionary_dictStateProj (x : EuclideanSpace ℝ (Fin 5)) :
    reconstructState epidemicDictionary dictStateProj x = x :=
  dictStateProj_epidemicDictionary x

/-- Exact Koopman conjugacy forecasting theorem: if the lifted trajectory `z(t) = Φ(x(t))`
evolves according to the linear Koopman ODE `z'(t) = K z(t)` and the decoder `Ψ` reconstructs
`x(t)` along the trajectory, then propagating `Φ(x(0))` by `koopmanPropagator K t` and decoding
via `Ψ` recovers `x(t)` identically for all `t : ℝ`. -/
theorem koopman_conjugacy_forecast {m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin m))
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 5))
    (K : Matrix (Fin m) (Fin m) ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 5))
    (hkoop : ∀ t : ℝ, HasDerivAt (fun τ ↦ Φ (x τ)) (K.toEuclideanLin (Φ (x t))) t)
    (hrec : ∀ t : ℝ, Ψ (Φ (x t)) = x t) (t : ℝ) :
    Ψ (koopmanPropagator K t (Φ (x 0))) = x t := by
  have hz : Φ (x t) = koopmanPropagator K t (Φ (x 0)) :=
    (eq_koopmanPropagator_iff_isLatentKoopmanSol K (Φ (x 0)) (fun τ ↦ Φ (x τ))).mp ⟨rfl, hkoop⟩ t
  rw [← hz, hrec t]

/-- Specialization of `koopman_conjugacy_forecast` to `epidemicDictionary` and `dictStateProj`. -/
theorem dictStateProj_koopmanPropagator_epidemicDictionary
    (K : Matrix (Fin 17) (Fin 17) ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 5))
    (hkoop : ∀ t : ℝ, HasDerivAt (fun τ ↦ epidemicDictionary (x τ))
      (K.toEuclideanLin (epidemicDictionary (x t))) t) (t : ℝ) :
    dictStateProj (koopmanPropagator K t (epidemicDictionary (x 0))) = x t :=
  koopman_conjugacy_forecast epidemicDictionary dictStateProj K x hkoop
    (fun τ ↦ dictStateProj_epidemicDictionary (x τ)) t

/-! ### Section 3.4: Physics-informed SEIRSD residual operator -/

/-- Normalized SEIRSD physics-informed residual operator `ℛ(t) = x̂'(t) - F(x̂(t))` evaluated on a
candidate state trajectory `xhat : ℝ → EuclideanSpace ℝ (Fin 5)` at time `t`. -/
noncomputable def physicsResidual (β σ γ μ α : ℝ)
    (xhat : ℝ → EuclideanSpace ℝ (Fin 5)) (t : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  deriv xhat t - normalizedField β σ γ μ α (xhat t)

theorem physicsResidual_def (β σ γ μ α : ℝ) (xhat : ℝ → EuclideanSpace ℝ (Fin 5)) (t : ℝ) :
    physicsResidual β σ γ μ α xhat t = deriv xhat t - normalizedField β σ γ μ α (xhat t) := by rfl

/-- Evaluation of `physicsResidual` when `xhat` has explicit derivative `v` at `t`. -/
theorem physicsResidual_eq_of_hasDerivAt (β σ γ μ α : ℝ)
    {xhat : ℝ → EuclideanSpace ℝ (Fin 5)} {v : EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (hd : HasDerivAt xhat v t) :
    physicsResidual β σ γ μ α xhat t = v - normalizedField β σ γ μ α (xhat t) := by
  rw [physicsResidual_def, hd.deriv]

/-- Guarded vanishing characterization of `physicsResidual`: at any point `t` where `xhat` is
differentiable, `physicsResidual β σ γ μ α xhat t = 0` if and only if `xhat` satisfies the
normalized SEIRSD ODE `HasDerivAt xhat (normalizedField β σ γ μ α (xhat t)) t`. -/
theorem physicsResidual_eq_zero_iff_hasDerivAt (β σ γ μ α : ℝ)
    {xhat : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ} (hd : DifferentiableAt ℝ xhat t) :
    physicsResidual β σ γ μ α xhat t = 0 ↔
      HasDerivAt xhat (normalizedField β σ γ μ α (xhat t)) t := by
  rw [physicsResidual_def, sub_eq_zero]
  exact ⟨fun h ↦ h ▸ hd.hasDerivAt, HasDerivAt.deriv⟩

/-- Sum of all five compartment residuals equals the time derivative of the reconstructed total
population `totalPop (xhat t)` whenever `xhat` is differentiable at `t`. -/
theorem totalPop_physicsResidual (β σ γ μ α : ℝ)
    {xhat : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ} (hd : DifferentiableAt ℝ xhat t) :
    totalPop (physicsResidual β σ γ μ α xhat t) = deriv (fun τ ↦ totalPop (xhat τ)) t := by
  have htot : HasDerivAt (fun τ ↦ totalPopCLM (xhat τ)) (totalPopCLM (deriv xhat t)) t :=
    totalPopCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  simp only [totalPopCLM_apply] at htot
  rw [physicsResidual_def, totalPop_sub, totalPop_normalizedField, sub_zero, htot.deriv]

/-! ### Sections 3.5–3.7: Composite loss, parameter reparameterization, and optimality -/

/-- Data reconstruction mean-squared error loss
`ℒ_data = N_d⁻¹ ∑_{j=1}^{N_d} ‖x_j - x̂_j‖₂²` across `Nd` observed epidemic snapshots. -/
noncomputable def dataLoss {Nd : ℕ} (xObs xHat : Fin Nd → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (Nd : ℝ)⁻¹ * ∑ j : Fin Nd, ‖xObs j - xHat j‖ ^ 2

theorem dataLoss_def {Nd : ℕ} (xObs xHat : Fin Nd → EuclideanSpace ℝ (Fin 5)) :
    dataLoss xObs xHat = (Nd : ℝ)⁻¹ * ∑ j : Fin Nd, ‖xObs j - xHat j‖ ^ 2 := by rfl

/-- Koopman latent consistency mean-squared error loss
`ℒ_koop = N_d⁻¹ ∑_{j=1}^{N_d} ‖dz_j/dt - K z_j‖₂²`. -/
noncomputable def koopmanLoss {Nd m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (z dzdt : Fin Nd → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (Nd : ℝ)⁻¹ * ∑ j : Fin Nd, ‖dzdt j - K.toEuclideanLin (z j)‖ ^ 2

theorem koopmanLoss_def {Nd m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (z dzdt : Fin Nd → EuclideanSpace ℝ (Fin m)) :
    koopmanLoss K z dzdt =
      (Nd : ℝ)⁻¹ * ∑ j : Fin Nd, ‖dzdt j - K.toEuclideanLin (z j)‖ ^ 2 := by rfl

/-- Physics-informed residual mean-squared error loss
`ℒ_phys = N_r⁻¹ ∑_{j=1}^{N_r} ‖ℛ(t_j)‖₂²` across `Nr` collocation points. -/
noncomputable def physicsLoss {Nr : ℕ} (β σ γ μ α : ℝ)
    (xhat : ℝ → EuclideanSpace ℝ (Fin 5)) (tColloc : Fin Nr → ℝ) : ℝ :=
  (Nr : ℝ)⁻¹ * ∑ j : Fin Nr, ‖physicsResidual β σ γ μ α xhat (tColloc j)‖ ^ 2

theorem physicsLoss_def {Nr : ℕ} (β σ γ μ α : ℝ)
    (xhat : ℝ → EuclideanSpace ℝ (Fin 5)) (tColloc : Fin Nr → ℝ) :
    physicsLoss β σ γ μ α xhat tColloc =
      (Nr : ℝ)⁻¹ * ∑ j : Fin Nr, ‖physicsResidual β σ γ μ α xhat (tColloc j)‖ ^ 2 := by rfl

/-- Epidemiological admissibility and parameter regularization loss `ℒ_cons = ℒ_pos + ℒ_param`. -/
noncomputable def constraintLoss (Lpos Lparam : ℝ) : ℝ := Lpos + Lparam

theorem constraintLoss_def (Lpos Lparam : ℝ) : constraintLoss Lpos Lparam = Lpos + Lparam := by rfl

/-- Full K-PINN composite training objective
`ℒ = λ_d ℒ_data + λ_k ℒ_koop + λ_p ℒ_phys + λ_c ℒ_cons`. -/
noncomputable def compositeLoss (lamD lamK lamP lamC Ldata Lkoop Lphys Lcons : ℝ) : ℝ :=
  lamD * Ldata + lamK * Lkoop + lamP * Lphys + lamC * Lcons

theorem compositeLoss_def (lamD lamK lamP lamC Ldata Lkoop Lphys Lcons : ℝ) :
    compositeLoss lamD lamK lamP lamC Ldata Lkoop Lphys Lcons =
      lamD * Ldata + lamK * Lkoop + lamP * Lphys + lamC * Lcons := by rfl

private lemma inv_nat_mul_sum_norm_sq_nonneg {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (v : Fin N → E) : 0 ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖v j‖ ^ 2 :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma inv_nat_mul_sum_norm_sq_eq_zero_iff {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    (hN : 0 < N) (v : Fin N → E) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, ‖v j‖ ^ 2 = 0 ↔ ∀ j : Fin N, v j = 0 := by
  have hN_ne : ((N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [mul_eq_zero, or_iff_right hN_ne, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero]

/-- `dataLoss` is nonnegative for all observed and reconstructed snapshot arrays. -/
theorem dataLoss_nonneg {Nd : ℕ} (xObs xHat : Fin Nd → EuclideanSpace ℝ (Fin 5)) :
    0 ≤ dataLoss xObs xHat :=
  inv_nat_mul_sum_norm_sq_nonneg fun j ↦ xObs j - xHat j

/-- `koopmanLoss` is nonnegative for every Koopman matrix and latent snapshot array. -/
theorem koopmanLoss_nonneg {Nd m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (z dzdt : Fin Nd → EuclideanSpace ℝ (Fin m)) : 0 ≤ koopmanLoss K z dzdt :=
  inv_nat_mul_sum_norm_sq_nonneg fun j ↦ dzdt j - K.toEuclideanLin (z j)

/-- `physicsLoss` is nonnegative for all candidate trajectories and collocation arrays. -/
theorem physicsLoss_nonneg {Nr : ℕ} (β σ γ μ α : ℝ)
    (xhat : ℝ → EuclideanSpace ℝ (Fin 5)) (tColloc : Fin Nr → ℝ) :
    0 ≤ physicsLoss β σ γ μ α xhat tColloc :=
  inv_nat_mul_sum_norm_sq_nonneg fun j ↦ physicsResidual β σ γ μ α xhat (tColloc j)

/-- `constraintLoss` is nonnegative whenever `Lpos` and `Lparam` are nonnegative. -/
theorem constraintLoss_nonneg {Lpos Lparam : ℝ} (hpos : 0 ≤ Lpos) (hparam : 0 ≤ Lparam) :
    0 ≤ constraintLoss Lpos Lparam := add_nonneg hpos hparam

/-- `compositeLoss` is nonnegative whenever all weights and component losses are nonnegative. -/
theorem compositeLoss_nonneg {lamD lamK lamP lamC Ldata Lkoop Lphys Lcons : ℝ}
    (hlamD : 0 ≤ lamD) (hlamK : 0 ≤ lamK) (hlamP : 0 ≤ lamP) (hlamC : 0 ≤ lamC)
    (hdata : 0 ≤ Ldata) (hkoop : 0 ≤ Lkoop) (hphys : 0 ≤ Lphys) (hcons : 0 ≤ Lcons) :
    0 ≤ compositeLoss lamD lamK lamP lamC Ldata Lkoop Lphys Lcons := by
  rw [compositeLoss_def]; positivity

/-- For `0 < Nd`, `dataLoss` vanishes if and only if reconstructed snapshots match observations. -/
theorem dataLoss_eq_zero_iff {Nd : ℕ} (hNd : 0 < Nd)
    (xObs xHat : Fin Nd → EuclideanSpace ℝ (Fin 5)) :
    dataLoss xObs xHat = 0 ↔ xHat = xObs := by
  rw [dataLoss_def, inv_nat_mul_sum_norm_sq_eq_zero_iff hNd]
  simp only [sub_eq_zero, funext_iff, eq_comm]

/-- For `0 < Nd`, `koopmanLoss` vanishes if and only if `dzdt j = K z_j` at every snapshot `j`. -/
theorem koopmanLoss_eq_zero_iff {Nd m : ℕ} (hNd : 0 < Nd) (K : Matrix (Fin m) (Fin m) ℝ)
    (z dzdt : Fin Nd → EuclideanSpace ℝ (Fin m)) :
    koopmanLoss K z dzdt = 0 ↔ ∀ j : Fin Nd, dzdt j = K.toEuclideanLin (z j) := by
  rw [koopmanLoss_def, inv_nat_mul_sum_norm_sq_eq_zero_iff hNd]; simp only [sub_eq_zero]

/-- For `0 < Nr`, `physicsLoss` vanishes if and only if `physicsResidual` vanishes at every
collocation point. -/
theorem physicsLoss_eq_zero_iff {Nr : ℕ} (hNr : 0 < Nr) (β σ γ μ α : ℝ)
    (xhat : ℝ → EuclideanSpace ℝ (Fin 5)) (tColloc : Fin Nr → ℝ) :
    physicsLoss β σ γ μ α xhat tColloc = 0 ↔
      ∀ j : Fin Nr, physicsResidual β σ γ μ α xhat (tColloc j) = 0 :=
  inv_nat_mul_sum_norm_sq_eq_zero_iff hNr _

/-- Exact zero-loss characterization of the composite K-PINN objective: under strictly positive
sample counts `Nd, Nr > 0`, strictly positive weights `lamD, lamK, lamP, lamC > 0`, and nonnegative
penalties `Lpos, Lparam ≥ 0`, `compositeLoss` vanishes if and only if data reconstruction, latent
Koopman consistency, collocation physics residuals, and both constraint penalties all vanish. -/
theorem compositeLoss_eq_zero_iff {Nd Nr m : ℕ}
    {lamD lamK lamP lamC Lpos Lparam : ℝ} (β σ γ μ α : ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (xObs xHat : Fin Nd → EuclideanSpace ℝ (Fin 5))
    (z dzdt : Fin Nd → EuclideanSpace ℝ (Fin m))
    (xhat : ℝ → EuclideanSpace ℝ (Fin 5)) (tColloc : Fin Nr → ℝ)
    (hNd : 0 < Nd) (hNr : 0 < Nr)
    (hlamD : 0 < lamD) (hlamK : 0 < lamK) (hlamP : 0 < lamP) (hlamC : 0 < lamC)
    (hpos : 0 ≤ Lpos) (hparam : 0 ≤ Lparam) :
    compositeLoss lamD lamK lamP lamC
        (dataLoss xObs xHat) (koopmanLoss K z dzdt)
        (physicsLoss β σ γ μ α xhat tColloc) (constraintLoss Lpos Lparam) = 0 ↔
      xHat = xObs ∧ (∀ j, dzdt j = K.toEuclideanLin (z j)) ∧
        (∀ j, physicsResidual β σ γ μ α xhat (tColloc j) = 0) ∧ Lpos = 0 ∧ Lparam = 0 := by
  have hd_nn := dataLoss_nonneg xObs xHat
  have hk_nn := koopmanLoss_nonneg K z dzdt
  have hp_nn := physicsLoss_nonneg β σ γ μ α xhat tColloc
  rw [← dataLoss_eq_zero_iff hNd, ← koopmanLoss_eq_zero_iff hNd,
    ← physicsLoss_eq_zero_iff hNr, compositeLoss_def, constraintLoss_def]
  refine ⟨fun h ↦ ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, ?_⟩
  rintro ⟨h1, h2, h3, h4, h5⟩; simp [h1, h2, h3, h4, h5]

/-- Equivalence between membership in `omegaSet 1` and the combined box and conservation
constraints `0 ≤ s, e, i, r, d ≤ 1` and `s + e + i + r + d = 1`. -/
theorem mem_omegaSet_one_iff_mem_Icc_and_totalPop {x : EuclideanSpace ℝ (Fin 5)} :
    x ∈ omegaSet 1 ↔ (∀ j : Fin 5, x j ∈ Icc (0 : ℝ) 1) ∧ totalPop x = 1 :=
  ⟨fun hx ↦ ⟨fun j ↦ ⟨(mem_omegaSet_iff.mp hx).1 j, coord_le_of_mem_omegaSet hx j⟩,
    (mem_omegaSet_iff.mp hx).2⟩,
   fun ⟨hb, htot⟩ ↦ mem_omegaSet_iff.mpr ⟨fun j ↦ (hb j).1, htot⟩⟩

/-- Componentwise exponential parameter bijection mapping unconstrained log-parameters
`(β̃, δ̃, γ̃, μ̃) ∈ ℝ⁴` onto strictly positive epidemiological rate quadruples in
`{p : Fin 4 → ℝ // ∀ k, 0 < p k}` with inverse given by componentwise `Real.log`. -/
noncomputable def expParamEquiv : (Fin 4 → ℝ) ≃ {p : Fin 4 → ℝ // ∀ k, 0 < p k} where
  toFun q := ⟨fun k ↦ Real.exp (q k), fun k ↦ Real.exp_pos (q k)⟩
  invFun p := fun k ↦ Real.log (p.1 k)
  left_inv q := funext fun k ↦ Real.log_exp (q k)
  right_inv p := Subtype.ext <| funext fun k ↦ Real.exp_log (p.2 k)

@[simp] theorem expParamEquiv_apply_coe (q : Fin 4 → ℝ) (k : Fin 4) :
    (expParamEquiv q : Fin 4 → ℝ) k = Real.exp (q k) := by rfl

@[simp] theorem expParamEquiv_symm_apply (p : {p : Fin 4 → ℝ // ∀ k, 0 < p k}) (k : Fin 4) :
    expParamEquiv.symm p k = Real.log (p.1 k) := by rfl

/-- Vanishing of the composite K-PINN objective on an exact Koopman-lifted SEIRSD trajectory: when
`x` solves the normalized SEIRSD ODE, `Φ ∘ x` evolves under `K`, `Ψ` reconstructs `x` along the
trajectory, and `Lpos = Lparam = 0`, `compositeLoss` achieves its global minimum `0`. -/
theorem compositeLoss_eq_zero_of_exact_kpinn {Nd Nr m : ℕ}
    (lamD lamK lamP lamC β σ γ μ α : ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (Φ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin m))
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 5))
    (x : ℝ → EuclideanSpace ℝ (Fin 5)) (tObs : Fin Nd → ℝ) (tColloc : Fin Nr → ℝ)
    (hode : ∀ t : ℝ, HasDerivAt x (normalizedField β σ γ μ α (x t)) t)
    (hkoop : ∀ t : ℝ, HasDerivAt (fun τ ↦ Φ (x τ)) (K.toEuclideanLin (Φ (x t))) t)
    (hrec : ∀ t : ℝ, Ψ (Φ (x t)) = x t) :
    compositeLoss lamD lamK lamP lamC
      (dataLoss (fun j ↦ x (tObs j)) (fun j ↦ reconstructState Φ Ψ (x (tObs j))))
      (koopmanLoss K (fun j ↦ Φ (x (tObs j))) (fun j ↦ deriv (fun τ ↦ Φ (x τ)) (tObs j)))
      (physicsLoss β σ γ μ α (fun t ↦ reconstructState Φ Ψ (x t)) tColloc)
      (constraintLoss 0 0) = 0 := by
  have hrec_fun : (fun t ↦ reconstructState Φ Ψ (x t)) = x :=
    funext fun t ↦ (reconstructState_def Φ Ψ (x t)).trans (hrec t)
  have hdata0 : dataLoss (fun j ↦ x (tObs j))
      (fun j ↦ reconstructState Φ Ψ (x (tObs j))) = 0 := by
    simp [dataLoss_def, reconstructState_def, hrec]
  have hkoop0 : koopmanLoss K (fun j ↦ Φ (x (tObs j)))
      (fun j ↦ deriv (fun τ ↦ Φ (x τ)) (tObs j)) = 0 := by
    simp [koopmanLoss_def, fun j ↦ (hkoop (tObs j)).deriv]
  have hphys0 : physicsLoss β σ γ μ α (fun t ↦ reconstructState Φ Ψ (x t)) tColloc = 0 := by
    rw [hrec_fun]; simp [physicsLoss_def, physicsResidual_def, fun j ↦ (hode (tColloc j)).deriv]
  simp [compositeLoss_def, constraintLoss_def, hdata0, hkoop0, hphys0]

end Papers.arxiv_2606_15201
