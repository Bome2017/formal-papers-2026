module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Farnsworth, Felix Finster, Claudio F.
   Paganini, Tejinder P. Singh, "Causal Fermion Systems, Non-Commutative Geometry and
   Generalized Trace Dynamics", arXiv:2603.05018, https://arxiv.org/abs/2603.05018, DOI:
   https://doi.org/10.22323/1.509.0253. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2603_05018.BatemanAndSTM
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# STM Matrix Bateman Oscillator, Normal Modes, and Self-Quadratic Errata

Formalizes Section 2.3.5 (`\label{sec:bateman-stm}`, `tracedynamics.tex:840-895`) of
Farnsworth–Finster–Paganini–Singh (`arXiv:2603.05018`) on `Matrix (Fin d) (Fin d) 𝕜`
(`ℝ` or `ℂ`, `open scoped Matrix.Norms.Frobenius`) via
`TauCeti.isActionStationary_iff_eulerLagrange`:

1. **Free and Bateman-generalized STM matrix Lagrangians**:
   variational equivalence
   `IsActionStationary ↔ (Q̈₁ + γ Q̇₁ + k Q₁ = 0 ∧ Q̈₂ - γ Q̇₂ + k Q₂ = 0)`,
   conserved total trace-Hamiltonian `Re Tr(Q̇₁ Q̇₂ + k Q₁ Q₂)`, and an explicit non-commuting
   `Fin 2` damped/amplified matrix witness.
2. **Matrix normal modes & ghost signature**: `Q_± = (Q₁ ± Q₂) / √2`, diagonalization of the
   `γ = 0` Lagrangian, decoupled harmonic normal-mode equations, and indefinite kinetic signature.
3. **Section 2.3.5 self-quadratic `k`-term & kinetic regulator (Case-1 errata)**:
   proves that adding `± (k/2) Re Tr(Q₁² + Q₂²)` to `Re Tr(Q̇₁ Q̇₂)` yields coupled equations
   `Q̈₁ ∓ k Q₂ = 0 ∧ Q̈₂ ∓ k Q₁ = 0` (explicitly refuted for `Q̈ᵢ + k Qᵢ = 0` at both signs),
   and characterizes the kinetic regulator `Re Tr(V₁ V₂) + ε Re Tr(V₁² + V₂²)`, which remains
   indefinite for `0 ≤ ε < 1/2` (including `ε → 0⁺`) and becomes positive definite on Hermitian
   matrices iff `ε > 1/2`.

All declarations are verified under standard Lean axioms.

## Source correspondence

* `tracedynamics.tex:840-879`: `stmBatemanL`,
  `stmBatemanL_free`, `stmBateman_isActionStationary_iff`, `stmBateman_free_isActionStationary_iff`,
  `stmBateman_harmonic_isActionStationary_iff`, `stmBateman_energy_eq`,
  `stmBateman_energy_conserved`, `stmBateman_matrix_witness`
* `tracedynamics.tex:852, 877`: `stmBatemanNormalPlus`, `stmBatemanNormalMinus`,
  `stmBatemanL_normalModes`, `stmBateman_normalModes_eom`, `stmBateman_kinetic_indefinite`
* `tracedynamics.tex:881-885` (Case-1 erratum): `stmSelfQuadL`,
  `stmSelfQuad_isActionStationary_iff`, `stmSelfQuad_normalModes_eom`,
  `stmSelfQuad_counterexample_add`, `stmSelfQuad_counterexample_sub`, `stmRegulatedKinetic`,
  `stmRegulatedKinetic_normalModes`, `stmRegulatedKinetic_indefinite_below_half`,
  `stmRegulatedKinetic_posDef_of_gt_half`

## Formalization Notes

* **Case-1 discrepancy (`tracedynamics.tex:881-885`)**: Section 2.3.5 asserts that adding
  `(k/2) Tr(Q₁² + Q₂²)` to `Tr(Q̇₁ Q̇₂)` still yields `Q̈ᵢ + k Qᵢ = 0`, and proposes a small
  regulator `ε Tr(Q̇₁² + Q̇₂²)` (`ε → 0⁺`) for a positive-definite kinetic metric. Because `L₀`
  cross-couples `Q̇₁` and `Q̇₂`, any self-quadratic potential `(s k / 2) Tr(Q₁² + Q₂²)` produces
  the coupled system `Q̈₁ - s k Q₂ = 0`, `Q̈₂ - s k Q₁ = 0` (`stmSelfQuad_isActionStationary_iff`),
  splitting into opposite signs on `(Q₊, Q₋)` and refuted for `Q̈ᵢ + k Qᵢ = 0` at both `s = 1`
  (`stmSelfQuad_counterexample_add`) and `s = -1` (`stmSelfQuad_counterexample_sub`). Likewise,
  `Re Tr(V₁ V₂) + ε Re Tr(V₁² + V₂²)` equals `(1/2 + ε) Re Tr(V₊²) + (ε - 1/2) Re Tr(V₋²)`,
  remaining indefinite for `0 ≤ ε < 1/2` (`stmRegulatedKinetic_indefinite_below_half`) and
  requiring `ε > 1/2` on Hermitian matrices (`stmRegulatedKinetic_posDef_of_gt_half`).
-/

public section

open scoped ContDiff Interval Matrix.Norms.Frobenius Matrix Topology
open ContinuousLinearMap Filter Set

namespace Papers.arxiv_2603_05018

section MatrixBatemanOscillator

private noncomputable def rsmulMatCLM (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (r : ℝ) :
    Matrix (Fin d) (Fin d) 𝕜 →L[ℝ] Matrix (Fin d) (Fin d) 𝕜 :=
  r • ContinuousLinearMap.id ℝ (Matrix (Fin d) (Fin d) 𝕜)

private theorem rsmulMatCLM_apply (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (r : ℝ)
    (M : Matrix (Fin d) (Fin d) 𝕜) :
    rsmulMatCLM 𝕜 d r M = r • M := by rfl

private theorem realTracePairCLM_sub {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A₁ A₂ B₁ B₂ : Matrix (Fin d) (Fin d) 𝕜) :
    realTracePairCLM 𝕜 d (A₁ - A₂) (B₁ - B₂) =
      realTracePairCLM 𝕜 d A₁ B₁ - realTracePairCLM 𝕜 d A₂ B₂ := by
  apply ContinuousLinearMap.ext
  rintro ⟨X₁, X₂⟩
  simp only [realTracePairCLM_apply, sub_apply, Matrix.sub_mul, Matrix.trace_sub, map_sub]
  ring

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- **STM Bateman matrix Lagrangian** (`tracedynamics.tex:858-865`):
`L(Q₁, Q₂, V₁, V₂) = Re Tr(V₁ V₂ + (γ/2)(Q₁ V₂ - V₁ Q₂) - k Q₁ Q₂)`. -/
noncomputable def stmBatemanL (γ k : ℝ) (_ : ℝ)
    (p : (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜)) : ℝ :=
  RCLike.re (p.2.1 * p.2.2 + (γ / 2) • (p.1.1 * p.2.2 - p.2.1 * p.1.2) -
    k • (p.1.1 * p.1.2)).trace

/-- Definitional formula for `stmBatemanL`. -/
theorem stmBatemanL_def (γ k t : ℝ)
    (p : (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜)) :
    stmBatemanL (𝕜 := 𝕜) (d := d) γ k t p =
      RCLike.re (p.2.1 * p.2.2 + (γ / 2) • (p.1.1 * p.2.2 - p.2.1 * p.1.2) -
        k • (p.1.1 * p.1.2)).trace := by rfl

/-- Coordinate evaluation formula for `stmBatemanL`. -/
@[simp, grind =]
theorem stmBatemanL_apply (γ k t : ℝ) (Q₁ Q₂ V₁ V₂ : Matrix (Fin d) (Fin d) 𝕜) :
    stmBatemanL γ k t ((Q₁, Q₂), (V₁, V₂)) =
      RCLike.re (V₁ * V₂ + (γ / 2) • (Q₁ * V₂ - V₁ * Q₂) - k • (Q₁ * Q₂)).trace := by rfl

/-- Free STM Bateman limit (`γ = 0, k = 0`, `tracedynamics.tex:843`). -/
theorem stmBatemanL_free (t : ℝ) (Q₁ Q₂ V₁ V₂ : Matrix (Fin d) (Fin d) 𝕜) :
    stmBatemanL 0 0 t ((Q₁, Q₂), (V₁, V₂)) = RCLike.re (V₁ * V₂).trace := by
  simp [stmBatemanL_apply]

/-- `Function.uncurry (stmBatemanL γ k)` is smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_stmBatemanL (γ k : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (stmBatemanL (𝕜 := 𝕜) (d := d) γ k)) := by
  have hfn : Function.uncurry (stmBatemanL (𝕜 := 𝕜) (d := d) γ k) =
      fun z ↦ realTraceCLM 𝕜 d (z.2.2.1 * z.2.2.2 + (γ / 2) • (z.2.1.1 * z.2.2.2 -
        z.2.2.1 * z.2.1.2) - k • (z.2.1.1 * z.2.1.2)) := by
    ext z
    simp [Function.uncurry, stmBatemanL_def]
  rw [hfn]
  have h1 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ↦ z.2.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ↦ z.2.1.2) :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ↦ z.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h4 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ↦ z.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact (realTraceCLM 𝕜 d).contDiff.comp (((h3.mul h4).add
    ((contDiff_const (c := γ / 2)).smul ((h1.mul h4).sub (h3.mul h2)))).sub
    ((contDiff_const (c := k)).smul (h1.mul h2)))

/-- Explicit velocity Fréchet derivative of `stmBatemanL γ k`. -/
theorem hasFDerivAt_stmBatemanL_vel (γ k t : ℝ)
    (q v : Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) :
    HasFDerivAt (fun u ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k t (q, u))
      (realTracePairCLM 𝕜 d (v.2 - (γ / 2) • q.2) (v.1 + (γ / 2) • q.1)) v := by
  have hfn : (fun u ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k t (q, u)) =
      fun u ↦ realTraceCLM 𝕜 d (u.1 * u.2 + (γ / 2) • (q.1 * u.2 - u.1 * q.2) -
        k • (q.1 * q.2)) := by
    ext u
    simp [stmBatemanL_def]
  rw [hfn]
  let E := Matrix (Fin d) (Fin d) 𝕜
  have h1 : HasFDerivAt (fun u : E × E ↦ u.1) (ContinuousLinearMap.fst ℝ E E) v :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun u : E × E ↦ u.2) (ContinuousLinearMap.snd ℝ E E) v :=
    hasFDerivAt_snd
  have hf := ((h1.mul' h2).add ((((hasFDerivAt_const (𝕜 := ℝ) q.1 v).mul' h2).sub
    (h1.mul' (hasFDerivAt_const (𝕜 := ℝ) q.2 v))).const_smul (γ / 2))).sub
    (hasFDerivAt_const (𝕜 := ℝ) (k • (q.1 * q.2)) v)
  refine ((realTraceCLM 𝕜 d).hasFDerivAt.comp v hf).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro ⟨δ₁, δ₂⟩
  change realTraceCLM 𝕜 d (v.1 * δ₂ + δ₁ * v.2 + (γ / 2) • (q.1 * δ₂ + 0 * v.2 -
    (v.1 * 0 + δ₁ * q.2)) - 0) =
    realTracePairCLM 𝕜 d (v.2 - (γ / 2) • q.2) (v.1 + (γ / 2) • q.1) (δ₁, δ₂)
  rw [realTraceCLM_apply, realTracePairCLM_apply]
  simp only [zero_mul, mul_zero, zero_add, add_zero, sub_zero, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, map_add,
    map_sub, RCLike.smul_re, Matrix.trace_mul_comm δ₁ v.2, Matrix.trace_mul_comm δ₁ q.2]
  ring

/-- Value of `fderiv ℝ (fun u ↦ stmBatemanL γ k t (q, u)) v`. -/
theorem fderiv_stmBatemanL_vel (γ k t : ℝ)
    (q v : Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) :
    fderiv ℝ (fun u ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k t (q, u)) v =
      realTracePairCLM 𝕜 d (v.2 - (γ / 2) • q.2) (v.1 + (γ / 2) • q.1) :=
  (hasFDerivAt_stmBatemanL_vel γ k t q v).fderiv

/-- Explicit position Fréchet derivative of `stmBatemanL γ k`. -/
theorem hasFDerivAt_stmBatemanL_pos (γ k t : ℝ)
    (q v : Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) :
    HasFDerivAt (fun y ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k t (y, v))
      (realTracePairCLM 𝕜 d ((γ / 2) • v.2 - k • q.2) (-((γ / 2) • v.1) - k • q.1)) q := by
  have hfn : (fun y ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k t (y, v)) =
      fun y ↦ realTraceCLM 𝕜 d (v.1 * v.2 + (γ / 2) • (y.1 * v.2 - v.1 * y.2) -
        k • (y.1 * y.2)) := by
    ext y
    simp [stmBatemanL_def]
  rw [hfn]
  let E := Matrix (Fin d) (Fin d) 𝕜
  have h1 : HasFDerivAt (fun y : E × E ↦ y.1) (ContinuousLinearMap.fst ℝ E E) q :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : E × E ↦ y.2) (ContinuousLinearMap.snd ℝ E E) q :=
    hasFDerivAt_snd
  have hf := ((hasFDerivAt_const (𝕜 := ℝ) (v.1 * v.2) q).add
    (((h1.mul' (hasFDerivAt_const (𝕜 := ℝ) v.2 q)).sub
      ((hasFDerivAt_const (𝕜 := ℝ) v.1 q).mul' h2)).const_smul (γ / 2))).sub
    ((h1.mul' h2).const_smul k)
  refine ((realTraceCLM 𝕜 d).hasFDerivAt.comp q hf).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro ⟨η₁, η₂⟩
  change realTraceCLM 𝕜 d (0 + (γ / 2) • (q.1 * 0 + η₁ * v.2 - (v.1 * η₂ + 0 * q.2)) -
    k • (q.1 * η₂ + η₁ * q.2)) =
    realTracePairCLM 𝕜 d ((γ / 2) • v.2 - k • q.2) (-((γ / 2) • v.1) - k • q.1) (η₁, η₂)
  rw [realTraceCLM_apply, realTracePairCLM_apply]
  simp only [zero_mul, mul_zero, zero_add, add_zero]
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add,
    map_sub, RCLike.smul_re, RCLike.smul_re, map_sub, map_add,
    Matrix.trace_mul_comm η₁ v.2, Matrix.trace_mul_comm η₁ q.2,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_neg,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    map_sub, map_sub, map_neg, RCLike.smul_re, RCLike.smul_re, RCLike.smul_re, RCLike.smul_re]
  ring

/-- Value of `fderiv ℝ (fun y ↦ stmBatemanL γ k t (y, v)) q`. -/
theorem fderiv_stmBatemanL_pos (γ k t : ℝ)
    (q v : Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) :
    fderiv ℝ (fun y ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k t (y, v)) q =
      realTracePairCLM 𝕜 d ((γ / 2) • v.2 - k • q.2) (-((γ / 2) • v.1) - k • q.1) :=
  (hasFDerivAt_stmBatemanL_pos γ k t q v).fderiv

/-- **STM Bateman matrix Euler–Lagrange equivalence** (`tracedynamics.tex:870-874`): for `2 ≤ n
≤ ∞`, a `C^n` matrix pair `(Q₁, Q₂)` is action-stationary
for `stmBatemanL γ k` on `[a, b]` if and only if `Q̈₁ + γ • Q̇₁ + k • Q₁ = 0` and
`Q̈₂ - γ • Q̇₂ + k • Q₂ = 0` on `uIoo a b`. -/
theorem stmBateman_isActionStationary_iff {γ k : ℝ} {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hn' : n ≤ ∞) {Q₁ Q₂ : ℝ → Matrix (Fin d) (Fin d) 𝕜} {a b : ℝ}
    (h1 : ∀ t ∈ [[a, b]], ContDiffAt ℝ n Q₁ t) (h2 : ∀ t ∈ [[a, b]], ContDiffAt ℝ n Q₂ t) :
    TauCeti.IsActionStationary n (stmBatemanL (𝕜 := 𝕜) (d := d) γ k)
        (fun t ↦ (Q₁ t, Q₂ t)) a b ↔
      ∀ t ∈ uIoo a b,
        deriv (deriv Q₁) t + γ • deriv Q₁ t + k • Q₁ t = 0 ∧
          deriv (deriv Q₂) t - γ • deriv Q₂ t + k • Q₂ t = 0 := by
  let q : ℝ → Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜 := fun t ↦ (Q₁ t, Q₂ t)
  have hq : ∀ t ∈ [[a, b]], ContDiffAt ℝ n q t := fun t ht ↦ (h1 t ht).prodMk (h2 t ht)
  have hL : ∀ t ∈ [[a, b]],
      ContDiffAt ℝ 2 (Function.uncurry (stmBatemanL (𝕜 := 𝕜) (d := d) γ k)) (t, (q t, deriv q t)) :=
    fun t _ ↦ ((contDiff_stmBatemanL (𝕜 := 𝕜) (d := d) γ k).of_le (by simp)).contDiffAt
  rw [TauCeti.isActionStationary_iff_eulerLagrange hn hn' hq hL]
  refine forall₂_congr fun t ht ↦ ?_
  have htI : t ∈ [[a, b]] := uIoo_subset_uIcc_self ht
  have h12 : ContDiffAt ℝ 2 Q₁ t := (h1 t htI).of_le hn
  have h22 : ContDiffAt ℝ 2 Q₂ t := (h2 t htI).of_le hn
  have h11 : DifferentiableAt ℝ Q₁ t := h12.differentiableAt (by norm_num)
  have h21 : DifferentiableAt ℝ Q₂ t := h22.differentiableAt (by norm_num)
  have hd11 : DifferentiableAt ℝ (deriv Q₁) t :=
    (h12.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd21 : DifferentiableAt ℝ (deriv Q₂) t :=
    (h22.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfun : (fun s ↦ fderiv ℝ (fun u ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k s (q s, u))
      (deriv q s)) =
      fun s ↦ realTracePairCLM 𝕜 d ((deriv q s).2 - (γ / 2) • Q₂ s)
        ((deriv q s).1 + (γ / 2) • Q₁ s) := by
    funext s
    exact fderiv_stmBatemanL_vel γ k s (q s) (deriv q s)
  have hrhs : fderiv ℝ (fun w ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k t (w, deriv q t)) (q t) =
      realTracePairCLM 𝕜 d ((γ / 2) • deriv Q₂ t - k • Q₂ t)
        (-((γ / 2) • deriv Q₁ t) - k • Q₁ t) := by
    rw [fderiv_stmBatemanL_pos, deriv_prod_mat h11 h21]
  change HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ stmBatemanL γ k s (q s, u)) (deriv q s))
      (fderiv ℝ (fun w ↦ stmBatemanL γ k t (w, deriv q t)) (q t)) t ↔ _
  rw [hfun, hrhs]
  have hfst_eq : (fun s ↦ (deriv q s).1) =ᶠ[𝓝 t] deriv Q₁ := by
    filter_upwards [(h12.eventually (by norm_num)).and (h22.eventually (by norm_num))] with s hs
    exact congrArg Prod.fst (deriv_prod_mat (hs.1.differentiableAt (by norm_num))
      (hs.2.differentiableAt (by norm_num)))
  have hsnd_eq : (fun s ↦ (deriv q s).2) =ᶠ[𝓝 t] deriv Q₂ := by
    filter_upwards [(h12.eventually (by norm_num)).and (h22.eventually (by norm_num))] with s hs
    exact congrArg Prod.snd (deriv_prod_mat (hs.1.differentiableAt (by norm_num))
      (hs.2.differentiableAt (by norm_num)))
  have heq : (fun s ↦ realTracePairCLM 𝕜 d ((deriv q s).2 - (γ / 2) • Q₂ s)
      ((deriv q s).1 + (γ / 2) • Q₁ s)) =ᶠ[𝓝 t]
      fun s ↦ realTracePairCLM 𝕜 d (deriv Q₂ s - (γ / 2) • Q₂ s)
        (deriv Q₁ s + (γ / 2) • Q₁ s) := by
    filter_upwards [hfst_eq, hsnd_eq] with s hs1 hs2
    simp [hs1, hs2]
  rw [hasDerivAt_clm_eventuallyEq_iff heq]
  let smG := rsmulMatCLM 𝕜 d (γ / 2)
  have hd_pair := hasDerivAt_realTracePairCLM
    (hd21.hasDerivAt.sub (smG.hasFDerivAt.comp_hasDerivAt t h21.hasDerivAt))
    (hd11.hasDerivAt.add (smG.hasFDerivAt.comp_hasDerivAt t h11.hasDerivAt))
  constructor
  · intro h
    have hu := hasDerivAt_clm_unique hd_pair h
    change realTracePairCLM 𝕜 d (deriv (deriv Q₂) t - (γ / 2) • deriv Q₂ t)
        (deriv (deriv Q₁) t + (γ / 2) • deriv Q₁ t) =
      realTracePairCLM 𝕜 d ((γ / 2) • deriv Q₂ t - k • Q₂ t)
        (-((γ / 2) • deriv Q₁ t) - k • Q₁ t) at hu
    have hdiff : realTracePairCLM 𝕜 d
        ((deriv (deriv Q₂) t - (γ / 2) • deriv Q₂ t) - ((γ / 2) • deriv Q₂ t - k • Q₂ t))
        ((deriv (deriv Q₁) t + (γ / 2) • deriv Q₁ t) -
          (-((γ / 2) • deriv Q₁ t) - k • Q₁ t)) = 0 := by
      rw [realTracePairCLM_sub, sub_eq_zero]
      exact hu
    rw [realTracePairCLM_eq_zero_iff] at hdiff
    rcases hdiff with ⟨h2e, h1e⟩
    have hhalf : (γ / 2) • deriv Q₁ t + (γ / 2) • deriv Q₁ t = γ • deriv Q₁ t := by
      rw [← add_smul, add_halves]
    have hhalf2 : (γ / 2) • deriv Q₂ t + (γ / 2) • deriv Q₂ t = γ • deriv Q₂ t := by
      rw [← add_smul, add_halves]
    constructor
    · rw [← h1e, ← hhalf]
      abel
    · rw [← h2e, ← hhalf2]
      abel
  · rintro ⟨hQ1, hQ2⟩
    have hhalf1 : (γ / 2) • deriv Q₁ t + (γ / 2) • deriv Q₁ t = γ • deriv Q₁ t := by
      rw [← add_smul, add_halves]
    have hhalf2 : (γ / 2) • deriv Q₂ t + (γ / 2) • deriv Q₂ t = γ • deriv Q₂ t := by
      rw [← add_smul, add_halves]
    have hrhs_eq :
        realTracePairCLM 𝕜 d (deriv (deriv Q₂) t - smG (deriv Q₂ t))
          (deriv (deriv Q₁) t + smG (deriv Q₁ t)) =
        realTracePairCLM 𝕜 d ((γ / 2) • deriv Q₂ t - k • Q₂ t)
          (-((γ / 2) • deriv Q₁ t) - k • Q₁ t) := by
      have h2_eq : deriv (deriv Q₂) t - smG (deriv Q₂ t) = (γ / 2) • deriv Q₂ t - k • Q₂ t := by
        have h2s : deriv (deriv Q₂) t = γ • deriv Q₂ t - k • Q₂ t := by
          rw [← zero_add (γ • deriv Q₂ t - k • Q₂ t), ← hQ2]
          abel
        change deriv (deriv Q₂) t - (γ / 2) • deriv Q₂ t = (γ / 2) • deriv Q₂ t - k • Q₂ t
        rw [h2s, ← hhalf2]
        abel
      have h1_eq : deriv (deriv Q₁) t + smG (deriv Q₁ t) =
          -((γ / 2) • deriv Q₁ t) - k • Q₁ t := by
        have h1s : deriv (deriv Q₁) t = -(γ • deriv Q₁ t) - k • Q₁ t := by
          calc deriv (deriv Q₁) t
              = (deriv (deriv Q₁) t + γ • deriv Q₁ t + k • Q₁ t) -
                  (γ • deriv Q₁ t + k • Q₁ t) := by abel
            _ = -(γ • deriv Q₁ t) - k • Q₁ t := by rw [hQ1, zero_sub]; abel
        change deriv (deriv Q₁) t + (γ / 2) • deriv Q₁ t = -((γ / 2) • deriv Q₁ t) - k • Q₁ t
        rw [h1s, ← hhalf1]
        abel
      rw [h2_eq, h1_eq]
    rw [← hrhs_eq]
    exact hd_pair

/-- Free STM Bateman EOM (`γ = 0, k = 0`, `tracedynamics.tex:849`): `Q̈₁ = 0 ∧ Q̈₂ = 0`. -/
theorem stmBateman_free_isActionStationary_iff {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    {Q₁ Q₂ : ℝ → Matrix (Fin d) (Fin d) 𝕜} {a b : ℝ}
    (h1 : ∀ t ∈ [[a, b]], ContDiffAt ℝ n Q₁ t) (h2 : ∀ t ∈ [[a, b]], ContDiffAt ℝ n Q₂ t) :
    TauCeti.IsActionStationary n (stmBatemanL (𝕜 := 𝕜) (d := d) 0 0)
        (fun t ↦ (Q₁ t, Q₂ t)) a b ↔
      ∀ t ∈ uIoo a b, deriv (deriv Q₁) t = 0 ∧ deriv (deriv Q₂) t = 0 := by
  rw [stmBateman_isActionStationary_iff hn hn' h1 h2]
  simp

/-- Harmonic STM Bateman EOM (`γ = 0`, `tracedynamics.tex:877`): `Q̈₁ + k Q₁ = 0 ∧ Q̈₂ + k Q₂ = 0`.
-/
theorem stmBateman_harmonic_isActionStationary_iff {k : ℝ} {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hn' : n ≤ ∞) {Q₁ Q₂ : ℝ → Matrix (Fin d) (Fin d) 𝕜} {a b : ℝ}
    (h1 : ∀ t ∈ [[a, b]], ContDiffAt ℝ n Q₁ t) (h2 : ∀ t ∈ [[a, b]], ContDiffAt ℝ n Q₂ t) :
    TauCeti.IsActionStationary n (stmBatemanL (𝕜 := 𝕜) (d := d) 0 k)
        (fun t ↦ (Q₁ t, Q₂ t)) a b ↔
      ∀ t ∈ uIoo a b,
        deriv (deriv Q₁) t + k • Q₁ t = 0 ∧ deriv (deriv Q₂) t + k • Q₂ t = 0 := by
  rw [stmBateman_isActionStationary_iff hn hn' h1 h2]
  simp

/-- The Legendre energy (total trace-Hamiltonian) of `stmBatemanL γ k` equals
`Re Tr(V₁ V₂ + k Q₁ Q₂)` (`tracedynamics.tex:878`, independent of `γ`). -/
theorem stmBateman_energy_eq (γ k t : ℝ) (Q₁ Q₂ V₁ V₂ : Matrix (Fin d) (Fin d) 𝕜) :
    fderiv ℝ (fun u ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k t ((Q₁, Q₂), u)) (V₁, V₂) (V₁, V₂) -
        stmBatemanL (𝕜 := 𝕜) (d := d) γ k t ((Q₁, Q₂), (V₁, V₂)) =
      RCLike.re (V₁ * V₂ + k • (Q₁ * Q₂)).trace := by
  rw [fderiv_stmBatemanL_vel]
  simp only [realTracePairCLM_apply, stmBatemanL_apply, Matrix.sub_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, map_sub, map_add,
    RCLike.smul_re]
  rw [Matrix.trace_mul_comm V₂ V₁, Matrix.trace_mul_comm Q₂ V₁, Matrix.trace_mul_comm V₁ Q₂]
  ring

/-- **Conservation of the STM Bateman trace-Hamiltonian** (`tracedynamics.tex:878`): along any
`C²` matrix solution of the Bateman Euler–Lagrange equations, `Re Tr(Q̇₁ Q̇₂ + k Q₁ Q₂)` is
constant in time. -/
theorem stmBateman_energy_conserved {γ k : ℝ} {Q₁ Q₂ : ℝ → Matrix (Fin d) (Fin d) 𝕜}
    (h1 : ContDiff ℝ 2 Q₁) (h2 : ContDiff ℝ 2 Q₂)
    (h1_ode : ∀ t : ℝ, deriv (deriv Q₁) t + γ • deriv Q₁ t + k • Q₁ t = 0)
    (h2_ode : ∀ t : ℝ, deriv (deriv Q₂) t - γ • deriv Q₂ t + k • Q₂ t = 0)
    (s t : ℝ) :
    RCLike.re (deriv Q₁ s * deriv Q₂ s + k • (Q₁ s * Q₂ s)).trace =
      RCLike.re (deriv Q₁ t * deriv Q₂ t + k • (Q₁ t * Q₂ t)).trace := by
  let q : ℝ → Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜 := fun r ↦ (Q₁ r, Q₂ r)
  let v : ℝ → Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜 :=
    fun r ↦ (deriv Q₁ r, deriv Q₂ r)
  have h1d : ∀ r, DifferentiableAt ℝ Q₁ r := fun r ↦
    (h1.differentiable (by norm_num)).differentiableAt
  have h2d : ∀ r, DifferentiableAt ℝ Q₂ r := fun r ↦
    (h2.differentiable (by norm_num)).differentiableAt
  have hq : ∀ r, HasDerivAt q (v r) r := fun r ↦
    hasDerivAt_pairMat (h1d r).hasDerivAt (h2d r).hasDerivAt
  have hd1 : ∀ r, DifferentiableAt ℝ (deriv Q₁) r := fun r ↦
    (h1.contDiffAt.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd2 : ∀ r, DifferentiableAt ℝ (deriv Q₂) r := fun r ↦
    (h2.contDiffAt.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hv : ∀ r, DifferentiableAt ℝ v r := fun r ↦ (hd1 r).prodMk (hd2 r)
  have hL : ∀ r, DifferentiableAt ℝ (stmBatemanL (𝕜 := 𝕜) (d := d) γ k 0) (q r, v r) := fun r ↦
    ((contDiff_stmBatemanL (𝕜 := 𝕜) (d := d) γ k).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)).differentiable
      (by simp) |>.differentiableAt
  have hEL : ∀ r,
      HasDerivAt (fun r' ↦ fderiv ℝ (fun u ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k 0 (q r', u))
        (v r')) (fderiv ℝ (fun w ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k 0 (w, v r)) (q r)) r := by
    intro r
    have hfun : (fun r' ↦ fderiv ℝ (fun u ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k 0 (q r', u))
        (v r')) =
        fun r' ↦ realTracePairCLM 𝕜 d (deriv Q₂ r' - (γ / 2) • Q₂ r')
          (deriv Q₁ r' + (γ / 2) • Q₁ r') := by
      funext r'
      exact fderiv_stmBatemanL_vel γ k 0 (q r') (v r')
    change HasDerivAt
        (fun r' ↦ fderiv ℝ (fun u ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k 0 (q r', u)) (v r'))
        (fderiv ℝ (fun w ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k 0 (w, v r)) (q r)) r
    rw [hfun, fderiv_stmBatemanL_pos]
    let smG := rsmulMatCLM 𝕜 d (γ / 2)
    have hd_pair := hasDerivAt_realTracePairCLM
      ((hd2 r).hasDerivAt.sub (smG.hasFDerivAt.comp_hasDerivAt r (h2d r).hasDerivAt))
      ((hd1 r).hasDerivAt.add (smG.hasFDerivAt.comp_hasDerivAt r (h1d r).hasDerivAt))
    have hhalf1 : (γ / 2) • deriv Q₁ r + (γ / 2) • deriv Q₁ r = γ • deriv Q₁ r := by
      rw [← add_smul, add_halves]
    have hhalf2 : (γ / 2) • deriv Q₂ r + (γ / 2) • deriv Q₂ r = γ • deriv Q₂ r := by
      rw [← add_smul, add_halves]
    have h2_eq : deriv (deriv Q₂) r - smG (deriv Q₂ r) =
        (γ / 2) • deriv Q₂ r - k • Q₂ r := by
      have h2s : deriv (deriv Q₂) r = γ • deriv Q₂ r - k • Q₂ r := by
        rw [← zero_add (γ • deriv Q₂ r - k • Q₂ r), ← h2_ode r]
        abel
      change deriv (deriv Q₂) r - (γ / 2) • deriv Q₂ r = (γ / 2) • deriv Q₂ r - k • Q₂ r
      rw [h2s, ← hhalf2]
      abel
    have h1_eq : deriv (deriv Q₁) r + smG (deriv Q₁ r) =
        -((γ / 2) • deriv Q₁ r) - k • Q₁ r := by
      have h1s : deriv (deriv Q₁) r = -(γ • deriv Q₁ r) - k • Q₁ r := by
        calc deriv (deriv Q₁) r
            = (deriv (deriv Q₁) r + γ • deriv Q₁ r + k • Q₁ r) -
                (γ • deriv Q₁ r + k • Q₁ r) := by abel
          _ = -(γ • deriv Q₁ r) - k • Q₁ r := by rw [h1_ode r, zero_sub]; abel
      change deriv (deriv Q₁) r + (γ / 2) • deriv Q₁ r = -((γ / 2) • deriv Q₁ r) - k • Q₁ r
      rw [h1s, ← hhalf1]
      abel
    rw [← h2_eq, ← h1_eq]
    exact hd_pair
  have hcons := TauCeti.energy_eq_of_eulerLagrange hq hEL hL hv s t
  have heqE : ∀ r,
      RCLike.re (deriv Q₁ r * deriv Q₂ r + k • (Q₁ r * Q₂ r)).trace =
        fderiv ℝ (fun u ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k 0 ((Q₁ r, Q₂ r), u))
          (deriv Q₁ r, deriv Q₂ r) (deriv Q₁ r, deriv Q₂ r) -
          stmBatemanL (𝕜 := 𝕜) (d := d) γ k 0 ((Q₁ r, Q₂ r), (deriv Q₁ r, deriv Q₂ r)) :=
    fun r ↦ (stmBateman_energy_eq γ k 0 (Q₁ r) (Q₂ r) (deriv Q₁ r) (deriv Q₂ r)).symm
  change (fderiv ℝ (fun u ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k 0 ((Q₁ s, Q₂ s), u))
        (deriv Q₁ s, deriv Q₂ s)) (deriv Q₁ s, deriv Q₂ s) -
        stmBatemanL (𝕜 := 𝕜) (d := d) γ k 0 ((Q₁ s, Q₂ s), (deriv Q₁ s, deriv Q₂ s)) =
      (fderiv ℝ (fun u ↦ stmBatemanL (𝕜 := 𝕜) (d := d) γ k 0 ((Q₁ t, Q₂ t), u))
        (deriv Q₁ t, deriv Q₂ t)) (deriv Q₁ t, deriv Q₂ t) -
        stmBatemanL (𝕜 := 𝕜) (d := d) γ k 0 ((Q₁ t, Q₂ t), (deriv Q₁ t, deriv Q₂ t)) at hcons
  rw [heqE s, heqE t]
  exact hcons

/-- **Explicit non-commuting matrix witness for the STM Bateman oscillator** (`γ = 1, k = 0`):
for the non-commuting `2 × 2` real matrices `A = [[1, 1], [0, 1]]` and `B = [[0, 0], [1, 0]]`,
`(Q₁(t), Q₂(t)) = (e^{-t} A, e^t B)` is stationary for `stmBatemanL 1 0` on `[0, 1]`, solves
both matrix ODEs, and carries conserved nonzero energy `(Q̇₁(t) Q̇₂(t)).trace = -1`. -/
theorem stmBateman_matrix_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let Q₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Real.exp (-t) • A
    let Q₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Real.exp t • B
    A * B ≠ B * A ∧
      TauCeti.IsActionStationary ∞ (stmBatemanL 1 0) (fun t ↦ (Q₁ t, Q₂ t)) 0 1 ∧
      (∀ t : ℝ, deriv (deriv Q₁) t + (1 : ℝ) • deriv Q₁ t + (0 : ℝ) • Q₁ t = 0) ∧
      (∀ t : ℝ, deriv (deriv Q₂) t - (1 : ℝ) • deriv Q₂ t + (0 : ℝ) • Q₂ t = 0) ∧
      (∀ t : ℝ, (deriv Q₁ t * deriv Q₂ t + (0 : ℝ) • (Q₁ t * Q₂ t)).trace = -1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let Q₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Real.exp (-t) • A
  let Q₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Real.exp t • B
  have hnc : A * B ≠ B * A := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [A, B, Matrix.mul_apply] at h00
  have h1_smooth : ContDiff ℝ ∞ Q₁ := (Real.contDiff_exp.comp contDiff_neg).smul contDiff_const
  have h2_smooth : ContDiff ℝ ∞ Q₂ := Real.contDiff_exp.smul contDiff_const
  have hd1 : ∀ t : ℝ, deriv Q₁ t = (-Real.exp (-t)) • A := fun t ↦ by
    have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    rw [mul_neg, mul_one] at h
    exact (h.smul_const A).deriv
  have hd2 : ∀ t : ℝ, deriv Q₂ t = Real.exp t • B := fun t ↦
    ((Real.hasDerivAt_exp t).smul_const B).deriv
  have hdd1 : ∀ t : ℝ, deriv (deriv Q₁) t = Real.exp (-t) • A := fun t ↦ by
    rw [show deriv Q₁ = fun s ↦ (-Real.exp (-s)) • A from funext hd1]
    have h := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
    rw [mul_neg, mul_one, neg_neg] at h
    exact (h.smul_const A).deriv
  have hdd2 : ∀ t : ℝ, deriv (deriv Q₂) t = Real.exp t • B := fun t ↦ by
    rw [show deriv Q₂ = fun s ↦ Real.exp s • B from funext hd2]
    exact ((Real.hasDerivAt_exp t).smul_const B).deriv
  have htrAB : (A * B).trace = 1 := by
    simp [A, B, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hnc, (stmBateman_isActionStationary_iff (n := ∞) (by simp) le_rfl
    (fun t _ ↦ h1_smooth.contDiffAt) (fun t _ ↦ h2_smooth.contDiffAt)).mpr fun t _ ↦ ?_,
    fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · constructor
    · rw [hdd1 t, hd1 t, one_smul, zero_smul, add_zero, ← add_smul, add_neg_cancel, zero_smul]
    · rw [hdd2 t, hd2 t, one_smul, zero_smul, add_zero, sub_self]
  · rw [hdd1 t, hd1 t, one_smul, zero_smul, add_zero, ← add_smul, add_neg_cancel, zero_smul]
  · rw [hdd2 t, hd2 t, one_smul, zero_smul, add_zero, sub_self]
  · rw [hd1 t, hd2 t, zero_smul, add_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, htrAB, smul_eq_mul, smul_eq_mul, mul_one, neg_mul, ← Real.exp_add]
    simp

end MatrixBatemanOscillator

section MatrixBatemanNormalModes

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- Symmetric matrix normal mode `Q₊ = (Q₁ + Q₂) / √2` (`tracedynamics.tex:852`). -/
noncomputable def stmBatemanNormalPlus (Q₁ Q₂ : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix (Fin d) (Fin d) 𝕜 :=
  (Real.sqrt 2)⁻¹ • (Q₁ + Q₂)

/-- Antisymmetric (ghost) matrix normal mode `Q₋ = (Q₁ - Q₂) / √2` (`tracedynamics.tex:852`). -/
noncomputable def stmBatemanNormalMinus (Q₁ Q₂ : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix (Fin d) (Fin d) 𝕜 :=
  (Real.sqrt 2)⁻¹ • (Q₁ - Q₂)

/-- Definitional formula for `stmBatemanNormalPlus`. -/
theorem stmBatemanNormalPlus_def (Q₁ Q₂ : Matrix (Fin d) (Fin d) 𝕜) :
    stmBatemanNormalPlus Q₁ Q₂ = (Real.sqrt 2)⁻¹ • (Q₁ + Q₂) := by rfl

/-- Definitional formula for `stmBatemanNormalMinus`. -/
theorem stmBatemanNormalMinus_def (Q₁ Q₂ : Matrix (Fin d) (Fin d) 𝕜) :
    stmBatemanNormalMinus Q₁ Q₂ = (Real.sqrt 2)⁻¹ • (Q₁ - Q₂) := by rfl

private theorem trace_normal_diff (A B : Matrix (Fin d) (Fin d) 𝕜) :
    RCLike.re (stmBatemanNormalPlus A B * stmBatemanNormalPlus A B -
        stmBatemanNormalMinus A B * stmBatemanNormalMinus A B).trace =
      2 * RCLike.re (A * B).trace := by
  have hs : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  simp only [stmBatemanNormalPlus_def, stmBatemanNormalMinus_def, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, map_sub, map_add, RCLike.smul_re]
  rw [Matrix.trace_mul_comm B A]
  ring_nf
  rw [hs]
  ring

/-- **Matrix normal-mode diagonalization** (`tracedynamics.tex:852, 877`): for `γ = 0`,
`stmBatemanL 0 k` separates into `(1/2) Re Tr(V₊² - V₋²) - (k/2) Re Tr(Q₊² - Q₋²)` even when
`Q₁, Q₂, V₁, V₂` do not commute. -/
theorem stmBatemanL_normalModes (k t : ℝ) (Q₁ Q₂ V₁ V₂ : Matrix (Fin d) (Fin d) 𝕜) :
    stmBatemanL 0 k t ((Q₁, Q₂), (V₁, V₂)) =
      (1 / 2) * RCLike.re (stmBatemanNormalPlus V₁ V₂ * stmBatemanNormalPlus V₁ V₂ -
          stmBatemanNormalMinus V₁ V₂ * stmBatemanNormalMinus V₁ V₂).trace -
        (k / 2) * RCLike.re (stmBatemanNormalPlus Q₁ Q₂ * stmBatemanNormalPlus Q₁ Q₂ -
          stmBatemanNormalMinus Q₁ Q₂ * stmBatemanNormalMinus Q₁ Q₂).trace := by
  rw [stmBatemanL_apply, trace_normal_diff V₁ V₂, trace_normal_diff Q₁ Q₂]
  simp only [zero_div, zero_smul, add_zero, Matrix.trace_sub, Matrix.trace_smul, map_sub,
    RCLike.smul_re]
  ring

/-- When `γ = 0`, every stationary trajectory `(Q₁, Q₂)` gives decoupled harmonic normal-mode
equations `Q̈₊ + k Q₊ = 0` and `Q̈₋ + k Q₋ = 0` (`tracedynamics.tex:877`). -/
theorem stmBateman_normalModes_eom {k : ℝ} {Q₁ Q₂ : ℝ → Matrix (Fin d) (Fin d) 𝕜} {a b : ℝ}
    (h1 : ∀ t ∈ [[a, b]], ContDiffAt ℝ 2 Q₁ t) (h2 : ∀ t ∈ [[a, b]], ContDiffAt ℝ 2 Q₂ t)
    (hstat : TauCeti.IsActionStationary 2 (stmBatemanL (𝕜 := 𝕜) (d := d) 0 k)
      (fun t ↦ (Q₁ t, Q₂ t)) a b)
    {t : ℝ} (ht : t ∈ uIoo a b) :
    deriv (deriv (fun s ↦ stmBatemanNormalPlus (Q₁ s) (Q₂ s))) t +
        k • stmBatemanNormalPlus (Q₁ t) (Q₂ t) = 0 ∧
      deriv (deriv (fun s ↦ stmBatemanNormalMinus (Q₁ s) (Q₂ s))) t +
        k • stmBatemanNormalMinus (Q₁ t) (Q₂ t) = 0 := by
  have heom := (stmBateman_harmonic_isActionStationary_iff le_rfl (by simp) h1 h2).mp hstat t ht
  have hsub : ∀ s ∈ uIoo a b, ContDiffAt ℝ 2 Q₁ s ∧ ContDiffAt ℝ 2 Q₂ s := fun s hs ↦
    ⟨h1 s (uIoo_subset_uIcc_self hs), h2 s (uIoo_subset_uIcc_self hs)⟩
  have h1d : ∀ s ∈ uIoo a b, DifferentiableAt ℝ Q₁ s := fun s hs ↦
    (hsub s hs).1.differentiableAt (by norm_num)
  have h2d : ∀ s ∈ uIoo a b, DifferentiableAt ℝ Q₂ s := fun s hs ↦
    (hsub s hs).2.differentiableAt (by norm_num)
  have hd1 : DifferentiableAt ℝ (deriv Q₁) t :=
    ((hsub t ht).1.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd2 : DifferentiableAt ℝ (deriv Q₂) t :=
    ((hsub t ht).2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hnhds : uIoo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hd_plus : deriv (fun s ↦ stmBatemanNormalPlus (Q₁ s) (Q₂ s)) =ᶠ[𝓝 t]
      fun s ↦ stmBatemanNormalPlus (deriv Q₁ s) (deriv Q₂ s) := by
    filter_upwards [hnhds] with s hs
    exact (((h1d s hs).hasDerivAt.add (h2d s hs).hasDerivAt).const_smul (Real.sqrt 2)⁻¹).deriv
  have hd_minus : deriv (fun s ↦ stmBatemanNormalMinus (Q₁ s) (Q₂ s)) =ᶠ[𝓝 t]
      fun s ↦ stmBatemanNormalMinus (deriv Q₁ s) (deriv Q₂ s) := by
    filter_upwards [hnhds] with s hs
    exact (((h1d s hs).hasDerivAt.sub (h2d s hs).hasDerivAt).const_smul (Real.sqrt 2)⁻¹).deriv
  have hdd_plus : deriv (deriv (fun s ↦ stmBatemanNormalPlus (Q₁ s) (Q₂ s))) t =
      stmBatemanNormalPlus (deriv (deriv Q₁) t) (deriv (deriv Q₂) t) :=
    hd_plus.deriv_eq.trans ((hd1.hasDerivAt.add hd2.hasDerivAt).const_smul (Real.sqrt 2)⁻¹).deriv
  have hdd_minus : deriv (deriv (fun s ↦ stmBatemanNormalMinus (Q₁ s) (Q₂ s))) t =
      stmBatemanNormalMinus (deriv (deriv Q₁) t) (deriv (deriv Q₂) t) :=
    hd_minus.deriv_eq.trans ((hd1.hasDerivAt.sub hd2.hasDerivAt).const_smul (Real.sqrt 2)⁻¹).deriv
  rw [hdd_plus, hdd_minus]
  simp only [stmBatemanNormalPlus_def, stmBatemanNormalMinus_def, ← smul_add,
    smul_comm k (Real.sqrt 2)⁻¹]
  constructor
  · have hsum : deriv (deriv Q₁) t + deriv (deriv Q₂) t + k • (Q₁ t + Q₂ t) = 0 := by
      calc deriv (deriv Q₁) t + deriv (deriv Q₂) t + k • (Q₁ t + Q₂ t)
          = (deriv (deriv Q₁) t + k • Q₁ t) + (deriv (deriv Q₂) t + k • Q₂ t) := by
              rw [smul_add]; abel
        _ = 0 + 0 := by rw [heom.1, heom.2]
        _ = 0 := add_zero 0
    rw [hsum, smul_zero]
  · have hdiff : deriv (deriv Q₁) t - deriv (deriv Q₂) t + k • (Q₁ t - Q₂ t) = 0 := by
      calc deriv (deriv Q₁) t - deriv (deriv Q₂) t + k • (Q₁ t - Q₂ t)
          = (deriv (deriv Q₁) t + k • Q₁ t) - (deriv (deriv Q₂) t + k • Q₂ t) := by
              rw [smul_sub]; abel
        _ = 0 - 0 := by rw [heom.1, heom.2]
        _ = 0 := sub_zero 0
    rw [hdiff, smul_zero]

/-- **Indefiniteness of the matrix Bateman kinetic form** (`tracedynamics.tex:852, 877`): for
`0 < d`, `(1/2) Re Tr(V₊² - V₋²)` is strictly positive (`d / 2`) along `V₊ = I, V₋ = 0` and
strictly negative (`-d / 2`) along `V₊ = 0, V₋ = I`. -/
theorem stmBateman_kinetic_indefinite (hd : 0 < d) :
    let K : Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜 → ℝ :=
      fun V ↦ (1 / 2) * RCLike.re (V.1 * V.1 - V.2 * V.2).trace
    0 < K (1, 0) ∧ K (0, 1) < 0 := by
  have hpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  simp only [mul_one, mul_zero, sub_zero, zero_sub, Matrix.trace_one, Matrix.trace_neg,
    Fintype.card_fin, map_neg, RCLike.natCast_re]
  constructor <;> linarith

end MatrixBatemanNormalModes

section SelfQuadAndRegulatorErrata

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- **Self-quadratic matrix Lagrangian** (`tracedynamics.tex:881-882`):
`L_sq(s, k) = Re Tr(V₁ V₂ + (s k / 2)(Q₁² + Q₂²))`, where `s = 1` is the literal added potential
`+(k/2) Tr(Q₁² + Q₂²)` written in `tracedynamics.tex:882` and `s = -1` is the subtracted potential.
-/
noncomputable def stmSelfQuadL (s k : ℝ) (_ : ℝ)
    (p : (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜)) : ℝ :=
  RCLike.re (p.2.1 * p.2.2 + ((s * k) / 2) • (p.1.1 * p.1.1 + p.1.2 * p.1.2)).trace

/-- Definitional formula for `stmSelfQuadL`. -/
theorem stmSelfQuadL_def (s k t : ℝ)
    (p : (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜)) :
    stmSelfQuadL (𝕜 := 𝕜) (d := d) s k t p =
      RCLike.re (p.2.1 * p.2.2 + ((s * k) / 2) • (p.1.1 * p.1.1 + p.1.2 * p.1.2)).trace := by
  rfl

/-- Coordinate evaluation formula for `stmSelfQuadL`. -/
@[simp, grind =]
theorem stmSelfQuadL_apply (s k t : ℝ) (Q₁ Q₂ V₁ V₂ : Matrix (Fin d) (Fin d) 𝕜) :
    stmSelfQuadL s k t ((Q₁, Q₂), (V₁, V₂)) =
      RCLike.re (V₁ * V₂ + ((s * k) / 2) • (Q₁ * Q₁ + Q₂ * Q₂)).trace := by rfl

/-- `Function.uncurry (stmSelfQuadL s k)` is smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_stmSelfQuadL (s k : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (stmSelfQuadL (𝕜 := 𝕜) (d := d) s k)) := by
  have hfn : Function.uncurry (stmSelfQuadL (𝕜 := 𝕜) (d := d) s k) =
      fun z ↦ realTraceCLM 𝕜 d (z.2.2.1 * z.2.2.2 +
        ((s * k) / 2) • (z.2.1.1 * z.2.1.1 + z.2.1.2 * z.2.1.2)) := by
    ext z
    simp [Function.uncurry, stmSelfQuadL_def]
  rw [hfn]
  have h1 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ↦ z.2.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ↦ z.2.1.2) :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ↦ z.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h4 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ×
      (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ↦ z.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact (realTraceCLM 𝕜 d).contDiff.comp
    ((h3.mul h4).add ((contDiff_const (c := (s * k) / 2)).smul ((h1.mul h1).add (h2.mul h2))))

private theorem hasFDerivAt_stmSelfQuadL_vel (s k t : ℝ)
    (q v : Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) :
    HasFDerivAt (fun u ↦ stmSelfQuadL (𝕜 := 𝕜) (d := d) s k t (q, u))
      (realTracePairCLM 𝕜 d v.2 v.1) v := by
  have hfn : (fun u ↦ stmSelfQuadL (𝕜 := 𝕜) (d := d) s k t (q, u)) =
      fun u ↦ realTraceCLM 𝕜 d (u.1 * u.2 + ((s * k) / 2) • (q.1 * q.1 + q.2 * q.2)) := by
    ext u
    simp [stmSelfQuadL_def]
  rw [hfn]
  let E := Matrix (Fin d) (Fin d) 𝕜
  have h1 : HasFDerivAt (fun u : E × E ↦ u.1) (ContinuousLinearMap.fst ℝ E E) v :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun u : E × E ↦ u.2) (ContinuousLinearMap.snd ℝ E E) v :=
    hasFDerivAt_snd
  have hf := (h1.mul' h2).add
    (hasFDerivAt_const (𝕜 := ℝ) (((s * k) / 2) • (q.1 * q.1 + q.2 * q.2)) v)
  refine ((realTraceCLM 𝕜 d).hasFDerivAt.comp v hf).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro ⟨δ₁, δ₂⟩
  change realTraceCLM 𝕜 d (v.1 * δ₂ + δ₁ * v.2 + 0) =
    realTracePairCLM 𝕜 d v.2 v.1 (δ₁, δ₂)
  rw [realTraceCLM_apply, realTracePairCLM_apply]
  rw [add_zero, Matrix.trace_add, map_add, Matrix.trace_mul_comm δ₁ v.2, add_comm]

private theorem fderiv_stmSelfQuadL_vel (s k t : ℝ)
    (q v : Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) :
    fderiv ℝ (fun u ↦ stmSelfQuadL (𝕜 := 𝕜) (d := d) s k t (q, u)) v =
      realTracePairCLM 𝕜 d v.2 v.1 :=
  (hasFDerivAt_stmSelfQuadL_vel s k t q v).fderiv

private theorem hasFDerivAt_stmSelfQuadL_pos (s k t : ℝ)
    (q v : Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) :
    HasFDerivAt (fun y ↦ stmSelfQuadL (𝕜 := 𝕜) (d := d) s k t (y, v))
      (realTracePairCLM 𝕜 d ((s * k) • q.1) ((s * k) • q.2)) q := by
  have hfn : (fun y ↦ stmSelfQuadL (𝕜 := 𝕜) (d := d) s k t (y, v)) =
      fun y ↦ realTraceCLM 𝕜 d (v.1 * v.2 + ((s * k) / 2) • (y.1 * y.1 + y.2 * y.2)) := by
    ext y
    simp [stmSelfQuadL_def]
  rw [hfn]
  let E := Matrix (Fin d) (Fin d) 𝕜
  have h1 : HasFDerivAt (fun y : E × E ↦ y.1) (ContinuousLinearMap.fst ℝ E E) q :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : E × E ↦ y.2) (ContinuousLinearMap.snd ℝ E E) q :=
    hasFDerivAt_snd
  have hf := (hasFDerivAt_const (𝕜 := ℝ) (v.1 * v.2) q).add
    (((h1.mul' h1).add (h2.mul' h2)).const_smul ((s * k) / 2))
  refine ((realTraceCLM 𝕜 d).hasFDerivAt.comp q hf).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro ⟨η₁, η₂⟩
  change realTraceCLM 𝕜 d
      (0 + ((s * k) / 2) • (q.1 * η₁ + η₁ * q.1 + (q.2 * η₂ + η₂ * q.2))) =
    realTracePairCLM 𝕜 d ((s * k) • q.1) ((s * k) • q.2) (η₁, η₂)
  rw [realTraceCLM_apply, realTracePairCLM_apply]
  rw [zero_add, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    RCLike.smul_re, map_add, map_add, map_add, Matrix.trace_mul_comm η₁ q.1,
    Matrix.trace_mul_comm η₂ q.2, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_smul, RCLike.smul_re, RCLike.smul_re]
  ring

private theorem fderiv_stmSelfQuadL_pos (s k t : ℝ)
    (q v : Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) :
    fderiv ℝ (fun y ↦ stmSelfQuadL (𝕜 := 𝕜) (d := d) s k t (y, v)) q =
      realTracePairCLM 𝕜 d ((s * k) • q.1) ((s * k) • q.2) :=
  (hasFDerivAt_stmSelfQuadL_pos s k t q v).fderiv

/-- **Case-1 EOM correction for `stmSelfQuadL` (`tracedynamics.tex:881-882`)**: because `L₀`
couples `Q̇₁` with `Q̇₂`, adding `(s k / 2) Re Tr(Q₁² + Q₂²)` produces the cross-coupled system
`Q̈₁ - (s k) • Q₂ = 0 ∧ Q̈₂ - (s k) • Q₁ = 0` rather than `Q̈ᵢ + k Qᵢ = 0`. -/
theorem stmSelfQuad_isActionStationary_iff {s k : ℝ} {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hn' : n ≤ ∞) {Q₁ Q₂ : ℝ → Matrix (Fin d) (Fin d) 𝕜} {a b : ℝ}
    (h1 : ∀ t ∈ [[a, b]], ContDiffAt ℝ n Q₁ t) (h2 : ∀ t ∈ [[a, b]], ContDiffAt ℝ n Q₂ t) :
    TauCeti.IsActionStationary n (stmSelfQuadL (𝕜 := 𝕜) (d := d) s k)
        (fun t ↦ (Q₁ t, Q₂ t)) a b ↔
      ∀ t ∈ uIoo a b,
        deriv (deriv Q₁) t - (s * k) • Q₂ t = 0 ∧
          deriv (deriv Q₂) t - (s * k) • Q₁ t = 0 := by
  let q : ℝ → Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜 := fun t ↦ (Q₁ t, Q₂ t)
  have hq : ∀ t ∈ [[a, b]], ContDiffAt ℝ n q t := fun t ht ↦ (h1 t ht).prodMk (h2 t ht)
  have hL : ∀ t ∈ [[a, b]],
      ContDiffAt ℝ 2 (Function.uncurry (stmSelfQuadL (𝕜 := 𝕜) (d := d) s k))
        (t, (q t, deriv q t)) :=
    fun t _ ↦ ((contDiff_stmSelfQuadL (𝕜 := 𝕜) (d := d) s k).of_le (by simp)).contDiffAt
  rw [TauCeti.isActionStationary_iff_eulerLagrange hn hn' hq hL]
  refine forall₂_congr fun t ht ↦ ?_
  have htI : t ∈ [[a, b]] := uIoo_subset_uIcc_self ht
  have h12 : ContDiffAt ℝ 2 Q₁ t := (h1 t htI).of_le hn
  have h22 : ContDiffAt ℝ 2 Q₂ t := (h2 t htI).of_le hn
  have h11 : DifferentiableAt ℝ Q₁ t := h12.differentiableAt (by norm_num)
  have h21 : DifferentiableAt ℝ Q₂ t := h22.differentiableAt (by norm_num)
  have hd11 : DifferentiableAt ℝ (deriv Q₁) t :=
    (h12.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd21 : DifferentiableAt ℝ (deriv Q₂) t :=
    (h22.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfun : (fun r ↦ fderiv ℝ (fun u ↦ stmSelfQuadL (𝕜 := 𝕜) (d := d) s k r (q r, u))
      (deriv q r)) = fun r ↦ realTracePairCLM 𝕜 d (deriv q r).2 (deriv q r).1 := by
    funext r
    exact fderiv_stmSelfQuadL_vel s k r (q r) (deriv q r)
  have hrhs : fderiv ℝ (fun w ↦ stmSelfQuadL (𝕜 := 𝕜) (d := d) s k t (w, deriv q t)) (q t) =
      realTracePairCLM 𝕜 d ((s * k) • Q₁ t) ((s * k) • Q₂ t) :=
    fderiv_stmSelfQuadL_pos s k t (q t) (deriv q t)
  change HasDerivAt (fun r ↦ fderiv ℝ (fun u ↦ stmSelfQuadL s k r (q r, u)) (deriv q r))
      (fderiv ℝ (fun w ↦ stmSelfQuadL s k t (w, deriv q t)) (q t)) t ↔ _
  rw [hfun, hrhs]
  have hfst_eq : (fun r ↦ (deriv q r).1) =ᶠ[𝓝 t] deriv Q₁ := by
    filter_upwards [(h12.eventually (by norm_num)).and (h22.eventually (by norm_num))] with r hr
    exact congrArg Prod.fst (deriv_prod_mat (hr.1.differentiableAt (by norm_num))
      (hr.2.differentiableAt (by norm_num)))
  have hsnd_eq : (fun r ↦ (deriv q r).2) =ᶠ[𝓝 t] deriv Q₂ := by
    filter_upwards [(h12.eventually (by norm_num)).and (h22.eventually (by norm_num))] with r hr
    exact congrArg Prod.snd (deriv_prod_mat (hr.1.differentiableAt (by norm_num))
      (hr.2.differentiableAt (by norm_num)))
  have heq : (fun r ↦ realTracePairCLM 𝕜 d (deriv q r).2 (deriv q r).1) =ᶠ[𝓝 t]
      fun r ↦ realTracePairCLM 𝕜 d (deriv Q₂ r) (deriv Q₁ r) := by
    filter_upwards [hfst_eq, hsnd_eq] with r hr1 hr2
    simp [hr1, hr2]
  rw [hasDerivAt_clm_eventuallyEq_iff heq]
  have hd_pair := hasDerivAt_realTracePairCLM hd21.hasDerivAt hd11.hasDerivAt
  constructor
  · intro h
    have hu := hasDerivAt_clm_unique hd_pair h
    have hdiff : realTracePairCLM 𝕜 d (deriv (deriv Q₂) t - (s * k) • Q₁ t)
        (deriv (deriv Q₁) t - (s * k) • Q₂ t) = 0 := by
      rw [realTracePairCLM_sub, sub_eq_zero]
      exact hu
    rw [realTracePairCLM_eq_zero_iff] at hdiff
    exact ⟨hdiff.2, hdiff.1⟩
  · rintro ⟨hQ1, hQ2⟩
    have h1_eq : deriv (deriv Q₁) t = (s * k) • Q₂ t := sub_eq_zero.mp hQ1
    have h2_eq : deriv (deriv Q₂) t = (s * k) • Q₁ t := sub_eq_zero.mp hQ2
    rw [← h2_eq, ← h1_eq]
    exact hd_pair

/-- Along any stationary trajectory of `stmSelfQuadL s k`, the normal modes satisfy
`Q̈₊ - (s k) • Q₊ = 0` and `Q̈₋ + (s k) • Q₋ = 0` (always opposite signs, never both `+k Q`). -/
theorem stmSelfQuad_normalModes_eom {s k : ℝ} {Q₁ Q₂ : ℝ → Matrix (Fin d) (Fin d) 𝕜} {a b : ℝ}
    (h1 : ∀ t ∈ [[a, b]], ContDiffAt ℝ 2 Q₁ t) (h2 : ∀ t ∈ [[a, b]], ContDiffAt ℝ 2 Q₂ t)
    (hstat : TauCeti.IsActionStationary 2 (stmSelfQuadL (𝕜 := 𝕜) (d := d) s k)
      (fun t ↦ (Q₁ t, Q₂ t)) a b)
    {t : ℝ} (ht : t ∈ uIoo a b) :
    deriv (deriv (fun r ↦ stmBatemanNormalPlus (Q₁ r) (Q₂ r))) t -
        (s * k) • stmBatemanNormalPlus (Q₁ t) (Q₂ t) = 0 ∧
      deriv (deriv (fun r ↦ stmBatemanNormalMinus (Q₁ r) (Q₂ r))) t +
        (s * k) • stmBatemanNormalMinus (Q₁ t) (Q₂ t) = 0 := by
  have heom := (stmSelfQuad_isActionStationary_iff le_rfl (by simp) h1 h2).mp hstat t ht
  have hsub : ∀ r ∈ uIoo a b, ContDiffAt ℝ 2 Q₁ r ∧ ContDiffAt ℝ 2 Q₂ r := fun r hr ↦
    ⟨h1 r (uIoo_subset_uIcc_self hr), h2 r (uIoo_subset_uIcc_self hr)⟩
  have h1d : ∀ r ∈ uIoo a b, DifferentiableAt ℝ Q₁ r := fun r hr ↦
    (hsub r hr).1.differentiableAt (by norm_num)
  have h2d : ∀ r ∈ uIoo a b, DifferentiableAt ℝ Q₂ r := fun r hr ↦
    (hsub r hr).2.differentiableAt (by norm_num)
  have hd1 : DifferentiableAt ℝ (deriv Q₁) t :=
    ((hsub t ht).1.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd2 : DifferentiableAt ℝ (deriv Q₂) t :=
    ((hsub t ht).2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hnhds : uIoo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hd_plus : deriv (fun r ↦ stmBatemanNormalPlus (Q₁ r) (Q₂ r)) =ᶠ[𝓝 t]
      fun r ↦ stmBatemanNormalPlus (deriv Q₁ r) (deriv Q₂ r) := by
    filter_upwards [hnhds] with r hr
    exact (((h1d r hr).hasDerivAt.add (h2d r hr).hasDerivAt).const_smul (Real.sqrt 2)⁻¹).deriv
  have hd_minus : deriv (fun r ↦ stmBatemanNormalMinus (Q₁ r) (Q₂ r)) =ᶠ[𝓝 t]
      fun r ↦ stmBatemanNormalMinus (deriv Q₁ r) (deriv Q₂ r) := by
    filter_upwards [hnhds] with r hr
    exact (((h1d r hr).hasDerivAt.sub (h2d r hr).hasDerivAt).const_smul (Real.sqrt 2)⁻¹).deriv
  have hdd_plus : deriv (deriv (fun r ↦ stmBatemanNormalPlus (Q₁ r) (Q₂ r))) t =
      stmBatemanNormalPlus (deriv (deriv Q₁) t) (deriv (deriv Q₂) t) :=
    hd_plus.deriv_eq.trans ((hd1.hasDerivAt.add hd2.hasDerivAt).const_smul (Real.sqrt 2)⁻¹).deriv
  have hdd_minus : deriv (deriv (fun r ↦ stmBatemanNormalMinus (Q₁ r) (Q₂ r))) t =
      stmBatemanNormalMinus (deriv (deriv Q₁) t) (deriv (deriv Q₂) t) :=
    hd_minus.deriv_eq.trans ((hd1.hasDerivAt.sub hd2.hasDerivAt).const_smul (Real.sqrt 2)⁻¹).deriv
  rw [hdd_plus, hdd_minus]
  simp only [stmBatemanNormalPlus_def, stmBatemanNormalMinus_def, ← smul_add, ← smul_sub,
    smul_comm (s * k) (Real.sqrt 2)⁻¹]
  have h1e : deriv (deriv Q₁) t = (s * k) • Q₂ t := sub_eq_zero.mp heom.1
  have h2e : deriv (deriv Q₂) t = (s * k) • Q₁ t := sub_eq_zero.mp heom.2
  constructor
  · have hsum : deriv (deriv Q₁) t + deriv (deriv Q₂) t - (s * k) • (Q₁ t + Q₂ t) = 0 := by
      rw [h1e, h2e, smul_add]
      abel
    rw [hsum, smul_zero]
  · have hdiff : deriv (deriv Q₁) t - deriv (deriv Q₂) t + (s * k) • (Q₁ t - Q₂ t) = 0 := by
      rw [h1e, h2e, smul_sub]
      abel
    rw [hdiff, smul_zero]

private theorem scalar_exp_second_deriv {k : ℝ} (hk : 0 < k) (c : ℝ) :
    let Q : ℝ → Matrix (Fin d) (Fin d) 𝕜 :=
      fun t ↦ (c * Real.exp (Real.sqrt k * t)) • (1 : Matrix (Fin d) (Fin d) 𝕜)
    ContDiff ℝ ∞ Q ∧
      ∀ t : ℝ, deriv (deriv Q) t = (c * k * Real.exp (Real.sqrt k * t)) •
        (1 : Matrix (Fin d) (Fin d) 𝕜) := by
  let Q : ℝ → Matrix (Fin d) (Fin d) 𝕜 :=
    fun t ↦ (c * Real.exp (Real.sqrt k * t)) • (1 : Matrix (Fin d) (Fin d) 𝕜)
  have hsm : ContDiff ℝ ∞ Q :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).smul
      contDiff_const
  have hd : ∀ t : ℝ, deriv Q t =
      (c * Real.sqrt k * Real.exp (Real.sqrt k * t)) • (1 : Matrix (Fin d) (Fin d) 𝕜) := by
    intro t
    have he := ((Real.hasDerivAt_exp (Real.sqrt k * t)).comp t
      ((hasDerivAt_id t).const_mul (Real.sqrt k))).const_mul c
    refine ((he.smul_const (1 : Matrix (Fin d) (Fin d) 𝕜)).congr_deriv ?_).deriv
    rw [mul_one]
    ring_nf
  have hdd : ∀ t : ℝ, deriv (deriv Q) t =
      (c * k * Real.exp (Real.sqrt k * t)) • (1 : Matrix (Fin d) (Fin d) 𝕜) := by
    intro t
    rw [show deriv Q = fun s ↦ (c * Real.sqrt k * Real.exp (Real.sqrt k * s)) •
      (1 : Matrix (Fin d) (Fin d) 𝕜) from funext hd]
    have he := ((Real.hasDerivAt_exp (Real.sqrt k * t)).comp t
      ((hasDerivAt_id t).const_mul (Real.sqrt k))).const_mul (c * Real.sqrt k)
    refine ((he.smul_const (1 : Matrix (Fin d) (Fin d) 𝕜)).congr_deriv ?_).deriv
    rw [mul_one, show c * Real.sqrt k * (Real.exp (Real.sqrt k * t) * Real.sqrt k) =
      c * (Real.sqrt k * Real.sqrt k) * Real.exp (Real.sqrt k * t) by ring,
      Real.mul_self_sqrt hk.le]
  exact ⟨hsm, hdd⟩

/-- **Counterexample refuting `Q̈ᵢ + k Qᵢ = 0` for the literal added self-quadratic term**
(`s = 1`, `tracedynamics.tex:882`): for any `0 < d` and `0 < k`,
`Q₁(t) = Q₂(t) = exp(√k t) • I` is action-stationary for `stmSelfQuadL 1 k` on `[0, 1]`,
yet `Q̈₁(t) + k • Q₁(t) ≠ 0` for every `t`. -/
theorem stmSelfQuad_counterexample_add (hd : 0 < d) {k : ℝ} (hk : 0 < k) :
    let Q₁ : ℝ → Matrix (Fin d) (Fin d) 𝕜 :=
      fun t ↦ Real.exp (Real.sqrt k * t) • (1 : Matrix (Fin d) (Fin d) 𝕜)
    let Q₂ : ℝ → Matrix (Fin d) (Fin d) 𝕜 := Q₁
    TauCeti.IsActionStationary ∞ (stmSelfQuadL (𝕜 := 𝕜) (d := d) 1 k)
        (fun t ↦ (Q₁ t, Q₂ t)) 0 1 ∧
      ∀ t : ℝ, deriv (deriv Q₁) t + k • Q₁ t ≠ 0 := by
  let Q₁ : ℝ → Matrix (Fin d) (Fin d) 𝕜 :=
    fun t ↦ Real.exp (Real.sqrt k * t) • (1 : Matrix (Fin d) (Fin d) 𝕜)
  have ⟨hsm, hdd⟩ := scalar_exp_second_deriv (𝕜 := 𝕜) (d := d) hk 1
  simp only [one_mul] at hsm hdd
  refine ⟨(stmSelfQuad_isActionStationary_iff (n := ∞) (by simp) le_rfl
    (fun t _ ↦ hsm.contDiffAt) (fun t _ ↦ hsm.contDiffAt)).mpr fun t _ ↦ ?_, fun t hzero ↦ ?_⟩
  · rw [hdd t, one_mul, smul_smul]
    exact ⟨sub_self _, sub_self _⟩
  · have hsum : deriv (deriv Q₁) t + k • Q₁ t =
        (2 * k * Real.exp (Real.sqrt k * t)) • (1 : Matrix (Fin d) (Fin d) 𝕜) := by
      rw [hdd t, smul_smul, ← add_smul]
      congr 1
      ring
    rw [hsum] at hzero
    have h0 := congrArg (fun M : Matrix (Fin d) (Fin d) 𝕜 ↦ M ⟨0, hd⟩ ⟨0, hd⟩) hzero
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply,
      RCLike.real_smul_eq_coe_mul, mul_one, RCLike.ofReal_eq_zero] at h0
    have hpos : 0 < 2 * k * Real.exp (Real.sqrt k * t) :=
      mul_pos (mul_pos (by norm_num) hk) (Real.exp_pos _)
    linarith

/-- **Counterexample refuting `Q̈ᵢ + k Qᵢ = 0` for the subtracted self-quadratic potential**
(`s = -1`): for any `0 < d` and `0 < k`, `Q₁(t) = exp(√k t) • I` and `Q₂(t) = -Q₁(t)` are
action-stationary for `stmSelfQuadL (-1) k` on `[0, 1]`, yet `Q̈₁(t) + k • Q₁(t) ≠ 0` for all `t`.
-/
theorem stmSelfQuad_counterexample_sub (hd : 0 < d) {k : ℝ} (hk : 0 < k) :
    let Q₁ : ℝ → Matrix (Fin d) (Fin d) 𝕜 :=
      fun t ↦ Real.exp (Real.sqrt k * t) • (1 : Matrix (Fin d) (Fin d) 𝕜)
    let Q₂ : ℝ → Matrix (Fin d) (Fin d) 𝕜 :=
      fun t ↦ (-Real.exp (Real.sqrt k * t)) • (1 : Matrix (Fin d) (Fin d) 𝕜)
    TauCeti.IsActionStationary ∞ (stmSelfQuadL (𝕜 := 𝕜) (d := d) (-1) k)
        (fun t ↦ (Q₁ t, Q₂ t)) 0 1 ∧
      ∀ t : ℝ, deriv (deriv Q₁) t + k • Q₁ t ≠ 0 := by
  let Q₁ : ℝ → Matrix (Fin d) (Fin d) 𝕜 :=
    fun t ↦ Real.exp (Real.sqrt k * t) • (1 : Matrix (Fin d) (Fin d) 𝕜)
  have ⟨hsm1, hdd1⟩ := scalar_exp_second_deriv (𝕜 := 𝕜) (d := d) hk 1
  have ⟨hsm2, hdd2⟩ := scalar_exp_second_deriv (𝕜 := 𝕜) (d := d) hk (-1)
  simp only [one_mul, neg_mul] at hsm1 hdd1 hsm2 hdd2
  refine ⟨(stmSelfQuad_isActionStationary_iff (n := ∞) (by simp) le_rfl
    (fun t _ ↦ hsm1.contDiffAt) (fun t _ ↦ hsm2.contDiffAt)).mpr fun t _ ↦ ?_, fun t hzero ↦ ?_⟩
  · rw [hdd1 t, hdd2 t, smul_smul, smul_smul]
    constructor
    · rw [show (-1 * k) * (-Real.exp (Real.sqrt k * t)) = k * Real.exp (Real.sqrt k * t) by ring,
        sub_self]
    · rw [show (-1 * k) * Real.exp (Real.sqrt k * t) = -(k * Real.exp (Real.sqrt k * t)) by ring,
        sub_self]
  · have hsum : deriv (deriv Q₁) t + k • Q₁ t =
        (2 * k * Real.exp (Real.sqrt k * t)) • (1 : Matrix (Fin d) (Fin d) 𝕜) := by
      rw [hdd1 t, smul_smul, ← add_smul]
      congr 1
      ring
    rw [hsum] at hzero
    have h0 := congrArg (fun M : Matrix (Fin d) (Fin d) 𝕜 ↦ M ⟨0, hd⟩ ⟨0, hd⟩) hzero
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply,
      RCLike.real_smul_eq_coe_mul, mul_one, RCLike.ofReal_eq_zero] at h0
    have hpos : 0 < 2 * k * Real.exp (Real.sqrt k * t) :=
      mul_pos (mul_pos (by norm_num) hk) (Real.exp_pos _)
    linarith

/-- Kinetic energy form with the Section 2.3.5 regulator (`tracedynamics.tex:883-884`):
`K_ε(V₁, V₂) = Re Tr(V₁ V₂ + ε (V₁² + V₂²))`. -/
noncomputable def stmRegulatedKinetic (ε : ℝ) (V₁ V₂ : Matrix (Fin d) (Fin d) 𝕜) : ℝ :=
  RCLike.re (V₁ * V₂ + ε • (V₁ * V₁ + V₂ * V₂)).trace

/-- Definitional formula for `stmRegulatedKinetic`. -/
theorem stmRegulatedKinetic_def (ε : ℝ) (V₁ V₂ : Matrix (Fin d) (Fin d) 𝕜) :
    stmRegulatedKinetic ε V₁ V₂ =
      RCLike.re (V₁ * V₂ + ε • (V₁ * V₁ + V₂ * V₂)).trace := by rfl

private theorem trace_normal_sum (A B : Matrix (Fin d) (Fin d) 𝕜) :
    RCLike.re (stmBatemanNormalPlus A B * stmBatemanNormalPlus A B +
        stmBatemanNormalMinus A B * stmBatemanNormalMinus A B).trace =
      RCLike.re (A * A + B * B).trace := by
  have hs : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  simp only [stmBatemanNormalPlus_def, stmBatemanNormalMinus_def, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, map_add, map_sub, RCLike.smul_re]
  rw [Matrix.trace_mul_comm B A]
  ring_nf
  rw [hs]
  ring

/-- **Normal-mode decomposition of the kinetic regulator** (`tracedynamics.tex:883-884`):
`Re Tr(V₁ V₂ + ε (V₁² + V₂²)) = (1/2 + ε) Re Tr(V₊²) + (ε - 1/2) Re Tr(V₋²)`. -/
theorem stmRegulatedKinetic_normalModes (ε : ℝ) (V₁ V₂ : Matrix (Fin d) (Fin d) 𝕜) :
    stmRegulatedKinetic ε V₁ V₂ =
      (1 / 2 + ε) * RCLike.re (stmBatemanNormalPlus V₁ V₂ * stmBatemanNormalPlus V₁ V₂).trace +
        (ε - 1 / 2) *
          RCLike.re (stmBatemanNormalMinus V₁ V₂ * stmBatemanNormalMinus V₁ V₂).trace := by
  have hd := trace_normal_diff V₁ V₂
  have hs := trace_normal_sum V₁ V₂
  rw [Matrix.trace_sub, map_sub] at hd
  simp only [Matrix.trace_add, map_add] at hs
  have h1 : RCLike.re (V₁ * V₂).trace =
      (RCLike.re (stmBatemanNormalPlus V₁ V₂ * stmBatemanNormalPlus V₁ V₂).trace -
        RCLike.re (stmBatemanNormalMinus V₁ V₂ * stmBatemanNormalMinus V₁ V₂).trace) / 2 := by
    linarith
  have h2 : RCLike.re (V₁ * V₁).trace + RCLike.re (V₂ * V₂).trace =
      RCLike.re (stmBatemanNormalPlus V₁ V₂ * stmBatemanNormalPlus V₁ V₂).trace +
        RCLike.re (stmBatemanNormalMinus V₁ V₂ * stmBatemanNormalMinus V₁ V₂).trace := hs.symm
  rw [stmRegulatedKinetic_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_add, map_add,
    RCLike.smul_re, map_add, h1, h2]
  ring

/-- **Indefiniteness for `ε < 1/2` (including `ε → 0⁺`, `tracedynamics.tex:883-884`)**: for any
`0 < d` and `ε < 1/2`, the regulated kinetic form is strictly negative on the antisymmetric
direction `(V₁, V₂) = (I, -I)`. -/
theorem stmRegulatedKinetic_indefinite_below_half (hd : 0 < d) {ε : ℝ} (hε : ε < 1 / 2) :
    stmRegulatedKinetic (𝕜 := 𝕜) ε (1 : Matrix (Fin d) (Fin d) 𝕜) (-1) < 0 := by
  have hpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [stmRegulatedKinetic_def]
  simp only [mul_neg, mul_one, neg_neg, ← two_smul ℝ (1 : Matrix (Fin d) (Fin d) 𝕜),
    Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    map_add, map_neg, RCLike.smul_re, RCLike.natCast_re]
  nlinarith

private theorem re_trace_sq_eq_sum_normSq_of_conjTranspose {A : Matrix (Fin d) (Fin d) 𝕜}
    (hA : Aᴴ = A) :
    RCLike.re (A * A).trace = ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
  have hsum : (A * A).trace = ∑ i : Fin d, ∑ j : Fin d, ((‖A i j‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : A j i = starRingEnd 𝕜 (A i j) := by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) 𝕜 ↦ M j i) hA
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hji, RCLike.mul_conj, RCLike.ofReal_pow]
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ RCLike.ofReal_re _

private theorem re_trace_sq_nonneg_of_conjTranspose {A : Matrix (Fin d) (Fin d) 𝕜} (hA : Aᴴ = A) :
    0 ≤ RCLike.re (A * A).trace := by
  rw [re_trace_sq_eq_sum_normSq_of_conjTranspose hA]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem re_trace_sq_pos_of_conjTranspose_ne_zero {A : Matrix (Fin d) (Fin d) 𝕜}
    (hA : Aᴴ = A) (hne : A ≠ 0) :
    0 < RCLike.re (A * A).trace := by
  rw [re_trace_sq_eq_sum_normSq_of_conjTranspose hA]
  have hij : ∃ i j : Fin d, A i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext fun i j ↦ h i j)
  rcases hij with ⟨i, j, hij⟩
  have hle : ‖A i j‖ ^ 2 ≤ ∑ i' : Fin d, ∑ j' : Fin d, ‖A i' j'‖ ^ 2 := by
    refine le_trans (Finset.single_le_sum (f := fun j' : Fin d ↦ ‖A i j'‖ ^ 2)
      (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)) ?_
    exact Finset.single_le_sum (f := fun i' : Fin d ↦ ∑ j' : Fin d, ‖A i' j'‖ ^ 2)
      (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hij)) hle

private theorem conjTranspose_real_smul (r : ℝ) (M : Matrix (Fin d) (Fin d) 𝕜) :
    (r • M)ᴴ = r • Mᴴ := by
  rw [real_smul_mat_eq, real_smul_mat_eq, Matrix.conjTranspose_smul, RCLike.star_def,
    RCLike.conj_ofReal]

/-- **Sharp positive-definiteness threshold `ε > 1/2`** (`tracedynamics.tex:883-884`): on nonzero
pairs of Hermitian matrices `(V₁, V₂)`, the regulated kinetic form `stmRegulatedKinetic ε V₁ V₂`
is strictly positive whenever `1/2 < ε`. -/
theorem stmRegulatedKinetic_posDef_of_gt_half {ε : ℝ} (hε : 1 / 2 < ε)
    {V₁ V₂ : Matrix (Fin d) (Fin d) 𝕜} (h1 : V₁ᴴ = V₁) (h2 : V₂ᴴ = V₂)
    (hne : V₁ ≠ 0 ∨ V₂ ≠ 0) :
    0 < stmRegulatedKinetic ε V₁ V₂ := by
  let Vp := stmBatemanNormalPlus V₁ V₂
  let Vm := stmBatemanNormalMinus V₁ V₂
  have hp_herm : Vpᴴ = Vp := by
    simp only [Vp, stmBatemanNormalPlus_def, conjTranspose_real_smul, Matrix.conjTranspose_add,
      h1, h2]
  have hm_herm : Vmᴴ = Vm := by
    simp only [Vm, stmBatemanNormalMinus_def, conjTranspose_real_smul, Matrix.conjTranspose_sub,
      h1, h2]
  have hp_nn : 0 ≤ RCLike.re (Vp * Vp).trace := re_trace_sq_nonneg_of_conjTranspose hp_herm
  have hm_nn : 0 ≤ RCLike.re (Vm * Vm).trace := re_trace_sq_nonneg_of_conjTranspose hm_herm
  have hc1 : 0 < 1 / 2 + ε := by linarith
  have hc2 : 0 < ε - 1 / 2 := by linarith
  have hne_modes : Vp ≠ 0 ∨ Vm ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsum0 : V₁ + V₂ = 0 := by
      have h := congrArg (Real.sqrt 2 • ·) hboth.1
      simpa [Vp, stmBatemanNormalPlus_def, smul_smul, hs2] using h
    have hdiff0 : V₁ - V₂ = 0 := by
      have h := congrArg (Real.sqrt 2 • ·) hboth.2
      simpa [Vm, stmBatemanNormalMinus_def, smul_smul, hs2] using h
    have hv1 : V₁ = 0 := by
      have h2v : (2 : ℝ) • V₁ = 0 := by
        calc (2 : ℝ) • V₁ = V₁ + V₁ := two_smul ℝ V₁
          _ = (V₁ + V₂) + (V₁ - V₂) := by abel
          _ = 0 := by rw [hsum0, hdiff0, add_zero]
      exact (smul_eq_zero.mp h2v).resolve_left (by norm_num)
    have hv2 : V₂ = 0 := by
      rw [hv1, zero_add] at hsum0
      exact hsum0
    exact hne.elim (fun h ↦ h hv1) (fun h ↦ h hv2)
  rw [stmRegulatedKinetic_normalModes]
  rcases hne_modes with hp_ne | hm_ne
  · have hp_pos := re_trace_sq_pos_of_conjTranspose_ne_zero hp_herm hp_ne
    nlinarith [mul_pos hc1 hp_pos, mul_nonneg hc2.le hm_nn]
  · have hm_pos := re_trace_sq_pos_of_conjTranspose_ne_zero hm_herm hm_ne
    nlinarith [mul_nonneg hc1.le hp_nn, mul_pos hc2 hm_pos]

end SelfQuadAndRegulatorErrata

end Papers.arxiv_2603_05018

end
