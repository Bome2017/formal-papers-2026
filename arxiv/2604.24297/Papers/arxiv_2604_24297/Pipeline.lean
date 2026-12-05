module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Schwiering, Timo Ziegler, Lennart
   Binkowski, Benjamin Sambale, "Exhaustive and feasible parametrisation with applications to
   the travelling salesperson problem", arXiv:2604.24297, https://arxiv.org/abs/2604.24297.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24297.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponential of Involutions and the Abstract Pipeline Theorem

This module formalizes Section 4 (Methods) of Schwiering, Ziegler, Binkowski, and Sambale
(`arXiv:2604.24297`), establishing:

* `Papers.arxiv_2604_24297.exp_neg_I_smul_of_sq_eq_one` and
  `Papers.arxiv_2604_24297.matrix_exp_neg_I_smul_of_sq_eq_one`: Equation (2)
  (`equation:ExponentialOfInvolution`, `main.tex:532-536`),
  `e^{-i θ A} = cos(θ) · 1 - i sin(θ) · A` for any involution `A² = 1`.
* `Papers.arxiv_2604_24297.expInvolution`: the unitary `e^{-i θ H}` for any involutory unitary
  `H`, together with its values at `0` and `π / 2`, its `2π`-periodicity, its `π`-antiperiodicity
  (`e^{-i (θ + π) H} = -e^{-i θ H}`), and a counterexample refuting the literal prose typo
  `e^{-i (θ + π) H} = e^{-i θ H}` at `main.tex:572`.
* `Papers.arxiv_2604_24297.canonicalExtension` and `Papers.arxiv_2604_24297.pauliXPrep`:
  the canonical unitary extension `H_i|_{ℱ^⊥} = 1` (`main.tex:551`) and Pauli-X initial state
  preparation (`main.tex:571`).
* `Papers.arxiv_2604_24297.pipelineUnitary` and `Papers.arxiv_2604_24297.main_theorem`:
  Theorem 4 (`theorem:MainResult`, `main.tex:540-564`), proving that
  `V(θ) = e^{-i θ_d H_d} ⋯ e^{-i θ_1 H_1} W` is exhaustively parametrised and
  feasibility-respecting.
-/

public section

namespace Papers.arxiv_2604_24297

open Cslib.Quantum Matrix

/-! ### Exponential of an involution (Equation 2) -/

/-- **Equation (2) (`equation:ExponentialOfInvolution`, `main.tex:532-536`) in a general complex
Banach algebra:** if `A * A = 1`, then `exp ((-i z) • A) = cos(z) • 1 - (i sin(z)) • A` for all
`z : ℂ`. -/
theorem exp_neg_I_smul_complex_of_sq_eq_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {A : 𝔸} (hA : A * A = 1) (z : ℂ) :
    NormedSpace.exp ((-Complex.I * z) • A) =
      (Complex.cos z) • (1 : 𝔸) - (Complex.I * Complex.sin z) • A := by
  let X : 𝔸 := (-Complex.I) • A
  let c : ℂ → 𝔸 := fun w => Complex.cos w • (1 : 𝔸) + (Complex.I * Complex.sin w) • A
  let e : ℂ → 𝔸 := fun w => NormedSpace.exp (w • X)
  have he_eq : ∀ w : ℂ, e w = NormedSpace.exp ((-Complex.I * w) • A) := by
    intro w
    dsimp only [e, X]
    rw [smul_smul, mul_comm]
  have hderiv_e : ∀ w : ℂ, HasDerivAt e (e w * X) w := fun w =>
    hasDerivAt_exp_smul_const X w
  have hderiv_c : ∀ w : ℂ, HasDerivAt c ((-X) * c w) w := by
    intro w
    have h1 : HasDerivAt (fun u : ℂ => Complex.cos u • (1 : 𝔸))
        ((-Complex.sin w) • (1 : 𝔸)) w :=
      (Complex.hasDerivAt_cos w).smul_const (1 : 𝔸)
    have h2 : HasDerivAt (fun u : ℂ => (Complex.I * Complex.sin u) • A)
        ((Complex.I * Complex.cos w) • A) w :=
      ((Complex.hasDerivAt_sin w).const_mul Complex.I).smul_const A
    have hsum : HasDerivAt c ((-Complex.sin w) • (1 : 𝔸) + (Complex.I * Complex.cos w) • A) w :=
      h1.add h2
    have hcalc : (-Complex.sin w) • (1 : 𝔸) + (Complex.I * Complex.cos w) • A = (-X) * c w := by
      dsimp only [X, c]
      rw [← neg_smul, neg_neg, smul_mul_assoc, mul_add, mul_smul_comm, mul_one, mul_smul_comm, hA,
        smul_add, smul_smul, smul_smul]
      have hI2 : Complex.I * (Complex.I * Complex.sin w) = -Complex.sin w := by
        rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
      rw [hI2, add_comm]
    rwa [hcalc] at hsum
  have hderiv_mul : ∀ w : ℂ, HasDerivAt (fun u : ℂ => e u * c u) 0 w := by
    intro w
    have hm : HasDerivAt (fun u : ℂ => e u * c u) (e w * X * c w + e w * ((-X) * c w)) w :=
      (hderiv_e w).mul (hderiv_c w)
    have hzero : e w * X * c w + e w * ((-X) * c w) = 0 := by
      rw [mul_assoc, neg_mul, mul_neg, add_neg_cancel]
    rwa [hzero] at hm
  have hconst : e z * c z = e 0 * c 0 := by
    have hline : ∀ t : ℝ,
        HasDerivAt ((fun u : ℂ => e u * c u) ∘ fun s : ℝ => (s : ℂ) * z) 0 t := by
      intro t
      have hsub : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const z
      have hcomp :=
        ((hderiv_mul ((t : ℂ) * z)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hsub
      have h0' :
          (ContinuousLinearMap.restrictScalars ℝ
            (ContinuousLinearMap.toSpanSingleton ℂ (0 : 𝔸))) z = 0 := by
        change z • (0 : 𝔸) = 0
        exact smul_zero z
      rwa [h0'] at hcomp
    have h10 := is_const_of_deriv_eq_zero (fun t => (hline t).differentiableAt)
      (fun t => (hline t).deriv) 1 0
    simpa [Function.comp_apply] using h10
  have h0 : e 0 * c 0 = 1 := by
    simp [e, c]
  rw [h0, he_eq z] at hconst
  have hinv : c z * (Complex.cos z • (1 : 𝔸) - (Complex.I * Complex.sin z) • A) = 1 := by
    dsimp only [c]
    rw [add_mul, mul_sub, mul_sub, smul_mul_smul_comm, mul_one, smul_mul_smul_comm, one_mul,
      smul_mul_smul_comm, mul_one, smul_mul_smul_comm, hA]
    have hmid :
        (Complex.cos z * (Complex.I * Complex.sin z)) • A =
          ((Complex.I * Complex.sin z) * Complex.cos z) • A := by
      rw [mul_comm]
    have hsq :
        Complex.cos z * Complex.cos z -
            (Complex.I * Complex.sin z) * (Complex.I * Complex.sin z) = 1 := by
      calc Complex.cos z * Complex.cos z -
              (Complex.I * Complex.sin z) * (Complex.I * Complex.sin z)
          = Complex.cos z ^ 2 - (Complex.I * Complex.I) * Complex.sin z ^ 2 := by ring
        _ = Complex.cos z ^ 2 + Complex.sin z ^ 2 := by rw [Complex.I_mul_I]; ring
        _ = 1 := Complex.cos_sq_add_sin_sq z
    calc (Complex.cos z * Complex.cos z) • (1 : 𝔸) -
            (Complex.cos z * (Complex.I * Complex.sin z)) • A +
            (((Complex.I * Complex.sin z) * Complex.cos z) • A -
              ((Complex.I * Complex.sin z) * (Complex.I * Complex.sin z)) • (1 : 𝔸))
        = (Complex.cos z * Complex.cos z -
            (Complex.I * Complex.sin z) * (Complex.I * Complex.sin z)) • (1 : 𝔸) := by
          rw [hmid, sub_smul]
          abel
      _ = 1 := by rw [hsq, one_smul]
  calc NormedSpace.exp ((-Complex.I * z) • A)
      = NormedSpace.exp ((-Complex.I * z) • A) * 1 := (mul_one _).symm
    _ = NormedSpace.exp ((-Complex.I * z) • A) *
          (c z * (Complex.cos z • (1 : 𝔸) - (Complex.I * Complex.sin z) • A)) := by
        rw [hinv]
    _ = (NormedSpace.exp ((-Complex.I * z) • A) * c z) *
          (Complex.cos z • (1 : 𝔸) - (Complex.I * Complex.sin z) • A) := by
        rw [mul_assoc]
    _ = Complex.cos z • (1 : 𝔸) - (Complex.I * Complex.sin z) • A := by
        rw [hconst, one_mul]

/-- **Equation (2) (`equation:ExponentialOfInvolution`, `main.tex:532-536`) in a complex Banach
algebra for real `θ`:** if `A * A = 1`, then
`exp ((-i θ) • A) = cos(θ) • 1 - (i sin(θ)) • A`. -/
theorem exp_neg_I_smul_of_sq_eq_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {A : 𝔸} (hA : A * A = 1) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • A) =
      (Real.cos θ : ℂ) • (1 : 𝔸) - (Complex.I * (Real.sin θ : ℂ)) • A := by
  simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
    exp_neg_I_smul_complex_of_sq_eq_one hA (θ : ℂ)

/-- **Equation (2) (`equation:ExponentialOfInvolution`, `main.tex:532-536`) for complex matrices:**
if `A : Matrix ι ι ℂ` satisfies `A * A = 1`, then
`exp ((-i θ) • A) = cos(θ) • 1 - (i sin(θ)) • A`. -/
theorem matrix_exp_neg_I_smul_of_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A * A = 1) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • A) =
      (Real.cos θ : ℂ) • (1 : Matrix ι ι ℂ) - (Complex.I * (Real.sin θ : ℂ)) • A := by
  open scoped Matrix.Norms.Operator in
  exact exp_neg_I_smul_of_sq_eq_one hA θ

/-- Every involutory unitary matrix is Hermitian (`Hᴴ = H`). -/
theorem star_eq_self_of_unitary_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : unitaryGroup ι ℂ} (hH : H * H = 1) :
    star (H : Matrix ι ι ℂ) = (H : Matrix ι ι ℂ) := by
  have h1 : (H : Matrix ι ι ℂ) * (H : Matrix ι ι ℂ) = 1 := congrArg Subtype.val hH
  have h2 : star (H : Matrix ι ι ℂ) * (H : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp H.2)
  calc star (H : Matrix ι ι ℂ)
      = star (H : Matrix ι ι ℂ) * ((H : Matrix ι ι ℂ) * (H : Matrix ι ι ℂ)) := by
        rw [h1, mul_one]
    _ = (star (H : Matrix ι ι ℂ) * (H : Matrix ι ι ℂ)) * (H : Matrix ι ι ℂ) := by
        rw [mul_assoc]
    _ = (H : Matrix ι ι ℂ) := by rw [h2, one_mul]

/-- The exponentiated involutory unitary `e^{-i θ H} ∈ unitaryGroup ι ℂ` (`main.tex:544`). -/
noncomputable def expInvolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : unitaryGroup ι ℂ) (hH : H * H = 1) (θ : ℝ) : unitaryGroup ι ℂ :=
  ⟨NormedSpace.exp ((-Complex.I * (θ : ℂ)) • (H : Matrix ι ι ℂ)), by
    have hHmat : (H : Matrix ι ι ℂ) * (H : Matrix ι ι ℂ) = 1 := congrArg Subtype.val hH
    have hHstar : star (H : Matrix ι ι ℂ) = (H : Matrix ι ι ℂ) :=
      star_eq_self_of_unitary_mul_self hH
    rw [matrix_exp_neg_I_smul_of_sq_eq_one hHmat θ, Matrix.mem_unitaryGroup_iff]
    have hstar :
        star ((Real.cos θ : ℂ) • (1 : Matrix ι ι ℂ) -
            (Complex.I * (Real.sin θ : ℂ)) • (H : Matrix ι ι ℂ)) =
          (Real.cos θ : ℂ) • (1 : Matrix ι ι ℂ) +
            (Complex.I * (Real.sin θ : ℂ)) • (H : Matrix ι ι ℂ) := by
      rw [star_sub, star_smul, star_smul, star_one, hHstar, Complex.star_def,
        map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, neg_mul, neg_smul,
        sub_neg_eq_add]
    rw [hstar, sub_mul, mul_add, mul_add, smul_mul_smul_comm, mul_one, smul_mul_smul_comm,
      one_mul, smul_mul_smul_comm, mul_one, smul_mul_smul_comm, hHmat]
    have hmid :
        ((Real.cos θ : ℂ) * (Complex.I * (Real.sin θ : ℂ))) • (H : Matrix ι ι ℂ) =
          ((Complex.I * (Real.sin θ : ℂ)) * (Real.cos θ : ℂ)) • (H : Matrix ι ι ℂ) := by
      rw [mul_comm]
    have hsq :
        (Real.cos θ : ℂ) * (Real.cos θ : ℂ) -
            (Complex.I * (Real.sin θ : ℂ)) * (Complex.I * (Real.sin θ : ℂ)) = 1 := by
      have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      calc (Real.cos θ : ℂ) * (Real.cos θ : ℂ) -
              (Complex.I * (Real.sin θ : ℂ)) * (Complex.I * (Real.sin θ : ℂ))
          = (Real.cos θ : ℂ) ^ 2 - (Complex.I * Complex.I) * (Real.sin θ : ℂ) ^ 2 := by ring
        _ = (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 := by
            rw [Complex.I_mul_I]; ring
        _ = 1 := hcs
    calc ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • (1 : Matrix ι ι ℂ) +
            ((Real.cos θ : ℂ) * (Complex.I * (Real.sin θ : ℂ))) • (H : Matrix ι ι ℂ) -
            (((Complex.I * (Real.sin θ : ℂ)) * (Real.cos θ : ℂ)) • (H : Matrix ι ι ℂ) +
              ((Complex.I * (Real.sin θ : ℂ)) * (Complex.I * (Real.sin θ : ℂ))) •
                (1 : Matrix ι ι ℂ))
        = ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) -
            (Complex.I * (Real.sin θ : ℂ)) * (Complex.I * (Real.sin θ : ℂ))) •
              (1 : Matrix ι ι ℂ) := by
          rw [hmid, sub_smul]
          abel
      _ = 1 := by rw [hsq, one_smul]⟩

/-- Matrix expansion of `expInvolution H hH θ`:
`e^{-i θ H} = cos(θ) · 1 - i sin(θ) · H`. -/
theorem expInvolution_coe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : unitaryGroup ι ℂ) (hH : H * H = 1) (θ : ℝ) :
    (expInvolution H hH θ : Matrix ι ι ℂ) =
      (Real.cos θ : ℂ) • (1 : Matrix ι ι ℂ) -
        (Complex.I * (Real.sin θ : ℂ)) • (H : Matrix ι ι ℂ) :=
  matrix_exp_neg_I_smul_of_sq_eq_one (congrArg Subtype.val hH) θ

/-- Action of `expInvolution H hH θ` on any state vector `ψ`:
`e^{-i θ H} ψ = cos(θ) · ψ - i sin(θ) · H ψ`. -/
theorem unitaryEquiv_expInvolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : unitaryGroup ι ℂ) (hH : H * H = 1) (θ : ℝ) (ψ : EuclideanSpace ℂ ι) :
    unitaryEquiv (expInvolution H hH θ) ψ =
      (Real.cos θ : ℂ) • ψ - (Complex.I * (Real.sin θ : ℂ)) • unitaryEquiv H ψ := by
  ext y
  simp only [unitaryEquiv_apply, expInvolution_coe, sub_mulVec, smul_mulVec, one_mulVec,
    WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply]

/-- At `θ = 0`, `e^{-i 0 H} = 1` (`main.tex:556`). -/
@[simp] theorem expInvolution_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : unitaryGroup ι ℂ) (hH : H * H = 1) :
    expInvolution H hH 0 = 1 := by
  apply Subtype.ext
  simp [expInvolution_coe]

/-- At `θ = π / 2`, `e^{-i (π / 2) H} = -i H` (`main.tex:556`). -/
theorem expInvolution_pi_div_two_coe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : unitaryGroup ι ℂ) (hH : H * H = 1) :
    (expInvolution H hH (Real.pi / 2) : Matrix ι ι ℂ) =
      (-Complex.I) • (H : Matrix ι ι ℂ) := by
  simp [expInvolution_coe, neg_smul]

/-- Action of `e^{-i (π / 2) H}` on a state vector `ψ`: `e^{-i (π / 2) H} ψ = -i · H ψ`. -/
theorem unitaryEquiv_expInvolution_pi_div_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : unitaryGroup ι ℂ) (hH : H * H = 1) (ψ : EuclideanSpace ℂ ι) :
    unitaryEquiv (expInvolution H hH (Real.pi / 2)) ψ = (-Complex.I) • unitaryEquiv H ψ := by
  simp [unitaryEquiv_expInvolution, neg_smul]

/-- `e^{-i θ H}` is `2π`-periodic in `θ` (`main.tex:572`). -/
theorem expInvolution_add_two_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : unitaryGroup ι ℂ) (hH : H * H = 1) (θ : ℝ) :
    expInvolution H hH (θ + 2 * Real.pi) = expInvolution H hH θ := by
  apply Subtype.ext
  simp [expInvolution_coe, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `e^{-i θ H}` is `π`-antiperiodic in `θ`: `e^{-i (θ + π) H} = -e^{-i θ H}` (the corrected sign
for `main.tex:572`, showing `θ` can be restricted to `[0, π)` up to a global phase `-1`). -/
theorem expInvolution_add_pi_coe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : unitaryGroup ι ℂ) (hH : H * H = 1) (θ : ℝ) :
    (expInvolution H hH (θ + Real.pi) : Matrix ι ι ℂ) =
      -(expInvolution H hH θ : Matrix ι ι ℂ) := by
  simp only [expInvolution_coe, Real.cos_add_pi, Real.sin_add_pi, Complex.ofReal_neg,
    mul_neg, neg_smul, sub_neg_eq_add, neg_sub]
  abel

/-- Counterexample to the literal equality `e^{-i (θ + π) H} = e^{-i θ H}` printed in the prose
remark at `main.tex:572` (for `H = 1` on `1` qubit and `θ = 0`, `e^{-i π 1} = -1 ≠ 1`). -/
theorem expInvolution_add_pi_ne_self_counterexample :
    ∃ (H : unitaryGroup (Fin 1 → Bool) ℂ) (hH : H * H = 1) (θ : ℝ),
      expInvolution H hH (θ + Real.pi) ≠ expInvolution H hH θ := by
  refine ⟨1, one_mul 1, 0, ?_⟩
  intro heq
  have hmat := congrArg (fun U : unitaryGroup (Fin 1 → Bool) ℂ =>
    (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (zeroBits 1) (zeroBits 1)) heq
  rw [expInvolution_add_pi_coe, expInvolution_zero] at hmat
  simp only [Matrix.neg_apply, OneMemClass.coe_one, Matrix.one_apply_eq] at hmat
  norm_num at hmat

/-! ### Canonical unitary extension and Pauli-X state preparation -/

/-- Extend the action of `g : G` on `F ⊆ {0, 1}^m` to a permutation of `{0, 1}^m` that fixes
all infeasible strings `x ∉ F` (`main.tex:551`). -/
noncomputable def extendActionPerm {m : ℕ} {G : Type*} [Group G] (F : Set (Fin m → Bool))
    [MulAction G F] (g : G) : Equiv.Perm (Fin m → Bool) := by
  classical
  exact
    { toFun := fun x => if hx : x ∈ F then (g • (⟨x, hx⟩ : F)).1 else x
      invFun := fun x => if hx : x ∈ F then (g⁻¹ • (⟨x, hx⟩ : F)).1 else x
      left_inv := fun x => by
        by_cases hx : x ∈ F
        · simp only [hx, ↓reduceDIte, Subtype.coe_prop, Subtype.coe_eta, inv_smul_smul]
        · simp only [hx, ↓reduceDIte]
      right_inv := fun x => by
        by_cases hx : x ∈ F
        · simp only [hx, ↓reduceDIte, Subtype.coe_prop, Subtype.coe_eta, smul_inv_smul]
        · simp only [hx, ↓reduceDIte] }

/-- `extendActionPerm F` is a group homomorphism `G →* Perm (Fin m → Bool)`. -/
theorem extendActionPerm_mul {m : ℕ} {G : Type*} [Group G] (F : Set (Fin m → Bool))
    [MulAction G F] (g₁ g₂ : G) :
    extendActionPerm F (g₁ * g₂) = extendActionPerm F g₁ * extendActionPerm F g₂ := by
  classical
  ext x
  by_cases hx : x ∈ F
  · simp [extendActionPerm, hx, mul_smul]
  · simp [extendActionPerm, hx]

/-- `extendActionPerm F 1 = 1`. -/
theorem extendActionPerm_one {m : ℕ} {G : Type*} [Group G] (F : Set (Fin m → Bool))
    [MulAction G F] :
    extendActionPerm F (1 : G) = 1 := by
  classical
  ext x
  by_cases hx : x ∈ F <;> simp [extendActionPerm]

/-- `Gate.ofPerm` is a group homomorphism `Perm (Fin m → Bool) →* Gate m`. -/
theorem gate_ofPerm_mul {m : ℕ} (σ τ : Equiv.Perm (Fin m → Bool)) :
    Gate.ofPerm (σ * τ) = Gate.ofPerm σ * Gate.ofPerm τ := by
  apply Subtype.ext
  change ((σ * τ)⁻¹.permMatrix ℂ) = σ⁻¹.permMatrix ℂ * τ⁻¹.permMatrix ℂ
  rw [_root_.mul_inv_rev, Matrix.permMatrix_mul]

/-- `Gate.ofPerm 1 = 1`. -/
@[simp] theorem gate_ofPerm_one {m : ℕ} :
    Gate.ofPerm (1 : Equiv.Perm (Fin m → Bool)) = 1 := by
  apply Subtype.ext
  change ((1 : Equiv.Perm (Fin m → Bool))⁻¹.permMatrix ℂ) = 1
  simp

/-- Action of `Gate.ofPerm σ` on a computational basis state `|x⟩`: `ofPerm σ |x⟩ = |σ x⟩`. -/
@[simp] theorem unitaryEquiv_ofPerm_ket {m : ℕ} (σ : Equiv.Perm (Fin m → Bool))
    (x : Fin m → Bool) :
    unitaryEquiv (Gate.ofPerm σ) (ket x) = ket (σ x) := by
  ext y
  rw [unitaryEquiv_ket_ofLp, Gate.ofPerm_apply, ket_apply]

/-- Canonical unitary extension `H_g ∈ unitaryGroup (Fin m → Bool) ℂ` of the permutation
representation of `g : G` on `ℱ`, acting as the identity on `ℱ^⊥` (`main.tex:551`). -/
noncomputable def canonicalExtension {m : ℕ} {G : Type*} [Group G] (F : Set (Fin m → Bool))
    [MulAction G F] (g : G) : unitaryGroup (Fin m → Bool) ℂ :=
  Gate.ofPerm (extendActionPerm F g)

/-- `canonicalExtension F g` maps feasible basis states `|x⟩` to `|g • x⟩`. -/
theorem canonicalExtension_eval_ket_mem {m : ℕ} {G : Type*} [Group G] (F : Set (Fin m → Bool))
    [MulAction G F] (g : G) (x : F) :
    unitaryEquiv (canonicalExtension F g) (ket x.1) = ket (g • x).1 := by
  classical
  rw [canonicalExtension, unitaryEquiv_ofPerm_ket]
  congr 1
  simp [extendActionPerm, x.2]

/-- `canonicalExtension F g` fixes infeasible basis states (`H|_{ℱ^⊥} = 1`, `main.tex:551`). -/
theorem canonicalExtension_eval_ket_not_mem {m : ℕ} {G : Type*} [Group G] (F : Set (Fin m → Bool))
    [MulAction G F] (g : G) {x : Fin m → Bool} (hx : x ∉ F) :
    unitaryEquiv (canonicalExtension F g) (ket x) = ket x := by
  classical
  rw [canonicalExtension, unitaryEquiv_ofPerm_ket]
  congr 1
  simp [extendActionPerm, hx]

/-- `canonicalExtension F` preserves involutions (`main.tex:550-551`). -/
theorem canonicalExtension_mul_self {m : ℕ} {G : Type*} [Group G] (F : Set (Fin m → Bool))
    [MulAction G F] {h : G} (hh : h * h = 1) :
    canonicalExtension F h * canonicalExtension F h = 1 := by
  rw [canonicalExtension, ← gate_ofPerm_mul, ← extendActionPerm_mul, hh, extendActionPerm_one,
    gate_ofPerm_one]

/-- Pauli-X state preparation unitary `W_x` flipping bit `i` whenever `x i = true`, so that
`W_x |0⟩ = |x⟩` (`main.tex:571`). -/
noncomputable def pauliXPrep {m : ℕ} (x : Fin m → Bool) : unitaryGroup (Fin m → Bool) ℂ :=
  Gate.ofInvolutive (fun y i => xor (y i) (x i)) fun y => by
    funext i
    dsimp only
    cases y i <;> cases x i <;> rfl

/-- `pauliXPrep x` maps `|0⟩` to `|x⟩` (`main.tex:571`). -/
@[simp] theorem pauliXPrep_eval_ket_zero {m : ℕ} (x : Fin m → Bool) :
    unitaryEquiv (pauliXPrep x) (ket (zeroBits m)) = ket x := by
  change unitaryEquiv (Gate.ofPerm _) (ket (zeroBits m)) = ket x
  rw [unitaryEquiv_ofPerm_ket]
  congr 1
  funext i
  simp [Function.Involutive.toPerm]

/-! ### Abstract Pipeline Theorem (Theorem 4) -/

/-- The ordered product of exponentiated involutory unitaries
`e^{-i θ_d H_d} ⋯ e^{-i θ_2 H_2} e^{-i θ_1 H_1}` (`main.tex:544`). -/
noncomputable def pipelineProduct {m : ℕ} :
    {d : ℕ} → (H : Fin d → unitaryGroup (Fin m → Bool) ℂ) → (∀ i, H i * H i = 1) →
      (Fin d → ℝ) → unitaryGroup (Fin m → Bool) ℂ
  | 0, _, _, _ => 1
  | d + 1, H, hH, θ =>
      expInvolution (H (Fin.last d)) (hH (Fin.last d)) (θ (Fin.last d)) *
        pipelineProduct (fun i => H i.castSucc) (fun i => hH i.castSucc) (fun i => θ i.castSucc)

/-- `pipelineProduct` on `0` parameters is `1`. -/
@[simp] theorem pipelineProduct_zero {m : ℕ} (H : Fin 0 → unitaryGroup (Fin m → Bool) ℂ)
    (hH : ∀ i, H i * H i = 1) (θ : Fin 0 → ℝ) :
    pipelineProduct H hH θ = 1 := by
  rfl

/-- Recursive step of `pipelineProduct`. -/
theorem pipelineProduct_succ {m d : ℕ} (H : Fin (d + 1) → unitaryGroup (Fin m → Bool) ℂ)
    (hH : ∀ i, H i * H i = 1) (θ : Fin (d + 1) → ℝ) :
    pipelineProduct H hH θ =
      expInvolution (H (Fin.last d)) (hH (Fin.last d)) (θ (Fin.last d)) *
        pipelineProduct (fun i => H i.castSucc) (fun i => hH i.castSucc) (fun i => θ i.castSucc) :=
  by rfl

/-- The full pipeline unitary `V(θ) = e^{-i θ_d H_d} ⋯ e^{-i θ_1 H_1} W` (`main.tex:544`). -/
noncomputable def pipelineUnitary {m d : ℕ} (H : Fin d → unitaryGroup (Fin m → Bool) ℂ)
    (hH : ∀ i, H i * H i = 1) (W : unitaryGroup (Fin m → Bool) ℂ) (θ : Fin d → ℝ) :
    unitaryGroup (Fin m → Bool) ℂ :=
  pipelineProduct H hH θ * W

/-- Action of `pipelineUnitary H hH W θ` on any state `ψ`: first apply `W`, then
`pipelineProduct H hH θ`. -/
theorem unitaryEquiv_pipelineUnitary {m d : ℕ} (H : Fin d → unitaryGroup (Fin m → Bool) ℂ)
    (hH : ∀ i, H i * H i = 1) (W : unitaryGroup (Fin m → Bool) ℂ) (θ : Fin d → ℝ)
    (ψ : Qubits m) :
    unitaryEquiv (pipelineUnitary H hH W θ) ψ =
      unitaryEquiv (pipelineProduct H hH θ) (unitaryEquiv W ψ) := by
  rw [pipelineUnitary, unitaryEquiv_mul]

/-- Hamming weight `|b|` of a bit string `b : Fin d → Bool` (`main.tex:277`). -/
def hammingWeight {d : ℕ} (b : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin d => b i = true).card

/-- `hammingWeight b` counts the coordinates `i` with `b i = true`. -/
theorem hammingWeight_eq_card_filter {d : ℕ} (b : Fin d → Bool) :
    hammingWeight b = (Finset.univ.filter fun i : Fin d => b i = true).card := by
  rfl

private theorem hammingWeight_succ {d : ℕ} (b : Fin (d + 1) → Bool) :
    hammingWeight b =
      (if b (Fin.last d) then 1 else 0) + hammingWeight (fun i => b i.castSucc) := by
  simp only [hammingWeight, Finset.card_filter, Fin.sum_univ_castSucc, add_comm]

/-- Evaluating `pipelineProduct` at `θ_i = (π / 2) b_i` maps `|x⟩` to
`(-i)^{|b|} |seqProd h b • x⟩` (`main.tex:559-560`). -/
theorem pipelineProduct_eval_pi_div_two {m : ℕ} {G : Type*} [Group G]
    (F : Set (Fin m → Bool)) [MulAction G F] :
    ∀ {d : ℕ} (h : Fin d → G) (H : Fin d → unitaryGroup (Fin m → Bool) ℂ)
      (hH : ∀ i, H i * H i = 1)
      (_hrep : ∀ (i : Fin d) (x : F), unitaryEquiv (H i) (ket x.1) = ket (h i • x).1)
      (b : Fin d → Bool) (x : F),
      unitaryEquiv (pipelineProduct H hH fun i => if b i then Real.pi / 2 else 0) (ket x.1) =
        ((-Complex.I) ^ hammingWeight b) • ket (seqProd h b • x).1
  | 0, h, H, hH, _, b, x => by
      simp [pipelineProduct_zero, hammingWeight, seqProd_zero]
  | d + 1, h, H, hH, hrep, b, x => by
      rw [pipelineProduct_succ, unitaryEquiv_mul,
        pipelineProduct_eval_pi_div_two F (fun i => h i.castSucc) (fun i => H i.castSucc)
          (fun i => hH i.castSucc) (fun i y => hrep i.castSucc y) (fun i => b i.castSucc) x,
        map_smul, seqProd_succ, hammingWeight_succ, pow_add, mul_smul]
      cases hlast : b (Fin.last d)
      · simp
      · simp only [↓reduceIte, pow_one]
        rw [unitaryEquiv_expInvolution_pi_div_two, hrep (Fin.last d), mul_smul, smul_comm]

/-- Any involutory unitary leaving `ℱ` invariant has `expInvolution` leaving `ℱ` invariant. -/
theorem expInvolution_maps_feasibleSubspace {m : ℕ} {F : Set (Fin m → Bool)}
    {H : unitaryGroup (Fin m → Bool) ℂ} (hH : H * H = 1)
    (hH_inv : ∀ ψ ∈ feasibleSubspace F, unitaryEquiv H ψ ∈ feasibleSubspace F)
    (θ : ℝ) {ψ : Qubits m} (hψ : ψ ∈ feasibleSubspace F) :
    unitaryEquiv (expInvolution H hH θ) ψ ∈ feasibleSubspace F := by
  rw [unitaryEquiv_expInvolution]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.smul_mem _ _ (hH_inv ψ hψ))

/-- `pipelineProduct` maps the feasible subspace `ℱ` into itself for all parameter values `θ`
(`main.tex:563`). -/
theorem pipelineProduct_maps_feasibleSubspace {m : ℕ} {F : Set (Fin m → Bool)} :
    ∀ {d : ℕ} (H : Fin d → unitaryGroup (Fin m → Bool) ℂ) (hH : ∀ i, H i * H i = 1)
      (_hinv : ∀ i, ∀ ψ ∈ feasibleSubspace F, unitaryEquiv (H i) ψ ∈ feasibleSubspace F)
      (θ : Fin d → ℝ) {ψ : Qubits m} (_hψ : ψ ∈ feasibleSubspace F),
      unitaryEquiv (pipelineProduct H hH θ) ψ ∈ feasibleSubspace F
  | 0, H, hH, _, θ, ψ, hψ => by
      simpa [pipelineProduct_zero] using hψ
  | d + 1, H, hH, hinv, θ, ψ, hψ => by
      rw [pipelineProduct_succ, unitaryEquiv_mul]
      exact expInvolution_maps_feasibleSubspace (hH (Fin.last d)) (hinv (Fin.last d))
        (θ (Fin.last d))
        (pipelineProduct_maps_feasibleSubspace (fun i => H i.castSucc) (fun i => hH i.castSucc)
          (fun i => hinv i.castSucc) (fun i => θ i.castSucc) hψ)

/-- **Theorem 4 (`theorem:MainResult`, `main.tex:540-564`).**
Let `F ⊆ {0, 1}^m` be a feasible subset, `G` a group acting transitively on `F`,
`h : Fin d → G` a generating sequence for `G`, and `H : Fin d → unitaryGroup (Fin m → Bool) ℂ`
a family of involutory unitaries (`H_i² = 1`) whose restrictions to `ℱ` agree with the permutation
representation of `h_i`. Then for every unitary `W` satisfying `W |0⟩ = c |x⟩` for some `x ∈ F`
and `c ∈ ℂ`, the parametrised unitary
`V(θ) = e^{-i θ_d H_d} ⋯ e^{-i θ_1 H_1} W`
is both exhaustively parametrised and feasibility-respecting for `F`. -/
theorem main_theorem {m d : ℕ} {G : Type*} [Group G]
    (F : Set (Fin m → Bool)) [MulAction G F] [MulAction.IsPretransitive G F]
    (h : Fin d → G) (hgen : IsGeneratingSequence h)
    (H : Fin d → unitaryGroup (Fin m → Bool) ℂ) (hH_inv : ∀ i, H i * H i = 1)
    (hH_rep : ∀ (i : Fin d) (x : F), unitaryEquiv (H i) (ket x.1) = ket (h i • x).1)
    (W : unitaryGroup (Fin m → Bool) ℂ)
    (hW : ∃ x ∈ F, ∃ c : ℂ, unitaryEquiv W (ket (zeroBits m)) = c • ket x) :
    IsExhaustivelyParametrised F (pipelineUnitary H hH_inv W) ∧
      IsFeasibilityRespecting F (pipelineUnitary H hH_inv W) := by
  obtain ⟨x, hxF, c, hWx⟩ := hW
  have hc_norm : ‖c‖ = 1 := by
    have hnorm := congrArg norm hWx
    simp only [LinearIsometryEquiv.norm_map, norm_ket, norm_smul, mul_one] at hnorm
    exact hnorm.symm
  constructor
  · rw [isExhaustivelyParametrised_iff]
    intro y hyF
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (⟨x, hxF⟩ : F) (⟨y, hyF⟩ : F)
    obtain ⟨b, hb⟩ := isGeneratingSequence_iff.mp hgen g
    let θ : Fin d → ℝ := fun i => if b i then Real.pi / 2 else 0
    refine ⟨θ, ?_⟩
    have hstate :
        unitaryEquiv (pipelineUnitary H hH_inv W θ) (ket (zeroBits m)) =
          (c * (-Complex.I) ^ hammingWeight b) • ket y := by
      rw [pipelineUnitary, unitaryEquiv_mul, hWx, map_smul,
        pipelineProduct_eval_pi_div_two F h H hH_inv hH_rep b ⟨x, hxF⟩, hb, hg, smul_smul]
    rw [hstate, inner_smul_right, inner_ket_ket]
    simp only [↓reduceIte, mul_one, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow,
      mul_one, hc_norm]
  · rw [isFeasibilityRespecting_iff_mem_feasibleSubspace]
    intro θ
    rw [pipelineUnitary, unitaryEquiv_mul, hWx]
    have hH_maps : ∀ i, ∀ ψ ∈ feasibleSubspace F,
        unitaryEquiv (H i) ψ ∈ feasibleSubspace F := fun i =>
      maps_feasibleSubspace_of_ket fun z => by
        rw [hH_rep i z]
        exact ket_mem_feasibleSubspace (h i • z).2
    exact pipelineProduct_maps_feasibleSubspace H hH_inv hH_maps θ
      (Submodule.smul_mem _ c (ket_mem_feasibleSubspace hxF))

/-- Canonical-extension corollary of Theorem 4 (`main.tex:550-551, 571`): given a transitive action
of `G` on a nonempty `F ⊆ {0, 1}^m` and a generating sequence `h : Fin d → G` of involutions,
using the canonical extension `H_i|_{ℱ^⊥} = 1` and Pauli-X preparation yields an exhaustively
parametrised, feasibility-respecting `d`-parameter unitary circuit for `F`. -/
theorem main_theorem_canonical {m d : ℕ} {G : Type*} [Group G]
    (F : Set (Fin m → Bool)) [MulAction G F] [MulAction.IsPretransitive G F]
    (h : Fin d → G) (hgen : IsGeneratingSequence h) (hinv : IsInvolutionSequence h)
    {x₀ : Fin m → Bool} (hx₀ : x₀ ∈ F) :
    IsExhaustivelyParametrised F
        (pipelineUnitary (fun i => canonicalExtension F (h i))
          (fun i => canonicalExtension_mul_self F (hinv.mul_self i)) (pauliXPrep x₀)) ∧
      IsFeasibilityRespecting F
        (pipelineUnitary (fun i => canonicalExtension F (h i))
          (fun i => canonicalExtension_mul_self F (hinv.mul_self i)) (pauliXPrep x₀)) :=
  main_theorem F h hgen
    (fun i => canonicalExtension F (h i))
    (fun i => canonicalExtension_mul_self F (hinv.mul_self i))
    (fun i x => canonicalExtension_eval_ket_mem F (h i) x)
    (pauliXPrep x₀)
    ⟨x₀, hx₀, 1, by simp⟩

end Papers.arxiv_2604_24297
