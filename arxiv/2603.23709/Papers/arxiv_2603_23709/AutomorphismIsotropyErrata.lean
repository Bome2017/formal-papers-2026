module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Cid, Marcelo Veloso, "On isotropy
   group of locally finite derivations on $\mathbb{K}[X,Y]$", arXiv:2603.23709 (v1),
   https://arxiv.org/abs/2603.23709v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23709.LfaNormalForms

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Errata #4: Disproofs for Literal Branches of `Theorem \ref{th:IsotropyLFA}`

Section 4.2 (`Theorem \ref{th:IsotropyLFA}`, L788–856) of Luis Cid & Marcelo Veloso,
*On isotropy group of locally finite derivations on $\mathbb{K}[X,Y]$* (`arXiv:2603.23709v1`),
inside `Papers.arxiv_2603_23709`:

- **Branch (1) (`L794–799`)**: `f = 0` is not excluded, giving `ψ = 1` with `swapAut ∈ Aut_1 \ RHS`
  (`thIsotropyLFA_branch1_counterexample`, `thIsotropyLFA_branch1_literal_disproof`).
- **Branch (2) (`L801–810`)**:
  - For `e^b = 1` (`b = 0`), `(X_0 + X_1^2, X_1)` commutes with `(X_0 + 1, X_1)` (`α` cannot be
    constant in `ℂ`; `thIsotropyLFA_branch2_eq_one_counterexample`).
  - For `e^b ≠ 1` (`b = πi`, `e^b = -1`), `(X_0 + X_1^2, X_1)` still commutes with
    `(X_0 + 1, -X_1)` (`thIsotropyLFA_branch2_ne_one_counterexample`,
    `thIsotropyLFA_branch2_literal_disproof`).
- **Branch (3) (`L812–817`)**: missing `a ∉ 2πi ℚ` allows `(X_0, X_1 + 1)` at `a = 2πi` and
  `(X_0, X_1 + X_0^4)` at `a = πi` (`thIsotropyLFA_branch3_counterexample_two_pi_i`,
  `thIsotropyLFA_branch3_counterexample_pi_i`, `thIsotropyLFA_branch3_literal_disproof`).
- **Branch (4b) (`L829–833`)**: literal `Remark \ref{rem:linear-resonance}` never holds on
  `(e^λ X_0, e^λ X_1)` (`scalar_not_isNonResonantLinearAut`), and without non-root-of-unity
  `(e^λ)^d ≠ 1`, `Aut_ψ ≠ GL_2(ℂ)` (`thIsotropyLFA_branch4b_unrestricted_disproof`).
- **Branch (4c) (`L835–840`)**: even under non-root-of-unity (`λ = 1`, `exp(d) ≠ 1`), the RHS
  `{(α X_0 + γ X_1, β X_1) | α β ≠ 0}` allows `α ≠ β`: `(2 X_0, X_1)` fails to commute with
  `(e(X_0 + X_1), e X_1)` (`thIsotropyLFA_branch4c_counterexample`,
  `thIsotropyLFA_branch4c_literal_disproof`); at roots of unity (`λ = πi`), nonlinear
  `(X_0 + X_1^3, X_1)` also commutes (`thIsotropyLFA_branch4c_rootOfUnity_counterexample`).

## Main declarations

- `Papers.arxiv_2603_23709.thIsotropyLFA_branch1_counterexample`
- `Papers.arxiv_2603_23709.thIsotropyLFA_branch1_literal_disproof`
- `Papers.arxiv_2603_23709.thIsotropyLFA_branch2_eq_one_counterexample`
- `Papers.arxiv_2603_23709.thIsotropyLFA_branch2_ne_one_counterexample`
- `Papers.arxiv_2603_23709.thIsotropyLFA_branch2_literal_disproof`
- `Papers.arxiv_2603_23709.thIsotropyLFA_branch3_counterexample_two_pi_i`
- `Papers.arxiv_2603_23709.thIsotropyLFA_branch3_counterexample_pi_i`
- `Papers.arxiv_2603_23709.thIsotropyLFA_branch3_literal_disproof`
- `Papers.arxiv_2603_23709.thIsotropyLFA_branch4b_unrestricted_disproof`
- `Papers.arxiv_2603_23709.thIsotropyLFA_branch4c_counterexample`
- `Papers.arxiv_2603_23709.thIsotropyLFA_branch4c_literal_disproof`
- `Papers.arxiv_2603_23709.thIsotropyLFA_branch4c_rootOfUnity_counterexample`

## Formalization Notes

- **Errata #4 (`Theorem \ref{th:IsotropyLFA}`, L788–856)**: literal branch statements `(1)`,
  `(2)`, `(3)`, `(4b)`/`(4c)` fail on `ℂ` as detailed above (sharp repairs in
  `Papers.arxiv_2603_23709.AutomorphismIsotropy` and
  `Papers.arxiv_2603_23709.LfaIsotropyClassification`).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2603_23709

open MvPolynomial

section Helpers

private lemma algEquiv_ext_generators_4 {K : Type*} [CommSemiring K]
    {φ ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K}
    (h0 : φ (X 0) = ψ (X 0)) (h1 : φ (X 1) = ψ (X 1)) :
    φ = ψ := by
  apply AlgEquiv.ext
  intro p
  change φ.toAlgHom p = ψ.toAlgHom p
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) p
  fin_cases i
  · exact h0
  · exact h1

private lemma algEquiv_C_complex_4 (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (r : ℂ) :
    ρ (C r) = C r := by
  rw [← algebraMap_eq, ρ.commutes, algebraMap_eq]

private lemma upperShear_not_X_zero_add_C (p : MvPolynomial (Fin 2) ℂ)
    (hp : p = X (0 : Fin 2) + X 1 ^ 2) :
    ¬ ∃ α : ℂ, p = X 0 + C α := by
  rintro ⟨α, hα⟩
  rw [hp] at hα
  have hc := congrArg (fun q : MvPolynomial (Fin 2) ℂ ↦ q.coeff (Finsupp.single 1 2)) hα
  have hne0 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 2 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this
  have hneC : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := fun h ↦ by
    have := DFunLike.congr_fun h 1; simp at this
  have hx12 : (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 1 2) 1 := by
    rw [X_pow_eq_monomial]
  simp [AddMonoidAlgebra.coeff_add, coeff_X, coeff_C, hne0, hneC, hx12, coeff_monomial] at hc

end Helpers

/-! ### 1. Branch (1) disproof (`f = 0`) -/

section Branch1

/-- **Branch (1) counterexample (`Theorem \ref{th:IsotropyLFA}`(1), L794–799)**:
when `f = 0`, `shearAut 0 = 1`, so `swapAut ∈ (shearAut 0).isotropySubgroup`, while
`(swapAut) (X 0) = X 1` is not of the form `α X_0 + β`. -/
theorem thIsotropyLFA_branch1_counterexample :
    let sw := MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1
    sw ∈ (shearAut (0 : ℂ[X])).isotropySubgroup ∧
      ¬ ∃ (α γ : ℂˣ) (β : ℂ) (p : ℂ[X]),
        sw (X 0) = C (α : ℂ) * X 0 + C β ∧
          sw (X 1) = C (γ : ℂ) * X 1 + Polynomial.aeval (R := ℂ) (X 0) p := by
  intro sw
  refine ⟨?_, ?_⟩
  · have hone : shearAut (0 : ℂ[X]) = 1 :=
      algEquiv_ext_generators_4 (by simp) (by simp)
    rw [hone, AlgEquiv.mem_isotropySubgroup_iff, mul_one, one_mul]
  · rintro ⟨α, γ, β, p, h0, -⟩
    rw [MvPolynomial.swapAut_X_left] at h0
    have hc := congrArg (fun q : MvPolynomial (Fin 2) ℂ ↦ q.coeff (Finsupp.single 1 1)) h0
    have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
      have := DFunLike.congr_fun h 1; simp at this
    simp [AddMonoidAlgebra.coeff_add, coeff_C_mul, coeff_X, coeff_C, hne01, hne0] at hc

/-- **Literal disproof of `Theorem \ref{th:IsotropyLFA}`(1)** without `f ≠ 0`. -/
theorem thIsotropyLFA_branch1_literal_disproof :
    ¬ (∀ (f : ℂ[X]) (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ),
      ρ ∈ (shearAut f).isotropySubgroup ↔
        ∃ (α γ : ℂˣ) (β : ℂ) (p : ℂ[X]),
          ρ (X 0) = C (α : ℂ) * X 0 + C β ∧
            ρ (X 1) = C (γ : ℂ) * X 1 + Polynomial.aeval (R := ℂ) (X 0) p ∧
            f.comp (Polynomial.C (α : ℂ) * Polynomial.X + Polynomial.C β) =
              Polynomial.C (γ : ℂ) * f) := by
  intro hclaim
  rcases (hclaim 0 (MvPolynomial.swapAut 0 1)).mp thIsotropyLFA_branch1_counterexample.1 with
    ⟨α, γ, β, p, h0, h1, -⟩
  exact thIsotropyLFA_branch1_counterexample.2 ⟨α, γ, β, p, h0, h1⟩

end Branch1

/-! ### 2. Branch (2) disproofs (`e^b = 1` and `e^b ≠ 1`) -/

section Branch2

/-- **Branch (2) counterexample at `b = 0` (`e^b = 1`, L808)**:
`(X_0 + X_1^2, X_1)` commutes with `shiftScaleAut 0 = (X_0 + 1, X_1)`, whereas the literal
`e^b = 1` branch restricts `ρ(X_0)` to `X_0 + α` with constant `α ∈ ℂ`. -/
theorem thIsotropyLFA_branch2_eq_one_counterexample :
    let sw := MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1
    let ρ := sw * shearAut (Polynomial.X ^ 2 : ℂ[X]) * sw
    Complex.exp (0 : ℂ) = 1 ∧
      ρ ∈ (shiftScaleAut 0).isotropySubgroup ∧
      ¬ ∃ α : ℂ, ρ (X 0) = X 0 + C α := by
  intro sw ρ
  have hρ0 : ρ (X 0) = X 0 + X 1 ^ 2 := by simp [ρ, sw]
  have hρ1 : ρ (X 1) = X 1 := by simp [ρ, sw]
  refine ⟨Complex.exp_zero, ?_, ?_⟩
  · rw [AlgEquiv.mem_isotropySubgroup_iff]
    refine algEquiv_ext_generators_4 ?_ ?_
    · change ρ (shiftScaleAut 0 (X 0)) = shiftScaleAut 0 (ρ (X 0))
      rw [shiftScaleAut_X_zero, map_add, map_one, hρ0, map_add, map_pow, shiftScaleAut_X_zero,
        shiftScaleAut_X_one, Complex.exp_zero, C_1, one_mul]
      ring
    · change ρ (shiftScaleAut 0 (X 1)) = shiftScaleAut 0 (ρ (X 1))
      rw [shiftScaleAut_X_one, map_mul, algEquiv_C_complex_4, hρ1, shiftScaleAut_X_one]
  · exact upperShear_not_X_zero_add_C (ρ (X 0)) hρ0

/-- **Branch (2) counterexample at `b = πi` (`e^b = -1 ≠ 1`, L807)**:
`(X_0 + X_1^2, X_1)` commutes with `shiftScaleAut (πi) = (X_0 + 1, -X_1)` even though
`e^{πi} = -1 ≠ 1`. -/
theorem thIsotropyLFA_branch2_ne_one_counterexample :
    let b : ℂ := Real.pi * Complex.I
    let sw := MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1
    let ρ := sw * shearAut (Polynomial.X ^ 2 : ℂ[X]) * sw
    Complex.exp b ≠ 1 ∧
      ρ ∈ (shiftScaleAut b).isotropySubgroup ∧
      ¬ ∃ α : ℂ, ρ (X 0) = X 0 + C α := by
  intro b sw ρ
  have hexp : Complex.exp b = -1 := Complex.exp_pi_mul_I
  have hρ0 : ρ (X 0) = X 0 + X 1 ^ 2 := by simp [ρ, sw]
  have hρ1 : ρ (X 1) = X 1 := by simp [ρ, sw]
  refine ⟨by rw [hexp]; norm_num, ?_, ?_⟩
  · rw [AlgEquiv.mem_isotropySubgroup_iff]
    refine algEquiv_ext_generators_4 ?_ ?_
    · change ρ (shiftScaleAut b (X 0)) = shiftScaleAut b (ρ (X 0))
      rw [shiftScaleAut_X_zero, map_add, map_one, hρ0, map_add, map_pow, shiftScaleAut_X_zero,
        shiftScaleAut_X_one, hexp, map_neg, C_1, neg_mul, one_mul, neg_sq]
      ring
    · change ρ (shiftScaleAut b (X 1)) = shiftScaleAut b (ρ (X 1))
      rw [shiftScaleAut_X_one, map_mul, algEquiv_C_complex_4, hρ1, shiftScaleAut_X_one]
  · exact upperShear_not_X_zero_add_C (ρ (X 0)) hρ0

/-- **Literal disproof of `Theorem \ref{th:IsotropyLFA}`(2)** covering both `e^b ≠ 1` and
`e^b = 1` branches. -/
theorem thIsotropyLFA_branch2_literal_disproof :
    ¬ (∀ (b : ℂ) (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ),
      ρ ∈ (shiftScaleAut b).isotropySubgroup ↔
        if Complex.exp b ≠ 1 then
          ∃ (α : ℂ) (γ : ℂˣ), ρ (X 0) = X 0 + C α ∧ ρ (X 1) = C (γ : ℂ) * X 1
        else
          ∃ (α δ : ℂ) (γ : ℂˣ), ρ (X 0) = X 0 + C α ∧ ρ (X 1) = C (γ : ℂ) * X 1 + C δ) := by
  intro hclaim
  let b : ℂ := Real.pi * Complex.I
  let sw := MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1
  let ρ := sw * shearAut (Polynomial.X ^ 2 : ℂ[X]) * sw
  have hiff := (hclaim b ρ).mp thIsotropyLFA_branch2_ne_one_counterexample.2.1
  split_ifs at hiff with hne
  · rcases hiff with ⟨α, _, h0, -⟩
    exact thIsotropyLFA_branch2_ne_one_counterexample.2.2 ⟨α, h0⟩
  · exact absurd thIsotropyLFA_branch2_ne_one_counterexample.1 hne

end Branch2

/-! ### 3. Branch (3) disproofs (`a ∈ 2πi ℚ \ {0}`) -/

section Branch3

/-- **Branch (3) counterexample at `a = 2πi ≠ 0`, `m = 2`**:
`shearAut 1 = (X_0, X_1 + 1)` commutes with `powerShearAut (2πi) 2 = (X_0, X_1 + X_0^2)`, yet
`X_1 + 1` is not of the form `c^2 X_1 + β X_0^2`. -/
theorem thIsotropyLFA_branch3_counterexample_two_pi_i :
    let a : ℂ := 2 * Real.pi * Complex.I
    let ρ := shearAut (1 : ℂ[X])
    a ≠ 0 ∧
      ρ ∈ (powerShearAut a 2).isotropySubgroup ∧
      ¬ ∃ (c : ℂˣ) (β : ℂ),
        ρ (X 0) = C (c : ℂ) * X 0 ∧ ρ (X 1) = C ((c : ℂ) ^ 2) * X 1 + C β * X 0 ^ 2 := by
  intro a ρ
  have ha0 : a ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hexp1 : Complex.exp a = 1 := Complex.exp_two_pi_mul_I
  have hexp2 : Complex.exp (a * (2 : ℂ)) = 1 := by
    rw [show a * (2 : ℂ) = ((2 : ℕ) : ℂ) * a by norm_num; ring, Complex.exp_nat_mul, hexp1,
      one_pow]
  have hps0 : powerShearAut a 2 (X 0) = X 0 := by
    rw [powerShearAut_X_zero, hexp1, C_1, one_mul]
  have hps1 : powerShearAut a 2 (X 1) = X 1 + X 0 ^ 2 := by
    rw [powerShearAut_X_one, Nat.cast_ofNat, hexp2, C_1, one_mul, one_mul]
  have hρ1 : ρ (X 1) = X 1 + 1 := by simp [ρ]
  refine ⟨ha0, ?_, ?_⟩
  · rw [AlgEquiv.mem_isotropySubgroup_iff]
    refine algEquiv_ext_generators_4 ?_ ?_
    · change ρ (powerShearAut a 2 (X 0)) = powerShearAut a 2 (ρ (X 0))
      rw [hps0, show ρ (X 0) = X 0 by simp [ρ], hps0]
    · change ρ (powerShearAut a 2 (X 1)) = powerShearAut a 2 (ρ (X 1))
      rw [hps1, map_add, map_pow, hρ1, show ρ (X 0) = X 0 by simp [ρ], map_add, map_one, hps1]
      ring
  · rintro ⟨c, β, -, h1⟩
    rw [hρ1] at h1
    have hc := congrArg (MvPolynomial.aeval ![(0 : ℂ), 0]) h1
    simp at hc

/-- **Branch (3) counterexample at `a = πi ≠ 0`, `m = 2` (`e^a = -1 ≠ 1`)**:
`(X_0, X_1 + X_0^4)` commutes with `(-X_0, X_1 + X_0^2)`, yet `X_1 + X_0^4 ≠ c^2 X_1 + β X_0^2`. -/
theorem thIsotropyLFA_branch3_counterexample_pi_i :
    let a : ℂ := Real.pi * Complex.I
    let ρ := shearAut (Polynomial.X ^ 4 : ℂ[X])
    a ≠ 0 ∧ Complex.exp a ≠ 1 ∧
      ρ ∈ (powerShearAut a 2).isotropySubgroup ∧
      ¬ ∃ (c : ℂˣ) (β : ℂ),
        ρ (X 0) = C (c : ℂ) * X 0 ∧ ρ (X 1) = C ((c : ℂ) ^ 2) * X 1 + C β * X 0 ^ 2 := by
  intro a ρ
  have ha0 : a ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hexp1 : Complex.exp a = -1 := Complex.exp_pi_mul_I
  have hexp2 : Complex.exp (a * (2 : ℂ)) = 1 := by
    rw [show a * (2 : ℂ) = ((2 : ℕ) : ℂ) * a by norm_num; ring, Complex.exp_nat_mul, hexp1]
    norm_num
  have hps0 : powerShearAut a 2 (X 0) = -X 0 := by
    rw [powerShearAut_X_zero, hexp1, map_neg, C_1, neg_mul, one_mul]
  have hps1 : powerShearAut a 2 (X 1) = X 1 + X 0 ^ 2 := by
    rw [powerShearAut_X_one, Nat.cast_ofNat, hexp2, C_1, one_mul, one_mul]
  have hρ0 : ρ (X 0) = X 0 := by simp [ρ]
  have hρ1 : ρ (X 1) = X 1 + X 0 ^ 4 := by simp [ρ]
  refine ⟨ha0, by rw [hexp1]; norm_num, ?_, ?_⟩
  · rw [AlgEquiv.mem_isotropySubgroup_iff]
    refine algEquiv_ext_generators_4 ?_ ?_
    · change ρ (powerShearAut a 2 (X 0)) = powerShearAut a 2 (ρ (X 0))
      rw [hps0, map_neg, hρ0, hps0]
    · change ρ (powerShearAut a 2 (X 1)) = powerShearAut a 2 (ρ (X 1))
      rw [hps1, map_add, map_pow, hρ1, hρ0, map_add, map_pow, hps1, hps0,
        show (-X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ 4 = (X 0 ^ 2) ^ 2 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, neg_sq]]
      ring
  · rintro ⟨c, β, -, h1⟩
    rw [hρ1] at h1
    have h1' : (1 : ℂ) = β := by
      have e := congrArg (MvPolynomial.aeval ![(1 : ℂ), 0]) h1
      simpa using e
    have h2' : (2 : ℂ) ^ 4 = β * (2 : ℂ) ^ 2 := by
      have e := congrArg (MvPolynomial.aeval ![(2 : ℂ), 0]) h1
      simpa using e
    rw [← h1'] at h2'
    norm_num at h2'

/-- **Literal disproof of `Theorem \ref{th:IsotropyLFA}`(3)** without `a ∉ 2πi ℚ`. -/
theorem thIsotropyLFA_branch3_literal_disproof :
    ¬ (∀ (a : ℂ), a ≠ 0 → ∀ (m : ℕ), 2 ≤ m →
      ∀ (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ),
        ρ ∈ (powerShearAut a m).isotropySubgroup ↔
          ∃ (c : ℂˣ) (β : ℂ),
            ρ (X 0) = C (c : ℂ) * X 0 ∧ ρ (X 1) = C ((c : ℂ) ^ m) * X 1 + C β * X 0 ^ m) := by
  intro hclaim
  have hiff := (hclaim (Real.pi * Complex.I)
    thIsotropyLFA_branch3_counterexample_pi_i.1 2 le_rfl
    (shearAut (Polynomial.X ^ 4 : ℂ[X]))).mp
    thIsotropyLFA_branch3_counterexample_pi_i.2.2.1
  exact thIsotropyLFA_branch3_counterexample_pi_i.2.2.2 hiff

end Branch3

/-! ### 4. Branches (4b) and (4c) disproofs -/

section Branch4bc

/-- **Branch (4b) root-of-unity disproof (`Theorem \ref{th:IsotropyLFA}`(4b))**:
without excluding roots of unity, `(exp(λ) X_0, exp(λ) X_1)` has nonlinear automorphisms in
its isotropy subgroup (`λ = πi`, `ρ = (X_0, X_1 + X_0^3)`). -/
theorem thIsotropyLFA_branch4b_unrestricted_disproof :
    ¬ (∀ (lam : ℂ) (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ),
      ρ ∈ (MvPolynomial.diagAut (expUnit lam) (expUnit lam)).isotropySubgroup ↔
        ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
          ρ (X 0) = C α * X 0 + C β * X 1 ∧ ρ (X 1) = C γ * X 0 + C δ * X 1) := by
  intro hclaim
  let lam : ℂ := Real.pi * Complex.I
  have hpow : ((expUnit lam : ℂˣ) : ℂ) ^ 2 = 1 := by
    rw [coe_expUnit, Complex.exp_pi_mul_I]; norm_num
  have hex := rem_linearResonance_scalar_example (lam := expUnit lam) (d := 2) (by omega) hpow
  obtain ⟨α, β, γ, δ, _, h0, h1⟩ := (hclaim lam (shearAut (Polynomial.X ^ 3 : ℂ[X]))).mp hex.1
  exact hex.2 α β γ δ ⟨h0, h1⟩

/-- **Branch (4c) counterexample (`Theorem \ref{th:IsotropyLFA}`(4c), L838)**:
even at `λ = 1` where `exp(1)` satisfies `IsNonResonantScalarAut (expUnit 1)`, the literal RHS
`{ (α X_0 + γ X_1, β X_1) | α β ≠ 0 }` contains `(2 X_0, X_1)`, which does not commute with
`jordanAut 1 = (e(X_0 + X_1), e X_1)`. -/
theorem thIsotropyLFA_branch4c_counterexample :
    let ρ := MvPolynomial.diagAut (Units.mk0 (2 : ℂ) (by norm_num)) (1 : ℂˣ)
    IsNonResonantScalarAut (expUnit 1) ∧
      (∃ (α β : ℂˣ) (γ : ℂ),
        ρ (X 0) = C (α : ℂ) * X 0 + C γ * X 1 ∧ ρ (X 1) = C (β : ℂ) * X 1) ∧
      ρ ∉ (jordanAut 1).isotropySubgroup := by
  intro ρ
  refine ⟨?_, ?_, ?_⟩
  · rw [isNonResonantScalarAut_iff]
    intro d hd hpow
    rw [coe_expUnit, ← Complex.exp_nat_mul, mul_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_exp] at hpow
    have hr : Real.exp (d : ℝ) = 1 := Complex.ofReal_injective hpow
    have hgt : (1 : ℝ) < Real.exp (d : ℝ) := by
      rw [Real.one_lt_exp_iff]
      exact Nat.cast_pos.mpr (by omega)
    exact ne_of_gt hgt hr
  · refine ⟨Units.mk0 2 (by norm_num), 1, 0, ?_, ?_⟩
    · simp [ρ]
    · simp [ρ]
  · intro hmem
    rw [AlgEquiv.mem_isotropySubgroup_iff_apply] at hmem
    have h0 := hmem (X 0)
    have hev := congrArg (MvPolynomial.aeval ![(0 : ℂ), 1]) h0
    simp only [ρ, jordanAut_X_zero, MvPolynomial.diagAut_X_zero, Units.val_mk0, map_mul,
      algEquiv_C_complex_4, map_add, MvPolynomial.diagAut_X_one, Units.val_one, C_1, one_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_add] at hev
    change Complex.exp 1 * 1 = 2 * (Complex.exp 1 * 1) at hev
    exact Complex.exp_ne_zero 1 (by linear_combination -hev)

/-- **Literal disproof of `Theorem \ref{th:IsotropyLFA}`(4c)** even under non-root-of-unity
`IsNonResonantScalarAut (expUnit lam)`. -/
theorem thIsotropyLFA_branch4c_literal_disproof :
    ¬ (∀ (lam : ℂ), IsNonResonantScalarAut (expUnit lam) →
      ∀ (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ),
        ρ ∈ (jordanAut lam).isotropySubgroup ↔
          ∃ (α β : ℂˣ) (γ : ℂ),
            ρ (X 0) = C (α : ℂ) * X 0 + C γ * X 1 ∧ ρ (X 1) = C (β : ℂ) * X 1) := by
  intro hclaim
  let ρ := MvPolynomial.diagAut (Units.mk0 (2 : ℂ) (by norm_num)) (1 : ℂˣ)
  have hiff := hclaim 1 thIsotropyLFA_branch4c_counterexample.1 ρ
  exact thIsotropyLFA_branch4c_counterexample.2.2
    (hiff.mpr thIsotropyLFA_branch4c_counterexample.2.1)

/-- **Root-of-unity nonlinear counterexample for `jordanAut` (`λ = πi`)**:
`(X_0 + X_1^3, X_1)` commutes with `jordanAut (πi) = (-(X_0 + X_1), -X_1)` and is not linear. -/
theorem thIsotropyLFA_branch4c_rootOfUnity_counterexample :
    let lam : ℂ := Real.pi * Complex.I
    let sw := MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1
    let ρ := sw * shearAut (Polynomial.X ^ 3 : ℂ[X]) * sw
    ρ ∈ (jordanAut lam).isotropySubgroup ∧
      ∀ α β γ δ : ℂ,
        ¬ (ρ (X 0) = C α * X 0 + C β * X 1 ∧ ρ (X 1) = C γ * X 0 + C δ * X 1) := by
  intro lam sw ρ
  have hexp : Complex.exp lam = -1 := Complex.exp_pi_mul_I
  have hρ0 : ρ (X 0) = X 0 + X 1 ^ 3 := by simp [ρ, sw]
  have hρ1 : ρ (X 1) = X 1 := by simp [ρ, sw]
  refine ⟨?_, ?_⟩
  · rw [AlgEquiv.mem_isotropySubgroup_iff]
    refine algEquiv_ext_generators_4 ?_ ?_
    · change ρ (jordanAut lam (X 0)) = jordanAut lam (ρ (X 0))
      rw [jordanAut_X_zero, hexp, map_neg, C_1, neg_mul, one_mul, map_neg, map_add, hρ0, hρ1,
        map_add, map_pow, jordanAut_X_zero, jordanAut_X_one, hexp, map_neg, C_1, neg_mul,
        one_mul]
      ring
    · change ρ (jordanAut lam (X 1)) = jordanAut lam (ρ (X 1))
      rw [jordanAut_X_one, map_mul, algEquiv_C_complex_4, hρ1, jordanAut_X_one]
  · rintro α β γ δ ⟨h0, -⟩
    rw [hρ0] at h0
    have hc := congrArg (fun q : MvPolynomial (Fin 2) ℂ ↦ q.coeff (Finsupp.single 1 3)) h0
    have hne0 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 3 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this
    have hne1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 1 3 := fun h ↦ by
      have := DFunLike.congr_fun h 1; simp at this
    have hx13 : (X (1 : Fin 2) ^ 3 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 1 3) 1 := by
      rw [X_pow_eq_monomial]
    simp [AddMonoidAlgebra.coeff_add, coeff_C_mul, coeff_X, hne0, hne1, hx13, coeff_monomial] at hc

end Branch4bc

end Papers.arxiv_2603_23709
