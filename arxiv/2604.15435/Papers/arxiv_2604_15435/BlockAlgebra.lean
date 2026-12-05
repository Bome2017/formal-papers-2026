module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Burke, Ciaran McGoldrick, "Quantum
   Search without Global Diffusion", arXiv:2604.15435, https://arxiv.org/abs/2604.15435.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15435.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Search without Global Diffusion — Operator & Block Algebra

Abstract operator identities, bipartite `Fin.snoc` block decompositions across the outermost
register, and recursive angle bounds supporting the spectral collapse and dynamical analysis of
`arXiv:2604.15435` (`main.tex:79,94,187,189,215`).

## Main results

- `projection_mix_sq_sub`, `projection_mix_anticomm`: two-projection mixing quadratic and
  anticommutator identities.
- `chebyshev_even_pow`, `involution_conj_mul`, `euler_pow_of_comm_involution`: Chebyshev and
  Euler operator power identities for involutions and commuting complex structures.
- `blockLastOp`, `reducedOracle_blockLast`, `reducedLocalDiffuser_castSucc_blockLast`,
  `reducedRecursiveReflection_blockLast`: bipartite decomposition across the outermost qubit.
- `projS_blockLastOp_projS`, `projSPerp_blockLastOp_projSPerp`: outer-diffuser projection
  sandwiches.
- `recursiveAngle_bounds`, `sin_two_recursiveAngle_ones`, `recursiveAngle_ones_pos`: exact range
  and product formula for the recursive angles `γ_k`.
-/

public section

namespace Papers.arxiv_2604_15435

open scoped ComplexOrder InnerProductSpace

/-! ### Abstract operator algebra for reflections and projections -/

section AbstractAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- For any involution `A` (`A * A = 1`), `(1 / 2) • (1 + A)` is idempotent. -/
public theorem half_one_add_involution_idemp {A : Module.End ℂ E} (hA : A * A = 1) :
    ((1 / 2 : ℂ) • (1 + A)) * ((1 / 2 : ℂ) • (1 + A)) = (1 / 2 : ℂ) • (1 + A) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hexp : (1 + A) * (1 + A) = (2 : ℂ) • (1 + A) := by
    simp only [add_mul, mul_add, one_mul, mul_one, hA, two_smul]
    abel
  rw [hexp, smul_smul]
  congr 1
  norm_num

/-- For any involution `A` (`A * A = 1`), `(1 / 2) • (1 - A)` is idempotent. -/
public theorem half_one_sub_involution_idemp {A : Module.End ℂ E} (hA : A * A = 1) :
    ((1 / 2 : ℂ) • (1 - A)) * ((1 / 2 : ℂ) • (1 - A)) = (1 / 2 : ℂ) • (1 - A) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hexp : (1 - A) * (1 - A) = (2 : ℂ) • (1 - A) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hA, two_smul]
    abel
  rw [hexp, smul_smul]
  congr 1
  norm_num

/-- Two-projection mixing quadratic identity: for any idempotents `P, Q` and real angle `θ`,
`K = sin²θ • P + cos²θ • Q` satisfies `K² - K = -(sin θ cos θ)² • (P - Q)²`. -/
public theorem projection_mix_sq_sub {P Q : Module.End ℂ E} (hP : P * P = P) (hQ : Q * Q = Q)
    (θ : ℝ) :
    let s : ℂ := (Real.sin θ : ℂ)
    let c : ℂ := (Real.cos θ : ℂ)
    let K : Module.End ℂ E := (s ^ 2) • P + (c ^ 2) • Q
    K * K - K = -((s * c) ^ 2) • ((P - Q) * (P - Q)) := by
  intro s c K
  have hsc : s ^ 2 + c ^ 2 = 1 := by dsimp only [s, c]; exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hs4 : s ^ 4 - s ^ 2 = -(s * c) ^ 2 := by linear_combination s ^ 2 * hsc
  have hc4 : c ^ 4 - c ^ 2 = -(s * c) ^ 2 := by linear_combination c ^ 2 * hsc
  have hK2 : K * K = (s ^ 4) • P + (s ^ 2 * c ^ 2) • (P * Q + Q * P) + (c ^ 4) • Q := by
    dsimp only [K]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hP, hQ, smul_smul, smul_add]
    have h1 : s ^ 2 * s ^ 2 = s ^ 4 := by ring
    have h2 : c ^ 2 * c ^ 2 = c ^ 4 := by ring
    have h3 : c ^ 2 * s ^ 2 = s ^ 2 * c ^ 2 := by ring
    rw [h1, h2, h3]
    abel
  have hPQ2 : (P - Q) * (P - Q) = P + Q - (P * Q + Q * P) := by
    simp only [sub_mul, mul_sub, hP, hQ]
    abel
  rw [hK2, hPQ2]
  dsimp only [K]
  have hcomb :
      ((s ^ 4) • P + (s ^ 2 * c ^ 2) • (P * Q + Q * P) + (c ^ 4) • Q) -
        ((s ^ 2) • P + (c ^ 2) • Q) =
      (s ^ 4 - s ^ 2) • P + (c ^ 4 - c ^ 2) • Q + (s ^ 2 * c ^ 2) • (P * Q + Q * P) := by
    simp only [sub_smul]
    abel
  rw [hcomb, hs4, hc4]
  have hsc2 : s ^ 2 * c ^ 2 = (s * c) ^ 2 := by ring
  rw [hsc2]
  simp only [neg_smul, smul_sub, smul_add]
  abel

/-- Two-projection mixing anticommutator identity: for idempotents `P, Q` and `θ : ℝ`,
`(2 K - 1)(P - Q) + (P - Q)(2 K - 1) = -2 cos(2 θ) • (P - Q)²`. -/
public theorem projection_mix_anticomm {P Q : Module.End ℂ E} (hP : P * P = P) (hQ : Q * Q = Q)
    (θ : ℝ) :
    let s : ℂ := (Real.sin θ : ℂ)
    let c : ℂ := (Real.cos θ : ℂ)
    let K : Module.End ℂ E := (s ^ 2) • P + (c ^ 2) • Q
    ((2 : ℂ) • K - 1) * (P - Q) + (P - Q) * ((2 : ℂ) • K - 1) =
      -((2 : ℂ) * (Real.cos (2 * θ) : ℂ)) • ((P - Q) * (P - Q)) := by
  intro s c K
  have hsc : s ^ 2 + c ^ 2 = 1 := by dsimp only [s, c]; exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hcos2 : (Real.cos (2 * θ) : ℂ) = c ^ 2 - s ^ 2 := by
    dsimp only [s, c]; exact_mod_cast Real.cos_two_mul' θ
  have hPQ2 : (P - Q) * (P - Q) = P + Q - P * Q - Q * P := by
    simp only [sub_mul, mul_sub, hP, hQ]
    abel
  have hPa : P * (P - Q) + (P - Q) * P = (P - Q) + (P - Q) * (P - Q) := by
    rw [hPQ2]
    simp only [mul_sub, sub_mul, hP]
    abel
  have hQa : Q * (P - Q) + (P - Q) * Q = (P - Q) - (P - Q) * (P - Q) := by
    rw [hPQ2]
    simp only [mul_sub, sub_mul, hQ]
    abel
  have hlhs : ((2 : ℂ) • K - 1) * (P - Q) + (P - Q) * ((2 : ℂ) • K - 1) =
      (2 * s ^ 2) • (P * (P - Q) + (P - Q) * P) +
      (2 * c ^ 2) • (Q * (P - Q) + (P - Q) * Q) - (2 : ℂ) • (P - Q) := by
    dsimp only [K]
    simp only [smul_add, smul_sub, smul_smul, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, two_smul]
    abel
  rw [hlhs, hPa, hQa, hcos2]
  have h1 : (2 * s ^ 2) • ((P - Q) + (P - Q) * (P - Q)) +
      (2 * c ^ 2) • ((P - Q) - (P - Q) * (P - Q)) - (2 : ℂ) • (P - Q) =
      (2 * (s ^ 2 + c ^ 2) - 2) • (P - Q) + (2 * s ^ 2 - 2 * c ^ 2) • ((P - Q) * (P - Q)) := by
    have hm : 2 * (s ^ 2 + c ^ 2) - 2 = 2 * s ^ 2 + 2 * c ^ 2 - 2 := by ring
    rw [hm]
    simp only [smul_add, smul_sub, sub_smul, add_smul]
    abel
  rw [h1, hsc]
  have hz : (2 : ℂ) * 1 - 2 = 0 := by ring
  have hcoef : (2 : ℂ) * s ^ 2 - 2 * c ^ 2 = -(2 * (c ^ 2 - s ^ 2)) := by ring
  rw [hz, zero_smul, zero_add, hcoef]

/-- Difference squared of the `+1` spectral projections of two involutions `A, B`. -/
public theorem reflection_diff_sq {A B : Module.End ℂ E} (hA : A * A = 1) (hB : B * B = 1) :
    let PA : Module.End ℂ E := ((1 / 2 : ℂ)) • (1 + A)
    let PB : Module.End ℂ E := ((1 / 2 : ℂ)) • (1 + B)
    (PA - PB) * (PA - PB) = ((1 / 4 : ℂ)) • ((2 : ℂ) • 1 - A * B - B * A) := by
  intro PA PB
  have hsub : PA - PB = ((1 / 2 : ℂ)) • (A - B) := by
    dsimp only [PA, PB]
    rw [← smul_sub]
    congr 1
    abel
  rw [hsub, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hcoef : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by ring
  rw [hcoef]
  congr 1
  simp only [sub_mul, mul_sub, hA, hB, two_smul]
  abel

/-- Chebyshev recurrence for pairs of inverse operators `U, V`: if `U V = V U = 1` and
`((U + V) / 2)² = cos²(2 γ) • 1`, then `U ^ (2 t) + V ^ (2 t) = 2 cos(4 t γ) • 1` for all `t`. -/
public theorem chebyshev_even_pow {U V : Module.End ℂ E} (hUV : U * V = 1) (hVU : V * U = 1)
    {γ : ℝ} (hC : (((1 / 2 : ℂ) • (U + V)) * ((1 / 2 : ℂ) • (U + V))) =
      ((Real.cos (2 * γ) ^ 2 : ℂ)) • (1 : Module.End ℂ E)) (t : ℕ) :
    U ^ (2 * t) + V ^ (2 * t) =
      ((2 * Real.cos (4 * (t : ℝ) * γ) : ℂ)) • (1 : Module.End ℂ E) := by
  let R : Module.End ℂ E := U * U
  let R' : Module.End ℂ E := V * V
  have hRR' : R * R' = 1 := by
    dsimp only [R, R']
    rw [mul_assoc U U, ← mul_assoc U V, hUV, one_mul, hUV]
  have hR'R : R' * R = 1 := by
    dsimp only [R, R']
    rw [mul_assoc V V, ← mul_assoc V U, hVU, one_mul, hVU]
  have hRsum : R + R' = ((2 * Real.cos (4 * γ) : ℂ)) • (1 : Module.End ℂ E) := by
    have h4 : (U + V) * (U + V) = ((4 * Real.cos (2 * γ) ^ 2 : ℂ)) • (1 : Module.End ℂ E) := by
      have h' := congrArg (fun X : Module.End ℂ E ↦ (4 : ℂ) • X) hC
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul] at h'
      have hc1 : (4 : ℂ) * ((1 / 2 : ℂ) * (1 / 2 : ℂ)) = 1 := by ring
      rw [hc1, one_smul] at h'
      exact h'
    have hexp : (U + V) * (U + V) = R + R' + (2 : ℂ) • (1 : Module.End ℂ E) := by
      dsimp only [R, R']
      simp only [add_mul, mul_add, hUV, hVU, two_smul]
      abel
    have hcos4 : (4 : ℂ) * (Real.cos (2 * γ) : ℂ) ^ 2 - 2 = (2 * Real.cos (4 * γ) : ℂ) := by
      have hr : 4 * Real.cos (2 * γ) ^ 2 - 2 = 2 * Real.cos (4 * γ) := by
        have h := Real.cos_two_mul (2 * γ)
        have h4g : 2 * (2 * γ) = 4 * γ := by ring
        rw [h4g] at h
        linarith
      exact_mod_cast hr
    have hsub := congrArg (fun X : Module.End ℂ E ↦ X - (2 : ℂ) • (1 : Module.End ℂ E)) h4
    rw [hexp, add_sub_cancel_right, ← sub_smul] at hsub
    rw [hsub, hcos4]
  have hpow : ∀ n : ℕ, R ^ n + R' ^ n =
      ((2 * Real.cos (4 * (n : ℝ) * γ) : ℂ)) • (1 : Module.End ℂ E) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        match n with
        | 0 =>
            simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero,
              Complex.ofReal_one, mul_one, two_smul]
        | 1 =>
            simpa only [pow_one, Nat.cast_one, mul_one] using hRsum
        | k + 2 =>
            have ih1 := ih (k + 1) (by omega)
            have ih0 := ih k (by omega)
            have hrec : R ^ (k + 2) + R' ^ (k + 2) =
                (R + R') * (R ^ (k + 1) + R' ^ (k + 1)) - (R ^ k + R' ^ k) := by
              have h1 : R * R' ^ (k + 1) = R' ^ k := by
                rw [pow_succ', ← mul_assoc, hRR', one_mul]
              have h2 : R' * R ^ (k + 1) = R ^ k := by
                rw [pow_succ', ← mul_assoc, hR'R, one_mul]
              simp only [add_mul, mul_add, h1, h2, ← pow_succ']
              abel
            rw [hrec, hRsum, ih1, ih0, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul,
              ← sub_smul]
            congr 1
            have htrig : 2 * Real.cos (4 * γ) * (2 * Real.cos (4 * ((k + 1 : ℕ) : ℝ) * γ)) -
                2 * Real.cos (4 * (k : ℝ) * γ) =
                2 * Real.cos (4 * ((k + 2 : ℕ) : ℝ) * γ) := by
              have hadd : 4 * ((k + 2 : ℕ) : ℝ) * γ = 4 * ((k + 1 : ℕ) : ℝ) * γ + 4 * γ := by
                push_cast; ring
              have hsub' : 4 * (k : ℝ) * γ = 4 * ((k + 1 : ℕ) : ℝ) * γ - 4 * γ := by
                push_cast; ring
              rw [hadd, hsub', Real.cos_add, Real.cos_sub]
              ring
            exact_mod_cast htrig
  have hU2 : U ^ (2 * t) = R ^ t := by rw [pow_mul, sq]
  have hV2 : V ^ (2 * t) = R' ^ t := by rw [pow_mul, sq]
  rw [hU2, hV2]
  exact hpow t

/-- Group identity for an involution `S` (`S * S = 1`) and any endomorphism `W`: conjugating `S`
by `(W S)^t` produces `A = (W S)^t S (S W)^t` with `A * S = (W S)^(2 t)` and
`S * A = (S W)^(2 t)`. -/
public theorem involution_conj_mul {W S : Module.End ℂ E} (hS : S * S = 1) (t : ℕ) :
    let A : Module.End ℂ E := (W * S) ^ t * S * (S * W) ^ t
    A * S = (W * S) ^ (2 * t) ∧ S * A = (S * W) ^ (2 * t) := by
  intro A
  have hconj1 : ∀ n : ℕ, S * (S * W) ^ n * S = (W * S) ^ n := by
    intro n
    induction n with
    | zero => simpa using hS
    | succ n ih =>
        calc S * (S * W) ^ (n + 1) * S
            = S * ((S * W) ^ n * (S * W)) * S := by rw [pow_succ]
          _ = (S * (S * W) ^ n * S) * (W * S) := by simp only [mul_assoc]
          _ = (W * S) ^ n * (W * S) := by rw [ih]
          _ = (W * S) ^ (n + 1) := (pow_succ _ _).symm
  have hconj2 : ∀ n : ℕ, S * (W * S) ^ n * S = (S * W) ^ n := by
    intro n
    calc S * (W * S) ^ n * S = S * (S * (S * W) ^ n * S) * S := by rw [hconj1]
      _ = (S * S) * (S * W) ^ n * (S * S) := by simp only [mul_assoc]
      _ = (S * W) ^ n := by rw [hS, one_mul, mul_one]
  refine ⟨?_, ?_⟩
  · dsimp only [A]
    calc (W * S) ^ t * S * (S * W) ^ t * S
        = (W * S) ^ t * (S * (S * W) ^ t * S) := by simp only [mul_assoc]
      _ = (W * S) ^ t * (W * S) ^ t := by rw [hconj1]
      _ = (W * S) ^ (2 * t) := by rw [← pow_add, two_mul]
  · dsimp only [A]
    calc S * ((W * S) ^ t * S * (S * W) ^ t)
        = (S * (W * S) ^ t * S) * (S * W) ^ t := by simp only [mul_assoc]
      _ = (S * W) ^ t * (S * W) ^ t := by rw [hconj2]
      _ = (S * W) ^ (2 * t) := by rw [← pow_add, two_mul]

/-- Euler power formula for a commuting involution `σ` (`σ² = 1`) and complex structure `J`
(`J² = -1`, `σ J = J σ`): `(cos(2γ) σ + sin(2γ) J)^t = σ^t (cos(2tγ) • 1 + sin(2tγ) • (σ J))`. -/
public theorem euler_pow_of_comm_involution {σ J : Module.End ℂ E} (hσ : σ * σ = 1)
    (hJ : J * J = -1) (hcomm : σ * J = J * σ) (γ : ℝ) (t : ℕ) :
    ((Real.cos (2 * γ) : ℂ) • σ + (Real.sin (2 * γ) : ℂ) • J) ^ t =
      σ ^ t * ((Real.cos (2 * (t : ℝ) * γ) : ℂ) • (1 : Module.End ℂ E) +
        (Real.sin (2 * (t : ℝ) * γ) : ℂ) • (σ * J)) := by
  let K0 : Module.End ℂ E := σ * J
  have hK0_sq : K0 * K0 = -1 := by
    dsimp only [K0]
    calc σ * J * (σ * J) = σ * (J * σ) * J := by simp only [mul_assoc]
      _ = σ * (σ * J) * J := by rw [hcomm]
      _ = (σ * σ) * (J * J) := by simp only [mul_assoc]
      _ = -1 := by rw [hσ, hJ, one_mul]
  have hσ_comm_K0 : σ * K0 = K0 * σ := by
    dsimp only [K0]
    calc σ * (σ * J) = (σ * σ) * J := (mul_assoc _ _ _).symm
      _ = J := by rw [hσ, one_mul]
      _ = J * (σ * σ) := by rw [hσ, mul_one]
      _ = (J * σ) * σ := (mul_assoc _ _ _).symm
      _ = (σ * J) * σ := by rw [hcomm]
  have hG : (Real.cos (2 * γ) : ℂ) • σ + (Real.sin (2 * γ) : ℂ) • J =
      σ * ((Real.cos (2 * γ) : ℂ) • (1 : Module.End ℂ E) + (Real.sin (2 * γ) : ℂ) • K0) := by
    dsimp only [K0]
    simp only [mul_add, mul_smul_comm, mul_one, ← mul_assoc, hσ, one_mul]
  rw [hG]
  induction t with
  | zero =>
      simp
  | succ t ih =>
      rw [pow_succ, ih]
      have hcomm_rot :
          ((Real.cos (2 * (t : ℝ) * γ) : ℂ) • (1 : Module.End ℂ E) +
            (Real.sin (2 * (t : ℝ) * γ) : ℂ) • K0) * σ =
          σ * ((Real.cos (2 * (t : ℝ) * γ) : ℂ) • (1 : Module.End ℂ E) +
            (Real.sin (2 * (t : ℝ) * γ) : ℂ) • K0) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hσ_comm_K0]
      calc σ ^ t * ((Real.cos (2 * (t : ℝ) * γ) : ℂ) • 1 +
              (Real.sin (2 * (t : ℝ) * γ) : ℂ) • K0) *
            (σ * ((Real.cos (2 * γ) : ℂ) • 1 + (Real.sin (2 * γ) : ℂ) • K0))
          = (σ ^ t * (((Real.cos (2 * (t : ℝ) * γ) : ℂ) • 1 +
              (Real.sin (2 * (t : ℝ) * γ) : ℂ) • K0) * σ)) *
              ((Real.cos (2 * γ) : ℂ) • 1 + (Real.sin (2 * γ) : ℂ) • K0) := by
            simp only [mul_assoc]
        _ = σ ^ (t + 1) * (((Real.cos (2 * (t : ℝ) * γ) : ℂ) • 1 +
              (Real.sin (2 * (t : ℝ) * γ) : ℂ) • K0) *
              ((Real.cos (2 * γ) : ℂ) • 1 + (Real.sin (2 * γ) : ℂ) • K0)) := by
            rw [hcomm_rot, pow_succ]
            simp only [mul_assoc]
        _ = σ ^ (t + 1) * ((Real.cos (2 * ((t + 1 : ℕ) : ℝ) * γ) : ℂ) • 1 +
              (Real.sin (2 * ((t + 1 : ℕ) : ℝ) * γ) : ℂ) • K0) := by
            congr 1
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
              hK0_sq, smul_neg, smul_add, smul_smul]
            have hcos : (Real.cos (2 * ((t + 1 : ℕ) : ℝ) * γ) : ℂ) =
                (Real.cos (2 * (t : ℝ) * γ) : ℂ) * (Real.cos (2 * γ) : ℂ) -
                (Real.sin (2 * (t : ℝ) * γ) : ℂ) * (Real.sin (2 * γ) : ℂ) := by
              have harg : 2 * ((t + 1 : ℕ) : ℝ) * γ = 2 * (t : ℝ) * γ + 2 * γ := by
                push_cast; ring
              rw [harg, Real.cos_add]
              push_cast; rfl
            have hsin : (Real.sin (2 * ((t + 1 : ℕ) : ℝ) * γ) : ℂ) =
                (Real.sin (2 * (t : ℝ) * γ) : ℂ) * (Real.cos (2 * γ) : ℂ) +
                (Real.cos (2 * (t : ℝ) * γ) : ℂ) * (Real.sin (2 * γ) : ℂ) := by
              have harg : 2 * ((t + 1 : ℕ) : ℝ) * γ = 2 * (t : ℝ) * γ + 2 * γ := by
                push_cast; ring
              rw [harg, Real.sin_add]
              push_cast; ring
            rw [hcos, hsin, sub_smul, add_smul]
            have hm1 : (Real.cos (2 * γ) : ℂ) * (Real.cos (2 * (t : ℝ) * γ) : ℂ) =
                (Real.cos (2 * (t : ℝ) * γ) : ℂ) * (Real.cos (2 * γ) : ℂ) := mul_comm _ _
            have hm2 : (Real.cos (2 * γ) : ℂ) * (Real.sin (2 * (t : ℝ) * γ) : ℂ) =
                (Real.sin (2 * (t : ℝ) * γ) : ℂ) * (Real.cos (2 * γ) : ℂ) := mul_comm _ _
            have hm3 : (Real.sin (2 * γ) : ℂ) * (Real.cos (2 * (t : ℝ) * γ) : ℂ) =
                (Real.cos (2 * (t : ℝ) * γ) : ℂ) * (Real.sin (2 * γ) : ℂ) := mul_comm _ _
            have hm4 : (Real.sin (2 * γ) : ℂ) * (Real.sin (2 * (t : ℝ) * γ) : ℂ) =
                (Real.sin (2 * (t : ℝ) * γ) : ℂ) * (Real.sin (2 * γ) : ℂ) := mul_comm _ _
            rw [hm1, hm2, hm3, hm4]
            abel

end AbstractAlgebra

/-! ### Bipartite `Fin.snoc` block decomposition on `EuclideanSpace ℂ (Fin (k + 2) → Bool)` -/

section BlockLast

variable {k : ℕ}

/-- Slice of a `(k + 2)`-qubit reduced vector fixing the outermost qubit `Fin.last (k + 1)` to
`d : Bool`. -/
public def lastSlice (d : Bool) (v : EuclideanSpace ℂ (Fin (k + 2) → Bool)) :
    EuclideanSpace ℂ (Fin (k + 1) → Bool) :=
  WithLp.toLp 2 fun b ↦ v.ofLp (Fin.snoc b d)

@[simp]
public theorem lastSlice_apply (d : Bool) (v : EuclideanSpace ℂ (Fin (k + 2) → Bool))
    (b : Fin (k + 1) → Bool) :
    (lastSlice d v).ofLp b = v.ofLp (Fin.snoc b d) := by rfl

public theorem lastSlice_add (d : Bool) (v w : EuclideanSpace ℂ (Fin (k + 2) → Bool)) :
    lastSlice d (v + w) = lastSlice d v + lastSlice d w := by ext b; rfl

public theorem lastSlice_sub (d : Bool) (v w : EuclideanSpace ℂ (Fin (k + 2) → Bool)) :
    lastSlice d (v - w) = lastSlice d v - lastSlice d w := by ext b; rfl

public theorem lastSlice_smul (d : Bool) (c : ℂ) (v : EuclideanSpace ℂ (Fin (k + 2) → Bool)) :
    lastSlice d (c • v) = c • lastSlice d v := by ext b; rfl

/-- Block-diagonal operator on `EuclideanSpace ℂ (Fin (k + 2) → Bool)` acting as `A` when the
outermost qubit is `true` and as `B` when the outermost qubit is `false`. -/
public def blockLastOp
    (A B : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))) :
    Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) where
  toFun v := WithLp.toLp 2 fun b ↦
    if b (Fin.last (k + 1)) then (A (lastSlice true v)).ofLp (Fin.init b)
    else (B (lastSlice false v)).ofLp (Fin.init b)
  map_add' v w := by
    ext b
    simp only [lastSlice_add, map_add, PiLp.add_apply]
    cases b (Fin.last (k + 1)) <;> rfl
  map_smul' c v := by
    ext b
    simp only [lastSlice_smul, map_smul, PiLp.smul_apply, RingHom.id_apply]
    cases b (Fin.last (k + 1)) <;> rfl

@[simp]
public theorem lastSlice_blockLastOp_true
    (A B : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)))
    (v : EuclideanSpace ℂ (Fin (k + 2) → Bool)) :
    lastSlice true (blockLastOp A B v) = A (lastSlice true v) := by
  ext b
  simp only [lastSlice_apply, blockLastOp, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last,
    ↓reduceIte, Fin.init_snoc]

@[simp]
public theorem lastSlice_blockLastOp_false
    (A B : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)))
    (v : EuclideanSpace ℂ (Fin (k + 2) → Bool)) :
    lastSlice false (blockLastOp A B v) = B (lastSlice false v) := by
  ext b
  simp only [lastSlice_apply, blockLastOp, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last,
    Bool.false_eq_true, ↓reduceIte, Fin.init_snoc]

@[simp]
public theorem blockLastOp_one :
    blockLastOp (k := k) (1 : Module.End ℂ _) 1 = 1 := by
  refine LinearMap.ext fun v ↦ ?_
  ext b
  simp only [blockLastOp, LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self]
  cases hb : b (Fin.last (k + 1)) <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, lastSlice_apply]
    rw [← hb, Fin.snoc_init_self]

public theorem blockLastOp_mul
    (A₁ B₁ A₂ B₂ : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))) :
    blockLastOp A₁ B₁ * blockLastOp A₂ B₂ = blockLastOp (A₁ * A₂) (B₁ * B₂) := by
  refine LinearMap.ext fun v ↦ ?_
  ext b
  rw [mul_apply_eq_comp]
  have ht : lastSlice true (blockLastOp A₂ B₂ v) = A₂ (lastSlice true v) :=
    lastSlice_blockLastOp_true A₂ B₂ v
  have hf : lastSlice false (blockLastOp A₂ B₂ v) = B₂ (lastSlice false v) :=
    lastSlice_blockLastOp_false A₂ B₂ v
  change (if b (Fin.last (k + 1)) = true then
      (A₁ (lastSlice true (blockLastOp A₂ B₂ v))).ofLp (Fin.init b)
    else (B₁ (lastSlice false (blockLastOp A₂ B₂ v))).ofLp (Fin.init b)) =
    if b (Fin.last (k + 1)) = true then
      ((A₁ * A₂) (lastSlice true v)).ofLp (Fin.init b)
    else ((B₁ * B₂) (lastSlice false v)).ofLp (Fin.init b)
  cases b (Fin.last (k + 1))
  · simp only [Bool.false_eq_true, ↓reduceIte, hf, mul_apply_eq_comp]
  · simp only [↓reduceIte, ht, mul_apply_eq_comp]

public theorem blockLastOp_add
    (A₁ B₁ A₂ B₂ : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))) :
    blockLastOp A₁ B₁ + blockLastOp A₂ B₂ = blockLastOp (A₁ + A₂) (B₁ + B₂) := by
  refine LinearMap.ext fun v ↦ ?_
  ext b
  simp only [LinearMap.add_apply, blockLastOp, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply]
  cases b (Fin.last (k + 1)) <;> rfl

public theorem blockLastOp_sub
    (A₁ B₁ A₂ B₂ : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))) :
    blockLastOp A₁ B₁ - blockLastOp A₂ B₂ = blockLastOp (A₁ - A₂) (B₁ - B₂) := by
  refine LinearMap.ext fun v ↦ ?_
  ext b
  simp only [LinearMap.sub_apply, blockLastOp, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply]
  cases b (Fin.last (k + 1)) <;> rfl

public theorem blockLastOp_smul (c : ℂ)
    (A B : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))) :
    c • blockLastOp A B = blockLastOp (c • A) (c • B) := by
  refine LinearMap.ext fun v ↦ ?_
  ext b
  simp only [LinearMap.smul_apply, blockLastOp, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply]
  cases b (Fin.last (k + 1)) <;> rfl

public theorem blockLastOp_pow
    (A B : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))) (n : ℕ) :
    blockLastOp A B ^ n = blockLastOp (A ^ n) (B ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, blockLastOp_mul]

/-- The `(k + 2)`-qubit reduced phase oracle splits block-diagonally as `reducedOracle (k + 1)`
when the outermost qubit is `true` and the identity when it is `false`. -/
public theorem reducedOracle_blockLast :
    (reducedOracle (k + 2)).toLinearMap =
      blockLastOp (reducedOracle (k + 1)).toLinearMap 1 := by
  refine LinearMap.ext fun v ↦ ?_
  rw [← Cslib.Quantum.sum_smul_ket v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  have hslice_ket : ∀ (d : Bool),
      lastSlice d (Cslib.Quantum.ket c) =
        if c (Fin.last (k + 1)) = d then Cslib.Quantum.ket (Fin.init c) else 0 := by
    intro d
    ext a
    simp only [lastSlice_apply, Cslib.Quantum.ket_apply]
    by_cases hcd : c (Fin.last (k + 1)) = d
    · simp only [hcd, ↓reduceIte, Cslib.Quantum.ket_apply]
      by_cases ha : a = Fin.init c
      · subst ha
        have hsn : Fin.snoc (Fin.init c) d = c := by rw [← hcd, Fin.snoc_init_self]
        simp [hsn]
      · have hne : Fin.snoc a d ≠ c := fun heq ↦ ha (by rw [← heq, Fin.init_snoc])
        simp [ha, hne]
    · simp only [hcd, ↓reduceIte, PiLp.zero_apply]
      have hne : Fin.snoc a d ≠ c := fun heq ↦ hcd (by rw [← heq, Fin.snoc_last])
      simp [hne]
  change reducedOracle (k + 2) (Cslib.Quantum.ket c) = blockLastOp _ 1 (Cslib.Quantum.ket c)
  rw [reducedOracle_ket (k + 2) c]
  ext b
  simp only [blockLastOp, LinearMap.coe_mk, AddHom.coe_mk, hslice_ket, one_apply_eq_self]
  cases hc : c (Fin.last (k + 1))
  · have hne : c ≠ fun _ ↦ true := fun h ↦ by
      have := congrFun h (Fin.last (k + 1)); simp [hc] at this
    simp only [hne, ↓reduceIte, Bool.false_eq_true, map_zero, PiLp.zero_apply,
      Cslib.Quantum.ket_apply]
    cases hb : b (Fin.last (k + 1))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hbc : b = c
      · subst hbc; simp
      · have hinit : Fin.init b ≠ Fin.init c := fun h ↦ hbc (by
          rw [← Fin.snoc_init_self b, ← Fin.snoc_init_self c, h, hb, hc])
        simp [hbc, hinit]
    · have hbc : b ≠ c := fun h ↦ by rw [h, hc] at hb; cases hb
      simp [hbc]
  · simp only [↓reduceIte, Bool.true_eq_false, PiLp.zero_apply]
    have hiff : (c = fun _ ↦ true) ↔ (Fin.init c = fun _ ↦ true) := by
      constructor
      · intro h; funext i; exact congrFun h i.castSucc
      · intro h
        rw [← Fin.snoc_init_self c, h, hc]
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
    have hor1 : (reducedOracle (k + 1)).toLinearMap (Cslib.Quantum.ket (Fin.init c)) =
        if Fin.init c = fun _ ↦ true then -Cslib.Quantum.ket (Fin.init c)
        else Cslib.Quantum.ket (Fin.init c) := reducedOracle_ket (k + 1) (Fin.init c)
    rw [hor1]
    cases hb : b (Fin.last (k + 1))
    · have hbc : b ≠ c := fun h ↦ by rw [h, hc] at hb; cases hb
      have hb_ne : b ≠ fun _ ↦ true := fun h ↦ by
        have := congrFun h (Fin.last (k + 1)); simp [hb] at this
      by_cases hct : c = fun _ ↦ true <;> simp [hct, hbc, hb_ne, Cslib.Quantum.ket_apply]
    · simp only [↓reduceIte, hiff]
      have hbc_iff : (b = c) ↔ (Fin.init b = Fin.init c) := by
        constructor
        · intro h; rw [h]
        · intro h; rw [← Fin.snoc_init_self b, ← Fin.snoc_init_self c, h, hb, hc]
      by_cases hct : Fin.init c = fun _ ↦ true <;>
        by_cases hbi : Fin.init b = Fin.init c <;>
        simp [hct, hbi, hbc_iff, Cslib.Quantum.ket_apply]

/-- A local diffuser on any inner register `j : Fin (k + 1)` acts identically on both `true` and
`false` blocks of the outermost register `Fin.last (k + 1)`. -/
public theorem reducedLocalDiffuser_castSucc_blockLast (θ : Fin (k + 2) → ℝ) (j : Fin (k + 1)) :
    (reducedLocalDiffuser θ j.castSucc).toLinearMap =
      blockLastOp (reducedLocalDiffuser (θ ∘ Fin.castSucc) j).toLinearMap
        (reducedLocalDiffuser (θ ∘ Fin.castSucc) j).toLinearMap := by
  refine LinearMap.ext fun v ↦ ?_
  ext b
  have hslice : ∀ (d : Bool),
      registerSlice j.castSucc (Fin.snoc (α := fun _ ↦ Bool) (Fin.init b) d) v =
        registerSlice j (Fin.init b) (lastSlice d v) := by
    intro d
    ext a
    simp only [registerSlice_apply, lastSlice_apply]
    refine congrArg v.ofLp ?_
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Function.update_of_ne (Fin.castSucc_ne_last j).symm]
    · intro r
      by_cases hrj : r = j
      · subst hrj; simp
      · have hne : r.castSucc ≠ j.castSucc := fun h ↦ hrj (Fin.castSucc_injective _ h)
        simp [Function.update_of_ne hne, Function.update_of_ne hrj]
  change (reducedLocalDiffuser θ j.castSucc v).ofLp b =
    if b (Fin.last (k + 1)) = true then
      (reducedLocalDiffuser (θ ∘ Fin.castSucc) j (lastSlice true v)).ofLp (Fin.init b)
    else
      (reducedLocalDiffuser (θ ∘ Fin.castSucc) j (lastSlice false v)).ofLp (Fin.init b)
  rw [reducedLocalDiffuser_apply_ofLp, reducedLocalDiffuser_apply_ofLp,
    reducedLocalDiffuser_apply_ofLp]
  have hsnoc : Fin.snoc (Fin.init b) (b (Fin.last (k + 1))) = b := Fin.snoc_init_self b
  cases hb : b (Fin.last (k + 1))
  · simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
    have hreg :
        registerSlice j.castSucc b v = registerSlice j (Fin.init b) (lastSlice false v) := by
      rw [← hslice false, ← hb, hsnoc]
    rw [hreg]
    rfl
  · simp only [↓reduceIte, Function.comp_apply]
    have hreg :
        registerSlice j.castSucc b v = registerSlice j (Fin.init b) (lastSlice true v) := by
      rw [← hslice true, ← hb, hsnoc]
    rw [hreg]
    rfl

/-- Explicit action of the outermost local diffuser `S_{k+1}` on a vector via its `true`/`false`
last-register slices:
- `lastSlice true (S v) = -cos(2α) • v_t + sin(2α) • v_f`
- `lastSlice false (S v) = sin(2α) • v_t + cos(2α) • v_f`. -/
public theorem lastSlice_reducedLocalDiffuser_last (θ : Fin (k + 2) → ℝ)
    (v : EuclideanSpace ℂ (Fin (k + 2) → Bool)) :
    let α := θ (Fin.last (k + 1))
    lastSlice true (reducedLocalDiffuser θ (Fin.last (k + 1)) v) =
      (-(Real.cos (2 * α) : ℂ)) • lastSlice true v +
        (Real.sin (2 * α) : ℂ) • lastSlice false v ∧
    lastSlice false (reducedLocalDiffuser θ (Fin.last (k + 1)) v) =
      (Real.sin (2 * α) : ℂ) • lastSlice true v +
        (Real.cos (2 * α) : ℂ) • lastSlice false v := by
  intro α
  have hslice_eq : ∀ (b : Fin (k + 1) → Bool) (d e : Bool),
      (registerSlice (Fin.last (k + 1)) (Fin.snoc (α := fun _ ↦ Bool) b d) v).ofLp e =
        (lastSlice e v).ofLp b := by
    intro b d e
    simp only [registerSlice_apply, lastSlice_apply]
    have hupd : Function.update (Fin.snoc (α := fun _ ↦ Bool) b d) (Fin.last (k + 1)) e =
        Fin.snoc (α := fun _ ↦ Bool) b e := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro r; simp
    rw [hupd]
  constructor <;> ext b
  · rw [lastSlice_apply, reducedLocalDiffuser_apply_ofLp, Fin.snoc_last,
      (reflection_qubitState_apply α _).1, hslice_eq b true true, hslice_eq b true false]
    simp
  · rw [lastSlice_apply, reducedLocalDiffuser_apply_ofLp, Fin.snoc_last,
      (reflection_qubitState_apply α _).2, hslice_eq b false true, hslice_eq b false false]
    simp

/-- Slice action of the `+1` projection `P_S = (1 + S_{k+1}) / 2` of the outermost diffuser. -/
public theorem lastSlice_projS (θ : Fin (k + 2) → ℝ) (w : EuclideanSpace ℂ (Fin (k + 2) → Bool)) :
    let α := θ (Fin.last (k + 1))
    let s : ℂ := (Real.sin α : ℂ)
    let c : ℂ := (Real.cos α : ℂ)
    let PS : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) :=
      ((1 / 2 : ℂ)) • (1 + (reducedLocalDiffuser θ (Fin.last (k + 1))).toLinearMap)
    lastSlice true (PS w) = (s ^ 2) • lastSlice true w + (s * c) • lastSlice false w ∧
    lastSlice false (PS w) = (s * c) • lastSlice true w + (c ^ 2) • lastSlice false w := by
  intro α s c PS
  have hS := lastSlice_reducedLocalDiffuser_last θ w
  have hcos2 : (Real.cos (2 * α) : ℂ) = c ^ 2 - s ^ 2 := by
    dsimp only [s, c]; exact_mod_cast Real.cos_two_mul' α
  have hsin2 : (Real.sin (2 * α) : ℂ) = 2 * s * c := by
    dsimp only [s, c]; exact_mod_cast Real.sin_two_mul α
  have hsc : s ^ 2 + c ^ 2 = 1 := by dsimp only [s, c]; exact_mod_cast Real.sin_sq_add_cos_sq α
  constructor
  · ext b
    change ((1 / 2 : ℂ) * ((lastSlice true w).ofLp b +
        (lastSlice true (reducedLocalDiffuser θ (Fin.last (k + 1)) w)).ofLp b)) = _
    rw [hS.1, hcos2, hsin2]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -(1 / 2 : ℂ) * (lastSlice true w).ofLp b * hsc
  · ext b
    change ((1 / 2 : ℂ) * ((lastSlice false w).ofLp b +
        (lastSlice false (reducedLocalDiffuser θ (Fin.last (k + 1)) w)).ofLp b)) = _
    rw [hS.2, hcos2, hsin2]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -(1 / 2 : ℂ) * (lastSlice false w).ofLp b * hsc

/-- Slice action of the `-1` projection `P_S^⊥ = (1 - S_{k+1}) / 2` of the outermost diffuser. -/
public theorem lastSlice_projSPerp (θ : Fin (k + 2) → ℝ)
    (w : EuclideanSpace ℂ (Fin (k + 2) → Bool)) :
    let α := θ (Fin.last (k + 1))
    let s : ℂ := (Real.sin α : ℂ)
    let c : ℂ := (Real.cos α : ℂ)
    let PSPerp : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) :=
      ((1 / 2 : ℂ)) • (1 - (reducedLocalDiffuser θ (Fin.last (k + 1))).toLinearMap)
    lastSlice true (PSPerp w) = (c ^ 2) • lastSlice true w - (s * c) • lastSlice false w ∧
    lastSlice false (PSPerp w) = -(s * c) • lastSlice true w + (s ^ 2) • lastSlice false w := by
  intro α s c PSPerp
  have hS := lastSlice_reducedLocalDiffuser_last θ w
  have hcos2 : (Real.cos (2 * α) : ℂ) = c ^ 2 - s ^ 2 := by
    dsimp only [s, c]; exact_mod_cast Real.cos_two_mul' α
  have hsin2 : (Real.sin (2 * α) : ℂ) = 2 * s * c := by
    dsimp only [s, c]; exact_mod_cast Real.sin_two_mul α
  have hsc : s ^ 2 + c ^ 2 = 1 := by dsimp only [s, c]; exact_mod_cast Real.sin_sq_add_cos_sq α
  constructor
  · ext b
    change ((1 / 2 : ℂ) * ((lastSlice true w).ofLp b -
        (lastSlice true (reducedLocalDiffuser θ (Fin.last (k + 1)) w)).ofLp b)) = _
    rw [hS.1, hcos2, hsin2]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -(1 / 2 : ℂ) * (lastSlice true w).ofLp b * hsc
  · ext b
    change ((1 / 2 : ℂ) * ((lastSlice false w).ofLp b -
        (lastSlice false (reducedLocalDiffuser θ (Fin.last (k + 1)) w)).ofLp b)) = _
    rw [hS.2, hcos2, hsin2]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -(1 / 2 : ℂ) * (lastSlice false w).ofLp b * hsc

/-- Sandwich of a block operator `blockLastOp P Q` between `P_S = (1 + S_{k+1}) / 2` reduces to
the diagonal block `blockLastOp (s² P + c² Q) (s² P + c² Q) * P_S`. -/
public theorem projS_blockLastOp_projS (θ : Fin (k + 2) → ℝ)
    (P Q : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))) :
    let α := θ (Fin.last (k + 1))
    let s : ℂ := (Real.sin α : ℂ)
    let c : ℂ := (Real.cos α : ℂ)
    let PS : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) :=
      ((1 / 2 : ℂ)) • (1 + (reducedLocalDiffuser θ (Fin.last (k + 1))).toLinearMap)
    PS * blockLastOp P Q * PS =
      blockLastOp ((s ^ 2) • P + (c ^ 2) • Q) ((s ^ 2) • P + (c ^ 2) • Q) * PS := by
  intro α s c PS
  refine LinearMap.ext fun v ↦ ?_
  have hcheck : ∀ d : Bool,
      lastSlice d ((PS * blockLastOp P Q * PS) v) =
        lastSlice d ((blockLastOp ((s ^ 2) • P + (c ^ 2) • Q)
          ((s ^ 2) • P + (c ^ 2) • Q) * PS) v) := by
    intro d
    simp only [mul_apply_eq_comp]
    cases d
    · rw [(lastSlice_projS θ _).2, lastSlice_blockLastOp_true, lastSlice_blockLastOp_false,
        lastSlice_blockLastOp_false, (lastSlice_projS θ v).1, (lastSlice_projS θ v).2]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul]
      ext b
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · rw [(lastSlice_projS θ _).1, lastSlice_blockLastOp_true, lastSlice_blockLastOp_false,
        lastSlice_blockLastOp_true, (lastSlice_projS θ v).1, (lastSlice_projS θ v).2]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul]
      ext b
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  ext b
  have hsnoc : Fin.snoc (Fin.init b) (b (Fin.last (k + 1))) = b := Fin.snoc_init_self b
  have hb := congrArg (fun w : EuclideanSpace ℂ (Fin (k + 1) → Bool) ↦ w.ofLp (Fin.init b))
    (hcheck (b (Fin.last (k + 1))))
  simpa only [lastSlice_apply, hsnoc] using hb

/-- Complementary sandwich of `blockLastOp P Q` between `P_S^⊥ = (1 - S_{k+1}) / 2` reduces to
`blockLastOp (c² P + s² Q) (c² P + s² Q) * P_S^⊥`. -/
public theorem projSPerp_blockLastOp_projSPerp (θ : Fin (k + 2) → ℝ)
    (P Q : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))) :
    let α := θ (Fin.last (k + 1))
    let s : ℂ := (Real.sin α : ℂ)
    let c : ℂ := (Real.cos α : ℂ)
    let PSPerp : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) :=
      ((1 / 2 : ℂ)) • (1 - (reducedLocalDiffuser θ (Fin.last (k + 1))).toLinearMap)
    PSPerp * blockLastOp P Q * PSPerp =
      blockLastOp ((c ^ 2) • P + (s ^ 2) • Q) ((c ^ 2) • P + (s ^ 2) • Q) * PSPerp := by
  intro α s c PSPerp
  refine LinearMap.ext fun v ↦ ?_
  have hcheck : ∀ d : Bool,
      lastSlice d ((PSPerp * blockLastOp P Q * PSPerp) v) =
        lastSlice d ((blockLastOp ((c ^ 2) • P + (s ^ 2) • Q)
          ((c ^ 2) • P + (s ^ 2) • Q) * PSPerp) v) := by
    intro d
    simp only [mul_apply_eq_comp]
    cases d
    · rw [(lastSlice_projSPerp θ _).2, lastSlice_blockLastOp_true, lastSlice_blockLastOp_false,
        lastSlice_blockLastOp_false, (lastSlice_projSPerp θ v).1, (lastSlice_projSPerp θ v).2]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      ext b
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · rw [(lastSlice_projSPerp θ _).1, lastSlice_blockLastOp_true, lastSlice_blockLastOp_false,
        lastSlice_blockLastOp_true, (lastSlice_projSPerp θ v).1, (lastSlice_projSPerp θ v).2]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      ext b
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  ext b
  have hsnoc : Fin.snoc (Fin.init b) (b (Fin.last (k + 1))) = b := Fin.snoc_init_self b
  have hb := congrArg (fun w : EuclideanSpace ℂ (Fin (k + 1) → Bool) ↦ w.ofLp (Fin.init b))
    (hcheck (b (Fin.last (k + 1))))
  simpa only [lastSlice_apply, hsnoc] using hb

/-- A diagonal block operator `blockLastOp X X` commutes with the outermost local diffuser
`S_{k+1}`. -/
public theorem blockLastOp_diag_comm_lastDiffuser (θ : Fin (k + 2) → ℝ)
    (X : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))) :
    blockLastOp X X * (reducedLocalDiffuser θ (Fin.last (k + 1))).toLinearMap =
      (reducedLocalDiffuser θ (Fin.last (k + 1))).toLinearMap * blockLastOp X X := by
  refine LinearMap.ext fun v ↦ ?_
  have hcheck : ∀ d : Bool,
      lastSlice d ((blockLastOp X X * (reducedLocalDiffuser θ (Fin.last (k + 1))).toLinearMap) v) =
        lastSlice d (((reducedLocalDiffuser θ (Fin.last (k + 1))).toLinearMap *
          blockLastOp X X) v) := by
    intro d
    simp only [mul_apply_eq_comp, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    have h1 := lastSlice_reducedLocalDiffuser_last θ v
    have h2 := lastSlice_reducedLocalDiffuser_last θ (blockLastOp X X v)
    cases d
    · rw [lastSlice_blockLastOp_false, h1.2, h2.2, lastSlice_blockLastOp_true,
        lastSlice_blockLastOp_false, map_add, map_smul, map_smul]
    · rw [lastSlice_blockLastOp_true, h1.1, h2.1, lastSlice_blockLastOp_true,
        lastSlice_blockLastOp_false, map_add, map_smul, map_smul]
  ext b
  have hsnoc : Fin.snoc (Fin.init b) (b (Fin.last (k + 1))) = b := Fin.snoc_init_self b
  have hb := congrArg (fun w : EuclideanSpace ℂ (Fin (k + 1) → Bool) ↦ w.ofLp (Fin.init b))
    (hcheck (b (Fin.last (k + 1))))
  simpa only [lastSlice_apply, hsnoc] using hb

/-- Symmetrized power inversion for involutive `LinearIsometryEquiv`s. -/
public theorem linearIsometryEquiv_pow_symm_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A B : E ≃ₗᵢ[ℂ] E) (hA : A.symm = A) (hB : B.symm = B) (n : ℕ) :
    ((A * B) ^ n).symm = (B * A) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
      rw [pow_succ, ← LinearIsometryEquiv.inv_def, mul_inv_rev,
        LinearIsometryEquiv.inv_def, LinearIsometryEquiv.inv_def, ih,
        ← LinearIsometryEquiv.inv_def, mul_inv_rev, LinearIsometryEquiv.inv_def,
        LinearIsometryEquiv.inv_def, hA, hB, pow_succ']

/-- `toLinearMap` commutes with natural-number powers of `LinearIsometryEquiv`. -/
public theorem linearIsometryEquiv_toLinearMap_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U : E ≃ₗᵢ[ℂ] E) (n : ℕ) :
    (U ^ n).toLinearMap = U.toLinearMap ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      rfl

/-- Block-diagonal decomposition of `reducedRecursiveReflection` across the outermost qubit:
on `d = true`, it acts as the `(k + 1)`-register reflection; on `d = false`, it acts as the
identity for `r = 0` and as the inner diffuser `S_{r-1}` for `r ≥ 1`. -/
public theorem reducedRecursiveReflection_blockLast (θ : Fin (k + 2) → ℝ) (ts : Fin (k + 2) → ℕ) :
    ∀ (r : ℕ) (hr : r ≤ k + 1),
      (reducedRecursiveReflection θ ts r (Nat.lt_succ_of_le hr)).toLinearMap =
        blockLastOp
          (if hlt : r < k + 1 then
            (reducedRecursiveReflection (θ ∘ Fin.castSucc) (ts ∘ Fin.castSucc) r hlt).toLinearMap
          else
            let Wk := (reducedRecursiveReflection (θ ∘ Fin.castSucc) (ts ∘ Fin.castSucc) k
              (Nat.lt_succ_self k)).toLinearMap
            let Sk := (reducedLocalDiffuser (θ ∘ Fin.castSucc) (Fin.last k)).toLinearMap
            (Wk * Sk) ^ (ts (Fin.castSucc (Fin.last k))) * Sk *
              (Sk * Wk) ^ (ts (Fin.castSucc (Fin.last k))))
          (match r with
          | 0 => 1
          | r' + 1 =>
              (reducedLocalDiffuser (θ ∘ Fin.castSucc)
                ⟨r', Nat.lt_of_succ_le hr⟩).toLinearMap) := by
  intro r
  induction r with
  | zero =>
      intro hr
      simp only [reducedRecursiveReflection_zero, Nat.zero_lt_succ, ↓reduceDIte]
      exact reducedOracle_blockLast
  | succ r ih =>
      intro hr
      have hr' : r < k + 1 := Nat.lt_of_succ_le hr
      have hrle : r ≤ k + 1 := Nat.le_of_lt hr'
      have hW := ih hrle
      simp only [hr', ↓reduceDIte] at hW
      have hS := reducedLocalDiffuser_castSucc_blockLast θ ⟨r, hr'⟩
      let Wprev :=
        (reducedRecursiveReflection (θ ∘ Fin.castSucc) (ts ∘ Fin.castSucc) r hr').toLinearMap
      let Sprev := (reducedLocalDiffuser (θ ∘ Fin.castSucc) ⟨r, hr'⟩).toLinearMap
      let Bprev : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) :=
        match r with
        | 0 => 1
        | r' + 1 =>
            (reducedLocalDiffuser (θ ∘ Fin.castSucc) ⟨r', Nat.lt_of_succ_le hrle⟩).toLinearMap
      have hBS_comm : Bprev * Sprev = Sprev * Bprev := by
        cases r with
        | zero => simp [Bprev]
        | succ r' =>
            have hne : (⟨r', Nat.lt_of_succ_le hrle⟩ : Fin (k + 1)) ≠ ⟨r' + 1, hr'⟩ := by
              intro heq
              have hval : r' = r' + 1 := congrArg Fin.val heq
              omega
            have hcomm := reducedLocalDiffuser_comm (θ ∘ Fin.castSucc) hne
            exact congrArg (fun f : _ ≃ₗᵢ[ℂ] _ ↦ f.toLinearMap) hcomm
      have hB_sq : Bprev * Bprev = 1 := by
        cases r with
        | zero => simp [Bprev]
        | succ r' =>
            refine LinearMap.ext fun v ↦ ?_
            change (reducedLocalDiffuser (θ ∘ Fin.castSucc) ⟨r', Nat.lt_of_succ_le hrle⟩
              (reducedLocalDiffuser (θ ∘ Fin.castSucc) ⟨r', Nat.lt_of_succ_le hrle⟩ v)) = v
            have hsym := reducedLocalDiffuser_symm (θ ∘ Fin.castSucc) ⟨r', Nat.lt_of_succ_le hrle⟩
            simpa [hsym] using
              (reducedLocalDiffuser (θ ∘ Fin.castSucc)
                ⟨r', Nat.lt_of_succ_le hrle⟩).symm_apply_apply v
      have hS_sq : Sprev * Sprev = 1 := by
        refine LinearMap.ext fun v ↦ ?_
        have hsym := reducedLocalDiffuser_symm (θ ∘ Fin.castSucc) ⟨r, hr'⟩
        simpa [Sprev, hsym] using
          (reducedLocalDiffuser (θ ∘ Fin.castSucc) ⟨r, hr'⟩).symm_apply_apply v
      have hBconj : (Bprev * Sprev) ^ (ts ⟨r, Nat.lt_succ_of_le hrle⟩) * Sprev *
          (Sprev * Bprev) ^ (ts ⟨r, Nat.lt_succ_of_le hrle⟩) = Sprev := by
        have hBS_pow : ∀ n : ℕ, (Bprev * Sprev) ^ n * Sprev * (Sprev * Bprev) ^ n = Sprev := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
              calc (Bprev * Sprev) ^ (n + 1) * Sprev * (Sprev * Bprev) ^ (n + 1)
                  = (Bprev * Sprev) * ((Bprev * Sprev) ^ n * Sprev * (Sprev * Bprev) ^ n) *
                      (Sprev * Bprev) := by
                    rw [pow_succ', pow_succ]; simp only [mul_assoc]
                _ = (Bprev * Sprev) * Sprev * (Sprev * Bprev) := by rw [ihn]
                _ = Bprev * (Sprev * Sprev) * Sprev * Bprev := by simp only [mul_assoc]
                _ = Bprev * Sprev * Bprev := by rw [hS_sq, mul_one]
                _ = Sprev * (Bprev * Bprev) := by rw [hBS_comm, mul_assoc]
                _ = Sprev := by rw [hB_sq, mul_one]
        exact hBS_pow _
      have hW' : (reducedRecursiveReflection θ ts r (Nat.lt_succ_of_le hrle)).toLinearMap =
          blockLastOp Wprev Bprev := by
        cases r <;> exact hW
      have hstep : (reducedRecursiveReflection θ ts (r + 1) (Nat.lt_succ_of_le hr)).toLinearMap =
          blockLastOp
            ((Wprev * Sprev) ^ (ts ⟨r, Nat.lt_succ_of_le hrle⟩) * Sprev *
              (Sprev * Wprev) ^ (ts ⟨r, Nat.lt_succ_of_le hrle⟩))
            Sprev := by
        rw [reducedRecursiveReflection_succ]
        rw [linearIsometryEquiv_pow_symm_eq _ _
          (reducedRecursiveReflection_symm θ ts r _) (reducedLocalDiffuser_symm θ _)]
        have hlm : ∀ (U V : EuclideanSpace ℂ (Fin (k + 2) → Bool) ≃ₗᵢ[ℂ]
            EuclideanSpace ℂ (Fin (k + 2) → Bool)),
            (U * V).toLinearMap = U.toLinearMap * V.toLinearMap := fun _ _ ↦ rfl
        rw [hlm, hlm, linearIsometryEquiv_toLinearMap_pow, linearIsometryEquiv_toLinearMap_pow,
          hlm, hlm]
        have hS' : (reducedLocalDiffuser θ ⟨r, Nat.lt_succ_of_le hrle⟩).toLinearMap =
            blockLastOp Sprev Sprev := hS
        rw [hW', hS', blockLastOp_mul, blockLastOp_mul, blockLastOp_pow, blockLastOp_pow,
          blockLastOp_mul, blockLastOp_mul, hBconj]
      rw [hstep]
      by_cases hlt : r + 1 < k + 1
      · simp only [hlt, ↓reduceDIte]
        congr 1
        rw [reducedRecursiveReflection_succ]
        rw [linearIsometryEquiv_pow_symm_eq _ _
          (reducedRecursiveReflection_symm (θ ∘ Fin.castSucc) (ts ∘ Fin.castSucc) r hr')
          (reducedLocalDiffuser_symm (θ ∘ Fin.castSucc) ⟨r, hr'⟩)]
        have hlm : ∀ (U V : EuclideanSpace ℂ (Fin (k + 1) → Bool) ≃ₗᵢ[ℂ]
            EuclideanSpace ℂ (Fin (k + 1) → Bool)),
            (U * V).toLinearMap = U.toLinearMap * V.toLinearMap := fun _ _ ↦ rfl
        rw [hlm, hlm, linearIsometryEquiv_toLinearMap_pow, linearIsometryEquiv_toLinearMap_pow,
          hlm, hlm]
        rfl
      · have hrk : r = k := by omega
        subst hrk
        simp only [lt_self_iff_false, ↓reduceDIte]
        rfl

end BlockLast

/-! ### Recursive angle bounds -/

section AngleBounds

/-- For `θ i ∈ (0, π / 4)`, every recursive angle `γ_k` lies in `[0, π / 4)` and satisfies
`sin (2 * γ_{k+1}) = |sin (2 * t_k * γ_k)| * sin (2 * θ_{k+1})`. -/
public theorem recursiveAngle_bounds {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Ioo 0 (Real.pi / 4)) (ts : Fin m → ℕ) :
    ∀ (k : ℕ) (hk : k < m),
      recursiveAngle θ ts k hk ∈ Set.Ico 0 (Real.pi / 4) ∧
      (∀ (hk1 : k + 1 < m),
        Real.sin (2 * recursiveAngle θ ts (k + 1) hk1) =
          |Real.sin (2 * (ts ⟨k, hk⟩ : ℝ) * recursiveAngle θ ts k hk)| *
            Real.sin (2 * θ ⟨k + 1, hk1⟩)) := by
  intro k hk
  have hsin_lt_one : ∀ i : Fin m, Real.sin (2 * θ i) ∈ Set.Ioo 0 1 := by
    intro i
    have hi := hθ i
    refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [hi.1]) (by linarith [hi.2, Real.pi_pos]),
      ?_⟩
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hi.1, Real.pi_pos]) le_rfl
      (by linarith [hi.2])
  have hmem : ∀ (j : ℕ) (hj : j < m), recursiveAngle θ ts j hj ∈ Set.Ico 0 (Real.pi / 4) := by
    intro j
    cases j with
    | zero =>
        intro hj
        rw [recursiveAngle_zero]
        exact ⟨le_of_lt (hθ ⟨0, hj⟩).1, (hθ ⟨0, hj⟩).2⟩
    | succ j =>
        intro hj
        have hs := hsin_lt_one ⟨j + 1, hj⟩
        have habs_le : |Real.sin (2 * (ts ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ) *
            recursiveAngle θ ts j (Nat.lt_of_succ_lt hj))| ≤ 1 := Real.abs_sin_le_one _
        have hprod_nonneg : 0 ≤ |Real.sin (2 * (ts ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ) *
            recursiveAngle θ ts j (Nat.lt_of_succ_lt hj))| * Real.sin (2 * θ ⟨j + 1, hj⟩) :=
          mul_nonneg (abs_nonneg _) (le_of_lt hs.1)
        have hprod_lt : |Real.sin (2 * (ts ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ) *
            recursiveAngle θ ts j (Nat.lt_of_succ_lt hj))| * Real.sin (2 * θ ⟨j + 1, hj⟩) < 1 := by
          calc _ ≤ 1 * Real.sin (2 * θ ⟨j + 1, hj⟩) :=
                mul_le_mul_of_nonneg_right habs_le (le_of_lt hs.1)
            _ = Real.sin (2 * θ ⟨j + 1, hj⟩) := one_mul _
            _ < 1 := hs.2
        rw [recursiveAngle_succ]
        refine ⟨?_, ?_⟩
        · have ha := Real.arcsin_nonneg.2 hprod_nonneg
          linarith
        · have ha : Real.arcsin (|Real.sin (2 * (ts ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ) *
              recursiveAngle θ ts j (Nat.lt_of_succ_lt hj))| * Real.sin (2 * θ ⟨j + 1, hj⟩)) <
              Real.pi / 2 := by
            rw [← Real.arcsin_one]
            exact Real.arcsin_lt_arcsin (by linarith) hprod_lt le_rfl
          linarith
  refine ⟨hmem k hk, fun hk1 ↦ ?_⟩
  have hs := hsin_lt_one ⟨k + 1, hk1⟩
  have habs_le : |Real.sin (2 * (ts ⟨k, hk⟩ : ℝ) * recursiveAngle θ ts k hk)| ≤ 1 :=
    Real.abs_sin_le_one _
  have hprod_nonneg : 0 ≤ |Real.sin (2 * (ts ⟨k, hk⟩ : ℝ) * recursiveAngle θ ts k hk)| *
      Real.sin (2 * θ ⟨k + 1, hk1⟩) := mul_nonneg (abs_nonneg _) (le_of_lt hs.1)
  have hprod_le : |Real.sin (2 * (ts ⟨k, hk⟩ : ℝ) * recursiveAngle θ ts k hk)| *
      Real.sin (2 * θ ⟨k + 1, hk1⟩) ≤ 1 := by
    calc _ ≤ 1 * Real.sin (2 * θ ⟨k + 1, hk1⟩) :=
          mul_le_mul_of_nonneg_right habs_le (le_of_lt hs.1)
      _ = Real.sin (2 * θ ⟨k + 1, hk1⟩) := one_mul _
      _ ≤ 1 := le_of_lt hs.2
  rw [recursiveAngle_succ]
  have h2 : 2 * ((1 / 2 : ℝ) * Real.arcsin (|Real.sin (2 * (ts ⟨k, hk⟩ : ℝ) *
      recursiveAngle θ ts k hk)| * Real.sin (2 * θ ⟨k + 1, hk1⟩))) =
      Real.arcsin (|Real.sin (2 * (ts ⟨k, hk⟩ : ℝ) * recursiveAngle θ ts k hk)| *
        Real.sin (2 * θ ⟨k + 1, hk1⟩)) := by ring
  rw [h2, Real.sin_arcsin (by linarith) hprod_le]

/-- For fixed intermediate amplification `ts = fun _ ↦ 1` (`main.tex:189`), `sin (2 * γ_k)`
equals the exact product `∏_{j ≤ k} sin (2 * θ_j)`. -/
public theorem sin_two_recursiveAngle_ones {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Ioo 0 (Real.pi / 4)) :
    ∀ (k : ℕ) (hk : k < m),
      Real.sin (2 * recursiveAngle θ (fun _ ↦ 1) k hk) =
        ∏ j : Fin (k + 1), Real.sin (2 * θ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
  intro k
  induction k with
  | zero =>
      intro hk
      simp [recursiveAngle_zero]
  | succ k ih =>
      intro hk
      have hk' := Nat.lt_of_succ_lt hk
      have hrec := (recursiveAngle_bounds hθ (fun _ ↦ 1) k hk').2 hk
      have hmem := (recursiveAngle_bounds hθ (fun _ ↦ 1) k hk').1
      have hsin_nonneg : 0 ≤ Real.sin (2 * recursiveAngle θ (fun _ ↦ 1) k hk') :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hmem.1])
          (by linarith [hmem.2, Real.pi_pos])
      rw [hrec]
      simp only [Nat.cast_one, mul_one]
      rw [abs_of_nonneg hsin_nonneg, ih hk']
      symm
      rw [Fin.prod_univ_castSucc]
      rfl

/-- For fixed intermediate amplification `ts = fun _ ↦ 1` and `θ i ∈ (0, π / 4)`, every `γ_k`
lies strictly in `(0, π / 4)`. -/
public theorem recursiveAngle_ones_pos {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Ioo 0 (Real.pi / 4)) (k : ℕ) (hk : k < m) :
    0 < recursiveAngle θ (fun _ ↦ 1) k hk := by
  have hmem := (recursiveAngle_bounds hθ (fun _ ↦ 1) k hk).1
  have hsin : 0 < Real.sin (2 * recursiveAngle θ (fun _ ↦ 1) k hk) := by
    rw [sin_two_recursiveAngle_ones hθ k hk]
    refine Finset.prod_pos fun j _ ↦ ?_
    have hj := hθ ⟨j.1, lt_of_lt_of_le j.2 hk⟩
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hj.1]) (by linarith [hj.2, Real.pi_pos])
  by_contra hle
  push Not at hle
  have h0 : recursiveAngle θ (fun _ ↦ 1) k hk = 0 := le_antisymm hle hmem.1
  rw [h0, mul_zero, Real.sin_zero] at hsin
  exact lt_irrefl 0 hsin

/-- `recursiveAngle` restricted to the first `k + 1` registers agrees with the ambient
`(k + 2)`-register recursion at indices `≤ k`. -/
public theorem recursiveAngle_castSucc {k : ℕ} (θ : Fin (k + 2) → ℝ) (ts : Fin (k + 2) → ℕ) :
    ∀ (r : ℕ) (hr : r < k + 1),
      recursiveAngle (θ ∘ Fin.castSucc) (ts ∘ Fin.castSucc) r hr =
        recursiveAngle θ ts r (Nat.lt_succ_of_lt hr) := by
  intro r
  induction r with
  | zero => intro _; simp [recursiveAngle_zero]
  | succ r ih =>
      intro hr
      rw [recursiveAngle_succ, recursiveAngle_succ, ih (Nat.lt_of_succ_lt hr)]
      rfl

end AngleBounds

end Papers.arxiv_2604_15435
