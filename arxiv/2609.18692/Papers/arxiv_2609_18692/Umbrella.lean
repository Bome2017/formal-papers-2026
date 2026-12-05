module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Vinciguerra, "An Operator Approach
   to Register Programs for Catalytic Computing", arXiv:2609.18692,
   https://arxiv.org/abs/2609.18692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18692.FormalIntegration
public import Papers.arxiv_2609_18692.RegisterProgram
public import Papers.arxiv_2609_18692.WidthTwo
public import Papers.arxiv_2609_18692.Operators
public import Papers.arxiv_2609_18692.LowerBounds
public import Papers.arxiv_2609_18692.FourDerivations
public import Papers.arxiv_2609_18692.CenteredCoords
public import Papers.arxiv_2609_18692.TransgressionKernel
public import Papers.arxiv_2609_18692.Transgression
public import Papers.arxiv_2609_18692.TransgressionUniqueAux
public import Papers.arxiv_2609_18692.TransgressionUniqueKernel
public import Papers.arxiv_2609_18692.TransgressionUnique
public import Papers.arxiv_2609_18692.FourCallPower
public import Papers.arxiv_2609_18692.SequentialPowering
public import Papers.arxiv_2609_18692.CatalyticStreaming
public import Papers.arxiv_2609_18692.MatrixProgram
public import Papers.arxiv_2609_18692.MatrixLift
public import Papers.arxiv_2609_18692.MatrixPowering
import Mathlib.FieldTheory.Finite.Basic

/-!
# An Operator Approach to Register Programs for Catalytic Computing

Top-level umbrella module re-exporting the Lean 4 formalization of Antoine Vinciguerra's paper
*"An Operator Approach to Register Programs for Catalytic Computing"* (`arXiv:2609.18692`),
followed by private intended-domain non-vacuity checks.
-/

namespace Papers.arxiv_2609_18692

section IntendedDomainWitnesses

/-- Intended-domain witness for **Theorem 2.3** (`uniform_four_call_power`) over `ℚ` with `r = 3`
(`X ^ 5 ∈ RP_ℚ^pass(3, 4)`). -/
example : InRPPass ℚ 3 4 (Polynomial.X ^ 5) :=
  uniform_four_call_power (K := ℚ) (r := 3) (by omega)
    (Or.inl (ringChar.eq_zero))

/-- Intended-domain witness for **Theorem 2.3** over the prime field `ZMod 7` with `r = 3`
(`2 * 3 - 1 = 5 < 7`). -/
example : InRPPass (ZMod 7) 3 4 (Polynomial.X ^ 5) :=
  let h : [Fact (Nat.Prime 7)] → InRPPass (ZMod 7) 3 4 (Polynomial.X ^ 5) :=
    uniform_four_call_power (K := ZMod 7) (r := 3) (by omega)
      (Or.inr (by rw [ZMod.ringChar_zmod_n]; omega))
  @h ⟨by decide⟩

/-- Intended-domain witness for **Theorem 3.5** (`width_two_frontier`) over `ℚ` with `t = 4`. -/
example : DPass ℚ 2 4 = (3 : ℕ) :=
  width_two_frontier (K := ℚ) (t := 4) (by omega)

/-- Intended-domain witness for **Lemma 4.3** (`transgression_exists_unique`) over `ℚ` with
`a = 2`. -/
example : ∃! p : MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ,
    p.1 ∈ potentialSpace ℚ 2 (by omega) ∧ p.2 ∈ potentialSpace ℚ 2 (by omega) ∧
    T_map ℚ (by omega) p.1 p.2 = (MvPolynomial.C Polynomial.X) ^ 5 :=
  transgression_exists_unique (K := ℚ) (a := 2) (by omega)

/-- Intended-domain witness for **Corollary 4.3.1** (`four_call_sequential_powering`) over `ℚ`
with `r = 3` and `N = 5`. -/
example : ∃ q : ℕ,
    (q : ℝ) ≤ 4 * ((5 : ℕ) : ℝ) * (5 : ℝ) ^ (Real.log 4 / Real.log ((5 : ℕ) : ℝ)) ∧
    InRPPass ℚ 4 q (Polynomial.X ^ 5) :=
  four_call_sequential_powering (K := ℚ) (r := 3) (N := 5) (by omega) (by omega)
    (Or.inl (ringChar.eq_zero))

/-- Intended-domain witness for **Corollary 5.1.1** (`catalytic_frequency_moments`) on concrete
parameters `D = 3`, `r = 3`, `n = 4`, `m = 5`, evaluated on the concrete stream `[0, 1, 0, 2, 0]`
whose 3rd frequency moment is `3^3 + 1^3 + 1^3 = 29`. -/
example : ∃ (p q : ℕ) (σ_c σ_r : Type) (M : CatalyticMultiPass σ_c σ_r (Fin 4) ℕ),
    Nat.Prime p ∧ M.IsCatalyticallyClean q ∧
    (∀ c₀ : σ_c, M.run q c₀ [0, 1, 0, 2, 0] =
      Cslib.Streaming.freqMoment 3 ([0, 1, 0, 2, 0] : List (Fin 4))) := by
  obtain ⟨p, q, σ_c, σ_r, M, hp, _, _, hclean, hrun, _, _⟩ :=
    catalytic_frequency_moments (D := 3) (r := 3) (n := 4) (m := 5) (by omega) (by omega)
  exact ⟨p, q, σ_c, σ_r, M, hp, hclean, fun c₀ => hrun c₀ [0, 1, 0, 2, 0] (by decide)⟩

/-- Intended-domain witness for **Corollary 4.3.2** (`catalytic_matrix_powering_four_call`) for
`2 × 2` rational matrices with `r = 2` (`A ↦ A ^ 3` in `4` calls). -/
example : ∃ (outBlock : Fin 2 × Fin 2 ↪ Fin 8) (P : MatrixRegProg ℚ 2 8),
    P.IsPassive outBlock ∧ P.inputCount ≤ 4 ∧
    P.CleanlyComputes outBlock (fun A => A ^ 3) := by
  have h := catalytic_matrix_powering_four_call (K := ℚ) (r := 2) (m := 2) (by omega)
    (Or.inl (ringChar.eq_zero))
  have hs : 2 ^ 2 + (2 ^ 2 + 2 - 1).choose (2 - 1) - 1 = 8 := by decide
  have hd : 2 * 2 - 1 = 3 := by decide
  exact hs ▸ hd ▸ h

/-- Intended-domain witness for **Theorem 5.2** (`catalytic_matrix_powering`) for `2 × 2` matrices
over `ZMod 7` with `r = 2`, `N = 5` (`δ = 3`, `Nat.log 3 5 + 1 = 2 < 7`). -/
example : ∃ (outBlock : Fin 2 × Fin 2 ↪ Fin 12) (P : MatrixRegProg (ZMod 7) 2 12),
    P.IsPassive outBlock ∧
    (P.inputCount : ℝ) ≤ 4 * (3 : ℝ) * (5 : ℝ) ^ (Real.log 4 / Real.log (3 : ℝ)) ∧
    P.CleanlyComputes outBlock (fun A => A ^ 5) := by
  have hlog : Nat.log 3 5 = 1 := by
    refine le_antisymm ?_ ?_
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by decide))
    · exact Nat.le_log_of_pow_le (by omega) (by decide)
  have hp : max (2 * 2 - 1) (Nat.log (2 * 2 - 1) 5 + 1) < 7 := by
    rw [show 2 * 2 - 1 = 3 by omega, hlog]; omega
  have h := @catalytic_matrix_powering 2 5 2 7 ⟨by decide⟩ (by omega) (by omega) hp
  have hs : 2 * 2 ^ 2 + (2 ^ 2 + 2 - 1).choose (2 - 1) - 1 = 12 := by decide
  have h' : ∃ (outBlock : Fin 2 × Fin 2 ↪ Fin 12) (P : MatrixRegProg (ZMod 7) 2 12),
      P.IsPassive outBlock ∧
      (P.inputCount : ℝ) ≤
        4 * ((2 * 2 - 1 : ℕ) : ℝ) *
          ((5 : ℕ) : ℝ) ^ (Real.log 4 / Real.log ((2 * 2 - 1 : ℕ) : ℝ)) ∧
      P.CleanlyComputes outBlock (fun A => A ^ 5) := hs ▸ h
  simpa [show (2 * 2 - 1 : ℕ) = 3 by decide] using h'

end IntendedDomainWitnesses

end Papers.arxiv_2609_18692
