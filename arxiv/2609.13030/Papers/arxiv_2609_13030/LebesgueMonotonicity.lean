module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, P. -C. Hang, "Equal-Phase
   Monotonicity for Weighted Jacobi-Radau Functions and Jacobi Lebesgue Constants",
   arXiv:2609.13030, https://arxiv.org/abs/2609.13030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_13030/README.md.
-/

public import Papers.arxiv_2609_13030.EqualPhaseComparison
public import Papers.arxiv_2609_13030.Lebesgue

/-!
# Endpoint and Global Monotonicity of Jacobi Lebesgue Constants and Qu–Wong Corollary

Formalizes the strict monotonicity theorems of Section 5 (`\ref{sec:lebesgue}`) of K. Castillo
and P.-C. Hang, *Equal-Phase Monotonicity for Weighted Jacobi--Radau Functions and Jacobi Lebesgue
Constants* (`arXiv:2609.13030`):

* Endpoint monotonicity (`\ref{thm:endpoint-monotonicity}`): `endpointLebesgue_strictMono`.
* Global monotonicity for `(0, β)` and `(γ, 0)` (`\ref{thm:global-monotonicity}`):
  `jacobiLebesgueConst_zero_left_strictMono`, `jacobiLebesgueConst_zero_right_strictMono`.
* Qu–Wong corollary for Legendre Lebesgue constants (`JacobiLebesgue.tex`, Section 5):
  `legendreLebesgueConst_strictMono`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13030

open Finset Real Set

section LebesgueMonotonicity

/-- **Endpoint monotonicity** (`\ref{thm:endpoint-monotonicity}`):
for `-1 / 3 ≤ β`, the endpoint Jacobi Lebesgue constants `ℓ_n^{(β)} = λ_n^{(0, β)}(1)` are
strictly increasing in `n : ℕ`. -/
theorem endpointLebesgue_strictMono {β : ℝ} (hβ : -1 / 3 ≤ β) :
    StrictMono (endpointLebesgue β) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [endpointLebesgue_eq_total_variation hβ n, endpointLebesgue_eq_total_variation hβ (n + 1)]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [hIcc, Finset.sum_insert hnotmem]
  have hsum_le : ∑ k ∈ Finset.Icc 1 n, |jacobiRadau β (n + 1) (radauExtremum β (n + 1) k)| ≤
      ∑ k ∈ Finset.Icc 1 n, |jacobiRadau β (n + 2) (radauExtremum β (n + 2) k)| := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact (abs_jacobiRadau_radauExtremum_succ_gt hβ (by omega : 2 ≤ n + 1) hk.1
      (by omega : k ≤ n + 1 - 1)).le
  have hlast_pos : 0 < |jacobiRadau β (n + 2) (radauExtremum β (n + 2) (n + 1))| := by
    rw [abs_jacobiRadau_radauExtremum hβ (by omega : 1 ≤ n + 1) (by omega : n + 1 ≤ n + 2 - 1),
      ← equalPhaseAmp_def]
    refine equalPhaseAmp_pos hβ (by omega : 1 ≤ n + 2) ⟨by positivity, ?_⟩
    rw [pruferTerminalPhase_def]
    have : ((n + 1 : ℕ) : ℝ) + 1 ≤ ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show n + 1 + 1 ≤ n + 2 by omega)
    nlinarith [Real.pi_pos]
  linarith

/-- **Global Jacobi Lebesgue constants (`(0, β)` case)** (`\ref{thm:global-monotonicity}`):
for `-1 / 3 ≤ β ≤ 0`, the Lebesgue constants `Λ_n^{(0, β)}` are strictly increasing in `n : ℕ`. -/
theorem jacobiLebesgueConst_zero_left_strictMono {β : ℝ} (hβ1 : -1 / 3 ≤ β) (hβ2 : β ≤ 0) :
    StrictMono (jacobiLebesgueConst 0 β) := by
  intro m n hmn
  rw [jacobiLebesgueConst_zero_left_eq_endpoint (by linarith) hβ2 m,
    jacobiLebesgueConst_zero_left_eq_endpoint (by linarith) hβ2 n]
  exact endpointLebesgue_strictMono hβ1 hmn

/-- **Global Jacobi Lebesgue constants (`(γ, 0)` case)** (`\ref{thm:global-monotonicity}`):
for `-1 / 3 ≤ γ ≤ 0`, the Lebesgue constants `Λ_n^{(γ, 0)}` are strictly increasing in `n : ℕ`. -/
theorem jacobiLebesgueConst_zero_right_strictMono {γ : ℝ} (hγ1 : -1 / 3 ≤ γ) (hγ2 : γ ≤ 0) :
    StrictMono (fun n ↦ jacobiLebesgueConst γ 0 n) := by
  intro m n hmn
  dsimp only
  rw [jacobiLebesgueConst_zero_right_eq_zero_left (by linarith) m,
    jacobiLebesgueConst_zero_right_eq_zero_left (by linarith) n]
  exact jacobiLebesgueConst_zero_left_strictMono hγ1 hγ2 hmn

/-- **Qu–Wong corollary** (unlabeled corollary in Section 5 of `JacobiLebesgue.tex`):
the Legendre Lebesgue constants `L_n = Λ_n^{(0, 0)}` satisfy `L_{n+1} > L_n` for all `n ≥ 0`. -/
theorem legendreLebesgueConst_strictMono :
    StrictMono legendreLebesgueConst :=
  jacobiLebesgueConst_zero_left_strictMono (by norm_num) (le_refl 0)

end LebesgueMonotonicity

end Papers.arxiv_2609_13030
