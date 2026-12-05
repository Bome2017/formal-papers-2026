module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjiao Zhu, Xianchao Xiu, Yongyang Xiong,
   Wanquan Liu, "An Alternating Minimization Algorithm for Federated Sparse Orthogonal
   Nonnegative Matrix Factorization", arXiv:2610.21455 (v1), https://arxiv.org/abs/2610.21455.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21455.DriftAndLyapunov
public import Papers.arxiv_2610_21455.BasisDescent

/-!
# Lyapunov Constants and Master Descent Inequality

Formalizes the sufficient parameter regime (`\eqref{final_parameter_conditions}`), Lyapunov descent
and residual-coupling coefficients (`c1`–`c5`, `b1`–`b4`, `L3_minPos`, `kappa`), strict positivity
and scaling bounds on `c1`–`c5`, the one-round global `V`-descent inequality
(`one_round_V_descent_step2`), and the master Lyapunov descent recursion (`master_lyapunov_descent`)
for Algorithm 2 of *An Alternating Minimization Algorithm for Federated Sparse Orthogonal
Nonnegative Matrix Factorization* (`arXiv:2610.21455v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.21455».Alg2ParamConditions`,
  `Papers.«arxiv-2610.21455».hasBoundedAnalysisProxSubgrad_of_trajectory`.
- `Papers.«arxiv-2610.21455».FedSONMFSeq.c1`–`c5`, `L3_minPos`, `b1`–`b4`, `kappa`, `resU`,
  `resCombined`, `lyapunovInf`, `cumAvgResidual`, `normAvgResidual`.
- `Papers.«arxiv-2610.21455».quarter_ηTilde_lt_c1`, `c1_le_half_ηTilde`, `c1_pos`,
  `half_inv_ηTilde_lt_c2`, `c2_pos`, `c3_lb_of_alg2ParamConditions`, `c3_pos`, `c5_pos`.
- `Papers.«arxiv-2610.21455».one_round_V_descent_step2`,
  `Papers.«arxiv-2610.21455».master_lyapunov_descent_full`,
  `Papers.«arxiv-2610.21455».master_lyapunov_descent`,
  `Papers.«arxiv-2610.21455».sum_lyapunov_descent_le`.

## Source correspondence

Read against `JOTA.tex` (`arXiv:2610.21455v1`, Section 3.4
`\eqref{final_parameter_conditions}`, `\eqref{proof_V_descent_start}`,
`\eqref{proof_before_absorption}`, `\eqref{masterLyapunovdescent}`, and Section 4.2 normalized
average residual). See `README.md#formalization-notes` for notes on Assumption 3
(`HasBoundedProxSubgrad` vs. virtual proximal evaluations in Appendix A.1) and nonzero client
data matrices (`L_{3,a} > 0` and `L_{3,i} > 0`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_21455

section ParameterConditionsAndConstants

/-- Sufficient step-size and proximal-regularization parameter conditions
(`L_{1,a} = max_p L_{1,p}`, `L_{3,a} = max_p L_{3,p}`). -/
def Alg2ParamConditions {m : ℕ} [NeZero m] {d : Fin m → ℕ} {r n : ℕ}
    (seq : FedSONMFSeq m d r n) (L₁ : Fin m → ℝ) : Prop :=
  0 < seq.ηTilde ∧
    seq.ηTilde ≤ 1 / (10 * L2) ∧
    (3 / 2 : ℝ) ≤ seq.ηg ∧
    max (72 * (seq.τ : ℝ) * seq.ηTilde * FedSONMFSeq.L1_max L₁ ^ 2)
      (max (8 * seq.L3_max ^ 2 *
          (seq.ηTilde * (((seq.τ : ℝ) + 1) / 2 + 12 * L2 ^ 2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 3) +
            (2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) +
              48 * seq.α ^ 4 * (seq.τ : ℝ) ^ 5 * L2 ^ 2) / seq.ηTilde))
        (8 * Real.sqrt 3 * seq.L3_max * FedSONMFSeq.L1_max L₁ * seq.α * (seq.τ : ℝ) ^ 2)) < seq.ρ₁

/-- Definitional expansion of `Alg2ParamConditions`. -/
theorem alg2ParamConditions_iff {m : ℕ} [NeZero m] {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {L₁ : Fin m → ℝ} :
    Alg2ParamConditions seq L₁ ↔
      0 < seq.ηTilde ∧
        seq.ηTilde ≤ 1 / (10 * L2) ∧
        (3 / 2 : ℝ) ≤ seq.ηg ∧
        max (72 * (seq.τ : ℝ) * seq.ηTilde * FedSONMFSeq.L1_max L₁ ^ 2)
          (max (8 * seq.L3_max ^ 2 *
              (seq.ηTilde *
                (((seq.τ : ℝ) + 1) / 2 + 12 * L2 ^ 2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 3) +
                (2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) +
                  48 * seq.α ^ 4 * (seq.τ : ℝ) ^ 5 * L2 ^ 2) / seq.ηTilde))
            (8 * Real.sqrt 3 * seq.L3_max * FedSONMFSeq.L1_max L₁ * seq.α * (seq.τ : ℝ) ^ 2)) <
          seq.ρ₁ := Iff.rfl

/-- Along any trajectory satisfying `IsAlg2Trajectory` and `Alg2ParamConditions`, the virtual
pre-proximal inputs `V^s - ηTilde • H^s` and `V^s - ((k + 1) α) • H^s` are entrywise nonnegative,
so `HasBoundedAnalysisProxSubgrad seq seq.chBound` holds unconditionally with
`seq.chBound = max 1 (√r * seq.μ)`. -/
theorem hasBoundedAnalysisProxSubgrad_of_trajectory {m : ℕ} [NeZero m] {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {L₁ : Fin m → ℝ}
    (htraj : IsAlg2Trajectory seq) (hparam : Alg2ParamConditions seq L₁) :
    HasBoundedAnalysisProxSubgrad seq seq.chBound := by
  rcases alg2ParamConditions_iff.1 hparam with ⟨_, hη_le, hηg_ge, _⟩
  have h2η : 2 * seq.ηTilde ≤ 1 := by
    rw [L2_eq] at hη_le; linarith
  have h2ατ : 2 * (seq.α * (seq.τ : ℝ)) ≤ 1 := by
    have hατ_nn : 0 ≤ seq.α * (seq.τ : ℝ) := mul_nonneg htraj.α_pos.le (Nat.cast_nonneg _)
    have hατ_le : seq.α * (seq.τ : ℝ) ≤ (2 / 3 : ℝ) * seq.ηTilde := by
      rw [seq.ηTilde_def]; nlinarith
    linarith
  exact hasBoundedAnalysisProxSubgrad_of_step_le htraj h2η h2ατ

namespace FedSONMFSeq

variable {m : ℕ} [NeZero m] {d : Fin m → ℕ} {r n : ℕ} (seq : FedSONMFSeq m d r n)

/-- Global `V`-stationarity Lyapunov descent coefficient `c_1`. -/
def c1 (L₁ : Fin m → ℝ) : ℝ :=
  seq.ηTilde * (1 / 2 - L2 * seq.ηTilde - 6 * L2 ^ 2 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2) -
    24 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 / seq.ηTilde -
    12 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁

/-- Definitional formula for `FedSONMFSeq.c1`. -/
theorem c1_def (L₁ : Fin m → ℝ) :
    seq.c1 L₁ =
      seq.ηTilde * (1 / 2 - L2 * seq.ηTilde - 6 * L2 ^ 2 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2) -
        24 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 / seq.ηTilde -
        12 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ := (rfl)

/-- Drift-discrepancy Lyapunov descent coefficient `c_2`. -/
def c2 (L₁ : Fin m → ℝ) : ℝ :=
  seq.ηTilde⁻¹ - 6 * seq.ηTilde * L2 ^ 2 -
    24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2 / seq.ηTilde -
    12 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁

/-- Definitional formula for `FedSONMFSeq.c2`. -/
theorem c2_def (L₁ : Fin m → ℝ) :
    seq.c2 L₁ =
      seq.ηTilde⁻¹ - 6 * seq.ηTilde * L2 ^ 2 -
        24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2 / seq.ηTilde -
        12 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ := (rfl)

/-- Weighted basis-step Lyapunov descent coefficient `c_3`. -/
def c3 (L₁ : Fin m → ℝ) : ℝ :=
  seq.ρ₁ / (4 * seq.L3_max ^ 2) -
    seq.ηTilde * (((seq.τ : ℝ) + 1) / 2 + 12 * L2 ^ 2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 3) -
    (2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) +
      48 * seq.α ^ 4 * (seq.τ : ℝ) ^ 5 * L2 ^ 2) / seq.ηTilde -
    24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁

/-- Definitional formula for `FedSONMFSeq.c3`. -/
theorem c3_def (L₁ : Fin m → ℝ) :
    seq.c3 L₁ =
      seq.ρ₁ / (4 * seq.L3_max ^ 2) -
        seq.ηTilde * (((seq.τ : ℝ) + 1) / 2 + 12 * L2 ^ 2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 3) -
        (2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) +
          48 * seq.α ^ 4 * (seq.τ : ℝ) ^ 5 * L2 ^ 2) / seq.ηTilde -
        24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ := (rfl)

/-- Subgradient-noise error coefficient `c_4`. -/
def c4 (L₁ : Fin m → ℝ) : ℝ :=
  24 * seq.ηTilde * L2 ^ 2 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2 +
    96 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 / seq.ηTilde +
    48 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁

/-- Definitional formula for `FedSONMFSeq.c4`. -/
theorem c4_def (L₁ : Fin m → ℝ) :
    seq.c4 L₁ =
      24 * seq.ηTilde * L2 ^ 2 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2 +
        96 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 / seq.ηTilde +
        48 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ := (rfl)

/-- Global step-norm Lyapunov descent coefficient `c_5`. -/
def c5 (L₁ : Fin m → ℝ) : ℝ :=
  (1 - 4 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2) / (2 * seq.ηTilde) -
    L2 / 2 - 2 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁

/-- Definitional formula for `FedSONMFSeq.c5`. -/
theorem c5_def (L₁ : Fin m → ℝ) :
    seq.c5 L₁ =
      (1 - 4 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2) / (2 * seq.ηTilde) -
        L2 / 2 - 2 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ := (rfl)

/-- Minimum positive client `U`-gradient Lipschitz constant `min_{p : X_p ≠ 0} (2 ‖X_p‖_F)`
(equal to `seq.L3_min` whenever every client matrix `seq.X p` is nonzero, and `1` if all client
matrices vanish). -/
def L3_minPos : ℝ :=
  let nz := Finset.univ.filter fun p : Fin m ↦ seq.X p ≠ 0
  if h : nz.Nonempty then nz.inf' h fun p ↦ localUGradLip (seq.X p) else 1

omit [NeZero m] in
/-- Strict positivity `0 < seq.L3_minPos` for all client data configurations. -/
theorem L3_minPos_pos : 0 < seq.L3_minPos := by
  dsimp [L3_minPos]
  split_ifs with h
  · exact (Finset.lt_inf'_iff h).2 fun p hp ↦ localUGradLip_pos (Finset.mem_filter.1 hp).2
  · exact zero_lt_one

omit [NeZero m] in
/-- Lower bound `seq.L3_minPos ≤ localUGradLip (seq.X p)` for every nonzero client `seq.X p ≠ 0`.
-/
theorem L3_minPos_le {p : Fin m} (hp : seq.X p ≠ 0) :
    seq.L3_minPos ≤ localUGradLip (seq.X p) := by
  dsimp [L3_minPos]
  split_ifs with h
  · exact Finset.inf'_le (fun q ↦ localUGradLip (seq.X q))
      (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩)
  · exact absurd ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩⟩ h

/-- When every client matrix `seq.X p` is nonzero, `seq.L3_minPos = seq.L3_min`. -/
theorem L3_minPos_eq_L3_min (hX : ∀ p, seq.X p ≠ 0) :
    seq.L3_minPos = seq.L3_min := by
  refine le_antisymm ?_ ?_
  · rw [seq.L3_min_def, Finset.le_inf'_iff]
    intro p _
    exact seq.L3_minPos_le (hX p)
  · dsimp [L3_minPos]
    split_ifs with h
    · rw [Finset.le_inf'_iff]
      intro p _
      exact seq.L3_min_le p
    · exact absurd ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ 0, hX 0⟩⟩ h

/-- Local basis residual noise constant `b_1 = 48 τ^3 α^2 L_{1,a}^2`. -/
def b1 (L₁ : Fin m → ℝ) : ℝ :=
  48 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2

/-- Definitional formula for `FedSONMFSeq.b1`. -/
theorem b1_def (L₁ : Fin m → ℝ) :
    seq.b1 L₁ = 48 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 := (rfl)

/-- Local basis residual coefficient `b_2 = 12 τ^3 α^2 L_{1,a}^2`. -/
def b2 (L₁ : Fin m → ℝ) : ℝ :=
  12 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2

/-- Definitional formula for `FedSONMFSeq.b2`. -/
theorem b2_def (L₁ : Fin m → ℝ) :
    seq.b2 L₁ = 12 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 := (rfl)

/-- Local basis residual coefficient `b_3 = 12 τ L_{1,a}^2`. -/
def b3 (L₁ : Fin m → ℝ) : ℝ :=
  12 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2

/-- Definitional formula for `FedSONMFSeq.b3`. -/
theorem b3_def (L₁ : Fin m → ℝ) :
    seq.b3 L₁ = 12 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 := (rfl)

/-- Local basis residual coefficient `b_4 = 24 α^2 τ^4 L_{1,a}^2 + 2 ρ_1^2 / L_{3,i}^2`
(evaluated with `L3_minPos`, which coincides with `L3_min` whenever `∀ p, seq.X p ≠ 0`). -/
def b4 (L₁ : Fin m → ℝ) : ℝ :=
  24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * FedSONMFSeq.L1_max L₁ ^ 2 +
    2 * seq.ρ₁ ^ 2 / seq.L3_minPos ^ 2

/-- Definitional formula for `FedSONMFSeq.b4`. -/
theorem b4_def (L₁ : Fin m → ℝ) :
    seq.b4 L₁ =
      24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * FedSONMFSeq.L1_max L₁ ^ 2 +
        2 * seq.ρ₁ ^ 2 / seq.L3_minPos ^ 2 := (rfl)

/-- Formula for `FedSONMFSeq.b4` in terms of `seq.L3_min` when all client matrices are nonzero. -/
theorem b4_eq_of_X_ne_zero (hX : ∀ p, seq.X p ≠ 0) (L₁ : Fin m → ℝ) :
    seq.b4 L₁ =
      24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * FedSONMFSeq.L1_max L₁ ^ 2 +
        2 * seq.ρ₁ ^ 2 / seq.L3_min ^ 2 := by
  rw [b4_def, seq.L3_minPos_eq_L3_min hX]

/-- Ratio constant `κ = max {b_2 / c_1, b_3 / c_2, b_4 / c_3}`. -/
def kappa (L₁ : Fin m → ℝ) : ℝ :=
  max (seq.b2 L₁ / seq.c1 L₁) (max (seq.b3 L₁ / seq.c2 L₁) (seq.b4 L₁ / seq.c3 L₁))

/-- Definitional formula for `FedSONMFSeq.kappa`. -/
theorem kappa_def (L₁ : Fin m → ℝ) :
    seq.kappa L₁ =
      max (seq.b2 L₁ / seq.c1 L₁) (max (seq.b3 L₁ / seq.c2 L₁) (seq.b4 L₁ / seq.c3 L₁)) := (rfl)

end FedSONMFSeq

namespace FedSONMFSeq

variable {m : ℕ} {d : Fin m → ℕ} {r n : ℕ} (seq : FedSONMFSeq m d r n)

/-- Client-averaged local basis stationarity residual `R_U^s = m⁻¹ ∑_p r_p^{s, τ}`
at the end of communication round `s` (evaluated at local step index `k = τ - 1`). -/
def resU (s : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ p : Fin m, seq.localUResidual p s (seq.τ - 1)

/-- Definitional formula for `FedSONMFSeq.resU`. -/
theorem resU_def (s : ℕ) :
    seq.resU s = (m : ℝ)⁻¹ * ∑ p : Fin m, seq.localUResidual p s (seq.τ - 1) := (rfl)

/-- `0 ≤ seq.resU s`. -/
theorem resU_nonneg (s : ℕ) : 0 ≤ seq.resU s := by
  rw [resU_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun p _ ↦ localUResidual_nonneg seq p s (seq.τ - 1))

/-- Combined stationarity residual `R^s = R_V^s + R_U^s`. -/
def resCombined (s : ℕ) : ℝ :=
  seq.resV s + seq.resU s

/-- Definitional formula for `FedSONMFSeq.resCombined`. -/
theorem resCombined_def (s : ℕ) :
    seq.resCombined s = seq.resV s + seq.resU s := (rfl)

/-- `0 ≤ seq.resCombined s`. -/
theorem resCombined_nonneg (s : ℕ) : 0 ≤ seq.resCombined s :=
  add_nonneg (seq.resV_nonneg s) (seq.resU_nonneg s)

/-- Infimum `\underline{Φ} = \inf_{s ≥ 1} Φ^s` of the Lyapunov sequence across all valid
communication rounds `s ≥ 1`. -/
def lyapunovInf : ℝ :=
  ⨅ s : {s : ℕ // 1 ≤ s}, seq.lyapunov s.1

/-- Definitional formula for `FedSONMFSeq.lyapunovInf`. -/
theorem lyapunovInf_def :
    seq.lyapunovInf = ⨅ s : {s : ℕ // 1 ≤ s}, seq.lyapunov s.1 := (rfl)

/-- Lower bound `0 ≤ seq.lyapunovInf` along any trajectory satisfying `IsAlg2Trajectory`. -/
theorem lyapunovInf_nonneg (htraj : IsAlg2Trajectory seq) : 0 ≤ seq.lyapunovInf := by
  rw [lyapunovInf_def]
  exact le_ciInf fun s ↦ seq.lyapunov_nonneg htraj s.2

/-- For every valid communication round `1 ≤ s`, `seq.lyapunovInf ≤ seq.lyapunov s`. -/
theorem lyapunovInf_le (htraj : IsAlg2Trajectory seq) {s : ℕ} (hs : 1 ≤ s) :
    seq.lyapunovInf ≤ seq.lyapunov s := by
  rw [lyapunovInf_def]
  have hbdd : BddBelow (Set.range fun t : {t : ℕ // 1 ≤ t} ↦ seq.lyapunov t.1) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact seq.lyapunov_nonneg htraj t.2⟩
  exact ciInf_le hbdd ⟨s, hs⟩

/-- Cumulative average combined residual `\overline{R}^s = s⁻¹ ∑_{t=1}^s R^t`. -/
def cumAvgResidual (s : ℕ) : ℝ :=
  (s : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 s, seq.resCombined t

/-- Definitional formula for `FedSONMFSeq.cumAvgResidual`. -/
theorem cumAvgResidual_def (s : ℕ) :
    seq.cumAvgResidual s = (s : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 s, seq.resCombined t := (rfl)

/-- Normalized average stationarity residual `\widehat{R}^s = \overline{R}^s / \max(R^1, ε)`. -/
def normAvgResidual (ε : ℝ) (s : ℕ) : ℝ :=
  seq.cumAvgResidual s / max (seq.resCombined 1) ε

/-- Definitional formula for `FedSONMFSeq.normAvgResidual`. -/
theorem normAvgResidual_def (ε : ℝ) (s : ℕ) :
    seq.normAvgResidual ε s = seq.cumAvgResidual s / max (seq.resCombined 1) ε := (rfl)

/-- Initial identity `cumAvgResidual 1 = resCombined 1`. -/
theorem cumAvgResidual_one : seq.cumAvgResidual 1 = seq.resCombined 1 := by
  simp [cumAvgResidual_def]

/-- Nonnegativity of `normAvgResidual ε s` whenever `0 < ε`. -/
theorem normAvgResidual_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℕ) :
    0 ≤ seq.normAvgResidual ε s := by
  rw [normAvgResidual_def, cumAvgResidual_def]
  refine div_nonneg ?_ (lt_of_lt_of_le hε (le_max_right _ _)).le
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg s))
    (Finset.sum_nonneg fun t _ ↦ seq.resCombined_nonneg t)

end FedSONMFSeq

section PositivityOfConstants

variable {m : ℕ} [NeZero m] {d : Fin m → ℕ} {r n : ℕ} {seq : FedSONMFSeq m d r n}
variable {L₁ : Fin m → ℝ}

/-- Under `Alg2ParamConditions`, `seq.ηTilde ≤ seq.ηg / (√20 * L2)`, discharging the local-drift
step-size bound. -/
theorem ηTilde_le_drift_threshold (hparam : Alg2ParamConditions seq L₁) :
    seq.ηTilde ≤ seq.ηg / (Real.sqrt 20 * L2) := by
  rcases hparam with ⟨_, hη_le, hηg_ge, _⟩
  have hL2 : 0 < L2 := L2_pos
  have hsq20 : Real.sqrt 20 ≤ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsq20_pos : 0 < Real.sqrt 20 := Real.sqrt_pos.2 (by norm_num)
  have hden1 : 0 < 10 * L2 := by positivity
  have hden2 : 0 < Real.sqrt 20 * L2 := by positivity
  calc seq.ηTilde
      ≤ 1 / (10 * L2) := hη_le
    _ ≤ seq.ηg / (Real.sqrt 20 * L2) := by
        rw [div_le_div_iff₀ hden1 hden2]
        have h1 : Real.sqrt 20 * L2 ≤ 5 * L2 := mul_le_mul_of_nonneg_right hsq20 hL2.le
        have h2 : (15 : ℝ) * L2 ≤ seq.ηg * (10 * L2) := by nlinarith
        nlinarith

private lemma alpha_tau_le_two_thirds_ηTilde (htraj : IsAlg2Trajectory seq)
    (hparam : Alg2ParamConditions seq L₁) :
    seq.α * (seq.τ : ℝ) ≤ (2 / 3 : ℝ) * seq.ηTilde := by
  have hηg_ge : (3 / 2 : ℝ) ≤ seq.ηg := hparam.2.2.1
  have hηg_pos : 0 < seq.ηg := htraj.ηg_pos
  have hατ_nn : 0 ≤ seq.α * (seq.τ : ℝ) := by
    have := htraj.α_pos.le; positivity
  rw [seq.ηTilde_def]
  nlinarith

private lemma L2_mul_ηTilde_le (hparam : Alg2ParamConditions seq L₁) :
    L2 * seq.ηTilde ≤ 1 / 10 := by
  have hL2 : 0 < L2 := L2_pos
  have hle := hparam.2.1
  have hden : 0 < 10 * L2 := by positivity
  have hmul := (le_div_iff₀ hden).1 hle
  linarith

private lemma alpha_tau_L2_le (htraj : IsAlg2Trajectory seq)
    (hparam : Alg2ParamConditions seq L₁) :
    seq.α * (seq.τ : ℝ) * L2 ≤ 1 / 15 := by
  have hL2 : 0 < L2 := L2_pos
  have h1 := alpha_tau_le_two_thirds_ηTilde htraj hparam
  have h2 := L2_mul_ηTilde_le hparam
  nlinarith

private lemma tau_ηTilde_L1_div_ρ₁_lt (htraj : IsAlg2Trajectory seq)
    (hparam : Alg2ParamConditions seq L₁) :
    (seq.τ : ℝ) * seq.ηTilde * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ < 1 / 72 := by
  have hρ₁ : 0 < seq.ρ₁ := htraj.ρ₁_pos
  have h1 : 72 * (seq.τ : ℝ) * seq.ηTilde * FedSONMFSeq.L1_max L₁ ^ 2 < seq.ρ₁ :=
    lt_of_le_of_lt (le_max_left _ _) hparam.2.2.2
  rw [div_lt_div_iff₀ hρ₁ (by norm_num)]
  linarith

/-- Strict lower bound `seq.ηTilde / 4 < seq.c1 L₁` under `Alg2ParamConditions` (hence `0 < c1`).
-/
theorem quarter_ηTilde_lt_c1 (htraj : IsAlg2Trajectory seq)
    (hparam : Alg2ParamConditions seq L₁) :
    seq.ηTilde / 4 < seq.c1 L₁ := by
  have hη : 0 < seq.ηTilde := htraj.ηTilde_pos
  have hα : 0 < seq.α := htraj.α_pos
  have hτ : (0 : ℝ) < seq.τ := Nat.cast_pos.2 htraj.tau_pos
  have hρ₁ : 0 < seq.ρ₁ := htraj.ρ₁_pos
  have hL2 : 0 < L2 := L2_pos
  have hατ := alpha_tau_le_two_thirds_ηTilde htraj hparam
  have hL2η := L2_mul_ηTilde_le hparam
  have hατL2 := alpha_tau_L2_le htraj hparam
  have hL1ρ := tau_ηTilde_L1_div_ρ₁_lt htraj hparam
  have hterm1 : (seq.α * (seq.τ : ℝ) * L2) ^ 2 ≤ (1 / 15 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hατL2 2
  have hterm2 : 24 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 / seq.ηTilde ≤
      seq.ηTilde * (32 / 675 : ℝ) := by
    have hsq1 : (seq.α * (seq.τ : ℝ)) ^ 2 ≤ ((2 / 3 : ℝ) * seq.ηTilde) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hατ 2
    have hprod : (seq.α * (seq.τ : ℝ)) ^ 2 * (seq.α * (seq.τ : ℝ) * L2) ^ 2 ≤
        ((2 / 3 : ℝ) * seq.ηTilde) ^ 2 * (1 / 15 : ℝ) ^ 2 :=
      mul_le_mul hsq1 hterm1 (sq_nonneg _) (sq_nonneg _)
    have hnum : 24 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 ≤ seq.ηTilde ^ 2 * (32 / 675 : ℝ) := by
      nlinarith
    rw [div_le_iff₀ hη]
    nlinarith
  have hterm3 : 12 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ ≤
      seq.ηTilde * (2 / 27 : ℝ) := by
    have hsq : (seq.α * (seq.τ : ℝ)) ^ 2 ≤ (4 / 9 : ℝ) * seq.ηTilde ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hατ 2
      linarith
    have h1 : 12 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ =
        12 * (seq.α * (seq.τ : ℝ)) ^ 2 *
          ((seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁) := by ring
    have h2 : (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ ≤ (72 * seq.ηTilde)⁻¹ := by
      have hdiv := hL1ρ.le
      rw [div_le_iff₀ hρ₁] at hdiv
      rw [div_le_iff₀ hρ₁]
      have hmul := mul_le_mul_of_nonneg_left hdiv
        (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 72 * seq.ηTilde))
      have hleft : (72 * seq.ηTilde)⁻¹ * ((seq.τ : ℝ) * seq.ηTilde * FedSONMFSeq.L1_max L₁ ^ 2) =
          (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / 72 := by
        field_simp [hη.ne']
      have hright : (72 * seq.ηTilde)⁻¹ * (1 / 72 * seq.ρ₁) =
          (72 * seq.ηTilde)⁻¹ * seq.ρ₁ / 72 := by ring
      linarith
    rw [h1]
    have hfac_nn : 0 ≤ (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ := by positivity
    calc 12 * (seq.α * (seq.τ : ℝ)) ^ 2 *
            ((seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁)
        ≤ 12 * ((4 / 9 : ℝ) * seq.ηTilde ^ 2) * (72 * seq.ηTilde)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) h2 hfac_nn (by positivity)
      _ = seq.ηTilde * (2 / 27 : ℝ) := by field_simp [hη.ne']; ring
  rw [seq.c1_def]
  have hmain : (1 / 2 - L2 * seq.ηTilde - 6 * L2 ^ 2 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2) ≥
      1 / 2 - 1 / 10 - 6 * (1 / 15 : ℝ) ^ 2 := by
    have hsq_eq : 6 * L2 ^ 2 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2 =
        6 * (seq.α * (seq.τ : ℝ) * L2) ^ 2 := by ring
    linarith
  have hmul_main : seq.ηTilde * (1 / 2 - 1 / 10 - 6 * (1 / 15 : ℝ) ^ 2) ≤
      seq.ηTilde * (1 / 2 - L2 * seq.ηTilde - 6 * L2 ^ 2 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2) :=
    mul_le_mul_of_nonneg_left hmain hη.le
  nlinarith

/-- Upper bound `seq.c1 L₁ ≤ seq.ηTilde / 2` along any trajectory satisfying `IsAlg2Trajectory`
(completing `c_1 = Θ(\tilde{η})`). -/
theorem c1_le_half_ηTilde (htraj : IsAlg2Trajectory seq) :
    seq.c1 L₁ ≤ seq.ηTilde / 2 := by
  have hη : 0 ≤ seq.ηTilde := htraj.ηTilde_pos.le
  have hρ₁ : 0 ≤ seq.ρ₁ := htraj.ρ₁_pos.le
  have hL2 : 0 ≤ L2 := L2_pos.le
  rw [seq.c1_def]
  have h1 : 1 / 2 - L2 * seq.ηTilde - 6 * L2 ^ 2 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2 ≤ 1 / 2 := by
    have ha : 0 ≤ L2 * seq.ηTilde := mul_nonneg hL2 hη
    have hb : 0 ≤ 6 * L2 ^ 2 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2 := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_left h1 hη
  have h2 : 0 ≤ 24 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 / seq.ηTilde := by positivity
  have h3 : 0 ≤ 12 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ := by
    positivity
  linarith

/-- Positivity `0 < seq.c1 L₁` under `Alg2ParamConditions`. -/
theorem c1_pos (htraj : IsAlg2Trajectory seq) (hparam : Alg2ParamConditions seq L₁) :
    0 < seq.c1 L₁ :=
  lt_trans (by have := htraj.ηTilde_pos; positivity) (quarter_ηTilde_lt_c1 htraj hparam)

/-- Strict lower bound `seq.ηTilde⁻¹ / 2 < seq.c2 L₁` under `Alg2ParamConditions` (hence `0 < c2`).
-/
theorem half_inv_ηTilde_lt_c2 (htraj : IsAlg2Trajectory seq)
    (hparam : Alg2ParamConditions seq L₁) :
    seq.ηTilde⁻¹ / 2 < seq.c2 L₁ := by
  have hη : 0 < seq.ηTilde := htraj.ηTilde_pos
  have hL2 : 0 < L2 := L2_pos
  have hL2η := L2_mul_ηTilde_le hparam
  have hατL2 := alpha_tau_L2_le htraj hparam
  have hL1ρ := tau_ηTilde_L1_div_ρ₁_lt htraj hparam
  have h1 : 6 * (L2 * seq.ηTilde) ^ 2 ≤ 6 * (1 / 10 : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hL2η 2
    linarith
  have h2 : 24 * (seq.α * (seq.τ : ℝ) * L2) ^ 2 ≤ 24 * (1 / 15 : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by have := htraj.α_pos.le; positivity) hατL2 2
    linarith
  have hηc2 : seq.ηTilde * seq.c2 L₁ =
      1 - 6 * (L2 * seq.ηTilde) ^ 2 - 24 * (seq.α * (seq.τ : ℝ) * L2) ^ 2 -
        12 * ((seq.τ : ℝ) * seq.ηTilde * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁) := by
    rw [seq.c2_def]
    field_simp [hη.ne']
  have hgt : (1 / 2 : ℝ) < seq.ηTilde * seq.c2 L₁ := by
    rw [hηc2]
    linarith
  have hmul := mul_lt_mul_of_pos_left hgt (inv_pos.2 hη)
  rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at hmul
  linarith

/-- Positivity `0 < seq.c2 L₁` under `Alg2ParamConditions`. -/
theorem c2_pos (htraj : IsAlg2Trajectory seq) (hparam : Alg2ParamConditions seq L₁) :
    0 < seq.c2 L₁ :=
  lt_trans (by have := htraj.ηTilde_pos; positivity) (half_inv_ηTilde_lt_c2 htraj hparam)

/-- Unconditional quantitative lower bound `seq.ρ₁ / (16 * seq.L3_max ^ 2) ≤ seq.c3 L₁` under
`IsAlg2Trajectory`, `Alg2ParamConditions`, and `0 < seq.L3_max`. -/
theorem c3_lb_of_alg2ParamConditions (htraj : IsAlg2Trajectory seq)
    (hparam : Alg2ParamConditions seq L₁) (hL3 : 0 < seq.L3_max) :
    seq.ρ₁ / (16 * seq.L3_max ^ 2) ≤ seq.c3 L₁ := by
  have hη : 0 < seq.ηTilde := htraj.ηTilde_pos
  have hρ₁ : 0 < seq.ρ₁ := htraj.ρ₁_pos
  have hτ : (1 : ℝ) ≤ seq.τ := by exact_mod_cast htraj.tau_pos
  have hL3sq : 0 < seq.L3_max ^ 2 := sq_pos_of_pos hL3
  have hατ := alpha_tau_le_two_thirds_ηTilde htraj hparam
  have h1 : 72 * (seq.τ : ℝ) * seq.ηTilde * FedSONMFSeq.L1_max L₁ ^ 2 < seq.ρ₁ :=
    lt_of_le_of_lt (le_max_left _ _) hparam.2.2.2
  have h2 : 8 * seq.L3_max ^ 2 *
      (seq.ηTilde * (((seq.τ : ℝ) + 1) / 2 + 12 * L2 ^ 2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 3) +
        (2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) +
          48 * seq.α ^ 4 * (seq.τ : ℝ) ^ 5 * L2 ^ 2) / seq.ηTilde) < seq.ρ₁ :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hparam.2.2.2
  set mid := seq.ηTilde * (((seq.τ : ℝ) + 1) / 2 + 12 * L2 ^ 2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 3) +
      (2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) +
        48 * seq.α ^ 4 * (seq.τ : ℝ) ^ 5 * L2 ^ 2) / seq.ηTilde
  have hmid_lt : mid < seq.ρ₁ / (8 * seq.L3_max ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hmid_ge : (seq.τ : ℝ) * seq.ηTilde / 2 ≤ mid := by
    have hτ1 : 0 ≤ (seq.τ : ℝ) - 1 := sub_nonneg.2 hτ
    have hrest1 : 0 ≤ 12 * L2 ^ 2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 3 := by positivity
    have hrest2 : 0 ≤ (2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) +
        48 * seq.α ^ 4 * (seq.τ : ℝ) ^ 5 * L2 ^ 2) / seq.ηTilde := by positivity
    have hbase : (seq.τ : ℝ) * seq.ηTilde / 2 ≤ seq.ηTilde * (((seq.τ : ℝ) + 1) / 2) := by
      nlinarith
    have hprod : seq.ηTilde * (((seq.τ : ℝ) + 1) / 2) ≤
        seq.ηTilde * (((seq.τ : ℝ) + 1) / 2 + 12 * L2 ^ 2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) hη.le
    dsimp [mid]
    linarith
  have hlast_le :
      24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ ≤
        (4 / 27 : ℝ) * ((seq.τ : ℝ) * seq.ηTilde) := by
    have hsq : (seq.α * (seq.τ : ℝ)) ^ 2 ≤ (4 / 9 : ℝ) * seq.ηTilde ^ 2 := by
      have hnn : 0 ≤ seq.α * (seq.τ : ℝ) := mul_nonneg htraj.α_pos.le (Nat.cast_nonneg _)
      have hp := pow_le_pow_left₀ hnn hατ 2
      linarith
    have hmul1 : 24 * (seq.α * (seq.τ : ℝ)) ^ 2 *
        ((seq.τ : ℝ) ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2) ≤
        24 * ((4 / 9 : ℝ) * seq.ηTilde ^ 2) *
          ((seq.τ : ℝ) ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
    have hmul2 : (32 / 3 : ℝ) * seq.ηTilde * (seq.τ : ℝ) *
        ((seq.τ : ℝ) * seq.ηTilde * FedSONMFSeq.L1_max L₁ ^ 2) ≤
        (32 / 3 : ℝ) * seq.ηTilde * (seq.τ : ℝ) * (seq.ρ₁ / 72) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    rw [div_le_iff₀ hρ₁]
    linarith
  have hlast_mid :
      24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ ≤
        (8 / 27 : ℝ) * mid := by
    linarith
  rw [seq.c3_def, sub_sub (seq.ρ₁ / (4 * seq.L3_max ^ 2))]
  have hmid_def : seq.ηTilde * (((seq.τ : ℝ) + 1) / 2 + 12 * L2 ^ 2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 3) +
      (2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) +
        48 * seq.α ^ 4 * (seq.τ : ℝ) ^ 5 * L2 ^ 2) / seq.ηTilde = mid := rfl
  rw [hmid_def]
  have hdiv_eq : seq.ρ₁ / (4 * seq.L3_max ^ 2) = 4 * (seq.ρ₁ / (16 * seq.L3_max ^ 2)) := by ring
  have hdiv_eq2 : seq.ρ₁ / (8 * seq.L3_max ^ 2) = 2 * (seq.ρ₁ / (16 * seq.L3_max ^ 2)) := by ring
  have hpos_div : 0 < seq.ρ₁ / (16 * seq.L3_max ^ 2) := by positivity
  linarith

/-- Positivity `0 < seq.c3 L₁` under `Alg2ParamConditions` whenever `0 < seq.L3_max`. -/
theorem c3_pos (htraj : IsAlg2Trajectory seq) (hparam : Alg2ParamConditions seq L₁)
    (hL3 : 0 < seq.L3_max) :
    0 < seq.c3 L₁ := by
  have hρ₁ : 0 < seq.ρ₁ := htraj.ρ₁_pos
  have hL3sq : 0 < seq.L3_max ^ 2 := sq_pos_of_pos hL3
  exact lt_of_lt_of_le (by positivity) (c3_lb_of_alg2ParamConditions htraj hparam hL3)

/-- Positivity `0 < seq.c5 L₁` under `Alg2ParamConditions` (matching `\tilde{η} c_5 > 31 / 75`). -/
theorem c5_pos (htraj : IsAlg2Trajectory seq) (hparam : Alg2ParamConditions seq L₁) :
    0 < seq.c5 L₁ := by
  have hη : 0 < seq.ηTilde := htraj.ηTilde_pos
  have hL2 : 0 < L2 := L2_pos
  have hL2η := L2_mul_ηTilde_le hparam
  have hατL2 := alpha_tau_L2_le htraj hparam
  have hL1ρ := tau_ηTilde_L1_div_ρ₁_lt htraj hparam
  have hsq : (seq.α * (seq.τ : ℝ) * L2) ^ 2 ≤ (1 / 15 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by have := htraj.α_pos.le; positivity) hατL2 2
  have hηc5 : seq.ηTilde * seq.c5 L₁ =
      1 / 2 - 2 * (seq.α * (seq.τ : ℝ) * L2) ^ 2 - L2 * seq.ηTilde / 2 -
        2 * ((seq.τ : ℝ) * seq.ηTilde * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁) := by
    rw [seq.c5_def]
    field_simp [hη.ne']
    ring
  have hgt : (31 / 75 : ℝ) < seq.ηTilde * seq.c5 L₁ := by
    rw [hηc5]
    linarith
  exact (mul_pos_iff_of_pos_left hη).1 (lt_trans (by norm_num) hgt)

/-- Nonnegativity `0 ≤ seq.c4 L₁` along any trajectory satisfying `IsAlg2Trajectory`. -/
theorem c4_nonneg (htraj : IsAlg2Trajectory seq) : 0 ≤ seq.c4 L₁ := by
  rw [seq.c4_def]
  have hη := htraj.ηTilde_pos.le
  have hρ₁ := htraj.ρ₁_pos.le
  positivity

end PositivityOfConstants

end ParameterConditionsAndConstants

section MasterLyapunovDescent

/-- One-round descent of `globalObj` along the global `V`-update from `V^s` to `V^{s+1}` at fixed
basis matrices `{U_p^{s, 0}}`, proved by two applications of proximal comparison
(`inexactProximal_comparison_sparseNonnegReg`). -/
theorem one_round_V_descent_step2 {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} (htraj : IsAlg2Trajectory seq) {s : ℕ} (hs : 1 ≤ s) :
    globalObj seq.X seq.μ (fun p ↦ seq.U p s 0) (seq.V (s + 1)) -
      globalObj seq.X seq.μ (fun p ↦ seq.U p s 0) (seq.V s) ≤
        (L2 / 2 - 1 / (2 * seq.ηTilde)) * ‖seq.V (s + 1) - seq.V s‖ ^ 2 +
        (L2 - 1 / (2 * seq.ηTilde)) * ‖seq.Vtilde s - seq.V s‖ ^ 2 +
        (seq.ηTilde * L2 ^ 2 / ((m : ℝ) * (seq.τ : ℝ))) *
          ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2 +
        (seq.ηTilde / ((m : ℝ) * (seq.τ : ℝ))) *
          ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
            localUGradLip (seq.X p) ^ 2 * ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2 := by
  have hη : 0 < seq.ηTilde := htraj.ηTilde_pos
  have hη_ne : seq.ηTilde ≠ 0 := hη.ne'
  have hμ : 0 ≤ seq.μ := htraj.μ_pos.le
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 htraj.m_pos
  have hτ_pos : (0 : ℝ) < seq.τ := Nat.cast_pos.2 htraj.tau_pos
  have hU0_orth : ∀ p : Fin m, (seq.U p s 0).IsOrthonormalCols := fun p ↦
    (mem_orthogonalNonnegSet_iff.1 (htraj.U_mem p s 0 hs (Nat.zero_le _))).2
  have hdiff : ∀ V : Matrix (Fin r) (Fin n) ℝ,
      HasGradientAt (fun W ↦ avgLocalLoss seq.X (fun p ↦ seq.U p s 0) W)
        (gradVAvgLocalLoss seq.X (fun p ↦ seq.U p s 0) V) V := fun V ↦
    hasGradientAt_avgLocalLoss_V seq.X (fun p ↦ seq.U p s 0) V
  have hlip : ∀ V W : Matrix (Fin r) (Fin n) ℝ,
      ‖gradVAvgLocalLoss seq.X (fun p ↦ seq.U p s 0) V -
          gradVAvgLocalLoss seq.X (fun p ↦ seq.U p s 0) W‖ ≤ L2 * ‖V - W‖ := fun V W ↦
    norm_gradVAvgLocalLoss_sub_le htraj.m_pos seq.X hU0_orth V W
  have hVs_nn : seq.V s ∈ nonnegMatrices (Fin r) (Fin n) := htraj.V_mem_nonneg hs
  have hVs1_nn : seq.V (s + 1) ∈ nonnegMatrices (Fin r) (Fin n) :=
    htraj.V_mem_nonneg (Nat.le_add_left 1 s)
  have hVt_nn : seq.Vtilde s ∈ nonnegMatrices (Fin r) (Fin n) := by
    rw [seq.Vtilde_def]
    exact sparseNonnegProx_mem_nonnegMatrices hμ hη _
  have hlem1 := inexactProximal_comparison_sparseNonnegReg hdiff hlip hμ hη
    (Z := seq.V s) (Y := seq.Vtilde s) (W := seq.V s) (D := seq.H_global s) hVs_nn
    (seq.Vtilde_def s)
  rw [← seq.H_global_eq_gradVAvgLocalLoss s, sub_self, inner_zero_left, add_zero, sub_self,
    norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, real_inner_self_eq_norm_sq,
    ← globalObj_eq_avgLocalLoss_add_toReal seq.X seq.μ _ hVt_nn,
    ← globalObj_eq_avgLocalLoss_add_toReal seq.X seq.μ _ hVs_nn] at hlem1
  have hlem2 := inexactProximal_comparison_sparseNonnegReg hdiff hlip hμ hη
    (Z := seq.V s) (Y := seq.V (s + 1)) (W := seq.Vtilde s) (D := seq.globalAvgGrad s) hVt_nn
    (htraj.V_succ_eq hs)
  rw [← seq.H_global_eq_gradVAvgLocalLoss s,
    ← globalObj_eq_avgLocalLoss_add_toReal seq.X seq.μ _ hVs1_nn,
    ← globalObj_eq_avgLocalLoss_add_toReal seq.X seq.μ _ hVt_nn] at hlem2
  have hpol : 2 * ⟪seq.V (s + 1) - seq.V s, seq.V (s + 1) - seq.Vtilde s⟫_ℝ =
      ‖seq.V (s + 1) - seq.V s‖ ^ 2 + ‖seq.V (s + 1) - seq.Vtilde s‖ ^ 2 -
        ‖seq.Vtilde s - seq.V s‖ ^ 2 := by
    have hdiff_id : (seq.V (s + 1) - seq.V s) - (seq.V (s + 1) - seq.Vtilde s) =
        seq.Vtilde s - seq.V s := by abel
    have hnorm := norm_sub_sq_real (seq.V (s + 1) - seq.V s) (seq.V (s + 1) - seq.Vtilde s)
    rw [hdiff_id] at hnorm
    linarith
  have hyoung : ⟪seq.H_global s - seq.globalAvgGrad s, seq.V (s + 1) - seq.Vtilde s⟫_ℝ -
      (1 / (2 * seq.ηTilde)) * ‖seq.V (s + 1) - seq.Vtilde s‖ ^ 2 ≤
      (seq.ηTilde / 2) * ‖seq.H_global s - seq.globalAvgGrad s‖ ^ 2 := by
    have hcs := real_inner_le_norm (seq.H_global s - seq.globalAvgGrad s)
      (seq.V (s + 1) - seq.Vtilde s)
    have hsq : 0 ≤ (seq.ηTilde * ‖seq.H_global s - seq.globalAvgGrad s‖ -
        ‖seq.V (s + 1) - seq.Vtilde s‖) ^ 2 / (2 * seq.ηTilde) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hid : (seq.ηTilde * ‖seq.H_global s - seq.globalAvgGrad s‖ -
        ‖seq.V (s + 1) - seq.Vtilde s‖) ^ 2 / (2 * seq.ηTilde) =
        (seq.ηTilde / 2) * ‖seq.H_global s - seq.globalAvgGrad s‖ ^ 2 +
          (1 / (2 * seq.ηTilde)) * ‖seq.V (s + 1) - seq.Vtilde s‖ ^ 2 -
          ‖seq.H_global s - seq.globalAvgGrad s‖ * ‖seq.V (s + 1) - seq.Vtilde s‖ := by
      field_simp [hη_ne]
      ring
    linarith
  have hHG_norm : ‖seq.H_global s - seq.globalAvgGrad s‖ ^ 2 ≤
      ((m : ℝ) * (seq.τ : ℝ))⁻¹ *
        ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
          (2 * L2 ^ 2 * ‖seq.Vloc p s k - seq.V s‖ ^ 2 +
            2 * localUGradLip (seq.X p) ^ 2 * ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2) := by
    let δ : Fin m → ℕ → Matrix (Fin r) (Fin n) ℝ := fun p k ↦
      gradVLocalLoss (seq.X p) (seq.U p s 0) (seq.V s) -
        gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.Vloc p s k)
    have hHG_eq : seq.H_global s - seq.globalAvgGrad s =
        ((m : ℝ) * (seq.τ : ℝ))⁻¹ • ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, δ p k := by
      rw [seq.H_global_def, seq.globalAvgGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]
      have hp_eq : ∀ p : Fin m, seq.H_local p s - seq.localAvgGrad p s =
          (seq.τ : ℝ)⁻¹ • ∑ k ∈ Finset.range seq.τ, δ p k := by
        intro p
        rw [seq.H_local_def, seq.localAvgGrad_of_pos p hs]
        have hconst : ∑ _k ∈ Finset.range seq.τ,
            gradVLocalLoss (seq.X p) (seq.U p s 0) (seq.V s) =
            (seq.τ : ℝ) • gradVLocalLoss (seq.X p) (seq.U p s 0) (seq.V s) := by
          ext i j; simp
        dsimp [δ]
        rw [Finset.sum_sub_distrib, hconst, smul_sub, smul_smul, inv_mul_cancel₀ hτ_pos.ne',
          one_smul]
      simp_rw [hp_eq, ← Finset.smul_sum, smul_smul, mul_inv_rev, mul_comm (seq.τ : ℝ)⁻¹]
    rw [hHG_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by positivity)), mul_pow]
    have hcs1 := norm_sum_sq_le_card_mul_sum (Finset.univ : Finset (Fin m))
      (fun p ↦ ∑ k ∈ Finset.range seq.τ, δ p k)
    rw [Finset.card_fin] at hcs1
    have hcs2 : ∀ p ∈ (Finset.univ : Finset (Fin m)),
        ‖∑ k ∈ Finset.range seq.τ, δ p k‖ ^ 2 ≤
          (seq.τ : ℝ) * ∑ k ∈ Finset.range seq.τ, ‖δ p k‖ ^ 2 := fun p _ ↦ by
      simpa only [Finset.card_range] using norm_sum_sq_le_card_mul_sum (Finset.range seq.τ) (δ p)
    have hsum_δ : ‖∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, δ p k‖ ^ 2 ≤
        (m : ℝ) * (seq.τ : ℝ) * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖δ p k‖ ^ 2 := by
      have h1 := hcs1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcs2) hm_pos.le)
      rw [← Finset.mul_sum] at h1
      linarith
    have hδ_le : ∀ p : Fin m, ∀ k ∈ Finset.range seq.τ,
        ‖δ p k‖ ^ 2 ≤
          2 * L2 ^ 2 * ‖seq.Vloc p s k - seq.V s‖ ^ 2 +
            2 * localUGradLip (seq.X p) ^ 2 * ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2 := by
      intro p k hk
      have hk1 : k + 1 ≤ seq.τ := Nat.succ_le_of_lt (Finset.mem_range.1 hk)
      have hUk1 : (seq.U p s (k + 1)).IsOrthonormalCols :=
        (mem_orthogonalNonnegSet_iff.1 (htraj.U_mem p s (k + 1) hs hk1)).2
      have hsplit : δ p k =
          (gradVLocalLoss (seq.X p) (seq.U p s 0) (seq.V s) -
            gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s)) +
          (gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) -
            gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.Vloc p s k)) := by
        dsimp [δ]; abel
      rw [hsplit]
      have hU := norm_gradVLocalLoss_sub_U_le (seq.X p) (hU0_orth p) hUk1 (seq.V s)
      rw [norm_sub_rev (seq.U p s 0) (seq.U p s (k + 1))] at hU
      have hV := norm_gradVLocalLoss_sub_V_le (seq.X p) hUk1 (seq.V s) (seq.Vloc p s k)
      rw [norm_sub_rev (seq.V s) (seq.Vloc p s k)] at hV
      have hUsq : ‖gradVLocalLoss (seq.X p) (seq.U p s 0) (seq.V s) -
          gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s)‖ ^ 2 ≤
          localUGradLip (seq.X p) ^ 2 * ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hU 2
      have hVsq : ‖gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) -
          gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.Vloc p s k)‖ ^ 2 ≤
          L2 ^ 2 * ‖seq.Vloc p s k - seq.V s‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hV 2
      linarith [norm_add_sq_le_two
        (gradVLocalLoss (seq.X p) (seq.U p s 0) (seq.V s) -
          gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s))
        (gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) -
          gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.Vloc p s k))]
    have htot := hsum_δ.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun k hk ↦ hδ_le p k hk) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left htot (sq_nonneg ((m : ℝ) * (seq.τ : ℝ))⁻¹)
    have hsimp : (((m : ℝ) * (seq.τ : ℝ))⁻¹) ^ 2 * ((m : ℝ) * (seq.τ : ℝ)) =
        ((m : ℝ) * (seq.τ : ℝ))⁻¹ := by
      field_simp [hm_pos.ne', hτ_pos.ne']
    rw [← mul_assoc, hsimp] at hmul
    exact hmul
  have hcombine :
      (seq.ηTilde / 2) *
        (((m : ℝ) * (seq.τ : ℝ))⁻¹ *
          ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
            (2 * L2 ^ 2 * ‖seq.Vloc p s k - seq.V s‖ ^ 2 +
              2 * localUGradLip (seq.X p) ^ 2 * ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2)) =
      (seq.ηTilde * L2 ^ 2 / ((m : ℝ) * (seq.τ : ℝ))) *
          ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2 +
        (seq.ηTilde / ((m : ℝ) * (seq.τ : ℝ))) *
          ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
            localUGradLip (seq.X p) ^ 2 * ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2 := by
    have hsplit_sum :
        ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
            (2 * L2 ^ 2 * ‖seq.Vloc p s k - seq.V s‖ ^ 2 +
              2 * localUGradLip (seq.X p) ^ 2 * ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2) =
        2 * L2 ^ 2 * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2 +
          2 * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
            localUGradLip (seq.X p) ^ 2 * ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2 := by
      simp_rw [Finset.sum_add_distrib, mul_assoc (2 : ℝ), ← Finset.mul_sum]
    rw [hsplit_sum]
    ring
  have hI_II : ⟪seq.H_global s - seq.globalAvgGrad s, seq.V (s + 1) - seq.Vtilde s⟫_ℝ -
      (1 / (2 * seq.ηTilde)) * ‖seq.V (s + 1) - seq.Vtilde s‖ ^ 2 ≤
      (seq.ηTilde * L2 ^ 2 / ((m : ℝ) * (seq.τ : ℝ))) *
          ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2 +
        (seq.ηTilde / ((m : ℝ) * (seq.τ : ℝ))) *
          ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
            localUGradLip (seq.X p) ^ 2 * ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2 := by
    calc ⟪seq.H_global s - seq.globalAvgGrad s, seq.V (s + 1) - seq.Vtilde s⟫_ℝ -
            (1 / (2 * seq.ηTilde)) * ‖seq.V (s + 1) - seq.Vtilde s‖ ^ 2
        ≤ (seq.ηTilde / 2) * ‖seq.H_global s - seq.globalAvgGrad s‖ ^ 2 := hyoung
      _ ≤ (seq.ηTilde / 2) *
            (((m : ℝ) * (seq.τ : ℝ))⁻¹ *
              ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
                (2 * L2 ^ 2 * ‖seq.Vloc p s k - seq.V s‖ ^ 2 +
                  2 * localUGradLip (seq.X p) ^ 2 * ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hHG_norm (by positivity)
      _ = _ := hcombine
  have hpol_scaled : seq.ηTilde⁻¹ * ⟪seq.V (s + 1) - seq.V s, seq.V (s + 1) - seq.Vtilde s⟫_ℝ =
      (1 / (2 * seq.ηTilde)) * ‖seq.V (s + 1) - seq.V s‖ ^ 2 +
        (1 / (2 * seq.ηTilde)) * ‖seq.V (s + 1) - seq.Vtilde s‖ ^ 2 -
        (1 / (2 * seq.ηTilde)) * ‖seq.Vtilde s - seq.V s‖ ^ 2 := by
    have hmul := congrArg (fun x ↦ (2 * seq.ηTilde)⁻¹ * x) hpol
    have hleft : (2 * seq.ηTilde)⁻¹ *
        (2 * ⟪seq.V (s + 1) - seq.V s, seq.V (s + 1) - seq.Vtilde s⟫_ℝ) =
        seq.ηTilde⁻¹ * ⟪seq.V (s + 1) - seq.V s, seq.V (s + 1) - seq.Vtilde s⟫_ℝ := by
      field_simp [hη_ne]
    rw [hleft] at hmul
    rw [hmul]
    field_simp [hη_ne]
  have h66 : globalObj seq.X seq.μ (fun p ↦ seq.U p s 0) (seq.V (s + 1)) -
        globalObj seq.X seq.μ (fun p ↦ seq.U p s 0) (seq.V s) ≤
      (L2 / 2 - 1 / (2 * seq.ηTilde)) * ‖seq.V (s + 1) - seq.V s‖ ^ 2 +
      (L2 - 1 / (2 * seq.ηTilde)) * ‖seq.Vtilde s - seq.V s‖ ^ 2 +
      (⟪seq.H_global s - seq.globalAvgGrad s, seq.V (s + 1) - seq.Vtilde s⟫_ℝ -
        (1 / (2 * seq.ηTilde)) * ‖seq.V (s + 1) - seq.Vtilde s‖ ^ 2) := by
    have hinv : seq.ηTilde⁻¹ = 2 * (1 / (2 * seq.ηTilde)) := by field_simp [hη_ne]
    rw [hinv] at hlem1
    linarith
  linarith

section

variable {m : ℕ} [NeZero m] {d : Fin m → ℕ} {r n : ℕ} {seq : FedSONMFSeq m d r n}
variable {L₁ : Fin m → ℝ} {ch : ℝ}

/-- Master Lyapunov descent before dropping `-c_5 ‖V^{s+1} - V^s‖^2`: for every `s ≥ 1`,
`Φ^{s+1} - Φ^s ≤ -c_1 R_V^s - c_2 C_s - c_3 A_s + c_4 c_h^2 - c_5 ‖V^{s+1} - V^s‖^2`. -/
theorem master_lyapunov_descent_full
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hparam : Alg2ParamConditions seq L₁) {s : ℕ} (hs : 1 ≤ s) :
    seq.lyapunov (s + 1) - seq.lyapunov s ≤
      -(seq.c1 L₁) * seq.resV s - (seq.c2 L₁) * seq.driftCs s - (seq.c3 L₁) * seq.basisAs s +
        (seq.c4 L₁) * ch ^ 2 - (seq.c5 L₁) * ‖seq.V (s + 1) - seq.V s‖ ^ 2 := by
  have hη : 0 < seq.ηTilde := htraj.ηTilde_pos
  have hη_ne : seq.ηTilde ≠ 0 := hη.ne'
  have hρ₁ : 0 < seq.ρ₁ := htraj.ρ₁_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 htraj.m_pos
  have hτ_pos : (0 : ℝ) < seq.τ := Nat.cast_pos.2 htraj.tau_pos
  have hη_drift := ηTilde_le_drift_threshold hparam
  have hV := one_round_V_descent_step2 htraj hs
  rw [seq.norm_Vtilde_sub_V_sq_eq_resV hη s] at hV
  have hU_sum : (seq.ηTilde / ((m : ℝ) * (seq.τ : ℝ))) *
      ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
        localUGradLip (seq.X p) ^ 2 * ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2 ≤
      seq.ηTilde * (((seq.τ : ℝ) + 1) / 2) * seq.basisAs s := by
    have hp : ∀ p : Fin m,
        ∑ k ∈ Finset.range seq.τ,
          localUGradLip (seq.X p) ^ 2 * ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2 ≤
        ((seq.τ : ℝ) * ((seq.τ : ℝ) + 1) / 2) *
          ∑ l ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s l‖ ^ 2 := by
      intro p
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      calc localUGradLip (seq.X p) ^ 2 *
              ∑ k ∈ Finset.range seq.τ, ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2
          ≤ localUGradLip (seq.X p) ^ 2 *
              (((seq.τ : ℝ) * ((seq.τ : ℝ) + 1) / 2) *
                ∑ l ∈ Finset.range seq.τ, ‖seq.ΔU p s l‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (seq.sum_norm_U_sub_zero_sq_le p s) (sq_nonneg _)
        _ = ((seq.τ : ℝ) * ((seq.τ : ℝ) + 1) / 2) *
              (localUGradLip (seq.X p) ^ 2 * ∑ l ∈ Finset.range seq.τ, ‖seq.ΔU p s l‖ ^ 2) := by
            ring
    have hsum : ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
          localUGradLip (seq.X p) ^ 2 * ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2 ≤
        ∑ p : Fin m, ((seq.τ : ℝ) * ((seq.τ : ℝ) + 1) / 2) *
          ∑ l ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s l‖ ^ 2 :=
      Finset.sum_le_sum fun p _ ↦ hp p
    rw [← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum
      (by positivity : 0 ≤ seq.ηTilde / ((m : ℝ) * (seq.τ : ℝ)))
    refine hmul.trans_eq ?_
    rw [seq.basisAs_def]
    field_simp [hm_pos.ne', hτ_pos.ne']
  have hU := roundwise_U_descent htraj hL₁ hmin hs
  have hU_basis : -(seq.ρ₁ / (4 * (m : ℝ) * seq.L3_max ^ 2)) *
      ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
        localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2 =
      -(seq.ρ₁ / (4 * seq.L3_max ^ 2)) * seq.basisAs s := by
    rw [seq.basisAs_def]
    field_simp [hm_pos.ne']
  rw [hU_basis] at hU
  have hcross : (1 / ((m : ℝ) * seq.ρ₁)) *
      ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, L₁ p ^ 2 * ‖seq.Vloc p s k - seq.V (s + 1)‖ ^ 2 ≤
      (2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁) *
        ((m : ℝ)⁻¹ * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2) +
      (2 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁) * ‖seq.V (s + 1) - seq.V s‖ ^ 2 := by
    have hterm : ∀ p : Fin m, ∀ k ∈ Finset.range seq.τ,
        L₁ p ^ 2 * ‖seq.Vloc p s k - seq.V (s + 1)‖ ^ 2 ≤
          2 * FedSONMFSeq.L1_max L₁ ^ 2 * ‖seq.Vloc p s k - seq.V s‖ ^ 2 +
            2 * FedSONMFSeq.L1_max L₁ ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2 := by
      intro p k _
      have hL1_le : L₁ p ^ 2 ≤ FedSONMFSeq.L1_max L₁ ^ 2 :=
        pow_le_pow_left₀ (hL₁.pos p).le (FedSONMFSeq.le_L1_max L₁ p) 2
      have hsplit : seq.Vloc p s k - seq.V (s + 1) =
          (seq.Vloc p s k - seq.V s) + (seq.V s - seq.V (s + 1)) := by abel
      have hsq := norm_add_sq_le_two (seq.Vloc p s k - seq.V s) (seq.V s - seq.V (s + 1))
      rw [← hsplit, norm_sub_rev (seq.V s) (seq.V (s + 1))] at hsq
      have h1 : L₁ p ^ 2 * ‖seq.Vloc p s k - seq.V (s + 1)‖ ^ 2 ≤
          FedSONMFSeq.L1_max L₁ ^ 2 * (2 * ‖seq.Vloc p s k - seq.V s‖ ^ 2 +
            2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2) :=
        mul_le_mul hL1_le hsq (sq_nonneg _) (sq_nonneg _)
      linarith
    have hsum_le : ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
        L₁ p ^ 2 * ‖seq.Vloc p s k - seq.V (s + 1)‖ ^ 2 ≤
        2 * FedSONMFSeq.L1_max L₁ ^ 2 *
            (∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2) +
          (m : ℝ) * (seq.τ : ℝ) *
            (2 * FedSONMFSeq.L1_max L₁ ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2) := by
      calc ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
              L₁ p ^ 2 * ‖seq.Vloc p s k - seq.V (s + 1)‖ ^ 2
          ≤ ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
              (2 * FedSONMFSeq.L1_max L₁ ^ 2 * ‖seq.Vloc p s k - seq.V s‖ ^ 2 +
                2 * FedSONMFSeq.L1_max L₁ ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2) :=
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun k hk ↦ hterm p k hk
        _ = 2 * FedSONMFSeq.L1_max L₁ ^ 2 *
              (∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2) +
            (m : ℝ) * (seq.τ : ℝ) *
              (2 * FedSONMFSeq.L1_max L₁ ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              Finset.card_fin, nsmul_eq_mul]
            ring
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / ((m : ℝ) * seq.ρ₁))
    refine hmul.trans_eq ?_
    field_simp [hm_pos.ne', hρ₁.ne']
  have hdrift := avg_local_drift_bound htraj hch hη_drift hs
  have hV_drift : (seq.ηTilde * L2 ^ 2 / ((m : ℝ) * (seq.τ : ℝ))) *
      ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2 ≤
      (seq.ηTilde * L2 ^ 2 / (seq.τ : ℝ)) *
        (6 * (seq.τ : ℝ) * seq.driftCs s + 24 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * ch ^ 2 +
          6 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
          12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * seq.basisAs s) := by
    have heq : (seq.ηTilde * L2 ^ 2 / ((m : ℝ) * (seq.τ : ℝ))) *
        ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2 =
        (seq.ηTilde * L2 ^ 2 / (seq.τ : ℝ)) *
          ((m : ℝ)⁻¹ * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2) := by
      field_simp [hm_pos.ne', hτ_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hdrift (by positivity)
  have hcross_drift : (2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁) *
      ((m : ℝ)⁻¹ * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2) ≤
      (2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁) *
        (6 * (seq.τ : ℝ) * seq.driftCs s + 24 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * ch ^ 2 +
          6 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
          12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * seq.basisAs s) :=
    mul_le_mul_of_nonneg_left hdrift (by positivity)
  have hlam := mul_le_mul_of_nonneg_left (lambda_recursion_expanded htraj hch hη_drift hs)
    (inv_nonneg.2 hη.le)
  rw [seq.lyapunov_def (s + 1), seq.lyapunov_def s]
  have hident :
      (L2 / 2 - 1 / (2 * seq.ηTilde)) * ‖seq.V (s + 1) - seq.V s‖ ^ 2 +
        (L2 - 1 / (2 * seq.ηTilde)) * (seq.ηTilde ^ 2 * seq.resV s) +
        (seq.ηTilde * L2 ^ 2 / (seq.τ : ℝ)) *
          (6 * (seq.τ : ℝ) * seq.driftCs s + 24 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * ch ^ 2 +
            6 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
            12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * seq.basisAs s) +
        seq.ηTilde * (((seq.τ : ℝ) + 1) / 2) * seq.basisAs s -
        (seq.ρ₁ / (4 * seq.L3_max ^ 2)) * seq.basisAs s +
        (2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁) *
          (6 * (seq.τ : ℝ) * seq.driftCs s + 24 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * ch ^ 2 +
            6 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
            12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * seq.basisAs s) +
        (2 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁) * ‖seq.V (s + 1) - seq.V s‖ ^ 2 +
        seq.ηTilde⁻¹ * (2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2 +
          24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2 * seq.driftCs s +
          96 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 * ch ^ 2 +
          24 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 * seq.resV s +
          (2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) +
            48 * seq.α ^ 4 * (seq.τ : ℝ) ^ 5 * L2 ^ 2) * seq.basisAs s) -
        seq.ηTilde⁻¹ * seq.driftCs s =
      -(seq.c1 L₁) * seq.resV s - (seq.c2 L₁) * seq.driftCs s - (seq.c3 L₁) * seq.basisAs s +
        (seq.c4 L₁) * ch ^ 2 - (seq.c5 L₁) * ‖seq.V (s + 1) - seq.V s‖ ^ 2 := by
    rw [seq.c1_def, seq.c2_def, seq.c3_def, seq.c4_def, seq.c5_def]
    field_simp [hη_ne, hτ_pos.ne', hρ₁.ne']
    ring
  linarith

/-- Master Lyapunov descent inequality: dropping the nonpositive `-c_5 ‖V^{s+1} - V^s‖^2` term
gives `Φ^{s+1} - Φ^s ≤ -c_1 R_V^s - c_2 C_s - c_3 A_s + c_4 c_h^2` for every `s ≥ 1`. -/
theorem master_lyapunov_descent
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hparam : Alg2ParamConditions seq L₁) {s : ℕ} (hs : 1 ≤ s) :
    seq.lyapunov (s + 1) - seq.lyapunov s ≤
      -(seq.c1 L₁) * seq.resV s - (seq.c2 L₁) * seq.driftCs s - (seq.c3 L₁) * seq.basisAs s +
        (seq.c4 L₁) * ch ^ 2 := by
  have hfull := master_lyapunov_descent_full htraj hL₁ hmin hch hparam hs
  have hc5 : 0 ≤ seq.c5 L₁ * ‖seq.V (s + 1) - seq.V s‖ ^ 2 :=
    mul_nonneg (c5_pos htraj hparam).le (sq_nonneg _)
  linarith

/-- Telescoped Lyapunov sum bound over rounds `s = 1, ..., T`:
`∑_{s=1}^T (c_1 R_V^s + c_2 C_s + c_3 A_s) ≤ Φ^1 - Φ^{T+1} + T c_4 c_h^2`. -/
theorem sum_lyapunov_descent_le
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hparam : Alg2ParamConditions seq L₁) (T : ℕ) :
    ∑ s ∈ Finset.Icc 1 T,
      (seq.c1 L₁ * seq.resV s + seq.c2 L₁ * seq.driftCs s + seq.c3 L₁ * seq.basisAs s) ≤
      seq.lyapunov 1 - seq.lyapunov (T + 1) + (T : ℝ) * seq.c4 L₁ * ch ^ 2 := by
  induction T with
  | zero =>
    simp
  | succ T ih =>
    have hIcc : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : T + 1 ∉ Finset.Icc 1 T := by simp
    rw [hIcc, Finset.sum_insert hnotmem, Nat.cast_add, Nat.cast_one]
    have hstep :=
      master_lyapunov_descent htraj hL₁ hmin hch hparam (s := T + 1) (Nat.le_add_left 1 T)
    linarith

/-- Unconditional master Lyapunov descent with `c_h = seq.chBound = max 1 (√r * seq.μ)`. -/
theorem master_lyapunov_descent_unconditional
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hparam : Alg2ParamConditions seq L₁)
    {s : ℕ} (hs : 1 ≤ s) :
    seq.lyapunov (s + 1) - seq.lyapunov s ≤
      -(seq.c1 L₁) * seq.resV s - (seq.c2 L₁) * seq.driftCs s - (seq.c3 L₁) * seq.basisAs s +
        (seq.c4 L₁) * seq.chBound ^ 2 :=
  master_lyapunov_descent htraj hL₁ hmin
    (hasBoundedAnalysisProxSubgrad_of_trajectory htraj hparam) hparam hs

end

end MasterLyapunovDescent

end Papers.arxiv_2610_21455
