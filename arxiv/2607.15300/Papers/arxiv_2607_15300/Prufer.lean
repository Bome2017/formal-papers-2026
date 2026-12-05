module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bailyn Hall, Kimsear Lor, "Theory and
   Computation of Discrete Sturm--Liouville Problems on Non-Uniform Grids via the Prüfer
   Transformation", arXiv:2607.15300, https://arxiv.org/abs/2607.15300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15300.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Prüfer Transformation on Non-Uniform Grids

This module formalizes Definition 1.1, Theorem `\ref{thm:prufer}`, the Section `\ref{sec:Prufer}`
proof infrastructure, and the amplitude-recovery remark of Hall--Lor (`arXiv:2607.15300`) under
standard Lean axioms.

## Main declarations

- `IsPruferSubstitution`, `IsPruferRelation`: the discrete Prüfer substitution relating `x` and its
  quasi-derivative `r * deltaH h x` to amplitude `mu` and phase `theta` on `k ≤ n`, with and
  without the `[0, 2π)` phase normalization.
- `exists_isPruferSubstitution`: existence of a normalized Prüfer substitution for any nontrivial
  solution of the difference equation with nonzero `h k` and `r k`.
- `IsPruferAmpEq`, `IsPruferPhaseEq`: the Prüfer amplitude and phase equations.
- `sin_mul_deltaH_sin_add_cos_mul_deltaH_cos`, `involutionMatrix`, `involutionMatrix_sq`: the
  trigonometric difference identity and involutory `2 × 2` transformation matrix used to invert
  between the Sturm--Liouville difference equation and the Prüfer system.
- `prufer_iff_diffEq`, `prufer_iff_sturmLiouvilleSolR`: equivalence between nontrivial solutions of
  the difference equation (respectively, the Dirichlet boundary value problem) and the Prüfer
  system (respectively, augmented with the Prüfer boundary conditions).
- `prufer_counterexample_without_boundary`, `prufer_counterexample_with_left_boundary`: explicit
  witnesses showing that the Prüfer system alone does not enforce the Dirichlet boundary conditions.
- `existsUnique_amp_of_phase`: unique recovery of the amplitude sequence from a given phase
  sequence and initial amplitude.
- `nonuniform_n2_prufer_sol`: concrete non-vacuity witness on a non-uniform grid of size `n = 2`.

## Source correspondence

- Definition 1.1 (`\eqref{lambda eq:Prufer A}`--`\eqref{lambda eq:Prufer B}`):
  `IsPruferSubstitution`, `IsPruferRelation`, `exists_isPruferSubstitution`.
- Theorem `\ref{thm:prufer}` (`\eqref{lambda eq:thmA}`--`\eqref{lambda eq:thmB}`):
  `IsPruferAmpEq`, `IsPruferPhaseEq`, `prufer_iff_diffEq`, `prufer_iff_sturmLiouvilleSolR`.
- Section `\ref{sec:Prufer}` (`\eqref{lambda eq:trig-identity}` and involution `M`):
  `sin_mul_deltaH_sin_add_cos_mul_deltaH_cos`, `involutionMatrix`, `involutionMatrix_sq`.
- Remark in Section `\ref{sec:Prufer}`: `existsUnique_amp_of_phase`.
-/

@[expose] public section

namespace Papers.arxiv_2607_15300

noncomputable section

/-! ### Prüfer Substitution and Existence -/

section PruferSubstitution

/-- Discrete Prüfer substitution with `[0, 2π)` phase normalization on `{0, ..., n}`:
`0 < mu k`, `0 ≤ theta k < 2π`, `x k = mu k * sin (theta k)`, and
`r k * Δ_h x k = mu k * cos (theta k)` for all `k ≤ n`. -/
def IsPruferSubstitution (h r : ℕ → ℝ) (n : ℕ) (x mu theta : ℕ → ℝ) : Prop :=
  ∀ k ≤ n, 0 < mu k ∧ 0 ≤ theta k ∧ theta k < 2 * Real.pi ∧
    x k = mu k * Real.sin (theta k) ∧ r k * deltaH h x k = mu k * Real.cos (theta k)

/-- Definitional unfolding of `IsPruferSubstitution`. -/
lemma isPruferSubstitution_def (h r : ℕ → ℝ) (n : ℕ) (x mu theta : ℕ → ℝ) :
    IsPruferSubstitution h r n x mu theta =
      (∀ k ≤ n, 0 < mu k ∧ 0 ≤ theta k ∧ theta k < 2 * Real.pi ∧
        x k = mu k * Real.sin (theta k) ∧ r k * deltaH h x k = mu k * Real.cos (theta k)) := rfl

/-- Characterization of `IsPruferSubstitution`. -/
@[simp, grind =]
lemma isPruferSubstitution_iff (h r : ℕ → ℝ) (n : ℕ) (x mu theta : ℕ → ℝ) :
    IsPruferSubstitution h r n x mu theta ↔
      ∀ k ≤ n, 0 < mu k ∧ 0 ≤ theta k ∧ theta k < 2 * Real.pi ∧
        x k = mu k * Real.sin (theta k) ∧ r k * deltaH h x k = mu k * Real.cos (theta k) :=
  Iff.rfl

/-- Unnormalized discrete Prüfer relation on `{0, ..., n}` without restricting `theta k` to
`[0, 2π)`. -/
def IsPruferRelation (h r : ℕ → ℝ) (n : ℕ) (x mu theta : ℕ → ℝ) : Prop :=
  ∀ k ≤ n, 0 < mu k ∧
    x k = mu k * Real.sin (theta k) ∧ r k * deltaH h x k = mu k * Real.cos (theta k)

/-- Definitional unfolding of `IsPruferRelation`. -/
lemma isPruferRelation_def (h r : ℕ → ℝ) (n : ℕ) (x mu theta : ℕ → ℝ) :
    IsPruferRelation h r n x mu theta =
      (∀ k ≤ n, 0 < mu k ∧
        x k = mu k * Real.sin (theta k) ∧ r k * deltaH h x k = mu k * Real.cos (theta k)) := rfl

/-- Characterization of `IsPruferRelation`. -/
@[simp, grind =]
lemma isPruferRelation_iff (h r : ℕ → ℝ) (n : ℕ) (x mu theta : ℕ → ℝ) :
    IsPruferRelation h r n x mu theta ↔
      ∀ k ≤ n, 0 < mu k ∧
        x k = mu k * Real.sin (theta k) ∧ r k * deltaH h x k = mu k * Real.cos (theta k) :=
  Iff.rfl

/-- A normalized Prüfer substitution satisfies `IsPruferRelation`. -/
lemma IsPruferSubstitution.isPruferRelation {h r : ℕ → ℝ} {n : ℕ} {x mu theta : ℕ → ℝ}
    (hsub : IsPruferSubstitution h r n x mu theta) :
    IsPruferRelation h r n x mu theta := by
  intro k hk
  rcases hsub k hk with ⟨hmu, _, _, hx, hrdx⟩
  exact ⟨hmu, hx, hrdx⟩

/-- Any sequence admitting a Prüfer relation with positive amplitudes is nontrivial on
`{0, ..., n + 1}`. -/
lemma isNontrivialOnR_of_isPruferRelation {h r : ℕ → ℝ} {n : ℕ} {x mu theta : ℕ → ℝ}
    (hrel : IsPruferRelation h r n x mu theta) : IsNontrivialOnR n x := by
  rcases hrel 0 (Nat.zero_le n) with ⟨hmu, hx0, hrdx0⟩
  by_cases hx : x 0 = 0
  · refine ⟨1, Nat.succ_le_succ (Nat.zero_le n), ?_⟩
    intro hx1
    have hdx0 : deltaH h x 0 = 0 := by simp [deltaH_apply, hx, hx1]
    have hcos : Real.cos (theta 0) = 0 := by
      rw [hdx0, mul_zero] at hrdx0
      exact (mul_eq_zero.mp hrdx0.symm).resolve_left hmu.ne'
    have hsin : Real.sin (theta 0) = 0 := by
      rw [hx] at hx0
      exact (mul_eq_zero.mp hx0.symm).resolve_left hmu.ne'
    have hsq := Real.sin_sq_add_cos_sq (theta 0)
    rw [hsin, hcos] at hsq
    norm_num at hsq
  · exact ⟨0, Nat.zero_le (n + 1), hx⟩

private lemma zero_step_forward {h r w q : ℕ → ℝ} {n : ℕ} {lam : ℝ} {x : ℕ → ℝ}
    (hhr : ∀ k ≤ n, h k ≠ 0 ∧ r k ≠ 0) (hde : SatisfiesSLDiffEqR h r w q n lam x)
    {j : ℕ} (hj : j < n) (hxj : x j = 0) (hxj1 : x (j + 1) = 0) :
    x (j + 2) = 0 := by
  have heq := hde j hj
  have hdxj : deltaH h x j = 0 := by simp [deltaH_apply, hxj, hxj1]
  rw [hxj1, mul_zero, add_zero, deltaH_apply, hdxj, mul_zero, sub_zero] at heq
  have hrj1_dx : r (j + 1) * deltaH h x (j + 1) = 0 :=
    (div_eq_zero_iff.mp heq).resolve_right (hhr j hj.le).1
  have hdxj1 : deltaH h x (j + 1) = 0 :=
    (mul_eq_zero.mp hrj1_dx).resolve_left (hhr (j + 1) hj).2
  rw [deltaH_apply, hxj1, sub_zero] at hdxj1
  exact (div_eq_zero_iff.mp hdxj1).resolve_right (hhr (j + 1) hj).1

private lemma zero_step_backward {h r w q : ℕ → ℝ} {n : ℕ} {lam : ℝ} {x : ℕ → ℝ}
    (hhr : ∀ k ≤ n, h k ≠ 0 ∧ r k ≠ 0) (hde : SatisfiesSLDiffEqR h r w q n lam x)
    {j : ℕ} (hj : j < n) (hxj1 : x (j + 1) = 0) (hxj2 : x (j + 2) = 0) :
    x j = 0 := by
  have heq := hde j hj
  have hdxj1 : deltaH h x (j + 1) = 0 := by simp [deltaH_apply, hxj1, hxj2]
  rw [hxj1, mul_zero, add_zero, deltaH_apply, hdxj1, mul_zero, zero_sub] at heq
  have hneg : -(r j * deltaH h x j) = 0 :=
    (div_eq_zero_iff.mp heq).resolve_right (hhr j hj.le).1
  have hrj_dx : r j * deltaH h x j = 0 := neg_eq_zero.mp hneg
  have hdxj : deltaH h x j = 0 := (mul_eq_zero.mp hrj_dx).resolve_left (hhr j hj.le).2
  rw [deltaH_apply, hxj1, zero_sub] at hdxj
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp hdxj).resolve_right (hhr j hj.le).1)

/-- For any nontrivial solution of the real Sturm--Liouville difference equation with nonzero step
sizes `h k` and coefficients `r k`, the Prüfer vector `(x k, r k * Δ_h x k)` is nonzero at every
index `k ≤ n`. -/
theorem prufer_normSq_ne_zero {h r w q : ℕ → ℝ} {n : ℕ} {lam : ℝ} {x : ℕ → ℝ}
    (hhr : ∀ k ≤ n, h k ≠ 0 ∧ r k ≠ 0) (hde : SatisfiesSLDiffEqR h r w q n lam x)
    (hne : IsNontrivialOnR n x) :
    ∀ k ≤ n, x k ^ 2 + (r k * deltaH h x k) ^ 2 ≠ 0 := by
  intro k hk hsum
  have hxk_sq : x k ^ 2 = 0 := by nlinarith [sq_nonneg (x k), sq_nonneg (r k * deltaH h x k)]
  have hrdx_sq : (r k * deltaH h x k) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x k), sq_nonneg (r k * deltaH h x k)]
  have hxk : x k = 0 := sq_eq_zero_iff.mp hxk_sq
  have hrdx : r k * deltaH h x k = 0 := sq_eq_zero_iff.mp hrdx_sq
  have hdxk : deltaH h x k = 0 := (mul_eq_zero.mp hrdx).resolve_left (hhr k hk).2
  have hxk1 : x (k + 1) = 0 := by
    rw [deltaH_apply, hxk, sub_zero] at hdxk
    exact (div_eq_zero_iff.mp hdxk).resolve_right (hhr k hk).1
  have hfwd : ∀ d : ℕ, k + d ≤ n → x (k + d) = 0 ∧ x (k + d + 1) = 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨hxk, hxk1⟩
    | succ d ih =>
      intro hd
      have hd_le : k + d ≤ n := by omega
      have hd_lt : k + d < n := by omega
      rcases ih hd_le with ⟨h0, h1⟩
      refine ⟨h1, ?_⟩
      simpa [Nat.add_assoc] using zero_step_forward hhr hde hd_lt h0 h1
  have hbwd : ∀ d : ℕ, d ≤ k → x (k - d) = 0 ∧ x (k - d + 1) = 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨hxk, hxk1⟩
    | succ d ih =>
      intro hd
      have hd_le : d ≤ k := by omega
      rcases ih hd_le with ⟨h1, h2⟩
      have hj_lt : k - (d + 1) < n := by omega
      have hj1 : k - (d + 1) + 1 = k - d := by omega
      have hj2 : k - (d + 1) + 2 = k - d + 1 := by omega
      have h0 : x (k - (d + 1)) = 0 := by
        refine zero_step_backward hhr hde hj_lt ?_ ?_
        · simpa [hj1] using h1
        · simpa [hj2] using h2
      exact ⟨h0, by simpa [hj1] using h1⟩
  rcases hne with ⟨m, hm_le, hm_ne⟩
  apply hm_ne
  by_cases hmk : m ≤ k
  · have hpair := hbwd (k - m) (Nat.sub_le k m)
    have hkm : k - (k - m) = m := by omega
    simpa [hkm] using hpair.1
  · have hm_gt : k < m := Nat.lt_of_not_ge hmk
    have hpair := hfwd (m - 1 - k) (by omega)
    have hidx : k + (m - 1 - k) + 1 = m := by omega
    simpa [hidx] using hpair.2

/-- Existence of a `[0, 2π)`-normalized Prüfer substitution for any nontrivial solution of the real
Sturm--Liouville difference equation when `h k ≠ 0` and `r k ≠ 0` for all `k ≤ n`. -/
theorem exists_isPruferSubstitution {h r w q : ℕ → ℝ} {n : ℕ} {lam : ℝ} {x : ℕ → ℝ}
    (hhr : ∀ k ≤ n, h k ≠ 0 ∧ r k ≠ 0) (hde : SatisfiesSLDiffEqR h r w q n lam x)
    (hne : IsNontrivialOnR n x) :
    ∃ mu theta : ℕ → ℝ, IsPruferSubstitution h r n x mu theta := by
  let z : ℕ → ℂ := fun k ↦ ⟨r k * deltaH h x k, x k⟩
  let mu : ℕ → ℝ := fun k ↦ Real.sqrt (x k ^ 2 + (r k * deltaH h x k) ^ 2)
  let theta : ℕ → ℝ := fun k ↦
    if 0 ≤ Complex.arg (z k) then Complex.arg (z k) else Complex.arg (z k) + 2 * Real.pi
  refine ⟨mu, theta, fun k hk ↦ ?_⟩
  have hsq_ne : x k ^ 2 + (r k * deltaH h x k) ^ 2 ≠ 0 :=
    prufer_normSq_ne_zero hhr hde hne k hk
  have hsq_pos : 0 < x k ^ 2 + (r k * deltaH h x k) ^ 2 :=
    lt_of_le_of_ne (by positivity) hsq_ne.symm
  have hmu_pos : 0 < mu k := Real.sqrt_pos.mpr hsq_pos
  have hnorm : ‖z k‖ = mu k := by
    rw [Complex.norm_def]
    congr 1
    rw [Complex.normSq_apply]
    change (r k * deltaH h x k) * (r k * deltaH h x k) + x k * x k =
      x k ^ 2 + (r k * deltaH h x k) ^ 2
    ring
  have hsin_arg : mu k * Real.sin (Complex.arg (z k)) = x k := by
    rw [← hnorm]
    exact Complex.norm_mul_sin_arg (z k)
  have hcos_arg : mu k * Real.cos (Complex.arg (z k)) = r k * deltaH h x k := by
    rw [← hnorm]
    exact Complex.norm_mul_cos_arg (z k)
  have hneg_pi : -Real.pi < Complex.arg (z k) := Complex.neg_pi_lt_arg (z k)
  have hle_pi : Complex.arg (z k) ≤ Real.pi := Complex.arg_le_pi (z k)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  refine ⟨hmu_pos, ?_, ?_, ?_, ?_⟩
  · dsimp only [theta]
    split_ifs with harg <;> linarith
  · dsimp only [theta]
    split_ifs with harg <;> linarith
  · dsimp only [theta]
    split_ifs with harg
    · exact hsin_arg.symm
    · rw [Real.sin_add_two_pi]
      exact hsin_arg.symm
  · dsimp only [theta]
    split_ifs with harg
    · exact hcos_arg.symm
    · rw [Real.cos_add_two_pi]
      exact hcos_arg.symm

end PruferSubstitution

/-! ### Prüfer Amplitude and Phase Equations -/

section PruferSystem

/-- Prüfer amplitude recurrence equation for `k < n`:
`Δ_h μ_k = -μ_k * (h_k [(Δ_h sin θ_k)^2 + (Δ_h cos θ_k)^2] / 2 - sin θ_{k+1} cos θ_k / r_k`
`+ ((λ w_k - q_k) h_k / r_k) cos θ_{k+1} cos θ_k + (λ w_k - q_k) cos θ_{k+1} sin θ_k)`. -/
def IsPruferAmpEq (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (mu theta : ℕ → ℝ) : Prop :=
  ∀ k < n,
    deltaH h mu k =
      -mu k *
        (h k *
            (deltaH h (fun j ↦ Real.sin (theta j)) k ^ 2 +
              deltaH h (fun j ↦ Real.cos (theta j)) k ^ 2) / 2 -
          1 / r k * Real.sin (theta (k + 1)) * Real.cos (theta k) +
          (lam * w k - q k) * h k / r k * Real.cos (theta (k + 1)) * Real.cos (theta k) +
          (lam * w k - q k) * Real.cos (theta (k + 1)) * Real.sin (theta k))

/-- Definitional unfolding of `IsPruferAmpEq`. -/
lemma isPruferAmpEq_def (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (mu theta : ℕ → ℝ) :
    IsPruferAmpEq h r w q n lam mu theta =
      (∀ k < n,
        deltaH h mu k =
          -mu k *
            (h k *
                (deltaH h (fun j ↦ Real.sin (theta j)) k ^ 2 +
                  deltaH h (fun j ↦ Real.cos (theta j)) k ^ 2) / 2 -
              1 / r k * Real.sin (theta (k + 1)) * Real.cos (theta k) +
              (lam * w k - q k) * h k / r k * Real.cos (theta (k + 1)) * Real.cos (theta k) +
              (lam * w k - q k) * Real.cos (theta (k + 1)) * Real.sin (theta k))) := rfl

/-- Characterization of `IsPruferAmpEq`. -/
lemma isPruferAmpEq_iff (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (mu theta : ℕ → ℝ) :
    IsPruferAmpEq h r w q n lam mu theta ↔
      ∀ k < n,
        deltaH h mu k =
          -mu k *
            (h k *
                (deltaH h (fun j ↦ Real.sin (theta j)) k ^ 2 +
                  deltaH h (fun j ↦ Real.cos (theta j)) k ^ 2) / 2 -
              1 / r k * Real.sin (theta (k + 1)) * Real.cos (theta k) +
              (lam * w k - q k) * h k / r k * Real.cos (theta (k + 1)) * Real.cos (theta k) +
              (lam * w k - q k) * Real.cos (theta (k + 1)) * Real.sin (theta k)) :=
  Iff.rfl

/-- Prüfer phase recurrence equation for `k < n`:
`sin (h_k Δ_h θ_k) = (h_k / r_k) * (cos θ_k cos θ_{k+1} + (λ w_k - q_k) h_k cos θ_k sin θ_{k+1}`
`+ (λ w_k - q_k) r_k sin θ_k sin θ_{k+1})`. -/
def IsPruferPhaseEq (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (theta : ℕ → ℝ) : Prop :=
  ∀ k < n,
    Real.sin (h k * deltaH h theta k) =
      h k / r k *
        (Real.cos (theta k) * Real.cos (theta (k + 1)) +
          (lam * w k - q k) * h k * Real.cos (theta k) * Real.sin (theta (k + 1)) +
          (lam * w k - q k) * r k * Real.sin (theta k) * Real.sin (theta (k + 1)))

/-- Definitional unfolding of `IsPruferPhaseEq`. -/
lemma isPruferPhaseEq_def (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (theta : ℕ → ℝ) :
    IsPruferPhaseEq h r w q n lam theta =
      (∀ k < n,
        Real.sin (h k * deltaH h theta k) =
          h k / r k *
            (Real.cos (theta k) * Real.cos (theta (k + 1)) +
              (lam * w k - q k) * h k * Real.cos (theta k) * Real.sin (theta (k + 1)) +
              (lam * w k - q k) * r k * Real.sin (theta k) * Real.sin (theta (k + 1)))) := rfl

/-- Characterization of `IsPruferPhaseEq`. -/
lemma isPruferPhaseEq_iff (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (theta : ℕ → ℝ) :
    IsPruferPhaseEq h r w q n lam theta ↔
      ∀ k < n,
        Real.sin (h k * deltaH h theta k) =
          h k / r k *
            (Real.cos (theta k) * Real.cos (theta (k + 1)) +
              (lam * w k - q k) * h k * Real.cos (theta k) * Real.sin (theta (k + 1)) +
              (lam * w k - q k) * r k * Real.sin (theta k) * Real.sin (theta (k + 1))) :=
  Iff.rfl

end PruferSystem

/-! ### Trigonometric Identity and Involutory Matrix -/

section HelperIdentities

/-- Discrete trigonometric identity relating forward differences of sine and cosine:
`sin θ_{k+1} Δ_h(sin θ_k) + cos θ_{k+1} Δ_h(cos θ_k) =`
`h_k [(Δ_h sin θ_k)^2 + (Δ_h cos θ_k)^2] / 2`. -/
theorem sin_mul_deltaH_sin_add_cos_mul_deltaH_cos (h theta : ℕ → ℝ) (k : ℕ) :
    Real.sin (theta (k + 1)) * deltaH h (fun j ↦ Real.sin (theta j)) k +
        Real.cos (theta (k + 1)) * deltaH h (fun j ↦ Real.cos (theta j)) k =
      h k *
          (deltaH h (fun j ↦ Real.sin (theta j)) k ^ 2 +
            deltaH h (fun j ↦ Real.cos (theta j)) k ^ 2) / 2 := by
  by_cases hk : h k = 0
  · simp [deltaH_apply, hk]
  · have h1 := Real.sin_sq_add_cos_sq (theta k)
    have h2 := Real.sin_sq_add_cos_sq (theta (k + 1))
    simp only [deltaH_apply]
    field_simp [hk]
    linear_combination h2 - h1

/-- Phase-difference trigonometric identity:
`cos θ_{k+1} Δ_h(sin θ_k) - sin θ_{k+1} Δ_h(cos θ_k) = sin (h_k Δ_h θ_k) / h_k`. -/
lemma cos_mul_deltaH_sin_sub_sin_mul_deltaH_cos (h theta : ℕ → ℝ) (k : ℕ) :
    Real.cos (theta (k + 1)) * deltaH h (fun j ↦ Real.sin (theta j)) k -
        Real.sin (theta (k + 1)) * deltaH h (fun j ↦ Real.cos (theta j)) k =
      Real.sin (h k * deltaH h theta k) / h k := by
  by_cases hk : h k = 0
  · simp [deltaH_apply, hk]
  · have harg : h k * deltaH h theta k = theta (k + 1) - theta k := by
      rw [deltaH_apply, mul_div_cancel₀ _ hk]
    rw [harg, Real.sin_sub]
    simp only [deltaH_apply]
    field_simp [hk]
    ring

/-- The `2 × 2` symmetric involutory reflection matrix
`[[sin φ, cos φ], [cos φ, -sin φ]]`. -/
def involutionMatrix (phi : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.sin phi else Real.cos phi)
    else (if j = 0 then Real.cos phi else -Real.sin phi)

/-- Entrywise formula for `involutionMatrix`. -/
@[simp]
lemma involutionMatrix_apply (phi : ℝ) (i j : Fin 2) :
    involutionMatrix phi i j =
      if i = 0 then (if j = 0 then Real.sin phi else Real.cos phi)
      else (if j = 0 then Real.cos phi else -Real.sin phi) := rfl

/-- Top-left entry of `involutionMatrix`. -/
lemma involutionMatrix_zero_zero (phi : ℝ) :
    involutionMatrix phi 0 0 = Real.sin phi := rfl

/-- Top-right entry of `involutionMatrix`. -/
lemma involutionMatrix_zero_one (phi : ℝ) :
    involutionMatrix phi 0 1 = Real.cos phi := rfl

/-- Bottom-left entry of `involutionMatrix`. -/
lemma involutionMatrix_one_zero (phi : ℝ) :
    involutionMatrix phi 1 0 = Real.cos phi := rfl

/-- Bottom-right entry of `involutionMatrix`. -/
lemma involutionMatrix_one_one (phi : ℝ) :
    involutionMatrix phi 1 1 = -Real.sin phi := rfl

/-- `involutionMatrix phi` squares to the `2 × 2` identity matrix. -/
theorem involutionMatrix_sq (phi : ℝ) :
    involutionMatrix phi * involutionMatrix phi = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · rw [involutionMatrix_zero_zero, involutionMatrix_zero_one, involutionMatrix_one_zero,
      Matrix.one_apply_eq, ← sq, ← sq]
    exact Real.sin_sq_add_cos_sq phi
  · rw [involutionMatrix_zero_zero, involutionMatrix_zero_one, involutionMatrix_one_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    ring
  · rw [involutionMatrix_one_zero, involutionMatrix_one_one, involutionMatrix_zero_zero,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  · rw [involutionMatrix_one_zero, involutionMatrix_zero_one, involutionMatrix_one_one,
      Matrix.one_apply_eq, ← sq, ← sq, neg_sq, add_comm]
    exact Real.sin_sq_add_cos_sq phi

/-- Applying `involutionMatrix phi` twice to a vector returns the original vector. -/
lemma involutionMatrix_mulVec_mulVec (phi : ℝ) (v : Fin 2 → ℝ) :
    (involutionMatrix phi).mulVec ((involutionMatrix phi).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, involutionMatrix_sq, Matrix.one_mulVec]

end HelperIdentities

/-! ### Equivalence Theorems and Boundary Counterexamples -/

section PruferTheorem

private lemma prufer_step_iff {h r w q : ℕ → ℝ} {lam : ℝ} {x mu theta : ℕ → ℝ} {k : ℕ}
    (hk_h : h k ≠ 0) (hk_r : r k ≠ 0) (hk_mu : 0 < mu k)
    (hxk : x k = mu k * Real.sin (theta k))
    (hrdxk : r k * deltaH h x k = mu k * Real.cos (theta k))
    (hxk1 : x (k + 1) = mu (k + 1) * Real.sin (theta (k + 1)))
    (hrdxk1 : r (k + 1) * deltaH h x (k + 1) = mu (k + 1) * Real.cos (theta (k + 1))) :
    deltaH h (fun j ↦ r j * deltaH h x j) k + (lam * w k - q k) * x (k + 1) = 0 ↔
      (deltaH h mu k =
        -mu k *
          (h k *
              (deltaH h (fun j ↦ Real.sin (theta j)) k ^ 2 +
                deltaH h (fun j ↦ Real.cos (theta j)) k ^ 2) / 2 -
            1 / r k * Real.sin (theta (k + 1)) * Real.cos (theta k) +
            (lam * w k - q k) * h k / r k * Real.cos (theta (k + 1)) * Real.cos (theta k) +
            (lam * w k - q k) * Real.cos (theta (k + 1)) * Real.sin (theta k))) ∧
      (Real.sin (h k * deltaH h theta k) =
        h k / r k *
          (Real.cos (theta k) * Real.cos (theta (k + 1)) +
            (lam * w k - q k) * h k * Real.cos (theta k) * Real.sin (theta (k + 1)) +
            (lam * w k - q k) * r k * Real.sin (theta k) * Real.sin (theta (k + 1)))) := by
  have hdx : deltaH h x k =
      Real.sin (theta (k + 1)) * deltaH h mu k +
        mu k * deltaH h (fun j ↦ Real.sin (theta j)) k := by
    have h1 : deltaH h x k = deltaH h (fun j ↦ mu j * Real.sin (theta j)) k := by
      rw [deltaH_apply, hxk, hxk1, deltaH_apply]
    rw [h1, deltaH_mul_left]
  have hdrdx : deltaH h (fun j ↦ r j * deltaH h x j) k =
      Real.cos (theta (k + 1)) * deltaH h mu k +
        mu k * deltaH h (fun j ↦ Real.cos (theta j)) k := by
    have h1 : deltaH h (fun j ↦ r j * deltaH h x j) k =
        deltaH h (fun j ↦ mu j * Real.cos (theta j)) k := by
      rw [deltaH_apply, hrdxk, hrdxk1, deltaH_apply]
    rw [h1, deltaH_mul_left]
  have hx1_expr : x (k + 1) =
      h k * mu k / r k * Real.cos (theta k) + mu k * Real.sin (theta k) := by
    have hstep : x (k + 1) = x k + h k * deltaH h x k := by
      rw [deltaH_apply, mul_div_cancel₀ _ hk_h]
      ring
    have hdx_val : deltaH h x k = mu k * Real.cos (theta k) / r k := by
      rw [← hrdxk, mul_div_cancel_left₀ _ hk_r]
    rw [hstep, hxk, hdx_val]
    ring
  let A : ℝ :=
    Real.sin (theta (k + 1)) * deltaH h mu k +
      mu k * deltaH h (fun j ↦ Real.sin (theta j)) k -
      mu k * Real.cos (theta k) / r k
  let B : ℝ :=
    Real.cos (theta (k + 1)) * deltaH h mu k +
      mu k * deltaH h (fun j ↦ Real.cos (theta j)) k +
      (lam * w k - q k) * h k * mu k / r k * Real.cos (theta k) +
      (lam * w k - q k) * mu k * Real.sin (theta k)
  let ampRes : ℝ :=
    deltaH h mu k +
      mu k *
        (h k *
            (deltaH h (fun j ↦ Real.sin (theta j)) k ^ 2 +
              deltaH h (fun j ↦ Real.cos (theta j)) k ^ 2) / 2 -
          1 / r k * Real.sin (theta (k + 1)) * Real.cos (theta k) +
          (lam * w k - q k) * h k / r k * Real.cos (theta (k + 1)) * Real.cos (theta k) +
          (lam * w k - q k) * Real.cos (theta (k + 1)) * Real.sin (theta k))
  let phaseRes : ℝ :=
    Real.sin (h k * deltaH h theta k) -
      h k / r k *
        (Real.cos (theta k) * Real.cos (theta (k + 1)) +
          (lam * w k - q k) * h k * Real.cos (theta k) * Real.sin (theta (k + 1)) +
          (lam * w k - q k) * r k * Real.sin (theta k) * Real.sin (theta (k + 1)))
  have hA : A = 0 := by
    dsimp only [A]
    rw [← hdx, ← hrdxk, mul_div_cancel_left₀ _ hk_r, sub_self]
  have hB_eq : B = deltaH h (fun j ↦ r j * deltaH h x j) k + (lam * w k - q k) * x (k + 1) := by
    dsimp only [B]
    rw [hdrdx, hx1_expr]
    ring
  let M : Matrix (Fin 2) (Fin 2) ℝ := involutionMatrix (theta (k + 1))
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then A else B
  have hv0 : v 0 = A := rfl
  have hv1 : v 1 = B := by
    dsimp only [v]
    split_ifs with h
    · exact absurd h (by decide)
    · rfl
  have hMv0 : (M.mulVec v) 0 = ampRes := by
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, hv0, hv1]
    dsimp only [M]
    rw [involutionMatrix_zero_zero, involutionMatrix_zero_one]
    have hstep :
        Real.sin (theta (k + 1)) * A + Real.cos (theta (k + 1)) * B =
          (Real.sin (theta (k + 1)) ^ 2 + Real.cos (theta (k + 1)) ^ 2) * deltaH h mu k +
            mu k *
              (Real.sin (theta (k + 1)) * deltaH h (fun j ↦ Real.sin (theta j)) k +
                Real.cos (theta (k + 1)) * deltaH h (fun j ↦ Real.cos (theta j)) k) +
            mu k *
              (-1 / r k * Real.sin (theta (k + 1)) * Real.cos (theta k) +
                (lam * w k - q k) * h k / r k * Real.cos (theta (k + 1)) * Real.cos (theta k) +
                (lam * w k - q k) * Real.cos (theta (k + 1)) * Real.sin (theta k)) := by
      dsimp only [A, B]
      ring
    rw [hstep, Real.sin_sq_add_cos_sq, one_mul, sin_mul_deltaH_sin_add_cos_mul_deltaH_cos]
    dsimp only [ampRes]
    ring
  have hMv1 : (M.mulVec v) 1 = (mu k / h k) * phaseRes := by
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, hv0, hv1]
    dsimp only [M]
    rw [involutionMatrix_one_zero, involutionMatrix_one_one]
    have hstep :
        Real.cos (theta (k + 1)) * A - Real.sin (theta (k + 1)) * B =
          mu k * (Real.cos (theta (k + 1)) * deltaH h (fun j ↦ Real.sin (theta j)) k -
            Real.sin (theta (k + 1)) * deltaH h (fun j ↦ Real.cos (theta j)) k) -
            (mu k / r k) *
              (Real.cos (theta k) * Real.cos (theta (k + 1)) +
                (lam * w k - q k) * h k * Real.cos (theta k) * Real.sin (theta (k + 1)) +
                (lam * w k - q k) * r k * Real.sin (theta k) * Real.sin (theta (k + 1))) := by
      dsimp only [A, B]
      field_simp [hk_r]
      ring
    calc
      Real.cos (theta (k + 1)) * A + -Real.sin (theta (k + 1)) * B
          = Real.cos (theta (k + 1)) * A - Real.sin (theta (k + 1)) * B := by ring
      _ = _ := hstep
      _ = mu k * (Real.sin (h k * deltaH h theta k) / h k) -
            (mu k / r k) *
              (Real.cos (theta k) * Real.cos (theta (k + 1)) +
                (lam * w k - q k) * h k * Real.cos (theta k) * Real.sin (theta (k + 1)) +
                (lam * w k - q k) * r k * Real.sin (theta k) * Real.sin (theta (k + 1))) := by
          rw [cos_mul_deltaH_sin_sub_sin_mul_deltaH_cos]
      _ = (mu k / h k) * phaseRes := by
          dsimp only [phaseRes]
          field_simp [hk_h, hk_r]
  constructor
  · intro hde
    have hB : B = 0 := by rw [hB_eq]; exact hde
    have hv : v = 0 := by
      ext i
      fin_cases i
      · simpa [hv0] using hA
      · simpa [hv1] using hB
    have hMv : M.mulVec v = 0 := by rw [hv, Matrix.mulVec_zero]
    have h0 : ampRes = 0 := by rw [← hMv0, hMv, Pi.zero_apply]
    have h1 : (mu k / h k) * phaseRes = 0 := by rw [← hMv1, hMv, Pi.zero_apply]
    have hmuh : mu k / h k ≠ 0 := div_ne_zero hk_mu.ne' hk_h
    have hph : phaseRes = 0 := (mul_eq_zero.mp h1).resolve_left hmuh
    exact ⟨eq_neg_mul_of_add_eq_zero_left' h0, sub_eq_zero.mp hph⟩
  · rintro ⟨hamp, hph⟩
    have h0 : ampRes = 0 := by
      dsimp only [ampRes]
      rw [hamp]
      ring
    have h1 : phaseRes = 0 := sub_eq_zero.mpr hph
    have hMv : M.mulVec v = 0 := by
      ext i
      fin_cases i
      · simp [hMv0, h0]
      · simp [hMv1, h1]
    have hv : v = 0 := by
      have hinv := involutionMatrix_mulVec_mulVec (theta (k + 1)) v
      change M.mulVec (M.mulVec v) = v at hinv
      rw [hMv, Matrix.mulVec_zero] at hinv
      exact hinv.symm
    have hB : B = 0 := by
      have hv1' := congrFun hv 1
      rw [hv1, Pi.zero_apply] at hv1'
      exact hv1'
    rw [← hB_eq]
    exact hB
where
  eq_neg_mul_of_add_eq_zero_left' {a b c : ℝ} (h : a + b * c = 0) : a = -b * c := by
    linarith

/-- Equivalence between nontrivial solutions of the Sturm--Liouville difference equation
`SatisfiesSLDiffEqR` and the Prüfer system `IsPruferAmpEq ∧ IsPruferPhaseEq`. -/
theorem prufer_iff_diffEq {h r w q : ℕ → ℝ} {n : ℕ} {lam : ℝ} {x mu theta : ℕ → ℝ}
    (hh : ∀ k ≤ n, h k ≠ 0) (hr : ∀ k ≤ n, r k ≠ 0)
    (hrel : IsPruferRelation h r n x mu theta) :
    (IsNontrivialOnR n x ∧ SatisfiesSLDiffEqR h r w q n lam x) ↔
      IsPruferAmpEq h r w q n lam mu theta ∧ IsPruferPhaseEq h r w q n lam theta := by
  have hne : IsNontrivialOnR n x := isNontrivialOnR_of_isPruferRelation hrel
  have hstep : ∀ k < n,
      (deltaH h (fun j ↦ r j * deltaH h x j) k + (lam * w k - q k) * x (k + 1) = 0) ↔
        (deltaH h mu k =
          -mu k *
            (h k *
                (deltaH h (fun j ↦ Real.sin (theta j)) k ^ 2 +
                  deltaH h (fun j ↦ Real.cos (theta j)) k ^ 2) / 2 -
              1 / r k * Real.sin (theta (k + 1)) * Real.cos (theta k) +
              (lam * w k - q k) * h k / r k * Real.cos (theta (k + 1)) * Real.cos (theta k) +
              (lam * w k - q k) * Real.cos (theta (k + 1)) * Real.sin (theta k))) ∧
        (Real.sin (h k * deltaH h theta k) =
          h k / r k *
            (Real.cos (theta k) * Real.cos (theta (k + 1)) +
              (lam * w k - q k) * h k * Real.cos (theta k) * Real.sin (theta (k + 1)) +
              (lam * w k - q k) * r k * Real.sin (theta k) * Real.sin (theta (k + 1)))) := by
    intro k hk
    rcases hrel k hk.le with ⟨hmu, hxk, hrdxk⟩
    rcases hrel (k + 1) hk with ⟨_, hxk1, hrdxk1⟩
    exact prufer_step_iff (hh k hk.le) (hr k hk.le) hmu hxk hrdxk hxk1 hrdxk1
  have heq :
      SatisfiesSLDiffEqR h r w q n lam x ↔
        IsPruferAmpEq h r w q n lam mu theta ∧ IsPruferPhaseEq h r w q n lam theta := by
    rw [satisfiesSLDiffEqR_def, isPruferAmpEq_def, isPruferPhaseEq_def]
    constructor
    · intro hde
      exact ⟨fun k hk ↦ (hstep k hk).mp (hde k hk) |>.1,
        fun k hk ↦ (hstep k hk).mp (hde k hk) |>.2⟩
    · rintro ⟨hamp, hph⟩ k hk
      exact (hstep k hk).mpr ⟨hamp k hk, hph k hk⟩
  exact ⟨fun h ↦ heq.mp h.2, fun h ↦ ⟨hne, heq.mpr h⟩⟩

/-- Equivalence between nontrivial solutions of the Dirichlet Sturm--Liouville boundary value
problem `IsSturmLiouvilleSolR` and solutions of the Prüfer system `IsPruferAmpEq` and
`IsPruferPhaseEq` augmented with the Prüfer boundary conditions `sin (theta 0) = 0` and
`sin (theta n) + (h n / r n) * cos (theta n) = 0`. -/
theorem prufer_iff_sturmLiouvilleSolR {h r w q : ℕ → ℝ} {n : ℕ} {lam : ℝ} {x mu theta : ℕ → ℝ}
    (hh : ∀ k ≤ n, h k ≠ 0) (hr : ∀ k ≤ n, r k ≠ 0)
    (hrel : IsPruferRelation h r n x mu theta) :
    (IsNontrivialOnR n x ∧ IsSturmLiouvilleSolR h r w q n lam x) ↔
      IsPruferAmpEq h r w q n lam mu theta ∧
        IsPruferPhaseEq h r w q n lam theta ∧
        Real.sin (theta 0) = 0 ∧
        Real.sin (theta n) + (h n / r n) * Real.cos (theta n) = 0 := by
  rcases hrel 0 (Nat.zero_le n) with ⟨hmu0, hx0, _⟩
  rcases hrel n le_rfl with ⟨hmun, hxn, hrdxn⟩
  have hbc0 : x 0 = 0 ↔ Real.sin (theta 0) = 0 := by
    rw [hx0]
    exact mul_eq_zero_iff_left hmu0.ne'
  have hbcN : x (n + 1) = 0 ↔ Real.sin (theta n) + (h n / r n) * Real.cos (theta n) = 0 := by
    have hstep : x (n + 1) = x n + h n * deltaH h x n := by
      rw [deltaH_apply, mul_div_cancel₀ _ (hh n le_rfl)]
      ring
    have hdxn : deltaH h x n = mu n * Real.cos (theta n) / r n := by
      rw [← hrdxn, mul_div_cancel_left₀ _ (hr n le_rfl)]
    have hx_val :
        x (n + 1) = mu n * (Real.sin (theta n) + (h n / r n) * Real.cos (theta n)) := by
      rw [hstep, hxn, hdxn]
      ring
    rw [hx_val]
    exact mul_eq_zero_iff_left hmun.ne'
  rw [isSturmLiouvilleSolR_def, isDirichletOnR_def]
  have hdiff := prufer_iff_diffEq (w := w) (q := q) (lam := lam) hh hr hrel
  tauto

/-- Counterexample showing that without boundary conditions, a normalized Prüfer substitution
satisfying `IsPruferAmpEq` and `IsPruferPhaseEq` under all standing assumptions (`0 < h k`,
`r k ≠ 0`, `0 < w k`) need not satisfy the Dirichlet boundary value problem
`IsSturmLiouvilleSolR`. -/
theorem prufer_counterexample_without_boundary :
    ∃ (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (x mu theta : ℕ → ℝ),
      (∀ k, 0 < h k) ∧ (∀ k, r k ≠ 0) ∧ (∀ k, 0 < w k) ∧
        IsPruferSubstitution h r n x mu theta ∧
        IsPruferAmpEq h r w q n lam mu theta ∧
        IsPruferPhaseEq h r w q n lam theta ∧
        IsNontrivialOnR n x ∧ ¬ IsSturmLiouvilleSolR h r w q n lam x := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, 1, 0,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Real.pi / 2, ?_⟩
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ one_ne_zero, fun _ ↦ zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _
    refine ⟨zero_lt_one, by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_, ?_⟩
    · simp
    · simp
  · intro k _
    simp
  · intro k _
    simp
  · exact ⟨0, by omega, one_ne_zero⟩
  · intro hsol
    exact one_ne_zero hsol.2.1

/-- Counterexample showing that even when the left Dirichlet condition `x 0 = 0`
(`sin (theta 0) = 0`) holds, `IsPruferSubstitution`, `IsPruferAmpEq`, and `IsPruferPhaseEq` under
all standing assumptions (`0 < h k`, `r k ≠ 0`, `0 < w k`) still do not imply
`IsSturmLiouvilleSolR`. -/
theorem prufer_counterexample_with_left_boundary :
    ∃ (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (x mu theta : ℕ → ℝ),
      (∀ k, 0 < h k) ∧ (∀ k, r k ≠ 0) ∧ (∀ k, 0 < w k) ∧
        x 0 = 0 ∧ Real.sin (theta 0) = 0 ∧
        IsPruferSubstitution h r n x mu theta ∧
        IsPruferAmpEq h r w q n lam mu theta ∧
        IsPruferPhaseEq h r w q n lam theta ∧
        IsNontrivialOnR n x ∧ ¬ IsSturmLiouvilleSolR h r w q n lam x := by
  let h : ℕ → ℝ := fun _ ↦ 1
  let r : ℕ → ℝ := fun _ ↦ 1
  let w : ℕ → ℝ := fun _ ↦ 1
  let q : ℕ → ℝ := fun _ ↦ 0
  let x : ℕ → ℝ := fun k ↦ (k : ℝ)
  let mu : ℕ → ℝ := fun k ↦ if k = 0 then 1 else Real.sqrt 2
  let theta : ℕ → ℝ := fun k ↦ if k = 0 then 0 else Real.pi / 4
  have hdx : ∀ k, deltaH h x k = 1 := by
    intro k
    simp [deltaH_apply, h, x]
  have hsub : IsPruferSubstitution h r 1 x mu theta := by
    intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · have hmu0 : mu 0 = 1 := by simp [mu]
      have hth0 : theta 0 = 0 := by simp [theta]
      refine ⟨by rw [hmu0]; exact zero_lt_one, by rw [hth0],
        by rw [hth0]; linarith [Real.pi_pos], ?_, ?_⟩
      · simp [x, hmu0, hth0]
      · rw [hdx 0, hmu0, hth0]
        simp [r]
    · have hsq2 : 0 < Real.sqrt 2 := by positivity
      have hmul : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
        rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]
        norm_num
      have hth1 : theta 1 = Real.pi / 4 := by simp [theta]
      have hmu1 : mu 1 = Real.sqrt 2 := by simp [mu]
      refine ⟨by rw [hmu1]; exact hsq2, by rw [hth1]; linarith [Real.pi_pos],
        by rw [hth1]; linarith [Real.pi_pos], ?_, ?_⟩
      · rw [hmu1, hth1, Real.sin_pi_div_four, hmul]
        simp [x]
      · rw [hmu1, hth1, hdx 1, Real.cos_pi_div_four, hmul]
        simp [r]
  have hne : IsNontrivialOnR 1 x := ⟨1, by omega, by norm_num [x]⟩
  have hde : SatisfiesSLDiffEqR h r w q 1 0 x := by
    intro k _
    have hconst : (fun j ↦ r j * deltaH h x j) = fun _ ↦ (1 : ℝ) := by
      ext j
      rw [hdx j]
      simp [r]
    rw [hconst, deltaH_const]
    simp [w, q]
  have hprufer :=
    (prufer_iff_diffEq (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
      hsub.isPruferRelation).mp ⟨hne, hde⟩
  refine ⟨h, r, w, q, 1, 0, x, mu, theta, fun _ ↦ zero_lt_one, fun _ ↦ one_ne_zero,
    fun _ ↦ zero_lt_one, by simp [x], by simp [theta], hsub, hprufer.1, hprufer.2, hne, ?_⟩
  intro hsol
  have h2 := hsol.2.2
  norm_num [x] at h2

end PruferTheorem

/-! ### Unique Recovery of Amplitude from Phase -/

section Remark3_1

private def ampRecCoeff (h r w q : ℕ → ℝ) (lam : ℝ) (theta : ℕ → ℝ) (k : ℕ) : ℝ :=
  h k *
      (deltaH h (fun j ↦ Real.sin (theta j)) k ^ 2 +
        deltaH h (fun j ↦ Real.cos (theta j)) k ^ 2) / 2 -
    1 / r k * Real.sin (theta (k + 1)) * Real.cos (theta k) +
    (lam * w k - q k) * h k / r k * Real.cos (theta (k + 1)) * Real.cos (theta k) +
    (lam * w k - q k) * Real.cos (theta (k + 1)) * Real.sin (theta k)

private def ampSeq (h r w q : ℕ → ℝ) (lam : ℝ) (theta : ℕ → ℝ) (mu₀ : ℝ) : ℕ → ℝ
  | 0 => mu₀
  | k + 1 => ampSeq h r w q lam theta mu₀ k * (1 - h k * ampRecCoeff h r w q lam theta k)

private lemma extendFin_apply {n : ℕ} (mu : Fin (n + 1) → ℝ) {j : ℕ} (hj : j < n + 1) :
    (if h : j < n + 1 then mu ⟨j, h⟩ else 0) = mu ⟨j, hj⟩ := by
  split_ifs
  rfl

/-- Explicit `Fin (n + 1)` characterization of `IsPruferAmpEq` on the canonical zero-extension of
`mu : Fin (n + 1) → ℝ`. -/
lemma isPruferAmpEq_fin_iff {h r w q : ℕ → ℝ} {n : ℕ} {lam : ℝ}
    (mu : Fin (n + 1) → ℝ) (theta : ℕ → ℝ) :
    IsPruferAmpEq h r w q n lam
        (fun j ↦ if hj : j < n + 1 then mu ⟨j, hj⟩ else 0) theta ↔
      ∀ k (hk : k < n),
        (mu ⟨k + 1, Nat.add_lt_add_right hk 1⟩ - mu ⟨k, Nat.lt_succ_of_lt hk⟩) / h k =
          -mu ⟨k, Nat.lt_succ_of_lt hk⟩ *
            (h k *
                (deltaH h (fun j ↦ Real.sin (theta j)) k ^ 2 +
                  deltaH h (fun j ↦ Real.cos (theta j)) k ^ 2) / 2 -
              1 / r k * Real.sin (theta (k + 1)) * Real.cos (theta k) +
              (lam * w k - q k) * h k / r k * Real.cos (theta (k + 1)) * Real.cos (theta k) +
              (lam * w k - q k) * Real.cos (theta (k + 1)) * Real.sin (theta k)) := by
  rw [isPruferAmpEq_def]
  refine ⟨fun hamp k hk ↦ ?_, fun hamp k hk ↦ ?_⟩
  · have hk' := hamp k hk
    rw [deltaH_apply, extendFin_apply mu (Nat.add_lt_add_right hk 1),
      extendFin_apply mu (Nat.lt_succ_of_lt hk)] at hk'
    exact hk'
  · rw [deltaH_apply, extendFin_apply mu (Nat.add_lt_add_right hk 1),
      extendFin_apply mu (Nat.lt_succ_of_lt hk)]
    exact hamp k hk

/-- Given any phase sequence `theta` and initial amplitude `mu₀`, and nonzero step sizes `h k` for
`k < n`, there exists a unique `mu : Fin (n + 1) → ℝ` with `mu 0 = mu₀` satisfying the
`IsPruferAmpEq` recurrence for all `k < n`. -/
theorem existsUnique_amp_of_phase {h r w q : ℕ → ℝ} {n : ℕ} {lam : ℝ}
    (hh : ∀ k < n, h k ≠ 0) (theta : ℕ → ℝ) (mu₀ : ℝ) :
    ∃! mu : Fin (n + 1) → ℝ,
      mu 0 = mu₀ ∧
        IsPruferAmpEq h r w q n lam
          (fun j ↦ if hj : j < n + 1 then mu ⟨j, hj⟩ else 0) theta := by
  let muSol : Fin (n + 1) → ℝ := fun i ↦ ampSeq h r w q lam theta mu₀ i.1
  refine ⟨muSol, ⟨rfl, ?_⟩, ?_⟩
  · rw [isPruferAmpEq_fin_iff muSol theta]
    intro k hk
    change (ampSeq h r w q lam theta mu₀ (k + 1) - ampSeq h r w q lam theta mu₀ k) / h k =
      -ampSeq h r w q lam theta mu₀ k * ampRecCoeff h r w q lam theta k
    rw [ampSeq]
    have hhk : h k ≠ 0 := hh k hk
    field_simp [hhk]
    ring
  · rintro mu' ⟨hmu0, hamp⟩
    have huniq : ∀ k (hk : k < n + 1), mu' ⟨k, hk⟩ = ampSeq h r w q lam theta mu₀ k := by
      intro k
      induction k with
      | zero =>
        intro hk
        exact hmu0
      | succ k ih =>
        intro hk
        have hk_lt : k < n := Nat.lt_of_succ_lt_succ hk
        have hk_le : k < n + 1 := Nat.lt_succ_of_lt hk_lt
        have hstep := (isPruferAmpEq_fin_iff mu' theta).mp hamp k hk_lt
        change (mu' ⟨k + 1, hk⟩ - mu' ⟨k, hk_le⟩) / h k =
          -mu' ⟨k, hk_le⟩ * ampRecCoeff h r w q lam theta k at hstep
        have hhk : h k ≠ 0 := hh k hk_lt
        have hsol :
            mu' ⟨k + 1, hk⟩ =
              mu' ⟨k, hk_le⟩ * (1 - h k * ampRecCoeff h r w q lam theta k) := by
          field_simp [hhk] at hstep
          linarith
        rw [hsol, ih hk_le, ampSeq]
    ext ⟨k, hk⟩
    exact huniq k hk

end Remark3_1

section NonVacuity

/-- Concrete non-vacuity witness on a non-uniform grid with `n = 2` (`h 0 = 1`, `h 1 = 2`,
`h 2 = 1`), varying coefficients `r, w, q`, and eigenvalue `lam = 3`, showing that a normalized
Prüfer substitution satisfying `IsPruferAmpEq`, `IsPruferPhaseEq`, and both Prüfer Dirichlet
boundary conditions exists. -/
theorem nonuniform_n2_prufer_sol :
    let h : ℕ → ℝ := fun k ↦ if k = 1 then 2 else 1
    let r : ℕ → ℝ := fun k ↦ if k = 1 then 4 else 1
    let w : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let q : ℕ → ℝ := fun k ↦ (k : ℝ) + 4
    let x : ℕ → ℝ := fun k ↦ if k = 1 then 1 else if k = 2 then 2 else 0
    ∃ mu theta : ℕ → ℝ,
      IsPruferSubstitution h r 2 x mu theta ∧
        IsPruferAmpEq h r w q 2 3 mu theta ∧
        IsPruferPhaseEq h r w q 2 3 theta ∧
        Real.sin (theta 0) = 0 ∧
        Real.sin (theta 2) + (h 2 / r 2) * Real.cos (theta 2) = 0 := by
  intro h r w q x
  have hhr : ∀ k ≤ 2, h k ≠ 0 ∧ r k ≠ 0 := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [h, r]
  have hde : SatisfiesSLDiffEqR h r w q 2 3 x := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
      simp [deltaH_apply, h, r, w, q, x] <;> norm_num
  have hne : IsNontrivialOnR 2 x := ⟨1, by omega, by simp [x]⟩
  have hsol : IsSturmLiouvilleSolR h r w q 2 3 x := ⟨hde, by simp [x], by simp [x]⟩
  obtain ⟨mu, theta, hsub⟩ := exists_isPruferSubstitution hhr hde hne
  have hh_ne : ∀ k ≤ 2, h k ≠ 0 := fun k hk ↦ (hhr k hk).1
  have hr_ne : ∀ k ≤ 2, r k ≠ 0 := fun k hk ↦ (hhr k hk).2
  obtain ⟨hamp, hphase, hbc0, hbcN⟩ :=
    (prufer_iff_sturmLiouvilleSolR hh_ne hr_ne hsub.isPruferRelation).mp ⟨hne, hsol⟩
  exact ⟨mu, theta, hsub, hamp, hphase, hbc0, hbcN⟩

end NonVacuity

end

end Papers.arxiv_2607_15300
