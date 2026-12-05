module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, A. Habbal, M. Jahid, L.
   Maniar, A. Ratnani, "Backward problem for a degenerate viscous Hamilton-Jacobi equation:
   stability and numerical identification", arXiv:2603.09509v1, https://arxiv.org/abs/2603.09509v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Conjugate Gradient and Van Cittert Iterative Identification Algorithms

Formalizes the numerical iterative solvers in Section 5 (`Identication_HJ.tex:915-930,
1074-1086`) of `arXiv:2603.09509`:

1. Conjugate Gradient Algorithm 1 (`CGState`, `cgInit`, `cgStep`, `cgIter`, `cgRun` with
   discrepancy stopping `cgStopCond`), Hilbert-space Krylov subspace invariants, residual
   orthogonality and `T_ε`-conjugacy (`cgIter_residual_orthog`, `cgIter_dir_conjugate`), exact
   finite-dimensional match with `Matrix.cgIterate` for `T_ε = Aᵀ * A + ε • 1`, energy-norm and
   Tikhonov objective optimality, monotonicity, and finite-step exact convergence
   (`cgIter_eq_of_card_le`).
2. Van Cittert iteration (`vanCittertIter`, `vanCittertStop`) with monotone contraction residual
   bounds, geometric convergence to fixed points when `‖1 - γ Ψ‖ < 1`, and discrepancy stopping
   guarantee (`exists_vanCittertStop`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open Set Filter
open scoped Topology InnerProductSpace Matrix

/-! ### 1. Conjugate Gradient Algorithm 1 (`Identication_HJ.tex:915-930`) -/

section ConjugateGradientVal

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Regularized Tikhonov objective `J_ε(f) = (1 / 2) ‖Ψ f - uTδ‖² + (ε / 2) ‖f‖²`. -/
def tikhonovVal (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f : H) : ℝ :=
  (1 / 2 : ℝ) * ‖Ψ f - uTδ‖ ^ 2 + (ε / 2) * ‖f‖ ^ 2

theorem tikhonovVal_def (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f : H) :
    tikhonovVal Ψ ε uTδ f = (1 / 2 : ℝ) * ‖Ψ f - uTδ‖ ^ 2 + (ε / 2) * ‖f‖ ^ 2 := by
  unfold tikhonovVal; rfl

/-- Discrepancy principle stopping criterion (`J_ε(f) < ε' + ρ * E`, Algorithm 1 line 8). -/
def cgStopCond (Ψ : H →L[ℝ] H) (ε ε' ρ E : ℝ) (uTδ f : H) : Prop :=
  tikhonovVal Ψ ε uTδ f < ε' + ρ * E

theorem cgStopCond_iff (Ψ : H →L[ℝ] H) (ε ε' ρ E : ℝ) (uTδ f : H) :
    cgStopCond Ψ ε ε' ρ E uTδ f ↔ tikhonovVal Ψ ε uTδ f < ε' + ρ * E := by
  unfold cgStopCond; rfl

end ConjugateGradientVal

section ConjugateGradientAlg

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Fréchet gradient `J_ε'(f) = Ψ^* (Ψ f - uTδ) + ε f` in the Hilbert space `H`. -/
def tikhonovGrad (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f : H) : H :=
  (ContinuousLinearMap.adjoint Ψ) (Ψ f - uTδ) + ε • f

theorem tikhonovGrad_def (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f : H) :
    tikhonovGrad Ψ ε uTδ f = (ContinuousLinearMap.adjoint Ψ) (Ψ f - uTδ) + ε • f := by
  unfold tikhonovGrad; rfl

/-- Normal operator `T_ε = Ψ^* Ψ + ε id` associated with `J_ε`. -/
def tikhonovNormalOp (Ψ : H →L[ℝ] H) (ε : ℝ) : H →L[ℝ] H :=
  (ContinuousLinearMap.adjoint Ψ).comp Ψ + ε • ContinuousLinearMap.id ℝ H

theorem tikhonovNormalOp_def (Ψ : H →L[ℝ] H) (ε : ℝ) :
    tikhonovNormalOp Ψ ε =
      (ContinuousLinearMap.adjoint Ψ).comp Ψ + ε • ContinuousLinearMap.id ℝ H := by
  unfold tikhonovNormalOp; rfl

@[simp]
theorem tikhonovNormalOp_apply (Ψ : H →L[ℝ] H) (ε : ℝ) (x : H) :
    tikhonovNormalOp Ψ ε x = (ContinuousLinearMap.adjoint Ψ) (Ψ x) + ε • x := by
  rw [tikhonovNormalOp_def]; rfl

theorem tikhonovNormalOp_inner_self (Ψ : H →L[ℝ] H) (ε : ℝ) (x : H) :
    ⟪x, tikhonovNormalOp Ψ ε x⟫_ℝ = ‖Ψ x‖ ^ 2 + ε * ‖x‖ ^ 2 := by
  rw [tikhonovNormalOp_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem tikhonovNormalOp_inner_comm (Ψ : H →L[ℝ] H) (ε : ℝ) (x y : H) :
    ⟪tikhonovNormalOp Ψ ε x, y⟫_ℝ = ⟪x, tikhonovNormalOp Ψ ε y⟫_ℝ := by
  simp only [tikhonovNormalOp_apply, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
    inner_smul_left, inner_smul_right, conj_trivial]

theorem tikhonovGrad_eq_normalOp_sub (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f : H) :
    tikhonovGrad Ψ ε uTδ f =
      tikhonovNormalOp Ψ ε f - (ContinuousLinearMap.adjoint Ψ) uTδ := by
  rw [tikhonovGrad_def, tikhonovNormalOp_apply, map_sub]; abel

theorem tikhonovVal_hasFDerivAt (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f : H) :
    HasFDerivAt (tikhonovVal Ψ ε uTδ) (innerSL ℝ (tikhonovGrad Ψ ε uTδ f)) f := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hid : ∀ h : H, tikhonovVal Ψ ε uTδ (f + h) - tikhonovVal Ψ ε uTδ f -
      innerSL ℝ (tikhonovGrad Ψ ε uTδ f) h = (1 / 2 : ℝ) * ‖Ψ h‖ ^ 2 + (ε / 2) * ‖h‖ ^ 2 := by
    intro h
    rw [tikhonovVal_def, tikhonovVal_def, tikhonovGrad_def, innerSL_apply_apply, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, inner_smul_left, conj_trivial, Ψ.map_add,
      show Ψ f + Ψ h - uTδ = (Ψ f - uTδ) + Ψ h by abel, norm_add_sq_real, norm_add_sq_real]
    ring
  simp_rw [hid]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := (1 / 2 : ℝ) * ‖Ψ‖ ^ 2 + |ε| / 2 + 1
  have hM : 0 < M := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / M, div_pos hc hM, fun {h} hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hψ : ‖Ψ h‖ ^ 2 ≤ (‖Ψ‖ * ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (Ψ.le_opNorm h) 2
  have habs : |(1 / 2 : ℝ) * ‖Ψ h‖ ^ 2 + (ε / 2) * ‖h‖ ^ 2| ≤ M * ‖h‖ ^ 2 := by
    have htri := abs_add_le ((1 / 2 : ℝ) * ‖Ψ h‖ ^ 2) ((ε / 2) * ‖h‖ ^ 2)
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖Ψ h‖ ^ 2), abs_mul, abs_div, abs_two,
      abs_of_nonneg (sq_nonneg ‖h‖)] at htri
    dsimp only [M]; nlinarith [sq_nonneg ‖h‖]
  calc ‖(1 / 2 : ℝ) * ‖Ψ h‖ ^ 2 + (ε / 2) * ‖h‖ ^ 2‖
      = |(1 / 2 : ℝ) * ‖Ψ h‖ ^ 2 + (ε / 2) * ‖h‖ ^ 2| := Real.norm_eq_abs _
    _ ≤ M * ‖h‖ ^ 2 := habs
    _ = (M * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right ((le_div_iff₀' hM).mp hh.le) (norm_nonneg h)

/-- State of Conjugate Gradient Algorithm 1 (`f_n`, descent direction `p_n`, gradient `r_n`). -/
@[ext]
structure CGState (H : Type*) where
  /-- Current iterate $f_n$. -/
  f : H
  /-- Current conjugate descent direction $p_n$. -/
  p : H
  /-- Current Tikhonov gradient $r_n = J_\varepsilon'(f_n)$. -/
  r : H

/-- Initialization step of Conjugate Gradient Algorithm 1 (`p_0 = r_0 = J_ε'(f_0)`). -/
def cgInit (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f₀ : H) : CGState H :=
  let r₀ := tikhonovGrad Ψ ε uTδ f₀; ⟨f₀, r₀, r₀⟩

theorem cgInit_def (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f₀ : H) :
    cgInit Ψ ε uTδ f₀ = let r₀ := tikhonovGrad Ψ ε uTδ f₀; ⟨f₀, r₀, r₀⟩ := by
  unfold cgInit; rfl

/-- One step of Conjugate Gradient Algorithm 1 (`Identication_HJ.tex:922-928`). -/
def cgStep (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ : H) (s : CGState H) : CGState H :=
  let α := ‖s.r‖ ^ 2 / (‖Ψ s.p‖ ^ 2 + ε * ‖s.p‖ ^ 2)
  let f' := s.f - α • s.p
  let r' := tikhonovGrad Ψ ε uTδ f'
  let γ := ‖r'‖ ^ 2 / ‖s.r‖ ^ 2
  ⟨f', r' + γ • s.p, r'⟩

theorem cgStep_def (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ : H) (s : CGState H) :
    cgStep Ψ ε uTδ s =
      let α := ‖s.r‖ ^ 2 / (‖Ψ s.p‖ ^ 2 + ε * ‖s.p‖ ^ 2)
      let f' := s.f - α • s.p
      let r' := tikhonovGrad Ψ ε uTδ f'
      let γ := ‖r'‖ ^ 2 / ‖s.r‖ ^ 2
      ⟨f', r' + γ • s.p, r'⟩ := by unfold cgStep; rfl

/-- Unstopped sequence of Conjugate Gradient Algorithm 1 states. -/
def cgIter (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f₀ : H) : ℕ → CGState H
  | 0 => cgInit Ψ ε uTδ f₀
  | n + 1 => cgStep Ψ ε uTδ (cgIter Ψ ε uTδ f₀ n)

@[simp]
theorem cgIter_zero (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f₀ : H) :
    cgIter Ψ ε uTδ f₀ 0 = cgInit Ψ ε uTδ f₀ := by rw [cgIter]

theorem cgIter_succ (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f₀ : H) (n : ℕ) :
    cgIter Ψ ε uTδ f₀ (n + 1) = cgStep Ψ ε uTδ (cgIter Ψ ε uTδ f₀ n) := by rw [cgIter]

/-- Conjugate Gradient Algorithm 1 run with discrepancy stopping criterion. -/
def cgRun (Ψ : H →L[ℝ] H) (ε ε' ρ E : ℝ) (uTδ f₀ : H) : ℕ → CGState H
  | 0 => cgInit Ψ ε uTδ f₀
  | n + 1 =>
    let s := cgRun Ψ ε ε' ρ E uTδ f₀ n
    let _ := Classical.propDecidable (0 < n ∧ cgStopCond Ψ ε ε' ρ E uTδ s.f)
    if 0 < n ∧ cgStopCond Ψ ε ε' ρ E uTδ s.f then s else cgStep Ψ ε uTδ s

@[simp]
theorem cgRun_zero (Ψ : H →L[ℝ] H) (ε ε' ρ E : ℝ) (uTδ f₀ : H) :
    cgRun Ψ ε ε' ρ E uTδ f₀ 0 = cgInit Ψ ε uTδ f₀ := by rw [cgRun]

theorem cgRun_succ_of_stop (Ψ : H →L[ℝ] H) (ε ε' ρ E : ℝ) (uTδ f₀ : H) {n : ℕ}
    (hn : 0 < n) (hstop : cgStopCond Ψ ε ε' ρ E uTδ (cgRun Ψ ε ε' ρ E uTδ f₀ n).f) :
    cgRun Ψ ε ε' ρ E uTδ f₀ (n + 1) = cgRun Ψ ε ε' ρ E uTδ f₀ n := by
  rw [cgRun]; split_ifs with h
  · rfl
  · exact absurd ⟨hn, hstop⟩ h

theorem cgRun_succ_of_not_stop (Ψ : H →L[ℝ] H) (ε ε' ρ E : ℝ) (uTδ f₀ : H) {n : ℕ}
    (hnot : n = 0 ∨ ¬ cgStopCond Ψ ε ε' ρ E uTδ (cgRun Ψ ε ε' ρ E uTδ f₀ n).f) :
    cgRun Ψ ε ε' ρ E uTδ f₀ (n + 1) = cgStep Ψ ε uTδ (cgRun Ψ ε ε' ρ E uTδ f₀ n) := by
  rw [cgRun]; split_ifs with h
  · exfalso; rcases hnot with rfl | hns <;> [exact Nat.lt_irrefl 0 h.1; exact hns h.2]
  · rfl

theorem cgRun_eq_cgIter_of_not_stop (Ψ : H →L[ℝ] H) (ε ε' ρ E : ℝ) (uTδ f₀ : H) :
    ∀ k : ℕ, (∀ m : ℕ, 0 < m → m < k → ¬ cgStopCond Ψ ε ε' ρ E uTδ (cgIter Ψ ε uTδ f₀ m).f) →
      cgRun Ψ ε ε' ρ E uTδ f₀ k = cgIter Ψ ε uTδ f₀ k
  | 0, _ => by simp
  | n + 1, h => by
    have hn := cgRun_eq_cgIter_of_not_stop Ψ ε ε' ρ E uTδ f₀ n fun m hm0 hmn ↦
      h m hm0 (Nat.lt_succ_of_lt hmn)
    have hnot : n = 0 ∨ ¬ cgStopCond Ψ ε ε' ρ E uTδ (cgRun Ψ ε ε' ρ E uTδ f₀ n).f := by
      by_cases h0 : n = 0
      · exact Or.inl h0
      · exact Or.inr (hn ▸ h n (Nat.pos_of_ne_zero h0) (Nat.lt_succ_self n))
    rw [cgRun_succ_of_not_stop Ψ ε ε' ρ E uTδ f₀ hnot, cgIter_succ, hn]

theorem cgIter_r_eq_grad (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f₀ : H) (n : ℕ) :
    (cgIter Ψ ε uTδ f₀ n).r = tikhonovGrad Ψ ε uTδ (cgIter Ψ ε uTδ f₀ n).f := by
  cases n with
  | zero => rw [cgIter_zero, cgInit_def]
  | succ k => rw [cgIter_succ, cgStep_def]

omit [CompleteSpace H] in
private lemma apply_mem_krylovSubspace_succ (T : H →L[ℝ] H) (r₀ : H) {k : ℕ} {w : H}
    (hw : w ∈ Module.End.krylovSubspace (T : Module.End ℝ H) r₀ k) :
    T w ∈ Module.End.krylovSubspace (T : Module.End ℝ H) r₀ (k + 1) := by
  rw [Module.End.mem_krylovSubspace_iff_exists_degreeLT] at hw ⊢
  rcases hw with ⟨p, hp, hpw⟩
  refine ⟨Polynomial.X * p, ?_, ?_⟩
  · rw [Polynomial.mem_degreeLT] at hp ⊢
    rcases eq_or_ne p 0 with rfl | _
    · simp
    · calc (Polynomial.X * p).degree = Polynomial.X.degree + p.degree := Polynomial.degree_mul
        _ = (1 : ℕ) + p.degree := by simp
        _ < (1 : ℕ) + k := WithBot.add_lt_add_left (by simp) hp
        _ = (k + 1 : ℕ) := by norm_cast; omega
  · rw [map_mul, Polynomial.aeval_X]
    change (T : Module.End ℝ H) ((Polynomial.aeval (T : Module.End ℝ H) p) r₀) = T w
    rw [hpw]; rfl

private def cgRes (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f₀ : H) (k : ℕ) : H :=
  (ContinuousLinearMap.adjoint Ψ) uTδ - tikhonovNormalOp Ψ ε (cgIter Ψ ε uTδ f₀ k).f

private lemma cgRes_def (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f₀ : H) (k : ℕ) :
    cgRes Ψ ε uTδ f₀ k =
      (ContinuousLinearMap.adjoint Ψ) uTδ - tikhonovNormalOp Ψ ε (cgIter Ψ ε uTδ f₀ k).f := by
  unfold cgRes; rfl

private lemma cgIter_zero_absorb (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f₀ : H) {m : ℕ}
    (hm : (cgIter Ψ ε uTδ f₀ m).r = 0) :
    ∀ d : ℕ, (cgIter Ψ ε uTδ f₀ (m + d)).f = (cgIter Ψ ε uTδ f₀ m).f ∧
      (cgIter Ψ ε uTδ f₀ (m + d)).r = 0 ∧
      (0 < d → (cgIter Ψ ε uTδ f₀ (m + d)).p = 0)
  | 0 => ⟨rfl, hm, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
  | d + 1 => by
    obtain ⟨hf, hr, _⟩ := cgIter_zero_absorb Ψ ε uTδ f₀ hm d
    rw [show m + (d + 1) = (m + d) + 1 by omega, cgIter_succ, cgStep_def]
    dsimp only
    rw [hr, norm_zero, zero_pow two_ne_zero, zero_div, zero_smul, sub_zero, hf]
    have hgrad : tikhonovGrad Ψ ε uTδ (cgIter Ψ ε uTδ f₀ m).f = 0 := by
      rw [← cgIter_r_eq_grad]; exact hm
    simp [hgrad]

private lemma cgIter_step_eq (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f₀ : H) (k : ℕ) :
    let T := tikhonovNormalOp Ψ ε
    let s := cgIter Ψ ε uTδ f₀ k
    let s' := cgIter Ψ ε uTδ f₀ (k + 1)
    let r := cgRes Ψ ε uTδ f₀ k
    let r' := cgRes Ψ ε uTδ f₀ (k + 1)
    let α := ‖r‖ ^ 2 / ⟪s.p, T s.p⟫_ℝ
    let γ := ‖r'‖ ^ 2 / ‖r‖ ^ 2
    s.r = -r ∧ s'.f = s.f - α • s.p ∧ r' = r + α • T s.p ∧ s'.p = -r' + γ • s.p := by
  intro T s s' r r' α γ
  have hrk : s.r = -r := by
    dsimp only [s, r, T]; rw [cgRes_def, cgIter_r_eq_grad, tikhonovGrad_eq_normalOp_sub]; abel
  have hrk' : s'.r = -r' := by
    dsimp only [s', r', T]; rw [cgRes_def, cgIter_r_eq_grad, tikhonovGrad_eq_normalOp_sub]; abel
  have hf' : s'.f = s.f - α • s.p := by
    dsimp only [s', α]; rw [cgIter_succ, cgStep_def]; dsimp only
    rw [hrk, norm_neg, ← tikhonovNormalOp_inner_self Ψ ε s.p]
  have hreq : r' = r + α • T s.p := by
    dsimp only [r', r, T]; rw [cgRes_def, cgRes_def, hf', map_sub, map_smul]; abel
  have hp' : s'.p = -r' + γ • s.p := by
    have hs'_r : s'.r = tikhonovGrad Ψ ε uTδ
        (s.f - (‖s.r‖ ^ 2 / (‖Ψ s.p‖ ^ 2 + ε * ‖s.p‖ ^ 2)) • s.p) := by
      dsimp only [s']; rw [cgIter_succ, cgStep_def]
    dsimp only [s', γ]; rw [cgIter_succ, cgStep_def]; dsimp only
    rw [← hs'_r, hrk', hrk, norm_neg, norm_neg]
  exact ⟨hrk, hf', hreq, hp'⟩

private lemma cgIter_res_ne_zero_of_le (Ψ : H →L[ℝ] H) (ε : ℝ) (uTδ f₀ : H) {k n : ℕ}
    (hkn : k ≤ n) (hrn : cgRes Ψ ε uTδ f₀ n ≠ 0) : cgRes Ψ ε uTδ f₀ k ≠ 0 := by
  intro hzk
  have hrg := fun m ↦ (cgIter_step_eq Ψ ε uTδ f₀ m).1
  have habs := (cgIter_zero_absorb Ψ ε uTδ f₀ (by rw [hrg k, hzk, neg_zero]) (n - k)).2.1
  rw [Nat.add_sub_cancel' hkn, hrg n, neg_eq_zero] at habs
  exact hrn habs

private lemma cgIter_T_p_eq (Ψ : H →L[ℝ] H) {ε : ℝ} (hε : 0 < ε) (uTδ f₀ : H) (k : ℕ)
    (hrk : cgRes Ψ ε uTδ f₀ k ≠ 0)
    (hrpk : ⟪cgRes Ψ ε uTδ f₀ k, (cgIter Ψ ε uTδ f₀ k).p⟫_ℝ = -‖cgRes Ψ ε uTδ f₀ k‖ ^ 2) :
    ∃ αk : ℝ, 0 < αk ∧ tikhonovNormalOp Ψ ε (cgIter Ψ ε uTδ f₀ k).p =
      αk⁻¹ • (cgRes Ψ ε uTδ f₀ (k + 1) - cgRes Ψ ε uTδ f₀ k) := by
  have hpk0 : (cgIter Ψ ε uTδ f₀ k).p ≠ 0 := fun hz ↦ by
    rw [hz, inner_zero_right] at hrpk
    exact hrk (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
  have hTpk_pos : 0 < ⟪(cgIter Ψ ε uTδ f₀ k).p,
      tikhonovNormalOp Ψ ε (cgIter Ψ ε uTδ f₀ k).p⟫_ℝ := by
    rw [tikhonovNormalOp_inner_self]
    have hnp : 0 < ‖(cgIter Ψ ε uTδ f₀ k).p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpk0)
    nlinarith [sq_nonneg ‖Ψ (cgIter Ψ ε uTδ f₀ k).p‖]
  let αk := ‖cgRes Ψ ε uTδ f₀ k‖ ^ 2 /
    ⟪(cgIter Ψ ε uTδ f₀ k).p, tikhonovNormalOp Ψ ε (cgIter Ψ ε uTδ f₀ k).p⟫_ℝ
  have hαk_pos : 0 < αk := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hrk)) hTpk_pos
  refine ⟨αk, hαk_pos, ?_⟩
  rw [(cgIter_step_eq Ψ ε uTδ f₀ k).2.2.1, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ hαk_pos.ne', one_smul]

private lemma cgIter_invariant (Ψ : H →L[ℝ] H) {ε : ℝ} (hε : 0 < ε) (uTδ f₀ : H) (n : ℕ) :
    let T := tikhonovNormalOp Ψ ε
    let r₀ := (ContinuousLinearMap.adjoint Ψ) uTδ - T f₀
    ((cgIter Ψ ε uTδ f₀ n).f - f₀ ∈ Module.End.krylovSubspace (T : Module.End ℝ H) r₀ n) ∧
    ((cgIter Ψ ε uTδ f₀ n).p ∈ Module.End.krylovSubspace (T : Module.End ℝ H) r₀ (n + 1)) ∧
    (cgRes Ψ ε uTδ f₀ n ∈ Module.End.krylovSubspace (T : Module.End ℝ H) r₀ (n + 1)) ∧
    (∀ i < n, ⟪cgRes Ψ ε uTδ f₀ n, cgRes Ψ ε uTδ f₀ i⟫_ℝ = 0) ∧
    (∀ i < n, ⟪(cgIter Ψ ε uTδ f₀ n).p, T (cgIter Ψ ε uTδ f₀ i).p⟫_ℝ = 0) ∧
    (∀ i < n, ⟪cgRes Ψ ε uTδ f₀ n, (cgIter Ψ ε uTδ f₀ i).p⟫_ℝ = 0) ∧
    (⟪cgRes Ψ ε uTδ f₀ n, (cgIter Ψ ε uTδ f₀ n).p⟫_ℝ = -‖cgRes Ψ ε uTδ f₀ n‖ ^ 2) := by
  intro T r₀
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have hrg0 := (cgIter_step_eq Ψ ε uTδ f₀ 0).1
      have hf0 : (cgIter Ψ ε uTδ f₀ 0).f = f₀ := by rw [cgIter_zero, cgInit_def]
      have hp0 : (cgIter Ψ ε uTδ f₀ 0).p = -cgRes Ψ ε uTδ f₀ 0 := by
        rw [show (cgIter Ψ ε uTδ f₀ 0).p = (cgIter Ψ ε uTδ f₀ 0).r by
          rw [cgIter_zero, cgInit_def]]
        exact hrg0
      have hr0_mem :
          cgRes Ψ ε uTδ f₀ 0 ∈ Module.End.krylovSubspace (T : Module.End ℝ H) r₀ 1 := by
        rw [cgRes_def, hf0]; exact Module.End.mem_krylovSubspace_self le_rfl
      refine ⟨?_, ?_, hr0_mem, fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
        fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ hi ↦ absurd hi (Nat.not_lt_zero _), ?_⟩
      · rw [hf0, sub_self]; exact Submodule.zero_mem _
      · rw [hp0]; exact Submodule.neg_mem _ hr0_mem
      · rw [hp0, inner_neg_right, real_inner_self_eq_norm_sq]
    | succ m =>
      obtain ⟨hf_m, hp_m, hr_m, hrr_m, hpp_m, hrp_m, hrpm⟩ := ih m (Nat.lt_succ_self m)
      have hrg := fun k ↦ (cgIter_step_eq Ψ ε uTδ f₀ k).1
      by_cases hrm0 : cgRes Ψ ε uTδ f₀ m = 0
      · have habs := cgIter_zero_absorb Ψ ε uTδ f₀ (by rw [hrg m, hrm0, neg_zero]) 1
        have hr_eq : cgRes Ψ ε uTδ f₀ (m + 1) = 0 := by
          have h0 := habs.2.1; rw [hrg (m + 1), neg_eq_zero] at h0; exact h0
        have hp_eq : (cgIter Ψ ε uTδ f₀ (m + 1)).p = 0 := habs.2.2 zero_lt_one
        refine ⟨?_, ?_, ?_, fun i _ ↦ ?_, fun i _ ↦ ?_, fun i _ ↦ ?_, ?_⟩
        · rw [habs.1]; exact Module.End.krylovSubspace_mono _ _ (Nat.le_succ m) hf_m
        · rw [hp_eq]; exact Submodule.zero_mem _
        · rw [hr_eq]; exact Submodule.zero_mem _
        · rw [hr_eq, inner_zero_left]
        · rw [hp_eq, inner_zero_left]
        · rw [hr_eq, inner_zero_left]
        · rw [hr_eq, hp_eq, inner_zero_left, norm_zero, zero_pow two_ne_zero, neg_zero]
      · have hpm0 : (cgIter Ψ ε uTδ f₀ m).p ≠ 0 := fun h0 ↦ by
          rw [h0, inner_zero_right] at hrpm
          exact hrm0 (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
        have hTp_pos : 0 < ⟪(cgIter Ψ ε uTδ f₀ m).p, T (cgIter Ψ ε uTδ f₀ m).p⟫_ℝ := by
          rw [tikhonovNormalOp_inner_self]
          have hnp : 0 < ‖(cgIter Ψ ε uTδ f₀ m).p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpm0)
          nlinarith [sq_nonneg ‖Ψ (cgIter Ψ ε uTδ f₀ m).p‖]
        obtain ⟨_, hα_def, hr_step, hp_step⟩ := cgIter_step_eq Ψ ε uTδ f₀ m
        let α := ‖cgRes Ψ ε uTδ f₀ m‖ ^ 2 /
          ⟪(cgIter Ψ ε uTδ f₀ m).p, T (cgIter Ψ ε uTδ f₀ m).p⟫_ℝ
        have hf_mem' : (cgIter Ψ ε uTδ f₀ (m + 1)).f - f₀ ∈
            Module.End.krylovSubspace (T : Module.End ℝ H) r₀ (m + 1) := by
          rw [show (cgIter Ψ ε uTδ f₀ (m + 1)).f - f₀ =
              ((cgIter Ψ ε uTδ f₀ m).f - f₀) - α • (cgIter Ψ ε uTδ f₀ m).p by rw [hα_def]; abel]
          exact Submodule.sub_mem _ (Module.End.krylovSubspace_mono _ _ (Nat.le_succ m) hf_m)
            (Submodule.smul_mem _ _ hp_m)
        have hr_mem' : cgRes Ψ ε uTδ f₀ (m + 1) ∈
            Module.End.krylovSubspace (T : Module.End ℝ H) r₀ (m + 2) := by
          rw [hr_step]
          exact Submodule.add_mem _ (Module.End.krylovSubspace_mono _ _ (Nat.le_succ _) hr_m)
            (Submodule.smul_mem _ _ (apply_mem_krylovSubspace_succ T r₀ hp_m))
        have hp_mem' : (cgIter Ψ ε uTδ f₀ (m + 1)).p ∈
            Module.End.krylovSubspace (T : Module.End ℝ H) r₀ (m + 2) := by
          rw [hp_step]
          exact Submodule.add_mem _ (Submodule.neg_mem _ hr_mem')
            (Submodule.smul_mem _ _ (Module.End.krylovSubspace_mono _ _ (Nat.le_succ _) hp_m))
        have hrp' : ∀ i < m + 1, ⟪cgRes Ψ ε uTδ f₀ (m + 1), (cgIter Ψ ε uTδ f₀ i).p⟫_ℝ = 0 :=
          fun i hi ↦ by
            rw [hr_step, inner_add_left, inner_smul_left, conj_trivial]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
            · rw [hrp_m i him, zero_add, tikhonovNormalOp_inner_comm, hpp_m i him, mul_zero]
            · have hcomm :
                  ⟪tikhonovNormalOp Ψ ε (cgIter Ψ ε uTδ f₀ i).p, (cgIter Ψ ε uTδ f₀ i).p⟫_ℝ =
                  ⟪(cgIter Ψ ε uTδ f₀ i).p, tikhonovNormalOp Ψ ε (cgIter Ψ ε uTδ f₀ i).p⟫_ℝ :=
                real_inner_comm _ _
              rw [hrpm, hcomm, div_mul_cancel₀ _ hTp_pos.ne', neg_add_cancel]
        have hrr' : ∀ i < m + 1, ⟪cgRes Ψ ε uTδ f₀ (m + 1), cgRes Ψ ε uTδ f₀ i⟫_ℝ = 0 :=
          fun i hi ↦ by
            cases i with
            | zero =>
              have hp0 : cgRes Ψ ε uTδ f₀ 0 = -(cgIter Ψ ε uTδ f₀ 0).p := by
                rw [show (cgIter Ψ ε uTδ f₀ 0).p = (cgIter Ψ ε uTδ f₀ 0).r by
                  rw [cgIter_zero, cgInit_def], hrg 0, neg_neg]
              rw [hp0, inner_neg_right, hrp' 0 hi, neg_zero]
            | succ k =>
              have hr_k : cgRes Ψ ε uTδ f₀ (k + 1) = -(cgIter Ψ ε uTδ f₀ (k + 1)).p +
                  (‖cgRes Ψ ε uTδ f₀ (k + 1)‖ ^ 2 / ‖cgRes Ψ ε uTδ f₀ k‖ ^ 2) •
                    (cgIter Ψ ε uTδ f₀ k).p := by
                rw [(cgIter_step_eq Ψ ε uTδ f₀ k).2.2.2]; abel
              rw [hr_k, inner_add_right, inner_neg_right, inner_smul_right,
                hrp' (k + 1) hi, hrp' k (Nat.lt_of_succ_lt hi), neg_zero, mul_zero, add_zero]
        have hrpm' : ⟪cgRes Ψ ε uTδ f₀ (m + 1), (cgIter Ψ ε uTδ f₀ (m + 1)).p⟫_ℝ =
            -‖cgRes Ψ ε uTδ f₀ (m + 1)‖ ^ 2 := by
          rw [hp_step, inner_add_right, inner_neg_right, inner_smul_right,
            real_inner_self_eq_norm_sq, hrp' m (Nat.lt_succ_self m), mul_zero, add_zero]
        have hpp' : ∀ i < m + 1,
            ⟪(cgIter Ψ ε uTδ f₀ (m + 1)).p, T (cgIter Ψ ε uTδ f₀ i).p⟫_ℝ = 0 := fun i hi ↦ by
          by_cases hrm1 : cgRes Ψ ε uTδ f₀ (m + 1) = 0
          · have hp_zero : (cgIter Ψ ε uTδ f₀ (m + 1)).p = 0 := by
              rw [hp_step, hrm1, neg_zero, norm_zero, zero_pow two_ne_zero, zero_div, zero_smul,
                add_zero]
            rw [hp_zero, inner_zero_left]
          · have hTp_eq : ∀ k ≤ m, ∃ αk : ℝ, 0 < αk ∧ T (cgIter Ψ ε uTδ f₀ k).p =
                αk⁻¹ • (cgRes Ψ ε uTδ f₀ (k + 1) - cgRes Ψ ε uTδ f₀ k) := fun k hk ↦ by
              refine cgIter_T_p_eq Ψ hε uTδ f₀ k
                (cgIter_res_ne_zero_of_le Ψ ε uTδ f₀ (Nat.le_succ_of_le hk) hrm1) ?_
              rcases Nat.lt_or_eq_of_le hk with hlt | rfl
              · exact (ih k (Nat.lt_succ_of_lt hlt)).2.2.2.2.2.2
              · exact hrpm
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
            · obtain ⟨αi, _, hTpi⟩ := hTp_eq i him.le
              rw [hp_step, inner_add_left, inner_neg_left, inner_smul_left, hpp_m i him,
                mul_zero, add_zero, hTpi, inner_smul_right, inner_sub_right,
                hrr' (i + 1) (Nat.succ_lt_succ him), hrr' i hi, sub_zero, mul_zero, neg_zero]
            · obtain ⟨αi, hαi, hTpi⟩ := hTp_eq i le_rfl
              have heq_α : αi = ‖cgRes Ψ ε uTδ f₀ i‖ ^ 2 /
                  ⟪(cgIter Ψ ε uTδ f₀ i).p, T (cgIter Ψ ε uTδ f₀ i).p⟫_ℝ := by
                have hTp_ne : T (cgIter Ψ ε uTδ f₀ i).p ≠ 0 := fun h0 ↦ by
                  rw [h0, inner_zero_right] at hTp_pos; exact hTp_pos.false
                have huniq := hTpi
                rw [(cgIter_step_eq Ψ ε uTδ f₀ i).2.2.1, add_sub_cancel_left, smul_smul] at huniq
                have hsc : αi⁻¹ * (‖cgRes Ψ ε uTδ f₀ i‖ ^ 2 /
                    ⟪(cgIter Ψ ε uTδ f₀ i).p, T (cgIter Ψ ε uTδ f₀ i).p⟫_ℝ) = 1 :=
                  smul_left_injective ℝ hTp_ne (by dsimp only; rw [one_smul]; exact huniq.symm)
                exact (inv_mul_eq_one₀ hαi.ne').mp hsc
              rw [hp_step, inner_add_left, inner_neg_left, inner_smul_left]
              simp_rw [hTpi, inner_smul_right, inner_sub_right, conj_trivial]
              have hcomm1 : ⟪(cgIter Ψ ε uTδ f₀ i).p, cgRes Ψ ε uTδ f₀ (i + 1)⟫_ℝ =
                  ⟪cgRes Ψ ε uTδ f₀ (i + 1), (cgIter Ψ ε uTδ f₀ i).p⟫_ℝ := real_inner_comm _ _
              have hcomm2 : ⟪(cgIter Ψ ε uTδ f₀ i).p, cgRes Ψ ε uTδ f₀ i⟫_ℝ =
                  ⟪cgRes Ψ ε uTδ f₀ i, (cgIter Ψ ε uTδ f₀ i).p⟫_ℝ := real_inner_comm _ _
              rw [real_inner_self_eq_norm_sq, hrr' i (Nat.lt_succ_self i), hcomm1, hcomm2,
                hrp' i (Nat.lt_succ_self i), hrpm, sub_zero, zero_sub, heq_α]
              have hri_sq : ‖cgRes Ψ ε uTδ f₀ i‖ ^ 2 ≠ 0 :=
                (sq_pos_of_pos (norm_pos_iff.mpr hrm0)).ne'
              field_simp [hTp_pos.ne', hri_sq]; ring
        exact ⟨hf_mem', hp_mem', hr_mem', hrr', hpp', hrp', hrpm'⟩

theorem cgIter_sub_mem_krylovSubspace (Ψ : H →L[ℝ] H) {ε : ℝ} (hε : 0 < ε) (uTδ f₀ : H)
    (n : ℕ) :
    (cgIter Ψ ε uTδ f₀ n).f - f₀ ∈
      Module.End.krylovSubspace (tikhonovNormalOp Ψ ε : Module.End ℝ H)
        ((ContinuousLinearMap.adjoint Ψ) uTδ - tikhonovNormalOp Ψ ε f₀) n :=
  (cgIter_invariant Ψ hε uTδ f₀ n).1

theorem cgIter_residual_orthog (Ψ : H →L[ℝ] H) {ε : ℝ} (hε : 0 < ε) (uTδ f₀ : H)
    {i n : ℕ} (hi : i < n) :
    ⟪(ContinuousLinearMap.adjoint Ψ) uTδ - tikhonovNormalOp Ψ ε (cgIter Ψ ε uTδ f₀ n).f,
      (ContinuousLinearMap.adjoint Ψ) uTδ - tikhonovNormalOp Ψ ε (cgIter Ψ ε uTδ f₀ i).f⟫_ℝ =
      0 :=
  (cgIter_invariant Ψ hε uTδ f₀ n).2.2.2.1 i hi

theorem cgIter_dir_conjugate (Ψ : H →L[ℝ] H) {ε : ℝ} (hε : 0 < ε) (uTδ f₀ : H)
    {i n : ℕ} (hi : i < n) :
    ⟪(cgIter Ψ ε uTδ f₀ n).p, tikhonovNormalOp Ψ ε (cgIter Ψ ε uTδ f₀ i).p⟫_ℝ = 0 :=
  (cgIter_invariant Ψ hε uTδ f₀ n).2.2.2.2.1 i hi

theorem cgIter_residual_orthog_krylov (Ψ : H →L[ℝ] H) {ε : ℝ} (hε : 0 < ε) (uTδ f₀ : H)
    (n : ℕ) {w : H}
    (hw : w ∈ Module.End.krylovSubspace (tikhonovNormalOp Ψ ε : Module.End ℝ H)
      ((ContinuousLinearMap.adjoint Ψ) uTδ - tikhonovNormalOp Ψ ε f₀) n) :
    ⟪(ContinuousLinearMap.adjoint Ψ) uTδ - tikhonovNormalOp Ψ ε (cgIter Ψ ε uTδ f₀ n).f, w⟫_ℝ =
      0 := by
  change ⟪cgRes Ψ ε uTδ f₀ n, w⟫_ℝ = 0
  let T := tikhonovNormalOp Ψ ε
  let r₀ := (ContinuousLinearMap.adjoint Ψ) uTδ - T f₀
  have hrg := fun k ↦ (cgIter_step_eq Ψ ε uTδ f₀ k).1
  by_cases hrn : cgRes Ψ ε uTδ f₀ n = 0
  · rw [hrn, inner_zero_left]
  · have hinv := fun k ↦ cgIter_invariant Ψ hε uTδ f₀ k
    have hr_span : ∀ k, cgRes Ψ ε uTδ f₀ k ∈
        Submodule.span ℝ ((fun m ↦ (cgIter Ψ ε uTδ f₀ m).p) '' Set.Iio (k + 1)) := fun k ↦ by
      cases k with
      | zero =>
        have hp0 : cgRes Ψ ε uTδ f₀ 0 = -(cgIter Ψ ε uTδ f₀ 0).p := by
          rw [show (cgIter Ψ ε uTδ f₀ 0).p = (cgIter Ψ ε uTδ f₀ 0).r by
            rw [cgIter_zero, cgInit_def], hrg 0, neg_neg]
        rw [hp0]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
      | succ s =>
        have hrs : cgRes Ψ ε uTδ f₀ (s + 1) = -(cgIter Ψ ε uTδ f₀ (s + 1)).p +
            (‖cgRes Ψ ε uTδ f₀ (s + 1)‖ ^ 2 / ‖cgRes Ψ ε uTδ f₀ s‖ ^ 2) •
              (cgIter Ψ ε uTδ f₀ s).p := by
          rw [(cgIter_step_eq Ψ ε uTδ f₀ s).2.2.2]; abel
        rw [hrs]
        exact Submodule.add_mem _
          (Submodule.neg_mem _ (Submodule.subset_span ⟨s + 1, by simp, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, by simp, rfl⟩))
    have hpow : ∀ j : ℕ, j < n → ((T : Module.End ℝ H) ^ j) r₀ ∈
        Submodule.span ℝ ((fun m ↦ (cgIter Ψ ε uTδ f₀ m).p) '' Set.Iio (j + 1)) := by
      intro j hj
      induction j with
      | zero =>
        simp only [pow_zero, one_apply_eq_self]
        rw [show r₀ = cgRes Ψ ε uTδ f₀ 0 by rw [cgRes_def, cgIter_zero, cgInit_def]]
        exact hr_span 0
      | succ k ihk =>
        rw [pow_succ', mul_apply_eq_comp]
        have hmap : T (((T : Module.End ℝ H) ^ k) r₀) ∈
            (Submodule.span ℝ ((fun m ↦ (cgIter Ψ ε uTδ f₀ m).p) '' Set.Iio (k + 1))).map
              (T : Module.End ℝ H) :=
          Submodule.mem_map_of_mem (ihk (Nat.lt_of_succ_lt hj))
        refine Submodule.map_le_iff_le_comap.mpr ?_ hmap
        rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap]
        change i < k + 1 at hi
        obtain ⟨αi, _, hTpi⟩ := cgIter_T_p_eq Ψ hε uTδ f₀ i
          (cgIter_res_ne_zero_of_le Ψ ε uTδ f₀ (hi.trans hj).le hrn) (hinv i).2.2.2.2.2.2
        change T (cgIter Ψ ε uTδ f₀ i).p ∈ _
        rw [hTpi]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
        · exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (by omega)))
            (hr_span (i + 1))
        · exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (by omega))) (hr_span i)
    have hK_le : Module.End.krylovSubspace (T : Module.End ℝ H) r₀ n ≤
        Submodule.span ℝ ((fun m ↦ (cgIter Ψ ε uTδ f₀ m).p) '' Set.Iio n) := by
      rw [Module.End.krylovSubspace_def, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      change j < n at hj
      exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (by omega))) (hpow j hj)
    refine Submodule.span_induction ?_ (by rw [inner_zero_right])
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) (hK_le hw)
    rintro _ ⟨i, hi, rfl⟩
    exact (hinv n).2.2.2.2.2.1 i hi

end ConjugateGradientAlg

section FiniteDimCG

/-- Finite-dimensional regularized normal matrix `T_ε = Aᵀ * A + ε • 1`. -/
def tikhonovNormalMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ) :
    Matrix (Fin N) (Fin N) ℝ := Aᵀ * A + ε • (1 : Matrix (Fin N) (Fin N) ℝ)

theorem tikhonovNormalMatrix_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ) :
    tikhonovNormalMatrix A ε = Aᵀ * A + ε • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  unfold tikhonovNormalMatrix; rfl

theorem tikhonovNormalMatrix_isHermitian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ) :
    (tikhonovNormalMatrix A ε).IsHermitian := by
  rw [tikhonovNormalMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_smul, Matrix.transpose_one]

theorem tikhonovNormalMatrix_posDef {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {ε : ℝ} (hε : 0 < ε) : (tikhonovNormalMatrix A ε).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (tikhonovNormalMatrix_isHermitian A ε)
    fun x hx ↦ ?_
  rw [tikhonovNormalMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, star_trivial, smul_eq_mul]
  have h1 : 0 ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h2 : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [dotProduct]
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  nlinarith

theorem toContinuousLinearMap_toEuclideanLin_adjoint {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ContinuousLinearMap.adjoint (A.toEuclideanLin.toContinuousLinearMap) =
      Aᵀ.toEuclideanLin.toContinuousLinearMap := by
  ext1 x
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

theorem tikhonovNormalOp_eq_tikhonovNormalMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    tikhonovNormalOp A.toEuclideanLin.toContinuousLinearMap ε x =
      (tikhonovNormalMatrix A ε).toEuclideanLin x := by
  rw [tikhonovNormalOp_apply, toContinuousLinearMap_toEuclideanLin_adjoint,
    tikhonovNormalMatrix_def]
  change Aᵀ.toEuclideanLin (A.toEuclideanLin x) + ε • x =
    (Matrix.toLpLin 2 2 (Aᵀ * A + ε • (1 : Matrix (Fin N) (Fin N) ℝ))) x
  rw [map_add, map_smul, Matrix.toLpLin_mul_same, Matrix.toLpLin_one, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply]

theorem tikhonovVal_sub_min_eq_energyNorm_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {ε : ℝ} (hε : 0 < ε) (uTδ f : EuclideanSpace ℝ (Fin N)) :
    let T := tikhonovNormalMatrix A ε
    let b := Aᵀ.toEuclideanLin uTδ
    let f_star := T⁻¹.toEuclideanLin b
    tikhonovVal A.toEuclideanLin.toContinuousLinearMap ε uTδ f -
        tikhonovVal A.toEuclideanLin.toContinuousLinearMap ε uTδ f_star =
      (1 / 2 : ℝ) * (T.energyNorm (f - f_star)) ^ 2 := by
  intro T b f_star
  let Ψ := A.toEuclideanLin.toContinuousLinearMap
  have hdet : IsUnit T.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (tikhonovNormalMatrix_posDef A hε).isUnit
  have hTf : T.toEuclideanLin f_star = b := by
    change (Matrix.toLpLin 2 2 T) ((Matrix.toLpLin 2 2 T⁻¹) b) = b
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hdet,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hgrad0 : tikhonovGrad Ψ ε uTδ f_star = 0 := by
    rw [tikhonovGrad_eq_normalOp_sub, tikhonovNormalOp_eq_tikhonovNormalMatrix,
      toContinuousLinearMap_toEuclideanLin_adjoint]
    change T.toEuclideanLin f_star - b = 0; rw [hTf, sub_self]
  let e := f - f_star
  have hfe : f = f_star + e := by dsimp only [e]; abel
  have horth : ⟪Ψ f_star - uTδ, Ψ e⟫_ℝ + ε * ⟪f_star, e⟫_ℝ = 0 := by
    have h0 : ⟪tikhonovGrad Ψ ε uTδ f_star, e⟫_ℝ = 0 := by rw [hgrad0, inner_zero_left]
    rw [tikhonovGrad_def, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      inner_smul_left, conj_trivial] at h0
    exact h0
  have he1 : ‖Ψ f - uTδ‖ ^ 2 =
      ‖Ψ f_star - uTδ‖ ^ 2 + 2 * ⟪Ψ f_star - uTδ, Ψ e⟫_ℝ + ‖Ψ e‖ ^ 2 := by
    rw [hfe, map_add, show Ψ f_star + Ψ e - uTδ = (Ψ f_star - uTδ) + Ψ e by abel,
      norm_add_sq_real]
  have he2 : ‖f‖ ^ 2 = ‖f_star‖ ^ 2 + 2 * ⟪f_star, e⟫_ℝ + ‖e‖ ^ 2 := by
    rw [hfe, norm_add_sq_real]
  have henergy : (T.energyNorm e) ^ 2 = ‖Ψ e‖ ^ 2 + ε * ‖e‖ ^ 2 := by
    rw [Matrix.energyNorm_def, RCLike.re_to_real, Real.sq_sqrt]
    · rw [← tikhonovNormalOp_eq_tikhonovNormalMatrix, tikhonovNormalOp_inner_self]
    · rw [← tikhonovNormalOp_eq_tikhonovNormalMatrix, tikhonovNormalOp_inner_self]; positivity
  rw [tikhonovVal_def, tikhonovVal_def, he1, he2, henergy]
  linear_combination horth

theorem cgIter_eq_matrix_cgIterate {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {ε : ℝ} (hε : 0 < ε) (uTδ f₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    (cgIter A.toEuclideanLin.toContinuousLinearMap ε uTδ f₀ k).f =
      (tikhonovNormalMatrix A ε).cgIterate (Aᵀ.toEuclideanLin uTδ) f₀ k := by
  let Ψ := A.toEuclideanLin.toContinuousLinearMap
  let T := tikhonovNormalMatrix A ε
  let b := Aᵀ.toEuclideanLin uTδ
  have hT := tikhonovNormalMatrix_posDef A hε
  have hTop :
      (tikhonovNormalOp Ψ ε : Module.End ℝ (EuclideanSpace ℝ (Fin N))) = T.toEuclideanLin :=
    LinearMap.ext (tikhonovNormalOp_eq_tikhonovNormalMatrix A ε)
  have hTop_app : ∀ x, tikhonovNormalOp Ψ ε x = T.toEuclideanLin x :=
    tikhonovNormalOp_eq_tikhonovNormalMatrix A ε
  have hadj : (ContinuousLinearMap.adjoint Ψ) uTδ = b := by
    rw [toContinuousLinearMap_toEuclideanLin_adjoint]; rfl
  have hmem : (cgIter Ψ ε uTδ f₀ k).f - f₀ ∈
      Module.End.krylovSubspace T.toEuclideanLin (b - T.toEuclideanLin f₀) k := by
    have h0 := cgIter_sub_mem_krylovSubspace Ψ hε uTδ f₀ k; rwa [hTop, hTop_app f₀, hadj] at h0
  have horth : ∀ w ∈ Module.End.krylovSubspace T.toEuclideanLin (b - T.toEuclideanLin f₀) k,
      ⟪b - T.toEuclideanLin (cgIter Ψ ε uTδ f₀ k).f, w⟫_ℝ = 0 := fun w hw ↦ by
    have hw' : w ∈ Module.End.krylovSubspace (tikhonovNormalOp Ψ ε : Module.End ℝ _)
        ((ContinuousLinearMap.adjoint Ψ) uTδ - tikhonovNormalOp Ψ ε f₀) k := by
      rwa [hTop, hTop_app f₀, hadj]
    have h0 := cgIter_residual_orthog_krylov Ψ hε uTδ f₀ k hw'; rwa [hTop_app _, hadj] at h0
  exact (((Matrix.existsUnique_cgIterate_orthog hT b f₀ k).2 _ hmem).2).mp horth

theorem cgIter_isLeast_energyNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {ε : ℝ} (hε : 0 < ε) (uTδ f₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    let T := tikhonovNormalMatrix A ε
    let f_star := T⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin uTδ)
    let e₀ := f₀ - f_star
    IsLeast
      ((fun p : Polynomial ℝ ↦ T.energyNorm ((Polynomial.aeval T.toEuclideanLin p) e₀)) ''
        Polynomial.residualPolySet ℝ k)
      (T.energyNorm ((cgIter A.toEuclideanLin.toContinuousLinearMap ε uTδ f₀ k).f - f_star)) := by
  rw [cgIter_eq_matrix_cgIterate A hε uTδ f₀ k]
  exact Matrix.isLeast_energyNorm_cgIterate_sub (tikhonovNormalMatrix_posDef A hε)
    (Aᵀ.toEuclideanLin uTδ) f₀ k

theorem cgIter_isLeast_tikhonovVal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {ε : ℝ} (hε : 0 < ε) (uTδ f₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    let T := tikhonovNormalMatrix A ε
    let b := Aᵀ.toEuclideanLin uTδ
    ∀ f : EuclideanSpace ℝ (Fin N),
      f - f₀ ∈ Module.End.krylovSubspace T.toEuclideanLin (b - T.toEuclideanLin f₀) k →
        tikhonovVal A.toEuclideanLin.toContinuousLinearMap ε uTδ
            (cgIter A.toEuclideanLin.toContinuousLinearMap ε uTδ f₀ k).f ≤
          tikhonovVal A.toEuclideanLin.toContinuousLinearMap ε uTδ f := by
  intro T b f hf
  have hT := tikhonovNormalMatrix_posDef A hε
  let f_star := T⁻¹.toEuclideanLin b
  have he_le : T.energyNorm (T.cgIterate b f₀ k - f_star) ≤ T.energyNorm (f - f_star) :=
    (((Matrix.existsUnique_cgIterate_orthog hT b f₀ k).2 (T.cgIterate b f₀ k)
      (Matrix.cgIterate_sub_mem_krylovSubspace hT b f₀ k)).1.mpr
      (fun _ hw ↦ Matrix.cgIterate_orthog hT b f₀ k hw)) f hf
  have hsq_le := pow_le_pow_left₀ (Matrix.energyNorm_nonneg _ _) he_le 2
  have hval_cg := tikhonovVal_sub_min_eq_energyNorm_sq A hε uTδ (T.cgIterate b f₀ k)
  have hval_f := tikhonovVal_sub_min_eq_energyNorm_sq A hε uTδ f
  rw [cgIter_eq_matrix_cgIterate A hε uTδ f₀ k]
  linarith

theorem cgIter_tikhonovVal_antitone {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {ε : ℝ} (hε : 0 < ε) (uTδ f₀ : EuclideanSpace ℝ (Fin N)) {j k : ℕ} (hjk : j ≤ k) :
    tikhonovVal A.toEuclideanLin.toContinuousLinearMap ε uTδ
        (cgIter A.toEuclideanLin.toContinuousLinearMap ε uTδ f₀ k).f ≤
      tikhonovVal A.toEuclideanLin.toContinuousLinearMap ε uTδ
        (cgIter A.toEuclideanLin.toContinuousLinearMap ε uTδ f₀ j).f := by
  let Ψ := A.toEuclideanLin.toContinuousLinearMap
  let T := tikhonovNormalMatrix A ε
  let b := Aᵀ.toEuclideanLin uTδ
  have hmemj := cgIter_sub_mem_krylovSubspace Ψ hε uTδ f₀ j
  have hTop : (tikhonovNormalOp Ψ ε : Module.End ℝ _) = T.toEuclideanLin :=
    LinearMap.ext (tikhonovNormalOp_eq_tikhonovNormalMatrix A ε)
  have hTop_app : ∀ x, tikhonovNormalOp Ψ ε x = T.toEuclideanLin x :=
    tikhonovNormalOp_eq_tikhonovNormalMatrix A ε
  have hadj : (ContinuousLinearMap.adjoint Ψ) uTδ = b := by
    rw [toContinuousLinearMap_toEuclideanLin_adjoint]; rfl
  rw [hTop, hTop_app f₀, hadj] at hmemj
  exact cgIter_isLeast_tikhonovVal A hε uTδ f₀ k _ (Module.End.krylovSubspace_mono _ _ hjk hmemj)

theorem cgIter_eq_of_card_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {ε : ℝ} (hε : 0 < ε) (uTδ f₀ : EuclideanSpace ℝ (Fin N)) {k : ℕ} (hk : N ≤ k) :
    (cgIter A.toEuclideanLin.toContinuousLinearMap ε uTδ f₀ k).f =
      (tikhonovNormalMatrix A ε)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin uTδ) := by
  rw [cgIter_eq_matrix_cgIterate A hε uTδ f₀ k]
  exact Matrix.cgIterate_eq_of_card_le (tikhonovNormalMatrix_posDef A hε) (Aᵀ.toEuclideanLin uTδ)
    f₀ (by simpa using hk)

theorem exists_cgRun_stop_of_min_lt {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℝ)
    {ε : ℝ} (hε : 0 < ε) (ε' ρ E : ℝ) (uTδ f₀ : EuclideanSpace ℝ (Fin N))
    (hmin : tikhonovVal A.toEuclideanLin.toContinuousLinearMap ε uTδ
      ((tikhonovNormalMatrix A ε)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin uTδ)) < ε' + ρ * E) :
    ∃ m ≤ N, 0 < m ∧ cgStopCond A.toEuclideanLin.toContinuousLinearMap ε ε' ρ E uTδ
      (cgRun A.toEuclideanLin.toContinuousLinearMap ε ε' ρ E uTδ f₀ m).f := by
  let Ψ := A.toEuclideanLin.toContinuousLinearMap
  by_cases hex : ∃ m ≤ N, 0 < m ∧
      cgStopCond Ψ ε ε' ρ E uTδ (cgIter Ψ ε uTδ f₀ m).f
  · let _ := Classical.propDecidable
    let m₀ := Nat.find hex
    have hm0 := Nat.find_spec hex
    have hnot : ∀ i : ℕ, 0 < i → i < m₀ →
        ¬ cgStopCond Ψ ε ε' ρ E uTδ (cgIter Ψ ε uTδ f₀ i).f := fun i hi0 him ↦ by
      have hmin' := Nat.find_min hex him
      push Not at hmin'
      exact hmin' (Nat.le_trans him.le hm0.1) hi0
    refine ⟨m₀, hm0.1, hm0.2.1, ?_⟩
    rw [cgRun_eq_cgIter_of_not_stop Ψ ε ε' ρ E uTδ f₀ m₀ hnot]
    exact hm0.2.2
  · exfalso
    exact hex ⟨N, le_rfl, hN, by
      rw [cgStopCond_iff, cgIter_eq_of_card_le A hε uTδ f₀ le_rfl]; exact hmin⟩

end FiniteDimCG

/-! ### 2. Van Cittert iteration (`Identication_HJ.tex:1074-1086`) -/

section VanCittert

/-- Van Cittert iteration (`Identication_HJ.tex:1076-1079`): `f_1 = γ uTδ` (indexed at `0`)
and `f_{n+1} = f_n + γ (uTδ - Ψ(f_n))`. -/
def vanCittertIter {H : Type*} [AddCommGroup H] [Module ℝ H]
    (Ψ : H → H) (γ : ℝ) (uTδ : H) : ℕ → H
  | 0 => γ • uTδ
  | n + 1 => vanCittertIter Ψ γ uTδ n + γ • (uTδ - Ψ (vanCittertIter Ψ γ uTδ n))

@[simp]
theorem vanCittertIter_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (Ψ : H → H) (γ : ℝ) (uTδ : H) : vanCittertIter Ψ γ uTδ 0 = γ • uTδ := by rw [vanCittertIter]

theorem vanCittertIter_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (Ψ : H → H) (γ : ℝ) (uTδ : H) (n : ℕ) :
    vanCittertIter Ψ γ uTδ (n + 1) =
      vanCittertIter Ψ γ uTδ n + γ • (uTδ - Ψ (vanCittertIter Ψ γ uTδ n)) := by
  rw [vanCittertIter]

/-- Van Cittert residual norm `‖uTδ - Ψ(f)‖`. -/
def vanCittertResidual {H : Type*} [NormedAddCommGroup H] (Ψ : H → H) (uTδ f : H) : ℝ :=
  ‖uTδ - Ψ f‖

theorem vanCittertResidual_def {H : Type*} [NormedAddCommGroup H] (Ψ : H → H) (uTδ f : H) :
    vanCittertResidual Ψ uTδ f = ‖uTδ - Ψ f‖ := by unfold vanCittertResidual; rfl

theorem vanCittertResidual_nonneg {H : Type*} [NormedAddCommGroup H] (Ψ : H → H) (uTδ f : H) :
    0 ≤ vanCittertResidual Ψ uTδ f := norm_nonneg _

/-- Discrepancy principle stopping criterion for Van Cittert iteration (`L1084`). -/
def vanCittertStop {H : Type*} [NormedAddCommGroup H]
    (Ψ : H → H) (ε' ρ E : ℝ) (uTδ f : H) : Prop :=
  vanCittertResidual Ψ uTδ f ≤ ε' + ρ * E

theorem vanCittertStop_iff {H : Type*} [NormedAddCommGroup H]
    (Ψ : H → H) (ε' ρ E : ℝ) (uTδ f : H) :
    vanCittertStop Ψ ε' ρ E uTδ f ↔ ‖uTδ - Ψ f‖ ≤ ε' + ρ * E := by
  unfold vanCittertStop vanCittertResidual; rfl

theorem vanCittertResidual_succ_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Ψ : H →L[ℝ] H) (γ : ℝ) (uTδ : H) (n : ℕ) :
    uTδ - Ψ (vanCittertIter (⇑Ψ) γ uTδ (n + 1)) =
      (ContinuousLinearMap.id ℝ H - γ • Ψ) (uTδ - Ψ (vanCittertIter (⇑Ψ) γ uTδ n)) := by
  rw [vanCittertIter_succ, map_add, map_smul, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
  module

theorem vanCittertResidual_succ_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Ψ : H →L[ℝ] H) (γ : ℝ) (uTδ : H) (n : ℕ) :
    vanCittertResidual (⇑Ψ) uTδ (vanCittertIter (⇑Ψ) γ uTδ (n + 1)) ≤
      ‖ContinuousLinearMap.id ℝ H - γ • Ψ‖ *
        vanCittertResidual (⇑Ψ) uTδ (vanCittertIter (⇑Ψ) γ uTδ n) := by
  rw [vanCittertResidual_def, vanCittertResidual_def, vanCittertResidual_succ_eq]
  exact (ContinuousLinearMap.id ℝ H - γ • Ψ).le_opNorm _

theorem vanCittertResidual_le_pow {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Ψ : H →L[ℝ] H) (γ : ℝ) (uTδ : H) (n : ℕ) :
    vanCittertResidual (⇑Ψ) uTδ (vanCittertIter (⇑Ψ) γ uTδ n) ≤
      ‖ContinuousLinearMap.id ℝ H - γ • Ψ‖ ^ n *
        vanCittertResidual (⇑Ψ) uTδ (γ • uTδ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc vanCittertResidual (⇑Ψ) uTδ (vanCittertIter (⇑Ψ) γ uTδ (k + 1))
        ≤ ‖ContinuousLinearMap.id ℝ H - γ • Ψ‖ *
            vanCittertResidual (⇑Ψ) uTδ (vanCittertIter (⇑Ψ) γ uTδ k) :=
          vanCittertResidual_succ_le Ψ γ uTδ k
      _ ≤ ‖ContinuousLinearMap.id ℝ H - γ • Ψ‖ *
            (‖ContinuousLinearMap.id ℝ H - γ • Ψ‖ ^ k *
              vanCittertResidual (⇑Ψ) uTδ (γ • uTδ)) :=
          mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖ContinuousLinearMap.id ℝ H - γ • Ψ‖ ^ (k + 1) *
            vanCittertResidual (⇑Ψ) uTδ (γ • uTδ) := by ring

theorem vanCittert_opNorm_le_one_of_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Ψ : H →L[ℝ] H)
    (hpos : ∀ x : H, 0 ≤ ⟪x, Ψ x⟫_ℝ) (hle : ∀ x : H, ‖Ψ x‖ ^ 2 ≤ ⟪x, Ψ x⟫_ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ2 : γ ≤ 2) :
    ‖ContinuousLinearMap.id ℝ H - γ • Ψ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sub_apply,
    ContinuousLinearMap.id_apply, smul_apply, norm_sub_sq_real, inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hγ0, mul_pow]
  have h1 := hpos x
  have h2 := hle x
  nlinarith [sq_nonneg ‖Ψ x‖, mul_nonneg hγ0 (sub_nonneg.mpr hγ2)]

theorem vanCittert_tendsto_fixedPoint {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (Ψ : H →L[ℝ] H) {γ : ℝ} (uTδ : H)
    (hq : ‖ContinuousLinearMap.id ℝ H - γ • Ψ‖ < 1) :
    ∃ f_star : H, γ • (uTδ - Ψ f_star) = 0 ∧
      Tendsto (vanCittertIter (⇑Ψ) γ uTδ) atTop (𝓝 f_star) ∧
      ∀ n : ℕ, ‖vanCittertIter (⇑Ψ) γ uTδ n - f_star‖ ≤
        ‖ContinuousLinearMap.id ℝ H - γ • Ψ‖ ^ n * ‖γ • uTδ - f_star‖ := by
  let K : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - γ • Ψ
  let f := vanCittertIter (⇑Ψ) γ uTδ
  have hstep_diff : ∀ n : ℕ, f (n + 1) - f n = (K ^ n) (f 1 - f 0) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      have hrec : f (k + 2) - f (k + 1) = K (f (k + 1) - f k) := by
        dsimp only [f]; rw [vanCittertIter_succ, vanCittertIter_succ]
        simp only [K, sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub]; module
      rw [hrec, ih, pow_succ', mul_apply_eq_comp]
  have hpow_le : ∀ (n : ℕ) (v : H), ‖(K ^ n) v‖ ≤ ‖K‖ ^ n * ‖v‖ := fun n v ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      calc ‖(K ^ (k + 1)) v‖ = ‖K ((K ^ k) v)‖ := by rw [pow_succ', mul_apply_eq_comp]
        _ ≤ ‖K‖ * ‖(K ^ k) v‖ := K.le_opNorm _
        _ ≤ ‖K‖ * (‖K‖ ^ k * ‖v‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
        _ = ‖K‖ ^ (k + 1) * ‖v‖ := by ring
  have hnorm_diff : ∀ n : ℕ, dist (f n) (f (n + 1)) ≤ ‖f 1 - f 0‖ * ‖K‖ ^ n := fun n ↦ by
    rw [dist_eq_norm, norm_sub_rev, hstep_diff n, mul_comm]; exact hpow_le n (f 1 - f 0)
  obtain ⟨f_star, hf_star⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ‖K‖ ‖f 1 - f 0‖ hq hnorm_diff)
  have hcont_step : Continuous (fun x : H ↦ x + γ • (uTδ - Ψ x)) :=
    continuous_id.add ((continuous_const.sub Ψ.continuous).const_smul γ)
  have hfix : f_star + γ • (uTδ - Ψ f_star) = f_star := by
    have hshift : Tendsto (fun n ↦ f n + γ • (uTδ - Ψ (f n))) atTop (𝓝 f_star) := by
      have heq : (fun n ↦ f n + γ • (uTδ - Ψ (f n))) = fun n ↦ f (n + 1) :=
        funext fun n ↦ (vanCittertIter_succ (⇑Ψ) γ uTδ n).symm
      rw [heq]; exact hf_star.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique ((hcont_step.tendsto f_star).comp hf_star) hshift
  have hres0 : γ • (uTδ - Ψ f_star) = 0 := by
    calc γ • (uTδ - Ψ f_star) = (f_star + γ • (uTδ - Ψ f_star)) - f_star := by abel
      _ = 0 := by rw [hfix, sub_self]
  refine ⟨f_star, hres0, hf_star, fun n ↦ ?_⟩
  induction n with
  | zero => simp
  | succ k ih =>
    have hsub : f (k + 1) - f_star = K (f k - f_star) := by
      dsimp only [f]; rw [vanCittertIter_succ]
      have hstep : f k + γ • (uTδ - Ψ (f k)) - f_star =
          K (f k - f_star) + γ • (uTδ - Ψ f_star) := by
        simp only [K, sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub]; module
      dsimp only [f] at hstep
      rw [hstep, hres0, add_zero]
    rw [hsub]
    calc ‖K (f k - f_star)‖ ≤ ‖K‖ * ‖f k - f_star‖ := K.le_opNorm _
      _ ≤ ‖K‖ * (‖K‖ ^ k * ‖γ • uTδ - f_star‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖K‖ ^ (k + 1) * ‖γ • uTδ - f_star‖ := by ring

theorem exists_vanCittertStop {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Ψ : H →L[ℝ] H) (γ ε' ρ E : ℝ) (uTδ : H)
    (hq : ‖ContinuousLinearMap.id ℝ H - γ • Ψ‖ < 1) (htol : 0 < ε' + ρ * E) :
    ∃ n : ℕ, vanCittertStop (⇑Ψ) ε' ρ E uTδ (vanCittertIter (⇑Ψ) γ uTδ n) := by
  let q := ‖ContinuousLinearMap.id ℝ H - γ • Ψ‖
  let r₀ := vanCittertResidual (⇑Ψ) uTδ (γ • uTδ)
  have htend : Tendsto (fun n : ℕ ↦ q ^ n * r₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq).mul_const r₀
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds htol)).exists
  refine ⟨N, ?_⟩
  rw [vanCittertStop_iff, ← vanCittertResidual_def]
  exact (vanCittertResidual_le_pow Ψ γ uTδ N).trans hN.le

end VanCittert

end Papers.arxiv_2603_09509
