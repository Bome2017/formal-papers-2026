module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Feng, Xiao Tang, "Higher regularity
   of solutions of an iterative functional equation", arXiv:2604.14244 (v1),
   https://arxiv.org/abs/2604.14244. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.FiberContraction
public import Papers.arxiv_2604_14244.JetDerivative

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Main Theorem: Higher Regularity ($C^n$) of Solutions to an Iterative Functional Equation

This module completes the proof of Theorem 1 (`\label{th}`) and the illustrative example
(`\label{example equation}`) of Liang Feng and Xiao Tang, *Higher regularity of solutions of an
iterative functional equation* (`arXiv:2604.14244v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `norm_psiOp_zero_le`, `norm_psiOp_succ_le`: self-mapping invariance of
  $C_{b,\rho_k}^0(\mathbb{R})$ under $\Psi_k$ for all $1 \le k \le n$ (`\eqref{44}`, `\eqref{8}`).
- `exists_rhoSeq`: inductive selection of positive bounds $\rho_1, \dots, \rho_n > 0$ satisfying
  `\eqref{8}` at every derivative order.
- `gammaMap`: the triangular bundle self-map
  $\Gamma(\phi, \phi_1, \dots, \phi_n) = (\Lambda(\phi), \Psi_1(\phi, \phi_1), \dots,
  \Psi_n(\phi, \phi_1, \dots, \phi_n))$ on
  $C_b^{0,1}(\mathbb{R}; L) \times \prod_{k=1}^n C_{b,\rho_k}^0(\mathbb{R})$, together with its
  triangularity, uniform fiber contractivity `(A2)`, and fiber continuity `(A3)`.
- `exists_contDiff_sol_of_params`, `exists_contDiff_sol_iter_func_eq`: Theorem 1 (`\label{th}`),
  proving that for every $n \ge 2$, $m > 1$, $\alpha > 0$, and sufficiently small $\beta > 0$,
  the iterative functional equation $\phi(\phi(x)) = h(\phi(f(x))) + g(x)$ admits a bounded
  $C^n$ solution $\phi : \mathbb{R} \to \mathbb{R}$ with bounded derivatives of orders $1$ to $n$.
- `exists_contDiff_sol_example_equation`: concrete instantiation (`\label{example equation}`) for
  $\phi(\phi(x)) = 2\phi(3x) + \frac{\sin x}{100}$ with $m = \frac{3}{2}$, $\alpha = 2$,
  $\beta = \frac{1}{100}$, $L = \frac{1}{100}$, and $\rho_1 = \frac{1}{2}$.

## Source correspondence

- `Smooth_solu._func._equa.-latex-FT.tex`:
  - Section 1 Theorem 1 `\label{th}` and Example `\label{example equation}` (lines 142–175):
    `exists_contDiff_sol_iter_func_eq`, `exists_contDiff_sol_example_equation`.
  - Section 3 `\eqref{L}`, `\eqref{8}`, `\eqref{w}`–`\eqref{www}` (lines 354–468):
    `exists_rhoSeq`, `gammaMap`, `iterate_gammaMap_deriv`, `exists_contDiff_sol_of_params`.
-/

@[expose] public section

noncomputable section

open Filter Function Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

namespace Papers.arxiv_2604_14244

/-! ### 1. Invariance of Closed Balls under $\Psi_k$ (`\eqref{44}`, `\eqref{8}`) -/

/-- When $\rho_1 \ge 0$ satisfies $\rho_1^2 - m\alpha\rho_1 + \beta \le 0$ (`\eqref{44}`),
$\Psi_1$ maps $C_b^{0,1}(\mathbb{R}; L) \times C_{b,\rho_1}^0(\mathbb{R})$ into
$C_{b,\rho_1}^0(\mathbb{R})$. -/
theorem norm_psiOp_zero_le {L m α β ρ₁ : ℝ}
    (hm_pos : 0 < m) (hα_pos : 0 < α) (hρ₁ : 0 ≤ ρ₁)
    (hρ₁_quad : ρ₁ ^ 2 - m * α * ρ₁ + β ≤ 0)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ)
    (hh1_bound : ∀ y : ℝ, |hInvDeriv 1 y| ≤ m⁻¹)
    (hf1_bound : ∀ x : ℝ, |fInvDeriv 1 x| ≤ α⁻¹)
    (hgf1_bound : ∀ x : ℝ, |gFinvDeriv 1 x| ≤ β * α⁻¹)
    (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (φ : LipBcf L) (ψ : ClosedBallBcf ρ₁) :
    ‖psiOp (ρ := Fin.elim0) 0 (fun i : Fin 0 ↦ Fin.elim0 i) hρ₁
      hInvDeriv fInvDeriv gFinvDeriv g f_inv hf_cont
      ((φ, fun i : Fin 0 ↦ Fin.elim0 i), ψ)‖ ≤ ρ₁ := by
  refine (BoundedContinuousFunction.norm_le hρ₁).2 fun x ↦ ?_
  rw [Real.norm_eq_abs]
  simp only [psiOp_zero, FunLike.coe_mul, Pi.mul_apply, FunLike.coe_sub, Pi.sub_apply,
    fOp_apply, gOp_apply, bOp_apply]
  have hf1_x : |hInvDeriv 1 (φ (φ (f_inv x)) - g (f_inv x))| ≤ m⁻¹ := hh1_bound _
  have hdf1_x : |fInvDeriv 1 x| ≤ α⁻¹ := hf1_bound x
  have hdgf1_x : |gFinvDeriv 1 x| ≤ β * α⁻¹ := hgf1_bound x
  have hψ1 : |ψ (φ (f_inv x))| ≤ ρ₁ := ψ.abs_apply_le _
  have hψ2 : |ψ (f_inv x)| ≤ ρ₁ := ψ.abs_apply_le _
  have hmid : |ψ (φ (f_inv x)) * ψ (f_inv x) * fInvDeriv 1 x - gFinvDeriv 1 x| ≤
      ρ₁ ^ 2 * α⁻¹ + β * α⁻¹ := by
    calc
      |ψ (φ (f_inv x)) * ψ (f_inv x) * fInvDeriv 1 x - gFinvDeriv 1 x|
        ≤ |ψ (φ (f_inv x)) * ψ (f_inv x) * fInvDeriv 1 x| + |gFinvDeriv 1 x| := abs_sub _ _
      _ = |ψ (φ (f_inv x))| * |ψ (f_inv x)| * |fInvDeriv 1 x| + |gFinvDeriv 1 x| := by
          rw [abs_mul, abs_mul]
      _ ≤ ρ₁ * ρ₁ * α⁻¹ + β * α⁻¹ := by gcongr
      _ = ρ₁ ^ 2 * α⁻¹ + β * α⁻¹ := by ring
  have hma_pos : 0 < m * α := mul_pos hm_pos hα_pos
  calc
    |hInvDeriv 1 (φ (φ (f_inv x)) - g (f_inv x)) *
        (ψ (φ (f_inv x)) * ψ (f_inv x) * fInvDeriv 1 x - gFinvDeriv 1 x)|
      = |hInvDeriv 1 (φ (φ (f_inv x)) - g (f_inv x))| *
          |ψ (φ (f_inv x)) * ψ (f_inv x) * fInvDeriv 1 x - gFinvDeriv 1 x| := abs_mul _ _
    _ ≤ m⁻¹ * (ρ₁ ^ 2 * α⁻¹ + β * α⁻¹) := by gcongr
    _ = (ρ₁ ^ 2 + β) / (m * α) := by field_simp
    _ ≤ ρ₁ := by
        rw [div_le_iff₀ hma_pos]
        linarith

/-- For $k \ge 1$, when $\rho_{\mathrm{last}}$ satisfies `\eqref{8}`,
$\Psi_{k+1}$ maps $C_b^{0,1}(\mathbb{R}; L) \times \prod_{i=0}^{k-1} C_{b,\rho_i}^0(\mathbb{R})
\times C_{b,\rho_{\mathrm{last}}}^0(\mathbb{R})$ into
$C_{b,\rho_{\mathrm{last}}}^0(\mathbb{R})$. -/
theorem norm_psiOp_succ_le (k : ℕ) (hk : 1 ≤ k) {L ρ_last m α ρ₁ : ℝ} {ρ : Fin k → ℝ}
    (hρ : ∀ i : Fin k, 0 ≤ ρ i) (hρ_last : 0 ≤ ρ_last) (hρ₀ : ρ ⟨0, hk⟩ = ρ₁)
    (hm_pos : 0 < m) (hα_pos : 0 < α)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ)
    (hh1_bound : ∀ y : ℝ, |hInvDeriv 1 y| ≤ m⁻¹)
    (hf1_bound : ∀ x : ℝ, |fInvDeriv 1 x| ≤ α⁻¹)
    (h_step : (ρ_last * ρ₁ ^ (k + 1) + ρ_last * ρ₁) / (m * α ^ (k + 1)) +
      jetExprBound ρ hInvDeriv (hkExpr k hk fInvDeriv gFinvDeriv) ≤ ρ_last)
    (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (φ : LipBcf L) (φ_vec : ∀ i : Fin k, ClosedBallBcf (ρ i)) (ψ : ClosedBallBcf ρ_last) :
    ‖psiOp k hρ hρ_last hInvDeriv fInvDeriv gFinvDeriv g f_inv hf_cont ((φ, φ_vec), ψ)‖ ≤
      ρ_last := by
  have hk0 : k ≠ 0 := by omega
  have hρ₁ : 0 ≤ ρ₁ := by rw [← hρ₀]; exact hρ ⟨0, hk⟩
  have hhk_le :
      ‖evalJetExpr hρ hInvDeriv g f_inv hf_cont (hkExpr k hk fInvDeriv gFinvDeriv) (φ, φ_vec)‖ ≤
        jetExprBound ρ hInvDeriv (hkExpr k hk fInvDeriv gFinvDeriv) :=
    norm_evalJetExpr_le hρ hInvDeriv g f_inv hf_cont _ (φ, φ_vec)
  have hmain_le :
      ‖fOp (hInvDeriv 1) g f_inv hf_cont φ *
        ((gOp hρ_last f_inv hf_cont (ψ, φ)).1 *
          (bOp (hρ ⟨0, hk⟩) f_inv hf_cont (φ_vec ⟨0, hk⟩)).1 ^ (k + 1) +
         (gOp (hρ ⟨0, hk⟩) f_inv hf_cont (φ_vec ⟨0, hk⟩, φ)).1 *
          (bOp hρ_last f_inv hf_cont ψ).1) *
        (fInvDeriv 1) ^ (k + 1)‖ ≤
      (ρ_last * ρ₁ ^ (k + 1) + ρ_last * ρ₁) / (m * α ^ (k + 1)) := by
    have hcoeff_nonneg : 0 ≤ (ρ_last * ρ₁ ^ (k + 1) + ρ_last * ρ₁) / (m * α ^ (k + 1)) := by
      positivity
    refine (BoundedContinuousFunction.norm_le hcoeff_nonneg).2 fun x ↦ ?_
    rw [Real.norm_eq_abs]
    simp only [FunLike.coe_mul, Pi.mul_apply, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_pow, Pi.pow_apply, fOp_apply, gOp_apply, bOp_apply]
    have hf1_x : |hInvDeriv 1 (φ (φ (f_inv x)) - g (f_inv x))| ≤ m⁻¹ := hh1_bound _
    have hdf1_x : |fInvDeriv 1 x| ≤ α⁻¹ := hf1_bound x
    have hψ_g : |ψ (φ (f_inv x))| ≤ ρ_last := ψ.abs_apply_le _
    have hψ_b : |ψ (f_inv x)| ≤ ρ_last := ψ.abs_apply_le _
    have hφ1_b : |φ_vec ⟨0, hk⟩ (f_inv x)| ≤ ρ₁ := by
      rw [← hρ₀]; exact (φ_vec ⟨0, hk⟩).abs_apply_le _
    have hφ1_g : |φ_vec ⟨0, hk⟩ (φ (f_inv x))| ≤ ρ₁ := by
      rw [← hρ₀]; exact (φ_vec ⟨0, hk⟩).abs_apply_le _
    have hpow_b : |(φ_vec ⟨0, hk⟩ (f_inv x)) ^ (k + 1)| ≤ ρ₁ ^ (k + 1) := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hφ1_b _
    have hpow_df : |(fInvDeriv 1 x) ^ (k + 1)| ≤ (α⁻¹) ^ (k + 1) := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hdf1_x _
    have hmid :
        |ψ (φ (f_inv x)) * (φ_vec ⟨0, hk⟩ (f_inv x)) ^ (k + 1) +
          φ_vec ⟨0, hk⟩ (φ (f_inv x)) * ψ (f_inv x)| ≤
        ρ_last * ρ₁ ^ (k + 1) + ρ_last * ρ₁ := by
      calc
        |ψ (φ (f_inv x)) * (φ_vec ⟨0, hk⟩ (f_inv x)) ^ (k + 1) +
            φ_vec ⟨0, hk⟩ (φ (f_inv x)) * ψ (f_inv x)|
          ≤ |ψ (φ (f_inv x)) * (φ_vec ⟨0, hk⟩ (f_inv x)) ^ (k + 1)| +
              |φ_vec ⟨0, hk⟩ (φ (f_inv x)) * ψ (f_inv x)| := abs_add_le _ _
        _ = |ψ (φ (f_inv x))| * |(φ_vec ⟨0, hk⟩ (f_inv x)) ^ (k + 1)| +
              |φ_vec ⟨0, hk⟩ (φ (f_inv x))| * |ψ (f_inv x)| := by rw [abs_mul, abs_mul]
        _ ≤ ρ_last * ρ₁ ^ (k + 1) + ρ₁ * ρ_last := by gcongr
        _ = ρ_last * ρ₁ ^ (k + 1) + ρ_last * ρ₁ := by ring
    calc
      |hInvDeriv 1 (φ (φ (f_inv x)) - g (f_inv x)) *
          (ψ (φ (f_inv x)) * (φ_vec ⟨0, hk⟩ (f_inv x)) ^ (k + 1) +
            φ_vec ⟨0, hk⟩ (φ (f_inv x)) * ψ (f_inv x)) *
          (fInvDeriv 1 x) ^ (k + 1)|
        = |hInvDeriv 1 (φ (φ (f_inv x)) - g (f_inv x))| *
            |ψ (φ (f_inv x)) * (φ_vec ⟨0, hk⟩ (f_inv x)) ^ (k + 1) +
              φ_vec ⟨0, hk⟩ (φ (f_inv x)) * ψ (f_inv x)| *
            |(fInvDeriv 1 x) ^ (k + 1)| := by rw [abs_mul, abs_mul]
      _ ≤ m⁻¹ * (ρ_last * ρ₁ ^ (k + 1) + ρ_last * ρ₁) * (α⁻¹) ^ (k + 1) := by gcongr
      _ = (ρ_last * ρ₁ ^ (k + 1) + ρ_last * ρ₁) / (m * α ^ (k + 1)) := by
          rw [inv_pow]
          field_simp
  rw [psiOp_of_ne_zero hk0]
  exact (norm_add_le _ _).trans ((add_le_add hmain_le hhk_le).trans h_step)

/-! ### 2. Inductive Selection of Bounds $\rho_1, \dots, \rho_n > 0$ (`\eqref{8}`) -/

/-- Recursive construction of positive radii $(\rho_0, \dots, \rho_{n-1}) : \mathrm{Fin}\, n \to
\mathbb{R}$ (corresponding to $\rho_1, \dots, \rho_n$ in `\eqref{8}`). -/
theorem exists_rhoSeq {n : ℕ} (hn : 1 ≤ n) {m α ρ₁ : ℝ}
    (hm_pos : 0 < m) (hα_pos : 0 < α) (hρ₁_pos : 0 < ρ₁)
    (hρ₁_ineq : ∀ j ∈ Finset.Icc 1 n, ρ₁ ^ j + ρ₁ < m * α ^ j)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ)) :
    ∃ ρ : Fin n → ℝ,
      (∀ i : Fin n, 0 < ρ i) ∧
      ρ ⟨0, hn⟩ = ρ₁ ∧
      ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
        (ρ ⟨k, hkn⟩ * ρ₁ ^ (k + 1) + ρ ⟨k, hkn⟩ * ρ₁) / (m * α ^ (k + 1)) +
          jetExprBound (fun j : Fin k ↦ ρ ⟨j.1, Nat.lt_trans j.2 hkn⟩)
            hInvDeriv (hkExpr k hk1 fInvDeriv gFinvDeriv) ≤ ρ ⟨k, hkn⟩ := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨fun _ ↦ ρ₁, fun _ ↦ hρ₁_pos, rfl, fun k hk1 hkn ↦ by omega⟩
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      obtain ⟨ρ_init, hρ_init_pos, hρ_init_zero, hρ_init_step⟩ :=
        ih hn1 (fun j hj ↦ hρ₁_ineq j (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ n)⟩))
      let lamNext : ℝ :=
        jetExprBound ρ_init hInvDeriv (hkExpr n hn1 fInvDeriv gFinvDeriv)
      have hlam_nonneg : 0 ≤ lamNext :=
        jetExprBound_nonneg (fun i ↦ (hρ_init_pos i).le) hInvDeriv _
      obtain ⟨ρ_new, hρ_new_pos, hρ_new_step⟩ :=
        exists_rho_k_of_bound hm_pos hα_pos
          (hρ₁_ineq (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hlam_nonneg
      refine ⟨Fin.snoc ρ_init ρ_new, fun i ↦ ?_, ?_, fun k hk1 hkn ↦ ?_⟩
      · induction i using Fin.lastCases with
        | last => simpa using hρ_new_pos
        | cast j => simpa using hρ_init_pos j
      · have h0_eq : (⟨0, hn⟩ : Fin (n + 1)) = Fin.castSucc ⟨0, hn1⟩ := rfl
        rw [h0_eq, Fin.snoc_castSucc, hρ_init_zero]
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkn) with hk_lt | rfl
        · have hk_eq : (⟨k, hkn⟩ : Fin (n + 1)) = Fin.castSucc ⟨k, hk_lt⟩ := rfl
          have hpref_eq :
              (fun j : Fin k ↦ (Fin.snoc ρ_init ρ_new : Fin (n + 1) → ℝ)
                ⟨j.1, Nat.lt_trans j.2 hkn⟩) =
              fun j : Fin k ↦ ρ_init ⟨j.1, Nat.lt_trans j.2 hk_lt⟩ := by
            funext j
            have hj_eq : (⟨j.1, Nat.lt_trans j.2 hkn⟩ : Fin (n + 1)) =
                Fin.castSucc ⟨j.1, Nat.lt_trans j.2 hk_lt⟩ := rfl
            rw [hj_eq, Fin.snoc_castSucc]
          rw [hk_eq, Fin.snoc_castSucc, hpref_eq]
          exact hρ_init_step k hk1 hk_lt
        · have hlast_eq : (⟨k, hkn⟩ : Fin (k + 1)) = Fin.last k := rfl
          have hpref_eq :
              (fun j : Fin k ↦ (Fin.snoc ρ_init ρ_new : Fin (k + 1) → ℝ)
                ⟨j.1, Nat.lt_trans j.2 hkn⟩) =
              ρ_init := by
            funext j
            have hj_eq : (⟨j.1, Nat.lt_trans j.2 hkn⟩ : Fin (k + 1)) = Fin.castSucc j := rfl
            rw [hj_eq, Fin.snoc_castSucc]
          rw [hlast_eq, Fin.snoc_last, hpref_eq]
          exact hρ_new_step

/-! ### 3. Triangular Product Space and Bundle Map $\Gamma$ (`\eqref{L}`) -/

/-- The $(j + 1)$-th factor space of the bundle domain:
`FactorSpace L ρ 0 = LipBcf L` ($C_b^{0,1}(\mathbb{R}; L)$) and
`FactorSpace L ρ (k + 1) = ClosedBallBcf (ρ k)` ($C_{b,\rho_{k+1}}^0(\mathbb{R})$). -/
def FactorSpace (L : ℝ) {n : ℕ} (ρ : Fin n → ℝ) : Fin (n + 1) → Type
  | ⟨0, _⟩ => LipBcf L
  | ⟨k + 1, hk⟩ => ClosedBallBcf (ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

@[simp] private lemma factorSpace_zero (L : ℝ) {n : ℕ} (ρ : Fin n → ℝ) :
    FactorSpace L ρ 0 = LipBcf L := rfl

@[simp] private lemma factorSpace_succ (L : ℝ) {n k : ℕ} (ρ : Fin n → ℝ) (h : k + 1 < n + 1) :
    FactorSpace L ρ ⟨k + 1, h⟩ = ClosedBallBcf (ρ ⟨k, Nat.lt_of_succ_lt_succ h⟩) := rfl

/-- Projection onto the $0$-th factor `LipBcf L` of `FactorSpace L ρ`. -/
def projZero {L : ℝ} {n : ℕ} {ρ : Fin n → ℝ} (u : ∀ j : Fin (n + 1), FactorSpace L ρ j)
    (h : 0 < n + 1 := Nat.zero_lt_succ n) : LipBcf L :=
  u ⟨0, h⟩

/-- Projection onto the $(k + 1)$-th factor `ClosedBallBcf (ρ k)` of `FactorSpace L ρ`. -/
def projSucc {L : ℝ} {n k : ℕ} {ρ : Fin n → ℝ} (u : ∀ j : Fin (n + 1), FactorSpace L ρ j)
    (hk : k < n) : ClosedBallBcf (ρ ⟨k, hk⟩) :=
  u ⟨k + 1, Nat.succ_lt_succ hk⟩

instance instMetricSpaceFactorSpace (L : ℝ) {n : ℕ} (ρ : Fin n → ℝ) :
    ∀ j : Fin (n + 1), MetricSpace (FactorSpace L ρ j)
  | ⟨0, _⟩ => inferInstanceAs (MetricSpace (LipBcf L))
  | ⟨k + 1, hk⟩ => inferInstanceAs (MetricSpace (ClosedBallBcf (ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩)))

instance instCompleteSpaceFactorSpace (L : ℝ) {n : ℕ} (ρ : Fin n → ℝ) :
    ∀ j : Fin (n + 1), CompleteSpace (FactorSpace L ρ j)
  | ⟨0, _⟩ => inferInstanceAs (CompleteSpace (LipBcf L))
  | ⟨k + 1, hk⟩ =>
      inferInstanceAs (CompleteSpace (ClosedBallBcf (ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩)))

private lemma dist_factorSpace_zero {L : ℝ} {n : ℕ} {ρ : Fin n → ℝ} (h : 0 < n + 1)
    (u v : LipBcf L) :
    @dist (FactorSpace L ρ ⟨0, h⟩) (instMetricSpaceFactorSpace L ρ ⟨0, h⟩).toDist u v =
      dist u v := rfl

private lemma continuous_factorSpace_succ {L : ℝ} {n k : ℕ} {ρ : Fin n → ℝ} {α : Type*}
    [TopologicalSpace α] (hk : k < n)
    (f : α → ClosedBallBcf (ρ ⟨k, hk⟩))
    (hf : Continuous fun a ↦ (f a).1) :
    @Continuous α (FactorSpace L ρ ⟨k + 1, Nat.succ_lt_succ hk⟩) _
      (instMetricSpaceFactorSpace L ρ
        ⟨k + 1, Nat.succ_lt_succ hk⟩).toUniformSpace.toTopologicalSpace f :=
  continuous_induced_rng.mpr hf

lemma nonempty_factorSpace {L : ℝ} (hL : 0 ≤ L) {n : ℕ} {ρ : Fin n → ℝ}
    (hρ : ∀ i : Fin n, 0 ≤ ρ i) (j : Fin (n + 1)) :
    Nonempty (FactorSpace L ρ j) := by
  rcases j with ⟨_ | k, hk⟩
  · exact LipBcf.nonempty hL
  · exact ClosedBallBcf.nonempty (hρ _)

/-- Zero element of `∀ j : Fin (n + 1), FactorSpace L ρ j`. -/
def zeroFactorVec {L : ℝ} (_hL : 0 ≤ L) {n : ℕ} {ρ : Fin n → ℝ}
    (hρ : ∀ i : Fin n, 0 ≤ ρ i) : ∀ j : Fin (n + 1), FactorSpace L ρ j
  | ⟨0, _⟩ => ⟨0, (LipschitzWith.const (0 : ℝ)).weaken (by positivity)⟩
  | ⟨k + 1, hk⟩ => ⟨0, by simp [hρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩]⟩

/-- Coordinate-wise contraction factor of $\Gamma$: $\frac{L + 1}{m}$ at index $0$, and
$\frac{\rho_1^{k+1} + \rho_1}{m\alpha^{k+1}}$ at index $k + 1$. -/
def fiberContractionFactor (L m α ρ₁ : ℝ) {n : ℕ} : Fin (n + 1) → ℝ≥0
  | ⟨0, _⟩ => Real.toNNReal ((L + 1) / m)
  | ⟨k + 1, _⟩ => Real.toNNReal ((ρ₁ ^ (k + 1) + ρ₁) / (m * α ^ (k + 1)))

/-- Uniform fiber contraction constant $\gamma = \max_{0 \le j \le n} \gamma_j < 1$. -/
def uniformFiberContractionConst (L m α ρ₁ : ℝ) (n : ℕ) : ℝ≥0 :=
  Finset.univ.sup' Finset.univ_nonempty (fiberContractionFactor L m α ρ₁ (n := n))

theorem uniformFiberContractionConst_lt_one {L m α ρ₁ : ℝ} {n : ℕ}
    (hm : 1 < m) (hα : 0 < α) (hL_nonneg : 0 ≤ L) (hL_lt : L < m - 1)
    (hρ₁_nonneg : 0 ≤ ρ₁) (hρ₁_ineq : ∀ j ∈ Finset.Icc 1 n, ρ₁ ^ j + ρ₁ < m * α ^ j) :
    uniformFiberContractionConst L m α ρ₁ n < 1 := by
  have hm_pos : 0 < m := zero_lt_one.trans hm
  rw [uniformFiberContractionConst, Finset.sup'_lt_iff]
  intro j _
  rcases j with ⟨_ | k, hk⟩
  · simp only [fiberContractionFactor]
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one,
      div_lt_one hm_pos]
    linarith
  · simp only [fiberContractionFactor]
    have hma_pos : 0 < m * α ^ (k + 1) := mul_pos hm_pos (pow_pos hα _)
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one,
      div_lt_one hma_pos]
    exact hρ₁_ineq (k + 1) (Finset.mem_Icc.mpr ⟨by omega, Nat.lt_succ_iff.mp hk⟩)

/-- The triangular bundle operator
$\Gamma(\phi, \phi_1, \dots, \phi_n) = (\Lambda(\phi), \Psi_1(\phi, \phi_1), \dots,
\Psi_n(\phi, \phi_1, \dots, \phi_n))$ (`\eqref{L}`) on
$C_b^{0,1}(\mathbb{R}; L) \times \prod_{k=1}^n C_{b,\rho_k}^0(\mathbb{R})$. -/
def gammaMap {n : ℕ} (hn : 1 ≤ n)
    (eh ef : ContDiffDiffeomorph ℝ n ℝ ℝ)
    (g : ℝ →ᵇ ℝ) {m α β L ρ₁ : ℝ} {ρ : Fin n → ℝ}
    (hm_pos : 0 < m) (hα_pos : 0 < α) (hβ_nonneg : 0 ≤ β)
    (heh_lip : LipschitzWith (Real.toNNReal m⁻¹) eh.symm)
    (hef_lip : LipschitzWith (Real.toNNReal α⁻¹) ef.symm)
    (hg_lip : LipschitzWith (Real.toNNReal β) g)
    (hL_nonneg : 0 ≤ L) (hL_quad : L ^ 2 - m * α * L + β ≤ 0)
    (hρ : ∀ i : Fin n, 0 ≤ ρ i) (hρ₀ : ρ ⟨0, hn⟩ = ρ₁)
    (hρ₁_quad : ρ₁ ^ 2 - m * α * ρ₁ + β ≤ 0)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ))
    (hh1_bound : ∀ y : ℝ, |hInvDeriv 1 y| ≤ m⁻¹)
    (hf1_bound : ∀ x : ℝ, |fInvDeriv 1 x| ≤ α⁻¹)
    (hgf1_bound : ∀ x : ℝ, |gFinvDeriv 1 x| ≤ β * α⁻¹)
    (hρ_step : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
      (ρ ⟨k, hkn⟩ * ρ₁ ^ (k + 1) + ρ ⟨k, hkn⟩ * ρ₁) / (m * α ^ (k + 1)) +
        jetExprBound (fun j : Fin k ↦ ρ ⟨j.1, Nat.lt_trans j.2 hkn⟩)
          hInvDeriv (hkExpr k hk1 fInvDeriv gFinvDeriv) ≤ ρ ⟨k, hkn⟩)
    (u : ∀ j : Fin (n + 1), FactorSpace L ρ j) :
    ∀ j : Fin (n + 1), FactorSpace L ρ j
  | ⟨0, _⟩ =>
      lambdaOp eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip hL_nonneg hL_quad
        (u ⟨0, by omega⟩)
  | ⟨k + 1, hk⟩ =>
      let hkn : k < n := Nat.lt_of_succ_lt_succ hk
      let ρ_pref : Fin k → ℝ := fun j ↦ ρ ⟨j.1, Nat.lt_trans j.2 hkn⟩
      have hρ_pref : ∀ j : Fin k, 0 ≤ ρ_pref j := fun j ↦ hρ _
      let φ_pref : ∀ j : Fin k, ClosedBallBcf (ρ_pref j) :=
        fun j ↦ u ⟨j.1 + 1, Nat.succ_lt_succ (Nat.lt_trans j.2 hkn)⟩
      let ψ : ClosedBallBcf (ρ ⟨k, hkn⟩) := u ⟨k + 1, hk⟩
      ⟨psiOp k hρ_pref (hρ ⟨k, hkn⟩) hInvDeriv fInvDeriv gFinvDeriv g ef.symm ef.symm.continuous
          ((u ⟨0, by omega⟩, φ_pref), ψ),
        by
          by_cases hk0 : k = 0
          · subst hk0
            have hρ_eq : ρ ⟨0, hkn⟩ = ρ₁ := by
              have : (⟨0, hkn⟩ : Fin n) = ⟨0, hn⟩ := rfl
              rw [this, hρ₀]
            have hρ₁_nonneg : 0 ≤ ρ₁ := by rw [← hρ_eq]; exact hρ ⟨0, hkn⟩
            have h_zero_ball :
                ‖psiOp (ρ := Fin.elim0) 0 (fun i : Fin 0 ↦ Fin.elim0 i)
                  hρ₁_nonneg hInvDeriv fInvDeriv gFinvDeriv g
                  ef.symm ef.symm.continuous
                  ((u ⟨0, by omega⟩, fun i : Fin 0 ↦ Fin.elim0 i),
                    ⟨ψ.1, by rw [← hρ_eq]; exact ψ.2⟩)‖ ≤ ρ₁ :=
              norm_psiOp_zero_le hm_pos hα_pos hρ₁_nonneg hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv g
                hh1_bound hf1_bound hgf1_bound ef.symm ef.symm.continuous _ _
            have heq_psi :
                psiOp 0 hρ_pref (hρ ⟨0, hkn⟩) hInvDeriv fInvDeriv gFinvDeriv g
                  ef.symm ef.symm.continuous ((u ⟨0, by omega⟩, φ_pref), ψ) =
                psiOp (ρ := Fin.elim0) 0 (fun i : Fin 0 ↦ Fin.elim0 i)
                  hρ₁_nonneg hInvDeriv fInvDeriv gFinvDeriv g
                  ef.symm ef.symm.continuous
                  ((u ⟨0, by omega⟩, fun i : Fin 0 ↦ Fin.elim0 i),
                    ⟨ψ.1, by rw [← hρ_eq]; exact ψ.2⟩) := by
              ext x
              simp only [psiOp_zero, FunLike.coe_mul, Pi.mul_apply,
                FunLike.coe_sub, Pi.sub_apply, gOp_apply, bOp_apply]
              rfl
            rw [heq_psi]
            exact h_zero_ball.trans_eq hρ_eq.symm
          · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
            have hρ_pref₀ : ρ_pref ⟨0, hk1⟩ = ρ₁ := by
              have : (⟨0, Nat.lt_trans hk1 hkn⟩ : Fin n) = ⟨0, hn⟩ := rfl
              simp only [ρ_pref, hρ₀]
            exact norm_psiOp_succ_le k hk1 hρ_pref (hρ ⟨k, hkn⟩) hρ_pref₀ hm_pos hα_pos
              hInvDeriv fInvDeriv gFinvDeriv g hh1_bound hf1_bound (hρ_step k hk1 hkn)
              ef.symm ef.symm.continuous (u ⟨0, by omega⟩) φ_pref ψ⟩

/-- `gammaMap` is triangular in the sense of `Topology.IsTriangularMap`. -/
theorem isTriangularMap_gammaMap {n : ℕ} (hn : 1 ≤ n)
    (eh ef : ContDiffDiffeomorph ℝ n ℝ ℝ)
    (g : ℝ →ᵇ ℝ) {m α β L ρ₁ : ℝ} {ρ : Fin n → ℝ}
    (hm_pos : 0 < m) (hα_pos : 0 < α) (hβ_nonneg : 0 ≤ β)
    (heh_lip : LipschitzWith (Real.toNNReal m⁻¹) eh.symm)
    (hef_lip : LipschitzWith (Real.toNNReal α⁻¹) ef.symm)
    (hg_lip : LipschitzWith (Real.toNNReal β) g)
    (hL_nonneg : 0 ≤ L) (hL_quad : L ^ 2 - m * α * L + β ≤ 0)
    (hρ : ∀ i : Fin n, 0 ≤ ρ i) (hρ₀ : ρ ⟨0, hn⟩ = ρ₁)
    (hρ₁_quad : ρ₁ ^ 2 - m * α * ρ₁ + β ≤ 0)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ))
    (hh1_bound : ∀ y : ℝ, |hInvDeriv 1 y| ≤ m⁻¹)
    (hf1_bound : ∀ x : ℝ, |fInvDeriv 1 x| ≤ α⁻¹)
    (hgf1_bound : ∀ x : ℝ, |gFinvDeriv 1 x| ≤ β * α⁻¹)
    (hρ_step : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
      (ρ ⟨k, hkn⟩ * ρ₁ ^ (k + 1) + ρ ⟨k, hkn⟩ * ρ₁) / (m * α ^ (k + 1)) +
        jetExprBound (fun j : Fin k ↦ ρ ⟨j.1, Nat.lt_trans j.2 hkn⟩)
          hInvDeriv (hkExpr k hk1 fInvDeriv gFinvDeriv) ≤ ρ ⟨k, hkn⟩) :
    Topology.IsTriangularMap
      (gammaMap hn eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip hL_nonneg hL_quad
        hρ hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv hh1_bound hf1_bound hgf1_bound hρ_step) := by
  intro j u v huv
  rcases j with ⟨_ | k, hk⟩
  · have hu0 : u ⟨0, hk⟩ = v ⟨0, hk⟩ := huv ⟨0, hk⟩ le_rfl
    simp only [FactorSpace, gammaMap, hu0]
  · have hkn : k < n := Nat.lt_of_succ_lt_succ hk
    have hu0 : u ⟨0, by omega⟩ = v ⟨0, by omega⟩ :=
      huv ⟨0, by omega⟩ (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have huk : u ⟨k + 1, hk⟩ = v ⟨k + 1, hk⟩ := huv ⟨k + 1, hk⟩ le_rfl
    have hpref : (fun i : Fin k ↦ u ⟨i.1 + 1, by omega⟩) =
        fun i : Fin k ↦ v ⟨i.1 + 1, by omega⟩ := by
      funext i
      exact huv ⟨i.1 + 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
    simp only [FactorSpace, gammaMap]
    exact Subtype.ext (congrArg
      (psiOp k (fun j : Fin k ↦ hρ ⟨j.1, Nat.lt_trans j.2 hkn⟩) (hρ ⟨k, hkn⟩)
        hInvDeriv fInvDeriv gFinvDeriv g ef.symm ef.symm.continuous)
      (Prod.ext (Prod.ext hu0 hpref) huk))

/-- `gammaMap` is a uniform fiber contraction with factor
`uniformFiberContractionConst L m α ρ₁ n`. -/
theorem isUniformFiberContraction_gammaMap {n : ℕ} (hn : 1 ≤ n)
    (eh ef : ContDiffDiffeomorph ℝ n ℝ ℝ)
    (g : ℝ →ᵇ ℝ) {m α β L ρ₁ : ℝ} {ρ : Fin n → ℝ}
    (hm : 1 < m) (hα_pos : 0 < α) (hβ_nonneg : 0 ≤ β)
    (heh_lip : LipschitzWith (Real.toNNReal m⁻¹) eh.symm)
    (hef_lip : LipschitzWith (Real.toNNReal α⁻¹) ef.symm)
    (hg_lip : LipschitzWith (Real.toNNReal β) g)
    (hL_nonneg : 0 ≤ L) (hL_quad : L ^ 2 - m * α * L + β ≤ 0) (hL_lt : L < m - 1)
    (hρ : ∀ i : Fin n, 0 ≤ ρ i) (hρ₀ : ρ ⟨0, hn⟩ = ρ₁)
    (hρ₁_quad : ρ₁ ^ 2 - m * α * ρ₁ + β ≤ 0)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ))
    (hh1_bound : ∀ y : ℝ, |hInvDeriv 1 y| ≤ m⁻¹)
    (hf1_bound : ∀ x : ℝ, |fInvDeriv 1 x| ≤ α⁻¹)
    (hgf1_bound : ∀ x : ℝ, |gFinvDeriv 1 x| ≤ β * α⁻¹)
    (hρ_step : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
      (ρ ⟨k, hkn⟩ * ρ₁ ^ (k + 1) + ρ ⟨k, hkn⟩ * ρ₁) / (m * α ^ (k + 1)) +
        jetExprBound (fun j : Fin k ↦ ρ ⟨j.1, Nat.lt_trans j.2 hkn⟩)
          hInvDeriv (hkExpr k hk1 fInvDeriv gFinvDeriv) ≤ ρ ⟨k, hkn⟩) :
    Topology.IsUniformFiberContraction (uniformFiberContractionConst L m α ρ₁ n)
      (gammaMap hn eh ef g (zero_lt_one.trans hm) hα_pos hβ_nonneg heh_lip hef_lip hg_lip
        hL_nonneg hL_quad hρ hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv hh1_bound hf1_bound
        hgf1_bound hρ_step) := by
  have hm_pos : 0 < m := zero_lt_one.trans hm
  intro j u v huv
  have hle_sup : fiberContractionFactor L m α ρ₁ (n := n) j ≤
      uniformFiberContractionConst L m α ρ₁ n :=
    Finset.le_sup' (fiberContractionFactor L m α ρ₁ (n := n)) (Finset.mem_univ j)
  rcases j with ⟨_ | k, hk⟩
  · dsimp only [gammaMap]
    rw [dist_factorSpace_zero hk _ _, dist_factorSpace_zero hk (u ⟨0, hk⟩) (v ⟨0, hk⟩)]
    have hcontr := (contractingWith_lambdaOp eh ef g hm hα_pos hβ_nonneg heh_lip hef_lip hg_lip
      hL_nonneg hL_quad hL_lt).2
    have hdist := hcontr.dist_le_mul (u ⟨0, hk⟩) (v ⟨0, hk⟩)
    exact hdist.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hle_sup) dist_nonneg)
  · have hkn : k < n := Nat.lt_of_succ_lt_succ hk
    change
      dist
        (projSucc (gammaMap hn eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip
          hL_nonneg hL_quad hρ hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv
          hh1_bound hf1_bound hgf1_bound hρ_step u) hkn)
        (projSucc (gammaMap hn eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip
          hL_nonneg hL_quad hρ hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv
          hh1_bound hf1_bound hgf1_bound hρ_step v) hkn) ≤
      (uniformFiberContractionConst L m α ρ₁ n : ℝ) *
        dist (projSucc u hkn) (projSucc v hkn)
    have hu0 : projZero u (by omega) = projZero v (by omega) :=
      huv ⟨0, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ k))
    have hpref : (fun i : Fin k ↦ projSucc u (Nat.lt_trans i.2 hkn)) =
        fun i : Fin k ↦ projSucc v (Nat.lt_trans i.2 hkn) := by
      funext i
      exact huv ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_trans i.2 hkn)⟩ (Fin.mk_lt_mk.mpr (by omega))
    have hψ_bound := norm_psiOp_sub_le k
      (fun j : Fin k ↦ hρ ⟨j.1, Nat.lt_trans j.2 hkn⟩) (hρ ⟨k, hkn⟩) ρ₁
      (fun hk1 ↦ by
        have : (⟨0, Nat.lt_trans hk1 hkn⟩ : Fin n) = ⟨0, hn⟩ := rfl
        rw [this, hρ₀])
      (fun hk0 ↦ by
        subst hk0
        have : (⟨0, hkn⟩ : Fin n) = ⟨0, hn⟩ := rfl
        rw [this, hρ₀])
      hm_pos hα_pos hInvDeriv fInvDeriv gFinvDeriv g hh1_bound hf1_bound
      ef.symm ef.symm.continuous
      (projZero u (by omega), fun i : Fin k ↦ projSucc u (Nat.lt_trans i.2 hkn))
      (projSucc u hkn) (projSucc v hkn)
    have hdist_eq :
        dist (projSucc (gammaMap hn eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip
            hL_nonneg hL_quad hρ hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv
            hh1_bound hf1_bound hgf1_bound hρ_step u) hkn)
          (projSucc (gammaMap hn eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip
            hL_nonneg hL_quad hρ hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv
            hh1_bound hf1_bound hgf1_bound hρ_step v) hkn) =
        ‖psiOp k (fun j : Fin k ↦ hρ ⟨j.1, Nat.lt_trans j.2 hkn⟩) (hρ ⟨k, hkn⟩)
            hInvDeriv fInvDeriv gFinvDeriv g ef.symm ef.symm.continuous
            ((projZero u (by omega),
              fun i : Fin k ↦ projSucc u (Nat.lt_trans i.2 hkn)),
              projSucc u hkn) -
          psiOp k (fun j : Fin k ↦ hρ ⟨j.1, Nat.lt_trans j.2 hkn⟩) (hρ ⟨k, hkn⟩)
            hInvDeriv fInvDeriv gFinvDeriv g ef.symm ef.symm.continuous
            ((projZero u (by omega),
              fun i : Fin k ↦ projSucc u (Nat.lt_trans i.2 hkn)),
              projSucc v hkn)‖ := by
      rw [ClosedBallBcf.dist_eq]
      dsimp only [projSucc, projZero, gammaMap] at hu0 hpref ⊢
      rw [← hu0, ← hpref]
    rw [hdist_eq]
    have hρ₁_nn : 0 ≤ ρ₁ := by
      rw [← hρ₀]
      exact hρ ⟨0, hn⟩
    have hcoe_factor :
        (fiberContractionFactor L m α ρ₁ (n := n) ⟨k + 1, hk⟩ : ℝ) =
        (ρ₁ ^ (k + 1) + ρ₁) / (m * α ^ (k + 1)) := by
      simp only [fiberContractionFactor]
      exact Real.coe_toNNReal _ (by positivity)
    calc
      ‖psiOp k _ _ _ _ _ _ _ _ _ - psiOp k _ _ _ _ _ _ _ _ _‖
        ≤ (ρ₁ ^ (k + 1) + ρ₁) / (m * α ^ (k + 1)) *
            ‖(projSucc u hkn).1 - (projSucc v hkn).1‖ :=
          hψ_bound
      _ = (fiberContractionFactor L m α ρ₁ (n := n) ⟨k + 1, hk⟩ : ℝ) *
            dist (projSucc u hkn) (projSucc v hkn) := by
          rw [hcoe_factor, ClosedBallBcf.dist_eq]
      _ ≤ (uniformFiberContractionConst L m α ρ₁ n : ℝ) *
            dist (projSucc u hkn) (projSucc v hkn) :=
          mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hle_sup) dist_nonneg

/-- Assertion `(A3)`: `gammaMap` is fiber-continuous at every point `yStar`. -/
theorem isFiberContinuousAt_gammaMap {n : ℕ} (hn : 1 ≤ n)
    (eh ef : ContDiffDiffeomorph ℝ n ℝ ℝ)
    (g : ℝ →ᵇ ℝ) {m α β L ρ₁ : ℝ} {ρ : Fin n → ℝ}
    (hm_pos : 0 < m) (hα_pos : 0 < α) (hβ_nonneg : 0 ≤ β)
    (heh_lip : LipschitzWith (Real.toNNReal m⁻¹) eh.symm)
    (hef_lip : LipschitzWith (Real.toNNReal α⁻¹) ef.symm)
    (hg_lip : LipschitzWith (Real.toNNReal β) g)
    (hL_nonneg : 0 ≤ L) (hL_quad : L ^ 2 - m * α * L + β ≤ 0)
    (hρ : ∀ i : Fin n, 0 ≤ ρ i) (hρ₀ : ρ ⟨0, hn⟩ = ρ₁)
    (hρ₁_quad : ρ₁ ^ 2 - m * α * ρ₁ + β ≤ 0)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ))
    (hh1_bound : ∀ y : ℝ, |hInvDeriv 1 y| ≤ m⁻¹)
    (hf1_bound : ∀ x : ℝ, |fInvDeriv 1 x| ≤ α⁻¹)
    (hgf1_bound : ∀ x : ℝ, |gFinvDeriv 1 x| ≤ β * α⁻¹)
    (hρ_step : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
      (ρ ⟨k, hkn⟩ * ρ₁ ^ (k + 1) + ρ ⟨k, hkn⟩ * ρ₁) / (m * α ^ (k + 1)) +
        jetExprBound (fun j : Fin k ↦ ρ ⟨j.1, Nat.lt_trans j.2 hkn⟩)
          hInvDeriv (hkExpr k hk1 fInvDeriv gFinvDeriv) ≤ ρ ⟨k, hkn⟩)
    (yStar : ∀ j : Fin (n + 1), FactorSpace L ρ j) :
    Topology.IsFiberContinuousAt
      (gammaMap hn eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip hL_nonneg hL_quad
        hρ hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv hh1_bound hf1_bound hgf1_bound hρ_step)
      yStar := by
  let Γ := gammaMap hn eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip hL_nonneg hL_quad
    hρ hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv hh1_bound hf1_bound hgf1_bound hρ_step
  intro j
  rcases j with ⟨_ | k, hk⟩
  · have hconst :
        (fun u : ∀ i : Fin (n + 1), FactorSpace L ρ i ↦
          Γ (fun i ↦ if i < ⟨0, hk⟩ then u i else yStar i) ⟨0, hk⟩) =
        fun _ ↦ Γ yStar ⟨0, hk⟩ := by
      funext u
      simp only [Γ, FactorSpace, gammaMap, lt_irrefl, ↓reduceIte]
    rw [hconst]
    exact continuous_const
  · have hkn : k < n := Nat.lt_of_succ_lt_succ hk
    let ρ_pref : Fin k → ℝ := fun i ↦ ρ ⟨i.1, Nat.lt_trans i.2 hkn⟩
    have hρ_pref : ∀ i : Fin k, 0 ≤ ρ_pref i := fun i ↦ hρ _
    have hcont_psi := continuous_psiOp_fixed_last (L := L) k hρ_pref (hρ ⟨k, hkn⟩)
      hInvDeriv fInvDeriv gFinvDeriv g ef.symm ef.symm.continuous (projSucc yStar hkn)
    have hpi_zero : Continuous (fun u : ∀ i : Fin (n + 1), FactorSpace L ρ i ↦
        projZero u (by omega)) :=
      continuous_apply (⟨0, by omega⟩ : Fin (n + 1))
    have hpi_pref : Continuous (fun u : ∀ i : Fin (n + 1), FactorSpace L ρ i ↦
        fun i : Fin k ↦ projSucc u (Nat.lt_trans i.2 hkn)) :=
      continuous_pi fun i ↦
        continuous_apply (⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_trans i.2 hkn)⟩ : Fin (n + 1))
    have harg : Continuous (fun u : ∀ i : Fin (n + 1), FactorSpace L ρ i ↦
        (projZero u (by omega),
          fun i : Fin k ↦ projSucc u (Nat.lt_trans i.2 hkn))) :=
      hpi_zero.prodMk hpi_pref
    have hsub :
        (fun u : ∀ i : Fin (n + 1), FactorSpace L ρ i ↦
          (projSucc (Γ (fun i ↦ if i < ⟨k + 1, hk⟩ then u i else yStar i)) hkn).1) =
        fun u ↦ psiOp k hρ_pref (hρ ⟨k, hkn⟩) hInvDeriv fInvDeriv gFinvDeriv g
          ef.symm ef.symm.continuous ((projZero u (by omega),
            fun i : Fin k ↦ projSucc u (Nat.lt_trans i.2 hkn)),
            projSucc yStar hkn) := by
      funext u
      simp only [Γ, projSucc, projZero, gammaMap, Fin.mk_lt_mk, Nat.zero_lt_succ,
        ↓reduceIte, Nat.add_lt_add_iff_right, lt_irrefl]
      have harg_eq :
          ((u ⟨0, by omega⟩,
            fun i : Fin k ↦
              if i.1 < k then u ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_trans i.2 hkn)⟩
              else yStar ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_trans i.2 hkn)⟩),
            yStar ⟨k + 1, hk⟩) =
          ((u ⟨0, by omega⟩,
            fun i : Fin k ↦ u ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_trans i.2 hkn)⟩),
            yStar ⟨k + 1, hk⟩) := by
        refine Prod.ext (Prod.ext rfl (funext fun i ↦ ?_)) rfl
        have hi_lt : i.1 < k := i.2
        simp only [hi_lt, ↓reduceIte]
      exact congrArg (psiOp k hρ_pref (hρ ⟨k, hkn⟩) hInvDeriv fInvDeriv gFinvDeriv g
        ef.symm ef.symm.continuous) harg_eq
    have hcont_val : Continuous (fun u : ∀ i : Fin (n + 1), FactorSpace L ρ i ↦
        (projSucc (Γ (fun i ↦ if i < ⟨k + 1, hk⟩ then u i else yStar i)) hkn).1) := by
      rw [hsub]
      exact hcont_psi.comp harg
    exact continuous_induced_rng.mpr hcont_val

/-! ### 4. Derivative Induction along $\Gamma^m(0)$ and Uniform Passage to the Limit -/

private lemma tendstoUniformly_of_tendsto_bcf {f_seq : ℕ → (ℝ →ᵇ ℝ)} {f_lim : ℝ →ᵇ ℝ}
    (ht : Tendsto f_seq atTop (𝓝 f_lim)) :
    TendstoUniformly (fun m x ↦ f_seq m x) (fun x ↦ f_lim x) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
  filter_upwards [eventually_ge_atTop N] with m hm x
  rw [dist_comm]
  exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hN m hm)

private lemma contDiff_succ_of_hasDerivAt_iteratedDeriv {d : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ d f) (hg : Continuous g)
    (hderiv : ∀ x : ℝ, HasDerivAt (iteratedDeriv d f) (g x) x) :
    ContDiff ℝ (d + 1) f := by
  induction d generalizing f with
  | zero =>
    rw [Nat.cast_zero, zero_add, contDiff_one_iff_deriv]
    have hdiff : Differentiable ℝ f := fun x ↦ by
      simpa [iteratedDeriv_zero] using (hderiv x).differentiableAt
    have hderiv_eq : deriv f = g := funext fun x ↦ by
      simpa [iteratedDeriv_zero] using (hderiv x).deriv
    exact ⟨hdiff, by rw [hderiv_eq]; exact hg⟩
  | succ d ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hf ⊢
    refine ⟨hf.1, by simp, ih hf.2.2 fun x ↦ ?_⟩
    simpa only [iteratedDeriv_succ'] using hderiv x

/-- Along the orbit starting from $0$, the $m$-th iterate $\Gamma^m(0) = (\phi_m, \phi_{1,m}, \dots,
\phi_{n,m})$ satisfies $\phi_m \in C^n(\mathbb{R})$ and $\phi_m^{(k)} = \phi_{k,m}$ everywhere
on $\mathbb{R}$ for every $1 \le k \le n$ and every $m \ge 0$ (`\eqref{www}`). -/
theorem iterate_gammaMap_deriv {n : ℕ} (hn : 1 ≤ n)
    (eh ef : ContDiffDiffeomorph ℝ n ℝ ℝ)
    (g : ℝ →ᵇ ℝ) (hg_cont : ContDiff ℝ n g) {m α β L ρ₁ : ℝ} {ρ : Fin n → ℝ}
    (hm_pos : 0 < m) (hα_pos : 0 < α) (hβ_nonneg : 0 ≤ β)
    (heh_lip : LipschitzWith (Real.toNNReal m⁻¹) eh.symm)
    (hef_lip : LipschitzWith (Real.toNNReal α⁻¹) ef.symm)
    (hg_lip : LipschitzWith (Real.toNNReal β) g)
    (hL_nonneg : 0 ≤ L) (hL_quad : L ^ 2 - m * α * L + β ≤ 0)
    (hρ : ∀ i : Fin n, 0 ≤ ρ i) (hρ₀ : ρ ⟨0, hn⟩ = ρ₁)
    (hρ₁_quad : ρ₁ ^ 2 - m * α * ρ₁ + β ≤ 0)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ))
    (hhInv_eq : ∀ j ∈ Finset.Icc 1 n, ∀ y : ℝ, hInvDeriv j y = iteratedDeriv j eh.symm y)
    (hfInv_eq : ∀ j ∈ Finset.Icc 1 n, ∀ x : ℝ, fInvDeriv j x = iteratedDeriv j ef.symm x)
    (hgFinv_eq : ∀ j ∈ Finset.Icc 1 n, ∀ x : ℝ, gFinvDeriv j x = iteratedDeriv j (g ∘ ef.symm) x)
    (hh1_bound : ∀ y : ℝ, |hInvDeriv 1 y| ≤ m⁻¹)
    (hf1_bound : ∀ x : ℝ, |fInvDeriv 1 x| ≤ α⁻¹)
    (hgf1_bound : ∀ x : ℝ, |gFinvDeriv 1 x| ≤ β * α⁻¹)
    (hρ_step : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
      (ρ ⟨k, hkn⟩ * ρ₁ ^ (k + 1) + ρ ⟨k, hkn⟩ * ρ₁) / (m * α ^ (k + 1)) +
        jetExprBound (fun j : Fin k ↦ ρ ⟨j.1, Nat.lt_trans j.2 hkn⟩)
          hInvDeriv (hkExpr k hk1 fInvDeriv gFinvDeriv) ≤ ρ ⟨k, hkn⟩)
    (iter : ℕ) :
    ContDiff ℝ n
      ((projZero ((gammaMap hn eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip
        hL_nonneg hL_quad hρ hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv
        hh1_bound hf1_bound hgf1_bound hρ_step)^[iter]
        (zeroFactorVec hL_nonneg hρ)) (by omega)) : ℝ → ℝ) ∧
    ∀ (k : ℕ) (hk : k < n) (x : ℝ),
      iteratedDeriv (k + 1)
        ((projZero ((gammaMap hn eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip
          hL_nonneg hL_quad hρ hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv
          hh1_bound hf1_bound hgf1_bound hρ_step)^[iter]
          (zeroFactorVec hL_nonneg hρ)) (by omega)) : ℝ → ℝ) x =
      ((projSucc ((gammaMap hn eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip
        hL_nonneg hL_quad hρ hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv
        hh1_bound hf1_bound hgf1_bound hρ_step)^[iter]
        (zeroFactorVec hL_nonneg hρ)) hk) : ℝ → ℝ) x := by
  set Γ := gammaMap hn eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip hL_nonneg hL_quad
    hρ hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv hh1_bound hf1_bound hgf1_bound hρ_step
  set y₀ := zeroFactorVec hL_nonneg hρ
  induction iter with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    refine ⟨?_, fun k hk x ↦ ?_⟩
    · have h0 : (projZero y₀ (by omega) : ℝ → ℝ) = fun _ ↦ (0 : ℝ) := rfl
      rw [h0]
      exact contDiff_const
    · have h0 : (projZero y₀ (by omega) : ℝ → ℝ) = fun _ ↦ (0 : ℝ) := rfl
      rw [h0, iteratedDeriv_const]
      rfl
  | succ iter ih =>
    obtain ⟨ih_cont, ih_deriv⟩ := ih
    rw [iterate_succ_apply']
    refine ⟨?_, fun k hk x ↦ ?_⟩
    · have hlam :
          (projZero (Γ (Γ^[iter] y₀)) (by omega) : ℝ → ℝ) =
          eh.symm ∘ (fun z : ℝ ↦
            (projZero (Γ^[iter] y₀) (by omega) : ℝ → ℝ)
              ((projZero (Γ^[iter] y₀) (by omega) : ℝ → ℝ) (ef.symm z)) -
              g (ef.symm z)) := by
        ext z
        rfl
      rw [hlam]
      exact eh.contDiff_symm.comp
        ((ih_cont.comp (ih_cont.comp ef.contDiff_symm)).sub (hg_cont.comp ef.contDiff_symm))
    · have hk1_le_n : ((k + 1 : ℕ) : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast Nat.succ_le_of_lt hk
      exact iteratedDeriv_lambdaOp_eq_psiOp k (Nat.succ_le_of_lt hk) eh ef g hg_cont
        hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip hL_nonneg hL_quad
        (fun j : Fin k ↦ hρ ⟨j.1, Nat.lt_trans j.2 hk⟩) (hρ ⟨k, hk⟩)
        hInvDeriv fInvDeriv gFinvDeriv hhInv_eq hfInv_eq hgFinv_eq
        (projZero (Γ^[iter] y₀) (by omega)) (ih_cont.of_le hk1_le_n)
        (fun j : Fin k ↦ projSucc (Γ^[iter] y₀) (Nat.lt_trans j.2 hk))
        (fun j z ↦ (ih_deriv j.1 (Nat.lt_trans j.2 hk) z).symm)
        (projSucc (Γ^[iter] y₀) hk)
        (fun z ↦ (ih_deriv k hk z).symm) x

/-! ### 5. Proof of Theorem 1 (`\label{th}`) and Concrete Example (`\label{example equation}`) -/

private lemma exists_bound_iteratedDeriv_comp {n : ℕ} (hn : 1 ≤ n)
    {h f : ℝ → ℝ} (hh : ContDiff ℝ n h) (hf : ContDiff ℝ n f)
    (hh_bnd : ∀ j ∈ Finset.Icc 1 n, ∃ M : ℝ, ∀ x : ℝ, |iteratedDeriv j h x| ≤ M)
    (hf_bnd : ∀ i ∈ Finset.Icc 1 n, ∃ M : ℝ, ∀ x : ℝ, |iteratedDeriv i f x| ≤ M) :
    ∀ k ∈ Finset.Icc 1 n, ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv k (h ∘ f) x| ≤ C := by
  choose Mh hMh using hh_bnd
  choose Mf hMf using hf_bnd
  have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  let B_h : ℝ := max 0 (Finset.sup' (Finset.Icc 1 n) ⟨1, h1_mem⟩
    (fun j ↦ if hj : j ∈ Finset.Icc 1 n then Mh j hj else 0))
  let B_f : ℝ := max 0 (Finset.sup' (Finset.Icc 1 n) ⟨1, h1_mem⟩
    (fun i ↦ if hi : i ∈ Finset.Icc 1 n then Mf i hi else 0))
  have hBh : ∀ j ∈ Finset.Icc 1 n, ∀ x : ℝ, |iteratedDeriv j h x| ≤ B_h := fun j hj x ↦ by
    have hle := Finset.le_sup' (fun r ↦ if hr : r ∈ Finset.Icc 1 n then Mh r hr else 0) hj
    simp only [hj, ↓reduceDIte] at hle
    exact (hMh j hj x).trans (hle.trans (le_max_right _ _))
  have hBf : ∀ i ∈ Finset.Icc 1 n, ∀ x : ℝ, |iteratedDeriv i f x| ≤ B_f := fun i hi x ↦ by
    have hle := Finset.le_sup' (fun r ↦ if hr : r ∈ Finset.Icc 1 n then Mf r hr else 0) hi
    simp only [hi, ↓reduceDIte] at hle
    exact (hMf i hi x).trans (hle.trans (le_max_right _ _))
  intro k hk
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have hk_le_n : (k : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hkn
  refine ⟨∑ ℓ ∈ Analysis.faaDiBrunoPartitions k,
    (Analysis.faaDiBrunoCoeff k ℓ : ℝ) * B_h * B_f ^ (Analysis.faaDiBrunoOrder k ℓ),
    fun x ↦ ?_⟩
  have hnorm := Analysis.norm_iteratedDeriv_comp_le hk1 (hh.of_le hk_le_n) (hf.of_le hk_le_n) x
    (M_h := B_h) (M_g := B_f)
    (fun j hj1 hjk ↦ by
      rw [Real.norm_eq_abs]
      exact hBh j (Finset.mem_Icc.mpr ⟨hj1, hjk.trans hkn⟩) (f x))
    (fun i hi1 hik ↦ by
      rw [Real.norm_eq_abs]
      exact hBf i (Finset.mem_Icc.mpr ⟨hi1, hik.trans hkn⟩) x)
  simpa [Real.norm_eq_abs] using hnorm

/-- Explicit-parameter form of Theorem 1: given $L, \rho_1 > 0$ satisfying `\eqref{3}`,
`\eqref{44}`, and `\eqref{55}`, there exists a bounded $C^n$ solution $\phi : \mathbb{R} \to
\mathbb{R}$ of $\phi(\phi(x)) = h(\phi(f(x))) + g(x)$ with bounded derivatives of orders $1$ to
$n$. -/
theorem exists_contDiff_sol_of_params {n : ℕ} (hn : 1 ≤ n)
    {h f g : ℝ → ℝ} (hh : ContDiff ℝ n h) (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    {m α β L ρ₁ : ℝ} (hm : 1 < m) (hα : 0 < α)
    (hh_inf : ∀ x : ℝ, m ≤ |iteratedDeriv 1 h x|)
    (hf_inf : ∀ x : ℝ, α ≤ |iteratedDeriv 1 f x|)
    (hh_bnd : ∀ k ∈ Finset.Icc 1 n, ∃ M : ℝ, ∀ x : ℝ, |iteratedDeriv k h x| ≤ M)
    (hf_bnd : ∀ k ∈ Finset.Icc 1 n, ∃ M : ℝ, ∀ x : ℝ, |iteratedDeriv k f x| ≤ M)
    (hg_sup : ∃ M : ℝ, ∀ x : ℝ, |g x| ≤ M)
    (hg_deriv_bnd : ∀ k ∈ Finset.Icc 1 n, ∀ x : ℝ, |iteratedDeriv k g x| ≤ β)
    (hL_pos : 0 < L) (hL_quad : L ^ 2 - m * α * L + β ≤ 0) (hL_lt : L < m - 1)
    (hρ₁_pos : 0 < ρ₁) (hρ₁_quad : ρ₁ ^ 2 - m * α * ρ₁ + β ≤ 0)
    (hρ₁_ineq : ∀ k ∈ Finset.Icc 1 n, ρ₁ ^ k + ρ₁ < m * α ^ k) :
    ∃ φ : ℝ → ℝ,
      ContDiff ℝ n φ ∧
      (∀ x : ℝ, φ (φ x) = h (φ (f x)) + g x) ∧
      (∃ M₀ : ℝ, ∀ x : ℝ, |φ x| ≤ M₀) ∧
      (∀ k ∈ Finset.Icc 1 n, ∃ M_k : ℝ, ∀ x : ℝ, |iteratedDeriv k φ x| ≤ M_k) := by
  have hm_pos : 0 < m := zero_lt_one.trans hm
  have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hβ_nonneg : 0 ≤ β :=
    (abs_nonneg (iteratedDeriv 1 g 0)).trans (hg_deriv_bnd 1 h1_mem 0)
  set eh := globalDiffeoOfDerivBound hn hh hm_pos hh_inf
  set ef := globalDiffeoOfDerivBound hn hf hα hf_inf
  have heh_lip := lipschitzWith_symm_globalDiffeoOfDerivBound hn hh hm_pos hh_inf
  have hef_lip := lipschitzWith_symm_globalDiffeoOfDerivBound hn hf hα hf_inf
  have hg_cont_zero : Continuous g := hg.continuous
  let gBcf : ℝ →ᵇ ℝ := bcfOfBoundedContDiff g hg_cont_zero hg_sup
  have hg_cont_bcf : ContDiff ℝ n gBcf := hg
  have hg_lip : LipschitzWith (Real.toNNReal β) gBcf := by
    have hdiff_g : Differentiable ℝ g := hg.differentiable (by positivity)
    refine lipschitzWith_of_nnNorm_deriv_le hdiff_g fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal β hβ_nonneg]
    have h1 := hg_deriv_bnd 1 h1_mem x
    rw [iteratedDeriv_one] at h1
    exact h1
  have hh_inv_bnds := exists_bound_iteratedDeriv_symm hn hh hm_pos hh_inf hh_bnd
  have hf_inv_bnds := exists_bound_iteratedDeriv_symm hn hf hα hf_inf hf_bnd
  have hg_comp_bnds := exists_bound_iteratedDeriv_comp hn hg_cont_bcf ef.contDiff_symm
    (fun j hj ↦ ⟨β, hg_deriv_bnd j hj⟩)
    (fun j hj ↦ let ⟨C, _, hC⟩ := hf_inv_bnds j hj; ⟨C, hC⟩)
  let hInvDeriv : ℕ → (ℝ →ᵇ ℝ) := fun j ↦
    if hj : j ∈ Finset.Icc 1 n then
      have hj_le : (j : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
      bcfOfBoundedContDiff (iteratedDeriv j eh.symm)
        (eh.contDiff_symm.continuous_iteratedDeriv j hj_le)
        (let ⟨C, _, hC⟩ := hh_inv_bnds j hj; ⟨C, hC⟩)
    else 0
  let fInvDeriv : ℕ → (ℝ →ᵇ ℝ) := fun j ↦
    if hj : j ∈ Finset.Icc 1 n then
      have hj_le : (j : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
      bcfOfBoundedContDiff (iteratedDeriv j ef.symm)
        (ef.contDiff_symm.continuous_iteratedDeriv j hj_le)
        (let ⟨C, _, hC⟩ := hf_inv_bnds j hj; ⟨C, hC⟩)
    else 0
  let gFinvDeriv : ℕ → (ℝ →ᵇ ℝ) := fun j ↦
    if hj : j ∈ Finset.Icc 1 n then
      have hj_le : (j : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
      have hcomp_cd : ContDiff ℝ n (gBcf ∘ ef.symm) := hg_cont_bcf.comp ef.contDiff_symm
      bcfOfBoundedContDiff (iteratedDeriv j (gBcf ∘ ef.symm))
        (hcomp_cd.continuous_iteratedDeriv j hj_le)
        (hg_comp_bnds j hj)
    else 0
  have hhInv_eq : ∀ j ∈ Finset.Icc 1 n, ∀ y : ℝ, hInvDeriv j y = iteratedDeriv j eh.symm y :=
    fun j hj y ↦ by simp only [hInvDeriv, hj, ↓reduceDIte, coe_bcfOfBoundedContDiff]
  have hfInv_eq : ∀ j ∈ Finset.Icc 1 n, ∀ x : ℝ, fInvDeriv j x = iteratedDeriv j ef.symm x :=
    fun j hj x ↦ by simp only [fInvDeriv, hj, ↓reduceDIte, coe_bcfOfBoundedContDiff]
  have hgFinv_eq :
      ∀ j ∈ Finset.Icc 1 n, ∀ x : ℝ, gFinvDeriv j x = iteratedDeriv j (gBcf ∘ ef.symm) x :=
    fun j hj x ↦ by simp only [gFinvDeriv, hj, ↓reduceDIte, coe_bcfOfBoundedContDiff]
  have hh1_bound : ∀ y : ℝ, |hInvDeriv 1 y| ≤ m⁻¹ := fun y ↦ by
    rw [hhInv_eq 1 h1_mem y, iteratedDeriv_one]
    exact abs_deriv_symm_le_inv hn hh hm_pos hh_inf y
  have hf1_bound : ∀ x : ℝ, |fInvDeriv 1 x| ≤ α⁻¹ := fun x ↦ by
    rw [hfInv_eq 1 h1_mem x, iteratedDeriv_one]
    exact abs_deriv_symm_le_inv hn hf hα hf_inf x
  have hgf1_bound : ∀ x : ℝ, |gFinvDeriv 1 x| ≤ β * α⁻¹ := fun x ↦ by
    rw [hgFinv_eq 1 h1_mem x]
    have hn_top : (1 : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hn
    rw [Analysis.iteratedDeriv_comp_one
        (hg_cont_bcf.of_le hn_top) (ef.contDiff_symm.of_le hn_top) x, abs_mul]
    have hg1 : |iteratedDeriv 1 gBcf (ef.symm x)| ≤ β := hg_deriv_bnd 1 h1_mem (ef.symm x)
    have hef1 : |iteratedDeriv 1 ef.symm x| ≤ α⁻¹ := by
      rw [iteratedDeriv_one]
      exact abs_deriv_symm_le_inv hn hf hα hf_inf x
    exact mul_le_mul hg1 hef1 (abs_nonneg _) hβ_nonneg
  obtain ⟨ρ, hρ_pos, hρ₀, hρ_step⟩ :=
    exists_rhoSeq hn hm_pos hα hρ₁_pos hρ₁_ineq hInvDeriv fInvDeriv gFinvDeriv
  have hρ_nonneg : ∀ i : Fin n, 0 ≤ ρ i := fun i ↦ (hρ_pos i).le
  have : ∀ j : Fin (n + 1), Nonempty (FactorSpace L ρ j) :=
    fun j ↦ nonempty_factorSpace hL_pos.le hρ_nonneg j
  set Γ := gammaMap hn eh ef gBcf hm_pos hα hβ_nonneg heh_lip hef_lip hg_lip hL_pos.le hL_quad
    hρ_nonneg hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv hh1_bound hf1_bound hgf1_bound hρ_step
  set γ := uniformFiberContractionConst L m α ρ₁ n
  have hγ : γ < 1 :=
    uniformFiberContractionConst_lt_one hm hα hL_pos.le hL_lt hρ₁_pos.le hρ₁_ineq
  have htri : Topology.IsTriangularMap Γ :=
    isTriangularMap_gammaMap hn eh ef gBcf hm_pos hα hβ_nonneg heh_lip hef_lip hg_lip
      hL_pos.le hL_quad hρ_nonneg hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv
      hh1_bound hf1_bound hgf1_bound hρ_step
  have hufc : Topology.IsUniformFiberContraction γ Γ :=
    isUniformFiberContraction_gammaMap hn eh ef gBcf hm hα hβ_nonneg heh_lip hef_lip hg_lip
      hL_pos.le hL_quad hL_lt hρ_nonneg hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv
      hh1_bound hf1_bound hgf1_bound hρ_step
  set yStar := Topology.fiberContractionFixedPoint hγ hufc
  have hyStar : IsFixedPt Γ yStar := Topology.isFixedPt_fiberContractionFixedPoint hγ htri hufc
  set φ : ℝ → ℝ := (projZero yStar (by omega) : ℝ → ℝ)
  have hfix0 : IsFixedPt
      (lambdaOp eh ef gBcf hm_pos hα hβ_nonneg heh_lip hef_lip hg_lip hL_pos.le hL_quad)
      (projZero yStar (by omega)) :=
    congrFun hyStar ⟨0, by omega⟩
  have hsol : ∀ x : ℝ, φ (φ x) = h (φ (f x)) + g x := by
    intro x
    have hx := (isFixedPt_lambdaOp_iff eh ef gBcf hm_pos hα hβ_nonneg heh_lip hef_lip hg_lip
      hL_pos.le hL_quad (projZero yStar (by omega))).mp hfix0 x
    simpa only [φ, eh, ef, gBcf, globalDiffeoOfDerivBound_apply, coe_bcfOfBoundedContDiff] using hx
  set y₀ := zeroFactorVec hL_pos.le hρ_nonneg
  have htend : Tendsto (fun iter ↦ Γ^[iter] y₀) atTop (𝓝 yStar) :=
    Topology.tendsto_iterate_of_fiberContraction hγ htri hufc
      (isFiberContinuousAt_gammaMap hn eh ef gBcf hm_pos hα hβ_nonneg heh_lip hef_lip hg_lip
        hL_pos.le hL_quad hρ_nonneg hρ₀ hρ₁_quad hInvDeriv fInvDeriv gFinvDeriv
        hh1_bound hf1_bound hgf1_bound hρ_step yStar)
      y₀
  have hiter_deriv := iterate_gammaMap_deriv hn eh ef gBcf hg_cont_bcf hm_pos hα hβ_nonneg
    heh_lip hef_lip hg_lip hL_pos.le hL_quad hρ_nonneg hρ₀ hρ₁_quad
    hInvDeriv fInvDeriv gFinvDeriv hhInv_eq hfInv_eq hgFinv_eq
    hh1_bound hf1_bound hgf1_bound hρ_step
  have htend0 :
      Tendsto (fun iter ↦ projZero (Γ^[iter] y₀) (by omega)) atTop
        (𝓝 (projZero yStar (by omega))) :=
    tendsto_pi_nhds.mp htend ⟨0, by omega⟩
  have hunif0 :
      TendstoUniformly (fun iter x ↦ (projZero (Γ^[iter] y₀) (by omega)).1 x)
        (fun x ↦ φ x) atTop :=
    tendstoUniformly_of_tendsto_bcf ((continuous_subtype_val.tendsto _).comp htend0)
  have hunif_succ : ∀ (k : ℕ) (hk : k < n),
      TendstoUniformly
        (fun iter x ↦ (projSucc (Γ^[iter] y₀) hk).1 x)
        (fun x ↦ (projSucc yStar hk).1 x) atTop := by
    intro k hk
    have htend_k :
        Tendsto (fun iter ↦ projSucc (Γ^[iter] y₀) hk) atTop (𝓝 (projSucc yStar hk)) :=
      tendsto_pi_nhds.mp htend ⟨k + 1, Nat.succ_lt_succ hk⟩
    exact tendstoUniformly_of_tendsto_bcf ((continuous_subtype_val.tendsto _).comp htend_k)
  have hreg : ∀ (d : ℕ) (hd : d ≤ n),
      ContDiff ℝ d φ ∧
      ∀ (k : ℕ) (hk : k < d) (x : ℝ),
        iteratedDeriv (k + 1) φ x =
          (projSucc yStar (Nat.lt_of_lt_of_le hk hd)).1 x := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨?_, fun k hk _ ↦ by omega⟩
      rw [Nat.cast_zero, contDiff_zero]
      exact (projZero yStar (by omega)).1.continuous
    | succ d ih =>
      intro hd
      obtain ⟨ih_cd, ih_eq⟩ := ih (Nat.le_of_succ_le hd)
      have hderiv_at : ∀ x : ℝ,
          HasDerivAt (iteratedDeriv d φ)
            ((projSucc yStar hd).1 x) x := by
        intro x
        refine hasDerivAt_of_tendstoUniformly
          (f := fun iter z ↦ iteratedDeriv d (projZero (Γ^[iter] y₀) (by omega) : ℝ → ℝ) z)
          (hunif_succ d hd)
          (Eventually.of_forall fun iter z ↦ ?_) (fun z ↦ ?_) x
        · have hiter_cd : ContDiff ℝ ((d + 1 : ℕ) : ℕ∞ω)
              (projZero (Γ^[iter] y₀) (by omega) : ℝ → ℝ) :=
            (hiter_deriv iter).1.of_le (by exact_mod_cast hd)
          have hiter_has : HasDerivAt
              (iteratedDeriv d (projZero (Γ^[iter] y₀) (by omega) : ℝ → ℝ))
              (iteratedDeriv (d + 1) (projZero (Γ^[iter] y₀) (by omega) : ℝ → ℝ) z) z := by
            rw [iteratedDeriv_succ]
            have hdiff_d : Differentiable ℝ
                (iteratedDeriv d (projZero (Γ^[iter] y₀) (by omega) : ℝ → ℝ)) :=
              hiter_cd.differentiable_iteratedDeriv d (by exact_mod_cast Nat.lt_succ_self d)
            exact (hdiff_d z).hasDerivAt
          have hrew_val :
              iteratedDeriv (d + 1) (projZero (Γ^[iter] y₀) (by omega) : ℝ → ℝ) z =
                (projSucc (Γ^[iter] y₀) hd).1 z :=
            (hiter_deriv iter).2 d hd z
          rwa [hrew_val] at hiter_has
        · cases d with
          | zero =>
            simp only [iteratedDeriv_zero]
            exact hunif0.tendsto_at z
          | succ d' =>
            have hd' : d' < n := by omega
            have h_lhs : ∀ iter : ℕ,
                iteratedDeriv (d' + 1) (projZero (Γ^[iter] y₀) (by omega) : ℝ → ℝ) z =
                  (projSucc (Γ^[iter] y₀) hd').1 z :=
              fun iter ↦ (hiter_deriv iter).2 d' hd' z
            have h_rhs : iteratedDeriv (d' + 1) φ z =
                (projSucc yStar hd').1 z :=
              ih_eq d' (Nat.lt_succ_self d') z
            simp_rw [h_lhs, h_rhs]
            exact (hunif_succ d' hd').tendsto_at z
      have hcd_succ : ContDiff ℝ (d + 1) φ :=
        contDiff_succ_of_hasDerivAt_iteratedDeriv ih_cd
          (projSucc yStar hd).1.continuous hderiv_at
      refine ⟨hcd_succ, fun k hk x ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk_lt | rfl
      · exact ih_eq k hk_lt x
      · rw [iteratedDeriv_succ]
        exact (hderiv_at x).deriv
  obtain ⟨hφ_cd, hφ_deriv_eq⟩ := hreg n le_rfl
  refine ⟨φ, hφ_cd, hsol, ⟨‖(projZero yStar (by omega)).1‖, fun x ↦ ?_⟩, fun k hk ↦ ?_⟩
  · simpa [φ, Real.norm_eq_abs] using (projZero yStar (by omega)).1.norm_coe_le_norm x
  · obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨ρ ⟨j, by omega⟩, fun x ↦ ?_⟩
    rw [hφ_deriv_eq j (by omega) x]
    exact (projSucc yStar (by omega)).abs_apply_le x

/-- **Theorem 1** (`\label{th}` of `arXiv:2604.14244v1`): for every integer $n \ge 2$, every
$m > 1$, and every $\alpha > 0$, there exists $\beta_0 > 0$ such that for all $0 < \beta < \beta_0$
and all $C^n$ functions $h, f, g : \mathbb{R} \to \mathbb{R}$ satisfying $|h'(x)| \ge m$,
$|f'(x)| \ge \alpha$, uniform bounds on $h^{(k)}, f^{(k)}$ ($1 \le k \le n$) and $g$, and
$|g^{(k)}(x)| \le \beta$ ($1 \le k \le n$), the iterative functional equation
$\phi(\phi(x)) = h(\phi(f(x))) + g(x)$ admits a bounded $C^n$ solution $\phi : \mathbb{R} \to
\mathbb{R}$ whose derivatives of orders $1$ through $n$ are bounded on $\mathbb{R}$. -/
theorem exists_contDiff_sol_iter_func_eq {n : ℕ} (hn : 2 ≤ n)
    {m α : ℝ} (hm : 1 < m) (hα : 0 < α) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ {β : ℝ}, 0 < β → β < β₀ →
        ∀ {h f g : ℝ → ℝ},
          ContDiff ℝ n h → ContDiff ℝ n f → ContDiff ℝ n g →
          (∀ x : ℝ, m ≤ |iteratedDeriv 1 h x|) →
          (∀ x : ℝ, α ≤ |iteratedDeriv 1 f x|) →
          (∀ k ∈ Finset.Icc 1 n, ∃ M : ℝ, ∀ x : ℝ, |iteratedDeriv k h x| ≤ M) →
          (∀ k ∈ Finset.Icc 1 n, ∃ M : ℝ, ∀ x : ℝ, |iteratedDeriv k f x| ≤ M) →
          (∃ M : ℝ, ∀ x : ℝ, |g x| ≤ M) →
          (∀ k ∈ Finset.Icc 1 n, ∀ x : ℝ, |iteratedDeriv k g x| ≤ β) →
          ∃ φ : ℝ → ℝ,
            ContDiff ℝ n φ ∧
            (∀ x : ℝ, φ (φ x) = h (φ (f x)) + g x) ∧
            (∃ M₀ : ℝ, ∀ x : ℝ, |φ x| ≤ M₀) ∧
            (∀ k ∈ Finset.Icc 1 n, ∃ M_k : ℝ, ∀ x : ℝ, |iteratedDeriv k φ x| ≤ M_k) := by
  obtain ⟨β₀, hβ₀_pos, h_params⟩ := exists_small_beta_params hn hm hα
  refine ⟨β₀, hβ₀_pos, fun {β} hβ_pos hβ_lt {h f g} hh hf hg hh_inf hf_inf hh_bnd hf_bnd
    hg_sup hg_deriv ↦ ?_⟩
  obtain ⟨L, ρ₁, hL_pos, hρ₁_pos, hL_lo, hL_hi, hL_lt, hρ₁_lo, hρ₁_hi, _, hρ₁_ineq⟩ :=
    h_params β hβ_pos hβ_lt
  have hD_nonneg : 0 ≤ m ^ 2 * α ^ 2 - 4 * β := by
    by_contra hneg
    push Not at hneg
    have hsq0 : Real.sqrt (m ^ 2 * α ^ 2 - 4 * β) = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
    rw [hsq0] at hL_lo hL_hi
    have hL_eq : L = m * α / 2 := by linarith
    nlinarith
  have hL_quad : L ^ 2 - m * α * L + β ≤ 0 := by
    have hq := sq_sub_mul_add_le_zero_of_mem_roots hD_nonneg
      (show m ^ 2 * α ^ 2 - 4 * β = (m * α) ^ 2 - 4 * β by ring) hL_lo hL_hi
    linarith
  have hρ₁_quad : ρ₁ ^ 2 - m * α * ρ₁ + β ≤ 0 := by
    have hq := sq_sub_mul_add_le_zero_of_mem_roots hD_nonneg
      (show m ^ 2 * α ^ 2 - 4 * β = (m * α) ^ 2 - 4 * β by ring) hρ₁_lo hρ₁_hi
    linarith
  exact exists_contDiff_sol_of_params (by omega) hh hf hg hm hα hh_inf hf_inf hh_bnd hf_bnd
    hg_sup hg_deriv hL_pos hL_quad hL_lt hρ₁_pos hρ₁_quad hρ₁_ineq

private lemma abs_iteratedDeriv_sin_cos_le (k : ℕ) (x : ℝ) :
    |iteratedDeriv k Real.sin x| ≤ 1 ∧ |iteratedDeriv k Real.cos x| ≤ 1 := by
  induction k generalizing x with
  | zero =>
    simpa only [iteratedDeriv_zero] using ⟨Real.abs_sin_le_one x, Real.abs_cos_le_one x⟩
  | succ k ih =>
    constructor
    · rw [iteratedDeriv_succ', Real.deriv_sin]
      exact (ih x).2
    · have hdc : deriv Real.cos = fun y : ℝ ↦ -Real.sin y := funext fun _ ↦ Real.deriv_cos
      rw [iteratedDeriv_succ', hdc]
      have hneg : iteratedDeriv k (fun y : ℝ ↦ -Real.sin y) x = -iteratedDeriv k Real.sin x :=
        iteratedDeriv_fun_neg k Real.sin x
      rw [hneg, abs_neg]
      exact (ih x).1

/-- **Example** (`\label{example equation}` of `arXiv:2604.14244v1`): for every integer $n \ge 2$,
the iterative functional equation
$\phi(\phi(x)) = 2\phi(3x) + \frac{\sin x}{100}$
admits a bounded $C^n$ solution $\phi : \mathbb{R} \to \mathbb{R}$ with bounded derivatives up
to order $n$, verified with $m = \frac{3}{2}$, $\alpha = 2$, $\beta = \frac{1}{100}$,
$L = \frac{1}{100}$, and $\rho_1 = \frac{1}{2}$. -/
theorem exists_contDiff_sol_example_equation {n : ℕ} (hn : 2 ≤ n) :
    ∃ φ : ℝ → ℝ,
      ContDiff ℝ n φ ∧
      (∀ x : ℝ, φ (φ x) = 2 * φ (3 * x) + Real.sin x / 100) ∧
      (∃ M₀ : ℝ, ∀ x : ℝ, |φ x| ≤ M₀) ∧
      (∀ k ∈ Finset.Icc 1 n, ∃ M_k : ℝ, ∀ x : ℝ, |iteratedDeriv k φ x| ≤ M_k) := by
  let h : ℝ → ℝ := fun x ↦ 2 * x
  let f : ℝ → ℝ := fun x ↦ 3 * x
  let g : ℝ → ℝ := fun x ↦ Real.sin x / 100
  have hh_cd : ContDiff ℝ n h := contDiff_const.mul contDiff_id
  have hf_cd : ContDiff ℝ n f := contDiff_const.mul contDiff_id
  have hg_cd : ContDiff ℝ n g := Real.contDiff_sin.div_const 100
  have hh_d1 : ∀ x : ℝ, iteratedDeriv 1 h x = 2 := fun x ↦ by
    rw [iteratedDeriv_one]
    have hd : HasDerivAt h (2 * 1) x := (hasDerivAt_id x).const_mul 2
    simpa using hd.deriv
  have hf_d1 : ∀ x : ℝ, iteratedDeriv 1 f x = 3 := fun x ↦ by
    rw [iteratedDeriv_one]
    have hd : HasDerivAt f (3 * 1) x := (hasDerivAt_id x).const_mul 3
    simpa using hd.deriv
  have hg_dk : ∀ (k : ℕ) (x : ℝ), iteratedDeriv k g x = iteratedDeriv k Real.sin x / 100 := by
    intro k x
    have heq : g = (100⁻¹ : ℝ) • Real.sin := funext fun z ↦ by
      simp [g, div_eq_inv_mul]
    rw [heq, iteratedDeriv_const_smul_field]
    simp [div_eq_inv_mul]
  refine exists_contDiff_sol_of_params (by omega) hh_cd hf_cd hg_cd
    (m := 3 / 2) (α := 2) (β := 1 / 100) (L := 1 / 100) (ρ₁ := 1 / 2)
    (by norm_num) (by norm_num)
    (fun x ↦ by rw [hh_d1 x]; norm_num)
    (fun x ↦ by rw [hf_d1 x]; norm_num)
    (fun k hk ↦ ⟨2, fun x ↦ ?_⟩)
    (fun k hk ↦ ⟨3, fun x ↦ ?_⟩)
    ⟨1 / 100, fun x ↦ ?_⟩
    (fun k _ x ↦ ?_)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun k hk ↦ ?_)
  · obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
    · rw [hh_d1 x]; norm_num
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hhd : deriv (deriv h) = 0 := funext fun z ↦ by
        have h1 : deriv h = fun _ ↦ (2 : ℝ) := funext fun w ↦ by
          have hd : HasDerivAt h (2 * 1) w := (hasDerivAt_id w).const_mul 2
          simpa using hd.deriv
        rw [h1]
        exact deriv_const z (2 : ℝ)
      rw [hhd]
      simp
  · obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
    · rw [hf_d1 x]; norm_num
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hfd : deriv (deriv f) = 0 := funext fun z ↦ by
        have h1 : deriv f = fun _ ↦ (3 : ℝ) := funext fun w ↦ by
          have hd : HasDerivAt f (3 * 1) w := (hasDerivAt_id w).const_mul 3
          simpa using hd.deriv
        rw [h1]
        exact deriv_const z (3 : ℝ)
      rw [hfd]
      simp
  · rw [abs_div, Nat.abs_ofNat]
    have hsin := Real.abs_sin_le_one x
    linarith
  · rw [hg_dk k x, abs_div, Nat.abs_ofNat]
    have hsin := (abs_iteratedDeriv_sin_cos_le k x).1
    linarith
  · obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    have hpow1 : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hk1
    linarith

end Papers.arxiv_2604_14244

end
