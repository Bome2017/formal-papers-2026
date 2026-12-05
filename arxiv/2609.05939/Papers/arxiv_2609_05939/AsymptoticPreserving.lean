module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Rahuldev Ghorai, "A
   structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order
   PDEs", arXiv:2609.05939, https://arxiv.org/abs/2609.05939. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05939.AsymptoticFlux
public import Papers.arxiv_2609_05939.AsymptoticLimits

import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IsLUB

/-!
# Asymptotic-Preserving Property of the IMEX Relaxation Scheme (`arXiv:2609.05939`)

This module formalizes discrete gradient propagation and
the headline asymptotic-preserving theorem (Theorem [AP property]) from `\label{sec:AP}` of
Barthwal and Ghorai, *"A structure-preserving implicit-explicit method for a hyperbolic
approximation of fourth-order PDEs"* (`arXiv:2609.05939`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_05939.wellPrepared_leading_p_eq_grad_u`,
  `Papers.arxiv_2609_05939.leading_p_sub_grad_u_preserved`: leading-order well-preparedness and
  one-step preservation of $\mathbf{p}^{n,(0)} - \nabla_h^+ u^{n,(0)}$.
* `Papers.arxiv_2609_05939.limit_p_sub_grad_u_one_step`,
  `Papers.arxiv_2609_05939.limit_p_sub_grad_u_multistep`: one-step and multi-step discrete
  gradient propagation.
* `asymptotic_preserving_property`: Theorem [AP property], assembling the consistent
  fourth-order limit scheme and inverse flux
  representation across all timesteps $n \in \mathbb{N}$.

## Source correspondence

* `main.tex` (`arXiv:2609.05939`):
  * `\label{eq:q_updt_tog-lim_p_grdu}` (L1032–1037): `limit_p_sub_grad_u_one_step`,
    `limit_p_sub_grad_u_multistep`
  * Theorem [AP property] (L936–1040): `asymptotic_preserving_property`

## Formalization Notes

None.
-/

public section

open scoped BigOperators RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2609_05939

/-! ### Private Convergence and Nonnegativity Helpers -/

section Helpers

private lemma eq_zero_of_nonneg_le_mul_eps {a : ℝ} (K eps0 : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (heps0 : 0 < eps0) (h : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → a ≤ K * eps) : a = 0 := by
  by_contra hne
  have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  let eps := min eps0 (a / (2 * (K + 1)))
  have h1 : 0 < eps := lt_min heps0 (div_pos hpos (by linarith))
  have hbound := h h1 (min_le_left _ _)
  have h3 : eps ≤ a / (2 * (K + 1)) := min_le_right _ _
  have hden : 0 < 2 * (K + 1) := by linarith
  have hlt : K * eps < a :=
    (mul_le_mul_of_nonneg_left h3 hK).trans_lt
      (by rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith)
  linarith

private lemma eq_zero_of_norm_le_mul_eps {E : Type*} [SeminormedAddCommGroup E]
    {x : E} (K eps0 : ℝ) (hK : 0 ≤ K) (heps0 : 0 < eps0)
    (h : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ‖x‖ ≤ K * eps) : ‖x‖ = 0 :=
  eq_zero_of_nonneg_le_mul_eps K eps0 (norm_nonneg x) hK heps0 h

private lemma compact_abs_bound_on_Icc {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) (hR : 0 ≤ R) :
    ∃ BP : ℝ, 0 ≤ BP ∧ ∀ x : ℝ, |x| ≤ R → |f x| ≤ BP := by
  obtain ⟨xm, -, hxm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨neg_nonpos.mpr hR, hR⟩⟩
    hf.abs.continuousOn
  exact ⟨|f xm|, abs_nonneg _, fun x hx ↦ hxm (abs_le.mp hx)⟩

/-- Nonnegativity of the leading-order height $0 \le u^{(0)}_{\mathbf{k}}$ whenever
$0 \le u^\epsilon_{\mathbf{k}}$ for $\epsilon \in (0, \epsilon_0]$ and
$\mathbf{U}^\epsilon = \mathbf{U}^{(0)} + \mathcal{O}(\epsilon)$. -/
lemma u_nonneg_of_exp {d N : ℕ} {U : ℝ → GridState d N}
    {U0 : GridState d N} {C eps0 : ℝ} (hExp : AsymptoticExpansion U U0 C eps0)
    (hu_nn : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N, 0 ≤ (U eps).u j)
    (k : Fin d → ZMod N) : 0 ≤ U0.u k := by
  by_contra hneg
  push Not at hneg
  have hC := hExp.C_nonneg
  let eps := min eps0 (-U0.u k / (2 * (C + 1)))
  have hpos : 0 < eps := lt_min hExp.eps0_pos (div_pos (neg_pos.mpr hneg) (by linarith))
  have hle : eps ≤ eps0 := min_le_left _ _
  have h3 : eps ≤ -U0.u k / (2 * (C + 1)) := min_le_right _ _
  have hden : 0 < 2 * (C + 1) := by linarith
  have hlt : C * eps < -U0.u k :=
    (mul_le_mul_of_nonneg_left h3 hC).trans_lt
      (by rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith)
  have hhi := (abs_le.mp (hExp.u_bound hpos hle k)).2
  have hnn := hu_nn hpos hle k
  linarith

end Helpers

/-! ### Discrete Gradient Propagation & AP Theorem -/

section GradientPropagationAndAP

variable {d N : ℕ}

/-- A well-prepared discrete family (`WellPreparedDiscreteFamily`) admitting an asymptotic
expansion satisfies $\mathbf{p}^{(0)}_{\mathbf{j}} = (\nabla_h^+ u^{(0)})_{\mathbf{j}}$
identically at leading order. -/
theorem wellPrepared_leading_p_eq_grad_u {P : ModelParams} {G : PeriodicDiffGrid d N}
    {U : ℝ → GridState d N} {U0 : GridState d N} {C C_wp eps0 : ℝ}
    (hExp : AsymptoticExpansion U U0 C eps0)
    (hWP : WellPreparedDiscreteFamily P G U C_wp eps0) (j : Fin d → ZMod N) :
    U0.p j = gradFwd G.dx U0.u j := by
  have hC := hExp.C_nonneg; have hCwp := hWP.C_nonneg; have hdx := G.dx_pos
  let K := C + C_wp + (2 * Real.sqrt (d : ℝ) / G.dx) * C
  have hnorm0 : ‖U0.p j - gradFwd G.dx U0.u j‖ = 0 := by
    refine eq_zero_of_norm_le_mul_eps K eps0 (by positivity) hExp.eps0_pos fun {eps} hpos hle ↦ ?_
    rw [show U0.p j - gradFwd G.dx U0.u j =
        (U0.p j - (U eps).p j) + ((U eps).p j - gradFwd G.dx (U eps).u j) +
          gradFwd G.dx ((U eps).u - U0.u) j by rw [gradFwd_sub]; abel]
    have h1 : ‖U0.p j - (U eps).p j‖ ≤ C * eps := by
      rw [norm_sub_rev]; exact hExp.p_bound hpos hle j
    have h2 := hWP.p_sub_grad_u hpos hle j
    have h3 : ‖gradFwd G.dx ((U eps).u - U0.u) j‖ ≤ ((2 * Real.sqrt (d : ℝ) / G.dx) * C) * eps :=
      (norm_gradFwd_le G.dx_pos (by positivity) (fun k ↦ hExp.u_bound hpos hle k) j).trans_eq
        (by ring)
    have ht1 := norm_add_le ((U0.p j - (U eps).p j) + ((U eps).p j - gradFwd G.dx (U eps).u j))
      (gradFwd G.dx ((U eps).u - U0.u) j)
    have ht2 := norm_add_le (U0.p j - (U eps).p j) ((U eps).p j - gradFwd G.dx (U eps).u j)
    calc _ ≤ C * eps + C_wp * eps + ((2 * Real.sqrt (d : ℝ) / G.dx) * C) * eps := by linarith
      _ = K * eps := by simp only [K]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Exact leading-order preservation of the discrete gradient defect across one IMEX step:
$\mathbf{p}^{n+1,(0)} - \nabla_h^+ u^{n+1,(0)} = \mathbf{p}^{n,(0)} - \nabla_h^+ u^{n,(0)}$. -/
theorem leading_p_sub_grad_u_preserved {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : ℝ → GridState d N} {Un0 Ustar0 Unext0 : GridState d N} {C eps0 : ℝ}
    (heps0_le : eps0 ≤ 1) (hP_cont : Continuous P.pressure)
    (hStep : ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le)) (Un eps) (Ustar eps) (Unext eps))
    (hUn : AsymptoticExpansion Un Un0 C eps0)
    (hUstar : AsymptoticExpansion Ustar Ustar0 C eps0)
    (hUnext : AsymptoticExpansion Unext Unext0 C eps0) (j : Fin d → ZMod N) :
    Unext0.p j - gradFwd S.dx Unext0.u j = Un0.p j - gradFwd S.dx Un0.u j := by
  let _ := S.neZeroN
  obtain ⟨C2, hC2_nn, hred⟩ := limit_scheme_p_reduced heps0_le hStep hUn hUstar hUnext
  have hC := hUn.C_nonneg; have hdt := S.dt_pos; have hdx := S.dx_pos; have hg := S.gamma_pos
  have hcp : 0 < S.cp := zero_lt_one.trans S.cp_gt_one
  have hcu : 0 < S.cu := zero_lt_one.trans S.cu_gt_one
  let R := discreteLinftyNorm Ustar0.u + C * eps0
  obtain ⟨BP, hBP_nn, hBP⟩ := compact_abs_bound_on_Icc hP_cont R
    (add_nonneg (discreteLinftyNorm_nonneg _) (mul_nonneg hC hUstar.eps0_pos.le))
  let K_r3 := S.cp * (d : ℝ) * S.gamma * S.dt * ‖vecLaplacian S.dx Un0.p j‖
  let K_r1 := S.cu * S.dt * (2 * Real.sqrt (d : ℝ) / S.dx) * (4 * (d : ℝ) / S.dx ^ 2) * BP
  let K := S.dt * (C2 + K_r3 + K_r1)
  have hnorm0 :
      ‖(Unext0.p j - gradFwd S.dx Unext0.u j) - (Un0.p j - gradFwd S.dx Un0.u j)‖ = 0 := by
    refine eq_zero_of_norm_le_mul_eps K eps0 (by positivity) hUn.eps0_pos fun {eps} hpos hle ↦ ?_
    let r1e := (S.withEps eps hpos (hle.trans heps0_le)).r1
    let r3e := (S.withEps eps hpos (hle.trans heps0_le)).r3
    rw [show (Unext0.p j - gradFwd S.dx Unext0.u j) - (Un0.p j - gradFwd S.dx Un0.u j) =
          S.dt • ((1 / S.dt) • (Unext0.p j - Un0.p j) -
              gradFwd S.dx (fun k ↦ (Unext0.u k - Un0.u k) / S.dt) j -
              (r3e • vecLaplacian S.dx Un0.p j -
                r1e • gradFwd S.dx (laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k))) j)) +
            S.dt • (r3e • vecLaplacian S.dx Un0.p j -
              r1e • gradFwd S.dx (laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k))) j) by
      ext α; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        gradFwd_apply, diffFwd_apply]; field_simp [S.dt_pos.ne', S.dx_pos.ne']; ring]
    have h1 : ‖S.dt • ((1 / S.dt) • (Unext0.p j - Un0.p j) -
        gradFwd S.dx (fun k ↦ (Unext0.u k - Un0.u k) / S.dt) j -
        (r3e • vecLaplacian S.dx Un0.p j -
          r1e • gradFwd S.dx (laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k))) j))‖ ≤
        (S.dt * C2) * eps := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdt]
      exact (mul_le_mul_of_nonneg_left (hred hpos hle j) hdt.le).trans_eq (by ring)
    have hP_bdd : ∀ k, |P.pressure ((Ustar eps).u k)| ≤ BP := fun k ↦ hBP _ (by
      have ht := abs_add_le ((Ustar eps).u k - Ustar0.u k) (Ustar0.u k); rw [sub_add_cancel] at ht
      linarith [hUstar.u_bound hpos hle k, abs_le_discreteLinftyNorm Ustar0.u k,
        mul_le_mul_of_nonneg_left hle hC])
    have hgrad := norm_gradFwd_le S.dx_pos (by positivity)
      (fun k ↦ abs_laplacian_le S.dx_pos hP_bdd k) j
    have hr3_norm : ‖r3e • vecLaplacian S.dx Un0.p j‖ ≤ K_r3 * eps := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (SchemeParams.r3_pos _), SchemeParams.withEps_r3]
      exact le_of_eq (by simp only [K_r3]; ring)
    have hr1_norm : ‖r1e • gradFwd S.dx (laplacian S.dx (fun k ↦
        P.pressure ((Ustar eps).u k))) j‖ ≤ K_r1 * eps := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (SchemeParams.r1_pos _), SchemeParams.withEps_r1]
      exact (mul_le_mul_of_nonneg_left hgrad (by positivity)).trans_eq (by simp only [K_r1]; ring)
    have hsub_norm : ‖r3e • vecLaplacian S.dx Un0.p j -
        r1e • gradFwd S.dx (laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k))) j‖ ≤
        (K_r3 + K_r1) * eps :=
      (norm_sub_le _ _).trans (by linarith)
    have h2 : ‖S.dt • (r3e • vecLaplacian S.dx Un0.p j -
        r1e • gradFwd S.dx (laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k))) j)‖ ≤
        (S.dt * (K_r3 + K_r1)) * eps := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdt]
      exact (mul_le_mul_of_nonneg_left hsub_norm hdt.le).trans_eq (by ring)
    exact (norm_add_le _ _).trans
      ((add_le_add h1 h2).trans_eq (by simp only [K]; ring))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- One-step discrete gradient propagation (`\label{eq:q_updt_tog-lim_p_grdu}`, L1032–1037):
both the $\Delta t$-scaled residual identity from `\label{eq:p_updt_tog1}` and preservation of
any $\mathcal{O}(\Delta t \Delta x) + \mathcal{O}(\epsilon)$ bound. -/
theorem limit_p_sub_grad_u_one_step {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : ℝ → GridState d N} {Un0 Ustar0 Unext0 : GridState d N}
    {C eps0 C_dx C_eps : ℝ}
    (heps0_le : eps0 ≤ 1) (hP_cont : Continuous P.pressure)
    (hStep : ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le)) (Un eps) (Ustar eps) (Unext eps))
    (hUn : AsymptoticExpansion Un Un0 C eps0)
    (hUstar : AsymptoticExpansion Ustar Ustar0 C eps0)
    (hUnext : AsymptoticExpansion Unext Unext0 C eps0) :
    (∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ∀ j : Fin d → ZMod N,
        ‖(Unext0.p j - gradFwd S.dx Unext0.u j) - (Un0.p j - gradFwd S.dx Un0.u j) -
            S.dt • ((S.withEps eps hpos (hle.trans heps0_le)).r3 • vecLaplacian S.dx Un0.p j -
              (S.withEps eps hpos (hle.trans heps0_le)).r1 •
                gradFwd S.dx (laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k))) j)‖ ≤
          (S.dt * C2) * eps) ∧
    ((∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
        ‖Un0.p j - gradFwd S.dx Un0.u j‖ ≤ C_dx * (S.dt * S.dx) + C_eps * eps) →
      ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
        ‖Unext0.p j - gradFwd S.dx Unext0.u j‖ ≤ C_dx * (S.dt * S.dx) + C_eps * eps) := by
  refine ⟨?_, fun hprev eps hpos hle j ↦ ?_⟩
  · obtain ⟨C2, hC2_nn, hred⟩ := limit_scheme_p_reduced heps0_le hStep hUn hUstar hUnext
    refine ⟨C2, hC2_nn, fun {eps} hpos hle j ↦ ?_⟩
    rw [show (Unext0.p j - gradFwd S.dx Unext0.u j) - (Un0.p j - gradFwd S.dx Un0.u j) -
          S.dt • ((S.withEps eps hpos (hle.trans heps0_le)).r3 • vecLaplacian S.dx Un0.p j -
            (S.withEps eps hpos (hle.trans heps0_le)).r1 •
              gradFwd S.dx (laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k))) j) =
        S.dt • ((1 / S.dt) • (Unext0.p j - Un0.p j) -
          gradFwd S.dx (fun k ↦ (Unext0.u k - Un0.u k) / S.dt) j -
          ((S.withEps eps hpos (hle.trans heps0_le)).r3 • vecLaplacian S.dx Un0.p j -
            (S.withEps eps hpos (hle.trans heps0_le)).r1 •
              gradFwd S.dx (laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k))) j)) by
      ext α; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gradFwd_apply, diffFwd_apply]
      field_simp [S.dt_pos.ne', S.dx_pos.ne']; ring, norm_smul, Real.norm_eq_abs,
      abs_of_pos S.dt_pos]
    exact (mul_le_mul_of_nonneg_left (hred hpos hle j) S.dt_pos.le).trans_eq (by ring)
  · rw [leading_p_sub_grad_u_preserved heps0_le hP_cont hStep hUn hUstar hUnext j]
    exact hprev hpos hle j

/-- Multi-step discrete gradient propagation (`\label{eq:q_updt_tog-lim_p_grdu}`, L1032–1037):
starting from well-prepared discrete data `U 0`, every leading-order iterate satisfies
$\mathbf{p}^{n,(0)}_{\mathbf{j}} = (\nabla_h^+ u^{n,(0)})_{\mathbf{j}}$, and the full
$\epsilon$-solution satisfies $\mathbf{p}^{n+1,\epsilon}_{\mathbf{j}} -
(\nabla_h^+ u^{n+1,\epsilon})_{\mathbf{j}} = \mathcal{O}(\epsilon)$. -/
theorem limit_p_sub_grad_u_multistep {P : ModelParams} {S : SchemeParams d N}
    {U Ustar : ℕ → ℝ → GridState d N} {U0 Ustar0 : ℕ → GridState d N}
    {C_n : ℕ → ℝ} {C_wp eps0 : ℝ}
    (heps0_le : eps0 ≤ 1) (hP_cont : Continuous P.pressure)
    (hWP : WellPreparedDiscreteFamily P S.G (U 0) C_wp eps0)
    (hExp : ∀ n : ℕ, AsymptoticExpansion (U n) (U0 n) (C_n n) eps0)
    (hExpStar : ∀ n : ℕ, AsymptoticExpansion (Ustar n) (Ustar0 n) (C_n n) eps0)
    (hStep : ∀ n : ℕ, ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le))
        (U n eps) (Ustar n eps) (U (n + 1) eps)) :
    (∀ n : ℕ, ∀ j : Fin d → ZMod N, (U0 n).p j = gradFwd S.dx (U0 n).u j) ∧
    (∀ n : ℕ, ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      ‖(U (n + 1) eps).p j - gradFwd S.dx (U (n + 1) eps).u j‖ ≤
        ((1 + 2 * Real.sqrt (d : ℝ) / S.dx) * C_n (n + 1)) * eps) := by
  have hlead : ∀ n : ℕ, ∀ j : Fin d → ZMod N, (U0 n).p j = gradFwd S.dx (U0 n).u j := fun n ↦ by
    induction n with
    | zero => exact wellPrepared_leading_p_eq_grad_u (hExp 0) hWP
    | succ n ih =>
      intro j
      have hpres := leading_p_sub_grad_u_preserved heps0_le hP_cont (hStep n)
        ((hExp n).weaken (le_max_left _ _)) ((hExpStar n).weaken (le_max_left _ _))
        ((hExp (n + 1)).weaken (le_max_right _ _)) j
      rw [ih j, sub_self, sub_eq_zero] at hpres; exact hpres
  refine ⟨hlead, fun n {eps} hpos hle j ↦ ?_⟩
  rw [show (U (n + 1) eps).p j - gradFwd S.dx (U (n + 1) eps).u j =
      ((U (n + 1) eps).p j - (U0 (n + 1)).p j) -
        gradFwd S.dx ((U (n + 1) eps).u - (U0 (n + 1)).u) j by
    rw [gradFwd_sub, hlead (n + 1) j]; abel]
  have h1 := (hExp (n + 1)).p_bound hpos hle j
  have h2 : ‖gradFwd S.dx ((U (n + 1) eps).u - (U0 (n + 1)).u) j‖ ≤
      ((2 * Real.sqrt (d : ℝ) / S.dx) * C_n (n + 1)) * eps :=
    (norm_gradFwd_le S.dx_pos (mul_nonneg (hExp (n + 1)).C_nonneg hpos.le)
      (fun k ↦ (hExp (n + 1)).u_bound hpos hle k) j).trans_eq (by ring)
  exact (norm_sub_le _ _).trans (by linarith)

/-- **Theorem (AP property)** (`\label{sec:AP}`, L936–1040):
Under `AssumptionA`, well-prepared initial data `WellPreparedDiscreteFamily`, nonnegative discrete
heights `u^{n,\epsilon} ≥ 0`, asymptotic expansions `U^n = U^{n,(0)} + \mathcal{O}(\epsilon)` and
`U^* = U^{*,(0)} + \mathcal{O}(\epsilon)`, and $\mathcal{O}(1)$ higher discrete derivatives of
$\mathbf{q}^{*,n}$, the IMEX scheme reduces as $\epsilon \to 0$ to a consistent discretization of
$u_t + \nabla \cdot (\mathcal{M}(u) \nabla(\gamma \Delta u - \Pi(u))) = 0$. -/
theorem asymptotic_preserving_property {P : ModelParams} {S : SchemeParams d N}
    {L m0 delta C_wp eps0 M_high K_der : ℝ}
    (hA : AssumptionA P L m0 delta) (heps0_le : eps0 ≤ 1)
    {U Ustar : ℕ → ℝ → GridState d N} {U0 Ustar0 : ℕ → GridState d N} {C_n : ℕ → ℝ}
    (hWP : WellPreparedDiscreteFamily P S.G (U 0) C_wp eps0)
    (hExp : ∀ n : ℕ, AsymptoticExpansion (U n) (U0 n) (C_n n) eps0)
    (hExpStar : ∀ n : ℕ, AsymptoticExpansion (Ustar n) (Ustar0 n) (C_n n) eps0)
    (hu_nonneg : ∀ n : ℕ, ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      0 ≤ (U n eps).u j)
    (hM_hi : ∀ n : ℕ, ∀ j : Fin d → ZMod N, P.M ((U0 n).u j) ≤ M_high)
    (hStep : ∀ n : ℕ, ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le))
        (U n eps) (Ustar n eps) (U (n + 1) eps))
    (hLap_q : ∀ n : ℕ, ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      ‖vecLaplacian S.dx (Ustar n eps).q j‖ ≤ K_der)
    (hGradLapDiv_q : ∀ n : ℕ, ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      ‖gradFwd S.dx (laplacian S.dx (divBwd S.dx (Ustar n eps).q)) j‖ ≤ K_der) :
    let _ := S.neZeroN
    (∀ n : ℕ, ∀ j : Fin d → ZMod N,
      ((U0 (n + 1)).u j - (U0 n).u j) / S.dt + divBwd S.dx (Ustar0 n).q j = 0) ∧
    (∀ n : ℕ, ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0) (j : Fin d → ZMod N),
      |((U0 (n + 1)).u j - (U0 n).u j) / S.dt + divBwd S.dx (Ustar n eps).q j -
          (S.withEps eps hpos (hle.trans heps0_le)).r1 *
            laplacian S.dx (fun k ↦ P.pressure ((Ustar n eps).u k)) j| ≤
        (2 * max (C_n n) (C_n (n + 1)) / S.dt) * eps) ∧
    (∀ n : ℕ, ∀ j : Fin d → ZMod N,
      let hM0_pos : ∀ k, 0 < P.M ((U0 n).u k) := fun k ↦
        hA.M_pos (u_nonneg_of_exp (hExp n) (hu_nonneg n) k)
      (Ustar0 n).q j =
        (apFluxEquiv (fun k ↦ P.M ((U0 n).u k)) S.dx S.r S.s S.dx_pos hM0_pos
          S.r_pos.le S.s_pos.le).symm
          (fun k ↦ -P.M ((U0 n).u k) • gradFwd S.dx (fun m ↦ P.pressure ((U0 n).u m) -
            P.gamma * laplacian S.dx (U0 n).u m) k) j) ∧
    (∀ n : ℕ, ∃ C_eps : ℝ, 0 ≤ C_eps ∧
      ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
        ‖(Ustar n eps).q j -
            (-P.M ((U0 n).u j) • gradFwd S.dx (fun k ↦ P.pressure ((U0 n).u k) -
                P.gamma * laplacian S.dx (U0 n).u k) j)‖ ≤
          ((S.cq + S.cw) * M_high * K_der) * S.dx + C_eps * eps) ∧
    (∀ n : ℕ, ∀ j : Fin d → ZMod N, (U0 n).p j = gradFwd S.dx (U0 n).u j) ∧
    (∀ n : ℕ, ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      ‖(U (n + 1) eps).p j - gradFwd S.dx (U (n + 1) eps).u j‖ ≤
        ((1 + 2 * Real.sqrt (d : ℝ) / S.dx) * C_n (n + 1)) * eps) := by
  have hgam : S.gamma = P.gamma := (hStep 0 hWP.eps0_pos le_rfl).gamma_eq
  have hP_cont : Continuous P.pressure := hA.pressure_smooth.continuous
  obtain ⟨hlead_grad, heps_grad⟩ :=
    limit_p_sub_grad_u_multistep heps0_le hP_cont hWP hExp hExpStar hStep
  have hu0_nn : ∀ n k, 0 ≤ (U0 n).u k := fun n ↦ u_nonneg_of_exp (hExp n) (hu_nonneg n)
  have hdiv_p : ∀ n : ℕ, divBwd S.dx (U0 n).p = laplacian S.dx (U0 n).u := fun n ↦ by
    rw [show (U0 n).p = gradFwd S.dx (U0 n).u from funext (hlead_grad n)]; rfl
  have hM_low : 0 < 1 / m0 := one_div_pos.mpr hA.m0_pos
  refine ⟨fun n j ↦ ?_, fun n eps hpos hle j ↦ ?_, fun n j ↦ ?_, fun n ↦ ?_,
    hlead_grad, heps_grad⟩
  · exact limit_scheme_u_leading heps0_le hP_cont (hStep n)
      ((hExp n).weaken (le_max_left _ _)) ((hExpStar n).weaken (le_max_left _ _))
      ((hExp (n + 1)).weaken (le_max_right _ _)) j
  · exact limit_scheme_u heps0_le (hStep n) ((hExp n).weaken (le_max_left _ _))
      ((hExp (n + 1)).weaken (le_max_right _ _)) hpos hle j
  · have hinv := limit_flux_inverse_leading heps0_le hA.L_pos.le hA.L_pos.le hM_low
      hA.M_lipschitz hA.pressure_lipschitz (fun k ↦ (hA.M_pos_on _ (hu0_nn n k)).le)
      (fun {eps} hp hl k ↦ (hA.M_pos_on _ (hu_nonneg n hp hl k)).le) (hStep n)
      ((hExp n).weaken (le_max_left _ _)) ((hExpStar n).weaken (le_max_left _ _))
      ((hExp (n + 1)).weaken (le_max_right _ _)) j
    dsimp only at hinv ⊢; simpa only [hdiv_p n, hgam] using hinv
  · obtain ⟨C_eps, hC_eps_nn, hcons⟩ := limit_flux_consistency_O_dx_eps heps0_le
      hA.L_pos.le hA.L_pos.le hM_low hA.M_lipschitz hA.pressure_lipschitz
      (fun k ↦ (hA.M_pos_on _ (hu0_nn n k)).le) (hM_hi n)
      (fun {eps} hp hl k ↦ (hA.M_pos_on _ (hu_nonneg n hp hl k)).le) (hStep n)
      ((hExp n).weaken (le_max_left _ _)) ((hExpStar n).weaken (le_max_left _ _))
      ((hExp (n + 1)).weaken (le_max_right _ _)) (hLap_q n) (hGradLapDiv_q n)
    exact ⟨C_eps, hC_eps_nn, fun {eps} hp hl j ↦ by
      simpa only [hdiv_p n, laplacian_def, hgam] using hcons hp hl j⟩

end GradientPropagationAndAP

end Papers.arxiv_2609_05939
