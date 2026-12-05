module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, Stephen J. Wright,
   "Revisiting Superlinear Convergence of Proximal Newton-Like Methods to Degenerate Solutions",
   arXiv:2602.10470, https://arxiv.org/abs/2602.10470v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Setup, Forward-Backward Residual, Hölder Calculus, and Algorithmic Definitions

Core definitions and foundational lemmas for `arXiv:2602.10470` (*Revisiting Superlinear
Convergence of Proximal Newton-Like Methods to Degenerate Solutions*, Ching-pei Lee &
Stephen J. Wright):

- Vector-valued Taylor remainder bounds under `p`-Hölder and uniformly continuous Fréchet
  derivatives (`norm_sub_fderiv_apply_le_of_holder`, `norm_sub_fderiv_apply_le_of_modulus`),
  subadditivity `O`-preservation, operator-norm bounds from local Lipschitzness, and topological
  level-set ball containment around the solution set (`ball_subset_resLevel_of_lipschitzOn`).
- Forward-backward residual `fbStep`, residual norm `fbResNorm`, solution set `solSet`,
  `ε`-projections in general Hilbert space, `eq:Lipmono`, Hölderian error bound
  `HasHolderErrorBound`, `p`-Hölder Jacobian predicate `HasHolderDerivOn`, inexact Newton step
  `inexactStep` / `inexactResNorm`, exact subproblem solvability (`exactNextIterate`), and
  `lem:rtbound` (`fbResNorm_le_norm_sub_of_stop`).
- Regularized convex optimization bridges (`proximalOp_eq_proximalMap`,
  `fbStep_subdifferential_eq_proximalOp`, `inexactStep_subdifferential_eq_proximalOp`,
  `gradMapping_subdifferential_eq`), quadratic subproblem `subprobQuad`, and exact algorithm
  predicates/backtracking rules for Algorithms 1, 2, 3, and Sections 2 and Appendix A.

## Source correspondence

- `degeneratePN_new.tex` (`arXiv:2602.10470`, `CC BY 4.0`):
  Section 1 (`eq:fmono`–`eq:stopmono`), Section 2 notation (`eq:def.dr`), Section 3 setup
  (`eq:subprob`–`eq:xbar`, `alg:gdnm`, `alg:newton2`), Section 4 (`alg:newton1`), Appendix A
  (`eq:modulus`, `eq:subadd`, `eq:unicont`), Appendix B (`lem:rtbound`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_10470

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal Asymptotics

section CalculusPreliminaries

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Vector-valued Taylor remainder bound under a `p`-Hölder Fréchet derivative on a convex set
`U` (`eq:smoothpmono`): `‖A x - A y - DA y (x - y)‖ ≤ (ζ / (1 + p)) * ‖x - y‖ ^ (1 + p)`. -/
theorem norm_sub_fderiv_apply_le_of_holder {U : Set E} (hU : Convex ℝ U)
    {A : E → F} {DA : E → E →L[ℝ] F} {p ζ : ℝ} (hp : 0 < p)
    (hA : ∀ z ∈ U, HasFDerivAt A (DA z) z)
    (hDA : ∀ z₁ ∈ U, ∀ z₂ ∈ U, ‖DA z₁ - DA z₂‖ ≤ ζ * ‖z₁ - z₂‖ ^ p)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖A x - A y - DA y (x - y)‖ ≤ (ζ / (1 + p)) * ‖x - y‖ ^ (1 + p) := by
  let v : E := x - y
  let g : ℝ → F := fun t ↦ A (y + t • v) - A y - t • DA y v
  obtain ⟨ℓ, hℓ_norm, hℓ_eq⟩ := exists_dual_vector'' (𝕜 := ℝ) (A x - A y - DA y (x - y))
  have h1p : 0 < 1 + p := by linarith
  let C : ℝ := ζ / (1 + p) * ‖v‖ ^ (1 + p)
  let φ : ℝ → ℝ := fun t ↦ ℓ (g t) - C * t ^ (1 + p)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • v ∈ U := fun t ht ↦ by
    have hcomb : y + t • v = (1 - t) • y + t • x := by
      dsimp only [v]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact hU hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hφ_cont : ContinuousOn φ (Icc 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ℓ.continuous.comp_continuousOn ?_
      have hA_cont : ContinuousOn (fun t : ℝ ↦ A (y + t • v)) (Icc (0 : ℝ) 1) := fun t ht ↦
        ContinuousAt.comp_continuousWithinAt (f := fun s : ℝ ↦ y + s • v)
          (hA _ (hseg t ht)).continuousAt
          (continuous_const.add (continuous_id.smul continuous_const)).continuousWithinAt
      exact (hA_cont.sub continuousOn_const).sub (continuous_id.smul continuous_const).continuousOn
    · exact continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr h1p.le).continuousOn
  have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (ℓ ((DA (y + t • v) - DA y) v) - ζ * ‖v‖ ^ (1 + p) * t ^ p)
        (Ioo 0 1) t := fun t ht ↦ by
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    have hA_comp : HasDerivAt (fun s : ℝ ↦ A (y + s • v)) (DA (y + t • v) v) t :=
      (hA _ (hseg t ht_icc)).comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ ↦ A y + s • DA y v) (DA y v) t := by
      simpa using ((hasDerivAt_id t).smul_const (DA y v)).const_add (A y)
    have hg_deriv : HasDerivAt g ((DA (y + t • v) - DA y) v) t := by
      have hg_eq : g = fun s : ℝ ↦ A (y + s • v) - (A y + s • DA y v) := by
        ext s; dsimp only [g]; rw [sub_sub]
      rw [hg_eq]; exact hA_comp.sub hlin
    have hℓ_comp : HasDerivAt (fun s : ℝ ↦ ℓ (g s)) (ℓ ((DA (y + t • v) - DA y) v)) t :=
      ℓ.hasFDerivAt.comp_hasDerivAt t hg_deriv
    have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (1 + p)) ((1 + p) * t ^ ((1 + p) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
    rw [show (1 + p) - 1 = p by ring] at hrpow
    have hpow_mul : HasDerivAt (fun s : ℝ ↦ C * s ^ (1 + p)) (ζ * ‖v‖ ^ (1 + p) * t ^ p) t := by
      have hmul := hrpow.const_mul C
      convert hmul using 1
      dsimp only [C]
      have h1p_ne : (1 + p) ≠ 0 := h1p.ne'
      field_simp
    exact (hℓ_comp.sub hpow_mul).hasDerivWithinAt
  have hanti : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ ℓ ((DA (y + t • v) - DA y) v) - ζ * ‖v‖ ^ (1 + p) * t ^ p)
      (convex_Icc 0 1) hφ_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht ⊢
      exact hφ_deriv t ht
    · intro t ht
      rw [interior_Icc] at ht
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hnorm_op : ‖DA (y + t • v) - DA y‖ ≤ ζ * t ^ p * ‖v‖ ^ p := by
        calc ‖DA (y + t • v) - DA y‖
            ≤ ζ * ‖(y + t • v) - y‖ ^ p := hDA _ (hseg t ht_icc) _ hy
          _ = ζ * ‖t • v‖ ^ p := by rw [add_sub_cancel_left]
          _ = ζ * (t * ‖v‖) ^ p := by rw [norm_smul, Real.norm_of_nonneg ht.1.le]
          _ = ζ * (t ^ p * ‖v‖ ^ p) := by rw [Real.mul_rpow ht.1.le (norm_nonneg v)]
          _ = ζ * t ^ p * ‖v‖ ^ p := by ring
      have hnorm_v : ‖(DA (y + t • v) - DA y) v‖ ≤ ζ * ‖v‖ ^ (1 + p) * t ^ p := by
        have hv1p : ‖v‖ ^ p * ‖v‖ = ‖v‖ ^ (1 + p) := by
          rcases (norm_nonneg v).eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow hp.ne', zero_mul, Real.zero_rpow h1p.ne']
          · rw [Real.rpow_add hpos 1 p, Real.rpow_one]; ring
        calc ‖(DA (y + t • v) - DA y) v‖
            ≤ ‖DA (y + t • v) - DA y‖ * ‖v‖ := (DA (y + t • v) - DA y).le_opNorm v
          _ ≤ (ζ * t ^ p * ‖v‖ ^ p) * ‖v‖ := mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg v)
          _ = ζ * (‖v‖ ^ p * ‖v‖) * t ^ p := by ring
          _ = ζ * ‖v‖ ^ (1 + p) * t ^ p := by rw [hv1p]
      have hℓ_le : ℓ ((DA (y + t • v) - DA y) v) ≤ ζ * ‖v‖ ^ (1 + p) * t ^ p := by
        calc ℓ ((DA (y + t • v) - DA y) v)
            ≤ ‖ℓ ((DA (y + t • v) - DA y) v)‖ := Real.le_norm_self _
          _ ≤ ‖ℓ‖ * ‖(DA (y + t • v) - DA y) v‖ := ℓ.le_opNorm _
          _ ≤ 1 * ‖(DA (y + t • v) - DA y) v‖ :=
              mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg _)
          _ ≤ ζ * ‖v‖ ^ (1 + p) * t ^ p := by linarith
      linarith
  have hle0 : φ 1 ≤ φ 0 := hanti (by simp) (by simp) zero_le_one
  have hφ0 : φ 0 = 0 := by
    simp only [φ, g, zero_smul, add_zero, sub_self, map_zero, Real.zero_rpow h1p.ne', mul_zero]
  have hg1 : g 1 = A x - A y - DA y (x - y) := by
    simp only [g, one_smul, v, add_sub_cancel]
  have hφ1 : φ 1 = ‖A x - A y - DA y (x - y)‖ - C := by
    dsimp only [φ]
    rw [hg1, hℓ_eq, RCLike.ofReal_real_eq_id, id_eq, Real.one_rpow, mul_one]
  linarith

/-- Vector-valued Taylor remainder bound under a monotone modulus of continuity `ω` on a convex
set `U` (`eq:unicont`): `‖A x - A y - DA y (x - y)‖ ≤ ω ‖x - y‖ * ‖x - y‖`. -/
theorem norm_sub_fderiv_apply_le_of_modulus {U : Set E} (hU : Convex ℝ U)
    {A : E → F} {DA : E → E →L[ℝ] F} {ω : ℝ → ℝ}
    (hω_mono : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ω s ≤ ω t)
    (hA : ∀ z ∈ U, HasFDerivAt A (DA z) z)
    (hDA : ∀ z₁ ∈ U, ∀ z₂ ∈ U, ‖DA z₁ - DA z₂‖ ≤ ω ‖z₁ - z₂‖)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖A x - A y - DA y (x - y)‖ ≤ ω ‖x - y‖ * ‖x - y‖ := by
  let v : E := x - y
  let g : ℝ → F := fun t ↦ A (y + t • v) - A y - t • DA y v
  obtain ⟨ℓ, hℓ_norm, hℓ_eq⟩ := exists_dual_vector'' (𝕜 := ℝ) (A x - A y - DA y (x - y))
  let C : ℝ := ω ‖v‖ * ‖v‖
  let φ : ℝ → ℝ := fun t ↦ ℓ (g t) - C * t
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • v ∈ U := fun t ht ↦ by
    have hcomb : y + t • v = (1 - t) • y + t • x := by
      dsimp only [v]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact hU hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hφ_cont : ContinuousOn φ (Icc 0 1) := by
    refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
    refine ℓ.continuous.comp_continuousOn ?_
    have hA_cont : ContinuousOn (fun t : ℝ ↦ A (y + t • v)) (Icc (0 : ℝ) 1) := fun t ht ↦
      ContinuousAt.comp_continuousWithinAt (f := fun s : ℝ ↦ y + s • v)
        (hA _ (hseg t ht)).continuousAt
        (continuous_const.add (continuous_id.smul continuous_const)).continuousWithinAt
    exact (hA_cont.sub continuousOn_const).sub (continuous_id.smul continuous_const).continuousOn
  have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (ℓ ((DA (y + t • v) - DA y) v) - C) (Ioo 0 1) t := fun t ht ↦ by
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    have hA_comp : HasDerivAt (fun s : ℝ ↦ A (y + s • v)) (DA (y + t • v) v) t :=
      (hA _ (hseg t ht_icc)).comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ ↦ A y + s • DA y v) (DA y v) t := by
      simpa using ((hasDerivAt_id t).smul_const (DA y v)).const_add (A y)
    have hg_deriv : HasDerivAt g ((DA (y + t • v) - DA y) v) t := by
      have hg_eq : g = fun s : ℝ ↦ A (y + s • v) - (A y + s • DA y v) := by
        ext s; dsimp only [g]; rw [sub_sub]
      rw [hg_eq]; exact hA_comp.sub hlin
    have hℓ_comp : HasDerivAt (fun s : ℝ ↦ ℓ (g s)) (ℓ ((DA (y + t • v) - DA y) v)) t :=
      ℓ.hasFDerivAt.comp_hasDerivAt t hg_deriv
    have hlinC : HasDerivAt (fun s : ℝ ↦ C * s) C t := by
      simpa using (hasDerivAt_id t).const_mul C
    exact (hℓ_comp.sub hlinC).hasDerivWithinAt
  have hanti : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ ℓ ((DA (y + t • v) - DA y) v) - C)
      (convex_Icc 0 1) hφ_cont ?_ ?_
    · intro t ht; rw [interior_Icc] at ht ⊢; exact hφ_deriv t ht
    · intro t ht
      rw [interior_Icc] at ht
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hnorm_op : ‖DA (y + t • v) - DA y‖ ≤ ω ‖v‖ := by
        calc ‖DA (y + t • v) - DA y‖
            ≤ ω ‖(y + t • v) - y‖ := hDA _ (hseg t ht_icc) _ hy
          _ = ω (t * ‖v‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
          _ ≤ ω ‖v‖ := hω_mono (mul_nonneg ht.1.le (norm_nonneg v))
              (mul_le_of_le_one_left (norm_nonneg v) ht.2.le)
      have hℓ_le : ℓ ((DA (y + t • v) - DA y) v) ≤ C := by
        calc ℓ ((DA (y + t • v) - DA y) v)
            ≤ ‖ℓ ((DA (y + t • v) - DA y) v)‖ := Real.le_norm_self _
          _ ≤ ‖ℓ‖ * ‖(DA (y + t • v) - DA y) v‖ := ℓ.le_opNorm _
          _ ≤ 1 * (‖DA (y + t • v) - DA y‖ * ‖v‖) :=
              mul_le_mul hℓ_norm ((DA (y + t • v) - DA y).le_opNorm v) (norm_nonneg _) zero_le_one
          _ ≤ ω ‖v‖ * ‖v‖ := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg _)
      linarith
  have hle0 : φ 1 ≤ φ 0 := hanti (by simp) (by simp) zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ, g]
  have hg1 : g 1 = A x - A y - DA y (x - y) := by
    simp only [g, one_smul, v, add_sub_cancel]
  have hφ1 : φ 1 = ‖A x - A y - DA y (x - y)‖ - C := by
    dsimp only [φ]
    rw [hg1, hℓ_eq, RCLike.ofReal_real_eq_id, id_eq, mul_one]
  linarith

/-- Subadditivity implies `ω((n + 1) · s) ≤ (n + 1) · ω(s)` for `s ≥ 0` and `n : ℕ`. -/
theorem modulus_succ_mul_le {ω : ℝ → ℝ}
    (hω_sub : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ω (s + t) ≤ ω s + ω t)
    {s : ℝ} (hs : 0 ≤ s) : ∀ n : ℕ, ω (((n + 1 : ℕ) : ℝ) * s) ≤ ((n + 1 : ℕ) : ℝ) * ω s
  | 0 => by simp
  | n + 1 => by
    have hns : 0 ≤ ((n + 1 : ℕ) : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs
    have hadd : ((n + 2 : ℕ) : ℝ) * s = ((n + 1 : ℕ) : ℝ) * s + s := by push_cast; ring
    have hadd' : ((n + 2 : ℕ) : ℝ) * ω s = ((n + 1 : ℕ) : ℝ) * ω s + ω s := by push_cast; ring
    have ih := modulus_succ_mul_le hω_sub hs n
    have hsub := hω_sub hns hs
    rw [hadd, hadd']
    linarith

/-- Modulus subadditivity with `ω 0 ≤ 0` implies `ω(n · s) ≤ n · ω(s)` for `s ≥ 0` and `n : ℕ`
(used in `eq:subadd`). -/
theorem modulus_nat_mul_le {ω : ℝ → ℝ}
    (hω_sub : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ω (s + t) ≤ ω s + ω t)
    (hω₀ : ω 0 ≤ 0) {s : ℝ} (hs : 0 ≤ s) : ∀ n : ℕ, ω ((n : ℝ) * s) ≤ (n : ℝ) * ω s
  | 0 => by simpa using hω₀
  | n + 1 => modulus_succ_mul_le hω_sub hs n

/-- Subadditivity and monotonicity preserve Big-O bounds (`eq:subadd`): if `f = O(g)` for
nonnegative sequences `f, g` and `ω` is monotone and subadditive on `[0, ∞)`, then
`ω ∘ f = O(ω ∘ g)`. -/
theorem isBigO_comp_of_monotone_subadditive {f g : ℕ → ℝ} {ωfn : ℝ → ℝ}
    (hω_mono : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ωfn s ≤ ωfn t)
    (hω_sub : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ωfn (s + t) ≤ ωfn s + ωfn t)
    (hω_nn : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 ≤ ωfn s)
    (hf_nn : ∀ t, 0 ≤ f t) (hg_nn : ∀ t, 0 ≤ g t)
    (hfg : f =O[atTop] g) : (fun t ↦ ωfn (f t)) =O[atTop] (fun t ↦ ωfn (g t)) := by
  rw [Asymptotics.isBigO_iff] at hfg ⊢
  obtain ⟨β, hβ_ev⟩ := hfg
  let N : ℕ := Nat.ceil (max β 1)
  have hN_pos : 1 ≤ N := Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one (le_max_right β 1))
  refine ⟨(N : ℝ), hβ_ev.mono fun t ht ↦ ?_⟩
  rw [Real.norm_of_nonneg (hf_nn t), Real.norm_of_nonneg (hg_nn t)] at ht
  rw [Real.norm_of_nonneg (hω_nn (hf_nn t)), Real.norm_of_nonneg (hω_nn (hg_nn t))]
  have hleN : β ≤ (N : ℝ) := (le_max_left β 1).trans (Nat.le_ceil _)
  have hsucc : N = (N - 1) + 1 := (Nat.sub_add_cancel hN_pos).symm
  calc ωfn (f t)
      ≤ ωfn ((N : ℝ) * g t) :=
        hω_mono (hf_nn t) (ht.trans (mul_le_mul_of_nonneg_right hleN (hg_nn t)))
    _ ≤ (N : ℝ) * ωfn (g t) := by
        conv_lhs => rw [hsucc]
        conv_rhs => rw [hsucc]
        exact modulus_succ_mul_le hω_sub (hg_nn t) (N - 1)

/-- If `A` has Fréchet derivative `DA x` at `x` and is locally `L`-Lipschitz near `x` (`0 ≤ L`),
then `‖DA x‖ ≤ L` (`eq:uppermono`). -/
theorem norm_fderiv_le_of_lipschitz_nhds {A : E → F} {DA : E → E →L[ℝ] F} {L : ℝ} {x : E}
    (hL : 0 ≤ L) (hA : HasFDerivAt A (DA x) x)
    (hlip : ∀ᶠ y in 𝓝 x, ‖A y - A x‖ ≤ L * ‖y - x‖) : ‖DA x‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound (DA x) hL fun v ↦ ?_
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ A (x + t • v)) (DA x v) 0 := by
    have h0 : x + (0 : ℝ) • v = x := by simp
    exact (by rwa [h0] : HasFDerivAt A (DA x) (x + (0 : ℝ) • v)).comp_hasDerivAt 0 hpath
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (A (x + t • v) - A x)) (𝓝[>] (0 : ℝ))
      (𝓝 (DA x v)) := by
    simpa using hcomp.tendsto_slope_zero_right
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (A (x + t • v) - A x)‖) (𝓝[>] (0 : ℝ))
      (𝓝 ‖DA x v‖) := hslope.norm
  have hcont_line : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖A (x + t • v) - A x‖ ≤ L * ‖(x + t • v) - x‖ := by
    have htend : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have h0 : x + (0 : ℝ) • v = x := by simp
      simpa [h0] using (hcont_line.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact htend.eventually hlip
  have hev_bd : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖t⁻¹ • (A (x + t • v) - A x)‖ ≤ L * ‖v‖ := by
    filter_upwards [hev_t, self_mem_nhdsWithin] with t ht htpos
    have hlip_t : ‖A (x + t • v) - A x‖ ≤ L * (t * ‖v‖) := by
      simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt htpos)] using ht
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
    calc t⁻¹ * ‖A (x + t • v) - A x‖
        ≤ t⁻¹ * (L * (t * ‖v‖)) := mul_le_mul_of_nonneg_left hlip_t (inv_nonneg.mpr htpos.le)
      _ = L * ‖v‖ := by field_simp [htpos.ne']
  exact le_of_tendsto hnorm_lim hev_bd

end CalculusPreliminaries

section GeneralizedEquationDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Forward-backward step residual `R(x) = x - (I + B)⁻¹(x - A(x))` (`eq:rmono`). -/
noncomputable def fbStep (A : H → H) (B : H → Set H) (x : H) : H :=
  x - MonotoneOperator.resolvent B 1 (x - A x)

/-- Definitional unfolding of `fbStep`. -/
theorem fbStep_def (A : H → H) (B : H → Set H) (x : H) :
    fbStep A B x = x - MonotoneOperator.resolvent B 1 (x - A x) := by rfl

/-- Norm of the forward-backward residual `r(x) = ‖R(x)‖` (`eq:rdefmono`). -/
noncomputable def fbResNorm (A : H → H) (B : H → Set H) (x : H) : ℝ :=
  ‖fbStep A B x‖

/-- Definitional unfolding of `fbResNorm`. -/
theorem fbResNorm_def (A : H → H) (B : H → Set H) (x : H) :
    fbResNorm A B x = ‖fbStep A B x‖ := by rfl

@[simp]
theorem fbResNorm_nonneg (A : H → H) (B : H → Set H) (x : H) : 0 ≤ fbResNorm A B x :=
  norm_nonneg _

@[simp, grind =]
theorem fbResNorm_eq_zero_iff {A : H → H} {B : H → Set H} {x : H} :
    fbResNorm A B x = 0 ↔ fbStep A B x = 0 :=
  norm_eq_zero

/-- Solution set `S = {x | R(x) = 0}` of the generalized equation `0 ∈ (A + B)(x)`. -/
def solSet (A : H → H) (B : H → Set H) : Set H :=
  {x : H | fbStep A B x = 0}

/-- Definitional unfolding of `solSet`. -/
theorem solSet_def (A : H → H) (B : H → Set H) :
    solSet A B = {x : H | fbStep A B x = 0} := by rfl

@[simp, grind =]
theorem mem_solSet_iff {A : H → H} {B : H → Set H} {x : H} :
    x ∈ solSet A B ↔ fbStep A B x = 0 := Iff.rfl

/-- Characterization of `x ∈ solSet A B` via `-A x ∈ B x` (`0 ∈ (A + B)(x)`). -/
theorem mem_solSet_iff_neg_mem [CompleteSpace H] {A : H → H} {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) {x : H} :
    x ∈ solSet A B ↔ -A x ∈ B x := by
  rw [mem_solSet_iff, fbStep_def, sub_eq_zero, hB.eq_resolvent_iff_mem zero_lt_one]
  simp [sub_eq_neg_add]

/-- Characterization of `x ∈ solSet A B` via `0 ∈ (ofFun A + B)(x)` (`eq:fmono`). -/
theorem mem_solSet_iff_zero_mem_opAdd [CompleteSpace H] {A : H → H} {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) {x : H} :
    x ∈ solSet A B ↔ (0 : H) ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFun A) B x := by
  rw [mem_solSet_iff_neg_mem hB, MonotoneOperator.mem_opAdd_iff]
  simp only [MonotoneOperator.mem_ofFun_iff]
  exact ⟨fun hx ↦ ⟨A x, rfl, -A x, hx, add_neg_cancel _⟩,
    fun ⟨_, rfl, v, hv, hv0⟩ ↦ (eq_neg_of_add_eq_zero_right hv0) ▸ hv⟩

/-- When `B` is maximal monotone, `MonotoneOperator.resolvent B 1` is `1`-Lipschitz. -/
theorem lipschitzWith_one_resolvent [CompleteSpace H] {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) :
    LipschitzWith 1 (MonotoneOperator.resolvent B 1) :=
  (hB.isFirmlyNonexpansive_resolvent zero_lt_one).lipschitzWith_one

/-- Continuity of `fbStep A B` whenever `A` is continuous and `B` is maximal monotone. -/
theorem continuous_fbStep [CompleteSpace H] {A : H → H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B) :
    Continuous (fbStep A B) :=
  continuous_id.sub ((lipschitzWith_one_resolvent hB).continuous.comp (continuous_id.sub hA))

/-- Continuity of `fbResNorm A B` whenever `A` is continuous and `B` is maximal monotone. -/
theorem continuous_fbResNorm [CompleteSpace H] {A : H → H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B) :
    Continuous (fbResNorm A B) :=
  (continuous_fbStep hA hB).norm

/-- Closedness of `solSet A B` whenever `A` is continuous and `B` is maximal monotone. -/
theorem isClosed_solSet [CompleteSpace H] {A : H → H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B) :
    IsClosed (solSet A B) :=
  isClosed_singleton.preimage (continuous_fbStep hA hB)

/-- Every point at distance `0` from `solSet A B` belongs to `solSet A B` (assuming `A` continuous,
`B` maximal monotone, and `solSet A B` nonempty). -/
theorem mem_solSet_of_infDist_eq_zero [CompleteSpace H] {A : H → H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (hS : (solSet A B).Nonempty) {x : H} (hx : Metric.infDist x (solSet A B) = 0) :
    x ∈ solSet A B :=
  ((isClosed_solSet hA hB).mem_iff_infDist_zero hS).mpr hx

/-- Pointwise Lipschitz bound on `fbResNorm` relative to any `xBar ∈ solSet A B` (`eq:Lipmono`
core). -/
theorem fbResNorm_le_mul_norm_sub [CompleteSpace H] {A : H → H} {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) {L : ℝ} {x xBar : H}
    (hxBar : xBar ∈ solSet A B) (hlip : ‖A x - A xBar‖ ≤ L * ‖x - xBar‖) :
    fbResNorm A B x ≤ (L + 2) * ‖x - xBar‖ := by
  have hres_xBar : MonotoneOperator.resolvent B 1 (xBar - A xBar) = xBar := by
    have h0 := mem_solSet_iff.mp hxBar
    rw [fbStep_def, sub_eq_zero] at h0
    exact h0.symm
  have h1 : ‖MonotoneOperator.resolvent B 1 (x - A x) -
      MonotoneOperator.resolvent B 1 (xBar - A xBar)‖ ≤
      ‖(x - A x) - (xBar - A xBar)‖ := by
    simpa [dist_eq_norm] using
      (lipschitzWith_one_resolvent hB).dist_le_mul (x - A x) (xBar - A xBar)
  have hdiff : (x - A x) - (xBar - A xBar) = (x - xBar) - (A x - A xBar) := by abel
  have hstep : fbStep A B x = (x - xBar) - (MonotoneOperator.resolvent B 1 (x - A x) -
      MonotoneOperator.resolvent B 1 (xBar - A xBar)) := by
    rw [fbStep_def, hres_xBar]; abel
  rw [fbResNorm_def, hstep]
  have htri1 : ‖(x - xBar) - (MonotoneOperator.resolvent B 1 (x - A x) -
      MonotoneOperator.resolvent B 1 (xBar - A xBar))‖ ≤
      ‖x - xBar‖ + ‖MonotoneOperator.resolvent B 1 (x - A x) -
        MonotoneOperator.resolvent B 1 (xBar - A xBar)‖ := norm_sub_le _ _
  have htri2 : ‖(x - xBar) - (A x - A xBar)‖ ≤ ‖x - xBar‖ + ‖A x - A xBar‖ := norm_sub_le _ _
  rw [hdiff] at h1
  linarith

/-- Exact distance bound `r(x) ≤ (L + 2) * dist(x, S)` (`eq:Lipmono`) in any Hilbert space
when `A` is `L`-Lipschitz on `{x} ∪ solSet A B` (without requiring exact projection attainment).
-/
theorem fbResNorm_le_mul_infDist [CompleteSpace H] {A : H → H} {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) (hS : (solSet A B).Nonempty)
    {L : ℝ} (hL : 0 ≤ L) {x : H}
    (hlip : ∀ xBar ∈ solSet A B, ‖A x - A xBar‖ ≤ L * ‖x - xBar‖) :
    fbResNorm A B x ≤ (L + 2) * Metric.infDist x (solSet A B) := by
  have hL2 : 0 < L + 2 := by linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨xBar, hxBar_mem, hxBar_dist⟩ :=
    (Metric.infDist_lt_iff hS).1 (lt_add_of_pos_right _ (div_pos hδ hL2))
  rw [dist_eq_norm] at hxBar_dist
  have hle := fbResNorm_le_mul_norm_sub hB hxBar_mem (hlip xBar hxBar_mem)
  calc fbResNorm A B x
      ≤ (L + 2) * ‖x - xBar‖ := hle
    _ ≤ (L + 2) * (Metric.infDist x (solSet A B) + δ / (L + 2)) :=
        mul_le_mul_of_nonneg_left hxBar_dist.le hL2.le
    _ = (L + 2) * Metric.infDist x (solSet A B) + δ := by
        rw [mul_add, mul_div_cancel₀ _ hL2.ne']

/-- Existence of a `2`-approximate projection onto `solSet A B` in any complete real inner product
space (circumventing potential non-attainment of exact nearest points for nonconvex `solSet`). -/
theorem exists_mem_solSet_norm_sub_le_two_mul [CompleteSpace H] {A : H → H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (hS : (solSet A B).Nonempty) (x : H) :
    ∃ xBar ∈ solSet A B, ‖x - xBar‖ ≤ 2 * Metric.infDist x (solSet A B) := by
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := solSet A B)) with hd0 | hdpos
  · exact ⟨x, mem_solSet_of_infDist_eq_zero hA hB hS hd0.symm, by simp [← hd0]⟩
  · have hlt : Metric.infDist x (solSet A B) < 2 * Metric.infDist x (solSet A B) := by linarith
    obtain ⟨xBar, hxBar_mem, hxBar_dist⟩ := (Metric.infDist_lt_iff hS).1 hlt
    rw [dist_eq_norm] at hxBar_dist
    exact ⟨xBar, hxBar_mem, hxBar_dist.le⟩

/-- Topological trapping lemma: if `A` is continuous on `H`, `B` is maximal monotone, and `A` is
`L`-Lipschitz on `V := {z | r(z) ≤ ε}` (`ε > 0`, `0 ≤ L`), then for every `xBar ∈ solSet A B`,
the entire open ball `Metric.ball xBar (ε / (L + 2))` is contained in `V`. -/
theorem ball_subset_resLevel_of_lipschitzOn [CompleteSpace H] {A : H → H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B)
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ {z : H | fbResNorm A B z ≤ ε},
      ∀ y ∈ {z : H | fbResNorm A B z ≤ ε}, ‖A x - A y‖ ≤ L * ‖x - y‖)
    {xBar : H} (hxBar : xBar ∈ solSet A B) :
    Metric.ball xBar (ε / (L + 2)) ⊆ {z : H | fbResNorm A B z ≤ ε} := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  by_contra hx_not
  change ¬ (fbResNorm A B x ≤ ε) at hx_not
  push Not at hx_not
  let z : ℝ → H := fun s ↦ xBar + s • (x - xBar)
  let T : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | ∀ u ∈ Icc 0 s, fbResNorm A B (z u) ≤ ε}
  have hcont_z : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have hcont_rz : Continuous (fun s ↦ fbResNorm A B (z s)) :=
    (continuous_fbResNorm hA hB).comp hcont_z
  have h0T : (0 : ℝ) ∈ T := by
    refine ⟨left_mem_Icc.mpr zero_le_one, fun u hu ↦ ?_⟩
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    subst hu0
    simpa [z, fbResNorm_def, mem_solSet_iff.mp hxBar] using hε.le
  have hT_closed : IsClosed T := by
    refine isSeqClosed_iff_isClosed.mp (fun {s} {sLim} hs_mem hs_lim ↦ ?_)
    refine ⟨isClosed_Icc.isSeqClosed (fun n ↦ (hs_mem n).1) hs_lim, fun u hu ↦ ?_⟩
    rcases lt_or_eq_of_le hu.2 with hus | rfl
    · have hev : ∀ᶠ n in atTop, u < s n := hs_lim.eventually (Ioi_mem_nhds hus)
      obtain ⟨n, hn⟩ := hev.exists
      exact (hs_mem n).2 u ⟨hu.1, hn.le⟩
    · have hcont_pt : Tendsto (fun n ↦ fbResNorm A B (z (s n))) atTop
          (𝓝 (fbResNorm A B (z u))) :=
        (hcont_rz.continuousAt (x := u)).tendsto.comp hs_lim
      exact le_of_tendsto hcont_pt (Eventually.of_forall fun n ↦
        (hs_mem n).2 (s n) ⟨(hs_mem n).1.1, le_rfl⟩)
  have hT_bdd : BddAbove T := ⟨1, fun _ hs ↦ hs.1.2⟩
  let sStar : ℝ := sSup T
  have hsStar_mem : sStar ∈ T := hT_closed.csSup_mem ⟨0, h0T⟩ hT_bdd
  have hsStar_lt1 : sStar < 1 := by
    refine lt_of_le_of_ne hsStar_mem.1.2 fun h1 ↦ ?_
    have hz1 : fbResNorm A B (z 1) ≤ ε := hsStar_mem.2 1 ⟨zero_le_one, h1 ▸ le_rfl⟩
    simp only [z, one_smul, add_sub_cancel] at hz1
    linarith
  have hsStar_ge : ε ≤ fbResNorm A B (z sStar) := by
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont_rz.continuousAt (x := sStar))
      (ε - fbResNorm A B (z sStar)) (sub_pos.mpr hlt)
    let s1 : ℝ := min 1 (sStar + δ / 2)
    have hs1_gt : sStar < s1 := lt_min hsStar_lt1 (by linarith)
    have hs1_mem : s1 ∈ T := by
      refine ⟨⟨hsStar_mem.1.1.trans hs1_gt.le, min_le_left _ _⟩, fun u hu ↦ ?_⟩
      rcases le_or_gt u sStar with hus | hus
      · exact hsStar_mem.2 u ⟨hu.1, hus⟩
      · have hdist : dist u sStar < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hus)]
          have hs1_le : s1 ≤ sStar + δ / 2 := min_le_right _ _
          have hu_le : u ≤ s1 := hu.2
          linarith
        have hrz := hball hdist
        rw [Real.dist_eq] at hrz
        linarith [(abs_lt.mp hrz).2]
    exact not_lt_of_ge (le_csSup hT_bdd hs1_mem) hs1_gt
  have hxBar_V : xBar ∈ {z : H | fbResNorm A B z ≤ ε} := by
    change fbResNorm A B xBar ≤ ε
    simpa [fbResNorm_def, mem_solSet_iff.mp hxBar] using hε.le
  have hz_V : z sStar ∈ {z : H | fbResNorm A B z ≤ ε} :=
    hsStar_mem.2 sStar ⟨hsStar_mem.1.1, le_rfl⟩
  have hlip_s : ‖A (z sStar) - A xBar‖ ≤ L * ‖z sStar - xBar‖ := hlip _ hz_V _ hxBar_V
  have hrb := fbResNorm_le_mul_norm_sub hB hxBar hlip_s
  have hnorm_z : ‖z sStar - xBar‖ = sStar * ‖x - xBar‖ := by
    simp only [z, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsStar_mem.1.1]
  rw [hnorm_z] at hrb
  have hL2 : 0 < L + 2 := by linarith
  have hlt_eps : (L + 2) * (sStar * ‖x - xBar‖) < ε := by
    calc (L + 2) * (sStar * ‖x - xBar‖)
        ≤ (L + 2) * (1 * ‖x - xBar‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsStar_mem.1.2 (norm_nonneg _))
            hL2.le
      _ = (L + 2) * ‖x - xBar‖ := by ring
      _ < (L + 2) * (ε / (L + 2)) := mul_lt_mul_of_pos_left hx hL2
      _ = ε := mul_div_cancel₀ _ hL2.ne'
  linarith

/-- Order-`q` Hölderian error bound condition (`eq:qmetricmono`). -/
def HasHolderErrorBound (A : H → H) (B : H → Set H) (κ ε q : ℝ) : Prop :=
  0 < κ ∧ 0 < ε ∧ 0 < q ∧
    ∀ x : H, fbResNorm A B x ≤ ε → Metric.infDist x (solSet A B) ≤ κ * fbResNorm A B x ^ q

theorem hasHolderErrorBound_def (A : H → H) (B : H → Set H) (κ ε q : ℝ) :
    HasHolderErrorBound A B κ ε q =
      (0 < κ ∧ 0 < ε ∧ 0 < q ∧
        ∀ x : H, fbResNorm A B x ≤ ε → Metric.infDist x (solSet A B) ≤ κ * fbResNorm A B x ^ q) :=
  by rfl

@[simp, grind =]
theorem hasHolderErrorBound_iff {A : H → H} {B : H → Set H} {κ ε q : ℝ} :
    HasHolderErrorBound A B κ ε q ↔
      0 < κ ∧ 0 < ε ∧ 0 < q ∧
        ∀ x : H, fbResNorm A B x ≤ ε → Metric.infDist x (solSet A B) ≤ κ * fbResNorm A B x ^ q :=
  Iff.rfl

/-- `p`-Hölder continuity of the Jacobian `DA` on a set `U` (`eq:DAholder`). -/
def HasHolderDerivOn (p ζ : ℝ) (A : H → H) (DA : H → H →L[ℝ] H) (U : Set H) : Prop :=
  0 < p ∧ p ≤ 1 ∧ 0 ≤ ζ ∧ (∀ z ∈ U, HasFDerivAt A (DA z) z) ∧
    ∀ x ∈ U, ∀ y ∈ U, ‖DA x - DA y‖ ≤ ζ * ‖x - y‖ ^ p

theorem hasHolderDerivOn_def (p ζ : ℝ) (A : H → H) (DA : H → H →L[ℝ] H) (U : Set H) :
    HasHolderDerivOn p ζ A DA U =
      (0 < p ∧ p ≤ 1 ∧ 0 ≤ ζ ∧ (∀ z ∈ U, HasFDerivAt A (DA z) z) ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖DA x - DA y‖ ≤ ζ * ‖x - y‖ ^ p) := by rfl

@[simp, grind =]
theorem hasHolderDerivOn_iff {p ζ : ℝ} {A : H → H} {DA : H → H →L[ℝ] H} {U : Set H} :
    HasHolderDerivOn p ζ A DA U ↔
      0 < p ∧ p ≤ 1 ∧ 0 ≤ ζ ∧ (∀ z ∈ U, HasFDerivAt A (DA z) z) ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖DA x - DA y‖ ≤ ζ * ‖x - y‖ ^ p := Iff.rfl

/-- Inexact subproblem residual operator `R̂_t(x)` (`eq:residual`):
`x - (I + B)⁻¹((I - H_t)(x) + (H_t - A)(x_t))`. -/
noncomputable def inexactStep (B : H → Set H) (Ht : H →L[ℝ] H) (A : H → H) (xt x : H) : H :=
  x - MonotoneOperator.resolvent B 1 (x - Ht x + (Ht xt - A xt))

theorem inexactStep_def (B : H → Set H) (Ht : H →L[ℝ] H) (A : H → H) (xt x : H) :
    inexactStep B Ht A xt x = x - MonotoneOperator.resolvent B 1 (x - Ht x + (Ht xt - A xt)) :=
  by rfl

/-- Norm of the inexact subproblem residual `r̂_t(x) = ‖R̂_t(x)‖` (`eq:residual`). -/
noncomputable def inexactResNorm (B : H → Set H) (Ht : H →L[ℝ] H) (A : H → H) (xt x : H) : ℝ :=
  ‖inexactStep B Ht A xt x‖

theorem inexactResNorm_def (B : H → Set H) (Ht : H →L[ℝ] H) (A : H → H) (xt x : H) :
    inexactResNorm B Ht A xt x = ‖inexactStep B Ht A xt x‖ := by rfl

@[simp]
theorem inexactResNorm_nonneg (B : H → Set H) (Ht : H →L[ℝ] H) (A : H → H) (xt x : H) :
    0 ≤ inexactResNorm B Ht A xt x := norm_nonneg _

/-- Evaluating `inexactStep` at the current iterate `xt` recovers `fbStep A B xt`. -/
@[simp, grind =]
theorem inexactStep_self (B : H → Set H) (Ht : H →L[ℝ] H) (A : H → H) (xt : H) :
    inexactStep B Ht A xt xt = fbStep A B xt := by
  rw [inexactStep_def, fbStep_def]
  congr 2
  abel

/-- Evaluating `inexactResNorm` at `xt` recovers `fbResNorm A B xt`. -/
@[simp, grind =]
theorem inexactResNorm_self (B : H → Set H) (Ht : H →L[ℝ] H) (A : H → H) (xt : H) :
    inexactResNorm B Ht A xt xt = fbResNorm A B xt := by
  rw [inexactResNorm_def, inexactStep_self, fbResNorm_def]

/-- Exact subproblem iterate `x̂_{t+1} = (H_t + B)⁻¹((H_t - A)(x_t))` (`eq:local` exact form),
totalized to `0` when no solution exists. -/
noncomputable def exactNextIterate (B : H → Set H) (Ht : H →L[ℝ] H) (A : H → H) (xt : H) : H := by
  classical
  exact if h : ∃ x : H, Ht xt - A xt ∈ MonotoneOperator.opAdd B (MonotoneOperator.ofFun Ht) x
    then Classical.choose h else 0

theorem exactNextIterate_def (B : H → Set H) (Ht : H →L[ℝ] H) (A : H → H) (xt : H) :
    exactNextIterate B Ht A xt = by
      classical
      exact if h :
          ∃ x : H, Ht xt - A xt ∈ MonotoneOperator.opAdd B (MonotoneOperator.ofFun Ht) x
        then Classical.choose h else 0 := by rfl

/-- When a solution to `(H_t - A)(x_t) ∈ (B + H_t)(x)` exists, `exactNextIterate B Ht A xt`
satisfies the subproblem inclusion. -/
theorem exactNextIterate_mem_opAdd_of_exists {B : H → Set H} {Ht : H →L[ℝ] H} {A : H → H} {xt : H}
    (h : ∃ x : H, Ht xt - A xt ∈ MonotoneOperator.opAdd B (MonotoneOperator.ofFun Ht) x) :
    Ht xt - A xt ∈ MonotoneOperator.opAdd B (MonotoneOperator.ofFun Ht)
      (exactNextIterate B Ht A xt) := by
  classical
  have heq : exactNextIterate B Ht A xt = Classical.choose h := by
    simp only [exactNextIterate_def, h, ↓reduceDIte]
  rw [heq]
  exact Classical.choose_spec h

/-- Any solution `x` to `(H_t - A)(x_t) ∈ (B + H_t)(x)` has `r̂_t(x) = 0`. -/
theorem inexactResNorm_eq_zero_of_mem_opAdd [CompleteSpace H] {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) {Ht : H →L[ℝ] H} {A : H → H} {xt x : H}
    (hmem : Ht xt - A xt ∈ MonotoneOperator.opAdd B (MonotoneOperator.ofFun Ht) x) :
    inexactResNorm B Ht A xt x = 0 := by
  rw [MonotoneOperator.mem_opAdd_iff] at hmem
  obtain ⟨u, huB, v, hv, huv⟩ := hmem
  rw [MonotoneOperator.mem_ofFun_iff] at hv
  have hu_eq : (x - Ht x + (Ht xt - A xt)) - x = u := by
    rw [hv] at huv
    calc (x - Ht x + (Ht xt - A xt)) - x
        = (Ht xt - A xt) - Ht x := by abel
      _ = (u + Ht x) - Ht x := by rw [← huv]
      _ = u := add_sub_cancel_right u (Ht x)
  have hres : x = MonotoneOperator.resolvent B 1 (x - Ht x + (Ht xt - A xt)) := by
    rw [hB.eq_resolvent_iff_mem zero_lt_one, inv_one, one_smul, hu_eq]
    exact huB
  rw [inexactResNorm_def, inexactStep_def, ← hres, sub_self, norm_zero]

/-- When `B` is maximal monotone and `H_t` satisfies `⟪v, H_t v⟫ ≥ μ ‖v‖^2` with `μ > 0`, the
exact subproblem `(H_t - A)(x_t) ∈ (B + H_t)(x)` has a unique solution. -/
theorem existsUnique_exactNextIterate [CompleteSpace H] {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) {Ht : H →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    (hHt : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, Ht v⟫_ℝ) (A : H → H) (xt : H) :
    ∃! x : H, Ht xt - A xt ∈ MonotoneOperator.opAdd B (MonotoneOperator.ofFun Ht) x := by
  let S : H →L[ℝ] H := μ⁻¹ • Ht - ContinuousLinearMap.id ℝ H
  have hS : ∀ v : H, 0 ≤ ⟪v, S v⟫_ℝ := fun v ↦ by
    change 0 ≤ ⟪v, μ⁻¹ • Ht v - v⟫_ℝ
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hmul : ‖v‖ ^ 2 ≤ μ⁻¹ * ⟪v, Ht v⟫_ℝ := by
      calc ‖v‖ ^ 2 = μ⁻¹ * (μ * ‖v‖ ^ 2) := by field_simp [hμ.ne']
        _ ≤ μ⁻¹ * ⟪v, Ht v⟫_ℝ := mul_le_mul_of_nonneg_left (hHt v) (inv_pos.mpr hμ).le
    linarith
  have hmax : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd (MonotoneOperator.opSmul μ⁻¹ B) (MonotoneOperator.ofFun S)) :=
    (hB.opSmul (inv_pos.mpr hμ)).add_continuousLinearMap hS
  obtain ⟨x, hx⟩ := hmax.surjective_id_add (μ⁻¹ • (Ht xt - A xt))
  rw [MonotoneOperator.mem_opAdd_iff] at hx
  obtain ⟨w, hw, v, hv, hwv⟩ := hx
  rw [MonotoneOperator.mem_opSmul_iff] at hw
  obtain ⟨u, huB, rfl⟩ := hw
  rw [MonotoneOperator.mem_ofFun_iff] at hv
  have hscaled : μ⁻¹ • (u + Ht x) = μ⁻¹ • (Ht xt - A xt) := by
    have h1 : μ⁻¹ • u + S x = μ⁻¹ • (Ht xt - A xt) - x := hv ▸ hwv
    have h2 : S x = μ⁻¹ • Ht x - x := rfl
    rw [h2] at h1
    calc μ⁻¹ • (u + Ht x) = μ⁻¹ • u + μ⁻¹ • Ht x := smul_add _ _ _
      _ = (μ⁻¹ • u + (μ⁻¹ • Ht x - x)) + x := by abel
      _ = (μ⁻¹ • (Ht xt - A xt) - x) + x := by rw [h1]
      _ = μ⁻¹ • (Ht xt - A xt) := sub_add_cancel _ _
  have heq : u + Ht x = Ht xt - A xt :=
    smul_right_injective H (inv_pos.mpr hμ).ne' hscaled
  refine ⟨x, ⟨u, huB, Ht x, rfl, heq⟩, ?_⟩
  rintro x' hx'
  rw [MonotoneOperator.mem_opAdd_iff] at hx'
  obtain ⟨u', hu'B, v', hv', hu'v'⟩ := hx'
  rw [MonotoneOperator.mem_ofFun_iff] at hv'
  have heq' : u' + Ht x' = Ht xt - A xt := hv' ▸ hu'v'
  have hdiff : Ht (x' - x) = -(u' - u) := by
    rw [map_sub]
    calc Ht x' - Ht x = (u' + Ht x') - (u + Ht x) - (u' - u) := by abel
      _ = (Ht xt - A xt) - (Ht xt - A xt) - (u' - u) := by rw [heq', heq]
      _ = -(u' - u) := by abel
  have hmono : 0 ≤ ⟪x' - x, u' - u⟫_ℝ := hB.isSetMonotone hu'B huB
  have hcoerc : μ * ‖x' - x‖ ^ 2 ≤ ⟪x' - x, Ht (x' - x)⟫_ℝ := hHt (x' - x)
  rw [hdiff, inner_neg_right] at hcoerc
  have hsq : μ * ‖x' - x‖ ^ 2 ≤ 0 := by linarith
  have hsq0 : ‖x' - x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq hμ
  have hnorm0 : ‖x' - x‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (x' - x)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Under maximal monotonicity of `B` and `μ`-strong monotonicity of `H_t` (`μ > 0`),
`exactNextIterate B Ht A xt` satisfies `r̂_t(x̂_{t+1}) = 0` (`eq:residual`). -/
theorem inexactResNorm_exactNextIterate_eq_zero [CompleteSpace H] {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) {Ht : H →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    (hHt : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, Ht v⟫_ℝ) (A : H → H) (xt : H) :
    inexactResNorm B Ht A xt (exactNextIterate B Ht A xt) = 0 :=
  inexactResNorm_eq_zero_of_mem_opAdd hB
    (exactNextIterate_mem_opAdd_of_exists
      (existsUnique_exactNextIterate hB hμ hHt A xt).exists)

/-- Residual difference bound (`eq:trimono` + `eq:prox1mono`):
`r(y) ≤ ‖A x - A y - H_t (x - y)‖ + r̂_t(y)`. -/
theorem fbResNorm_le_norm_sub_add_inexactResNorm [CompleteSpace H] {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) (Ht : H →L[ℝ] H) (A : H → H) (x y : H) :
    fbResNorm A B y ≤ ‖A x - A y - Ht (x - y)‖ + inexactResNorm B Ht A x y := by
  have htri : fbResNorm A B y ≤ ‖fbStep A B y - inexactStep B Ht A x y‖ +
      inexactResNorm B Ht A x y := by
    rw [fbResNorm_def, inexactResNorm_def]
    calc ‖fbStep A B y‖
        = ‖(fbStep A B y - inexactStep B Ht A x y) + inexactStep B Ht A x y‖ := by
          congr 1; abel
      _ ≤ ‖fbStep A B y - inexactStep B Ht A x y‖ + ‖inexactStep B Ht A x y‖ :=
          norm_add_le _ _
  have hsub : fbStep A B y - inexactStep B Ht A x y =
      MonotoneOperator.resolvent B 1 (y - Ht y + (Ht x - A x)) -
        MonotoneOperator.resolvent B 1 (y - A y) := by
    rw [fbStep_def, inexactStep_def]; abel
  have hnonexp : ‖MonotoneOperator.resolvent B 1 (y - Ht y + (Ht x - A x)) -
      MonotoneOperator.resolvent B 1 (y - A y)‖ ≤
      ‖(y - Ht y + (Ht x - A x)) - (y - A y)‖ := by
    simpa [dist_eq_norm] using
      (lipschitzWith_one_resolvent hB).dist_le_mul (y - Ht y + (Ht x - A x)) (y - A y)
  have harg : (y - Ht y + (Ht x - A x)) - (y - A y) = -(A x - A y - Ht (x - y)) := by
    rw [map_sub]; abel
  have hbd : ‖fbStep A B y - inexactStep B Ht A x y‖ ≤ ‖A x - A y - Ht (x - y)‖ := by
    rw [hsub]
    exact hnonexp.trans (by rw [harg, norm_neg])
  linarith

/-- Technical lower bound on step size via residual (`lem:rtbound`, `L1812–1835`):
if `r̂_t(x̃) ≤ ν r(x_t)` with `ν < 1`, then `(1 - ν) r(x_t) ≤ (‖H_t‖ + 2) ‖x̃ - x_t‖`. -/
theorem fbResNorm_le_norm_sub_of_stop [CompleteSpace H] {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) {Ht : H →L[ℝ] H} {A : H → H}
    {xt xtilde : H} {ν : ℝ} (hstop : inexactResNorm B Ht A xt xtilde ≤ ν * fbResNorm A B xt) :
    (1 - ν) * fbResNorm A B xt ≤ (‖Ht‖ + 2) * ‖xtilde - xt‖ := by
  have h1 : (1 - ν) * fbResNorm A B xt ≤ fbResNorm A B xt - inexactResNorm B Ht A xt xtilde := by
    linarith
  have h2 : fbResNorm A B xt - inexactResNorm B Ht A xt xtilde ≤
      ‖fbStep A B xt - inexactStep B Ht A xt xtilde‖ := by
    rw [fbResNorm_def, inexactResNorm_def]
    exact norm_sub_norm_le _ _
  have hdiff : fbStep A B xt - inexactStep B Ht A xt xtilde =
      (xt - xtilde) + (MonotoneOperator.resolvent B 1 (xtilde - Ht xtilde + (Ht xt - A xt)) -
        MonotoneOperator.resolvent B 1 (xt - A xt)) := by
    rw [fbStep_def, inexactStep_def]; abel
  have hnonexp : ‖MonotoneOperator.resolvent B 1 (xtilde - Ht xtilde + (Ht xt - A xt)) -
      MonotoneOperator.resolvent B 1 (xt - A xt)‖ ≤
      ‖(xtilde - Ht xtilde + (Ht xt - A xt)) - (xt - A xt)‖ := by
    simpa [dist_eq_norm] using
      (lipschitzWith_one_resolvent hB).dist_le_mul (xtilde - Ht xtilde + (Ht xt - A xt))
        (xt - A xt)
  have harg : (xtilde - Ht xtilde + (Ht xt - A xt)) - (xt - A xt) =
      (xtilde - xt) - Ht (xtilde - xt) := by
    rw [map_sub]; abel
  have h3 : ‖fbStep A B xt - inexactStep B Ht A xt xtilde‖ ≤ (‖Ht‖ + 2) * ‖xtilde - xt‖ := by
    rw [hdiff]
    have htri := norm_add_le (xt - xtilde)
      (MonotoneOperator.resolvent B 1 (xtilde - Ht xtilde + (Ht xt - A xt)) -
        MonotoneOperator.resolvent B 1 (xt - A xt))
    have hrev : ‖xt - xtilde‖ = ‖xtilde - xt‖ := norm_sub_rev xt xtilde
    have hsub : ‖(xtilde - xt) - Ht (xtilde - xt)‖ ≤ ‖xtilde - xt‖ + ‖Ht (xtilde - xt)‖ :=
      norm_sub_le _ _
    have hht : ‖Ht (xtilde - xt)‖ ≤ ‖Ht‖ * ‖xtilde - xt‖ := Ht.le_opNorm (xtilde - xt)
    rw [harg] at hnonexp
    linarith
  linarith

end GeneralizedEquationDefs

section ProximalBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equality of `VariationalAnalysis.proximalOp` and `TauCeti.proximalMap` for proper,
epigraph-convex, lower semicontinuous functionals at positive step sizes `τ > 0`. -/
theorem proximalOp_eq_proximalMap [CompleteSpace H] {ψ : H → EReal}
    (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    VariationalAnalysis.proximalOp ψ τ x = TauCeti.proximalMap ψ τ x := by
  have hres := VariationalAnalysis.moreauYosidaResolvent_eq_singleton_proximalOp hψ hconv hlsc hτ x
  have hne : (TauCeti.moreauYosidaResolvent ψ τ x).Nonempty := hres ▸ Set.singleton_nonempty _
  have hmem := TauCeti.proximalMap_mem_of_nonempty hne
  rw [hres, Set.mem_singleton_iff] at hmem
  exact hmem.symm

/-- Equivalence of `fbStep g (TauCeti.subdifferential (innerₗ H) ψ) x` with the proximal-gradient
residual `x - prox_ψ(x - g x)` (`eq:defR3`). -/
theorem fbStep_subdifferential_eq_proximalOp [CompleteSpace H] {ψ : H → EReal}
    (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (g : H → H) (x : H) :
    fbStep g (TauCeti.subdifferential (innerₗ H) ψ) x =
      x - VariationalAnalysis.proximalOp ψ 1 (x - g x) := by
  have hres := MonotoneOperator.resolvent_subdifferential_eq_proximalOp (τ := (1 : ℝ≥0))
    hψ hconv hlsc zero_lt_one (x - g x)
  rw [fbStep_def, NNReal.coe_one] at *
  rw [hres]

/-- Equivalence of `inexactStep` with the proximal operator formula `eq:rhat`. -/
theorem inexactStep_subdifferential_eq_proximalOp [CompleteSpace H] {ψ : H → EReal}
    (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (Ht : H →L[ℝ] H) (g : H → H) (xt x : H) :
    inexactStep (TauCeti.subdifferential (innerₗ H) ψ) Ht g xt x =
      x - VariationalAnalysis.proximalOp ψ 1 (x - g xt - Ht (x - xt)) := by
  have hres := MonotoneOperator.resolvent_subdifferential_eq_proximalOp (τ := (1 : ℝ≥0))
    hψ hconv hlsc zero_lt_one (x - Ht x + (Ht xt - g xt))
  rw [NNReal.coe_one] at hres
  rw [inexactStep_def, hres]
  congr 2
  rw [map_sub]
  abel

/-- Equivalence of `G_L(x) = L (x - prox_{ψ/L}(x - L⁻¹ g x))` (`eq:defGL`) with
`TauCeti.gradMapping`. -/
theorem gradMapping_subdifferential_eq [CompleteSpace H] {ψ : H → EReal}
    (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (g : H → H) {L : ℝ} (hL : 0 < L) (x : H) :
    TauCeti.gradMapping g ψ (Real.toNNReal L⁻¹) x =
      L • (x - VariationalAnalysis.proximalOp ψ (Real.toNNReal L⁻¹) (x - L⁻¹ • g x)) := by
  have hτ_coe : ((Real.toNNReal L⁻¹ : ℝ≥0) : ℝ) = L⁻¹ := Real.coe_toNNReal L⁻¹ (inv_pos.mpr hL).le
  have hτ : (0 : ℝ≥0) < Real.toNNReal L⁻¹ := by
    change (0 : ℝ) < (Real.toNNReal L⁻¹ : ℝ)
    rw [hτ_coe]
    exact inv_pos.mpr hL
  rw [TauCeti.gradMapping_of_pos g ψ hτ x, TauCeti.proxGradStep_def,
    proximalOp_eq_proximalMap hψ hconv hlsc hτ, hτ_coe, inv_inv]

/-- Equivalence of `x - L⁻¹ G_L(x)` (`eq:xbar`) with `TauCeti.proxGradStep`. -/
theorem sub_inv_smul_gradMapping_eq_proxGradStep (g : H → H) (ψ : H → EReal)
    {L : ℝ} (hL : 0 < L) (x : H) :
    x - L⁻¹ • TauCeti.gradMapping g ψ (Real.toNNReal L⁻¹) x =
      TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) x := by
  have hτ_coe : ((Real.toNNReal L⁻¹ : ℝ≥0) : ℝ) = L⁻¹ := Real.coe_toNNReal L⁻¹ (inv_pos.mpr hL).le
  have hτ : (0 : ℝ≥0) < Real.toNNReal L⁻¹ := by
    change (0 : ℝ) < (Real.toNNReal L⁻¹ : ℝ)
    rw [hτ_coe]
    exact inv_pos.mpr hL
  have heq := TauCeti.proxGradStep_eq_sub_smul_gradMapping g ψ hτ x
  rw [hτ_coe] at heq
  exact heq.symm

/-- For convex `f` with Lipschitz gradient `g` and proper convex l.s.c. `ψ`, points in
`solSet g (TauCeti.subdifferential (innerₗ H) ψ)` coincide with global minimizers of
`TauCeti.erealCompositeObj f ψ`. -/
theorem mem_solSet_subdifferential_iff_forall_erealCompositeObj_le [CompleteSpace H]
    {f : H → ℝ} {g : H → H} {ψ : H → EReal} (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (x : H) :
    x ∈ solSet g (TauCeti.subdifferential (innerₗ H) ψ) ↔
      ∀ z : H, TauCeti.erealCompositeObj f ψ x ≤ TauCeti.erealCompositeObj f ψ z := by
  have hψ' : TauCeti.IsProper ψ := TauCeti.isProper_iff.mpr ⟨hψ.ne_bot, hψ.exists_ne_top⟩
  rw [mem_solSet_iff_neg_mem (MonotoneOperator.isMaximalMonotone_subdifferential hψ hconv hlsc)]
  exact TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le hψ' hconv hf_conv hf_deriv x

end ProximalBridges

section AlgorithmDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic model `q_t(x) = ⟪g_t, x - x_t⟫ + (1/2) ⟪H_t (x - x_t), x - x_t⟫ + (ψ x).toReal`
(`eq:subprob`) over `dom ψ`. -/
noncomputable def subprobQuad (g : H → H) (ψ : H → EReal) (Ht : H →L[ℝ] H) (xt x : H) : ℝ :=
  ⟪g xt, x - xt⟫_ℝ + (1 / 2 : ℝ) * ⟪Ht (x - xt), x - xt⟫_ℝ + (ψ x).toReal

theorem subprobQuad_def (g : H → H) (ψ : H → EReal) (Ht : H →L[ℝ] H) (xt x : H) :
    subprobQuad g ψ Ht xt x =
      ⟪g xt, x - xt⟫_ℝ + (1 / 2 : ℝ) * ⟪Ht (x - xt), x - xt⟫_ℝ + (ψ x).toReal := by rfl

@[simp, grind =]
theorem subprobQuad_self (g : H → H) (ψ : H → EReal) (Ht : H →L[ℝ] H) (xt : H) :
    subprobQuad g ψ Ht xt xt = (ψ xt).toReal := by
  simp [subprobQuad_def]

/-- Extended-real quadratic model `q_t(x)` (`eq:subprob`), ensuring `ψ x = ⊤` cannot masquerade
as small `.toReal`. -/
noncomputable def erealSubprobQuad (g : H → H) (ψ : H → EReal) (Ht : H →L[ℝ] H) (xt x : H) :
    EReal :=
  ((⟪g xt, x - xt⟫_ℝ + (1 / 2 : ℝ) * ⟪Ht (x - xt), x - xt⟫_ℝ : ℝ) : EReal) + ψ x

theorem erealSubprobQuad_def (g : H → H) (ψ : H → EReal) (Ht : H →L[ℝ] H) (xt x : H) :
    erealSubprobQuad g ψ Ht xt x =
      ((⟪g xt, x - xt⟫_ℝ + (1 / 2 : ℝ) * ⟪Ht (x - xt), x - xt⟫_ℝ : ℝ) : EReal) + ψ x := by rfl

@[simp, grind =]
theorem erealSubprobQuad_self (g : H → H) (ψ : H → EReal) (Ht : H →L[ℝ] H) (xt : H) :
    erealSubprobQuad g ψ Ht xt xt = ψ xt := by
  simp [erealSubprobQuad_def]

/-- When `ψ xt ≠ ⊥, ⊤` and `ψ x ≠ ⊥`, `erealSubprobQuad g ψ Ht xt x ≤ erealSubprobQuad ... xt`
holds iff `ψ x ≠ ⊤` and `subprobQuad g ψ Ht xt x ≤ (ψ xt).toReal`. -/
theorem erealSubprobQuad_le_self_iff {g : H → H} {ψ : H → EReal} {Ht : H →L[ℝ] H} {xt x : H}
    (hbot : ψ x ≠ ⊥) (hxt_bot : ψ xt ≠ ⊥) (hxt_top : ψ xt ≠ ⊤) :
    erealSubprobQuad g ψ Ht xt x ≤ erealSubprobQuad g ψ Ht xt xt ↔
      ψ x ≠ ⊤ ∧ subprobQuad g ψ Ht xt x ≤ subprobQuad g ψ Ht xt xt := by
  rw [erealSubprobQuad_self, erealSubprobQuad_def, subprobQuad_self]
  constructor
  · intro hle
    have hx_top : ψ x ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.coe_add_top, top_le_iff] at hle
      exact hxt_top hle
    refine ⟨hx_top, ?_⟩
    rw [← EReal.coe_toReal hx_top hbot, ← EReal.coe_toReal hxt_top hxt_bot,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    simpa [subprobQuad_def] using hle
  · rintro ⟨hx_top, hle⟩
    rw [← EReal.coe_toReal hx_top hbot, ← EReal.coe_toReal hxt_top hxt_bot,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    simpa [subprobQuad_def] using hle

/-- Inexact forward-backward Newton-like method trace (`eq:local`, `eq:Bmono`, `eq:stopmono`)
for `0 ∈ (A + B)(x)`. -/
def IsInexactFBSeq (A : H → H) (DA : H → H →L[ℝ] H) (B : H → Set H)
    (c ρ θ C_J ν : ℝ) (x : ℕ → H) (J : ℕ → H →L[ℝ] H) : Prop :=
  0 < c ∧ 0 ≤ ρ ∧ ρ ≤ θ ∧ 0 ≤ C_J ∧ 0 ≤ ν ∧
    ∀ t : ℕ,
      let μt := c * fbResNorm A B (x t) ^ ρ
      let Ht := μt • ContinuousLinearMap.id ℝ H + J t
      (∀ v : H, 0 ≤ ⟪v, J t v⟫_ℝ) ∧
      ‖J t - DA (x t)‖ ≤ C_J * fbResNorm A B (x t) ^ θ ∧
      inexactResNorm B Ht A (x t) (x (t + 1)) ≤ ν * fbResNorm A B (x t) ^ (1 + ρ)

theorem isInexactFBSeq_def (A : H → H) (DA : H → H →L[ℝ] H) (B : H → Set H)
    (c ρ θ C_J ν : ℝ) (x : ℕ → H) (J : ℕ → H →L[ℝ] H) :
    IsInexactFBSeq A DA B c ρ θ C_J ν x J =
      (0 < c ∧ 0 ≤ ρ ∧ ρ ≤ θ ∧ 0 ≤ C_J ∧ 0 ≤ ν ∧
        ∀ t : ℕ,
          let μt := c * fbResNorm A B (x t) ^ ρ
          let Ht := μt • ContinuousLinearMap.id ℝ H + J t
          (∀ v : H, 0 ≤ ⟪v, J t v⟫_ℝ) ∧
          ‖J t - DA (x t)‖ ≤ C_J * fbResNorm A B (x t) ^ θ ∧
          inexactResNorm B Ht A (x t) (x (t + 1)) ≤ ν * fbResNorm A B (x t) ^ (1 + ρ)) := by rfl

/-- Algorithm 2 backtracking sufficient-decrease exponent (`eq:newarmijo`, `alg:newton2`):
smallest `m : ℕ` such that `F(x̄(β^m)) ≤ F(x_t) - γ (β^m)^2 ‖p̃_t‖^(2 + δ)`, or `0` if none exists.
-/
noncomputable def alg2BacktrackExp (f : H → ℝ) (g : H → H) (ψ : H → EReal) (L β γ δ : ℝ)
    (xt ptilde : H) : ℕ := by
  classical
  exact if h : ∃ m : ℕ,
      let α := β ^ m
      let y := xt + α • ptilde
      let xbar := TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) y
      TauCeti.compositeObj f ψ xbar ≤
        TauCeti.compositeObj f ψ xt - γ * α ^ 2 * ‖ptilde‖ ^ (2 + δ)
    then Nat.find h else 0

theorem alg2BacktrackExp_def (f : H → ℝ) (g : H → H) (ψ : H → EReal) (L β γ δ : ℝ)
    (xt ptilde : H) :
    alg2BacktrackExp f g ψ L β γ δ xt ptilde = by
      classical
      exact if h : ∃ m : ℕ,
          let α := β ^ m
          let y := xt + α • ptilde
          let xbar := TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) y
          TauCeti.compositeObj f ψ xbar ≤
            TauCeti.compositeObj f ψ xt - γ * α ^ 2 * ‖ptilde‖ ^ (2 + δ)
        then Nat.find h else 0 := by rfl

/-- Step condition `eq:stop` and Hessian approximation `eq:B` for Algorithm 2 (`alg:newton2`)
and Algorithm 1 (`alg:gdnm`). -/
def IsSubprobCandidate (g : H → H) (ψ : H → EReal) (H2 : H → H →L[ℝ] H)
    (c ρ θ C_J ν : ℝ) (xt xtilde : H) (Jt : H →L[ℝ] H) : Prop :=
  let B := TauCeti.subdifferential (innerₗ H) ψ
  let μt := c * fbResNorm g B xt ^ ρ
  let Ht := μt • ContinuousLinearMap.id ℝ H + Jt
  (∀ u v : H, ⟪Jt u, v⟫_ℝ = ⟪u, Jt v⟫_ℝ) ∧
  (∀ v : H, 0 ≤ ⟪v, Jt v⟫_ℝ) ∧
  ‖Jt - H2 xt‖ ≤ C_J * fbResNorm g B xt ^ θ ∧
  erealSubprobQuad g ψ Ht xt xtilde ≤ erealSubprobQuad g ψ Ht xt xt ∧
  inexactResNorm B Ht g xt xtilde ≤
    ν * min (fbResNorm g B xt ^ (1 + ρ)) (fbResNorm g B xt)

theorem isSubprobCandidate_def (g : H → H) (ψ : H → EReal) (H2 : H → H →L[ℝ] H)
    (c ρ θ C_J ν : ℝ) (xt xtilde : H) (Jt : H →L[ℝ] H) :
    IsSubprobCandidate g ψ H2 c ρ θ C_J ν xt xtilde Jt =
      (let B := TauCeti.subdifferential (innerₗ H) ψ
      let μt := c * fbResNorm g B xt ^ ρ
      let Ht := μt • ContinuousLinearMap.id ℝ H + Jt
      (∀ u v : H, ⟪Jt u, v⟫_ℝ = ⟪u, Jt v⟫_ℝ) ∧
      (∀ v : H, 0 ≤ ⟪v, Jt v⟫_ℝ) ∧
      ‖Jt - H2 xt‖ ≤ C_J * fbResNorm g B xt ^ θ ∧
      erealSubprobQuad g ψ Ht xt xtilde ≤ erealSubprobQuad g ψ Ht xt xt ∧
      inexactResNorm B Ht g xt xtilde ≤
        ν * min (fbResNorm g B xt ^ (1 + ρ)) (fbResNorm g B xt)) := by rfl

/-- Full iterate sequence specification of Algorithm 2 (`alg:newton2`). When `p̃_t = 0` or
`r(x_t) = 0`, the step terminates (`x_{t+1} = x_t`, `α_t = 1`). Otherwise `α_t = β ^ m_t` via
`alg2BacktrackExp` and `x_{t+1} = prox_{ψ/L}(x_t + α_t p̃_t - L⁻¹ g(x_t + α_t p̃_t))`. -/
def IsAlg2Trace (f : H → ℝ) (g : H → H) (H2 : H → H →L[ℝ] H) (ψ : H → EReal)
    (L β γ ν ρ θ c C_J δ : ℝ)
    (x xtilde : ℕ → H) (J : ℕ → H →L[ℝ] H) (α : ℕ → ℝ) : Prop :=
  0 < L ∧ β ∈ Ioo 0 1 ∧ γ ∈ Ioo 0 1 ∧ ν ∈ Ico 0 1 ∧ ρ ∈ Ioc 0 1 ∧ ρ ≤ θ ∧
  0 < c ∧ 0 ≤ C_J ∧ 0 ≤ δ ∧ ψ (x 0) ≠ ⊤ ∧
  ∀ t : ℕ,
    let ptilde := xtilde t - x t
    let B := TauCeti.subdifferential (innerₗ H) ψ
    IsSubprobCandidate g ψ H2 c ρ θ C_J ν (x t) (xtilde t) (J t) ∧
    ((ptilde = 0 ∨ fbResNorm g B (x t) = 0) → α t = 1 ∧ x (t + 1) = x t) ∧
    (¬ (ptilde = 0 ∨ fbResNorm g B (x t) = 0) →
      let mt := alg2BacktrackExp f g ψ L β γ δ (x t) ptilde
      α t = β ^ mt ∧
      x (t + 1) = TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) (x t + α t • ptilde))

theorem isAlg2Trace_def (f : H → ℝ) (g : H → H) (H2 : H → H →L[ℝ] H) (ψ : H → EReal)
    (L β γ ν ρ θ c C_J δ : ℝ)
    (x xtilde : ℕ → H) (J : ℕ → H →L[ℝ] H) (α : ℕ → ℝ) :
    IsAlg2Trace f g H2 ψ L β γ ν ρ θ c C_J δ x xtilde J α =
      (0 < L ∧ β ∈ Ioo 0 1 ∧ γ ∈ Ioo 0 1 ∧ ν ∈ Ico 0 1 ∧ ρ ∈ Ioc 0 1 ∧ ρ ≤ θ ∧
      0 < c ∧ 0 ≤ C_J ∧ 0 ≤ δ ∧ ψ (x 0) ≠ ⊤ ∧
      ∀ t : ℕ,
        let ptilde := xtilde t - x t
        let B := TauCeti.subdifferential (innerₗ H) ψ
        IsSubprobCandidate g ψ H2 c ρ θ C_J ν (x t) (xtilde t) (J t) ∧
        ((ptilde = 0 ∨ fbResNorm g B (x t) = 0) → α t = 1 ∧ x (t + 1) = x t) ∧
        (¬ (ptilde = 0 ∨ fbResNorm g B (x t) = 0) →
          let mt := alg2BacktrackExp f g ψ L β γ δ (x t) ptilde
          α t = β ^ mt ∧
          x (t + 1) = TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) (x t + α t • ptilde))) := by
  rfl

/-- Smooth backtracking exponent for Algorithm 3 (`alg:newton1`). -/
noncomputable def alg3BacktrackExp (f : H → ℝ) (β γ δ : ℝ) (xt ptilde : H) : ℕ := by
  classical
  exact if h : ∃ m : ℕ,
      let α := β ^ m
      f (xt + α • ptilde) ≤ f xt - γ * α ^ 2 * ‖ptilde‖ ^ (2 + δ)
    then Nat.find h else 0

theorem alg3BacktrackExp_def (f : H → ℝ) (β γ δ : ℝ) (xt ptilde : H) :
    alg3BacktrackExp f β γ δ xt ptilde = by
      classical
      exact if h : ∃ m : ℕ,
          let α := β ^ m
          f (xt + α • ptilde) ≤ f xt - γ * α ^ 2 * ‖ptilde‖ ^ (2 + δ)
        then Nat.find h else 0 := by rfl

/-- Full iterate sequence specification of Algorithm 3 (`alg:newton1`, smooth case `ψ = 0`). -/
def IsAlg3Trace (f : H → ℝ) (g : H → H) (H2 : H → H →L[ℝ] H)
    (β γ ν ρ θ c C_J δ : ℝ) (x xtilde : ℕ → H) (J : ℕ → H →L[ℝ] H) (α : ℕ → ℝ) : Prop :=
  β ∈ Ioo 0 1 ∧ γ ∈ Ioo 0 1 ∧ ν ∈ Ico 0 1 ∧ ρ ∈ Ioc 0 1 ∧ ρ ≤ θ ∧ 0 < c ∧ 0 ≤ C_J ∧ 0 ≤ δ ∧
  ∀ t : ℕ,
    let ptilde := xtilde t - x t
    let B := TauCeti.subdifferential (innerₗ H) 0
    IsSubprobCandidate g 0 H2 c ρ θ C_J ν (x t) (xtilde t) (J t) ∧
    ((ptilde = 0 ∨ fbResNorm g B (x t) = 0) → α t = 1 ∧ x (t + 1) = x t) ∧
    (¬ (ptilde = 0 ∨ fbResNorm g B (x t) = 0) →
      let mt := alg3BacktrackExp f β γ δ (x t) ptilde
      α t = β ^ mt ∧ x (t + 1) = x t + α t • ptilde)

theorem isAlg3Trace_def (f : H → ℝ) (g : H → H) (H2 : H → H →L[ℝ] H)
    (β γ ν ρ θ c C_J δ : ℝ) (x xtilde : ℕ → H) (J : ℕ → H →L[ℝ] H) (α : ℕ → ℝ) :
    IsAlg3Trace f g H2 β γ ν ρ θ c C_J δ x xtilde J α =
      (β ∈ Ioo 0 1 ∧ γ ∈ Ioo 0 1 ∧ ν ∈ Ico 0 1 ∧ ρ ∈ Ioc 0 1 ∧ ρ ≤ θ ∧
      0 < c ∧ 0 ≤ C_J ∧ 0 ≤ δ ∧
      ∀ t : ℕ,
        let ptilde := xtilde t - x t
        let B := TauCeti.subdifferential (innerₗ H) 0
        IsSubprobCandidate g 0 H2 c ρ θ C_J ν (x t) (xtilde t) (J t) ∧
        ((ptilde = 0 ∨ fbResNorm g B (x t) = 0) → α t = 1 ∧ x (t + 1) = x t) ∧
        (¬ (ptilde = 0 ∨ fbResNorm g B (x t) = 0) →
          let mt := alg3BacktrackExp f β γ δ (x t) ptilde
          α t = β ^ mt ∧ x (t + 1) = x t + α t • ptilde)) := by rfl

/-- Armijo backtracking exponent for Algorithm 1 (`alg:gdnm`). -/
noncomputable def alg1BacktrackExp (f : H → ℝ) (ψ : H → EReal) (β γ μt : ℝ)
    (xt ptilde : H) : ℕ := by
  classical
  exact if h : ∃ m : ℕ,
      TauCeti.compositeObj f ψ (xt + β ^ m • ptilde) ≤
        TauCeti.compositeObj f ψ xt - γ * μt * β ^ m * ‖ptilde‖ ^ 2
    then Nat.find h else 0

theorem alg1BacktrackExp_def (f : H → ℝ) (ψ : H → EReal) (β γ μt : ℝ) (xt ptilde : H) :
    alg1BacktrackExp f ψ β γ μt xt ptilde = by
      classical
      exact if h : ∃ m : ℕ,
          TauCeti.compositeObj f ψ (xt + β ^ m • ptilde) ≤
            TauCeti.compositeObj f ψ xt - γ * μt * β ^ m * ‖ptilde‖ ^ 2
        then Nat.find h else 0 := by rfl

end AlgorithmDefs

end Papers.arxiv_2602_10470
