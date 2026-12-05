module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Geodesic Interpolation on
   the Grassmann Manifold: GLERP and Recursive GIDER Interpolants", arXiv:2606.16463,
   https://arxiv.org/abs/2606.16463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16463.GiderStability
public import Papers.arxiv_2606_16463.GlerpAccuracy

import PaperLib.Algebra.Polynomial.DividedDifference
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.Finset.Sort

/-!
# $(n + 1)$-st Order Accuracy of Recursive $\mathrm{GIDER}_n$ Interpolants

This module formalizes Lemma 5.3 (`\label{lemma:root_estimate}`), Theorem 5.4
(`\label{thm:gider_accuracy}`), and Remark 5.6 (`\label{rem:projection_accuracy}`) of Section 5
(`\label{sec:accuracy}`) of Shingyu Leung, *"Geodesic Interpolation on the Grassmann Manifold:
GLERP and Recursive GIDER Interpolants"* (`arXiv:2606.16463v1`).

## Main declarations

* `Papers.«arxiv-2606.16463».rootEstimateConst`: explicit dimensionless constant
  $C_n = n^{n+1} / (n + 1)!$.
* `Papers.«arxiv-2606.16463».root_estimate_prod`,
  `Papers.«arxiv-2606.16463».root_estimate`: Lemma 5.3 (`\label{lemma:root_estimate}`), showing
  that any $C^{n+1}$ normed-space curve $E : [t_0, t_n] \to F$ vanishing at the $n + 1$ nodes
  $t_j = t_0 + j h$ with $\|E^{(n+1)}(t)\| \le M$ satisfies
  $\|E(t)\| \le \frac{M}{(n+1)!} \prod_{j=0}^n |t - t_j| \le C_n M h^{n+1}$.
* `Papers.«arxiv-2606.16463».gider_accuracy`: Theorem 5.4 (`\label{thm:gider_accuracy}`),
  establishing uniform $(n + 1)$-st order Grassmann geodesic accuracy
  $d_{\mathrm{Gr}}(\gamma(t), \mathrm{GIDER}_n(\gamma(t_0), \dots, \gamma(t_n); t)) \le C h^{n+1}$
  under Assumption 5.1 (`GiderNormalAssumption`).
* `Papers.«arxiv-2606.16463».gider_accuracy_around_point`: local $(n + 1)$-st order accuracy
  around any interior point $t_\ast \in (a, b)$ of a $C^{n+1}$ Grassmann curve without a separate
  `GiderNormalAssumption` hypothesis.
* `Papers.«arxiv-2606.16463».projMatrix_gider_accuracy`,
  `Papers.«arxiv-2606.16463».projMatrix_rep_gider_accuracy`: Remark 5.6
  (`\label{rem:projection_accuracy}`), $(n + 1)$-st order Frobenius projector accuracy.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 5 (`\label{sec:accuracy}`): Lemma 5.3 (`\label{lemma:root_estimate}`), Theorem 5.4
    (`\label{thm:gider_accuracy}`), and Remark 5.6 (`\label{rem:projection_accuracy}`).
-/

public section

open Bundle Matrix Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace Papers.arxiv_2606_16463

/-! ### 1. Iterated Rolle Remainder and Root Estimate (Lemma 5.3) -/

/-- Explicit dimensionless constant $C_n = n^{n+1} / (n + 1)!$ appearing in the root estimate. -/
@[expose] def rootEstimateConst (n : ℕ) : ℝ :=
  (n : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)

theorem rootEstimateConst_def (n : ℕ) :
    rootEstimateConst n = (n : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) := rfl

theorem rootEstimateConst_nonneg (n : ℕ) : 0 ≤ rootEstimateConst n := by
  rw [rootEstimateConst]; positivity

private lemma exists_iterated_deriv_eq_zero_of_roots_Icc {m : ℕ} {y : Fin (m + 2) → ℝ}
    (hy : StrictMono y) {g : ℕ → ℝ → ℝ}
    (hg_cont : ∀ j ≤ m, ContinuousOn (g j) (Set.Icc (y 0) (y (Fin.last (m + 1)))))
    (hg_deriv : ∀ j ≤ m, ∀ x ∈ Set.Ioo (y 0) (y (Fin.last (m + 1))),
      HasDerivAt (g j) (g (j + 1) x) x)
    (hroots : ∀ i : Fin (m + 2), g 0 (y i) = 0) :
    ∃ ξ ∈ Set.Ioo (y 0) (y (Fin.last (m + 1))), g (m + 1) ξ = 0 := by
  induction m generalizing g with
  | zero =>
      exact exists_hasDerivAt_eq_zero (hy (by decide : (0 : Fin 2) < Fin.last 1))
        (hg_cont 0 le_rfl) ((hroots 0).trans (hroots (Fin.last 1)).symm) (hg_deriv 0 le_rfl)
  | succ m ih =>
      have hsub_Icc : ∀ i : Fin (m + 2),
          Set.Icc (y i.castSucc) (y i.succ) ⊆ Set.Icc (y 0) (y (Fin.last (m + 2))) :=
        fun i ↦ Set.Icc_subset_Icc (hy.monotone (Fin.zero_le _)) (hy.monotone (Fin.le_last _))
      have hsub_Ioo : ∀ i : Fin (m + 2),
          Set.Ioo (y i.castSucc) (y i.succ) ⊆ Set.Ioo (y 0) (y (Fin.last (m + 2))) :=
        fun i ↦ Set.Ioo_subset_Ioo (hy.monotone (Fin.zero_le _)) (hy.monotone (Fin.le_last _))
      have hstep : ∀ i : Fin (m + 2),
          ∃ c ∈ Set.Ioo (y i.castSucc) (y i.succ), g 1 c = 0 := fun i ↦
        exists_hasDerivAt_eq_zero (hy Fin.castSucc_lt_succ)
          ((hg_cont 0 (Nat.zero_le _)).mono (hsub_Icc i))
          ((hroots i.castSucc).trans (hroots i.succ).symm)
          fun x hx ↦ hg_deriv 0 (Nat.zero_le _) x (hsub_Ioo i hx)
      choose y' hy' using hstep
      have hy'_mono : StrictMono y' := fun i j hij ↦
        ((hy' i).1.2.trans_le (hy.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans (hy' j).1.1
      have hy'_Icc : Set.Icc (y' 0) (y' (Fin.last (m + 1))) ⊆
          Set.Icc (y 0) (y (Fin.last (m + 2))) :=
        Set.Icc_subset_Icc (hy' 0).1.1.le
          (by simpa only [Fin.succ_last] using (hy' (Fin.last (m + 1))).1.2.le)
      have hy'_Ioo : Set.Ioo (y' 0) (y' (Fin.last (m + 1))) ⊆
          Set.Ioo (y 0) (y (Fin.last (m + 2))) :=
        Set.Ioo_subset_Ioo (hy' 0).1.1.le
          (by simpa only [Fin.succ_last] using (hy' (Fin.last (m + 1))).1.2.le)
      obtain ⟨ξ, hξ, hξ0⟩ := ih hy'_mono (fun j hj ↦ (hg_cont (j + 1) (by omega)).mono hy'_Icc)
        (fun j hj x hx ↦ hg_deriv (j + 1) (by omega) x (hy'_Ioo hx)) fun i ↦ (hy' i).2
      exact ⟨ξ, hy'_Ioo hξ, hξ0⟩

/-- **Nodal-product root estimate** (intermediate nodal-product form):
if $E : [t_0, t_n] \to F$ ($n \ge 1$, $h > 0$) is $C^{n+1}$ on $[t_0, t_n]$, vanishes at all
$n + 1$ nodes $t_j = t_0 + j h$, and satisfies $\|E^{(n+1)}(t)\| \le M$ on $[t_0, t_n]$, then
$\|E(t)\| \le \frac{M}{(n + 1)!} \prod_{j=0}^n |t - t_j|$ for all $t \in [t_0, t_n]$. -/
theorem root_estimate_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : 1 ≤ n) {E : ℝ → F} {t₀ h M : ℝ} (hh : 0 < h)
    (hE : ContDiffOn ℝ (n + 1 : ℕ) E (Set.Icc t₀ (t₀ + (n : ℝ) * h)))
    (hroots : ∀ j : Fin (n + 1), E (t₀ + (j : ℝ) * h) = 0)
    (hM : ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
      ‖iteratedDerivWithin (n + 1) E (Set.Icc t₀ (t₀ + (n : ℝ) * h)) t‖ ≤ M) :
    ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
      ‖E t‖ ≤ (M / ((n + 1).factorial : ℝ)) * ∏ j : Fin (n + 1), |t - (t₀ + (j : ℝ) * h)| := by
  let tNodes : Fin (n + 1) → ℝ := fun j ↦ t₀ + (j : ℝ) * h
  let s : Set ℝ := Set.Icc t₀ (t₀ + (n : ℝ) * h)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs_lt : t₀ < t₀ + (n : ℝ) * h := lt_add_of_pos_right t₀ (mul_pos hn_pos hh)
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hs_lt
  have hM_nn : 0 ≤ M :=
    (norm_nonneg _).trans (hM t₀ ⟨le_rfl, hs_lt.le⟩)
  intro t ht
  by_cases hnode : ∃ j : Fin (n + 1), t = tNodes j
  · obtain ⟨j, rfl⟩ := hnode
    rw [hroots j, norm_zero]
    exact mul_nonneg (div_nonneg hM_nn (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  · push Not at hnode
    have ht_Ioo : t ∈ Set.Ioo t₀ (t₀ + (n : ℝ) * h) := by
      refine ⟨lt_of_le_of_ne ht.1 (by simpa [tNodes] using (hnode 0).symm), lt_of_le_of_ne ht.2 ?_⟩
      simpa [tNodes] using hnode (Fin.last n)
    obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ (E t)
    let P : Polynomial ℝ := ∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (tNodes j))
    have hP_eval : ∀ x : ℝ, P.eval x = ∏ j : Fin (n + 1), (x - tNodes j) := fun x ↦ by
      simp [P, Polynomial.eval_prod]
    have hP_t_ne : P.eval t ≠ 0 := by
      rw [hP_eval, Finset.prod_ne_zero_iff]
      intro j _
      exact sub_ne_zero.2 (hnode j)
    let c : ℝ := φ (E t) / P.eval t
    let g : ℕ → ℝ → ℝ := fun k x ↦
      φ (iteratedDerivWithin k E s x) - c * (Polynomial.derivative^[k] P).eval x
    have htNodes_inj : Function.Injective tNodes := fun i j hij ↦ by
      have h1 : ((i : ℝ) - (j : ℝ)) * h = 0 := by dsimp only [tNodes] at hij; linarith
      have h2 : (i : ℝ) = (j : ℝ) := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hh.ne')
      exact Fin.ext (Nat.cast_injective h2)
    let S : Finset ℝ := insert t (Finset.univ.image tNodes)
    have ht_not_mem : t ∉ Finset.univ.image tNodes := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun j hjt ↦ hnode j hjt.symm
    have hS_card : S.card = n + 2 := by
      rw [Finset.card_insert_of_notMem ht_not_mem, Finset.card_image_of_injective _ htNodes_inj,
        Finset.card_fin]
    let e : Fin (n + 2) ↪o ℝ := S.orderEmbOfFin hS_card
    let y : Fin (n + 2) → ℝ := fun i ↦ e i
    have hy_mono : StrictMono y := e.strictMono
    have hy_mem_S : ∀ i : Fin (n + 2), y i ∈ S := fun i ↦
      Finset.orderEmbOfFin_mem S hS_card i
    have hS_sub_s : ∀ x ∈ S, x ∈ s := fun x hx ↦ by
      rcases Finset.mem_insert.1 hx with rfl | hx_img
      · exact ht
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx_img
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j.1
        have hjn : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
        exact ⟨le_add_of_nonneg_right (mul_nonneg hj0 hh.le),
          add_le_add_right (mul_le_mul_of_nonneg_right hjn hh.le) t₀⟩
    have hy0_eq : y 0 = t₀ := by
      have hmem0 : t₀ ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp [tNodes]⟩)
      have hmem_range : t₀ ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hmem0
      obtain ⟨i₀, hi₀⟩ := hmem_range
      exact le_antisymm ((hy_mono.monotone (Fin.zero_le i₀)).trans_eq hi₀)
        (hS_sub_s _ (hy_mem_S 0)).1
    have hylast_eq : y (Fin.last (n + 1)) = t₀ + (n : ℝ) * h := by
      have hmemL : t₀ + (n : ℝ) * h ∈ S := Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨Fin.last n, Finset.mem_univ _, by simp [tNodes]⟩)
      have hmem_range : t₀ + (n : ℝ) * h ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hmemL
      obtain ⟨iL, hiL⟩ := hmem_range
      exact le_antisymm (hS_sub_s _ (hy_mem_S (Fin.last (n + 1)))).2
        (hiL ▸ hy_mono.monotone (Fin.le_last iL))
    have hg_cont : ∀ k ≤ n, ContinuousOn (g k) (Set.Icc (y 0) (y (Fin.last (n + 1)))) :=
      fun k hk ↦ by
        rw [hy0_eq, hylast_eq]
        have hE_k : ContinuousOn (iteratedDerivWithin k E s) s :=
          hE.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : k ≤ n + 1)) hs_uniq
        have hP_k : Continuous (fun x : ℝ ↦ (Polynomial.derivative^[k] P).eval x) :=
          (Polynomial.derivative^[k] P).continuous
        exact (φ.continuous.comp_continuousOn hE_k).sub (continuousOn_const.mul hP_k.continuousOn)
    have hg_deriv : ∀ k ≤ n, ∀ x ∈ Set.Ioo (y 0) (y (Fin.last (n + 1))),
        HasDerivAt (g k) (g (k + 1) x) x := fun k hk x hx ↦ by
      rw [hy0_eq, hylast_eq] at hx
      have hdiffE : DifferentiableOn ℝ (iteratedDerivWithin k E s) s :=
        hE.differentiableOn_iteratedDerivWithin (by exact_mod_cast (by omega : k + 1 ≤ n + 1))
          hs_uniq
      have hE_at : HasDerivAt (iteratedDerivWithin k E s)
          (iteratedDerivWithin (k + 1) E s x) x := by
        have hdw : HasDerivWithinAt (iteratedDerivWithin k E s)
            (derivWithin (iteratedDerivWithin k E s) s x) s x :=
          (hdiffE x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt
        rw [← iteratedDerivWithin_succ] at hdw
        exact hdw.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      have hφE := φ.hasFDerivAt.comp_hasDerivAt x hE_at
      have hP_at : HasDerivAt (fun z : ℝ ↦ (Polynomial.derivative^[k] P).eval z)
          ((Polynomial.derivative^[k + 1] P).eval x) x := by
        rw [Function.iterate_succ_apply']
        exact (Polynomial.derivative^[k] P).hasDerivAt x
      exact hφE.sub (hP_at.const_mul c)
    have hroots_g : ∀ i : Fin (n + 2), g 0 (y i) = 0 := fun i ↦ by
      dsimp only [g]
      simp only [Function.iterate_zero, id_eq, iteratedDerivWithin_zero]
      rcases Finset.mem_insert.1 (hy_mem_S i) with hyt | hyimg
      · rw [hyt]
        dsimp only [c]
        rw [div_mul_cancel₀ _ hP_t_ne, sub_self]
      · obtain ⟨j, _, hyj⟩ := Finset.mem_image.1 hyimg
        rw [← hyj, hroots j, map_zero, hP_eval,
          Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), mul_zero, sub_zero]
    obtain ⟨ξ, hξ_Ioo, hξ_zero⟩ :=
      exists_iterated_deriv_eq_zero_of_roots_Icc hy_mono hg_cont hg_deriv hroots_g
    rw [hy0_eq, hylast_eq] at hξ_Ioo
    have hξ_s : ξ ∈ s := Set.Ioo_subset_Icc_self hξ_Ioo
    have hP_monic : P.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (tNodes j)
    have hP_deg : P.natDegree = n + 1 := by
      dsimp only [P]
      rw [Polynomial.natDegree_prod _ _ fun j _ ↦ Polynomial.X_sub_C_ne_zero (tNodes j)]
      simp
    have hP_iter : Polynomial.derivative^[n + 1] P =
        Polynomial.C ((n + 1).factorial : ℝ) := by
      have hdeg0 : (Polynomial.derivative^[n + 1] P).natDegree = 0 :=
        Nat.eq_zero_of_le_zero
          ((Polynomial.natDegree_iterate_derivative P (n + 1)).trans (by omega))
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.coeff_iterate_derivative,
        zero_add, Nat.descFactorial_self, nsmul_eq_mul, ← hP_deg, Polynomial.coeff_natDegree,
        hP_monic.leadingCoeff, mul_one]
    have hξ_eq : c * ((n + 1).factorial : ℝ) = φ (iteratedDerivWithin (n + 1) E s ξ) := by
      dsimp only [g] at hξ_zero
      rw [hP_iter, Polynomial.eval_C] at hξ_zero
      linarith
    have hc_eq : c = φ (iteratedDerivWithin (n + 1) E s ξ) / ((n + 1).factorial : ℝ) := by
      have hfac_ne : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
      exact eq_div_of_mul_eq hfac_ne hξ_eq
    have hφ_abs : |φ (iteratedDerivWithin (n + 1) E s ξ)| ≤ M := by
      calc |φ (iteratedDerivWithin (n + 1) E s ξ)|
          = ‖φ (iteratedDerivWithin (n + 1) E s ξ)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖φ‖ * ‖iteratedDerivWithin (n + 1) E s ξ‖ := φ.le_opNorm _
        _ ≤ 1 * M := mul_le_mul hφ_norm (hM ξ hξ_s) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    have hnorm_Et : ‖E t‖ = |c| * |P.eval t| := by
      have hφt : φ (E t) = ‖E t‖ := by simpa using hφ_eq
      have hEt_eq : ‖E t‖ = c * P.eval t := by
        rw [← hφt]; dsimp only [c]; rw [div_mul_cancel₀ _ hP_t_ne]
      rw [← abs_of_nonneg (norm_nonneg (E t)), hEt_eq, abs_mul]
    have hfac_abs : |((n + 1).factorial : ℝ)| = ((n + 1).factorial : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [hnorm_Et, hc_eq, abs_div, hfac_abs, hP_eval, Finset.abs_prod]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hφ_abs (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)

/-- **Root estimate**: if $E : [t_0, t_n] \to F$ ($h > 0$) is $C^{n+1}$ on $[t_0, t_n]$,
vanishes at all $n + 1$ nodes $t_j = t_0 + j h$, and satisfies $\|E^{(n+1)}(t)\| \le M$ on
$[t_0, t_n]$, then $\|E(t)\| \le \frac{n^{n+1}}{(n + 1)!} M h^{n+1}$ for all
$t \in [t_0, t_n]$. -/
theorem root_estimate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {E : ℝ → F} {t₀ h M : ℝ} (hh : 0 < h)
    (hE : ContDiffOn ℝ (n + 1 : ℕ) E (Set.Icc t₀ (t₀ + (n : ℝ) * h)))
    (hroots : ∀ j : Fin (n + 1), E (t₀ + (j : ℝ) * h) = 0)
    (hM : ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
      ‖iteratedDerivWithin (n + 1) E (Set.Icc t₀ (t₀ + (n : ℝ) * h)) t‖ ≤ M) :
    ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
      ‖E t‖ ≤ rootEstimateConst n * M * h ^ (n + 1) := by
  intro t ht
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero, zero_mul, add_zero, Set.mem_Icc] at ht
    have ht0 : t = t₀ := le_antisymm ht.2 ht.1
    have hr0 := hroots 0
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at hr0
    rw [ht0, hr0, norm_zero, rootEstimateConst]
    simp
  · have hprod := root_estimate_prod hn_pos hh hE hroots hM t ht
    have hfactor : ∀ j : Fin (n + 1), |t - (t₀ + (j : ℝ) * h)| ≤ (n : ℝ) * h := fun j ↦ by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j.1
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have h1 : t₀ ≤ t₀ + (j : ℝ) * h := le_add_of_nonneg_right (mul_nonneg hj0 hh.le)
      have h2 : t₀ + (j : ℝ) * h ≤ t₀ + (n : ℝ) * h :=
        add_le_add_right (mul_le_mul_of_nonneg_right hjn hh.le) t₀
      exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hprod_le_aux : ∀ S : Finset (Fin (n + 1)),
        (∏ j ∈ S, |t - (t₀ + (j : ℝ) * h)|) ≤ ∏ _j ∈ S, ((n : ℝ) * h) := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hfactor a) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
            (by positivity)
    have hprod_le : (∏ j : Fin (n + 1), |t - (t₀ + (j : ℝ) * h)|) ≤
        ((n : ℝ) * h) ^ (n + 1) := by
      simpa using hprod_le_aux Finset.univ
    have hM_nn : 0 ≤ M :=
      (norm_nonneg _).trans (hM t₀ ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩)
    calc ‖E t‖ ≤ (M / ((n + 1).factorial : ℝ)) * ∏ j : Fin (n + 1), |t - (t₀ + (j : ℝ) * h)| :=
          hprod
      _ ≤ (M / ((n + 1).factorial : ℝ)) * ((n : ℝ) * h) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hprod_le (div_nonneg hM_nn (Nat.cast_nonneg _))
      _ = rootEstimateConst n * M * h ^ (n + 1) := by
          rw [rootEstimateConst, mul_pow]
          ring

/-! ### 2. Main $(n + 1)$-st Order Accuracy Theorem (Theorem 5.4 and Remark 5.6) -/

private lemma iteratedDerivWithin_subset_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {f : ℝ → F} {s t : Set ℝ} (hst : s ⊆ t)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hf : ContDiffOn ℝ m f t) :
    ∀ k ≤ m, ∀ x ∈ s, iteratedDerivWithin k f s x = iteratedDerivWithin k f t x := by
  intro k hk
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
      intro x hx
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k f t) t :=
        hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) ht
      have hdt : HasDerivWithinAt (iteratedDerivWithin k f t)
          (derivWithin (iteratedDerivWithin k f t) t x) t x :=
        (hdiff x (hst hx)).hasDerivWithinAt
      have hds : HasDerivWithinAt (iteratedDerivWithin k f s)
          (derivWithin (iteratedDerivWithin k f t) t x) s x :=
        (hdt.mono hst).congr (fun y hy ↦ ih hk_le y hy) (ih hk_le x hx)
      exact hds.derivWithin (hs x hx)

private lemma iteratedDerivWithin_sub_norm_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {f g : ℝ → F} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ m f s) (hg : ContDiffOn ℝ m g s) {t : ℝ} (ht : t ∈ s) :
    ‖iteratedDerivWithin m (fun x ↦ f x - g x) s t‖ ≤
      ‖iteratedDerivWithin m f s t‖ + ‖iteratedDerivWithin m g s t‖ := by
  have heq : ∀ k ≤ m, ∀ x ∈ s,
      iteratedDerivWithin k (fun y ↦ f y - g y) s x =
        iteratedDerivWithin k f s x - iteratedDerivWithin k g s x := by
    intro k hk
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
        intro x hx
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, iteratedDerivWithin_succ]
        have hk_le : k ≤ m := Nat.le_of_succ_le hk
        have hdf : HasDerivWithinAt (iteratedDerivWithin k f s)
            (derivWithin (iteratedDerivWithin k f s) s x) s x :=
          (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) hs x hx).hasDerivWithinAt
        have hdg : HasDerivWithinAt (iteratedDerivWithin k g s)
            (derivWithin (iteratedDerivWithin k g s) s x) s x :=
          (hg.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) hs x hx).hasDerivWithinAt
        have hd_sub := (hdf.sub hdg).congr (fun y hy ↦ ih hk_le y hy) (ih hk_le x hx)
        exact hd_sub.derivWithin (hs x hx)
  rw [heq m le_rfl t ht]
  exact norm_sub_le _ _

/-- **$(n + 1)$-st order accuracy of `GIDER_n`**: under `GiderNormalAssumption γ K U a b n h₀`,
if $\gamma \in C^{n+1}([a, b])$, then there exist $0 < h_{\lim} \le h_0$ and a constant $C \ge 0$
(independent of $h$, $t_0$, and $t$) such that for every step size $0 < h \le h_{\lim}$, every
stencil interval $[t_0, t_0 + n h] \subseteq [a, b]$, and every $t \in [t_0, t_0 + n h]$,
$$d_{\mathrm{Gr}}\bigl(\gamma(t), \mathrm{GIDER}_n(\gamma(t_0), \dots, \gamma(t_n); t)\bigr)
\le C h^{n+1}.$$ -/
theorem gider_accuracy {r m : ℕ} {γ : ℝ → Grassmannian r m}
    {K U : Set (Grassmannian r m)} {a b : ℝ} {n : ℕ} {h₀ : ℝ}
    (hAssump : GiderNormalAssumption γ K U a b n h₀)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (GrassmannModel r m) (n + 1 : ℕ) γ (Set.Icc a b)) :
    ∃ h_lim > 0, h_lim ≤ h₀ ∧ ∃ C ≥ 0,
      ∀ (t₀ h : ℝ), 0 < h → h ≤ h_lim →
        Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a b →
        let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
        let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
        ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
          dist (γ t) (gider Y tNodes t) ≤ C * h ^ (n + 1) := by
  obtain ⟨q, hqU⟩ := hAssump.normal_nhd
  obtain ⟨φ⟩ := hqU.exists_smoothCoordChart
  obtain ⟨h_lim, hh_lim, hh_lim_le, C_stab, hC_stab_nn, hstab⟩ :=
    local_stability hAssump hγ φ
  let f_γ : ℝ → GrassmannModelSpace r m := fun t ↦ φ (γ t)
  have hfγ_md : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, GrassmannModelSpace r m) (n + 1 : ℕ)
      f_γ (Set.Icc a b) :=
    (φ.contMDiffOn_toFun.of_le (by simp)).comp hγ fun t ht ↦
      hAssump.subset_U (hAssump.curve_mem_K t ht)
  have hfγ_cd : ContDiffOn ℝ (n + 1 : ℕ) f_γ (Set.Icc a b) :=
    contMDiffOn_iff_contDiffOn.1 hfγ_md
  have hab_uniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hAssump.hab
  have hfγ_deriv_cont :
      ContinuousOn (iteratedDerivWithin (n + 1) f_γ (Set.Icc a b)) (Set.Icc a b) :=
    hfγ_cd.continuousOn_iteratedDerivWithin le_rfl hab_uniq
  have hab_ne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hAssump.hab.le⟩
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn hab_ne hfγ_deriv_cont.norm
  let M_γ : ℝ := max ‖iteratedDerivWithin (n + 1) f_γ (Set.Icc a b) t_max‖ 0
  have hMγ_nn : 0 ≤ M_γ := le_max_right _ _
  have hMγ_le : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (n + 1) f_γ (Set.Icc a b) t‖ ≤ M_γ :=
    fun t ht ↦ (ht_max ht).trans (le_max_left _ _)
  obtain ⟨C_K, hC_K_nn, hC_K⟩ :=
    dist_le_lipschitz_norm_sub_of_compact_subset φ hAssump.compact_K hAssump.subset_U
  let M : ℝ := C_stab + M_γ
  let C : ℝ := C_K * (rootEstimateConst n * M)
  have hC_nn : 0 ≤ C :=
    mul_nonneg hC_K_nn (mul_nonneg (rootEstimateConst_nonneg n) (add_nonneg hC_stab_nn hMγ_nn))
  refine ⟨h_lim, hh_lim, hh_lim_le, C, hC_nn, fun t₀ h hh hh_le hsub t ht ↦ ?_⟩
  let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
  let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero, zero_mul, add_zero, Set.mem_Icc] at ht
    have ht0 : t = t₀ := le_antisymm ht.2 ht.1
    rw [ht0, gider_zero]
    change dist (γ t₀) (γ (t₀ + ((0 : Fin 1) : ℝ) * h)) ≤ C * h ^ 1
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, dist_self]
    exact mul_nonneg hC_nn (pow_nonneg hh.le _)
  · let s_h : Set ℝ := Set.Icc t₀ (t₀ + (n : ℝ) * h)
    have hn_pos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hs_lt : t₀ < t₀ + (n : ℝ) * h := lt_add_of_pos_right t₀ (mul_pos hn_pos' hh)
    have hs_uniq : UniqueDiffOn ℝ s_h := uniqueDiffOn_Icc hs_lt
    let F_h : ℝ → GrassmannModelSpace r m := fun x ↦ φ (gider Y tNodes x)
    obtain ⟨hF_cd, hF_bnd⟩ := hstab t₀ h hh hh_le hsub
    let E : ℝ → GrassmannModelSpace r m := fun x ↦ F_h x - f_γ x
    have hE_cd : ContDiffOn ℝ (n + 1 : ℕ) E s_h := hF_cd.sub (hfγ_cd.mono hsub)
    have htNodes_inj : Function.Injective tNodes := fun i j hij ↦ by
      have h1 : ((i : ℝ) - (j : ℝ)) * h = 0 := by dsimp only [tNodes] at hij; linarith
      have h2 : (i : ℝ) = (j : ℝ) := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hh.ne')
      exact Fin.ext (Nat.cast_injective h2)
    have hE_roots : ∀ j : Fin (n + 1), E (t₀ + (j : ℝ) * h) = 0 := fun j ↦ by
      have hj_mem : tNodes j ∈ s_h := by
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j.1
        have hjn : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
        exact ⟨le_add_of_nonneg_right (mul_nonneg hj0 hh.le),
          add_le_add_right (mul_le_mul_of_nonneg_right hjn hh.le) t₀⟩
      have h_acute : ∀ k' j', 1 ≤ k' → k' ≤ n → j' + k' ≤ n →
          ∀ a : Fin r, principalAnglesVec
            (giderIter (extendSeq Y) (extendSeq tNodes) (k' - 1) j' (tNodes j))
            (giderIter (extendSeq Y) (extendSeq tNodes) (k' - 1) (j' + 1) (tNodes j)) a <
              Real.pi / 2 := fun k' j' hk1 hkn hjk' a ↦ by
        have hl := giderIter_extendSeq_eq Y tNodes (fun i ↦ γ (t₀ + (i : ℝ) * h))
          (fun i ↦ t₀ + (i : ℝ) * h) (fun _ ↦ rfl) (fun _ ↦ rfl) (k' - 1) j' (by omega)
          (tNodes j)
        have hr := giderIter_extendSeq_eq Y tNodes (fun i ↦ γ (t₀ + (i : ℝ) * h))
          (fun i ↦ t₀ + (i : ℝ) * h) (fun _ ↦ rfl) (fun _ ↦ rfl) (k' - 1) (j' + 1) (by omega)
          (tNodes j)
        rw [hl, hr]
        exact hAssump.giderIter_acute t₀ h hh (hh_le.trans hh_lim_le) hsub k' hk1 hkn j' hjk'
          (tNodes j) hj_mem a
      have hinterp := gider_interpolation Y htNodes_inj j h_acute
      change φ (gider Y tNodes (tNodes j)) - φ (γ (tNodes j)) = 0
      rw [hinterp]
      change φ (γ (tNodes j)) - φ (γ (tNodes j)) = 0
      exact sub_self _
    have hE_M : ∀ x ∈ s_h, ‖iteratedDerivWithin (n + 1) E s_h x‖ ≤ M := fun x hx ↦ by
      have hsplit := iteratedDerivWithin_sub_norm_le hs_uniq hF_cd (hfγ_cd.mono hsub) hx
      have h1 : ‖iteratedDerivWithin (n + 1) F_h s_h x‖ ≤ C_stab := hF_bnd x hx
      have hsub_d := iteratedDerivWithin_subset_of_contDiffOn hsub hs_uniq hab_uniq hfγ_cd
        (n + 1) le_rfl x hx
      have h2 : ‖iteratedDerivWithin (n + 1) f_γ s_h x‖ ≤ M_γ := by
        rw [hsub_d]
        exact hMγ_le x (hsub hx)
      exact hsplit.trans (add_le_add h1 h2)
    have hE_est := root_estimate hh hE_cd hE_roots hE_M t ht
    have hγ_K : γ t ∈ K := hAssump.curve_mem_K t (hsub ht)
    have hgid_K : gider Y tNodes t ∈ K := by
      rw [gider_def, giderIter_extendSeq_eq Y tNodes (fun i ↦ γ (t₀ + (i : ℝ) * h))
        (fun i ↦ t₀ + (i : ℝ) * h) (fun _ ↦ rfl) (fun _ ↦ rfl) n 0 (zero_add n).le t]
      exact hAssump.giderIter_mem_K t₀ h hh (hh_le.trans hh_lim_le) hsub n le_rfl 0
        (zero_add n).le t ht
    have hdist_E : dist (γ t) (gider Y tNodes t) ≤ C_K * ‖E t‖ := by
      have h1 := hC_K (γ t) hγ_K (gider Y tNodes t) hgid_K
      have hnorm : ‖φ (γ t) - φ (gider Y tNodes t)‖ = ‖E t‖ := by
        simpa only [E, F_h, f_γ] using norm_sub_rev (φ (γ t)) (φ (gider Y tNodes t))
      rwa [hnorm] at h1
    calc dist (γ t) (gider Y tNodes t) ≤ C_K * ‖E t‖ := hdist_E
      _ ≤ C_K * (rootEstimateConst n * M * h ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left hE_est hC_K_nn
      _ = C * h ^ (n + 1) := by dsimp only [C]; ring

/-- Restriction of `GiderNormalAssumption` to a nondegenerate subinterval `[a', b'] ⊆ [a, b]`. -/
theorem GiderNormalAssumption.mono_interval {r m : ℕ} {γ : ℝ → Grassmannian r m}
    {K U : Set (Grassmannian r m)} {a b a' b' : ℝ} {n : ℕ} {h₀ : ℝ}
    (hAssump : GiderNormalAssumption γ K U a b n h₀) (ha'b' : a' < b')
    (hsub : Set.Icc a' b' ⊆ Set.Icc a b) :
    GiderNormalAssumption γ K U a' b' n h₀ where
  hab := ha'b'
  compact_K := hAssump.compact_K
  subset_U := hAssump.subset_U
  normal_nhd := hAssump.normal_nhd
  h₀_pos := hAssump.h₀_pos
  curve_mem_K t ht := hAssump.curve_mem_K t (hsub ht)
  giderIter_mem_K t₀ h hh hh₀ hsub' := hAssump.giderIter_mem_K t₀ h hh hh₀ (hsub'.trans hsub)
  giderIter_acute t₀ h hh hh₀ hsub' := hAssump.giderIter_acute t₀ h hh hh₀ (hsub'.trans hsub)

/-- **Local $(n + 1)$-st order accuracy around any interior point**:
given any $C^{n+1}$ curve $\gamma : [a, b] \to \mathrm{Gr}(r, m)$ and any interior point
$t_\ast \in (a, b)$, there exist a neighborhood $[a', b'] \subseteq [a, b]$ containing $t_\ast$
in $(a', b')$, a step bound $h_{\lim} > 0$, and a constant $C \ge 0$ such that
$d_{\mathrm{Gr}}(\gamma(t), \mathrm{GIDER}_n(\gamma(t_0), \dots, \gamma(t_n); t)) \le C h^{n+1}$
on every subgrid $[t_0, t_0 + n h] \subseteq [a', b']$ with $0 < h \le h_{\lim}$. -/
theorem gider_accuracy_around_point {r m : ℕ} {γ : ℝ → Grassmannian r m}
    {a b t_star : ℝ} {n : ℕ} (ht_star : t_star ∈ Set.Ioo a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (GrassmannModel r m) (n + 1 : ℕ) γ (Set.Icc a b)) :
    ∃ (a' b' h_lim C : ℝ), t_star ∈ Set.Ioo a' b' ∧ Set.Icc a' b' ⊆ Set.Icc a b ∧
      0 < h_lim ∧ 0 ≤ C ∧
      ∀ (t₀ h : ℝ), 0 < h → h ≤ h_lim →
        Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a' b' →
        let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
        let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
        ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
          dist (γ t) (gider Y tNodes t) ≤ C * h ^ (n + 1) := by
  have hcont : ContinuousAt γ t_star :=
    hγ.continuousOn.continuousAt (Icc_mem_nhds ht_star.1 ht_star.2)
  obtain ⟨K, U, a₀, b₀, h₀, ht₀, hAssump₀⟩ :=
    exists_giderNormalAssumption_of_continuous γ t_star hcont n
  let a' : ℝ := max a a₀
  let b' : ℝ := min b b₀
  have ht' : t_star ∈ Set.Ioo a' b' :=
    ⟨max_lt ht_star.1 ht₀.1, lt_min ht_star.2 ht₀.2⟩
  have ha'b' : a' < b' := ht'.1.trans ht'.2
  have hsub_ab : Set.Icc a' b' ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hsub_a₀b₀ : Set.Icc a' b' ⊆ Set.Icc a₀ b₀ :=
    Set.Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  have hAssump' := hAssump₀.mono_interval ha'b' hsub_a₀b₀
  obtain ⟨h_lim, hh_lim, _, C, hC_nn, hacc⟩ := gider_accuracy hAssump' (hγ.mono hsub_ab)
  exact ⟨a', b', h_lim, C, ht', hsub_ab, hh_lim, hC_nn, hacc⟩

/-- **Projection-matrix form of `GIDER_n` accuracy**: under `GiderNormalAssumption`, the
orthogonal projectors satisfy
$\|P_{\gamma(t)} - P_{\mathrm{GIDER}_n(\gamma(t_0), \dots, \gamma(t_n); t)}\|_F \le C h^{n+1}$
uniformly for $0 < h \le h_{\lim}$, $[t_0, t_0 + n h] \subseteq [a, b]$, and
$t \in [t_0, t_0 + n h]$. -/
theorem projMatrix_gider_accuracy {r m : ℕ} {γ : ℝ → Grassmannian r m}
    {K U : Set (Grassmannian r m)} {a b : ℝ} {n : ℕ} {h₀ : ℝ}
    (hAssump : GiderNormalAssumption γ K U a b n h₀)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (GrassmannModel r m) (n + 1 : ℕ) γ (Set.Icc a b)) :
    ∃ h_lim > 0, h_lim ≤ h₀ ∧ ∃ C ≥ 0,
      ∀ (t₀ h : ℝ), 0 < h → h ≤ h_lim →
        Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a b →
        let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
        let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
        ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
          ‖projMatrix (γ t) - projMatrix (gider Y tNodes t)‖ ≤ C * h ^ (n + 1) := by
  obtain ⟨h_lim, hh_lim, hh_lim_le, C, hC_nn, hacc⟩ := gider_accuracy hAssump hγ
  refine ⟨h_lim, hh_lim, hh_lim_le, Real.sqrt 2 * C, mul_nonneg (Real.sqrt_nonneg _) hC_nn,
    fun t₀ h hh hh_le hsub t ht ↦ ?_⟩
  let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
  let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
  have h1 := inv_sqrt_two_mul_frobenius_proj_sub_le_dist (γ t) (gider Y tNodes t)
  have h2 := hacc t₀ h hh hh_le hsub t ht
  have hsq : 0 < Real.sqrt 2 := by positivity
  calc ‖projMatrix (γ t) - projMatrix (gider Y tNodes t)‖
      = Real.sqrt 2 * ((1 / Real.sqrt 2 : ℝ) *
          ‖projMatrix (γ t) - projMatrix (gider Y tNodes t)‖) := by field_simp [hsq.ne']
    _ ≤ Real.sqrt 2 * dist (γ t) (gider Y tNodes t) := mul_le_mul_of_nonneg_left h1 hsq.le
    _ ≤ Real.sqrt 2 * (C * h ^ (n + 1)) := mul_le_mul_of_nonneg_left h2 hsq.le
    _ = (Real.sqrt 2 * C) * h ^ (n + 1) := by ring

/-- **Matrix-representative projection form of `GIDER_n` accuracy**:
for any orthonormal-column representatives $Y(t)$ of $\gamma(t)$ and $\widehat{Y}_h(t)$ of
$\mathrm{GIDER}_n(\gamma(t_0), \dots, \gamma(t_n); t)$,
$\|Y(t) Y(t)^T - \widehat{Y}_h(t) \widehat{Y}_h(t)^T\|_F \le C h^{n+1}$. -/
theorem projMatrix_rep_gider_accuracy {r m : ℕ} {γ : ℝ → Grassmannian r m}
    {K U : Set (Grassmannian r m)} {a b : ℝ} {n : ℕ} {h₀ : ℝ}
    (hAssump : GiderNormalAssumption γ K U a b n h₀)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (GrassmannModel r m) (n + 1 : ℕ) γ (Set.Icc a b)) :
    ∃ h_lim > 0, h_lim ≤ h₀ ∧ ∃ C ≥ 0,
      ∀ (t₀ h : ℝ), 0 < h → h ≤ h_lim →
        Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a b →
        let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
        let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
        ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
          ∀ (Y_ex Y_hat : Matrix (Fin m) (Fin r) ℝ)
            (hY_ex : Y_exᵀ * Y_ex = 1) (hY_hat : Y_hatᵀ * Y_hat = 1),
            TauCeti.finiteGrassmannian.ofOrthonormalCols Y_ex hY_ex = γ t →
            TauCeti.finiteGrassmannian.ofOrthonormalCols Y_hat hY_hat = gider Y tNodes t →
            ‖Y_ex * Y_exᵀ - Y_hat * Y_hatᵀ‖ ≤ C * h ^ (n + 1) := by
  obtain ⟨h_lim, hh_lim, hh_lim_le, C, hC_nn, hacc⟩ := projMatrix_gider_accuracy hAssump hγ
  refine ⟨h_lim, hh_lim, hh_lim_le, C, hC_nn,
    fun t₀ h hh hh_le hsub t ht Y_ex Y_hat hY_ex hY_hat hex hhat ↦ ?_⟩
  rw [← projMatrix_ofOrthonormalCols Y_ex hY_ex, ← projMatrix_ofOrthonormalCols Y_hat hY_hat,
    hex, hhat]
  exact hacc t₀ h hh hh_le hsub t ht

end Papers.arxiv_2606_16463
