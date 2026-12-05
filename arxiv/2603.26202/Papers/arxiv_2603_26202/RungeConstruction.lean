module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Potthink, Jasmin Raissy, "Non-bulging
   Fatou components for transcendental skew-products", arXiv:2603.26202,
   https://arxiv.org/abs/2603.26202v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26202.Preliminaries

import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2603_26202.Approximation
import Papers.arxiv_2603_26202.OrbitRecord
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Inductive Runge Construction for Separating Skew-Product Orbits

This module formalizes the inductive Runge approximation construction (Lemma 3.4) of Potthink and
Raissy, *Non-bulging Fatou components for transcendental skew-products* (`arXiv:2603.26202v1`),
together with explicit counterexamples witnessing the inductive nonconstancy repair, in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2603_26202.oscillation_inductive_construction`:
  Lemma 3.4: inductive Runge construction of entire perturbations $(h_k)_{k \in \mathbb{N}}$,
  nonzero parameters $(w_k), (\widetilde{w}_k)$, and radii $(R_k), (\delta_k)$ separating
  nearby skew-product orbits while maintaining uniform convergence on $(H_k)$.
- `Papers.arxiv_2603_26202.projZ_linearSkewProduct_id_origin_eq_one`,
  `Papers.arxiv_2603_26202.projZ_linearSkewProduct_nonconstant_cancel_eq_two`:
  compiling counterexamples witnessing the inductive nonconstancy repair in Lemma 3.4.

## Source correspondence

Corresponds to Lemma 3.4 (`\label{PROOF:OSC:LEMMA2}`, lines 488--570) of
`main_wd-final.tex` (arXiv:2603.26202v1):
- Lemma 3.4: `oscillation_inductive_construction`.

## Formalization Notes

- In Lemma 3.4 (lines 519 and 532--534 of `main_wd-final.tex`, `arXiv:2603.26202v1`), initializing
  with $h_0 = \mathrm{id}_{\mathbb{C}}$ fails to keep $w \mapsto \pi_z F_{h_0}^{n_1}(z_0, w)$
  nonconstant when $z_0 = 0$ and $n_1 = 1$, and at inductive steps $k \ge 1$ nonconstancy of
  $h_{k-1}$ and $g$ alone does not rule out cancellation in
  $w \mapsto \pi_z F_{h_{k-1}}^{n_k}(z_0, w)$ (`projZ_linearSkewProduct_id_origin_eq_one` and
  `projZ_linearSkewProduct_nonconstant_cancel_eq_two`). In addition, divisions by
  $g^{n_k}(w_k)$ and $g^{n_k}(\widetilde{w}_k)$ require $g^{n_k}(w_k) \ne 0$ and
  $g^{n_k}(\widetilde{w}_k) \ne 0$, which hold near $0$ by the isolated-zeros theorem since $g$ is
  nonconstant entire. We repair the construction by maintaining nonconstancy of
  $w \mapsto \pi_z F_{h_k}^{n_{k+1}}(z_0, w)$ inductively via a local polynomial perturbation when
  needed.
-/

@[expose] public section

namespace Papers.arxiv_2603_26202

open Bornology Filter Function Metric Polynomial Set Topology
open scoped ContDiff Real

section InductiveConstruction

private lemma isConnected_compl_closedBall_complex (c : ℂ) (r : ℝ) :
    IsConnected (closedBall c r)ᶜ :=
  (TauCeti.isPathConnected_compl_closedBall
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) c r).isConnected

private lemma exists_base_h0 {f g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂) {z₀ : ℂ} {n₁ : ℕ} (hn₁ : 1 ≤ n₁)
    (hinj : Function.Injective fun j : ℕ ↦ f^[j] z₀) :
    ∃ h₀ : ℂ → ℂ, Differentiable ℂ h₀ ∧ (∃ a b : ℂ, h₀ a ≠ h₀ b) ∧
      (∃ w₁ w₂ : ℂ,
        projZ ((linearSkewProduct f g h₀)^[n₁] !₂[z₀, w₁]) ≠
          projZ ((linearSkewProduct f g h₀)^[n₁] !₂[z₀, w₂])) := by
  let z : ℕ → ℂ := fun j ↦ f^[j] z₀
  let P : ℂ[X] := (Polynomial.X - Polynomial.C (z (n₁ - 1) - 1)) *
    ∏ j ∈ Finset.range (n₁ - 1), (Polynomial.X - Polynomial.C (z j))
  let h₀ : ℂ → ℂ := fun x ↦ P.eval x
  have hh₀_diff : Differentiable ℂ h₀ := P.differentiable
  have hh₀_van : ∀ j < n₁ - 1, h₀ (z j) = 0 := fun j hj ↦ by
    dsimp [h₀, P]
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hprod0 : ∏ i ∈ Finset.range (n₁ - 1), (Polynomial.X - Polynomial.C (z i)).eval (z j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by simp)
    rw [hprod0, mul_zero]
  have hh₀_nz : h₀ (z (n₁ - 1)) ≠ 0 := by
    dsimp [h₀, P]
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod]
    refine mul_ne_zero (by ring_nf; exact one_ne_zero) ?_
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    intro heq
    have hlt : j < n₁ - 1 := Finset.mem_range.mp hj
    exact hlt.ne' (hinj heq)
  have hprefix : ∀ w : ℂ, ∀ j ≤ n₁ - 1,
      (linearSkewProduct f g h₀)^[j] !₂[z₀, w] = !₂[z j, g^[j] w] := by
    intro w j hj
    induction j with
    | zero => simp [z]
    | succ j ih =>
      have hj_lt : j < n₁ - 1 := hj
      rw [Function.iterate_succ_apply', ih hj_lt.le, linearSkewProduct_apply, hh₀_van j hj_lt,
        mul_zero, add_zero]
      simp only [z, ← Function.iterate_succ_apply']
  have hformula : ∀ w : ℂ, projZ ((linearSkewProduct f g h₀)^[n₁] !₂[z₀, w]) =
      z n₁ + g^[n₁ - 1] w * h₀ (z (n₁ - 1)) := by
    intro w
    have hsub : (n₁ - 1) + 1 = n₁ := Nat.sub_add_cancel hn₁
    conv_lhs => rw [← hsub, projZ_linearSkewProduct_iterate_step]
    have hp := hprefix w (n₁ - 1) (le_refl _)
    have hproj : projZ ((linearSkewProduct f g h₀)^[n₁ - 1] !₂[z₀, w]) = z (n₁ - 1) := by
      rw [hp, projZ_mk]
    rw [hproj]
    have hfz : f (z (n₁ - 1)) = z n₁ := by
      dsimp [z]
      calc f (f^[n₁ - 1] z₀)
          = f^[(n₁ - 1) + 1] z₀ := (Function.iterate_succ_apply' f (n₁ - 1) z₀).symm
        _ = f^[n₁] z₀ := by rw [hsub]
    rw [hfz]
  have hh₀_nc : ∃ a b : ℂ, h₀ a ≠ h₀ b := by
    refine ⟨z (n₁ - 1), z (n₁ - 1) - 1, ?_⟩
    have hv : h₀ (z (n₁ - 1) - 1) = 0 := by
      dsimp [h₀, P]
      simp
    rw [hv]
    exact hh₀_nz
  have hφ_nc : ∃ w₁ w₂ : ℂ,
      projZ ((linearSkewProduct f g h₀)^[n₁] !₂[z₀, w₁]) ≠
        projZ ((linearSkewProduct f g h₀)^[n₁] !₂[z₀, w₂]) := by
    rcases eq_or_lt_of_le hn₁ with rfl | hgt
    · simp only [Nat.sub_self, Function.iterate_zero, id_eq] at hformula
      refine ⟨0, 1, ?_⟩
      rw [hformula 0, hformula 1]
      intro heq
      have hmul : 1 * h₀ (z 0) = 0 := by linear_combination -(heq)
      rw [one_mul] at hmul
      exact hh₀_nz (by simpa using hmul)
    · have hm_pos : 1 ≤ n₁ - 1 := by omega
      obtain ⟨w₁, w₂, hw_ne⟩ := iterate_ne_const_of_ne_const hg hg_nc (n₁ - 1) hm_pos
      refine ⟨w₁, w₂, ?_⟩
      rw [hformula w₁, hformula w₂]
      intro heq
      have hmul : (g^[n₁ - 1] w₁ - g^[n₁ - 1] w₂) * h₀ (z (n₁ - 1)) = 0 := by
        linear_combination heq
      rcases mul_eq_zero.mp hmul with hg_eq | hh_z
      · exact hw_ne (sub_eq_zero.mp hg_eq)
      · exact hh₀_nz hh_z
  exact ⟨h₀, hh₀_diff, hh₀_nc, hφ_nc⟩

private lemma perturb_step_to_nonconstant {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂)
    (hg0 : g 0 = 0) {z₀ : ℂ} (hinj : Function.Injective fun j : ℕ ↦ f^[j] z₀)
    {m : ℕ} (hm : 1 ≤ m) {E₁ E₂ E₃ : Set ℂ} {ψ₁ ψ₂ ψ₃ : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hE₁_cpt : IsCompact E₁) (hE₂_cpt : IsCompact E₂) (hE₃_cpt : IsCompact E₃)
    (hE_ne : E₁.Nonempty ∨ E₂.Nonempty ∨ E₃.Nonempty)
    (hψ₁_cont : ContinuousOn ψ₁ E₁) (hψ₂_cont : ContinuousOn ψ₂ E₂)
    (hψ₃_cont : ContinuousOn ψ₃ E₃)
    {hstar : ℂ → ℂ} (hhstar_diff : Differentiable ℂ hstar)
    (h1 : ∀ z ∈ E₁, ‖hstar z - ψ₁ z‖ < ε)
    (h2 : ∀ z ∈ E₂, ‖hstar z - ψ₂ z‖ < ε)
    (h3 : ∀ z ∈ E₃, ‖hstar z - ψ₃ z‖ < ε) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∃ a b : ℂ, h a ≠ h b) ∧
      (∀ z ∈ E₁, ‖h z - ψ₁ z‖ < ε) ∧
      (∀ z ∈ E₂, ‖h z - ψ₂ z‖ < ε) ∧
      (∀ z ∈ E₃, ‖h z - ψ₃ z‖ < ε) ∧
      (∃ w₁ w₂ : ℂ,
        projZ ((linearSkewProduct f g h)^[m] !₂[z₀, w₁]) ≠
          projZ ((linearSkewProduct f g h)^[m] !₂[z₀, w₂])) := by
  classical
  by_cases hok : (∃ a b : ℂ, hstar a ≠ hstar b) ∧
      (∃ w₁ w₂ : ℂ,
        projZ ((linearSkewProduct f g hstar)^[m] !₂[z₀, w₁]) ≠
          projZ ((linearSkewProduct f g hstar)^[m] !₂[z₀, w₂]))
  · exact ⟨hstar, hhstar_diff, hok.1, h1, h2, h3, hok.2⟩
  · let ζFn : ℕ → ℂ → ℂ := fun j w ↦ projZ ((linearSkewProduct f g hstar)^[j] !₂[z₀, w])
    have hζFn_cont : ∀ j : ℕ, Continuous (ζFn j) := fun j ↦
      (differentiable_projZ_linearSkewProduct_iterate hf hg hhstar_diff j z₀).continuous
    have hζFn_zero : ∀ j : ℕ, ζFn j 0 = f^[j] z₀ := fun j ↦
      projZ_linearSkewProduct_iterate_zero_w hg0 j z₀
    have hev_inj : ∀ j < m, ∀ i < j, ∀ᶠ w in 𝓝 (0 : ℂ), ζFn i w ≠ ζFn j w := fun j hj i hij ↦ by
      have hne : ζFn i 0 ≠ ζFn j 0 := by
        rw [hζFn_zero i, hζFn_zero j]
        exact fun h ↦ hij.ne (hinj h)
      have hev := ((hζFn_cont i).sub (hζFn_cont j)).continuousAt.eventually_ne
        (sub_ne_zero.mpr hne)
      filter_upwards [hev] with w hw
      exact sub_ne_zero.mp hw
    have hev_inj_all : ∀ᶠ w in 𝓝 (0 : ℂ),
        ∀ j ∈ Finset.range m, ∀ i ∈ Finset.range j, ζFn i w ≠ ζFn j w :=
      (Filter.eventually_all_finset (Finset.range m)).mpr fun j hj ↦
        (Filter.eventually_all_finset (Finset.range j)).mpr fun i hi ↦
          hev_inj j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi)
    have hg_ev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), g^[m - 1] w ≠ 0 := by
      rcases eq_or_lt_of_le hm with rfl | hm_gt
      · filter_upwards [self_mem_nhdsWithin] with w hw
        simpa using hw
      · have hg_iter_nc := iterate_ne_const_of_ne_const hg hg_nc (m - 1) (by omega)
        have hg_nz := analytic_eventually_ne_zero_and_nc_at_zero (hg.iterate (m - 1)) hg_iter_nc
        have hfix0 : g^[m - 1] 0 = 0 := Function.IsFixedPt.iterate hg0 (m - 1)
        simpa [hfix0] using hg_nz
    have hnhds : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        (∀ j ∈ Finset.range m, ∀ i ∈ Finset.range j, ζFn i w ≠ ζFn j w) ∧ g^[m - 1] w ≠ 0 :=
      (hev_inj_all.filter_mono nhdsWithin_le_nhds).and hg_ev
    obtain ⟨w_star, hw_inj, hgm_nz⟩ := hnhds.exists
    let ζ : ℕ → ℂ := fun j ↦ ζFn j w_star
    have hζ_inj : ∀ j < m, ∀ i < j, ζ i ≠ ζ j := fun j hj i hij ↦
      hw_inj j (Finset.mem_range.mpr hj) i (Finset.mem_range.mpr hij)
    let P : ℂ[X] := (Polynomial.X - Polynomial.C (ζ (m - 1) - 1)) *
      ∏ j ∈ Finset.range (m - 1), (Polynomial.X - Polynomial.C (ζ j))
    have hP_diff : Differentiable ℂ (fun x : ℂ ↦ P.eval x) := P.differentiable
    have hP_van : ∀ j < m - 1, P.eval (ζ j) = 0 := fun j hj ↦ by
      dsimp [P]
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have h0 : ∏ i ∈ Finset.range (m - 1), (Polynomial.X - Polynomial.C (ζ i)).eval (ζ j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by simp)
      rw [h0, mul_zero]
    have hP_nz : P.eval (ζ (m - 1)) ≠ 0 := by
      dsimp [P]
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_prod]
      refine mul_ne_zero (by ring_nf; exact one_ne_zero) ?_
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact (hζ_inj (m - 1) (by omega) j (Finset.mem_range.mp hj)).symm
    let K : Set ℂ := E₁ ∪ E₂ ∪ E₃
    have hK_cpt : IsCompact K := (hE₁_cpt.union hE₂_cpt).union hE₃_cpt
    have hK_ne : K.Nonempty := by
      rcases hE_ne with h | h | h
      · exact h.mono (subset_union_left.trans subset_union_left)
      · exact h.mono (subset_union_right.trans subset_union_left)
      · exact h.mono subset_union_right
    have hgap_pos : ∀ {E : Set ℂ} {ψ : ℂ → ℂ}, IsCompact E → ContinuousOn ψ E →
        (∀ z ∈ E, ‖hstar z - ψ z‖ < ε) →
        ∃ gap > 0, ∀ z ∈ E, ‖hstar z - ψ z‖ + gap ≤ ε := by
      intro E ψ hEc hψc hlt
      rcases E.eq_empty_or_nonempty with rfl | hEne
      · exact ⟨ε, hε, fun z hz ↦ False.elim hz⟩
      · have hcont_norm : ContinuousOn (fun z ↦ ‖hstar z - ψ z‖) E :=
          (hhstar_diff.continuous.continuousOn.sub hψc).norm
        obtain ⟨z_max, hz_max, hz_isMax⟩ := hEc.exists_isMaxOn hEne hcont_norm
        have hlt_max : ‖hstar z_max - ψ z_max‖ < ε := hlt z_max hz_max
        refine ⟨ε - ‖hstar z_max - ψ z_max‖, sub_pos.mpr hlt_max, fun z hz ↦ ?_⟩
        have hle : ‖hstar z - ψ z‖ ≤ ‖hstar z_max - ψ z_max‖ := hz_isMax hz
        linarith
    obtain ⟨g₁, hg₁_pos, hg₁⟩ := hgap_pos hE₁_cpt hψ₁_cont h1
    obtain ⟨g₂, hg₂_pos, hg₂⟩ := hgap_pos hE₂_cpt hψ₂_cont h2
    obtain ⟨g₃, hg₃_pos, hg₃⟩ := hgap_pos hE₃_cpt hψ₃_cont h3
    let gap : ℝ := min g₁ (min g₂ g₃)
    have hgap_pos' : 0 < gap := lt_min hg₁_pos (lt_min hg₂_pos hg₃_pos)
    obtain ⟨MP, _, hMP_max⟩ := hK_cpt.exists_isMaxOn hK_ne
      (hP_diff.continuous.norm.continuousOn)
    let M : ℝ := ‖P.eval MP‖ + 1
    have hM_pos : 0 < M := by positivity
    have hP_le_M : ∀ z ∈ K, ‖P.eval z‖ < M := fun z hz ↦
      (hMP_max hz).trans_lt (by dsimp [M]; linarith)
    let a₀ : ℂ := hstar (ζ (m - 1))
    let a₁ : ℂ := hstar (ζ (m - 1) - 1)
    let diff₀ : ℂ := ζFn m w_star - ζFn m 0
    let η₁ : ℝ := gap / (5 * M)
    let η₂ : ℝ := gap / (4 * M)
    let η₃ : ℝ := gap / (3 * M)
    have hη_lt : ∀ η ∈ ({η₁, η₂, η₃} : Set ℝ), 0 < η ∧ η < gap / M := by
      intro η hη
      rcases hη with rfl | rfl | rfl
      · exact ⟨div_pos hgap_pos' (by positivity),
          div_lt_div_of_pos_left hgap_pos' (by positivity) (by linarith)⟩
      · exact ⟨div_pos hgap_pos' (by positivity),
          div_lt_div_of_pos_left hgap_pos' (by positivity) (by linarith)⟩
      · exact ⟨div_pos hgap_pos' (by positivity),
          div_lt_div_of_pos_left hgap_pos' (by positivity) (by linarith)⟩
    let bad₁ : ℂ → Prop := fun c ↦ a₀ + c * P.eval (ζ (m - 1)) = a₁
    let bad₂ : ℂ → Prop := fun c ↦ diff₀ + g^[m - 1] w_star * (c * P.eval (ζ (m - 1))) = 0
    let c₀ : ℂ := if bad₁ (η₁ : ℂ) ∨ bad₂ (η₁ : ℂ) then
        (if bad₁ (η₂ : ℂ) ∨ bad₂ (η₂ : ℂ) then (η₃ : ℂ) else (η₂ : ℂ))
      else (η₁ : ℂ)
    have hc₀_lt : ‖c₀‖ < gap / M := by
      dsimp [c₀]
      split_ifs
      · simp only [Complex.norm_real, Real.norm_of_nonneg (hη_lt η₃ (by simp)).1.le]
        exact (hη_lt η₃ (by simp)).2
      · simp only [Complex.norm_real, Real.norm_of_nonneg (hη_lt η₂ (by simp)).1.le]
        exact (hη_lt η₂ (by simp)).2
      · simp only [Complex.norm_real, Real.norm_of_nonneg (hη_lt η₁ (by simp)).1.le]
        exact (hη_lt η₁ (by simp)).2
    have hη_ne₁₂ : (η₁ : ℂ) ≠ (η₂ : ℂ) := fun h ↦ by
      have h' := Complex.ofReal_injective h
      dsimp [η₁, η₂] at h'
      have := div_lt_div_of_pos_left hgap_pos' (by positivity : 0 < 4 * M)
        (by linarith : 4 * M < 5 * M)
      linarith
    have hη_ne₁₃ : (η₁ : ℂ) ≠ (η₃ : ℂ) := fun h ↦ by
      have h' := Complex.ofReal_injective h
      dsimp [η₁, η₃] at h'
      have := div_lt_div_of_pos_left hgap_pos' (by positivity : 0 < 3 * M)
        (by linarith : 3 * M < 5 * M)
      linarith
    have hη_ne₂₃ : (η₂ : ℂ) ≠ (η₃ : ℂ) := fun h ↦ by
      have h' := Complex.ofReal_injective h
      dsimp [η₂, η₃] at h'
      have := div_lt_div_of_pos_left hgap_pos' (by positivity : 0 < 3 * M)
        (by linarith : 3 * M < 4 * M)
      linarith
    have hbad₁_inj : ∀ x y : ℂ, bad₁ x → bad₁ y → x = y := fun x y hx hy ↦ by
      have hdiff : (x - y) * P.eval (ζ (m - 1)) = 0 := by
        dsimp [bad₁] at hx hy
        linear_combination hx - hy
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hP_nz)
    have hbad₂_inj : ∀ x y : ℂ, bad₂ x → bad₂ y → x = y := fun x y hx hy ↦ by
      have hdiff : (x - y) * (g^[m - 1] w_star * P.eval (ζ (m - 1))) = 0 := by
        dsimp [bad₂] at hx hy
        linear_combination hx - hy
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero hgm_nz hP_nz))
    have hc₀_not_bad : ¬ bad₁ c₀ ∧ ¬ bad₂ c₀ := by
      dsimp [c₀]
      split_ifs with h12 h23
      · rcases h12 with hb11 | hb21 <;> rcases h23 with hb12 | hb22
        · exact ⟨fun hb13 ↦ hη_ne₁₃ (hbad₁_inj _ _ hb11 hb13),
            fun hb23 ↦ hη_ne₁₂ (hbad₁_inj _ _ hb11 hb12)⟩
        · exact ⟨fun hb13 ↦ hη_ne₁₃ (hbad₁_inj _ _ hb11 hb13),
            fun hb23 ↦ hη_ne₂₃ (hbad₂_inj _ _ hb22 hb23)⟩
        · exact ⟨fun hb13 ↦ hη_ne₂₃ (hbad₁_inj _ _ hb12 hb13),
            fun hb23 ↦ hη_ne₁₃ (hbad₂_inj _ _ hb21 hb23)⟩
        · exact ⟨fun hb13 ↦ hη_ne₁₂ (hbad₂_inj _ _ hb21 hb22),
            fun hb23 ↦ hη_ne₁₃ (hbad₂_inj _ _ hb21 hb23)⟩
      · push Not at h23
        exact h23
      · push Not at h12
        exact h12
    let h : ℂ → ℂ := fun x ↦ hstar x + c₀ * P.eval x
    have hh_diff : Differentiable ℂ h := hhstar_diff.add (hP_diff.const_mul c₀)
    have hh_nc : ∃ a b : ℂ, h a ≠ h b := by
      refine ⟨ζ (m - 1), ζ (m - 1) - 1, ?_⟩
      have hP1 : P.eval (ζ (m - 1) - 1) = 0 := by simp [P]
      dsimp [h]
      rw [hP1, mul_zero, add_zero]
      exact hc₀_not_bad.1
    have hh_pert : ∀ z ∈ K, ‖h z - hstar z‖ < gap := fun z hz ↦ by
      have hsub : h z - hstar z = c₀ * P.eval z := by dsimp [h]; ring
      rw [hsub, norm_mul]
      calc ‖c₀‖ * ‖P.eval z‖ ≤ ‖c₀‖ * M :=
            mul_le_mul_of_nonneg_left (hP_le_M z hz).le (norm_nonneg _)
        _ < (gap / M) * M := mul_lt_mul_of_pos_right hc₀_lt hM_pos
        _ = gap := div_mul_cancel₀ gap hM_pos.ne'
    have hh_close1 : ∀ z ∈ E₁, ‖h z - ψ₁ z‖ < ε := fun z hz ↦ by
      have hK_z : z ∈ K := Or.inl (Or.inl hz)
      have hp := hh_pert z hK_z
      have hg := hg₁ z hz
      have hmin : gap ≤ g₁ := min_le_left _ _
      have htri : ‖h z - ψ₁ z‖ ≤ ‖h z - hstar z‖ + ‖hstar z - ψ₁ z‖ := by
        simpa using norm_add_le (h z - hstar z) (hstar z - ψ₁ z)
      linarith
    have hh_close2 : ∀ z ∈ E₂, ‖h z - ψ₂ z‖ < ε := fun z hz ↦ by
      have hK_z : z ∈ K := Or.inl (Or.inr hz)
      have hp := hh_pert z hK_z
      have hg := hg₂ z hz
      have hmin : gap ≤ g₂ := (min_le_right _ _).trans (min_le_left _ _)
      have htri : ‖h z - ψ₂ z‖ ≤ ‖h z - hstar z‖ + ‖hstar z - ψ₂ z‖ := by
        simpa using norm_add_le (h z - hstar z) (hstar z - ψ₂ z)
      linarith
    have hh_close3 : ∀ z ∈ E₃, ‖h z - ψ₃ z‖ < ε := fun z hz ↦ by
      have hK_z : z ∈ K := Or.inr hz
      have hp := hh_pert z hK_z
      have hg := hg₃ z hz
      have hmin : gap ≤ g₃ := (min_le_right _ _).trans (min_le_right _ _)
      have htri : ‖h z - ψ₃ z‖ ≤ ‖h z - hstar z‖ + ‖hstar z - ψ₃ z‖ := by
        simpa using norm_add_le (h z - hstar z) (hstar z - ψ₃ z)
      linarith
    have hprefix_eq : ∀ j ≤ m - 1,
        (linearSkewProduct f g hstar)^[j] !₂[z₀, w_star] =
          (linearSkewProduct f g h)^[j] !₂[z₀, w_star] :=
      projZ_linearSkewProduct_iterate_eq_of_eqOn fun j hj ↦ by
        change hstar (ζ j) = h (ζ j)
        dsimp [h]
        rw [hP_van j hj, mul_zero, add_zero]
    have hstep_m :
        projZ ((linearSkewProduct f g h)^[m] !₂[z₀, w_star]) =
          projZ ((linearSkewProduct f g hstar)^[m] !₂[z₀, w_star]) +
            g^[m - 1] w_star * (c₀ * P.eval (ζ (m - 1))) := by
      have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
      conv_lhs => rw [← hm_eq, projZ_linearSkewProduct_iterate_step]
      conv_rhs => rw [← hm_eq, projZ_linearSkewProduct_iterate_step]
      have hp_eq : projZ ((linearSkewProduct f g h)^[m - 1] !₂[z₀, w_star]) = ζ (m - 1) := by
        rw [← hprefix_eq (m - 1) (le_refl _)]
      rw [hp_eq]
      dsimp [h, ζ, ζFn]
      ring
    refine ⟨h, hh_diff, hh_nc, hh_close1, hh_close2, hh_close3, w_star, 0, ?_⟩
    rw [hstep_m, projZ_linearSkewProduct_iterate_zero_w hg0, ← hζFn_zero m]
    intro heq
    apply hc₀_not_bad.2
    dsimp [bad₂, diff₀]
    linear_combination heq

private structure InductiveState (f g : ℂ → ℂ) (z₀ : ℂ) (n : ℕ → ℕ)
    (δTilde : ℕ → ℝ) (k : ℕ) where
  h : ℂ → ℂ
  hh_diff : Differentiable ℂ h
  hh_nc : ∃ a b : ℂ, h a ≠ h b
  hφ_nc : ∃ w₁ w₂ : ℂ,
    projZ ((linearSkewProduct f g h)^[n (k + 1)] !₂[z₀, w₁]) ≠
      projZ ((linearSkewProduct f g h)^[n (k + 1)] !₂[z₀, w₂])
  w : ℂ
  wTilde : ℂ
  R : ℝ
  δ : ℝ
  hw_ne : w ≠ 0
  hwTilde_ne : wTilde ≠ 0
  hR_pos : 0 < R
  hR_lt : R < 1 / 3
  hδ_pos : 0 < δ
  hδ_lt1 : δ < 1 / 3
  hδ_lt : δ < δTilde k

/-- **Inductive Runge construction (Lemma 3.4)**: given $f, g$ entire with $g$ nonconstant,
$g(0) = 0$, a record subsequence $(n_k)_{k \in \mathbb{N}}$ for $(f^{[j]}(z_0))$, and admissible
radii bounds $(\widetilde{\delta}_k)_{k \in \mathbb{N}}$, there exist nonconstant entire functions
$(h_k)$, nonzero parameters $(w_k), (\widetilde{w}_k)$, and positive radii $(R_k), (\delta_k)$ in
$(0, \frac{1}{3})$ with $\delta_k < \widetilde{\delta}_k$ satisfying properties (i)--(vii) for all
$k \ge 1$ together with nonvanishing $g^{[n_k]}(w_k), g^{[n_k]}(\widetilde{w}_k) \neq 0$. -/
theorem oscillation_inductive_construction {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂) (hg0 : g 0 = 0)
    {z₀ : ℂ} {n : ℕ → ℕ} (hn0 : n 0 = 0) (hn_strict : StrictMono n)
    (hinj : Function.Injective fun j : ℕ ↦ f^[j] z₀)
    {δTilde : ℕ → ℝ} (hδT_pos : ∀ k, 0 < δTilde k)
    (hδT_anti : Antitone δTilde)
    (hδT_succ : ∀ k, δTilde k < (‖f^[n (k + 1)] z₀‖ - ‖f^[n k] z₀‖) / 4)
    (hδT_prev : ∀ k, 1 ≤ k → ∀ j < n k, δTilde k < (‖f^[n k] z₀‖ - ‖f^[j] z₀‖) / 4) :
    ∃ (h : ℕ → ℂ → ℂ) (w wTilde : ℕ → ℂ) (R δ : ℕ → ℝ),
      (∀ k, Differentiable ℂ (h k)) ∧
      (∀ k, ∃ a b : ℂ, h k a ≠ h k b) ∧
      (∀ k, w k ≠ 0 ∧ wTilde k ≠ 0) ∧
      (∀ k, 0 < R k ∧ R k < 1 / 3) ∧
      (∀ k, 0 < δ k ∧ δ k < 1 / 3 ∧ δ k < δTilde k) ∧
      (∀ k ≥ 1,
        ‖w k‖ < 1 / (k : ℝ) ∧ ‖wTilde k‖ < 1 / (k : ℝ) ∧
        (∀ j ≤ n k + 1, ‖g^[j] (w k)‖ < 1 ∧ ‖g^[j] (wTilde k)‖ < 1) ∧
        g^[n k] (w k) ≠ 0 ∧ g^[n k] (wTilde k) ≠ 0 ∧
        closedBall (projZ ((linearSkewProduct f g (h (k - 1)))^[n k] !₂[z₀, w k])) (R k) ⊆
          closedBall (f^[n k] z₀) (δ k) ∧
        closedBall (projZ ((linearSkewProduct f g (h (k - 1)))^[n k] !₂[z₀, wTilde k])) (R k) ⊆
          closedBall (f^[n k] z₀) (δ k) ∧
        Disjoint
          (closedBall (projZ ((linearSkewProduct f g (h (k - 1)))^[n k] !₂[z₀, w k])) (R k))
          (closedBall (projZ ((linearSkewProduct f g (h (k - 1)))^[n k] !₂[z₀, wTilde k]))
            (R k)) ∧
        (∀ z ∈ closedBall 0 (‖f^[n k] z₀‖ - 2 * δ k), ‖h k z - h (k - 1) z‖ <
          (1 / 2 : ℝ) ^ (k + 1) *
            ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one δ)) ∧
        (∀ z ∈ closedBall (projZ ((linearSkewProduct f g (h (k - 1)))^[n k] !₂[z₀, w k])) (R k),
          ‖h k z + (g^[n k] (w k))⁻¹ *
            (f (projZ ((linearSkewProduct f g (h (k - 1)))^[n k] !₂[z₀, w k])) -
              ((k : ℂ) + 1))‖ < 1 / 3) ∧
        (∀ z ∈ closedBall (projZ ((linearSkewProduct f g (h (k - 1)))^[n k] !₂[z₀, wTilde k]))
            (R k),
          ‖h k z + (g^[n k] (wTilde k))⁻¹ *
            f (projZ ((linearSkewProduct f g (h (k - 1)))^[n k] !₂[z₀, wTilde k]))‖ < 1 / 3) ∧
        (∀ hTilde : ℂ → ℂ, Differentiable ℂ hTilde →
          (∀ z ∈ closedBall 0 (‖f^[n k] z₀‖ - 2 * δ k), ‖h (k - 1) z - hTilde z‖ < δ k) →
          ‖projZ ((linearSkewProduct f g (h (k - 1)))^[n k] !₂[z₀, w k]) -
              projZ ((linearSkewProduct f g hTilde)^[n k] !₂[z₀, w k])‖ < R k ∧
          ‖projZ ((linearSkewProduct f g (h (k - 1)))^[n k] !₂[z₀, wTilde k]) -
              projZ ((linearSkewProduct f g hTilde)^[n k] !₂[z₀, wTilde k])‖ < R k) ∧
        (∀ z z' : ℂ,
          ((z ∈ closedBall (projZ ((linearSkewProduct f g (h (k - 1)))^[n k] !₂[z₀, w k])) (R k) ∧
              z' ∈ closedBall (projZ ((linearSkewProduct f g (h (k - 1)))^[n k] !₂[z₀, w k]))
                (R k)) ∨
            (z ∈ closedBall (projZ ((linearSkewProduct f g (h (k - 1)))^[n k] !₂[z₀, wTilde k]))
                (R k) ∧
              z' ∈ closedBall (projZ ((linearSkewProduct f g (h (k - 1)))^[n k] !₂[z₀, wTilde k]))
                (R k))) →
          ‖f z - f z'‖ < 1 / 3)) := by
  classical
  have hn1_pos : 1 ≤ n 1 := by have := hn_strict (Nat.zero_lt_one); omega
  obtain ⟨h₀, hh₀_diff, hh₀_nc, hφ₀_nc⟩ := exists_base_h0 hg hg_nc hn1_pos hinj
  let δ₀ : ℝ := min (δTilde 0) (1 / 4) / 2
  have hδ₀_pos : 0 < δ₀ := half_pos (lt_min (hδT_pos 0) (by norm_num))
  have hδ₀_lt1 : δ₀ < 1 / 3 := by
    have h1 : min (δTilde 0) (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
    have h0 : 0 ≤ δ₀ := hδ₀_pos.le
    dsimp [δ₀] at h0 ⊢
    linarith
  have hδ₀_ltT : δ₀ < δTilde 0 := by
    have h1 : min (δTilde 0) (1 / 4 : ℝ) ≤ δTilde 0 := min_le_left _ _
    have hp := hδT_pos 0
    dsimp [δ₀]
    linarith
  let s₀ : InductiveState f g z₀ n δTilde 0 :=
    ⟨h₀, hh₀_diff, hh₀_nc, hφ₀_nc, 1, 1, δ₀, δ₀, one_ne_zero, one_ne_zero,
      hδ₀_pos, hδ₀_lt1, hδ₀_pos, hδ₀_lt1, hδ₀_ltT⟩
  let StepData (k : ℕ) := {p : (i : ℕ) → i ≤ k → InductiveState f g z₀ n δTilde i //
    ∀ i (hi : 1 ≤ i) (hik : i ≤ k),
      let prev := p (i - 1) (by omega)
      let cur := p i hik
      let δseq : ℕ → ℝ := fun j ↦ if hj : j ≤ i then (p j (hj.trans hik)).δ else δTilde j
      ‖cur.w‖ < 1 / (i : ℝ) ∧ ‖cur.wTilde‖ < 1 / (i : ℝ) ∧
      (∀ j ≤ n i + 1, ‖g^[j] cur.w‖ < 1 ∧ ‖g^[j] cur.wTilde‖ < 1) ∧
      g^[n i] cur.w ≠ 0 ∧ g^[n i] cur.wTilde ≠ 0 ∧
      closedBall (projZ ((linearSkewProduct f g prev.h)^[n i] !₂[z₀, cur.w])) cur.R ⊆
        closedBall (f^[n i] z₀) cur.δ ∧
      closedBall (projZ ((linearSkewProduct f g prev.h)^[n i] !₂[z₀, cur.wTilde])) cur.R ⊆
        closedBall (f^[n i] z₀) cur.δ ∧
      Disjoint
        (closedBall (projZ ((linearSkewProduct f g prev.h)^[n i] !₂[z₀, cur.w])) cur.R)
        (closedBall (projZ ((linearSkewProduct f g prev.h)^[n i] !₂[z₀, cur.wTilde])) cur.R) ∧
      (∀ z ∈ closedBall 0 (‖f^[n i] z₀‖ - 2 * cur.δ), ‖cur.h z - prev.h z‖ <
        (1 / 2 : ℝ) ^ (i + 1) *
          ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one δseq)) ∧
      (∀ z ∈ closedBall (projZ ((linearSkewProduct f g prev.h)^[n i] !₂[z₀, cur.w])) cur.R,
        ‖cur.h z + (g^[n i] cur.w)⁻¹ *
          (f (projZ ((linearSkewProduct f g prev.h)^[n i] !₂[z₀, cur.w])) - ((i : ℂ) + 1))‖ <
            1 / 3) ∧
      (∀ z ∈ closedBall (projZ ((linearSkewProduct f g prev.h)^[n i] !₂[z₀, cur.wTilde])) cur.R,
        ‖cur.h z + (g^[n i] cur.wTilde)⁻¹ *
          f (projZ ((linearSkewProduct f g prev.h)^[n i] !₂[z₀, cur.wTilde]))‖ < 1 / 3) ∧
      (∀ hTilde : ℂ → ℂ, Differentiable ℂ hTilde →
        (∀ z ∈ closedBall 0 (‖f^[n i] z₀‖ - 2 * cur.δ), ‖prev.h z - hTilde z‖ < cur.δ) →
        ‖projZ ((linearSkewProduct f g prev.h)^[n i] !₂[z₀, cur.w]) -
            projZ ((linearSkewProduct f g hTilde)^[n i] !₂[z₀, cur.w])‖ < cur.R ∧
        ‖projZ ((linearSkewProduct f g prev.h)^[n i] !₂[z₀, cur.wTilde]) -
            projZ ((linearSkewProduct f g hTilde)^[n i] !₂[z₀, cur.wTilde])‖ < cur.R) ∧
      (∀ z z' : ℂ,
        ((z ∈ closedBall (projZ ((linearSkewProduct f g prev.h)^[n i] !₂[z₀, cur.w])) cur.R ∧
            z' ∈ closedBall (projZ ((linearSkewProduct f g prev.h)^[n i] !₂[z₀, cur.w])) cur.R) ∨
          (z ∈ closedBall (projZ ((linearSkewProduct f g prev.h)^[n i] !₂[z₀, cur.wTilde]))
              cur.R ∧
            z' ∈ closedBall (projZ ((linearSkewProduct f g prev.h)^[n i] !₂[z₀, cur.wTilde]))
              cur.R)) →
        ‖f z - f z'‖ < 1 / 3)}
  have hnext : ∀ k (s : StepData k), ∃ cur : InductiveState f g z₀ n δTilde (k + 1),
      let prev := s.1 k (le_refl k)
      let δseq : ℕ → ℝ := fun j ↦
        if hj : j ≤ k + 1 then (if hjk : j ≤ k then (s.1 j hjk).δ else cur.δ) else δTilde j
      ‖cur.w‖ < 1 / ((k + 1 : ℕ) : ℝ) ∧ ‖cur.wTilde‖ < 1 / ((k + 1 : ℕ) : ℝ) ∧
      (∀ j ≤ n (k + 1) + 1, ‖g^[j] cur.w‖ < 1 ∧ ‖g^[j] cur.wTilde‖ < 1) ∧
      g^[n (k + 1)] cur.w ≠ 0 ∧ g^[n (k + 1)] cur.wTilde ≠ 0 ∧
      closedBall (projZ ((linearSkewProduct f g prev.h)^[n (k + 1)] !₂[z₀, cur.w])) cur.R ⊆
        closedBall (f^[n (k + 1)] z₀) cur.δ ∧
      closedBall (projZ ((linearSkewProduct f g prev.h)^[n (k + 1)] !₂[z₀, cur.wTilde])) cur.R ⊆
        closedBall (f^[n (k + 1)] z₀) cur.δ ∧
      Disjoint
        (closedBall (projZ ((linearSkewProduct f g prev.h)^[n (k + 1)] !₂[z₀, cur.w])) cur.R)
        (closedBall (projZ ((linearSkewProduct f g prev.h)^[n (k + 1)] !₂[z₀, cur.wTilde]))
          cur.R) ∧
      (∀ z ∈ closedBall 0 (‖f^[n (k + 1)] z₀‖ - 2 * cur.δ), ‖cur.h z - prev.h z‖ <
        (1 / 2 : ℝ) ^ ((k + 1) + 1) *
          ((Finset.range ((k + 1) + 1)).inf' Finset.nonempty_range_add_one δseq)) ∧
      (∀ z ∈ closedBall (projZ ((linearSkewProduct f g prev.h)^[n (k + 1)] !₂[z₀, cur.w])) cur.R,
        ‖cur.h z + (g^[n (k + 1)] cur.w)⁻¹ *
          (f (projZ ((linearSkewProduct f g prev.h)^[n (k + 1)] !₂[z₀, cur.w])) -
            (((k + 1 : ℕ) : ℂ) + 1))‖ < 1 / 3) ∧
      (∀ z ∈ closedBall (projZ ((linearSkewProduct f g prev.h)^[n (k + 1)] !₂[z₀, cur.wTilde]))
          cur.R,
        ‖cur.h z + (g^[n (k + 1)] cur.wTilde)⁻¹ *
          f (projZ ((linearSkewProduct f g prev.h)^[n (k + 1)] !₂[z₀, cur.wTilde]))‖ < 1 / 3) ∧
      (∀ hTilde : ℂ → ℂ, Differentiable ℂ hTilde →
        (∀ z ∈ closedBall 0 (‖f^[n (k + 1)] z₀‖ - 2 * cur.δ), ‖prev.h z - hTilde z‖ < cur.δ) →
        ‖projZ ((linearSkewProduct f g prev.h)^[n (k + 1)] !₂[z₀, cur.w]) -
            projZ ((linearSkewProduct f g hTilde)^[n (k + 1)] !₂[z₀, cur.w])‖ < cur.R ∧
        ‖projZ ((linearSkewProduct f g prev.h)^[n (k + 1)] !₂[z₀, cur.wTilde]) -
            projZ ((linearSkewProduct f g hTilde)^[n (k + 1)] !₂[z₀, cur.wTilde])‖ < cur.R) ∧
      (∀ z z' : ℂ,
        ((z ∈ closedBall (projZ ((linearSkewProduct f g prev.h)^[n (k + 1)] !₂[z₀, cur.w]))
              cur.R ∧
            z' ∈ closedBall (projZ ((linearSkewProduct f g prev.h)^[n (k + 1)] !₂[z₀, cur.w]))
              cur.R) ∨
          (z ∈ closedBall (projZ ((linearSkewProduct f g prev.h)^[n (k + 1)] !₂[z₀, cur.wTilde]))
              cur.R ∧
            z' ∈ closedBall (projZ ((linearSkewProduct f g prev.h)^[n (k + 1)] !₂[z₀, cur.wTilde]))
              cur.R)) →
        ‖f z - f z'‖ < 1 / 3) := by
    intro k s
    let prev := s.1 k (le_refl k)
    let m : ℕ := n (k + 1)
    have hm_pos : 1 ≤ m := by
      have : n 0 < n (k + 1) := hn_strict (Nat.zero_lt_succ k)
      omega
    have hm_succ_pos : 1 ≤ n (k + 2) := by
      have : n 0 < n (k + 2) := hn_strict (by omega)
      omega
    let φ : ℂ → ℂ := fun w ↦ projZ ((linearSkewProduct f g prev.h)^[m] !₂[z₀, w])
    have hφ_diff : Differentiable ℂ φ :=
      differentiable_projZ_linearSkewProduct_iterate hf hg prev.hh_diff m z₀
    have hφ_nc := prev.hφ_nc
    have hφ0 : φ 0 = f^[m] z₀ := projZ_linearSkewProduct_iterate_zero_w hg0 m z₀
    let rad_min : ℝ := ‖f^[m] z₀‖ - 2 * δTilde (k + 1)
    have hrad_prev : ∀ j < m, ‖f^[j] z₀‖ < rad_min := fun j hj ↦ by
      have h1 := hδT_prev (k + 1) (Nat.le_add_left 1 k) j hj
      dsimp [rad_min]
      linarith [hδT_pos (k + 1)]
    have hrad_pos : 0 < rad_min := by
      have h0 : ‖f^[0] z₀‖ < rad_min := hrad_prev 0 hm_pos
      linarith [norm_nonneg (f^[0] z₀)]
    obtain ⟨d, a, r_an, hd_pos, ha_pos, hr_an_pos, hφ_bounds⟩ :=
      analytic_sub_at_zero_bounds hφ_diff hφ_nc
    obtain ⟨r_w, δ_max, C_pert, hr_w_pos, hδ_max_pos, hC_pert_pos, hpert_bound⟩ :=
      projZ_linearSkewProduct_iterate_delta_pert_bound hf hg prev.hh_diff hg0 hrad_pos m hrad_prev
    obtain ⟨rf, hrf_pos, hrf⟩ := Metric.continuousAt_iff.mp
      (hf.continuous.continuousAt (x := f^[m] z₀)) (1 / 6) (by norm_num)
    have hev_g_w : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ j ∈ Finset.range (m + 2), ‖g^[j] w‖ < 1 :=
      (Filter.eventually_all_finset (Finset.range (m + 2))).mpr fun j _ ↦ by
        have hg_cont : ContinuousAt (fun w ↦ ‖g^[j] w‖) 0 :=
          (hg.iterate j).continuous.norm.continuousAt
        have hg0_j : ‖g^[j] 0‖ < 1 := by
          rw [Function.IsFixedPt.iterate hg0 j, norm_zero]
          exact one_pos
        exact hg_cont.eventually (Iio_mem_nhds hg0_j)
    obtain ⟨r_g_cont, hr_g_cont_pos, hr_g_cont⟩ := Metric.eventually_nhds_iff.mp hev_g_w
    have hev_gm_nz : ∀ᶠ w in 𝓝[≠] (0 : ℂ), g^[m] w ≠ 0 := by
      have hg_iter_nc := iterate_ne_const_of_ne_const hg hg_nc m hm_pos
      have hg_nz := analytic_eventually_ne_zero_and_nc_at_zero (hg.iterate m) hg_iter_nc
      have hfix0 : g^[m] 0 = 0 := Function.IsFixedPt.iterate hg0 m
      simpa [hfix0] using hg_nz
    obtain ⟨r_nz, hr_nz_pos, hr_nz⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_gm_nz)
    let c₀ : ℝ := a / 8
    let c₁ : ℝ := 3 * a
    let c₂ : ℝ := a / (16 * C_pert)
    let r_top : ℝ := min (min r_an r_w) (min r_g_cont (min r_nz (1 / ((k + 1 : ℕ) : ℝ))))
    have hr_top_pos : 0 < r_top :=
      lt_min (lt_min hr_an_pos hr_w_pos) (lt_min hr_g_cont_pos (lt_min hr_nz_pos (by positivity)))
    let bound_lin : ℝ := min (min (r_top / 2) (1 / 2))
      (min (c₂ / (2 * c₁)) (min (rf / (2 * c₁))
        (min (δ_max / (2 * c₁)) (min (δTilde (k + 1) / (4 * c₁)) (1 / (8 * c₁))))))
    have hbound_lin_pos : 0 < bound_lin :=
      lt_min (lt_min (half_pos hr_top_pos) (by norm_num))
        (lt_min (by dsimp [c₁, c₂]; positivity)
          (lt_min (by dsimp [c₁]; positivity)
            (lt_min (by dsimp [c₁]; positivity)
              (lt_min (div_pos (hδT_pos (k + 1)) (by dsimp [c₁]; positivity))
                (by dsimp [c₁]; positivity)))))
    let r : ℝ := bound_lin
    have hr_pos : 0 < r := hbound_lin_pos
    have hr_lt_1 : r < 1 :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
    have hr_pow_le_r : r ^ d ≤ r := pow_le_of_le_one hr_pos.le hr_lt_1.le (by omega)
    have hr_lt_top : r < r_top :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_top_pos)
    have hr_d_pow_decomp : r ^ d = r * r ^ (d - 1) := by
      have hsucc : (d - 1) + 1 = d := Nat.sub_add_cancel hd_pos
      conv_lhs => rw [← hsucc, pow_succ']
    let w_k : ℂ := (r : ℂ)
    let wTilde_k : ℂ := ((r / 16 : ℝ) : ℂ)
    have hwk_norm_eq : ‖w_k‖ = r := by
      simp [w_k, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hwTk_norm_eq : ‖wTilde_k‖ = r / 16 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r / 16)]
    have hwk_ne : w_k ≠ 0 := by simp [w_k, Complex.ofReal_eq_zero, hr_pos.ne']
    have hwTk_ne : wTilde_k ≠ 0 := by
      simp [wTilde_k, Complex.ofReal_eq_zero]
      linarith
    have hwk_lt_top : ‖w_k‖ < r_top := hwk_norm_eq.symm ▸ hr_lt_top
    have hwTk_lt_top : ‖wTilde_k‖ < r_top := by linarith
    have hwk_norm_k : ‖w_k‖ < 1 / ((k + 1 : ℕ) : ℝ) := by
      have h1 : r_top ≤ min r_g_cont (min r_nz (1 / ((k + 1 : ℕ) : ℝ))) := min_le_right _ _
      have h2 : min r_g_cont (min r_nz (1 / ((k + 1 : ℕ) : ℝ))) ≤
          min r_nz (1 / ((k + 1 : ℕ) : ℝ)) := min_le_right _ _
      have h3 : min r_nz (1 / ((k + 1 : ℕ) : ℝ)) ≤ 1 / ((k + 1 : ℕ) : ℝ) := min_le_right _ _
      linarith
    have hwTk_norm_k : ‖wTilde_k‖ < 1 / ((k + 1 : ℕ) : ℝ) := by linarith
    have hwk_g : ∀ j ≤ m + 1, ‖g^[j] w_k‖ < 1 := fun j hj ↦
      hr_g_cont (mem_ball_zero_iff.mpr (hwk_lt_top.trans_le ((min_le_right _ _).trans
        (min_le_left _ _)))) j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hwTk_g : ∀ j ≤ m + 1, ‖g^[j] wTilde_k‖ < 1 := fun j hj ↦
      hr_g_cont (mem_ball_zero_iff.mpr (hwTk_lt_top.trans_le ((min_le_right _ _).trans
        (min_le_left _ _)))) j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hwk_gm : g^[m] w_k ≠ 0 :=
      hr_nz (mem_ball_zero_iff.mpr (hwk_lt_top.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))) hwk_ne
    have hwTk_gm : g^[m] wTilde_k ≠ 0 :=
      hr_nz (mem_ball_zero_iff.mpr (hwTk_lt_top.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))) hwTk_ne
    have hφ_wk_bounds := hφ_bounds w_k (mem_ball_zero_iff.mpr (hwk_lt_top.trans_le
      ((min_le_left _ _).trans (min_le_left _ _))))
    have hφ_wTk_bounds := hφ_bounds wTilde_k (mem_ball_zero_iff.mpr (hwTk_lt_top.trans_le
      ((min_le_left _ _).trans (min_le_left _ _))))
    rw [hφ0, hwk_norm_eq] at hφ_wk_bounds
    rw [hφ0, hwTk_norm_eq] at hφ_wTk_bounds
    have hwTk_pow_le : (r / 16) ^ d ≤ (1 / 16 : ℝ) * r ^ d := by
      have h16 : (1 / 16 : ℝ) ^ d ≤ (1 / 16 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_pos
      calc (r / 16) ^ d = (1 / 16 : ℝ) ^ d * r ^ d := by rw [div_eq_mul_inv, mul_pow]; ring
        _ ≤ (1 / 16 : ℝ) * r ^ d := by gcongr; simpa using h16
    have hφ_wTk_hi : ‖φ wTilde_k - f^[m] z₀‖ ≤ (a / 8) * r ^ d := by
      calc ‖φ wTilde_k - f^[m] z₀‖ ≤ (2 * a) * (r / 16) ^ d := hφ_wTk_bounds.2
        _ ≤ (2 * a) * ((1 / 16 : ℝ) * r ^ d) := by gcongr
        _ = (a / 8) * r ^ d := by ring
    let R_k : ℝ := c₀ * r ^ d
    have hRk_pos : 0 < R_k := by dsimp [R_k, c₀]; positivity
    have hc1_rd_rf : c₁ * r ^ d < rf := by
      have h1 : r ≤ rf / (2 * c₁) := (min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))
      have h2 : c₁ * r ≤ rf / 2 := by
        have hc1_pos : 0 < c₁ := by dsimp [c₁]; positivity
        calc c₁ * r ≤ c₁ * (rf / (2 * c₁)) := mul_le_mul_of_nonneg_left h1 hc1_pos.le
          _ = rf / 2 := by field_simp [hc1_pos.ne']
      calc c₁ * r ^ d ≤ c₁ * r := mul_le_mul_of_nonneg_left hr_pow_le_r (by dsimp [c₁]; positivity)
        _ ≤ rf / 2 := h2
        _ < rf := half_lt_self hrf_pos
    have hc1_rd_δmax : c₁ * r ^ d < δ_max := by
      have h1 : r ≤ δ_max / (2 * c₁) := (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 : c₁ * r ≤ δ_max / 2 := by
        have hc1_pos : 0 < c₁ := by dsimp [c₁]; positivity
        calc c₁ * r ≤ c₁ * (δ_max / (2 * c₁)) := mul_le_mul_of_nonneg_left h1 hc1_pos.le
          _ = δ_max / 2 := by field_simp [hc1_pos.ne']
      calc c₁ * r ^ d ≤ c₁ * r := mul_le_mul_of_nonneg_left hr_pow_le_r (by dsimp [c₁]; positivity)
        _ ≤ δ_max / 2 := h2
        _ < δ_max := half_lt_self hδ_max_pos
    have hc1_rd_δT : c₁ * r ^ d < δTilde (k + 1) / 2 := by
      have h1 : r ≤ δTilde (k + 1) / (4 * c₁) := (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _))))
      have h2 : c₁ * r ≤ δTilde (k + 1) / 4 := by
        have hc1_pos : 0 < c₁ := by dsimp [c₁]; positivity
        calc c₁ * r ≤ c₁ * (δTilde (k + 1) / (4 * c₁)) :=
              mul_le_mul_of_nonneg_left h1 hc1_pos.le
          _ = δTilde (k + 1) / 4 := by field_simp [hc1_pos.ne']
      calc c₁ * r ^ d ≤ c₁ * r := mul_le_mul_of_nonneg_left hr_pow_le_r (by dsimp [c₁]; positivity)
        _ ≤ δTilde (k + 1) / 4 := h2
        _ < δTilde (k + 1) / 2 := by linarith [hδT_pos (k + 1)]
    have hc1_rd_quarter : c₁ * r ^ d < 1 / 4 := by
      have h1 : r ≤ 1 / (8 * c₁) := (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      have h2 : c₁ * r ≤ 1 / 8 := by
        have hc1_pos : 0 < c₁ := by dsimp [c₁]; positivity
        calc c₁ * r ≤ c₁ * (1 / (8 * c₁)) := mul_le_mul_of_nonneg_left h1 hc1_pos.le
          _ = 1 / 8 := by field_simp [hc1_pos.ne']
      calc c₁ * r ^ d ≤ c₁ * r := mul_le_mul_of_nonneg_left hr_pow_le_r (by dsimp [c₁]; positivity)
        _ ≤ 1 / 8 := h2
        _ < 1 / 4 := by norm_num
    have hc1_rd_c2 : c₁ * r ^ d < c₂ * r ^ (d - 1) := by
      have h1 : r ≤ c₂ / (2 * c₁) := (min_le_right _ _).trans (min_le_left _ _)
      have hc1_pos : 0 < c₁ := by dsimp [c₁]; positivity
      have hc2_pos : 0 < c₂ := by dsimp [c₂]; positivity
      have h2 : c₁ * r < c₂ := by
        calc c₁ * r ≤ c₁ * (c₂ / (2 * c₁)) := mul_le_mul_of_nonneg_left h1 hc1_pos.le
          _ = c₂ / 2 := by field_simp [hc1_pos.ne']
          _ < c₂ := half_lt_self hc2_pos
      calc c₁ * r ^ d = (c₁ * r) * r ^ (d - 1) := by rw [hr_d_pow_decomp]; ring
        _ < c₂ * r ^ (d - 1) := mul_lt_mul_of_pos_right h2 (pow_pos hr_pos (d - 1))
    let δ_k : ℝ := min δ_max (min (c₂ * r ^ (d - 1)) (min (δTilde (k + 1) / 2) (1 / 4)))
    have hδk_pos : 0 < δ_k :=
      lt_min hδ_max_pos (lt_min (by dsimp [c₂]; positivity)
        (lt_min (half_pos (hδT_pos (k + 1))) (by norm_num)))
    have hδk_lt1 : δ_k < 1 / 3 := by
      have h1 : δ_k ≤ 1 / 4 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    have hδk_ltT : δ_k < δTilde (k + 1) := by
      have h1 : δ_k ≤ δTilde (k + 1) / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith [hδT_pos (k + 1)]
    have hc1_rd_lt_δk : c₁ * r ^ d < δ_k :=
      lt_min hc1_rd_δmax (lt_min hc1_rd_c2 (lt_min hc1_rd_δT hc1_rd_quarter))
    have hRk_lt1 : R_k < 1 / 3 := by
      have hRk_le_c1 : R_k ≤ c₁ * r ^ d := by dsimp [R_k, c₀, c₁]; nlinarith [pow_pos hr_pos d]
      exact hRk_le_c1.trans_lt (hc1_rd_quarter.trans (by norm_num))
    have hΔ₁_sub_D : closedBall (φ w_k) R_k ⊆ closedBall (f^[m] z₀) δ_k := by
      apply closedBall_subset_closedBall'
      have h1 : R_k + ‖φ w_k - f^[m] z₀‖ ≤ c₁ * r ^ d := by
        dsimp [R_k, c₀, c₁]
        linarith [hφ_wk_bounds.2]
      rw [dist_eq_norm]
      exact h1.trans hc1_rd_lt_δk.le
    have hΔ₂_sub_D : closedBall (φ wTilde_k) R_k ⊆ closedBall (f^[m] z₀) δ_k := by
      apply closedBall_subset_closedBall'
      have h1 : R_k + ‖φ wTilde_k - f^[m] z₀‖ ≤ c₁ * r ^ d := by
        dsimp [R_k, c₀, c₁]
        linarith [hφ_wTk_hi]
      rw [dist_eq_norm]
      exact h1.trans hc1_rd_lt_δk.le
    have hΔ₁_sub_rf : closedBall (φ w_k) R_k ⊆ ball (f^[m] z₀) rf := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball_iff_norm]
      have htri : ‖z - f^[m] z₀‖ ≤ ‖z - φ w_k‖ + ‖φ w_k - f^[m] z₀‖ := by
        simpa using norm_add_le (z - φ w_k) (φ w_k - f^[m] z₀)
      have hle : ‖z - f^[m] z₀‖ ≤ c₁ * r ^ d := by
        dsimp [R_k, c₀, c₁] at hz ⊢
        linarith [hφ_wk_bounds.2]
      exact hle.trans_lt hc1_rd_rf
    have hΔ₂_sub_rf : closedBall (φ wTilde_k) R_k ⊆ ball (f^[m] z₀) rf := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball_iff_norm]
      have htri : ‖z - f^[m] z₀‖ ≤ ‖z - φ wTilde_k‖ + ‖φ wTilde_k - f^[m] z₀‖ := by
        simpa using norm_add_le (z - φ wTilde_k) (φ wTilde_k - f^[m] z₀)
      have hle : ‖z - f^[m] z₀‖ ≤ c₁ * r ^ d := by
        dsimp [R_k, c₀, c₁] at hz ⊢
        linarith [hφ_wTk_hi]
      exact hle.trans_lt hc1_rd_rf
    have hdisj_Δ : Disjoint (closedBall (φ w_k) R_k) (closedBall (φ wTilde_k) R_k) := by
      rw [disjoint_closedBall_closedBall_iff hRk_pos.le hRk_pos.le, dist_eq_norm]
      have htri : ‖φ w_k - f^[m] z₀‖ ≤ ‖φ w_k - φ wTilde_k‖ + ‖φ wTilde_k - f^[m] z₀‖ := by
        simpa using norm_add_le (φ w_k - φ wTilde_k) (φ wTilde_k - f^[m] z₀)
      have hsep_ge : (3 * a / 8) * r ^ d ≤ ‖φ w_k - φ wTilde_k‖ := by
        linarith [hφ_wk_bounds.1, hφ_wTk_hi]
      have hsum_R : R_k + R_k = (a / 4) * r ^ d := by dsimp [R_k, c₀]; ring
      have ha_rd : 0 < a * r ^ d := mul_pos ha_pos (pow_pos hr_pos d)
      linarith
    have hf_osc : ∀ z z' : ℂ,
        ((z ∈ closedBall (φ w_k) R_k ∧ z' ∈ closedBall (φ w_k) R_k) ∨
          (z ∈ closedBall (φ wTilde_k) R_k ∧ z' ∈ closedBall (φ wTilde_k) R_k)) →
        ‖f z - f z'‖ < 1 / 3 := fun z z' hmem ↦ by
      have hz_rf : z ∈ ball (f^[m] z₀) rf := by
        rcases hmem with ⟨hz, _⟩ | ⟨hz, _⟩
        · exact hΔ₁_sub_rf hz
        · exact hΔ₂_sub_rf hz
      have hz'_rf : z' ∈ ball (f^[m] z₀) rf := by
        rcases hmem with ⟨_, hz'⟩ | ⟨_, hz'⟩
        · exact hΔ₁_sub_rf hz'
        · exact hΔ₂_sub_rf hz'
      have h1 : ‖f z - f (f^[m] z₀)‖ < 1 / 6 := by simpa [dist_eq_norm] using hrf hz_rf
      have h2 : ‖f z' - f (f^[m] z₀)‖ < 1 / 6 := by simpa [dist_eq_norm] using hrf hz'_rf
      have htri := norm_add_le (f z - f (f^[m] z₀)) (f (f^[m] z₀) - f z')
      rw [norm_sub_rev (f (f^[m] z₀)) (f z')] at htri
      have heq : (f z - f (f^[m] z₀)) + (f (f^[m] z₀) - f z') = f z - f z' := by ring
      rw [heq] at htri
      linarith
    let δseq : ℕ → ℝ := fun j ↦
      if hj : j ≤ k + 1 then (if hjk : j ≤ k then (s.1 j hjk).δ else δ_k) else δTilde j
    let δseqAux : ℕ → ℝ := fun j ↦
      if hj : j ≤ k + 1 then (if hjk : j ≤ k then (s.1 j hjk).δ else δ_k) else δTilde j / 2
    have hδseq_eq : geomH f z₀ n δseq (k + 1) = geomH f z₀ n δseqAux (k + 1) := by
      simp [δseq, δseqAux]
    have hδseqAux_pos : ∀ j, 0 < δseqAux j := fun j ↦ by
      dsimp [δseqAux]
      split_ifs with h1 h2
      · exact (s.1 j h2).hδ_pos
      · exact hδk_pos
      · exact half_pos (hδT_pos j)
    have hδseqAux_lt : ∀ j, δseqAux j < δTilde j := fun j ↦ by
      dsimp [δseqAux]
      split_ifs with h1 h2
      · exact (s.1 j h2).hδ_lt
      · have heq : j = k + 1 := by omega
        subst heq
        exact hδk_ltT
      · exact half_lt_self (hδT_pos j)
    have hrad_sub_H : closedBall (0 : ℂ) rad_min ⊆ closedBall 0 (‖f^[m] z₀‖ - 2 * δ_k) := by
      apply closedBall_subset_closedBall
      linarith
    have hpert_ok : ∀ hTilde : ℂ → ℂ, Differentiable ℂ hTilde →
        (∀ z ∈ closedBall 0 (‖f^[m] z₀‖ - 2 * δ_k), ‖prev.h z - hTilde z‖ < δ_k) →
        ‖φ w_k - projZ ((linearSkewProduct f g hTilde)^[m] !₂[z₀, w_k])‖ < R_k ∧
        ‖φ wTilde_k - projZ ((linearSkewProduct f g hTilde)^[m] !₂[z₀, wTilde_k])‖ < R_k := by
      intro hTilde _ hclose
      have hclose_rad : ∀ z ∈ closedBall (0 : ℂ) rad_min, ‖hTilde z - prev.h z‖ ≤ δ_k := by
        intro z hz
        rw [norm_sub_rev]
        exact (hclose z (hrad_sub_H hz)).le
      have hδk_le_max : δ_k ≤ δ_max := min_le_left _ _
      have hwk_le_rw : ‖w_k‖ ≤ r_w := (hwk_lt_top.trans_le ((min_le_left _ _).trans
        (min_le_right _ _))).le
      have hwTk_le_rw : ‖wTilde_k‖ ≤ r_w := (hwTk_lt_top.trans_le ((min_le_left _ _).trans
        (min_le_right _ _))).le
      have hb1 := hpert_bound w_k hwk_le_rw δ_k hδk_pos.le hδk_le_max hTilde hclose_rad
        m (le_refl _)
      have hb2 := hpert_bound wTilde_k hwTk_le_rw δ_k hδk_pos.le hδk_le_max hTilde hclose_rad
        m (le_refl _)
      have hδk_c2 : δ_k ≤ c₂ * r ^ (d - 1) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hC_wk : C_pert * ‖w_k‖ * δ_k < R_k := by
        rw [hwk_norm_eq]
        calc C_pert * r * δ_k ≤ C_pert * r * (c₂ * r ^ (d - 1)) := by gcongr
          _ = (C_pert * c₂) * (r * r ^ (d - 1)) := by ring
          _ = (a / 16) * r ^ d := by
              rw [← hr_d_pow_decomp]
              dsimp [c₂]
              field_simp [hC_pert_pos.ne']
          _ < (a / 8) * r ^ d := by
              have : 0 < a * r ^ d := mul_pos ha_pos (pow_pos hr_pos d)
              linarith
      have hC_wTk : C_pert * ‖wTilde_k‖ * δ_k < R_k := by
        have hle_wk : ‖wTilde_k‖ ≤ ‖w_k‖ := by rw [hwTk_norm_eq, hwk_norm_eq]; linarith
        calc C_pert * ‖wTilde_k‖ * δ_k ≤ C_pert * ‖w_k‖ * δ_k := by gcongr
          _ < R_k := hC_wk
      rw [norm_sub_rev] at hb1 hb2
      exact ⟨hb1.trans_lt hC_wk, hb2.trans_lt hC_wTk⟩
    let H_set : Set ℂ := closedBall 0 (‖f^[m] z₀‖ - 2 * δ_k)
    let Δ_set : Set ℂ := closedBall (φ w_k) R_k
    let ΔT_set : Set ℂ := closedBall (φ wTilde_k) R_k
    have hH_set_eq : H_set = geomH f z₀ n δseq (k + 1) := by
      simp [H_set, δseq, m]
    have hH_cpt : IsCompact H_set := isCompact_closedBall _ _
    have hΔ_cpt : IsCompact Δ_set := isCompact_closedBall _ _
    have hΔT_cpt : IsCompact ΔT_set := isCompact_closedBall _ _
    have hH_conn : IsConnected H_setᶜ := isConnected_compl_closedBall_complex _ _
    have hΔ_conn : IsConnected Δ_setᶜ := isConnected_compl_closedBall_complex _ _
    have hΔT_conn : IsConnected ΔT_setᶜ := isConnected_compl_closedBall_complex _ _
    have hH_Δ : Disjoint H_set Δ_set := by
      have hdisj_HD := geomH_disjoint_geomD (f := f) (z₀ := z₀) (n := n) (δTilde := δTilde)
        (δ := δseqAux) hδseqAux_pos hδseqAux_lt hδT_anti hδT_succ (j := k + 1) (k := k + 1)
        (le_refl _)
      rw [← hδseq_eq, ← hH_set_eq] at hdisj_HD
      exact hdisj_HD.mono_right (by
        have hde : δseqAux (k + 1) = δ_k := by simp [δseqAux]
        simpa [hde, Δ_set] using hΔ₁_sub_D)
    have hH_ΔT : Disjoint H_set ΔT_set := by
      have hdisj_HD := geomH_disjoint_geomD (f := f) (z₀ := z₀) (n := n) (δTilde := δTilde)
        (δ := δseqAux) hδseqAux_pos hδseqAux_lt hδT_anti hδT_succ (j := k + 1) (k := k + 1)
        (le_refl _)
      rw [← hδseq_eq, ← hH_set_eq] at hdisj_HD
      exact hdisj_HD.mono_right (by
        have hde : δseqAux (k + 1) = δ_k := by simp [δseqAux]
        simpa [hde, ΔT_set] using hΔ₂_sub_D)
    have hΔ_ΔT : Disjoint Δ_set ΔT_set := hdisj_Δ
    let c_w : ℂ := -(g^[m] w_k)⁻¹ * (f (φ w_k) - (((k + 1 : ℕ) : ℂ) + 1))
    let c_wT : ℂ := -(g^[m] wTilde_k)⁻¹ * f (φ wTilde_k)
    let inf_δ : ℝ := (Finset.range ((k + 1) + 1)).inf' Finset.nonempty_range_add_one δseq
    have hinf_δ_pos : 0 < inf_δ := by
      dsimp [inf_δ]
      rw [Finset.lt_inf'_iff]
      intro i hi
      dsimp [δseq]
      split_ifs with h1 h2
      · exact (s.1 i h2).hδ_pos
      · exact hδk_pos
      · exact hδT_pos i
    let ε_runge : ℝ := min ((1 / 2 : ℝ) ^ ((k + 1) + 1) * inf_δ) (1 / 3)
    have hε_runge_pos : 0 < ε_runge := lt_min (by positivity) (by norm_num)
    obtain ⟨hstar, hhstar_diff, _, h1_ε, h2_ε, h3_ε⟩ :=
      runge_entire_approx_three hH_cpt hΔ_cpt hΔT_cpt hH_conn hΔ_conn hΔT_conn
        hH_Δ hH_ΔT hΔ_ΔT isOpen_univ isOpen_univ isOpen_univ
        (subset_univ _) (subset_univ _) (subset_univ _)
        (prev.hh_diff.differentiableOn) (differentiableOn_const c_w) (differentiableOn_const c_wT)
        hε_runge_pos
    obtain ⟨h_k, hhk_diff, hhk_nc, hhk_H, hhk_Δ, hhk_ΔT, hφk_nc⟩ :=
      perturb_step_to_nonconstant hf hg hg_nc hg0 hinj hm_succ_pos hε_runge_pos
        hH_cpt hΔ_cpt hΔT_cpt (Or.inr (Or.inl ⟨φ w_k, mem_closedBall_self hRk_pos.le⟩))
        prev.hh_diff.continuous.continuousOn continuousOn_const continuousOn_const
        hhstar_diff h1_ε h2_ε h3_ε
    refine ⟨⟨h_k, hhk_diff, hhk_nc, hφk_nc, w_k, wTilde_k, R_k, δ_k,
      hwk_ne, hwTk_ne, hRk_pos, hRk_lt1, hδk_pos, hδk_lt1, hδk_ltT⟩, ?_⟩
    refine ⟨hwk_norm_k, hwTk_norm_k, fun j hj ↦ ⟨hwk_g j hj, hwTk_g j hj⟩, hwk_gm, hwTk_gm,
      hΔ₁_sub_D, hΔ₂_sub_D, hdisj_Δ, ?_, ?_, ?_, hpert_ok, hf_osc⟩
    · intro z hz
      have hsub := hhk_H z hz
      exact hsub.trans_le (min_le_left _ _)
    · intro z hz
      have hsub := hhk_Δ z hz
      have h_eq : h_k z + (g^[m] w_k)⁻¹ * (f (φ w_k) - (((k + 1 : ℕ) : ℂ) + 1)) =
          h_k z - c_w := by
        dsimp [c_w]
        ring
      rw [h_eq]
      exact hsub.trans_le (min_le_right _ _)
    · intro z hz
      have hsub := hhk_ΔT z hz
      have h_eq : h_k z + (g^[m] wTilde_k)⁻¹ * f (φ wTilde_k) = h_k z - c_wT := by
        dsimp [c_wT]
        ring
      rw [h_eq]
      exact hsub.trans_le (min_le_right _ _)
  let stepFun : ∀ k : ℕ, StepData k → StepData (k + 1) := fun k s ↦
    let ex := hnext k s
    let cur := ex.choose
    let hcur := ex.choose_spec
    let p' : (i : ℕ) → i ≤ k + 1 → InductiveState f g z₀ n δTilde i := fun i hi ↦
      if hik : i ≤ k then s.1 i hik else (by
        have heq : i = k + 1 := by omega
        subst heq
        exact cur)
    ⟨p', fun i hi hik ↦ by
      by_cases hik0 : i ≤ k
      · have hprev_eq : p' (i - 1) (by omega) = s.1 (i - 1) (by omega) := by
          dsimp [p']; rw [dite_eq_left (by omega)]
        have hcur_eq : p' i hik = s.1 i hik0 := by
          dsimp [p']; rw [dite_eq_left hik0]
        have hδ_eq : (fun j ↦ if hj : j ≤ i then (p' j (hj.trans hik)).δ else δTilde j) =
            fun j ↦ if hj : j ≤ i then (s.1 j (hj.trans hik0)).δ else δTilde j := by
          funext j
          split_ifs with hj
          · dsimp [p']; rw [dite_eq_left (hj.trans hik0)]
          · rfl
        have hs := s.2 i hi hik0
        dsimp only at hs ⊢
        rw [hprev_eq, hcur_eq, hδ_eq]
        exact hs
      · have heq : i = k + 1 := by omega
        subst heq
        have hprev_eq : p' ((k + 1) - 1) (by omega) = s.1 k (le_refl k) := by
          dsimp [p']; rw [dite_eq_left (by omega)]
        have hcur_eq : p' (k + 1) hik = cur := by
          dsimp [p']; rw [dite_eq_right (by omega)]
        have hδ_eq : (fun j ↦ if hj : j ≤ k + 1 then (p' j (hj.trans hik)).δ else δTilde j) =
            fun j ↦ if hj : j ≤ k + 1 then (if hjk : j ≤ k then (s.1 j hjk).δ else cur.δ)
              else δTilde j := by
          funext j
          split_ifs with hj hjk
          · dsimp [p']; rw [dite_eq_left hjk]
          · have hjk' : j = k + 1 := by omega
            subst hjk'
            dsimp [p']; rw [dite_eq_right hjk]
          · rfl
        dsimp only at hcur ⊢
        rw [hprev_eq, hcur_eq, hδ_eq]
        exact hcur⟩
  let sBase : StepData 0 :=
    ⟨fun i hi ↦ (by
      have heq : i = 0 := Nat.le_zero.mp hi
      subst heq
      exact s₀),
    fun i hi hik ↦ by exfalso; omega⟩
  let seqData : ∀ k : ℕ, StepData k := fun k ↦ Nat.rec sBase stepFun k
  have hagree : ∀ (a b : ℕ) (ha : a ≤ b) (i : ℕ) (hia : i ≤ a),
      (seqData b).1 i (hia.trans ha) = (seqData a).1 i hia := by
    intro a b ha
    induction ha with
    | refl => intro i hia; rfl
    | @step b hab ih =>
      intro i hia
      change (stepFun b (seqData b)).1 i _ = (seqData a).1 i hia
      dsimp [stepFun]
      rw [dite_eq_left (hia.trans hab)]
      exact ih i hia
  let state : (k : ℕ) → InductiveState f g z₀ n δTilde k := fun k ↦ (seqData k).1 k (le_refl k)
  refine ⟨fun k ↦ (state k).h, fun k ↦ (state k).w, fun k ↦ (state k).wTilde,
    fun k ↦ (state k).R, fun k ↦ (state k).δ,
    fun k ↦ (state k).hh_diff, fun k ↦ (state k).hh_nc,
    fun k ↦ ⟨(state k).hw_ne, (state k).hwTilde_ne⟩,
    fun k ↦ ⟨(state k).hR_pos, (state k).hR_lt⟩,
    fun k ↦ ⟨(state k).hδ_pos, (state k).hδ_lt1, (state k).hδ_lt⟩, fun k hk ↦ ?_⟩
  have hprop := (seqData k).2 k hk (le_refl k)
  have hprev_eq : (seqData k).1 (k - 1) (by omega) = state (k - 1) :=
    hagree (k - 1) k (Nat.sub_le k 1) (k - 1) (le_refl _)
  have hinf_eq : (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun j ↦ if hj : j ≤ k then ((seqData k).1 j hj).δ else δTilde j) =
      (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ (state j).δ) := by
    refine Finset.inf'_congr Finset.nonempty_range_add_one rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [dite_eq_left hj_le]
    exact congrArg InductiveState.δ (hagree j k hj_le j (le_refl j))
  dsimp only at hprop
  rw [hprev_eq, hinf_eq] at hprop
  exact hprop

end InductiveConstruction

/-! ### Part 4: Counterexamples Witnessing the Nonconstancy Repair in Lemma 3.4 -/

section Lemma34Counterexamples

/-- **Base-case counterexample to $h_0 = \mathrm{id}_{\mathbb{C}}$ in Lemma 3.4**:
when $z_0 = 0$, $n_1 = 1$, $f = g = \mathrm{id}_{\mathbb{C}}$, and $h_0 = \mathrm{id}_{\mathbb{C}}$,
the map $w \mapsto \pi_z(F_{h_0}^{[1]}(0, w)) = 0 + w \cdot h_0(0) = 0$ is constant in $w$. -/
theorem projZ_linearSkewProduct_id_origin_eq_one :
    ∀ w : ℂ, projZ ((linearSkewProduct id id id)^[1] !₂[0, w]) = 0 := by
  intro w
  simp

/-- **Inductive-step counterexample to $h_{k-1}, g$ nonconstant alone in Lemma 3.4**:
for $f = g = \mathrm{id}_{\mathbb{C}}$, $h_1(z) = 1 - z$ (nonconstant entire), $z_0 = 1$, and
$n_2 = 2$, $w \mapsto \pi_z(F_{h_1}^{[2]}(1, w)) = 1$ is constant in $w$. -/
theorem projZ_linearSkewProduct_nonconstant_cancel_eq_two :
    let h₁ : ℂ → ℂ := fun z ↦ 1 - z
    (∃ a b : ℂ, h₁ a ≠ h₁ b) ∧
      ∀ w : ℂ, projZ ((linearSkewProduct id id h₁)^[2] !₂[1, w]) = 1 := by
  intro h₁
  refine ⟨⟨0, 1, by simp [h₁]⟩, fun w ↦ ?_⟩
  simp [Function.iterate_succ_apply', h₁]

end Lemma34Counterexamples

end Papers.arxiv_2603_26202
