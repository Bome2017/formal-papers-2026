module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Pan, Huilin Xie, Xianchao Xiu, Jiyuan
   Tao, "New Bounds for Exact Penalized Cardinality-Constrained Optimization with
   Pseudonormality Conditions", arXiv:2605.16687, https://arxiv.org/abs/2605.16687. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16687.ClassicalNLP.ConstraintQualifications

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Classical Pseudonormality: Multiplier-Limit Contradiction, Error Bound, and Abadie CQ

Formalizes Section 2.3 (`main.tex:609`) of `arXiv:2605.16687`:
- Multiplier-limit contradiction helper `false_of_penaltySubgrad_seq` under classical
  pseudonormality;
- Local error bound `IsClassicalPseudonormal.localErrorBound`
  $\mathrm{dist}(x, \Omega) \le C (\|g^+(x)\|_1 + \|h(x)\|_1)$ near $x^*$;
- Classical pseudonormality implies Abadie constraint qualification
  (`IsClassicalPseudonormal.hasAbadieCQ`, `main.tex:609`).

## Main declarations

- `false_of_penaltySubgrad_seq`: shared contradiction helper from approximate penalty subgradient
  sequences under `IsClassicalPseudonormal`.
- `IsClassicalPseudonormal.localErrorBound`: local metric error bound under pseudonormality.
- `IsClassicalPseudonormal.hasAbadieCQ`: pseudonormality implies Abadie CQ (`main.tex:609`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16687`), Section 2.3
(`main.tex:608-611`).
-/

public section

open Filter Set Finset
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2605_16687

/-! ### 1. Shared Pseudonormality Multiplier-Limit Contradiction Helper -/

section PseudonormalityImplications

/-- Shared contradiction helper: an approximate penalty-subgradient sequence converging to a
feasible pseudonormal point $x^*$ while remaining infeasible (`0 < constraintViolation g h (x k)`)
yields `False`. -/
theorem false_of_penaltySubgrad_seq {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_feas : xStar ∈ (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar)
    (hpseudo : IsClassicalPseudonormal g h xStar)
    {x grad_f : ℕ → EuclideanSpace ℝ (Fin n)} {tau : ℕ → ℝ}
    {alpha : ℕ → Fin m → ℝ} {beta : ℕ → Fin p → ℝ}
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hx_viol : ∀ k, 0 < constraintViolation g h (x k))
    (htau_pos : ∀ k, 0 < tau k)
    (hscale_lim : Tendsto (fun k ↦ (tau k)⁻¹ • grad_f k) atTop (𝓝 0))
    (ha : ∀ k i, 0 ≤ alpha k i ∧ alpha k i ≤ 1 ∧
      (0 < g i (x k) → alpha k i = 1) ∧ (g i (x k) < 0 → alpha k i = 0))
    (hb : ∀ k j, -1 ≤ beta k j ∧ beta k j ≤ 1 ∧
      (0 < h j (x k) → beta k j = 1) ∧ (h j (x k) < 0 → beta k j = -1))
    (hstat : ∀ k, 0 = grad_f k + tau k •
      (∑ i : Fin m, alpha k i • ∇ (g i) (x k) + ∑ j : Fin p, beta k j • ∇ (h j) (x k))) :
    False := by
  classical
  let delta : ℕ → ℝ := fun k ↦ (∑ i : Fin m, alpha k i) + (∑ j : Fin p, |beta k j|)
  have hdelta_ge_one : ∀ k : ℕ, 1 ≤ delta k := fun k ↦ by
    have hviol := hx_viol k
    rw [constraintViolation_def] at hviol
    by_cases hg_pos : ∃ i : Fin m, 0 < g i (x k)
    · obtain ⟨i₀, hi₀⟩ := hg_pos
      have ha1 : alpha k i₀ = 1 := (ha k i₀).2.2.1 hi₀
      have hsum_g : 1 ≤ ∑ i : Fin m, alpha k i := by
        rw [← ha1]
        exact Finset.single_le_sum (f := fun i : Fin m ↦ alpha k i)
          (fun i _ ↦ (ha k i).1) (Finset.mem_univ i₀)
      have hsum_h : 0 ≤ ∑ j : Fin p, |beta k j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp only [delta]; linarith
    · push Not at hg_pos
      have hg_sum0 : ∑ i : Fin m, max 0 (g i (x k)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ max_eq_left (hg_pos i)
      rw [hg_sum0, zero_add] at hviol
      obtain ⟨j₀, -, hj₀_ne_zero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hviol.ne'
      have hj₀_ne : h j₀ (x k) ≠ 0 := fun h0 ↦ hj₀_ne_zero (by simp [h0])
      have hb1 : |beta k j₀| = 1 := by
        rcases lt_or_gt_of_ne hj₀_ne with hneg | hpos
        · rw [(hb k j₀).2.2.2 hneg, abs_neg, abs_one]
        · rw [(hb k j₀).2.2.1 hpos, abs_one]
      have hsum_h : 1 ≤ ∑ j : Fin p, |beta k j| := by
        rw [← hb1]
        exact Finset.single_le_sum (f := fun j : Fin p ↦ |beta k j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)
      have hsum_g : 0 ≤ ∑ i : Fin m, alpha k i :=
        Finset.sum_nonneg fun i _ ↦ (ha k i).1
      dsimp only [delta]; linarith
  have hdelta_le : ∀ k : ℕ, delta k ≤ (m : ℝ) + (p : ℝ) := fun k ↦ by
    have hg_le : ∑ i : Fin m, alpha k i ≤ m := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (ha k i).2.1
    have hh_le : ∑ j : Fin p, |beta k j| ≤ p := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
        abs_le.mpr ⟨(hb k j).1, (hb k j).2.1⟩
    dsimp only [delta]; linarith
  let lamK : ℕ → Fin m → ℝ := fun k i ↦ alpha k i / delta k
  let muK : ℕ → Fin p → ℝ := fun k j ↦ beta k j / delta k
  let box : Set ((Fin m → ℝ) × (Fin p → ℝ)) :=
    (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.univ.pi fun _ : Fin p ↦ Set.Icc (-1 : ℝ) 1)
  have hbox_compact : IsCompact box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hpair_in_box : ∀ k : ℕ, (lamK k, muK k) ∈ box := fun k ↦ by
    have hd_pos : 0 < delta k := lt_of_lt_of_le zero_lt_one (hdelta_ge_one k)
    refine ⟨fun i _ ↦ ⟨div_nonneg (ha k i).1 hd_pos.le,
        div_le_one_of_le₀ ((ha k i).2.1.trans (hdelta_ge_one k)) hd_pos.le⟩,
      fun j _ ↦ ⟨(le_div_iff₀ hd_pos).mpr (by linarith [(hb k j).1, hdelta_ge_one k]),
        div_le_one_of_le₀ ((hb k j).2.1.trans (hdelta_ge_one k)) hd_pos.le⟩⟩
  obtain ⟨⟨lam, mu⟩, ⟨hlam_box, hmu_box⟩, ρ, hρ_mono, hpair_lim⟩ :=
    hbox_compact.tendsto_subseq hpair_in_box
  have hlam_lim : Tendsto (fun k ↦ lamK (ρ k)) atTop (𝓝 lam) :=
    continuous_fst.continuousAt.tendsto.comp hpair_lim
  have hmu_lim : Tendsto (fun k ↦ muK (ρ k)) atTop (𝓝 mu) :=
    continuous_snd.continuousAt.tendsto.comp hpair_lim
  have hlam_nonneg : ∀ i : Fin m, 0 ≤ lam i := fun i ↦ (hlam_box i (Set.mem_univ i)).1
  have hlam_compl : ∀ i : Fin m, i ∉ activeIneqSet g xStar → lam i = 0 := fun i hi ↦ by
    rw [mem_activeIneqSet_iff] at hi
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      isFeasible_toNonlinearProgram_iff] at hx_feas
    have hgi_neg : g i xStar < 0 := lt_of_le_of_ne (hx_feas.2 i) hi
    have hev_neg : ∀ᶠ k in atTop, g i (x (ρ k)) < 0 :=
      ((hg i).continuousAt.tendsto.comp (hx_lim.comp hρ_mono.tendsto_atTop)).eventually
        (Iio_mem_nhds hgi_neg)
    have hev_zero : ∀ᶠ k in atTop, lamK (ρ k) i = 0 :=
      hev_neg.mono fun k hk ↦ by simp [lamK, (ha (ρ k) i).2.2.2 hk]
    exact tendsto_nhds_unique
      ((continuous_apply i).continuousAt.tendsto.comp hlam_lim)
      (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
  have hgrad_g_cont : ∀ i : Fin m, ContinuousAt (∇ (g i)) xStar := fun i ↦
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.tendsto _).comp
      (by simpa using (hg i).fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) :
        ContDiffAt ℝ 0 (fderiv ℝ (g i)) xStar).continuousAt
  have hgrad_h_cont : ∀ j : Fin p, ContinuousAt (∇ (h j)) xStar := fun j ↦
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.tendsto _).comp
      (by simpa using (hh j).fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) :
        ContDiffAt ℝ 0 (fderiv ℝ (h j)) xStar).continuousAt
  have hcomb_lim : Tendsto
      (fun k ↦ ∑ i : Fin m, lamK (ρ k) i • ∇ (g i) (x (ρ k)) +
        ∑ j : Fin p, muK (ρ k) j • ∇ (h j) (x (ρ k)))
      atTop
      (𝓝 (∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar)) :=
    (tendsto_finset_sum_nhds Finset.univ fun i _ ↦
      ((continuous_apply i).continuousAt.tendsto.comp hlam_lim).smul
        ((hgrad_g_cont i).tendsto.comp (hx_lim.comp hρ_mono.tendsto_atTop))).add
    (tendsto_finset_sum_nhds Finset.univ fun j _ ↦
      ((continuous_apply j).continuousAt.tendsto.comp hmu_lim).smul
        ((hgrad_h_cont j).tendsto.comp (hx_lim.comp hρ_mono.tendsto_atTop)))
  have hcomb_zero_lim : Tendsto
      (fun k ↦ ∑ i : Fin m, lamK (ρ k) i • ∇ (g i) (x (ρ k)) +
        ∑ j : Fin p, muK (ρ k) j • ∇ (h j) (x (ρ k)))
      atTop (𝓝 0) := by
    have hgrad_sub_norm :
        Tendsto (fun k ↦ ‖-((tau (ρ k) * delta (ρ k))⁻¹ • grad_f (ρ k))‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((tendsto_zero_iff_norm_tendsto_zero.mp hscale_lim).comp hρ_mono.tendsto_atTop)
      have h1 : (tau (ρ k) * delta (ρ k))⁻¹ = (delta (ρ k))⁻¹ * (tau (ρ k))⁻¹ := by
        rw [mul_inv_rev, mul_comm]
      rw [norm_neg, h1, ← smul_smul, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (zero_le_one.trans (hdelta_ge_one (ρ k))))]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (inv_le_one_of_one_le₀ (hdelta_ge_one (ρ k)))
    have hgrad_sub_lim := tendsto_zero_iff_norm_tendsto_zero.mpr hgrad_sub_norm
    refine hgrad_sub_lim.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    have ht_pos : 0 < tau (ρ k) := htau_pos (ρ k)
    have h1 : tau (ρ k) •
        (∑ i : Fin m, alpha (ρ k) i • ∇ (g i) (x (ρ k)) +
         ∑ j : Fin p, beta (ρ k) j • ∇ (h j) (x (ρ k))) = -grad_f (ρ k) :=
      eq_neg_of_add_eq_zero_right (hstat (ρ k)).symm
    have h2 : ∑ i : Fin m, lamK (ρ k) i • ∇ (g i) (x (ρ k)) +
        ∑ j : Fin p, muK (ρ k) j • ∇ (h j) (x (ρ k)) =
        (delta (ρ k))⁻¹ •
          (∑ i : Fin m, alpha (ρ k) i • ∇ (g i) (x (ρ k)) +
           ∑ j : Fin p, beta (ρ k) j • ∇ (h j) (x (ρ k))) := by
      simp only [lamK, muK, div_eq_inv_mul, mul_smul, Finset.smul_sum, smul_add]
    calc -((tau (ρ k) * delta (ρ k))⁻¹ • grad_f (ρ k))
        = ((delta (ρ k))⁻¹ * (tau (ρ k))⁻¹) • (-grad_f (ρ k)) := by
          rw [mul_inv_rev, mul_comm, smul_neg]
      _ = (delta (ρ k))⁻¹ • ((tau (ρ k))⁻¹ • (tau (ρ k) •
            (∑ i : Fin m, alpha (ρ k) i • ∇ (g i) (x (ρ k)) +
             ∑ j : Fin p, beta (ρ k) j • ∇ (h j) (x (ρ k))))) := by
          rw [← h1, mul_smul]
      _ = ∑ i : Fin m, lamK (ρ k) i • ∇ (g i) (x (ρ k)) +
            ∑ j : Fin p, muK (ρ k) j • ∇ (h j) (x (ρ k)) := by
          rw [smul_smul (tau (ρ k))⁻¹, inv_mul_cancel₀ ht_pos.ne', one_smul, ← h2]
  have hstat_lim :
      -(∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar) = 0 := by
    rw [tendsto_nhds_unique hcomb_lim hcomb_zero_lim, neg_zero]
  have hmp_pos : (0 : ℝ) < (m : ℝ) + (p : ℝ) := by
    by_cases hmp0 : m = 0 ∧ p = 0
    · obtain ⟨hm0, hp0⟩ := hmp0
      have hviol := hx_viol 0; subst hm0; subst hp0
      rw [constraintViolation_def] at hviol; simp at hviol
    · rcases not_and_or.mp hmp0 with hm | hp
      · have : 0 < m := Nat.pos_of_ne_zero hm; positivity
      · have : 0 < p := Nat.pos_of_ne_zero hp; positivity
  have hpos_ev : ∀ᶠ k in atTop,
      0 < ∑ i : Fin m, lam i * g i (x (ρ k)) + ∑ j : Fin p, mu j * h j (x (ρ k)) := by
    have hg_bad : ∀ i : Fin m, lam i = 0 → ∀ᶠ k in atTop, g i (x (ρ k)) ≤ 0 := fun i hli0 ↦ by
      by_contra hnot_ev; rw [not_eventually] at hnot_ev
      have hfreq : ∃ᶠ k in atTop, (1 : ℝ) / ((m : ℝ) + (p : ℝ)) ≤ lamK (ρ k) i :=
        hnot_ev.mono fun k hk ↦ by
          have ha1 : alpha (ρ k) i = 1 := (ha (ρ k) i).2.2.1 (not_le.mp hk)
          have hd_pos : 0 < delta (ρ k) := lt_of_lt_of_le zero_lt_one (hdelta_ge_one (ρ k))
          dsimp only [lamK]; rw [ha1]
          exact div_le_div_of_nonneg_left zero_le_one hd_pos (hdelta_le (ρ k))
      have hge := le_of_tendsto_of_frequently_ge
        ((continuous_apply i).continuousAt.tendsto.comp hlam_lim) hfreq
      linarith [div_pos zero_lt_one hmp_pos]
    have hh_pos_bad : ∀ j : Fin p, mu j ≤ 0 → ∀ᶠ k in atTop, h j (x (ρ k)) ≤ 0 :=
      fun j hmj_le ↦ by
        by_contra hnot_ev; rw [not_eventually] at hnot_ev
        have hfreq : ∃ᶠ k in atTop, (1 : ℝ) / ((m : ℝ) + (p : ℝ)) ≤ muK (ρ k) j :=
          hnot_ev.mono fun k hk ↦ by
            have hb1 : beta (ρ k) j = 1 := (hb (ρ k) j).2.2.1 (not_le.mp hk)
            have hd_pos : 0 < delta (ρ k) := lt_of_lt_of_le zero_lt_one (hdelta_ge_one (ρ k))
            dsimp only [muK]; rw [hb1]
            exact div_le_div_of_nonneg_left zero_le_one hd_pos (hdelta_le (ρ k))
        have hge := le_of_tendsto_of_frequently_ge
          ((continuous_apply j).continuousAt.tendsto.comp hmu_lim) hfreq
        linarith [div_pos zero_lt_one hmp_pos]
    have hh_neg_bad : ∀ j : Fin p, 0 ≤ mu j → ∀ᶠ k in atTop, 0 ≤ h j (x (ρ k)) :=
      fun j hmj_ge ↦ by
        by_contra hnot_ev; rw [not_eventually] at hnot_ev
        have hfreq : ∃ᶠ k in atTop, muK (ρ k) j ≤ -((1 : ℝ) / ((m : ℝ) + (p : ℝ))) :=
          hnot_ev.mono fun k hk ↦ by
            have hb1 : beta (ρ k) j = -1 := (hb (ρ k) j).2.2.2 (not_le.mp hk)
            have hd_pos : 0 < delta (ρ k) := lt_of_lt_of_le zero_lt_one (hdelta_ge_one (ρ k))
            dsimp only [muK]; rw [hb1, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left zero_le_one hd_pos (hdelta_le (ρ k))
        have hle := le_of_tendsto_of_frequently_le
          ((continuous_apply j).continuousAt.tendsto.comp hmu_lim) hfreq
        linarith [div_pos zero_lt_one hmp_pos]
    have hg_pos_sign : ∀ i : Fin m, 0 < lam i →
        ∀ᶠ k in atTop, 0 ≤ g i (x (ρ k)) := fun i hli_pos ↦ by
      refine (((continuous_apply i).continuousAt.tendsto.comp hlam_lim).eventually
        (Ioi_mem_nhds hli_pos)).mono fun k hk ↦ ?_
      by_contra hneg
      have ha0 : alpha (ρ k) i = 0 := (ha (ρ k) i).2.2.2 (not_le.mp hneg)
      simp [lamK, ha0] at hk
    have hh_pos_sign : ∀ j : Fin p, 0 < mu j →
        ∀ᶠ k in atTop, 0 ≤ h j (x (ρ k)) := fun j hmj_pos ↦ by
      refine (((continuous_apply j).continuousAt.tendsto.comp hmu_lim).eventually
        (Ioi_mem_nhds hmj_pos)).mono fun k hk ↦ ?_
      by_contra hneg
      have hb0 : beta (ρ k) j = -1 := (hb (ρ k) j).2.2.2 (not_le.mp hneg)
      have hd_pos : 0 < delta (ρ k) := lt_of_lt_of_le zero_lt_one (hdelta_ge_one (ρ k))
      have hle : muK (ρ k) j < 0 := by
        dsimp only [muK]; rw [hb0]; exact div_neg_of_neg_of_pos (by norm_num) hd_pos
      dsimp only [Function.comp_apply] at hk; linarith
    have hh_neg_sign : ∀ j : Fin p, mu j < 0 →
        ∀ᶠ k in atTop, h j (x (ρ k)) ≤ 0 := fun j hmj_neg ↦ by
      refine (((continuous_apply j).continuousAt.tendsto.comp hmu_lim).eventually
        (Iio_mem_nhds hmj_neg)).mono fun k hk ↦ ?_
      by_contra hpos
      have hb1 : beta (ρ k) j = 1 := (hb (ρ k) j).2.2.1 (not_le.mp hpos)
      have hd_pos : 0 < delta (ρ k) := lt_of_lt_of_le zero_lt_one (hdelta_ge_one (ρ k))
      have hge : 0 < muK (ρ k) j := by
        dsimp only [muK]; rw [hb1]; exact div_pos zero_lt_one hd_pos
      dsimp only [Function.comp_apply] at hk; linarith
    have hfin_g : ∀ᶠ k in atTop, ∀ i : Fin m,
        (lam i = 0 → g i (x (ρ k)) ≤ 0) ∧ (0 < lam i → 0 ≤ g i (x (ρ k))) :=
      eventually_all.mpr fun i ↦
        (by by_cases h0 : lam i = 0
            · exact (hg_bad i h0).mono fun _ h _ ↦ h
            · exact Eventually.of_forall fun _ h' ↦ absurd h' h0 :
              ∀ᶠ k in atTop, lam i = 0 → g i (x (ρ k)) ≤ 0).and
        (by by_cases hp : 0 < lam i
            · exact (hg_pos_sign i hp).mono fun _ h _ ↦ h
            · exact Eventually.of_forall fun _ h' ↦ absurd h' hp :
              ∀ᶠ k in atTop, 0 < lam i → 0 ≤ g i (x (ρ k)))
    have hfin_h : ∀ᶠ k in atTop, ∀ j : Fin p,
        (mu j ≤ 0 → h j (x (ρ k)) ≤ 0) ∧ (0 ≤ mu j → 0 ≤ h j (x (ρ k))) ∧
        (0 < mu j → 0 ≤ h j (x (ρ k))) ∧ (mu j < 0 → h j (x (ρ k)) ≤ 0) :=
      eventually_all.mpr fun j ↦
        (by by_cases hle : mu j ≤ 0
            · exact (hh_pos_bad j hle).mono fun _ h _ ↦ h
            · exact Eventually.of_forall fun _ h' ↦ absurd h' hle :
              ∀ᶠ k in atTop, mu j ≤ 0 → h j (x (ρ k)) ≤ 0).and <|
        (by by_cases hge : 0 ≤ mu j
            · exact (hh_neg_bad j hge).mono fun _ h _ ↦ h
            · exact Eventually.of_forall fun _ h' ↦ absurd h' hge :
              ∀ᶠ k in atTop, 0 ≤ mu j → 0 ≤ h j (x (ρ k))).and <|
        (by by_cases hp : 0 < mu j
            · exact (hh_pos_sign j hp).mono fun _ h _ ↦ h
            · exact Eventually.of_forall fun _ h' ↦ absurd h' hp :
              ∀ᶠ k in atTop, 0 < mu j → 0 ≤ h j (x (ρ k))).and
        (by by_cases hn : mu j < 0
            · exact (hh_neg_sign j hn).mono fun _ h _ ↦ h
            · exact Eventually.of_forall fun _ h' ↦ absurd h' hn :
              ∀ᶠ k in atTop, mu j < 0 → h j (x (ρ k)) ≤ 0)
    filter_upwards [hfin_g, hfin_h] with k hgk hhk
    have hviol := hx_viol (ρ k); rw [constraintViolation_def] at hviol
    have hg_nonneg : ∀ i : Fin m, 0 ≤ lam i * g i (x (ρ k)) := fun i ↦ by
      rcases eq_or_lt_of_le (hlam_nonneg i) with h0 | hp
      · rw [← h0, zero_mul]
      · exact mul_nonneg hp.le ((hgk i).2 hp)
    have hh_nonneg : ∀ j : Fin p, 0 ≤ mu j * h j (x (ρ k)) := fun j ↦ by
      rcases lt_trichotomy (mu j) 0 with hn | h0 | hp
      · exact mul_nonneg_of_nonpos_of_nonpos hn.le ((hhk j).2.2.2 hn)
      · rw [h0, zero_mul]
      · exact mul_nonneg hp.le ((hhk j).2.2.1 hp)
    by_cases hg_any : ∃ i : Fin m, 0 < max 0 (g i (x (ρ k)))
    · obtain ⟨i₀, hi₀⟩ := hg_any
      have hgi₀ : 0 < g i₀ (x (ρ k)) := by
        rcases lt_or_ge 0 (g i₀ (x (ρ k))) with hp | hn
        · exact hp
        · rw [max_eq_left hn] at hi₀; exact absurd hi₀ (lt_irrefl 0)
      have hli₀_pos : 0 < lam i₀ :=
        lt_of_le_of_ne (hlam_nonneg i₀) (Ne.symm fun h0 ↦ not_le.mpr hgi₀ ((hgk i₀).1 h0))
      have hsum_g_pos : 0 < ∑ i : Fin m, lam i * g i (x (ρ k)) :=
        Finset.sum_pos' (fun i _ ↦ hg_nonneg i) ⟨i₀, Finset.mem_univ i₀, mul_pos hli₀_pos hgi₀⟩
      linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hh_nonneg j]
    · push Not at hg_any
      have hg_sum0 : ∑ i : Fin m, max 0 (g i (x (ρ k))) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (hg_any i) (le_max_left 0 _)
      rw [hg_sum0, zero_add] at hviol
      obtain ⟨j₀, -, hj₀_ne_zero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hviol.ne'
      have hj₀_ne : h j₀ (x (ρ k)) ≠ 0 := fun h0 ↦ hj₀_ne_zero (by simp [h0])
      rcases lt_or_gt_of_ne hj₀_ne with hn | hp
      · have hmj₀_lt : mu j₀ < 0 := not_le.mp fun hge ↦ not_le.mpr hn ((hhk j₀).2.1 hge)
        have hsum_h_pos : 0 < ∑ j : Fin p, mu j * h j (x (ρ k)) :=
          Finset.sum_pos' (fun j _ ↦ hh_nonneg j)
            ⟨j₀, Finset.mem_univ j₀, mul_pos_of_neg_of_neg hmj₀_lt hn⟩
        linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hg_nonneg i]
      · have hmj₀_gt : 0 < mu j₀ := not_le.mp fun hle ↦ not_le.mpr hp ((hhk j₀).1 hle)
        have hsum_h_pos : 0 < ∑ j : Fin p, mu j * h j (x (ρ k)) :=
          Finset.sum_pos' (fun j _ ↦ hh_nonneg j)
            ⟨j₀, Finset.mem_univ j₀, mul_pos hmj₀_gt hp⟩
        linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hg_nonneg i]
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hpos_ev
  exact (isClassicalPseudonormal_def g h xStar).mp hpseudo
    ⟨lam, mu, fun k ↦ x (ρ (k + K₁)), hstat_lim, hlam_nonneg, hlam_compl,
    (hx_lim.comp hρ_mono.tendsto_atTop).comp (tendsto_add_atTop_nat K₁),
    fun k ↦ hK₁ (k + K₁) (Nat.le_add_left K₁ k)⟩

private lemma differentiableAt_sqrt_reg {n : ℕ} (c delta : ℝ) (hdelta : 0 < delta)
    (y x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦
      c * Real.sqrt (‖z - y‖ ^ 2 + delta ^ 2)) x := by
  have hpos : ‖x - y‖ ^ 2 + delta ^ 2 ≠ 0 := by positivity
  exact (((differentiableAt_norm_sq_sub y x).add (differentiableAt_const _)).sqrt hpos).const_mul c

private lemma grad_sqrt_reg {n : ℕ} {c delta : ℝ} (hdelta : 0 < delta)
    (y x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ c * Real.sqrt (‖z - y‖ ^ 2 + delta ^ 2)) x =
      (c / Real.sqrt (‖x - y‖ ^ 2 + delta ^ 2)) • (x - y) := by
  have hpos : 0 < ‖x - y‖ ^ 2 + delta ^ 2 := by positivity
  have hgrad_sq : HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ 2 + delta ^ 2)
      ((2 : ℝ) • (x - y)) x := by
    have h1 := ((differentiableAt_norm_sq_sub y x).hasGradientAt).add_const (delta ^ 2)
    rwa [gradient_norm_sq_sub] at h1
  have hfd := ((hgrad_sq.hasFDerivAt.sqrt hpos.ne').const_mul c).hasGradientAt.gradient
  change ∇ (fun z ↦ c * Real.sqrt (‖z - y‖ ^ 2 + delta ^ 2)) x = _ at hfd ⊢
  rw [hfd]
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (c • ((1 / (2 * Real.sqrt (‖x - y‖ ^ 2 + delta ^ 2))) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 : ℝ) • (x - y)))) =
      c • ((1 / (2 * Real.sqrt (‖x - y‖ ^ 2 + delta ^ 2))) • ((2 : ℝ) • (x - y))) := by
    simp [map_smul]
  rw [hdual, smul_smul, smul_smul]
  congr 1
  have hsq_pos : Real.sqrt (‖x - y‖ ^ 2 + delta ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp

/-- Local error bound under classical pseudonormality: if $x^* \in \Omega$ is pseudonormal, then
there exist $C > 0$ and $r > 0$ such that
$\mathrm{dist}(x, \Omega) \le C (\|g^+(x)\|_1 + \|h(x)\|_1)$ for all $x \in B(x^*, r)$. -/
theorem IsClassicalPseudonormal.localErrorBound {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar)
    (hpseudo : IsClassicalPseudonormal g h xStar) :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x ∈ Metric.ball xStar r,
      Metric.infDist x (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet ≤
        C * constraintViolation g h x := by
  classical
  set Ω := (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet
  have hg_ev : ∀ i : Fin m, ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ (g i) x ∧ ContinuousAt (g i) x :=
    fun i ↦ ((hg i).eventually (by norm_num)).mono fun _ hy ↦
      ⟨hy.differentiableAt one_ne_zero, hy.continuousAt⟩
  have hh_ev : ∀ j : Fin p, ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ (h j) x ∧ ContinuousAt (h j) x :=
    fun j ↦ ((hh j).eventually (by norm_num)).mono fun _ hy ↦
      ⟨hy.differentiableAt one_ne_zero, hy.continuousAt⟩
  have hall_ev : ∀ᶠ x in 𝓝 xStar,
      (∀ i, DifferentiableAt ℝ (g i) x ∧ ContinuousAt (g i) x) ∧
      (∀ j, DifferentiableAt ℝ (h j) x ∧ ContinuousAt (h j) x) :=
    (eventually_all.mpr hg_ev).and (eventually_all.mpr hh_ev)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hall_ev
  by_contra hnot
  push Not at hnot
  have hy_step : ∀ k : ℕ, ∃ y ∈ Metric.ball xStar (min (r₀ / 4) (1 / ((k : ℝ) + 1))),
      ((k : ℝ) + 1) * constraintViolation g h y < Metric.infDist y Ω := fun k ↦
    hnot ((k : ℝ) + 1) (by positivity) (min (r₀ / 4) (1 / ((k : ℝ) + 1)))
      (lt_min (by positivity) (by positivity))
  choose y hy_ball hy_viol_lt using hy_step
  have hy_not_mem : ∀ k : ℕ, y k ∉ Ω := fun k hyk ↦ by
    have hlt := hy_viol_lt k
    rw [Metric.infDist_zero_of_mem hyk,
      constraintViolation_eq_zero_iff_isFeasible (f := fun _ ↦ 0) |>.mpr hyk, mul_zero] at hlt
    exact (lt_irrefl (0 : ℝ)) hlt
  have hd_pos : ∀ k : ℕ, 0 < Metric.infDist (y k) Ω := fun k ↦ by
    by_contra hnot_pos
    have hinf0 : Metric.infDist (y k) Ω = 0 :=
      le_antisymm (not_lt.mp hnot_pos) Metric.infDist_nonneg
    have hy_clos : y k ∈ closure Ω := (Metric.mem_closure_iff_infDist_zero ⟨xStar, hx⟩).mpr hinf0
    obtain ⟨w, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp hy_clos
    have hy_cb : y k ∈ Metric.closedBall xStar r₀ :=
      Metric.ball_subset_closedBall
        (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) (hy_ball k))
    have hy_feas : y k ∈ Ω := by
      rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, isFeasible_toNonlinearProgram_iff]
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · have hhj := ((hball hy_cb).2 j).2.tendsto.comp hw_lim
        exact tendsto_nhds_unique hhj (tendsto_const_nhds.congr fun m ↦ by
          have hm := hw_mem m
          rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
            isFeasible_toNonlinearProgram_iff] at hm
          exact (hm.1 j).symm)
      · have hgi := ((hball hy_cb).1 i).2.tendsto.comp hw_lim
        exact le_of_tendsto hgi (Eventually.of_forall fun m ↦ by
          have hm := hw_mem m
          rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
            isFeasible_toNonlinearProgram_iff] at hm
          exact hm.2 i)
    exact hy_not_mem k hy_feas
  have hd_lt : ∀ k : ℕ, Metric.infDist (y k) Ω < min (r₀ / 4) (1 / ((k : ℝ) + 1)) := fun k ↦
    (Metric.infDist_le_dist_of_mem hx).trans_lt (Metric.mem_ball.mp (hy_ball k))
  let d : ℕ → ℝ := fun k ↦ Metric.infDist (y k) Ω
  let c : ℕ → ℝ := fun k ↦ (3 : ℝ) / ((k : ℝ) + 1)
  let delta : ℕ → ℝ := fun k ↦ d k / 8
  let fk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k z ↦ c k * Real.sqrt (‖z - y k‖ ^ 2 + delta k ^ 2)
  have hmin_step : ∀ k : ℕ, ∃ xk ∈ Metric.closedBall (y k) (d k / 2),
      IsMinOn (exactPenaltyObj (fk k) g h 1) (Metric.closedBall (y k) (d k / 2)) xk :=
    fun k ↦ by
      have hcb_sub : Metric.closedBall (y k) (d k / 2) ⊆ Metric.closedBall xStar r₀ := by
        intro z hz
        rw [Metric.mem_closedBall] at hz ⊢
        have hyx : dist (y k) xStar < r₀ / 4 :=
          (Metric.mem_ball.mp (hy_ball k)).trans_le (min_le_left _ _)
        have hdy : d k < r₀ / 4 := (hd_lt k).trans_le (min_le_left _ _)
        exact (dist_triangle z (y k) xStar).trans (by linarith)
      refine (isCompact_closedBall (y k) (d k / 2)).exists_isMinOn
        ⟨y k, Metric.mem_closedBall_self (by positivity [hd_pos k])⟩ fun z hz ↦ ?_
      have hz_props := hball (hcb_sub hz)
      have hcont_fk : ContinuousAt (fk k) z :=
        continuousAt_const.mul (Continuous.continuousAt (by fun_prop))
      have hcont_v : ContinuousAt (constraintViolation g h) z :=
        continuousAt_constraintViolation (fun i ↦ (hz_props.1 i).2) (fun j ↦ (hz_props.2 j).2)
      have heq_obj : exactPenaltyObj (fk k) g h 1 =
          fun w ↦ fk k w + 1 * constraintViolation g h w :=
        funext fun w ↦ exactPenaltyObj_def (fk k) g h 1 w
      rw [heq_obj]
      exact (hcont_fk.add (continuousAt_const.mul hcont_v)).continuousWithinAt
  choose xk hxk_ball hxk_min using hmin_step
  have hxk_open : ∀ k : ℕ, xk k ∈ Metric.ball (y k) (d k / 2) := fun k ↦ by
    rw [Metric.mem_ball]
    by_contra hge
    push Not at hge
    have hdp := hd_pos k
    have hy_val : exactPenaltyObj (fk k) g h 1 (y k) < c k * (d k / 2) := by
      have hy_viol : constraintViolation g h (y k) < d k / ((k : ℝ) + 1) := by
        have hlt := hy_viol_lt k
        rw [lt_div_iff₀' (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        exact hlt
      have hfk_y : fk k (y k) = c k * delta k := by
        simp only [fk, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
        rw [Real.sqrt_sq (by positivity)]
      rw [exactPenaltyObj_def, one_mul, hfk_y]
      have hratio_pos : 0 < d k / ((k : ℝ) + 1) := by positivity
      have hlhs_eq : c k * delta k = (3 / 8 : ℝ) * (d k / ((k : ℝ) + 1)) := by
        dsimp only [c, delta]; ring
      have hrhs_eq : c k * (d k / 2) = (3 / 2 : ℝ) * (d k / ((k : ℝ) + 1)) := by
        dsimp only [c]; ring
      rw [hlhs_eq, hrhs_eq]
      linarith
    have hxk_val : c k * (d k / 2) ≤ exactPenaltyObj (fk k) g h 1 (xk k) := by
      rw [exactPenaltyObj_def, one_mul]
      have hsqrt_ge : d k / 2 ≤ Real.sqrt (‖xk k - y k‖ ^ 2 + delta k ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        have h1 : (d k / 2) ^ 2 ≤ ‖xk k - y k‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by rwa [← dist_eq_norm]) 2
        linarith [sq_nonneg (delta k)]
      have hfk_ge : c k * (d k / 2) ≤ fk k (xk k) :=
        mul_le_mul_of_nonneg_left hsqrt_ge (by dsimp [c]; positivity)
      linarith [constraintViolation_nonneg g h (xk k)]
    have hle : exactPenaltyObj (fk k) g h 1 (xk k) ≤ exactPenaltyObj (fk k) g h 1 (y k) :=
      hxk_min k (Metric.mem_closedBall_self (by positivity [hd_pos k]))
    linarith
  have hxk_cb : ∀ k : ℕ, xk k ∈ Metric.closedBall xStar r₀ := fun k ↦ by
    rw [Metric.mem_closedBall]
    have hyx : dist (y k) xStar < r₀ / 4 :=
      (Metric.mem_ball.mp (hy_ball k)).trans_le (min_le_left _ _)
    have hdy : d k < r₀ / 4 := (hd_lt k).trans_le (min_le_left _ _)
    have hxy := Metric.mem_closedBall.mp (hxk_ball k)
    exact (dist_triangle (xk k) (y k) xStar).trans (by linarith)
  have hxk_not_mem : ∀ k : ℕ, xk k ∉ Ω := fun k hx_mem ↦ by
    have h1 : d k ≤ dist (y k) (xk k) := Metric.infDist_le_dist_of_mem hx_mem
    have h2 : dist (xk k) (y k) < d k / 2 := Metric.mem_ball.mp (hxk_open k)
    rw [dist_comm] at h2
    linarith [hd_pos k]
  have hxk_viol_pos : ∀ k : ℕ, 0 < constraintViolation g h (xk k) := fun k ↦
    lt_of_le_of_ne (constraintViolation_nonneg g h (xk k))
      (Ne.symm (mt (constraintViolation_eq_zero_iff_isFeasible (f := fun _ ↦ 0)).mp
        (hxk_not_mem k)))
  have hsubgrad_step : ∀ k : ℕ, ∃ (alpha : Fin m → ℝ) (beta : Fin p → ℝ),
      (∀ i, 0 ≤ alpha i ∧ alpha i ≤ 1 ∧
        (0 < g i (xk k) → alpha i = 1) ∧ (g i (xk k) < 0 → alpha i = 0)) ∧
      (∀ j, -1 ≤ beta j ∧ beta j ≤ 1 ∧
        (0 < h j (xk k) → beta j = 1) ∧ (h j (xk k) < 0 → beta j = -1)) ∧
      0 = ∇ (fk k) (xk k) + (1 : ℝ) •
        (∑ i : Fin m, alpha i • ∇ (g i) (xk k) + ∑ j : Fin p, beta j • ∇ (h j) (xk k)) :=
    fun k ↦ by
      have hx_props := hball (hxk_cb k)
      have hdiff_fk : DifferentiableAt ℝ (fk k) (xk k) :=
        differentiableAt_sqrt_reg (c k) (delta k) (by dsimp [delta]; positivity [hd_pos k])
          (y k) (xk k)
      have hloc : IsLocalMin (exactPenaltyObj (fk k) g h 1) (xk k) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hxk_open k)) fun _ hz ↦
          hxk_min k (Metric.ball_subset_closedBall hz)
      have hs := exists_isPenaltySubgrad_zero_of_isLocalMin zero_lt_one hdiff_fk
        (fun i ↦ (hx_props.1 i).1) (fun j ↦ (hx_props.2 j).1) hloc
      rwa [isPenaltySubgrad_def] at hs
  choose alpha beta halpha_prop hbeta_prop hstat_k using hsubgrad_step
  have hxk_lim : Tendsto xk atTop (𝓝 xStar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 / 2 : ℝ))
    have hyx : dist (y k) xStar < ((k : ℝ) + 1)⁻¹ := by
      rw [← one_div]
      exact (Metric.mem_ball.mp (hy_ball k)).trans_le (min_le_right _ _)
    have hdy : d k < ((k : ℝ) + 1)⁻¹ := by
      rw [← one_div]
      exact (hd_lt k).trans_le (min_le_right _ _)
    have hxy := Metric.mem_closedBall.mp (hxk_ball k)
    have htri := dist_triangle (xk k) (y k) xStar
    linarith
  have hgrad_lim : Tendsto (fun k ↦ ((1 : ℝ)⁻¹) • ∇ (fk k) (xk k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 : ℝ))
    rw [inv_one, one_smul]
    have hdp : 0 < delta k := by dsimp [delta]; positivity [hd_pos k]
    change ‖∇ (fun z ↦ c k * Real.sqrt (‖z - y k‖ ^ 2 + delta k ^ 2)) (xk k)‖ ≤ _
    rw [grad_sqrt_reg hdp (y k) (xk k), norm_smul, Real.norm_of_nonneg (by dsimp [c]; positivity)]
    have hsqrt_le : ‖xk k - y k‖ ≤ Real.sqrt (‖xk k - y k‖ ^ 2 + delta k ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have hsqrt_pos : 0 < Real.sqrt (‖xk k - y k‖ ^ 2 + delta k ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    calc (c k / Real.sqrt (‖xk k - y k‖ ^ 2 + delta k ^ 2)) * ‖xk k - y k‖
        = c k * (‖xk k - y k‖ / Real.sqrt (‖xk k - y k‖ ^ 2 + delta k ^ 2)) := by ring
      _ ≤ c k * 1 := mul_le_mul_of_nonneg_left ((div_le_one hsqrt_pos).mpr hsqrt_le)
            (by dsimp [c]; positivity)
      _ = 3 * ((k : ℝ) + 1)⁻¹ := by dsimp [c]; rw [mul_one, div_eq_mul_inv]
  exact false_of_penaltySubgrad_seq hx hg hh hpseudo hxk_lim hxk_viol_pos (fun _ ↦ zero_lt_one)
    hgrad_lim halpha_prop hbeta_prop hstat_k

/-- Classical pseudonormality implies the Abadie constraint qualification (`main.tex:609`). -/
theorem IsClassicalPseudonormal.hasAbadieCQ {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar)
    (hpseudo : IsClassicalPseudonormal g h xStar) :
    HasAbadieCQ g h xStar := by
  classical
  rw [hasAbadieCQ_def]
  refine Subset.antisymm ?_ ?_
  · have heqCon_eq : ∀ j, (toNonlinearProgram (fun _ ↦ 0) g h).eqCon j = h j := fun j ↦ by
      rw [toNonlinearProgram_def]
    have hineqCon_eq : ∀ i, (toNonlinearProgram (fun _ ↦ 0) g h).ineqCon i = fun y ↦ -g i y :=
      fun i ↦ by rw [toNonlinearProgram_def]
    have hsub :=
      Optimization.NonlinearProgram.tangentConeAt_feasibleSet_subset_linearizedFeasibleCone
        (toNonlinearProgram (fun _ ↦ 0) g h) hx
        (fun j ↦ (heqCon_eq j).symm ▸ (hh j).differentiableAt one_ne_zero)
        (fun i ↦ (hineqCon_eq i).symm ▸ ((hg i).neg).differentiableAt one_ne_zero)
    intro d hd
    have hd_lin := hsub hd
    rw [Optimization.NonlinearProgram.mem_linearizedFeasibleCone_iff] at hd_lin
    rw [mem_linearizedCone_iff]
    simp only [toNonlinearProgram_def, Optimization.NonlinearProgram.mem_activeSet_iff,
      neg_eq_zero, ← mem_activeIneqSet_iff] at hd_lin
    refine ⟨fun i hi ↦ ?_, fun j ↦ ?_⟩
    · have h1 := hd_lin.2 i hi
      change 0 ≤ (fderiv ℝ (-g i) xStar) d at h1
      rw [fderiv_neg, neg_apply, Left.nonneg_neg_iff] at h1
      simpa using h1
    · simpa using hd_lin.1 j
  · obtain ⟨C, hC, r, hr, hbound⟩ := hpseudo.localErrorBound hx hg hh
    set Ω := (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet
    intro d hd
    rw [mem_linearizedCone_iff] at hd
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let y : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ xStar + t k • d
    have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ by dsimp [t]; positivity
    have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hy_lim : Tendsto y atTop (𝓝 xStar) := by
      simpa using (tendsto_const_nhds (x := xStar)).add (ht_lim.smul tendsto_const_nhds)
    have hviol_little :
        Tendsto (fun k : ℕ ↦ (t k)⁻¹ * constraintViolation g h (y k)) atTop (𝓝 0) := by
      have hg_term : ∀ i : Fin m,
          Tendsto (fun k : ℕ ↦ (t k)⁻¹ * max 0 (g i (y k))) atTop (𝓝 0) := fun i ↦ by
        by_cases hi : i ∈ activeIneqSet g xStar
        · have hi0 : g i xStar = 0 := mem_activeIneqSet_iff.mp hi
          have hgi_diff : DifferentiableAt ℝ (g i) xStar := (hg i).differentiableAt one_ne_zero
          have hderiv : HasDerivAt (fun s : ℝ ↦ g i (xStar + s • d)) ⟪∇ (g i) xStar, d⟫_ℝ 0 := by
            have hcurve : HasDerivAt (fun s : ℝ ↦ xStar + s • d) d 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add xStar
            have hfg : HasFDerivAt (g i) (fderiv ℝ (g i) xStar) (xStar + (0 : ℝ) • d) := by
              simpa using hgi_diff.hasFDerivAt
            simpa [Function.comp_def] using hfg.comp_hasDerivAt (0 : ℝ) hcurve
          have hsl : Tendsto
              (fun k : ℕ ↦ (t k)⁻¹ * (g i (y k) - g i xStar) - ⟪∇ (g i) xStar, d⟫_ℝ)
              atTop (𝓝 0) := by
            have h0 := (hasDerivAt_iff_tendsto_slope.mp hderiv).comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
                (Eventually.of_forall fun k ↦ (ht_pos k).ne'))
            have h1 := h0.sub (tendsto_const_nhds (x := ⟪∇ (g i) xStar, d⟫_ℝ))
            rw [sub_self] at h1
            refine h1.congr' (Eventually.of_forall fun k ↦ ?_)
            simp only [Function.comp_apply, slope_def_field, zero_smul, add_zero, sub_zero,
              div_eq_inv_mul, y]
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun k ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hsl))
          rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (ht_pos k).le) (le_max_left 0 _)),
            Real.norm_eq_abs, hi0, sub_zero]
          have hgd : ⟪∇ (g i) xStar, d⟫_ℝ ≤ 0 := hd.1 i hi
          rcases le_or_gt (g i (y k)) 0 with hneg | hpos
          · rw [max_eq_left hneg, mul_zero]; exact abs_nonneg _
          · rw [max_eq_right hpos.le]
            exact (by linarith :
                (t k)⁻¹ * g i (y k) ≤ (t k)⁻¹ * g i (y k) - ⟪∇ (g i) xStar, d⟫_ℝ).trans
              (le_abs_self _)
        · rw [mem_activeIneqSet_iff] at hi
          rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
            isFeasible_toNonlinearProgram_iff] at hx
          have hgi_neg : g i xStar < 0 := lt_of_le_of_ne (hx.2 i) hi
          have hev_neg : ∀ᶠ k in atTop, g i (y k) < 0 :=
            ((hg i).continuousAt.tendsto.comp hy_lim).eventually (Iio_mem_nhds hgi_neg)
          refine tendsto_const_nhds.congr' (hev_neg.mono fun k hk ↦ ?_)
          dsimp only; rw [max_eq_left hk.le, mul_zero]
      have hh_term : ∀ j : Fin p, Tendsto (fun k : ℕ ↦ (t k)⁻¹ * |h j (y k)|) atTop (𝓝 0) :=
        fun j ↦ by
          rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
            isFeasible_toNonlinearProgram_iff] at hx
          have hj0 : h j xStar = 0 := hx.1 j
          have hhj_diff : DifferentiableAt ℝ (h j) xStar := (hh j).differentiableAt one_ne_zero
          have hfd0 : (fderiv ℝ (h j) xStar) d = 0 := by simpa using hd.2 j
          have hderiv : HasDerivAt (fun s : ℝ ↦ h j (xStar + s • d)) 0 0 := by
            have hcurve : HasDerivAt (fun s : ℝ ↦ xStar + s • d) d 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add xStar
            have hfh : HasFDerivAt (h j) (fderiv ℝ (h j) xStar) (xStar + (0 : ℝ) • d) := by
              simpa using hhj_diff.hasFDerivAt
            simpa [Function.comp_def, hfd0] using hfh.comp_hasDerivAt (0 : ℝ) hcurve
          have h0 := (hasDerivAt_iff_tendsto_slope.mp hderiv).comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
              (Eventually.of_forall fun k ↦ (ht_pos k).ne'))
          have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp h0
          refine hnorm.congr' (Eventually.of_forall fun k ↦ ?_)
          simp only [Function.comp_apply, slope_def_field, zero_smul, add_zero, hj0, sub_zero,
            div_eq_inv_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (ht_pos k)), y]
      have hsum : Tendsto (fun k : ℕ ↦ (t k)⁻¹ * constraintViolation g h (y k)) atTop (𝓝 0) := by
        have htot := (tendsto_finset_sum_nhds Finset.univ fun i _ ↦ hg_term i).add
          (tendsto_finset_sum_nhds Finset.univ fun j _ ↦ hh_term j)
        simp only [Finset.sum_const_zero, add_zero] at htot
        refine htot.congr' (Eventually.of_forall fun k ↦ ?_)
        dsimp only; rw [constraintViolation_def, mul_add, Finset.mul_sum, Finset.mul_sum]
      exact hsum
    have hw_ex : ∀ k : ℕ, ∃ w ∈ Ω,
        dist (y k) w < Metric.infDist (y k) Ω + t k / ((k : ℝ) + 1) := fun k ↦
      (Metric.infDist_lt_iff ⟨xStar, hx⟩).mp (lt_add_of_pos_right _ (by positivity [ht_pos k]))
    choose w hw_mem hw_dist using hw_ex
    let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ w k - xStar
    let cSeq : ℕ → ℝ≥0 := fun k ↦ ⟨(t k)⁻¹, (inv_nonneg.mpr (ht_pos k).le)⟩
    have hy_ball_ev : ∀ᶠ k in atTop, y k ∈ Metric.ball xStar r :=
      hy_lim.eventually (Metric.ball_mem_nhds xStar hr)
    have herr_lim : Tendsto (fun k : ℕ ↦ (t k)⁻¹ * dist (y k) (w k)) atTop (𝓝 0) := by
      have hub_tendsto :
          Tendsto (fun k : ℕ ↦ C * ((t k)⁻¹ * constraintViolation g h (y k)) + t k)
            atTop (𝓝 0) := by
        simpa using (hviol_little.const_mul C).add ht_lim
      refine squeeze_zero' (Eventually.of_forall fun k ↦ mul_nonneg (inv_nonneg.mpr (ht_pos k).le)
        dist_nonneg) ?_ hub_tendsto
      filter_upwards [hy_ball_ev] with k hyk
      have h1 : dist (y k) (w k) < C * constraintViolation g h (y k) + t k * t k := by
        have hb := hbound (y k) hyk
        have hdt : t k / ((k : ℝ) + 1) = t k * t k := by dsimp [t]; ring
        linarith [hw_dist k]
      calc (t k)⁻¹ * dist (y k) (w k)
          ≤ (t k)⁻¹ * (C * constraintViolation g h (y k) + t k * t k) :=
            mul_le_mul_of_nonneg_left h1.le (inv_nonneg.mpr (ht_pos k).le)
        _ = C * ((t k)⁻¹ * constraintViolation g h (y k)) + t k := by
            field_simp [(ht_pos k).ne']
    have hu_lim : Tendsto u atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdiff : Tendsto (fun k ↦ dist (y k) (w k)) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) (by simpa using herr_lim.mul ht_lim)
        rw [mul_comm, mul_inv_cancel_left₀ (ht_pos k).ne']
      have hsum_lim : Tendsto (fun k ↦ ‖y k - xStar‖ + dist (y k) (w k)) atTop (𝓝 0) := by
        have hy0 := tendsto_iff_norm_sub_tendsto_zero.mp hy_lim
        simpa using hy0.add hdiff
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_lim
      calc ‖u k‖ = ‖(y k - xStar) + (w k - y k)‖ := by dsimp [u]; congr 1; abel
        _ ≤ ‖y k - xStar‖ + ‖w k - y k‖ := norm_add_le _ _
        _ = ‖y k - xStar‖ + dist (y k) (w k) := by
            rw [norm_sub_rev (w k) (y k), ← dist_eq_norm (y k) (w k)]
    have hcu_lim : Tendsto (fun k ↦ cSeq k • u k) atTop (𝓝 d) := by
      have hdiff_zero : Tendsto (fun k ↦ cSeq k • u k - d) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine herr_lim.congr' (Eventually.of_forall fun k ↦ ?_)
        dsimp only
        have halg : cSeq k • u k - d = (t k)⁻¹ • (w k - y k) := by
          change (t k)⁻¹ • (w k - xStar) - d = (t k)⁻¹ • (w k - (xStar + t k • d))
          rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul]
          abel
        rw [halg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le),
          norm_sub_rev (w k) (y k), ← dist_eq_norm (y k) (w k)]
      simpa using hdiff_zero.add (tendsto_const_nhds (x := d))
    exact mem_tangentConeAt_of_seq atTop cSeq u hu_lim
      (Eventually.of_forall fun k ↦ by simpa [u] using hw_mem k) hcu_lim

end PseudonormalityImplications


end Papers.arxiv_2605_16687
