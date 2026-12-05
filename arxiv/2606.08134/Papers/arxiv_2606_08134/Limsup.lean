/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Abdilaziz Zoir Ugli
   Komilov, "Homogenization in fractional phase transitions at the critical scale",
   arXiv:2606.08134, https://arxiv.org/abs/2606.08134v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.FilterGamma
public import Papers.arxiv_2606_08134.SingleJumpRecovery

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Global Multi-Jump Recovery Profiles and the Γ-Limsup Inequality

Global recovery sequence construction across finitely many jump points in `BV((0, 1); {-1, 1})`,
strong `L²(0, 1)` convergence, buffered nonlocal interval-splitting additivity, prefix induction
for localized recovery energies, and the sequential and filter-indexed `Γ`-limsup inequalities for
the critical-scale fractional phase-transition functionals of Braides–Komilov
(`arXiv:2606.08134v1`, `arXiv:2606.08134`, Section 4.2, Theorem `\ref{sub-main}(ii)`).

## Main declarations

* `Papers.arxiv_2606_08134.jumpIsolationRadius`,
  `Papers.arxiv_2606_08134.jumpLeftSign`: canonical positive isolation radius `ρ(u) > 0` and
  local left-hand limit sign `s_left(u, t) ∈ {-1, 1}` at each jump `t ∈ S(u)`.
* `Papers.arxiv_2606_08134.recoveryProfileFun`,
  `Papers.arxiv_2606_08134.recoveryProfileLp`,
  `Papers.arxiv_2606_08134.tendsto_recoveryProfileLp`: multi-jump recovery profile pasting
  `singleJumpProfile` on isolated jump neighborhoods `(t - ρ, t + ρ)` into `binaryStepRep 0 1 u`,
  its `L²(0, 1)` lift, and strong `L²(0, 1)` convergence as `ε → 0⁺`.
* `Papers.arxiv_2606_08134.slobodeckijTransitionEnergyWeighted_split_buffered`,
  `Papers.arxiv_2606_08134.tendsto_criticalEnergyOn_split_buffered`: quantitative `O(1 / |log ε|)`
  cross-interaction bound across a cutpoint where the profile is locally constant.
* `Papers.arxiv_2606_08134.tendsto_criticalEnergyOn_recoveryProfileFun_prefix`,
  `Papers.arxiv_2606_08134.tendsto_criticalEnergy_recoveryProfileLp`: prefix induction identity
  `\eqref{induction argument}` and full recovery energy limit `F_ε(u_ε) → F(u)`.
* `Papers.arxiv_2606_08134.gamma_limsup_seq`,
  `Papers.arxiv_2606_08134.gamma_limsup_filter`,
  `Papers.arxiv_2606_08134.gamma_limsup_atTop`: sequential recovery (`Theorem \ref{sub-main}(ii)`)
  and filter-indexed `TauCeti.HasGammaLimsup` along `𝓝[>] 0` and `atTop`.

## Source correspondence

* `2026BK.tex`:
  * Section 4.2, Conclusion (`u_ε` construction, lines 1115–1122): `jumpIsolationRadius`,
    `jumpLeftSign`, `recoveryProfileFun`, `recoveryProfileLp`, `tendsto_recoveryProfileLp`.
  * Section 4.2, `\eqref{induction argument}` and `l = 1` specialization (lines 1123–1157):
    `slobodeckijTransitionEnergyWeighted_split_buffered`,
    `tendsto_criticalEnergyOn_recoveryProfileFun_prefix`,
    `tendsto_criticalEnergyFun_recoveryProfileFun`,
    `tendsto_criticalEnergy_recoveryProfileLp`.
  * Section 4, Theorem `\ref{sub-main}(ii)` (`Γ`-limsup): `gamma_limsup_seq`,
    `gamma_limsup_filter`, `gamma_limsup_atTop`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08134

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

/-! ### Isolation radius and local left-hand signs at jump points -/

section JumpIsolation

/-- Canonical positive isolation radius `ρ(u) > 0` separating every jump point
`t ∈ MeasureTheory.binaryJumpSet 0 1 u` from `{0, 1}` and from every other jump point by at
least `4 ρ(u)`. -/
def jumpIsolationRadius (u : ℝ → ℝ) : ℝ := by
  classical
  let S := MeasureTheory.binaryJumpSet 0 1 u
  exact (insert (1 / 8 : ℝ)
    (S.image (fun t ↦ min (t / 4) ((1 - t) / 4)) ∪
      S.offDiag.image (fun p ↦ |p.1 - p.2| / 4))).min' (Finset.insert_nonempty _ _)

theorem jumpIsolationRadius_def (u : ℝ → ℝ) :
    jumpIsolationRadius u = by
      classical
      let S := MeasureTheory.binaryJumpSet 0 1 u
      exact (insert (1 / 8 : ℝ)
        (S.image (fun t ↦ min (t / 4) ((1 - t) / 4)) ∪
          S.offDiag.image (fun p ↦ |p.1 - p.2| / 4))).min' (Finset.insert_nonempty _ _) := by
  rfl

theorem jumpIsolationRadius_pos (u : ℝ → ℝ) : 0 < jumpIsolationRadius u := by
  classical
  rw [jumpIsolationRadius_def, Finset.lt_min'_iff]
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx_union
  · norm_num
  · rcases Finset.mem_union.mp hx_union with hx_bd | hx_off
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx_bd
      have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 := MeasureTheory.binaryJumpSet_subset_Ioo 0 1 u ht
      exact lt_min (by linarith [ht_Ioo.1]) (by linarith [ht_Ioo.2])
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx_off
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)

theorem jumpIsolationRadius_le_one_eighth (u : ℝ → ℝ) : jumpIsolationRadius u ≤ 1 / 8 := by
  classical
  rw [jumpIsolationRadius_def]
  exact Finset.min'_le _ (1 / 8) (Finset.mem_insert_self _ _)

theorem jumpIsolationRadius_congr_ae {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v) :
    jumpIsolationRadius u = jumpIsolationRadius v := by
  classical
  rw [jumpIsolationRadius_def, jumpIsolationRadius_def]
  simp only [MeasureTheory.binaryJumpSet_congr_ae h]

theorem four_mul_jumpIsolationRadius_le_self {u : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ MeasureTheory.binaryJumpSet 0 1 u) :
    4 * jumpIsolationRadius u ≤ t ∧ t + 4 * jumpIsolationRadius u ≤ 1 := by
  classical
  have hle : jumpIsolationRadius u ≤ min (t / 4) ((1 - t) / 4) := by
    rw [jumpIsolationRadius_def]
    refine Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_))
    exact Finset.mem_image_of_mem _ ht
  exact ⟨by linarith [hle.trans (min_le_left _ _)],
    by linarith [hle.trans (min_le_right _ _)]⟩

theorem four_mul_jumpIsolationRadius_le_abs_sub {u : ℝ → ℝ} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ MeasureTheory.binaryJumpSet 0 1 u)
    (ht₂ : t₂ ∈ MeasureTheory.binaryJumpSet 0 1 u) (hne : t₁ ≠ t₂) :
    4 * jumpIsolationRadius u ≤ |t₁ - t₂| := by
  classical
  have hle : jumpIsolationRadius u ≤ |t₁ - t₂| / 4 := by
    rw [jumpIsolationRadius_def]
    refine Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_))
    exact Finset.mem_image.mpr ⟨(t₁, t₂), Finset.mem_offDiag.mpr ⟨ht₁, ht₂, hne⟩, rfl⟩
  linarith

theorem jump_nhds_two_subset_Ioo {u : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ MeasureTheory.binaryJumpSet 0 1 u) :
    Ioo (t - 2 * jumpIsolationRadius u) (t + 2 * jumpIsolationRadius u) ⊆ Ioo (0 : ℝ) 1 := by
  have hρ := jumpIsolationRadius_pos u
  have hbd := four_mul_jumpIsolationRadius_le_self ht
  exact Ioo_subset_Ioo (by linarith) (by linarith)

theorem jump_nhds_subset_Ioo {u : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ MeasureTheory.binaryJumpSet 0 1 u) :
    Ioo (t - jumpIsolationRadius u) (t + jumpIsolationRadius u) ⊆ Ioo (0 : ℝ) 1 := by
  have hρ := jumpIsolationRadius_pos u
  exact (Ioo_subset_Ioo (by linarith) (by linarith)).trans (jump_nhds_two_subset_Ioo ht)

theorem disjoint_jump_nhds_two {u : ℝ → ℝ} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ MeasureTheory.binaryJumpSet 0 1 u)
    (ht₂ : t₂ ∈ MeasureTheory.binaryJumpSet 0 1 u) (hne : t₁ ≠ t₂) :
    Disjoint (Ioo (t₁ - 2 * jumpIsolationRadius u) (t₁ + 2 * jumpIsolationRadius u))
      (Ioo (t₂ - 2 * jumpIsolationRadius u) (t₂ + 2 * jumpIsolationRadius u)) := by
  refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hsep := four_mul_jumpIsolationRadius_le_abs_sub ht₁ ht₂ hne
  have hlt : |t₁ - t₂| < 4 * jumpIsolationRadius u :=
    abs_lt.mpr ⟨by linarith [hx₁.2, hx₂.1], by linarith [hx₁.1, hx₂.2]⟩
  linarith

theorem disjoint_jump_nhds {u : ℝ → ℝ} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ MeasureTheory.binaryJumpSet 0 1 u)
    (ht₂ : t₂ ∈ MeasureTheory.binaryJumpSet 0 1 u) (hne : t₁ ≠ t₂) :
    Disjoint (Ioo (t₁ - jumpIsolationRadius u) (t₁ + jumpIsolationRadius u))
      (Ioo (t₂ - jumpIsolationRadius u) (t₂ + jumpIsolationRadius u)) := by
  have hρ := jumpIsolationRadius_pos u
  exact (disjoint_jump_nhds_two ht₁ ht₂ hne).mono
    (Ioo_subset_Ioo (by linarith) (by linarith))
    (Ioo_subset_Ioo (by linarith) (by linarith))

/-- Value `s_left(u, t) ∈ {-1, 1}` taken by `MeasureTheory.binaryStepRep 0 1 u` immediately to
the left of a jump point `t ∈ MeasureTheory.binaryJumpSet 0 1 u`. -/
def jumpLeftSign (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  MeasureTheory.binaryStepRep 0 1 u (t - jumpIsolationRadius u)

theorem jumpLeftSign_def (u : ℝ → ℝ) :
    jumpLeftSign u = fun t ↦ MeasureTheory.binaryStepRep 0 1 u (t - jumpIsolationRadius u) := by
  rfl

@[simp]
theorem jumpLeftSign_apply (u : ℝ → ℝ) (t : ℝ) :
    jumpLeftSign u t = MeasureTheory.binaryStepRep 0 1 u (t - jumpIsolationRadius u) := by
  rfl

theorem jumpLeftSign_spec {u : ℝ → ℝ} (hu : MeasureTheory.MemBinaryBV 0 1 u) {t : ℝ}
    (ht : t ∈ MeasureTheory.binaryJumpSet 0 1 u) :
    (jumpLeftSign u t = -1 ∨ jumpLeftSign u t = 1) ∧
      (∀ x ∈ Ioo (t - 2 * jumpIsolationRadius u) t,
        MeasureTheory.binaryStepRep 0 1 u x = jumpLeftSign u t) ∧
      (∀ x ∈ Ico t (t + 2 * jumpIsolationRadius u),
        MeasureTheory.binaryStepRep 0 1 u x = -jumpLeftSign u t) := by
  have hρ := jumpIsolationRadius_pos u
  have hbd := four_mul_jumpIsolationRadius_le_self ht
  have hiso : ∀ t' ∈ MeasureTheory.binaryJumpSet 0 1 u,
      t' ∈ Ioo (t - 2 * jumpIsolationRadius u) (t + 2 * jumpIsolationRadius u) → t' = t := by
    intro t' ht' hmem
    by_contra hne
    have hsep := four_mul_jumpIsolationRadius_le_abs_sub ht' ht hne
    have hlt : |t' - t| < 2 * jumpIsolationRadius u :=
      abs_lt.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    linarith
  obtain ⟨s, hs, hleft, hright⟩ := MeasureTheory.exists_binaryStepRep_jump_local zero_lt_one hu ht
    (by positivity : 0 < 2 * jumpIsolationRadius u) (by linarith) (by linarith) hiso
  have hs_eq : jumpLeftSign u t = s := by
    rw [jumpLeftSign_apply]
    exact hleft (t - jumpIsolationRadius u) ⟨by linarith, by linarith⟩
  rw [hs_eq]
  exact ⟨hs, hleft, hright⟩

theorem jumpLeftSign_mem_pm_one {u : ℝ → ℝ} (hu : MeasureTheory.MemBinaryBV 0 1 u) {t : ℝ}
    (ht : t ∈ MeasureTheory.binaryJumpSet 0 1 u) :
    jumpLeftSign u t = -1 ∨ jumpLeftSign u t = 1 :=
  (jumpLeftSign_spec hu ht).1

theorem jumpLeftSign_congr_ae {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v) {t : ℝ}
    (ht : t ∈ MeasureTheory.binaryJumpSet 0 1 u) :
    jumpLeftSign u t = jumpLeftSign v t := by
  have hρ := jumpIsolationRadius_pos u
  have hbd := four_mul_jumpIsolationRadius_le_self ht
  have hx_mem : t - jumpIsolationRadius u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [jumpLeftSign_apply, jumpLeftSign_apply, ← jumpIsolationRadius_congr_ae h]
  exact MeasureTheory.binaryStepRep_eqOn_congr_ae h hx_mem

end JumpIsolation

/-! ### Multi-jump recovery profile, `Lp` lift, and strong `L²(0, 1)` convergence -/

section RecoveryProfile

/-- Multi-jump recovery profile `u_ε : ℝ → ℝ` (`2026BK.tex`, Section 4.2, Conclusion):
pastes `singleJumpProfile (recoveryJumpCenter a lam₀ δ t) ε (jumpLeftSign u t)` onto each isolated
jump neighborhood `(t - ρ(u), t + ρ(u))` (`t ∈ MeasureTheory.binaryJumpSet 0 1 u`), equals
`MeasureTheory.binaryStepRep 0 1 u` elsewhere on `(0, 1)`, and vanishes outside `(0, 1)`. -/
def recoveryProfileFun (a : ℝ → ℝ → ℝ) (lam₀ δ ε : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ Ioo (0 : ℝ) 1 then
    if h : ∃ t ∈ MeasureTheory.binaryJumpSet 0 1 u,
        x ∈ Ioo (t - jumpIsolationRadius u) (t + jumpIsolationRadius u) then
      singleJumpProfile (recoveryJumpCenter a lam₀ δ h.choose) ε (jumpLeftSign u h.choose) x
    else
      MeasureTheory.binaryStepRep 0 1 u x
  else 0

theorem recoveryProfileFun_def (a : ℝ → ℝ → ℝ) (lam₀ δ ε : ℝ) (u : ℝ → ℝ) :
    recoveryProfileFun a lam₀ δ ε u = fun x ↦ by
      classical
      exact if x ∈ Ioo (0 : ℝ) 1 then
        if h : ∃ t ∈ MeasureTheory.binaryJumpSet 0 1 u,
            x ∈ Ioo (t - jumpIsolationRadius u) (t + jumpIsolationRadius u) then
          singleJumpProfile (recoveryJumpCenter a lam₀ δ h.choose) ε (jumpLeftSign u h.choose) x
        else
          MeasureTheory.binaryStepRep 0 1 u x
      else 0 := by
  rfl

@[simp]
theorem recoveryProfileFun_apply (a : ℝ → ℝ → ℝ) (lam₀ δ ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    recoveryProfileFun a lam₀ δ ε u x = by
      classical
      exact if x ∈ Ioo (0 : ℝ) 1 then
        if h : ∃ t ∈ MeasureTheory.binaryJumpSet 0 1 u,
            x ∈ Ioo (t - jumpIsolationRadius u) (t + jumpIsolationRadius u) then
          singleJumpProfile (recoveryJumpCenter a lam₀ δ h.choose) ε (jumpLeftSign u h.choose) x
        else
          MeasureTheory.binaryStepRep 0 1 u x
      else 0 := by
  rfl

theorem recoveryProfileFun_of_notMem_Ioo (a : ℝ → ℝ → ℝ) (lam₀ δ ε : ℝ) (u : ℝ → ℝ) {x : ℝ}
    (hx : x ∉ Ioo (0 : ℝ) 1) :
    recoveryProfileFun a lam₀ δ ε u x = 0 := by
  classical
  rw [recoveryProfileFun_apply, ite_eq_right hx]

theorem recoveryProfileFun_of_mem_jump_nhds (a : ℝ → ℝ → ℝ) (lam₀ δ ε : ℝ) {u : ℝ → ℝ}
    {t x : ℝ} (ht : t ∈ MeasureTheory.binaryJumpSet 0 1 u)
    (hx : x ∈ Ioo (t - jumpIsolationRadius u) (t + jumpIsolationRadius u)) :
    recoveryProfileFun a lam₀ δ ε u x =
      singleJumpProfile (recoveryJumpCenter a lam₀ δ t) ε (jumpLeftSign u t) x := by
  classical
  have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := jump_nhds_subset_Ioo ht hx
  have hex : ∃ t' ∈ MeasureTheory.binaryJumpSet 0 1 u,
      x ∈ Ioo (t' - jumpIsolationRadius u) (t' + jumpIsolationRadius u) := ⟨t, ht, hx⟩
  rw [recoveryProfileFun_apply, ite_eq_left hx_Ioo, dite_eq_left hex]
  have hchoose_eq : hex.choose = t := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_jump_nhds hex.choose_spec.1 ht hne)
      hex.choose_spec.2 hx
  rw [hchoose_eq]

theorem recoveryProfileFun_of_notMem_jump_nhds (a : ℝ → ℝ → ℝ) (lam₀ δ ε : ℝ) {u : ℝ → ℝ}
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hnot : ∀ t ∈ MeasureTheory.binaryJumpSet 0 1 u,
      x ∉ Ioo (t - jumpIsolationRadius u) (t + jumpIsolationRadius u)) :
    recoveryProfileFun a lam₀ δ ε u x = MeasureTheory.binaryStepRep 0 1 u x := by
  classical
  have hne : ¬ ∃ t ∈ MeasureTheory.binaryJumpSet 0 1 u,
      x ∈ Ioo (t - jumpIsolationRadius u) (t + jumpIsolationRadius u) := by
    rintro ⟨t, ht, hxt⟩
    exact hnot t ht hxt
  rw [recoveryProfileFun_apply, ite_eq_left hx, dite_eq_right hne]

theorem recoveryProfileFun_congr_ae (a : ℝ → ℝ → ℝ) (lam₀ δ ε : ℝ) {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v) :
    recoveryProfileFun a lam₀ δ ε u = recoveryProfileFun a lam₀ δ ε v := by
  ext x
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · have hS := MeasureTheory.binaryJumpSet_congr_ae h
    have hρ := jumpIsolationRadius_congr_ae h
    by_cases hex : ∃ t ∈ MeasureTheory.binaryJumpSet 0 1 u,
        x ∈ Ioo (t - jumpIsolationRadius u) (t + jumpIsolationRadius u)
    · obtain ⟨t, ht, hxt⟩ := hex
      have ht_v : t ∈ MeasureTheory.binaryJumpSet 0 1 v := hS ▸ ht
      have hxt_v : x ∈ Ioo (t - jumpIsolationRadius v) (t + jumpIsolationRadius v) := hρ ▸ hxt
      rw [recoveryProfileFun_of_mem_jump_nhds a lam₀ δ ε ht hxt,
        recoveryProfileFun_of_mem_jump_nhds a lam₀ δ ε ht_v hxt_v,
        jumpLeftSign_congr_ae h ht]
    · push Not at hex
      have hex_v : ∀ t ∈ MeasureTheory.binaryJumpSet 0 1 v,
          x ∉ Ioo (t - jumpIsolationRadius v) (t + jumpIsolationRadius v) := by
        intro t ht
        rw [← hρ]
        exact hex t (hS.symm ▸ ht)
      rw [recoveryProfileFun_of_notMem_jump_nhds a lam₀ δ ε hx hex,
        recoveryProfileFun_of_notMem_jump_nhds a lam₀ δ ε hx hex_v,
        MeasureTheory.binaryStepRep_eqOn_congr_ae h hx]
  · rw [recoveryProfileFun_of_notMem_Ioo a lam₀ δ ε u hx,
      recoveryProfileFun_of_notMem_Ioo a lam₀ δ ε v hx]

private lemma measurable_step_outside_jumps (u : ℝ → ℝ) :
    Measurable
      ((Ioo (0 : ℝ) 1 \
          ⋃ t ∈ MeasureTheory.binaryJumpSet 0 1 u,
            Ioo (t - jumpIsolationRadius u) (t + jumpIsolationRadius u)).indicator
        (MeasureTheory.binaryStepRep 0 1 u)) := by
  classical
  let S := MeasureTheory.binaryJumpSet 0 1 u
  let ρ := jumpIsolationRadius u
  let D : Set ℝ := Ioo (0 : ℝ) 1 \ ⋃ t ∈ S, Ioo (t - ρ) (t + ρ)
  have hD_meas : MeasurableSet D :=
    measurableSet_Ioo.diff (S.measurableSet_biUnion fun _ _ ↦ measurableSet_Ioo)
  by_cases hu : MeasureTheory.MemBinaryBV 0 1 u
  · let f := MeasureTheory.binaryStepRep 0 1 u
    have hf_cont : ∀ x ∈ D, ContinuousAt f x := fun x hx ↦ by
      have hx_not_S : x ∉ S := fun hxS ↦
        hx.2 (mem_biUnion hxS ⟨sub_lt_self x (jumpIsolationRadius_pos u),
          lt_add_of_pos_right x (jumpIsolationRadius_pos u)⟩)
      by_contra hnc
      exact hx_not_S ((MeasureTheory.mem_binaryJumpSet_iff zero_lt_one hu).mpr ⟨hx.1, hnc⟩)
    let D_pos : Set ℝ := D ∩ interior (f ⁻¹' Ioi (0 : ℝ))
    have hD_pos_meas : MeasurableSet D_pos := hD_meas.inter isOpen_interior.measurableSet
    have heq : D.indicator f = fun x ↦ if x ∈ D_pos then (1 : ℝ) else if x ∈ D then -1 else 0 := by
      ext x
      by_cases hxD : x ∈ D
      · rw [Set.indicator_of_mem hxD]
        rcases MeasureTheory.binaryStepRep_mem_pm_one zero_lt_one hu hxD.1 with hneg | hpos
        · have hnot : x ∉ D_pos := fun hm ↦ by
            have hgt : 0 < f x := interior_subset hm.2
            dsimp only [f] at hgt; linarith
          rw [ite_eq_right hnot, ite_eq_left hxD]; exact hneg
        · have hpos' : 0 < f x := by dsimp only [f]; linarith
          have hmem : x ∈ D_pos := ⟨hxD, mem_interior_iff_mem_nhds.mpr <|
            (hf_cont x hxD).preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos')⟩
          rw [ite_eq_left hmem]; exact hpos
      · have hnot : x ∉ D_pos := fun hm ↦ hxD hm.1
        rw [Set.indicator_of_notMem hxD, ite_eq_right hnot, ite_eq_right hxD]
    rw [heq]
    exact Measurable.ite hD_pos_meas measurable_const
      (Measurable.ite hD_meas measurable_const measurable_const)
  · have hzero : D.indicator (MeasureTheory.binaryStepRep 0 1 u) = 0 := by
      ext x
      by_cases hxD : x ∈ D
      · rw [Set.indicator_of_mem hxD,
          MeasureTheory.binaryStepRep_eq_zero_of_not (fun h ↦ hu h.2), Pi.zero_apply]
      · simp [Set.indicator_of_notMem hxD]
    rw [hzero]
    exact measurable_const

theorem measurable_recoveryProfileFun (a : ℝ → ℝ → ℝ) (lam₀ δ ε : ℝ) (u : ℝ → ℝ) :
    Measurable (recoveryProfileFun a lam₀ δ ε u) := by
  classical
  let S := MeasureTheory.binaryJumpSet 0 1 u
  let ρ := jumpIsolationRadius u
  let D : Set ℝ := Ioo (0 : ℝ) 1 \ ⋃ t ∈ S, Ioo (t - ρ) (t + ρ)
  have heq : recoveryProfileFun a lam₀ δ ε u = fun x ↦
      (∑ t ∈ S, (Ioo (t - ρ) (t + ρ)).indicator
          (singleJumpProfile (recoveryJumpCenter a lam₀ δ t) ε (jumpLeftSign u t)) x) +
        D.indicator (MeasureTheory.binaryStepRep 0 1 u) x := by
    ext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · by_cases hex : ∃ t ∈ S, x ∈ Ioo (t - ρ) (t + ρ)
      · obtain ⟨t₀, ht₀, hxt₀⟩ := hex
        have hxnotD : x ∉ D := fun hm ↦ hm.2 (mem_biUnion ht₀ hxt₀)
        rw [recoveryProfileFun_of_mem_jump_nhds a lam₀ δ ε ht₀ hxt₀,
          Set.indicator_of_notMem hxnotD, add_zero, Finset.sum_eq_single t₀]
        · rw [Set.indicator_of_mem hxt₀]
        · intro t ht hne
          have hnot : x ∉ Ioo (t - ρ) (t + ρ) := fun hxt ↦
            Set.disjoint_left.mp (disjoint_jump_nhds ht ht₀ hne) hxt hxt₀
          exact Set.indicator_of_notMem hnot _
        · intro hnot; exact (hnot ht₀).elim
      · push Not at hex
        have hxD : x ∈ D := ⟨hx, fun hm ↦ by
          obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hm
          exact hex t ht hxt⟩
        rw [recoveryProfileFun_of_notMem_jump_nhds a lam₀ δ ε hx hex,
          Set.indicator_of_mem hxD, Finset.sum_eq_zero, zero_add]
        intro t ht
        exact Set.indicator_of_notMem (hex t ht) _
    · have hxnotD : x ∉ D := fun hm ↦ hx hm.1
      rw [recoveryProfileFun_of_notMem_Ioo a lam₀ δ ε u hx,
        Set.indicator_of_notMem hxnotD, add_zero, Finset.sum_eq_zero]
      intro t ht
      have hnot : x ∉ Ioo (t - ρ) (t + ρ) := fun hxt ↦ hx (jump_nhds_subset_Ioo ht hxt)
      exact Set.indicator_of_notMem hnot _
  rw [heq]
  refine (Finset.measurable_sum S fun t _ ↦ ?_).add (measurable_step_outside_jumps u)
  exact (measurable_singleJumpProfile _ _ _).indicator measurableSet_Ioo

theorem abs_recoveryProfileFun_le_one (a : ℝ → ℝ → ℝ) (lam₀ δ ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    |recoveryProfileFun a lam₀ δ ε u x| ≤ 1 := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · by_cases hu : MeasureTheory.MemBinaryBV 0 1 u
    · by_cases hex : ∃ t ∈ MeasureTheory.binaryJumpSet 0 1 u,
          x ∈ Ioo (t - jumpIsolationRadius u) (t + jumpIsolationRadius u)
      · obtain ⟨t, ht, hxt⟩ := hex
        rw [recoveryProfileFun_of_mem_jump_nhds a lam₀ δ ε ht hxt]
        exact abs_singleJumpProfile_le_one (jumpLeftSign_mem_pm_one hu ht) _ _ _
      · push Not at hex
        rw [recoveryProfileFun_of_notMem_jump_nhds a lam₀ δ ε hx hex]
        rcases MeasureTheory.binaryStepRep_mem_pm_one zero_lt_one hu hx with h1 | h1 <;>
          rw [h1] <;> norm_num
    · have hS : MeasureTheory.binaryJumpSet 0 1 u = ∅ :=
        MeasureTheory.binaryJumpSet_eq_empty_of_not fun h ↦ hu h.2
      rw [recoveryProfileFun_of_notMem_jump_nhds a lam₀ δ ε hx (by simp [hS]),
        MeasureTheory.binaryStepRep_eq_zero_of_not (fun h ↦ hu h.2)]
      norm_num
  · rw [recoveryProfileFun_of_notMem_Ioo a lam₀ δ ε u hx]
    norm_num

theorem memLp_recoveryProfileFun (a : ℝ → ℝ → ℝ) (lam₀ δ ε : ℝ) (u : ℝ → ℝ) :
    MemLp (recoveryProfileFun a lam₀ δ ε u) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) :=
    ⟨by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound (measurable_recoveryProfileFun a lam₀ δ ε u).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]
    exact abs_recoveryProfileFun_le_one a lam₀ δ ε u x

/-- Multi-jump recovery profile lifted to the canonical space
`Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))`. -/
def recoveryProfileLp (a : ℝ → ℝ → ℝ) (lam₀ δ ε : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_recoveryProfileFun a lam₀ δ ε u).toLp (recoveryProfileFun a lam₀ δ ε u)

theorem recoveryProfileLp_def (a : ℝ → ℝ → ℝ) (lam₀ δ ε : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    recoveryProfileLp a lam₀ δ ε u =
      (memLp_recoveryProfileFun a lam₀ δ ε u).toLp (recoveryProfileFun a lam₀ δ ε u) := by
  rfl

theorem recoveryProfileLp_ae_eq (a : ℝ → ℝ → ℝ) (lam₀ δ ε : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (recoveryProfileLp a lam₀ δ ε u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      recoveryProfileFun a lam₀ δ ε u :=
  MemLp.coeFn_toLp _

theorem criticalEnergy_recoveryProfileLp (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (lam₀ δ ε : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    criticalEnergy W a δ ε (recoveryProfileLp a lam₀ δ ε u) =
      criticalEnergyFun W a δ ε (recoveryProfileFun a lam₀ δ ε u) := by
  rw [criticalEnergy_def]
  exact criticalEnergyFun_congr_ae W a δ ε (recoveryProfileLp_ae_eq a lam₀ δ ε u)

/-- Outside `δ + ε`-neighborhoods of `MeasureTheory.binaryJumpSet 0 1 u`, `recoveryProfileFun`
agrees pointwise on `(0, 1)` with `MeasureTheory.binaryStepRep 0 1 u`. -/
private lemma recoveryProfileFun_eq_binaryStepRep_of_dist (a : ℝ → ℝ → ℝ) (lam₀ : ℝ)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {u : ℝ → ℝ} (hu : MeasureTheory.MemBinaryBV 0 1 u)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hdist : ∀ t ∈ MeasureTheory.binaryJumpSet 0 1 u, δ + ε < |x - t|) :
    recoveryProfileFun a lam₀ δ ε u x = MeasureTheory.binaryStepRep 0 1 u x := by
  by_cases hex : ∃ t ∈ MeasureTheory.binaryJumpSet 0 1 u,
      x ∈ Ioo (t - jumpIsolationRadius u) (t + jumpIsolationRadius u)
  · obtain ⟨t, ht, hxt⟩ := hex
    rw [recoveryProfileFun_of_mem_jump_nhds a lam₀ δ ε ht hxt]
    have hshift := abs_recoveryJumpCenter_sub_le a lam₀ hδ t
    have hshift_bounds := abs_le.mp hshift
    have hspec := jumpLeftSign_spec hu ht
    have hρ := jumpIsolationRadius_pos u
    rcases lt_or_ge x t with hlt | hge
    · have hx_lt : x < t - (δ + ε) := by
        have h := hdist t ht
        rw [abs_of_neg (sub_neg.mpr hlt)] at h
        linarith
      rw [singleJumpProfile_of_lt (by linarith [hshift_bounds.1]),
        hspec.2.1 x ⟨by linarith [hxt.1], hlt⟩]
    · have hx_gt : t + (δ + ε) < x := by
        have h := hdist t ht
        rw [abs_of_nonneg (sub_nonneg.mpr hge)] at h
        linarith
      rw [singleJumpProfile_of_gt hε.le (by linarith [hshift_bounds.2]),
        hspec.2.2 x ⟨hge, by linarith [hxt.2]⟩]
  · push Not at hex
    exact recoveryProfileFun_of_notMem_jump_nhds a lam₀ δ ε hx hex

/-- Strong `L²(0, 1)` convergence of the multi-jump recovery profile `recoveryProfileLp` to `u`
as `ε → 0⁺` for every `u ∈ BV((0, 1); {-1, 1})`. -/
theorem tendsto_recoveryProfileLp (a : ℝ → ℝ → ℝ) {lam₀ : ℝ} {δ : ℝ → ℝ}
    (hδ : IsCriticalOscillationScale δ lam₀)
    {u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (hu : MeasureTheory.MemBinaryBV 0 1 u) :
    Tendsto (fun ε ↦ recoveryProfileLp a lam₀ (δ ε) ε u) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let S := MeasureTheory.binaryJumpSet 0 1 u
  let g : ℝ → ℝ → ℝ := fun ε x ↦
    recoveryProfileFun a lam₀ (δ ε) ε u x - MeasureTheory.binaryStepRep 0 1 u x
  have hlint_zero : Tendsto
      (fun ε ↦ ∫⁻ x, ‖g ε x‖ₑ ^ (2 : ℝ) ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hub_lim : Tendsto
        (fun ε ↦ (4 : ℝ≥0∞) * (S.card : ℝ≥0∞) * ENNReal.ofReal (2 * (δ ε + ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hreal : Tendsto (fun ε : ℝ ↦ 2 * (δ ε + ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (hδ.tendsto_zero.add (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul 2
      have henn : Tendsto (fun ε ↦ ENNReal.ofReal (2 * (δ ε + ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul henn (Or.inr (ENNReal.mul_ne_top (by simp) (by simp)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin, hδ.tendsto_pos self_mem_nhdsWithin] with ε hε hδε
    let E : Set ℝ := ⋃ t ∈ S, Icc (t - (δ ε + ε)) (t + (δ ε + ε))
    have hE_meas : MeasurableSet E := S.measurableSet_biUnion fun _ _ ↦ measurableSet_Icc
    have hpt : ∀ x ∈ Ioo (0 : ℝ) 1,
        ‖g ε x‖ₑ ^ (2 : ℝ) ≤ E.indicator (fun _ ↦ (4 : ℝ≥0∞)) x := fun x hx ↦ by
      by_cases hxE : x ∈ E
      · rw [Set.indicator_of_mem hxE]
        have habs_g : |g ε x| ≤ 2 := by
          dsimp only [g]
          have h1 := abs_recoveryProfileFun_le_one a lam₀ (δ ε) ε u x
          have h2 : |MeasureTheory.binaryStepRep 0 1 u x| ≤ 1 := by
            rcases MeasureTheory.binaryStepRep_mem_pm_one zero_lt_one hu hx with h | h <;>
              rw [h] <;> norm_num
          exact (abs_sub _ _).trans (by linarith)
        have hen : ‖g ε x‖ₑ ≤ 2 := by
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat]
          exact ENNReal.ofReal_le_ofReal habs_g
        calc ‖g ε x‖ₑ ^ (2 : ℝ) ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow hen (by norm_num)
          _ = 4 := by norm_num
      · rw [Set.indicator_of_notMem hxE]
        have hdist : ∀ t ∈ S, δ ε + ε < |x - t| := fun t ht ↦ by
          by_contra! hle
          have hmem := abs_le.mp hle
          exact hxE (mem_biUnion ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
        have hzero : g ε x = 0 := by
          dsimp only [g]
          rw [recoveryProfileFun_eq_binaryStepRep_of_dist a lam₀ hδε hε hu hx hdist, sub_self]
        simp [hzero]
    calc (∫⁻ x, ‖g ε x‖ₑ ^ (2 : ℝ) ∂μ)
        ≤ ∫⁻ x, E.indicator (fun _ ↦ (4 : ℝ≥0∞)) x ∂μ :=
          setLIntegral_mono (measurable_const.indicator hE_meas) hpt
      _ = 4 * μ E := by
          rw [lintegral_indicator hE_meas, setLIntegral_const, mul_comm]
      _ ≤ 4 * volume E :=
          mul_le_mul' le_rfl (Measure.restrict_apply_le _ E)
      _ ≤ 4 * ∑ t ∈ S, volume (Icc (t - (δ ε + ε)) (t + (δ ε + ε))) :=
          mul_le_mul' le_rfl (measure_biUnion_finset_le S _)
      _ = (4 : ℝ≥0∞) * (S.card : ℝ≥0∞) * ENNReal.ofReal (2 * (δ ε + ε)) := by
          have hvol : ∀ t : ℝ,
              volume (Icc (t - (δ ε + ε)) (t + (δ ε + ε))) = ENNReal.ofReal (2 * (δ ε + ε)) :=
            fun t ↦ by rw [Real.volume_Icc, show t + (δ ε + ε) - (t - (δ ε + ε)) = 2 * (δ ε + ε)
              by ring]
          simp_rw [hvol, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have heLp_zero : Tendsto
      (fun ε ↦ eLpNorm (recoveryProfileLp a lam₀ (δ ε) ε u - u) 2 μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hrpow : Tendsto (fun ε ↦ (∫⁻ x, ‖g ε x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ≥0∞) ^ (1 / 2 : ℝ))) :=
      (ENNReal.continuous_rpow_const.tendsto 0).comp hlint_zero
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hrpow
    refine hrpow.congr fun ε ↦ ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (recoveryProfileLp a lam₀ (δ ε) ε u) u,
      recoveryProfileLp_ae_eq a lam₀ (δ ε) ε u,
      MeasureTheory.binaryStepRep_ae_eq_self zero_lt_one hu] with x hsub hrec hrep
    simp only [Pi.sub_apply] at hsub
    dsimp only [g]
    rw [hsub, hrec, hrep]
  have htoReal : Tendsto
      (ENNReal.toReal ∘ fun ε ↦ eLpNorm (recoveryProfileLp a lam₀ (δ ε) ε u - u) 2 μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp heLp_zero
  rw [ENNReal.toReal_zero] at htoReal
  exact htoReal.congr fun ε ↦ (Lp.norm_def _).symm

end RecoveryProfile

/-! ### Buffered nonlocal interval splitting and single-jump block limits -/

section BufferedEnergySplit

/-- On any interval `(p, q)` where `v` takes a single well value `s₀ ∈ {-1, 1}`, the localized
energy `criticalEnergyOn` vanishes identically. -/
theorem criticalEnergyOn_eq_zero_of_const_well {W : ℝ → ℝ} (hW : IsDoubleWellPotential W)
    (a : ℝ → ℝ → ℝ) (δ ε p q : ℝ) {v : ℝ → ℝ} {s₀ : ℝ} (hs₀ : s₀ = -1 ∨ s₀ = 1)
    (hconst : ∀ y ∈ Ioo p q, v y = s₀) :
    criticalEnergyOn W a δ ε p q v = 0 := by
  have hWs₀ : W s₀ = 0 := by
    rcases hs₀ with rfl | rfl
    · exact hW.apply_neg_one
    · exact hW.apply_one
  rw [criticalEnergyOn_def, slobodeckijTransitionEnergyWeighted_def]
  have hpot : (∫⁻ t in Ioo p q, ENNReal.ofReal (W (v t))) = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans lintegral_zero
    rw [hconst t ht, hWs₀, ENNReal.ofReal_zero]
  have hnonloc :
      (∫⁻ t in Ioo p q, ∫⁻ s in Ioo p q,
          ENNReal.ofReal (a (s / δ) (t / δ)) *
            (‖v t - v s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))) = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans lintegral_zero
    refine (setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_).trans lintegral_zero
    rw [hconst t ht, hconst s hs, sub_self]
    simp
  rw [hpot, hnonloc]
  simp

/-- **Buffered nonlocal interval splitting (`2026BK.tex`, lines 1128–1145)**: if `v` is bounded in
`[-1, 1]` on `(p, q)` and takes a constant value `s_*` on the `η`-neighborhood of an interior
cutpoint `x ∈ [p, q]`, then `S_ε(p, q)` differs from `S_ε(p, x) + S_ε(x, q)` by at most
`8 β (q - x) (x - p) / (η² |log ε|)`. -/
theorem slobodeckijTransitionEnergyWeighted_split_buffered {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {α β δ ε p x q η s_star : ℝ} {v : ℝ → ℝ}
    (ha : IsPeriodicKernel a α β) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hpx : p ≤ x) (hxq : x ≤ q) (hη : 0 < η)
    (hv_meas : Measurable v) (hv_bound : ∀ y ∈ Ioo p q, |v y| ≤ 1)
    (hv_const : ∀ y ∈ Ioo p q, |y - x| < η → v y = s_star) :
    let k := fun s t ↦ a (s / δ) (t / δ)
    slobodeckijTransitionEnergyWeighted W k ε p x v +
        slobodeckijTransitionEnergyWeighted W k ε x q v ≤
      slobodeckijTransitionEnergyWeighted W k ε p q v ∧
    slobodeckijTransitionEnergyWeighted W k ε p q v ≤
      slobodeckijTransitionEnergyWeighted W k ε p x v +
        slobodeckijTransitionEnergyWeighted W k ε x q v +
        ENNReal.ofReal (8 * β * (q - x) * (x - p) / (η ^ 2 * |Real.log ε|)) := by
  intro k
  have habs_pos : 0 < |Real.log ε| :=
    abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hε₀ hε₁.ne)
  let Φ : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    ENNReal.ofReal (k s t) * (‖v t - v s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))
  have hΦ_meas : Measurable fun z : ℝ × ℝ ↦ Φ z.1 z.2 :=
    ((ENNReal.continuous_ofReal.comp
      (ha.continuous.comp ((continuous_snd.div_const δ).prodMk
        (continuous_fst.div_const δ)))).measurable).mul
      ((((hv_meas.comp measurable_fst).sub (hv_meas.comp measurable_snd)).eNorm.pow_const 2).div
        (((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal))
  have hΦ_symm : ∀ t s : ℝ, Φ t s = Φ s t := fun t s ↦ by
    dsimp only [Φ, k]
    rw [ha.symm (s / δ) (t / δ),
      show ‖v t - v s‖ₑ = ‖v s - v t‖ₑ by rw [← eNorm_neg, neg_sub],
      show (t - s) ^ 2 = (s - t) ^ 2 by ring]
  have hpot_split : (∫⁻ t in Ioo p q, ENNReal.ofReal (W (v t))) =
      (∫⁻ t in Ioo p x, ENNReal.ofReal (W (v t))) +
        (∫⁻ t in Ioo x q, ENNReal.ofReal (W (v t))) :=
    setLIntegral_Ioo_split hpx hxq _
  have hdouble_split := setLIntegral_double_Ioo_split hΦ_meas hΦ_symm hpx hxq
  have hcross : 2 * (∫⁻ t in Ioo x q, ∫⁻ s in Ioo p x, Φ t s) ≤
      ENNReal.ofReal (8 * β * (q - x) * (x - p) / η ^ 2) := by
    have hpt : ∀ t ∈ Ioo x q, ∀ s ∈ Ioo p x, Φ t s ≤ ENNReal.ofReal (4 * β / η ^ 2) := by
      intro t ht s hs
      have ht_pq : t ∈ Ioo p q := ⟨hpx.trans_lt ht.1, ht.2⟩
      have hs_pq : s ∈ Ioo p q := ⟨hs.1, hs.2.trans_le hxq⟩
      by_cases hts : t - s < η
      · have hvt : v t = s_star := hv_const t ht_pq <| by
          rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [hs.2]
        have hvs : v s = s_star := hv_const s hs_pq <| by
          rw [abs_of_neg (sub_neg.mpr hs.2)]; linarith [ht.1]
        dsimp only [Φ]
        rw [hvt, hvs, sub_self]
        simp
      · push Not at hts
        have hsq_pos : 0 < (t - s) ^ 2 := sq_pos_of_pos (by linarith [hη])
        have hsq_ge : η ^ 2 ≤ (t - s) ^ 2 := pow_le_pow_left₀ hη.le hts 2
        have hv_diff : (v t - v s) ^ 2 ≤ 4 := by
          have habs : |v t - v s| ≤ 2 :=
            (abs_sub _ _).trans (by linarith [hv_bound t ht_pq, hv_bound s hs_pq])
          have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [sq_abs] at h1; norm_num at h1; exact h1
        have hen_sq : ‖v t - v s‖ₑ ^ 2 = ENNReal.ofReal ((v t - v s) ^ 2) := by
          rw [sq, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _), ← sq, sq_abs]
        dsimp only [Φ, k]
        rw [hen_sq, ← ENNReal.ofReal_div_of_pos hsq_pos,
          ← ENNReal.ofReal_mul (ha.nonneg _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc a (s / δ) (t / δ) * ((v t - v s) ^ 2 / (t - s) ^ 2)
            ≤ β * (4 / η ^ 2) := by
              refine mul_le_mul (ha.le_beta _ _) ?_ (by positivity) ha.beta_pos.le
              exact div_le_div₀ zero_le_four hv_diff (sq_pos_of_pos hη) hsq_ge
          _ = 4 * β / η ^ 2 := by ring
    calc 2 * (∫⁻ t in Ioo x q, ∫⁻ s in Ioo p x, Φ t s)
        ≤ 2 * ∫⁻ _t in Ioo x q, ∫⁻ _s in Ioo p x, ENNReal.ofReal (4 * β / η ^ 2) :=
          mul_le_mul' le_rfl <| setLIntegral_mono' measurableSet_Ioo fun t ht ↦
            setLIntegral_mono' measurableSet_Ioo fun s hs ↦ hpt t ht s hs
      _ = 2 * (ENNReal.ofReal (4 * β / η ^ 2) * volume (Ioo p x) * volume (Ioo x q)) := by
          simp only [setLIntegral_const]
      _ = ENNReal.ofReal (8 * β * (q - x) * (x - p) / η ^ 2) := by
          have hβ_nn := ha.beta_pos.le
          have hpx_nn : 0 ≤ x - p := sub_nonneg.mpr hpx
          have hxq_nn : 0 ≤ q - x := sub_nonneg.mpr hxq
          rw [Real.volume_Ioo, Real.volume_Ioo,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul zero_le_two]
          congr 1; field_simp [hη.ne']; ring
  rw [slobodeckijTransitionEnergyWeighted_def, slobodeckijTransitionEnergyWeighted_def,
    slobodeckijTransitionEnergyWeighted_def, hpot_split]
  change _ ≤ _ + (ENNReal.ofReal |Real.log ε|)⁻¹ * (∫⁻ t in Ioo p q, ∫⁻ s in Ioo p q, Φ t s) ∧
    _ + (ENNReal.ofReal |Real.log ε|)⁻¹ * (∫⁻ t in Ioo p q, ∫⁻ s in Ioo p q, Φ t s) ≤ _
  rw [hdouble_split]
  let A := (ENNReal.ofReal (ε * |Real.log ε|))⁻¹
  let B := (ENNReal.ofReal |Real.log ε|)⁻¹
  let P₁ := ∫⁻ t in Ioo p x, ENNReal.ofReal (W (v t))
  let P₂ := ∫⁻ t in Ioo x q, ENNReal.ofReal (W (v t))
  let K₁ := ∫⁻ t in Ioo p x, ∫⁻ s in Ioo p x, Φ t s
  let K₂ := ∫⁻ t in Ioo x q, ∫⁻ s in Ioo x q, Φ t s
  let K₃ := 2 * ∫⁻ t in Ioo x q, ∫⁻ s in Ioo p x, Φ t s
  have hid : A * (P₁ + P₂) + B * (K₁ + K₂ + K₃) =
      (A * P₁ + B * K₁) + (A * P₂ + B * K₂) + B * K₃ := by
    simp only [mul_add]; ac_rfl
  rw [hid]
  refine ⟨le_self_add, add_le_add_right ?_ _⟩
  calc B * K₃
      ≤ (ENNReal.ofReal |Real.log ε|)⁻¹ *
          ENNReal.ofReal (8 * β * (q - x) * (x - p) / η ^ 2) :=
        mul_le_mul' le_rfl hcross
    _ = ENNReal.ofReal (8 * β * (q - x) * (x - p) / (η ^ 2 * |Real.log ε|)) := by
        rw [← ENNReal.ofReal_inv_of_pos habs_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr habs_pos.le)]
        congr 1; field_simp [habs_pos.ne', hη.ne']

/-- Filter limit additivity of `criticalEnergyOn` across a buffered cutpoint `x ∈ [p, q]`. -/
theorem tendsto_criticalEnergyOn_split_buffered {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {α β : ℝ} {δ : ℝ → ℝ} {p x q η L₁ L₂ : ℝ} {v : ℝ → ℝ → ℝ}
    (ha : IsPeriodicKernel a α β) (hpx : p ≤ x) (hxq : x ≤ q) (hη : 0 < η)
    (hv_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Measurable (v ε))
    (hv_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ Ioo p q, |v ε y| ≤ 1)
    (hv_const : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ s_star : ℝ, ∀ y ∈ Ioo p q, |y - x| < η → v ε y = s_star)
    (hL₁ : Tendsto (fun ε ↦ criticalEnergyOn W a (δ ε) ε p x (v ε))
      (𝓝[>] (0 : ℝ)) (𝓝 ((L₁ : ℝ) : EReal)))
    (hL₂ : Tendsto (fun ε ↦ criticalEnergyOn W a (δ ε) ε x q (v ε))
      (𝓝[>] (0 : ℝ)) (𝓝 ((L₂ : ℝ) : EReal))) :
    Tendsto (fun ε ↦ criticalEnergyOn W a (δ ε) ε p q (v ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (((L₁ + L₂ : ℝ) : EReal))) := by
  have hsum_lim : Tendsto
      (fun ε ↦ criticalEnergyOn W a (δ ε) ε p x (v ε) + criticalEnergyOn W a (δ ε) ε x q (v ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (((L₁ + L₂ : ℝ) : EReal))) := by
    rw [EReal.coe_add]
    exact (EReal.continuousAt_add (.inl (EReal.coe_ne_top L₁))
      (.inl (EReal.coe_ne_bot L₁))).tendsto.comp (hL₁.prodMk_nhds hL₂)
  let C : ℝ := 8 * β * (q - x) * (x - p) / η ^ 2
  have hC_nn : 0 ≤ C := by
    dsimp only [C]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha.beta_pos.le)
      (sub_nonneg.mpr hxq)) (sub_nonneg.mpr hpx)) (sq_nonneg _)
  have herr_lim : Tendsto (fun ε ↦ ((C / |Real.log ε| : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto 0).comp
      (tendsto_const_nhds.div_atTop (tendsto_abs_log_atTop tendsto_id))
  have hub_lim : Tendsto
      (fun ε ↦ (criticalEnergyOn W a (δ ε) ε p x (v ε) +
          criticalEnergyOn W a (δ ε) ε x q (v ε)) + ((C / |Real.log ε| : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (((L₁ + L₂ : ℝ) : EReal))) := by
    have h := (EReal.continuousAt_add (.inl (EReal.coe_ne_top (L₁ + L₂)))
      (.inl (EReal.coe_ne_bot (L₁ + L₂)))).tendsto.comp (hsum_lim.prodMk_nhds herr_lim)
    rwa [← EReal.coe_add, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum_lim hub_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hv_meas, hv_bound, hv_const] with
      ε hε hmeas hbd ⟨s_star, hconst⟩
    have hsplit := slobodeckijTransitionEnergyWeighted_split_buffered (W := W) (δ := δ ε) ha
      hε.1 hε.2 hpx hxq hη hmeas hbd hconst
    rw [criticalEnergyOn_def, criticalEnergyOn_def, criticalEnergyOn_def,
      ← EReal.coe_ennreal_add, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact hsplit.1
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hv_meas, hv_bound, hv_const] with
      ε hε hmeas hbd ⟨s_star, hconst⟩
    have habs_pos : 0 < |Real.log ε| :=
      abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hε.1 hε.2.ne)
    have hsplit := slobodeckijTransitionEnergyWeighted_split_buffered (W := W) (δ := δ ε) ha
      hε.1 hε.2 hpx hxq hη hmeas hbd hconst
    have hC_eq : 8 * β * (q - x) * (x - p) / (η ^ 2 * |Real.log ε|) = C / |Real.log ε| := by
      dsimp only [C]; rw [div_div]
    rw [criticalEnergyOn_def, criticalEnergyOn_def, criticalEnergyOn_def,
      ← EReal.coe_ennreal_add]
    have hcoe := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsplit.2
    rwa [EReal.coe_ennreal_add, hC_eq, EReal.coe_ennreal_ofReal,
      max_eq_left (div_nonneg hC_nn habs_pos.le)] at hcoe

/-- **Single-jump block limit (`2026BK.tex`, lines 1128–1140, 1146–1148)**: on any subinterval
`(p, q) ⊆ (0, 1)` containing `(t₀ - ρ(u), t₀ + ρ(u))` for `t₀ ∈ S(u)` and disjoint from all other
jump neighborhoods `(t - ρ(u), t + ρ(u))` (`t ∈ S(u) \ {t₀}`), the localized energy of
`recoveryProfileFun` converges to `effectiveSurfaceDensity a (effScaleExponent lam₀)`. -/
theorem tendsto_criticalEnergyOn_singleJump_block {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {α β lam₀ : ℝ} {δ : ℝ → ℝ} {u : ℝ → ℝ} {p q t₀ : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hu : MeasureTheory.MemBinaryBV 0 1 u)
    (ht₀ : t₀ ∈ MeasureTheory.binaryJumpSet 0 1 u)
    (hp₀ : 0 ≤ p) (hpt₀ : p ≤ t₀ - jumpIsolationRadius u)
    (ht₀q : t₀ + jumpIsolationRadius u ≤ q) (hq₁ : q ≤ 1)
    (hdisj_other : ∀ t ∈ MeasureTheory.binaryJumpSet 0 1 u, t ≠ t₀ →
      Disjoint (Ioo p q) (Ioo (t - jumpIsolationRadius u) (t + jumpIsolationRadius u))) :
    Tendsto
      (fun ε ↦ criticalEnergyOn W a (δ ε) ε p q (recoveryProfileFun a lam₀ (δ ε) ε u))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((effectiveSurfaceDensity a (effScaleExponent lam₀) : ℝ) : EReal)) := by
  let ρ := jumpIsolationRadius u
  have hρ : 0 < ρ := jumpIsolationRadius_pos u
  let s_L := jumpLeftSign u t₀
  have hs_L : s_L = -1 ∨ s_L = 1 := jumpLeftSign_mem_pm_one hu ht₀
  have hsmall_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 0 < δ ε ∧ δ ε + ε < ρ / 2 := by
    have hsum : Tendsto (fun ε ↦ δ ε + ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hδ.tendsto_zero.add (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, hδ.tendsto_pos self_mem_nhdsWithin,
      hsum (Iio_mem_nhds (half_pos hρ))] with ε hε hδε hlt
    exact ⟨hε, hδε, hlt⟩
  -- Core limit on (t₀ - ρ, t₀ + ρ)
  have hcore : Tendsto
      (fun ε ↦ criticalEnergyOn W a (δ ε) ε (t₀ - ρ) (t₀ + ρ)
        (recoveryProfileFun a lam₀ (δ ε) ε u))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((effectiveSurfaceDensity a (effScaleExponent lam₀) : ℝ) : EReal)) := by
    refine (tendsto_singleJumpProfile_energy (t₁ := t₀) hW ha hδ hρ hs_L).congr fun ε ↦ ?_
    refine (criticalEnergyOn_congr_ae W a (δ ε) ε (t₀ - ρ) (t₀ + ρ) ?_).symm
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact recoveryProfileFun_of_mem_jump_nhds a lam₀ (δ ε) ε ht₀ hx
  -- Step 1: extend left from (t₀ - ρ, t₀ + ρ) to (p, t₀ + ρ)
  have hleft_ext : Tendsto
      (fun ε ↦ criticalEnergyOn W a (δ ε) ε p (t₀ + ρ)
        (recoveryProfileFun a lam₀ (δ ε) ε u))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((effectiveSurfaceDensity a (effScaleExponent lam₀) : ℝ) : EReal)) := by
    rcases eq_or_lt_of_le hpt₀ with hp_eq | hp_lt
    · rw [hp_eq]; exact hcore
    · -- On Ioo p (t₀ - ρ / 2), recoveryProfileFun eventually equals s_L
      have hconst_L : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∀ y ∈ Ioo p (t₀ - ρ / 2), recoveryProfileFun a lam₀ (δ ε) ε u y = s_L := by
        have hstep_L : ∀ y ∈ Ioo p t₀, MeasureTheory.binaryStepRep 0 1 u y = s_L := by
          have hdisj_S : Disjoint (Ioo p t₀) (MeasureTheory.binaryJumpSet 0 1 u : Set ℝ) := by
            refine disjoint_left.mpr fun t ht htS ↦ ?_
            have hne : t ≠ t₀ := ht.2.ne
            exact Set.disjoint_left.mp (hdisj_other t htS hne)
              ⟨ht.1, ht.2.trans (by linarith)⟩
              ⟨sub_lt_self t hρ, lt_add_of_pos_right t hρ⟩
          obtain ⟨v₀, _, hv₀⟩ := MeasureTheory.binaryStepRep_eqOn_constant_of_disjoint
            zero_lt_one hu isPreconnected_Ioo ⟨t₀ - ρ, hp_lt, sub_lt_self t₀ hρ⟩
            (Ioo_subset_Ioo hp₀ ( (jump_nhds_subset_Ioo ht₀ ⟨by linarith, by linarith⟩).2.le ))
            hdisj_S
          have hv₀_eq : v₀ = s_L := (hv₀ (t₀ - ρ) ⟨hp_lt, sub_lt_self t₀ hρ⟩).symm
          intro y hy
          exact (hv₀ y hy).trans hv₀_eq
        filter_upwards [hsmall_ev] with ε ⟨hε, hδε, hsum⟩ y hy
        have hy_pq : y ∈ Ioo p q := ⟨hy.1, by linarith [hy.2]⟩
        have hy_Ioo : y ∈ Ioo (0 : ℝ) 1 := ⟨hp₀.trans_lt hy_pq.1, hy_pq.2.trans_le hq₁⟩
        have hdist : ∀ t ∈ MeasureTheory.binaryJumpSet 0 1 u, δ ε + ε < |y - t| := by
          intro t ht
          by_cases hteq : t = t₀
          · subst hteq
            rw [abs_of_neg (by linarith [hy.2])]
            linarith [hy.2]
          · have hnot : y ∉ Ioo (t - ρ) (t + ρ) :=
              Set.disjoint_left.mp (hdisj_other t ht hteq) hy_pq
            rw [mem_Ioo, not_and_or] at hnot
            rcases hnot with h1 | h2
            · push Not at h1
              rw [abs_of_nonpos (by linarith)]; linarith
            · push Not at h2
              rw [abs_of_nonneg (by linarith)]; linarith
        rw [recoveryProfileFun_eq_binaryStepRep_of_dist a lam₀ hδε hε hu hy_Ioo hdist]
        exact hstep_L y ⟨hy.1, by linarith [hy.2]⟩
      have hzero_L : Tendsto
          (fun ε ↦ criticalEnergyOn W a (δ ε) ε p (t₀ - ρ)
            (recoveryProfileFun a lam₀ (δ ε) ε u))
          (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) : EReal)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hconst_L] with ε hconst
        exact (criticalEnergyOn_eq_zero_of_const_well hW a (δ ε) ε p (t₀ - ρ) hs_L
          fun y hy ↦ hconst y ⟨hy.1, by linarith [hy.2]⟩).symm
      have hbuf_L : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ s_star : ℝ,
          ∀ y ∈ Ioo p (t₀ + ρ), |y - (t₀ - ρ)| < ρ / 2 →
            recoveryProfileFun a lam₀ (δ ε) ε u y = s_star := by
        filter_upwards [hconst_L] with ε hconst
        refine ⟨s_L, fun y hy hdist ↦ hconst y ⟨hy.1, ?_⟩⟩
        linarith [(abs_lt.mp hdist).2]
      have h := tendsto_criticalEnergyOn_split_buffered ha hp_lt.le (by linarith) (half_pos hρ)
        (Eventually.of_forall fun ε ↦ measurable_recoveryProfileFun a lam₀ (δ ε) ε u)
        (Eventually.of_forall fun ε y _ ↦ abs_recoveryProfileFun_le_one a lam₀ (δ ε) ε u y)
        hbuf_L hzero_L hcore
      rwa [zero_add] at h
  -- Step 2: extend right from (p, t₀ + ρ) to (p, q)
  rcases eq_or_lt_of_le ht₀q with hq_eq | hq_lt
  · rw [← hq_eq]; exact hleft_ext
  · have hconst_R : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ y ∈ Ioo (t₀ + ρ / 2) q, recoveryProfileFun a lam₀ (δ ε) ε u y = -s_L := by
      have hstep_R : ∀ y ∈ Ioo t₀ q, MeasureTheory.binaryStepRep 0 1 u y = -s_L := by
        have hdisj_S : Disjoint (Ioo t₀ q) (MeasureTheory.binaryJumpSet 0 1 u : Set ℝ) := by
          refine disjoint_left.mpr fun t ht htS ↦ ?_
          have hne : t ≠ t₀ := ht.1.ne'
          exact Set.disjoint_left.mp (hdisj_other t htS hne)
            ⟨(by linarith : p < t₀).trans ht.1, ht.2⟩
            ⟨sub_lt_self t hρ, lt_add_of_pos_right t hρ⟩
        have ht₀_gt : 0 ≤ t₀ := (jump_nhds_subset_Ioo ht₀ ⟨by linarith, by linarith⟩).1.le
        obtain ⟨v₀, _, hv₀⟩ := MeasureTheory.binaryStepRep_eqOn_constant_of_disjoint
          zero_lt_one hu isPreconnected_Ioo ⟨t₀ + ρ, lt_add_of_pos_right t₀ hρ, hq_lt⟩
          (Ioo_subset_Ioo ht₀_gt hq₁) hdisj_S
        have hv₀_eq : v₀ = -s_L := by
          have h1 := hv₀ (t₀ + ρ) ⟨lt_add_of_pos_right t₀ hρ, hq_lt⟩
          have h2 := (jumpLeftSign_spec hu ht₀).2.2 (t₀ + ρ) ⟨by linarith, by linarith⟩
          exact h1.symm.trans h2
        intro y hy
        exact (hv₀ y hy).trans hv₀_eq
      filter_upwards [hsmall_ev] with ε ⟨hε, hδε, hsum⟩ y hy
      have hy_pq : y ∈ Ioo p q := ⟨by linarith [hy.1], hy.2⟩
      have hy_Ioo : y ∈ Ioo (0 : ℝ) 1 := ⟨hp₀.trans_lt hy_pq.1, hy_pq.2.trans_le hq₁⟩
      have hdist : ∀ t ∈ MeasureTheory.binaryJumpSet 0 1 u, δ ε + ε < |y - t| := by
        intro t ht
        by_cases hteq : t = t₀
        · subst hteq
          rw [abs_of_pos (by linarith [hy.1])]
          linarith [hy.1]
        · have hnot : y ∉ Ioo (t - ρ) (t + ρ) :=
            Set.disjoint_left.mp (hdisj_other t ht hteq) hy_pq
          rw [mem_Ioo, not_and_or] at hnot
          rcases hnot with h1 | h2
          · push Not at h1
            rw [abs_of_nonpos (by linarith)]; linarith
          · push Not at h2
            rw [abs_of_nonneg (by linarith)]; linarith
      rw [recoveryProfileFun_eq_binaryStepRep_of_dist a lam₀ hδε hε hu hy_Ioo hdist]
      exact hstep_R y ⟨by linarith [hy.1], hy.2⟩
    have hs_neg : -s_L = -1 ∨ -s_L = 1 := by
      rcases hs_L with h1 | h1 <;> rw [h1] <;> simp
    have hzero_R : Tendsto
        (fun ε ↦ criticalEnergyOn W a (δ ε) ε (t₀ + ρ) q
          (recoveryProfileFun a lam₀ (δ ε) ε u))
        (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) : EReal)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hconst_R] with ε hconst
      exact (criticalEnergyOn_eq_zero_of_const_well hW a (δ ε) ε (t₀ + ρ) q hs_neg
        fun y hy ↦ hconst y ⟨by linarith [hy.1], hy.2⟩).symm
    have hbuf_R : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ s_star : ℝ,
        ∀ y ∈ Ioo p q, |y - (t₀ + ρ)| < ρ / 2 →
          recoveryProfileFun a lam₀ (δ ε) ε u y = s_star := by
      filter_upwards [hconst_R] with ε hconst
      refine ⟨-s_L, fun y hy hdist ↦ hconst y ⟨?_, hy.2⟩⟩
      linarith [(abs_lt.mp hdist).1]
    have h := tendsto_criticalEnergyOn_split_buffered ha (by linarith) hq_lt.le (half_pos hρ)
      (Eventually.of_forall fun ε ↦ measurable_recoveryProfileFun a lam₀ (δ ε) ε u)
      (Eventually.of_forall fun ε y _ ↦ abs_recoveryProfileFun_le_one a lam₀ (δ ε) ε u y)
      hbuf_R hleft_ext hzero_R
    rwa [add_zero] at h

end BufferedEnergySplit

/-! ### Prefix induction `\eqref{induction argument}` and `Γ`-limsup theorems -/

section PrefixInductionAndLimsup

private lemma exists_orderEmbOfFin_eq {S : Finset ℝ} {s : ℝ} (hs : s ∈ S) :
    ∃ j : Fin S.card, S.orderEmbOfFin rfl j = s := by
  classical
  let e := S.orderEmbOfFin rfl
  have hsub : Finset.univ.image e ⊆ S := fun x hx ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact S.orderEmbOfFin_mem rfl j
  have hcard : S.card ≤ (Finset.univ.image e).card := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  have heq : Finset.univ.image e = S := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← heq] at hs
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hs
  exact ⟨j, rfl⟩

/-- **Prefix induction identity (`2026BK.tex`, `\eqref{induction argument}`, lines 1124–1152)**:
for the ordered jumps `t_0 < ⋯ < t_{m-1}` of `u ∈ BV((0, 1); {-1, 1})`, any `1 ≤ n ≤ m`, and any
`l ∈ [t_{n-1} + ρ(u), t_n - ρ(u)]` (with `t_m - ρ(u)` replaced by `1` when `n = m`), the localized
recovery energy on `(0, l)` converges as `ε → 0⁺` to
`n * effectiveSurfaceDensity a (effScaleExponent lam₀)`. -/
theorem tendsto_criticalEnergyOn_recoveryProfileFun_prefix {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {α β lam₀ : ℝ} {δ : ℝ → ℝ} {u : ℝ → ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hu : MeasureTheory.MemBinaryBV 0 1 u) :
    let S := MeasureTheory.binaryJumpSet 0 1 u
    let ρ := jumpIsolationRadius u
    let t : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
    ∀ (n : ℕ) (hn1 : 1 ≤ n) (hnm : n ≤ S.card) (l : ℝ),
      t ⟨n - 1, by omega⟩ + ρ ≤ l →
      l ≤ (if hnlt : n < S.card then t ⟨n, hnlt⟩ - ρ else 1) →
      Tendsto
        (fun ε ↦ criticalEnergyOn W a (δ ε) ε 0 l (recoveryProfileFun a lam₀ (δ ε) ε u))
        (𝓝[>] (0 : ℝ))
        (𝓝 (((n : ℝ) * effectiveSurfaceDensity a (effScaleExponent lam₀) : ℝ) : EReal)) := by
  intro S ρ t n
  have hρ : 0 < ρ := jumpIsolationRadius_pos u
  induction n with
  | zero => intro hn1; omega
  | succ k ih =>
    intro _ hkm l hl_lo hl_hi
    have hl_le_one : l ≤ 1 := by
      split_ifs at hl_hi with hklt
      · have hmem : t ⟨k + 1, hklt⟩ ∈ S := S.orderEmbOfFin_mem rfl _
        have hbd := four_mul_jumpIsolationRadius_le_self hmem
        linarith
      · exact hl_hi
    rcases eq_or_ne k 0 with rfl | hk_pos
    · -- Base case n = 1
      have ht₀_mem : t ⟨0, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl _
      have ht₀_bd := four_mul_jumpIsolationRadius_le_self ht₀_mem
      have hdisj_other : ∀ s ∈ S, s ≠ t ⟨0, by omega⟩ →
          Disjoint (Ioo 0 l) (Ioo (s - ρ) (s + ρ)) := by
        intro s hs hne
        obtain ⟨j, rfl⟩ := exists_orderEmbOfFin_eq hs
        have hj_pos : 1 ≤ j.val := by
          by_contra! hj0
          exact hne (congrArg t (Fin.ext (by dsimp; omega)))
        have hklt : 1 < S.card := by omega
        rw [dite_eq_left hklt] at hl_hi
        have hmono : t ⟨1, hklt⟩ ≤ t j := t.monotone (by simp [Fin.le_def, hj_pos])
        exact disjoint_left.mpr fun y hy₁ hy₂ ↦ by linarith [hy₁.2, hy₂.1]
      have h1 := tendsto_criticalEnergyOn_singleJump_block hW ha hδ hu ht₀_mem
        le_rfl (by linarith [ht₀_bd.1]) hl_lo hl_le_one hdisj_other
      simpa only [zero_add, Nat.cast_one, one_mul] using h1
    · -- Inductive step k ≥ 1 (n = k + 1)
      have hk1 : 1 ≤ k := by omega
      have hkm' : k < S.card := by omega
      let i_prev : Fin S.card := ⟨k - 1, by omega⟩
      let i_curr : Fin S.card := ⟨k, hkm'⟩
      have hl_lo' : t i_curr + ρ ≤ l := by
        have hidx : (⟨k + 1 - 1, by omega⟩ : Fin S.card) = i_curr := Fin.ext (by dsimp [i_curr])
        rwa [← hidx]
      have hprev_mem : t i_prev ∈ S := S.orderEmbOfFin_mem rfl i_prev
      have hcurr_mem : t i_curr ∈ S := S.orderEmbOfFin_mem rfl i_curr
      have hlt_idx : i_prev < i_curr := by simp [i_prev, i_curr, Fin.lt_def]; omega
      have hlt_t : t i_prev < t i_curr := t.strictMono hlt_idx
      have hsep : 4 * ρ ≤ t i_curr - t i_prev := by
        have h := four_mul_jumpIsolationRadius_le_abs_sub hcurr_mem hprev_mem hlt_t.ne'
        rwa [abs_of_pos (sub_pos.mpr hlt_t)] at h
      let x := t i_prev + ρ
      have hx_le_curr : x ≤ t i_curr - ρ := by dsimp only [x]; linarith
      -- Apply IH on (0, x)
      have h_ih : Tendsto
          (fun ε ↦ criticalEnergyOn W a (δ ε) ε 0 x (recoveryProfileFun a lam₀ (δ ε) ε u))
          (𝓝[>] (0 : ℝ))
          (𝓝 (((k : ℝ) * effectiveSurfaceDensity a (effScaleExponent lam₀) : ℝ) : EReal)) := by
        refine ih hk1 hkm'.le x le_rfl ?_
        rw [dite_eq_left hkm']
        exact hx_le_curr
      -- Apply single-jump block limit on (x, l) around t i_curr
      have hx_nonneg : 0 ≤ x := by
        have hbd := four_mul_jumpIsolationRadius_le_self hprev_mem
        dsimp only [x]; linarith
      have hdisj_xl : ∀ s ∈ S, s ≠ t i_curr →
          Disjoint (Ioo x l) (Ioo (s - ρ) (s + ρ)) := by
        intro s hs hne
        obtain ⟨j, rfl⟩ := exists_orderEmbOfFin_eq hs
        have hj_ne : j ≠ i_curr := fun h ↦ hne (congrArg t h)
        rcases lt_or_gt_of_ne hj_ne with hj_lt | hj_gt
        · have hj_le : j ≤ i_prev := by
            simp only [Fin.le_def, Fin.lt_def, i_prev, i_curr] at hj_lt ⊢; omega
          have hmono : t j ≤ t i_prev := t.monotone hj_le
          exact disjoint_left.mpr fun y hy₁ hy₂ ↦ by dsimp only [x] at hy₁; linarith [hy₁.1, hy₂.2]
        · have hk1_lt : k + 1 < S.card := by
            simp only [Fin.lt_def, i_curr] at hj_gt; omega
          rw [dite_eq_left hk1_lt] at hl_hi
          have hj_ge : (⟨k + 1, hk1_lt⟩ : Fin S.card) ≤ j := by
            simp only [Fin.le_def, Fin.lt_def, i_curr] at hj_gt ⊢; omega
          have hmono : t ⟨k + 1, hk1_lt⟩ ≤ t j := t.monotone hj_ge
          exact disjoint_left.mpr fun y hy₁ hy₂ ↦ by linarith [hy₁.2, hy₂.1]
      have h_block : Tendsto
          (fun ε ↦ criticalEnergyOn W a (δ ε) ε x l (recoveryProfileFun a lam₀ (δ ε) ε u))
          (𝓝[>] (0 : ℝ))
          (𝓝 ((effectiveSurfaceDensity a (effScaleExponent lam₀) : ℝ) : EReal)) :=
        tendsto_criticalEnergyOn_singleJump_block hW ha hδ hu hcurr_mem
          hx_nonneg hx_le_curr hl_lo' hl_le_one hdisj_xl
      -- Buffer constancy on |y - x| < ρ / 2
      have hbuf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ s_star : ℝ,
          ∀ y ∈ Ioo 0 l, |y - x| < ρ / 2 →
            recoveryProfileFun a lam₀ (δ ε) ε u y = s_star := by
        have hsum : Tendsto (fun ε ↦ δ ε + ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using hδ.tendsto_zero.add (tendsto_id.mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin, hδ.tendsto_pos self_mem_nhdsWithin,
          hsum (Iio_mem_nhds (half_pos hρ))] with ε hε hδε hlt
        have hlt' : δ ε + ε < ρ / 2 := hlt
        refine ⟨-jumpLeftSign u (t i_prev), fun y hy hdist ↦ ?_⟩
        have hy_Ioo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le hl_le_one⟩
        have hd_bounds := abs_lt.mp hdist
        have hy_lo : t i_prev + ρ / 2 < y := by dsimp only [x] at hd_bounds; linarith
        have hy_hi : y < t i_prev + 3 * ρ / 2 := by dsimp only [x] at hd_bounds; linarith
        have hdist_S : ∀ s ∈ S, δ ε + ε < |y - s| := by
          intro s hs
          obtain ⟨j, rfl⟩ := exists_orderEmbOfFin_eq hs
          change δ ε + ε < |y - t j|
          rcases le_or_gt j i_prev with hj_le | hj_gt
          · have hmono : t j ≤ t i_prev := t.monotone hj_le
            rw [abs_of_pos (by linarith)]
            linarith
          · have hj_ge : i_curr ≤ j := by
              simp only [Fin.le_def, Fin.lt_def, i_prev, i_curr] at hj_gt ⊢; omega
            have hmono : t i_curr ≤ t j := t.monotone hj_ge
            rw [abs_of_neg (by linarith)]
            linarith
        rw [recoveryProfileFun_eq_binaryStepRep_of_dist a lam₀ hδε hε hu hy_Ioo hdist_S]
        exact (jumpLeftSign_spec hu hprev_mem).2.2 y ⟨by linarith, by linarith⟩
      have hcomb := tendsto_criticalEnergyOn_split_buffered ha hx_nonneg
        (hx_le_curr.trans (by linarith [hl_lo', hρ])) (half_pos hρ)
        (Eventually.of_forall fun ε ↦ measurable_recoveryProfileFun a lam₀ (δ ε) ε u)
        (Eventually.of_forall fun ε y _ ↦ abs_recoveryProfileFun_le_one a lam₀ (δ ε) ε u y)
        hbuf h_ih h_block
      have halg : (k : ℝ) * effectiveSurfaceDensity a (effScaleExponent lam₀) +
          effectiveSurfaceDensity a (effScaleExponent lam₀) =
          ((k + 1 : ℕ) : ℝ) * effectiveSurfaceDensity a (effScaleExponent lam₀) := by
        push_cast; ring
      rwa [halg] at hcomb

/-- Global energy convergence `F_ε(u_ε) → F(u)` on raw functions for every
`u ∈ BV((0, 1); {-1, 1})` (`2026BK.tex`, lines 1154–1156). -/
theorem tendsto_criticalEnergyFun_recoveryProfileFun {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {α β lam₀ : ℝ} {δ : ℝ → ℝ} {u : ℝ → ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hu : MeasureTheory.MemBinaryBV 0 1 u) :
    Tendsto
      (fun ε ↦ criticalEnergyFun W a (δ ε) ε (recoveryProfileFun a lam₀ (δ ε) ε u))
      (𝓝[>] (0 : ℝ))
      (𝓝 (sharpInterfaceLimitFun a (effScaleExponent lam₀) u)) := by
  rw [sharpInterfaceLimitFun_of_mem hu]
  simp_rw [criticalEnergyFun_def]
  let S := MeasureTheory.binaryJumpSet 0 1 u
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · -- Zero jumps: u_ε is a global constant well value on (0, 1)
    have hdisj : Disjoint (Ioo (0 : ℝ) 1) (S : Set ℝ) := by simp [hS_empty]
    obtain ⟨s₀, hs₀, hconst⟩ := MeasureTheory.binaryStepRep_eqOn_constant_of_disjoint
      zero_lt_one hu isPreconnected_Ioo ⟨1 / 2, by norm_num, by norm_num⟩ Subset.rfl hdisj
    have hzero : ∀ ε : ℝ,
        criticalEnergyOn W a (δ ε) ε 0 1 (recoveryProfileFun a lam₀ (δ ε) ε u) = 0 := fun ε ↦ by
      refine criticalEnergyOn_eq_zero_of_const_well hW a (δ ε) ε 0 1 hs₀ fun y hy ↦ ?_
      rw [recoveryProfileFun_of_notMem_jump_nhds a lam₀ (δ ε) ε hy (by simp [S, hS_empty])]
      exact hconst y hy
    have hcard0 : (S.card : ℝ) = 0 := by simp [hS_empty]
    change Tendsto _ _ (𝓝 ((effectiveSurfaceDensity a (effScaleExponent lam₀) *
      (S.card : ℝ) : ℝ) : EReal))
    rw [hcard0, mul_zero]
    exact tendsto_const_nhds.congr fun ε ↦ (hzero ε).symm
  · -- At least one jump: apply prefix induction with n = S.card and l = 1
    have hm_pos : 1 ≤ S.card := Finset.one_le_card.mpr hS_ne
    let t := S.orderEmbOfFin rfl
    have ht_last_mem : t ⟨S.card - 1, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl _
    have ht_last_bd := four_mul_jumpIsolationRadius_le_self ht_last_mem
    have hρ := jumpIsolationRadius_pos u
    have hhi : (1 : ℝ) ≤ (if hnlt : S.card < S.card then
        (S.orderEmbOfFin rfl) ⟨S.card, hnlt⟩ - jumpIsolationRadius u else 1) := by
      rw [dite_eq_right (Nat.lt_irrefl _)]
    have hpref := tendsto_criticalEnergyOn_recoveryProfileFun_prefix hW ha hδ hu
      S.card hm_pos le_rfl 1 (by linarith [ht_last_bd.2]) hhi
    simpa only [mul_comm] using hpref

/-- Global energy convergence `F_ε(u_ε) → F(u)` on `Lp ℝ 2 (volume.restrict (Ioo 0 1))` for every
`u ∈ BV((0, 1); {-1, 1})`. -/
theorem tendsto_criticalEnergy_recoveryProfileLp {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {α β lam₀ : ℝ} {δ : ℝ → ℝ} {u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hu : MeasureTheory.MemBinaryBV 0 1 u) :
    Tendsto
      (fun ε ↦ criticalEnergy W a (δ ε) ε (recoveryProfileLp a lam₀ (δ ε) ε u))
      (𝓝[>] (0 : ℝ))
      (𝓝 (sharpInterfaceLimit a (effScaleExponent lam₀) u)) := by
  rw [sharpInterfaceLimit_def]
  simp_rw [criticalEnergy_recoveryProfileLp]
  exact tendsto_criticalEnergyFun_recoveryProfileFun hW ha hδ hu

/-- **Sequential recovery theorem (`2026BK.tex`, Theorem `\ref{sub-main}(ii)`)**: for every
`u ∈ BV((0, 1); {-1, 1})` in `L²(0, 1)` and every sequence `ε_n → 0⁺`, there exists a recovery
sequence `u_n → u` in `L²(0, 1)` whose critical energies converge to
`sharpInterfaceLimit a (effScaleExponent lam₀) u`. -/
theorem gamma_limsup_seq {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {α β lam₀ : ℝ} {δ : ℝ → ℝ} {ε : ℕ → ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    {u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (hu : MeasureTheory.MemBinaryBV 0 1 u) :
    ∃ u_seq : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto u_seq atTop (𝓝 u) ∧
        Tendsto (fun n ↦ criticalEnergy W a (δ (ε n)) (ε n) (u_seq n)) atTop
          (𝓝 (sharpInterfaceLimit a (effScaleExponent lam₀) u)) :=
  ⟨fun n ↦ recoveryProfileLp a lam₀ (δ (ε n)) (ε n) u,
    (tendsto_recoveryProfileLp a hδ hu).comp hε,
    (tendsto_criticalEnergy_recoveryProfileLp hW ha hδ hu).comp hε⟩

/-- **Filter-indexed `Γ`-limsup inequality (`2026BK.tex`, Section 4.2)** along `ε → 0⁺` on the
full ambient space `Lp ℝ 2 (volume.restrict (Ioo 0 1))`. -/
theorem gamma_limsup_filter {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {α β lam₀ : ℝ} {δ : ℝ → ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀) :
    TauCeti.HasGammaLimsup (𝓝[>] (0 : ℝ))
      (fun ε ↦ criticalEnergy W a (δ ε) ε)
      (sharpInterfaceLimit a (effScaleExponent lam₀)) := by
  rw [TauCeti.hasGammaLimsup_iff]
  intro u
  by_cases hu : MeasureTheory.MemBinaryBV 0 1 u
  · exact ⟨fun ε ↦ recoveryProfileLp a lam₀ (δ ε) ε u,
      tendsto_recoveryProfileLp a hδ hu,
      (tendsto_criticalEnergy_recoveryProfileLp hW ha hδ hu).limsup_eq.le⟩
  · refine ⟨fun _ ↦ u, tendsto_const_nhds, ?_⟩
    rw [sharpInterfaceLimit_of_not_mem hu]
    exact le_top

/-- **Sequential `Γ`-limsup inequality** along any sequence `ε_n → 0⁺` on the full ambient space
`Lp ℝ 2 (volume.restrict (Ioo 0 1))`. -/
theorem gamma_limsup_atTop {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {α β lam₀ : ℝ} {δ : ℝ → ℝ} {ε : ℕ → ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ))) :
    TauCeti.HasGammaLimsup atTop
      (fun n ↦ criticalEnergy W a (δ (ε n)) (ε n))
      (sharpInterfaceLimit a (effScaleExponent lam₀)) :=
  (gamma_limsup_filter hW ha hδ).comp_tendsto hε

end PrefixInductionAndLimsup

end Papers.arxiv_2606_08134

end
