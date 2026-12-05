module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "Shock wavefronts for parabolic equations with sign-changing diffusivity", arXiv:2604.19595,
   https://arxiv.org/abs/2604.19595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19595.LeftSemiWavefront
public import Papers.arxiv_2604_19595.StepWaveProfiles

import Mathlib.Data.Finset.Sort

/-!
# Necessary Structural Conditions for Shock Wavefronts (Section 5.1)

This module formalizes under standard Lean axioms the structural necessity results of Section 5.1:
- Remark 5.1: complete classification of shock wavefronts with
  $\varphi' = 0$ a.e. under `(R)`, `(P)`, `(g)` into 1-jump $(1, 0)$ profiles (when $P(0) = P(1)$)
  and 2-jump $(1, \gamma, 0)$ profiles (when $P(0) = P(\gamma) = P(1)$), both with $c = 0$.
- Lemma 5.1: bounds $\varphi_\ell \in [0, \beta)$, $\varphi_r \in (\alpha, 1]$
  and speed-sign implications at every jump point of a shock wavefront.
- Proposition 5.1 (`\label{prop:necess}`, faithfully repaired): any shock wavefront with
  $\varphi' \not\equiv 0$ a.e. requires $P(0) < P(1)$, has a unique jump point $\xi_s$, and
  satisfies $(\varphi_\ell, \varphi_r) \in [0, \alpha] \times [\beta, 1] \setminus \{(0, 1)\}$
  with $P(\varphi_\ell) = P(\varphi_r)$.

## Main declarations

- `oneJumpStepProfile`, `twoJumpStepProfile`: stationary piecewise-constant wavefronts.
- `remark_2jumps`: Remark 5.1.
- `lemma_signC`: Lemma 5.1.
- `prop_necess`: Proposition 5.1.

## Source correspondence

- Remark 5.1 (`\label{rem:2jumps}`, lines 1182–1204): `remark_2jumps`.
- Lemma 5.1 (`\label{l:signC}`, lines 1213–1226): `lemma_signC`.
- Proposition 5.1 (`\label{prop:necess}`, lines 1233–1272): `prop_necess`.

## Formalization Notes

- Proposition 5.1(ii) (`BCM6_78.tex:1238`) contains the typographical interval $[0, \alpha] \times
  [0, \beta]$ instead of $[0, \alpha] \times [\beta, 1]$ (proved on line 1268). `prop_necess`
  formalizes the intended statement $[0, \alpha] \times [\beta, 1]$.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2604_19595

noncomputable section

section TwoJumpsRemark

variable {P g : ℝ → ℝ} {α γ β c : ℝ}

/-- Left-continuous 1-jump piecewise-constant profile jumping from $1$ to $0$ at $\xi_0$. -/
def oneJumpStepProfile (ξ₀ ξ : ℝ) : ℝ := if ξ ≤ ξ₀ then 1 else 0

theorem oneJumpStepProfile_def (ξ₀ : ℝ) :
    oneJumpStepProfile ξ₀ = fun ξ ↦ if ξ ≤ ξ₀ then 1 else 0 := by rfl

@[simp, grind =]
theorem oneJumpStepProfile_apply (ξ₀ ξ : ℝ) :
    oneJumpStepProfile ξ₀ ξ = if ξ ≤ ξ₀ then 1 else 0 := by rfl

/-- Left-continuous 2-jump piecewise-constant profile jumping from $1$ to $\gamma$ at $\xi_1$
and from $\gamma$ to $0$ at $\xi_2$. -/
def twoJumpStepProfile (γ ξ₁ ξ₂ ξ : ℝ) : ℝ :=
  if ξ ≤ ξ₁ then 1 else if ξ ≤ ξ₂ then γ else 0

theorem twoJumpStepProfile_def (γ ξ₁ ξ₂ : ℝ) :
    twoJumpStepProfile γ ξ₁ ξ₂ = fun ξ ↦ if ξ ≤ ξ₁ then 1 else if ξ ≤ ξ₂ then γ else 0 := by
  rfl

@[simp, grind =]
theorem twoJumpStepProfile_apply (γ ξ₁ ξ₂ ξ : ℝ) :
    twoJumpStepProfile γ ξ₁ ξ₂ ξ = if ξ ≤ ξ₁ then 1 else if ξ ≤ ξ₂ then γ else 0 := by rfl

theorem jumpPoints_oneJumpStepProfile (ξ₀ : ℝ) :
    jumpPoints univ (oneJumpStepProfile ξ₀) = {ξ₀} := by
  ext x
  simp only [mem_jumpPoints_iff, mem_univ, true_and, mem_singleton_iff]
  refine ⟨fun ⟨l, r, hne, hl, hr⟩ ↦ ?_, ?_⟩
  · rcases lt_trichotomy x ξ₀ with hlt | rfl | hgt
    · have hl1 : Tendsto (oneJumpStepProfile ξ₀) (𝓝[<] x) (𝓝 1) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with y hy
          rw [oneJumpStepProfile_apply, ite_eq_left ((hy : y < x).le.trans hlt.le)])
      have hr1 : Tendsto (oneJumpStepProfile ξ₀) (𝓝[>] x) (𝓝 1) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
          rw [oneJumpStepProfile_apply, ite_eq_left hy.2.le])
      exact absurd ((tendsto_nhds_unique hl hl1).trans (tendsto_nhds_unique hr hr1).symm) hne
    · rfl
    · have hl0 : Tendsto (oneJumpStepProfile ξ₀) (𝓝[<] x) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsLT hgt] with y hy
          rw [oneJumpStepProfile_apply, ite_eq_right hy.1.not_ge])
      have hr0 : Tendsto (oneJumpStepProfile ξ₀) (𝓝[>] x) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with y hy
          rw [oneJumpStepProfile_apply, ite_eq_right (hgt.trans hy).not_ge])
      exact absurd ((tendsto_nhds_unique hl hl0).trans (tendsto_nhds_unique hr hr0).symm) hne
  · rintro rfl
    refine ⟨1, 0, one_ne_zero, ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [oneJumpStepProfile_apply, ite_eq_left (hy : y < x).le]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [oneJumpStepProfile_apply, ite_eq_right (hy : x < y).not_ge]

theorem hasSingleJumpFromTo_oneJumpStepProfile (ξ₀ : ℝ) :
    HasSingleJumpFromTo (oneJumpStepProfile ξ₀) 1 0 := by
  refine ⟨ξ₀, jumpPoints_oneJumpStepProfile ξ₀, ?_, ?_⟩
  · refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [oneJumpStepProfile_apply, ite_eq_left (hy : y < ξ₀).le]
  · refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [oneJumpStepProfile_apply, ite_eq_right (hy : ξ₀ < y).not_ge]

theorem shiftEquiv_oneJumpStepProfile (ξ₀ ξ₁ : ℝ) :
    ShiftEquiv (oneJumpStepProfile ξ₀) (oneJumpStepProfile ξ₁) := by
  refine ⟨ξ₁ - ξ₀, fun ξ ↦ ?_⟩
  simp only [oneJumpStepProfile_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (by linarith)
  · exfalso; exact h1 (by linarith)
  · rfl

theorem jumpPoints_twoJumpStepProfile {γ ξ₁ ξ₂ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (h12 : ξ₁ < ξ₂) : jumpPoints univ (twoJumpStepProfile γ ξ₁ ξ₂) = {ξ₁, ξ₂} := by
  ext x
  simp only [mem_jumpPoints_iff, mem_univ, true_and, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨l, r, hne, hl, hr⟩ ↦ ?_, ?_⟩
  · rcases lt_trichotomy x ξ₁ with hlt1 | rfl | hgt1
    · have hl1 : Tendsto (twoJumpStepProfile γ ξ₁ ξ₂) (𝓝[<] x) (𝓝 1) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with y hy
          rw [twoJumpStepProfile_apply, ite_eq_left ((hy : y < x).le.trans hlt1.le)])
      have hr1 : Tendsto (twoJumpStepProfile γ ξ₁ ξ₂) (𝓝[>] x) (𝓝 1) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsGT hlt1] with y hy
          rw [twoJumpStepProfile_apply, ite_eq_left hy.2.le])
      exact absurd ((tendsto_nhds_unique hl hl1).trans (tendsto_nhds_unique hr hr1).symm) hne
    · exact Or.inl rfl
    · rcases lt_trichotomy x ξ₂ with hlt2 | rfl | hgt2
      · have hlγ : Tendsto (twoJumpStepProfile γ ξ₁ ξ₂) (𝓝[<] x) (𝓝 γ) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [Ioo_mem_nhdsLT hgt1] with y hy
            rw [twoJumpStepProfile_apply, ite_eq_right hy.1.not_ge,
              ite_eq_left (hy.2.le.trans hlt2.le)])
        have hrγ : Tendsto (twoJumpStepProfile γ ξ₁ ξ₂) (𝓝[>] x) (𝓝 γ) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [Ioo_mem_nhdsGT hlt2] with y hy
            rw [twoJumpStepProfile_apply, ite_eq_right (hgt1.trans hy.1).not_ge,
              ite_eq_left hy.2.le])
        exact absurd ((tendsto_nhds_unique hl hlγ).trans (tendsto_nhds_unique hr hrγ).symm) hne
      · exact Or.inr rfl
      · have hl0 : Tendsto (twoJumpStepProfile γ ξ₁ ξ₂) (𝓝[<] x) (𝓝 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [Ioo_mem_nhdsLT hgt2] with y hy
            rw [twoJumpStepProfile_apply, ite_eq_right (h12.trans hy.1).not_ge,
              ite_eq_right hy.1.not_ge])
        have hr0 : Tendsto (twoJumpStepProfile γ ξ₁ ξ₂) (𝓝[>] x) (𝓝 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with y hy
            rw [twoJumpStepProfile_apply, ite_eq_right ((h12.trans hgt2).trans hy).not_ge,
              ite_eq_right (hgt2.trans hy).not_ge])
        exact absurd ((tendsto_nhds_unique hl hl0).trans (tendsto_nhds_unique hr hr0).symm) hne
  · rintro (rfl | rfl)
    · refine ⟨1, γ, hγ1.ne', ?_, ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [twoJumpStepProfile_apply, ite_eq_left (hy : y < x).le]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT h12] with y hy
        rw [twoJumpStepProfile_apply, ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le]
    · refine ⟨γ, 0, hγ0.ne', ?_, ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT h12] with y hy
        rw [twoJumpStepProfile_apply, ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [twoJumpStepProfile_apply, ite_eq_right (h12.trans hy).not_ge,
          ite_eq_right (hy : x < y).not_ge]

/-- Remark 5.1: under `(R)`, `(P)`, `(g)` with $0 < \alpha < \gamma <
\beta < 1$, a shock wavefront connecting $1$ to $0$ satisfies $\varphi' = 0$ a.e. if and only if
$c = 0$ and $\varphi$ is either a 1-jump step profile $(1, 0)$ (requiring $P(0) = P(1)$) or a
2-jump step profile $(1, \gamma, 0)$ (requiring $P(0) = P(\gamma) = P(1)$). -/
theorem remark_2jumps (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hG : IsConditionG g γ) {c : ℝ} {φ : ℝ → ℝ} :
    (IsShockWavefront10 P g c φ ∧ ∀ᵐ ξ : ℝ, deriv φ ξ = 0) ↔
      c = 0 ∧
        ((P 0 = P 1 ∧ ∃ ξ₀ : ℝ, ∀ ξ : ℝ, φ ξ = oneJumpStepProfile ξ₀ ξ) ∨
         (P 0 = P γ ∧ P γ = P 1 ∧ ∃ ξ₁ ξ₂ : ℝ, ξ₁ < ξ₂ ∧
            ∀ ξ : ℝ, φ ξ = twoJumpStepProfile γ ξ₁ ξ₂ ξ)) := by
  have hγ0 : 0 < γ := hord.1.trans hord.2.1
  have hγ1 : γ < 1 := hord.2.2.1.trans hord.2.2.2
  rw [isShockWavefront10_and_ae_deriv_eq_zero_iff hR]
  constructor
  · rintro ⟨hc, m, hm, a, γs, ha_strict, ha0, ham, hγ_first, hγ_last, hγ_dec, hγ_g, hγ_P,
      hφ_eq⟩
    have hm0 : 0 < m := Nat.zero_lt_of_lt hm
    have hanti : ∀ ⦃i j : Fin m⦄, i ≤ j → γs j ≤ γs i := by
      intro i j hij
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hij : i.1 ≤ j.1)
      have hstep : ∀ k : ℕ, (hk : i.1 + k < m) → γs ⟨i.1 + k, hk⟩ ≤ γs i := by
        intro k
        induction k with
        | zero => intro hk; simp [Fin.eta]
        | succ k ih =>
          intro hk
          exact (hγ_dec (i.1 + k) hk).le.trans (ih (by omega))
      have hj_eq : j = ⟨i.1 + d, by omega⟩ := Fin.ext hd
      rw [hj_eq]
      exact hstep d (by omega)
    have hγ_rng : ∀ k : Fin m, γs k ∈ Icc (0 : ℝ) 1 := fun k ↦
      ⟨hγ_last ▸ hanti (Fin.mk_le_mk.mpr (by omega)),
        hγ_first ▸ hanti (Fin.mk_le_mk.mpr (Nat.zero_le k.1))⟩
    have hm_le : m ≤ 3 := by
      by_contra! hm4
      have h10 : γs ⟨1, by omega⟩ < 1 := hγ_first ▸ hγ_dec 0 (by omega)
      have h21 : γs ⟨2, by omega⟩ < γs ⟨1, by omega⟩ := hγ_dec 1 (by omega)
      have h0_lt2 : 0 < γs ⟨2, by omega⟩ := by
        have h32 : γs ⟨3, by omega⟩ < γs ⟨2, by omega⟩ := hγ_dec 2 (by omega)
        have hlast3 : γs ⟨m - 1, by omega⟩ ≤ γs ⟨3, by omega⟩ :=
          hanti (Fin.mk_le_mk.mpr (by omega))
        linarith [hγ_last]
      have hz1 := (hG.eq_zero_iff_of_mem_Icc hR.2.1 hγ0 hγ1
        (hγ_rng ⟨1, by omega⟩)).mp (hγ_g ⟨1, by omega⟩)
      have hz2 := (hG.eq_zero_iff_of_mem_Icc hR.2.1 hγ0 hγ1
        (hγ_rng ⟨2, by omega⟩)).mp (hγ_g ⟨2, by omega⟩)
      rcases hz1 with h1 | h1 | h1 <;> rcases hz2 with h2 | h2 | h2 <;> linarith
    have hm23 : m = 2 ∨ m = 3 := by omega
    refine ⟨hc, ?_⟩
    rcases hm23 with rfl | rfl
    · refine Or.inl ⟨?_, ?_⟩
      · have h0_eq : γs ⟨1, by omega⟩ = 0 := hγ_last
        have h1_eq : γs ⟨0, by omega⟩ = 1 := hγ_first
        rw [← h0_eq, hγ_P ⟨1, by omega⟩, h1_eq]
      · have ha1_bot : ⊥ < a 1 :=
          (bot_le : ⊥ ≤ a 0).trans_lt (ha_strict (by decide : (0 : Fin 3) < 1))
        have ha1_top : a 1 < ⊤ := (ha_strict (by decide : (1 : Fin 3) < 2)).trans_le le_top
        set ξ₀ := (a 1).toReal
        have ha1_eq : a 1 = (ξ₀ : EReal) := (EReal.coe_toReal ha1_top.ne ha1_bot.ne').symm
        refine ⟨ξ₀, fun ξ ↦ ?_⟩
        rw [hφ_eq ξ, oneJumpStepProfile_apply]
        by_cases hle : ξ ≤ ξ₀
        · rw [ite_eq_left hle]
          have hlo : a (0 : Fin 2).castSucc < (ξ : EReal) := ha0 ▸ EReal.bot_lt_coe ξ
          have hhi : (ξ : EReal) ≤ a (0 : Fin 2).succ := by
            change (ξ : EReal) ≤ a 1
            rw [ha1_eq, EReal.coe_le_coe_iff]; exact hle
          exact (stepWaveProfile_eq_of_mem_Ioc ha_strict γs hlo hhi).trans hγ_first
        · rw [ite_eq_right hle]
          have hlo : a (1 : Fin 2).castSucc < (ξ : EReal) := by
            change a 1 < (ξ : EReal)
            rw [ha1_eq, EReal.coe_lt_coe_iff]; exact lt_of_not_ge hle
          have hhi : (ξ : EReal) ≤ a (1 : Fin 2).succ := by
            change (ξ : EReal) ≤ a (Fin.last 2)
            rw [ham]
            exact (EReal.coe_lt_top ξ).le
          exact (stepWaveProfile_eq_of_mem_Ioc ha_strict γs hlo hhi).trans hγ_last
    · have hγ1_val : γs ⟨1, by omega⟩ = γ := by
        have h10 : γs ⟨1, by omega⟩ < 1 := hγ_first ▸ hγ_dec 0 (by omega)
        have h21 : 0 < γs ⟨1, by omega⟩ := hγ_last ▸ hγ_dec 1 (by omega)
        rcases (hG.eq_zero_iff_of_mem_Icc hR.2.1 hγ0 hγ1
          (hγ_rng ⟨1, by omega⟩)).mp (hγ_g ⟨1, by omega⟩) with h | h | h
        · linarith
        · exact h
        · linarith
      refine Or.inr ⟨?_, ?_, ?_⟩
      · have h0_eq : γs ⟨2, by omega⟩ = 0 := hγ_last
        calc P 0 = P (γs ⟨2, by omega⟩) := by rw [h0_eq]
          _ = P (γs ⟨0, by omega⟩) := hγ_P ⟨2, by omega⟩
          _ = P (γs ⟨1, by omega⟩) := (hγ_P ⟨1, by omega⟩).symm
          _ = P γ := by rw [hγ1_val]
      · calc P γ = P (γs ⟨1, by omega⟩) := by rw [hγ1_val]
          _ = P (γs ⟨0, by omega⟩) := hγ_P ⟨1, by omega⟩
          _ = P 1 := by rw [hγ_first]
      · have ha1_bot : ⊥ < a 1 :=
          (bot_le : ⊥ ≤ a 0).trans_lt (ha_strict (by decide : (0 : Fin 4) < 1))
        have ha1_top : a 1 < ⊤ := (ha_strict (by decide : (1 : Fin 4) < 3)).trans_le le_top
        have ha2_bot : ⊥ < a 2 :=
          (bot_le : ⊥ ≤ a 0).trans_lt (ha_strict (by decide : (0 : Fin 4) < 2))
        have ha2_top : a 2 < ⊤ := (ha_strict (by decide : (2 : Fin 4) < 3)).trans_le le_top
        set ξ₁ := (a 1).toReal
        set ξ₂ := (a 2).toReal
        have ha1_eq : a 1 = (ξ₁ : EReal) := (EReal.coe_toReal ha1_top.ne ha1_bot.ne').symm
        have ha2_eq : a 2 = (ξ₂ : EReal) := (EReal.coe_toReal ha2_top.ne ha2_bot.ne').symm
        have h12 : ξ₁ < ξ₂ := by
          rw [← EReal.coe_lt_coe_iff, ← ha1_eq, ← ha2_eq]
          exact ha_strict (by decide : (1 : Fin 4) < 2)
        refine ⟨ξ₁, ξ₂, h12, fun ξ ↦ ?_⟩
        rw [hφ_eq ξ, twoJumpStepProfile_apply]
        by_cases hle1 : ξ ≤ ξ₁
        · rw [ite_eq_left hle1]
          have hlo : a (0 : Fin 3).castSucc < (ξ : EReal) := ha0 ▸ EReal.bot_lt_coe ξ
          have hhi : (ξ : EReal) ≤ a (0 : Fin 3).succ := by
            change (ξ : EReal) ≤ a 1; rw [ha1_eq, EReal.coe_le_coe_iff]; exact hle1
          exact (stepWaveProfile_eq_of_mem_Ioc ha_strict γs hlo hhi).trans hγ_first
        · rw [ite_eq_right hle1]
          by_cases hle2 : ξ ≤ ξ₂
          · rw [ite_eq_left hle2]
            have hlo : a (1 : Fin 3).castSucc < (ξ : EReal) := by
              change a 1 < (ξ : EReal); rw [ha1_eq, EReal.coe_lt_coe_iff]; exact lt_of_not_ge hle1
            have hhi : (ξ : EReal) ≤ a (1 : Fin 3).succ := by
              change (ξ : EReal) ≤ a 2; rw [ha2_eq, EReal.coe_le_coe_iff]; exact hle2
            exact (stepWaveProfile_eq_of_mem_Ioc ha_strict γs hlo hhi).trans hγ1_val
          · rw [ite_eq_right hle2]
            have hlo : a (2 : Fin 3).castSucc < (ξ : EReal) := by
              change a 2 < (ξ : EReal); rw [ha2_eq, EReal.coe_lt_coe_iff]; exact lt_of_not_ge hle2
            have hhi : (ξ : EReal) ≤ a (2 : Fin 3).succ := by
              change (ξ : EReal) ≤ a 3; rw [show (3 : Fin 4) = Fin.last 3 from rfl, ham]
              exact (EReal.coe_lt_top ξ).le
            exact (stepWaveProfile_eq_of_mem_Ioc ha_strict γs hlo hhi).trans hγ_last
  · rintro ⟨hc, ⟨hP01, ξ₀, hφ_eq⟩ | ⟨hP0γ, hPγ1, ξ₁, ξ₂, h12, hφ_eq⟩⟩
    · refine ⟨hc, 2, by norm_num, ![⊥, (ξ₀ : EReal), ⊤], ![1, 0], ?_, rfl, rfl, rfl, rfl, ?_, ?_,
        ?_, fun ξ ↦ ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [EReal.bot_lt_coe, EReal.coe_lt_top]
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0; norm_num
      · intro k; fin_cases k <;> simp [hG.2.1, hG.1]
      · intro k; fin_cases k <;> simp [hP01]
      · rw [hφ_eq ξ, oneJumpStepProfile_apply]
        by_cases hle : ξ ≤ ξ₀
        · rw [ite_eq_left hle]
          exact (stepWaveProfile_eq_of_mem_Ioc (k := (0 : Fin 2))
            (by intro i j hij; fin_cases i <;> fin_cases j <;>
              simp_all [EReal.bot_lt_coe, EReal.coe_lt_top]) ![1, 0]
            (EReal.bot_lt_coe ξ) (EReal.coe_le_coe_iff.mpr hle)).symm
        · rw [ite_eq_right hle]
          exact (stepWaveProfile_eq_of_mem_Ioc (k := (1 : Fin 2))
            (by intro i j hij; fin_cases i <;> fin_cases j <;>
              simp_all [EReal.bot_lt_coe, EReal.coe_lt_top]) ![1, 0]
            (EReal.coe_lt_coe_iff.mpr (lt_of_not_ge hle)) (EReal.coe_lt_top ξ).le).symm
    · have ha_strict : StrictMono (![⊥, (ξ₁ : EReal), (ξ₂ : EReal), ⊤] : Fin 4 → EReal) := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [EReal.bot_lt_coe, EReal.coe_lt_top]
      refine ⟨hc, 3, by norm_num, ![⊥, (ξ₁ : EReal), (ξ₂ : EReal), ⊤], ![1, γ, 0],
        ha_strict, rfl, rfl, rfl, rfl, ?_, ?_, ?_, fun ξ ↦ ?_⟩
      · intro k hk
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · simpa using hγ1
        · simpa using hγ0
      · intro k
        fin_cases k
        · simpa using hG.2.1
        · simpa using hG.zero_at_gamma hR.2.1 hγ0 hγ1
        · simpa using hG.1
      · intro k
        fin_cases k
        · rfl
        · simpa using hPγ1
        · simpa using hP0γ.trans hPγ1
      · rw [hφ_eq ξ, twoJumpStepProfile_apply]
        by_cases hle1 : ξ ≤ ξ₁
        · rw [ite_eq_left hle1]
          exact (stepWaveProfile_eq_of_mem_Ioc (k := (0 : Fin 3)) ha_strict ![1, γ, 0]
            (EReal.bot_lt_coe ξ) (EReal.coe_le_coe_iff.mpr hle1)).symm
        · rw [ite_eq_right hle1]
          by_cases hle2 : ξ ≤ ξ₂
          · rw [ite_eq_left hle2]
            exact (stepWaveProfile_eq_of_mem_Ioc (k := (1 : Fin 3)) ha_strict ![1, γ, 0]
              (EReal.coe_lt_coe_iff.mpr (lt_of_not_ge hle1))
              (EReal.coe_le_coe_iff.mpr hle2)).symm
          · rw [ite_eq_right hle2]
            exact (stepWaveProfile_eq_of_mem_Ioc (k := (2 : Fin 3)) ha_strict ![1, γ, 0]
              (EReal.coe_lt_coe_iff.mpr (lt_of_not_ge hle2)) (EReal.coe_lt_top ξ).le).symm

end TwoJumpsRemark

section JumpBoundsAndNecessity

variable {P g : ℝ → ℝ} {α γ β c : ℝ}

private lemma rightLim_lt_leftLim_of_isShockWavefront10 {φ : ℝ → ℝ}
    (hwf : IsShockWavefront10 P g c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints univ φ) :
    0 ≤ rightLim φ ξ_s ∧ rightLim φ ξ_s < leftLim φ ξ_s ∧ leftLim φ ξ_s ≤ 1 := by
  have hanti : Antitone φ := hwf.1.antitone
  have hjp := (mem_jumpPoints_iff.mp hξ_s).2
  have hl_ten := tendsto_leftLim_of_isJumpPoint hjp
  have hr_ten := tendsto_rightLim_of_isJumpPoint hjp
  have h0_le : 0 ≤ rightLim φ ξ_s :=
    ge_of_tendsto hr_ten <| by
      filter_upwards [self_mem_nhdsWithin] with y _
      exact (hwf.1.1.2.1.1 y (mem_univ y)).1
  have hle_1 : leftLim φ ξ_s ≤ 1 :=
    le_of_tendsto hl_ten <| by
      filter_upwards [self_mem_nhdsWithin] with x _
      exact (hwf.1.1.2.1.1 x (mem_univ x)).2
  have hr_le_l : rightLim φ ξ_s ≤ leftLim φ ξ_s := by
    refine ge_of_tendsto hl_ten ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    refine le_of_tendsto hr_ten ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hanti ((hx : x < ξ_s).le.trans (hy : ξ_s < y).le)
  exact ⟨h0_le, lt_of_le_of_ne hr_le_l (leftLim_ne_rightLim_of_isJumpPoint hjp).symm, hle_1⟩

private lemma rightLim_ge_of_isShockWavefront10_lt {φ : ℝ → ℝ}
    (hwf : IsShockWavefront10 P g c φ) {ξ₁ ξ₂ : ℝ} (h1 : ξ₁ ∈ jumpPoints univ φ)
    (h2 : ξ₂ ∈ jumpPoints univ φ) (h12 : ξ₁ < ξ₂) :
    leftLim φ ξ₂ ≤ rightLim φ ξ₁ := by
  have hanti : Antitone φ := hwf.1.antitone
  have hm1 : (ξ₁ + ξ₂) / 2 ∈ Ioo ξ₁ ξ₂ := ⟨by linarith, by linarith⟩
  have hL : leftLim φ ξ₂ ≤ φ ((ξ₁ + ξ₂) / 2) :=
    le_of_tendsto (tendsto_leftLim_of_isJumpPoint (mem_jumpPoints_iff.mp h2).2) <| by
      filter_upwards [Ioo_mem_nhdsLT hm1.2] with x hx
      exact hanti hx.1.le
  have hR : φ ((ξ₁ + ξ₂) / 2) ≤ rightLim φ ξ₁ :=
    ge_of_tendsto (tendsto_rightLim_of_isJumpPoint (mem_jumpPoints_iff.mp h1).2) <| by
      filter_upwards [Ioo_mem_nhdsGT hm1.1] with y hy
      exact hanti hy.2.le
  exact hL.trans hR

private lemma rightLim_mem_Ico_beta_and_leftLim_mem_Ioc_alpha (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) {φ : ℝ → ℝ}
    (hwf : IsShockWavefront10 P g c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints univ φ) :
    rightLim φ ξ_s ∈ Ico 0 β ∧ leftLim φ ξ_s ∈ Ioc α 1 := by
  obtain ⟨h0, hrl, h1⟩ := rightLim_lt_leftLim_of_isShockWavefront10 hwf hξ_s
  have hPeq := hwf.1.1.potential_rightLim_eq_leftLim hR.1 hR.2.1 hξ_s
  have hαβ : α < β := hord.2.1.trans hord.2.2.1
  have hlt_β : rightLim φ ξ_s < β := by
    by_contra! hβ_le
    have hsm := strictMonoOn_potential_Icc_beta_one hR.1 hord.1 hαβ hP
    exact (hsm ⟨hβ_le, (hrl.le.trans h1)⟩ ⟨hβ_le.trans hrl.le, h1⟩ hrl).ne hPeq
  have hgt_α : α < leftLim φ ξ_s := by
    by_contra! hle_α
    have hsm := strictMonoOn_potential_Icc_zero_alpha hR.1 hαβ hord.2.2.2 hP
    exact (hsm ⟨h0, hrl.le.trans hle_α⟩ ⟨h0.trans hrl.le, hle_α⟩ hrl).ne hPeq
  exact ⟨⟨h0, hlt_β⟩, ⟨hgt_α, h1⟩⟩

private lemma not_jump_sub_Icc_alpha_beta (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) {φ : ℝ → ℝ}
    (hwf : IsShockWavefront10 P g c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints univ φ) :
    ¬ (α ≤ rightLim φ ξ_s ∧ leftLim φ ξ_s ≤ β) := by
  rintro ⟨hα, hβ⟩
  obtain ⟨_, hrl, _⟩ := rightLim_lt_leftLim_of_isShockWavefront10 hwf hξ_s
  have hPeq := hwf.1.1.potential_rightLim_eq_leftLim hR.1 hR.2.1 hξ_s
  have hsa := strictAntiOn_potential_Icc_alpha_beta hR.1 hord.1 hord.2.2.2 hP
  exact (hsa ⟨hα, hrl.le.trans hβ⟩ ⟨hα.trans hrl.le, hβ⟩ hrl).ne' hPeq

private lemma eventually_mem_contLocus_nhdsLT {P g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (htw : IsTravelingWave P g univ c φ) (ξ_s : ℝ) :
    ∀ᶠ x in 𝓝[<] ξ_s, x ∈ contLocus univ φ := by
  have hclosed : IsClosed (jumpPoints univ φ \ {ξ_s}) :=
    (htw.2.1.2.1.subset Set.sdiff_subset).isClosed
  have hcompl : (jumpPoints univ φ \ {ξ_s})ᶜ ∈ 𝓝 ξ_s :=
    hclosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
  filter_upwards [nhdsWithin_le_nhds hcompl, self_mem_nhdsWithin] with x hx hlt
  refine ⟨mem_univ x, fun hjp ↦ hx ⟨hjp, hlt.ne⟩⟩

private lemma eventually_mem_contLocus_nhdsGT {P g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (htw : IsTravelingWave P g univ c φ) (ξ_s : ℝ) :
    ∀ᶠ x in 𝓝[>] ξ_s, x ∈ contLocus univ φ := by
  have hclosed : IsClosed (jumpPoints univ φ \ {ξ_s}) :=
    (htw.2.1.2.1.subset Set.sdiff_subset).isClosed
  have hcompl : (jumpPoints univ φ \ {ξ_s})ᶜ ∈ 𝓝 ξ_s :=
    hclosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
  filter_upwards [nhdsWithin_le_nhds hcompl, self_mem_nhdsWithin] with x hx hgt
  refine ⟨mem_univ x, fun hjp ↦ hx ⟨hjp, hgt.ne'⟩⟩

private lemma deriv_potential_comp_nonpos_of_locally_in_Icc_mono {φ : ℝ → ℝ}
    (hφ_anti : Antitone φ) {a b : ℝ} (hP_mono : MonotoneOn P (Icc a b))
    {ξ : ℝ} (hdiff : DifferentiableAt ℝ (P ∘ φ) ξ)
    (hmem : ∀ᶠ x in 𝓝 ξ, φ x ∈ Icc a b) : deriv (P ∘ φ) ξ ≤ 0 := by
  have ht : Tendsto (fun s : ℝ ↦ ξ + s) (𝓝[>] 0) (𝓝 ξ) := by
    simpa using (tendsto_const_nhds (x := ξ)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
  have hmem_add : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ (ξ + s) ∈ Icc a b := hmem.filter_mono ht
  have hξ_mem : φ ξ ∈ Icc a b := hmem.self_of_nhds
  refine le_of_tendsto hdiff.hasDerivAt.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin, hmem_add] with s hs hs_mem
  have hs_pos : (0 : ℝ) < s := hs
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs_pos.le)
    (sub_nonpos.mpr (hP_mono hs_mem hξ_mem (hφ_anti (by linarith))))

private lemma deriv_potential_comp_nonneg_of_locally_in_Icc_anti {φ : ℝ → ℝ}
    (hφ_anti : Antitone φ) {a b : ℝ} (hP_anti : AntitoneOn P (Icc a b))
    {ξ : ℝ} (hdiff : DifferentiableAt ℝ (P ∘ φ) ξ)
    (hmem : ∀ᶠ x in 𝓝 ξ, φ x ∈ Icc a b) : 0 ≤ deriv (P ∘ φ) ξ := by
  have ht : Tendsto (fun s : ℝ ↦ ξ + s) (𝓝[>] 0) (𝓝 ξ) := by
    simpa using (tendsto_const_nhds (x := ξ)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
  have hmem_add : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ (ξ + s) ∈ Icc a b := hmem.filter_mono ht
  have hξ_mem : φ ξ ∈ Icc a b := hmem.self_of_nhds
  refine ge_of_tendsto hdiff.hasDerivAt.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin, hmem_add] with s hs hs_mem
  have hs_pos : (0 : ℝ) < s := hs
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hs_pos.le)
    (sub_nonneg.mpr (hP_anti hs_mem hξ_mem (hφ_anti (by linarith))))

private lemma leftLim_deriv_potential_comp_nonpos_of_gt_beta (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) {φ : ℝ → ℝ}
    (hwf : IsShockWavefront10 P g c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints univ φ)
    (hgt : β < leftLim φ ξ_s) : leftLim (deriv (P ∘ φ)) ξ_s ≤ 0 := by
  have htw := hwf.1.1
  have hjp := (mem_jumpPoints_iff.mp hξ_s).2
  have hten := htw.tendsto_deriv_potential_comp_nhdsLT hR.1 hR.2.1 hξ_s
  have hP_mono := (strictMonoOn_potential_Icc_beta_one hR.1 hord.1
    (hord.2.1.trans hord.2.2.1) hP).monotoneOn
  have hopen_cl : IsOpen (contLocus univ φ) := htw.2.1.isOpen_contLocus isOpen_univ
  have hc1 := htw.contDiffOn_potential_comp_contLocus hR.1 hR.2.1
  refine le_of_tendsto hten ?_
  filter_upwards [eventually_mem_contLocus_nhdsLT htw ξ_s,
    (tendsto_leftLim_of_isJumpPoint hjp) (Ioi_mem_nhds hgt)] with x hx_cl hβx
  have hdiff : DifferentiableAt ℝ (P ∘ φ) x :=
    (hc1.differentiableOn one_ne_zero x hx_cl).differentiableAt (hopen_cl.mem_nhds hx_cl)
  have hmem : ∀ᶠ y in 𝓝 x, φ y ∈ Icc β 1 := by
    filter_upwards [(htw.2.1.2.2.1 x hx_cl).tendsto (Ioi_mem_nhds hβx)] with y hy
    exact ⟨hy.le, (htw.2.1.1 y (mem_univ y)).2⟩
  exact deriv_potential_comp_nonpos_of_locally_in_Icc_mono hwf.1.antitone hP_mono hdiff hmem

private lemma rightLim_deriv_potential_comp_nonpos_of_lt_alpha (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) {φ : ℝ → ℝ}
    (hwf : IsShockWavefront10 P g c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints univ φ)
    (hlt : rightLim φ ξ_s < α) : rightLim (deriv (P ∘ φ)) ξ_s ≤ 0 := by
  have htw := hwf.1.1
  have hjp := (mem_jumpPoints_iff.mp hξ_s).2
  have hten := htw.tendsto_deriv_potential_comp_nhdsGT hR.1 hR.2.1 hξ_s
  have hP_mono := (strictMonoOn_potential_Icc_zero_alpha hR.1
    (hord.2.1.trans hord.2.2.1) hord.2.2.2 hP).monotoneOn
  have hopen_cl : IsOpen (contLocus univ φ) := htw.2.1.isOpen_contLocus isOpen_univ
  have hc1 := htw.contDiffOn_potential_comp_contLocus hR.1 hR.2.1
  refine le_of_tendsto hten ?_
  filter_upwards [eventually_mem_contLocus_nhdsGT htw ξ_s,
    (tendsto_rightLim_of_isJumpPoint hjp) (Iio_mem_nhds hlt)] with x hx_cl hxα
  have hdiff : DifferentiableAt ℝ (P ∘ φ) x :=
    (hc1.differentiableOn one_ne_zero x hx_cl).differentiableAt (hopen_cl.mem_nhds hx_cl)
  have hmem : ∀ᶠ y in 𝓝 x, φ y ∈ Icc 0 α := by
    filter_upwards [(htw.2.1.2.2.1 x hx_cl).tendsto (Iio_mem_nhds hxα)] with y hy
    exact ⟨(htw.2.1.1 y (mem_univ y)).1, hy.le⟩
  exact deriv_potential_comp_nonpos_of_locally_in_Icc_mono hwf.1.antitone hP_mono hdiff hmem

private lemma rightLim_deriv_potential_comp_nonneg_of_mem_Ioo (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) {φ : ℝ → ℝ}
    (hwf : IsShockWavefront10 P g c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints univ φ)
    (hmem_Ioo : rightLim φ ξ_s ∈ Ioo α β) : 0 ≤ rightLim (deriv (P ∘ φ)) ξ_s := by
  have htw := hwf.1.1
  have hjp := (mem_jumpPoints_iff.mp hξ_s).2
  have hten := htw.tendsto_deriv_potential_comp_nhdsGT hR.1 hR.2.1 hξ_s
  have hP_anti := (strictAntiOn_potential_Icc_alpha_beta hR.1 hord.1 hord.2.2.2 hP).antitoneOn
  have hopen_cl : IsOpen (contLocus univ φ) := htw.2.1.isOpen_contLocus isOpen_univ
  have hc1 := htw.contDiffOn_potential_comp_contLocus hR.1 hR.2.1
  refine ge_of_tendsto hten ?_
  filter_upwards [eventually_mem_contLocus_nhdsGT htw ξ_s,
    (tendsto_rightLim_of_isJumpPoint hjp) (Ioo_mem_nhds hmem_Ioo.1 hmem_Ioo.2)] with x hx_cl hx_Ioo
  have hdiff : DifferentiableAt ℝ (P ∘ φ) x :=
    (hc1.differentiableOn one_ne_zero x hx_cl).differentiableAt (hopen_cl.mem_nhds hx_cl)
  have hmem : ∀ᶠ y in 𝓝 x, φ y ∈ Icc α β := by
    filter_upwards [(htw.2.1.2.2.1 x hx_cl).tendsto (Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2)] with y hy
    exact Ioo_subset_Icc_self hy
  exact deriv_potential_comp_nonneg_of_locally_in_Icc_anti hwf.1.antitone hP_anti hdiff hmem

private lemma leftLim_deriv_potential_comp_nonneg_of_mem_Ioo (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) {φ : ℝ → ℝ}
    (hwf : IsShockWavefront10 P g c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints univ φ)
    (hmem_Ioo : leftLim φ ξ_s ∈ Ioo α β) : 0 ≤ leftLim (deriv (P ∘ φ)) ξ_s := by
  have htw := hwf.1.1
  have hjp := (mem_jumpPoints_iff.mp hξ_s).2
  have hten := htw.tendsto_deriv_potential_comp_nhdsLT hR.1 hR.2.1 hξ_s
  have hP_anti := (strictAntiOn_potential_Icc_alpha_beta hR.1 hord.1 hord.2.2.2 hP).antitoneOn
  have hopen_cl : IsOpen (contLocus univ φ) := htw.2.1.isOpen_contLocus isOpen_univ
  have hc1 := htw.contDiffOn_potential_comp_contLocus hR.1 hR.2.1
  refine ge_of_tendsto hten ?_
  filter_upwards [eventually_mem_contLocus_nhdsLT htw ξ_s,
    (tendsto_leftLim_of_isJumpPoint hjp) (Ioo_mem_nhds hmem_Ioo.1 hmem_Ioo.2)] with x hx_cl hx_Ioo
  have hdiff : DifferentiableAt ℝ (P ∘ φ) x :=
    (hc1.differentiableOn one_ne_zero x hx_cl).differentiableAt (hopen_cl.mem_nhds hx_cl)
  have hmem : ∀ᶠ y in 𝓝 x, φ y ∈ Icc α β := by
    filter_upwards [(htw.2.1.2.2.1 x hx_cl).tendsto (Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2)] with y hy
    exact Ioo_subset_Icc_self hy
  exact deriv_potential_comp_nonneg_of_locally_in_Icc_anti hwf.1.antitone hP_anti hdiff hmem

/-- Lemma 5.1: at any jump point $\xi_s$ of a shock wavefront connecting $1$
to $0$ under `(R)`, `(P)`, `(g)`, the right limit $\varphi_\ell = \varphi(\xi_s^+)$ lies in
$[0, \beta)$ (forcing $c \ge 0$ if $\varphi_\ell \in (\alpha, \beta)$), and the left limit
$\varphi_r = \varphi(\xi_s^-)$ lies in $(\alpha, 1]$ (forcing $c \le 0$ if
$\varphi_r \in (\alpha, \beta)$). -/
theorem lemma_signC (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) {c : ℝ} {φ : ℝ → ℝ}
    (hwf : IsShockWavefront10 P g c φ) {ξ_s : ℝ} (hξ_s : ξ_s ∈ jumpPoints univ φ) :
    (rightLim φ ξ_s ∈ Ico 0 β ∧ (rightLim φ ξ_s ∈ Ioo α β → 0 ≤ c)) ∧
      (leftLim φ ξ_s ∈ Ioc α 1 ∧ (leftLim φ ξ_s ∈ Ioo α β → c ≤ 0)) := by
  obtain ⟨hr_mem, hl_mem⟩ := rightLim_mem_Ico_beta_and_leftLim_mem_Ioc_alpha hR hord hP hwf hξ_s
  obtain ⟨_, hrl, _⟩ := rightLim_lt_leftLim_of_isShockWavefront10 hwf hξ_s
  have hc_eq := hwf.1.1.speed_eq_neg_sub_div_leftLim_sub_rightLim hR.1 hR.2.1 hξ_s
  have hden_pos : 0 < leftLim φ ξ_s - rightLim φ ξ_s := sub_pos.mpr hrl
  refine ⟨⟨hr_mem, fun hr_Ioo ↦ ?_⟩, ⟨hl_mem, fun hl_Ioo ↦ ?_⟩⟩
  · have hno := not_jump_sub_Icc_alpha_beta hR hord hP hwf hξ_s
    have hgt_β : β < leftLim φ ξ_s := by
      by_contra! hle_β
      exact hno ⟨hr_Ioo.1.le, hle_β⟩
    have hL_nonpos := leftLim_deriv_potential_comp_nonpos_of_gt_beta hR hord hP hwf hξ_s hgt_β
    have hR_nonneg := rightLim_deriv_potential_comp_nonneg_of_mem_Ioo hR hord hP hwf hξ_s hr_Ioo
    rw [hc_eq]
    exact div_nonneg (by linarith) hden_pos.le
  · have hno := not_jump_sub_Icc_alpha_beta hR hord hP hwf hξ_s
    have hlt_α : rightLim φ ξ_s < α := by
      by_contra! hge_α
      exact hno ⟨hge_α, hl_Ioo.2.le⟩
    have hL_nonneg := leftLim_deriv_potential_comp_nonneg_of_mem_Ioo hR hord hP hwf hξ_s hl_Ioo
    have hR_nonpos := rightLim_deriv_potential_comp_nonpos_of_lt_alpha hR hord hP hwf hξ_s hlt_α
    rw [hc_eq]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le

private lemma eq_one_on_Iio_of_leftLim_eq_one {φ : ℝ → ℝ} (hanti : Antitone φ)
    (hle1 : ∀ ξ : ℝ, φ ξ ≤ 1) {ξ₁ : ℝ} (hjp : IsJumpPoint φ ξ₁) (hlim : leftLim φ ξ₁ = 1) :
    ∀ ξ < ξ₁, φ ξ = 1 := by
  intro ξ hξ
  refine le_antisymm (hle1 ξ) ?_
  have hten := tendsto_leftLim_of_isJumpPoint hjp
  rw [hlim] at hten
  refine le_of_tendsto hten ?_
  filter_upwards [Ioo_mem_nhdsLT hξ] with x hx
  exact hanti hx.1.le

private lemma eq_zero_on_Ioi_of_rightLim_eq_zero {φ : ℝ → ℝ} (hanti : Antitone φ)
    (h0le : ∀ ξ : ℝ, 0 ≤ φ ξ) {ξ₂ : ℝ} (hjp : IsJumpPoint φ ξ₂) (hlim : rightLim φ ξ₂ = 0) :
    ∀ ξ > ξ₂, φ ξ = 0 := by
  intro ξ hξ
  refine le_antisymm ?_ (h0le ξ)
  have hten := tendsto_rightLim_of_isJumpPoint hjp
  rw [hlim] at hten
  refine ge_of_tendsto hten ?_
  filter_upwards [Ioo_mem_nhdsGT hξ] with x hx
  exact hanti hx.2.le

private lemma subsingleton_jumpPoints_of_not_ae_deriv_zero (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {c : ℝ} {φ : ℝ → ℝ} (hwf : IsShockWavefront10 P g c φ)
    (hne_ae : ¬ ∀ᵐ ξ : ℝ, deriv φ ξ = 0) : (jumpPoints univ φ).Subsingleton := by
  by_contra hnot
  rw [Set.not_subsingleton_iff] at hnot
  obtain ⟨ξ₁', hξ₁', ξ₂', hξ₂', hne'⟩ := hnot
  wlog h12 : ξ₁' < ξ₂' generalizing ξ₁' ξ₂'
  · exact this ξ₂' hξ₂' ξ₁' hξ₁' hne'.symm (lt_of_le_of_ne (le_of_not_gt h12) hne'.symm)
  have hl2_le_r1 : leftLim φ ξ₂' ≤ rightLim φ ξ₁' :=
    rightLim_ge_of_isShockWavefront10_lt hwf hξ₁' hξ₂' h12
  have hsig1 := lemma_signC hR hord hP hwf hξ₁'
  have hsig2 := lemma_signC hR hord hP hwf hξ₂'
  have hr1_Ioo : rightLim φ ξ₁' ∈ Ioo α β := ⟨hsig2.2.1.1.trans_le hl2_le_r1, hsig1.1.1.2⟩
  have hl2_Ioo : leftLim φ ξ₂' ∈ Ioo α β := ⟨hsig2.2.1.1, hl2_le_r1.trans_lt hsig1.1.1.2⟩
  have hc : c = 0 := le_antisymm (hsig2.2.2 hl2_Ioo) (hsig1.1.2 hr1_Ioo)
  have hgt_β : β < leftLim φ ξ₁' := by
    by_contra! hle
    exact not_jump_sub_Icc_alpha_beta hR hord hP hwf hξ₁' ⟨hr1_Ioo.1.le, hle⟩
  have hlt_α : rightLim φ ξ₂' < α := by
    by_contra! hge
    exact not_jump_sub_Icc_alpha_beta hR hord hP hwf hξ₂' ⟨hge, hl2_Ioo.2.le⟩
  have hjp_eq : ∀ ξ ∈ jumpPoints univ φ, ξ = ξ₁' ∨ ξ = ξ₂' := by
    intro ξ hξ
    by_contra! hboth
    have hsig := lemma_signC hR hord hP hwf hξ
    rcases lt_or_gt_of_ne hboth.1 with hlt1 | hgt1
    · have := rightLim_ge_of_isShockWavefront10_lt hwf hξ hξ₁' hlt1
      linarith [hsig.1.1.2, hgt_β]
    · rcases lt_or_gt_of_ne hboth.2 with hlt2 | hgt2
      · have h1 := rightLim_ge_of_isShockWavefront10_lt hwf hξ₁' hξ hgt1
        have h2 := rightLim_ge_of_isShockWavefront10_lt hwf hξ hξ₂' hlt2
        exact not_jump_sub_Icc_alpha_beta hR hord hP hwf hξ
          ⟨(hsig2.2.1.1.trans_le h2).le, (h1.trans_lt hsig1.1.1.2).le⟩
      · have := rightLim_ge_of_isShockWavefront10_lt hwf hξ₂' hξ hgt2
        linarith [hsig.2.1.1, hlt_α]
  have htw := hwf.1.1
  have htw0 : IsTravelingWave P g univ 0 φ := hc ▸ htw
  have hPφ_c1 : ContDiff ℝ 1 (P ∘ φ) :=
    contDiffOn_univ.mp (htw.contDiffOn_potential_comp_of_speed_eq_zero hR.1 hR.2.1 hc)
  have hH_cont : Continuous (deriv (P ∘ φ)) := hPφ_c1.continuous_deriv le_rfl
  have hrh1 : leftLim (deriv (P ∘ φ)) ξ₁' = rightLim (deriv (P ∘ φ)) ξ₁' := by
    have h := htw.leftLim_flux_add_convection_eq_rightLim hR.1 hR.2.1 hξ₁'
    simpa [hc] using h
  have hrh2 : leftLim (deriv (P ∘ φ)) ξ₂' = rightLim (deriv (P ∘ φ)) ξ₂' := by
    have h := htw.leftLim_flux_add_convection_eq_rightLim hR.1 hR.2.1 hξ₂'
    simpa [hc] using h
  have hL1_zero : leftLim (deriv (P ∘ φ)) ξ₁' = 0 :=
    le_antisymm (leftLim_deriv_potential_comp_nonpos_of_gt_beta hR hord hP hwf hξ₁' hgt_β)
      (hrh1 ▸ rightLim_deriv_potential_comp_nonneg_of_mem_Ioo hR hord hP hwf hξ₁' hr1_Ioo)
  have hR1_zero : rightLim (deriv (P ∘ φ)) ξ₁' = 0 := hrh1.symm.trans hL1_zero
  have hL2_zero : leftLim (deriv (P ∘ φ)) ξ₂' = 0 :=
    le_antisymm (hrh2 ▸ rightLim_deriv_potential_comp_nonpos_of_lt_alpha hR hord hP hwf hξ₂' hlt_α)
      (leftLim_deriv_potential_comp_nonneg_of_mem_Ioo hR hord hP hwf hξ₂' hl2_Ioo)
  have hR2_zero : rightLim (deriv (P ∘ φ)) ξ₂' = 0 := hrh2.symm.trans hL2_zero
  have hH1 : deriv (P ∘ φ) ξ₁' = 0 := by
    have ht1 : Tendsto (deriv (P ∘ φ)) (𝓝[>] ξ₁') (𝓝 (deriv (P ∘ φ) ξ₁')) :=
      hH_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 := htw.tendsto_deriv_potential_comp_nhdsGT hR.1 hR.2.1 hξ₁'
    rw [hR1_zero] at ht2
    exact tendsto_nhds_unique ht1 ht2
  have hH2 : deriv (P ∘ φ) ξ₂' = 0 := by
    have ht1 : Tendsto (deriv (P ∘ φ)) (𝓝[<] ξ₂') (𝓝 (deriv (P ∘ φ) ξ₂')) :=
      hH_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 := htw.tendsto_deriv_potential_comp_nhdsLT hR.1 hR.2.1 hξ₂'
    rw [hL2_zero] at ht2
    exact tendsto_nhds_unique ht1 ht2
  have hl1_eq : leftLim φ ξ₁' = 1 := by
    by_contra hne1
    have hlt1 : leftLim φ ξ₁' < 1 := lt_of_le_of_ne hsig1.2.1.2 hne1
    have hsub_cl : Iio ξ₁' ⊆ contLocus univ φ := fun x hx ↦
      ⟨mem_univ x, fun hjp ↦ by
        rcases hjp_eq x hjp with rfl | rfl
        · exact absurd hx (lt_irrefl _)
        · exact absurd (hx.trans h12) (lt_irrefl _)⟩
    have htw_l : IsRegularTravelingWave P g (Iio ξ₁') 0 φ :=
      ⟨htw0.mono (isOpenInterval_Iio ξ₁') (subset_univ _),
        htw.2.1.continuousOn_contLocus.mono hsub_cl⟩
    have hnc_l : ∃ x₁ ∈ Iio ξ₁', ∃ x₂ ∈ Iio ξ₁', φ x₁ ≠ φ x₂ := by
      have hmid_lt : (leftLim φ ξ₁' + 1) / 2 < 1 := by linarith [hlt1]
      have hlt_mid : leftLim φ ξ₁' < (leftLim φ ξ₁' + 1) / 2 := by linarith [hlt1]
      obtain ⟨x₁, hx₁⟩ :=
        ((hwf.1.2.2.1.eventually (Ioi_mem_nhds hmid_lt)).and (eventually_lt_atBot ξ₁')).exists
      obtain ⟨x₂, hx₂⟩ :=
        (((tendsto_leftLim_of_isJumpPoint (mem_jumpPoints_iff.mp hξ₁').2).eventually
          (Iio_mem_nhds hlt_mid)).and (Ioo_mem_nhdsLT hx₁.2)).exists
      exact ⟨x₁, hx₁.2, x₂, hx₂.2.2, (hx₂.1.trans hx₁.1).ne'⟩
    have hsw_l : IsRegularSemiWavefrontFrom1To P g ξ₁' (leftLim φ ξ₁') 0 φ :=
      ⟨⟨htw_l, Or.inr (fun _ _ _ _ hxy ↦ hwf.1.antitone hxy), hnc_l, hwf.1.2.2.1⟩,
        tendsto_leftLim_of_isJumpPoint (mem_jumpPoints_iff.mp hξ₁').2⟩
    have hten_z := (hsw_l.extendedFluxProfile_eqOn_rightFluxSol hR hord hP hG
      ⟨hgt_β.le, hlt1⟩).2
    have hten_0 := htw.tendsto_deriv_potential_comp_nhdsLT hR.1 hR.2.1 hξ₁'
    rw [hL1_zero] at hten_0
    have hz_eq := tendsto_nhds_unique hten_z hten_0
    exact (rightFluxSol_neg hR hord hP hG 0 (leftLim φ ξ₁') ⟨hgt_β, hlt1⟩).ne hz_eq
  have hr2_eq : rightLim φ ξ₂' = 0 := by
    by_contra hne0
    have hgt0 : 0 < rightLim φ ξ₂' := lt_of_le_of_ne' hsig2.1.1.1 hne0
    have hsub_cl : Ioi ξ₂' ⊆ contLocus univ φ := fun x hx ↦
      ⟨mem_univ x, fun hjp ↦ by
        rcases hjp_eq x hjp with rfl | rfl
        · exact absurd (h12.trans hx) (lt_irrefl _)
        · exact absurd hx (lt_irrefl _)⟩
    have htw_r : IsRegularTravelingWave P g (Ioi ξ₂') 0 φ :=
      ⟨htw0.mono (isOpenInterval_Ioi ξ₂') (subset_univ _),
        htw.2.1.continuousOn_contLocus.mono hsub_cl⟩
    have hnc_r : ∃ x₁ ∈ Ioi ξ₂', ∃ x₂ ∈ Ioi ξ₂', φ x₁ ≠ φ x₂ := by
      have hmid_gt : 0 < rightLim φ ξ₂' / 2 := half_pos hgt0
      have hmid_lt : rightLim φ ξ₂' / 2 < rightLim φ ξ₂' := half_lt_self hgt0
      obtain ⟨x₁, hx₁⟩ :=
        ((hwf.1.2.2.2.eventually (Iio_mem_nhds hmid_gt)).and (eventually_gt_atTop ξ₂')).exists
      obtain ⟨x₂, hx₂⟩ :=
        (((tendsto_rightLim_of_isJumpPoint (mem_jumpPoints_iff.mp hξ₂').2).eventually
          (Ioi_mem_nhds hmid_lt)).and (Ioo_mem_nhdsGT hx₁.2)).exists
      exact ⟨x₁, hx₁.2, x₂, hx₂.2.1, (hx₁.1.trans hx₂.1).ne⟩
    have hsw_r : IsRegularSemiWavefrontTo0From P g ξ₂' (rightLim φ ξ₂') 0 φ :=
      ⟨⟨htw_r, Or.inr (fun _ _ _ _ hxy ↦ hwf.1.antitone hxy), hnc_r, hwf.1.2.2.2⟩,
        tendsto_rightLim_of_isJumpPoint (mem_jumpPoints_iff.mp hξ₂').2⟩
    have hten_z := (hsw_r.extendedFluxProfile_eqOn_leftFluxSol hR hord hP hG
      ⟨hgt0, hlt_α.le⟩).2
    have hten_0 := htw.tendsto_deriv_potential_comp_nhdsGT hR.1 hR.2.1 hξ₂'
    rw [hR2_zero] at hten_0
    have hz_eq := tendsto_nhds_unique hten_z hten_0
    exact (leftFluxSol_neg hR hord hP hG 0 (rightLim φ ξ₂') ⟨hgt0, hlt_α⟩).ne hz_eq
  have hIoo_cl : Ioo ξ₁' ξ₂' ⊆ contLocus univ φ := fun x hx ↦
    ⟨mem_univ x, fun hjp ↦ by
      rcases hjp_eq x hjp with rfl | rfl
      · exact hx.1.false
      · exact hx.2.false⟩
  have hIoo_val : ∀ x ∈ Ioo ξ₁' ξ₂', φ x ∈ Ioo α β := fun x hx ↦ by
    have hle_r1 : φ x ≤ rightLim φ ξ₁' :=
      ge_of_tendsto (tendsto_rightLim_of_isJumpPoint (mem_jumpPoints_iff.mp hξ₁').2) <| by
        filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy using hwf.1.antitone hy.2.le
    have hl2_le : leftLim φ ξ₂' ≤ φ x :=
      le_of_tendsto (tendsto_leftLim_of_isJumpPoint (mem_jumpPoints_iff.mp hξ₂').2) <| by
        filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy using hwf.1.antitone hy.1.le
    exact ⟨hl2_Ioo.1.trans_le hl2_le, hle_r1.trans_lt hr1_Ioo.2⟩
  have hIoo_reg : Ioo ξ₁' ξ₂' ⊆ regLocus P univ φ := fun x hx ↦
    mem_regLocus_iff.mpr (Or.inr ⟨hIoo_cl hx, hP.2 (φ x) (hIoo_val x hx)⟩)
  have hIoo_H_nn : ∀ x ∈ Ioo ξ₁' ξ₂', 0 ≤ deriv (P ∘ φ) x := fun x hx ↦ by
    have hopen_cl := htw.2.1.isOpen_contLocus isOpen_univ
    have hdiff : DifferentiableAt ℝ (P ∘ φ) x :=
      ((htw.contDiffOn_potential_comp_contLocus hR.1 hR.2.1).differentiableOn one_ne_zero x
        (hIoo_cl hx)).differentiableAt (hopen_cl.mem_nhds (hIoo_cl hx))
    have hmem : ∀ᶠ y in 𝓝 x, φ y ∈ Icc α β := by
      have hx_Ioo := hIoo_val x hx
      filter_upwards [(htw.2.1.2.2.1 x (hIoo_cl hx)).tendsto
        (Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2)] with y hy
      exact Ioo_subset_Icc_self hy
    exact deriv_potential_comp_nonneg_of_locally_in_Icc_anti hwf.1.antitone
      (strictAntiOn_potential_Icc_alpha_beta hR.1 hord.1 hord.2.2.2 hP).antitoneOn hdiff hmem
  have hIoo_H_da : ∀ x ∈ Ioo ξ₁' ξ₂', HasDerivAt (deriv (P ∘ φ)) (-g (φ x)) x := fun x hx ↦ by
    have hreg_open := isOpen_regLocus isOpen_univ htw.2.1 hR.1
    have hC2 := htw.contDiffOn_potential_comp_regLocus hR
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hreg_open] at hC2
    have hda := ((hC2.2.2.differentiableOn one_ne_zero x (hIoo_reg hx)).differentiableAt
      (hreg_open.mem_nhds (hIoo_reg hx))).hasDerivAt
    have hode := htw.ode_of_mem_regLocus hR (hIoo_reg hx)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hc, zero_mul, add_zero] at hode
    exact hda.congr_deriv (by linarith)
  have hIoo_gamma : ∀ η ∈ Ioo ξ₁' ξ₂', φ η = γ := by
    intro η hη
    rcases lt_trichotomy (φ η) γ with hlt_γ | heq_γ | hgt_γ
    · have hcont_seg : ContinuousOn (deriv (P ∘ φ)) (Icc η ξ₂') := hH_cont.continuousOn
      obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope (deriv (P ∘ φ)) (fun x ↦ -g (φ x)) hη.2
        hcont_seg fun x hx ↦ hIoo_H_da x ⟨hη.1.trans hx.1, hx.2⟩
      have hφθ_lt : φ θ < γ := (hwf.1.antitone hθ.1.le).trans_lt hlt_γ
      have hφθ_pos : 0 < φ θ := hord.1.trans (hIoo_val θ ⟨hη.1.trans hθ.1, hθ.2⟩).1
      have hg_neg : g (φ θ) < 0 := hG.2.2.1 (φ θ) ⟨hφθ_pos, hφθ_lt⟩
      have hdiv_pos : 0 < (deriv (P ∘ φ) ξ₂' - deriv (P ∘ φ) η) / (ξ₂' - η) := by
        rw [← hslope]; linarith
      have hH_neg : deriv (P ∘ φ) η < 0 := by
        rw [hH2, zero_sub] at hdiv_pos
        have := mul_pos hdiv_pos (sub_pos.mpr hη.2)
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hη.2.ne')] at this
        linarith
      exact absurd (hIoo_H_nn η hη) hH_neg.not_ge
    · exact heq_γ
    · have hcont_seg : ContinuousOn (deriv (P ∘ φ)) (Icc ξ₁' η) := hH_cont.continuousOn
      obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope (deriv (P ∘ φ)) (fun x ↦ -g (φ x)) hη.1
        hcont_seg fun x hx ↦ hIoo_H_da x ⟨hx.1, hx.2.trans hη.2⟩
      have hγ_lt : γ < φ θ := hgt_γ.trans_le (hwf.1.antitone hθ.2.le)
      have hφθ_lt1 : φ θ < 1 := (hIoo_val θ ⟨hθ.1, hθ.2.trans hη.2⟩).2.trans hord.2.2.2
      have hg_pos : 0 < g (φ θ) := hG.2.2.2 (φ θ) ⟨hγ_lt, hφθ_lt1⟩
      have hdiv_neg : (deriv (P ∘ φ) η - deriv (P ∘ φ) ξ₁') / (η - ξ₁') < 0 := by
        rw [← hslope]; linarith
      have hH_neg : deriv (P ∘ φ) η < 0 := by
        rw [hH1, sub_zero] at hdiv_neg
        have := mul_neg_of_neg_of_pos hdiv_neg (sub_pos.mpr hη.1)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hη.1.ne')] at this
      exact absurd (hIoo_H_nn η hη) hH_neg.not_ge
  have hae_zero : ∀ᵐ ξ : ℝ, deriv φ ξ = 0 := by
    have hnull : volume ({ξ₁', ξ₂'} : Set ℝ) = 0 :=
      (Set.toFinite ({ξ₁', ξ₂'} : Set ℝ)).countable.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ξ hξ
    have hne1 : ξ ≠ ξ₁' := fun h ↦ hξ (by simp [h])
    have hne2 : ξ ≠ ξ₂' := fun h ↦ hξ (by simp [h])
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · have hev : φ =ᶠ[𝓝 ξ] fun _ ↦ 1 := by
        filter_upwards [isOpen_Iio.mem_nhds hlt1] with y hy
        exact eq_one_on_Iio_of_leftLim_eq_one hwf.1.antitone
          (fun z ↦ (htw.2.1.1 z (mem_univ z)).2) (mem_jumpPoints_iff.mp hξ₁').2 hl1_eq y hy
      rw [hev.deriv_eq, deriv_const]
    · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · have hev : φ =ᶠ[𝓝 ξ] fun _ ↦ γ := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩] with y hy
          exact hIoo_gamma y hy
        rw [hev.deriv_eq, deriv_const]
      · have hev : φ =ᶠ[𝓝 ξ] fun _ ↦ 0 := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt2] with y hy
          exact eq_zero_on_Ioi_of_rightLim_eq_zero hwf.1.antitone
            (fun z ↦ (htw.2.1.1 z (mem_univ z)).1) (mem_jumpPoints_iff.mp hξ₂').2 hr2_eq y hy
        rw [hev.deriv_eq, deriv_const]
  exact hne_ae hae_zero

/-- Proposition 5.1 (`\label{prop:necess}`, faithfully repaired): under `(R)`, `(P)`, `(g)` with
$0 < \alpha < \gamma < \beta < 1$, any shock wavefront connecting $1$ to $0$ with
$\varphi' \not\equiv 0$ a.e. forces $P(0) < P(1)$ and has a single jump from $\varphi_r$ to
$\varphi_\ell$ with $(\varphi_\ell, \varphi_r) \in [0, \alpha] \times [\beta, 1] \setminus
\{(0, 1)\}$ and $P(\varphi_\ell) = P(\varphi_r)$. -/
theorem prop_necess (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {c : ℝ} {φ : ℝ → ℝ}
    (hwf : IsShockWavefront10 P g c φ) (hne_ae : ¬ ∀ᵐ ξ : ℝ, deriv φ ξ = 0) :
    P 0 < P 1 ∧ ∃ φ_l φ_r : ℝ,
      HasSingleJumpFromTo φ φ_r φ_l ∧ IsAdmissibleShockPair P α β φ_l φ_r ∧
        (φ_l, φ_r) ≠ (0, 1) := by
  have hsub := subsingleton_jumpPoints_of_not_ae_deriv_zero hR hord hP hG hwf hne_ae
  have hne := (isShockTravelingWave_iff_nonempty_jumpPoints.mp hwf.isShockTravelingWave).2
  obtain ⟨ξ_s, hξ_s⟩ := hne
  have hjp_eq : jumpPoints univ φ = {ξ_s} := by
    ext x
    exact ⟨fun hx ↦ hsub hx hξ_s, fun hx ↦ by rw [mem_singleton_iff] at hx; rwa [hx]⟩
  set φ_l := rightLim φ ξ_s
  set φ_r := leftLim φ ξ_s
  have hsig := lemma_signC hR hord hP hwf hξ_s
  have hl_not_Ioo : φ_l ∉ Ioo α β := by
    intro hmem
    have hc_nonneg : 0 ≤ c := hsig.1.2 hmem
    have hsub_cl : Ioi ξ_s ⊆ contLocus univ φ := fun x hx ↦
      ⟨mem_univ x, fun hjp ↦ by
        rw [hjp_eq, mem_singleton_iff] at hjp
        exact hx.ne' hjp⟩
    have htw_r : IsRegularTravelingWave P g (Ioi ξ_s) c φ :=
      ⟨hwf.1.1.mono (isOpenInterval_Ioi ξ_s) (subset_univ _),
        hwf.1.1.2.1.continuousOn_contLocus.mono hsub_cl⟩
    have hten_r : Tendsto φ (𝓝[>] ξ_s) (𝓝 φ_l) :=
      tendsto_rightLim_of_isJumpPoint (mem_jumpPoints_iff.mp hξ_s).2
    have hnc_r : ∃ x₁ ∈ Ioi ξ_s, ∃ x₂ ∈ Ioi ξ_s, φ x₁ ≠ φ x₂ := by
      have h0l : 0 < φ_l := hord.1.trans hmem.1
      obtain ⟨x₁, hx₁⟩ :=
        ((hwf.1.2.2.2.eventually (Iio_mem_nhds (half_pos h0l))).and
          (eventually_gt_atTop ξ_s)).exists
      obtain ⟨x₂, hx₂⟩ :=
        ((hten_r.eventually (Ioi_mem_nhds (half_lt_self h0l))).and
          (Ioo_mem_nhdsGT hx₁.2)).exists
      exact ⟨x₁, hx₁.2, x₂, hx₂.2.1, (hx₁.1.trans hx₂.1).ne⟩
    have hsw_r : IsRegularSemiWavefrontTo0From P g ξ_s φ_l c φ :=
      ⟨⟨htw_r, Or.inr (fun _ _ _ _ hxy ↦ hwf.1.antitone hxy), hnc_r, hwf.1.2.2.2⟩, hten_r⟩
    have hc_neg := neg_speed_of_isRegularSemiWavefrontTo0From hR hord hP hG hmem hsw_r
    linarith
  have hr_not_Ioo : φ_r ∉ Ioo α β := by
    intro hmem
    have hc_nonpos : c ≤ 0 := hsig.2.2 hmem
    have hsub_cl : Iio ξ_s ⊆ contLocus univ φ := fun x hx ↦
      ⟨mem_univ x, fun hjp ↦ by
        rw [hjp_eq, mem_singleton_iff] at hjp
        exact hx.ne hjp⟩
    have htw_l : IsRegularTravelingWave P g (Iio ξ_s) c φ :=
      ⟨hwf.1.1.mono (isOpenInterval_Iio ξ_s) (subset_univ _),
        hwf.1.1.2.1.continuousOn_contLocus.mono hsub_cl⟩
    have hten_l : Tendsto φ (𝓝[<] ξ_s) (𝓝 φ_r) :=
      tendsto_leftLim_of_isJumpPoint (mem_jumpPoints_iff.mp hξ_s).2
    have hnc_l : ∃ x₁ ∈ Iio ξ_s, ∃ x₂ ∈ Iio ξ_s, φ x₁ ≠ φ x₂ := by
      have hmid_lt : (φ_r + 1) / 2 < 1 := by linarith [hmem.2.trans hord.2.2.2]
      have hlt_mid : φ_r < (φ_r + 1) / 2 := by linarith [hmem.2.trans hord.2.2.2]
      obtain ⟨x₁, hx₁⟩ :=
        ((hwf.1.2.2.1.eventually (Ioi_mem_nhds hmid_lt)).and (eventually_lt_atBot ξ_s)).exists
      obtain ⟨x₂, hx₂⟩ :=
        ((hten_l.eventually (Iio_mem_nhds hlt_mid)).and (Ioo_mem_nhdsLT hx₁.2)).exists
      exact ⟨x₁, hx₁.2, x₂, hx₂.2.2, (hx₂.1.trans hx₁.1).ne'⟩
    have hsw_l : IsRegularSemiWavefrontFrom1To P g ξ_s φ_r c φ :=
      ⟨⟨htw_l, Or.inr (fun _ _ _ _ hxy ↦ hwf.1.antitone hxy), hnc_l, hwf.1.2.2.1⟩, hten_l⟩
    have hc_pos := pos_speed_of_isRegularSemiWavefrontFrom1To hR hord hP hG hmem hsw_l
    linarith
  have hl_Icc : φ_l ∈ Icc 0 α := ⟨hsig.1.1.1, not_lt.mp fun hlt ↦ hl_not_Ioo ⟨hlt, hsig.1.1.2⟩⟩
  have hr_Icc : φ_r ∈ Icc β 1 := ⟨not_lt.mp fun hlt ↦ hr_not_Ioo ⟨hsig.2.1.1, hlt⟩, hsig.2.1.2⟩
  have hPeq : P φ_l = P φ_r := hwf.1.1.potential_rightLim_eq_leftLim hR.1 hR.2.1 hξ_s
  have hne01 : (φ_l, φ_r) ≠ (0, 1) := by
    intro heq
    have hl0 : φ_l = 0 := congrArg Prod.fst heq
    have hr1 : φ_r = 1 := congrArg Prod.snd heq
    have hjp := (mem_jumpPoints_iff.mp hξ_s).2
    have hae_zero : ∀ᵐ ξ : ℝ, deriv φ ξ = 0 := by
      have hnull : volume ({ξ_s} : Set ℝ) = 0 :=
        (Set.toFinite ({ξ_s} : Set ℝ)).countable.measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnull] with ξ hξ
      rw [mem_compl_iff, mem_singleton_iff] at hξ
      rcases lt_or_gt_of_ne hξ with hlt | hgt
      · have hev : φ =ᶠ[𝓝 ξ] fun _ ↦ 1 := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
          exact eq_one_on_Iio_of_leftLim_eq_one hwf.1.antitone
            (fun z ↦ (hwf.1.1.2.1.1 z (mem_univ z)).2) hjp hr1 y hy
        rw [hev.deriv_eq, deriv_const]
      · have hev : φ =ᶠ[𝓝 ξ] fun _ ↦ 0 := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
          exact eq_zero_on_Ioi_of_rightLim_eq_zero hwf.1.antitone
            (fun z ↦ (hwf.1.1.2.1.1 z (mem_univ z)).1) hjp hl0 y hy
        rw [hev.deriv_eq, deriv_const]
    exact hne_ae hae_zero
  have hP01 : P 0 < P 1 := by
    have hsm0 := strictMonoOn_potential_Icc_zero_alpha hR.1 (hord.2.1.trans hord.2.2.1)
      hord.2.2.2 hP
    have hsm1 := strictMonoOn_potential_Icc_beta_one hR.1 hord.1 (hord.2.1.trans hord.2.2.1) hP
    rcases hl_Icc.1.eq_or_lt with hl0 | h0l
    · have hr1 : φ_r < 1 := lt_of_le_of_ne hr_Icc.2 fun h ↦ hne01 (Prod.ext hl0.symm h)
      have hP_lt : P φ_r < P 1 := hsm1 hr_Icc (right_mem_Icc.mpr hord.2.2.2.le) hr1
      simpa [← hPeq, hl0] using hP_lt
    · have hP_lt : P 0 < P φ_l := hsm0 (left_mem_Icc.mpr hord.1.le) hl_Icc h0l
      have hP_le : P φ_r ≤ P 1 := hsm1.monotoneOn hr_Icc (right_mem_Icc.mpr hord.2.2.2.le) hr_Icc.2
      linarith
  exact ⟨hP01, φ_l, φ_r, ⟨ξ_s, hjp_eq, rfl, rfl⟩, ⟨hl_Icc, hr_Icc, hPeq⟩, hne01⟩

end JumpBoundsAndNecessity

end

end Papers.arxiv_2604_19595
