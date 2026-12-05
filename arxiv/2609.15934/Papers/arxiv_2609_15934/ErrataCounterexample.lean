module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Gerster, Giuseppe Visconti,
   "Micro-to-macro derivation and stability analysis of an Aw-Rascle-Zhang-type model with
   driver-dependent acceleration", arXiv:2609.15934, https://arxiv.org/abs/2609.15934.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2609_15934.RiemannEntropy

import Mathlib.Tactic.NormNum

/-!
# Source Erratum Counterexample and Sharp Repaired Wave-Type Threshold

This module documents the single mathematical discrepancy identified in `arXiv:2609.15934`
(`main.tex`, Section 3.3, Theorem 3.2 `\label{TheoremRP}`,
lines 600–628, 689–695, and 808–818), together with a compiling Lean counterexample on genuine PIU
states and the sharp repaired wave-type classification:

* In Theorem 3.2, the authors define the critical right-state velocity
  $v_{\mathrm{crit}} := v_\ell + a(h_\ell)(P(\rho_\ell) - P(\rho_r))$ (`piuCriticalVelocity`) and
  state that the 1-wave is a 1-rarefaction when $v_r > v_{\mathrm{crit}}$ and a 1-Lax shock when
  $v_r < v_{\mathrm{crit}}$ (repeating $v_r - v_\ell > a(h_\ell)(P(\rho_\ell) - P(\rho_r))$, i.e.
  $v_r > v_{\mathrm{crit}}$, in the proof at lines 808–818).
* In fact, because the 2,3-contact wave carries $v$ from $\bar{v} = v_r$ to $v_r$ while the
  1-wave connects $(\rho_\ell, v_\ell, h_\ell)$ to $(\bar{\rho}, v_r, h_\ell)$ along
  $\omega = \omega_\ell$, we have $a(h_\ell)(P(\bar{\rho}) - P(\rho_\ell)) = v_\ell - v_r$.
  Hence $\bar{\rho} < \rho_\ell$ (1-rarefaction) holds if and only if $v_r > v_\ell$, and
  $\bar{\rho} > \rho_\ell$ (strict 1-Lax shock) holds if and only if $v_r < v_\ell$, whereas
  $v_r > v_{\mathrm{crit}}$ governs $\bar{\rho} < \rho_r$ across the 2,3-contact wave.
* Whenever $0 \le \gamma$, $a(h_\ell) > 0$, and $0 < \rho_\ell < \rho_r$, we have
  $v_{\mathrm{crit}} < v_\ell$, so every right velocity $v_r \in (v_{\mathrm{crit}}, v_\ell)$
  satisfies both $v_r > v_{\mathrm{crit}}$ and the non-vacuum condition
  $\gamma = 0 \lor v_r < \omega_\ell$, yet produces a strict 1-Lax shock rather than a
  1-rarefaction (and dually, when $0 < \rho_r < \rho_\ell$, every non-vacuum
  $v_r \in (v_\ell, v_{\mathrm{crit}})$ satisfies $v_r < v_{\mathrm{crit}}$ yet produces a
  1-rarefaction).

## Main theorems

* `Papers.arxiv_2609_15934.theoremRP_vcrit_counterexample`: explicit verified counterexample
  ($\gamma = 2$, $a(h) = 1 + h$, $\rho_\ell = 1, v_\ell = 1, h_\ell = 1$,
  $\rho_r = 2, v_r = 3/4, h_r = 1$) satisfying all standing hypotheses of Theorem 3.2 and
  $v_{\mathrm{crit}} = -2 < 3/4 = v_r$, for which the 1-wave is a strict 1-Lax shock
  ($\bar{\rho} > \rho_\ell$ and $\lambda_1(\bar{\mathbf{u}}) < s < \lambda_1(\mathbf{u}_\ell)$)
  and not a 1-rarefaction.
* `Papers.arxiv_2609_15934.theoremRP_sharp_repaired_classification`: sharp repaired wave-type
  classification showing that across all non-vacuum states the 1-rarefaction / strict 1-Lax shock
  dichotomy is governed by $v_r > v_\ell$ versus $v_r < v_\ell$, and characterizing both
  discrepancy intervals $(v_{\mathrm{crit}}, v_\ell)$ (for $\rho_\ell < \rho_r$) and
  $(v_\ell, v_{\mathrm{crit}})$ (for $\rho_r < \rho_\ell$).

## Source correspondence

* `main.tex`, Section 3.3, Theorem 3.2 (`\label{TheoremRP}`,
  lines 600–628, 689–695, and 808–818).

## Formalization Notes

* Erratum 1 (`Theorem 3.2`): wave-type threshold $v_r > v_{\mathrm{crit}}$ vs.
  $v_r > v_\ell$, resolved by `theoremRP_vcrit_counterexample` and
  `theoremRP_sharp_repaired_classification`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_15934

/-- **Counterexample to the $v_r > v_{\mathrm{crit}}$ rarefaction criterion in Theorem 3.2**:
Take the PIU system from Section 6 ($\gamma = 2$, $a(h) = 1 + h$) with left state
$(\rho_\ell, v_\ell, h_\ell) = (1, 1, 1)$ and right state
$(\rho_r, v_r, h_r) = (2, 3/4, 1)$. Then:
1. All standing hypotheses of Theorem 3.2 hold: $\gamma = 2 > 0$, $\rho_\ell = 1 > 0$,
   $\rho_r = 2 > 0$, $a(h_\ell) = 2 > 0$, and $v_r = 3/4 < 2 = \omega_\ell$ (non-vacuum).
2. $v_{\mathrm{crit}} = v_\ell + a(h_\ell)(P(\rho_\ell) - P(\rho_r)) = -2$, so
   $v_r = 3/4 > v_{\mathrm{crit}}$ holds.
3. Nevertheless, $\bar{\rho} > \rho_\ell$ and $\lambda_1(\bar{\mathbf{u}}) < s <
   \lambda_1(\mathbf{u}_\ell)$: the 1-wave is a strict 1-Lax shock, not a 1-rarefaction. -/
theorem theoremRP_vcrit_counterexample :
    let γ : ℝ := 2
    let a : ℝ → ℝ := fun h ↦ 1 + h
    let ρ_l : ℝ := 1
    let v_l : ℝ := 1
    let h_l : ℝ := 1
    let ρ_r : ℝ := 2
    let v_r : ℝ := 3 / 4
    let h_r : ℝ := 1
    0 < γ ∧ 0 < ρ_l ∧ 0 < ρ_r ∧ 0 < h_l ∧ 0 < h_r ∧ 0 < a h_l ∧
      v_r < piuOmega γ a ρ_l v_l h_l ∧
      piuCriticalVelocity γ a ρ_l v_l h_l ρ_r = -2 ∧
      piuCriticalVelocity γ a ρ_l v_l h_l ρ_r < v_r ∧
      ¬(piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r < ρ_l) ∧
      (ρ_l < piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r ∧
        piuLambda1 γ a (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) v_r h_l <
          piuShockSpeed γ a ρ_l v_l h_l v_r ∧
        piuShockSpeed γ a ρ_l v_l h_l v_r < piuLambda1 γ a ρ_l v_l h_l) := by
  dsimp only
  have hγ : (0 : ℝ) < 2 := by norm_num
  have hρl : (0 : ℝ) < 1 := by norm_num
  have hρr : (0 : ℝ) < 2 := by norm_num
  have hhl : (0 : ℝ) < 1 := by norm_num
  have hhr : (0 : ℝ) < 1 := by norm_num
  have ha : (0 : ℝ) < 1 + (1 : ℝ) := by norm_num
  have hP1 : piuPressure 2 1 = 1 / 2 := by
    rw [piuPressure_of_ne_zero (by norm_num)]
    norm_num
  have hP2 : piuPressure 2 2 = 2 := by
    rw [piuPressure_of_ne_zero (by norm_num)]
    norm_num
  have hω : (3 / 4 : ℝ) < piuOmega 2 (fun h ↦ 1 + h) 1 1 1 := by
    rw [piuOmega_apply, hP1]
    norm_num
  have hvcrit_eq : piuCriticalVelocity 2 (fun h ↦ 1 + h) 1 1 1 2 = -2 := by
    rw [piuCriticalVelocity_apply, hP1, hP2]
    norm_num
  have hvcrit_lt : piuCriticalVelocity 2 (fun h ↦ 1 + h) 1 1 1 2 < 3 / 4 := by
    linarith
  have hclass := piuRiemann_wave_classification hγ.le hρl hρr ha (Or.inr hω)
  have hrho_gt : (1 : ℝ) < piuRiemannIntermediateDensity 2 (fun h ↦ 1 + h) 1 1 1 (3 / 4) :=
    hclass.2.2.1.mp (by norm_num)
  have hshock := hclass.2.2.2.1 (by norm_num)
  refine ⟨hγ, hρl, hρr, hhl, hhr, ha, hω, hvcrit_eq, hvcrit_lt, not_lt_of_gt hrho_gt,
    hrho_gt, hshock.1, hshock.2.1⟩

/-- **Sharp repaired wave-type threshold for Theorem 3.2**:
For $0 \le \gamma$, $\rho_\ell, \rho_r > 0$, and $a(h_\ell) > 0$:
1. Across all non-vacuum states ($\gamma = 0 \lor v_r < \omega_\ell$), the 1-wave is a
   1-rarefaction ($\bar{\rho} < \rho_\ell$ and
   $\lambda_1(\mathbf{u}_\ell) < \lambda_1(\bar{\mathbf{u}})$) if and only if $v_r > v_\ell$, and a
   strict 1-Lax shock ($\rho_\ell < \bar{\rho}$ and
   $\lambda_1(\bar{\mathbf{u}}) < s < \lambda_1(\mathbf{u}_\ell)$) if and only if $v_r < v_\ell$.
2. Whenever $\rho_\ell < \rho_r$, $v_{\mathrm{crit}} < v_\ell$ and every
   $v_r \in (v_{\mathrm{crit}}, v_\ell)$ lies in the non-vacuum regime and generates a strict
   1-Lax shock.
3. Whenever $\rho_r < \rho_\ell$, $v_\ell < v_{\mathrm{crit}}$ and every non-vacuum
   $v_r \in (v_\ell, v_{\mathrm{crit}})$ generates a 1-rarefaction. -/
theorem theoremRP_sharp_repaired_classification {γ : ℝ} {a : ℝ → ℝ} {ρ_l v_l h_l ρ_r : ℝ}
    (hγ : 0 ≤ γ) (hρl : 0 < ρ_l) (hρr : 0 < ρ_r) (ha : 0 < a h_l) :
    (∀ v_r, (γ = 0 ∨ v_r < piuOmega γ a ρ_l v_l h_l) →
      ((piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r < ρ_l ∧
          piuLambda1 γ a ρ_l v_l h_l <
            piuLambda1 γ a (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) v_r h_l) ↔
          v_l < v_r) ∧
      ((ρ_l < piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r ∧
          piuLambda1 γ a (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) v_r h_l <
            piuShockSpeed γ a ρ_l v_l h_l v_r ∧
          piuShockSpeed γ a ρ_l v_l h_l v_r < piuLambda1 γ a ρ_l v_l h_l) ↔
          v_r < v_l)) ∧
    (ρ_l < ρ_r →
      piuCriticalVelocity γ a ρ_l v_l h_l ρ_r < v_l ∧
      ∀ v_r, piuCriticalVelocity γ a ρ_l v_l h_l ρ_r < v_r → v_r < v_l →
        (γ = 0 ∨ v_r < piuOmega γ a ρ_l v_l h_l) ∧
        ρ_l < piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r ∧
        piuLambda1 γ a (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) v_r h_l <
          piuShockSpeed γ a ρ_l v_l h_l v_r ∧
        piuShockSpeed γ a ρ_l v_l h_l v_r < piuLambda1 γ a ρ_l v_l h_l) ∧
    (ρ_r < ρ_l →
      v_l < piuCriticalVelocity γ a ρ_l v_l h_l ρ_r ∧
      ∀ v_r, v_l < v_r → v_r < piuCriticalVelocity γ a ρ_l v_l h_l ρ_r →
        (γ = 0 ∨ v_r < piuOmega γ a ρ_l v_l h_l) →
        piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r < ρ_l ∧
        piuLambda1 γ a ρ_l v_l h_l <
          piuLambda1 γ a (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) v_r h_l) := by
  have hP_mono := strictMonoOn_piuPressure γ
  refine ⟨fun v_r hvac ↦ ?_, fun hρ_lt ↦ ?_, fun hρ_gt ↦ ?_⟩
  · have hc := piuRiemann_wave_classification hγ hρl hρr ha hvac
    refine ⟨⟨fun h ↦ hc.1.mpr h.1, fun h ↦ ⟨hc.1.mp h, hc.2.1.mp h⟩⟩,
      ⟨fun h ↦ hc.2.2.1.mpr h.1, fun h ↦ ⟨hc.2.2.1.mp h, (hc.2.2.2.1 h).1, (hc.2.2.2.1 h).2.1⟩⟩⟩
  · have hP_lt : piuPressure γ ρ_l < piuPressure γ ρ_r := hP_mono hρl hρr hρ_lt
    have hvcrit_lt : piuCriticalVelocity γ a ρ_l v_l h_l ρ_r < v_l := by
      rw [piuCriticalVelocity_apply]
      nlinarith
    refine ⟨hvcrit_lt, fun v_r _ hvr_lt ↦ ?_⟩
    have hvac : γ = 0 ∨ v_r < piuOmega γ a ρ_l v_l h_l := by
      by_cases hγ0 : γ = 0
      · exact Or.inl hγ0
      · refine Or.inr ?_
        have hPpos : 0 < piuPressure γ ρ_l :=
          piuPressure_pos_of_pos (lt_of_le_of_ne hγ (Ne.symm hγ0)) hρl
        rw [piuOmega_apply]
        nlinarith
    have hc := piuRiemann_wave_classification hγ hρl hρr ha hvac
    exact ⟨hvac, hc.2.2.1.mp hvr_lt, (hc.2.2.2.1 hvr_lt).1, (hc.2.2.2.1 hvr_lt).2.1⟩
  · have hP_gt : piuPressure γ ρ_r < piuPressure γ ρ_l := hP_mono hρr hρl hρ_gt
    have hvcrit_gt : v_l < piuCriticalVelocity γ a ρ_l v_l h_l ρ_r := by
      rw [piuCriticalVelocity_apply]
      nlinarith
    refine ⟨hvcrit_gt, fun v_r hvl_lt _ hvac ↦ ?_⟩
    have hc := piuRiemann_wave_classification hγ hρl hρr ha hvac
    exact ⟨hc.1.mp hvl_lt, hc.2.1.mp hvl_lt⟩

end Papers.arxiv_2609_15934
