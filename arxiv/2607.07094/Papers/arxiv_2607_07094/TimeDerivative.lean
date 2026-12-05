module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomei Sun, Anqiang Zhu, "A note on the
   first variation of the total mass", arXiv:2607.07094, https://arxiv.org/abs/2607.07094.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2607_07094.ConvexPrelims
public import Papers.arxiv_2607_07094.GradientConvergence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# $L_p$ Asplund Monotonicity, Compact Uniform Convergence, and Time Derivative

Formalization of:
1. Full-generality $\mathscr{L}_0$ / $\mathscr{A}_0$ properties of the scaled $L_p$ Asplund sum
and monotonicity.
2. Uniform convergence $\varphi_t \to \varphi_s$ on compact sets,
   uniform convergence of $\nabla \varphi_t \to \nabla \varphi_s$ on compact sets, and joint
   continuity of $(x, t) \mapsto \varphi_t(x)$ and $(x, t) \mapsto e^{-\varphi_t(x)}$.
3. The explicit time derivative $\frac{d}{dt} \varphi_t(x)$ for $t > 0$ and its right-hand
   derivative at $t = 0^+$ (`\label{lem:dphitdt}`, `\eqref{eq:derivatt0}`), together with the
   time derivative of $e^{-\varphi_t(x)}$.

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `lpAsplundSum_lpScale_eq`: dual representation of $\alpha \cdot_p f \oplus_p \beta \cdot_p g$
  on $\mathscr{L}_0$.
- `lpAsplundPath_antitone_of_inClassL0` and
  `logConcaveOfPotential_lpAsplundPath_monotone_of_inClassL0`: monotonicity on $\mathscr{L}_0$.
- `tendstoUniformlyOn_lpAsplundPath`: uniform convergence $\varphi_t \to \varphi_s$ on compact
  subsets.
- `continuousOn_lpAsplundPath` and `continuousOn_exp_neg_lpAsplundPath`: joint continuity on
  $E \times [0, \infty)$.
- `hasDerivWithinAt_lpAsplundPath`, `hasDerivAt_lpAsplundPath`, and
  `hasDerivWithinAt_exp_neg_lpAsplundPath`: explicit $t$-derivatives.

## Source correspondence

- `A_note_on_first_variation_of_logconcave_mass.tex`
  (`arXiv:2607.07094`): Section 2 and Section 3.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open PaperLib
open Optimization (legendreConj)
open TauCeti (fenchelConjugate)
open scoped InnerProductSpace

namespace Papers.arxiv_2607_07094

/-! ### 1. Full-Generality $\mathscr{L}_0$ Scaled $L_p$ Asplund Sum and Monotonicity -/

section InClassL0Monotonicity

private lemma innerₗ_flip_eq' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (innerₗ E).flip = innerₗ E := by
  ext x y; simp [innerₗ_apply_apply]

private lemma innerₗ_surjective' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ℓ : E →L[ℝ] ℝ) : ∃ y : E, ∀ x : E, innerₗ E x y = ℓ x := by
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, fun x ↦ ?_⟩
  rw [innerₗ_apply_apply, real_inner_comm]
  exact congrArg (fun f : StrongDual ℝ E ↦ f x) ((InnerProductSpace.toDual ℝ E).apply_symm_apply ℓ)

private lemma coe_mul_sub_eq_of_pos {α a : ℝ} (hα : 0 < α) (b : EReal) :
    (α : EReal) * ((a : EReal) - b) = ((α * a : ℝ) : EReal) - (α : EReal) * b := by
  cases b with
  | bot =>
    simp [sub_eq_add_neg, EReal.coe_mul_top_of_pos hα, EReal.coe_mul_bot_of_pos hα,
      -EReal.coe_mul]
  | top => simp [sub_eq_add_neg, EReal.coe_mul_top_of_pos hα, EReal.coe_mul_bot_of_pos hα]
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub]
    congr 1; ring

private lemma coe_mul_le_mul_of_pos {α : ℝ} (hα : 0 < α) {a b : EReal} (hab : a ≤ b) :
    (α : EReal) * a ≤ (α : EReal) * b := by
  cases a <;> cases b <;> simp_all [EReal.coe_mul_bot_of_pos hα, EReal.coe_mul_top_of_pos hα]

private lemma coe_mul_le_iff_le_coe_inv_mul {α : ℝ} (hα : 0 < α) (u v : EReal) :
    (α : EReal) * u ≤ v ↔ u ≤ ((α⁻¹ : ℝ) : EReal) * v := by
  constructor
  · intro h
    have h1 := coe_mul_le_mul_of_pos (inv_pos.mpr hα) h
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hα.ne', EReal.coe_one, one_mul] at h1
    exact h1
  · intro h
    have h1 := coe_mul_le_mul_of_pos hα h
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hα.ne', EReal.coe_one, one_mul] at h1
    exact h1

private lemma fenchelConjugate_lpScale_eq_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ψ : E → EReal) {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) (y : E) :
    fenchelConjugate (innerₗ E) (lpScale p ψ t) y =
      ((t ^ (1 / p) : ℝ) : EReal) * fenchelConjugate (innerₗ E) ψ y := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow (one_div_ne_zero hp.ne'), EReal.coe_zero, zero_mul]
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_) ?_
    · by_cases hx : x = 0 <;> simp [hx]
    · simpa using TauCeti.sub_le_fenchelConjugate (innerₗ E) (lpScale p ψ 0) 0 y
  · set α : ℝ := t ^ (1 / p)
    have hα : 0 < α := Real.rpow_pos_of_pos ht_pos _
    have hpow_neg : t ^ (-(1 / p)) = α⁻¹ := Real.rpow_neg ht_pos.le (1 / p)
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
      rw [lpScale_apply_of_pos p ψ ht_pos x, innerₗ_apply_apply, hpow_neg]
      have hsub := coe_mul_le_mul_of_pos hα
        (TauCeti.sub_le_fenchelConjugate (innerₗ E) ψ (α⁻¹ • x) y)
      rw [innerₗ_apply_apply, real_inner_smul_left, coe_mul_sub_eq_of_pos hα] at hsub
      rwa [show α * (α⁻¹ * ⟪x, y⟫_ℝ) = ⟪x, y⟫_ℝ by
        rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]] at hsub
    · refine (coe_mul_le_iff_le_coe_inv_mul hα _ _).mpr
        (TauCeti.fenchelConjugate_le (innerₗ E) fun z ↦ ?_)
      have hsub := coe_mul_le_mul_of_pos (inv_pos.mpr hα)
        (TauCeti.sub_le_fenchelConjugate (innerₗ E) (lpScale p ψ t) (α • z) y)
      rw [lpScale_apply_of_pos p ψ ht_pos (α • z), innerₗ_apply_apply, real_inner_smul_left,
        hpow_neg, show α⁻¹ • (α • z) = z by rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul],
        coe_mul_sub_eq_of_pos (inv_pos.mpr hα),
        show α⁻¹ * (α * ⟪z, y⟫_ℝ) = ⟪z, y⟫_ℝ by rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul],
        ← mul_assoc ((α⁻¹ : ℝ) : EReal), show (t ^ (1 / p) : ℝ) = α from rfl, ← EReal.coe_mul,
        inv_mul_cancel₀ hα.ne', EReal.coe_one, one_mul] at hsub
      simpa [innerₗ_apply_apply] using hsub

private lemma fenchelConjugate_nonneg_of_inClassL0 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → EReal} (hφ : InClassL0 φ) (y : E) :
    0 ≤ fenchelConjugate (innerₗ E) φ y := by
  have h := TauCeti.sub_le_fenchelConjugate (innerₗ E) φ 0 y
  simpa [innerₗ_apply_apply, hφ.apply_zero] using h

private lemma lpRadialSum_lpScale_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ ψ : E → EReal} (hφ : InClassL0 φ) (hψ : InClassL0 ψ) {p α β : ℝ}
    (hp : 0 < p) (hα : 0 < α) (hβ : 0 < β) (y : E) :
    lpRadialSum p (lpScale p φ α) (lpScale p ψ β) y = scaledLpRadialSum p α β φ ψ y := by
  have hfcφ := fenchelConjugate_lpScale_eq_of_nonneg φ hp hα.le y
  have hfcψ := fenchelConjugate_lpScale_eq_of_nonneg ψ hp hβ.le y
  have hαp_pos : 0 < α ^ (1 / p) := Real.rpow_pos_of_pos hα _
  have hβp_pos : 0 < β ^ (1 / p) := Real.rpow_pos_of_pos hβ _
  have hφ_nn : 0 ≤ legendreConj φ y :=
    EReal.toReal_nonneg (fenchelConjugate_nonneg_of_inClassL0 hφ y)
  have hψ_nn : 0 ≤ legendreConj ψ y :=
    EReal.toReal_nonneg (fenchelConjugate_nonneg_of_inClassL0 hψ y)
  by_cases htop : fenchelConjugate (innerₗ E) φ y = ⊤ ∨ fenchelConjugate (innerₗ E) ψ y = ⊤
  · have htop' : fenchelConjugate (innerₗ E) (lpScale p φ α) y = ⊤ ∨
        fenchelConjugate (innerₗ E) (lpScale p ψ β) y = ⊤ := by
      rcases htop with h1 | h2
      · exact Or.inl (by rw [hfcφ, h1, EReal.coe_mul_top_of_pos hαp_pos])
      · exact Or.inr (by rw [hfcψ, h2, EReal.coe_mul_top_of_pos hβp_pos])
    rw [lpRadialSum_apply_of_eq_top p htop']
    classical
    exact (ite_eq_left_iff.mpr fun hnot ↦ absurd htop hnot).symm
  · push Not at htop
    have hφ_bot : fenchelConjugate (innerₗ E) φ y ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (by simp [hφ.apply_zero]) y
    have hψ_bot : fenchelConjugate (innerₗ E) ψ y ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (by simp [hψ.apply_zero]) y
    have hφ_coe : fenchelConjugate (innerₗ E) φ y = (legendreConj φ y : EReal) := by
      rw [Optimization.legendreConj_def, EReal.coe_toReal htop.1 hφ_bot]
    have hψ_coe : fenchelConjugate (innerₗ E) ψ y = (legendreConj ψ y : EReal) := by
      rw [Optimization.legendreConj_def, EReal.coe_toReal htop.2 hψ_bot]
    have hfcφ' : fenchelConjugate (innerₗ E) (lpScale p φ α) y =
        ((α ^ (1 / p) * legendreConj φ y : ℝ) : EReal) := by
      rw [hfcφ, hφ_coe, EReal.coe_mul]
    have hfcψ' : fenchelConjugate (innerₗ E) (lpScale p ψ β) y =
        ((β ^ (1 / p) * legendreConj ψ y : ℝ) : EReal) := by
      rw [hfcψ, hψ_coe, EReal.coe_mul]
    rw [lpRadialSum_apply p (hfcφ' ▸ EReal.coe_ne_top _) (hfcψ' ▸ EReal.coe_ne_top _),
      scaledLpRadialSum_apply p α β htop.1 htop.2]
    congr 2
    rw [show legendreConj (lpScale p φ α) y = α ^ (1 / p) * legendreConj φ y by
        rw [Optimization.legendreConj_def, hfcφ', EReal.toReal_coe],
      show legendreConj (lpScale p ψ β) y = β ^ (1 / p) * legendreConj ψ y by
        rw [Optimization.legendreConj_def, hfcψ', EReal.toReal_coe],
      Real.mul_rpow hαp_pos.le hφ_nn, Real.mul_rpow hβp_pos.le hψ_nn,
      one_div, Real.rpow_inv_rpow hα.le hp.ne', Real.rpow_inv_rpow hβ.le hp.ne']

/-- **Definition 2.1 (`\label{def:pAsplund}`, scaled sum)**: for $\varphi, \psi \in \mathscr{L}_0$,
$p > 0$, and $\alpha, \beta > 0$,
$$(\varphi \cdot_p \alpha) \Box_p (\psi \cdot_p \beta)
  = \big[(\alpha (\varphi^*)^p + \beta (\psi^*)^p)^{1/p}\big]^*.$$ -/
theorem lpAsplundSum_lpScale_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ ψ : E → EReal} (hφ : InClassL0 φ) (hψ : InClassL0 ψ) {p α β : ℝ}
    (hp : 0 < p) (hα : 0 < α) (hβ : 0 < β) :
    lpAsplundSum p (lpScale p φ α) (lpScale p ψ β) =
      fenchelConjugate (innerₗ E) (scaledLpRadialSum p α β φ ψ) := by
  rw [lpAsplundSum_def]
  congr 1
  funext y
  exact lpRadialSum_lpScale_eq hφ hψ hp hα hβ y

private lemma lpRadialSum_lpScale_zero_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → EReal} (hφ : InClassL0 φ) (ψ : E → EReal)
    {p : ℝ} (hp : 1 < p) :
    lpRadialSum p φ (lpScale p ψ 0) = fenchelConjugate (innerₗ E) φ := by
  have hp0 : 0 < p := by linarith
  funext y
  have hfc0 : fenchelConjugate (innerₗ E) (lpScale p ψ 0) y = 0 := by
    rw [fenchelConjugate_lpScale_eq_of_nonneg ψ hp0 le_rfl y,
      Real.zero_rpow (one_div_ne_zero hp0.ne'), EReal.coe_zero, zero_mul]
  by_cases htop : fenchelConjugate (innerₗ E) φ y = ⊤
  · rw [lpRadialSum_apply_of_eq_top p (Or.inl htop), htop]
  · have hbot : fenchelConjugate (innerₗ E) φ y ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (by simp [hφ.apply_zero]) y
    have hnn : 0 ≤ legendreConj φ y :=
      EReal.toReal_nonneg (fenchelConjugate_nonneg_of_inClassL0 hφ y)
    rw [lpRadialSum_apply p htop (hfc0 ▸ EReal.coe_ne_top 0),
      show legendreConj (lpScale p ψ 0) y = 0 by
        rw [Optimization.legendreConj_def, hfc0, EReal.toReal_zero],
      Real.zero_rpow hp0.ne', add_zero, one_div, Real.rpow_rpow_inv hnn hp0.ne',
      Optimization.legendreConj_def, EReal.coe_toReal htop hbot]

/-- For $\varphi, \psi \in \mathscr{L}_0$ and $p > 1$, the path satisfies $\varphi_0 = \varphi$. -/
theorem lpAsplundPath_zero_of_inClassL0 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → EReal} (hφ : InClassL0 φ) (ψ : E → EReal)
    {p : ℝ} (hp : 1 < p) : lpAsplundPath p φ ψ 0 = φ := by
  rw [lpAsplundPath_def, lpAsplundSum_def, lpRadialSum_lpScale_zero_eq hφ ψ hp]
  simpa [innerₗ_flip_eq'] using TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := innerₗ E)
    innerₗ_surjective' hφ.inGamma0.convex_epigraph hφ.inGamma0.lowerSemicontinuous
    hφ.inGamma0.ne_bot

private lemma lpAsplundPath_antitone_of_le_of_inClassL0 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ ψ : E → EReal} (hφ : InClassL0 φ) (hψ : InClassL0 ψ)
    {p s t : ℝ} (hp : 1 < p) (hs : 0 ≤ s) (hst : s ≤ t) (x : E) :
    lpAsplundPath p φ ψ t x ≤ lpAsplundPath p φ ψ s x := by
  have hp0 : 0 < p := by linarith
  have h1p0 : 0 < 1 / p := one_div_pos.mpr hp0
  rw [lpAsplundPath_def, lpAsplundSum_def, lpAsplundPath_def, lpAsplundSum_def]
  refine TauCeti.fenchelConjugate_antitone (innerₗ E) (fun y ↦ ?_) x
  have hfs := fenchelConjugate_lpScale_eq_of_nonneg ψ hp0 hs y
  have hft := fenchelConjugate_lpScale_eq_of_nonneg ψ hp0 (hs.trans hst) y
  have hφ_nn : 0 ≤ legendreConj φ y :=
    EReal.toReal_nonneg (fenchelConjugate_nonneg_of_inClassL0 hφ y)
  have hψ_nn : 0 ≤ legendreConj ψ y :=
    EReal.toReal_nonneg (fenchelConjugate_nonneg_of_inClassL0 hψ y)
  by_cases htop : fenchelConjugate (innerₗ E) φ y = ⊤ ∨
      (0 < t ∧ fenchelConjugate (innerₗ E) ψ y = ⊤)
  · rcases htop with h1 | ⟨ht_pos, h2⟩
    · rw [lpRadialSum_apply_of_eq_top p (Or.inl h1), lpRadialSum_apply_of_eq_top p (Or.inl h1)]
    · have hrhs : lpRadialSum p φ (lpScale p ψ t) y = ⊤ :=
        lpRadialSum_apply_of_eq_top p (Or.inr (by
          rw [hft, h2, EReal.coe_mul_top_of_pos (Real.rpow_pos_of_pos ht_pos _)]))
      rw [hrhs]
      exact le_top
  · push Not at htop
    have hφ_top : fenchelConjugate (innerₗ E) φ y ≠ ⊤ := htop.1
    have hψs_top : fenchelConjugate (innerₗ E) (lpScale p ψ s) y ≠ ⊤ := by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rw [hfs, Real.zero_rpow (one_div_ne_zero hp0.ne'), EReal.coe_zero, zero_mul]
        exact EReal.coe_ne_top 0
      · have hψ_top : fenchelConjugate (innerₗ E) ψ y ≠ ⊤ :=
          htop.2 (hs_pos.trans_le hst)
        have hψ_bot : fenchelConjugate (innerₗ E) ψ y ≠ ⊥ :=
          TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (by simp [hψ.apply_zero]) y
        rw [hfs, ← EReal.coe_toReal hψ_top hψ_bot, ← EReal.coe_mul]
        exact EReal.coe_ne_top _
    have hψt_top : fenchelConjugate (innerₗ E) (lpScale p ψ t) y ≠ ⊤ := by
      rcases eq_or_lt_of_le (hs.trans hst) with rfl | ht_pos
      · rw [hft, Real.zero_rpow (one_div_ne_zero hp0.ne'), EReal.coe_zero, zero_mul]
        exact EReal.coe_ne_top 0
      · have hψ_top : fenchelConjugate (innerₗ E) ψ y ≠ ⊤ := htop.2 ht_pos
        have hψ_bot : fenchelConjugate (innerₗ E) ψ y ≠ ⊥ :=
          TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (by simp [hψ.apply_zero]) y
        rw [hft, ← EReal.coe_toReal hψ_top hψ_bot, ← EReal.coe_mul]
        exact EReal.coe_ne_top _
    rw [lpRadialSum_apply p hφ_top hψs_top, lpRadialSum_apply p hφ_top hψt_top,
      EReal.coe_le_coe_iff]
    have hψs_eq : legendreConj (lpScale p ψ s) y = s ^ (1 / p) * legendreConj ψ y := by
      rw [Optimization.legendreConj_def, hfs, Optimization.legendreConj_def]
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rw [one_div, Real.zero_rpow (inv_ne_zero hp0.ne'), EReal.coe_zero, zero_mul,
          EReal.toReal_zero, zero_mul]
      · have hψ_top : fenchelConjugate (innerₗ E) ψ y ≠ ⊤ := htop.2 (hs_pos.trans_le hst)
        have hψ_bot : fenchelConjugate (innerₗ E) ψ y ≠ ⊥ :=
          TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (by simp [hψ.apply_zero]) y
        conv_lhs => rw [← EReal.coe_toReal hψ_top hψ_bot, ← EReal.coe_mul, EReal.toReal_coe]
    have hψt_eq : legendreConj (lpScale p ψ t) y = t ^ (1 / p) * legendreConj ψ y := by
      rw [Optimization.legendreConj_def, hft, Optimization.legendreConj_def]
      rcases eq_or_lt_of_le (hs.trans hst) with rfl | ht_pos
      · rw [one_div, Real.zero_rpow (inv_ne_zero hp0.ne'), EReal.coe_zero, zero_mul,
          EReal.toReal_zero, zero_mul]
      · have hψ_top : fenchelConjugate (innerₗ E) ψ y ≠ ⊤ := htop.2 ht_pos
        have hψ_bot : fenchelConjugate (innerₗ E) ψ y ≠ ⊥ :=
          TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (by simp [hψ.apply_zero]) y
        conv_lhs => rw [← EReal.coe_toReal hψ_top hψ_bot, ← EReal.coe_mul, EReal.toReal_coe]
    rw [hψs_eq, hψt_eq, Real.mul_rpow (Real.rpow_nonneg hs _) hψ_nn,
      Real.mul_rpow (Real.rpow_nonneg (hs.trans hst) _) hψ_nn, one_div,
      Real.rpow_inv_rpow hs hp0.ne', Real.rpow_inv_rpow (hs.trans hst) hp0.ne', ← one_div]
    exact Real.rpow_le_rpow
      (add_nonneg (Real.rpow_nonneg hφ_nn p) (mul_nonneg hs (Real.rpow_nonneg hψ_nn p)))
      (add_le_add_right (mul_le_mul_of_nonneg_right hst (Real.rpow_nonneg hψ_nn p)) _) h1p0.le

/-- **Lemma 2.1 (`\label{lem:monotone}`, potential inequalities on $\mathscr{L}_0$)**:
For $\varphi, \psi \in \mathscr{L}_0$, $p > 1$, and $0 < s < t \le 1$,
$\varphi_1(x) \le \varphi_t(x) \le \varphi_s(x) \le \varphi(x)$ for all $x \in E$. -/
theorem lpAsplundPath_antitone_of_inClassL0 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ ψ : E → EReal}
    (hφ : InClassL0 φ) (hψ : InClassL0 ψ) {p s t : ℝ}
    (hp : 1 < p) (hs : 0 < s) (hst : s < t) (ht1 : t ≤ 1) (x : E) :
    lpAsplundPath p φ ψ 1 x ≤ lpAsplundPath p φ ψ t x ∧
      lpAsplundPath p φ ψ t x ≤ lpAsplundPath p φ ψ s x ∧
      lpAsplundPath p φ ψ s x ≤ φ x := by
  refine ⟨lpAsplundPath_antitone_of_le_of_inClassL0 hφ hψ hp (hs.trans hst).le ht1 x,
    lpAsplundPath_antitone_of_le_of_inClassL0 hφ hψ hp hs.le hst.le x, ?_⟩
  calc lpAsplundPath p φ ψ s x ≤ lpAsplundPath p φ ψ 0 x :=
        lpAsplundPath_antitone_of_le_of_inClassL0 hφ hψ hp le_rfl hs.le x
    _ = φ x := by rw [lpAsplundPath_zero_of_inClassL0 hφ ψ hp]

private lemma logConcaveOfPotential_antitone_of_le' {E : Type*} {φ₁ φ₂ : E → EReal} {x : E}
    (h12 : φ₁ x ≤ φ₂ x) (hbot : φ₁ x ≠ ⊥) :
    logConcaveOfPotential φ₂ x ≤ logConcaveOfPotential φ₁ x := by
  rcases eq_or_ne (φ₂ x) ⊤ with h2top | h2fin
  · rw [logConcaveOfPotential_apply_of_eq_top h2top]; exact bot_le
  · have h1fin : φ₁ x ≠ ⊤ := ne_top_of_le_ne_top h2fin h12
    have h2bot : φ₂ x ≠ ⊥ := ne_bot_of_gt
      ((EReal.bot_lt_coe (φ₁ x).toReal).trans_le ((EReal.coe_toReal h1fin hbot).symm ▸ h12))
    rw [logConcaveOfPotential_apply_of_ne_top h2fin, logConcaveOfPotential_apply_of_ne_top h1fin,
      ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _), Real.exp_le_exp, neg_le_neg_iff]
    rwa [← EReal.coe_toReal h1fin hbot, ← EReal.coe_toReal h2fin h2bot, EReal.coe_le_coe_iff] at h12

/-- **Lemma 2.1 (`\label{lem:monotone}`, density inequalities on $\mathscr{A}_0$)**:
For $\varphi, \psi \in \mathscr{L}_0$, $p > 1$, and $0 < s < t \le 1$,
$f(x) \le f_s(x) \le f_t(x) \le f_1(x)$ for all $x \in E$. -/
theorem logConcaveOfPotential_lpAsplundPath_monotone_of_inClassL0 {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {φ ψ : E → EReal}
    (hφ : InClassL0 φ) (hψ : InClassL0 ψ) {p s t : ℝ}
    (hp : 1 < p) (hs : 0 < s) (hst : s < t) (ht1 : t ≤ 1) (x : E) :
    logConcaveOfPotential φ x ≤ logConcaveOfPotential (lpAsplundPath p φ ψ s) x ∧
      logConcaveOfPotential (lpAsplundPath p φ ψ s) x ≤
        logConcaveOfPotential (lpAsplundPath p φ ψ t) x ∧
      logConcaveOfPotential (lpAsplundPath p φ ψ t) x ≤
        logConcaveOfPotential (lpAsplundPath p φ ψ 1) x := by
  have hne_bot : ∀ r : ℝ, 0 ≤ r → lpAsplundPath p φ ψ r x ≠ ⊥ := fun r hr ↦ by
    rw [lpAsplundPath_def, lpAsplundSum_def]
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (by
      have hφ0 : fenchelConjugate (innerₗ E) φ 0 = 0 := by
        refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun z ↦ ?_)
          (fenchelConjugate_nonneg_of_inClassL0 hφ 0)
        rw [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub]
        have hz0 : (0 : EReal) ≤ φ z := hφ.nonneg z
        simpa using EReal.neg_le_neg_iff.mpr hz0
      have hψ0 : fenchelConjugate (innerₗ E) (lpScale p ψ r) 0 = 0 := by
        refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun z ↦ ?_) ?_
        · rw [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub]
          by_cases hr0 : r = 0
          · subst hr0; by_cases hz : z = 0 <;> simp [hz]
          · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
            rw [lpScale_apply_of_pos p ψ hrp z]
            have hnz : (0 : EReal) ≤ ((r ^ (1 / p) : ℝ) : EReal) * ψ ((r ^ (-(1 / p)) : ℝ) • z) :=
              EReal.mul_nonneg (EReal.coe_nonneg.mpr (Real.rpow_nonneg hrp.le _)) (hψ.nonneg _)
            simpa using EReal.neg_le_neg_iff.mpr hnz
        · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) (lpScale p ψ r) 0 0
          by_cases hr0 : r = 0
          · subst hr0; simpa using hsub
          · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
            simpa [lpScale_apply_of_pos p ψ hrp 0, hψ.apply_zero] using hsub
      rw [lpRadialSum_apply p (hφ0 ▸ EReal.coe_ne_top 0) (hψ0 ▸ EReal.coe_ne_top 0)]
      exact EReal.coe_ne_top _) x
  obtain ⟨h1t, hts, hs0⟩ := lpAsplundPath_antitone_of_inClassL0 hφ hψ hp hs hst ht1 x
  exact ⟨logConcaveOfPotential_antitone_of_le' hs0 (hne_bot s hs.le),
    logConcaveOfPotential_antitone_of_le' hts (hne_bot t (hs.trans hst).le),
    logConcaveOfPotential_antitone_of_le' h1t (hne_bot 1 zero_le_one)⟩

end InClassL0Monotonicity

/-! ### 2. Compact Uniform Convergence & Joint Continuity (`\label{lem:phitunifconv}`, `-jointcont`)
-/

section UniformAndJointContinuity

/-- For $\varphi, \psi \in \mathscr{L}_0'$, $p > 1$, and $t \ge 0$, $\varphi_t \in \mathscr{L}_0'$.
-/
theorem inClassL0Prime_lpAsplundPath_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    InClassL0Prime (lpAsplundPath p φ ψ t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rwa [lpAsplundPath_zero hφ hψ hp]
  · exact inClassL0Prime_lpAsplundPath hφ hψ hp ht_pos

/-- Quantitative uniform Hölder continuity in $t \ge 0$ on any compact set $K \subseteq E$:
$|\varphi_t(x) - \varphi_s(x)| \le C |t - s|^{1/p}$ for all $s, t \ge 0$ and $x \in K$. -/
theorem exists_const_abs_sub_lpAsplundPath_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p : ℝ} (hp : 1 < p)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ x ∈ K,
      |(lpAsplundPath p φ ψ t x).toReal - (lpAsplundPath p φ ψ s x).toReal| ≤
        C * |t - s| ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have h1p0 : 0 < 1 / p := one_div_pos.mpr hp0
  have h1p1 : 1 / p ≤ 1 := (div_le_one hp0).mpr hp.le
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  set MK : ℝ := max M 0
  obtain ⟨R₀, hR₀⟩ := (VariationalAnalysis.isSupercoercive_iff.mp
    (isSupercoercive_fenchelConjugate_of_inClassL0Prime hφ)) (MK + 1)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hψ_cont : Continuous (legendreConj ψ) :=
    (inClassL0Prime_fenchelConjugate hψ).contDiff_one.continuous
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hψ_cont.continuousOn
  set C : ℝ := max C₀ 0
  refine ⟨C, le_max_right C₀ 0, fun {s t} hs ht x hx ↦ ?_⟩
  have hgrad_bound : ∀ {r : ℝ}, 0 ≤ r →
      gradient (fun z ↦ (lpAsplundPath p φ ψ r z).toReal) x ∈ closedBall (0 : E) R := by
    intro r hr
    set φr := lpAsplundPath p φ ψ r
    have hφr := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp hr
    set y : E := gradient (fun z ↦ (φr z).toReal) x
    have hx_int : x ∈ interior {z : E | φr z ≠ ⊤} := by
      rw [eq_univ_of_forall (s := {z : E | φr z ≠ ⊤}) hφr.ne_top, interior_univ]; exact mem_univ x
    have hfy := Optimization.toReal_add_legendreConj_gradient_eq hφr.inClassL0.inGamma0
      (isLegendre_of_inClassL0Prime hφr) hx_int
    have hφr_nn : 0 ≤ (φr x).toReal := EReal.toReal_nonneg (hφr.inClassL0.nonneg x)
    have hconj_eq : legendreConj φr y = lpRadialPath p φ ψ r y := by
      rw [legendreConj_lpAsplundPath hφ hψ hp hr]
    have hφ_le_r : legendreConj φ y ≤ lpRadialPath p φ ψ r y := by
      have h1 := legendreConj_nonneg_of_inClassL0Prime hφ y
      have h2 := legendreConj_nonneg_of_inClassL0Prime hψ y
      rw [lpRadialPath_apply]
      calc legendreConj φ y = ((legendreConj φ y) ^ p) ^ (1 / p) := by
            rw [one_div]; exact (Real.rpow_rpow_inv h1 hp0.ne').symm
        _ ≤ ((legendreConj φ y) ^ p + r * (legendreConj ψ y) ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg h1 p)
              (le_add_of_nonneg_right (mul_nonneg hr (Real.rpow_nonneg h2 p))) h1p0.le
    have hinner_le : ⟪y, x⟫_ℝ ≤ MK * ‖y‖ := by
      calc ⟪y, x⟫_ℝ ≤ ‖y‖ * ‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm y x)
        _ ≤ ‖y‖ * MK := mul_le_mul_of_nonneg_left
            ((hM x hx).trans (le_max_left M 0)) (norm_nonneg y)
        _ = MK * ‖y‖ := mul_comm _ _
    have hle_MK : legendreConj φ y ≤ MK * ‖y‖ := by linarith
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    push Not at hlt
    have hR0_le : R₀ ≤ ‖y‖ := (le_max_left R₀ 1).trans hlt.le
    have h1_le : 1 ≤ ‖y‖ := (le_max_right R₀ 1).trans hlt.le
    have hsup := hR₀ y hR0_le
    rw [Optimization.fenchelConjugate_eq_coe_legendreConj hφ.inClassL0.inGamma0
      hφ.isSupercoercive y, EReal.coe_le_coe_iff] at hsup
    nlinarith
  have hone_side : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      |(lpAsplundPath p φ ψ t₂ x).toReal - (lpAsplundPath p φ ψ t₁ x).toReal| ≤
        C * (t₂ - t₁) ^ (1 / p) := fun {t₁ t₂} ht₁ ht₁₂ ↦ by
    have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
    have hφ₁ := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp ht₁
    have hφ₂ := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp ht₂
    have hle_path : (lpAsplundPath p φ ψ t₂ x).toReal ≤ (lpAsplundPath p φ ψ t₁ x).toReal := by
      have h := lpAsplundPath_antitone_of_le hφ hψ hp ht₁ ht₁₂ x
      rwa [← EReal.coe_toReal (hφ₂.ne_top x) (hφ₂.ne_bot x),
        ← EReal.coe_toReal (hφ₁.ne_top x) (hφ₁.ne_bot x), EReal.coe_le_coe_iff] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hle_path), neg_sub]
    set y₁ : E := gradient (fun z ↦ (lpAsplundPath p φ ψ t₁ z).toReal) x
    have hx_int₁ : x ∈ interior {z : E | lpAsplundPath p φ ψ t₁ z ≠ ⊤} := by
      rw [eq_univ_of_forall (s := {z : E | lpAsplundPath p φ ψ t₁ z ≠ ⊤}) hφ₁.ne_top,
        interior_univ]
      exact mem_univ x
    have hfy₁ := Optimization.toReal_add_legendreConj_gradient_eq hφ₁.inClassL0.inGamma0
      (isLegendre_of_inClassL0Prime hφ₁) hx_int₁
    rw [legendreConj_lpAsplundPath hφ hψ hp ht₁] at hfy₁
    have hsub₂ := TauCeti.sub_le_fenchelConjugate (innerₗ E)
      (fun z ↦ (lpRadialPath p φ ψ t₂ z : EReal)) y₁ x
    rw [← lpAsplundPath_eq_fenchelConjugate_lpRadialPath hφ hψ hp ht₂, innerₗ_apply_apply,
      ← EReal.coe_toReal (hφ₂.ne_top x) (hφ₂.ne_bot x), ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hsub₂
    have hdiff_rad : lpRadialPath p φ ψ t₂ y₁ - lpRadialPath p φ ψ t₁ y₁ ≤
        (t₂ - t₁) ^ (1 / p) * legendreConj ψ y₁ := by
      have hφ_nn := Real.rpow_nonneg (legendreConj_nonneg_of_inClassL0Prime hφ y₁) p
      have hψ_nn := legendreConj_nonneg_of_inClassL0Prime hψ y₁
      have hψp_nn := Real.rpow_nonneg hψ_nn p
      have hA : 0 ≤ (legendreConj φ y₁) ^ p + t₁ * (legendreConj ψ y₁) ^ p :=
        add_nonneg hφ_nn (mul_nonneg ht₁ hψp_nn)
      have hB : 0 ≤ (t₂ - t₁) * (legendreConj ψ y₁) ^ p :=
        mul_nonneg (sub_nonneg.mpr ht₁₂) hψp_nn
      have hsplit : (legendreConj φ y₁) ^ p + t₂ * (legendreConj ψ y₁) ^ p =
          ((legendreConj φ y₁) ^ p + t₁ * (legendreConj ψ y₁) ^ p) +
            (t₂ - t₁) * (legendreConj ψ y₁) ^ p := by ring
      have hrpow := Real.rpow_add_le_add_rpow hA hB h1p0.le h1p1
      rw [← hsplit] at hrpow
      rw [Real.mul_rpow (sub_nonneg.mpr ht₁₂) hψp_nn, one_div,
        Real.rpow_rpow_inv hψ_nn hp0.ne', ← one_div] at hrpow
      rw [lpRadialPath_apply, lpRadialPath_apply]
      linarith
    have hCy₁ : legendreConj ψ y₁ ≤ C := by
      have hnorm := hC₀ y₁ (hgrad_bound ht₁)
      rw [Real.norm_eq_abs] at hnorm
      exact ((le_abs_self _).trans hnorm).trans (le_max_left C₀ 0)
    have hmul : (t₂ - t₁) ^ (1 / p) * legendreConj ψ y₁ ≤ C * (t₂ - t₁) ^ (1 / p) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hCy₁ (Real.rpow_nonneg (sub_nonneg.mpr ht₁₂) _)
    linarith
  rcases le_total s t with hst | hts
  · have h := hone_side hs hst
    rwa [abs_of_nonneg (sub_nonneg.mpr hst)]
  · have h := hone_side ht hts
    rw [abs_sub_comm (lpAsplundPath p φ ψ t x).toReal, abs_sub_comm t s,
      abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h

/-- **Lemma 3.1**: Fix $s \ge 0$. For every compact set
$K \subseteq E$, $\varphi_t(x) \to \varphi_s(x)$ uniformly in $x \in K$ as $t \to s$ ($t \ge 0$). -/
theorem tendstoUniformlyOn_lpAsplundPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p s : ℝ} (hp : 1 < p) (hs : 0 ≤ s)
    {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn (fun t x ↦ (lpAsplundPath p φ ψ t x).toReal)
      (fun x ↦ (lpAsplundPath p φ ψ s x).toReal) (nhdsWithin s (Set.Ici 0)) K := by
  obtain ⟨C, hC_nn, hbound⟩ := exists_const_abs_sub_lpAsplundPath_le hφ hψ hp hK
  have hp0 : 0 < p := by linarith
  have h1p0 : 0 < 1 / p := one_div_pos.mpr hp0
  have hlim : Tendsto (fun t : ℝ ↦ C * |t - s| ^ (1 / p)) (nhdsWithin s (Set.Ici 0)) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ C * |t - s| ^ (1 / p)) :=
      continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const
        fun _ ↦ Or.inr h1p0.le)
    have h0 : C * |s - s| ^ (1 / p) = 0 := by
      rw [sub_self, abs_zero, Real.zero_rpow h1p0.ne', mul_zero]
    convert (hcont.continuousAt (x := s)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ))) using 2
    exact h0.symm
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hε)] with
    t (ht : 0 ≤ t) hlt x hx
  rw [dist_comm, Real.dist_eq]
  exact lt_of_le_of_lt (hbound hs ht x hx) hlt

/-- Consequence of `lem:phitunifconv` and `thm:gradunifconv`: for $s \ge 0$ and any compact
$K \subseteq E$, $\nabla\varphi_t(x) \to \nabla\varphi_s(x)$ uniformly in $x \in K$ as
$t \to s$ ($t \ge 0$). -/
theorem tendstoUniformlyOn_gradient_lpAsplundPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p s : ℝ} (hp : 1 < p) (hs : 0 ≤ s)
    {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn (fun t x ↦ gradient (fun z ↦ (lpAsplundPath p φ ψ t z).toReal) x)
      (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal)) (nhdsWithin s (Set.Ici 0)) K := by
  refine tendstoUniformlyOn_gradient_of_convexOn_tendsto_nhdsWithin isOpen_univ hs
    (fun t ht ↦ (inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp ht).strictConvexOn.convexOn)
    (fun t ht x _ ↦
      (inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp ht).contDiff_one.differentiable
        one_ne_zero x)
    (fun x _ ↦ (tendstoUniformlyOn_lpAsplundPath hφ hψ hp hs isCompact_singleton).tendsto_at
      (mem_singleton x))
    hK (subset_univ K)

private lemma continuousOn_prod_Ici_of_tendstoUniformlyOn {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (G : ℝ → E → F)
    (hcont : ∀ t ≥ (0 : ℝ), Continuous (G t))
    (hunif : ∀ s ≥ (0 : ℝ), ∀ x₀ : E,
      TendstoUniformlyOn G (G s) (nhdsWithin s (Set.Ici 0)) (closedBall x₀ 1)) :
    ContinuousOn (fun q : E × ℝ ↦ G q.2 q.1) (univ ×ˢ Set.Ici (0 : ℝ)) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨x₀, s₀⟩ ⟨_, hs₀ : 0 ≤ s₀⟩ ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hcont s₀ hs₀).continuousAt
    (ε / 2) (half_pos hε)
  have hu := Metric.tendstoUniformlyOn_iff.mp (hunif s₀ hs₀ x₀) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hu
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hu
  refine ⟨min (min δ₁ 1) δ₂, lt_min (lt_min hδ₁_pos zero_lt_one) hδ₂_pos, ?_⟩
  rintro ⟨x, t⟩ ⟨_, ht : 0 ≤ t⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hxs : dist x x₀ < min δ₁ 1 := lt_of_lt_of_le hdist.1 (min_le_left _ _)
  have hx_d1 : dist x x₀ < δ₁ := lt_of_lt_of_le hxs (min_le_left _ _)
  have hx_ball : x ∈ closedBall x₀ 1 :=
    mem_closedBall.mpr (lt_of_lt_of_le hxs (min_le_right _ _)).le
  have hts : dist t s₀ < δ₂ := lt_of_lt_of_le hdist.2 (min_le_right _ _)
  have h1 : dist (G t x) (G s₀ x) < ε / 2 := by
    rw [dist_comm]; exact hδ₂ hts ht x hx_ball
  have h2 : dist (G s₀ x) (G s₀ x₀) < ε / 2 := hδ₁ hx_d1
  exact (dist_triangle _ _ _).trans_lt (add_lt_add h1 h2) |>.trans_eq (add_halves ε)

/-- **Lemma 3.2 (`\label{lem:phitjointcont}`, potential)**: The map
$(x, t) \mapsto \varphi_t(x)$ is jointly continuous on $E \times [0, \infty)$. -/
theorem continuousOn_lpAsplundPath {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ ψ : E → EReal} (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ)
    {p : ℝ} (hp : 1 < p) :
    ContinuousOn (fun q : E × ℝ ↦ (lpAsplundPath p φ ψ q.2 q.1).toReal)
      (univ ×ˢ Set.Ici (0 : ℝ)) :=
  continuousOn_prod_Ici_of_tendstoUniformlyOn
    (fun t x ↦ (lpAsplundPath p φ ψ t x).toReal)
    (fun _ ht ↦ (inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp ht).contDiff_one.continuous)
    (fun _ hs x₀ ↦ tendstoUniformlyOn_lpAsplundPath hφ hψ hp hs (isCompact_closedBall x₀ 1))

/-- **Lemma 3.2 (`\label{lem:phitjointcont}`, density)**: The map
$(x, t) \mapsto e^{-\varphi_t(x)}$ is jointly continuous on $E \times [0, \infty)$. -/
theorem continuousOn_exp_neg_lpAsplundPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p : ℝ} (hp : 1 < p) :
    ContinuousOn (fun q : E × ℝ ↦ Real.exp (-(lpAsplundPath p φ ψ q.2 q.1).toReal))
      (univ ×ˢ Set.Ici (0 : ℝ)) :=
  Real.continuous_exp.comp_continuousOn (continuousOn_lpAsplundPath hφ hψ hp).neg

/-- Joint continuity of $(x, t) \mapsto \nabla \varphi_t(x)$ on $E \times [0, \infty)$. -/
theorem continuousOn_gradient_lpAsplundPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p : ℝ} (hp : 1 < p) :
    ContinuousOn (fun q : E × ℝ ↦ gradient (fun z ↦ (lpAsplundPath p φ ψ q.2 z).toReal) q.1)
      (univ ×ˢ Set.Ici (0 : ℝ)) := by
  refine continuousOn_prod_Ici_of_tendstoUniformlyOn
    (fun t x ↦ gradient (fun z ↦ (lpAsplundPath p φ ψ t z).toReal) x) (fun t ht ↦ ?_)
    (fun s hs x₀ ↦
      tendstoUniformlyOn_gradient_lpAsplundPath hφ hψ hp hs (isCompact_closedBall x₀ 1))
  have hφt := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp ht
  have hcont := Optimization.continuousOn_gradient_toReal_of_isLegendre hφt.inClassL0.inGamma0
    (isLegendre_of_inClassL0Prime hφt)
  rwa [eq_univ_of_forall (s := {z : E | lpAsplundPath p φ ψ t z ≠ ⊤}) hφt.ne_top,
    interior_univ, continuousOn_univ] at hcont

end UniformAndJointContinuity

/-! ### 3. Time Derivative of $\varphi_t$ (`\label{lem:dphitdt}`, `\eqref{eq:derivatt0}`) -/

section TimeDerivative

/-- For $x \ne 0$ and $t \ge 0$, $\nabla\varphi_t(x) \ne 0$. -/
theorem gradient_lpAsplundPath_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t)
    {x : E} (hx : x ≠ 0) :
    gradient (fun z ↦ (lpAsplundPath p φ ψ t z).toReal) x ≠ 0 := by
  have hφt := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp ht
  have hleg := isLegendre_of_inClassL0Prime hφt
  intro hgrad0
  have hx_int : x ∈ interior {z : E | lpAsplundPath p φ ψ t z ≠ ⊤} := by
    rw [eq_univ_of_forall (s := {z : E | lpAsplundPath p φ ψ t z ≠ ⊤}) hφt.ne_top, interior_univ]
    exact mem_univ x
  have hinv := Optimization.gradient_legendreConj_comp_gradient hφt.inClassL0.inGamma0 hleg
    hφt.isSupercoercive hx_int
  rw [hgrad0, gradient_legendreConj_zero_of_inClassL0Prime hφt] at hinv
  exact hx hinv.symm

private lemma hasDerivAt_lpRadialPath_time {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r)
    {z : E} (hz : z ≠ 0) :
    HasDerivAt (fun t ↦ lpRadialPath p φ ψ t z)
      ((1 / p) * (legendreConj ψ z) ^ p * (lpRadialPath p φ ψ r z) ^ (1 - p)) r := by
  have hp0 : 0 < p := by linarith
  have hφz : 0 < legendreConj φ z := legendreConj_pos_of_inClassL0Prime hφ hz
  have hψz : 0 ≤ legendreConj ψ z := legendreConj_nonneg_of_inClassL0Prime hψ z
  let g : ℝ → ℝ := fun t ↦ (legendreConj φ z) ^ p + t * (legendreConj ψ z) ^ p
  have hgr_pos : 0 < g r :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hφz p) (mul_nonneg hr (Real.rpow_nonneg hψz p))
  have hg_deriv : HasDerivAt g ((legendreConj ψ z) ^ p) r := by
    have hlin : HasDerivAt (fun t : ℝ ↦ legendreConj φ z ^ p + t * legendreConj ψ z ^ p)
        (0 + 1 * legendreConj ψ z ^ p) r :=
      (hasDerivAt_const r (legendreConj φ z ^ p)).add
        ((hasDerivAt_id r).mul_const (legendreConj ψ z ^ p))
    simpa [g] using hlin
  have hcomp := (Real.hasDerivAt_rpow_const (p := 1 / p) (Or.inl hgr_pos.ne')).comp r hg_deriv
  have hrpow_eq : g r ^ (1 / p - 1) = (lpRadialPath p φ ψ r z) ^ (1 - p) := by
    have hhr_pos : 0 < lpRadialPath p φ ψ r z := lpRadialPath_pos_of_ne_zero hφ hψ hr hz
    have hgr_eq : g r = (lpRadialPath p φ ψ r z) ^ p := by
      dsimp only [g]; rw [lpRadialPath_apply, one_div]
      exact (Real.rpow_inv_rpow hgr_pos.le hp0.ne').symm
    rw [hgr_eq, ← Real.rpow_mul hhr_pos.le]
    congr 1; field_simp [hp0.ne']
  rw [show ((fun x : ℝ ↦ x ^ (1 / p)) ∘ g) = fun t ↦ lpRadialPath p φ ψ t z from
      funext fun t ↦ (lpRadialPath_apply p φ ψ t z).symm,
    hrpow_eq] at hcomp
  convert hcomp using 1
  ring

/-- **Lemma 2.5 (`\label{lem:dphitdt}`, origin case)**: at $x = 0$, $t \mapsto \varphi_t(0)$
vanishes identically on $[0, \infty)$, so its derivative within $[0, \infty)$ is $0$. -/
theorem hasDerivWithinAt_lpAsplundPath_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t₀ : ℝ} (hp : 1 < p) (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun t : ℝ ↦ (lpAsplundPath p φ ψ t 0).toReal) 0 (Set.Ici 0) t₀ := by
  refine (hasDerivWithinAt_const t₀ (Set.Ici (0 : ℝ)) (0 : ℝ)).congr (fun t ht ↦ ?_) ?_
  · rw [(inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp ht).inClassL0.apply_zero,
      EReal.toReal_zero]
  · rw [(inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp ht₀).inClassL0.apply_zero,
      EReal.toReal_zero]

/-- **Lemma 2.5 (`\label{lem:dphitdt}`, right-hand / bilateral derivative on $[0, \infty)$)**:
For $\varphi, \psi \in \mathscr{L}_0'$, $p > 1$, $t_0 \ge 0$, and all $x \in E$,
$t \mapsto \varphi_t(x)$ has derivative within $[0, \infty)$ at $t_0$ equal to
$-\frac{1}{p}(\psi^*(\nabla \varphi_{t_0}(x)))^p (\varphi_{t_0}^*(\nabla \varphi_{t_0}(x)))^{1-p}$
(which automatically equals $0$ at $x = 0$). -/
theorem hasDerivWithinAt_lpAsplundPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t₀ : ℝ} (hp : 1 < p) (ht₀ : 0 ≤ t₀)
    (x : E) :
    HasDerivWithinAt (fun t : ℝ ↦ (lpAsplundPath p φ ψ t x).toReal)
      (-(1 / p) * (legendreConj ψ (gradient (fun z ↦ (lpAsplundPath p φ ψ t₀ z).toReal) x)) ^ p *
        (legendreConj (lpAsplundPath p φ ψ t₀)
          (gradient (fun z ↦ (lpAsplundPath p φ ψ t₀ z).toReal) x)) ^ (1 - p))
      (Set.Ici 0) t₀ := by
  classical
  by_cases hx : x = 0
  · subst hx
    have hφt0 := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp ht₀
    have hgrad0 : gradient (fun z ↦ (lpAsplundPath p φ ψ t₀ z).toReal) 0 = 0 :=
      gradient_toReal_zero_of_inClassL0Prime hφt0
    have hval0 : -(1 / p) *
        (legendreConj ψ (gradient (fun z ↦ (lpAsplundPath p φ ψ t₀ z).toReal) 0)) ^ p *
        (legendreConj (lpAsplundPath p φ ψ t₀)
          (gradient (fun z ↦ (lpAsplundPath p φ ψ t₀ z).toReal) 0)) ^ (1 - p) = 0 := by
      rw [hgrad0, legendreConj_zero_of_inClassL0Prime hψ, Real.zero_rpow (by linarith : p ≠ 0),
        mul_zero, zero_mul]
    rw [hval0]
    exact hasDerivWithinAt_lpAsplundPath_zero hφ hψ hp ht₀
  · have hp0 : 0 < p := by linarith
    set y : ℝ → E := fun t ↦ gradient (fun z ↦ (lpAsplundPath p φ ψ t z).toReal) x
    have hy₀_ne : y t₀ ≠ 0 := gradient_lpAsplundPath_ne_zero hφ hψ hp ht₀ hx
    have hL_eq : (legendreConj (lpAsplundPath p φ ψ t₀) (y t₀)) =
        lpRadialPath p φ ψ t₀ (y t₀) := by
      rw [legendreConj_lpAsplundPath hφ hψ hp ht₀]
    set L : ℝ := (1 / p) * (legendreConj ψ (y t₀)) ^ p * (lpRadialPath p φ ψ t₀ (y t₀)) ^ (1 - p)
    have hderiv_eq : -(1 / p) * (legendreConj ψ (y t₀)) ^ p *
        (legendreConj (lpAsplundPath p φ ψ t₀) (y t₀)) ^ (1 - p) = -L := by
      rw [hL_eq]; dsimp only [L]; ring
    rw [hderiv_eq]
    have hy_tendsto : Tendsto y (nhdsWithin t₀ (Set.Ici 0)) (𝓝 (y t₀)) := by
      have hu := tendstoUniformlyOn_gradient_lpAsplundPath hφ hψ hp ht₀
        (isCompact_singleton (x := x))
      exact hu.tendsto_at (mem_singleton x)
    let K : ℝ × E → ℝ := fun q ↦
      (1 / p) * (legendreConj ψ q.2) ^ p * (lpRadialPath p φ ψ q.1 q.2) ^ (1 - p)
    have hK_cont : ContinuousAt K (t₀, y t₀) := by
      have hψ_cont : Continuous (legendreConj ψ) :=
        (inClassL0Prime_fenchelConjugate hψ).contDiff_one.continuous
      have hφ_cont : Continuous (legendreConj φ) :=
        (inClassL0Prime_fenchelConjugate hφ).contDiff_one.continuous
      have hh_cont : Continuous (fun q : ℝ × E ↦ lpRadialPath p φ ψ q.1 q.2) := by
        refine Continuous.rpow (Continuous.add ((hφ_cont.comp continuous_snd).rpow_const
          fun _ ↦ Or.inr hp0.le) (continuous_fst.mul ((hψ_cont.comp continuous_snd).rpow_const
          fun _ ↦ Or.inr hp0.le))) continuous_const fun q ↦ ?_
        right; positivity
      have hK0_pos : lpRadialPath p φ ψ t₀ (y t₀) ≠ 0 :=
        (lpRadialPath_pos_of_ne_zero hφ hψ ht₀ hy₀_ne).ne'
      exact (continuousAt_const.mul ((hψ_cont.continuousAt.comp continuousAt_snd).rpow
        continuousAt_const (Or.inr hp0))).mul
        (hh_cont.continuousAt.rpow continuousAt_const (Or.inl hK0_pos))
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hK_cont (ε / 2) (half_pos hε)
    have hball_ne0 : ∀ z ∈ ball (y t₀) (min δ₁ (‖y t₀‖ / 2)), z ≠ 0 := fun z hz ↦ by
      have hlt := lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _)
      intro hz0; rw [hz0, dist_zero_left] at hlt; linarith [norm_pos_iff.mpr hy₀_ne]
    set δ₀ : ℝ := min δ₁ (‖y t₀‖ / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos (half_pos (norm_pos_iff.mpr hy₀_ne))
    have hev_y : ∀ᶠ t in nhdsWithin t₀ (Set.Ici 0), y t ∈ ball (y t₀) δ₀ :=
      hy_tendsto (Metric.ball_mem_nhds (y t₀) hδ₀_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_y
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hev_y
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ⟨ht_Ici, ht_ne⟩ hdist ↦ ?_⟩
    have ht_nn : 0 ≤ t := ht_Ici
    have ht_d1 : dist t t₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
    have ht_d2 : dist t t₀ < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
    have hyt_ball : y t ∈ ball (y t₀) δ₀ := hδ₂ ht_d2 ht_Ici
    have hyt_ne : y t ≠ 0 := hball_ne0 (y t) hyt_ball
    have hmvt_z : ∀ {z : E}, z ∈ ball (y t₀) δ₀ → z ≠ 0 →
        |slope (fun r ↦ lpRadialPath p φ ψ r z) t₀ t - L| ≤ ε / 2 := fun {z} hz_ball hz_ne ↦ by
      have huIcc_nn : ∀ r ∈ uIcc t₀ t, 0 ≤ r := fun r hr ↦ by
        rcases le_total t₀ t with hle | hle
        · rw [uIcc_of_le hle] at hr; linarith [hr.1]
        · rw [uIcc_of_ge hle] at hr; linarith [hr.1]
      have hderiv_seg : ∀ r ∈ uIcc t₀ t,
          HasDerivWithinAt (fun τ ↦ lpRadialPath p φ ψ τ z - L * τ) (K (r, z) - L)
            (uIcc t₀ t) r := fun r hr ↦
        ((hasDerivAt_lpRadialPath_time hφ hψ hp (huIcc_nn r hr) hz_ne).fun_sub
          (by simpa using (hasDerivAt_id r).const_mul L)).hasDerivWithinAt
      have hbound_seg : ∀ r ∈ uIcc t₀ t, ‖K (r, z) - L‖ ≤ ε / 2 := fun r hr ↦ by
        have hr_d : dist r t₀ < δ₁ := by
          have hsub : dist r t₀ ≤ dist t t₀ := by
            rw [Real.dist_eq, Real.dist_eq]
            rcases le_total t₀ t with hle | hle
            · rw [uIcc_of_le hle] at hr
              rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [hr.2]
            · rw [uIcc_of_ge hle] at hr
              rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (sub_nonpos.mpr hle)]
              linarith [hr.1]
          exact lt_of_le_of_lt hsub ht_d1
        have hz_d : dist z (y t₀) < δ₁ := lt_of_lt_of_le (mem_ball.mp hz_ball) (min_le_left _ _)
        have hpair : dist (r, z) (t₀, y t₀) < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff]; exact ⟨hr_d, hz_d⟩
        have hK_lt := hδ₁ hpair
        rw [Real.dist_eq] at hK_lt
        exact hK_lt.le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hderiv_seg hbound_seg (convex_uIcc t₀ t) left_mem_uIcc right_mem_uIcc
      have hsub_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht_ne
      rw [show (lpRadialPath p φ ψ t z - L * t) - (lpRadialPath p φ ψ t₀ z - L * t₀) =
          (t - t₀) * (slope (fun r ↦ lpRadialPath p φ ψ r z) t₀ t - L) by
        rw [slope_def_field]; field_simp [hsub_ne]; ring,
        norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have habs : 0 < |t - t₀| := abs_pos.mpr hsub_ne
      nlinarith
    have hzy₀ := hmvt_z (mem_ball_self hδ₀_pos) hy₀_ne
    have hzyt := hmvt_z hyt_ball hyt_ne
    have hfy_le : ∀ (s₁ s₂ : ℝ), 0 ≤ s₁ → 0 ≤ s₂ →
        (lpAsplundPath p φ ψ s₁ x).toReal - (lpAsplundPath p φ ψ s₂ x).toReal ≤
          lpRadialPath p φ ψ s₂ (y s₁) - lpRadialPath p φ ψ s₁ (y s₁) := by
      intro s₁ s₂ hs₁ hs₂
      have hφ₁ := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp hs₁
      have hφ₂ := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp hs₂
      have hx_int : x ∈ interior {z : E | lpAsplundPath p φ ψ s₁ z ≠ ⊤} := by
        rw [eq_univ_of_forall (s := {z : E | lpAsplundPath p φ ψ s₁ z ≠ ⊤}) hφ₁.ne_top,
          interior_univ]
        exact mem_univ x
      have hfy := Optimization.toReal_add_legendreConj_gradient_eq hφ₁.inClassL0.inGamma0
        (isLegendre_of_inClassL0Prime hφ₁) hx_int
      rw [legendreConj_lpAsplundPath hφ hψ hp hs₁] at hfy
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E)
        (fun z ↦ (lpRadialPath p φ ψ s₂ z : EReal)) (y s₁) x
      rw [← lpAsplundPath_eq_fenchelConjugate_lpRadialPath hφ hψ hp hs₂, innerₗ_apply_apply,
        ← EReal.coe_toReal (hφ₂.ne_top x) (hφ₂.ne_bot x), ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hsub
      linarith
    have hupper_t := hfy_le t t₀ ht_nn ht₀
    have hlower_t := hfy_le t₀ t ht₀ ht_nn
    rw [Real.dist_eq, slope_def_field]
    have hsl_bound : |((lpAsplundPath p φ ψ t x).toReal - (lpAsplundPath p φ ψ t₀ x).toReal) /
        (t - t₀) - (-L)| ≤ ε / 2 := by
      rw [sub_neg_eq_add, abs_le]
      rcases lt_or_gt_of_ne ht_ne with hlt | hgt
      · have hneg : t - t₀ < 0 := sub_neg.mpr hlt
        have h1 : -(lpRadialPath p φ ψ t (y t) - lpRadialPath p φ ψ t₀ (y t)) / (t - t₀) ≤
            ((lpAsplundPath p φ ψ t x).toReal - (lpAsplundPath p φ ψ t₀ x).toReal) /
              (t - t₀) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonpos_right (by linarith) (inv_nonpos.mpr hneg.le)
        have h2 : ((lpAsplundPath p φ ψ t x).toReal - (lpAsplundPath p φ ψ t₀ x).toReal) /
              (t - t₀) ≤
            -(lpRadialPath p φ ψ t (y t₀) - lpRadialPath p φ ψ t₀ (y t₀)) / (t - t₀) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonpos_right (by linarith) (inv_nonpos.mpr hneg.le)
        rw [slope_def_field, abs_le] at hzy₀ hzyt
        rw [show -(lpRadialPath p φ ψ t (y t) - lpRadialPath p φ ψ t₀ (y t)) / (t - t₀) =
            -((lpRadialPath p φ ψ t (y t) - lpRadialPath p φ ψ t₀ (y t)) / (t - t₀)) by
          ring] at h1
        rw [show -(lpRadialPath p φ ψ t (y t₀) - lpRadialPath p φ ψ t₀ (y t₀)) / (t - t₀) =
            -((lpRadialPath p φ ψ t (y t₀) - lpRadialPath p φ ψ t₀ (y t₀)) / (t - t₀)) by
          ring] at h2
        constructor <;> linarith
      · have hpos : 0 < t - t₀ := sub_pos.mpr hgt
        have h1 : -(lpRadialPath p φ ψ t (y t₀) - lpRadialPath p φ ψ t₀ (y t₀)) / (t - t₀) ≤
            ((lpAsplundPath p φ ψ t x).toReal - (lpAsplundPath p φ ψ t₀ x).toReal) /
              (t - t₀) :=
          div_le_div_of_nonneg_right (by linarith) hpos.le
        have h2 : ((lpAsplundPath p φ ψ t x).toReal - (lpAsplundPath p φ ψ t₀ x).toReal) /
              (t - t₀) ≤
            -(lpRadialPath p φ ψ t (y t) - lpRadialPath p φ ψ t₀ (y t)) / (t - t₀) :=
          div_le_div_of_nonneg_right (by linarith) hpos.le
        rw [slope_def_field, abs_le] at hzy₀ hzyt
        rw [show -(lpRadialPath p φ ψ t (y t₀) - lpRadialPath p φ ψ t₀ (y t₀)) / (t - t₀) =
            -((lpRadialPath p φ ψ t (y t₀) - lpRadialPath p φ ψ t₀ (y t₀)) / (t - t₀)) by
          ring] at h1
        rw [show -(lpRadialPath p φ ψ t (y t) - lpRadialPath p φ ψ t₀ (y t)) / (t - t₀) =
            -((lpRadialPath p φ ψ t (y t) - lpRadialPath p φ ψ t₀ (y t)) / (t - t₀)) by
          ring] at h2
        constructor <;> linarith
    exact lt_of_le_of_lt hsl_bound (half_lt_self hε)

/-- **Lemma 2.5 (`\label{lem:dphitdt}`, open-interior derivative for $t_0 > 0$)**:
For $\varphi, \psi \in \mathscr{L}_0'$, $p > 1$, and $t_0 > 0$, $t \mapsto \varphi_t(x)$ has
bilateral derivative at $t_0$. -/
theorem hasDerivAt_lpAsplundPath {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ ψ : E → EReal} (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ)
    {p t₀ : ℝ} (hp : 1 < p) (ht₀ : 0 < t₀) (x : E) :
    HasDerivAt (fun t : ℝ ↦ (lpAsplundPath p φ ψ t x).toReal)
      (-(1 / p) * (legendreConj ψ (gradient (fun z ↦ (lpAsplundPath p φ ψ t₀ z).toReal) x)) ^ p *
        (legendreConj (lpAsplundPath p φ ψ t₀)
          (gradient (fun z ↦ (lpAsplundPath p φ ψ t₀ z).toReal) x)) ^ (1 - p))
      t₀ :=
  (hasDerivWithinAt_lpAsplundPath hφ hψ hp ht₀.le x).hasDerivAt
    (Ici_mem_nhds ht₀)

/-- **Time derivative of $t \mapsto e^{-\varphi_t(x)}$** within $[0, \infty)$ at any $t_0 \ge 0$
(and within $[0, 1]$ for $t_0 \in [0, 1]$). -/
theorem hasDerivWithinAt_exp_neg_lpAsplundPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t₀ : ℝ} (hp : 1 < p) (ht₀ : 0 ≤ t₀)
    (x : E) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-(lpAsplundPath p φ ψ t x).toReal))
      (Real.exp (-(lpAsplundPath p φ ψ t₀ x).toReal) *
        ((1 / p) *
          (legendreConj ψ (gradient (fun z ↦ (lpAsplundPath p φ ψ t₀ z).toReal) x)) ^ p *
          (legendreConj (lpAsplundPath p φ ψ t₀)
            (gradient (fun z ↦ (lpAsplundPath p φ ψ t₀ z).toReal) x)) ^ (1 - p)))
      (Set.Ici 0) t₀ := by
  have hd := (hasDerivWithinAt_lpAsplundPath hφ hψ hp ht₀ x).neg.exp
  convert hd using 1
  simp only [Pi.neg_apply]
  ring

end TimeDerivative

end Papers.arxiv_2607_07094
