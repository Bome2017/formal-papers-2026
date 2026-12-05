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

public import Papers.arxiv_2607_07094.TimeDerivative

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Perturbation Integrand Continuity and Uniform Exponential Decay Bounds

Formalization of the Section 3 continuity and uniform growth estimates from Sun and Zhu's note on
the first variation of log-concave total mass:

1. The perturbation integrand
   $F(s, x) = (\psi^*(\nabla \varphi_s(x)))^p (\varphi_s^*(\nabla \varphi_s(x)))^{1 - p}$, its
   nonnegativity, vanishing at $x = 0$, and relation to $\partial_t e^{-\varphi_t(x)}$.
2. Joint continuity of $F(s, x)$ on $(E \setminus \{0\}) \times [0, \infty)$, vanishing limit
$\lim_{(x, t) \to (0, s_0)} F(t, x) = 0$, and consequent joint continuity of $F(s, x)$ and
   $\partial_t e^{-\varphi_t(x)}$ on $E \times [0, 1]$.
3. The admissibility domination bound $F(s, x) \le c^{-1} \varphi_s^*(\nabla \varphi_s(x))$ and
   uniform linear lower growth $\varphi_s(x) \ge a \|x\| + b$ for all $s \in [0, 1]$ and $x \in E$.

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `perturbationIntegrand`: $F(s, x) = (\psi^*(\nabla \varphi_s(x)))^p
  (\varphi_s^*(\nabla \varphi_s(x)))^{1 - p}$.
- `continuousOn_perturbationIntegrand_offZero`: continuity of $F$ away from $x = 0$.
- `tendsto_perturbationIntegrand_zero`: vanishing limit of $F$ at $x = 0$.
- `continuousOn_perturbationIntegrand` and `continuousOn_dt_exp_neg_lpAsplundPath`: joint
  continuity of $F(s, x)$ and $\partial_t e^{-\varphi_t(x)}$ on $E \times [0, 1]$.
- `perturbationIntegrand_le_inv_mul_lpRadialPath`: admissibility upper bound on $F(s, x)$.
- `exists_uniform_linear_lower_bound_lpAsplundPath`: uniform linear lower bound on $\varphi_s(x)$
  for $s \in [0, 1]$.

## Source correspondence

- `A_note_on_first_variation_of_logconcave_mass.tex`
  (`arXiv:2607.07094`): Section 3 (`\label{lem:Fcontaway0}`, and the
  uniform admissibility and linear lower bounds in the proof of `\label{lem:intunifconv}`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open PaperLib
open Optimization (legendreConj)
open TauCeti (fenchelConjugate)
open scoped InnerProductSpace

namespace Papers.arxiv_2607_07094

/-! ### 1. The Perturbation Integrand $F(s, x)$ and Continuity -/

section PerturbationIntegrand

/-- The perturbation integrand
$F(s, x) = (\psi^*(\nabla \varphi_s(x)))^p (\varphi_s^*(\nabla \varphi_s(x)))^{1 - p}$
appearing in $\partial_t e^{-\varphi_t(x)} = \frac{1}{p} e^{-\varphi_t(x)} F(t, x)$. -/
@[expose] noncomputable def perturbationIntegrand {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (p : ℝ) (φ ψ : E → EReal) (s : ℝ) (x : E) : ℝ :=
  (legendreConj ψ (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) x)) ^ p *
    (legendreConj (lpAsplundPath p φ ψ s)
      (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) x)) ^ (1 - p)

theorem perturbationIntegrand_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (p : ℝ) (φ ψ : E → EReal) (s : ℝ) (x : E) :
    perturbationIntegrand p φ ψ s x =
      (legendreConj ψ (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) x)) ^ p *
        (legendreConj (lpAsplundPath p φ ψ s)
          (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) x)) ^ (1 - p) := rfl

@[simp]
theorem perturbationIntegrand_apply_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p s : ℝ} (hp : 1 < p) (hs : 0 ≤ s) :
    perturbationIntegrand p φ ψ s 0 = 0 := by
  have hφs := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp hs
  rw [perturbationIntegrand_def, gradient_toReal_zero_of_inClassL0Prime hφs,
    legendreConj_zero_of_inClassL0Prime hψ, Real.zero_rpow (by linarith : p ≠ 0), zero_mul]

theorem perturbationIntegrand_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p s : ℝ} (hp : 1 < p) (hs : 0 ≤ s)
    (x : E) : 0 ≤ perturbationIntegrand p φ ψ s x := by
  have hφs := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp hs
  rw [perturbationIntegrand_def]
  exact mul_nonneg (Real.rpow_nonneg (legendreConj_nonneg_of_inClassL0Prime hψ _) p)
    (Real.rpow_nonneg (legendreConj_nonneg_of_inClassL0Prime hφs _) (1 - p))

/-- Derivative of $t \mapsto e^{-\varphi_t(x)}$ within $[0, 1]$ written in terms of
`perturbationIntegrand`. -/
theorem hasDerivWithinAt_exp_neg_lpAsplundPath_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p t₀ : ℝ} (hp : 1 < p)
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (x : E) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-(lpAsplundPath p φ ψ t x).toReal))
      (Real.exp (-(lpAsplundPath p φ ψ t₀ x).toReal) *
        ((1 / p) * perturbationIntegrand p φ ψ t₀ x))
      (Set.Icc 0 1) t₀ := by
  have hd := (hasDerivWithinAt_exp_neg_lpAsplundPath hφ hψ hp ht₀.1 x).mono
    (fun _ h ↦ h.1 : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0)
  convert hd using 1
  rw [perturbationIntegrand_def]
  ring

/-- **Lemma 3.3**: $F(s, x)$ is jointly continuous on
$(E \setminus \{0\}) \times [0, \infty)$. -/
theorem continuousOn_perturbationIntegrand_offZero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p : ℝ} (hp : 1 < p) :
    ContinuousOn (fun q : E × ℝ ↦ perturbationIntegrand p φ ψ q.2 q.1)
      (({0}ᶜ : Set E) ×ˢ Set.Ici (0 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  set S : Set (E × ℝ) := ({0}ᶜ : Set E) ×ˢ Set.Ici (0 : ℝ)
  set G : E × ℝ → E := fun q ↦ gradient (fun z ↦ (lpAsplundPath p φ ψ q.2 z).toReal) q.1
  have hG : ContinuousOn G S :=
    (continuousOn_gradient_lpAsplundPath hφ hψ hp).mono (prod_mono (subset_univ _) Subset.rfl)
  have hψ_cont : Continuous (legendreConj ψ) :=
    (inClassL0Prime_fenchelConjugate hψ).contDiff_one.continuous
  have hφ_cont : Continuous (legendreConj φ) :=
    (inClassL0Prime_fenchelConjugate hφ).contDiff_one.continuous
  have hψG : ContinuousOn (fun q : E × ℝ ↦ (legendreConj ψ (G q)) ^ p) S :=
    (hψ_cont.continuousOn.comp hG fun _ _ ↦ mem_univ _).rpow_const fun _ _ ↦ Or.inr hp0.le
  have hφG : ContinuousOn (fun q : E × ℝ ↦ (legendreConj φ (G q)) ^ p) S :=
    (hφ_cont.continuousOn.comp hG fun _ _ ↦ mem_univ _).rpow_const fun _ _ ↦ Or.inr hp0.le
  have hH_sum : ContinuousOn
      (fun q : E × ℝ ↦ (legendreConj φ (G q)) ^ p + q.2 * (legendreConj ψ (G q)) ^ p) S :=
    hφG.add (continuousOn_snd.mul hψG)
  have hH : ContinuousOn (fun q : E × ℝ ↦ lpRadialPath p φ ψ q.2 (G q)) S := by
    refine (hH_sum.rpow_const fun _ _ ↦ Or.inr (one_div_pos.mpr hp0).le).congr fun q _ ↦ ?_
    exact (lpRadialPath_apply p φ ψ q.2 (G q)).symm
  have hH_pow : ContinuousOn (fun q : E × ℝ ↦ (lpRadialPath p φ ψ q.2 (G q)) ^ (1 - p)) S := by
    refine hH.rpow_const fun q hq ↦ Or.inl ?_
    have hGx : G q ≠ 0 :=
      gradient_lpAsplundPath_ne_zero hφ hψ hp hq.2 (mem_compl_singleton_iff.mp hq.1)
    exact (lpRadialPath_pos_of_ne_zero hφ hψ hq.2 hGx).ne'
  refine (hψG.mul hH_pow).congr fun q hq ↦ ?_
  rw [perturbationIntegrand_def, legendreConj_lpAsplundPath hφ hψ hp hq.2]
  rfl

/-- **Admissibility domination bound (`\eqref{eq:convexlowbd}` consequence)**: if
$c (\psi^*(y))^p \le (\varphi^*(y))^p$ for all $y \in E$ with $c > 0$, then
$F(s, x) \le c^{-1} \varphi_s^*(\nabla \varphi_s(x))$ for all $s \ge 0$ and $x \in E$. -/
theorem perturbationIntegrand_le_inv_mul_lpRadialPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p s c : ℝ} (hp : 1 < p) (hs : 0 ≤ s)
    (hc_pos : 0 < c) (hc : ∀ y : E, c * (legendreConj ψ y) ^ p ≤ (legendreConj φ y) ^ p)
    (x : E) :
    perturbationIntegrand p φ ψ s x ≤
      c⁻¹ * lpRadialPath p φ ψ s (gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) x) := by
  have hp0 : 0 < p := by linarith
  by_cases hx : x = 0
  · subst hx
    rw [perturbationIntegrand_apply_zero hφ hψ hp hs]
    exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (lpRadialPath_nonneg hφ hψ hs _)
  · set y : E := gradient (fun z ↦ (lpAsplundPath p φ ψ s z).toReal) x
    have hy_ne : y ≠ 0 := gradient_lpAsplundPath_ne_zero hφ hψ hp hs hx
    set h : ℝ := lpRadialPath p φ ψ s y
    have hh_pos : 0 < h := lpRadialPath_pos_of_ne_zero hφ hψ hs hy_ne
    have hψ_nn : 0 ≤ legendreConj ψ y := legendreConj_nonneg_of_inClassL0Prime hψ y
    have hhp_eq : h ^ p = (legendreConj φ y) ^ p + s * (legendreConj ψ y) ^ p := by
      dsimp only [h]; rw [lpRadialPath_apply, one_div]
      exact Real.rpow_inv_rpow
        (add_nonneg (Real.rpow_nonneg (legendreConj_nonneg_of_inClassL0Prime hφ y) p)
          (mul_nonneg hs (Real.rpow_nonneg hψ_nn p))) hp0.ne'
    have hψp_le_hp : c * (legendreConj ψ y) ^ p ≤ h ^ p := by
      have hnonneg : 0 ≤ s * (legendreConj ψ y) ^ p := mul_nonneg hs (Real.rpow_nonneg hψ_nn p)
      linarith [hc y]
    have hratio : (legendreConj ψ y) ^ p * h ^ (-p) ≤ c⁻¹ := by
      have h1 : (legendreConj ψ y) ^ p ≤ c⁻¹ * h ^ p := by
        rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]; exact hψp_le_hp
      rw [Real.rpow_neg hh_pos.le]
      calc (legendreConj ψ y) ^ p * (h ^ p)⁻¹ ≤ (c⁻¹ * h ^ p) * (h ^ p)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.rpow_nonneg hh_pos.le p))
        _ = c⁻¹ * (h ^ p * (h ^ p)⁻¹) := by ring
        _ = c⁻¹ := by rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hh_pos p).ne', mul_one]
    have hdecomp : h ^ (1 - p) = h ^ (-p) * h := by
      calc h ^ (1 - p) = h ^ (-p + 1) := by congr 1; ring
        _ = h ^ (-p) * h ^ (1 : ℝ) := Real.rpow_add hh_pos (-p) 1
        _ = h ^ (-p) * h := by rw [Real.rpow_one]
    rw [perturbationIntegrand_def, legendreConj_lpAsplundPath hφ hψ hp hs]
    change (legendreConj ψ y) ^ p * h ^ (1 - p) ≤ c⁻¹ * h
    rw [hdecomp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hratio hh_pos.le

/-- **Lemma 3.4**: For any fixed $s_0 \ge 0$,
$\lim_{(x, t) \to (0, s_0)} F(t, x) = 0$ as $(x, t) \to (0, s_0)$ in $E \times [0, \infty)$. -/
theorem tendsto_perturbationIntegrand_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p s₀ : ℝ} (hp : 1 < p) (hs₀ : 0 ≤ s₀)
    (hadm : IsAdmissiblePerturbation p φ ψ) :
    Tendsto (fun q : E × ℝ ↦ perturbationIntegrand p φ ψ q.2 q.1)
      (nhdsWithin (0, s₀) (Set.univ ×ˢ Set.Ici (0 : ℝ))) (nhds 0) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_rpow_le_of_isAdmissiblePerturbation hφ hψ hp hadm
  set G : E × ℝ → E := fun q ↦ gradient (fun z ↦ (lpAsplundPath p φ ψ q.2 z).toReal) q.1
  have hG_tendsto :
      Tendsto G (nhdsWithin (0, s₀) (Set.univ ×ˢ Set.Ici (0 : ℝ))) (nhds 0) := by
    have hcont : ContinuousWithinAt G (Set.univ ×ˢ Set.Ici (0 : ℝ)) (0, s₀) :=
      (continuousOn_gradient_lpAsplundPath hφ hψ hp) (0, s₀) ⟨mem_univ 0, hs₀⟩
    have hG0 : G (0, s₀) = 0 :=
      gradient_toReal_zero_of_inClassL0Prime (inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp hs₀)
    rwa [ContinuousWithinAt, hG0] at hcont
  have hψ_cont : Continuous (legendreConj ψ) :=
    (inClassL0Prime_fenchelConjugate hψ).contDiff_one.continuous
  have hφ_cont : Continuous (legendreConj φ) :=
    (inClassL0Prime_fenchelConjugate hφ).contDiff_one.continuous
  have hH_cont : Continuous (fun r : ℝ × E ↦ c⁻¹ * lpRadialPath p φ ψ r.1 r.2) := by
    refine continuous_const.mul (Continuous.rpow (Continuous.add
      ((hφ_cont.comp continuous_snd).rpow_const fun _ ↦ Or.inr hp0.le)
      (continuous_fst.mul ((hψ_cont.comp continuous_snd).rpow_const fun _ ↦ Or.inr hp0.le)))
      continuous_const fun _ ↦ Or.inr (one_div_pos.mpr hp0))
  have hH0 : c⁻¹ * lpRadialPath p φ ψ s₀ 0 = 0 := by
    rw [lpRadialPath_zero hφ hψ hp s₀, mul_zero]
  have hlim_hi :
      Tendsto (fun q : E × ℝ ↦ c⁻¹ * lpRadialPath p φ ψ q.2 (G q))
        (nhdsWithin (0, s₀) (Set.univ ×ˢ Set.Ici (0 : ℝ))) (nhds 0) := by
    have hpair : Tendsto (fun q : E × ℝ ↦ (q.2, G q))
        (nhdsWithin (0, s₀) (Set.univ ×ˢ Set.Ici (0 : ℝ))) (nhds (s₀, 0)) :=
      continuousWithinAt_snd.prodMk_nhds hG_tendsto
    convert (hH_cont.continuousAt (x := (s₀, 0))).tendsto.comp hpair using 2
    · rfl
    · exact hH0.symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with q (hq : q ∈ Set.univ ×ˢ Set.Ici (0 : ℝ))
    exact perturbationIntegrand_nonneg hφ hψ hp hq.2 q.1
  · filter_upwards [self_mem_nhdsWithin] with q (hq : q ∈ Set.univ ×ˢ Set.Ici (0 : ℝ))
    exact perturbationIntegrand_le_inv_mul_lpRadialPath hφ hψ hp hq.2 hc_pos hc q.1

/-- Joint continuity of $(x, s) \mapsto F(s, x)$ on all of $E \times [0, \infty)$. -/
theorem continuousOn_perturbationIntegrand {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p : ℝ} (hp : 1 < p)
    (hadm : IsAdmissiblePerturbation p φ ψ) :
    ContinuousOn (fun q : E × ℝ ↦ perturbationIntegrand p φ ψ q.2 q.1)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  rintro ⟨x₀, s₀⟩ ⟨_, hs₀ : 0 ≤ s₀⟩
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    rw [ContinuousWithinAt, perturbationIntegrand_apply_zero hφ hψ hp hs₀]
    exact tendsto_perturbationIntegrand_zero hφ hψ hp hs₀ hadm
  · have hnhds : (({0}ᶜ : Set E) ×ˢ Set.Ici (0 : ℝ)) ∈
        nhdsWithin (x₀, s₀) (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
      rw [mem_nhdsWithin]
      refine ⟨({0}ᶜ : Set E) ×ˢ Set.univ, isOpen_compl_singleton.prod isOpen_univ,
        ⟨hx₀, mem_univ s₀⟩, ?_⟩
      rintro ⟨x, s⟩ ⟨⟨hx, _⟩, ⟨_, hs⟩⟩
      exact ⟨hx, hs⟩
    have hcont := (continuousOn_perturbationIntegrand_offZero hφ hψ hp) (x₀, s₀) ⟨hx₀, hs₀⟩
    exact hcont.mono_of_mem_nhdsWithin hnhds

/-- Joint continuity of $(x, t) \mapsto \partial_t e^{-\varphi_t(x)} =
\frac{1}{p} e^{-\varphi_t(x)} F(t, x)$ on $E \times [0, 1]$. -/
theorem continuousOn_dt_exp_neg_lpAsplundPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p : ℝ} (hp : 1 < p)
    (hadm : IsAdmissiblePerturbation p φ ψ) :
    ContinuousOn
      (fun q : E × ℝ ↦ Real.exp (-(lpAsplundPath p φ ψ q.2 q.1).toReal) *
        ((1 / p) * perturbationIntegrand p φ ψ q.2 q.1))
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hsub : (Set.univ ×ˢ Set.Icc (0 : ℝ) 1 : Set (E × ℝ)) ⊆ Set.univ ×ˢ Set.Ici (0 : ℝ) :=
    prod_mono Subset.rfl Set.Icc_subset_Ici_self
  exact ((continuousOn_exp_neg_lpAsplundPath hφ hψ hp).mono hsub).mul
    (continuousOn_const.mul ((continuousOn_perturbationIntegrand hφ hψ hp hadm).mono hsub))

end PerturbationIntegrand

/-! ### 2. Uniform Linear Lower Growth and Exponential Integrability (`\eqref{eq:convexlowbd}`) -/

section UniformLinearLowerBound

/-- **Uniform linear lower bound (`(3.15)`)**: for $\varphi, \psi \in \mathscr{L}_0'$ with $g$ an
admissible $p$-perturbation of $f$ ($p > 1$), there exist $a > 0$ and $b \in \mathbb{R}$
independent of $s \in [0, 1]$ such that $\varphi_s(x) \ge a \|x\| + b$ for all $s \in [0, 1]$ and
$x \in E$. -/
theorem exists_uniform_linear_lower_bound_lpAsplundPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p : ℝ} (hp : 1 < p)
    (hadm : IsAdmissiblePerturbation p φ ψ) :
    ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : E,
      a * ‖x‖ + b ≤ (lpAsplundPath p φ ψ s x).toReal := by
  have hp0 : 0 < p := by linarith
  have h1p0 : 0 < 1 / p := one_div_pos.mpr hp0
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_rpow_le_of_isAdmissiblePerturbation hφ hψ hp hadm
  obtain ⟨⟨a₀, ha₀_pos, b₀, hab₀⟩, _, _⟩ :=
    exists_linear_lower_bound_of_inClassL hφ.inClassL0.inClassL
  set κ : ℝ := (1 + c⁻¹) ^ (1 / p)
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨a₀, ha₀_pos, κ * b₀, fun s hs x ↦ ?_⟩
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hφs := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp hs0
  set y : E := gradient (fun z ↦ (φ z).toReal) (κ⁻¹ • x)
  have hrad_le : lpRadialPath p φ ψ s y ≤ κ * legendreConj φ y := by
    have hφ_nn := legendreConj_nonneg_of_inClassL0Prime hφ y
    have hψ_nn := legendreConj_nonneg_of_inClassL0Prime hψ y
    have hψp_le : (legendreConj ψ y) ^ p ≤ c⁻¹ * (legendreConj φ y) ^ p := by
      rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]; exact hc y
    have hsum_le : (legendreConj φ y) ^ p + s * (legendreConj ψ y) ^ p ≤
        (1 + c⁻¹) * (legendreConj φ y) ^ p := by
      have h1 : s * (legendreConj ψ y) ^ p ≤ 1 * (c⁻¹ * (legendreConj φ y) ^ p) :=
        mul_le_mul hs1 hψp_le (Real.rpow_nonneg hψ_nn p) zero_le_one
      linarith
    rw [lpRadialPath_apply]
    calc ((legendreConj φ y) ^ p + s * (legendreConj ψ y) ^ p) ^ (1 / p)
        ≤ ((1 + c⁻¹) * (legendreConj φ y) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg hφ_nn p)
            (mul_nonneg hs0 (Real.rpow_nonneg hψ_nn p))) hsum_le h1p0.le
      _ = κ * ((legendreConj φ y) ^ p) ^ (1 / p) :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hφ_nn p)
      _ = κ * legendreConj φ y := by
          rw [one_div, Real.rpow_rpow_inv hφ_nn hp0.ne']
  have hx_int : κ⁻¹ • x ∈ interior {z : E | φ z ≠ ⊤} := by
    rw [eq_univ_of_forall (s := {z : E | φ z ≠ ⊤}) hφ.ne_top, interior_univ]
    exact mem_univ _
  have hfy := Optimization.toReal_add_legendreConj_gradient_eq hφ.inClassL0.inGamma0
    (isLegendre_of_inClassL0Prime hφ) hx_int
  change (φ (κ⁻¹ • x)).toReal + legendreConj φ y = ⟪y, κ⁻¹ • x⟫_ℝ at hfy
  have hκ_fy : κ * (φ (κ⁻¹ • x)).toReal = ⟪x, y⟫_ℝ - κ * legendreConj φ y := by
    rw [real_inner_smul_right, real_inner_comm] at hfy
    have hmul := congrArg (fun r : ℝ ↦ κ * r) hfy
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hκ_pos.ne', one_mul] at hmul
    linarith
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E)
    (fun z ↦ (lpRadialPath p φ ψ s z : EReal)) y x
  rw [← lpAsplundPath_eq_fenchelConjugate_lpRadialPath hφ hψ hp hs0, innerₗ_apply_apply,
    real_inner_comm, ← EReal.coe_toReal (hφs.ne_top x) (hφs.ne_bot x), ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hsub
  have hlin_φ := hab₀ (κ⁻¹ • x)
  rw [← EReal.coe_toReal (hφ.ne_top _) (hφ.ne_bot _), EReal.coe_le_coe_iff, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hκ_pos.le)] at hlin_φ
  have hmul_lin := mul_le_mul_of_nonneg_left hlin_φ hκ_pos.le
  have hκ_a : κ * (a₀ * (κ⁻¹ * ‖x‖) + b₀) = a₀ * ‖x‖ + κ * b₀ := by
    calc κ * (a₀ * (κ⁻¹ * ‖x‖) + b₀) = a₀ * (κ * κ⁻¹) * ‖x‖ + κ * b₀ := by ring
      _ = a₀ * ‖x‖ + κ * b₀ := by rw [mul_inv_cancel₀ hκ_pos.ne', mul_one]
  rw [hκ_a] at hmul_lin
  calc a₀ * ‖x‖ + κ * b₀ ≤ κ * (φ (κ⁻¹ • x)).toReal := hmul_lin
    _ = ⟪x, y⟫_ℝ - κ * legendreConj φ y := hκ_fy
    _ ≤ ⟪x, y⟫_ℝ - lpRadialPath p φ ψ s y := sub_le_sub_left hrad_le _
    _ ≤ (lpAsplundPath p φ ψ s x).toReal := hsub

/-- Exponential integrability of $e^{-\varphi_s(x)}$ for every $s \in [0, 1]$ with respect to
any additive Haar measure $\mu$ on $E$. -/
theorem integrable_exp_neg_lpAsplundPath_of_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {φ ψ : E → EReal}
    (hφ : InClassL0Prime φ) (hψ : InClassL0Prime ψ) {p : ℝ} (hp : 1 < p)
    (hadm : IsAdmissiblePerturbation p φ ψ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : E ↦ Real.exp (-(lpAsplundPath p φ ψ s x).toReal)) μ := by
  obtain ⟨a, ha_pos, b, hab⟩ :=
    exists_uniform_linear_lower_bound_lpAsplundPath hφ hψ hp hadm
  have hφs := inClassL0Prime_lpAsplundPath_of_nonneg hφ hψ hp hs.1
  refine ((TauCeti.integrable_exp_neg_mul_norm μ ha_pos).const_mul (Real.exp (-b))).mono'
    (Real.continuous_exp.comp hφs.contDiff_one.continuous.neg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hab s hs x])

/-- Exponential integrability of $e^{-\varphi(x)}$ for any $\varphi \in \mathscr{L}_0'$ with
respect to any additive Haar measure $\mu$ on $E$. -/
theorem integrable_exp_neg_of_inClassL0Prime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {φ : E → EReal} (hφ : InClassL0Prime φ) :
    Integrable (fun x : E ↦ Real.exp (-(φ x).toReal)) μ := by
  obtain ⟨⟨a, ha_pos, b, hab⟩, _, _⟩ :=
    exists_linear_lower_bound_of_inClassL hφ.inClassL0.inClassL
  refine ((TauCeti.integrable_exp_neg_mul_norm μ ha_pos).const_mul (Real.exp (-b))).mono'
    (Real.continuous_exp.comp hφ.contDiff_one.continuous.neg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have h1 := hab x
  rw [← EReal.coe_toReal (hφ.ne_top x) (hφ.ne_bot x), EReal.coe_le_coe_iff] at h1
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end UniformLinearLowerBound

end Papers.arxiv_2607_07094
