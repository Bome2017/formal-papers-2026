module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Jiménez-Fernández, Jesús
   Rodríguez-López, Aurora Sánchez-Martín-Orozco, Enrique A. Sánchez-Pérez, "A revised and
   extended version of McShane-Whitney extensions for fuzzy Lipschitz maps", arXiv:2605.00047
   (v1), https://arxiv.org/abs/2605.00047, DOI: https://doi.org/10.1016/j.fss.2025.109731.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00047.EuclideanFuzzyMetric
public import PaperLib.Analysis.LipschitzSelection.Extension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic

/-!
# McShane–Whitney Extensions for Fuzzy Lipschitz Maps

This module formalizes the main extension theorems and explicit McShane–Whitney formulas from
`arXiv:2605.00047v1` (*A revised and extended version of McShane-Whitney extensions for fuzzy
Lipschitz maps*, *Fuzzy Sets and Systems* 529 (2026) 109731):

1. **Step kernel and chain pseudometric**: `stepRadius`
   $\rho_t(x, y) = \phi^*\!\left(\frac{K(t)}{g(t)}(1 - M(x, y, t))\right)$ and the
   path-infimum pseudometric `chainPseudoDist` $d_t(x, y)$.
2. **Explicit McShane and Whitney extensions**: `mcShaneExt` ($f^M$), `whitneyExt` ($f^W$),
   and convex combinations `mcShaneWhitneyCombo` ($f_{\alpha(t)}$).
3. **Corollary 2**: `exists_fuzzyLipschitz_extension_of_metric_step`,
   `mcShaneExt_isFuzzyLipschitzWith`, `whitneyExt_isFuzzyLipschitzWith`, and
   `mcShaneWhitneyCombo_isFuzzyLipschitzWith`.
4. **Repaired Theorem 1**: `exists_fuzzyLipschitz_extension_of_chain_bound` and
   `exists_fuzzyLipschitz_extension_of_subadditive_step`, together with the explicit counterexample
   `counterexample_theorem_1` showing that without subadditivity / chain-domination on `S`, an
   extension need not exist.

## Main declarations

- `Papers.arxiv_2605_00047.stepRadius`
- `Papers.arxiv_2605_00047.mcShaneExt`
- `Papers.arxiv_2605_00047.whitneyExt`
- `Papers.arxiv_2605_00047.mcShaneWhitneyCombo`
- `Papers.arxiv_2605_00047.IsPseudoMetricStepAt`
- `Papers.arxiv_2605_00047.IsMetricStepAt`
- `Papers.arxiv_2605_00047.mcShaneExt_isFuzzyLipschitzWith`
- `Papers.arxiv_2605_00047.whitneyExt_isFuzzyLipschitzWith`
- `Papers.arxiv_2605_00047.mcShaneWhitneyCombo_isFuzzyLipschitzWith`
- `Papers.arxiv_2605_00047.exists_fuzzyLipschitz_extension_of_metric_step`
- `Papers.arxiv_2605_00047.chainPseudoDist`
- `Papers.arxiv_2605_00047.exists_fuzzyLipschitz_extension_of_chain_bound`
- `Papers.arxiv_2605_00047.exists_fuzzyLipschitz_extension_of_subadditive_step`
- `Papers.arxiv_2605_00047.counterexample_theorem_1`

## Source correspondence

- `arXiv:2605.00047`
  `A_revised_and_extended_version_of_McShane-Whitney_extensions_for_fuzzy_Lipschitz_maps.tex`
  (`arXiv:2605.00047v1`):
  - Theorem (`\label{mainth}`, lines 175–227): `chainPseudoDist`,
    `exists_fuzzyLipschitz_extension_of_chain_bound`,
    `exists_fuzzyLipschitz_extension_of_subadditive_step`, `counterexample_theorem_1`.
  - Corollary (`\label{corex}`, lines 232–245): `stepRadius`, `IsMetricStepAt`, `mcShaneExt`,
    `whitneyExt`, `mcShaneExt_isFuzzyLipschitzWith`, `whitneyExt_isFuzzyLipschitzWith`,
    `exists_fuzzyLipschitz_extension_of_metric_step`.
  - Examples (lines 301–307, 330–340): `mcShaneWhitneyCombo`,
    `mcShaneWhitneyCombo_isFuzzyLipschitzWith`.

## Formalization Notes

- Theorem (`\label{mainth}`, lines 175–183): the proof (lines 210–211) infers
  $|f(x, t) - f(y, t)| \le d_t(x, y)$ for $x, y \in S$ from the Lipschitz bound on $S$, whereas
  the infimum defining $d_t(x, y)$ (line 202) ranges over chains with intermediate vertices in
  $X$. `counterexample_theorem_1` exhibits a fuzzy metric space $(X, M, \ast_{\mathrm{L}})$, a
  left-continuous Euclidean fuzzy metric space $(\mathbb{R}, N_{\phi, g}, \ast_{\mathrm{L}})$,
  $S \subseteq X$, and a fuzzy Lipschitz map satisfying
  $\frac{K(t)}{g(t)}(1 - M(x, y, t)) < \phi(+\infty)$ everywhere on $X$ that admits no fuzzy
  Lipschitz extension to $X \times (0, +\infty)$. Assuming subadditivity of $\rho_t$ on $X$ (as in
  Corollary `\label{corex}`) or chain-domination on $S$ repairs Theorem `\label{mainth}`.
-/

@[expose] public section

namespace Papers.arxiv_2605_00047

open scoped ENNReal NNReal
open PaperLib FuzzyMetric

/-! ### Step Kernel and Explicit McShane–Whitney Formulas -/

section StepKernel

variable {X : Type*}

/-- The step-distance kernel
`ρ_t(x, y) = (φ*((K(t) / g(t)) * (1 - M(x, y, t)))).toReal` on `X`. -/
noncomputable def stepRadius (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (x y : X) (t : ℝ) : ℝ :=
  (rightAdjoint φ (ENNReal.ofReal (K t / g t * (1 - (M x y t : ℝ))))).toReal

/-- Definitional unfolding of `stepRadius`. -/
lemma stepRadius_def (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (x y : X) (t : ℝ) :
    stepRadius M φ g K x y t =
      (rightAdjoint φ (ENNReal.ofReal (K t / g t * (1 - (M x y t : ℝ))))).toReal := rfl

/-- Nonnegativity of `stepRadius`. -/
lemma stepRadius_nonneg (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (x y : X) (t : ℝ) :
    0 ≤ stepRadius M φ g K x y t :=
  ENNReal.toReal_nonneg

/-- Symmetry of `stepRadius` in `x` and `y`. -/
lemma stepRadius_symm (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (x y : X) (t : ℝ) :
    stepRadius M φ g K x y t = stepRadius M φ g K y x t := by
  simp [stepRadius_def, M.symm x y t]

/-- Vanishing of `stepRadius` on the diagonal `x = y` for `t > 0` in a left-continuous Euclidean
fuzzy metric space. -/
lemma IsLeftContEuclideanFuzzyMetricSpace.stepRadius_self
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    (M : FuzzyMetricSpace X) (K : ℝ → ℝ) (x : X) {t : ℝ} (ht : 0 < t) :
    stepRadius M φ g K x x t = 0 := by
  rw [stepRadius_def, M.self_of_pos x ht]
  have h1 : (1 : ℝ) - ((1 : unitInterval) : ℝ) = 0 := sub_self 1
  rw [h1, mul_zero, ENNReal.ofReal_zero, rightAdjoint_def]
  have hzero : {z : ℝ≥0∞ | φ z ≤ 0} = {0} := by
    ext z
    simp only [Set.mem_ofPred_eq, nonpos_iff_eq_zero, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hN.phi_zero⟩
    by_cases htop : z = ⊤
    · subst htop
      exact absurd hz hN.phi_top_pos.ne'
    · lift z to ℝ≥0 using htop
      exact ENNReal.coe_eq_zero.mpr ((hN.phi_eq_zero_iff z).mp hz)
  rw [hzero, sSup_singleton, ENNReal.toReal_zero]

/-- On `S`, a fuzzy Lipschitz map satisfies `|f(x, t) - f(y, t)| ≤ stepRadius M φ g K x y t`
whenever the step right-adjoint is finite. -/
lemma IsLeftContEuclideanFuzzyMetricSpace.abs_sub_le_stepRadius
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {S : Set X} {f : S → ℝ → ℝ}
    {t : ℝ} (ht : 0 < t) (hf : IsFuzzyLipschitzAt M N S f t (K t))
    {x y : S}
    (hfin : rightAdjoint φ (ENNReal.ofReal (K t / g t * (1 - (M x.1 y.1 t : ℝ)))) ≠ ⊤) :
    |f x t - f y t| ≤ stepRadius M φ g K x.1 y.1 t := by
  have hed := hN.edist_le_rightAdjoint ht hf x y
  rw [stepRadius_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hed

/-- McShane extension formula
`f^M(x, t) = sup_{s ∈ S} {f(s, t) - stepRadius M φ g K x s t}`. -/
noncomputable def mcShaneExt (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (S : Set X) (f : S → ℝ → ℝ) (x : X) (t : ℝ) : ℝ :=
  ⨆ s : S, (f s t - stepRadius M φ g K x s.1 t)

/-- Definitional unfolding of `mcShaneExt`. -/
lemma mcShaneExt_def (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (S : Set X) (f : S → ℝ → ℝ) (x : X) (t : ℝ) :
    mcShaneExt M φ g K S f x t = ⨆ s : S, (f s t - stepRadius M φ g K x s.1 t) := rfl

/-- Whitney extension formula
`f^W(x, t) = inf_{s ∈ S} {f(s, t) + stepRadius M φ g K x s t}`. -/
noncomputable def whitneyExt (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (S : Set X) (f : S → ℝ → ℝ) (x : X) (t : ℝ) : ℝ :=
  ⨅ s : S, (f s t + stepRadius M φ g K x s.1 t)

/-- Definitional unfolding of `whitneyExt`. -/
lemma whitneyExt_def (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (S : Set X) (f : S → ℝ → ℝ) (x : X) (t : ℝ) :
    whitneyExt M φ g K S f x t = ⨅ s : S, (f s t + stepRadius M φ g K x s.1 t) := rfl

/-- Convex-combination extension family
`f_{α(t)}(x, t) = α(t) * f^M(x, t) + (1 - α(t)) * f^W(x, t)`. -/
noncomputable def mcShaneWhitneyCombo (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (S : Set X) (f : S → ℝ → ℝ) (α : ℝ → ℝ) (x : X) (t : ℝ) : ℝ :=
  α t * mcShaneExt M φ g K S f x t + (1 - α t) * whitneyExt M φ g K S f x t

/-- Definitional unfolding of `mcShaneWhitneyCombo`. -/
lemma mcShaneWhitneyCombo_def (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (S : Set X) (f : S → ℝ → ℝ) (α : ℝ → ℝ) (x : X) (t : ℝ) :
    mcShaneWhitneyCombo M φ g K S f α x t =
      α t * mcShaneExt M φ g K S f x t + (1 - α t) * whitneyExt M φ g K S f x t := rfl

/-- Predicate asserting that `stepRadius M φ g K · · t` is a finite pseudometric on `X` at
time `t`. -/
def IsPseudoMetricStepAt (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ x y : X, rightAdjoint φ (ENNReal.ofReal (K t / g t * (1 - (M x y t : ℝ)))) ≠ ⊤) ∧
    (∀ x y z : X, stepRadius M φ g K x z t ≤
      stepRadius M φ g K x y t + stepRadius M φ g K y z t)

/-- Predicate asserting that `stepRadius M φ g K · · t` is a genuine metric on `X` at time `t`
(Corollary 2). -/
def IsMetricStepAt (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (t : ℝ) : Prop :=
  IsPseudoMetricStepAt M φ g K t ∧
    (∀ x y : X, stepRadius M φ g K x y t = 0 ↔ x = y)

/-- Every metric step condition `IsMetricStepAt` implies `IsPseudoMetricStepAt`. -/
lemma IsMetricStepAt.isPseudoMetricStepAt {M : FuzzyMetricSpace X} {φ : ℝ≥0∞ → ℝ≥0∞}
    {g : ℝ → ℝ} {K : ℝ → ℝ} {t : ℝ} (h : IsMetricStepAt M φ g K t) :
    IsPseudoMetricStepAt M φ g K t := h.1

end StepKernel

/-! ### McShane–Whitney Extension Theorems (Corollary 2) -/

section McShaneWhitneyProofs

variable {X : Type*}

private lemma mcShane_bddAbove
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {S : Set X} (hS : S.Nonempty)
    {f : S → ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : IsFuzzyLipschitzAt M N S f t (K t))
    (hρ : IsPseudoMetricStepAt M φ g K t) (x : X) :
    BddAbove (Set.range fun s : S ↦ f s t - stepRadius M φ g K x s.1 t) := by
  rcases hS with ⟨s₀, hs₀⟩
  let s₀' : S := ⟨s₀, hs₀⟩
  refine ⟨f s₀' t + stepRadius M φ g K x s₀'.1 t, ?_⟩
  rintro _ ⟨s, rfl⟩
  have hlip : f s t - f s₀' t ≤ stepRadius M φ g K s.1 s₀'.1 t :=
    (le_abs_self _).trans (hN.abs_sub_le_stepRadius ht hf (hρ.1 s.1 s₀'.1))
  have htri : stepRadius M φ g K s.1 s₀'.1 t ≤
      stepRadius M φ g K x s.1 t + stepRadius M φ g K x s₀'.1 t := by
    rw [stepRadius_symm M φ g K s.1 s₀'.1 t, stepRadius_symm M φ g K x s₀'.1 t, add_comm]
    exact hρ.2 s₀'.1 x s.1
  linarith

private lemma whitney_bddBelow
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {S : Set X} (hS : S.Nonempty)
    {f : S → ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : IsFuzzyLipschitzAt M N S f t (K t))
    (hρ : IsPseudoMetricStepAt M φ g K t) (x : X) :
    BddBelow (Set.range fun s : S ↦ f s t + stepRadius M φ g K x s.1 t) := by
  rcases hS with ⟨s₀, hs₀⟩
  let s₀' : S := ⟨s₀, hs₀⟩
  refine ⟨f s₀' t - stepRadius M φ g K x s₀'.1 t, ?_⟩
  rintro _ ⟨s, rfl⟩
  have hlip : f s₀' t - f s t ≤ stepRadius M φ g K s₀'.1 s.1 t :=
    (le_abs_self _).trans (hN.abs_sub_le_stepRadius ht hf (hρ.1 s₀'.1 s.1))
  have htri : stepRadius M φ g K s₀'.1 s.1 t ≤
      stepRadius M φ g K x s₀'.1 t + stepRadius M φ g K x s.1 t := by
    rw [stepRadius_symm M φ g K x s₀'.1 t]
    exact hρ.2 s₀'.1 x s.1
  linarith

/-- On `S`, `mcShaneExt` agrees with `f`. -/
theorem mcShaneExt_apply_of_mem
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {S : Set X}
    {f : S → ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : IsFuzzyLipschitzAt M N S f t (K t))
    (hρ : IsPseudoMetricStepAt M φ g K t) (x : S) :
    mcShaneExt M φ g K S f x.1 t = f x t := by
  have hS : S.Nonempty := ⟨x.1, x.2⟩
  have hne : Nonempty S := ⟨x⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun s ↦ ?_
    have hlip : f s t - f x t ≤ stepRadius M φ g K x.1 s.1 t := by
      rw [stepRadius_symm]
      exact (le_abs_self _).trans (hN.abs_sub_le_stepRadius ht hf (hρ.1 s.1 x.1))
    linarith
  · have hle : f x t - stepRadius M φ g K x.1 x.1 t ≤ mcShaneExt M φ g K S f x.1 t :=
      le_ciSup (mcShane_bddAbove hN hS ht hf hρ x.1) x
    rwa [hN.stepRadius_self M K x.1 ht, sub_zero] at hle

/-- On `S`, `whitneyExt` agrees with `f`. -/
theorem whitneyExt_apply_of_mem
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {S : Set X}
    {f : S → ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : IsFuzzyLipschitzAt M N S f t (K t))
    (hρ : IsPseudoMetricStepAt M φ g K t) (x : S) :
    whitneyExt M φ g K S f x.1 t = f x t := by
  have hS : S.Nonempty := ⟨x.1, x.2⟩
  have hne : Nonempty S := ⟨x⟩
  refine le_antisymm ?_ ?_
  · have hle : whitneyExt M φ g K S f x.1 t ≤ f x t + stepRadius M φ g K x.1 x.1 t :=
      ciInf_le (whitney_bddBelow hN hS ht hf hρ x.1) x
    rwa [hN.stepRadius_self M K x.1 ht, add_zero] at hle
  · refine le_ciInf fun s ↦ ?_
    have hlip : f x t - f s t ≤ stepRadius M φ g K x.1 s.1 t :=
      (le_abs_self _).trans (hN.abs_sub_le_stepRadius ht hf (hρ.1 x.1 s.1))
    linarith

/-- On `S`, every convex combination `mcShaneWhitneyCombo` agrees with `f`. -/
theorem mcShaneWhitneyCombo_apply_of_mem
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {S : Set X}
    {f : S → ℝ → ℝ} (α : ℝ → ℝ) {t : ℝ} (ht : 0 < t)
    (hf : IsFuzzyLipschitzAt M N S f t (K t))
    (hρ : IsPseudoMetricStepAt M φ g K t) (x : S) :
    mcShaneWhitneyCombo M φ g K S f α x.1 t = f x t := by
  rw [mcShaneWhitneyCombo, mcShaneExt_apply_of_mem hN ht hf hρ x,
    whitneyExt_apply_of_mem hN ht hf hρ x]
  ring

private lemma mcShaneExt_abs_sub_le
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {S : Set X} (hS : S.Nonempty)
    {f : S → ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : IsFuzzyLipschitzAt M N S f t (K t))
    (hρ : IsPseudoMetricStepAt M φ g K t) (x y : X) :
    |mcShaneExt M φ g K S f x t - mcShaneExt M φ g K S f y t| ≤ stepRadius M φ g K x y t := by
  rcases hS with ⟨s₀, hs₀⟩
  have hne : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
  have hsub : ∀ a b : X, mcShaneExt M φ g K S f a t - mcShaneExt M φ g K S f b t ≤
      stepRadius M φ g K a b t := by
    intro a b
    rw [sub_le_iff_le_add]
    refine ciSup_le fun s ↦ ?_
    have htri := hρ.2 b a s.1
    rw [stepRadius_symm M φ g K b a t] at htri
    have hle : f s t - stepRadius M φ g K b s.1 t ≤ mcShaneExt M φ g K S f b t :=
      le_ciSup (mcShane_bddAbove hN ⟨s₀, hs₀⟩ ht hf hρ b) s
    linarith
  rw [abs_sub_le_iff]
  refine ⟨hsub x y, ?_⟩
  rw [stepRadius_symm]
  exact hsub y x

private lemma whitneyExt_abs_sub_le
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {S : Set X} (hS : S.Nonempty)
    {f : S → ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : IsFuzzyLipschitzAt M N S f t (K t))
    (hρ : IsPseudoMetricStepAt M φ g K t) (x y : X) :
    |whitneyExt M φ g K S f x t - whitneyExt M φ g K S f y t| ≤ stepRadius M φ g K x y t := by
  rcases hS with ⟨s₀, hs₀⟩
  have hne : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
  have hsub : ∀ a b : X, whitneyExt M φ g K S f a t - whitneyExt M φ g K S f b t ≤
      stepRadius M φ g K a b t := by
    intro a b
    rw [sub_le_comm]
    refine le_ciInf fun s ↦ ?_
    have htri := hρ.2 a b s.1
    have hle : whitneyExt M φ g K S f a t ≤ f s t + stepRadius M φ g K a s.1 t :=
      ciInf_le (whitney_bddBelow hN ⟨s₀, hs₀⟩ ht hf hρ a) s
    linarith
  rw [abs_sub_le_iff]
  refine ⟨hsub x y, ?_⟩
  rw [stepRadius_symm]
  exact hsub y x

private lemma fuzzyLipschitz_of_abs_sub_le_stepRadius
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hK : 0 ≤ K t)
    {u v : ℝ} {x y : X}
    (hfin : rightAdjoint φ (ENNReal.ofReal (K t / g t * (1 - (M x y t : ℝ)))) ≠ ⊤)
    (habs : |u - v| ≤ stepRadius M φ g K x y t) :
    1 - (N u v t : ℝ) ≤ K t * (1 - (M x y t : ℝ)) := by
  have hbound := hN.one_sub_le_of_abs_le_rightAdjoint ht ENNReal.ofReal_ne_top hfin habs
  have hnonneg : 0 ≤ K t / g t * (1 - (M x y t : ℝ)) :=
    mul_nonneg (div_nonneg hK (hN.g_pos ht).le) (sub_nonneg.mpr (unitInterval.le_one _))
  rw [ENNReal.toReal_ofReal hnonneg, div_mul_eq_mul_div, div_mul_cancel₀ _ (hN.g_pos ht).ne']
    at hbound
  exact hbound

/-- The McShane extension `mcShaneExt` is fuzzy Lipschitz on `X × (0, ∞)` with the same dilation
`K(t)` whenever `S` is nonempty and `stepRadius` is a pseudometric at each `t > 0`. -/
theorem mcShaneExt_isFuzzyLipschitzWith
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {S : Set X} (hS : S.Nonempty)
    {f : S → ℝ → ℝ} (hf : IsFuzzyLipschitzWith M N S f K)
    (hρ : ∀ t : ℝ, 0 < t → IsPseudoMetricStepAt M φ g K t) :
    IsFuzzyLipschitzWith M N Set.univ (fun x : Set.univ ↦ mcShaneExt M φ g K S f x.1) K := by
  intro t ht
  refine ⟨(hf t ht).1, fun x y ↦ ?_⟩
  exact fuzzyLipschitz_of_abs_sub_le_stepRadius hN ht (hf t ht).1.le ((hρ t ht).1 x.1 y.1)
    (mcShaneExt_abs_sub_le hN hS ht (hf t ht).2 (hρ t ht) x.1 y.1)

/-- The Whitney extension `whitneyExt` is fuzzy Lipschitz on `X × (0, ∞)` with the same dilation
`K(t)` whenever `S` is nonempty and `stepRadius` is a pseudometric at each `t > 0`. -/
theorem whitneyExt_isFuzzyLipschitzWith
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {S : Set X} (hS : S.Nonempty)
    {f : S → ℝ → ℝ} (hf : IsFuzzyLipschitzWith M N S f K)
    (hρ : ∀ t : ℝ, 0 < t → IsPseudoMetricStepAt M φ g K t) :
    IsFuzzyLipschitzWith M N Set.univ (fun x : Set.univ ↦ whitneyExt M φ g K S f x.1) K := by
  intro t ht
  refine ⟨(hf t ht).1, fun x y ↦ ?_⟩
  exact fuzzyLipschitz_of_abs_sub_le_stepRadius hN ht (hf t ht).1.le ((hρ t ht).1 x.1 y.1)
    (whitneyExt_abs_sub_le hN hS ht (hf t ht).2 (hρ t ht) x.1 y.1)

/-- Every convex combination `mcShaneWhitneyCombo` with `α(t) ∈ [0, 1]` is fuzzy Lipschitz on
`X × (0, ∞)` with the same dilation `K(t)`. -/
theorem mcShaneWhitneyCombo_isFuzzyLipschitzWith
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {S : Set X} (hS : S.Nonempty)
    {f : S → ℝ → ℝ} {α : ℝ → ℝ} (hα : ∀ t : ℝ, 0 < t → α t ∈ Set.Icc (0 : ℝ) 1)
    (hf : IsFuzzyLipschitzWith M N S f K)
    (hρ : ∀ t : ℝ, 0 < t → IsPseudoMetricStepAt M φ g K t) :
    IsFuzzyLipschitzWith M N Set.univ
      (fun x : Set.univ ↦ mcShaneWhitneyCombo M φ g K S f α x.1) K := by
  intro t ht
  refine ⟨(hf t ht).1, fun x y ↦ ?_⟩
  have hα0 : 0 ≤ α t := (hα t ht).1
  have hα1 : 0 ≤ 1 - α t := sub_nonneg.mpr (hα t ht).2
  have hM := mcShaneExt_abs_sub_le hN hS ht (hf t ht).2 (hρ t ht) x.1 y.1
  have hW := whitneyExt_abs_sub_le hN hS ht (hf t ht).2 (hρ t ht) x.1 y.1
  have hdiff : mcShaneWhitneyCombo M φ g K S f α x.1 t -
      mcShaneWhitneyCombo M φ g K S f α y.1 t =
      α t * (mcShaneExt M φ g K S f x.1 t - mcShaneExt M φ g K S f y.1 t) +
        (1 - α t) * (whitneyExt M φ g K S f x.1 t - whitneyExt M φ g K S f y.1 t) := by
    dsimp only [mcShaneWhitneyCombo]; ring
  have habs : |mcShaneWhitneyCombo M φ g K S f α x.1 t -
      mcShaneWhitneyCombo M φ g K S f α y.1 t| ≤ stepRadius M φ g K x.1 y.1 t := by
    rw [hdiff]
    calc
      |α t * (mcShaneExt M φ g K S f x.1 t - mcShaneExt M φ g K S f y.1 t) +
          (1 - α t) * (whitneyExt M φ g K S f x.1 t - whitneyExt M φ g K S f y.1 t)|
        ≤ |α t * (mcShaneExt M φ g K S f x.1 t - mcShaneExt M φ g K S f y.1 t)| +
            |(1 - α t) * (whitneyExt M φ g K S f x.1 t - whitneyExt M φ g K S f y.1 t)| :=
          abs_add_le _ _
      _ = α t * |mcShaneExt M φ g K S f x.1 t - mcShaneExt M φ g K S f y.1 t| +
            (1 - α t) * |whitneyExt M φ g K S f x.1 t - whitneyExt M φ g K S f y.1 t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hα1]
      _ ≤ α t * stepRadius M φ g K x.1 y.1 t +
            (1 - α t) * stepRadius M φ g K x.1 y.1 t := by gcongr
      _ = stepRadius M φ g K x.1 y.1 t := by ring
  exact fuzzyLipschitz_of_abs_sub_le_stepRadius hN ht (hf t ht).1.le ((hρ t ht).1 x.1 y.1) habs

/-- Extension theorem under `IsPseudoMetricStepAt` (generalizing Corollary 2 to pseudometric
step kernels). -/
theorem exists_fuzzyLipschitz_extension_of_pseudometric_step
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {S : Set X}
    {f : S → ℝ → ℝ} (hf : IsFuzzyLipschitzWith M N S f K)
    (hρ : ∀ t : ℝ, 0 < t → IsPseudoMetricStepAt M φ g K t) :
    ∃ fExt : X → ℝ → ℝ,
      (∀ x : S, ∀ t : ℝ, 0 < t → fExt x.1 t = f x t) ∧
      IsFuzzyLipschitzWith M N Set.univ (fun x : Set.univ ↦ fExt x.1) K := by
  rcases Set.eq_empty_or_nonempty S with rfl | hS
  · refine ⟨fun _ _ ↦ 0, fun x ↦ x.2.elim, fun t ht ↦ ⟨(hf t ht).1, fun x y ↦ ?_⟩⟩
    have hself : 1 - (N 0 0 t : ℝ) = 0 := by simp [N.self_of_pos 0 ht]
    rw [hself]
    exact mul_nonneg (hf t ht).1.le (sub_nonneg.mpr (unitInterval.le_one _))
  · exact ⟨mcShaneExt M φ g K S f,
      fun x t ht ↦ mcShaneExt_apply_of_mem hN ht (hf t ht).2 (hρ t ht) x,
      mcShaneExt_isFuzzyLipschitzWith hN hS hf hρ⟩

/-- **Corollary 2**: If `(X, M, *)` is a fuzzy metric space,
`(ℝ, N_{φ, g}, ⊛)` is a left-continuous Euclidean fuzzy metric space, `f` is fuzzy Lipschitz on
`S × (0, ∞)` with dilation `K(t)`, and `ρ_t(x, y) := φ*((K(t) / g(t))(1 - M(x, y, t)))` is a
metric on `X` for each `t > 0`, then `f` extends to a fuzzy Lipschitz map on `X × (0, ∞)` (with
the same dilation `K(t)`), explicitly realized by both `mcShaneExt` and `whitneyExt` when `S` is
nonempty. -/
theorem exists_fuzzyLipschitz_extension_of_metric_step
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {S : Set X}
    {f : S → ℝ → ℝ} (hf : IsFuzzyLipschitzWith M N S f K)
    (hρ : ∀ t : ℝ, 0 < t → IsMetricStepAt M φ g K t) :
    ∃ fExt : X → ℝ → ℝ,
      (∀ x : S, ∀ t : ℝ, 0 < t → fExt x.1 t = f x t) ∧
      IsFuzzyLipschitzWith M N Set.univ (fun x : Set.univ ↦ fExt x.1) K :=
  exists_fuzzyLipschitz_extension_of_pseudometric_step hN hf
    (fun t ht ↦ (hρ t ht).isPseudoMetricStepAt)

end McShaneWhitneyProofs

/-! ### Path-Infimum Chain Pseudometric and Repaired Theorem 1 -/

section ChainPseudometric

variable {X : Type*}

/-- Total step weight along a chain from `x` to `y` through intermediate vertices `l : List X`. -/
def chainWeight (w : X → X → ℝ) : X → List X → X → ℝ
  | x, [], y => w x y
  | x, z :: zs, y => w x z + chainWeight w z zs y

lemma chainWeight_nonneg {w : X → X → ℝ} (hw : ∀ a b, 0 ≤ w a b) :
    ∀ (x : X) (l : List X) (y : X), 0 ≤ chainWeight w x l y
  | x, [], y => hw x y
  | x, z :: zs, y => add_nonneg (hw x z) (chainWeight_nonneg hw z zs y)

lemma chainWeight_append_cons (w : X → X → ℝ) :
    ∀ (x y z : X) (l₁ l₂ : List X),
      chainWeight w x (l₁ ++ (y :: l₂)) z = chainWeight w x l₁ y + chainWeight w y l₂ z
  | x, y, z, [], l₂ => rfl
  | x, y, z, u :: us, l₂ => by
      simp only [List.cons_append, chainWeight]
      rw [chainWeight_append_cons w u y z us l₂, add_assoc]

lemma chainWeight_reverse {w : X → X → ℝ} (hsymm : ∀ a b, w a b = w b a) :
    ∀ (x y : X) (l : List X), chainWeight w y l.reverse x = chainWeight w x l y
  | x, y, [] => hsymm y x
  | x, y, z :: zs => by
      simp only [List.reverse_cons, chainWeight]
      rw [chainWeight_append_cons w y z x zs.reverse [], chainWeight_reverse hsymm z y zs,
        chainWeight, hsymm z x, add_comm]

/-- Path-infimum pseudometric `d_t(x, y)` on `X` induced by `stepRadius M φ g K · · t`
(Theorem 1, line 202). -/
noncomputable def chainPseudoDist (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (x y : X) (t : ℝ) : ℝ := by
  classical
  exact if x = y then 0
  else sInf (Set.range fun l : List X ↦ chainWeight (fun a b ↦ stepRadius M φ g K a b t) x l y)

@[simp]
lemma chainPseudoDist_self (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (x : X) (t : ℝ) :
    chainPseudoDist M φ g K x x t = 0 := by
  classical
  simp [chainPseudoDist]

lemma chainPseudoDist_nonneg (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (x y : X) (t : ℝ) :
    0 ≤ chainPseudoDist M φ g K x y t := by
  classical
  dsimp only [chainPseudoDist]
  split_ifs
  · exact le_rfl
  · refine Real.sInf_nonneg ?_
    rintro _ ⟨l, rfl⟩
    exact chainWeight_nonneg (fun a b ↦ stepRadius_nonneg M φ g K a b t) x l y

lemma chainPseudoDist_le_stepRadius (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (x y : X) (t : ℝ) :
    chainPseudoDist M φ g K x y t ≤ stepRadius M φ g K x y t := by
  classical
  dsimp only [chainPseudoDist]
  split_ifs
  · exact stepRadius_nonneg M φ g K x y t
  · refine csInf_le ⟨0, ?_⟩ ⟨[], rfl⟩
    rintro _ ⟨l, rfl⟩
    exact chainWeight_nonneg (fun a b ↦ stepRadius_nonneg M φ g K a b t) x l y

lemma chainPseudoDist_symm (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (x y : X) (t : ℝ) :
    chainPseudoDist M φ g K x y t = chainPseudoDist M φ g K y x t := by
  classical
  dsimp only [chainPseudoDist]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [hxy, hyx, ↓reduceIte]
    congr 1
    ext r
    simp only [Set.mem_range]
    refine ⟨fun ⟨l, hl⟩ ↦ ⟨l.reverse, ?_⟩, fun ⟨l, hl⟩ ↦ ⟨l.reverse, ?_⟩⟩
    · rw [chainWeight_reverse (fun a b ↦ stepRadius_symm M φ g K a b t)]; exact hl
    · rw [chainWeight_reverse (fun a b ↦ stepRadius_symm M φ g K a b t)]; exact hl

lemma chainPseudoDist_triangle (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (x y z : X) (t : ℝ) :
    chainPseudoDist M φ g K x z t ≤
      chainPseudoDist M φ g K x y t + chainPseudoDist M φ g K y z t := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hyz : y = z
  · subst hyz; simp
  by_cases hxz : x = z
  · subst hxz
    rw [chainPseudoDist_self]
    exact add_nonneg (chainPseudoDist_nonneg M φ g K x y t)
      (chainPseudoDist_nonneg M φ g K y x t)
  have h1 : chainPseudoDist M φ g K x y t =
      sInf (Set.range fun l : List X ↦ chainWeight (fun a b ↦ stepRadius M φ g K a b t) x l y) := by
    simp [chainPseudoDist, hxy]
  have h2 : chainPseudoDist M φ g K y z t =
      sInf (Set.range fun l : List X ↦ chainWeight (fun a b ↦ stepRadius M φ g K a b t) y l z) := by
    simp [chainPseudoDist, hyz]
  have h3 : chainPseudoDist M φ g K x z t =
      sInf (Set.range fun l : List X ↦ chainWeight (fun a b ↦ stepRadius M φ g K a b t) x l z) := by
    simp [chainPseudoDist, hxz]
  rw [h1, h2, h3]
  have hbdd3 : BddBelow (Set.range fun l : List X ↦
      chainWeight (fun a b ↦ stepRadius M φ g K a b t) x l z) :=
    ⟨0, fun _ ⟨l, hl⟩ ↦ hl ▸ chainWeight_nonneg (fun a b ↦ stepRadius_nonneg M φ g K a b t) x l z⟩
  rw [← sub_le_iff_le_add]
  refine le_csInf ⟨_, ⟨[], rfl⟩⟩ ?_
  rintro _ ⟨l₁, rfl⟩
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  refine le_csInf ⟨_, ⟨[], rfl⟩⟩ ?_
  rintro _ ⟨l₂, rfl⟩
  rw [sub_le_iff_le_add, add_comm]
  have hconcat := csInf_le hbdd3 ⟨l₁ ++ (y :: l₂), rfl⟩
  dsimp only at hconcat
  rw [chainWeight_append_cons] at hconcat
  exact hconcat

@[instance_reducible]
private noncomputable def chainPseudoMetricSpace (M : FuzzyMetricSpace X) (φ : ℝ≥0∞ → ℝ≥0∞)
    (g : ℝ → ℝ) (K : ℝ → ℝ) (t : ℝ) : PseudoMetricSpace X where
  dist x y := chainPseudoDist M φ g K x y t
  dist_self x := chainPseudoDist_self M φ g K x t
  dist_comm x y := chainPseudoDist_symm M φ g K x y t
  dist_triangle x y z := chainPseudoDist_triangle M φ g K x y z t
  edist_dist x y := by
    rw [ENNReal.ofReal_eq_coe_nnreal (chainPseudoDist_nonneg M φ g K x y t)]

/-- **Repaired Theorem 1 (`\label{mainth}`, chain-domination form)**: if
`(K(t) / g(t)) * (1 - M(x, y, t)) < φ(∞)` for all `x, y ∈ X, t > 0` and `|f(x, t) - f(y, t)|` is
bounded by the chain pseudometric `chainPseudoDist M φ g K x y t` for all `x, y ∈ S`, then the
classical McShane–Whitney theorem (`Metric.exists_lipschitzWith_extension_real`) yields a fuzzy
Lipschitz extension `fExt : X → ℝ → ℝ` with dilation `K(t)`. -/
theorem exists_fuzzyLipschitz_extension_of_chain_bound
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {S : Set X}
    {f : S → ℝ → ℝ} (hf : IsFuzzyLipschitzWith M N S f K)
    (hlt : ∀ t : ℝ, 0 < t → ∀ x y : X,
      ENNReal.ofReal (K t / g t * (1 - (M x y t : ℝ))) < φ ⊤)
    (hchain : ∀ t : ℝ, 0 < t → ∀ x y : S,
      |f x t - f y t| ≤ chainPseudoDist M φ g K x.1 y.1 t) :
    ∃ fExt : X → ℝ → ℝ,
      (∀ x : S, ∀ t : ℝ, 0 < t → fExt x.1 t = f x t) ∧
      IsFuzzyLipschitzWith M N Set.univ (fun x : Set.univ ↦ fExt x.1) K := by
  have hex : ∀ t : ℝ, 0 < t → ∃ g_t : X → ℝ,
      (∀ x : S, g_t x.1 = f x t) ∧
      ∀ x y : X, |g_t x - g_t y| ≤ chainPseudoDist M φ g K x y t := by
    intro t ht
    let _ : PseudoMetricSpace X := chainPseudoMetricSpace M φ g K t
    have hlip1 : LipschitzWith 1 (fun x : S ↦ f x t) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact hchain t ht x y
    obtain ⟨g_t, hg_ext, hg_lip⟩ := Metric.exists_lipschitzWith_extension_real hlip1
    refine ⟨g_t, hg_ext, fun x y ↦ ?_⟩
    have hlip := hg_lip.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    exact hlip
  classical
  refine ⟨fun x t ↦ if ht : 0 < t then (hex t ht).choose x else 0, ?_, ?_⟩
  · intro x t ht
    simp only [ht, ↓reduceDIte]
    exact (hex t ht).choose_spec.1 x
  · intro t ht
    refine ⟨(hf t ht).1, fun x y ↦ ?_⟩
    simp only [ht, ↓reduceDIte]
    have habs : |(hex t ht).choose x.1 - (hex t ht).choose y.1| ≤ stepRadius M φ g K x.1 y.1 t :=
      ((hex t ht).choose_spec.2 x.1 y.1).trans (chainPseudoDist_le_stepRadius M φ g K x.1 y.1 t)
    have hfin : rightAdjoint φ (ENNReal.ofReal (K t / g t * (1 - (M x.1 y.1 t : ℝ)))) ≠ ⊤ :=
      (rightAdjoint_lt_top_of_lt_phi_top hN.monotone_phi hN.leftCont_phi hN.phi_zero
        (hlt t ht x.1 y.1)).ne
    exact fuzzyLipschitz_of_abs_sub_le_stepRadius hN ht (hf t ht).1.le hfin habs

/-- **Repaired Theorem 1 (`\label{mainth}`, subadditive step form)**: when `stepRadius` satisfies
the triangle inequality on `X` and `(K(t) / g(t)) * (1 - M(x, y, t)) < φ(∞)` everywhere on `X`,
`f` extends to a fuzzy Lipschitz map on `X × (0, ∞)` with the same dilation `K(t)`. -/
theorem exists_fuzzyLipschitz_extension_of_subadditive_step
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {M : FuzzyMetricSpace X} {K : ℝ → ℝ} {S : Set X}
    {f : S → ℝ → ℝ} (hf : IsFuzzyLipschitzWith M N S f K)
    (hlt : ∀ t : ℝ, 0 < t → ∀ x y : X,
      ENNReal.ofReal (K t / g t * (1 - (M x y t : ℝ))) < φ ⊤)
    (htri : ∀ t : ℝ, 0 < t → ∀ x y z : X,
      stepRadius M φ g K x z t ≤ stepRadius M φ g K x y t + stepRadius M φ g K y z t) :
    ∃ fExt : X → ℝ → ℝ,
      (∀ x : S, ∀ t : ℝ, 0 < t → fExt x.1 t = f x t) ∧
      IsFuzzyLipschitzWith M N Set.univ (fun x : Set.univ ↦ fExt x.1) K := by
  refine exists_fuzzyLipschitz_extension_of_pseudometric_step hN hf fun t ht ↦ ?_
  have hfin : ∀ x y : X,
      rightAdjoint φ (ENNReal.ofReal (K t / g t * (1 - (M x y t : ℝ)))) ≠ ⊤ := fun x y ↦
    (rightAdjoint_lt_top_of_lt_phi_top hN.monotone_phi hN.leftCont_phi hN.phi_zero
      (hlt t ht x y)).ne
  exact ⟨hfin, htri t ht⟩

end ChainPseudometric

end Papers.arxiv_2605_00047
