module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn E. Hare, Franklin Mendivil, "The
   attainable almost sure large dimensions", arXiv:2604.09899, https://arxiv.org/abs/2604.09899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09899.Model

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.Lattice

/-!
# The $G$, $G'$, and $H$ Functions Determining Large $\Phi$-Dimensions

This file formalizes the analytic core of Section 3 of Hare and Mendivil (`arXiv:2604.09899v1`):
the extremal index selectors $m(\theta, \lambda)$ and $m'(\theta, \lambda)$, the log-expectation
ratios $G(\theta)$, $G'(\theta)$, and $H(\chi)$, uniform positive and finite bounds, the
fixed-point and variational characterizations of $\sup_{\theta \ge 0} G(\theta)$ and
$\inf_{\theta \ge 0} G'(\theta)$, continuity in the finite-alphabet case, and the general gap
comparison with the almost sure Hausdorff dimension parameter $D$.

## Main declarations

- `maxIndex`, `minIndex`: minimal indices $m(\theta, p), m'(\theta, p) \in
  \mathrm{Fin}\,K$ maximizing/minimizing $a(j, u)^\theta / p(j, v)$ in $\mathbb{R}_{\ge 0}^\infty$,
  with measurability and optimality (`maxIndex_spec`, `minIndex_spec`).
- `Yfunc`, `YprimeFunc`, `Zfunc`, `ZprimeFunc`,
  `Gfunc`, `GprimeFunc`, `Hfunc`, `supG`,
  `infGprime`: auxiliary log random variables and ratio functions.
- `integrable_log_weight_comp`, `integrable_log_ratio_comp`,
  `expectation_Y_Z_bounds`, `Gfunc_GprimeFunc_bounds`: integrability and
  uniform positive lower and finite upper bounds over $\theta \ge 0$.
- `Hfunc_le_supG`, `infGprime_le_Hfunc`, `supH_eq_supG`,
  `infH_eq_infGprime`, `Gfunc_supG_eq`, `Gfunc_eq_self_iff`,
  `GprimeFunc_infGprime_eq`, `GprimeFunc_eq_self_iff`: variational and
  fixed-point characterizations of $\sup_{\theta \ge 0} G(\theta)$ and
  $\inf_{\theta \ge 0} G'(\theta)$.
- `continuousOn_finiteSupG`, `continuousOn_finiteInfGprime`: continuity of
  $\sup_{\theta \ge 0} G(\theta)$ and $\inf_{\theta \ge 0} G'(\theta)$ as functions of finitely
  many scaling-ratio vectors and probability weight vectors.
- `hausdorffDimParam_le_Gfunc`, `Gfunc_hausdorffDimParam_eq_iff`,
  `hausdorffDimParam_lt_supG_of_lt_Gfunc`,
  `GprimeFunc_le_hausdorffDimParam`, `GprimeFunc_hausdorffDimParam_eq_iff`,
  `infGprime_lt_hausdorffDimParam_of_GprimeFunc_lt`: comparison of $G(D)$, $G'(D)$,
  $\sup G$, and $\inf G'$ with $D$.

## Source correspondence

Formalizes Section 3 (`\label{sec:G_functions}`, `\label{eq:m_definition}`,
`\label{eq:mprime_definition}`, `\label{eq:G_definition}`, `\label{GBded}`,
`\label{lem:H-function}`, `\label{thm:G(t)=t}`, `\label{prop:finite_GContinuous}`,
`\label{eq:prob_inequality}`, `\label{eq:general_gap}`, `\label{prop:general_gap}`) of
`RangeLargeDimFunc_arxiv.tex` (`arXiv:2604.09899v1`).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Metric Set

namespace Papers.arxiv_2604_09899

section ExtremalIndices

variable {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲)

/-- Extended-nonnegative ratio `a(j, p.1)^θ / p(j, p.2)` in `ℝ≥0∞`, well-defined even on the
`P`-null set where `weight p.2 j = 0`. -/
noncomputable def ennrealScore (θ : ℝ) (p : 𝒜 × 𝒲) (j : Fin M.K) : ℝ≥0∞ :=
  ENNReal.ofReal (M.toMoranIFSFamily.ratio p.1 j ^ θ) / ENNReal.ofReal (M.weight p.2 j)

lemma ennrealScore_def (θ : ℝ) (p : 𝒜 × 𝒲) (j : Fin M.K) :
    ennrealScore M θ p j =
      ENNReal.ofReal (M.toMoranIFSFamily.ratio p.1 j ^ θ) / ENNReal.ofReal (M.weight p.2 j) := rfl

lemma measurable_ennrealScore (θ : ℝ) (j : Fin M.K) :
    Measurable (fun p : 𝒜 × 𝒲 ↦ ennrealScore M θ p j) :=
  (ENNReal.measurable_ofReal.comp
    (((M.measurable_ratio j).comp measurable_fst).pow_const θ)).div
    (ENNReal.measurable_ofReal.comp ((M.measurable_weight j).comp measurable_snd))

lemma ennrealScore_eq_ofReal_div (θ : ℝ) (p : 𝒜 × 𝒲) (j : Fin M.K) (hp : 0 < M.weight p.2 j) :
    ennrealScore M θ p j =
      ENNReal.ofReal (M.toMoranIFSFamily.ratio p.1 j ^ θ / M.weight p.2 j) := by
  rw [ennrealScore_def, ENNReal.ofReal_div_of_pos hp]

lemma exists_max_ennrealScore (θ : ℝ) (p : 𝒜 × 𝒲) :
    ∃ i : Fin M.K, ∀ j : Fin M.K, ennrealScore M θ p j ≤ ennrealScore M θ p i := by
  have hne : (Finset.univ : Finset (Fin M.K)).Nonempty :=
    ⟨⟨0, M.toMoranIFSFamily.K_pos⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (ennrealScore M θ p) hne with ⟨i, _, hi⟩
  exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩

lemma exists_min_ennrealScore (θ : ℝ) (p : 𝒜 × 𝒲) :
    ∃ i : Fin M.K, ∀ j : Fin M.K, ennrealScore M θ p i ≤ ennrealScore M θ p j := by
  have hne : (Finset.univ : Finset (Fin M.K)).Nonempty :=
    ⟨⟨0, M.toMoranIFSFamily.K_pos⟩, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ (ennrealScore M θ p) hne with ⟨i, _, hi⟩
  exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩

/-- Minimal index `m(θ, p) ∈ Fin M.K` maximizing `ennrealScore M θ p j`. -/
noncomputable def maxIndex (θ : ℝ) (p : 𝒜 × 𝒲) : Fin M.K := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < M.K,
      ∀ j : Fin M.K, ennrealScore M θ p j ≤ ennrealScore M θ p ⟨k, hk⟩ := by
    rcases exists_max_ennrealScore M θ p with ⟨i, hi⟩; exact ⟨i.1, i.2, hi⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1⟩

/-- Minimal index `m'(θ, p) ∈ Fin M.K` minimizing `ennrealScore M θ p j`. -/
noncomputable def minIndex (θ : ℝ) (p : 𝒜 × 𝒲) : Fin M.K := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < M.K,
      ∀ j : Fin M.K, ennrealScore M θ p ⟨k, hk⟩ ≤ ennrealScore M θ p j := by
    rcases exists_min_ennrealScore M θ p with ⟨i, hi⟩; exact ⟨i.1, i.2, hi⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1⟩

lemma maxIndex_ennrealScore_ge (θ : ℝ) (p : 𝒜 × 𝒲) (j : Fin M.K) :
    ennrealScore M θ p j ≤ ennrealScore M θ p (maxIndex M θ p) := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < M.K,
      ∀ l : Fin M.K, ennrealScore M θ p l ≤ ennrealScore M θ p ⟨k, hk⟩ := by
    rcases exists_max_ennrealScore M θ p with ⟨i, hi⟩; exact ⟨i.1, i.2, hi⟩
  exact (Nat.find_spec hex).2 j

lemma maxIndex_le_of_ennrealScore_ge (θ : ℝ) (p : 𝒜 × 𝒲) {i : Fin M.K}
    (hi : ∀ j : Fin M.K, ennrealScore M θ p j ≤ ennrealScore M θ p i) :
    maxIndex M θ p ≤ i := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < M.K,
      ∀ l : Fin M.K, ennrealScore M θ p l ≤ ennrealScore M θ p ⟨k, hk⟩ := ⟨i.1, i.2, hi⟩
  exact Nat.find_min' hex ⟨i.2, hi⟩

lemma minIndex_ennrealScore_le (θ : ℝ) (p : 𝒜 × 𝒲) (j : Fin M.K) :
    ennrealScore M θ p (minIndex M θ p) ≤ ennrealScore M θ p j := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < M.K,
      ∀ l : Fin M.K, ennrealScore M θ p ⟨k, hk⟩ ≤ ennrealScore M θ p l := by
    rcases exists_min_ennrealScore M θ p with ⟨i, hi⟩; exact ⟨i.1, i.2, hi⟩
  exact (Nat.find_spec hex).2 j

lemma minIndex_le_of_ennrealScore_le (θ : ℝ) (p : 𝒜 × 𝒲) {i : Fin M.K}
    (hi : ∀ j : Fin M.K, ennrealScore M θ p i ≤ ennrealScore M θ p j) :
    minIndex M θ p ≤ i := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < M.K,
      ∀ l : Fin M.K, ennrealScore M θ p ⟨k, hk⟩ ≤ ennrealScore M θ p l := ⟨i.1, i.2, hi⟩
  exact Nat.find_min' hex ⟨i.2, hi⟩

/-- Characterization of `maxIndex M θ p = i`: every score is `≤` score `i`, and every strictly
smaller index has strictly smaller score. -/
lemma maxIndex_eq_iff (θ : ℝ) (p : 𝒜 × 𝒲) (i : Fin M.K) :
    maxIndex M θ p = i ↔
      (∀ j : Fin M.K, ennrealScore M θ p j ≤ ennrealScore M θ p i) ∧
      (∀ k : Fin M.K, k < i → ennrealScore M θ p k < ennrealScore M θ p i) := by
  constructor
  · rintro rfl
    refine ⟨maxIndex_ennrealScore_ge M θ p, fun k hk ↦ ?_⟩
    refine lt_of_le_of_ne (maxIndex_ennrealScore_ge M θ p k) fun heq ↦ ?_
    exact not_le_of_gt hk (maxIndex_le_of_ennrealScore_ge M θ p fun j ↦
      (maxIndex_ennrealScore_ge M θ p j).trans_eq heq.symm)
  · rintro ⟨hi, hmin⟩
    apply le_antisymm (maxIndex_le_of_ennrealScore_ge M θ p hi)
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge (maxIndex_ennrealScore_ge M θ p i) (hmin _ hlt)

/-- Characterization of `minIndex M θ p = i`: score `i` is `≤` every score, and every strictly
smaller index has strictly larger score. -/
lemma minIndex_eq_iff (θ : ℝ) (p : 𝒜 × 𝒲) (i : Fin M.K) :
    minIndex M θ p = i ↔
      (∀ j : Fin M.K, ennrealScore M θ p i ≤ ennrealScore M θ p j) ∧
      (∀ k : Fin M.K, k < i → ennrealScore M θ p i < ennrealScore M θ p k) := by
  constructor
  · rintro rfl
    refine ⟨minIndex_ennrealScore_le M θ p, fun k hk ↦ ?_⟩
    refine lt_of_le_of_ne (minIndex_ennrealScore_le M θ p k) fun heq ↦ ?_
    exact not_le_of_gt hk (minIndex_le_of_ennrealScore_le M θ p fun j ↦
      heq.symm.trans_le (minIndex_ennrealScore_le M θ p j))
  · rintro ⟨hi, hmin⟩
    apply le_antisymm (minIndex_le_of_ennrealScore_le M θ p hi)
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge (minIndex_ennrealScore_le M θ p i) (hmin _ hlt)

/-- `maxIndex M θ` is measurable on `𝒜 × 𝒲`. -/
lemma measurable_maxIndex (θ : ℝ) : Measurable (maxIndex M θ) := by
  refine measurable_to_countable' fun i ↦ ?_
  have hset : maxIndex M θ ⁻¹' {i} =
      (⋂ j : Fin M.K, { p | ennrealScore M θ p j ≤ ennrealScore M θ p i }) ∩
      (⋂ k : Fin M.K, ⋂ (_ : k < i), { p | ennrealScore M θ p k < ennrealScore M θ p i }) := by
    ext p; simp [maxIndex_eq_iff]
  rw [hset]
  exact (MeasurableSet.iInter fun j ↦
      measurableSet_le (measurable_ennrealScore M θ j) (measurable_ennrealScore M θ i)).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_ennrealScore M θ k) (measurable_ennrealScore M θ i))

/-- `minIndex M θ` is measurable on `𝒜 × 𝒲`. -/
lemma measurable_minIndex (θ : ℝ) : Measurable (minIndex M θ) := by
  refine measurable_to_countable' fun i ↦ ?_
  have hset : minIndex M θ ⁻¹' {i} =
      (⋂ j : Fin M.K, { p | ennrealScore M θ p i ≤ ennrealScore M θ p j }) ∩
      (⋂ k : Fin M.K, ⋂ (_ : k < i), { p | ennrealScore M θ p i < ennrealScore M θ p k }) := by
    ext p; simp [minIndex_eq_iff]
  rw [hset]
  exact (MeasurableSet.iInter fun j ↦
      measurableSet_le (measurable_ennrealScore M θ i) (measurable_ennrealScore M θ j)).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_ennrealScore M θ i) (measurable_ennrealScore M θ k))

/-- When all weights at `p.2` are strictly positive, `maxIndex M θ p` is the minimal index
maximizing the real ratio `a(j, p.1)^θ / p(j, p.2)`. -/
theorem maxIndex_spec (θ : ℝ) {p : 𝒜 × 𝒲} (hp : ∀ j : Fin M.K, 0 < M.weight p.2 j) :
    (∀ j : Fin M.K, M.toMoranIFSFamily.ratio p.1 j ^ θ / M.weight p.2 j ≤
      M.toMoranIFSFamily.ratio p.1 (maxIndex M θ p) ^ θ / M.weight p.2 (maxIndex M θ p)) ∧
    (∀ i : Fin M.K,
      (∀ j : Fin M.K, M.toMoranIFSFamily.ratio p.1 j ^ θ / M.weight p.2 j ≤
        M.toMoranIFSFamily.ratio p.1 i ^ θ / M.weight p.2 i) →
      maxIndex M θ p ≤ i) := by
  have hpos_div : ∀ j : Fin M.K,
      0 ≤ M.toMoranIFSFamily.ratio p.1 j ^ θ / M.weight p.2 j := fun j ↦
    div_nonneg (Real.rpow_pos_of_pos (M.toMoranIFSFamily.ratio_pos p.1 j) θ).le (hp j).le
  constructor
  · intro j
    have h := maxIndex_ennrealScore_ge M θ p j
    rw [ennrealScore_eq_ofReal_div M θ p j (hp j),
      ennrealScore_eq_ofReal_div M θ p _ (hp _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (hpos_div _)).mp h
  · intro i hi
    refine maxIndex_le_of_ennrealScore_ge M θ p fun j ↦ ?_
    rw [ennrealScore_eq_ofReal_div M θ p j (hp j), ennrealScore_eq_ofReal_div M θ p i (hp i)]
    exact ENNReal.ofReal_le_ofReal (hi j)

/-- When all weights at `p.2` are strictly positive, `minIndex M θ p` is the minimal index
minimizing the real ratio `a(j, p.1)^θ / p(j, p.2)`. -/
theorem minIndex_spec (θ : ℝ) {p : 𝒜 × 𝒲} (hp : ∀ j : Fin M.K, 0 < M.weight p.2 j) :
    (∀ j : Fin M.K,
      M.toMoranIFSFamily.ratio p.1 (minIndex M θ p) ^ θ / M.weight p.2 (minIndex M θ p) ≤
        M.toMoranIFSFamily.ratio p.1 j ^ θ / M.weight p.2 j) ∧
    (∀ i : Fin M.K,
      (∀ j : Fin M.K, M.toMoranIFSFamily.ratio p.1 i ^ θ / M.weight p.2 i ≤
        M.toMoranIFSFamily.ratio p.1 j ^ θ / M.weight p.2 j) →
      minIndex M θ p ≤ i) := by
  have hpos_div : ∀ j : Fin M.K,
      0 ≤ M.toMoranIFSFamily.ratio p.1 j ^ θ / M.weight p.2 j := fun j ↦
    div_nonneg (Real.rpow_pos_of_pos (M.toMoranIFSFamily.ratio_pos p.1 j) θ).le (hp j).le
  constructor
  · intro j
    have h := minIndex_ennrealScore_le M θ p j
    rw [ennrealScore_eq_ofReal_div M θ p _ (hp _),
      ennrealScore_eq_ofReal_div M θ p j (hp j)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (hpos_div j)).mp h
  · intro i hi
    refine minIndex_le_of_ennrealScore_le M θ p fun j ↦ ?_
    rw [ennrealScore_eq_ofReal_div M θ p i (hp i), ennrealScore_eq_ofReal_div M θ p j (hp j)]
    exact ENNReal.ofReal_le_ofReal (hi j)

end ExtremalIndices

/-! ### Definitions of `Y`, `Y'`, `Z`, `Z'`, `G`, `G'`, `H`, `supG`, and `infGprime` -/

section DefinitionsAndBounds

variable {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲)

/-- `Y(θ, p) = log p(m(θ, p), p.2)`. -/
noncomputable def Yfunc (θ : ℝ) (p : 𝒜 × 𝒲) : ℝ :=
  Real.log (M.weight p.2 (maxIndex M θ p))

/-- `Y'(θ, p) = log p(m'(θ, p), p.2)`. -/
noncomputable def YprimeFunc (θ : ℝ) (p : 𝒜 × 𝒲) : ℝ :=
  Real.log (M.weight p.2 (minIndex M θ p))

/-- `Z(θ, p) = log a(m(θ, p), p.1)`. -/
noncomputable def Zfunc (θ : ℝ) (p : 𝒜 × 𝒲) : ℝ :=
  Real.log (M.toMoranIFSFamily.ratio p.1 (maxIndex M θ p))

/-- `Z'(θ, p) = log a(m'(θ, p), p.1)`. -/
noncomputable def ZprimeFunc (θ : ℝ) (p : 𝒜 × 𝒲) : ℝ :=
  Real.log (M.toMoranIFSFamily.ratio p.1 (minIndex M θ p))

/-- `G(θ) = E[Y(θ, ·)] / E[Z(θ, ·)]`. -/
noncomputable def Gfunc (θ : ℝ) : ℝ :=
  (∫ p, Yfunc M θ p ∂M.P) / (∫ p, Zfunc M θ p ∂M.P)

/-- `G'(θ) = E[Y'(θ, ·)] / E[Z'(θ, ·)]`. -/
noncomputable def GprimeFunc (θ : ℝ) : ℝ :=
  (∫ p, YprimeFunc M θ p ∂M.P) / (∫ p, ZprimeFunc M θ p ∂M.P)

/-- `H(χ) = E[log p(χ(·), ·)] / E[log a(χ(·), ·)]` for a selector `χ : 𝒜 × 𝒲 → Fin M.K`. -/
noncomputable def Hfunc (χ : 𝒜 × 𝒲 → Fin M.K) : ℝ :=
  (∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P) /
    (∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P)

/-- Supremum `sup_{θ ≥ 0} G(θ)`. -/
noncomputable def supG : ℝ := sSup (Gfunc M '' Ici 0)

/-- Infimum `inf_{θ ≥ 0} G'(θ)`. -/
noncomputable def infGprime : ℝ := sInf (GprimeFunc M '' Ici 0)

lemma Yfunc_def (θ : ℝ) (p : 𝒜 × 𝒲) :
    Yfunc M θ p = Real.log (M.weight p.2 (maxIndex M θ p)) := rfl

lemma YprimeFunc_def (θ : ℝ) (p : 𝒜 × 𝒲) :
    YprimeFunc M θ p = Real.log (M.weight p.2 (minIndex M θ p)) := rfl

lemma Zfunc_def (θ : ℝ) (p : 𝒜 × 𝒲) :
    Zfunc M θ p = Real.log (M.toMoranIFSFamily.ratio p.1 (maxIndex M θ p)) := rfl

lemma ZprimeFunc_def (θ : ℝ) (p : 𝒜 × 𝒲) :
    ZprimeFunc M θ p = Real.log (M.toMoranIFSFamily.ratio p.1 (minIndex M θ p)) := rfl

lemma Gfunc_def (θ : ℝ) :
    Gfunc M θ = (∫ p, Yfunc M θ p ∂M.P) / (∫ p, Zfunc M θ p ∂M.P) := rfl

lemma GprimeFunc_def (θ : ℝ) :
    GprimeFunc M θ = (∫ p, YprimeFunc M θ p ∂M.P) / (∫ p, ZprimeFunc M θ p ∂M.P) := rfl

lemma Hfunc_def (χ : 𝒜 × 𝒲 → Fin M.K) :
    Hfunc M χ = (∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P) /
      (∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P) := rfl

lemma supG_def : supG M = sSup (Gfunc M '' Ici 0) := rfl
lemma infGprime_def : infGprime M = sInf (GprimeFunc M '' Ici 0) := rfl

@[simp] lemma Hfunc_maxIndex (θ : ℝ) : Hfunc M (maxIndex M θ) = Gfunc M θ := rfl
@[simp] lemma Hfunc_minIndex (θ : ℝ) : Hfunc M (minIndex M θ) = GprimeFunc M θ := rfl

private lemma measurable_select_fin {α : Type*} [MeasurableSpace α] {K : ℕ}
    {f : Fin K → α → ℝ} (hf : ∀ i, Measurable (f i)) {χ : α → Fin K} (hχ : Measurable χ) :
    Measurable (fun x ↦ f (χ x) x) := by
  have heq : (fun x ↦ f (χ x) x) = fun x ↦ ∑ i : Fin K, Set.indicator (χ ⁻¹' {i}) (f i) x := by
    ext x
    have hcongr : ∑ i : Fin K, Set.indicator (χ ⁻¹' {i}) (f i) x =
        ∑ i : Fin K, if χ x = i then f i x else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hx : χ x = i
      · rw [ite_eq_left hx, Set.indicator_of_mem (by simpa using hx)]
      · rw [ite_eq_right hx, Set.indicator_of_notMem (by simpa using hx)]
    rw [hcongr, Finset.sum_ite_eq]
    simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (hf i).indicator (hχ (measurableSet_singleton i))

lemma measurable_weight_comp {χ : 𝒜 × 𝒲 → Fin M.K} (hχ : Measurable χ) :
    Measurable (fun p ↦ M.weight p.2 (χ p)) :=
  measurable_select_fin (fun i ↦ (M.measurable_weight i).comp measurable_snd) hχ

lemma measurable_ratio_comp {χ : 𝒜 × 𝒲 → Fin M.K} (hχ : Measurable χ) :
    Measurable (fun p ↦ M.toMoranIFSFamily.ratio p.1 (χ p)) :=
  measurable_select_fin (fun i ↦ (M.measurable_ratio i).comp measurable_fst) hχ

/-- Elementary bound `|log x| ≤ (1 / t) * x ^ (-t)` for `0 < x ≤ 1` and `0 < t`. -/
private lemma abs_log_le_inv_mul_rpow_neg {x t : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (ht : 0 < t) :
    |Real.log x| ≤ (1 / t) * x ^ (-t) := by
  rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1)]
  have hexp : -t * Real.log x ≤ x ^ (-t) := by
    rw [Real.rpow_def_of_pos hx0]
    have h := Real.add_one_le_exp (-(t * Real.log x))
    rw [show Real.log x * -t = -(t * Real.log x) by ring]
    linarith
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ht]; linarith

/-- For every `i : Fin M.K`, `p ↦ (weight p.2 i)^(-t)` is integrable on `M.P` where `t > 0`
witnesses `M.neg_moment`. -/
private lemma exists_neg_moment_integrable :
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin M.K, Integrable (fun p ↦ M.weight p.2 i ^ (-t)) M.P := by
  rcases M.neg_moment with ⟨t, ht, hfin⟩
  refine ⟨t, ht, fun i ↦ ?_⟩
  have hm : Measurable (fun p : 𝒜 × 𝒲 ↦ M.weight p.2 i ^ (-t)) :=
    ((M.measurable_weight i).comp measurable_snd).pow_const (-t)
  refine ⟨Measurable.aestronglyMeasurable (μ := M.P) hm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun p : 𝒜 × 𝒲 ↦ (‖M.weight p.2 i ^ (-t)‖ₑ : ℝ≥0∞)) =ᵐ[M.P]
      (fun p ↦ (ENNReal.ofReal (M.weight p.2 i)) ^ (-t)) := by
    filter_upwards [M.ae_weight_pos i] with p hp
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hp.le _), ENNReal.ofReal_rpow_of_pos hp]
  rw [lintegral_congr_ae heq]
  exact hfin i

lemma integrable_log_weight (i : Fin M.K) :
    Integrable (fun p : 𝒜 × 𝒲 ↦ Real.log (M.weight p.2 i)) M.P := by
  rcases exists_neg_moment_integrable M with ⟨t, ht, hint⟩
  have hm : AEStronglyMeasurable (fun p : 𝒜 × 𝒲 ↦ Real.log (M.weight p.2 i)) M.P :=
    Measurable.aestronglyMeasurable
      (Real.measurable_log.comp ((M.measurable_weight i).comp measurable_snd))
  refine Integrable.mono' ((hint i).const_mul (1 / t)) hm ?_
  filter_upwards [M.ae_weight_pos i] with p hp
  rw [Real.norm_eq_abs]
  exact abs_log_le_inv_mul_rpow_neg hp (M.weight_le_one p.2 i) ht

/-- Integrability of `p ↦ log (M.weight p.2 (χ p))` for any measurable selector `χ`. -/
lemma integrable_log_weight_comp {χ : 𝒜 × 𝒲 → Fin M.K} (hχ : Measurable χ) :
    Integrable (fun p ↦ Real.log (M.weight p.2 (χ p))) M.P := by
  have hsum : Integrable (fun p : 𝒜 × 𝒲 ↦ ∑ i : Fin M.K, |Real.log (M.weight p.2 i)|) M.P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (integrable_log_weight M i).abs
  refine Integrable.mono' hsum
    (Measurable.aestronglyMeasurable (Real.measurable_log.comp (measurable_weight_comp M hχ)))
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun i : Fin M.K ↦ |Real.log (M.weight p.2 i)|)
    (fun i _ ↦ abs_nonneg _) (Finset.mem_univ (χ p))

/-- Integrability of `p ↦ log (M.ratio p.1 (χ p))` for any measurable selector `χ`. -/
lemma integrable_log_ratio_comp {χ : 𝒜 × 𝒲 → Fin M.K} (hχ : Measurable χ) :
    Integrable (fun p ↦ Real.log (M.toMoranIFSFamily.ratio p.1 (χ p))) M.P := by
  refine Integrable.of_bound
    (Measurable.aestronglyMeasurable (Real.measurable_log.comp (measurable_ratio_comp M hχ)))
    |Real.log M.A| (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (M.toMoranIFSFamily.abs_log_ratio_bounds p.1 (χ p)).2

lemma integrable_Yfunc (θ : ℝ) : Integrable (Yfunc M θ) M.P :=
  integrable_log_weight_comp M (measurable_maxIndex M θ)

lemma integrable_YprimeFunc (θ : ℝ) : Integrable (YprimeFunc M θ) M.P :=
  integrable_log_weight_comp M (measurable_minIndex M θ)

lemma integrable_Zfunc (θ : ℝ) : Integrable (Zfunc M θ) M.P :=
  integrable_log_ratio_comp M (measurable_maxIndex M θ)

lemma integrable_ZprimeFunc (θ : ℝ) : Integrable (ZprimeFunc M θ) M.P :=
  integrable_log_ratio_comp M (measurable_minIndex M θ)

/-- Uniform bounds on `∫ log (ratio (χ p))`: `log A ≤ ∫ log a(χ) ≤ log B < 0`. -/
lemma integral_log_ratio_comp_bounds {χ : 𝒜 × 𝒲 → Fin M.K} (hχ : Measurable χ) :
    Real.log M.A ≤ ∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P ∧
    ∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P ≤ Real.log M.B := by
  have hint := integrable_log_ratio_comp M hχ
  constructor
  · calc Real.log M.A = ∫ _p, Real.log M.A ∂M.P := by simp
      _ ≤ ∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P :=
          integral_mono (integrable_const _) hint fun p ↦
            M.toMoranIFSFamily.log_A_le_log_ratio p.1 (χ p)
  · calc ∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P
        ≤ ∫ _p, Real.log M.B ∂M.P :=
          integral_mono hint (integrable_const _) fun p ↦
            M.toMoranIFSFamily.log_ratio_le_log_B p.1 (χ p)
      _ = Real.log M.B := by simp

lemma integral_log_ratio_comp_neg {χ : 𝒜 × 𝒲 → Fin M.K} (hχ : Measurable χ) :
    ∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P < 0 :=
  lt_of_le_of_lt (integral_log_ratio_comp_bounds M hχ).2 M.toMoranIFSFamily.log_B_neg

lemma integral_Zfunc_neg (θ : ℝ) : ∫ p, Zfunc M θ p ∂M.P < 0 :=
  integral_log_ratio_comp_neg M (measurable_maxIndex M θ)

lemma integral_ZprimeFunc_neg (θ : ℝ) : ∫ p, ZprimeFunc M θ p ∂M.P < 0 :=
  integral_log_ratio_comp_neg M (measurable_minIndex M θ)

/-- There exist `δ ∈ (0, 1)` and `η > 0` such that `P {p | ∀ i, weight p.2 i ≤ 1 - δ} ≥ η`. -/
private lemma exists_uniform_weight_gap :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      0 < M.P.real { p : 𝒜 × 𝒲 | ∀ i : Fin M.K, M.weight p.2 i ≤ 1 - δ } := by
  let E : ℕ → Set (𝒜 × 𝒲) := fun n ↦
    { p : 𝒜 × 𝒲 | ∀ i : Fin M.K, M.weight p.2 i ≤ 1 - 1 / ((n : ℝ) + 2) }
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ by
    have hEq : E n = ⋂ i : Fin M.K,
        { p : 𝒜 × 𝒲 | M.weight p.2 i ≤ 1 - 1 / ((n : ℝ) + 2) } := by ext p; simp [E]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le ((M.measurable_weight i).comp measurable_snd) measurable_const
  have hE_mono : Monotone E := fun m n hmn p hp i ↦ by
    have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
    linarith [hp i]
  have hUnion_ae : ∀ᵐ p ∂M.P, p ∈ ⋃ n : ℕ, E n := by
    filter_upwards [M.ae_forall_weight_lt_one] with p hp
    have hne : (Finset.univ : Finset (Fin M.K)).Nonempty :=
      ⟨⟨0, M.toMoranIFSFamily.K_pos⟩, Finset.mem_univ _⟩
    rcases Finset.exists_max_image Finset.univ (fun i ↦ M.weight p.2 i) hne with ⟨i₀, _, hi₀⟩
    rcases exists_nat_one_div_lt (sub_pos.mpr (hp i₀)) with ⟨n, hn⟩
    refine mem_iUnion.mpr ⟨n, fun i ↦ ?_⟩
    have h2 : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith [hi₀ i (Finset.mem_univ i)]
  have hUnion_meas : M.P (⋃ n : ℕ, E n) = 1 :=
    (prob_compl_eq_zero_iff (MeasurableSet.iUnion hE_meas)).mp (ae_iff.mp hUnion_ae)
  have htend : Tendsto (fun n ↦ M.P (E n)) atTop (𝓝 (M.P (⋃ n : ℕ, E n))) :=
    tendsto_measure_iUnion_atTop hE_mono
  rw [hUnion_meas] at htend
  rcases (htend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))).exists with ⟨n, hn⟩
  refine ⟨1 / ((n : ℝ) + 2), by positivity, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · rw [measureReal_def]
    exact ENNReal.toReal_pos (lt_trans (by norm_num) hn).ne' (measure_ne_top M.P _)

/-- Uniform negative upper bound and finite lower bound on `∫ log (weight p.2 (χ p))` over all
measurable selectors `χ`. -/
lemma uniform_bounds_integral_log_weight :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ {χ : 𝒜 × 𝒲 → Fin M.K}, Measurable χ →
        c₁ ≤ |∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P| ∧
        |∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P| ≤ c₂ ∧
        ∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P ≤ -c₁ := by
  rcases exists_uniform_weight_gap M with ⟨δ, hδ0, hδ1, hPpos⟩
  let S : Set (𝒜 × 𝒲) := { p : 𝒜 × 𝒲 | ∀ i : Fin M.K, M.weight p.2 i ≤ 1 - δ }
  have hS_meas : MeasurableSet S := by
    have hEq : S = ⋂ i : Fin M.K, { p : 𝒜 × 𝒲 | M.weight p.2 i ≤ 1 - δ } := by ext p; simp [S]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le ((M.measurable_weight i).comp measurable_snd) measurable_const
  let c₁ : ℝ := -Real.log (1 - δ) * M.P.real S
  have hlog1δ : Real.log (1 - δ) < 0 := Real.log_neg (by linarith) (by linarith)
  have hc₁_pos : 0 < c₁ := mul_pos (neg_pos.mpr hlog1δ) hPpos
  let c₂ : ℝ := max c₁ (∫ p, ∑ i : Fin M.K, |Real.log (M.weight p.2 i)| ∂M.P)
  refine ⟨c₁, c₂, hc₁_pos, le_max_left _ _, fun {χ} hχ ↦ ?_⟩
  have hint := integrable_log_weight_comp M hχ
  have hnonpos_ae : ∀ᵐ p ∂M.P, Real.log (M.weight p.2 (χ p)) ≤ 0 := by
    filter_upwards [M.ae_forall_weight_pos] with p hp
    exact Real.log_nonpos (hp (χ p)).le (M.weight_le_one p.2 (χ p))
  have hint_le : ∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P ≤ -c₁ := by
    have hle_ind : (fun p ↦ Real.log (M.weight p.2 (χ p))) ≤ᵐ[M.P]
        S.indicator (fun _ ↦ Real.log (1 - δ)) := by
      filter_upwards [M.ae_forall_weight_pos, hnonpos_ae] with p hp hnp
      by_cases hpS : p ∈ S
      · rw [Set.indicator_of_mem hpS]; exact Real.log_le_log (hp (χ p)) (hpS (χ p))
      · rw [Set.indicator_of_notMem hpS]; exact hnp
    calc ∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P
        ≤ ∫ p, S.indicator (fun _ ↦ Real.log (1 - δ)) p ∂M.P :=
          integral_mono_ae hint ((integrable_const _).indicator hS_meas) hle_ind
      _ = Real.log (1 - δ) * M.P.real S := by
          rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm]
      _ = -c₁ := by simp [c₁]
  have hint_neg : ∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P < 0 :=
    lt_of_le_of_lt hint_le (neg_lt_zero.mpr hc₁_pos)
  have habs_ge : c₁ ≤ |∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P| := by
    rw [abs_of_neg hint_neg]; linarith
  have habs_le : |∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P| ≤ c₂ := by
    calc |∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P|
        ≤ ∫ p, |Real.log (M.weight p.2 (χ p))| ∂M.P := abs_integral_le_integral_abs
      _ ≤ ∫ p, ∑ i : Fin M.K, |Real.log (M.weight p.2 i)| ∂M.P :=
          integral_mono hint.abs
            (integrable_finsetSum Finset.univ fun i _ ↦ (integrable_log_weight M i).abs)
            fun p ↦ Finset.single_le_sum (f := fun i : Fin M.K ↦ |Real.log (M.weight p.2 i)|)
              (fun i _ ↦ abs_nonneg _) (Finset.mem_univ (χ p))
      _ ≤ c₂ := le_max_right _ _
  exact ⟨habs_ge, habs_le, hint_le⟩

/-- The expectations `|E[Y(θ)]|`, `|E[Y'(θ)]|`, `|E[Z(θ)]|`, and `|E[Z'(θ)]|` are
uniformly bounded above and bounded away from `0` over all `θ : ℝ`. -/
theorem expectation_Y_Z_bounds :
    ∃ c lo hi : ℝ, 0 < c ∧ 0 < lo ∧
      ∀ θ : ℝ,
        c ≤ |∫ p, Yfunc M θ p ∂M.P| ∧ |∫ p, Yfunc M θ p ∂M.P| ≤ hi ∧
        c ≤ |∫ p, YprimeFunc M θ p ∂M.P| ∧ |∫ p, YprimeFunc M θ p ∂M.P| ≤ hi ∧
        lo ≤ |∫ p, Zfunc M θ p ∂M.P| ∧ |∫ p, Zfunc M θ p ∂M.P| ≤ hi ∧
        lo ≤ |∫ p, ZprimeFunc M θ p ∂M.P| ∧ |∫ p, ZprimeFunc M θ p ∂M.P| ≤ hi := by
  rcases uniform_bounds_integral_log_weight M with ⟨c₁, c₂, hc₁, _, hY⟩
  let lo : ℝ := |Real.log M.B|
  have hlo : 0 < lo := abs_pos.mpr M.toMoranIFSFamily.log_B_neg.ne
  let hi : ℝ := max c₂ |Real.log M.A|
  refine ⟨c₁, lo, hi, hc₁, hlo, fun θ ↦ ?_⟩
  have hYm := hY (measurable_maxIndex M θ)
  have hYp := hY (measurable_minIndex M θ)
  have hZm := integral_log_ratio_comp_bounds M (measurable_maxIndex M θ)
  have hZp := integral_log_ratio_comp_bounds M (measurable_minIndex M θ)
  have hZm_abs : lo ≤ |∫ p, Zfunc M θ p ∂M.P| ∧ |∫ p, Zfunc M θ p ∂M.P| ≤ |Real.log M.A| := by
    rw [abs_of_neg (integral_Zfunc_neg M θ), abs_of_neg M.toMoranIFSFamily.log_A_neg]
    dsimp only [lo]; rw [abs_of_neg M.toMoranIFSFamily.log_B_neg]
    exact ⟨neg_le_neg hZm.2, neg_le_neg hZm.1⟩
  have hZp_abs : lo ≤ |∫ p, ZprimeFunc M θ p ∂M.P| ∧
      |∫ p, ZprimeFunc M θ p ∂M.P| ≤ |Real.log M.A| := by
    rw [abs_of_neg (integral_ZprimeFunc_neg M θ), abs_of_neg M.toMoranIFSFamily.log_A_neg]
    dsimp only [lo]; rw [abs_of_neg M.toMoranIFSFamily.log_B_neg]
    exact ⟨neg_le_neg hZp.2, neg_le_neg hZp.1⟩
  exact ⟨hYm.1, hYm.2.1.trans (le_max_left _ _), hYp.1, hYp.2.1.trans (le_max_left _ _),
    hZm_abs.1, hZm_abs.2.trans (le_max_right _ _), hZp_abs.1, hZp_abs.2.trans (le_max_right _ _)⟩

/-- Uniform positive lower and finite upper bounds on `Hfunc M χ` for all measurable `χ`. -/
lemma uniform_bounds_Hfunc :
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
      ∀ {χ : 𝒜 × 𝒲 → Fin M.K}, Measurable χ → lo ≤ Hfunc M χ ∧ Hfunc M χ ≤ hi := by
  rcases uniform_bounds_integral_log_weight M with ⟨c₁, c₂, hc₁, hc₁₂, hY⟩
  have hlogA_pos : 0 < -Real.log M.A := neg_pos.mpr M.toMoranIFSFamily.log_A_neg
  have hlogB_pos : 0 < -Real.log M.B := neg_pos.mpr M.toMoranIFSFamily.log_B_neg
  have hBA : -Real.log M.B ≤ -Real.log M.A :=
    neg_le_neg (Real.log_le_log M.A_pos M.toMoranIFSFamily.A_lt_B.le)
  let lo : ℝ := c₁ / (-Real.log M.A)
  let hi : ℝ := c₂ / (-Real.log M.B)
  refine ⟨lo, hi, div_pos hc₁ hlogA_pos, div_le_div₀ (hc₁.le.trans hc₁₂) hc₁₂ hlogB_pos hBA,
    fun {χ} hχ ↦ ?_⟩
  rcases hY hχ with ⟨_, habs_le, hint_le⟩
  have hZ := integral_log_ratio_comp_bounds M hχ
  have hZneg := integral_log_ratio_comp_neg M hχ
  have hYneg : ∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P < 0 :=
    lt_of_le_of_lt hint_le (neg_lt_zero.mpr hc₁)
  rw [show Hfunc M χ =
      (-∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P) /
        (-∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P) by
      rw [Hfunc_def, neg_div_neg_eq]]
  have hYpos_ge : c₁ ≤ -∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P := by linarith
  have hYpos_le : -∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P ≤ c₂ := by
    rwa [abs_of_neg hYneg] at habs_le
  exact ⟨div_le_div₀ (hc₁.le.trans hYpos_ge) hYpos_ge (neg_pos.mpr hZneg) (neg_le_neg hZ.1),
    div_le_div₀ (hc₁.le.trans hc₁₂) hYpos_le hlogB_pos (neg_le_neg hZ.2)⟩

/-- Both `Gfunc M θ` and `GprimeFunc M θ` are uniformly bounded above and bounded away from `0`
over all `θ : ℝ`. -/
theorem Gfunc_GprimeFunc_bounds :
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
      ∀ θ : ℝ, lo ≤ Gfunc M θ ∧ Gfunc M θ ≤ hi ∧ lo ≤ GprimeFunc M θ ∧ GprimeFunc M θ ≤ hi := by
  rcases uniform_bounds_Hfunc M with ⟨lo, hi, hlo, hlo_hi, hH⟩
  refine ⟨lo, hi, hlo, hlo_hi, fun θ ↦ ?_⟩
  have h1 := hH (measurable_maxIndex M θ)
  have h2 := hH (measurable_minIndex M θ)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

lemma bddAbove_image_Gfunc : BddAbove (Gfunc M '' Ici 0) := by
  rcases Gfunc_GprimeFunc_bounds M with ⟨_, hi, _, _, h⟩
  exact ⟨hi, by rintro _ ⟨θ, _, rfl⟩; exact (h θ).2.1⟩

lemma bddBelow_image_GprimeFunc : BddBelow (GprimeFunc M '' Ici 0) := by
  rcases Gfunc_GprimeFunc_bounds M with ⟨lo, _, _, _, h⟩
  exact ⟨lo, by rintro _ ⟨θ, _, rfl⟩; exact (h θ).2.2.1⟩

lemma Gfunc_le_supG {θ : ℝ} (hθ : 0 ≤ θ) : Gfunc M θ ≤ supG M :=
  le_csSup (bddAbove_image_Gfunc M) ⟨θ, hθ, rfl⟩

lemma infGprime_le_GprimeFunc {θ : ℝ} (hθ : 0 ≤ θ) : infGprime M ≤ GprimeFunc M θ :=
  csInf_le (bddBelow_image_GprimeFunc M) ⟨θ, hθ, rfl⟩

lemma supG_pos : 0 < supG M := by
  rcases Gfunc_GprimeFunc_bounds M with ⟨lo, _, hlo, _, h⟩
  exact lt_of_lt_of_le hlo (le_trans (h 0).1 (Gfunc_le_supG M le_rfl))

lemma infGprime_pos : 0 < infGprime M := by
  rcases Gfunc_GprimeFunc_bounds M with ⟨lo, _, hlo, _, h⟩
  exact lt_of_lt_of_le hlo (le_csInf ⟨GprimeFunc M 0, 0, le_rfl, rfl⟩
    (by rintro _ ⟨θ, _, rfl⟩; exact (h θ).2.2.1))

end DefinitionsAndBounds

/-! ### Variational and fixed-point characterizations (`lem:H-function` and `thm:G(t)=t`) -/

section VariationalAndFixedPoint

variable {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲)

/-- Pointwise log-optimality inequality for `maxIndex`: almost surely,
`Y(θ, p) - θ * Z(θ, p) ≤ log p(χ p) - θ * log a(χ p)` for every `χ`. -/
lemma ae_Yfunc_sub_mul_Zfunc_le (θ : ℝ) (χ : 𝒜 × 𝒲 → Fin M.K) :
    ∀ᵐ p ∂M.P,
      Yfunc M θ p - θ * Zfunc M θ p ≤
        Real.log (M.weight p.2 (χ p)) - θ * Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) := by
  filter_upwards [M.ae_forall_weight_pos] with p hp
  have hmax := (maxIndex_spec M θ hp).1 (χ p)
  have ha_m := M.toMoranIFSFamily.ratio_pos p.1 (maxIndex M θ p)
  have ha_c := M.toMoranIFSFamily.ratio_pos p.1 (χ p)
  have hp_m := hp (maxIndex M θ p)
  have hp_c := hp (χ p)
  have hinv : M.weight p.2 (maxIndex M θ p) / M.toMoranIFSFamily.ratio p.1 (maxIndex M θ p) ^ θ ≤
      M.weight p.2 (χ p) / M.toMoranIFSFamily.ratio p.1 (χ p) ^ θ := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos ha_m θ) (Real.rpow_pos_of_pos ha_c θ)]
    linarith [(div_le_div_iff₀ hp_c hp_m).mp hmax]
  have hlog := Real.log_le_log (div_pos hp_m (Real.rpow_pos_of_pos ha_m θ)) hinv
  rwa [Real.log_div hp_m.ne' (Real.rpow_pos_of_pos ha_m θ).ne', Real.log_rpow ha_m,
    Real.log_div hp_c.ne' (Real.rpow_pos_of_pos ha_c θ).ne', Real.log_rpow ha_c] at hlog

/-- Pointwise log-optimality inequality for `minIndex`: almost surely,
`log p(χ p) - θ * log a(χ p) ≤ Y'(θ, p) - θ * Z'(θ, p)` for every `χ`. -/
lemma ae_le_YprimeFunc_sub_mul_ZprimeFunc (θ : ℝ) (χ : 𝒜 × 𝒲 → Fin M.K) :
    ∀ᵐ p ∂M.P,
      Real.log (M.weight p.2 (χ p)) - θ * Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ≤
        YprimeFunc M θ p - θ * ZprimeFunc M θ p := by
  filter_upwards [M.ae_forall_weight_pos] with p hp
  have hmin := (minIndex_spec M θ hp).1 (χ p)
  have ha_m := M.toMoranIFSFamily.ratio_pos p.1 (minIndex M θ p)
  have ha_c := M.toMoranIFSFamily.ratio_pos p.1 (χ p)
  have hp_m := hp (minIndex M θ p)
  have hp_c := hp (χ p)
  have hinv : M.weight p.2 (χ p) / M.toMoranIFSFamily.ratio p.1 (χ p) ^ θ ≤
      M.weight p.2 (minIndex M θ p) / M.toMoranIFSFamily.ratio p.1 (minIndex M θ p) ^ θ := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos ha_c θ) (Real.rpow_pos_of_pos ha_m θ)]
    linarith [(div_le_div_iff₀ hp_m hp_c).mp hmin]
  have hlog := Real.log_le_log (div_pos hp_c (Real.rpow_pos_of_pos ha_c θ)) hinv
  rwa [Real.log_div hp_c.ne' (Real.rpow_pos_of_pos ha_c θ).ne', Real.log_rpow ha_c,
    Real.log_div hp_m.ne' (Real.rpow_pos_of_pos ha_m θ).ne', Real.log_rpow ha_m] at hlog

/-- Expectation inequality for `maxIndex`:
`∫ Y(θ) - θ * ∫ Z(θ) ≤ ∫ log p(χ) - θ * ∫ log a(χ)` for every measurable `χ`. -/
lemma integral_Yfunc_sub_mul_Zfunc_le (θ : ℝ) {χ : 𝒜 × 𝒲 → Fin M.K} (hχ : Measurable χ) :
    (∫ p, Yfunc M θ p ∂M.P) - θ * (∫ p, Zfunc M θ p ∂M.P) ≤
      (∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P) -
        θ * (∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P) := by
  have h1 := integrable_Yfunc M θ
  have h2 := integrable_Zfunc M θ
  have h3 := integrable_log_weight_comp M hχ
  have h4 := integrable_log_ratio_comp M hχ
  have hle : ∫ p, (Yfunc M θ p - θ * Zfunc M θ p) ∂M.P ≤
      ∫ p, (Real.log (M.weight p.2 (χ p)) -
        θ * Real.log (M.toMoranIFSFamily.ratio p.1 (χ p))) ∂M.P :=
    integral_mono_ae (h1.sub (h2.const_mul θ)) (h3.sub (h4.const_mul θ))
      (ae_Yfunc_sub_mul_Zfunc_le M θ χ)
  rwa [integral_sub h1 (h2.const_mul θ), integral_const_mul,
    integral_sub h3 (h4.const_mul θ), integral_const_mul] at hle

/-- Expectation inequality for `minIndex`:
`∫ log p(χ) - θ * ∫ log a(χ) ≤ ∫ Y'(θ) - θ * ∫ Z'(θ)` for every measurable `χ`. -/
lemma integral_le_YprimeFunc_sub_mul_ZprimeFunc (θ : ℝ) {χ : 𝒜 × 𝒲 → Fin M.K}
    (hχ : Measurable χ) :
    (∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P) -
        θ * (∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P) ≤
      (∫ p, YprimeFunc M θ p ∂M.P) - θ * (∫ p, ZprimeFunc M θ p ∂M.P) := by
  have h1 := integrable_log_weight_comp M hχ
  have h2 := integrable_log_ratio_comp M hχ
  have h3 := integrable_YprimeFunc M θ
  have h4 := integrable_ZprimeFunc M θ
  have hle : ∫ p, (Real.log (M.weight p.2 (χ p)) -
        θ * Real.log (M.toMoranIFSFamily.ratio p.1 (χ p))) ∂M.P ≤
      ∫ p, (YprimeFunc M θ p - θ * ZprimeFunc M θ p) ∂M.P :=
    integral_mono_ae (h1.sub (h2.const_mul θ)) (h3.sub (h4.const_mul θ))
      (ae_le_YprimeFunc_sub_mul_ZprimeFunc M θ χ)
  rwa [integral_sub h1 (h2.const_mul θ), integral_const_mul,
    integral_sub h3 (h4.const_mul θ), integral_const_mul] at hle

/-- Key ratio inequality: `(Hfunc M χ - ψ) * (-∫ log a(χ)) ≤ (Gfunc M ψ - ψ) * (-∫ Z(ψ))`. -/
lemma Hfunc_sub_le_Gfunc_sub_mul_ratio (ψ : ℝ) {χ : 𝒜 × 𝒲 → Fin M.K} (hχ : Measurable χ) :
    (Hfunc M χ - ψ) * (-∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P) ≤
      (Gfunc M ψ - ψ) * (-∫ p, Zfunc M ψ p ∂M.P) := by
  have hZ := integral_Zfunc_neg M ψ
  have hZc := integral_log_ratio_comp_neg M hχ
  have hexp := integral_Yfunc_sub_mul_Zfunc_le M ψ hχ
  have hlhs : (Hfunc M χ - ψ) * (-∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P) =
      -((∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P) -
        ψ * (∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P)) := by
    rw [Hfunc_def, mul_neg, sub_mul, div_mul_cancel₀ _ hZc.ne]
  have hrhs : (Gfunc M ψ - ψ) * (-∫ p, Zfunc M ψ p ∂M.P) =
      -((∫ p, Yfunc M ψ p ∂M.P) - ψ * (∫ p, Zfunc M ψ p ∂M.P)) := by
    rw [Gfunc_def, mul_neg, sub_mul, div_mul_cancel₀ _ hZ.ne]
  rw [hlhs, hrhs]; linarith

/-- Symmetric ratio inequality for `GprimeFunc`:
`(GprimeFunc M ψ - ψ) * (-∫ Z'(ψ)) ≤ (Hfunc M χ - ψ) * (-∫ log a(χ))`. -/
lemma GprimeFunc_sub_mul_ratio_le_Hfunc_sub (ψ : ℝ) {χ : 𝒜 × 𝒲 → Fin M.K} (hχ : Measurable χ) :
    (GprimeFunc M ψ - ψ) * (-∫ p, ZprimeFunc M ψ p ∂M.P) ≤
      (Hfunc M χ - ψ) * (-∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P) := by
  have hZ := integral_ZprimeFunc_neg M ψ
  have hZc := integral_log_ratio_comp_neg M hχ
  have hexp := integral_le_YprimeFunc_sub_mul_ZprimeFunc M ψ hχ
  have hlhs : (GprimeFunc M ψ - ψ) * (-∫ p, ZprimeFunc M ψ p ∂M.P) =
      -((∫ p, YprimeFunc M ψ p ∂M.P) - ψ * (∫ p, ZprimeFunc M ψ p ∂M.P)) := by
    rw [GprimeFunc_def, mul_neg, sub_mul, div_mul_cancel₀ _ hZ.ne]
  have hrhs : (Hfunc M χ - ψ) * (-∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P) =
      -((∫ p, Real.log (M.weight p.2 (χ p)) ∂M.P) -
        ψ * (∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P)) := by
    rw [Hfunc_def, mul_neg, sub_mul, div_mul_cancel₀ _ hZc.ne]
  rw [hlhs, hrhs]; linarith

/-- If `Gfunc M ψ ≤ ψ`, then `Hfunc M χ ≤ ψ` for every measurable `χ`. -/
lemma Hfunc_le_of_Gfunc_le_self {ψ : ℝ} (hψ : Gfunc M ψ ≤ ψ) {χ : 𝒜 × 𝒲 → Fin M.K}
    (hχ : Measurable χ) : Hfunc M χ ≤ ψ := by
  have h := Hfunc_sub_le_Gfunc_sub_mul_ratio M ψ hχ
  have hZpos : 0 < -∫ p, Zfunc M ψ p ∂M.P := neg_pos.mpr (integral_Zfunc_neg M ψ)
  have hZcpos : 0 < -∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P :=
    neg_pos.mpr (integral_log_ratio_comp_neg M hχ)
  have hrhs : (Gfunc M ψ - ψ) * (-∫ p, Zfunc M ψ p ∂M.P) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hψ) hZpos.le
  linarith [nonpos_of_mul_nonpos_left (h.trans hrhs) hZcpos]

/-- Quantitative upper bound when `Gfunc M ψ < ψ`:
`Hfunc M χ ≤ ψ - (ψ - Gfunc M ψ) * (|log B| / |log A|)` for all measurable `χ`. -/
lemma Hfunc_le_sub_of_Gfunc_lt_self {ψ : ℝ} (hψ : Gfunc M ψ < ψ) {χ : 𝒜 × 𝒲 → Fin M.K}
    (hχ : Measurable χ) :
    Hfunc M χ ≤ ψ - (ψ - Gfunc M ψ) * ((-Real.log M.B) / (-Real.log M.A)) := by
  have h := Hfunc_sub_le_Gfunc_sub_mul_ratio M ψ hχ
  have hZm := integral_log_ratio_comp_bounds M (measurable_maxIndex M ψ)
  have hZc := integral_log_ratio_comp_bounds M hχ
  have hlogA_pos : 0 < -Real.log M.A := neg_pos.mpr M.toMoranIFSFamily.log_A_neg
  have h1 : (ψ - Gfunc M ψ) * (-∫ p, Zfunc M ψ p ∂M.P) ≤
      (ψ - Hfunc M χ) * (-∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P) := by linarith
  have h2 : (ψ - Gfunc M ψ) * (-Real.log M.B) ≤
      (ψ - Gfunc M ψ) * (-∫ p, Zfunc M ψ p ∂M.P) :=
    mul_le_mul_of_nonneg_left (neg_le_neg hZm.2) (sub_pos.mpr hψ).le
  have h3 : (ψ - Hfunc M χ) * (-∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P) ≤
      (ψ - Hfunc M χ) * (-Real.log M.A) :=
    mul_le_mul_of_nonneg_left (neg_le_neg hZc.1)
      (sub_nonneg.mpr (Hfunc_le_of_Gfunc_le_self M hψ.le hχ))
  have hdiv : (ψ - Gfunc M ψ) * ((-Real.log M.B) / (-Real.log M.A)) ≤ ψ - Hfunc M χ := by
    rw [← mul_div_assoc, div_le_iff₀ hlogA_pos]
    exact le_trans h2 (le_trans h1 h3)
  linarith

/-- Symmetric: if `ψ ≤ GprimeFunc M ψ`, then `ψ ≤ Hfunc M χ` for every measurable `χ`. -/
lemma le_Hfunc_of_self_le_GprimeFunc {ψ : ℝ} (hψ : ψ ≤ GprimeFunc M ψ) {χ : 𝒜 × 𝒲 → Fin M.K}
    (hχ : Measurable χ) : ψ ≤ Hfunc M χ := by
  have h := GprimeFunc_sub_mul_ratio_le_Hfunc_sub M ψ hχ
  have hZpos : 0 < -∫ p, ZprimeFunc M ψ p ∂M.P := neg_pos.mpr (integral_ZprimeFunc_neg M ψ)
  have hZcpos : 0 < -∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P :=
    neg_pos.mpr (integral_log_ratio_comp_neg M hχ)
  have hlhs : 0 ≤ (GprimeFunc M ψ - ψ) * (-∫ p, ZprimeFunc M ψ p ∂M.P) :=
    mul_nonneg (sub_nonneg.mpr hψ) hZpos.le
  linarith [nonneg_of_mul_nonneg_left (hlhs.trans h) hZcpos]

/-- Quantitative lower bound when `ψ < GprimeFunc M ψ`:
`ψ + (GprimeFunc M ψ - ψ) * (|log B| / |log A|) ≤ Hfunc M χ` for all measurable `χ`. -/
lemma add_le_Hfunc_of_self_lt_GprimeFunc {ψ : ℝ} (hψ : ψ < GprimeFunc M ψ)
    {χ : 𝒜 × 𝒲 → Fin M.K} (hχ : Measurable χ) :
    ψ + (GprimeFunc M ψ - ψ) * ((-Real.log M.B) / (-Real.log M.A)) ≤ Hfunc M χ := by
  have h := GprimeFunc_sub_mul_ratio_le_Hfunc_sub M ψ hχ
  have hZm := integral_log_ratio_comp_bounds M (measurable_minIndex M ψ)
  have hZc := integral_log_ratio_comp_bounds M hχ
  have hlogA_pos : 0 < -Real.log M.A := neg_pos.mpr M.toMoranIFSFamily.log_A_neg
  have h2 : (GprimeFunc M ψ - ψ) * (-Real.log M.B) ≤
      (GprimeFunc M ψ - ψ) * (-∫ p, ZprimeFunc M ψ p ∂M.P) :=
    mul_le_mul_of_nonneg_left (neg_le_neg hZm.2) (sub_pos.mpr hψ).le
  have h3 : (Hfunc M χ - ψ) * (-∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P) ≤
      (Hfunc M χ - ψ) * (-Real.log M.A) :=
    mul_le_mul_of_nonneg_left (neg_le_neg hZc.1)
      (sub_nonneg.mpr (le_Hfunc_of_self_le_GprimeFunc M hψ.le hχ))
  have hdiv : (GprimeFunc M ψ - ψ) * ((-Real.log M.B) / (-Real.log M.A)) ≤ Hfunc M χ - ψ := by
    rw [← mul_div_assoc, div_le_iff₀ hlogA_pos]
    exact le_trans h2 (le_trans h h3)
  linarith

/-- For `ψ ≥ 0`, `Gfunc M ψ < ψ ↔ supG M < ψ`. -/
theorem Gfunc_lt_self_iff_supG_lt {ψ : ℝ} (hψ : 0 ≤ ψ) :
    Gfunc M ψ < ψ ↔ supG M < ψ := by
  constructor
  · intro hlt
    let ε := (ψ - Gfunc M ψ) * ((-Real.log M.B) / (-Real.log M.A))
    have hε : 0 < ε := mul_pos (sub_pos.mpr hlt)
      (div_pos (neg_pos.mpr M.toMoranIFSFamily.log_B_neg)
        (neg_pos.mpr M.toMoranIFSFamily.log_A_neg))
    have hle : supG M ≤ ψ - ε := by
      refine csSup_le ⟨Gfunc M 0, 0, le_rfl, rfl⟩ ?_
      rintro _ ⟨θ, _, rfl⟩
      rw [← Hfunc_maxIndex]
      exact Hfunc_le_sub_of_Gfunc_lt_self M hlt (measurable_maxIndex M θ)
    linarith
  · exact lt_of_le_of_lt (Gfunc_le_supG M hψ)

/-- For `ψ ≥ 0`, `ψ ≤ Gfunc M ψ ↔ ψ ≤ supG M`. -/
theorem self_le_Gfunc_iff_le_supG {ψ : ℝ} (hψ : 0 ≤ ψ) :
    ψ ≤ Gfunc M ψ ↔ ψ ≤ supG M := by
  rw [← not_lt, ← not_lt, Gfunc_lt_self_iff_supG_lt M hψ]

/-- `supG M` is a fixed point of `Gfunc M`: `Gfunc M (supG M) = supG M`. -/
theorem Gfunc_supG_eq : Gfunc M (supG M) = supG M := by
  have hpos := (supG_pos M).le
  exact le_antisymm (Gfunc_le_supG M hpos) ((self_le_Gfunc_iff_le_supG M hpos).mpr le_rfl)

/-- Fixed-point characterization of `supG M`: for `t ≥ 0`, `Gfunc M t = t ↔ t = supG M`. -/
theorem Gfunc_eq_self_iff {t : ℝ} (ht : 0 ≤ t) :
    Gfunc M t = t ↔ t = supG M := by
  constructor
  · intro heq
    refine le_antisymm (heq ▸ Gfunc_le_supG M ht) ?_
    refine csSup_le ⟨Gfunc M 0, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨θ, _, rfl⟩
    rw [← Hfunc_maxIndex]
    exact Hfunc_le_of_Gfunc_le_self M heq.le (measurable_maxIndex M θ)
  · rintro rfl; exact Gfunc_supG_eq M

/-- For `ψ ≥ 0`, `ψ < GprimeFunc M ψ ↔ ψ < infGprime M`. -/
theorem self_lt_GprimeFunc_iff_lt_infGprime {ψ : ℝ} (hψ : 0 ≤ ψ) :
    ψ < GprimeFunc M ψ ↔ ψ < infGprime M := by
  constructor
  · intro hlt
    let ε := (GprimeFunc M ψ - ψ) * ((-Real.log M.B) / (-Real.log M.A))
    have hε : 0 < ε := mul_pos (sub_pos.mpr hlt)
      (div_pos (neg_pos.mpr M.toMoranIFSFamily.log_B_neg)
        (neg_pos.mpr M.toMoranIFSFamily.log_A_neg))
    have hge : ψ + ε ≤ infGprime M := by
      refine le_csInf ⟨GprimeFunc M 0, 0, le_rfl, rfl⟩ ?_
      rintro _ ⟨θ, _, rfl⟩
      rw [← Hfunc_minIndex]
      exact add_le_Hfunc_of_self_lt_GprimeFunc M hlt (measurable_minIndex M θ)
    linarith
  · exact fun hlt ↦ lt_of_lt_of_le hlt (infGprime_le_GprimeFunc M hψ)

/-- For `ψ ≥ 0`, `GprimeFunc M ψ ≤ ψ ↔ infGprime M ≤ ψ`. -/
theorem GprimeFunc_le_self_iff_infGprime_le {ψ : ℝ} (hψ : 0 ≤ ψ) :
    GprimeFunc M ψ ≤ ψ ↔ infGprime M ≤ ψ := by
  rw [← not_lt, ← not_lt, self_lt_GprimeFunc_iff_lt_infGprime M hψ]

/-- `infGprime M` is a fixed point of `GprimeFunc M`: `GprimeFunc M (infGprime M) = infGprime M`. -/
theorem GprimeFunc_infGprime_eq : GprimeFunc M (infGprime M) = infGprime M := by
  have hpos := (infGprime_pos M).le
  exact le_antisymm ((GprimeFunc_le_self_iff_infGprime_le M hpos).mpr le_rfl)
    (infGprime_le_GprimeFunc M hpos)

/-- Fixed-point characterization of `infGprime M`: for `t ≥ 0`,
`GprimeFunc M t = t ↔ t = infGprime M`. -/
theorem GprimeFunc_eq_self_iff {t : ℝ} (ht : 0 ≤ t) :
    GprimeFunc M t = t ↔ t = infGprime M := by
  constructor
  · intro heq
    refine le_antisymm ?_ (heq ▸ infGprime_le_GprimeFunc M ht)
    refine le_csInf ⟨GprimeFunc M 0, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨θ, _, rfl⟩
    rw [← Hfunc_minIndex]
    exact le_Hfunc_of_self_le_GprimeFunc M heq.ge (measurable_minIndex M θ)
  · rintro rfl; exact GprimeFunc_infGprime_eq M

/-- Upper extremal bound: `Hfunc M χ ≤ supG M` for every measurable selector `χ`. -/
theorem Hfunc_le_supG {χ : 𝒜 × 𝒲 → Fin M.K} (hχ : Measurable χ) :
    Hfunc M χ ≤ supG M :=
  Hfunc_le_of_Gfunc_le_self M (Gfunc_supG_eq M).le hχ

/-- Lower extremal bound: `infGprime M ≤ Hfunc M χ` for every measurable selector `χ`. -/
theorem infGprime_le_Hfunc {χ : 𝒜 × 𝒲 → Fin M.K} (hχ : Measurable χ) :
    infGprime M ≤ Hfunc M χ :=
  le_Hfunc_of_self_le_GprimeFunc M (GprimeFunc_infGprime_eq M).ge hχ

/-- Variational characterization of `supG M`: `sup_{χ measurable} H(χ) = sup_{θ ≥ 0} G(θ)`. -/
theorem supH_eq_supG :
    sSup { y : ℝ | ∃ χ : 𝒜 × 𝒲 → Fin M.K, Measurable χ ∧ Hfunc M χ = y } = supG M := by
  apply le_antisymm
  · refine csSup_le ⟨Hfunc M (maxIndex M 0), maxIndex M 0, measurable_maxIndex M 0, rfl⟩ ?_
    rintro _ ⟨χ, hχ, rfl⟩; exact Hfunc_le_supG M hχ
  · refine csSup_le ⟨Gfunc M 0, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨θ, _, rfl⟩
    refine le_csSup ?_ ⟨maxIndex M θ, measurable_maxIndex M θ, Hfunc_maxIndex M θ⟩
    exact ⟨supG M, by rintro _ ⟨χ, hχ, rfl⟩; exact Hfunc_le_supG M hχ⟩

/-- Variational characterization of `infGprime M`:
`inf_{χ measurable} H(χ) = inf_{θ ≥ 0} G'(θ)`. -/
theorem infH_eq_infGprime :
    sInf { y : ℝ | ∃ χ : 𝒜 × 𝒲 → Fin M.K, Measurable χ ∧ Hfunc M χ = y } = infGprime M := by
  apply le_antisymm
  · refine le_csInf ⟨GprimeFunc M 0, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨θ, _, rfl⟩
    refine csInf_le ?_ ⟨minIndex M θ, measurable_minIndex M θ, Hfunc_minIndex M θ⟩
    exact ⟨infGprime M, by rintro _ ⟨χ, hχ, rfl⟩; exact infGprime_le_Hfunc M hχ⟩
  · refine le_csInf ⟨Hfunc M (minIndex M 0), minIndex M 0, measurable_minIndex M 0, rfl⟩ ?_
    rintro _ ⟨χ, hχ, rfl⟩; exact infGprime_le_Hfunc M hχ

/-- `infGprime M ≤ supG M`. -/
lemma infGprime_le_supG : infGprime M ≤ supG M :=
  (infGprime_le_Hfunc M (measurable_maxIndex M 0)).trans (Hfunc_le_supG M (measurable_maxIndex M 0))

end VariationalAndFixedPoint

/-! ### Proposition `prop:finite_GContinuous`: continuity for finite alphabets -/

section FiniteAlphabetContinuity

/-- Parameterized `H(χ)` for finitely many scaling-ratio vectors `a : 𝒜 → Fin K → ℝ` and
probability weight vectors `p : 𝒲 → Fin K → ℝ` under a probability measure `P` on `𝒜 × 𝒲`. -/
noncomputable def finiteHfunc {𝒜 𝒲 : Type*} [Fintype 𝒜] [Fintype 𝒲]
    [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    (K : ℕ) (P : Measure (𝒜 × 𝒲)) (a : 𝒜 → Fin K → ℝ) (p : 𝒲 → Fin K → ℝ)
    (χ : 𝒜 × 𝒲 → Fin K) : ℝ :=
  (∑ q : 𝒜 × 𝒲, P.real {q} * Real.log (p q.2 (χ q))) /
    (∑ q : 𝒜 × 𝒲, P.real {q} * Real.log (a q.1 (χ q)))

/-- Parameterized `sup_{θ ≥ 0} G(θ)` on a finite alphabet `𝒜 × 𝒲`: supremum over all selectors
`χ : 𝒜 × 𝒲 → Fin K` of `finiteHfunc K P a p χ`. -/
noncomputable def finiteSupG {𝒜 𝒲 : Type*} [Fintype 𝒜] [Fintype 𝒲]
    [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    (K : ℕ) (P : Measure (𝒜 × 𝒲))
    (a : 𝒜 → Fin K → ℝ) (p : 𝒲 → Fin K → ℝ) : ℝ :=
  sSup (Set.range fun χ : 𝒜 × 𝒲 → Fin K ↦ finiteHfunc K P a p χ)

/-- Parameterized `inf_{θ ≥ 0} G'(θ)` on a finite alphabet `𝒜 × 𝒲`: infimum over all selectors
`χ : 𝒜 × 𝒲 → Fin K` of `finiteHfunc K P a p χ`. -/
noncomputable def finiteInfGprime {𝒜 𝒲 : Type*} [Fintype 𝒜] [Fintype 𝒲]
    [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    (K : ℕ) (P : Measure (𝒜 × 𝒲))
    (a : 𝒜 → Fin K → ℝ) (p : 𝒲 → Fin K → ℝ) : ℝ :=
  sInf (Set.range fun χ : 𝒜 × 𝒲 → Fin K ↦ finiteHfunc K P a p χ)

/-- Domain of valid finite-alphabet scaling ratios and probability weights: all `a(u, i) ∈ (0, 1)`
and `p(v, i) > 0` with `∑ i, p(v, i) = 1`. -/
def ValidFiniteParams (𝒜 𝒲 : Type*) (K : ℕ) : Set ((𝒜 → Fin K → ℝ) × (𝒲 → Fin K → ℝ)) :=
  { ap | (∀ u i, 0 < ap.1 u i ∧ ap.1 u i < 1) ∧
    (∀ v i, 0 < ap.2 v i) ∧ (∀ v, ∑ i : Fin K, ap.2 v i = 1) }

/-- On any `RandomMoranModel 𝒜 𝒲` with discrete finite `𝒜` and `𝒲`, `finiteHfunc` agrees with
`Hfunc M χ`. -/
lemma finiteHfunc_eq_Hfunc {𝒜 𝒲 : Type*} [Fintype 𝒜] [Fintype 𝒲]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) (χ : 𝒜 × 𝒲 → Fin M.K) :
    finiteHfunc M.K M.P M.toMoranIFSFamily.ratio M.weight χ = Hfunc M χ := by
  have hχ : Measurable χ := measurable_of_countable χ
  rw [Hfunc_def, finiteHfunc,
    integral_fintype (integrable_log_weight_comp M hχ),
    integral_fintype (integrable_log_ratio_comp M hχ)]
  simp [smul_eq_mul]

/-- On any `RandomMoranModel 𝒜 𝒲` with discrete finite `𝒜` and `𝒲`, `finiteSupG` equals `supG M`. -/
lemma finiteSupG_eq_supG {𝒜 𝒲 : Type*} [Fintype 𝒜] [Fintype 𝒲]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) :
    finiteSupG M.K M.P M.toMoranIFSFamily.ratio M.weight = supG M := by
  rw [finiteSupG, ← supH_eq_supG M]
  congr 1; ext y; simp only [mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨χ, rfl⟩
    exact ⟨χ, measurable_of_countable χ, (finiteHfunc_eq_Hfunc M χ).symm⟩
  · rintro ⟨χ, _, rfl⟩
    exact ⟨χ, finiteHfunc_eq_Hfunc M χ⟩

/-- On any `RandomMoranModel 𝒜 𝒲` with discrete finite `𝒜` and `𝒲`, `finiteInfGprime` equals
`infGprime M`. -/
lemma finiteInfGprime_eq_infGprime {𝒜 𝒲 : Type*} [Fintype 𝒜] [Fintype 𝒲]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) :
    finiteInfGprime M.K M.P M.toMoranIFSFamily.ratio M.weight = infGprime M := by
  rw [finiteInfGprime, ← infH_eq_infGprime M]
  congr 1; ext y; simp only [mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨χ, rfl⟩
    exact ⟨χ, measurable_of_countable χ, (finiteHfunc_eq_Hfunc M χ).symm⟩
  · rintro ⟨χ, _, rfl⟩
    exact ⟨χ, finiteHfunc_eq_Hfunc M χ⟩

private lemma continuousOn_sum_fintype {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {s : Set X} {g : ι → X → ℝ} (hg : ∀ i, ContinuousOn (g i) s) :
    ContinuousOn (fun x ↦ ∑ i : ι, g i x) s := by
  classical
  have hfin : ∀ t : Finset ι, ContinuousOn (fun x ↦ ∑ i ∈ t, g i x) s := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a t ha ih =>
      have hadd : ContinuousOn (fun x ↦ g a x + ∑ i ∈ t, g i x) s := ContinuousOn.add (hg a) ih
      simpa [Finset.sum_insert ha] using hadd
  exact hfin Finset.univ

private lemma continuousOn_finiteHfunc {𝒜 𝒲 : Type*} [Fintype 𝒜] [Fintype 𝒲]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    (K : ℕ) (P : Measure (𝒜 × 𝒲)) [IsProbabilityMeasure P] (χ : 𝒜 × 𝒲 → Fin K) :
    ContinuousOn
      (fun ap : (𝒜 → Fin K → ℝ) × (𝒲 → Fin K → ℝ) ↦ finiteHfunc K P ap.1 ap.2 χ)
      (ValidFiniteParams 𝒜 𝒲 K) := by
  have hnum : ContinuousOn
      (fun ap : (𝒜 → Fin K → ℝ) × (𝒲 → Fin K → ℝ) ↦
        ∑ q : 𝒜 × 𝒲, P.real {q} * Real.log (ap.2 q.2 (χ q)))
      (ValidFiniteParams 𝒜 𝒲 K) := by
    refine continuousOn_sum_fintype fun q ↦ continuousOn_const.mul ?_
    have hev : Continuous (fun ap : (𝒜 → Fin K → ℝ) × (𝒲 → Fin K → ℝ) ↦ ap.2 q.2 (χ q)) := by
      fun_prop
    exact ContinuousOn.log hev.continuousOn fun ap hap ↦ (hap.2.1 q.2 (χ q)).ne'
  have hden : ContinuousOn
      (fun ap : (𝒜 → Fin K → ℝ) × (𝒲 → Fin K → ℝ) ↦
        ∑ q : 𝒜 × 𝒲, P.real {q} * Real.log (ap.1 q.1 (χ q)))
      (ValidFiniteParams 𝒜 𝒲 K) := by
    refine continuousOn_sum_fintype fun q ↦ continuousOn_const.mul ?_
    have hev : Continuous (fun ap : (𝒜 → Fin K → ℝ) × (𝒲 → Fin K → ℝ) ↦ ap.1 q.1 (χ q)) := by
      fun_prop
    exact ContinuousOn.log hev.continuousOn fun ap hap ↦ (hap.1 q.1 (χ q)).1.ne'
  refine hnum.div hden fun ap hap ↦ ?_
  have hsum_prob : ∑ q : 𝒜 × 𝒲, P.real {q} = 1 := by
    have h := integral_fintype (μ := P) (f := fun _ : 𝒜 × 𝒲 ↦ (1 : ℝ)) (integrable_const 1)
    rw [integral_const, probReal_univ, one_smul] at h
    simp only [smul_eq_mul, mul_one] at h
    exact h.symm
  have hex_pos : ∃ q₀ : 𝒜 × 𝒲, 0 < P.real {q₀} := by
    by_contra hall; push Not at hall
    have hzero : ∑ q : 𝒜 × 𝒲, P.real {q} = 0 :=
      Finset.sum_eq_zero fun q _ ↦ le_antisymm (hall q) measureReal_nonneg
    linarith
  rcases hex_pos with ⟨q₀, hq₀⟩
  have hneg : ∑ q : 𝒜 × 𝒲, P.real {q} * Real.log (ap.1 q.1 (χ q)) < 0 := by
    classical
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀)]
    have hterm_neg : P.real {q₀} * Real.log (ap.1 q₀.1 (χ q₀)) < 0 :=
      mul_neg_of_pos_of_neg hq₀ (Real.log_neg (hap.1 q₀.1 (χ q₀)).1 (hap.1 q₀.1 (χ q₀)).2)
    have hrest_nonpos : ∑ q ∈ Finset.univ.erase q₀, P.real {q} * Real.log (ap.1 q.1 (χ q)) ≤ 0 :=
      Finset.sum_nonpos fun q _ ↦ mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg
        (Real.log_neg (hap.1 q.1 (χ q)).1 (hap.1 q.1 (χ q)).2).le
    linarith
  exact hneg.ne

/-- When `𝒜` and `𝒲` are finite, `finiteSupG` is continuous as a function of the scaling ratios
and probability weights on `ValidFiniteParams 𝒜 𝒲 K`. -/
theorem continuousOn_finiteSupG {𝒜 𝒲 : Type*} [Fintype 𝒜] [Fintype 𝒲]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    (K : ℕ) (hK : 0 < K) (P : Measure (𝒜 × 𝒲)) [IsProbabilityMeasure P] :
    ContinuousOn
      (fun ap : (𝒜 → Fin K → ℝ) × (𝒲 → Fin K → ℝ) ↦ finiteSupG K P ap.1 ap.2)
      (ValidFiniteParams 𝒜 𝒲 K) := by
  classical
  have hne : (Finset.univ : Finset (𝒜 × 𝒲 → Fin K)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hK⟩, Finset.mem_univ _⟩
  have heq : (fun ap : (𝒜 → Fin K → ℝ) × (𝒲 → Fin K → ℝ) ↦ finiteSupG K P ap.1 ap.2) =
      fun ap ↦ Finset.univ.sup' hne (fun χ ↦ finiteHfunc K P ap.1 ap.2 χ) := by
    ext ap
    rw [finiteSupG]
    apply le_antisymm
    · refine csSup_le ⟨_, ⟨fun _ ↦ ⟨0, hK⟩, rfl⟩⟩ ?_
      rintro _ ⟨χ, rfl⟩
      exact Finset.le_sup' (fun χ ↦ finiteHfunc K P ap.1 ap.2 χ) (Finset.mem_univ χ)
    · refine Finset.sup'_le hne _ fun χ _ ↦ ?_
      refine le_csSup ?_ ⟨χ, rfl⟩
      exact (Set.finite_range (fun χ : 𝒜 × 𝒲 → Fin K ↦ finiteHfunc K P ap.1 ap.2 χ)).bddAbove
  rw [heq]
  exact ContinuousOn.finset_sup'_apply hne fun χ _ ↦ continuousOn_finiteHfunc K P χ

/-- When `𝒜` and `𝒲` are finite, `finiteInfGprime` is continuous as a function of the scaling
ratios and probability weights on `ValidFiniteParams 𝒜 𝒲 K`. -/
theorem continuousOn_finiteInfGprime {𝒜 𝒲 : Type*} [Fintype 𝒜] [Fintype 𝒲]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    (K : ℕ) (hK : 0 < K) (P : Measure (𝒜 × 𝒲)) [IsProbabilityMeasure P] :
    ContinuousOn
      (fun ap : (𝒜 → Fin K → ℝ) × (𝒲 → Fin K → ℝ) ↦ finiteInfGprime K P ap.1 ap.2)
      (ValidFiniteParams 𝒜 𝒲 K) := by
  classical
  have hne : (Finset.univ : Finset (𝒜 × 𝒲 → Fin K)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hK⟩, Finset.mem_univ _⟩
  have heq : (fun ap : (𝒜 → Fin K → ℝ) × (𝒲 → Fin K → ℝ) ↦ finiteInfGprime K P ap.1 ap.2) =
      fun ap ↦ Finset.univ.inf' hne (fun χ ↦ finiteHfunc K P ap.1 ap.2 χ) := by
    ext ap
    rw [finiteInfGprime]
    let g : (𝒜 × 𝒲 → Fin K) → ℝ := fun χ ↦ finiteHfunc K P ap.1 ap.2 χ
    apply le_antisymm
    · rcases Finset.exists_mem_eq_inf' hne g with ⟨χ₀, _, hχ₀⟩
      rw [hχ₀]
      exact csInf_le (Set.finite_range g).bddBelow ⟨χ₀, rfl⟩
    · refine le_csInf ⟨g (fun _ ↦ ⟨0, hK⟩), ⟨fun _ ↦ ⟨0, hK⟩, rfl⟩⟩ ?_
      rintro _ ⟨χ, rfl⟩
      exact Finset.inf'_le g (Finset.mem_univ χ)
  rw [heq]
  exact ContinuousOn.finset_inf'_apply hne fun χ _ ↦ continuousOn_finiteHfunc K P χ

end FiniteAlphabetContinuity

/-! ### Proposition `prop:general_gap`: comparison of `G(D)` and `G'(D)` with `D` -/

section GeneralGap

variable {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲)

/-- The natural (Gibbs/Hausdorff) probability weight at exponent `D`:
`naturalWeight F u i = a(i, u)^D / ∑ j, a(j, u)^D`. -/
noncomputable def naturalWeight (F : MoranIFSFamily 𝒜) (u : 𝒜) (i : Fin F.K) : ℝ :=
  F.ratio u i ^ hausdorffDimParam F / ∑ j : Fin F.K, F.ratio u j ^ hausdorffDimParam F

lemma naturalWeight_def (F : MoranIFSFamily 𝒜) (u : 𝒜) (i : Fin F.K) :
    naturalWeight F u i =
      F.ratio u i ^ hausdorffDimParam F / ∑ j : Fin F.K, F.ratio u j ^ hausdorffDimParam F := rfl

lemma naturalWeight_pos (F : MoranIFSFamily 𝒜) (u : 𝒜) (i : Fin F.K) :
    0 < naturalWeight F u i :=
  div_pos (Real.rpow_pos_of_pos (F.ratio_pos u i) _) (sum_rpow_ratio_pos F u _)

lemma measurable_naturalWeight (F : MoranIFSFamily 𝒜) (i : Fin F.K) :
    Measurable (fun u ↦ naturalWeight F u i) :=
  ((F.measurable_ratio i).pow_const _).div
    (Finset.measurable_sum Finset.univ fun j _ ↦ (F.measurable_ratio j).pow_const _)

/-- When all weights at `p.2` are positive, `p(m(D, p), p.2) ≤ naturalWeight p.1 (m(D, p))`. -/
lemma weight_maxIndex_le_naturalWeight {p : 𝒜 × 𝒲} (hp : ∀ i : Fin M.K, 0 < M.weight p.2 i) :
    M.weight p.2 (maxIndex M (hausdorffDimParam M.toMoranIFSFamily) p) ≤
      naturalWeight M.toMoranIFSFamily p.1
        (maxIndex M (hausdorffDimParam M.toMoranIFSFamily) p) := by
  let D := hausdorffDimParam M.toMoranIFSFamily
  let m := maxIndex M D p
  have hmax := (maxIndex_spec M D hp).1
  have hsum_le : ∑ i : Fin M.K, M.toMoranIFSFamily.ratio p.1 i ^ D ≤
      (M.toMoranIFSFamily.ratio p.1 m ^ D / M.weight p.2 m) * ∑ i : Fin M.K, M.weight p.2 i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : M.toMoranIFSFamily.ratio p.1 i ^ D / M.weight p.2 i ≤
        M.toMoranIFSFamily.ratio p.1 m ^ D / M.weight p.2 m := hmax i
    have hmul := (div_le_div_iff₀ (hp i) (hp m)).mp hi
    rw [div_mul_eq_mul_div, le_div_iff₀ (hp m)]
    linarith
  rw [M.sum_weight_eq_one p.2, mul_one] at hsum_le
  rw [naturalWeight_def, le_div_iff₀ (sum_rpow_ratio_pos M.toMoranIFSFamily p.1 D)]
  rw [le_div_iff₀ (hp m)] at hsum_le
  linarith

/-- Symmetric inequality for `minIndex`: when all weights at `p.2` are positive,
`naturalWeight p.1 (m'(D, p)) ≤ p(m'(D, p), p.2)`. -/
lemma naturalWeight_le_weight_minIndex {p : 𝒜 × 𝒲} (hp : ∀ i : Fin M.K, 0 < M.weight p.2 i) :
    naturalWeight M.toMoranIFSFamily p.1
        (minIndex M (hausdorffDimParam M.toMoranIFSFamily) p) ≤
      M.weight p.2 (minIndex M (hausdorffDimParam M.toMoranIFSFamily) p) := by
  let D := hausdorffDimParam M.toMoranIFSFamily
  let m' := minIndex M D p
  have hmin := (minIndex_spec M D hp).1
  have hsum_ge : (M.toMoranIFSFamily.ratio p.1 m' ^ D / M.weight p.2 m') *
      ∑ i : Fin M.K, M.weight p.2 i ≤
      ∑ i : Fin M.K, M.toMoranIFSFamily.ratio p.1 i ^ D := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : M.toMoranIFSFamily.ratio p.1 m' ^ D / M.weight p.2 m' ≤
        M.toMoranIFSFamily.ratio p.1 i ^ D / M.weight p.2 i := hmin i
    have hmul := (div_le_div_iff₀ (hp m') (hp i)).mp hi
    rw [div_mul_eq_mul_div, div_le_iff₀ (hp m')]
    linarith
  rw [M.sum_weight_eq_one p.2, mul_one] at hsum_ge
  rw [naturalWeight_def, div_le_iff₀ (sum_rpow_ratio_pos M.toMoranIFSFamily p.1 D)]
  rw [div_le_iff₀ (hp m')] at hsum_ge
  linarith

/-- The marginal integral of `log (∑ i, a(i, p.1)^D)` under `M.P` vanishes by `M.map_fst_P` and
the definition of `D = hausdorffDimParam`. -/
lemma integral_log_sum_rpow_hausdorffDimParam_P :
    ∫ p, Real.log (∑ i : Fin M.K,
      M.toMoranIFSFamily.ratio p.1 i ^ hausdorffDimParam M.toMoranIFSFamily) ∂M.P = 0 := by
  let D := hausdorffDimParam M.toMoranIFSFamily
  have hm : AEStronglyMeasurable
      (fun u ↦ Real.log (∑ i : Fin M.K, M.toMoranIFSFamily.ratio u i ^ D)) M.Q :=
    Measurable.aestronglyMeasurable (measurable_log_sum_rpow_ratio M.toMoranIFSFamily D)
  have hmap : ∫ u, Real.log (∑ i : Fin M.K, M.toMoranIFSFamily.ratio u i ^ D) ∂M.Q =
      ∫ p, Real.log (∑ i : Fin M.K, M.toMoranIFSFamily.ratio p.1 i ^ D) ∂M.P := by
    rw [← M.map_fst_P] at hm ⊢
    exact integral_map measurable_fst.aemeasurable hm
  rw [← hmap, ← hausdorffPressure_def]
  exact hausdorffPressure_hausdorffDimParam M.toMoranIFSFamily

/-- For any measurable selector `χ`,
`∫ p, log (naturalWeight p.1 (χ p)) ∂M.P = D * ∫ p, log (ratio p.1 (χ p)) ∂M.P`. -/
lemma integral_log_naturalWeight_comp {χ : 𝒜 × 𝒲 → Fin M.K} (hχ : Measurable χ) :
    ∫ p, Real.log (naturalWeight M.toMoranIFSFamily p.1 (χ p)) ∂M.P =
      hausdorffDimParam M.toMoranIFSFamily *
        ∫ p, Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) ∂M.P := by
  let D := hausdorffDimParam M.toMoranIFSFamily
  have hpt : ∀ p : 𝒜 × 𝒲, Real.log (naturalWeight M.toMoranIFSFamily p.1 (χ p)) =
      D * Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) -
        Real.log (∑ i : Fin M.K, M.toMoranIFSFamily.ratio p.1 i ^ D) := fun p ↦ by
    rw [naturalWeight_def,
      Real.log_div (Real.rpow_pos_of_pos (M.toMoranIFSFamily.ratio_pos p.1 (χ p)) D).ne'
        (sum_rpow_ratio_pos M.toMoranIFSFamily p.1 D).ne',
      Real.log_rpow (M.toMoranIFSFamily.ratio_pos p.1 (χ p))]
  have hint_r := (integrable_log_ratio_comp M hχ).const_mul D
  have hint_s : Integrable
      (fun p : 𝒜 × 𝒲 ↦ Real.log (∑ i : Fin M.K, M.toMoranIFSFamily.ratio p.1 i ^ D)) M.P := by
    have hQ := integrable_log_sum_rpow_ratio M.toMoranIFSFamily D
    rw [← M.map_fst_P] at hQ
    exact (integrable_map_measure hQ.aestronglyMeasurable measurable_fst.aemeasurable).mp hQ
  simp_rw [hpt]
  rw [integral_sub hint_r hint_s, integral_const_mul,
    integral_log_sum_rpow_hausdorffDimParam_P M, sub_zero]

lemma integrable_log_naturalWeight_comp {χ : 𝒜 × 𝒲 → Fin M.K} (hχ : Measurable χ) :
    Integrable (fun p ↦ Real.log (naturalWeight M.toMoranIFSFamily p.1 (χ p))) M.P := by
  let D := hausdorffDimParam M.toMoranIFSFamily
  have hpt : (fun p : 𝒜 × 𝒲 ↦ Real.log (naturalWeight M.toMoranIFSFamily p.1 (χ p))) =
      fun p ↦ D * Real.log (M.toMoranIFSFamily.ratio p.1 (χ p)) -
        Real.log (∑ i : Fin M.K, M.toMoranIFSFamily.ratio p.1 i ^ D) := by
    ext p
    rw [naturalWeight_def,
      Real.log_div (Real.rpow_pos_of_pos (M.toMoranIFSFamily.ratio_pos p.1 (χ p)) D).ne'
        (sum_rpow_ratio_pos M.toMoranIFSFamily p.1 D).ne',
      Real.log_rpow (M.toMoranIFSFamily.ratio_pos p.1 (χ p))]
  rw [hpt]
  have hQ := integrable_log_sum_rpow_ratio M.toMoranIFSFamily D
  rw [← M.map_fst_P] at hQ
  exact ((integrable_log_ratio_comp M hχ).const_mul D).sub
    ((integrable_map_measure hQ.aestronglyMeasurable measurable_fst.aemeasurable).mp hQ)

/-- Gap identity for `Gfunc` at `D`:
`Gfunc M D - D = (∫ p, (Yfunc M D p - log (naturalWeight p.1 (maxIndex M D p))) ∂M.P) / ∫ Z(D)`. -/
lemma Gfunc_sub_hausdorffDimParam_eq :
    let D := hausdorffDimParam M.toMoranIFSFamily
    Gfunc M D - D =
      (∫ p, (Yfunc M D p -
        Real.log (naturalWeight M.toMoranIFSFamily p.1 (maxIndex M D p))) ∂M.P) /
        (∫ p, Zfunc M D p ∂M.P) := by
  intro D
  have hZ := integral_Zfunc_neg M D
  have hm := measurable_maxIndex M D
  rw [integral_sub (integrable_Yfunc M D) (integrable_log_naturalWeight_comp M hm),
    integral_log_naturalWeight_comp M hm, Gfunc_def]
  change (∫ p, Yfunc M D p ∂M.P) / (∫ p, Zfunc M D p ∂M.P) - D =
    ((∫ p, Yfunc M D p ∂M.P) - D * ∫ p, Zfunc M D p ∂M.P) / (∫ p, Zfunc M D p ∂M.P)
  rw [div_sub' hZ.ne, mul_comm D]

/-- Symmetric gap identity for `GprimeFunc` at `D`:
`GprimeFunc M D - D = (∫ (YprimeFunc M D - log (naturalWeight (minIndex M D)))) / ∫ Z'(D)`. -/
lemma GprimeFunc_sub_hausdorffDimParam_eq :
    let D := hausdorffDimParam M.toMoranIFSFamily
    GprimeFunc M D - D =
      (∫ p, (YprimeFunc M D p -
        Real.log (naturalWeight M.toMoranIFSFamily p.1 (minIndex M D p))) ∂M.P) /
        (∫ p, ZprimeFunc M D p ∂M.P) := by
  intro D
  have hZ := integral_ZprimeFunc_neg M D
  have hm := measurable_minIndex M D
  rw [integral_sub (integrable_YprimeFunc M D) (integrable_log_naturalWeight_comp M hm),
    integral_log_naturalWeight_comp M hm, GprimeFunc_def]
  change (∫ p, YprimeFunc M D p ∂M.P) / (∫ p, ZprimeFunc M D p ∂M.P) - D =
    ((∫ p, YprimeFunc M D p ∂M.P) - D * ∫ p, ZprimeFunc M D p ∂M.P) /
      (∫ p, ZprimeFunc M D p ∂M.P)
  rw [div_sub' hZ.ne, mul_comm D]

/-- Lower bound on `Gfunc M D`: `hausdorffDimParam M.toMoranIFSFamily ≤ Gfunc M D`. -/
theorem hausdorffDimParam_le_Gfunc :
    hausdorffDimParam M.toMoranIFSFamily ≤ Gfunc M (hausdorffDimParam M.toMoranIFSFamily) := by
  let D := hausdorffDimParam M.toMoranIFSFamily
  rw [← sub_nonneg, Gfunc_sub_hausdorffDimParam_eq M]
  have hZ := integral_Zfunc_neg M D
  have hm := measurable_maxIndex M D
  have hnum_nonpos :
      ∫ p, (Yfunc M D p -
        Real.log (naturalWeight M.toMoranIFSFamily p.1 (maxIndex M D p))) ∂M.P ≤ 0 := by
    have hae : ∀ᵐ p ∂M.P,
        Yfunc M D p - Real.log (naturalWeight M.toMoranIFSFamily p.1 (maxIndex M D p)) ≤ 0 := by
      filter_upwards [M.ae_forall_weight_pos] with p hp
      exact sub_nonpos.mpr (Real.log_le_log (hp _) (weight_maxIndex_le_naturalWeight M hp))
    calc ∫ p, (Yfunc M D p -
          Real.log (naturalWeight M.toMoranIFSFamily p.1 (maxIndex M D p))) ∂M.P
        ≤ ∫ _p, (0 : ℝ) ∂M.P :=
          integral_mono_ae ((integrable_Yfunc M D).sub (integrable_log_naturalWeight_comp M hm))
            (integrable_const 0) hae
      _ = 0 := by simp
  exact div_nonneg_of_nonpos hnum_nonpos hZ.le

/-- Lower bound on `supG M`: `hausdorffDimParam M.toMoranIFSFamily ≤ supG M`. -/
theorem hausdorffDimParam_le_supG :
    hausdorffDimParam M.toMoranIFSFamily ≤ supG M :=
  (hausdorffDimParam_le_Gfunc M).trans
    (Gfunc_le_supG M (hausdorffDimParam_nonneg M.toMoranIFSFamily))

/-- Equality `Gfunc M D = D` holds iff `weight p.2 (maxIndex M D p)` equals the natural Gibbs
weight `ratio p.1 (maxIndex M D p)^D / ∑ i, ratio p.1 i^D` `M.P`-almost surely. -/
theorem Gfunc_hausdorffDimParam_eq_iff :
    let D := hausdorffDimParam M.toMoranIFSFamily
    Gfunc M D = D ↔
      ∀ᵐ p ∂M.P, M.weight p.2 (maxIndex M D p) =
        M.toMoranIFSFamily.ratio p.1 (maxIndex M D p) ^ D /
          ∑ i : Fin M.K, M.toMoranIFSFamily.ratio p.1 i ^ D := by
  intro D
  have hZ : ∫ p, Zfunc M D p ∂M.P < 0 := integral_Zfunc_neg M D
  have hm := measurable_maxIndex M D
  let f : 𝒜 × 𝒲 → ℝ := fun p ↦
    Real.log (naturalWeight M.toMoranIFSFamily p.1 (maxIndex M D p)) - Yfunc M D p
  have hf_int : Integrable f M.P :=
    (integrable_log_naturalWeight_comp M hm).sub (integrable_Yfunc M D)
  have hf_nonneg : 0 ≤ᵐ[M.P] f := by
    filter_upwards [M.ae_forall_weight_pos] with p hp
    exact sub_nonneg.mpr (Real.log_le_log (hp _) (weight_maxIndex_le_naturalWeight M hp))
  have hgap : Gfunc M D = D ↔ ∫ p, f p ∂M.P = 0 := by
    have hEq := Gfunc_sub_hausdorffDimParam_eq M
    dsimp only at hEq
    rw [← sub_eq_zero, hEq, div_eq_zero_iff]
    have hneg_eq : (∫ p, (Yfunc M D p -
        Real.log (naturalWeight M.toMoranIFSFamily p.1 (maxIndex M D p))) ∂M.P) =
        -∫ p, f p ∂M.P := by
      rw [← integral_neg]; congr 1; ext p; simp [f]
    rw [hneg_eq, neg_eq_zero]
    exact ⟨fun h ↦ h.resolve_right hZ.ne, Or.inl⟩
  rw [hgap, integral_eq_zero_iff_of_nonneg_ae hf_nonneg hf_int]
  constructor
  · intro hzero
    filter_upwards [hzero, M.ae_forall_weight_pos] with p hp0 hp
    have hlog_eq : Real.log (M.weight p.2 (maxIndex M D p)) =
        Real.log (naturalWeight M.toMoranIFSFamily p.1 (maxIndex M D p)) := by
      dsimp only [f, Pi.zero_apply, Yfunc] at hp0; linarith
    exact Real.log_injOn_pos (hp _) (naturalWeight_pos M.toMoranIFSFamily p.1 _) hlog_eq
  · intro hae
    filter_upwards [hae] with p hp
    dsimp only [f, Pi.zero_apply, Yfunc]
    rw [hp, naturalWeight_def, sub_self]

/-- Strict upper gap: if `D < Gfunc M D`, then `D < supG M`. -/
theorem hausdorffDimParam_lt_supG_of_lt_Gfunc
    (hlt : hausdorffDimParam M.toMoranIFSFamily < Gfunc M (hausdorffDimParam M.toMoranIFSFamily)) :
    hausdorffDimParam M.toMoranIFSFamily < supG M :=
  lt_of_lt_of_le hlt (Gfunc_le_supG M (hausdorffDimParam_nonneg M.toMoranIFSFamily))

/-- Upper bound on `GprimeFunc M D`: `GprimeFunc M D ≤ hausdorffDimParam M.toMoranIFSFamily`. -/
theorem GprimeFunc_le_hausdorffDimParam :
    GprimeFunc M (hausdorffDimParam M.toMoranIFSFamily) ≤ hausdorffDimParam M.toMoranIFSFamily := by
  let D := hausdorffDimParam M.toMoranIFSFamily
  rw [← sub_nonpos, GprimeFunc_sub_hausdorffDimParam_eq M]
  have hZ := integral_ZprimeFunc_neg M D
  have hnum_nonneg :
      0 ≤ ∫ p, (YprimeFunc M D p -
        Real.log (naturalWeight M.toMoranIFSFamily p.1 (minIndex M D p))) ∂M.P := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [M.ae_forall_weight_pos] with p hp
    exact sub_nonneg.mpr (Real.log_le_log (naturalWeight_pos M.toMoranIFSFamily p.1 _)
      (naturalWeight_le_weight_minIndex M hp))
  exact div_nonpos_of_nonneg_of_nonpos hnum_nonneg hZ.le

/-- Upper bound on `infGprime M`: `infGprime M ≤ hausdorffDimParam M.toMoranIFSFamily`. -/
theorem infGprime_le_hausdorffDimParam :
    infGprime M ≤ hausdorffDimParam M.toMoranIFSFamily :=
  (infGprime_le_GprimeFunc M (hausdorffDimParam_nonneg M.toMoranIFSFamily)).trans
    (GprimeFunc_le_hausdorffDimParam M)

/-- Equality `GprimeFunc M D = D` holds iff `weight p.2 (minIndex M D p)` equals the natural Gibbs
weight `ratio p.1 (minIndex M D p)^D / ∑ i, ratio p.1 i^D` `M.P`-almost surely. -/
theorem GprimeFunc_hausdorffDimParam_eq_iff :
    let D := hausdorffDimParam M.toMoranIFSFamily
    GprimeFunc M D = D ↔
      ∀ᵐ p ∂M.P, M.weight p.2 (minIndex M D p) =
        M.toMoranIFSFamily.ratio p.1 (minIndex M D p) ^ D /
          ∑ i : Fin M.K, M.toMoranIFSFamily.ratio p.1 i ^ D := by
  intro D
  have hZ : ∫ p, ZprimeFunc M D p ∂M.P < 0 := integral_ZprimeFunc_neg M D
  have hm := measurable_minIndex M D
  let f : 𝒜 × 𝒲 → ℝ := fun p ↦
    YprimeFunc M D p - Real.log (naturalWeight M.toMoranIFSFamily p.1 (minIndex M D p))
  have hf_int : Integrable f M.P :=
    (integrable_YprimeFunc M D).sub (integrable_log_naturalWeight_comp M hm)
  have hf_nonneg : 0 ≤ᵐ[M.P] f := by
    filter_upwards [M.ae_forall_weight_pos] with p hp
    exact sub_nonneg.mpr (Real.log_le_log (naturalWeight_pos M.toMoranIFSFamily p.1 _)
      (naturalWeight_le_weight_minIndex M hp))
  have hgap : GprimeFunc M D = D ↔ ∫ p, f p ∂M.P = 0 := by
    have hEq := GprimeFunc_sub_hausdorffDimParam_eq M
    dsimp only at hEq
    rw [← sub_eq_zero, hEq, div_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_right hZ.ne, Or.inl⟩
  rw [hgap, integral_eq_zero_iff_of_nonneg_ae hf_nonneg hf_int]
  constructor
  · intro hzero
    filter_upwards [hzero, M.ae_forall_weight_pos] with p hp0 hp
    have hlog_eq : Real.log (M.weight p.2 (minIndex M D p)) =
        Real.log (naturalWeight M.toMoranIFSFamily p.1 (minIndex M D p)) := by
      dsimp only [f, Pi.zero_apply, YprimeFunc] at hp0; linarith
    exact Real.log_injOn_pos (hp _) (naturalWeight_pos M.toMoranIFSFamily p.1 _) hlog_eq
  · intro hae
    filter_upwards [hae] with p hp
    dsimp only [f, Pi.zero_apply, YprimeFunc]
    rw [hp, naturalWeight_def, sub_self]

/-- Strict lower gap: if `GprimeFunc M D < D`, then `infGprime M < D`. -/
theorem infGprime_lt_hausdorffDimParam_of_GprimeFunc_lt
    (hlt : GprimeFunc M (hausdorffDimParam M.toMoranIFSFamily) <
      hausdorffDimParam M.toMoranIFSFamily) :
    infGprime M < hausdorffDimParam M.toMoranIFSFamily :=
  lt_of_le_of_lt (infGprime_le_GprimeFunc M (hausdorffDimParam_nonneg M.toMoranIFSFamily)) hlt

end GeneralGap

end Papers.arxiv_2604_09899
