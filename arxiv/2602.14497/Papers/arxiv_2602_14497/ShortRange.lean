module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Schmidt, Mark Sellke, "On
   Anti-Confinement Estimates for Self-Repelling Random Walks", arXiv:2602.14497,
   https://arxiv.org/abs/2602.14497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14497.Model
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Short-Range Exponential Diffusivity Lower Bound and Odd-Interaction Ballisticity

This module formalizes the short-range anti-confinement diffusivity lower bound
(`\label{prop:short_range_prob_exponential_decay}`, and
`\label{thm:short_range}`) and the odd-interaction ballistic drift and mean-square displacement
lower bounds of Tobias Schmidt and Mark Sellke, "On
Anti-Confinement Estimates for Self-Repelling Random Walks" (`arXiv:2602.14497`), all proved under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2602_14497.nnQuadHamiltonian1D`,
  `Papers.arxiv_2602_14497.nnQuadMeasure1D`,
  `Papers.arxiv_2602_14497.spinAlignPair`,
  `Papers.arxiv_2602_14497.spinAlignBlock`: the nearest-neighbor quadratic Rademacher Gibbs
  measure `\overline{\mathbb{P}}_{\beta, T}` and spin-alignment polynomial observables on
  `{±1}^T`.
- `Papers.arxiv_2602_14497.short_range_prob_exponential_decay`: adjacent-step alignment
  probability lower bound `1 - 4 * exp (-4 * β)` under `nnQuadMeasure1D β T`.
- `Papers.arxiv_2602_14497.short_distance_probability`: uniform positive lower bound on constant
  spin alignment across contiguous blocks of length `⌊exp (4 * β)⌋₊`.
- `Papers.arxiv_2602_14497.short_range_diffusion_eventually_ge`,
  `Papers.arxiv_2602_14497.short_range_diffusion_lower_bound`: exponential-in-`α` lower bound on
  the scaled mean-square displacement `(1 / (d * T)) * E[‖x_T‖^2]`.
- `Papers.arxiv_2602_14497.odd_interaction_ballistic`: linear drift and ballistic mean-square
  displacement lower bounds for odd-degree lag-`2` interactions when `2 ≤ T`.

## Source correspondence

- `main.tex`:
  - `\label{prop:short_range_prob_exponential_decay}`: `short_range_prob_exponential_decay`.
  - `\label{prop:short_distance_probability}`: `short_distance_probability`.
  - `\label{thm:short_range}`: `short_range_diffusion_eventually_ge`,
    `short_range_diffusion_lower_bound`.
  - `\label{prop:odd_interaction}`: `odd_interaction_ballistic`.

## Formalization Notes

- `\label{prop:odd_interaction}` (`main.tex` lines 444–450): the informal statement quantifies over
  all `T ∈ ℕ`, assuming `c_{ℓ, 2} > 0` for odd `q, ℓ`. At `T = 1`, `timePairs 1` contains only
  `(0, 1)` of temporal separation `1`, so when `P.deg 1 = 0` the lag-`2` coefficient `c_{ℓ, 2}`
  never enters the Hamiltonian and `E[x_1^i] = 0` by symmetry of `ν` (likewise `‖x_T‖^2 = 0` when
  `d = 0`). The formalized theorem `odd_interaction_ballistic` incorporates the natural domain
  hypotheses `2 ≤ T` and (for the norm-square estimate) `1 ≤ d`; the `T = 1` counterexample is
  formalized in `Papers/arxiv_2602_14497/Errata.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_14497

/-! ### 1. Quadratic Nearest-Neighbor Rademacher Model and Spin-Alignment Observables -/

private lemma isCompact_support_rademacherMeasure :
    IsCompact TauCeti.Probability.rademacherMeasure.support := by
  rw [← scaledRademacherMeasure_one]
  exact isCompact_support_scaledRademacherMeasure 1

private lemma ae_rademacherPi_pm_one {ι : Type*} [Fintype ι] :
    ∀ᵐ σ ∂Measure.pi (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure),
      ∀ i, σ i = 1 ∨ σ i = -1 := by
  rw [ae_all_iff]
  intro i
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (measurePreserving_eval (μ := fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) i).map_eq

private lemma ae_gksTiltMeasure_rademacher_pm_one {ι : Type*} [Fintype ι]
    (H : (ι → ℝ) → ℝ) :
    ∀ᵐ σ ∂gksTiltMeasure (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) H,
      ∀ i, σ i = 1 ∨ σ i = -1 := by
  rw [gksTiltMeasure_def]
  exact withDensity_absolutelyContinuous _ _ ae_rademacherPi_pm_one

private lemma integral_rademacher_pair {ι : Type*} [Fintype ι] {a b : ι} (hab : a ≠ b)
    (g : ℝ → ℝ → ℝ) (hg : Measurable (Function.uncurry g)) :
    ∫ x, g (x a) (x b) ∂Measure.pi (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) =
      (1 / 4 : ℝ) * (g (-1) (-1) + g (-1) 1 + g 1 (-1) + g 1 1) := by
  let μ₀ := TauCeti.Probability.rademacherMeasure
  have hmp := TauCeti.measurePreserving_eval_pair (fun _ : ι ↦ μ₀) hab
  have hmap : (∫ x, g (x a) (x b) ∂Measure.pi (fun _ : ι ↦ μ₀)) =
      ∫ z, Function.uncurry g z ∂(μ₀.prod μ₀) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]
    rfl
  have hint : Integrable (Function.uncurry g) (μ₀.prod μ₀) := by
    rw [integrable_prod_iff hg.aestronglyMeasurable]
    exact ⟨ae_of_all _ fun u ↦ TauCeti.Probability.integrable_rademacherMeasure _,
      TauCeti.Probability.integrable_rademacherMeasure _⟩
  rw [hmap, integral_prod _ hint]
  simp only [Function.uncurry_apply_pair, μ₀, TauCeti.Probability.integral_rademacherMeasure,
    smul_eq_mul]
  ring

private lemma integrable_gksTiltMeasure_of_isCompact_support {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, IsCompact (μ i).support)
    {H F : (ι → ℝ) → ℝ} (hH : IsGKSConeFun H) (hF : IsGKSConeFun F) :
    Integrable F (gksTiltMeasure μ H) := by
  classical
  have _ : IsProbabilityMeasure (gksTiltMeasure μ H) :=
    isProbabilityMeasure_gksTiltMeasure hsupp hH
  have hR_all : ∀ i : ι, ∃ R : ℝ, 0 ≤ R ∧ (μ i) (Set.Icc (-R) R)ᶜ = 0 := fun i ↦ by
    obtain ⟨r₀, hr₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (hsupp i).isBounded
    refine ⟨max r₀ 0, le_max_right _ _, ?_⟩
    refine measure_mono_null (fun y (hy : y ∈ (Set.Icc (-max r₀ 0) (max r₀ 0))ᶜ) ↦ ?_)
      (μ i).measure_compl_support
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le] at hy
    intro hsy
    have hb := (hr₀ hsy).trans (le_max_left r₀ 0)
    rw [Real.dist_eq, sub_zero] at hb
    exact not_le_of_gt (hy (abs_le.mp hb).1) (abs_le.mp hb).2
  choose R _ hR_null using hR_all
  have hbox_pi : ∀ᵐ x ∂Measure.pi μ, x ∈ Set.univ.pi (fun i : ι ↦ Set.Icc (-R i) (R i)) := by
    rw [ae_iff]
    have hsub : {x : ι → ℝ | ¬ x ∈ Set.univ.pi (fun i ↦ Set.Icc (-R i) (R i))} ⊆
        ⋃ i : ι, Set.univ.pi (fun j ↦ if j = i then (Set.Icc (-R i) (R i))ᶜ else Set.univ) := by
      intro x hx
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      rcases hx with ⟨i, hi⟩
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
      intro j; split_ifs with hji; · subst hji; exact hi
      · trivial
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    rw [Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hR_null i])
  have hbox : ∀ᵐ x ∂gksTiltMeasure μ H, x ∈ Set.univ.pi (fun i : ι ↦ Set.Icc (-R i) (R i)) := by
    rw [gksTiltMeasure_def]
    exact withDensity_absolutelyContinuous _ _ hbox_pi
  obtain ⟨CF, hCF⟩ := hF.bddOn_pi_Icc (fun i ↦ -R i) R
  refine Integrable.of_mem_Icc (-max CF 0) (max CF 0) hF.measurable.aemeasurable ?_
  filter_upwards [hbox] with x hx
  exact abs_le.mp ((hCF x hx).trans (le_max_left _ _))

/-- One-dimensional nearest-neighbor quadratic Hamiltonian
`β ∑_{j < T - 1} (φ_j + φ_{j + 1}) ^ 2` on `Fin T → ℝ`. -/
def nnQuadHamiltonian1D (β : ℝ) (T : ℕ) (φ : Fin T → ℝ) : ℝ :=
  β * ∑ j : Fin (T - 1), (φ ⟨j.1, by omega⟩ + φ ⟨j.1 + 1, by omega⟩) ^ 2

/-- Definitional unfolding of `nnQuadHamiltonian1D`. -/
@[simp]
theorem nnQuadHamiltonian1D_apply (β : ℝ) (T : ℕ) (φ : Fin T → ℝ) :
    nnQuadHamiltonian1D β T φ =
      β * ∑ j : Fin (T - 1), (φ ⟨j.1, by omega⟩ + φ ⟨j.1 + 1, by omega⟩) ^ 2 := by
  rw [nnQuadHamiltonian1D]

/-- The one-dimensional nearest-neighbor quadratic Rademacher Gibbs measure
`\overline{\mathbb{P}}_{\beta, T}` on `Fin T → ℝ`. -/
def nnQuadMeasure1D (β : ℝ) (T : ℕ) : Measure (Fin T → ℝ) :=
  gksTiltMeasure (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)
    (nnQuadHamiltonian1D β T)

/-- Definitional unfolding of `nnQuadMeasure1D`. -/
theorem nnQuadMeasure1D_def (β : ℝ) (T : ℕ) :
    nnQuadMeasure1D β T =
      gksTiltMeasure (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)
        (nnQuadHamiltonian1D β T) := by
  rw [nnQuadMeasure1D]

/-- For `0 ≤ β`, `nnQuadHamiltonian1D β T` belongs to `IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_nnQuadHamiltonian1D {β : ℝ} (hβ : 0 ≤ β) (T : ℕ) :
    IsGKSMonomialConeFun (nnQuadHamiltonian1D β T) := by
  rw [show nnQuadHamiltonian1D β T = fun φ ↦
      β * ∑ j : Fin (T - 1), (φ ⟨j.1, by omega⟩ + φ ⟨j.1 + 1, by omega⟩) ^ 2 from rfl]
  refine isGKSMonomialConeFun_smul hβ (isGKSMonomialConeFun_sum Finset.univ fun j _ ↦ ?_)
  exact isGKSMonomialConeFun_pow
    (isGKSMonomialConeFun_add (isGKSMonomialConeFun_proj _) (isGKSMonomialConeFun_proj _)) 2

/-- For `0 ≤ β`, `nnQuadMeasure1D β T` is a probability measure. -/
theorem isProbabilityMeasure_nnQuadMeasure1D {β : ℝ} (hβ : 0 ≤ β) (T : ℕ) :
    IsProbabilityMeasure (nnQuadMeasure1D β T) := by
  rw [nnQuadMeasure1D_def]
  exact isProbabilityMeasure_gksTiltMeasure (fun _ ↦ isCompact_support_rademacherMeasure)
    (isGKSMonomialConeFun_nnQuadHamiltonian1D hβ T).isGKSConeFun

/-- Two-site spin-alignment polynomial `(1 / 2) * (1 + φ i * φ j)` on `Fin T → ℝ`, which agrees
with the indicator of `{φ | φ i = φ j}` on `{±1}^T` and belongs to `IsGKSMonomialConeFun`. -/
def spinAlignPair {T : ℕ} (i j : Fin T) (φ : Fin T → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + φ i * φ j)

/-- Definitional unfolding of `spinAlignPair`. -/
@[simp]
theorem spinAlignPair_apply {T : ℕ} (i j : Fin T) (φ : Fin T → ℝ) :
    spinAlignPair i j φ = (1 / 2 : ℝ) * (1 + φ i * φ j) := by
  rw [spinAlignPair]

/-- `spinAlignPair i j` belongs to the monomial GKS cone `IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_spinAlignPair {T : ℕ} (i j : Fin T) :
    IsGKSMonomialConeFun (spinAlignPair i j) := by
  rw [show spinAlignPair i j = fun φ : Fin T → ℝ ↦ (1 / 2 : ℝ) * (1 + φ i * φ j) from rfl]
  exact isGKSMonomialConeFun_smul (by positivity)
    (isGKSMonomialConeFun_add (isGKSMonomialConeFun_const zero_le_one)
      (isGKSMonomialConeFun_mul (isGKSMonomialConeFun_proj i) (isGKSMonomialConeFun_proj j)))

/-- On `{±1}^T`, `spinAlignPair i j φ` equals the indicator `if φ i = φ j then 1 else 0`. -/
theorem spinAlignPair_eq_ite {T : ℕ} (i j : Fin T) {φ : Fin T → ℝ}
    (hφ : ∀ r, φ r = 1 ∨ φ r = -1) :
    spinAlignPair i j φ = if φ i = φ j then 1 else 0 := by
  rcases hφ i with hi | hi <;> rcases hφ j with hj | hj <;>
    simp [spinAlignPair_apply, hi, hj] <;> norm_num

/-- Contiguous block spin-alignment polynomial
`∏_{m < L - 1} (1 / 2) * (1 + φ_{i₀ + m} * φ_{i₀ + m + 1})` on `Fin T → ℝ`, which agrees with the
indicator of constant spin on `[i₀, i₀ + L)` over `{±1}^T`. -/
def spinAlignBlock {T : ℕ} (i₀ L : ℕ) (h : i₀ + L ≤ T) (φ : Fin T → ℝ) : ℝ :=
  ∏ m : Fin (L - 1), spinAlignPair ⟨i₀ + m.1, by omega⟩ ⟨i₀ + m.1 + 1, by omega⟩ φ

/-- Definitional unfolding of `spinAlignBlock`. -/
@[simp]
theorem spinAlignBlock_apply {T : ℕ} (i₀ L : ℕ) (h : i₀ + L ≤ T) (φ : Fin T → ℝ) :
    spinAlignBlock i₀ L h φ =
      ∏ m : Fin (L - 1), spinAlignPair ⟨i₀ + m.1, by omega⟩ ⟨i₀ + m.1 + 1, by omega⟩ φ := by
  rw [spinAlignBlock]

/-- `spinAlignBlock i₀ L h` belongs to the monomial GKS cone `IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_spinAlignBlock {T : ℕ} (i₀ L : ℕ) (h : i₀ + L ≤ T) :
    IsGKSMonomialConeFun (spinAlignBlock i₀ L h) := by
  rw [show spinAlignBlock i₀ L h = fun φ : Fin T → ℝ ↦
      ∏ m : Fin (L - 1), spinAlignPair ⟨i₀ + m.1, by omega⟩ ⟨i₀ + m.1 + 1, by omega⟩ φ from rfl]
  exact isGKSMonomialConeFun_prod Finset.univ fun m _ ↦ isGKSMonomialConeFun_spinAlignPair _ _

private lemma measurableSet_blockConst {T : ℕ} (i₀ L : ℕ) :
    MeasurableSet {φ : Fin T → ℝ | ∀ (k : ℕ) (hk : k < T) (hik : i₀ ≤ k),
      k < i₀ + L → φ ⟨k, hk⟩ = φ ⟨i₀, hik.trans_lt hk⟩} := by
  have heq : {φ : Fin T → ℝ | ∀ (k : ℕ) (hk : k < T) (hik : i₀ ≤ k),
        k < i₀ + L → φ ⟨k, hk⟩ = φ ⟨i₀, hik.trans_lt hk⟩} =
      ⋂ r : Fin T, if h : i₀ ≤ r.1 ∧ r.1 < i₀ + L then
        {φ : Fin T → ℝ | φ r = φ ⟨i₀, h.1.trans_lt r.2⟩} else Set.univ := by
    ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hφ ⟨k, hk⟩
      split_ifs with hrange
      · exact hφ k hk hrange.1 hrange.2
      · trivial
    · intro hφ k hk hik hkL
      have hmem := hφ ⟨k, hk⟩
      simp only [hik, hkL, and_self, ↓reduceDIte] at hmem
      exact hmem
  rw [heq]
  refine MeasurableSet.iInter fun r ↦ ?_
  split_ifs
  · exact measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  · exact MeasurableSet.univ

/-- On `{±1}^T`, for `1 ≤ L` and `i₀ + L ≤ T`, `spinAlignBlock i₀ L h φ` equals the `{0, 1}`
indicator of the event that `φ` is constant on `[i₀, i₀ + L)`. -/
theorem spinAlignBlock_eq_indicator {T : ℕ} {i₀ L : ℕ} (hL : 1 ≤ L) (h : i₀ + L ≤ T)
    {φ : Fin T → ℝ} (hφ : ∀ r, φ r = 1 ∨ φ r = -1) :
    spinAlignBlock i₀ L h φ =
      {ψ : Fin T → ℝ | ∀ (k : ℕ) (hk : k < T) (hik : i₀ ≤ k),
        k < i₀ + L → ψ ⟨k, hk⟩ = ψ ⟨i₀, hik.trans_lt hk⟩}.indicator 1 φ := by
  rw [spinAlignBlock_apply]
  have hfactors : (∏ m : Fin (L - 1),
        spinAlignPair ⟨i₀ + m.1, by omega⟩ ⟨i₀ + m.1 + 1, by omega⟩ φ) =
      ∏ m : Fin (L - 1),
        if φ ⟨i₀ + m.1, by omega⟩ = φ ⟨i₀ + m.1 + 1, by omega⟩ then (1 : ℝ) else 0 :=
    Finset.prod_congr rfl fun m _ ↦ spinAlignPair_eq_ite _ _ hφ
  rw [hfactors]
  have hiff : (∀ m : Fin (L - 1), φ ⟨i₀ + m.1, by omega⟩ = φ ⟨i₀ + m.1 + 1, by omega⟩) ↔
      ∀ (k : ℕ) (hk : k < T) (hik : i₀ ≤ k), k < i₀ + L →
        φ ⟨k, hk⟩ = φ ⟨i₀, hik.trans_lt hk⟩ := by
    constructor
    · intro hall
      have hstep : ∀ n : ℕ, (hn : n < L) → φ ⟨i₀ + n, by omega⟩ = φ ⟨i₀, by omega⟩ := by
        intro n
        induction n with
        | zero =>
          intro _
          congr 1
        | succ n ih =>
          intro hn1
          have h1 := hall ⟨n, by omega⟩
          have h2 := ih (by omega)
          have hidx : (⟨i₀ + (n + 1), by omega⟩ : Fin T) = ⟨i₀ + n + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx, ← h1, h2]
      intro k hk hik hkL
      have hsub := hstep (k - i₀) (by omega)
      have hidx : (⟨k, hk⟩ : Fin T) = ⟨i₀ + (k - i₀), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hsub]
    · intro hconst m
      have hm_lt := m.2
      have h1 := hconst (i₀ + m.1) (by omega) (by omega) (by omega)
      have h2 := hconst (i₀ + m.1 + 1) (by omega) (by omega) (by omega)
      exact h1.trans h2.symm
  by_cases hall : ∀ m : Fin (L - 1), φ ⟨i₀ + m.1, by omega⟩ = φ ⟨i₀ + m.1 + 1, by omega⟩
  · have hmem : φ ∈ {ψ : Fin T → ℝ | ∀ (k : ℕ) (hk : k < T) (hik : i₀ ≤ k),
        k < i₀ + L → ψ ⟨k, hk⟩ = ψ ⟨i₀, hik.trans_lt hk⟩} := hiff.mp hall
    rw [Set.indicator_of_mem hmem, Pi.one_apply]
    exact Finset.prod_eq_one fun m _ ↦ by simp [hall m]
  · have hnmem : φ ∉ {ψ : Fin T → ℝ | ∀ (k : ℕ) (hk : k < T) (hik : i₀ ≤ k),
        k < i₀ + L → ψ ⟨k, hk⟩ = ψ ⟨i₀, hik.trans_lt hk⟩} :=
      fun hm ↦ hall (hiff.mpr hm)
    rw [Set.indicator_of_notMem hnmem]
    push Not at hall
    rcases hall with ⟨m, hm⟩
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])

/-! ### 2. Two-Site and Block Alignment Lower Bounds
(`\label{prop:short_range_prob_exponential_decay}` and
`\label{prop:short_distance_probability}`) -/

/-- **Adjacent-step alignment lower bound**: for `0 ≤ β` and `j + 1 < T`, adjacent steps `φ_j` and
`φ_{j + 1}` agree with probability at least `1 - 4 * exp (-4 * β)` under `nnQuadMeasure1D β T`. -/
theorem short_range_prob_exponential_decay {β : ℝ} (hβ : 0 ≤ β) {T j : ℕ} (hj : j + 1 < T) :
    1 - 4 * Real.exp (-4 * β) ≤
      (nnQuadMeasure1D β T).real {φ | φ ⟨j, by omega⟩ = φ ⟨j + 1, by omega⟩} := by
  let i₁ : Fin T := ⟨j, by omega⟩
  let i₂ : Fin T := ⟨j + 1, by omega⟩
  have hi_ne : i₁ ≠ i₂ := Fin.ne_of_val_ne (by dsimp [i₁, i₂]; omega)
  let S : Set (Fin T → ℝ) := {φ | φ i₁ = φ i₂}
  have hS_meas : MeasurableSet S :=
    measurableSet_eq_fun (measurable_pi_apply i₁) (measurable_pi_apply i₂)
  have hprob_eq : (nnQuadMeasure1D β T).real S =
      ∫ φ, spinAlignPair i₁ i₂ φ ∂nnQuadMeasure1D β T := by
    rw [← integral_indicator_one hS_meas, nnQuadMeasure1D_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_gksTiltMeasure_rademacher_pm_one (nnQuadHamiltonian1D β T)] with φ hφ
    rw [spinAlignPair_eq_ite i₁ i₂ hφ]
    by_cases hmem : φ i₁ = φ i₂
    · have hS : φ ∈ S := hmem
      simp [hS, hmem]
    · have hS : φ ∉ S := hmem
      simp [hS, hmem]
  rw [hprob_eq, nnQuadMeasure1D_def]
  let j₀ : Fin (T - 1) := ⟨j, by omega⟩
  let H_single : (Fin T → ℝ) → ℝ := fun φ ↦ β * (φ i₁ + φ i₂) ^ 2
  have hH_single : IsGKSMonomialConeFun H_single :=
    isGKSMonomialConeFun_smul hβ
      (isGKSMonomialConeFun_pow
        (isGKSMonomialConeFun_add (isGKSMonomialConeFun_proj i₁)
          (isGKSMonomialConeFun_proj i₂)) 2)
  have hdiff : IsGKSMonomialConeFun (fun φ ↦ nnQuadHamiltonian1D β T φ - H_single φ) := by
    have heq : (fun φ ↦ nnQuadHamiltonian1D β T φ - H_single φ) =
        fun φ ↦ β * ∑ m ∈ Finset.univ.erase j₀,
          (φ ⟨m.1, by omega⟩ + φ ⟨m.1 + 1, by omega⟩) ^ 2 := by
      ext φ
      simp only [nnQuadHamiltonian1D_apply, H_single]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      dsimp only [j₀, i₁, i₂]
      ring
    rw [heq]
    refine isGKSMonomialConeFun_smul hβ (isGKSMonomialConeFun_sum _ fun m _ ↦ ?_)
    exact isGKSMonomialConeFun_pow
      (isGKSMonomialConeFun_add (isGKSMonomialConeFun_proj _) (isGKSMonomialConeFun_proj _)) 2
  have hmono := gksTiltMeasure_expect_mono
    (μ := fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)
    (fun _ ↦ isCompact_support_rademacherMeasure) hH_single.isGKSConeFun hdiff.isGKSConeFun
    (isGKSMonomialConeFun_spinAlignPair i₁ i₂).isGKSConeFun
  refine le_trans ?_ hmono
  rw [integral_gksTiltMeasure]
  have hβ4 : β * 4 = 4 * β := by ring
  have hnum : (∫ x, spinAlignPair i₁ i₂ x * Real.exp (H_single x)
        ∂Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)) =
      (1 / 2 : ℝ) * Real.exp (4 * β) := by
    have h := integral_rademacher_pair (ι := Fin T) hi_ne
      (fun u v ↦ (1 / 2 : ℝ) * (1 + u * v) * Real.exp (β * (u + v) ^ 2))
      (by fun_prop)
    have hval : (1 / 4 : ℝ) *
        ((1 / 2 : ℝ) * (1 + -1 * -1) * Real.exp (β * (-1 + -1) ^ 2) +
          (1 / 2 : ℝ) * (1 + -1 * 1) * Real.exp (β * (-1 + 1) ^ 2) +
          (1 / 2 : ℝ) * (1 + 1 * -1) * Real.exp (β * (1 + -1) ^ 2) +
          (1 / 2 : ℝ) * (1 + 1 * 1) * Real.exp (β * (1 + 1) ^ 2)) =
        (1 / 2 : ℝ) * Real.exp (4 * β) := by
      norm_num [hβ4]
      ring
    simpa [spinAlignPair_apply, H_single] using h.trans hval
  have hden : (∫ y, Real.exp (H_single y)
        ∂Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)) =
      (1 / 2 : ℝ) * (Real.exp (4 * β) + 1) := by
    have h := integral_rademacher_pair (ι := Fin T) hi_ne
      (fun u v ↦ Real.exp (β * (u + v) ^ 2)) (by fun_prop)
    have hval : (1 / 4 : ℝ) *
        (Real.exp (β * (-1 + -1) ^ 2) + Real.exp (β * (-1 + 1) ^ 2) +
          Real.exp (β * (1 + -1) ^ 2) + Real.exp (β * (1 + 1) ^ 2)) =
        (1 / 2 : ℝ) * (Real.exp (4 * β) + 1) := by
      norm_num [hβ4]
      ring
    simpa [H_single] using h.trans hval
  rw [hnum, hden]
  have hexp_pos : 0 < Real.exp (4 * β) := Real.exp_pos _
  have hden_pos : 0 < (1 / 2 : ℝ) * (Real.exp (4 * β) + 1) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hexp_neg : 0 ≤ Real.exp (-4 * β) := (Real.exp_pos _).le
  have hprod : Real.exp (-4 * β) * Real.exp (4 * β) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

private lemma gksTiltMeasure_expect_prod_ge {ι κ : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, (μ i).IsNegInvariant]
    (hsupp : ∀ i, IsCompact (μ i).support) {H : (ι → ℝ) → ℝ} (hH : IsGKSConeFun H)
    (s : Finset κ) {F : κ → (ι → ℝ) → ℝ} (hF : ∀ m ∈ s, IsGKSConeFun (F m)) :
    (∏ m ∈ s, ∫ x, F m x ∂gksTiltMeasure μ H) ≤
      ∫ x, (∏ m ∈ s, F m x) ∂gksTiltMeasure μ H := by
  classical
  have _ : IsProbabilityMeasure (gksTiltMeasure μ H) :=
    isProbabilityMeasure_gksTiltMeasure hsupp hH
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have haF : IsGKSConeFun (F a) := hF a (Finset.mem_insert_self a s)
    have hsF : ∀ m ∈ s, IsGKSConeFun (F m) := fun m hm ↦ hF m (Finset.mem_insert_of_mem hm)
    have hprod_cone : IsGKSConeFun (fun x ↦ ∏ m ∈ s, F m x) := isGKSConeFun_prod s hsF
    have hmul := gksTiltMeasure_expect_mul_ge hsupp hH haF hprod_cone
    have ha_nn : 0 ≤ ∫ x, F a x ∂gksTiltMeasure μ H :=
      gksTiltMeasure_expect_nonneg hsupp hH haF
    simp_rw [Finset.prod_insert ha]
    exact (mul_le_mul_of_nonneg_left (ih hsF) ha_nn).trans hmul

/-- **Uniform block spin-alignment lower bound**: there exists an explicit universal constant
`C > 0` such that for all `β ≥ 0`, `T : ℕ`, and `i₀ : ℕ` with `i₀ + ⌊exp (4 * β)⌋₊ ≤ T`, the
probability under `nnQuadMeasure1D β T` that `φ` is constant across the block
`[i₀, i₀ + ⌊exp (4 * β)⌋₊)` is at least `C`. -/
theorem short_distance_probability :
    ∃ C > 0, ∀ {β : ℝ}, 0 ≤ β → ∀ {T i₀ : ℕ},
      i₀ + ⌊Real.exp (4 * β)⌋₊ ≤ T →
      C ≤ (nnQuadMeasure1D β T).real
        {φ | ∀ (k : ℕ) (hk : k < T) (hik : i₀ ≤ k), k < i₀ + ⌊Real.exp (4 * β)⌋₊ →
          φ ⟨k, hk⟩ = φ ⟨i₀, hik.trans_lt hk⟩} := by
  refine ⟨min ((1 / 2 : ℝ) ^ 7) (Real.exp (-8)), lt_min (by positivity) (Real.exp_pos _), ?_⟩
  intro β hβ T i₀
  set L : ℕ := ⌊Real.exp (4 * β)⌋₊
  intro hi₀
  have h1_le_exp : 1 ≤ Real.exp (4 * β) := Real.one_le_exp (by linarith)
  have hL_pos : 1 ≤ L := Nat.le_floor (by exact_mod_cast h1_le_exp)
  have hprob_eq : (nnQuadMeasure1D β T).real
        {φ | ∀ (k : ℕ) (hk : k < T) (hik : i₀ ≤ k), k < i₀ + L →
          φ ⟨k, hk⟩ = φ ⟨i₀, hik.trans_lt hk⟩} =
      ∫ φ, spinAlignBlock i₀ L hi₀ φ ∂nnQuadMeasure1D β T := by
    rw [← integral_indicator_one (measurableSet_blockConst i₀ L), nnQuadMeasure1D_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_gksTiltMeasure_rademacher_pm_one (nnQuadHamiltonian1D β T)] with φ hφ
    exact (spinAlignBlock_eq_indicator hL_pos hi₀ hφ).symm
  rw [hprob_eq]
  have hH_cone : IsGKSConeFun (nnQuadHamiltonian1D β T) :=
    (isGKSMonomialConeFun_nnQuadHamiltonian1D hβ T).isGKSConeFun
  let pairFn : Fin (L - 1) → (Fin T → ℝ) → ℝ := fun m ↦
    spinAlignPair ⟨i₀ + m.1, by have := m.2; omega⟩ ⟨i₀ + m.1 + 1, by have := m.2; omega⟩
  have hprod_ge : (∏ m : Fin (L - 1), ∫ φ, pairFn m φ ∂nnQuadMeasure1D β T) ≤
      ∫ φ, spinAlignBlock i₀ L hi₀ φ ∂nnQuadMeasure1D β T := by
    simp only [spinAlignBlock_apply, nnQuadMeasure1D_def, pairFn]
    exact gksTiltMeasure_expect_prod_ge
      (μ := fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)
      (fun _ ↦ isCompact_support_rademacherMeasure) hH_cone Finset.univ
      (fun m _ ↦ (isGKSMonomialConeFun_spinAlignPair _ _).isGKSConeFun)
  refine le_trans ?_ hprod_ge
  by_cases h8 : Real.exp (4 * β) < 8
  · have hL_lt : L < 8 := by
      by_contra hge
      push Not at hge
      have hcast : (8 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hge
      have hfloor : (L : ℝ) ≤ Real.exp (4 * β) := Nat.floor_le (Real.exp_pos _).le
      linarith
    have hfactor : ∀ m : Fin (L - 1),
        (1 / 2 : ℝ) ≤ ∫ φ, pairFn m φ ∂nnQuadMeasure1D β T := by
      intro m
      dsimp only [pairFn]
      rw [nnQuadMeasure1D_def]
      have hge_pi := gksTiltMeasure_expect_ge_pi
        (μ := fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)
        (fun _ ↦ isCompact_support_rademacherMeasure) hH_cone
        (isGKSMonomialConeFun_spinAlignPair
          ⟨i₀ + m.1, by have := m.2; omega⟩
          ⟨i₀ + m.1 + 1, by have := m.2; omega⟩).isGKSConeFun
      have hpi_val : (∫ φ, spinAlignPair
              ⟨i₀ + m.1, by have := m.2; omega⟩ ⟨i₀ + m.1 + 1, by have := m.2; omega⟩ φ
            ∂Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)) = 1 / 2 := by
        have hne : (⟨i₀ + m.1, by have := m.2; omega⟩ : Fin T) ≠
            ⟨i₀ + m.1 + 1, by have := m.2; omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have h := integral_rademacher_pair (ι := Fin T) hne
          (fun u v ↦ (1 / 2 : ℝ) * (1 + u * v)) (by fun_prop)
        simpa [spinAlignPair_apply] using h.trans (by norm_num)
      linarith
    have hprod_half : (1 / 2 : ℝ) ^ (L - 1) ≤
        ∏ m : Fin (L - 1), ∫ φ, pairFn m φ ∂nnQuadMeasure1D β T := by
      calc (1 / 2 : ℝ) ^ (L - 1)
          = ∏ _ : Fin (L - 1), (1 / 2 : ℝ) := by simp
        _ ≤ ∏ m : Fin (L - 1), ∫ φ, pairFn m φ ∂nnQuadMeasure1D β T :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun m _ ↦ hfactor m
    have hpow7 : (1 / 2 : ℝ) ^ 7 ≤ (1 / 2 : ℝ) ^ (L - 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    exact (min_le_left _ _).trans (hpow7.trans hprod_half)
  · push Not at h8
    let x : ℝ := 4 * Real.exp (-4 * β)
    have hx_pos : 0 < x := by positivity
    have hx_mul : x * Real.exp (4 * β) = 4 := by
      dsimp [x]
      rw [mul_assoc, ← Real.exp_add]
      norm_num
    have hx_half : x ≤ 1 / 2 := by nlinarith
    have hexp_1mx : Real.exp (-2 * x) ≤ 1 - x := by
      have h1 : 2 * x + 1 ≤ Real.exp (2 * x) := Real.add_one_le_exp (2 * x)
      have h2 : 1 ≤ (1 - x) * (2 * x + 1) := by nlinarith
      have h3 : 1 ≤ (1 - x) * Real.exp (2 * x) :=
        h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-2 * x)).le
      have hcancel : Real.exp (2 * x) * Real.exp (-2 * x) = 1 := by
        rw [← Real.exp_add]; simp
      calc Real.exp (-2 * x)
          = 1 * Real.exp (-2 * x) := (one_mul _).symm
        _ ≤ (1 - x) * Real.exp (2 * x) * Real.exp (-2 * x) := h4
        _ = (1 - x) * (Real.exp (2 * x) * Real.exp (-2 * x)) := by ring
        _ = 1 - x := by rw [hcancel, mul_one]
    have hfactor : ∀ m : Fin (L - 1),
        1 - x ≤ ∫ φ, pairFn m φ ∂nnQuadMeasure1D β T := by
      intro m
      have hm_lt := m.2
      have hdecay := short_range_prob_exponential_decay hβ (T := T) (j := i₀ + m.1) (by omega)
      let i₁ : Fin T := ⟨i₀ + m.1, by omega⟩
      let i₂ : Fin T := ⟨i₀ + m.1 + 1, by omega⟩
      have hS_meas : MeasurableSet {φ : Fin T → ℝ | φ i₁ = φ i₂} :=
        measurableSet_eq_fun (measurable_pi_apply i₁) (measurable_pi_apply i₂)
      have heq_int : (nnQuadMeasure1D β T).real {φ | φ i₁ = φ i₂} =
          ∫ φ, spinAlignPair i₁ i₂ φ ∂nnQuadMeasure1D β T := by
        rw [← integral_indicator_one hS_meas, nnQuadMeasure1D_def]
        refine integral_congr_ae ?_
        filter_upwards [ae_gksTiltMeasure_rademacher_pm_one (nnQuadHamiltonian1D β T)] with φ hφ
        rw [spinAlignPair_eq_ite i₁ i₂ hφ]
        by_cases hmem : φ i₁ = φ i₂
        · have hS : φ ∈ {ψ : Fin T → ℝ | ψ i₁ = ψ i₂} := hmem
          simp [hS, hmem]
        · have hS : φ ∉ {ψ : Fin T → ℝ | ψ i₁ = ψ i₂} := hmem
          simp [hS, hmem]
      simpa only [pairFn] using heq_int ▸ hdecay
    have hprod_1mx : (1 - x) ^ (L - 1) ≤
        ∏ m : Fin (L - 1), ∫ φ, pairFn m φ ∂nnQuadMeasure1D β T := by
      calc (1 - x) ^ (L - 1)
          = ∏ _ : Fin (L - 1), (1 - x) := by simp
        _ ≤ ∏ m : Fin (L - 1), ∫ φ, pairFn m φ ∂nnQuadMeasure1D β T :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun m _ ↦ hfactor m
    have hL_sub_le : ((L - 1 : ℕ) : ℝ) ≤ Real.exp (4 * β) := by
      have h1 : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
      exact h1.trans (Nat.floor_le (Real.exp_pos _).le)
    have hexp_8 : Real.exp (-8) ≤ (1 - x) ^ (L - 1) := by
      have harg : -8 ≤ ((L - 1 : ℕ) : ℝ) * (-2 * x) := by
        have hmul_le : ((L - 1 : ℕ) : ℝ) * (2 * x) ≤ Real.exp (4 * β) * (2 * x) :=
          mul_le_mul_of_nonneg_right hL_sub_le (by positivity)
        nlinarith [hx_mul]
      calc Real.exp (-8)
          ≤ Real.exp (((L - 1 : ℕ) : ℝ) * (-2 * x)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (-2 * x)) ^ (L - 1) := Real.exp_nat_mul (-2 * x) (L - 1)
        _ ≤ (1 - x) ^ (L - 1) := pow_le_pow_left₀ (Real.exp_pos _).le hexp_1mx (L - 1)
    exact (min_le_right _ _).trans (hexp_8.trans hprod_1mx)

/-! ### 3. Exponential Diffusivity Lower Bound -/

private lemma walkDisp1D_two {T : ℕ} (ψ : Fin T → ℝ) (k : ℕ) (hk : k + 2 ≤ T) :
    walkDisp1D ψ k (k + 2) = ψ ⟨k, by omega⟩ + ψ ⟨k + 1, by omega⟩ := by
  rw [walkDisp1D_apply, ← Finset.sum_filter]
  have hset : Finset.univ.filter (fun r : Fin T ↦ k ≤ (r : ℕ) ∧ (r : ℕ) < k + 2) =
      {⟨k, by omega⟩, ⟨k + 1, by omega⟩} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_pair (Fin.ne_of_val_ne (by dsimp; omega))]

private lemma nnWalkHamiltonian1D_eq_sum_fin (P : ShortRangeCoeff) (α : ℝ) (T : ℕ)
    (ψ : Fin T → ℝ) :
    nnWalkHamiltonian1D P α T ψ =
      α * ∑ j : Fin (T - 1),
        shortRangePotential1D P (ψ ⟨j.1, by omega⟩ + ψ ⟨j.1 + 1, by omega⟩) 2 := by
  rw [nnWalkHamiltonian1D_apply]
  congr 1
  symm
  refine Finset.sum_bij (fun (j : Fin (T - 1)) _ ↦
      ((⟨j.1, by omega⟩, ⟨j.1 + 2, by omega⟩) : Fin (T + 1) × Fin (T + 1))) ?_ ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_filter, mem_timePairs, Fin.lt_def]
    omega
  · intro j₁ _ j₂ _ h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Fin.ext h.1
  · intro p hp
    simp only [Finset.mem_filter, mem_timePairs, Fin.lt_def] at hp
    refine ⟨⟨(p.1 : ℕ), by omega⟩, Finset.mem_univ _, ?_⟩
    exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
  · intro j _
    dsimp only
    rw [walkDisp1D_two ψ j.1 (by omega)]

private lemma pm_one_add_even_pow {u v : ℝ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    {m : ℕ} (hm_even : Even m) (hm2 : 2 ≤ m) :
    (u + v) ^ m = (2 : ℝ) ^ (m - 2) * (u + v) ^ 2 := by
  have hpow_split : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 2) * (2 : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hm2]
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · norm_num [hpow_split]
  · simp [zero_pow (by omega : m ≠ 0)]
  · simp [zero_pow (by omega : m ≠ 0)]
  · have hneg : (-1 + -1 : ℝ) = -2 := by norm_num
    rw [hneg, hm_even.neg_pow, hpow_split]
    ring

private lemma floor_ge_half_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  by_cases hx2 : x < 2
  · have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hcast : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    linarith
  · push Not at hx2
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith

private lemma nnQuadMeasure1D_endpoint_sq_ge :
    ∃ C_prob > 0, ∀ {β : ℝ}, 0 ≤ β → ∀ {T : ℕ}, 2 * ⌊Real.exp (4 * β)⌋₊ ≤ T →
      (C_prob / 4) * (T : ℝ) * Real.exp (4 * β) ≤
        ∫ σ, (walkEndpoint1D σ) ^ 2 ∂nnQuadMeasure1D β T := by
  obtain ⟨C_prob, hC_prob, hprob_block⟩ := short_distance_probability
  refine ⟨C_prob, hC_prob, fun {β} hβ {T} hT ↦ ?_⟩
  let L : ℕ := ⌊Real.exp (4 * β)⌋₊
  have h1_exp : 1 ≤ Real.exp (4 * β) := Real.one_le_exp (by positivity)
  have hL_pos : 1 ≤ L := Nat.le_floor (by exact_mod_cast h1_exp)
  have hL_half : Real.exp (4 * β) / 2 ≤ (L : ℝ) := floor_ge_half_of_one_le h1_exp
  let M : ℕ := T / L
  let emb : Fin M → (Fin L ↪ Fin T) := fun b ↦
    ⟨fun q ↦ ⟨b.1 * L + q.1, by
        have hb : (b.1 + 1) * L ≤ (T / L) * L := Nat.mul_le_mul_right L b.2
        have hTL := Nat.div_mul_le_self T L
        have hq := q.2
        nlinarith⟩,
      fun q₁ q₂ h ↦ by
        simp only [Fin.mk.injEq] at h
        exact Fin.ext (by omega)⟩
  let B : Fin M → Finset (Fin T) := fun b ↦ Finset.univ.map (emb b)
  have hB_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M)))
      (fun b : Fin M ↦ B b ×ˢ B b) := by
    intro b₁ _ b₂ _ hb_ne
    change Disjoint (B b₁ ×ˢ B b₁) (B b₂ ×ˢ B b₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp (Finset.mem_product.mp hp₁).1 with ⟨q₁, _, hq₁⟩
    rcases Finset.mem_map.mp (Finset.mem_product.mp hp₂).1 with ⟨q₂, _, hq₂⟩
    have hval : b₁.1 * L + q₁.1 = b₂.1 * L + q₂.1 := by
      exact (congrArg Fin.val hq₁).trans (congrArg Fin.val hq₂).symm
    rcases lt_trichotomy b₁.1 b₂.1 with hlt | heq | hgt
    · have hle : (b₁.1 + 1) * L ≤ b₂.1 * L := Nat.mul_le_mul_right L hlt
      nlinarith [q₁.2]
    · exact hb_ne (Fin.ext heq)
    · have hle : (b₂.1 + 1) * L ≤ b₁.1 * L := Nat.mul_le_mul_right L hgt
      nlinarith [q₂.2]
  let S_diag : Finset (Fin T × Fin T) := Finset.univ.biUnion (fun b : Fin M ↦ B b ×ˢ B b)
  have hH_quad_cone : IsGKSConeFun (nnQuadHamiltonian1D β T) :=
    (isGKSMonomialConeFun_nnQuadHamiltonian1D hβ T).isGKSConeFun
  have hsum_blocks_le : (∑ b : Fin M, ∫ σ, (∑ r ∈ B b, σ r) ^ 2 ∂nnQuadMeasure1D β T) ≤
      ∫ σ, (walkEndpoint1D σ) ^ 2 ∂nnQuadMeasure1D β T := by
    let F_blocks : (Fin T → ℝ) → ℝ := fun σ ↦ ∑ b : Fin M, (∑ r ∈ B b, σ r) ^ 2
    let F_rem : (Fin T → ℝ) → ℝ := fun σ ↦
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ) \ S_diag, σ p.1 * σ p.2
    have hF_blocks_cone : IsGKSConeFun F_blocks :=
      (isGKSMonomialConeFun_sum Finset.univ fun b _ ↦
        isGKSMonomialConeFun_pow
          (isGKSMonomialConeFun_sum (B b) fun r _ ↦ isGKSMonomialConeFun_proj r) 2).isGKSConeFun
    have hF_rem_cone : IsGKSConeFun F_rem :=
      (isGKSMonomialConeFun_sum _ fun p _ ↦
        isGKSMonomialConeFun_mul (isGKSMonomialConeFun_proj p.1)
          (isGKSMonomialConeFun_proj p.2)).isGKSConeFun
    have hsplit_end : ∀ σ : Fin T → ℝ, (walkEndpoint1D σ) ^ 2 = F_blocks σ + F_rem σ := fun σ ↦ by
      have hfull : (walkEndpoint1D σ) ^ 2 =
          ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin T × Fin T)), σ p.1 * σ p.2 := by
        rw [walkEndpoint1D_apply, sq, Finset.sum_mul_sum, ← Finset.sum_product']
      have hdiag : F_blocks σ = ∑ p ∈ S_diag, σ p.1 * σ p.2 := by
        dsimp only [F_blocks, S_diag]
        rw [Finset.sum_biUnion hB_disj]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      have hsub_univ : S_diag ⊆ Finset.univ ×ˢ Finset.univ := fun p _ ↦
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      rw [hfull, hdiag]
      exact (Finset.sum_sdiff hsub_univ).symm |>.trans (add_comm _ _)
    rw [nnQuadMeasure1D_def]
    have hint_blocks := integrable_gksTiltMeasure_of_isCompact_support
      (fun _ ↦ isCompact_support_rademacherMeasure) hH_quad_cone hF_blocks_cone
    have hint_rem := integrable_gksTiltMeasure_of_isCompact_support
      (fun _ ↦ isCompact_support_rademacherMeasure) hH_quad_cone hF_rem_cone
    have hrem_nn := gksTiltMeasure_expect_nonneg (fun _ ↦ isCompact_support_rademacherMeasure)
      hH_quad_cone hF_rem_cone
    have hint_each : ∀ b ∈ (Finset.univ : Finset (Fin M)),
        Integrable (fun σ : Fin T → ℝ ↦ (∑ r ∈ B b, σ r) ^ 2)
          (gksTiltMeasure (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)
            (nnQuadHamiltonian1D β T)) := fun b _ ↦
      integrable_gksTiltMeasure_of_isCompact_support (fun _ ↦ isCompact_support_rademacherMeasure)
        hH_quad_cone (isGKSMonomialConeFun_pow
          (isGKSMonomialConeFun_sum (B b) fun r _ ↦ isGKSMonomialConeFun_proj r) 2).isGKSConeFun
    simp_rw [hsplit_end]
    rw [integral_add hint_blocks hint_rem,
      MeasureTheory.integral_finsetSum Finset.univ hint_each]
    linarith
  have hblock_lb : ∀ b : Fin M,
      C_prob * (L : ℝ) ^ 2 ≤ ∫ σ, (∑ r ∈ B b, σ r) ^ 2 ∂nnQuadMeasure1D β T := by
    intro b
    have hb_le_T : b.1 * L + L ≤ T := by
      have hb1 : (b.1 + 1) * L ≤ (T / L) * L := Nat.mul_le_mul_right L b.2
      nlinarith [Nat.div_mul_le_self T L]
    let S_b : Set (Fin T → ℝ) := {φ | ∀ (k : ℕ) (hk : k < T) (hik : b.1 * L ≤ k),
      k < b.1 * L + L → φ ⟨k, hk⟩ = φ ⟨b.1 * L, hik.trans_lt hk⟩}
    have hSb_meas : MeasurableSet S_b := measurableSet_blockConst (b.1 * L) L
    have _ : IsProbabilityMeasure (nnQuadMeasure1D β T) :=
      isProbabilityMeasure_nnQuadMeasure1D hβ T
    have hint_ind : Integrable (S_b.indicator fun _ ↦ (L : ℝ) ^ 2) (nnQuadMeasure1D β T) :=
      (integrable_const ((L : ℝ) ^ 2)).indicator hSb_meas
    have hint_sq : Integrable (fun σ : Fin T → ℝ ↦ (∑ r ∈ B b, σ r) ^ 2)
        (nnQuadMeasure1D β T) := by
      rw [nnQuadMeasure1D_def]
      exact integrable_gksTiltMeasure_of_isCompact_support
        (fun _ ↦ isCompact_support_rademacherMeasure) hH_quad_cone
        (isGKSMonomialConeFun_pow
          (isGKSMonomialConeFun_sum (B b) fun r _ ↦ isGKSMonomialConeFun_proj r) 2).isGKSConeFun
    have hae_le : ∀ᵐ σ ∂nnQuadMeasure1D β T,
        S_b.indicator (fun _ ↦ (L : ℝ) ^ 2) σ ≤ (∑ r ∈ B b, σ r) ^ 2 := by
      rw [nnQuadMeasure1D_def]
      filter_upwards [ae_gksTiltMeasure_rademacher_pm_one (nnQuadHamiltonian1D β T)] with σ hσ
      by_cases hmem : σ ∈ S_b
      · rw [Set.indicator_of_mem hmem]
        have hsum_eq : (∑ r ∈ B b, σ r) = (L : ℝ) * σ ⟨b.1 * L, by omega⟩ := by
          dsimp only [B]; rw [Finset.sum_map]
          have hconst : ∀ q : Fin L, σ (emb b q) = σ ⟨b.1 * L, by omega⟩ := fun q ↦ by
            have hq_lt := q.2; dsimp only [emb]
            exact hmem (b.1 * L + q.1) (by omega) (by omega) (by omega)
          simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsq1 : (σ ⟨b.1 * L, by omega⟩) ^ 2 = 1 := by
          rcases hσ ⟨b.1 * L, by omega⟩ with h1 | h1 <;> simp [h1]
        rw [hsum_eq, mul_pow, hsq1, mul_one]
      · rw [Set.indicator_of_notMem hmem]; exact sq_nonneg _
    have hint_le := integral_mono_ae hint_ind hint_sq hae_le
    rw [integral_indicator_const ((L : ℝ) ^ 2) hSb_meas, smul_eq_mul] at hint_le
    exact (mul_le_mul_of_nonneg_right (hprob_block hβ hb_le_T) (sq_nonneg _)).trans hint_le
  have hML_ge : (T : ℝ) / 2 ≤ (M : ℝ) * (L : ℝ) := by
    have hrem : T % L < L := Nat.mod_lt T (by omega)
    have hdiv : L * M + T % L = T := Nat.div_add_mod T L
    have hT_le : T ≤ 2 * (M * L) := by nlinarith
    have hT_cast : (T : ℝ) ≤ 2 * ((M : ℝ) * (L : ℝ)) := by exact_mod_cast hT_le
    linarith
  have hM_sum : (M : ℝ) * (C_prob * (L : ℝ) ^ 2) ≤
      ∑ b : Fin M, ∫ σ, (∑ r ∈ B b, σ r) ^ 2 ∂nnQuadMeasure1D β T := by
    calc (M : ℝ) * (C_prob * (L : ℝ) ^ 2)
        = ∑ _ : Fin M, (C_prob * (L : ℝ) ^ 2) := by simp
      _ ≤ ∑ b : Fin M, ∫ σ, (∑ r ∈ B b, σ r) ^ 2 ∂nnQuadMeasure1D β T :=
          Finset.sum_le_sum fun b _ ↦ hblock_lb b
  have halg : (C_prob / 4) * (T : ℝ) * Real.exp (4 * β) ≤
      (M : ℝ) * (C_prob * (L : ℝ) ^ 2) := by
    have h1 : (T : ℝ) / 2 * (Real.exp (4 * β) / 2) ≤ ((M : ℝ) * (L : ℝ)) * (L : ℝ) :=
      mul_le_mul hML_ge hL_half (by positivity) (by positivity)
    nlinarith
  exact halg.trans (hM_sum.trans hsum_blocks_le)

/-- **Eventual short-range diffusivity lower bound**: for any symmetric, compactly supported step
probability measure `ν ≠ Measure.dirac 0`, polynomial pair potential `P : ShortRangeCoeff`,
dimension `d ≥ 1`, and even degree index `1 ≤ i₀ ≤ P.deg 2` with `P.c i₀ 2 > 0`, there exist
constants `C > 0` and `a > 0` such that for every `α ≥ 1` and all sufficiently large `T`,
`C * exp (a * P.c i₀ 2 * α) ≤ (1 / (d * T)) * E[‖x_T‖^2]`. -/
theorem short_range_diffusion_eventually_ge {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [ν.IsNegInvariant] (hsupp : IsCompact ν.support) (hne : ν ≠ Measure.dirac 0)
    (P : ShortRangeCoeff) {d : ℕ} (hd : 1 ≤ d) {i₀ : ℕ} (hi₀_even : Even i₀)
    (hi₀_pos : 1 ≤ i₀) (hi₀_deg : i₀ ≤ P.deg 2) (hi₀_c : 0 < P.c i₀ 2) :
    ∃ C > 0, ∃ a > 0, ∀ α ≥ 1, ∀ᶠ T : ℕ in Filter.atTop,
      C * Real.exp (a * P.c i₀ 2 * α) ≤
        (1 / ((d : ℝ) * (T : ℝ))) *
          ∫ φ, ‖walkEndpoint φ‖ ^ 2 ∂perturbedWalkMeasure ν P α T d := by
  obtain ⟨a₀, ha₀, hwells⟩ := wells_inequality_perturbedWalk hsupp hne
  obtain ⟨C_prob, hC_prob, hquad_ge⟩ := nnQuadMeasure1D_endpoint_sq_ge
  let m : ℕ := P.q * i₀
  have hm_even : Even m := hi₀_even.mul_left P.q
  have hm2 : 2 ≤ m := by
    rcases hm_even with ⟨k, hk⟩
    have hpos : 1 ≤ m := Nat.mul_le_mul P.hq hi₀_pos
    omega
  let a : ℝ := 4 * a₀ ^ m * (2 : ℝ) ^ (m - 2)
  let C : ℝ := a₀ ^ 2 * C_prob / 4
  refine ⟨C, by positivity, a, by positivity, fun α hα ↦ ?_⟩
  have hα0 : 0 ≤ α := by linarith
  let β : ℝ := α * P.c i₀ 2 * (a₀ ^ m * (2 : ℝ) ^ (m - 2))
  have hβ : 0 ≤ β := by positivity
  have h4β : 4 * β = a * P.c i₀ 2 * α := by dsimp [β, a]; ring
  let L : ℕ := ⌊Real.exp (4 * β)⌋₊
  have h1_exp : 1 ≤ Real.exp (4 * β) := Real.one_le_exp (by positivity)
  have hL_pos : 1 ≤ L := Nat.le_floor (by exact_mod_cast h1_exp)
  rw [Filter.eventually_atTop]
  refine ⟨2 * L, fun T hT ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have hT1 : 1 ≤ T := by omega
    exact_mod_cast hT1
  have h1d := oneDim_suffices hsupp P hα0 T d
  have hw := hwells P hα0 T
  have hnn := perturbedWalk_ge_nnWalk1D (isCompact_support_scaledRademacherMeasure a₀) P hα0
    (T := T) (isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2).isGKSConeFun
  have hresc : ∫ ψ, (walkEndpoint1D ψ) ^ 2 ∂nnWalkMeasure1D (scaledRademacherMeasure a₀) P α T =
      a₀ ^ 2 * ∫ σ, (walkEndpoint1D σ) ^ 2
        ∂gksTiltMeasure (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)
          (fun σ ↦ nnWalkHamiltonian1D P α T (fun r ↦ a₀ * σ r)) := by
    rw [nnWalkMeasure1D_def, integral_gksTiltMeasure_scaledRademacher a₀
      (isGKSMonomialConeFun_nnWalkHamiltonian1D P hα0 T).measurable
      (isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2).measurable]
    have hscale_end : ∀ σ : Fin T → ℝ,
        (walkEndpoint1D (fun r ↦ a₀ * σ r)) ^ 2 = a₀ ^ 2 * (walkEndpoint1D σ) ^ 2 := fun σ ↦ by
      simp only [walkEndpoint1D_apply, ← Finset.mul_sum]; ring
    simp_rw [hscale_end]
    exact integral_const_mul _ _
  let H_deg : (Fin T → ℝ) → ℝ := fun σ ↦
    α * ∑ j : Fin (T - 1), P.c i₀ 2 * (a₀ * σ ⟨j.1, by omega⟩ + a₀ * σ ⟨j.1 + 1, by omega⟩) ^ m
  have hH_deg_cone : IsGKSMonomialConeFun H_deg := by
    refine isGKSMonomialConeFun_smul hα0 (isGKSMonomialConeFun_sum Finset.univ fun j _ ↦ ?_)
    refine isGKSMonomialConeFun_smul hi₀_c.le (isGKSMonomialConeFun_pow ?_ m)
    exact isGKSMonomialConeFun_add
      (isGKSMonomialConeFun_smul ha₀.le (isGKSMonomialConeFun_proj _))
      (isGKSMonomialConeFun_smul ha₀.le (isGKSMonomialConeFun_proj _))
  have hH_diff_cone : IsGKSMonomialConeFun
      (fun σ ↦ nnWalkHamiltonian1D P α T (fun r ↦ a₀ * σ r) - H_deg σ) := by
    have heq : (fun σ ↦ nnWalkHamiltonian1D P α T (fun r ↦ a₀ * σ r) - H_deg σ) =
        fun σ ↦ α * ∑ j : Fin (T - 1), ∑ i ∈ (Finset.Icc 1 (P.deg 2)).erase i₀,
          P.c i 2 * (a₀ * σ ⟨j.1, by omega⟩ + a₀ * σ ⟨j.1 + 1, by omega⟩) ^ (P.q * i) := by
      ext σ
      rw [nnWalkHamiltonian1D_eq_sum_fin]
      dsimp only [H_deg, m]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [shortRangePotential1D_apply,
        ← Finset.add_sum_erase (Finset.Icc 1 (P.deg 2)) _ (Finset.mem_Icc.mpr ⟨hi₀_pos, hi₀_deg⟩)]
      ring
    rw [heq]
    refine isGKSMonomialConeFun_smul hα0 (isGKSMonomialConeFun_sum Finset.univ fun j _ ↦ ?_)
    refine isGKSMonomialConeFun_sum _ fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi) with ⟨hi1, hi2⟩
    refine isGKSMonomialConeFun_smul (P.hc_nonneg 2 i (by omega) hi1 hi2)
      (isGKSMonomialConeFun_pow ?_ (P.q * i))
    exact isGKSMonomialConeFun_add
      (isGKSMonomialConeFun_smul ha₀.le (isGKSMonomialConeFun_proj _))
      (isGKSMonomialConeFun_smul ha₀.le (isGKSMonomialConeFun_proj _))
  have hmono_deg := gksTiltMeasure_expect_mono
    (μ := fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)
    (fun _ ↦ isCompact_support_rademacherMeasure) hH_deg_cone.isGKSConeFun hH_diff_cone.isGKSConeFun
    (isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2).isGKSConeFun
  have hquad_eq : ∫ σ, (walkEndpoint1D σ) ^ 2
        ∂gksTiltMeasure (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure) H_deg =
      ∫ σ, (walkEndpoint1D σ) ^ 2 ∂nnQuadMeasure1D β T := by
    rw [nnQuadMeasure1D_def, integral_gksTiltMeasure, integral_gksTiltMeasure]
    have hae_H : ∀ᵐ σ ∂Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure),
        H_deg σ = nnQuadHamiltonian1D β T σ := by
      filter_upwards [ae_rademacherPi_pm_one (ι := Fin T)] with σ hσ
      simp only [H_deg, nnQuadHamiltonian1D_apply, β, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfactor : (a₀ * σ ⟨j.1, by omega⟩ + a₀ * σ ⟨j.1 + 1, by omega⟩) ^ m =
          a₀ ^ m * (σ ⟨j.1, by omega⟩ + σ ⟨j.1 + 1, by omega⟩) ^ m := by
        rw [← mul_add, mul_pow]
      rw [hfactor, pm_one_add_even_pow (hσ _) (hσ _) hm_even hm2]
      ring
    have hnum_eq : (∫ x, (walkEndpoint1D x) ^ 2 * Real.exp (H_deg x)
          ∂Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)) =
        ∫ x, (walkEndpoint1D x) ^ 2 * Real.exp (nnQuadHamiltonian1D β T x)
          ∂Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure) := by
      refine integral_congr_ae ?_; filter_upwards [hae_H] with σ hσ using by rw [hσ]
    have hden_eq : (∫ y, Real.exp (H_deg y)
          ∂Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)) =
        ∫ y, Real.exp (nnQuadHamiltonian1D β T y)
          ∂Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure) := by
      refine integral_congr_ae ?_; filter_upwards [hae_H] with σ hσ using by rw [hσ]
    rw [hnum_eq, hden_eq]
  have hquad_total := hquad_ge hβ hT
  have h1d_total : C * (T : ℝ) * Real.exp (a * P.c i₀ 2 * α) ≤
      ∫ φ, (walkEndpoint1D φ) ^ 2 ∂perturbedWalkMeasure1D ν P α T := by
    have hchain : a₀ ^ 2 * ∫ σ, (walkEndpoint1D σ) ^ 2 ∂nnQuadMeasure1D β T ≤
        ∫ φ, (walkEndpoint1D φ) ^ 2 ∂perturbedWalkMeasure1D ν P α T := by
      rw [← hquad_eq]
      exact (mul_le_mul_of_nonneg_left hmono_deg (sq_nonneg a₀)).trans
        (hresc.symm.le.trans (hnn.trans hw))
    have hscale : C * (T : ℝ) * Real.exp (a * P.c i₀ 2 * α) ≤
        a₀ ^ 2 * ∫ σ, (walkEndpoint1D σ) ^ 2 ∂nnQuadMeasure1D β T := by
      rw [← h4β]
      have hmul := mul_le_mul_of_nonneg_left hquad_total (sq_nonneg a₀)
      dsimp only [C]; linarith
    exact hscale.trans hchain
  have hd_total : (d : ℝ) * (C * (T : ℝ) * Real.exp (a * P.c i₀ 2 * α)) ≤
      ∫ φ, ‖walkEndpoint φ‖ ^ 2 ∂perturbedWalkMeasure ν P α T d :=
    (mul_le_mul_of_nonneg_left h1d_total hd_pos.le).trans h1d
  have hdT_pos : 0 < (d : ℝ) * (T : ℝ) := mul_pos hd_pos hT_pos
  have hdiv_step := mul_le_mul_of_nonneg_left hd_total (one_div_nonneg.mpr hdT_pos.le)
  have hcancel : (1 / ((d : ℝ) * (T : ℝ))) *
      ((d : ℝ) * (C * (T : ℝ) * Real.exp (a * P.c i₀ 2 * α))) =
      C * Real.exp (a * P.c i₀ 2 * α) := by
    field_simp [hd_pos.ne', hT_pos.ne']
  exact hcancel ▸ hdiv_step

/-- **Short-range asymptotic diffusivity lower bound**: for any symmetric, compactly supported step
probability measure `ν ≠ Measure.dirac 0`, polynomial pair potential `P : ShortRangeCoeff`,
dimension `d ≥ 1`, and even degree index `1 ≤ i₀ ≤ P.deg 2` with `P.c i₀ 2 > 0`, there exist
constants `C > 0` and `a > 0` such that for all `α ≥ 1`, the `EReal`-valued `limsup` as `T → ∞` of
`(1 / (d * T)) * E[‖x_T‖^2]` is at least `C * exp (a * P.c i₀ 2 * α)`. -/
theorem short_range_diffusion_lower_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [ν.IsNegInvariant] (hsupp : IsCompact ν.support) (hne : ν ≠ Measure.dirac 0)
    (P : ShortRangeCoeff) {d : ℕ} (hd : 1 ≤ d) {i₀ : ℕ} (hi₀_even : Even i₀)
    (hi₀_pos : 1 ≤ i₀) (hi₀_deg : i₀ ≤ P.deg 2) (hi₀_c : 0 < P.c i₀ 2) :
    ∃ C > 0, ∃ a > 0, ∀ α ≥ 1,
      ((C * Real.exp (a * P.c i₀ 2 * α) : ℝ) : EReal) ≤
        Filter.limsup
          (fun T : ℕ ↦
            (((1 / ((d : ℝ) * (T : ℝ))) *
                ∫ φ, ‖walkEndpoint φ‖ ^ 2 ∂perturbedWalkMeasure ν P α T d : ℝ) : EReal))
          Filter.atTop := by
  obtain ⟨C, hC, a, ha, hev⟩ :=
    short_range_diffusion_eventually_ge hsupp hne P hd hi₀_even hi₀_pos hi₀_deg hi₀_c
  refine ⟨C, hC, a, ha, fun α hα ↦ ?_⟩
  refine Filter.le_limsup_of_frequently_le ?_
  exact ((hev α hα).mono fun T hT ↦ EReal.coe_le_coe_iff.mpr hT).frequently

/-! ### 4. Odd-Interaction Ballisticity -/

private lemma isGKSMonomialConeFun_add_pow_sub_pow {ι : Type*} {A B : (ι → ℝ) → ℝ}
    (hA : IsGKSMonomialConeFun A) (hB : IsGKSMonomialConeFun B) (n : ℕ) :
    IsGKSMonomialConeFun (fun x : ι → ℝ ↦ (A x + B x) ^ n - A x ^ n) := by
  induction n with
  | zero =>
    have h0 : (fun x : ι → ℝ ↦ (A x + B x) ^ 0 - A x ^ 0) = fun _ ↦ 0 := by ext; simp
    rw [h0]
    exact isGKSMonomialConeFun_zero
  | succ n ih =>
    have hsplit : (fun x : ι → ℝ ↦ (A x + B x) ^ (n + 1) - A x ^ (n + 1)) =
        fun x ↦ ((A x + B x) ^ n - A x ^ n) * (A x + B x) + A x ^ n * B x := by
      ext x; ring
    rw [hsplit]
    exact isGKSMonomialConeFun_add
      (isGKSMonomialConeFun_mul ih (isGKSMonomialConeFun_add hA hB))
      (isGKSMonomialConeFun_mul (isGKSMonomialConeFun_pow hA n) hB)

private lemma scaledRademacher_odd_step_ge (P : ShortRangeCoeff) (hq_odd : Odd P.q) {ℓ : ℕ}
    (hℓ_odd : Odd ℓ) (hℓ_pos : 1 ≤ ℓ) (hℓ_deg : ℓ ≤ P.deg 2) (hℓ_c : 0 < P.c ℓ 2)
    {α a₀ : ℝ} (hα : 0 < α) (ha₀ : 0 < a₀) {T d : ℕ} (hT : 2 ≤ T) (r : Fin T) (p : Fin d) :
    let m := P.q * ℓ
    let κ := α * P.c ℓ 2 * a₀ ^ m * (2 : ℝ) ^ m
    a₀ * ((Real.exp κ - Real.exp (-κ)) / (Real.exp κ + 2 + Real.exp (-κ))) ≤
      ∫ ψ, ψ (r, p) ∂gksTiltMeasure (fun _ : Fin T × Fin d ↦ scaledRademacherMeasure a₀)
        (shortRangeHamiltonian P α T d) := by
  let m : ℕ := P.q * ℓ
  have hm_odd : Odd m := hq_odd.mul hℓ_odd
  have hm_pos : 1 ≤ m := Nat.mul_le_mul P.hq hℓ_pos
  let γ : ℝ := α * P.c ℓ 2 * a₀ ^ m
  let κ : ℝ := γ * (2 : ℝ) ^ m
  let c : ℝ := a₀ * ((Real.exp κ - Real.exp (-κ)) / (Real.exp κ + 2 + Real.exp (-κ)))
  change c ≤ _
  let k : ℕ := if r.1 + 1 < T then r.1 else r.1 - 1
  have hk2 : k + 2 ≤ T := by dsimp only [k]; split_ifs <;> omega
  let r₁ : Fin T := ⟨k, by omega⟩
  let r₂ : Fin T := ⟨k + 1, by omega⟩
  have hr_cases : r = r₁ ∨ r = r₂ := by
    have hr_lt := r.2; dsimp only [r₁, r₂, k]
    split_ifs with hlt
    · left; exact Fin.ext rfl
    · right; exact Fin.ext (by dsimp; omega)
  let p₀ : Fin (T + 1) × Fin (T + 1) := (⟨k, by omega⟩, ⟨k + 2, by omega⟩)
  have hp₀_mem : p₀ ∈ timePairs T := by rw [mem_timePairs, Fin.lt_def]; dsimp [p₀]; omega
  let H_single : (Fin T × Fin d → ℝ) → ℝ := fun φ ↦
    α * (P.c ℓ 2 * (φ (r₁, p) + φ (r₂, p)) ^ m)
  have hH_single_cone : IsGKSMonomialConeFun H_single :=
    isGKSMonomialConeFun_smul hα.le
      (isGKSMonomialConeFun_smul hℓ_c.le
        (isGKSMonomialConeFun_pow
          (isGKSMonomialConeFun_add (isGKSMonomialConeFun_proj (r₁, p))
            (isGKSMonomialConeFun_proj (r₂, p))) m))
  have hdisp_p₀ : ∀ φ : Fin T × Fin d → ℝ,
      walkDisp φ p₀.1 p₀.2 p = φ (r₁, p) + φ (r₂, p) := fun φ ↦ by
    have h1d : walkDisp φ p₀.1 p₀.2 p = walkDisp1D (fun s ↦ φ (s, p)) k (k + 2) := by
      simp [walkDisp_apply, walkDisp1D_apply, p₀]
    rw [h1d, walkDisp1D_two (fun s ↦ φ (s, p)) k hk2]
  have hH_diff_cone : IsGKSMonomialConeFun
      (fun φ ↦ shortRangeHamiltonian P α T d φ - H_single φ) := by
    let A : (Fin T × Fin d → ℝ) → ℝ := fun φ ↦ (walkDisp φ p₀.1 p₀.2 p) ^ P.q
    let B : (Fin T × Fin d → ℝ) → ℝ := fun φ ↦
      ∑ q_idx ∈ Finset.univ.erase p, (walkDisp φ p₀.1 p₀.2 q_idx) ^ P.q
    have hA_cone : IsGKSMonomialConeFun A :=
      isGKSMonomialConeFun_pow (isGKSMonomialConeFun_walkDisp_coord p₀.1 p₀.2 p) P.q
    have hB_cone : IsGKSMonomialConeFun B :=
      isGKSMonomialConeFun_sum _ fun q_idx _ ↦
        isGKSMonomialConeFun_pow (isGKSMonomialConeFun_walkDisp_coord p₀.1 p₀.2 q_idx) P.q
    have heq_diff : (fun φ ↦ shortRangeHamiltonian P α T d φ - H_single φ) =
        fun φ ↦
          α * (∑ u ∈ (timePairs T).erase p₀,
            shortRangePotential P (walkDisp φ u.1 u.2) ((u.2 : ℕ) - (u.1 : ℕ))) +
          α * (∑ i ∈ (Finset.Icc 1 (P.deg 2)).erase ℓ,
            P.c i 2 * (∑ q_idx : Fin d, (walkDisp φ p₀.1 p₀.2 q_idx) ^ P.q) ^ i) +
          (α * P.c ℓ 2) * ((A φ + B φ) ^ ℓ - A φ ^ ℓ) := by
      ext φ; dsimp only [H_single]
      rw [shortRangeHamiltonian_apply, ← Finset.add_sum_erase (timePairs T) _ hp₀_mem]
      have hlag2 : ((p₀.2 : ℕ) - (p₀.1 : ℕ)) = 2 := by dsimp [p₀]; omega
      rw [hlag2, shortRangePotential_apply,
        ← Finset.add_sum_erase (Finset.Icc 1 (P.deg 2)) _ (Finset.mem_Icc.mpr ⟨hℓ_pos, hℓ_deg⟩)]
      have hAB : (∑ q_idx : Fin d, (walkDisp φ p₀.1 p₀.2 q_idx) ^ P.q) = A φ + B φ :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)).symm
      have hAm : A φ ^ ℓ = (φ (r₁, p) + φ (r₂, p)) ^ m := by
        dsimp only [A, m]; rw [← pow_mul, hdisp_p₀ φ]
      rw [hAB, ← hAm]; ring
    rw [heq_diff]
    refine isGKSMonomialConeFun_add (isGKSMonomialConeFun_add ?_ ?_) ?_
    · refine isGKSMonomialConeFun_smul hα.le (isGKSMonomialConeFun_sum _ fun u hu ↦ ?_)
      have hlt : (u.1 : ℕ) < (u.2 : ℕ) :=
        Fin.lt_def.mp (mem_timePairs.mp (Finset.mem_of_mem_erase hu))
      have ht : 1 ≤ (u.2 : ℕ) - (u.1 : ℕ) := Nat.le_sub_of_add_le' hlt
      simp_rw [shortRangePotential_apply]
      refine isGKSMonomialConeFun_sum _ fun i hi ↦ ?_
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
      refine isGKSMonomialConeFun_smul (P.hc_nonneg _ _ ht hi1 hi2)
        (isGKSMonomialConeFun_pow (isGKSMonomialConeFun_sum Finset.univ fun q_idx _ ↦ ?_) i)
      exact isGKSMonomialConeFun_pow (isGKSMonomialConeFun_walkDisp_coord u.1 u.2 q_idx) P.q
    · refine isGKSMonomialConeFun_smul hα.le (isGKSMonomialConeFun_sum _ fun i hi ↦ ?_)
      rcases Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi) with ⟨hi1, hi2⟩
      refine isGKSMonomialConeFun_smul (P.hc_nonneg 2 i (by omega) hi1 hi2)
        (isGKSMonomialConeFun_pow (isGKSMonomialConeFun_sum Finset.univ fun q_idx _ ↦ ?_) i)
      exact isGKSMonomialConeFun_pow (isGKSMonomialConeFun_walkDisp_coord p₀.1 p₀.2 q_idx) P.q
    · exact isGKSMonomialConeFun_smul (by positivity)
        (isGKSMonomialConeFun_add_pow_sub_pow hA_cone hB_cone ℓ)
  have hmono := gksTiltMeasure_expect_mono
    (μ := fun _ : Fin T × Fin d ↦ scaledRademacherMeasure a₀)
    (fun _ ↦ isCompact_support_scaledRademacherMeasure a₀)
    hH_single_cone.isGKSConeFun hH_diff_cone.isGKSConeFun
    (isGKSMonomialConeFun_proj (r, p)).isGKSConeFun
  have hval_single : ∫ ψ, ψ (r, p) ∂gksTiltMeasure
        (fun _ : Fin T × Fin d ↦ scaledRademacherMeasure a₀) H_single = c := by
    rw [integral_gksTiltMeasure_scaledRademacher a₀ hH_single_cone.measurable
      (measurable_pi_apply (r, p)), integral_gksTiltMeasure]
    have hH_resc : ∀ σ : Fin T × Fin d → ℝ,
        H_single (fun idx ↦ a₀ * σ idx) = γ * (σ (r₁, p) + σ (r₂, p)) ^ m := fun σ ↦ by
      dsimp only [H_single, γ]; rw [← mul_add, mul_pow]; ring
    simp only [hH_resc]
    have hpair_ne : (r₁, p) ≠ (r₂, p) := fun h ↦ by
      have hv := congrArg (fun q : Fin T × Fin d ↦ q.1.1) h; dsimp [r₁, r₂] at hv; omega
    have h0m : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
    have hneg2m : (-2 : ℝ) ^ m = -((2 : ℝ) ^ m) := hm_odd.neg_pow 2
    have hc1 : (-1 + -1 : ℝ) = -2 := by norm_num
    have hc2 : (-1 + 1 : ℝ) = 0 := by norm_num
    have hc3 : (1 + -1 : ℝ) = 0 := by norm_num
    have hc4 : (1 + 1 : ℝ) = 2 := by norm_num
    have hden : (∫ y, Real.exp (γ * (y (r₁, p) + y (r₂, p)) ^ m)
          ∂Measure.pi (fun _ : Fin T × Fin d ↦ TauCeti.Probability.rademacherMeasure)) =
        (1 / 4 : ℝ) * (Real.exp κ + 2 + Real.exp (-κ)) := by
      have h := integral_rademacher_pair (ι := Fin T × Fin d) hpair_ne
        (fun u v ↦ Real.exp (γ * (u + v) ^ m)) (by fun_prop)
      refine h.trans ?_
      rw [hc1, hc2, hc3, hc4, h0m, hneg2m]
      simp only [mul_zero, Real.exp_zero, mul_neg]; dsimp only [κ]; ring
    have hnum : (∫ x, a₀ * x (r, p) * Real.exp (γ * (x (r₁, p) + x (r₂, p)) ^ m)
          ∂Measure.pi (fun _ : Fin T × Fin d ↦ TauCeti.Probability.rademacherMeasure)) =
        (1 / 4 : ℝ) * (a₀ * (Real.exp κ - Real.exp (-κ))) := by
      rcases hr_cases with hr1 | hr2
      · simp only [hr1]
        have h := integral_rademacher_pair (ι := Fin T × Fin d) hpair_ne
          (fun u v ↦ a₀ * u * Real.exp (γ * (u + v) ^ m)) (by fun_prop)
        refine h.trans ?_
        rw [hc1, hc2, hc3, hc4, h0m, hneg2m]
        simp only [mul_zero, Real.exp_zero, mul_neg]; dsimp only [κ]; ring
      · simp only [hr2]
        have h := integral_rademacher_pair (ι := Fin T × Fin d) hpair_ne
          (fun u v ↦ a₀ * v * Real.exp (γ * (u + v) ^ m)) (by fun_prop)
        refine h.trans ?_
        rw [hc1, hc2, hc3, hc4, h0m, hneg2m]
        simp only [mul_zero, Real.exp_zero, mul_neg]; dsimp only [κ]; ring
    rw [hnum, hden]
    have hden_pos : 0 < Real.exp κ + 2 + Real.exp (-κ) := by positivity
    dsimp only [c]; field_simp [hden_pos.ne']
  exact hval_single ▸ hmono

/-- **Ballisticity under odd lag-`2` interactions**: for any symmetric, compactly supported step
probability measure `ν ≠ Measure.dirac 0`, polynomial pair potential `P : ShortRangeCoeff` with odd
coordinate exponent `P.q`, odd degree index `1 ≤ ℓ ≤ P.deg 2` satisfying `P.c ℓ 2 > 0`, and
coupling `α > 0`, there exists a constant `c > 0` (independent of `T` and `d`) such that for every
`T ≥ 2` and `d : ℕ`:
1. every coordinate `p : Fin d` has linear drift `c * T ≤ E[x_T^p]`; and
2. whenever `1 ≤ d`, the walk is ballistic: `(c * T) ^ 2 ≤ E[‖x_T‖^2]`. -/
theorem odd_interaction_ballistic {ν : Measure ℝ} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hsupp : IsCompact ν.support) (hne : ν ≠ Measure.dirac 0) (P : ShortRangeCoeff)
    (hq_odd : Odd P.q) {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ_pos : 1 ≤ ℓ) (hℓ_deg : ℓ ≤ P.deg 2)
    (hℓ_c : 0 < P.c ℓ 2) {α : ℝ} (hα : 0 < α) :
    ∃ c > 0, ∀ {T d : ℕ}, 2 ≤ T →
      (∀ p : Fin d,
        c * (T : ℝ) ≤ ∫ φ, walkEndpoint φ p ∂perturbedWalkMeasure ν P α T d) ∧
      (1 ≤ d →
        (c * (T : ℝ)) ^ 2 ≤ ∫ φ, ‖walkEndpoint φ‖ ^ 2 ∂perturbedWalkMeasure ν P α T d) := by
  obtain ⟨a₀, ha₀, hwells⟩ := wells_gksTiltMeasure_ge hsupp hne
  let m : ℕ := P.q * ℓ
  let κ : ℝ := α * P.c ℓ 2 * a₀ ^ m * (2 : ℝ) ^ m
  have hκ_pos : 0 < κ := by positivity
  have hexp_diff_pos : 0 < Real.exp κ - Real.exp (-κ) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  let c : ℝ := a₀ * ((Real.exp κ - Real.exp (-κ)) / (Real.exp κ + 2 + Real.exp (-κ)))
  refine ⟨c, by positivity, fun {T d} hT ↦ ?_⟩
  have hH_full_cone : IsGKSConeFun (shortRangeHamiltonian P α T d) :=
    (isGKSMonomialConeFun_shortRangeHamiltonian P hα.le T d).isGKSConeFun
  have hstep_lb : ∀ (r : Fin T) (p : Fin d),
      c ≤ ∫ φ, φ (r, p) ∂perturbedWalkMeasure ν P α T d := by
    intro r p
    have hw : ∫ ψ, ψ (r, p) ∂gksTiltMeasure
          (fun _ : Fin T × Fin d ↦ scaledRademacherMeasure a₀)
          (shortRangeHamiltonian P α T d) ≤
        ∫ φ, φ (r, p) ∂perturbedWalkMeasure ν P α T d := by
      rw [perturbedWalkMeasure_def]
      exact hwells (isGKSMonomialConeFun_shortRangeHamiltonian P hα.le T d)
        (isGKSMonomialConeFun_proj (r, p))
    exact (scaledRademacher_odd_step_ge P hq_odd hℓ_odd hℓ_pos hℓ_deg hℓ_c hα ha₀ hT r p).trans hw
  have hdrift : ∀ p : Fin d,
      c * (T : ℝ) ≤ ∫ φ, walkEndpoint φ p ∂perturbedWalkMeasure ν P α T d := by
    intro p
    simp_rw [walkEndpoint_apply]
    have hint_step : ∀ r ∈ (Finset.univ : Finset (Fin T)),
        Integrable (fun φ : Fin T × Fin d → ℝ ↦ φ (r, p)) (perturbedWalkMeasure ν P α T d) := by
      intro r _
      rw [perturbedWalkMeasure_def]
      exact integrable_gksTiltMeasure_of_isCompact_support (fun _ ↦ hsupp) hH_full_cone
        (isGKSMonomialConeFun_proj (r, p)).isGKSConeFun
    rw [MeasureTheory.integral_finsetSum Finset.univ hint_step]
    calc c * (T : ℝ)
        = ∑ _ : Fin T, c := by simp [mul_comm]
      _ ≤ ∑ r : Fin T, ∫ φ, φ (r, p) ∂perturbedWalkMeasure ν P α T d :=
          Finset.sum_le_sum fun r _ ↦ hstep_lb r p
  refine ⟨hdrift, fun hd ↦ ?_⟩
  let p_first : Fin d := ⟨0, hd⟩
  have hlin := hdrift p_first
  have hsq_le : (c * (T : ℝ)) ^ 2 ≤
      (∫ φ, walkEndpoint φ p_first ∂perturbedWalkMeasure ν P α T d) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlin 2
  have hcoord_cone : IsGKSConeFun (fun φ : Fin T × Fin d → ℝ ↦ walkEndpoint φ p_first) := by
    rw [show (fun φ : Fin T × Fin d → ℝ ↦ walkEndpoint φ p_first) =
        fun φ ↦ ∑ r : Fin T, φ (r, p_first) from funext fun φ ↦ walkEndpoint_apply φ p_first]
    exact (isGKSMonomialConeFun_sum Finset.univ fun r _ ↦
      isGKSMonomialConeFun_proj (r, p_first)).isGKSConeFun
  have hcov := perturbedWalk_gks_cov hsupp P hα.le (T := T) (d := d) hcoord_cone hcoord_cone
  have hcov_sq : (∫ φ, walkEndpoint φ p_first ∂perturbedWalkMeasure ν P α T d) ^ 2 ≤
      ∫ φ, (walkEndpoint φ p_first) ^ 2 ∂perturbedWalkMeasure ν P α T d := by
    simpa only [sq] using hcov
  have hint_coord_sq : Integrable (fun φ : Fin T × Fin d → ℝ ↦ (walkEndpoint φ p_first) ^ 2)
      (perturbedWalkMeasure ν P α T d) := by
    rw [perturbedWalkMeasure_def]
    exact integrable_gksTiltMeasure_of_isCompact_support (fun _ ↦ hsupp) hH_full_cone
      (isGKSConeFun_pow hcoord_cone 2)
  have hint_norm_sq : Integrable (fun φ : Fin T × Fin d → ℝ ↦ ‖walkEndpoint φ‖ ^ 2)
      (perturbedWalkMeasure ν P α T d) := by
    rw [perturbedWalkMeasure_def]
    exact integrable_gksTiltMeasure_of_isCompact_support (fun _ ↦ hsupp) hH_full_cone
      (isGKSMonomialConeFun_walkEndpoint_norm_sq (T := T) (d := d)).isGKSConeFun
  have hnorm_ge : ∫ φ, (walkEndpoint φ p_first) ^ 2 ∂perturbedWalkMeasure ν P α T d ≤
      ∫ φ, ‖walkEndpoint φ‖ ^ 2 ∂perturbedWalkMeasure ν P α T d := by
    refine integral_mono hint_coord_sq hint_norm_sq fun φ ↦ ?_
    dsimp only
    rw [walkEndpoint_norm_sq, walkEndpoint_apply]
    exact Finset.single_le_sum (f := fun q_idx : Fin d ↦ (∑ r : Fin T, φ (r, q_idx)) ^ 2)
      (fun q_idx _ ↦ sq_nonneg _) (Finset.mem_univ p_first)
  exact hsq_le.trans (hcov_sq.trans hnorm_ge)

end Papers.arxiv_2602_14497
