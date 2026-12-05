module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Joye, Marco Merkli, "The contact
   temperature of arbitrary quantum states", arXiv:2606.31969 (v1),
   https://arxiv.org/abs/2606.31969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AnalyticImplicit
public import Papers.arxiv_2606_31969.HeatFlowMonotonicity

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Contact Temperature of Arbitrary Quantum States

This module formalizes the existence, uniqueness, continuity, real analyticity, and constant-
temperature simplex geometry of the contact temperature $\beta_{\mathrm{c}}(\rho)$ in Section 3
of Joye and Merkli, *The contact
temperature of arbitrary quantum states* (`arXiv:2606.31969v1`):

- Open probability simplex $\mathrm{openSimplex}\ d$, positive/negative/nonzero zero-flow regions,
  and affine coordinate chart `simplexChart` on `openSimplexCoords d`.
- Global existence, uniqueness, and sign equivalences of $\beta_{\mathrm{c}}(p) \in \mathbb{R}$
  solving $\bar Q_{\mathrm{A}}(\beta_{\mathrm{c}}) = 0$ for every non-extremal state.
- Continuity of $\beta_{\mathrm{c}}$ across all non-extremal population vectors and real analyticity
  on the open positive orthant and open simplex away from $\bar Q_{\mathrm{A}}(0) = 0$ via the
  scalar real-analytic implicit function theorem (`\label{thm2}`(i), `\label{thmQbar}`(1)).
- System Gibbs fixed-point identity $\beta_{\mathrm{c}}(\gamma_{\beta_0}) = \beta_0$ and
  $(d - 2)$-dimensional constant-contact-temperature affine fibers through $\gamma_{\beta_0}$.

## Source correspondence

Corresponds to Section 3 of
`arXiv:2606.31969v1`.

## Formalization Notes

In `arXiv:2606.31969v1`, Theorem 2(i) states $\beta_{\mathrm{c}} > 0$ on the entire open simplex
$\mathcal{S}$, whereas $Q_{\mathrm{A}}^+(p, 0) > 0$ defines the open positive-flow subset
`positiveFlowSimplex ε` (while `upperRoot ε` extends real-analytically to all of $(0, \infty)^d$).
Note that Theorem 3(1) explicitly requires $\bar Q_{\mathrm{A}}(p, 0) \neq 0$ for real
analyticity; across $\bar Q_{\mathrm{A}}(p, 0) = 0$ (for $d \ge 3$) $\beta_{\mathrm{c}}$ is
continuous (`continuousOn_contactTemperature_nonExtremal`) but generically non-differentiable.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2606_31969

section ContactTemperatureTheory

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact continuous_add.comp ((hf i (Finset.mem_insert_self i s)).prodMk
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- Open probability simplex $\mathrm{int}(\Delta_{d-1}) = \{p \in (0, \infty)^d \mid \sum_j p_j
= 1\}$. -/
def openSimplex (d : ℕ) : Set (Fin d → ℝ) := {p | (∀ j, 0 < p j) ∧ ∑ j, p j = 1}

/-- Definitional expansion of `openSimplex`. -/
theorem openSimplex_def (d : ℕ) : openSimplex d = {p | (∀ j, 0 < p j) ∧ ∑ j, p j = 1} := by rfl

/-- Membership in `openSimplex`. -/
@[simp, grind =]
theorem mem_openSimplex_iff {d : ℕ} {p : Fin d → ℝ} :
    p ∈ openSimplex d ↔ (∀ j, 0 < p j) ∧ ∑ j, p j = 1 := by rfl

/-- Positive-zero-flow open simplex region $\{p \in \mathrm{openSimplex}\ d \mid Q_{\mathrm{A}}^+(0)
> 0\}$. -/
def positiveFlowSimplex {d : ℕ} (ε : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {p ∈ openSimplex d | 0 < upperHeatFlow ε p 0}

/-- Definitional expansion of `positiveFlowSimplex`. -/
theorem positiveFlowSimplex_def {d : ℕ} (ε : Fin d → ℝ) :
    positiveFlowSimplex ε = {p ∈ openSimplex d | 0 < upperHeatFlow ε p 0} := by rfl

/-- Membership in `positiveFlowSimplex`. -/
@[simp, grind =]
theorem mem_positiveFlowSimplex_iff {d : ℕ} {ε p : Fin d → ℝ} :
    p ∈ positiveFlowSimplex ε ↔ p ∈ openSimplex d ∧ 0 < upperHeatFlow ε p 0 := by rfl

/-- Negative-zero-flow open simplex region $\{p \in \mathrm{openSimplex}\ d \mid \bar Q_{\mathrm{A}}
(0) < 0\}$. -/
def negativeFlowSimplex {d : ℕ} (ε : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {p ∈ openSimplex d | extendedHeatFlow ε p 0 < 0}

/-- Definitional expansion of `negativeFlowSimplex`. -/
theorem negativeFlowSimplex_def {d : ℕ} (ε : Fin d → ℝ) :
    negativeFlowSimplex ε = {p ∈ openSimplex d | extendedHeatFlow ε p 0 < 0} := by rfl

/-- Membership in `negativeFlowSimplex`. -/
@[simp, grind =]
theorem mem_negativeFlowSimplex_iff {d : ℕ} {ε p : Fin d → ℝ} :
    p ∈ negativeFlowSimplex ε ↔ p ∈ openSimplex d ∧ extendedHeatFlow ε p 0 < 0 := by rfl

/-- Nonzero-flow open simplex region $\{p \in \mathrm{openSimplex}\ d \mid \bar Q_{\mathrm{A}}(0)
\neq 0\}$. -/
def nonzeroFlowSimplex {d : ℕ} (ε : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {p ∈ openSimplex d | extendedHeatFlow ε p 0 ≠ 0}

/-- Definitional expansion of `nonzeroFlowSimplex`. -/
theorem nonzeroFlowSimplex_def {d : ℕ} (ε : Fin d → ℝ) :
    nonzeroFlowSimplex ε = {p ∈ openSimplex d | extendedHeatFlow ε p 0 ≠ 0} := by rfl

/-- Membership in `nonzeroFlowSimplex`. -/
@[simp, grind =]
theorem mem_nonzeroFlowSimplex_iff {d : ℕ} {ε p : Fin d → ℝ} :
    p ∈ nonzeroFlowSimplex ε ↔ p ∈ openSimplex d ∧ extendedHeatFlow ε p 0 ≠ 0 := by rfl

/-- Open coordinate domain $\{(q_0, \dots, q_{d-2}) \in (0, \infty)^{d-1} \mid \sum_i q_i < 1\}$
parametrizing `openSimplex d`. -/
def openSimplexCoords (d : ℕ) : Set (Fin (d - 1) → ℝ) := {q | (∀ i, 0 < q i) ∧ ∑ i, q i < 1}

/-- Definitional expansion of `openSimplexCoords`. -/
theorem openSimplexCoords_def (d : ℕ) :
    openSimplexCoords d = {q | (∀ i, 0 < q i) ∧ ∑ i, q i < 1} := by rfl

/-- Membership in `openSimplexCoords`. -/
@[simp, grind =]
theorem mem_openSimplexCoords_iff {d : ℕ} {q : Fin (d - 1) → ℝ} :
    q ∈ openSimplexCoords d ↔ (∀ i, 0 < q i) ∧ ∑ i, q i < 1 := by rfl

private lemma isOpen_posOrthant (n : ℕ) : IsOpen {v : Fin n → ℝ | ∀ i, 0 < v i} :=
  isOpen_pi_iff.mpr fun _ hv ↦ ⟨Finset.univ, fun _ ↦ Set.Ioi 0,
    fun i _ ↦ ⟨isOpen_Ioi, hv i⟩, fun _ hw i ↦ hw i (Finset.mem_univ i)⟩

/-- Openness of `openSimplexCoords d` in $\mathbb{R}^{d-1}$. -/
theorem isOpen_openSimplexCoords (d : ℕ) : IsOpen (openSimplexCoords d) :=
  (isOpen_posOrthant (d - 1)).inter
    (isOpen_Iio.preimage (continuous_sum_finset Finset.univ fun i _ ↦ continuous_apply i))

/-- Affine coordinate chart mapping $q \in \mathbb{R}^{d-1}$ to
$(q_0, \dots, q_{d-2}, 1 - \sum_{i=0}^{d-2} q_i) \in \mathbb{R}^d$. -/
def simplexChart {d : ℕ} (q : Fin (d - 1) → ℝ) (j : Fin d) : ℝ :=
  if h : j.1 < d - 1 then q ⟨j.1, h⟩ else 1 - ∑ i : Fin (d - 1), q i

/-- Definitional expansion of `simplexChart`. -/
theorem simplexChart_def {d : ℕ} (q : Fin (d - 1) → ℝ) (j : Fin d) :
    simplexChart q j = if h : j.1 < d - 1 then q ⟨j.1, h⟩ else 1 - ∑ i : Fin (d - 1), q i := by
  rfl

/-- Evaluation of `simplexChart`. -/
@[simp, grind =]
theorem simplexChart_apply {d : ℕ} (q : Fin (d - 1) → ℝ) (j : Fin d) :
    simplexChart q j = if h : j.1 < d - 1 then q ⟨j.1, h⟩ else 1 - ∑ i : Fin (d - 1), q i := by
  rfl

/-- `simplexChart` restricts to a bijection between `openSimplexCoords d` and `openSimplex d`. -/
theorem bijOn_simplexChart (d : ℕ) [NeZero d] :
    Set.BijOn simplexChart (openSimplexCoords d) (openSimplex d) := by
  have herase_eq : ∀ f : Fin d → ℝ,
      ∑ j ∈ Finset.univ.erase (lastIdx d), f j =
        ∑ i : Fin (d - 1), f ⟨i.1, by have := i.isLt; omega⟩ := fun f ↦
    Finset.sum_bij'
      (fun j hj ↦ ⟨j.1, by
        have hjne : j.1 ≠ d - 1 := fun h ↦
          (Finset.mem_erase.mp hj).1 (Fin.ext (h.trans (val_lastIdx d).symm))
        have := j.isLt; omega⟩)
      (fun i _ ↦ ⟨i.1, by have := i.isLt; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; simp only [val_lastIdx] at this; have := i.isLt; omega,
        Finset.mem_univ _⟩)
      (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl)
  have hsum : ∀ q : Fin (d - 1) → ℝ, ∑ j : Fin d, simplexChart q j = 1 := fun q ↦ by
    have hsplit := Finset.add_sum_erase Finset.univ (simplexChart q) (Finset.mem_univ (lastIdx d))
    rw [herase_eq] at hsplit
    have h1 : simplexChart q (lastIdx d) = 1 - ∑ i : Fin (d - 1), q i := by
      simp [simplexChart_apply, val_lastIdx]
    have h2 : (∑ i : Fin (d - 1), simplexChart q ⟨i.1, by have := i.isLt; omega⟩) = ∑ i, q i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [simplexChart_apply, i.isLt]
    linarith
  refine ⟨fun q hq ↦ ⟨fun j ↦ ?_, hsum q⟩, fun q₁ _ q₂ _ h12 ↦ ?_, fun p hp ↦ ?_⟩
  · by_cases h : j.1 < d - 1
    · simp [simplexChart_apply, h, hq.1 ⟨j.1, h⟩]
    · simp only [simplexChart_apply, h, ↓reduceDIte]; linarith [hq.2]
  · ext i
    simpa [simplexChart_apply, i.isLt] using congr_fun h12 ⟨i.1, by have := i.isLt; omega⟩
  · let q : Fin (d - 1) → ℝ := fun i ↦ p ⟨i.1, by have := i.isLt; omega⟩
    have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ (lastIdx d))
    rw [herase_eq] at hsplit
    have hsum_q : ∑ i : Fin (d - 1), q i = 1 - p (lastIdx d) := by dsimp [q]; linarith [hp.2]
    refine ⟨q, ⟨fun i ↦ hp.1 _, by linarith [hp.1 (lastIdx d)]⟩, ?_⟩
    ext j
    by_cases hj : j.1 < d - 1
    · simp [simplexChart_apply, hj, q]
    · obtain rfl : j = lastIdx d := Fin.ext (by simp only [val_lastIdx]; have := j.isLt; omega)
      simp [simplexChart_apply, val_lastIdx, hsum_q]

/-- Entire real analyticity of the affine map `simplexChart`. -/
theorem analyticOnNhd_simplexChart (d : ℕ) :
    AnalyticOnNhd ℝ (simplexChart (d := d)) Set.univ := by
  let L : (Fin (d - 1) → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun j ↦
      if h : j.1 < d - 1 then ContinuousLinearMap.proj ⟨j.1, h⟩
      else -∑ i : Fin (d - 1), ContinuousLinearMap.proj i
  have heq : (simplexChart (d := d)) = fun q ↦ simplexChart 0 + L q := by
    ext q j
    by_cases h : j.1 < d - 1
    · simp [simplexChart_apply, L, h]
    · simp only [simplexChart_apply, L, h, ↓reduceDIte, Pi.add_apply, Pi.zero_apply,
        Finset.sum_const_zero, sub_zero, ContinuousLinearMap.pi_apply, neg_apply, sum_apply,
        ContinuousLinearMap.proj_apply]
      ring
  rw [heq]
  exact analyticOnNhd_const.add (L.analyticOnNhd Set.univ)

/-- Contact inverse temperature $\beta_{\mathrm{c}}(p)$, defined as the unique root of
$\bar Q_{\mathrm{A}}(\beta) = 0$. -/
def contactTemperature {d : ℕ} (ε p : Fin d → ℝ) : ℝ :=
  Function.invFun (extendedHeatFlow ε p) 0

/-- Definitional expansion of `contactTemperature`. -/
theorem contactTemperature_def {d : ℕ} (ε p : Fin d → ℝ) :
    contactTemperature ε p = Function.invFun (extendedHeatFlow ε p) 0 := by rfl

/-- Contact inverse temperature $\beta_{\mathrm{c}}(\rho)$ of a quantum state $\rho$. -/
def stateContactTemperature {d : ℕ} (ε : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  contactTemperature ε (population ρ)

/-- Definitional expansion of `stateContactTemperature`. -/
theorem stateContactTemperature_def {d : ℕ} (ε : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    stateContactTemperature ε ρ = contactTemperature ε (population ρ) := by rfl

/-- Root of the upper analytic branch $Q_{\mathrm{A}}^+(\beta) = 0$ on $\mathbb{R}$. -/
def upperRoot {d : ℕ} (ε p : Fin d → ℝ) : ℝ := Function.invFun (upperHeatFlow ε p) 0

/-- Definitional expansion of `upperRoot`. -/
theorem upperRoot_def {d : ℕ} (ε p : Fin d → ℝ) :
    upperRoot ε p = Function.invFun (upperHeatFlow ε p) 0 := by rfl

/-- Root of the lower analytic branch $Q_{\mathrm{A}}^-(\beta) = 0$ on $\mathbb{R}$. -/
def lowerRoot {d : ℕ} (ε p : Fin d → ℝ) : ℝ := Function.invFun (lowerHeatFlow ε p) 0

/-- Definitional expansion of `lowerRoot`. -/
theorem lowerRoot_def {d : ℕ} (ε p : Fin d → ℝ) :
    lowerRoot ε p = Function.invFun (lowerHeatFlow ε p) 0 := by rfl

/-- Existence and uniqueness of a global root of $\bar Q_{\mathrm{A}}(\beta) = 0$ whenever $p \ge 0$
has positive entries both below `lastIdx d` and above `0`. -/
theorem existsUnique_extendedHeatFlow_eq_zero {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hlt : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j)
    (hgt : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j) :
    ∃! β : ℝ, extendedHeatFlow ε p β = 0 := by
  have hanti := strictAnti_extendedHeatFlow hε hp0 hlt hgt
  obtain ⟨b, hb⟩ := ((tendsto_order.mp (tendsto_extendedHeatFlow_atTop hε p)).2 0
    ((asymptotic_atTop_neg_iff hε hp0).mpr hgt)).exists
  obtain ⟨a, ha⟩ := ((tendsto_order.mp (tendsto_extendedHeatFlow_atBot hε p)).1 0
    ((asymptotic_atBot_pos_iff hε hp0).mpr hlt)).exists
  obtain ⟨β₀, _, hβ₀⟩ := intermediate_value_uIcc
    (continuous_extendedHeatFlow ε p).continuousOn (Set.mem_uIcc.mpr (Or.inr ⟨hb.le, ha.le⟩))
  exact ⟨β₀, hβ₀, fun β hβ ↦ hanti.injective (hβ.trans hβ₀.symm)⟩

/-- Evaluation identity $\bar Q_{\mathrm{A}}(\beta_{\mathrm{c}}(p)) = 0$. -/
theorem extendedHeatFlow_contactTemperature {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hlt : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j)
    (hgt : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j) :
    extendedHeatFlow ε p (contactTemperature ε p) = 0 := by
  rw [contactTemperature_def]
  obtain ⟨β, hβ, _⟩ := existsUnique_extendedHeatFlow_eq_zero hε hp0 hlt hgt
  exact Function.invFun_eq ⟨β, hβ⟩

/-- Uniqueness characterization $\bar Q_{\mathrm{A}}(\beta) = 0 \iff \beta =
\beta_{\mathrm{c}}(p)$. -/
theorem extendedHeatFlow_eq_zero_iff_eq_contactTemperature {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hlt : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j)
    (hgt : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j) {β : ℝ} :
    extendedHeatFlow ε p β = 0 ↔ β = contactTemperature ε p := by
  have hroot := extendedHeatFlow_contactTemperature hε hp0 hlt hgt
  have hanti := strictAnti_extendedHeatFlow hε hp0 hlt hgt
  exact ⟨fun h ↦ hanti.injective (h.trans hroot.symm), fun h ↦ h ▸ hroot⟩

/-- Strict positivity equivalence $0 < \beta_{\mathrm{c}}(p) \iff 0 < \bar Q_{\mathrm{A}}(0)$. -/
theorem contactTemperature_pos_iff {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hlt : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j)
    (hgt : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j) :
    0 < contactTemperature ε p ↔ 0 < extendedHeatFlow ε p 0 := by
  have h := (strictAnti_extendedHeatFlow hε hp0 hlt hgt).lt_iff_gt
    (a := contactTemperature ε p) (b := 0)
  rw [extendedHeatFlow_contactTemperature hε hp0 hlt hgt, iff_comm] at h
  exact h

/-- Strict negativity equivalence $\beta_{\mathrm{c}}(p) < 0 \iff \bar Q_{\mathrm{A}}(0) < 0$. -/
theorem contactTemperature_neg_iff {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hlt : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j)
    (hgt : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j) :
    contactTemperature ε p < 0 ↔ extendedHeatFlow ε p 0 < 0 := by
  have h := (strictAnti_extendedHeatFlow hε hp0 hlt hgt).lt_iff_gt
    (a := 0) (b := contactTemperature ε p)
  rw [extendedHeatFlow_contactTemperature hε hp0 hlt hgt, iff_comm] at h
  exact h

/-- Zero contact temperature equivalence $\beta_{\mathrm{c}}(p) = 0 \iff \bar Q_{\mathrm{A}}(0) =
0$. -/
theorem contactTemperature_eq_zero_iff {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hlt : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j)
    (hgt : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j) :
    contactTemperature ε p = 0 ↔ extendedHeatFlow ε p 0 = 0 := by
  rw [eq_comm]
  exact (extendedHeatFlow_eq_zero_iff_eq_contactTemperature hε hp0 hlt hgt).symm

/-- Existence and uniqueness of $\beta_{\mathrm{c}}(\rho) \in \mathbb{R}$ for every non-extremal
quantum state $\rho \notin \{|\psi_1\rangle\langle\psi_1|, |\psi_d\rangle\langle\psi_d|\}$. -/
theorem existsUnique_stateContactTemperature {d : ℕ} [NeZero d] {ε : Fin d → ℝ}
    (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix)
    (h0 : ρ ≠ eigenstateDensity 0) (hd : ρ ≠ eigenstateDensity (lastIdx d)) :
    ∃! β : ℝ, extendedHeatFlow ε (population ρ) β = 0 := by
  have hne := (isNonExtremalPopulations_population_iff hρ).mpr ⟨h0, hd⟩
  exact existsUnique_extendedHeatFlow_eq_zero hε (isNonExtremalPopulations_iff.mp hne).1
    (exists_lt_last_pos_of_isNonExtremalPopulations hne)
    (exists_pos_idx_pos_of_isNonExtremalPopulations hne)

/-- Evaluation identity $\bar Q_{\mathrm{A}}(\beta_{\mathrm{c}}(\rho)) = 0$ for any non-extremal
density matrix $\rho$. -/
theorem extendedHeatFlow_stateContactTemperature {d : ℕ} [NeZero d] {ε : Fin d → ℝ}
    (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix)
    (h0 : ρ ≠ eigenstateDensity 0) (hd : ρ ≠ eigenstateDensity (lastIdx d)) :
    extendedHeatFlow ε (population ρ) (stateContactTemperature ε ρ) = 0 := by
  have hne := (isNonExtremalPopulations_population_iff hρ).mpr ⟨h0, hd⟩
  exact extendedHeatFlow_contactTemperature hε (isNonExtremalPopulations_iff.mp hne).1
    (exists_lt_last_pos_of_isNonExtremalPopulations hne)
    (exists_pos_idx_pos_of_isNonExtremalPopulations hne)

/-- Existence and uniqueness of a global root of $Q_{\mathrm{A}}^+(\beta) = 0$ on $\mathbb{R}$. -/
theorem existsUnique_upperHeatFlow_eq_zero {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hlt : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j)
    (hgt : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j) :
    ∃! β : ℝ, upperHeatFlow ε p β = 0 := by
  have hanti := strictAnti_upperHeatFlow hε hp0 hlt
  have htop : Tendsto (upperHeatFlow ε p) atTop
      (𝓝 (-(∑ k : Fin d, ∑ j : Fin d, if j < k then
        (p k / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0
      else 0))) :=
    (tendsto_extendedHeatFlow_atTop hε p).congr'
      ((eventually_gt_atTop 0).mono fun β hβ ↦ extendedHeatFlow_of_pos ε p hβ)
  obtain ⟨b, hb⟩ := ((tendsto_order.mp htop).2 0
    ((asymptotic_atTop_neg_iff hε hp0).mpr hgt)).exists
  obtain ⟨a, ha⟩ := ((tendsto_atTop.mp (tendsto_upperHeatFlow_atBot hε hp0 hlt)) 1).exists
  obtain ⟨β₀, _, hβ₀⟩ := intermediate_value_uIcc
    ((analyticOnNhd_upperHeatFlow ε p).continuousOn.mono (Set.subset_univ _))
    (Set.mem_uIcc.mpr (Or.inr ⟨hb.le, by linarith⟩))
  exact ⟨β₀, hβ₀, fun β hβ ↦ hanti.injective (hβ.trans hβ₀.symm)⟩

/-- Evaluation identity $Q_{\mathrm{A}}^+(\mathrm{upperRoot}\ \varepsilon\ p) = 0$. -/
theorem upperHeatFlow_upperRoot {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hlt : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j)
    (hgt : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j) :
    upperHeatFlow ε p (upperRoot ε p) = 0 := by
  rw [upperRoot_def]
  obtain ⟨β, hβ, _⟩ := existsUnique_upperHeatFlow_eq_zero hε hp0 hlt hgt
  exact Function.invFun_eq ⟨β, hβ⟩

/-- When $Q_{\mathrm{A}}^+(0) > 0$, `contactTemperature ε p` is strictly positive and equals
`upperRoot ε p`, the unique positive solution of $Q_{\mathrm{A}}^+(\beta) = 0$
(`\label{thm2}`(i)). -/
theorem existsUnique_pos_upperHeatFlow_eq_zero {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hlt : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j)
    (hgt : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j)
    (hQ0 : 0 < upperHeatFlow ε p 0) :
    (∃! β : ℝ, 0 < β ∧ upperHeatFlow ε p β = 0) ∧
      contactTemperature ε p = upperRoot ε p ∧ 0 < contactTemperature ε p := by
  have hQ0' : 0 < extendedHeatFlow ε p 0 := by
    rwa [extendedHeatFlow_of_nonpos ε p le_rfl, ← upperHeatFlow_zero_eq_lowerHeatFlow_zero]
  have hpos_ct : 0 < contactTemperature ε p :=
    (contactTemperature_pos_iff hε hp0 hlt hgt).mpr hQ0'
  have hroot_ct : upperHeatFlow ε p (contactTemperature ε p) = 0 := by
    have h := extendedHeatFlow_contactTemperature hε hp0 hlt hgt
    rwa [extendedHeatFlow_of_pos ε p hpos_ct] at h
  have hanti_up := strictAnti_upperHeatFlow hε hp0 hlt
  have heq : contactTemperature ε p = upperRoot ε p :=
    hanti_up.injective (hroot_ct.trans (upperHeatFlow_upperRoot hε hp0 hlt hgt).symm)
  exact ⟨⟨contactTemperature ε p, ⟨hpos_ct, hroot_ct⟩,
    fun β hβ ↦ hanti_up.injective (hβ.2.trans hroot_ct.symm)⟩, heq, hpos_ct⟩

/-- When $Q_{\mathrm{A}}^+(0) = 0$, $\beta = 0$ is the unique root of $Q_{\mathrm{A}}^+(\beta) = 0$
on $[0, \infty)$ and $\beta_{\mathrm{c}}(p) = 0$ (`\label{thm2}`(ii)). -/
theorem unique_nonneg_upperHeatFlow_eq_zero_of_zero {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hlt : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j)
    (hgt : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j)
    (hQ0 : upperHeatFlow ε p 0 = 0) :
    (∃! β : ℝ, 0 ≤ β ∧ upperHeatFlow ε p β = 0) ∧ contactTemperature ε p = 0 := by
  have hanti := strictAnti_upperHeatFlow hε hp0 hlt
  have hQ0' : extendedHeatFlow ε p 0 = 0 := by
    rw [extendedHeatFlow_of_nonpos ε p le_rfl, ← upperHeatFlow_zero_eq_lowerHeatFlow_zero, hQ0]
  exact ⟨⟨0, ⟨le_rfl, hQ0⟩, fun β hβ ↦ hanti.injective (hβ.2.trans hQ0.symm)⟩,
    (contactTemperature_eq_zero_iff hε hp0 hlt hgt).mpr hQ0'⟩

/-- Symmetry relation expressing `lowerRoot` in terms of `upperRoot` under negated reversal. -/
theorem lowerRoot_eq_neg_upperRoot_revNeg {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j, 0 ≤ p j)
    (hlt : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j)
    (hgt : ∃ j : Fin d, 0 < j.1 ∧ 0 < p j) :
    lowerRoot ε p = -upperRoot (revNeg ε) (revVec p) := by
  have ⟨j₁, hj₁, hpj₁⟩ := hlt; have ⟨j₂, hj₂, hpj₂⟩ := hgt
  have hp0_rev : ∀ j, 0 ≤ revVec p j := fun j ↦ by simpa [revVec_apply] using hp0 (Fin.rev j)
  have hup := upperHeatFlow_upperRoot (strictMono_revNeg hε) hp0_rev
    ⟨Fin.rev j₂, by simp only [Fin.val_rev]; have := j₂.isLt; omega,
      by simpa [revVec_apply] using hpj₂⟩
    ⟨Fin.rev j₁, by simp only [Fin.val_rev]; omega, by simpa [revVec_apply] using hpj₁⟩
  have hlo_at : lowerHeatFlow ε p (-upperRoot (revNeg ε) (revVec p)) = 0 := by
    rw [lowerHeatFlow_eq_neg_upperHeatFlow_revNeg, neg_neg, hup, neg_zero]
  have hlo_root : lowerHeatFlow ε p (lowerRoot ε p) = 0 := by
    rw [lowerRoot_def]; exact Function.invFun_eq ⟨-upperRoot (revNeg ε) (revVec p), hlo_at⟩
  exact (strictAnti_lowerHeatFlow hε hp0 hgt).injective (hlo_root.trans hlo_at.symm)

private lemma continuousOn_invFun_zero {d : ℕ} {F : (Fin d → ℝ) → ℝ → ℝ}
    (hF_cont : ∀ β : ℝ, Continuous (fun p ↦ F p β))
    {S : Set (Fin d → ℝ)} (hanti : ∀ p ∈ S, StrictAnti (F p))
    (hroot : ∀ p ∈ S, F p (Function.invFun (F p) 0) = 0) :
    ContinuousOn (fun p ↦ Function.invFun (F p) 0) S := by
  intro p₀ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro δ hδ
  set β₀ := Function.invFun (F p₀) 0
  have hF0 : F p₀ β₀ = 0 := hroot p₀ hp₀
  have hlt : F p₀ (β₀ + δ) < 0 := by
    rw [← hF0]; exact hanti p₀ hp₀ (lt_add_of_pos_right β₀ hδ)
  have hgt : 0 < F p₀ (β₀ - δ) := by
    rw [← hF0]; exact hanti p₀ hp₀ (sub_lt_self β₀ hδ)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    ((isOpen_Iio.preimage (hF_cont (β₀ + δ))).mem_nhds hlt)
    ((isOpen_Ioi.preimage (hF_cont (β₀ - δ))).mem_nhds hgt))
  refine ⟨r, hr, fun p hpS hdist ↦ ?_⟩
  obtain ⟨hp₁, hp₂⟩ := hball hdist
  change F p (β₀ + δ) < 0 at hp₁; change 0 < F p (β₀ - δ) at hp₂
  set β := Function.invFun (F p) 0
  have hFβ : F p β = 0 := hroot p hpS
  have h_upper : β < β₀ + δ := by
    by_contra! hle
    have := (hanti p hpS).antitone hle; linarith
  have h_lower : β₀ - δ < β := by
    by_contra! hle
    have := (hanti p hpS).antitone hle; linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma continuous_upperHeatFlow_left {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) :
    Continuous (fun p : Fin d → ℝ ↦ upperHeatFlow ε p β) := by
  rw [show (fun p : Fin d → ℝ ↦ upperHeatFlow ε p β) = fun p ↦
      ∑ k : Fin d, ∑ j : Fin d, if j < k then
        ((Real.exp (-β * (ε k - ε j)) * p j - p k) / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ m : Fin d, if m < k then (ε k - ε m) else 0 else 0 from
    funext fun p ↦ upperHeatFlow_def ε p β]
  refine continuous_sum_finset Finset.univ fun k _ ↦
    continuous_sum_finset Finset.univ fun j _ ↦ ?_
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte]; fun_prop
  · simp only [hjk, ↓reduceIte]; exact continuous_const

private lemma continuous_extendedHeatFlow_left {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) :
    Continuous (fun p : Fin d → ℝ ↦ extendedHeatFlow ε p β) := by
  by_cases hβ : 0 < β
  · simpa [extendedHeatFlow_of_pos _ _ hβ] using continuous_upperHeatFlow_left ε β
  · rw [show (fun p : Fin d → ℝ ↦ extendedHeatFlow ε p β) =
        fun p ↦ -upperHeatFlow (revNeg ε) (revVec p) (-β) from funext fun p ↦ by
      rw [extendedHeatFlow_of_nonpos _ _ (not_lt.mp hβ), lowerHeatFlow_eq_neg_upperHeatFlow_revNeg]]
    exact ((continuous_upperHeatFlow_left (revNeg ε) (-β)).comp
      (continuous_pi fun j ↦ by simpa only [revVec_apply] using continuous_apply (Fin.rev j))).neg

/-- Continuity of `contactTemperature ε` on the space of non-extremal population vectors. -/
theorem continuousOn_contactTemperature_nonExtremal {d : ℕ} [NeZero d] {ε : Fin d → ℝ}
    (hε : StrictMono ε) :
    ContinuousOn (contactTemperature ε) {p : Fin d → ℝ | IsNonExtremalPopulations p} :=
  continuousOn_invFun_zero (continuous_extendedHeatFlow_left ε)
    (fun _ hp ↦ strictAnti_extendedHeatFlow hε (isNonExtremalPopulations_iff.mp hp).1
      (exists_lt_last_pos_of_isNonExtremalPopulations hp)
      (exists_pos_idx_pos_of_isNonExtremalPopulations hp))
    (fun _ hp ↦ extendedHeatFlow_contactTemperature hε (isNonExtremalPopulations_iff.mp hp).1
      (exists_lt_last_pos_of_isNonExtremalPopulations hp)
      (exists_pos_idx_pos_of_isNonExtremalPopulations hp))

private lemma analyticOnNhd_joint_upperHeatFlow {d : ℕ} (ε : Fin d → ℝ) :
    AnalyticOnNhd ℝ (fun q : (Fin d → ℝ) × ℝ ↦ upperHeatFlow ε q.1 q.2) Set.univ := by
  have heq : (fun q : (Fin d → ℝ) × ℝ ↦ upperHeatFlow ε q.1 q.2) = fun q ↦
      ∑ k : Fin d, ∑ j : Fin d, if j < k then
        ((Real.exp (-q.2 * (ε k - ε j)) * q.1 j - q.1 k) * (((k.1 + 1 : ℝ) * (k.1 : ℝ))⁻¹)) *
          ∑ m : Fin d, if m < k then (ε k - ε m) else 0 else 0 := by
    ext q; simp [div_eq_mul_inv]
  rw [heq]
  have hsum : ∀ (s : Finset (Fin d)) {f : Fin d → (Fin d → ℝ) × ℝ → ℝ},
      (∀ i ∈ s, AnalyticOnNhd ℝ (f i) Set.univ) →
      AnalyticOnNhd ℝ (fun q ↦ ∑ i ∈ s, f i q) Set.univ := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using analyticOnNhd_const
    | @insert i s his ih =>
      convert (hf i (Finset.mem_insert_self i s)).add
        (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)) using 1
      ext q; simp [Finset.sum_insert his]
  refine hsum Finset.univ fun k _ ↦ hsum Finset.univ fun j _ ↦ ?_
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte]
    have hsnd : AnalyticOnNhd ℝ (fun q : (Fin d → ℝ) × ℝ ↦ q.2) Set.univ :=
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ).analyticOnNhd Set.univ
    have hproj : ∀ m : Fin d, AnalyticOnNhd ℝ (fun q : (Fin d → ℝ) × ℝ ↦ q.1 m) Set.univ :=
      fun m ↦ ((ContinuousLinearMap.proj m).comp
        (ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ)).analyticOnNhd Set.univ
    exact (((((hsnd.neg.mul analyticOnNhd_const).rexp.mul (hproj j)).sub (hproj k)).mul
      analyticOnNhd_const).mul analyticOnNhd_const)
  · simp only [hjk, ↓reduceIte]; exact analyticOnNhd_const

/-- Real analyticity of `upperRoot ε` on the open positive orthant $(0, \infty)^d$ ($d \ge 2$). -/
theorem analyticOnNhd_upperRoot_posOrthant {d : ℕ} (hd : 2 ≤ d) {ε : Fin d → ℝ}
    (hε : StrictMono ε) :
    AnalyticOnNhd ℝ (upperRoot ε) {p : Fin d → ℝ | ∀ j, 0 < p j} := by
  have hU_open := isOpen_posOrthant d
  have hlt : ∀ p : Fin d → ℝ, (∀ j, 0 < p j) → ∃ j : Fin d, j.1 + 1 < d ∧ 0 < p j := fun p hp ↦
    ⟨⟨0, by omega⟩, by dsimp; omega, hp _⟩
  have hgt : ∀ p : Fin d → ℝ, (∀ j, 0 < p j) → ∃ j : Fin d, 0 < j.1 ∧ 0 < p j := fun p hp ↦
    ⟨⟨1, by omega⟩, Nat.zero_lt_one, hp _⟩
  have hcont : ContinuousOn (upperRoot ε) {p : Fin d → ℝ | ∀ j, 0 < p j} :=
    continuousOn_invFun_zero (continuous_upperHeatFlow_left ε)
      (fun p hp ↦ strictAnti_upperHeatFlow hε (fun j ↦ (hp j).le) (hlt p hp))
      (fun p hp ↦ upperHeatFlow_upperRoot hε (fun j ↦ (hp j).le) (hlt p hp) (hgt p hp))
  exact AnalyticAt.analyticOnNhd_of_implicit_scalar hU_open
    (fun p _ ↦ analyticOnNhd_joint_upperHeatFlow ε (p, upperRoot ε p) (Set.mem_univ _))
    (fun p hp ↦ upperHeatFlow_upperRoot hε (fun j ↦ (hp j).le) (hlt p hp) (hgt p hp))
    (fun p hp ↦ hcont.continuousAt (hU_open.mem_nhds hp))
    (fun p hp ↦ (deriv_upperHeatFlow_neg hε (fun j ↦ (hp j).le) (hlt p hp) (upperRoot ε p)).ne)

/-- Real analyticity of `lowerRoot ε` on the open positive orthant $(0, \infty)^d$ ($d \ge 2$). -/
theorem analyticOnNhd_lowerRoot_posOrthant {d : ℕ} (hd : 2 ≤ d) {ε : Fin d → ℝ}
    (hε : StrictMono ε) :
    AnalyticOnNhd ℝ (lowerRoot ε) {p : Fin d → ℝ | ∀ j, 0 < p j} := by
  let R : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (Fin.rev j)
  have hcomp : AnalyticOnNhd ℝ (fun p ↦ -upperRoot (revNeg ε) (R p))
      {p : Fin d → ℝ | ∀ j, 0 < p j} :=
    ((analyticOnNhd_upperRoot_posOrthant hd (strictMono_revNeg hε)).comp
      (R.analyticOnNhd {p : Fin d → ℝ | ∀ j, 0 < p j}) fun _ hp j ↦ hp (Fin.rev j)).neg
  refine hcomp.congr (isOpen_posOrthant d) fun p hp ↦ ?_
  have hRp : R p = revVec p := by ext j; simp [R]
  rw [hRp]
  exact (lowerRoot_eq_neg_upperRoot_revNeg hε (fun j ↦ (hp j).le)
    ⟨⟨0, by omega⟩, by dsimp; omega, hp _⟩ ⟨⟨1, by omega⟩, Nat.zero_lt_one, hp _⟩).symm

/-- Real analyticity of `contactTemperature ε` on
$\{p \in (0, \infty)^d \mid \bar Q_{\mathrm{A}}(0) \neq 0\}$ (`\label{thmQbar}`(1)). -/
theorem analyticOnNhd_contactTemperature_nonzeroFlow {d : ℕ} (hd : 2 ≤ d) {ε : Fin d → ℝ}
    (hε : StrictMono ε) :
    AnalyticOnNhd ℝ (contactTemperature ε)
      {p : Fin d → ℝ | (∀ j, 0 < p j) ∧ extendedHeatFlow ε p 0 ≠ 0} := by
  have hU_open := isOpen_posOrthant d
  intro p hp
  rcases lt_or_gt_of_ne hp.2 with hneg | hpos
  · let V : Set (Fin d → ℝ) := {q | ∀ j, 0 < q j} ∩ {q | extendedHeatFlow ε q 0 < 0}
    have hV_open : IsOpen V :=
      hU_open.inter (isOpen_Iio.preimage (continuous_extendedHeatFlow_left ε 0))
    have heq : ∀ q ∈ V, contactTemperature ε q = lowerRoot ε q := fun q hq ↦ by
      have hlt_q : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < q j := ⟨⟨0, by omega⟩, by dsimp; omega, hq.1 _⟩
      have hgt_q : ∃ j : Fin d, 0 < j.1 ∧ 0 < q j := ⟨⟨1, by omega⟩, Nat.zero_lt_one, hq.1 _⟩
      have hct_neg : contactTemperature ε q < 0 :=
        (contactTemperature_neg_iff hε (fun j ↦ (hq.1 j).le) hlt_q hgt_q).mpr hq.2
      have hroot_ct : lowerHeatFlow ε q (contactTemperature ε q) = 0 := by
        have h := extendedHeatFlow_contactTemperature hε (fun j ↦ (hq.1 j).le) hlt_q hgt_q
        rwa [extendedHeatFlow_of_nonpos ε q hct_neg.le] at h
      have hlo_root : lowerHeatFlow ε q (lowerRoot ε q) = 0 := by
        rw [lowerRoot_def]; exact Function.invFun_eq ⟨contactTemperature ε q, hroot_ct⟩
      exact (strictAnti_lowerHeatFlow hε (fun j ↦ (hq.1 j).le) hgt_q).injective
        (hroot_ct.trans hlo_root.symm)
    exact (analyticOnNhd_lowerRoot_posOrthant hd hε p hp.1).congr
      (Filter.Eventually.mono (hV_open.mem_nhds ⟨hp.1, hneg⟩) fun q hq ↦ (heq q hq).symm)
  · let V : Set (Fin d → ℝ) := {q | ∀ j, 0 < q j} ∩ {q | 0 < extendedHeatFlow ε q 0}
    have hV_open : IsOpen V :=
      hU_open.inter (isOpen_Ioi.preimage (continuous_extendedHeatFlow_left ε 0))
    have heq : ∀ q ∈ V, contactTemperature ε q = upperRoot ε q := fun q hq ↦ by
      have hlt_q : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < q j := ⟨⟨0, by omega⟩, by dsimp; omega, hq.1 _⟩
      have hgt_q : ∃ j : Fin d, 0 < j.1 ∧ 0 < q j := ⟨⟨1, by omega⟩, Nat.zero_lt_one, hq.1 _⟩
      have hq2 : 0 < extendedHeatFlow ε q 0 := hq.2
      have hQ0 : 0 < upperHeatFlow ε q 0 := by
        rwa [extendedHeatFlow_of_nonpos ε q le_rfl, ← upperHeatFlow_zero_eq_lowerHeatFlow_zero]
          at hq2
      exact (existsUnique_pos_upperHeatFlow_eq_zero hε (fun j ↦ (hq.1 j).le) hlt_q hgt_q hQ0).2.1
    exact (analyticOnNhd_upperRoot_posOrthant hd hε p hp.1).congr
      (Filter.Eventually.mono (hV_open.mem_nhds ⟨hp.1, hpos⟩) fun q hq ↦ (heq q hq).symm)

/-- Real analyticity of `contactTemperature ε` in open simplex coordinates away from
$\bar Q_{\mathrm{A}}(0) = 0$ (`\label{thmQbar}`(1)). -/
theorem analyticOnNhd_contactTemperature_comp_simplexChart {d : ℕ} (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) :
    AnalyticOnNhd ℝ (contactTemperature ε ∘ simplexChart)
      {q ∈ openSimplexCoords d | extendedHeatFlow ε (simplexChart q) 0 ≠ 0} := by
  have : NeZero d := ⟨by omega⟩
  exact (analyticOnNhd_contactTemperature_nonzeroFlow hd hε).comp
    ((analyticOnNhd_simplexChart d).mono (Set.subset_univ _))
    fun q hq ↦ ⟨((bijOn_simplexChart d).mapsTo hq.1).1, hq.2⟩

/-- Real analyticity of `contactTemperature ε` in open simplex coordinates on $Q_{\mathrm{A}}^+(0)
> 0$ (`\label{thm2}`(i)). -/
theorem analyticOnNhd_contactTemperature_comp_simplexChart_posFlow {d : ℕ} (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) :
    AnalyticOnNhd ℝ (contactTemperature ε ∘ simplexChart)
      {q ∈ openSimplexCoords d | 0 < upperHeatFlow ε (simplexChart q) 0} := by
  refine (analyticOnNhd_contactTemperature_comp_simplexChart hd hε).mono fun q hq ↦ ⟨hq.1, ?_⟩
  rw [extendedHeatFlow_of_nonpos _ _ le_rfl, ← upperHeatFlow_zero_eq_lowerHeatFlow_zero]
  exact hq.2.ne'

/-- The system Gibbs state $\gamma_{\beta_0}$ has zero extended heat flow at $\beta_0$. -/
theorem extendedHeatFlow_systemGibbs_self {d : ℕ} (ε : Fin d → ℝ) (β₀ : ℝ) :
    extendedHeatFlow ε (population (systemGibbs ε β₀)) β₀ = 0 := by
  have hterm : ∀ k j : Fin d,
      Real.exp (-β₀ * (ε k - ε j)) * population (systemGibbs ε β₀) j -
        population (systemGibbs ε β₀) k = 0 := fun k j ↦ by
    simp only [population_systemGibbs]
    rw [mul_div_assoc', ← Real.exp_add, show -β₀ * (ε k - ε j) + -β₀ * ε j = -β₀ * ε k by ring,
      sub_self]
  by_cases hβ₀ : 0 < β₀
  · rw [extendedHeatFlow_of_pos _ _ hβ₀, upperHeatFlow_def]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjk : j < k
    · rw [ite_eq_left hjk, hterm k j, zero_div, zero_mul]
    · rw [ite_eq_right hjk]
  · rw [extendedHeatFlow_of_nonpos _ _ (not_lt.mp hβ₀), lowerHeatFlow_def]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hkj : k < j
    · rw [ite_eq_left hkj, hterm k j, zero_div, zero_mul]
    · rw [ite_eq_right hkj]

/-- The contact temperature of the system Gibbs state $\gamma_{\beta_0}$ equals $\beta_0$. -/
@[simp]
theorem stateContactTemperature_systemGibbs {d : ℕ} (hd : 2 ≤ d) {ε : Fin d → ℝ}
    (hε : StrictMono ε) (β₀ : ℝ) :
    stateContactTemperature ε (systemGibbs ε β₀) = β₀ := by
  have : NeZero d := ⟨by omega⟩
  have hpos : ∀ j : Fin d, 0 < population (systemGibbs ε β₀) j := fun j ↦ by
    rw [population_systemGibbs]
    exact div_pos (Real.exp_pos _)
      (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  symm
  exact (extendedHeatFlow_eq_zero_iff_eq_contactTemperature hε (fun j ↦ (hpos j).le)
    ⟨⟨0, by omega⟩, by dsimp; omega, hpos _⟩
    ⟨⟨1, by omega⟩, Nat.zero_lt_one, hpos _⟩).mp (extendedHeatFlow_systemGibbs_self ε β₀)

/-- Coordinate-sum linear functional $v \mapsto \sum_j v_j$ on $\mathbb{R}^d$. -/
def sumLinearMap (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j, v j
  map_add' u v := Finset.sum_add_distrib
  map_smul' c v := by simp [Finset.mul_sum]

/-- Extended heat-flow linear functional $v \mapsto \bar Q_{\mathrm{A}}(\varepsilon, v, \beta)$ at
fixed inverse temperature $\beta$. -/
def flowLinearMap {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun v := extendedHeatFlow ε v β
  map_add' u v := by
    by_cases hβ : 0 < β
    · rw [extendedHeatFlow_of_pos _ _ hβ, extendedHeatFlow_of_pos _ _ hβ,
        extendedHeatFlow_of_pos _ _ hβ, upperHeatFlow_def, upperHeatFlow_def, upperHeatFlow_def,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j < k
      · rw [ite_eq_left hjk, ite_eq_left hjk, ite_eq_left hjk]; simp only [Pi.add_apply]; ring
      · simp [hjk]
    · have hβ' := not_lt.mp hβ
      rw [extendedHeatFlow_of_nonpos _ _ hβ', extendedHeatFlow_of_nonpos _ _ hβ',
        extendedHeatFlow_of_nonpos _ _ hβ', lowerHeatFlow_def, lowerHeatFlow_def, lowerHeatFlow_def,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hkj : k < j
      · rw [ite_eq_left hkj, ite_eq_left hkj, ite_eq_left hkj]; simp only [Pi.add_apply]; ring
      · simp [hkj]
  map_smul' c v := by
    simp only [RingHom.id_apply, smul_eq_mul]
    by_cases hβ : 0 < β
    · rw [extendedHeatFlow_of_pos _ _ hβ, extendedHeatFlow_of_pos _ _ hβ, upperHeatFlow_def,
        upperHeatFlow_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j < k
      · rw [ite_eq_left hjk, ite_eq_left hjk]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      · simp [hjk]
    · have hβ' := not_lt.mp hβ
      rw [extendedHeatFlow_of_nonpos _ _ hβ', extendedHeatFlow_of_nonpos _ _ hβ', lowerHeatFlow_def,
        lowerHeatFlow_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hkj : k < j
      · rw [ite_eq_left hkj, ite_eq_left hkj]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      · simp [hkj]

/-- Evaluation of `flowLinearMap`. -/
@[simp, grind =]
theorem flowLinearMap_apply {d : ℕ} (ε p : Fin d → ℝ) (β : ℝ) :
    flowLinearMap ε β p = extendedHeatFlow ε p β := by rfl

/-- Affine-section characterization and $(d - 2)$-dimensional tangent space of the constant-contact-
temperature fiber $\{p \in \mathrm{openSimplex}\ d \mid \beta_{\mathrm{c}}(p) = \beta_0\}$ passing
through `population (systemGibbs ε β₀)`. -/
theorem constantContactTemperature_fiber_and_finrank {d : ℕ} (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) (β₀ : ℝ) :
    {p ∈ openSimplex d | contactTemperature ε p = β₀} =
      {p ∈ openSimplex d |
        p - population (systemGibbs ε β₀) ∈
          LinearMap.ker (sumLinearMap d) ⊓ LinearMap.ker (flowLinearMap ε β₀)} ∧
      Module.finrank ℝ
        ↥(LinearMap.ker (sumLinearMap d) ⊓ LinearMap.ker (flowLinearMap ε β₀)) = d - 2 := by
  have : NeZero d := ⟨by omega⟩
  constructor
  · ext p
    simp only [Set.mem_sep_iff, Submodule.mem_inf, LinearMap.mem_ker, map_sub]
    constructor
    · rintro ⟨hp, rfl⟩
      refine ⟨hp, ?_, ?_⟩
      · change (∑ j, p j) - ∑ j, population (systemGibbs ε (contactTemperature ε p)) j = 0
        rw [hp.2, sum_population_eq_one (isDensityMatrix_systemGibbs ε _), sub_self]
      · change extendedHeatFlow ε p (contactTemperature ε p) -
            extendedHeatFlow ε (population (systemGibbs ε (contactTemperature ε p)))
              (contactTemperature ε p) = 0
        rw [extendedHeatFlow_contactTemperature hε (fun j ↦ (hp.1 j).le)
          ⟨⟨0, by omega⟩, by dsimp; omega, hp.1 _⟩ ⟨⟨1, by omega⟩, Nat.zero_lt_one, hp.1 _⟩,
          extendedHeatFlow_systemGibbs_self, sub_self]
    · rintro ⟨hp, _, hflow⟩
      refine ⟨hp, ?_⟩
      have h0 : extendedHeatFlow ε p β₀ = 0 := by
        change flowLinearMap ε β₀ p = 0
        linarith [hflow, show flowLinearMap ε β₀ (population (systemGibbs ε β₀)) = 0 from
          extendedHeatFlow_systemGibbs_self ε β₀]
      exact ((extendedHeatFlow_eq_zero_iff_eq_contactTemperature hε (fun j ↦ (hp.1 j).le)
        ⟨⟨0, by omega⟩, by dsimp; omega, hp.1 _⟩
        ⟨⟨1, by omega⟩, Nat.zero_lt_one, hp.1 _⟩).mp h0).symm
  · let L : (Fin d → ℝ) →ₗ[ℝ] ℝ × ℝ := (sumLinearMap d).prod (flowLinearMap ε β₀)
    have hker : LinearMap.ker (sumLinearMap d) ⊓ LinearMap.ker (flowLinearMap ε β₀) =
        LinearMap.ker L := (LinearMap.ker_prod (sumLinearMap d) (flowLinearMap ε β₀)).symm
    rw [hker]
    let u₁ : Fin d → ℝ := population (systemGibbs ε β₀)
    let u₂ : Fin d → ℝ :=
      population (eigenstateDensity (0 : Fin d)) - population (eigenstateDensity (lastIdx d))
    have hu₁ : L u₁ = (1, 0) := Prod.ext
      (sum_population_eq_one (isDensityMatrix_systemGibbs ε β₀))
      (extendedHeatFlow_systemGibbs_self ε β₀)
    set c : ℝ := flowLinearMap ε β₀ u₂
    have hc_pos : 0 < c := by
      change 0 < flowLinearMap ε β₀ (population (eigenstateDensity 0) -
        population (eigenstateDensity (lastIdx d)))
      rw [map_sub, flowLinearMap_apply, flowLinearMap_apply]
      linarith [extendedHeatFlow_eigenstateDensity_zero_pos hd hε β₀,
        extendedHeatFlow_eigenstateDensity_lastIdx_neg hd hε β₀]
    have hu₂ : L u₂ = (0, c) := Prod.ext (by
      change sumLinearMap d (population (eigenstateDensity 0) -
        population (eigenstateDensity (lastIdx d))) = 0
      rw [map_sub]
      change (∑ j, population (eigenstateDensity 0) j) -
        ∑ j, population (eigenstateDensity (lastIdx d)) j = 0
      rw [sum_population_eq_one (isDensityMatrix_eigenstateDensity 0),
        sum_population_eq_one (isDensityMatrix_eigenstateDensity (lastIdx d)), sub_self]) rfl
    have hsurj : Function.Surjective L := fun ⟨a, b⟩ ↦
      ⟨a • u₁ + (b / c) • u₂, by
        rw [map_add, map_smul, map_smul, hu₁, hu₂]
        ext <;> simp [hc_pos.ne']⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
      Module.finrank_self, Module.finrank_fin_fun] at hrn
    omega

/-- Local analytic implicit-function branch on complex matrix space
$\mathrm{Fin}\ d \to \mathrm{Fin}\ d \to \mathbb{C} \cong \mathbb{C}^{d^2}$ (`\label{51.1}`,
Sec. 5.1, L1084–1089): at any non-extremal density matrix $\rho_0$ with $\beta_0 > 0$ and
$Q_{\mathrm{A}}^+(\rho_0, \beta_0) = 0$, there exist open neighborhoods $U$ of $\rho_0$ and
$V \subseteq (0, \infty)$ of $\beta_0$ and a real-analytic implicit function $\beta_{\mathrm{loc}}$
on $U$ with $\beta_{\mathrm{loc}}(\rho_0) = \beta_0$, $\beta_{\mathrm{loc}}(U) \subseteq V$,
unique zero equivalence on $U \times V$, and agreement with `stateContactTemperature` for all
density matrices in $U$. -/
theorem exists_analyticOnNhd_matrix_contactTemperature {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) {ρ₀ : Matrix (Fin d) (Fin d) ℂ}
    (hρ₀ : ρ₀.IsDensityMatrix) (h0 : ρ₀ ≠ eigenstateDensity 0)
    (hlast : ρ₀ ≠ eigenstateDensity (lastIdx d))
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hroot₀ : upperHeatFlow ε (population ρ₀) β₀ = 0) :
    ∃ (U : Set (Fin d → Fin d → ℂ)) (V : Set ℝ) (βMap : (Fin d → Fin d → ℂ) → ℝ),
      IsOpen U ∧ (fun i j ↦ ρ₀ i j) ∈ U ∧ IsOpen V ∧ β₀ ∈ V ∧ V ⊆ Set.Ioi 0 ∧
      βMap (fun i j ↦ ρ₀ i j) = β₀ ∧ AnalyticOnNhd ℝ βMap U ∧
      (∀ R ∈ U, βMap R ∈ V) ∧
      (∀ R ∈ U, ∀ β' ∈ V, upperHeatFlow ε (fun j ↦ (R j j).re) β' = 0 ↔ β' = βMap R) ∧
      (∀ R : Matrix (Fin d) (Fin d) ℂ, R.IsDensityMatrix → (fun i j ↦ R i j) ∈ U →
        stateContactTemperature ε R = βMap (fun i j ↦ R i j)) := by
  let R₀ : Fin d → Fin d → ℂ := fun i j ↦ ρ₀ i j
  let P_lin : (Fin d → Fin d → ℂ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun R j ↦ (R j j).re
      map_add' := fun A B ↦ by ext j; simp
      map_smul' := fun c A ↦ by ext j; simp }
  let P : (Fin d → Fin d → ℂ) →L[ℝ] (Fin d → ℝ) :=
    P_lin.mkContinuous 1 fun R ↦ by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg R)).2 fun j ↦ ?_
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm (R j j)).trans
        ((norm_le_pi_norm (R j) j).trans (norm_le_pi_norm R j))
  have hP₀ : P R₀ = population ρ₀ := by ext j; rw [population_apply]; rfl
  let f : (Fin d → Fin d → ℂ) × ℝ → ℝ := fun q ↦ upperHeatFlow ε (P q.1) q.2
  let φ : (Fin d → Fin d → ℂ) × ℝ →L[ℝ] (Fin d → ℝ) × ℝ :=
    P.prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hf_an : AnalyticAt ℝ f (R₀, β₀) :=
    (analyticOnNhd_joint_upperHeatFlow ε (φ (R₀, β₀)) (Set.mem_univ _)).comp
      (φ.analyticOnNhd Set.univ (R₀, β₀) (Set.mem_univ _))
  have hf0 : f (R₀, β₀) = 0 := by dsimp [f]; rw [hP₀, hroot₀]
  have hne := (isNonExtremalPopulations_population_iff hρ₀).mpr ⟨h0, hlast⟩
  obtain ⟨j₁, hj₁_lt, hpj₁⟩ := exists_lt_last_pos_of_isNonExtremalPopulations hne
  obtain ⟨j₂, hj₂_gt, hpj₂⟩ := exists_pos_idx_pos_of_isNonExtremalPopulations hne
  have hp0 := (isNonExtremalPopulations_iff.mp hne).1
  have hderiv : deriv (fun y ↦ f (R₀, y)) β₀ ≠ 0 := by
    have hfun : (fun y ↦ f (R₀, y)) = upperHeatFlow ε (population ρ₀) := by
      ext y; dsimp [f]; rw [hP₀]
    rw [hfun]
    exact (deriv_upperHeatFlow_neg hε hp0 ⟨j₁, hj₁_lt, hpj₁⟩ β₀).ne
  obtain ⟨U₀, V₀, βMap, hU₀, hR₀U₀, hV₀, hβ₀V₀, hβMap0, hβMap_an, hβMapV₀, hfg⟩ :=
    hf_an.exists_analyticOnNhd_implicit_scalar hf0 hderiv
  let V : Set ℝ := V₀ ∩ Set.Ioi 0
  have hV_open : IsOpen V := hV₀.inter isOpen_Ioi
  have hβ₀V : β₀ ∈ V := ⟨hβ₀V₀, hβ₀⟩
  let W_pos : Set (Fin d → Fin d → ℂ) :=
    ((ContinuousLinearMap.proj (R := ℝ) j₁ ∘L P) ⁻¹' Set.Ioi 0) ∩
      ((ContinuousLinearMap.proj (R := ℝ) j₂ ∘L P) ⁻¹' Set.Ioi 0)
  have hW_open : IsOpen W_pos :=
    (isOpen_Ioi.preimage ((ContinuousLinearMap.proj (R := ℝ) j₁ ∘L P).continuous)).inter
      (isOpen_Ioi.preimage ((ContinuousLinearMap.proj (R := ℝ) j₂ ∘L P).continuous))
  let U : Set (Fin d → Fin d → ℂ) := (U₀ ∩ (βMap ⁻¹' Set.Ioi 0)) ∩ W_pos
  have hU_open : IsOpen U :=
    (hβMap_an.continuousOn.isOpen_inter_preimage hU₀ isOpen_Ioi).inter hW_open
  have hR₀U : R₀ ∈ U := ⟨⟨hR₀U₀, by simp [hβMap0, hβ₀]⟩, by
    refine ⟨?_, ?_⟩
    · change 0 < P R₀ j₁; rw [hP₀]; exact hpj₁
    · change 0 < P R₀ j₂; rw [hP₀]; exact hpj₂⟩
  refine ⟨U, V, βMap, hU_open, hR₀U, hV_open, hβ₀V, Set.inter_subset_right, hβMap0,
    hβMap_an.mono (Set.inter_subset_left.trans Set.inter_subset_left),
    fun R hR ↦ ⟨hβMapV₀ R hR.1.1, hR.1.2⟩,
    fun R hR β' hβ' ↦ hfg R hR.1.1 β' hβ'.1, fun R hR hRU ↦ ?_⟩
  let r : Fin d → Fin d → ℂ := fun i j ↦ R i j
  have hβ_pos : 0 < βMap r := hRU.1.2
  have hup0 : upperHeatFlow ε (population R) (βMap r) = 0 := by
    have hPr : P r = population R := by ext j; rw [population_apply]; rfl
    rw [← hPr]
    exact (hfg r hRU.1.1 (βMap r) (hβMapV₀ r hRU.1.1)).2 rfl
  have hext0 : extendedHeatFlow ε (population R) (βMap r) = 0 := by
    rwa [extendedHeatFlow_of_pos _ _ hβ_pos]
  have hRj₁ : 0 < population R j₁ := by
    rw [population_apply]
    exact show 0 < P r j₁ from hRU.2.1
  have hRj₂ : 0 < population R j₂ := by
    rw [population_apply]
    exact show 0 < P r j₂ from hRU.2.2
  rw [stateContactTemperature_def]
  exact ((extendedHeatFlow_eq_zero_iff_eq_contactTemperature hε (population_nonneg hR.posSemidef)
    ⟨j₁, hj₁_lt, hRj₁⟩ ⟨j₂, hj₂_gt, hRj₂⟩).mp hext0).symm

/-- Matrix-IFT branch specialized at the system Gibbs state `systemGibbs ε β` for `0 < β`
(`\label{51.1}`, Sec. 5.1, L1085–1089). -/
theorem exists_analyticOnNhd_matrix_contactTemperature_systemGibbs {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) {ε : Fin d → ℝ} (hε : StrictMono ε) {β : ℝ} (hβ : 0 < β) :
    ∃ (U : Set (Fin d → Fin d → ℂ)) (V : Set ℝ) (βMap : (Fin d → Fin d → ℂ) → ℝ),
      IsOpen U ∧ (fun i j ↦ systemGibbs ε β i j) ∈ U ∧ IsOpen V ∧ β ∈ V ∧ V ⊆ Set.Ioi 0 ∧
      βMap (fun i j ↦ systemGibbs ε β i j) = β ∧ AnalyticOnNhd ℝ βMap U ∧
      (∀ R ∈ U, βMap R ∈ V) ∧
      (∀ R ∈ U, ∀ β' ∈ V, upperHeatFlow ε (fun j ↦ (R j j).re) β' = 0 ↔ β' = βMap R) ∧
      (∀ R : Matrix (Fin d) (Fin d) ℂ, R.IsDensityMatrix → (fun i j ↦ R i j) ∈ U →
        stateContactTemperature ε R = βMap (fun i j ↦ R i j)) := by
  have hpos : ∀ j : Fin d, 0 < population (systemGibbs ε β) j := fun j ↦ by
    rw [population_systemGibbs]
    exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  have hne0 : systemGibbs ε β ≠ eigenstateDensity 0 := by
    intro h
    have hp := congrArg (fun M ↦ population M (lastIdx d)) h
    have h0_ne : (lastIdx d : Fin d) ≠ 0 := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [val_lastIdx, Fin.val_zero] at hv
      omega
    rw [population_eigenstateDensity, ite_eq_right h0_ne] at hp
    exact (hpos (lastIdx d)).ne' hp
  have hnelast : systemGibbs ε β ≠ eigenstateDensity (lastIdx d) := by
    intro h
    have hp := congrArg (fun M ↦ population M 0) h
    have h0_ne : (0 : Fin d) ≠ lastIdx d := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [val_lastIdx, Fin.val_zero] at hv
      omega
    rw [population_eigenstateDensity, ite_eq_right h0_ne] at hp
    exact (hpos 0).ne' hp
  have hroot : upperHeatFlow ε (population (systemGibbs ε β)) β = 0 := by
    have h := extendedHeatFlow_systemGibbs_self ε β
    rwa [extendedHeatFlow_of_pos _ _ hβ] at h
  exact exists_analyticOnNhd_matrix_contactTemperature hε (isDensityMatrix_systemGibbs ε β)
    hne0 hnelast hβ hroot

end ContactTemperatureTheory

end Papers.arxiv_2606_31969

end
