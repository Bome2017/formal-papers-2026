module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Cira E G Otiniano, Carolyne
   Brito, Enzo Brasil, "Conditional copula representations and extremal bounds for multivariate
   statistical functionals", arXiv:2607.26256, https://arxiv.org/abs/2607.26256. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Multivariate.FrechetLower
public import PaperLib.Probability.Copula.Multivariate.Measure
public import PaperLib.Probability.Copula.Multivariate.Survival
public import PaperLib.Probability.ConvexOrder.Supermodular
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Quantile

/-!
# Core Definitions for Conditional Copula Representations and Extremal Bounds

This module defines the fundamental operators and predicates for the formalization of
`arXiv:2607.26256` (*Conditional copula representations and extremal bounds for multivariate
statistical functionals*):

* Survival copula alternating-sum formula and its equivalence with `MultivariateCopula.survival`.
* Copula expectation operators (`copulaExpectation`, `multivariateCopulaExpectation`,
  `condCopulaExpectation`), marginal-fixed functionals (`copulaFunctional`,
  `multivariateCopulaFunctional`), and conditional quantile integrands (`bivariateCondIntegrand`,
  `multivariateCondIntegrand`).
* Coordinate finite difference operators (`finDiffCoord`, `subsetFinDiff`, `iterFinDiff`),
  top-order `Δ`-antitonicity (`IsDeltaAntitonicTop`), multi-order alternating `Δ`-antitonicity
  (`IsAlternatingDeltaAntitonic`), and bivariate equivalence with `IsSupermodular2D`.
* Fréchet–Hoeffding upper and lower bound characterization (`frechetLowerFun` copula iff `n ≤ 2`).

## Main declarations

* `Papers.«arxiv-2607.26256».survivalCopulaAlt`,
  `Papers.«arxiv-2607.26256».survivalCopulaAlt_eq_survival`: alternating-sum representation of the
  `n`-dimensional survival copula.
* `Papers.«arxiv-2607.26256».copulaFunctional`,
  `Papers.«arxiv-2607.26256».multivariateCopulaFunctional`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand`,
  `Papers.«arxiv-2607.26256».multivariateCondIntegrand`: marginal-fixed expectation functionals and
  conditional copula integrands.
* `Papers.«arxiv-2607.26256».finDiffCoord`, `Papers.«arxiv-2607.26256».subsetFinDiff`,
  `Papers.«arxiv-2607.26256».iterFinDiff`, `Papers.«arxiv-2607.26256».IsDeltaAntitonicTop`,
  `Papers.«arxiv-2607.26256».IsAlternatingDeltaAntitonic`: finite differences and `Δ`-antitonicity.

## Source correspondence

* Section 2 (`\label{sect:2}`), lines 130–290: survival copula formula (`survivalCopulaAlt`) and
  conditional expectation operators (`copulaExpectation`, `multivariateCopulaExpectation`,
  `condCopulaExpectation`, `bivariateCondIntegrand`, `multivariateCondIntegrand`).
* Section 3 (`\label{sect:3}`), Eq. (`\label{id-exp-cop}`), Definition (`\label{antitonic-def}`),
  and lines 963–990: `multivariateCopulaFunctional`, `finDiffCoord`, `iterFinDiff`,
  `IsDeltaAntitonicTop`, `IsAlternatingDeltaAntitonic`, and
  `isMultivariateCopula_frechetLowerFun_iff_two`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2607_26256

/-! ### 1. Survival Copula Alternating-Sum Representation -/

/-- Auxiliary argument vector `w^{(J)}_i = 1 - u_i 𝟙_J(i)` appearing in the `n`-dimensional
survival copula inclusion–exclusion formula. -/
def survivalArg {n : ℕ} (u : Fin n → unitInterval) (J : Finset (Fin n)) : Fin n → unitInterval :=
  fun i ↦ if i ∈ J then unitInterval.symm (u i) else 1

/-- Definitional unfolding of `survivalArg`. -/
theorem survivalArg_def {n : ℕ} (u : Fin n → unitInterval) (J : Finset (Fin n)) :
    survivalArg u J = fun i ↦ if i ∈ J then unitInterval.symm (u i) else 1 := (rfl)

/-- Coordinatewise evaluation of `survivalArg`. -/
@[simp, grind =]
theorem survivalArg_apply {n : ℕ} (u : Fin n → unitInterval) (J : Finset (Fin n)) (i : Fin n) :
    survivalArg u J i = if i ∈ J then unitInterval.symm (u i) else 1 := (rfl)

/-- `survivalArg u J` agrees with `boxVertex (fun i ↦ unitInterval.symm (u i)) 1 J`. -/
theorem survivalArg_eq_boxVertex {n : ℕ} (u : Fin n → unitInterval) (J : Finset (Fin n)) :
    survivalArg u J = boxVertex (fun i ↦ unitInterval.symm (u i)) 1 J := by
  ext i; simp [survivalArg_apply, boxVertex_apply]

/-- The `n`-dimensional survival copula given by the inclusion–exclusion alternating sum
`1 + ∑_{k=1}^n (-1)^k ∑_{|J|=k} C(w^{(J)}_1, ..., w^{(J)}_n)`. -/
def survivalCopulaAlt {n : ℕ} (C : MultivariateCopula n) (u : Fin n → unitInterval) : ℝ :=
  1 + ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k *
    ∑ J ∈ Finset.univ.powersetCard k, C (survivalArg u J)

/-- Definitional unfolding of `survivalCopulaAlt`. -/
theorem survivalCopulaAlt_def {n : ℕ} (C : MultivariateCopula n) (u : Fin n → unitInterval) :
    survivalCopulaAlt C u = 1 + ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k *
      ∑ J ∈ Finset.univ.powersetCard k, C (survivalArg u J) := (rfl)

/-- For `n ≥ 1`, the alternating-sum formula `survivalCopulaAlt C u` coincides identically with
the survival copula `C.survival u`. -/
theorem survivalCopulaAlt_eq_survival {n : ℕ} [NeZero n] (C : MultivariateCopula n)
    (u : Fin n → unitInterval) :
    survivalCopulaAlt C u = C.survival u := by
  rw [survivalCopulaAlt_def, C.survival_apply, hyperrectVol_def]
  have h0 : (-1 : ℝ) ^ (∅ : Finset (Fin n)).card *
      C (boxVertex (fun i ↦ unitInterval.symm (u i)) 1 ∅) = 1 := by
    simp [C.map_one]
  have hsplit : ∑ S : Finset (Fin n),
      (-1 : ℝ) ^ S.card * C (boxVertex (fun i ↦ unitInterval.symm (u i)) 1 S) =
      (-1 : ℝ) ^ (∅ : Finset (Fin n)).card *
        C (boxVertex (fun i ↦ unitInterval.symm (u i)) 1 ∅) +
      ∑ S ∈ Finset.univ.erase ∅,
        (-1 : ℝ) ^ S.card * C (boxVertex (fun i ↦ unitInterval.symm (u i)) 1 S) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
  rw [hsplit, h0]
  congr 1
  have hcard : Finset.univ.erase (∅ : Finset (Fin n)) =
      (Finset.Icc 1 n).biUnion (fun k ↦ Finset.univ.powersetCard k) := by
    ext S
    simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro hne
      refine ⟨S.card, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne), ?_⟩, rfl⟩
      have hle := Finset.card_le_univ S
      simp only [Fintype.card_fin] at hle
      exact hle
    · rintro ⟨k, ⟨hk1, _⟩, rfl⟩
      exact Finset.nonempty_iff_ne_empty.mp (Finset.card_ne_zero.mp (Nat.ne_of_gt hk1))
  rw [hcard, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [Finset.mem_powersetCard] at hJ
    rw [hJ.2, survivalArg_eq_boxVertex]
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ hne ?_
    rw [Finset.mem_powersetCard] at hS₁ hS₂
    exact hS₁.2.symm.trans hS₂.2

/-- Bivariate specialization (`n = 2`) of the survival copula formula:
`C.survival ![u, v] = u + v - 1 + C ![1 - u, 1 - v]`. -/
theorem bivariate_survival_apply (C : MultivariateCopula 2) (u v : unitInterval) :
    C.survival ![u, v] = (u : ℝ) + v - 1 + C ![unitInterval.symm u, unitInterval.symm v] := by
  have h0 : C.survival ![u, v] = MultivariateCopula.equivBivariate C.survival u v :=
    (MultivariateCopula.equivBivariate_apply C.survival u v).symm
  rw [h0, C.equivBivariate_survival, Copula.survival_apply, MultivariateCopula.equivBivariate_apply]

/-- Trivariate specialization (`n = 3`) of the survival copula formula. -/
theorem trivariate_survival_apply (C : MultivariateCopula 3) (u v w : unitInterval) :
    C.survival ![u, v, w] = (u : ℝ) + v + w - 2 +
      C ![unitInterval.symm u, unitInterval.symm v, 1] +
      C ![unitInterval.symm u, 1, unitInterval.symm w] +
      C ![1, unitInterval.symm v, unitInterval.symm w] -
      C ![unitInterval.symm u, unitInterval.symm v, unitInterval.symm w] :=
  C.survival_three_apply u v w

/-! ### 2. Copula Expectation Operators and Marginal-Fixed Functionals -/

/-- Expectation `𝔼_C[Y]` of `Y : ℝ × ℝ → ℝ` with respect to the canonical bivariate copula
measure `C.measure`. -/
def copulaExpectation (C : Copula) (Y : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p, Y p ∂C.measure

/-- Definitional unfolding of `copulaExpectation`. -/
theorem copulaExpectation_def (C : Copula) (Y : ℝ × ℝ → ℝ) :
    copulaExpectation C Y = ∫ p, Y p ∂C.measure := (rfl)

/-- Expectation `𝔼_C[Y]` of `Y : (Fin d → ℝ) → ℝ` with respect to the canonical `d`-dimensional
copula measure `C.measure`. -/
def multivariateCopulaExpectation {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (Y : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ u, Y u ∂C.measure

/-- Definitional unfolding of `multivariateCopulaExpectation`. -/
theorem multivariateCopulaExpectation_def {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (Y : (Fin d → ℝ) → ℝ) :
    multivariateCopulaExpectation C Y = ∫ u, Y u ∂C.measure := (rfl)

/-- Conditional expectation `𝔼_{C_{2|1}(· | u)}[Y]` of `Y : ℝ → ℝ` at conditioning level `u`,
computed via the canonical conditional quantile `C.condQuantile u t`. -/
def condCopulaExpectation (C : Copula) (u : ℝ) (Y : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Y (C.condQuantile u t)

/-- Definitional unfolding of `condCopulaExpectation`. -/
theorem condCopulaExpectation_def (C : Copula) (u : ℝ) (Y : ℝ → ℝ) :
    condCopulaExpectation C u Y = ∫ t in (0 : ℝ)..1, Y (C.condQuantile u t) := (rfl)

/-- Bivariate marginal-fixed functional `π_g(C) = ∫ g(F₁⁻¹(u), F₂⁻¹(v)) dC(u, v)`. -/
def copulaFunctional (μ ν : Measure ℝ) (g : ℝ × ℝ → ℝ) (C : Copula) : ℝ :=
  ∫ p, g (μ.quantile p.1, ν.quantile p.2) ∂C.measure

/-- Definitional unfolding of `copulaFunctional`. -/
theorem copulaFunctional_def (μ ν : Measure ℝ) (g : ℝ × ℝ → ℝ) (C : Copula) :
    copulaFunctional μ ν g C = ∫ p, g (μ.quantile p.1, ν.quantile p.2) ∂C.measure := (rfl)

/-- Multivariate marginal-fixed functional `π_g(C) = ∫ g(F₁⁻¹(u₁), ..., F_d⁻¹(u_d)) dC(u)`. -/
def multivariateCopulaFunctional {d : ℕ} [NeZero d] (μ : Fin d → Measure ℝ)
    (g : (Fin d → ℝ) → ℝ) (C : MultivariateCopula d) : ℝ :=
  ∫ u, g (fun i ↦ (μ i).quantile (u i)) ∂C.measure

/-- Definitional unfolding of `multivariateCopulaFunctional`. -/
theorem multivariateCopulaFunctional_def {d : ℕ} [NeZero d] (μ : Fin d → Measure ℝ)
    (g : (Fin d → ℝ) → ℝ) (C : MultivariateCopula d) :
    multivariateCopulaFunctional μ g C =
      ∫ u, g (fun i ↦ (μ i).quantile (u i)) ∂C.measure := (rfl)

/-- Bivariate conditional integrand `h_g(u) = ∫₀¹ g(F₁⁻¹(u), F₂⁻¹(C.condQuantile u t)) dt`. -/
def bivariateCondIntegrand (μ ν : Measure ℝ) (g : ℝ × ℝ → ℝ) (C : Copula) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, g (μ.quantile u, ν.quantile (C.condQuantile u t))

/-- Definitional unfolding of `bivariateCondIntegrand`. -/
theorem bivariateCondIntegrand_def (μ ν : Measure ℝ) (g : ℝ × ℝ → ℝ) (C : Copula) (u : ℝ) :
    bivariateCondIntegrand μ ν g C u =
      ∫ t in (0 : ℝ)..1, g (μ.quantile u, ν.quantile (C.condQuantile u t)) := (rfl)

/-- Multivariate conditional integrand `h_g(u₁, ..., u_m)` obtained by integrating
`g(F₁⁻¹(u₁), ..., F_m⁻¹(u_m), F_{m+1}⁻¹(v))` against the regular conditional distribution of the
last coordinate of `C.measure` given the first `m` coordinates. -/
def multivariateCondIntegrand {m : ℕ} (μ : Fin (m + 1) → Measure ℝ)
    (g : (Fin (m + 1) → ℝ) → ℝ) (C : MultivariateCopula (m + 1)) (u : Fin m → ℝ) : ℝ :=
  ∫ v, g (fun i ↦ (μ i).quantile ((Fin.snoc u v : Fin (m + 1) → ℝ) i))
    ∂(condDistrib (fun x : Fin (m + 1) → ℝ ↦ x (Fin.last m))
      (fun x : Fin (m + 1) → ℝ ↦ Fin.init x) C.measure u)

/-- Definitional unfolding of `multivariateCondIntegrand`. -/
theorem multivariateCondIntegrand_def {m : ℕ} (μ : Fin (m + 1) → Measure ℝ)
    (g : (Fin (m + 1) → ℝ) → ℝ) (C : MultivariateCopula (m + 1)) (u : Fin m → ℝ) :
    multivariateCondIntegrand μ g C u =
      ∫ v, g (fun i ↦ (μ i).quantile ((Fin.snoc u v : Fin (m + 1) → ℝ) i))
        ∂(condDistrib (fun x : Fin (m + 1) → ℝ ↦ x (Fin.last m))
          (fun x : Fin (m + 1) → ℝ ↦ Fin.init x) C.measure u) := (rfl)

/-! ### 3. Finite Difference Operators and `Δ`-Antitonicity -/

/-- Coordinate finite difference operator
`Δ^i_{a, b} g(x) = g(x[i ↦ b]) - g(x[i ↦ a])`. -/
def finDiffCoord {n : ℕ} (i : Fin n) (a b : ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  g (Function.update x i b) - g (Function.update x i a)

/-- Definitional unfolding of `finDiffCoord`. -/
theorem finDiffCoord_def {n : ℕ} (i : Fin n) (a b : ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    finDiffCoord i a b g x = g (Function.update x i b) - g (Function.update x i a) := (rfl)

/-- Coordinate finite difference operators commute across distinct coordinates `i ≠ j`. -/
theorem finDiffCoord_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a₁ b₁ a₂ b₂ : ℝ)
    (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    finDiffCoord i a₁ b₁ (finDiffCoord j a₂ b₂ g) x =
      finDiffCoord j a₂ b₂ (finDiffCoord i a₁ b₁ g) x := by
  simp only [finDiffCoord_def, Function.update_comm hij]
  ring

/-- Vertex of a real hyperrectangle `[a, b]` indexed by a subset `S ⊆ I` relative to base point
`x`: takes `a i` for `i ∈ S`, `b i` for `i ∈ I \ S`, and `x i` for `i ∉ I`. -/
def subsetBoxPoint {n : ℕ} (I S : Finset (Fin n)) (a b x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ S then a i else if i ∈ I then b i else x i

/-- Definitional unfolding of `subsetBoxPoint`. -/
theorem subsetBoxPoint_def {n : ℕ} (I S : Finset (Fin n)) (a b x : Fin n → ℝ) :
    subsetBoxPoint I S a b x =
      fun i ↦ if i ∈ S then a i else if i ∈ I then b i else x i := (rfl)

/-- Subset-indexed iterated finite difference `(◯_{i ∈ I} Δ^i_{a_i, b_i}) g(x)`, defined via the
exact alternating hyperrectangle sum over subsets `S ⊆ I`. -/
def subsetFinDiff {n : ℕ} (I : Finset (Fin n)) (a b : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ S ∈ I.powerset, (-1 : ℝ) ^ S.card * g (subsetBoxPoint I S a b x)

/-- Definitional unfolding of `subsetFinDiff`. -/
theorem subsetFinDiff_def {n : ℕ} (I : Finset (Fin n)) (a b : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    subsetFinDiff I a b g x =
      ∑ S ∈ I.powerset, (-1 : ℝ) ^ S.card * g (subsetBoxPoint I S a b x) := (rfl)

/-- Empty-subset finite difference is evaluation `g x`. -/
@[simp, grind =]
theorem subsetFinDiff_empty {n : ℕ} (a b : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    subsetFinDiff ∅ a b g x = g x := by
  simp [subsetFinDiff_def, subsetBoxPoint_def]

/-- Inserting an element `i ∉ I` into `subsetFinDiff` applies `finDiffCoord i (a i) (b i)`. -/
theorem subsetFinDiff_insert {n : ℕ} {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I)
    (a b : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    subsetFinDiff (insert i I) a b g x = finDiffCoord i (a i) (b i) (subsetFinDiff I a b g) x := by
  rw [subsetFinDiff_def, finDiffCoord_def, subsetFinDiff_def, subsetFinDiff_def]
  rw [Finset.powerset_insert, Finset.sum_union]
  · have h1 : ∑ S ∈ I.powerset, (-1 : ℝ) ^ S.card * g (subsetBoxPoint (insert i I) S a b x) =
        ∑ S ∈ I.powerset,
          (-1 : ℝ) ^ S.card * g (subsetBoxPoint I S a b (Function.update x i (b i))) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      congr 2
      ext j
      simp only [subsetBoxPoint_def, Finset.mem_insert, Function.update_apply]
      by_cases hj : j = i
      · subst hj
        have hjS : j ∉ S := fun hmem ↦ hi (Finset.mem_powerset.mp hS hmem)
        simp [hjS]
      · simp [hj]
    have h2 : ∑ S ∈ I.powerset.image (insert i),
        (-1 : ℝ) ^ S.card * g (subsetBoxPoint (insert i I) S a b x) =
        -∑ S ∈ I.powerset,
          (-1 : ℝ) ^ S.card * g (subsetBoxPoint I S a b (Function.update x i (a i))) := by
      rw [Finset.sum_image, ← Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hiS : i ∉ S := fun hmem ↦ hi (Finset.mem_powerset.mp hS hmem)
        rw [Finset.card_insert_of_notMem hiS, pow_succ', neg_one_mul, neg_mul]
        congr 3
        ext j
        simp only [subsetBoxPoint_def, Finset.mem_insert, Function.update_apply]
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [hj]
      · intro S₁ hS₁ S₂ hS₂ h_eq
        have h1' : i ∉ S₁ := fun hmem ↦ hi (Finset.mem_powerset.mp hS₁ hmem)
        have h2' : i ∉ S₂ := fun hmem ↦ hi (Finset.mem_powerset.mp hS₂ hmem)
        have := congrArg (fun T ↦ T.erase i) h_eq
        simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
    rw [h1, h2]
    ring
  · refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ ?_
    rcases Finset.mem_image.mp hS₂ with ⟨T, _, rfl⟩
    exact hi (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self i T))

/-- Top-order iterated finite difference `(Δ^1_{a_1, b_1} ∘ ⋯ ∘ Δ^n_{a_n, b_n}) g(x)` over all
coordinates `Finset.univ`. -/
def iterFinDiff {n : ℕ} (a b : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  subsetFinDiff Finset.univ a b g x

/-- Definitional unfolding of `iterFinDiff`. -/
theorem iterFinDiff_def {n : ℕ} (a b : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    iterFinDiff a b g x = subsetFinDiff Finset.univ a b g x := (rfl)

/-- The top-order iterated finite difference `iterFinDiff a b g x` is independent of the dummy
base vector `x`. -/
theorem iterFinDiff_indep_base {n : ℕ} (a b : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ)
    (x y : Fin n → ℝ) :
    iterFinDiff a b g x = iterFinDiff a b g y := by
  simp only [iterFinDiff_def, subsetFinDiff_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 2; ext i; simp [subsetBoxPoint_def]

/-- Explicit 2D formula for `iterFinDiff`:
`(Δ^1_{a₀, b₀} ∘ Δ^2_{a₁, b₁}) g = g(b₀, b₁) - g(b₀, a₁) - g(a₀, b₁) + g(a₀, a₁)`. -/
theorem iterFinDiff_two_eq (a b : Fin 2 → ℝ) (g : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    iterFinDiff a b g x =
      g ![b 0, b 1] - g ![b 0, a 1] - g ![a 0, b 1] + g ![a 0, a 1] := by
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 (insert 1 ∅) := by
    ext i; fin_cases i <;> simp
  rw [iterFinDiff_def, huniv, subsetFinDiff_insert (by simp)]
  simp only [finDiffCoord_def, subsetFinDiff_insert (by simp : (1 : Fin 2) ∉ (∅ : Finset (Fin 2))),
    subsetFinDiff_empty]
  have h00 : Function.update (Function.update x 0 (b 0)) 1 (b 1) = ![b 0, b 1] := by
    ext j; fin_cases j <;> simp
  have h01 : Function.update (Function.update x 0 (b 0)) 1 (a 1) = ![b 0, a 1] := by
    ext j; fin_cases j <;> simp
  have h10 : Function.update (Function.update x 0 (a 0)) 1 (b 1) = ![a 0, b 1] := by
    ext j; fin_cases j <;> simp
  have h11 : Function.update (Function.update x 0 (a 0)) 1 (a 1) = ![a 0, a 1] := by
    ext j; fin_cases j <;> simp
  rw [h00, h01, h10, h11]
  ring

/-- Top-order `Δ`-antitonicity (Definition `antitonic-def` of `arXiv:2607.26256`):
for every hyperrectangle `∏_{i=1}^n [a_i, b_i]` with `a_i < b_i` and every `x ∈ ℝ^n`,
`(Δ^1_{a_1, b_1} ∘ ⋯ ∘ Δ^n_{a_n, b_n}) g(x) ≥ 0`. -/
def IsDeltaAntitonicTop {n : ℕ} (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃a b : Fin n → ℝ⦄, (∀ i, a i < b i) → ∀ x : Fin n → ℝ, 0 ≤ iterFinDiff a b g x

/-- Definitional unfolding of `IsDeltaAntitonicTop`. -/
theorem isDeltaAntitonicTop_def {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    IsDeltaAntitonicTop g ↔
      ∀ ⦃a b : Fin n → ℝ⦄, (∀ i, a i < b i) → ∀ x : Fin n → ℝ, 0 ≤ iterFinDiff a b g x :=
  Iff.rfl

/-- In dimension `n = 2`, `IsDeltaAntitonicTop g` is equivalent to `IsSupermodular2D`
for `(x, y) ↦ g ![x, y]`. -/
theorem isDeltaAntitonicTop_two_iff_isSupermodular2D (g : (Fin 2 → ℝ) → ℝ) :
    IsDeltaAntitonicTop g ↔ IsSupermodular2D (fun x y ↦ g ![x, y]) := by
  rw [isDeltaAntitonicTop_def, isSupermodular2D_iff]
  constructor
  · intro h x₁ x₂ y₁ y₂ hx hy
    rcases eq_or_lt_of_le hx with rfl | hxlt
    · rw [add_comm (g ![x₁, y₁])]
    · rcases eq_or_lt_of_le hy with rfl | hylt
      · rw [add_comm (g ![x₁, y₁])]
      · have hab : ∀ i : Fin 2, (![x₁, y₁] : Fin 2 → ℝ) i < (![x₂, y₂] : Fin 2 → ℝ) i := by
          intro i; fin_cases i <;> simp [hxlt, hylt]
        have hdiff := h hab 0
        rw [iterFinDiff_two_eq] at hdiff
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdiff
        linarith
  · intro h a b hab x
    rw [iterFinDiff_two_eq]
    have h0 := (hab 0).le
    have h1 := (hab 1).le
    have hsm := h h0 h1
    linarith

/-- Multi-order alternating `Δ`-antitonicity (Lux & Papapantoleon 2017, Definition 5.1):
for every nonempty subset `I ⊆ {1, ..., n}`, hyperrectangle `a_i < b_i`, and `x ∈ ℝ^n`,
`0 ≤ (-1)^|I| (◯_{i ∈ I} Δ^i_{a_i, b_i}) g(x)`. -/
def IsAlternatingDeltaAntitonic {n : ℕ} (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃I : Finset (Fin n)⦄, I.Nonempty → ∀ ⦃a b : Fin n → ℝ⦄, (∀ i ∈ I, a i < b i) →
    ∀ x : Fin n → ℝ, 0 ≤ (-1 : ℝ) ^ I.card * subsetFinDiff I a b g x

/-- Definitional unfolding of `IsAlternatingDeltaAntitonic`. -/
theorem isAlternatingDeltaAntitonic_def {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    IsAlternatingDeltaAntitonic g ↔
      ∀ ⦃I : Finset (Fin n)⦄, I.Nonempty → ∀ ⦃a b : Fin n → ℝ⦄, (∀ i ∈ I, a i < b i) →
        ∀ x : Fin n → ℝ, 0 ≤ (-1 : ℝ) ^ I.card * subsetFinDiff I a b g x :=
  Iff.rfl

/-! ### 4. Fréchet–Hoeffding Bounds Characterization -/

/-- The Fréchet–Hoeffding upper bound `M_n` is an `n`-copula for every `n ≥ 1` (`[NeZero n]`),
whereas the lower bound `W_n` (`frechetLowerFun n`) is an `n`-copula iff `n ≤ 2`
(in particular, `n = 2` for `n ≥ 2`). -/
theorem isMultivariateCopula_frechetLowerFun_iff_two {n : ℕ} (hn : 2 ≤ n) :
    IsMultivariateCopula n (frechetLowerFun n) ↔ n = 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [isMultivariateCopula_frechetLowerFun_iff]
  omega

end Papers.arxiv_2607_26256
