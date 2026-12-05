module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Matthias Ehrhardt, Moulay
   Rchid Sidi Ammi, "A Koopman-PINN Framework for Epidemic Models: Parameter Inference and
   Forecasting", arXiv:2606.15201 (v1), https://arxiv.org/abs/2606.15201. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SEIRSD Compartmental Carriers, Invariant Sets, and Vector Fields

Core state-space constructors, population functionals, biologically feasible domains, and
unnormalized and dimensionless normalized SEIRSD vector fields on `EuclideanSpace ℝ (Fin 5)`.

## Main declarations

* `Papers.arxiv_2606_15201.mkCompartments`: builds a five-compartment state `(S, E, I, R, D)` in
  `EuclideanSpace ℝ (Fin 5)`.
* `Papers.arxiv_2606_15201.livingPop` and `livingPopCLM`: living population
  `N_L = S + E + I + R` and its continuous linear functional.
* `Papers.arxiv_2606_15201.totalPop` and `totalPopCLM`: total population
  `N = S + E + I + R + D` and its continuous linear functional.
* `Papers.arxiv_2606_15201.IsAdmissibleInitial`: initial-state positivity condition
  `S₀ > 0, E₀ > 0, I₀ > 0, R₀ ≥ 0, D₀ ≥ 0`.
* `Papers.arxiv_2606_15201.livingPosDomain`, `omegaSet`, `simplexDelta`: open living-population
  half-space `{N_L > 0}`, total-population simplex slice `Ω`, and open-face normalized simplex `Δ`.
* `Papers.arxiv_2606_15201.seirsdField` and `normalizedField`: unnormalized and dimensionless
  normalized SEIRSD right-hand-side vector fields.

## Source correspondence

* `paper.tex` (`arXiv:2606.15201v1`), Section 2:
  living population (lines 237–240), system (1) (lines 242–250), initial conditions
  (2) (lines 252–254), total population and Equation (3) (lines 298–307),
  normalized system (4)–(6) and simplex `Δ` (lines 323–353).
-/

public section

namespace Papers.arxiv_2606_15201

open Set

/-! ### Five-compartment Euclidean state constructors and coordinate API -/

/-- Constructs a five-compartment epidemic state `(S, E, I, R, D)` in
`EuclideanSpace ℝ (Fin 5)` with indices `0, 1, 2, 3, 4` representing susceptible, exposed,
infected, recovered, and deceased populations or fractions. -/
noncomputable def mkCompartments (S E I R D : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![S, E, I, R, D]

theorem mkCompartments_def (S E I R D : ℝ) :
    mkCompartments S E I R D = WithLp.toLp 2 ![S, E, I, R, D] := by rfl

@[simp]
theorem mkCompartments_zero (S E I R D : ℝ) : mkCompartments S E I R D 0 = S := by rfl

@[simp]
theorem mkCompartments_one (S E I R D : ℝ) : mkCompartments S E I R D 1 = E := by rfl

@[simp]
theorem mkCompartments_two (S E I R D : ℝ) : mkCompartments S E I R D 2 = I := by rfl

@[simp]
theorem mkCompartments_three (S E I R D : ℝ) : mkCompartments S E I R D 3 = R := by rfl

@[simp]
theorem mkCompartments_four (S E I R D : ℝ) : mkCompartments S E I R D 4 = D := by rfl

/-- Coordinatewise extensionality on `EuclideanSpace ℝ (Fin 5)`. -/
theorem compartment_ext {x y : EuclideanSpace ℝ (Fin 5)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) (h4 : x 4 = y 4) :
    x = y := by
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

@[simp]
theorem mkCompartments_eta (x : EuclideanSpace ℝ (Fin 5)) :
    mkCompartments (x 0) (x 1) (x 2) (x 3) (x 4) = x :=
  compartment_ext (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

@[simp]
theorem mkCompartments_zero_vec : mkCompartments 0 0 0 0 0 = 0 :=
  compartment_ext (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

@[simp]
theorem mkCompartments_add (S₁ E₁ I₁ R₁ D₁ S₂ E₂ I₂ R₂ D₂ : ℝ) :
    mkCompartments S₁ E₁ I₁ R₁ D₁ + mkCompartments S₂ E₂ I₂ R₂ D₂ =
      mkCompartments (S₁ + S₂) (E₁ + E₂) (I₁ + I₂) (R₁ + R₂) (D₁ + D₂) :=
  compartment_ext (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

@[simp]
theorem mkCompartments_sub (S₁ E₁ I₁ R₁ D₁ S₂ E₂ I₂ R₂ D₂ : ℝ) :
    mkCompartments S₁ E₁ I₁ R₁ D₁ - mkCompartments S₂ E₂ I₂ R₂ D₂ =
      mkCompartments (S₁ - S₂) (E₁ - E₂) (I₁ - I₂) (R₁ - R₂) (D₁ - D₂) :=
  compartment_ext (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

@[simp]
theorem mkCompartments_smul (c S E I R D : ℝ) :
    c • mkCompartments S E I R D =
      mkCompartments (c * S) (c * E) (c * I) (c * R) (c * D) :=
  compartment_ext (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

/-- Squared Euclidean norm of a five-compartment state expanded into its five coordinates. -/
theorem norm_sq_eq_sum_compartments (x : EuclideanSpace ℝ (Fin 5)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Fin.sum_univ_five, Real.norm_eq_abs, sq_abs]

/-! ### Living population `N_L` and total population `N` -/

/-- Total living population `N_L = S + E + I + R` (excluding deceased compartment `D`). -/
def livingPop (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  x 0 + x 1 + x 2 + x 3

theorem livingPop_def (x : EuclideanSpace ℝ (Fin 5)) :
    livingPop x = x 0 + x 1 + x 2 + x 3 := by rfl

@[simp]
theorem livingPop_mkCompartments (S E I R D : ℝ) :
    livingPop (mkCompartments S E I R D) = S + E + I + R := by rfl

@[simp]
theorem livingPop_zero : livingPop 0 = 0 := by
  simp [livingPop_def]

@[simp]
theorem livingPop_add (x y : EuclideanSpace ℝ (Fin 5)) :
    livingPop (x + y) = livingPop x + livingPop y := by
  simp only [livingPop_def, PiLp.add_apply]
  ring

@[simp]
theorem livingPop_sub (x y : EuclideanSpace ℝ (Fin 5)) :
    livingPop (x - y) = livingPop x - livingPop y := by
  simp only [livingPop_def, PiLp.sub_apply]
  ring

@[simp]
theorem livingPop_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    livingPop (c • x) = c * livingPop x := by
  simp only [livingPop_def, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Continuous linear map realizing the living population `N_L = S + E + I + R`. -/
noncomputable def livingPopCLM : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 + EuclideanSpace.proj 1 + EuclideanSpace.proj 2 + EuclideanSpace.proj 3

@[simp]
theorem livingPopCLM_apply (x : EuclideanSpace ℝ (Fin 5)) :
    livingPopCLM x = livingPop x := by rfl

/-- Total population `N = S + E + I + R + D` across all five compartments. -/
def totalPop (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  x 0 + x 1 + x 2 + x 3 + x 4

theorem totalPop_def (x : EuclideanSpace ℝ (Fin 5)) :
    totalPop x = x 0 + x 1 + x 2 + x 3 + x 4 := by rfl

@[simp]
theorem totalPop_mkCompartments (S E I R D : ℝ) :
    totalPop (mkCompartments S E I R D) = S + E + I + R + D := by rfl

@[simp]
theorem totalPop_zero : totalPop 0 = 0 := by
  simp [totalPop_def]

@[simp]
theorem totalPop_add (x y : EuclideanSpace ℝ (Fin 5)) :
    totalPop (x + y) = totalPop x + totalPop y := by
  simp only [totalPop_def, PiLp.add_apply]
  ring

@[simp]
theorem totalPop_sub (x y : EuclideanSpace ℝ (Fin 5)) :
    totalPop (x - y) = totalPop x - totalPop y := by
  simp only [totalPop_def, PiLp.sub_apply]
  ring

@[simp]
theorem totalPop_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    totalPop (c • x) = c * totalPop x := by
  simp only [totalPop_def, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Relation `N_L = N - D` between living population, total population, and deceased count. -/
theorem livingPop_eq_totalPop_sub_deceased (x : EuclideanSpace ℝ (Fin 5)) :
    livingPop x = totalPop x - x 4 := by
  simp only [livingPop_def, totalPop_def]
  ring

/-- Continuous linear map realizing the total population `N = S + E + I + R + D`. -/
noncomputable def totalPopCLM : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
  livingPopCLM + EuclideanSpace.proj 4

@[simp]
theorem totalPopCLM_apply (x : EuclideanSpace ℝ (Fin 5)) :
    totalPopCLM x = totalPop x := by rfl

/-! ### Initial conditions, feasible region, and invariant simplex slices -/

/-- Admissible unnormalized initial state `S₀ > 0, E₀ > 0, I₀ > 0, R₀ ≥ 0, D₀ ≥ 0`. -/
def IsAdmissibleInitial (x₀ : EuclideanSpace ℝ (Fin 5)) : Prop :=
  0 < x₀ 0 ∧ 0 < x₀ 1 ∧ 0 < x₀ 2 ∧ 0 ≤ x₀ 3 ∧ 0 ≤ x₀ 4

@[simp]
theorem isAdmissibleInitial_iff {x₀ : EuclideanSpace ℝ (Fin 5)} :
    IsAdmissibleInitial x₀ ↔ 0 < x₀ 0 ∧ 0 < x₀ 1 ∧ 0 < x₀ 2 ∧ 0 ≤ x₀ 3 ∧ 0 ≤ x₀ 4 := by
  rfl

/-- Every admissible initial state has nonnegative coordinates across all five compartments. -/
theorem IsAdmissibleInitial.coord_nonneg {x₀ : EuclideanSpace ℝ (Fin 5)}
    (hx₀ : IsAdmissibleInitial x₀) (j : Fin 5) : 0 ≤ x₀ j := by
  rcases hx₀ with ⟨h0, h1, h2, h3, h4⟩
  fin_cases j <;> dsimp
  · exact h0.le
  · exact h1.le
  · exact h2.le
  · exact h3
  · exact h4

/-- Every admissible initial state has strictly positive living population `N_L(x₀) > 0`. -/
theorem IsAdmissibleInitial.livingPop_pos {x₀ : EuclideanSpace ℝ (Fin 5)}
    (hx₀ : IsAdmissibleInitial x₀) : 0 < livingPop x₀ := by
  rcases hx₀ with ⟨h0, h1, h2, h3, -⟩
  rw [livingPop_def]
  linarith

/-- Every admissible initial state has strictly positive total population `N(x₀) > 0`. -/
theorem IsAdmissibleInitial.totalPop_pos {x₀ : EuclideanSpace ℝ (Fin 5)}
    (hx₀ : IsAdmissibleInitial x₀) : 0 < totalPop x₀ := by
  rcases hx₀ with ⟨h0, h1, h2, h3, h4⟩
  rw [totalPop_def]
  linarith

/-- Biologically feasible open half-space `{x | 0 < livingPop x}` where incidence `S I / N_L` is
non-singular. -/
def livingPosDomain : Set (EuclideanSpace ℝ (Fin 5)) :=
  {x | 0 < livingPop x}

@[simp]
theorem mem_livingPosDomain_iff {x : EuclideanSpace ℝ (Fin 5)} :
    x ∈ livingPosDomain ↔ 0 < livingPop x := by rfl

/-- `livingPosDomain` is an open subset of `EuclideanSpace ℝ (Fin 5)`. -/
theorem isOpen_livingPosDomain : IsOpen livingPosDomain :=
  isOpen_lt continuous_const livingPopCLM.continuous

/-- `livingPosDomain` is a convex subset of `EuclideanSpace ℝ (Fin 5)`. -/
theorem convex_livingPosDomain : Convex ℝ livingPosDomain := by
  intro x hx y hy a b ha hb hab
  rw [mem_livingPosDomain_iff] at hx hy ⊢
  rw [livingPop_add, livingPop_smul, livingPop_smul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢
    subst hab
    simpa using hy
  · have h1 : 0 < a * livingPop x := mul_pos ha_pos hx
    have h2 : 0 ≤ b * livingPop y := mul_nonneg hb hy.le
    linarith

/-- Total-population simplex slice `Ω(N₀) = {x ∈ ℝ₊⁵ | S + E + I + R + D = N₀}`. -/
def omegaSet (N₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {x | (∀ j : Fin 5, 0 ≤ x j) ∧ totalPop x = N₀}

@[simp]
theorem mem_omegaSet_iff {N₀ : ℝ} {x : EuclideanSpace ℝ (Fin 5)} :
    x ∈ omegaSet N₀ ↔ (∀ j : Fin 5, 0 ≤ x j) ∧ totalPop x = N₀ := by rfl

/-- Every coordinate of a state in `omegaSet N₀` lies in `[0, N₀]`. -/
theorem coord_le_of_mem_omegaSet {N₀ : ℝ} {x : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ omegaSet N₀) (j : Fin 5) : x j ≤ N₀ := by
  rcases hx with ⟨hnn, htot⟩
  have h0 := hnn 0
  have h1 := hnn 1
  have h2 := hnn 2
  have h3 := hnn 3
  have h4 := hnn 4
  rw [totalPop_def] at htot
  fin_cases j <;> dsimp <;> linarith

/-- Every admissible initial condition belongs to `omegaSet (totalPop x₀)`. -/
theorem IsAdmissibleInitial.mem_omegaSet {x₀ : EuclideanSpace ℝ (Fin 5)}
    (hx₀ : IsAdmissibleInitial x₀) : x₀ ∈ omegaSet (totalPop x₀) :=
  ⟨hx₀.coord_nonneg, rfl⟩

/-- Normalized open-face epidemic simplex `Δ = {x ∈ ℝ₊⁵ | s + e + i + r + d = 1 ∧ d < 1}`. -/
def simplexDelta : Set (EuclideanSpace ℝ (Fin 5)) :=
  {x | (∀ j : Fin 5, 0 ≤ x j) ∧ totalPop x = 1 ∧ x 4 < 1}

@[simp]
theorem mem_simplexDelta_iff {x : EuclideanSpace ℝ (Fin 5)} :
    x ∈ simplexDelta ↔ (∀ j : Fin 5, 0 ≤ x j) ∧ totalPop x = 1 ∧ x 4 < 1 := by rfl

/-- Every state in `simplexDelta` belongs to `omegaSet 1`. -/
theorem mem_omegaSet_one_of_mem_simplexDelta {x : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ simplexDelta) : x ∈ omegaSet 1 :=
  ⟨hx.1, hx.2.1⟩

/-- Every state in `simplexDelta` has `livingPop x = 1 - x 4`. -/
theorem livingPop_eq_one_sub_of_mem_simplexDelta {x : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ simplexDelta) : livingPop x = 1 - x 4 := by
  rw [livingPop_eq_totalPop_sub_deceased, hx.2.1]

/-- Every state in `simplexDelta` has strictly positive living fraction `0 < livingPop x`. -/
theorem simplexDelta_subset_livingPosDomain : simplexDelta ⊆ livingPosDomain := by
  intro x hx
  rw [mem_livingPosDomain_iff, livingPop_eq_one_sub_of_mem_simplexDelta hx]
  linarith [hx.2.2]

/-- Every coordinate of a state in `simplexDelta` is bounded between `0` and `1`. -/
theorem coord_mem_Icc_of_mem_simplexDelta {x : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ simplexDelta) (j : Fin 5) : x j ∈ Icc (0 : ℝ) 1 :=
  ⟨hx.1 j, coord_le_of_mem_omegaSet (mem_omegaSet_one_of_mem_simplexDelta hx) j⟩

/-! ### Unnormalized and normalized SEIRSD vector fields -/

/-- Right-hand-side vector field of the unnormalized five-compartment SEIRSD epidemic system:
`S' = -β S I / N_L + α R`, `E' = β S I / N_L - σ E`, `I' = σ E - (γ + μ) I`,
`R' = γ I - α R`, `D' = μ I`. -/
noncomputable def seirsdField (β σ γ μ α : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  mkCompartments
    (-β * (x 0 * x 2 / livingPop x) + α * x 3)
    (β * (x 0 * x 2 / livingPop x) - σ * x 1)
    (σ * x 1 - (γ + μ) * x 2)
    (γ * x 2 - α * x 3)
    (μ * x 2)

theorem seirsdField_def (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    seirsdField β σ γ μ α x =
      mkCompartments
        (-β * (x 0 * x 2 / livingPop x) + α * x 3)
        (β * (x 0 * x 2 / livingPop x) - σ * x 1)
        (σ * x 1 - (γ + μ) * x 2)
        (γ * x 2 - α * x 3)
        (μ * x 2) := by rfl

@[simp]
theorem seirsdField_zero (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    seirsdField β σ γ μ α x 0 = -β * (x 0 * x 2 / livingPop x) + α * x 3 := by rfl

@[simp]
theorem seirsdField_one (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    seirsdField β σ γ μ α x 1 = β * (x 0 * x 2 / livingPop x) - σ * x 1 := by rfl

@[simp]
theorem seirsdField_two (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    seirsdField β σ γ μ α x 2 = σ * x 1 - (γ + μ) * x 2 := by rfl

@[simp]
theorem seirsdField_three (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    seirsdField β σ γ μ α x 3 = γ * x 2 - α * x 3 := by rfl

@[simp]
theorem seirsdField_four (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    seirsdField β σ γ μ α x 4 = μ * x 2 := by rfl

/-- Pointwise conservation identity: the sum of all five components of `seirsdField` vanishes. -/
@[simp]
theorem totalPop_seirsdField (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    totalPop (seirsdField β σ γ μ α x) = 0 := by
  simp only [seirsdField_def, totalPop_mkCompartments]
  ring

/-- Pointwise living-population rate identity: the sum of the first four components of
`seirsdField` equals `-μ I`. -/
@[simp]
theorem livingPop_seirsdField (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    livingPop (seirsdField β σ γ μ α x) = -μ * x 2 := by
  simp only [seirsdField_def, livingPop_mkCompartments]
  ring

/-- Degree-one scaling homogeneity of `seirsdField`: multiplying all compartments by a nonzero
scalar `c ≠ 0` scales the vector field by `c`. -/
theorem seirsdField_smul (β σ γ μ α : ℝ) {c : ℝ} (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin 5)) :
    seirsdField β σ γ μ α (c • x) = c • seirsdField β σ γ μ α x := by
  apply compartment_ext <;>
    simp only [seirsdField_zero, seirsdField_one, seirsdField_two, seirsdField_three,
      seirsdField_four, livingPop_smul, PiLp.smul_apply, smul_eq_mul]
  · have hdiv : c * x 0 * (c * x 2) / (c * livingPop x) = c * (x 0 * x 2 / livingPop x) := by
      rw [show c * x 0 * (c * x 2) = c * (c * (x 0 * x 2)) by ring,
        mul_div_mul_left _ _ hc, mul_div_assoc]
    rw [hdiv]
    ring
  · have hdiv : c * x 0 * (c * x 2) / (c * livingPop x) = c * (x 0 * x 2 / livingPop x) := by
      rw [show c * x 0 * (c * x 2) = c * (c * (x 0 * x 2)) by ring,
        mul_div_mul_left _ _ hc, mul_div_assoc]
    rw [hdiv]
    ring
  · ring
  · ring
  · ring

/-- Right-hand-side vector field of the dimensionless normalized SEIRSD system with denominator
`1 - d`: `s' = -β s i / (1 - d) + α r`, `e' = β s i / (1 - d) - σ e`,
`i' = σ e - (γ + μ) i`, `r' = γ i - α r`, and conservation-consistent deceased rate
`d' = μ i`. -/
noncomputable def normalizedField (β σ γ μ α : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  mkCompartments
    (-β * (x 0 * x 2 / (1 - x 4)) + α * x 3)
    (β * (x 0 * x 2 / (1 - x 4)) - σ * x 1)
    (σ * x 1 - (γ + μ) * x 2)
    (γ * x 2 - α * x 3)
    (μ * x 2)

theorem normalizedField_def (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    normalizedField β σ γ μ α x =
      mkCompartments
        (-β * (x 0 * x 2 / (1 - x 4)) + α * x 3)
        (β * (x 0 * x 2 / (1 - x 4)) - σ * x 1)
        (σ * x 1 - (γ + μ) * x 2)
        (γ * x 2 - α * x 3)
        (μ * x 2) := by rfl

@[simp]
theorem normalizedField_zero (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    normalizedField β σ γ μ α x 0 = -β * (x 0 * x 2 / (1 - x 4)) + α * x 3 := by rfl

@[simp]
theorem normalizedField_one (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    normalizedField β σ γ μ α x 1 = β * (x 0 * x 2 / (1 - x 4)) - σ * x 1 := by rfl

@[simp]
theorem normalizedField_two (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    normalizedField β σ γ μ α x 2 = σ * x 1 - (γ + μ) * x 2 := by rfl

@[simp]
theorem normalizedField_three (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    normalizedField β σ γ μ α x 3 = γ * x 2 - α * x 3 := by rfl

@[simp]
theorem normalizedField_four (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    normalizedField β σ γ μ α x 4 = μ * x 2 := by rfl

/-- Pointwise conservation identity for `normalizedField`: `s' + e' + i' + r' + d' = 0`. -/
@[simp]
theorem totalPop_normalizedField (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    totalPop (normalizedField β σ γ μ α x) = 0 := by
  simp only [normalizedField_def, totalPop_mkCompartments]
  ring

/-- Pointwise living-fraction rate identity for `normalizedField`: `s' + e' + i' + r' = -μ i`. -/
@[simp]
theorem livingPop_normalizedField (β σ γ μ α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    livingPop (normalizedField β σ γ μ α x) = -μ * x 2 := by
  simp only [normalizedField_def, livingPop_mkCompartments]
  ring

/-- On the unit-population hyperplane `totalPop x = 1`, `1 - d = livingPop x` and the normalized
vector field `normalizedField` coincides identically with `seirsdField`. -/
theorem normalizedField_eq_seirsdField_of_totalPop_eq_one (β σ γ μ α : ℝ)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : totalPop x = 1) :
    normalizedField β σ γ μ α x = seirsdField β σ γ μ α x := by
  have hL : 1 - x 4 = livingPop x := by
    rw [livingPop_eq_totalPop_sub_deceased, hx]
  simp only [normalizedField_def, seirsdField_def, hL]

end Papers.arxiv_2606_15201
