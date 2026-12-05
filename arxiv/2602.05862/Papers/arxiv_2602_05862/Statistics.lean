module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2602_05862.Empirical

import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Confidence Bound Predicates, Concentration Constants, and Variance Proxies

This module defines distribution-free upper and lower confidence bounds (`IsDFUCB`, `IsDFLCB`,
`IsUniversalDFUCB`, `IsUniversalDFLCB`, `IsUniformDFUCB`, `IsUniformDFLCB`), explicit
concentration constants (`epsTerm`, `mcEpsTerm`, `r1Const`, `r2Const`, `adaptiveConst`), the
kernel shift modulus (`shiftModulus`), and empirical and population variance proxies (`pairUStat`,
`empSigma`, `popSigma`).

## Main declarations

- `Papers.«arxiv-2602.05862».IsDFUCB`, `IsDFLCB`, `IsUniversalDFUCB`, `IsUniversalDFLCB`,
  `IsUniformDFUCB`, `IsUniformDFLCB`
- `Papers.«arxiv-2602.05862».epsTerm`, `mcEpsTerm`, `r1Const`, `r2Const`, `adaptiveConst`
- `Papers.«arxiv-2602.05862».shiftModulus`, `pairUStat`, `empSigma`, `popSigma`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - `\label{def:DF_confidence_bounds}`: `IsDFUCB`, `IsDFLCB`, `IsUniversalDFUCB`,
    `IsUniversalDFLCB`.
  - `\label{sec:uniform_confidence_bounds}`: `IsUniformDFUCB`, `IsUniformDFLCB`.
  - `\label{eqn:hat_sigma}`, `\label{thm:ucb_bandwidth_adaptive}`: `shiftModulus`, `empSigma`,
    `popSigma`, `r1Const`, `r2Const`, `adaptiveConst`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05862

/-! ### 1. Distribution-Free Confidence Bound Predicates -/

section ConfidencePredicates

/-- A (possibly randomized) statistic `U` is a distribution-free upper confidence bound (`DF-UCB`)
for `D` at sample sizes `(n, m)` and confidence level `1 - α`. -/
def IsDFUCB {d n m : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (α : ℝ)
    (U : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ) :
    Prop :=
  ∀ (P Q : Measure (EuclideanSpace ℝ (Fin d))),
    [IsProbabilityMeasure P] → [IsProbabilityMeasure Q] →
      1 - α ≤ (randomizedSampleLaw n m P Q).real {z | D P Q ≤ U z}

theorem isDFUCB_iff {d n m : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (α : ℝ)
    (U : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ) :
    IsDFUCB D α U ↔ ∀ (P Q : Measure (EuclideanSpace ℝ (Fin d))),
      [IsProbabilityMeasure P] → [IsProbabilityMeasure Q] →
        1 - α ≤ (randomizedSampleLaw n m P Q).real {z | D P Q ≤ U z} := by
  rfl

/-- A (possibly randomized) statistic `L` is a distribution-free lower confidence bound (`DF-LCB`)
for `D` at sample sizes `(n, m)` and confidence level `1 - α`. -/
def IsDFLCB {d n m : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (α : ℝ)
    (L : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ) :
    Prop :=
  ∀ (P Q : Measure (EuclideanSpace ℝ (Fin d))),
    [IsProbabilityMeasure P] → [IsProbabilityMeasure Q] →
      1 - α ≤ (randomizedSampleLaw n m P Q).real {z | L z ≤ D P Q}

theorem isDFLCB_iff {d n m : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (α : ℝ)
    (L : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ) :
    IsDFLCB D α L ↔ ∀ (P Q : Measure (EuclideanSpace ℝ (Fin d))),
      [IsProbabilityMeasure P] → [IsProbabilityMeasure Q] →
        1 - α ≤ (randomizedSampleLaw n m P Q).real {z | L z ≤ D P Q} := by
  rfl

/-- A statistic family `U n m` forming a `DF-UCB` uniformly over all `n, m ≥ 1`. -/
def IsUniversalDFUCB {d : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (α : ℝ)
    (U : ∀ n m,
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ) :
    Prop :=
  ∀ n m, 1 ≤ n → 1 ≤ m → IsDFUCB D α (U n m)

theorem isUniversalDFUCB_iff {d : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (α : ℝ)
    (U : ∀ n m,
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ) :
    IsUniversalDFUCB D α U ↔ ∀ n m, 1 ≤ n → 1 ≤ m → IsDFUCB D α (U n m) := by
  rfl

/-- A statistic family `L n m` forming a `DF-LCB` uniformly over all `n, m ≥ 1`. -/
def IsUniversalDFLCB {d : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (α : ℝ)
    (L : ∀ n m,
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ) :
    Prop :=
  ∀ n m, 1 ≤ n → 1 ≤ m → IsDFLCB D α (L n m)

theorem isUniversalDFLCB_iff {d : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (α : ℝ)
    (L : ∀ n m,
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ) :
    IsUniversalDFLCB D α L ↔ ∀ n m, 1 ≤ n → 1 ≤ m → IsDFLCB D α (L n m) := by
  rfl

/-- Uniform `DF-UCB` across a bandwidth set `H ⊆ ℝ`. -/
def IsUniformDFUCB {d n m : ℕ}
    (D : ℝ → Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (H : Set ℝ) (α : ℝ)
    (U : ℝ →
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ) :
    Prop :=
  ∀ (P Q : Measure (EuclideanSpace ℝ (Fin d))),
    [IsProbabilityMeasure P] → [IsProbabilityMeasure Q] →
      1 - α ≤ (randomizedSampleLaw n m P Q).real {z | ∀ h ∈ H, D h P Q ≤ U h z}

theorem isUniformDFUCB_iff {d n m : ℕ}
    (D : ℝ → Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (H : Set ℝ) (α : ℝ)
    (U : ℝ →
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ) :
    IsUniformDFUCB D H α U ↔
      ∀ (P Q : Measure (EuclideanSpace ℝ (Fin d))),
        [IsProbabilityMeasure P] → [IsProbabilityMeasure Q] →
          1 - α ≤ (randomizedSampleLaw n m P Q).real {z | ∀ h ∈ H, D h P Q ≤ U h z} := by
  rfl

/-- Uniform `DF-LCB` across a bandwidth set `H ⊆ ℝ`. -/
def IsUniformDFLCB {d n m : ℕ}
    (D : ℝ → Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (H : Set ℝ) (α : ℝ)
    (L : ℝ →
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ) :
    Prop :=
  ∀ (P Q : Measure (EuclideanSpace ℝ (Fin d))),
    [IsProbabilityMeasure P] → [IsProbabilityMeasure Q] →
      1 - α ≤ (randomizedSampleLaw n m P Q).real {z | ∀ h ∈ H, L h z ≤ D h P Q}

theorem isUniformDFLCB_iff {d n m : ℕ}
    (D : ℝ → Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (H : Set ℝ) (α : ℝ)
    (L : ℝ →
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ) :
    IsUniformDFLCB D H α L ↔
      ∀ (P Q : Measure (EuclideanSpace ℝ (Fin d))),
        [IsProbabilityMeasure P] → [IsProbabilityMeasure Q] →
          1 - α ≤ (randomizedSampleLaw n m P Q).real {z | ∀ h ∈ H, L h z ≤ D h P Q} := by
  rfl

private lemma randomizedSampleLaw_real_fst {d n m : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (S : Set ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)))) :
    (randomizedSampleLaw n m P Q).real (S ×ˢ (univ : Set I)) = (twoSampleLaw n m P Q).real S := by
  rw [randomizedSampleLaw_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    measure_univ, ENNReal.toReal_one, mul_one, ← measureReal_def]

theorem isDFUCB_of_deterministic {d n m : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (α : ℝ)
    (U : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ)
    (hU : ∀ (P Q : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      1 - α ≤ (twoSampleLaw n m P Q).real {p | D P Q ≤ U p}) :
    IsDFUCB D α (fun z ↦ U z.1) := by
  intro P Q _ _
  have hset : {z : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I |
      D P Q ≤ U z.1} = {p | D P Q ≤ U p} ×ˢ (univ : Set I) := by
    ext ⟨p, _⟩; simp
  rw [hset, randomizedSampleLaw_real_fst]
  exact hU P Q

theorem isDFLCB_of_deterministic {d n m : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (α : ℝ)
    (L : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ)
    (hL : ∀ (P Q : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      1 - α ≤ (twoSampleLaw n m P Q).real {p | L p ≤ D P Q}) :
    IsDFLCB D α (fun z ↦ L z.1) := by
  intro P Q _ _
  have hset : {z : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I |
      L z.1 ≤ D P Q} = {p | L p ≤ D P Q} ×ˢ (univ : Set I) := by
    ext ⟨p, _⟩; simp
  rw [hset, randomizedSampleLaw_real_fst]
  exact hL P Q

theorem isUniformDFUCB_of_deterministic {d n m : ℕ}
    (D : ℝ → Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (H : Set ℝ) (α : ℝ)
    (U : ℝ → (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ)
    (hU : ∀ (P Q : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      1 - α ≤ (twoSampleLaw n m P Q).real {p | ∀ h ∈ H, D h P Q ≤ U h p}) :
    IsUniformDFUCB D H α (fun h z ↦ U h z.1) := by
  intro P Q _ _
  have hset : {z : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I |
      ∀ h ∈ H, D h P Q ≤ U h z.1} = {p | ∀ h ∈ H, D h P Q ≤ U h p} ×ˢ (univ : Set I) := by
    ext ⟨p, _⟩; simp
  rw [hset, randomizedSampleLaw_real_fst]
  exact hU P Q

theorem isUniformDFLCB_of_deterministic {d n m : ℕ}
    (D : ℝ → Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ)
    (H : Set ℝ) (α : ℝ)
    (L : ℝ → (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ)
    (hL : ∀ (P Q : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      1 - α ≤ (twoSampleLaw n m P Q).real {p | ∀ h ∈ H, L h p ≤ D h P Q}) :
    IsUniformDFLCB D H α (fun h z ↦ L h z.1) := by
  intro P Q _ _
  have hset : {z : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I |
      ∀ h ∈ H, L h z.1 ≤ D h P Q} = {p | ∀ h ∈ H, L h p ≤ D h P Q} ×ˢ (univ : Set I) := by
    ext ⟨p, _⟩; simp
  rw [hset, randomizedSampleLaw_real_fst]
  exact hL P Q

end ConfidencePredicates

/-! ### 2. Concentration Margin Constants -/

section Constants

/-- Hoeffding/McDiarmid margin `\epsilon_{n, m, \alpha} = \sqrt{\frac{\log(1/\alpha)}{2} (n^{-1}
+ m^{-1})}`. -/
def epsTerm (n m : ℕ) (α : ℝ) : ℝ :=
  √(Real.log (1 / α) / 2 * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹))

theorem epsTerm_def (n m : ℕ) (α : ℝ) :
    epsTerm n m α = √(Real.log (1 / α) / 2 * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)) := by
  rfl

theorem epsTerm_nonneg (n m : ℕ) (α : ℝ) : 0 ≤ epsTerm n m α :=
  Real.sqrt_nonneg _

/-- Monte Carlo margin `\epsilon_{B, \alpha} = \sqrt{\log(1/\alpha) / (2 B)}`. -/
def mcEpsTerm (B : ℕ) (α : ℝ) : ℝ :=
  √(Real.log (1 / α) / (2 * (B : ℝ)))

theorem mcEpsTerm_def (B : ℕ) (α : ℝ) :
    mcEpsTerm B α = √(Real.log (1 / α) / (2 * (B : ℝ))) := by
  rfl

theorem mcEpsTerm_nonneg (B : ℕ) (α : ℝ) : 0 ≤ mcEpsTerm B α :=
  Real.sqrt_nonneg _

/-- Adaptive Bernstein constant `r_{1, \alpha} = \sqrt{2 \log(2 / \alpha)}`. -/
def r1Const (α : ℝ) : ℝ := √(2 * Real.log (2 / α))

theorem r1Const_def (α : ℝ) : r1Const α = √(2 * Real.log (2 / α)) := by rfl

theorem r1Const_nonneg (α : ℝ) : 0 ≤ r1Const α := Real.sqrt_nonneg _

theorem r1Const_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < r1Const α := by
  rw [r1Const_def]
  exact Real.sqrt_pos.2 (mul_pos two_pos (Real.log_pos (by exact (one_lt_div h0).2 (by linarith))))

theorem r1Const_sq {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 2) :
    r1Const α ^ 2 = 2 * Real.log (2 / α) := by
  rw [r1Const_def, Real.sq_sqrt]
  exact mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div h0).2 h1))

/-- Empirical variance concentration constant `r_{2, \alpha} = \sqrt{\log(16 / \alpha)}`. -/
def r2Const (α : ℝ) : ℝ := √(Real.log (16 / α))

theorem r2Const_def (α : ℝ) : r2Const α = √(Real.log (16 / α)) := by rfl

theorem r2Const_nonneg (α : ℝ) : 0 ≤ r2Const α := Real.sqrt_nonneg _

theorem r2Const_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < r2Const α := by
  rw [r2Const_def]
  exact Real.sqrt_pos.2 (Real.log_pos ((one_lt_div h0).2 (by linarith)))

theorem r2Const_sq {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 16) :
    r2Const α ^ 2 = Real.log (16 / α) := by
  rw [r2Const_def, Real.sq_sqrt]
  exact Real.log_nonneg ((one_le_div h0).2 h1)

/-- Combined `O(1 / (n ∧ m))` constant in `adaptiveUCB`. -/
def adaptiveConst (α : ℝ) : ℝ :=
  r1Const α ^ 2 / 3 + 2 * √5 * r1Const α * r2Const α

theorem adaptiveConst_def (α : ℝ) :
    adaptiveConst α = r1Const α ^ 2 / 3 + 2 * √5 * r1Const α * r2Const α := by
  rfl

theorem adaptiveConst_nonneg (α : ℝ) : 0 ≤ adaptiveConst α := by
  rw [adaptiveConst_def]
  have h1 := r1Const_nonneg α
  have h2 := r2Const_nonneg α
  positivity

end Constants

/-! ### 3. Shift Modulus and Variance Proxies -/

section ShiftModulusAndSigma

/-- Kernel shift modulus `\omega_\psi(v) := \dtv(\delta_v \ast \psi, \psi)`. -/
def shiftModulus {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  probTvDist (Measure.dirac v ∗ kernelMeasure ψ) (kernelMeasure ψ)

theorem shiftModulus_def {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    shiftModulus ψ v = probTvDist (Measure.dirac v ∗ kernelMeasure ψ) (kernelMeasure ψ) := by
  rfl

theorem shiftModulus_nonneg {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ shiftModulus ψ v :=
  probTvDist_nonneg _ _

theorem shiftModulus_le_one {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ)
    (v : EuclideanSpace ℝ (Fin d)) : shiftModulus ψ v ≤ 1 := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  rw [shiftModulus_def]
  exact probTvDist_le_one _ _

@[simp]
theorem shiftModulus_zero {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    shiftModulus ψ 0 = 0 := by
  have : SigmaFinite (kernelMeasure ψ) := by rw [kernelMeasure_def]; infer_instance
  rw [shiftModulus_def, Measure.dirac_conv]
  simp

theorem shiftModulus_neg {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ)
    (v : EuclideanSpace ℝ (Fin d)) : shiftModulus ψ (-v) = shiftModulus ψ v := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  rw [shiftModulus_def, shiftModulus_def]
  exact (probTvDist_dirac_conv_self_neg (kernelMeasure ψ) v).symm

/-- Translation identity `blurredTvDist (dirac x) (dirac y) ψ h = shiftModulus ψ (h⁻¹ • (x - y))`
for `h > 0`. -/
theorem blurredTvDist_dirac_dirac {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) (x y : EuclideanSpace ℝ (Fin d)) :
    blurredTvDist (Measure.dirac x) (Measure.dirac y) ψ h =
      shiftModulus ψ (h⁻¹ • (x - y)) := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    { toFun := fun z ↦ h⁻¹ • z
      invFun := fun z ↦ h • z
      left_inv := fun z ↦ by simp [hh.ne']
      right_inv := fun z ↦ by simp [hh.ne']
      measurable_toFun := (continuous_const_smul h⁻¹).measurable
      measurable_invFun := (continuous_const_smul h).measurable }
  have he_apply (z : EuclideanSpace ℝ (Fin d)) : e z = h⁻¹ • z := rfl
  have hk_map : (scaledKernelMeasure ψ h).map e = kernelMeasure ψ := by
    rw [scaledKernelMeasure_def, Measure.map_map e.measurable (continuous_const_smul h).measurable]
    convert Measure.map_id using 2
    ext z
    simp [he_apply, hh.ne']
  have hmap_dirac (a : EuclideanSpace ℝ (Fin d)) :
      (Measure.dirac a ∗ scaledKernelMeasure ψ h).map e =
        Measure.dirac (e a) ∗ kernelMeasure ψ := by
    rw [Measure.dirac_conv, Measure.dirac_conv,
      Measure.map_map e.measurable (measurable_const_add a), ← hk_map,
      Measure.map_map (measurable_const_add (e a)) e.measurable]
    congr 1; ext z
    simp [he_apply, smul_add]
  rw [blurredTvDist_of_pos _ _ _ hh, ← probTvDist_map_eq_of_measurableEquiv e,
    hmap_dirac x, hmap_dirac y, probTvDist_dirac_conv_dirac_conv, shiftModulus_def]
  simp [he_apply, smul_sub]

/-- Integral representation `\omega_\psi(v) = \frac12 \int |\psi(z - v) - \psi(z)| dz`. -/
theorem shiftModulus_eq_half_integral_abs_sub {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) (v : EuclideanSpace ℝ (Fin d)) :
    shiftModulus ψ v = (1 / 2 : ℝ) * ∫ z, |ψ (z - v) - ψ z| := by
  have h0 := blurredTvDist_dirac_dirac hψ zero_lt_one v 0
  simp only [sub_zero, inv_one, one_smul] at h0
  rw [← h0, blurredTvDist_eq_half_integral_abs_sub _ _ hψ zero_lt_one]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp [blurredDensity_def, scaledKernel_def, integral_dirac]

theorem measurable_shiftModulus {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) : Measurable (shiftModulus ψ) := by
  have hjoint : StronglyMeasurable
      (Function.uncurry fun v z : EuclideanSpace ℝ (Fin d) ↦ |ψ (z - v) - ψ z|) := by
    refine (continuous_abs.measurable.comp ?_).stronglyMeasurable
    exact (hψ.measurable.comp (measurable_snd.sub measurable_fst)).sub
      (hψ.measurable.comp measurable_snd)
  have hm :=
    (hjoint.integral_prod_right (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).measurable
  have hmul : Measurable fun v : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ∫ z, |ψ (z - v) - ψ z| :=
    measurable_const.mul hm
  convert hmul using 1
  ext v
  exact shiftModulus_eq_half_integral_abs_sub hψ v

/-- Order-2 U-statistic `\frac{1}{\binom{n}{2}} \sum_{i < j} \omega_\psi((X_i - X_j)/h)^2`. -/
def pairUStat {d n : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((Nat.choose n 2 : ℕ) : ℝ)⁻¹ *
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, shiftModulus ψ (h⁻¹ • (x i - x j)) ^ 2

theorem pairUStat_def {d n : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    pairUStat ψ h x = ((Nat.choose n 2 : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, shiftModulus ψ (h⁻¹ • (x i - x j)) ^ 2 := by
  rfl

theorem pairUStat_nonneg {d n : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : 0 ≤ pairUStat ψ h x := by
  rw [pairUStat_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma sum_Ioi_card_fin (n : ℕ) :
    (∑ i : Fin n, (Finset.Ioi i).card) = Nat.choose n 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
    have h0 : (Finset.Ioi (0 : Fin (n + 1))).card = n := by
      have : Finset.Ioi (0 : Fin (n + 1)) =
          Finset.image Fin.succ (Finset.univ : Finset (Fin n)) := by
        ext k; constructor
        · intro hk
          have hk' : (0 : Fin (n + 1)) < k := Finset.mem_Ioi.1 hk
          have hk1 : 0 < k.1 := hk'
          refine Finset.mem_image.2 ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _,
            Fin.ext (by change k.1 - 1 + 1 = k.1; omega)⟩
        · intro hk
          rcases Finset.mem_image.1 hk with ⟨j, _, rfl⟩
          exact Finset.mem_Ioi.2 (Fin.succ_pos j)
      rw [this, Finset.card_image_of_injective _ (Fin.succ_injective n), Finset.card_univ,
        Fintype.card_fin]
    have hsucc (i : Fin n) : (Finset.Ioi i.succ).card = (Finset.Ioi i).card := by
      have : Finset.Ioi i.succ = Finset.image Fin.succ (Finset.Ioi i) := by
        ext k; constructor
        · intro hk
          have hk' : i.succ < k := Finset.mem_Ioi.1 hk
          have hk1 : i.1 + 1 < k.1 := hk'
          refine Finset.mem_image.2 ⟨⟨k.1 - 1, by omega⟩,
            Finset.mem_Ioi.2 (by change i.1 < k.1 - 1; omega),
            Fin.ext (by change k.1 - 1 + 1 = k.1; omega)⟩
        · intro hk
          rcases Finset.mem_image.1 hk with ⟨j, hj, rfl⟩
          exact Finset.mem_Ioi.2 (Fin.succ_lt_succ_iff.2 (Finset.mem_Ioi.1 hj))
      rw [this, Finset.card_image_of_injective _ (Fin.succ_injective n)]
    simp_rw [h0, hsucc, ih]

private lemma sum_Ioi_one_fin (n : ℕ) :
    (∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, (1 : ℝ)) = (Nat.choose n 2 : ℕ) := by
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum, sum_Ioi_card_fin]

theorem pairUStat_le_one {d n : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ)
    (h : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) : pairUStat ψ h x ≤ 1 := by
  rw [pairUStat_def]
  rcases eq_or_ne (Nat.choose n 2) 0 with hc0 | hcne
  · simp [hc0]
  · have hpos : (0 : ℝ) < (Nat.choose n 2 : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hcne)
    rw [inv_mul_le_iff₀ hpos, mul_one, ← sum_Ioi_one_fin n]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have h0 := shiftModulus_nonneg ψ (h⁻¹ • (x i - x j))
    have h1 := shiftModulus_le_one hψ (h⁻¹ • (x i - x j))
    nlinarith

theorem measurable_pairUStat {d n : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ)
    (h : ℝ) : Measurable (pairUStat ψ h : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ) := by
  have hm : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((Nat.choose n 2 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, shiftModulus ψ (h⁻¹ • (x i - x j)) ^ 2 := by
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ ?_)
    exact ((measurable_shiftModulus hψ).comp ((continuous_const_smul h⁻¹).measurable.comp
      ((measurable_pi_apply i).sub (measurable_pi_apply j)))).pow_const 2
  convert hm using 1
  ext x
  exact pairUStat_def ψ h x

/-- Empirical variance proxy `\hat\Sigma_{n,m}^h` of Equation~\eqref{eqn:hat_sigma}. -/
def empSigma {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * pairUStat ψ h x + (m : ℝ)⁻¹ * pairUStat ψ h y

theorem empSigma_def {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    empSigma ψ h x y = (n : ℝ)⁻¹ * pairUStat ψ h x + (m : ℝ)⁻¹ * pairUStat ψ h y := by
  rfl

theorem empSigma_nonneg {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    0 ≤ empSigma ψ h x y := by
  rw [empSigma_def]
  exact add_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (pairUStat_nonneg ψ h x))
    (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (pairUStat_nonneg ψ h y))

theorem empSigma_le {d n m : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    empSigma ψ h x y ≤ (n : ℝ)⁻¹ + (m : ℝ)⁻¹ := by
  rw [empSigma_def]
  exact add_le_add
    (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg n)) (pairUStat_le_one hψ h x))
    (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg m)) (pairUStat_le_one hψ h y))

theorem measurable_empSigma {d n m : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ)
    (h : ℝ) : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
      (Fin m → EuclideanSpace ℝ (Fin d)) ↦ empSigma ψ h p.1 p.2) := by
  have hm : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
      (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      (n : ℝ)⁻¹ * pairUStat ψ h p.1 + (m : ℝ)⁻¹ * pairUStat ψ h p.2 :=
    (measurable_const.mul ((measurable_pairUStat hψ h).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pairUStat hψ h).comp measurable_snd))
  convert hm using 1
  ext p
  exact empSigma_def ψ h p.1 p.2

/-- Population variance proxy `\tilde\Sigma`. -/
def popSigma {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (n m : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      shiftModulus ψ (h⁻¹ • (p.1 - p.2)) ^ 2 ∂(P.prod P) +
    (m : ℝ)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      shiftModulus ψ (h⁻¹ • (p.1 - p.2)) ^ 2 ∂(Q.prod Q)

theorem popSigma_def {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (n m : ℕ) :
    popSigma P Q ψ h n m =
      (n : ℝ)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          shiftModulus ψ (h⁻¹ • (p.1 - p.2)) ^ 2 ∂(P.prod P) +
        (m : ℝ)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          shiftModulus ψ (h⁻¹ • (p.1 - p.2)) ^ 2 ∂(Q.prod Q) := by
  rfl

theorem popSigma_nonneg {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (n m : ℕ) :
    0 ≤ popSigma P Q ψ h n m := by
  rw [popSigma_def]
  exact add_nonneg
    (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (integral_nonneg fun _ ↦ sq_nonneg _))

theorem popSigma_le {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) (h : ℝ) (n m : ℕ) :
    popSigma P Q ψ h n m ≤ (n : ℝ)⁻¹ + (m : ℝ)⁻¹ := by
  have hint_le (R : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure R] :
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        shiftModulus ψ (h⁻¹ • (p.1 - p.2)) ^ 2 ∂(R.prod R) ≤ 1 := by
    calc ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          shiftModulus ψ (h⁻¹ • (p.1 - p.2)) ^ 2 ∂(R.prod R)
        ≤ ∫ _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂(R.prod R) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (integrable_const _) (Eventually.of_forall fun p ↦ ?_)
          have h0 := shiftModulus_nonneg ψ (h⁻¹ • (p.1 - p.2))
          have h1 := shiftModulus_le_one hψ (h⁻¹ • (p.1 - p.2))
          nlinarith
      _ = 1 := by simp
  rw [popSigma_def]
  exact add_le_add
    (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg n)) (hint_le P))
    (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg m)) (hint_le Q))

end ShiftModulusAndSigma

end Papers.arxiv_2602_05862

