module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Roy, Atin Gayen, Aditi Kar
   Gangopadhyay, Sugata Gangopadhyay, "Quantum Relative-alpha-Entropies: A Structural and
   Geometric Perspective", arXiv:2604.06908 (v1), https://arxiv.org/abs/2604.06908. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Classical Divergences, Generalized Convexity, Escort States, Channels, and QDPD

This module formalizes the shared classical and quantum information-theoretic carriers and basic
structural properties used across `arXiv:2604.06908v1`
(`Quantum_relative_alpha_enropy.tex`), verified under standard Lean
axioms:

1. Finite-alphabet probability distributions (`ProbabilityTheory.IsProbDist`), classical Rényi
   divergence (`classicalRenyiDivReal`), classical relative `α`-entropy
   (`classicalRelAlphaEntropyReal`, `classicalRelAlphaEntropy`), classical `α`-escort
   distributions (`classicalEscort`), Csiszár `f`-divergence (`classicalFDiv`), and single-sum and
   double-sum classical density power divergences (`classicalDensityPowerDiv`,
   `classicalDensityPowerDivDoubleSum`).
2. Nonlinear generalized convex combinations (`genConvexComb`), generalized convex sets of density
   matrices (`IsGeneralizedConvex`), and the Schatten-normalized generalized convexity factor
   (`genConvexNormFactor`).
3. Quantum `α`-escort density operators (`escortState`), generalized quantum cross-entropy
   (`genCrossEntropy`), and Kraus quantum channels (`krausApply`, `IsKrausChannel`).
4. Nussbaum–Szkoła (NZ) joint distributions (`nzDistLeft`, `nzDistRight`) and `α`-escort NZ
   distributions (`escortNZDistLeft`, `escortNZDistRight`).
5. Quantum Density Power Divergence (`quantumDensityPowerDivReal`, `quantumDensityPowerDiv`).

## Main declarations

- `Papers.arxiv_2604_06908.sum_rpow_pos_of_isProbDist`,
  `Papers.arxiv_2604_06908.classicalRenyiDivReal`,
  `Papers.arxiv_2604_06908.classicalRelAlphaEntropyReal`,
  `Papers.arxiv_2604_06908.classicalRelAlphaEntropy`,
  `Papers.arxiv_2604_06908.classicalEscort`,
  `Papers.arxiv_2604_06908.classicalFDiv`,
  `Papers.arxiv_2604_06908.classicalDensityPowerDiv`,
  `Papers.arxiv_2604_06908.classicalDensityPowerDivDoubleSum`.
- `Papers.arxiv_2604_06908.genConvexComb`,
  `Papers.arxiv_2604_06908.IsGeneralizedConvex`,
  `Papers.arxiv_2604_06908.genConvexNormFactor`.
- `Papers.arxiv_2604_06908.escortState`,
  `Papers.arxiv_2604_06908.IsDensityMatrix.isDensityMatrix_escortState`,
  `Papers.arxiv_2604_06908.PosSemidef.ker_mulVecLin_escortState`,
  `Papers.arxiv_2604_06908.genCrossEntropy`,
  `Papers.arxiv_2604_06908.krausApply`,
  `Papers.arxiv_2604_06908.IsKrausChannel`,
  `Papers.arxiv_2604_06908.IsKrausChannel.isDensityMatrix_krausApply`.
- `Papers.arxiv_2604_06908.nzDistLeft`,
  `Papers.arxiv_2604_06908.nzDistRight`,
  `Papers.arxiv_2604_06908.escortNZDistLeft`,
  `Papers.arxiv_2604_06908.escortNZDistRight`.
- `Papers.arxiv_2604_06908.quantumDensityPowerDivReal`,
  `Papers.arxiv_2604_06908.quantumDensityPowerDiv`.

## Source correspondence

`Quantum_relative_alpha_enropy.tex`:
- Section I, Eqs. (7) and (8), and classical escort transformation:
  `sum_rpow_pos_of_isProbDist`, `classicalRenyiDivReal`, `classicalRelAlphaEntropyReal`,
  `classicalRelAlphaEntropy`, `classicalEscort`, `isProbDist_classicalEscort`.
- Section II, Eq. (12): `classicalFDiv`,
  `classicalFDiv_mul_log_eq_discreteKLDiv`.
- Section III.C, Definition 7 and Lemma 9 (Eq. (20))
  normalization factor: `genConvexComb`, `IsGeneralizedConvex`, `genConvexNormFactor`.
- Section IV, Eq. (22), Remark 8.1, and Examples 1–2: `escortState`,
  `IsDensityMatrix.isDensityMatrix_escortState`, `PosSemidef.ker_mulVecLin_escortState`,
  `genCrossEntropy`, `krausApply`, `IsKrausChannel`, `IsKrausChannel.trace_krausApply`,
  `IsKrausChannel.isDensityMatrix_krausApply`.
- Section V, Nussbaum–Szkoła and escort NZ distributions and Remark 9:
  `nzDistLeft`, `nzDistRight`, `isProbDist_nzDistLeft`,
  `isProbDist_nzDistRight`, `escortNZDistLeft`, `escortNZDistRight`.
- Section VI, Definition 17 and classical density power
  divergence displays: `quantumDensityPowerDivReal`, `quantumDensityPowerDiv`,
  `classicalDensityPowerDiv`, `classicalDensityPowerDivDoubleSum`.
-/

public section

namespace Papers.arxiv_2604_06908

open Matrix
open scoped InnerProductSpace MatrixOrder ComplexOrder

/-! ### Classical Probability Distributions and Classical Divergences -/

section ClassicalDivergences

variable {X : Type*} [Fintype X]

/-- For a finite probability distribution `p` and any real order `α : ℝ`, the power sum
`∑ x, p x ^ α` is strictly positive. -/
theorem sum_rpow_pos_of_isProbDist {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p) (α : ℝ) :
    0 < ∑ x, p x ^ α := by
  obtain ⟨x₀, hx₀⟩ := hp.exists_pos
  exact Finset.sum_pos' (fun x _ ↦ Real.rpow_nonneg (hp.nonneg x) α)
    ⟨x₀, Finset.mem_univ x₀, Real.rpow_pos_of_pos hx₀ α⟩

/-- Classical Rényi divergence of order `α` on a finite alphabet:
`1 / (α - 1) * log (∑ x, p x ^ α * q x ^ (1 - α))`. -/
noncomputable def classicalRenyiDivReal (α : ℝ) (p q : X → ℝ) : ℝ :=
  1 / (α - 1) * Real.log (∑ x, p x ^ α * q x ^ (1 - α))

/-- Definitional expansion of `classicalRenyiDivReal`. -/
theorem classicalRenyiDivReal_def (α : ℝ) (p q : X → ℝ) :
    classicalRenyiDivReal α p q =
      1 / (α - 1) * Real.log (∑ x, p x ^ α * q x ^ (1 - α)) := by rfl

/-- Real-valued classical relative `α`-entropy `J_α(p ‖ q)` on the support-dominated branch:
`α / (1 - α) * log (∑ x, p x * q x ^ (α - 1)) - 1 / (1 - α) * log (∑ x, p x ^ α) +
log (∑ x, q x ^ α)`. -/
noncomputable def classicalRelAlphaEntropyReal (α : ℝ) (p q : X → ℝ) : ℝ :=
  α / (1 - α) * Real.log (∑ x, p x * q x ^ (α - 1)) -
    1 / (1 - α) * Real.log (∑ x, p x ^ α) +
    Real.log (∑ x, q x ^ α)

/-- Definitional expansion of `classicalRelAlphaEntropyReal`. -/
theorem classicalRelAlphaEntropyReal_def (α : ℝ) (p q : X → ℝ) :
    classicalRelAlphaEntropyReal α p q =
      α / (1 - α) * Real.log (∑ x, p x * q x ^ (α - 1)) -
        1 / (1 - α) * Real.log (∑ x, p x ^ α) +
        Real.log (∑ x, q x ^ α) := by rfl

/-- Extended-real classical relative `α`-entropy `J_α(p ‖ q)`, equal to
`classicalRelAlphaEntropyReal α p q` when `∀ x, q x = 0 → p x = 0` and `⊤` otherwise. -/
noncomputable def classicalRelAlphaEntropy (α : ℝ) (p q : X → ℝ) : EReal :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  if ∀ x, q x = 0 → p x = 0 then (classicalRelAlphaEntropyReal α p q : EReal) else ⊤

/-- Definitional expansion of `classicalRelAlphaEntropy`. -/
theorem classicalRelAlphaEntropy_def (α : ℝ) (p q : X → ℝ) :
    classicalRelAlphaEntropy α p q =
      (let _ : DecidableEq ℝ := Classical.decEq ℝ
      if ∀ x, q x = 0 → p x = 0 then (classicalRelAlphaEntropyReal α p q : EReal) else ⊤) := by
  rw [classicalRelAlphaEntropy]

/-- On the support-dominated branch `∀ x, q x = 0 → p x = 0`, `classicalRelAlphaEntropy` coerces
`classicalRelAlphaEntropyReal`. -/
theorem classicalRelAlphaEntropy_of_supp_le {α : ℝ} {p q : X → ℝ}
    (h : ∀ x, q x = 0 → p x = 0) :
    classicalRelAlphaEntropy α p q = (classicalRelAlphaEntropyReal α p q : EReal) := by
  classical
  rw [classicalRelAlphaEntropy_def]
  dsimp only
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

/-- Outside the support-dominated branch `∀ x, q x = 0 → p x = 0`, `classicalRelAlphaEntropy`
equals `⊤`. -/
theorem classicalRelAlphaEntropy_of_not_supp_le {α : ℝ} {p q : X → ℝ}
    (h : ¬∀ x, q x = 0 → p x = 0) :
    classicalRelAlphaEntropy α p q = ⊤ := by
  classical
  rw [classicalRelAlphaEntropy_def]
  dsimp only
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

@[simp]
theorem classicalRelAlphaEntropy_eq_top_iff {α : ℝ} {p q : X → ℝ} :
    classicalRelAlphaEntropy α p q = ⊤ ↔ ¬∀ x, q x = 0 → p x = 0 := by
  classical
  rw [classicalRelAlphaEntropy_def]
  dsimp only
  split_ifs with h
  · exact ⟨by simp, fun h' ↦ absurd h h'⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

@[simp]
theorem classicalRelAlphaEntropy_ne_bot (α : ℝ) (p q : X → ℝ) :
    classicalRelAlphaEntropy α p q ≠ ⊥ := by
  classical
  rw [classicalRelAlphaEntropy_def]
  dsimp only
  split_ifs <;> simp

/-- Classical `α`-escort transformation `p^{(α)}(x) = p(x)^α / ∑_y p(y)^α` of a weight function
`p : X → ℝ`. -/
noncomputable def classicalEscort (α : ℝ) (p : X → ℝ) (x : X) : ℝ :=
  p x ^ α / ∑ y, p y ^ α

/-- Unapplied definitional expansion of `classicalEscort`. -/
theorem classicalEscort_def (α : ℝ) (p : X → ℝ) :
    classicalEscort α p = fun x ↦ p x ^ α / ∑ y, p y ^ α := by rfl

@[simp]
theorem classicalEscort_apply (α : ℝ) (p : X → ℝ) (x : X) :
    classicalEscort α p x = p x ^ α / ∑ y, p y ^ α := by rfl

/-- The `α`-escort transformation preserves finite probability distributions for every `α : ℝ`. -/
theorem isProbDist_classicalEscort {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p) (α : ℝ) :
    ProbabilityTheory.IsProbDist (classicalEscort α p) := by
  have hpos := sum_rpow_pos_of_isProbDist hp α
  refine ⟨fun x ↦ div_nonneg (Real.rpow_nonneg (hp.nonneg x) α) hpos.le, ?_⟩
  simp only [classicalEscort_apply, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- For a probability distribution `p` and `0 < α`, `classicalEscort α p x = 0` if and only if
`p x = 0`. -/
theorem classicalEscort_eq_zero_iff_of_isProbDist {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : 0 < α) (x : X) :
    classicalEscort α p x = 0 ↔ p x = 0 := by
  rw [classicalEscort_apply, div_eq_zero_iff, Real.rpow_eq_zero (hp.nonneg x) hα.ne']
  exact or_iff_left (sum_rpow_pos_of_isProbDist hp α).ne'

/-- Classical Csiszár `f`-divergence `D_f(p ‖ q) = ∑_{x : q(x) ≠ 0} q(x) f(p(x) / q(x))` on a
finite alphabet. -/
noncomputable def classicalFDiv (f : ℝ → ℝ) (p q : X → ℝ) : ℝ :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  ∑ x, if q x = 0 then 0 else q x * f (p x / q x)

/-- Definitional expansion of `classicalFDiv`. -/
theorem classicalFDiv_def (f : ℝ → ℝ) (p q : X → ℝ) :
    classicalFDiv f p q =
      (let _ : DecidableEq ℝ := Classical.decEq ℝ
      ∑ x, if q x = 0 then 0 else q x * f (p x / q x)) := by
  rw [classicalFDiv]

/-- When `p` is absolutely continuous with respect to `q` (`∀ x, q x = 0 → p x = 0`), the
Csiszár `f`-divergence with generator `t ↦ t * log t` coincides with the discrete Kullback–Leibler
divergence `InformationTheory.discreteKLDiv p q`. -/
theorem classicalFDiv_mul_log_eq_discreteKLDiv {p q : X → ℝ}
    (hsupp : ∀ x, q x = 0 → p x = 0) :
    classicalFDiv (fun t : ℝ ↦ t * Real.log t) p q = InformationTheory.discreteKLDiv p q := by
  classical
  rw [classicalFDiv_def, InformationTheory.discreteKLDiv_eq_sum]
  dsimp only
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hqx
  · simp [hsupp x hqx]
  · rw [← mul_assoc, mul_div_cancel₀ _ hqx]

/-- Single-sum classical Basu density power divergence on a finite alphabet:
`α / (1 - α) * ∑ x, p x * q x ^ (α - 1) - 1 / (1 - α) * ∑ x, p x ^ α + ∑ x, q x ^ α`. -/
noncomputable def classicalDensityPowerDiv (α : ℝ) (p q : X → ℝ) : ℝ :=
  α / (1 - α) * ∑ x, p x * q x ^ (α - 1) -
    1 / (1 - α) * ∑ x, p x ^ α +
    ∑ x, q x ^ α

/-- Definitional expansion of `classicalDensityPowerDiv`. -/
theorem classicalDensityPowerDiv_def (α : ℝ) (p q : X → ℝ) :
    classicalDensityPowerDiv α p q =
      α / (1 - α) * ∑ x, p x * q x ^ (α - 1) -
        1 / (1 - α) * ∑ x, p x ^ α +
        ∑ x, q x ^ α := by rfl

/-- Uncoupled double-sum expression for classical density power divergence:
`α / (1 - α) * ∑ x, ∑ y, p x * q y ^ (α - 1) - 1 / (1 - α) * ∑ x, p x ^ α + ∑ y, q y ^ α`. -/
noncomputable def classicalDensityPowerDivDoubleSum (α : ℝ) (p q : X → ℝ) : ℝ :=
  α / (1 - α) * ∑ x, ∑ y, p x * q y ^ (α - 1) -
    1 / (1 - α) * ∑ x, p x ^ α +
    ∑ y, q y ^ α

/-- Definitional expansion of `classicalDensityPowerDivDoubleSum`. -/
theorem classicalDensityPowerDivDoubleSum_def (α : ℝ) (p q : X → ℝ) :
    classicalDensityPowerDivDoubleSum α p q =
      α / (1 - α) * ∑ x, ∑ y, p x * q y ^ (α - 1) -
        1 / (1 - α) * ∑ x, p x ^ α +
        ∑ y, q y ^ α := by rfl

end ClassicalDivergences

/-! ### Generalized Convexity Carriers -/

section GeneralizedConvexity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Nonlinear generalized convex combination
`M_{ρ, σ}^t = (re Tr(ρ^t σ^{1 - t}))⁻¹ • (ρ^t * σ^{1 - t})` of two matrices `ρ` and `σ` at
weight `t : ℝ`. -/
noncomputable def genConvexComb (t : ℝ) (ρ σ : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace)⁻¹ • (ρ ^ t * σ ^ (1 - t))

/-- Definitional expansion of `genConvexComb`. -/
theorem genConvexComb_def (t : ℝ) (ρ σ : Matrix n n 𝕜) :
    genConvexComb t ρ σ =
      (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace)⁻¹ • (ρ ^ t * σ ^ (1 - t)) := by rfl

/-- A set `𝒜` of `n × n` matrices over `𝕜` is *generalized convex* if every element of `𝒜` is a
density matrix and `𝒜` is closed under `genConvexComb t ρ σ` for all `ρ, σ ∈ 𝒜` and
`t ∈ Set.Icc (0 : ℝ) 1`. -/
def IsGeneralizedConvex (𝒜 : Set (Matrix n n 𝕜)) : Prop :=
  𝒜 ⊆ {ρ | ρ.IsDensityMatrix} ∧
    ∀ ⦃ρ⦄, ρ ∈ 𝒜 → ∀ ⦃σ⦄, σ ∈ 𝒜 → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
      genConvexComb t ρ σ ∈ 𝒜

/-- Definitional expansion of `IsGeneralizedConvex`. -/
theorem isGeneralizedConvex_def (𝒜 : Set (Matrix n n 𝕜)) :
    IsGeneralizedConvex 𝒜 =
      (𝒜 ⊆ {ρ | ρ.IsDensityMatrix} ∧
        ∀ ⦃ρ⦄, ρ ∈ 𝒜 → ∀ ⦃σ⦄, σ ∈ 𝒜 → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          genConvexComb t ρ σ ∈ 𝒜) := by rfl

@[simp]
theorem isGeneralizedConvex_iff {𝒜 : Set (Matrix n n 𝕜)} :
    IsGeneralizedConvex 𝒜 ↔
      𝒜 ⊆ {ρ | ρ.IsDensityMatrix} ∧
        ∀ ⦃ρ⦄, ρ ∈ 𝒜 → ∀ ⦃σ⦄, σ ∈ 𝒜 → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          genConvexComb t ρ σ ∈ 𝒜 := by rfl

/-- Every element of a generalized convex set is a density matrix. -/
theorem IsGeneralizedConvex.isDensityMatrix {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ : Matrix n n 𝕜} (hρ : ρ ∈ 𝒜) :
    ρ.IsDensityMatrix :=
  h𝒜.1 hρ

/-- A generalized convex set is closed under `genConvexComb t` for all `t ∈ [0, 1]`. -/
theorem IsGeneralizedConvex.genConvexComb_mem {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ : Matrix n n 𝕜} (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    genConvexComb t ρ σ ∈ 𝒜 :=
  h𝒜.2 hρ hσ ht

/-- For elements `ρ, σ` of a generalized convex set and `t ∈ [0, 1]`, `genConvexComb t ρ σ` is
itself a density matrix. -/
theorem IsGeneralizedConvex.isDensityMatrix_genConvexComb {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ : Matrix n n 𝕜} (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (genConvexComb t ρ σ).IsDensityMatrix :=
  h𝒜.isDensityMatrix (h𝒜.genConvexComb_mem hρ hσ ht)

/-- Schatten-normalized generalized convexity factor
`Z_{ρ, σ}^t = re Tr((((‖ρ‖_α⁻¹ • ρ)^t * (‖σ‖_α⁻¹ • σ)^{1 - t})^α))`. -/
noncomputable def genConvexNormFactor (α t : ℝ) (ρ σ : Matrix n n 𝕜) : ℝ :=
  RCLike.re ((((schattenNorm α ρ)⁻¹ • ρ) ^ t * ((schattenNorm α σ)⁻¹ • σ) ^ (1 - t)) ^ α).trace

/-- Definitional expansion of `genConvexNormFactor`. -/
theorem genConvexNormFactor_def (α t : ℝ) (ρ σ : Matrix n n 𝕜) :
    genConvexNormFactor α t ρ σ =
      RCLike.re
        ((((schattenNorm α ρ)⁻¹ • ρ) ^ t * ((schattenNorm α σ)⁻¹ • σ) ^ (1 - t)) ^ α).trace := by
  rfl

end GeneralizedConvexity

/-! ### Escort Density States and Generalized Cross-Entropy -/

section EscortAndCrossEntropy

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Quantum `α`-escort operator `ρ^{(α)} = (re Tr(ρ^α))⁻¹ • ρ^α`. -/
noncomputable def escortState (α : ℝ) (ρ : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (RCLike.re (ρ ^ α).trace)⁻¹ • (ρ ^ α)

/-- Definitional expansion of `escortState`. -/
theorem escortState_def (α : ℝ) (ρ : Matrix n n 𝕜) :
    escortState α ρ = (RCLike.re (ρ ^ α).trace)⁻¹ • (ρ ^ α) := by rfl

private lemma trace_rpow_eq_sum_eigenvalues {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (α : ℝ) :
    (ρ ^ α).trace = ∑ i, ((hρ.1.eigenvalues i ^ α : ℝ) : 𝕜) := by
  rw [CFC.rpow_eq_cfc_real (nonneg_iff_posSemidef.mpr hρ), hρ.1.trace_cfc]

private lemma re_trace_rpow_eq_sum_eigenvalues {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (α : ℝ) :
    RCLike.re (ρ ^ α).trace = ∑ i, hρ.1.eigenvalues i ^ α := by
  rw [trace_rpow_eq_sum_eigenvalues hρ α, map_sum]
  simp only [RCLike.ofReal_re]

private lemma re_trace_rpow_nonneg {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (α : ℝ) :
    0 ≤ RCLike.re (ρ ^ α).trace := by
  rw [re_trace_rpow_eq_sum_eigenvalues hρ α]
  exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hρ.eigenvalues_nonneg i) α

private lemma re_trace_rpow_pos {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0) (α : ℝ) :
    0 < RCLike.re (ρ ^ α).trace := by
  rw [re_trace_rpow_eq_sum_eigenvalues hρ α]
  have heig_ne : hρ.1.eigenvalues ≠ 0 := mt hρ.1.eigenvalues_eq_zero_iff.mp hρ0
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp heig_ne
  have hpos : 0 < hρ.1.eigenvalues i₀ :=
    lt_of_le_of_ne (hρ.eigenvalues_nonneg i₀) (Ne.symm hi₀)
  exact Finset.sum_pos' (fun i _ ↦ Real.rpow_nonneg (hρ.eigenvalues_nonneg i) α)
    ⟨i₀, Finset.mem_univ i₀, Real.rpow_pos_of_pos hpos α⟩

private lemma posSemidef_rpow {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (α : ℝ) :
    (ρ ^ α).PosSemidef := by
  have h0 : 0 ≤ ρ := nonneg_iff_posSemidef.mpr hρ
  rw [← nonneg_iff_posSemidef, CFC.rpow_eq_cfc_real h0]
  exact cfc_nonneg fun x hx ↦ Real.rpow_nonneg (spectrum_nonneg_of_nonneg h0 hx) α

/-- If `ρ` is positive semidefinite, then `escortState α ρ` is positive semidefinite for every
`α : ℝ`. -/
theorem PosSemidef.posSemidef_escortState {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (α : ℝ) :
    (escortState α ρ).PosSemidef :=
  (posSemidef_rpow hρ α).smul (inv_nonneg.mpr (re_trace_rpow_nonneg hρ α))

/-- For any nonzero positive semidefinite matrix `ρ` and any `α : ℝ`, `escortState α ρ` has unit
trace. -/
theorem PosSemidef.trace_escortState {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0)
    (α : ℝ) :
    (escortState α ρ).trace = 1 := by
  have hpos : 0 < RCLike.re (ρ ^ α).trace := re_trace_rpow_pos hρ hρ0 α
  have htr : (ρ ^ α).trace = ((RCLike.re (ρ ^ α).trace : ℝ) : 𝕜) := by
    rw [re_trace_rpow_eq_sum_eigenvalues hρ α, trace_rpow_eq_sum_eigenvalues hρ α,
      RCLike.ofReal_sum]
  rw [escortState_def, trace_smul, htr, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul,
    ← RCLike.ofReal_mul, RCLike.ofReal_re, inv_mul_cancel₀ hpos.ne', RCLike.ofReal_one]

/-- For any nonzero positive semidefinite matrix `ρ` and any `α : ℝ`, `escortState α ρ` is a
density matrix. -/
theorem PosSemidef.isDensityMatrix_escortState {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (hρ0 : ρ ≠ 0) (α : ℝ) :
    (escortState α ρ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨Papers.arxiv_2604_06908.PosSemidef.posSemidef_escortState hρ α,
      Papers.arxiv_2604_06908.PosSemidef.trace_escortState hρ hρ0 α⟩

/-- If `ρ` is a density matrix, then `escortState α ρ` is a density matrix for every `α : ℝ`. -/
theorem IsDensityMatrix.isDensityMatrix_escortState {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix)
    (α : ℝ) :
    (escortState α ρ).IsDensityMatrix := by
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    have htr := hρ.trace
    simp at htr
  exact Papers.arxiv_2604_06908.PosSemidef.isDensityMatrix_escortState hρ.posSemidef hρ0 α

private lemma mem_ker_mulVecLin_iff_toEuclideanLin {M : Matrix n n 𝕜} (v : n → 𝕜) :
    v ∈ LinearMap.ker M.mulVecLin ↔ M.toEuclideanLin (WithLp.toLp 2 v) = 0 := by
  rw [LinearMap.mem_ker]
  refine ⟨fun hv ↦ ?_, fun hu ↦ congrArg WithLp.ofLp hu⟩
  ext i
  exact congrFun hv i

private lemma ker_mulVecLin_rpow {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) {α : ℝ} (hα : 0 < α) :
    LinearMap.ker (ρ ^ α).mulVecLin = LinearMap.ker ρ.mulVecLin := by
  ext v
  rw [mem_ker_mulVecLin_iff_toEuclideanLin, mem_ker_mulVecLin_iff_toEuclideanLin]
  let u : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
  let b := hρ.1.eigenvectorBasis
  have hH_rpow : (ρ ^ α).IsHermitian := (posSemidef_rpow hρ α).isHermitian
  have heig_rpow (i : n) :
      (ρ ^ α).toEuclideanLin (b i) = ((hρ.1.eigenvalues i ^ α : ℝ) : 𝕜) • b i := by
    rw [CFC.rpow_eq_cfc_real (nonneg_iff_posSemidef.mpr hρ)]
    exact hρ.1.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun t : ℝ ↦ t ^ α)
      (hρ.1.toEuclideanLin_eigenvectorBasis i)
  have hzero_iff (M : Matrix n n 𝕜) :
      M.toEuclideanLin u = 0 ↔ ∀ i, ⟪b i, M.toEuclideanLin u⟫_𝕜 = 0 := by
    refine ⟨fun h0 i ↦ by rw [h0, inner_zero_right], fun hall ↦ ?_⟩
    rw [← b.sum_repr' (M.toEuclideanLin u)]
    simp [hall]
  rw [hzero_iff (ρ ^ α), hzero_iff ρ]
  refine forall_congr' fun i ↦ ?_
  have hinner_ρ :
      ⟪b i, ρ.toEuclideanLin u⟫_𝕜 = (hρ.1.eigenvalues i : 𝕜) * ⟪b i, u⟫_𝕜 := by
    rw [← isSymmetric_toEuclideanLin_iff.mpr hρ.1 (b i) u,
      hρ.1.toEuclideanLin_eigenvectorBasis i, inner_smul_left, RCLike.conj_ofReal]
  have hinner_rpow :
      ⟪b i, (ρ ^ α).toEuclideanLin u⟫_𝕜 =
        ((hρ.1.eigenvalues i ^ α : ℝ) : 𝕜) * ⟪b i, u⟫_𝕜 := by
    rw [← isSymmetric_toEuclideanLin_iff.mpr hH_rpow (b i) u, heig_rpow i, inner_smul_left,
      RCLike.conj_ofReal]
  rw [hinner_rpow, hinner_ρ, mul_eq_zero, mul_eq_zero, RCLike.ofReal_eq_zero,
    RCLike.ofReal_eq_zero, Real.rpow_eq_zero (hρ.eigenvalues_nonneg i) hα.ne']

/-- For any nonzero positive semidefinite matrix `ρ` and `0 < α`, the escort operator
`escortState α ρ` has the same kernel (and hence the same support) as `ρ`. -/
theorem PosSemidef.ker_mulVecLin_escortState {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (hρ0 : ρ ≠ 0) {α : ℝ} (hα : 0 < α) :
    LinearMap.ker (escortState α ρ).mulVecLin = LinearMap.ker ρ.mulVecLin := by
  have hc : (RCLike.re (ρ ^ α).trace)⁻¹ ≠ 0 :=
    inv_ne_zero (re_trace_rpow_pos hρ hρ0 α).ne'
  have hker_smul : LinearMap.ker (escortState α ρ).mulVecLin = LinearMap.ker (ρ ^ α).mulVecLin := by
    ext v
    simp only [escortState_def, LinearMap.mem_ker, mulVecLin_apply, Matrix.smul_mulVec,
      smul_eq_zero, hc, false_or]
  exact hker_smul.trans (ker_mulVecLin_rpow hρ hα)

/-- For any density matrix `ρ` and `0 < α`, `escortState α ρ` has the same kernel as `ρ`. -/
theorem IsDensityMatrix.ker_mulVecLin_escortState {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix)
    {α : ℝ} (hα : 0 < α) :
    LinearMap.ker (escortState α ρ).mulVecLin = LinearMap.ker ρ.mulVecLin := by
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    have htr := hρ.trace
    simp at htr
  exact Papers.arxiv_2604_06908.PosSemidef.ker_mulVecLin_escortState hρ.posSemidef hρ0 hα

/-- Generalized quantum cross-entropy
`C_α(ρ, σ) = α / (1 - α) * log (re Tr(ρ * σ^(α - 1))) + log (re Tr(σ^α))`. -/
noncomputable def genCrossEntropy (α : ℝ) (ρ σ : Matrix n n 𝕜) : ℝ :=
  α / (1 - α) * Real.log (RCLike.re (ρ * σ ^ (α - 1)).trace) +
    Real.log (RCLike.re (σ ^ α).trace)

/-- Definitional expansion of `genCrossEntropy`. -/
theorem genCrossEntropy_def (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    genCrossEntropy α ρ σ =
      α / (1 - α) * Real.log (RCLike.re (ρ * σ ^ (α - 1)).trace) +
        Real.log (RCLike.re (σ ^ α).trace) := by rfl

end EscortAndCrossEntropy

/-! ### Kraus Quantum Channels -/

section KrausChannel

variable {𝕜 ι m n : Type*} [RCLike 𝕜]

/-- Action `Φ(ρ) = ∑ i, K i * ρ * (K i)ᴴ` of a finite Kraus operator family
`K : ι → Matrix n m 𝕜` on a matrix `ρ : Matrix m m 𝕜`. -/
def krausApply [Fintype ι] [Fintype m] (K : ι → Matrix n m 𝕜) (ρ : Matrix m m 𝕜) :
    Matrix n n 𝕜 :=
  ∑ i, K i * ρ * (K i)ᴴ

/-- Definitional expansion of `krausApply`. -/
theorem krausApply_def [Fintype ι] [Fintype m] (K : ι → Matrix n m 𝕜) (ρ : Matrix m m 𝕜) :
    krausApply K ρ = ∑ i, K i * ρ * (K i)ᴴ := by rfl

/-- Applying a Kraus operator family preserves Hermiticity. -/
theorem IsHermitian.krausApply [Fintype ι] [Fintype m] {ρ : Matrix m m 𝕜} (hρ : ρ.IsHermitian)
    (K : ι → Matrix n m 𝕜) :
    (krausApply K ρ).IsHermitian := by
  rw [krausApply_def, IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (isHermitian_mul_mul_conjTranspose (K i) hρ).eq

/-- Applying a Kraus operator family preserves positive semidefiniteness. -/
theorem PosSemidef.krausApply [Fintype ι] [Fintype m] [Finite n] {ρ : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) (K : ι → Matrix n m 𝕜) :
    (krausApply K ρ).PosSemidef := by
  let _ : Fintype n := Fintype.ofFinite n
  rw [krausApply_def]
  exact Finset.sum_induction _ Matrix.PosSemidef
    (fun _ _ hA hB ↦ hA.add hB) PosSemidef.zero
    (fun i _ ↦ hρ.mul_mul_conjTranspose_same (K i))

/-- `IsKrausChannel K` states that the finite Kraus family `K : ι → Matrix n m 𝕜` satisfies the
trace-preserving completeness relation `∑ i, (K i)ᴴ * K i = 1`. -/
def IsKrausChannel [Fintype ι] [DecidableEq m] [Fintype n] (K : ι → Matrix n m 𝕜) : Prop :=
  ∑ i, (K i)ᴴ * K i = 1

/-- Definitional expansion of `IsKrausChannel`. -/
theorem isKrausChannel_def [Fintype ι] [DecidableEq m] [Fintype n] (K : ι → Matrix n m 𝕜) :
    IsKrausChannel K = (∑ i, (K i)ᴴ * K i = 1) := by rfl

@[simp]
theorem isKrausChannel_iff [Fintype ι] [DecidableEq m] [Fintype n] {K : ι → Matrix n m 𝕜} :
    IsKrausChannel K ↔ ∑ i, (K i)ᴴ * K i = 1 := by rfl

/-- A Kraus quantum channel preserves matrix trace: `(krausApply K ρ).trace = ρ.trace`. -/
theorem IsKrausChannel.trace_krausApply [Fintype ι] [Fintype m] [DecidableEq m] [Fintype n]
    {K : ι → Matrix n m 𝕜} (hK : IsKrausChannel K) (ρ : Matrix m m 𝕜) :
    (krausApply K ρ).trace = ρ.trace := by
  calc
    (krausApply K ρ).trace = ∑ i, (K i * ρ * (K i)ᴴ).trace := by
      rw [krausApply_def, trace_sum]
    _ = ∑ i, (((K i)ᴴ * K i) * ρ).trace := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [trace_mul_comm (K i * ρ) (K i)ᴴ, Matrix.mul_assoc]
    _ = ((∑ i, (K i)ᴴ * K i) * ρ).trace := by
      rw [← trace_sum, Finset.sum_mul]
    _ = ρ.trace := by
      rw [isKrausChannel_iff.mp hK, Matrix.one_mul]

/-- A Kraus quantum channel maps density matrices on `m` to density matrices on `n`. -/
theorem IsKrausChannel.isDensityMatrix_krausApply [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] {K : ι → Matrix n m 𝕜} (hK : IsKrausChannel K) {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    (krausApply K ρ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨Papers.arxiv_2604_06908.PosSemidef.krausApply hρ.posSemidef K,
      (hK.trace_krausApply ρ).trans hρ.trace⟩

end KrausChannel

/-! ### Nussbaum–Szkoła and Escort Nussbaum–Szkoła Distributions -/

section NussbaumSzkola

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- Left Nussbaum–Szkoła joint distribution `P(i, j) = p i * ‖⟪x i, y j⟫_𝕜‖²` on `n × n`
associated with weights `p : n → ℝ` and orthonormal bases `x` and `y` of `EuclideanSpace 𝕜 n`. -/
noncomputable def nzDistLeft (p : n → ℝ) (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n))
    (ij : n × n) : ℝ :=
  p ij.1 * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2

/-- Unapplied definitional expansion of `nzDistLeft`. -/
theorem nzDistLeft_def (p : n → ℝ) (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    nzDistLeft p x y = fun ij ↦ p ij.1 * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2 := by rfl

@[simp]
theorem nzDistLeft_apply (p : n → ℝ) (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n))
    (ij : n × n) :
    nzDistLeft p x y ij = p ij.1 * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2 := by rfl

/-- If `p` is a probability distribution on `n`, then `nzDistLeft p x y` is a probability
distribution on `n × n`. -/
theorem isProbDist_nzDistLeft {p : n → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    ProbabilityTheory.IsProbDist (nzDistLeft p x y) := by
  refine ⟨fun ij ↦ mul_nonneg (hp.nonneg ij.1) (sq_nonneg _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [nzDistLeft_apply, ← Finset.mul_sum]
  have hrow (i : n) : ∑ j, ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 1 := by
    have hsymm : ∑ j, ‖⟪x i, y j⟫_𝕜‖ ^ 2 = ∑ j, ‖⟪y j, x i⟫_𝕜‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [norm_inner_symm]
    rw [hsymm, y.sum_sq_norm_inner_right (x i), x.norm_eq_one i, one_pow]
  simp only [hrow, mul_one, hp.sum_eq_one]

/-- Right Nussbaum–Szkoła joint distribution `Q(i, j) = q j * ‖⟪x i, y j⟫_𝕜‖²` on `n × n`
associated with weights `q : n → ℝ` and orthonormal bases `x` and `y` of `EuclideanSpace 𝕜 n`. -/
noncomputable def nzDistRight (q : n → ℝ) (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n))
    (ij : n × n) : ℝ :=
  q ij.2 * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2

/-- Unapplied definitional expansion of `nzDistRight`. -/
theorem nzDistRight_def (q : n → ℝ) (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    nzDistRight q x y = fun ij ↦ q ij.2 * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2 := by rfl

@[simp]
theorem nzDistRight_apply (q : n → ℝ) (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n))
    (ij : n × n) :
    nzDistRight q x y ij = q ij.2 * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2 := by rfl

/-- If `q` is a probability distribution on `n`, then `nzDistRight q x y` is a probability
distribution on `n × n`. -/
theorem isProbDist_nzDistRight {q : n → ℝ} (hq : ProbabilityTheory.IsProbDist q)
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    ProbabilityTheory.IsProbDist (nzDistRight q x y) := by
  refine ⟨fun ij ↦ mul_nonneg (hq.nonneg ij.2) (sq_nonneg _), ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [nzDistRight_apply, ← Finset.mul_sum]
  have hcol (j : n) : ∑ i, ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 1 := by
    rw [x.sum_sq_norm_inner_right (y j), y.norm_eq_one j, one_pow]
  simp only [hcol, mul_one, hq.sum_eq_one]

section EscortNZ

variable [DecidableEq n]

/-- Left `α`-escort Nussbaum–Szkoła distribution
`P^{(α)}(i, j) = p i ^ α / re Tr(ρ^α) * ‖⟪x i, y j⟫_𝕜‖²` on `n × n`. -/
noncomputable def escortNZDistLeft (α : ℝ) (ρ : Matrix n n 𝕜) (p : n → ℝ)
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (ij : n × n) : ℝ :=
  p ij.1 ^ α / RCLike.re (ρ ^ α).trace * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2

/-- Unapplied definitional expansion of `escortNZDistLeft`. -/
theorem escortNZDistLeft_def (α : ℝ) (ρ : Matrix n n 𝕜) (p : n → ℝ)
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    escortNZDistLeft α ρ p x y =
      fun ij ↦ p ij.1 ^ α / RCLike.re (ρ ^ α).trace * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2 := by rfl

@[simp]
theorem escortNZDistLeft_apply (α : ℝ) (ρ : Matrix n n 𝕜) (p : n → ℝ)
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (ij : n × n) :
    escortNZDistLeft α ρ p x y ij =
      p ij.1 ^ α / RCLike.re (ρ ^ α).trace * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2 := by rfl

/-- When `re Tr(ρ^α) = ∑ i, p i ^ α`, `escortNZDistLeft α ρ p x y` agrees with `nzDistLeft`
applied to `classicalEscort α p`. -/
theorem escortNZDistLeft_eq_nzDistLeft_classicalEscort (α : ℝ) {ρ : Matrix n n 𝕜} {p : n → ℝ}
    (htr : RCLike.re (ρ ^ α).trace = ∑ i, p i ^ α)
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    escortNZDistLeft α ρ p x y = nzDistLeft (classicalEscort α p) x y := by
  ext ij
  simp [htr]

/-- Right `α`-escort Nussbaum–Szkoła distribution
`Q^{(α)}(i, j) = q j ^ α / re Tr(σ^α) * ‖⟪x i, y j⟫_𝕜‖²` on `n × n`. -/
noncomputable def escortNZDistRight (α : ℝ) (σ : Matrix n n 𝕜) (q : n → ℝ)
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (ij : n × n) : ℝ :=
  q ij.2 ^ α / RCLike.re (σ ^ α).trace * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2

/-- Unapplied definitional expansion of `escortNZDistRight`. -/
theorem escortNZDistRight_def (α : ℝ) (σ : Matrix n n 𝕜) (q : n → ℝ)
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    escortNZDistRight α σ q x y =
      fun ij ↦ q ij.2 ^ α / RCLike.re (σ ^ α).trace * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2 := by rfl

@[simp]
theorem escortNZDistRight_apply (α : ℝ) (σ : Matrix n n 𝕜) (q : n → ℝ)
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (ij : n × n) :
    escortNZDistRight α σ q x y ij =
      q ij.2 ^ α / RCLike.re (σ ^ α).trace * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2 := by rfl

/-- When `re Tr(σ^α) = ∑ j, q j ^ α`, `escortNZDistRight α σ q x y` agrees with `nzDistRight`
applied to `classicalEscort α q`. -/
theorem escortNZDistRight_eq_nzDistRight_classicalEscort (α : ℝ) {σ : Matrix n n 𝕜} {q : n → ℝ}
    (htr : RCLike.re (σ ^ α).trace = ∑ j, q j ^ α)
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    escortNZDistRight α σ q x y = nzDistRight (classicalEscort α q) x y := by
  ext ij
  simp [htr]

end EscortNZ

end NussbaumSzkola

/-! ### Quantum Density Power Divergence -/

section QuantumDensityPowerDiv

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Real-valued formula for the Quantum Density Power Divergence on the support-dominated branch:
`α / (1 - α) * re Tr(ρ * σ^(α - 1)) - 1 / (1 - α) * re Tr(ρ^α) + re Tr(σ^α)`. -/
noncomputable def quantumDensityPowerDivReal (α : ℝ) (ρ σ : Matrix n n 𝕜) : ℝ :=
  α / (1 - α) * RCLike.re (ρ * σ ^ (α - 1)).trace -
    1 / (1 - α) * RCLike.re (ρ ^ α).trace +
    RCLike.re (σ ^ α).trace

/-- Definitional expansion of `quantumDensityPowerDivReal`. -/
theorem quantumDensityPowerDivReal_def (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    quantumDensityPowerDivReal α ρ σ =
      α / (1 - α) * RCLike.re (ρ * σ ^ (α - 1)).trace -
        1 / (1 - α) * RCLike.re (ρ ^ α).trace +
        RCLike.re (σ ^ α).trace := by rfl

/-- Extended-real Quantum Density Power Divergence `S̄_α(ρ ‖ σ)`, equal to
`quantumDensityPowerDivReal α ρ σ` when `ker σ ≤ ker ρ` (equivalently `supp ρ ≤ supp σ` for
Hermitian matrices) and `⊤` otherwise. -/
noncomputable def quantumDensityPowerDiv (α : ℝ) (ρ σ : Matrix n n 𝕜) : EReal :=
  let _ : Decidable (LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :=
    Classical.propDecidable _
  if LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin then
    (quantumDensityPowerDivReal α ρ σ : EReal)
  else ⊤

/-- Definitional expansion of `quantumDensityPowerDiv`. -/
theorem quantumDensityPowerDiv_def (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    quantumDensityPowerDiv α ρ σ =
      (let _ : Decidable (LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :=
        Classical.propDecidable _
      if LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin then
        (quantumDensityPowerDivReal α ρ σ : EReal)
      else ⊤) := by
  rw [quantumDensityPowerDiv]

/-- On the support-dominated branch `ker σ ≤ ker ρ`, `quantumDensityPowerDiv` coerces
`quantumDensityPowerDivReal`. -/
theorem quantumDensityPowerDiv_of_ker_le {α : ℝ} {ρ σ : Matrix n n 𝕜}
    (h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    quantumDensityPowerDiv α ρ σ = (quantumDensityPowerDivReal α ρ σ : EReal) := by
  classical
  rw [quantumDensityPowerDiv_def]
  dsimp only
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

/-- Outside the support-dominated branch `ker σ ≤ ker ρ`, `quantumDensityPowerDiv` equals `⊤`. -/
theorem quantumDensityPowerDiv_of_not_ker_le {α : ℝ} {ρ σ : Matrix n n 𝕜}
    (h : ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    quantumDensityPowerDiv α ρ σ = ⊤ := by
  classical
  rw [quantumDensityPowerDiv_def]
  dsimp only
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

@[simp]
theorem quantumDensityPowerDiv_eq_top_iff {α : ℝ} {ρ σ : Matrix n n 𝕜} :
    quantumDensityPowerDiv α ρ σ = ⊤ ↔
      ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  classical
  rw [quantumDensityPowerDiv_def]
  dsimp only
  split_ifs with h <;> simp [h]

@[simp]
theorem quantumDensityPowerDiv_ne_bot (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    quantumDensityPowerDiv α ρ σ ≠ ⊥ := by
  classical
  rw [quantumDensityPowerDiv_def]
  dsimp only
  split_ifs <;> simp

end QuantumDensityPowerDiv

end Papers.arxiv_2604_06908
