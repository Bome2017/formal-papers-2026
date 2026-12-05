module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.AiryGroup
public import Papers.arxiv_2610_29935.FourierBasis
public import PaperLib.Analysis.BourgainSpace.PeriodicAiryLinear
public import PaperLib.Probability.VariationalSPDE.CylindricalStop
public import PaperLib.Probability.VariationalSPDE.Solution

/-!
# Stochastic Normal Form Definitions, Solution Concepts, and Truncation Operator

This module defines the algebraic and analytic building blocks of the second-order stochastic
normal form method for the periodic stochastic Korteweg–de Vries equation (`arXiv:2610.29935`):

* **Modulation and frequency-splitting sets**: `modulation` ($\mu(\bar n) = -n^3 + n_1^3 + n_2^3$),
  Galerkin frequency predicate `inMode`, and resonant/non-resonant index predicates `memA1`,
  `memA1c`, `memA2`, `memA2c`, `memA31`, `memA32` (eqs. (1.7), (3.5), (3.13), (3.14), (3.17b)),
  parameterized uniformly by `M : Option ℕ` (`none` = exact equation; `some m` = Galerkin cutoff).
* **Fourier-mode normal form operators**: `opN1Coeff`, `opN11Coeff`, `opN12Coeff`, `opB2Coeff`,
  `opN2Coeff`, `opN21Coeff`, `opN22Coeff`, `opB3Coeff`, `opN31Coeff`, `opN32Coeff`, `opQ2Coeff`,
  `opQ31Coeff`, `opQ32Coeff`, `opGamma2Coeff`, `opGamma31Coeff`, `opGamma32Coeff`.
* **Stochastic convolution and SKdV solution predicates**: `airyNoiseIntegrand`,
  `IsStochConvInter`, `IsStochConvInterZero`, `IsSKdVMildSolOn`, `IsSKdVGlobalMildSol`,
  `IsSKdVAdaptedSolOn`, `IsSKdVAdaptedGlobalSol`, `IsUnconditionallyWellPosedLocal`, and
  `IsUnconditionallyGloballyWellPosed` (Definition 1.1, eqs. (1.2), (2.6), (3.1)).
* **Localization and truncation**: `IsLocalCylindricalHSWienerIntegral`, `truncOp` ($\Theta_R$,
  eq. (5.13) built on `MeasureTheory.etaCutoff`), `hitTime` ($\tau_R^u$, eq. (5.5)), and
  `pairHitTime` ($\tau_R^{u_1, u_2}$, eq. (5.34)).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_29935

/-! ### Mean-Zero Sobolev Inclusion -/

/-- Continuous Sobolev embedding `RealHSpaceZero s →L[ℝ] RealHSpaceZero t` for `t ≤ s`. -/
def zeroMeanSobolevInclusion {s t : ℝ} (hts : t ≤ s) :
    RealHSpaceZero s →L[ℝ] RealHSpaceZero t :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨RealHSpace.inclusion hts f.1, by
        change (RealHSpace.inclusion hts f.1).coeff 0 = 0
        rw [RealHSpace.coeff_inclusion, f.2]⟩
      map_add' := fun f g ↦ Subtype.ext (map_add (RealHSpace.inclusion hts) f.1 g.1)
      map_smul' := fun r f ↦ Subtype.ext (map_smul (RealHSpace.inclusion hts) r f.1) }
    1 fun f ↦ by
      rw [one_mul]
      exact TauCeti.CircleSobolev.norm_inclusion_le hts f.1.toSob

@[simp] theorem coeff_zeroMeanSobolevInclusion {s t : ℝ} (hts : t ≤ s)
    (f : RealHSpaceZero s) (n : ℤ) :
    (zeroMeanSobolevInclusion hts f).coeff n = f.coeff n :=
  RealHSpace.coeff_inclusion hts f.1 n

theorem norm_zeroMeanSobolevInclusion_le {s t : ℝ} (hts : t ≤ s) (f : RealHSpaceZero s) :
    ‖zeroMeanSobolevInclusion hts f‖ ≤ ‖f‖ :=
  TauCeti.CircleSobolev.norm_inclusion_le hts f.1.toSob

/-! ### Galerkin Mode Filter and Airy Modulation Function -/

/-- Uniform Galerkin frequency cutoff predicate: `none` imposes no cutoff (exact equation),
while `some m` restricts frequencies to `|n| ≤ m`. -/
def inMode (M : Option ℕ) (n : ℤ) : Prop :=
  match M with
  | none => True
  | some m => Int.natAbs n ≤ m

instance instDecidableInMode (M : Option ℕ) (n : ℤ) : Decidable (inMode M n) :=
  Classical.propDecidable _

@[simp] theorem inMode_none (n : ℤ) : inMode none n ↔ True := by rfl

@[simp] theorem inMode_some (m : ℕ) (n : ℤ) : inMode (some m) n ↔ Int.natAbs n ≤ m := by rfl

@[simp] theorem inMode_neg (M : Option ℕ) (n : ℤ) : inMode M (-n) ↔ inMode M n := by
  cases M <;> simp

theorem inMode_zero (M : Option ℕ) : inMode M 0 := by
  cases M <;> simp

/-- Airy phase modulation function $\mu(n, n_1, n_2) = -n^3 + n_1^3 + n_2^3$ (eq. (1.7)). -/
def modulation (n n₁ n₂ : ℤ) : ℤ :=
  -n ^ 3 + n₁ ^ 3 + n₂ ^ 3

theorem modulation_def (n n₁ n₂ : ℤ) :
    modulation n n₁ n₂ = -n ^ 3 + n₁ ^ 3 + n₂ ^ 3 := by rfl

/-- Algebraic factorization $\mu(n, n_1, n_2) = -3 n n_1 n_2$ for $n = n_1 + n_2$ (eq. (1.8)). -/
theorem modulation_eq_neg_three_mul {n n₁ n₂ : ℤ} (h : n = n₁ + n₂) :
    modulation n n₁ n₂ = -3 * n * n₁ * n₂ := by
  rw [modulation_def, h]; ring

@[simp] theorem modulation_neg (n n₁ n₂ : ℤ) :
    modulation (-n) (-n₁) (-n₂) = -modulation n n₁ n₂ := by
  rw [modulation_def, modulation_def]; ring

theorem modulation_comm (n n₁ n₂ : ℤ) :
    modulation n n₁ n₂ = modulation n n₂ n₁ := by
  rw [modulation_def, modulation_def]; ring

/-- Additive modulation identity $\mu(n_1+n_2+n_3, n_1+n_2, n_3) + \mu(n_1+n_2, n_1, n_2) =
-3(n_1+n_2)(n_2+n_3)(n_1+n_3)$ (eq. (3.9)). -/
theorem modulation_add_modulation (n₁ n₂ n₃ : ℤ) :
    modulation (n₁ + n₂ + n₃) (n₁ + n₂) n₃ + modulation (n₁ + n₂) n₁ n₂ =
      -3 * (n₁ + n₂) * (n₂ + n₃) * (n₁ + n₃) := by
  rw [modulation_def, modulation_def]; ring

/-! ### Resonant and Non-Resonant Frequency Sets (Section 3) -/

/-- First-step nearly resonant set $A_1(n)$ (eq. (3.5)), with optional Galerkin cutoff `M`. -/
def memA1 (K : ℝ) (M : Option ℕ) (n n₁ n₂ : ℤ) : Prop :=
  n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n = n₁ + n₂ ∧ |(modulation n n₁ n₂ : ℝ)| ≤ K ∧ inMode M n

/-- First-step non-resonant set $A_1(n)^c$ (eq. (3.5)), with optional Galerkin cutoff `M`. -/
def memA1c (K : ℝ) (M : Option ℕ) (n n₁ n₂ : ℤ) : Prop :=
  n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n = n₁ + n₂ ∧ K < |(modulation n n₁ n₂ : ℝ)| ∧ inMode M n

/-- Index set for the first-step trilinear operator $\mathcal{N}^{(2)}$ (eq. (3.9)). -/
def memN2 (K : ℝ) (M : Option ℕ) (n n₁ n₂ n₃ : ℤ) : Prop :=
  n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n₃ ≠ 0 ∧ n = n₁ + n₂ + n₃ ∧
    K < |(modulation n (n₁ + n₂) n₃ : ℝ)| ∧ inMode M n ∧ inMode M (n₁ + n₂)

/-- Second-step nearly resonant set $A_2(n)$ (eq. (3.13)), with optional Galerkin cutoff `M`. -/
def memA2 (K : ℝ) (M : Option ℕ) (n n₁ n₂ n₃ : ℤ) : Prop :=
  n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n₃ ≠ 0 ∧ n = n₁ + n₂ + n₃ ∧
    K < |(modulation n (n₁ + n₂) n₃ : ℝ)| ∧
    (3 : ℝ) * |(((n₁ + n₂) * (n₂ + n₃) * (n₁ + n₃) : ℤ) : ℝ)| ≤ K ∧
    inMode M n ∧ inMode M (n₁ + n₂)

/-- Second-step non-resonant set $A_2(n)^c$ (eq. (3.14)), with optional Galerkin cutoff `M`. -/
def memA2c (K : ℝ) (M : Option ℕ) (n n₁ n₂ n₃ : ℤ) : Prop :=
  n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n₃ ≠ 0 ∧ n = n₁ + n₂ + n₃ ∧
    K < |(modulation n (n₁ + n₂) n₃ : ℝ)| ∧
    K < (3 : ℝ) * |(((n₁ + n₂) * (n₂ + n₃) * (n₁ + n₃) : ℤ) : ℝ)| ∧
    inMode M n ∧ inMode M (n₁ + n₂)

/-- First quadrilinear index set $A_{3,1}(n)$ (eq. (3.17b)), with optional Galerkin cutoff `M`. -/
def memA31 (K : ℝ) (M : Option ℕ) (n n₁ n₂ n₃ n₄ : ℤ) : Prop :=
  n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n₃ ≠ 0 ∧ n₄ ≠ 0 ∧ n = n₁ + n₂ + n₃ + n₄ ∧
    K < |(modulation n (n₁ + n₂ + n₃) n₄ : ℝ)| ∧
    K < (3 : ℝ) * |(((n₁ + n₂ + n₃) * (n₃ + n₄) * (n₁ + n₂ + n₄) : ℤ) : ℝ)| ∧
    inMode M n ∧ inMode M (n₁ + n₂ + n₃) ∧ inMode M (n₁ + n₂)

/-- Second quadrilinear index set $A_{3,2}(n)$ (eq. (3.17b)), with optional Galerkin cutoff `M`. -/
def memA32 (K : ℝ) (M : Option ℕ) (n n₁ n₂ n₃ n₄ : ℤ) : Prop :=
  n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n₃ ≠ 0 ∧ n₄ ≠ 0 ∧ n = n₁ + n₂ + n₃ + n₄ ∧
    K < |(modulation n (n₁ + n₂) (n₃ + n₄) : ℝ)| ∧
    K < (3 : ℝ) * |(((n₁ + n₂) * (n₂ + n₃ + n₄) * (n₁ + n₃ + n₄) : ℤ) : ℝ)| ∧
    inMode M n ∧ inMode M (n₁ + n₂) ∧ inMode M (n₃ + n₄)

instance instDecidableMemA1 (K : ℝ) (M : Option ℕ) (n n₁ n₂ : ℤ) :
    Decidable (memA1 K M n n₁ n₂) := Classical.propDecidable _

instance instDecidableMemA1c (K : ℝ) (M : Option ℕ) (n n₁ n₂ : ℤ) :
    Decidable (memA1c K M n n₁ n₂) := Classical.propDecidable _

instance instDecidableMemN2 (K : ℝ) (M : Option ℕ) (n n₁ n₂ n₃ : ℤ) :
    Decidable (memN2 K M n n₁ n₂ n₃) := Classical.propDecidable _

instance instDecidableMemA2 (K : ℝ) (M : Option ℕ) (n n₁ n₂ n₃ : ℤ) :
    Decidable (memA2 K M n n₁ n₂ n₃) := Classical.propDecidable _

instance instDecidableMemA2c (K : ℝ) (M : Option ℕ) (n n₁ n₂ n₃ : ℤ) :
    Decidable (memA2c K M n n₁ n₂ n₃) := Classical.propDecidable _

instance instDecidableMemA31 (K : ℝ) (M : Option ℕ) (n n₁ n₂ n₃ n₄ : ℤ) :
    Decidable (memA31 K M n n₁ n₂ n₃ n₄) := Classical.propDecidable _

instance instDecidableMemA32 (K : ℝ) (M : Option ℕ) (n n₁ n₂ n₃ n₄ : ℤ) :
    Decidable (memA32 K M n n₁ n₂ n₃ n₄) := Classical.propDecidable _

theorem memN2_iff (K : ℝ) (M : Option ℕ) (n n₁ n₂ n₃ : ℤ) :
    memN2 K M n n₁ n₂ n₃ ↔
      n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n₃ ≠ 0 ∧ n = n₁ + n₂ + n₃ ∧
        K < |(modulation n (n₁ + n₂) n₃ : ℝ)| ∧ inMode M n ∧ inMode M (n₁ + n₂) := by rfl

theorem memA1_iff (K : ℝ) (M : Option ℕ) (n n₁ n₂ : ℤ) :
    memA1 K M n n₁ n₂ ↔
      n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n = n₁ + n₂ ∧ |(modulation n n₁ n₂ : ℝ)| ≤ K ∧ inMode M n := by rfl

theorem memA1c_iff (K : ℝ) (M : Option ℕ) (n n₁ n₂ : ℤ) :
    memA1c K M n n₁ n₂ ↔
      n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n = n₁ + n₂ ∧ K < |(modulation n n₁ n₂ : ℝ)| ∧ inMode M n := by rfl

theorem memA2_iff (K : ℝ) (M : Option ℕ) (n n₁ n₂ n₃ : ℤ) :
    memA2 K M n n₁ n₂ n₃ ↔
      n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n₃ ≠ 0 ∧ n = n₁ + n₂ + n₃ ∧
        K < |(modulation n (n₁ + n₂) n₃ : ℝ)| ∧
        (3 : ℝ) * |(((n₁ + n₂) * (n₂ + n₃) * (n₁ + n₃) : ℤ) : ℝ)| ≤ K ∧
        inMode M n ∧ inMode M (n₁ + n₂) := by rfl

theorem memA2c_iff (K : ℝ) (M : Option ℕ) (n n₁ n₂ n₃ : ℤ) :
    memA2c K M n n₁ n₂ n₃ ↔
      n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n₃ ≠ 0 ∧ n = n₁ + n₂ + n₃ ∧
        K < |(modulation n (n₁ + n₂) n₃ : ℝ)| ∧
        K < (3 : ℝ) * |(((n₁ + n₂) * (n₂ + n₃) * (n₁ + n₃) : ℤ) : ℝ)| ∧
        inMode M n ∧ inMode M (n₁ + n₂) := by rfl

theorem memA31_iff (K : ℝ) (M : Option ℕ) (n n₁ n₂ n₃ n₄ : ℤ) :
    memA31 K M n n₁ n₂ n₃ n₄ ↔
      n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n₃ ≠ 0 ∧ n₄ ≠ 0 ∧ n = n₁ + n₂ + n₃ + n₄ ∧
        K < |(modulation n (n₁ + n₂ + n₃) n₄ : ℝ)| ∧
        K < (3 : ℝ) * |(((n₁ + n₂ + n₃) * (n₃ + n₄) * (n₁ + n₂ + n₄) : ℤ) : ℝ)| ∧
        inMode M n ∧ inMode M (n₁ + n₂ + n₃) ∧ inMode M (n₁ + n₂) := by rfl

theorem memA32_iff (K : ℝ) (M : Option ℕ) (n n₁ n₂ n₃ n₄ : ℤ) :
    memA32 K M n n₁ n₂ n₃ n₄ ↔
      n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n₃ ≠ 0 ∧ n₄ ≠ 0 ∧ n = n₁ + n₂ + n₃ + n₄ ∧
        K < |(modulation n (n₁ + n₂) (n₃ + n₄) : ℝ)| ∧
        K < (3 : ℝ) * |(((n₁ + n₂) * (n₂ + n₃ + n₄) * (n₁ + n₃ + n₄) : ℤ) : ℝ)| ∧
        inMode M n ∧ inMode M (n₁ + n₂) ∧ inMode M (n₃ + n₄) := by rfl

theorem memA1_neg {K : ℝ} {M : Option ℕ} {n n₁ n₂ : ℤ} :
    memA1 K M (-n) (-n₁) (-n₂) ↔ memA1 K M n n₁ n₂ := by
  simp only [memA1_iff, neg_ne_zero, modulation_neg, Int.cast_neg, abs_neg, inMode_neg]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, by omega, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, by omega, h4, h5⟩⟩

theorem memA1c_neg {K : ℝ} {M : Option ℕ} {n n₁ n₂ : ℤ} :
    memA1c K M (-n) (-n₁) (-n₂) ↔ memA1c K M n n₁ n₂ := by
  simp only [memA1c_iff, neg_ne_zero, modulation_neg, Int.cast_neg, abs_neg, inMode_neg]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, by omega, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, by omega, h4, h5⟩⟩

theorem memA2_neg {K : ℝ} {M : Option ℕ} {n n₁ n₂ n₃ : ℤ} :
    memA2 K M (-n) (-n₁) (-n₂) (-n₃) ↔ memA2 K M n n₁ n₂ n₃ := by
  have heq1 : -n₁ + -n₂ = -(n₁ + n₂) := by ring
  have heq2 : (-n₁ + -n₂) * (-n₂ + -n₃) * (-n₁ + -n₃) =
      -((n₁ + n₂) * (n₂ + n₃) * (n₁ + n₃)) := by ring
  rw [memA2_iff, memA2_iff, heq2, heq1]
  simp only [neg_ne_zero, modulation_neg, Int.cast_neg, abs_neg, inMode_neg]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, by omega, h5, h6, h7, h8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, by omega, h5, h6, h7, h8⟩⟩

theorem memA2c_neg {K : ℝ} {M : Option ℕ} {n n₁ n₂ n₃ : ℤ} :
    memA2c K M (-n) (-n₁) (-n₂) (-n₃) ↔ memA2c K M n n₁ n₂ n₃ := by
  have heq1 : -n₁ + -n₂ = -(n₁ + n₂) := by ring
  have heq2 : (-n₁ + -n₂) * (-n₂ + -n₃) * (-n₁ + -n₃) =
      -((n₁ + n₂) * (n₂ + n₃) * (n₁ + n₃)) := by ring
  rw [memA2c_iff, memA2c_iff, heq2, heq1]
  simp only [neg_ne_zero, modulation_neg, Int.cast_neg, abs_neg, inMode_neg]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, by omega, h5, h6, h7, h8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, by omega, h5, h6, h7, h8⟩⟩

theorem memA31_neg {K : ℝ} {M : Option ℕ} {n n₁ n₂ n₃ n₄ : ℤ} :
    memA31 K M (-n) (-n₁) (-n₂) (-n₃) (-n₄) ↔ memA31 K M n n₁ n₂ n₃ n₄ := by
  have heq1 : -n₁ + -n₂ + -n₃ = -(n₁ + n₂ + n₃) := by ring
  have heq2 : -n₁ + -n₂ = -(n₁ + n₂) := by ring
  have heq3 : (-n₁ + -n₂ + -n₃) * (-n₃ + -n₄) * (-n₁ + -n₂ + -n₄) =
      -((n₁ + n₂ + n₃) * (n₃ + n₄) * (n₁ + n₂ + n₄)) := by ring
  rw [memA31_iff, memA31_iff, heq3, heq1, heq2]
  simp only [neg_ne_zero, modulation_neg, Int.cast_neg, abs_neg, inMode_neg]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
      ⟨h1, h2, h3, h4, by omega, h6, h7, h8, h9, h10⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
      ⟨h1, h2, h3, h4, by omega, h6, h7, h8, h9, h10⟩⟩

theorem memA32_neg {K : ℝ} {M : Option ℕ} {n n₁ n₂ n₃ n₄ : ℤ} :
    memA32 K M (-n) (-n₁) (-n₂) (-n₃) (-n₄) ↔ memA32 K M n n₁ n₂ n₃ n₄ := by
  have heq1 : -n₁ + -n₂ = -(n₁ + n₂) := by ring
  have heq2 : -n₃ + -n₄ = -(n₃ + n₄) := by ring
  have heq3 : (-n₁ + -n₂) * (-n₂ + -n₃ + -n₄) * (-n₁ + -n₃ + -n₄) =
      -((n₁ + n₂) * (n₂ + n₃ + n₄) * (n₁ + n₃ + n₄)) := by ring
  rw [memA32_iff, memA32_iff, heq3, heq1, heq2]
  simp only [neg_ne_zero, modulation_neg, Int.cast_neg, abs_neg, inMode_neg]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
      ⟨h1, h2, h3, h4, by omega, h6, h7, h8, h9, h10⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
      ⟨h1, h2, h3, h4, by omega, h6, h7, h8, h9, h10⟩⟩

theorem not_memA1c_zero {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (n₁ n₂ : ℤ) :
    ¬ memA1c K M 0 n₁ n₂ := by
  intro ⟨_, _, hsum, hmod, _⟩
  rw [modulation_eq_neg_three_mul hsum] at hmod
  simp only [mul_zero, zero_mul, Int.cast_zero, abs_zero] at hmod
  linarith

theorem not_memA2_zero {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (n₁ n₂ n₃ : ℤ) :
    ¬ memA2 K M 0 n₁ n₂ n₃ := by
  intro ⟨_, _, _, hsum, hmod, _, _, _⟩
  rw [modulation_eq_neg_three_mul hsum] at hmod
  simp only [mul_zero, zero_mul, Int.cast_zero, abs_zero] at hmod
  linarith

theorem not_memA2c_zero {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (n₁ n₂ n₃ : ℤ) :
    ¬ memA2c K M 0 n₁ n₂ n₃ := by
  intro ⟨_, _, _, hsum, hmod, _, _, _⟩
  rw [modulation_eq_neg_three_mul hsum] at hmod
  simp only [mul_zero, zero_mul, Int.cast_zero, abs_zero] at hmod
  linarith

theorem not_memA31_zero {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (n₁ n₂ n₃ n₄ : ℤ) :
    ¬ memA31 K M 0 n₁ n₂ n₃ n₄ := by
  intro ⟨_, _, _, _, hsum, hmod, _, _, _, _⟩
  rw [modulation_eq_neg_three_mul hsum] at hmod
  simp only [mul_zero, zero_mul, Int.cast_zero, abs_zero] at hmod
  linarith

theorem not_memA32_zero {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (n₁ n₂ n₃ n₄ : ℤ) :
    ¬ memA32 K M 0 n₁ n₂ n₃ n₄ := by
  intro ⟨_, _, _, _, hsum, hmod, _, _, _, _⟩
  have hsum' : (0 : ℤ) = (n₁ + n₂) + (n₃ + n₄) := by omega
  rw [modulation_eq_neg_three_mul hsum'] at hmod
  simp only [mul_zero, zero_mul, Int.cast_zero, abs_zero] at hmod
  linarith

theorem memA2c_denoms_ne_zero {K : ℝ} (hK : 0 ≤ K) {M : Option ℕ} {n n₁ n₂ n₃ : ℤ}
    (h : memA2c K M n n₁ n₂ n₃) :
    n ≠ 0 ∧ n₁ + n₂ ≠ 0 ∧ n₂ + n₃ ≠ 0 ∧ n₁ + n₃ ≠ 0 ∧ n₃ ≠ 0 := by
  rcases h with ⟨_, _, hn3, hsum, hmod1, hmod2, _, _⟩
  have hn : n ≠ 0 := fun h0 ↦ by
    subst h0; rw [modulation_eq_neg_three_mul hsum] at hmod1
    simp only [mul_zero, zero_mul, Int.cast_zero, abs_zero] at hmod1; linarith
  have hprod : ((n₁ + n₂) * (n₂ + n₃) * (n₁ + n₃) : ℤ) ≠ 0 := fun h0 ↦ by
    rw [h0] at hmod2; simp only [Int.cast_zero, abs_zero, mul_zero] at hmod2; linarith
  exact ⟨hn, fun h0 ↦ hprod (by simp [h0]), fun h0 ↦ hprod (by simp [h0]),
    fun h0 ↦ hprod (by simp [h0]), hn3⟩

theorem memA31_denoms_ne_zero {K : ℝ} (hK : 0 ≤ K) {M : Option ℕ} {n n₁ n₂ n₃ n₄ : ℤ}
    (h : memA31 K M n n₁ n₂ n₃ n₄) :
    n ≠ 0 ∧ n₄ ≠ 0 ∧ n₁ + n₂ + n₃ ≠ 0 ∧ n₃ + n₄ ≠ 0 ∧ n₁ + n₂ + n₄ ≠ 0 := by
  rcases h with ⟨_, _, _, hn4, hsum, hmod1, hmod2, _, _, _⟩
  have hn : n ≠ 0 := fun h0 ↦ by
    subst h0; rw [modulation_eq_neg_three_mul hsum] at hmod1
    simp only [mul_zero, zero_mul, Int.cast_zero, abs_zero] at hmod1; linarith
  have hprod : ((n₁ + n₂ + n₃) * (n₃ + n₄) * (n₁ + n₂ + n₄) : ℤ) ≠ 0 := fun h0 ↦ by
    rw [h0] at hmod2; simp only [Int.cast_zero, abs_zero, mul_zero] at hmod2; linarith
  exact ⟨hn, hn4, fun h0 ↦ hprod (by simp [h0]), fun h0 ↦ hprod (by simp [h0]),
    fun h0 ↦ hprod (by simp [h0])⟩

theorem memA32_denoms_ne_zero {K : ℝ} (hK : 0 ≤ K) {M : Option ℕ} {n n₁ n₂ n₃ n₄ : ℤ}
    (h : memA32 K M n n₁ n₂ n₃ n₄) :
    n ≠ 0 ∧ n₁ + n₂ ≠ 0 ∧ n₃ + n₄ ≠ 0 ∧ n₂ + n₃ + n₄ ≠ 0 ∧ n₁ + n₃ + n₄ ≠ 0 := by
  rcases h with ⟨_, _, _, _, hsum, hmod1, hmod2, _, _, _⟩
  have hsum' : n = (n₁ + n₂) + (n₃ + n₄) := by omega
  rw [modulation_eq_neg_three_mul hsum'] at hmod1
  have hn : n ≠ 0 := fun h0 ↦ by
    subst h0; simp only [mul_zero, zero_mul, Int.cast_zero, abs_zero] at hmod1; linarith
  have h34 : n₃ + n₄ ≠ 0 := fun h0 ↦ by
    rw [h0] at hmod1; simp only [mul_zero, Int.cast_zero, abs_zero] at hmod1; linarith
  have hprod : ((n₁ + n₂) * (n₂ + n₃ + n₄) * (n₁ + n₃ + n₄) : ℤ) ≠ 0 := fun h0 ↦ by
    rw [h0] at hmod2; simp only [Int.cast_zero, abs_zero, mul_zero] at hmod2; linarith
  exact ⟨hn, fun h0 ↦ hprod (by simp [h0]), h34, fun h0 ↦ hprod (by simp [h0]),
    fun h0 ↦ hprod (by simp [h0])⟩

/-! ### Oscillatory Phase and Fourier-Mode Normal Form Operators (Section 3) -/

/-- Phase factor $e^{i t k}$ for $t \in \mathbb{R}$ and integer frequency $k \in \mathbb{Z}$. -/
def oscPhase (t : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((t * (k : ℝ) : ℝ) : ℂ))

theorem oscPhase_def (t : ℝ) (k : ℤ) :
    oscPhase t k = Complex.exp (Complex.I * ((t * (k : ℝ) : ℝ) : ℂ)) := by rfl

@[simp] theorem norm_oscPhase (t : ℝ) (k : ℤ) : ‖oscPhase t k‖ = 1 := by
  rw [oscPhase_def, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp] theorem oscPhase_zero_time (k : ℤ) : oscPhase 0 k = 1 := by
  simp [oscPhase_def]

@[simp] theorem oscPhase_zero_freq (t : ℝ) : oscPhase t 0 = 1 := by
  simp [oscPhase_def]

theorem oscPhase_neg_freq (t : ℝ) (k : ℤ) : oscPhase t (-k) = star (oscPhase t k) := by
  rw [oscPhase_def, oscPhase_def, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg]
  push_cast; ring

theorem oscPhase_add_freq (t : ℝ) (k₁ k₂ : ℤ) :
    oscPhase t (k₁ + k₂) = oscPhase t k₁ * oscPhase t k₂ := by
  rw [oscPhase_def, oscPhase_def, oscPhase_def, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem oscPhase_cube_eq_airyPhase (t : ℝ) (n : ℤ) :
    oscPhase t (n ^ 3) = airyPhase t n := by
  rw [oscPhase_def, airyPhase_def]
  congr 1; push_cast; ring

/-- Full interaction nonlinearity $\mathcal{N}^{(1)}(t)(a, b)(n)$ (eq. (3.2)). -/
def opN1Coeff (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) (n : ℤ) : ℂ :=
  if inMode M n then
    -Complex.I * (n : ℂ) *
      ∑' n₁ : ℤ, oscPhase t (modulation n n₁ (n - n₁)) * a n₁ * b (n - n₁)
  else 0

/-- Nearly resonant bilinear operator $\mathcal{N}^{(1)}_1(t)(a, b)(n)$ (eq. (3.6)). -/
def opN11Coeff (K : ℝ) (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) (n : ℤ) : ℂ :=
  -Complex.I * (n : ℂ) *
    ∑' n₁ : ℤ, if memA1 K M n n₁ (n - n₁) then
      oscPhase t (modulation n n₁ (n - n₁)) * a n₁ * b (n - n₁) else 0

/-- Non-resonant bilinear operator $\mathcal{N}^{(1)}_2(t)(a, b)(n)$ (eq. (3.6)). -/
def opN12Coeff (K : ℝ) (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) (n : ℤ) : ℂ :=
  -Complex.I * (n : ℂ) *
    ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
      oscPhase t (modulation n n₁ (n - n₁)) * a n₁ * b (n - n₁) else 0

/-- First-step boundary bilinear operator $\mathcal{B}^{(2)}(t)(a, b)(n)$ (eq. (3.8)). -/
def opB2Coeff (K : ℝ) (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
    oscPhase t (modulation n n₁ (n - n₁)) / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
      a n₁ * b (n - n₁) else 0

/-- First-step trilinear operator $\mathcal{N}^{(2)}(t)(a, b, c)(n)$ (eq. (3.9)). -/
def opN2Coeff (K : ℝ) (M : Option ℕ) (t : ℝ) (a b c : ℤ → ℂ) (n : ℤ) : ℂ :=
  (2 * Complex.I / 3) *
    ∑' p : ℤ × ℤ, if memN2 K M n p.1 p.2 (n - p.1 - p.2) then
      oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
        a p.1 * b p.2 * c (n - p.1 - p.2) else 0

/-- Second-step nearly resonant trilinear operator $\mathcal{N}^{(2)}_1$ (eq. (3.15)). -/
def opN21Coeff (K : ℝ) (M : Option ℕ) (t : ℝ) (a b c : ℤ → ℂ) (n : ℤ) : ℂ :=
  (2 * Complex.I / 3) *
    ∑' p : ℤ × ℤ, if memA2 K M n p.1 p.2 (n - p.1 - p.2) then
      oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
        a p.1 * b p.2 * c (n - p.1 - p.2) else 0

/-- Second-step non-resonant trilinear operator $\mathcal{N}^{(2)}_2$ (eq. (3.15)). -/
def opN22Coeff (K : ℝ) (M : Option ℕ) (t : ℝ) (a b c : ℤ → ℂ) (n : ℤ) : ℂ :=
  (2 * Complex.I / 3) *
    ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
      oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
        a p.1 * b p.2 * c (n - p.1 - p.2) else 0

/-- Second-step boundary trilinear operator $\mathcal{B}^{(3)}$ (eq. (3.16)). -/
def opB3Coeff (K : ℝ) (M : Option ℕ) (t : ℝ) (a b c : ℤ → ℂ) (n : ℤ) : ℂ :=
  -(2 / 9 : ℂ) *
    ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
      oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
        a p.1 * b p.2 * c (n - p.1 - p.2) else 0

/-- First quadrilinear operator $\mathcal{N}^{(3), 1}$ (eq. (3.17a)). -/
def opN31Coeff (K : ℝ) (M : Option ℕ) (t : ℝ) (a₁ a₂ a₃ a₄ : ℤ → ℂ) (n : ℤ) : ℂ :=
  -(4 * Complex.I / 9) *
    ∑' p : ℤ × ℤ × ℤ,
      if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
        (((p.1 + p.2.1 : ℤ) : ℂ) *
          oscPhase t (-3 * ((p.1 + p.2.1 + p.2.2) * (n - p.1 - p.2.1) * (n - p.2.2) +
            (p.1 + p.2.1) * p.1 * p.2.1))) /
            (((n - p.1 - p.2.1 - p.2.2 : ℤ) : ℂ) * ((p.1 + p.2.1 + p.2.2 : ℤ) : ℂ) *
              ((n - p.1 - p.2.1 : ℤ) : ℂ) * ((n - p.2.2 : ℤ) : ℂ)) *
          a₁ p.1 * a₂ p.2.1 * a₃ p.2.2 * a₄ (n - p.1 - p.2.1 - p.2.2) else 0

/-- Second quadrilinear operator $\mathcal{N}^{(3), 2}$ (eq. (3.17b)). -/
def opN32Coeff (K : ℝ) (M : Option ℕ) (t : ℝ) (a₁ a₂ a₃ a₄ : ℤ → ℂ) (n : ℤ) : ℂ :=
  -(2 * Complex.I / 9) *
    ∑' p : ℤ × ℤ × ℤ,
      if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
        oscPhase t (-3 * ((p.1 + p.2.1) * (n - p.1) * (n - p.2.1) +
            (n - p.1 - p.2.1) * p.2.2 * (n - p.1 - p.2.1 - p.2.2))) /
            (((p.1 + p.2.1 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) * ((n - p.2.1 : ℤ) : ℂ)) *
          a₁ p.1 * a₂ p.2.1 * a₃ p.2.2 * a₄ (n - p.1 - p.2.1 - p.2.2) else 0

/-- First-step Itô covariation drift $\mathcal{Q}^{(2)}(\Phi)(t, n)$ (eq. (3.11)). -/
def opQ2Coeff {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n : ℤ) : ℂ :=
  -(1 / 3 : ℂ) *
    ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
      oscPhase t (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * phiPhiStar Φ n₁ (n - n₁) else 0

/-- Second-step state-dependent drift $\mathcal{Q}^{(3), 1}(t)(a, \Phi)(n)$ (eq. (3.19a)). -/
def opQ31Coeff {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (a : ℤ → ℂ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n : ℤ) : ℂ :=
  (4 / 9 : ℂ) *
    ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
      oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + (n - p.1 - p.2) ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
        phiPhiStar Φ p.1 (n - p.1 - p.2) * a p.2 else 0

/-- Second-step state-dependent drift $\mathcal{Q}^{(3), 2}(t)(a, \Phi)(n)$ (eq. (3.19b)). -/
def opQ32Coeff {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (a : ℤ → ℂ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n : ℤ) : ℂ :=
  (2 / 9 : ℂ) *
    ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
      oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
        phiPhiStar Φ p.1 p.2 * a (n - p.1 - p.2) else 0

/-- First-step multiplicative stochastic integrand coefficient $\Gamma^{(2)}(t)(a, b)(n)$
(eq. (4.16), applied to $b = \widehat{\Phi(f)}$). -/
def opGamma2Coeff (K : ℝ) (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) (n : ℤ) : ℂ :=
  -(2 / 3 : ℂ) *
    ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
      oscPhase t (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
          ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * a n₁ * b (n - n₁) else 0

/-- Second-step first multiplicative stochastic integrand coefficient $\Gamma^{(3),1}$
(eq. (4.25)). -/
def opGamma31Coeff (K : ℝ) (M : Option ℕ) (t : ℝ) (a c b : ℤ → ℂ) (n : ℤ) : ℂ :=
  (4 / 9 : ℂ) *
    ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
      oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.2 ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
        a p.1 * c (n - p.1 - p.2) * b p.2 else 0

/-- Second-step second multiplicative stochastic integrand coefficient $\Gamma^{(3),2}$
(eq. (3.18b)). -/
def opGamma32Coeff (K : ℝ) (M : Option ℕ) (t : ℝ) (a c b : ℤ → ℂ) (n : ℤ) : ℂ :=
  (2 / 9 : ℂ) *
    ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
      oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + (n - p.1 - p.2) ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
        a p.1 * c p.2 * b (n - p.1 - p.2) else 0

theorem opN1Coeff_def (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) (n : ℤ) :
    opN1Coeff M t a b n = if inMode M n then
      -Complex.I * (n : ℂ) *
        ∑' n₁ : ℤ, oscPhase t (modulation n n₁ (n - n₁)) * a n₁ * b (n - n₁) else 0 := by rfl

theorem opN11Coeff_def (K : ℝ) (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) (n : ℤ) :
    opN11Coeff K M t a b n = -Complex.I * (n : ℂ) *
      ∑' n₁ : ℤ, if memA1 K M n n₁ (n - n₁) then
        oscPhase t (modulation n n₁ (n - n₁)) * a n₁ * b (n - n₁) else 0 := by rfl

theorem opN12Coeff_def (K : ℝ) (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) (n : ℤ) :
    opN12Coeff K M t a b n = -Complex.I * (n : ℂ) *
      ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
        oscPhase t (modulation n n₁ (n - n₁)) * a n₁ * b (n - n₁) else 0 := by rfl

theorem opB2Coeff_def (K : ℝ) (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) (n : ℤ) :
    opB2Coeff K M t a b n = ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
      oscPhase t (modulation n n₁ (n - n₁)) / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
        a n₁ * b (n - n₁) else 0 := by rfl

theorem opN2Coeff_def (K : ℝ) (M : Option ℕ) (t : ℝ) (a b c : ℤ → ℂ) (n : ℤ) :
    opN2Coeff K M t a b c n = (2 * Complex.I / 3) *
      ∑' p : ℤ × ℤ, if memN2 K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
          a p.1 * b p.2 * c (n - p.1 - p.2) else 0 := by rfl

theorem opN21Coeff_def (K : ℝ) (M : Option ℕ) (t : ℝ) (a b c : ℤ → ℂ) (n : ℤ) :
    opN21Coeff K M t a b c n = (2 * Complex.I / 3) *
      ∑' p : ℤ × ℤ, if memA2 K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
          a p.1 * b p.2 * c (n - p.1 - p.2) else 0 := by rfl

theorem opN22Coeff_def (K : ℝ) (M : Option ℕ) (t : ℝ) (a b c : ℤ → ℂ) (n : ℤ) :
    opN22Coeff K M t a b c n = (2 * Complex.I / 3) *
      ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
          a p.1 * b p.2 * c (n - p.1 - p.2) else 0 := by rfl

theorem opB3Coeff_def (K : ℝ) (M : Option ℕ) (t : ℝ) (a b c : ℤ → ℂ) (n : ℤ) :
    opB3Coeff K M t a b c n = -(2 / 9 : ℂ) *
      ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
          a p.1 * b p.2 * c (n - p.1 - p.2) else 0 := by rfl

theorem opN31Coeff_def (K : ℝ) (M : Option ℕ) (t : ℝ) (a₁ a₂ a₃ a₄ : ℤ → ℂ) (n : ℤ) :
    opN31Coeff K M t a₁ a₂ a₃ a₄ n = -(4 * Complex.I / 9) *
      ∑' p : ℤ × ℤ × ℤ, if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
        (((p.1 + p.2.1 : ℤ) : ℂ) *
          oscPhase t (-3 * ((p.1 + p.2.1 + p.2.2) * (n - p.1 - p.2.1) * (n - p.2.2) +
            (p.1 + p.2.1) * p.1 * p.2.1))) /
            (((n - p.1 - p.2.1 - p.2.2 : ℤ) : ℂ) * ((p.1 + p.2.1 + p.2.2 : ℤ) : ℂ) *
              ((n - p.1 - p.2.1 : ℤ) : ℂ) * ((n - p.2.2 : ℤ) : ℂ)) *
          a₁ p.1 * a₂ p.2.1 * a₃ p.2.2 * a₄ (n - p.1 - p.2.1 - p.2.2) else 0 := by rfl

theorem opN32Coeff_def (K : ℝ) (M : Option ℕ) (t : ℝ) (a₁ a₂ a₃ a₄ : ℤ → ℂ) (n : ℤ) :
    opN32Coeff K M t a₁ a₂ a₃ a₄ n = -(2 * Complex.I / 9) *
      ∑' p : ℤ × ℤ × ℤ, if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
        oscPhase t (-3 * ((p.1 + p.2.1) * (n - p.1) * (n - p.2.1) +
            (n - p.1 - p.2.1) * p.2.2 * (n - p.1 - p.2.1 - p.2.2))) /
            (((p.1 + p.2.1 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) * ((n - p.2.1 : ℤ) : ℂ)) *
          a₁ p.1 * a₂ p.2.1 * a₃ p.2.2 * a₄ (n - p.1 - p.2.1 - p.2.2) else 0 := by rfl

theorem opQ2Coeff_def {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n : ℤ) :
    opQ2Coeff K M t Φ n = -(1 / 3 : ℂ) *
      ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
        oscPhase t (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * phiPhiStar Φ n₁ (n - n₁)
      else 0 := by rfl

theorem opQ31Coeff_def {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (a : ℤ → ℂ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n : ℤ) :
    opQ31Coeff K M t a Φ n = (4 / 9 : ℂ) *
      ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + (n - p.1 - p.2) ^ 3)) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
          phiPhiStar Φ p.1 (n - p.1 - p.2) * a p.2 else 0 := by rfl

theorem opQ32Coeff_def {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (a : ℤ → ℂ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n : ℤ) :
    opQ32Coeff K M t a Φ n = (2 / 9 : ℂ) *
      ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
          phiPhiStar Φ p.1 p.2 * a (n - p.1 - p.2) else 0 := by rfl

theorem opGamma2Coeff_def (K : ℝ) (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) (n : ℤ) :
    opGamma2Coeff K M t a b n = -(2 / 3 : ℂ) *
      ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
        oscPhase t (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
            ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * a n₁ * b (n - n₁) else 0 := by rfl

theorem opGamma31Coeff_def (K : ℝ) (M : Option ℕ) (t : ℝ) (a c b : ℤ → ℂ) (n : ℤ) :
    opGamma31Coeff K M t a c b n = (4 / 9 : ℂ) *
      ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.2 ^ 3)) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
          a p.1 * c (n - p.1 - p.2) * b p.2 else 0 := by rfl

theorem opGamma32Coeff_def (K : ℝ) (M : Option ℕ) (t : ℝ) (a c b : ℤ → ℂ) (n : ℤ) :
    opGamma32Coeff K M t a c b n = (2 / 9 : ℂ) *
      ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + (n - p.1 - p.2) ^ 3)) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
          a p.1 * c p.2 * b (n - p.1 - p.2) else 0 := by rfl

/-! ### Stochastic Convolution, Localized Cylindrical Integrals, and SKdV Solution Predicates -/

section StochasticDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Deterministic Hilbert–Schmidt integrand $t \mapsto S(-t) \Phi$ in `RealHSpace s`. -/
def airyNoiseIntegrand (s : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (t : ℝ≥0) (_ : Ω) :
    RealHSpace 0 →L[ℝ] RealHSpace s :=
  (airyGroupReal s (-(t : ℝ))).comp Φ

/-- Mean-zero deterministic Hilbert–Schmidt integrand $t \mapsto S(-t) \Phi$ in
`RealHSpaceZero s`. -/
def airyNoiseIntegrandZero (s : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s) (t : ℝ≥0) (_ : Ω) :
    RealHSpace 0 →L[ℝ] RealHSpaceZero s :=
  (airyGroupRealZero s (-(t : ℝ))).comp Φ

@[simp] theorem airyNoiseIntegrand_apply (s : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s)
    (t : ℝ≥0) (ω : Ω) (f : RealHSpace 0) :
    airyNoiseIntegrand s Φ t ω f = airyGroupReal s (-(t : ℝ)) (Φ f) := by rfl

@[simp] theorem airyNoiseIntegrandZero_apply (s : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s)
    (t : ℝ≥0) (ω : Ω) (f : RealHSpace 0) :
    airyNoiseIntegrandZero s Φ t ω f = airyGroupRealZero s (-(t : ℝ)) (Φ f) := by rfl

/-- Specification that `Ψinter` is the interaction-picture stochastic convolution
$\bm{\Psi}(t) = \int_0^t S(-t') \Phi \, dW(t')$ on $[0, T]$ in `RealHSpace s` (eq. (3.1)). -/
def IsStochConvInter (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : ℤ → ℝ≥0 → Ω → ℝ)
    (s : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (T : ℝ≥0)
    (Ψinter : ℝ≥0 → Ω → RealHSpace s) : Prop :=
  IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T (airyNoiseIntegrand s Φ) Ψinter

/-- Specification that `Ψinter` is the mean-zero interaction-picture stochastic convolution
$\bm{\Psi}(t) = \int_0^t S(-t') \Phi \, dW(t')$ on $[0, T]$ in `RealHSpaceZero s`. -/
def IsStochConvInterZero (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : ℤ → ℝ≥0 → Ω → ℝ)
    (s : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s) (T : ℝ≥0)
    (Ψinter : ℝ≥0 → Ω → RealHSpaceZero s) : Prop :=
  IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T (airyNoiseIntegrandZero s Φ) Ψinter

theorem isStochConvInter_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    {s : ℝ} {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} {T : ℝ≥0}
    {Ψinter : ℝ≥0 → Ω → RealHSpace s} :
    IsStochConvInter ℱ P β s Φ T Ψinter ↔
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T (airyNoiseIntegrand s Φ) Ψinter := by
  rfl

theorem isStochConvInterZero_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    {s : ℝ} {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s} {T : ℝ≥0}
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero s} :
    IsStochConvInterZero ℱ P β s Φ T Ψinter ↔
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (airyNoiseIntegrandZero s Φ) Ψinter := by
  rfl

/-- Stochastic convolution $\Psi(t) = S(t) \bm{\Psi}(t)$ in `RealHSpace s` (eqs. (2.6), (3.1)). -/
def stochConvOfInter (s : ℝ) (Ψinter : ℝ≥0 → Ω → RealHSpace s) (t : ℝ≥0) (ω : Ω) :
    RealHSpace s :=
  airyGroupReal s (t : ℝ) (Ψinter t ω)

/-- Mean-zero stochastic convolution $\Psi(t) = S(t) \bm{\Psi}(t)$ in `RealHSpaceZero s`. -/
def stochConvZeroOfInter (s : ℝ) (Ψinter : ℝ≥0 → Ω → RealHSpaceZero s) (t : ℝ≥0) (ω : Ω) :
    RealHSpaceZero s :=
  airyGroupRealZero s (t : ℝ) (Ψinter t ω)

@[simp] theorem stochConvOfInter_apply (s : ℝ) (Ψinter : ℝ≥0 → Ω → RealHSpace s)
    (t : ℝ≥0) (ω : Ω) :
    stochConvOfInter s Ψinter t ω = airyGroupReal s (t : ℝ) (Ψinter t ω) := by rfl

@[simp] theorem stochConvZeroOfInter_apply (s : ℝ) (Ψinter : ℝ≥0 → Ω → RealHSpaceZero s)
    (t : ℝ≥0) (ω : Ω) :
    stochConvZeroOfInter s Ψinter t ω = airyGroupRealZero s (t : ℝ) (Ψinter t ω) := by rfl

/-- Interaction representation $\bm{u}(t) = S(-t) u(t)$ of a process $u$ (eq. (1.6)). -/
def interactionRep (u : ℝ≥0 → Ω → RealHSpaceZero 0) (t : ℝ≥0) (ω : Ω) : RealHSpaceZero 0 :=
  airyGroupRealZero 0 (-(t : ℝ)) (u t ω)

@[simp] theorem interactionRep_apply (u : ℝ≥0 → Ω → RealHSpaceZero 0) (t : ℝ≥0) (ω : Ω) :
    interactionRep u t ω = airyGroupRealZero 0 (-(t : ℝ)) (u t ω) := by rfl

/-- Optional Galerkin projection $\mathbf{P}_M$ (`id` when `M = none`, `dirichletProjRealZero`
when `M = some m`). -/
def modeProjRealZero (s : ℝ) (M : Option ℕ) : RealHSpaceZero s →L[ℝ] RealHSpaceZero s :=
  match M with
  | none => ContinuousLinearMap.id ℝ (RealHSpaceZero s)
  | some m => dirichletProjRealZero s m

@[simp] theorem modeProjRealZero_none (s : ℝ) (f : RealHSpaceZero s) :
    modeProjRealZero s none f = f := by rfl

@[simp] theorem modeProjRealZero_some (s : ℝ) (m : ℕ) (f : RealHSpaceZero s) :
    modeProjRealZero s (some m) f = dirichletProjRealZero s m f := by rfl

theorem coeff_modeProjRealZero (s : ℝ) (M : Option ℕ) (f : RealHSpaceZero s) (n : ℤ) :
    (modeProjRealZero s M f).coeff n = if inMode M n then f.coeff n else 0 := by
  cases M with
  | none => simp [inMode_none]
  | some m =>
      simp only [modeProjRealZero_some, coeff_dirichletProjRealZero, inMode_some]
      have hiff : |n| ≤ (m : ℤ) ↔ n.natAbs ≤ m := by
        rw [← Int.natCast_natAbs, Int.ofNat_le]
      simp only [hiff]

/-- Pathwise Duhamel (mild) formulation of periodic SKdV (eq. (1.2), or its finite-mode Galerkin
truncation when `M = some m`) on `[0, τ]` in $H^{-3/2 - \varepsilon}_0(\mathbb{T})$ for all
$\varepsilon > 0$. -/
@[expose] def IsSKdVMildSolOn (M : Option ℕ) (τ : ℝ≥0) (u₀ : RealHSpaceZero 0)
    (Ψ : ℝ≥0 → Ω → RealHSpaceZero 0) (u : ℝ≥0 → Ω → RealHSpaceZero 0) (ω : Ω) : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε) (t : ℝ≥0), t ≤ τ →
    zeroMeanSobolevInclusion (show -(3 / 2 : ℝ) - ε ≤ 0 by linarith) (u t ω) =
      airyGroupRealZero (-(3 / 2 : ℝ) - ε) (t : ℝ)
          (zeroMeanSobolevInclusion (show -(3 / 2 : ℝ) - ε ≤ 0 by linarith) u₀) -
        (∫ r in Set.Icc (0 : ℝ) (t : ℝ),
          airyGroupRealZero (-(3 / 2 : ℝ) - ε) ((t : ℝ) - r)
            (modeProjRealZero (-(3 / 2 : ℝ) - ε) M
              (kdvNonlinRealZero hε (u r.toNNReal ω).1 (u r.toNNReal ω).1))) +
        zeroMeanSobolevInclusion (show -(3 / 2 : ℝ) - ε ≤ 0 by linarith) (Ψ t ω)

theorem isSKdVMildSolOn_iff {M : Option ℕ} {τ : ℝ≥0} {u₀ : RealHSpaceZero 0}
    {Ψ u : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω} :
    IsSKdVMildSolOn M τ u₀ Ψ u ω ↔
      ∀ (ε : ℝ) (hε : 0 < ε) (t : ℝ≥0), t ≤ τ →
        zeroMeanSobolevInclusion (show -(3 / 2 : ℝ) - ε ≤ 0 by linarith) (u t ω) =
          airyGroupRealZero (-(3 / 2 : ℝ) - ε) (t : ℝ)
              (zeroMeanSobolevInclusion (show -(3 / 2 : ℝ) - ε ≤ 0 by linarith) u₀) -
            (∫ r in Set.Icc (0 : ℝ) (t : ℝ),
              airyGroupRealZero (-(3 / 2 : ℝ) - ε) ((t : ℝ) - r)
                (modeProjRealZero (-(3 / 2 : ℝ) - ε) M
                  (kdvNonlinRealZero hε (u r.toNNReal ω).1 (u r.toNNReal ω).1))) +
            zeroMeanSobolevInclusion (show -(3 / 2 : ℝ) - ε ≤ 0 by linarith) (Ψ t ω) := by
  rfl

/-- Pathwise global-in-time Duhamel formulation of SKdV (eq. (1.2)) on $\mathbb{R}_+$. -/
@[expose] def IsSKdVGlobalMildSol (u₀ : RealHSpaceZero 0)
    (Ψ u : ℝ≥0 → Ω → RealHSpaceZero 0) (ω : Ω) : Prop :=
  ∀ T : ℝ≥0, IsSKdVMildSolOn none T u₀ Ψ u ω

/-- Adapted solution to SKdV on a deterministic interval `[0, T]` with paths in
$C([0, T]; L^2_0(\mathbb{T}))$ (Section 5, Step (i)). -/
@[expose] def IsSKdVAdaptedSolOn (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (u₀ : RealHSpaceZero 0) (Ψ u : ℝ≥0 → Ω → RealHSpaceZero 0) : Prop :=
  (∀ t ≤ T, StronglyMeasurable[ℱ t] (u t)) ∧
    (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Set.Iic T)) ∧
    (∀ᵐ ω ∂P, IsSKdVMildSolOn none T u₀ Ψ u ω)

/-- Adapted global-in-time solution to SKdV on $\mathbb{R}_+$ with paths in
$C(\mathbb{R}_+; L^2_0(\mathbb{T}))$ (Theorem 1.2, Remark 1.3). -/
@[expose] def IsSKdVAdaptedGlobalSol (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (u₀ : RealHSpaceZero 0) (Ψ u : ℝ≥0 → Ω → RealHSpaceZero 0) : Prop :=
  (∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (u t)) ∧
    (∀ ω, Continuous (fun t : ℝ≥0 ↦ u t ω)) ∧
    (∀ᵐ ω ∂P, IsSKdVGlobalMildSol u₀ Ψ u ω)

/-- Adapted solution to SKdV on a random stopping interval `[0, τ]` with continuous paths
in $L^2_0(\mathbb{T})$ (Lemma 2.2). -/
@[expose] def IsSKdVAdaptedSolStopped (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (τ : Ω → ℝ≥0) (u₀ : RealHSpaceZero 0) (Ψ u : ℝ≥0 → Ω → RealHSpaceZero 0) : Prop :=
  (∀ ω, τ ω ≤ T) ∧
    (∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) ∧
    (∀ t ≤ T, StronglyMeasurable[ℱ t] (u t)) ∧
    (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Set.Iic T)) ∧
    (∀ᵐ ω ∂P, IsSKdVMildSolOn none (τ ω) u₀ Ψ u ω)

/-- **Definition 1.1 (`DEF:UU`, local)**: Unconditional local well-posedness and unconditional
uniqueness of a stochastic evolution equation in $H^s_0(\mathbb{T})$. -/
@[expose] def IsUnconditionallyWellPosedLocal (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (s : ℝ)
    (IsSolOn : RealHSpaceZero s → ℝ≥0 → (ℝ≥0 → Ω → RealHSpaceZero s) → Ω → Prop) : Prop :=
  ∀ u₀ : RealHSpaceZero s,
    ∃ (τ : Ω → ℝ≥0) (u : ℝ≥0 → Ω → RealHSpaceZero s),
      (∀ᵐ ω ∂P, 0 < τ ω) ∧
      (∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (u t)) ∧
      (∀ ω, Continuous (fun t : ℝ≥0 ↦ u t ω)) ∧
      (∀ᵐ ω ∂P, IsSolOn u₀ (τ ω) u ω) ∧
      (∀ v : ℝ≥0 → Ω → RealHSpaceZero s,
        (∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (v t)) →
        (∀ ω, Continuous (fun t : ℝ≥0 ↦ v t ω)) →
        (∀ᵐ ω ∂P, IsSolOn u₀ (τ ω) v ω) →
        ∀ᵐ ω ∂P, ∀ t ≤ τ ω, u t ω = v t ω)

/-- **Definition 1.1 (`DEF:UU`, global)**: Unconditional global well-posedness and unconditional
uniqueness in the entire class $C(\mathbb{R}_+; H^s_0(\mathbb{T}))$. -/
@[expose] def IsUnconditionallyGloballyWellPosed (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (s : ℝ)
    (IsGlobalSol : RealHSpaceZero s → (ℝ≥0 → Ω → RealHSpaceZero s) → Ω → Prop) : Prop :=
  ∀ u₀ : RealHSpaceZero s,
    ∃ u : ℝ≥0 → Ω → RealHSpaceZero s,
      (∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (u t)) ∧
      (∀ ω, Continuous (fun t : ℝ≥0 ↦ u t ω)) ∧
      (∀ᵐ ω ∂P, IsGlobalSol u₀ u ω) ∧
      (∀ v : ℝ≥0 → Ω → RealHSpaceZero s,
        (∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (v t)) →
        (∀ ω, Continuous (fun t : ℝ≥0 ↦ v t ω)) →
        (∀ᵐ ω ∂P, IsGlobalSol u₀ v ω) →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, u t ω = v t ω)

/-- Localized cylindrical Hilbert–Schmidt Wiener integral on `[0, T]` with values in a real
Hilbert space `H`: an adapted continuous process `I` with `I 0 = 0` admitting a localizing
sequence of `ℱ`-stopping times `τ_k ≤ T` reaching `T` a.s. along which each stopped process is a
square-integrable `IsCylindricalHSWienerIntegral`. -/
@[expose] def IsLocalCylindricalHSWienerIntegral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : ℤ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (Φ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] H)) (I : ℝ≥0 → Ω → H) : Prop :=
  (∀ t ≤ T, StronglyMeasurable[ℱ t] (I t)) ∧
    (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ I t ω) (Set.Iic T)) ∧
    (∀ ω, I 0 ω = 0) ∧
    ∃ τ : ℕ → Ω → ℝ≥0,
      (∀ k ω, τ k ω ≤ T) ∧
      (∀ k, ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ k ω ≤ t}) ∧
      (∀ᵐ ω ∂P, ∃ k, τ k ω = T) ∧
      (∀ k, IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun s ω ↦ if s ≤ τ k ω then Φ s ω else 0)
        (fun t ω ↦ I (min t (τ k ω)) ω))

/-- Any global square-integrable `IsCylindricalHSWienerIntegral` is in particular a localized
cylindrical Wiener integral (with trivial localizing sequence `τ_k ≡ T`). -/
theorem IsCylindricalHSWienerIntegral.toLocal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T Φ I) :
    IsLocalCylindricalHSWienerIntegral ℱ P β T Φ I := by
  have hstop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω : Ω | T ≤ t} := by
    intro t _
    by_cases hTt : T ≤ t
    · convert @MeasurableSet.univ Ω (ℱ t) using 1; ext ω; simp [hTt]
    · convert @MeasurableSet.empty Ω (ℱ t) using 1; ext ω; simp [hTt]
  exact ⟨fun t ht ↦ hI.hasContinuousSupMoment.stronglyAdapted ht,
    fun ω ↦ hI.hasContinuousSupMoment.continuousOn_path ω, hI.eval_zero,
    fun _ _ ↦ T, fun _ _ ↦ le_rfl, fun _ t ht ↦ hstop t ht,
    Eventually.of_forall fun _ ↦ ⟨0, rfl⟩,
    fun _ ↦ hI.stopped hβ (fun _ ↦ le_rfl) hstop⟩

/-- Pathwise uniqueness of localized cylindrical Hilbert–Schmidt Wiener integrals. -/
theorem IsLocalCylindricalHSWienerIntegral.ae_forall_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] H)} {I₁ I₂ : ℝ≥0 → Ω → H}
    (h₁ : IsLocalCylindricalHSWienerIntegral ℱ P β T Φ I₁)
    (h₂ : IsLocalCylindricalHSWienerIntegral ℱ P β T Φ I₂) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, I₁ t ω = I₂ t ω := by
  rcases h₁ with ⟨_, _, _, τ₁, hτ₁_le, hτ₁_stop, hτ₁_T, hI₁⟩
  rcases h₂ with ⟨_, _, _, τ₂, hτ₂_le, hτ₂_stop, hτ₂_T, hI₂⟩
  have hpair : ∀ k₁ k₂ : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ T,
      I₁ (min t (min (τ₁ k₁ ω) (τ₂ k₂ ω))) ω =
        I₂ (min t (min (τ₁ k₁ ω) (τ₂ k₂ ω))) ω := by
    intro k₁ k₂
    let ρ : Ω → ℝ≥0 := fun ω ↦ min (τ₁ k₁ ω) (τ₂ k₂ ω)
    have hρ_le : ∀ ω, ρ ω ≤ T := fun ω ↦ le_trans (min_le_left _ _) (hτ₁_le k₁ ω)
    have hρ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | ρ ω ≤ t} :=
      fun t ht ↦ measurableSet_min_stop_le ht (hτ₁_stop k₁) (hτ₂_stop k₂)
    have h1s := (hI₁ k₁).stopped hβ hρ_le hρ_stop
    have h2s := (hI₂ k₂).stopped hβ hρ_le hρ_stop
    have h1_eq : (fun s ω ↦ if s ≤ ρ ω then (if s ≤ τ₁ k₁ ω then Φ s ω else 0) else 0) =
        fun s ω ↦ if s ≤ ρ ω then Φ s ω else 0 := by
      funext s ω
      by_cases hs : s ≤ ρ ω
      · simp [hs, le_trans hs (min_le_left _ _)]
      · simp [hs]
    have h2_eq : (fun s ω ↦ if s ≤ ρ ω then (if s ≤ τ₂ k₂ ω then Φ s ω else 0) else 0) =
        fun s ω ↦ if s ≤ ρ ω then Φ s ω else 0 := by
      funext s ω
      by_cases hs : s ≤ ρ ω
      · simp [hs, le_trans hs (min_le_right _ _)]
      · simp [hs]
    rw [h1_eq] at h1s; rw [h2_eq] at h2s
    have h1p : (fun t ω ↦ I₁ (min (min t (ρ ω)) (τ₁ k₁ ω)) ω) =
        fun t ω ↦ I₁ (min t (ρ ω)) ω := by
      funext t ω; congr 1; rw [min_assoc, min_eq_left (min_le_left _ _)]
    have h2p : (fun t ω ↦ I₂ (min (min t (ρ ω)) (τ₂ k₂ ω)) ω) =
        fun t ω ↦ I₂ (min t (ρ ω)) ω := by
      funext t ω; congr 1; rw [min_assoc, min_eq_left (min_le_right _ _)]
    rw [h1p] at h1s; rw [h2p] at h2s
    exact h1s.ae_forall_eq_of_ae_eq hβ h2s
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
  have hall : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ, ∀ t ≤ T,
      I₁ (min t (min (τ₁ p.1 ω) (τ₂ p.2 ω))) ω =
        I₂ (min t (min (τ₁ p.1 ω) (τ₂ p.2 ω))) ω :=
    ae_all_iff.2 fun p ↦ hpair p.1 p.2
  filter_upwards [hall, hτ₁_T, hτ₂_T] with ω hω ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ t ht
  simpa [hk₁, hk₂, min_self, min_eq_left ht] using hω (k₁, k₂) t ht

/-! ### Truncation Operator $\Theta_R$ and Hitting Times (Section 5) -/

/-- Pathwise running-supremum norm $\|u\|_{C([0, t]; L^2_x)}$. -/
def runningSupNorm (u : ℝ≥0 → RealHSpaceZero 0) (t : ℝ≥0) : ℝ :=
  sSup ((fun r : ℝ≥0 ↦ ‖u r‖) '' Set.Iic t)

/-- Smooth cutoff truncation operator $\Theta_R(u)(t) = \eta(\|u\|_{C([0, t]; L^2_x)} / R) u(t)$
(eq. (5.13)), built on the canonical smooth cutoff `MeasureTheory.etaCutoff`. -/
def truncOp (R : ℝ) (u : ℝ≥0 → RealHSpaceZero 0) (t : ℝ≥0) : RealHSpaceZero 0 :=
  MeasureTheory.etaCutoff (runningSupNorm u t / R) • u t

theorem runningSupNorm_def (u : ℝ≥0 → RealHSpaceZero 0) (t : ℝ≥0) :
    runningSupNorm u t = sSup ((fun r : ℝ≥0 ↦ ‖u r‖) '' Set.Iic t) := by rfl

theorem truncOp_def (R : ℝ) (u : ℝ≥0 → RealHSpaceZero 0) (t : ℝ≥0) :
    truncOp R u t = MeasureTheory.etaCutoff (runningSupNorm u t / R) • u t := by rfl

/-- First hitting time $\tau_R^u = \inf \{ t \in [0, T] : \|u(t)\|_{L^2} \ge R \} \wedge T$
(eq. (5.5)), defined directly as `ProbabilityTheory.firstHitTime T R u`. -/
def hitTime (T : ℝ≥0) (R : ℝ) (u : ℝ≥0 → Ω → RealHSpaceZero 0) (ω : Ω) : ℝ≥0 :=
  ProbabilityTheory.firstHitTime T R u ω

/-- Joint hitting time $\tau_R^{u_1, u_2} = \tau_R^{u_1} \wedge \tau_R^{u_2}$ (eq. (5.34)). -/
def pairHitTime (T : ℝ≥0) (R : ℝ)
    (u₁ u₂ : ℝ≥0 → Ω → RealHSpaceZero 0) (ω : Ω) : ℝ≥0 :=
  min (hitTime T R u₁ ω) (hitTime T R u₂ ω)

theorem hitTime_def (T : ℝ≥0) (R : ℝ) (u : ℝ≥0 → Ω → RealHSpaceZero 0) (ω : Ω) :
    hitTime T R u ω = ProbabilityTheory.firstHitTime T R u ω := by rfl

theorem pairHitTime_def (T : ℝ≥0) (R : ℝ)
    (u₁ u₂ : ℝ≥0 → Ω → RealHSpaceZero 0) (ω : Ω) :
    pairHitTime T R u₁ u₂ ω = min (hitTime T R u₁ ω) (hitTime T R u₂ ω) := by rfl

theorem hitTime_le (T : ℝ≥0) (R : ℝ) (u : ℝ≥0 → Ω → RealHSpaceZero 0) (ω : Ω) :
    hitTime T R u ω ≤ T :=
  firstHitTime_le T R u ω

theorem pairHitTime_le (T : ℝ≥0) (R : ℝ)
    (u₁ u₂ : ℝ≥0 → Ω → RealHSpaceZero 0) (ω : Ω) :
    pairHitTime T R u₁ u₂ ω ≤ T :=
  le_trans (min_le_left _ _) (hitTime_le T R u₁ ω)

end StochasticDefs

end Papers.arxiv_2610_29935
