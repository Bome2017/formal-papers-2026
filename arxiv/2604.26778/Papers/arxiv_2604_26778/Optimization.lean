module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijiang Zhao, Yifeng Xiong, "Input
   Distribution Design for Ranging-Oriented OFDM-ISAC Systems Under Frequency-Selective Fading",
   arXiv:2604.26778 (v1), https://arxiv.org/abs/2604.26778. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic
public import Papers.arxiv_2604_26778.Deconvolution

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Optimization Framework, Factorized Modified Blahut–Arimoto, and Gradient Projection for OFDM-ISAC

Formalization of Sections 2, 3, 4.1, and 4.2 of Weijiang Zhao and Yifeng Xiong, *"Input
Distribution Design for Ranging-Oriented OFDM-ISAC Systems Under Frequency-Selective Fading"*
(arXiv:2604.26778):

1. **Optimization Problem Reformulations & Constraint Equivalences (Sections 3 & 4.1, eqs. (6),
   (8), (9)–(10), (21)–(23))**:
   - Scaled distortion parameter $\widetilde{D} = \frac{N D}{N - 1}$ (`scaledDistortion`).
   - Exact algebraic equivalences between the original EISL constraint,
     the simplified fourth-moment constraint, the inner optimization
     constraint, and the reformulated $(p, d)$ excess-fourth-moment
     constraint.
   - Feasible power-distortion region `IsFeasiblePowerDistortion`, convexity
     (`convex_isFeasiblePowerDistortion`), and non-emptiness witnessed by uniform power allocation
     (`isFeasiblePowerDistortion_uniformPowerAllocation`, `nonempty_isFeasiblePowerDistortion`).

2. **Conditional Gaussian Channel Density, Mutual Information Subadditivity, and Factorized
   Modified Blahut–Arimoto Algorithm (Sections 2 & 3, eqs. (2), (11)–(20), Algorithm 1)**:
   - Single-subcarrier (`subcarrierChannelPDF`) and multi-subcarrier (`ofdmChannelPDF`) conditional
     complex AWGN densities and their exact product factorization (`ofdmChannelPDF_eq_prod`).
   - Differential entropy additivity on product densities (`densityDiffEntropy_prod_eq_sum`),
     KL-divergence subadditivity identity (`densityDiffEntropy_sub_sum_eq_neg_densityRelEntropy`),
     mutual information subadditivity across subcarriers (`mutualInfo_subadditivity_subcarriers`),
     and equality under factorized input distributions (`ofdmOutputPDF_prod_eq_prod`,
     `mutualInfo_subadditivity_eq_of_prod`).
   - Modified Blahut–Arimoto posterior factorization (`baJointPosterior_prod_eq_prod`), exponent
     additivity (`baJointExponent_prod_eq_sum`, `sum_baSubcarrierExponent_eq`), and trial input
     density update factorization (`baJointInputUpdate_sum_eq_prod`).

3. **Gradient Projection QCQP and KKT Conditions (Section 4.2, eqs. (34)–(37))**:
   - Projection objective `projectionObjective` and KKT predicate `IsProjectionKKT`.
   - Closed-form primal recovery equations (`p_eq_of_isProjectionKKT` for eq. (36),
     `d_eq_of_isProjectionKKT` for eq. (37)), inactive distortion specialization ($\mu = 0$),
     converse KKT construction (`isProjectionKKT_of_primal_dual`), strong convexity lower bound
     (`projectionObjective_quadratic_lower_bound_of_kkt`), unique global optimality
     (`projectionObjective_le_of_kkt`, `projectionObjective_eq_iff_of_kkt`), and a concrete
     multi-subcarrier active KKT witness (`exists_nontrivial_projection_kkt_witness`).
   (Output moments and deconvolution tightness are in `Papers.arxiv_2604_26778.Deconvolution`.)

## Main declarations

- `Papers.arxiv_2604_26778.scaledDistortion`,
  `Papers.arxiv_2604_26778.IsFeasiblePowerDistortion`,
  `Papers.arxiv_2604_26778.convex_isFeasiblePowerDistortion`,
  `Papers.arxiv_2604_26778.nonempty_isFeasiblePowerDistortion`.
- `Papers.arxiv_2604_26778.subcarrierChannelPDF`,
  `Papers.arxiv_2604_26778.ofdmChannelPDF`,
  `Papers.arxiv_2604_26778.ofdmChannelPDF_eq_prod`,
  `Papers.arxiv_2604_26778.mutualInfo_subadditivity_subcarriers`.
- `Papers.arxiv_2604_26778.baSubcarrierPosterior`,
  `Papers.arxiv_2604_26778.baJointPosterior`,
  `Papers.arxiv_2604_26778.baSubcarrierExponent`,
  `Papers.arxiv_2604_26778.baJointExponent`,
  `Papers.arxiv_2604_26778.baSubcarrierInputUpdate`,
  `Papers.arxiv_2604_26778.baJointInputUpdate`,
  `Papers.arxiv_2604_26778.baJointPosterior_prod_eq_prod`,
  `Papers.arxiv_2604_26778.baJointExponent_prod_eq_sum`,
  `Papers.arxiv_2604_26778.baJointInputUpdate_sum_eq_prod`.
- `Papers.arxiv_2604_26778.projectionObjective`,
  `Papers.arxiv_2604_26778.IsProjectionKKT`,
  `Papers.arxiv_2604_26778.p_eq_of_isProjectionKKT`,
  `Papers.arxiv_2604_26778.d_eq_of_isProjectionKKT`,
  `Papers.arxiv_2604_26778.isProjectionKKT_of_primal_dual`,
  `Papers.arxiv_2604_26778.projectionObjective_quadratic_lower_bound_of_kkt`,
  `Papers.arxiv_2604_26778.projectionObjective_le_of_kkt`,
  `Papers.arxiv_2604_26778.projectionObjective_eq_iff_of_kkt`.

## Source correspondence

-  (eq. (2), line 86): `subcarrierChannelPDF`, `ofdmChannelPDF`,
  `ofdmChannelPDF_eq_prod`.
- , ,  (eqs. (6), (8), (10),
  lines 120–162): `scaledDistortion`, `eisl_constraint_iff_simplified_constraint`,
  `simplified_constraint_iff_inner_opt_constraint`,
  `inner_opt_constraint_iff_reformulated_constraint`,
  `eisl_constraint_iff_reformulated_constraint`.
- , , ,
  , ,  (eqs. (11)–(20), Algorithm 1,
  lines 168–232): `densityDiffEntropy_prod_eq_sum`,
  `densityDiffEntropy_sub_sum_eq_neg_densityRelEntropy`,
  `mutualInfo_subadditivity_subcarriers`, `ofdmOutputPDF_prod_eq_prod`,
  `mutualInfo_subadditivity_eq_of_prod`, `baSubcarrierPosterior`, `baJointPosterior`,
  `baSubcarrierExponent`, `baJointExponent`, `baSubcarrierInputUpdate`, `baJointInputUpdate`,
  `baJointPosterior_prod_eq_prod`, `baJointExponent_prod_eq_sum`,
  `sum_baSubcarrierExponent_eq`, `baJointInputUpdate_sum_eq_prod`.
-  (eq. (21), lines 250–257): `IsFeasiblePowerDistortion`,
  `convex_isFeasiblePowerDistortion`, `isFeasiblePowerDistortion_uniformPowerAllocation`,
  `nonempty_isFeasiblePowerDistortion`.
- , –,
  ,  (eqs. (34)–(37), lines 383–416):
  `projectionObjective`, `IsProjectionKKT`, `p_eq_of_isProjectionKKT`, `d_eq_of_isProjectionKKT`,
  `d_eq_posPart_of_isProjectionKKT_mu_zero`, `d_eq_d0_of_isProjectionKKT_mu_zero`,
  `p_eq_posPart_of_isProjectionKKT_mu_zero`, `isProjectionKKT_of_primal_dual`,
  `projectionObjective_quadratic_lower_bound_of_kkt`, `projectionObjective_le_of_kkt`,
  `projectionObjective_eq_iff_of_kkt`, `exists_nontrivial_projection_kkt_witness`.
-/

public section

open Filter InformationTheory MeasureTheory PaperLib.InformationTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2604_26778

/-! ### 1. Optimization problem reformulations and constraint equivalences -/

section ConstraintReformulations

/-- Scaled distortion parameter $\widetilde{D} = \frac{N D}{N - 1}$ in eq. (8c) (line 147). -/
noncomputable def scaledDistortion (N : ℕ) (D : ℝ) : ℝ := (N : ℝ) * D / ((N : ℝ) - 1)
/-- Definitional unfolding of `scaledDistortion`. -/
theorem scaledDistortion_def (N : ℕ) (D : ℝ) :
    scaledDistortion N D = (N : ℝ) * D / ((N : ℝ) - 1) := by rfl
/-- When $D = 0$, the scaled distortion parameter $\widetilde{D}$ vanishes. -/
@[simp, grind =] theorem scaledDistortion_zero (N : ℕ) : scaledDistortion N 0 = 0 := by
  simp [scaledDistortion_def]

/-- Exact algebraic equivalence between the original EISL constraint (eq. (6c) with Proposition 1
eq. (7)) and the simplified fourth-moment constraint (eq. (8c), lines 139–147) for $N > 1$. -/
theorem eisl_constraint_iff_simplified_constraint {N : ℕ} (hN : 1 < N) (P D M4 : ℝ)
    (p : Fin N → ℝ) :
    (((N : ℝ) - 1) / (N : ℝ) * M4 - 1 / (N : ℝ) * P ^ 2 +
      1 / (N : ℝ) * (∑ i : Fin N, p i ^ 2) ≤ D) ↔
    (M4 + 1 / ((N : ℝ) - 1) * (∑ i : Fin N, p i ^ 2) ≤
      scaledDistortion N D + 1 / ((N : ℝ) - 1) * P ^ 2) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hratio_pos : 0 < (N : ℝ) / ((N : ℝ) - 1) := div_pos hN0 hN1
  have hinv_pos : 0 < ((N : ℝ) - 1) / (N : ℝ) := div_pos hN1 hN0
  rw [scaledDistortion_def]; constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hratio_pos.le
    have h1 : (N : ℝ) / ((N : ℝ) - 1) *
        (((N : ℝ) - 1) / (N : ℝ) * M4 - 1 / (N : ℝ) * P ^ 2 +
          1 / (N : ℝ) * (∑ i : Fin N, p i ^ 2)) =
        M4 - 1 / ((N : ℝ) - 1) * P ^ 2 + 1 / ((N : ℝ) - 1) * (∑ i : Fin N, p i ^ 2) := by
      field_simp [hN0.ne', hN1.ne']
    have h2 : (N : ℝ) / ((N : ℝ) - 1) * D = (N : ℝ) * D / ((N : ℝ) - 1) := by ring
    linarith
  · intro h
    have hsub : M4 - 1 / ((N : ℝ) - 1) * P ^ 2 + 1 / ((N : ℝ) - 1) * (∑ i : Fin N, p i ^ 2) ≤
        (N : ℝ) * D / ((N : ℝ) - 1) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hinv_pos.le
    have h1 : ((N : ℝ) - 1) / (N : ℝ) *
        (M4 - 1 / ((N : ℝ) - 1) * P ^ 2 + 1 / ((N : ℝ) - 1) * (∑ i : Fin N, p i ^ 2)) =
        ((N : ℝ) - 1) / (N : ℝ) * M4 - 1 / (N : ℝ) * P ^ 2 +
          1 / (N : ℝ) * (∑ i : Fin N, p i ^ 2) := by
      field_simp [hN0.ne', hN1.ne']
    have h2 : ((N : ℝ) - 1) / (N : ℝ) * ((N : ℝ) * D / ((N : ℝ) - 1)) = D := by
      field_simp [hN0.ne', hN1.ne']
    linarith

/-- Exact algebraic equivalence between the simplified constraint (eq. (8c)) and the inner
optimization fourth-moment constraint (eq. (10c), line 160). -/
theorem simplified_constraint_iff_inner_opt_constraint {N : ℕ} (hN : 1 < N) (P D M4 : ℝ)
    (p : Fin N → ℝ) :
    (M4 + 1 / ((N : ℝ) - 1) * (∑ i : Fin N, p i ^ 2) ≤
      scaledDistortion N D + 1 / ((N : ℝ) - 1) * P ^ 2) ↔
    (M4 ≤ scaledDistortion N D + (P ^ 2 - ∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1)) := by
  have hN1 : ((N : ℝ) - 1) ≠ 0 := (sub_pos.mpr (by exact_mod_cast hN)).ne'
  have hring : (P ^ 2 - ∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1) =
      1 / ((N : ℝ) - 1) * P ^ 2 - 1 / ((N : ℝ) - 1) * (∑ i : Fin N, p i ^ 2) := by
    field_simp [hN1]
  rw [hring]; constructor <;> intro h <;> linarith

/-- Exact algebraic equivalence between the inner optimization fourth-moment constraint (eq. (10c))
with $M_4 = \sum_{i=1}^N (d_i + p_i^2)$ and the reformulated $(p, d)$ excess-fourth-moment
constraint (eq. (21c), line 254) for $N > 1$. -/
theorem inner_opt_constraint_iff_reformulated_constraint {N : ℕ} (hN : 1 < N) (P D : ℝ)
    (p d : Fin N → ℝ) :
    (∑ i : Fin N, (d i + p i ^ 2) ≤
      scaledDistortion N D + (P ^ 2 - ∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1)) ↔
    ((∑ i : Fin N, d i) + (N : ℝ) * (∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1) ≤
      ((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1)) := by
  have hN1 : ((N : ℝ) - 1) ≠ 0 := (sub_pos.mpr (by exact_mod_cast hN)).ne'
  rw [Finset.sum_add_distrib, scaledDistortion_def]
  have h1 : (N : ℝ) * D / ((N : ℝ) - 1) + (P ^ 2 - ∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1) =
      ((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1) - (∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1) := by ring
  have h2 : (∑ i : Fin N, p i ^ 2) + (∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1) =
      (N : ℝ) * (∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1) := by field_simp [hN1]; ring
  rw [h1]; constructor <;> intro h <;> linarith

/-- End-to-end equivalence between the original EISL constraint (eq. (6c)) with
$M_4 = \sum_{i=1}^N (d_i + p_i^2)$ and the reformulated $(p, d)$ constraint (eq. (21c)) for
$N > 1$. -/
theorem eisl_constraint_iff_reformulated_constraint {N : ℕ} (hN : 1 < N) (P D : ℝ)
    (p d : Fin N → ℝ) :
    (((N : ℝ) - 1) / (N : ℝ) * (∑ i : Fin N, (d i + p i ^ 2)) - 1 / (N : ℝ) * P ^ 2 +
      1 / (N : ℝ) * (∑ i : Fin N, p i ^ 2) ≤ D) ↔
    ((∑ i : Fin N, d i) + (N : ℝ) * (∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1) ≤
      ((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1)) :=
  (eisl_constraint_iff_simplified_constraint hN P D (∑ i : Fin N, (d i + p i ^ 2)) p).trans
    ((simplified_constraint_iff_inner_opt_constraint hN P D (∑ i : Fin N, (d i + p i ^ 2)) p).trans
      (inner_opt_constraint_iff_reformulated_constraint hN P D p d))

/-- Feasible region of the reformulated power and excess-fourth-moment allocation problem
(eqs. (21b)–(21d)  and eqs. (34b)–(34d)
). -/
def IsFeasiblePowerDistortion {N : ℕ} (P D : ℝ) (p d : Fin N → ℝ) : Prop :=
  (∑ i : Fin N, p i = P) ∧
  (∑ i : Fin N, d i + (N : ℝ) * (∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1) ≤
    ((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1)) ∧
  (∀ i : Fin N, 0 ≤ p i) ∧ (∀ i : Fin N, 0 ≤ d i)
/-- Definitional unfolding of `IsFeasiblePowerDistortion`. -/
theorem isFeasiblePowerDistortion_def {N : ℕ} (P D : ℝ) (p d : Fin N → ℝ) :
    IsFeasiblePowerDistortion P D p d ↔
      (∑ i : Fin N, p i = P) ∧
      (∑ i : Fin N, d i + (N : ℝ) * (∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1) ≤
        ((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1)) ∧
      (∀ i : Fin N, 0 ≤ p i) ∧ (∀ i : Fin N, 0 ≤ d i) := Iff.rfl
theorem isFeasiblePowerDistortion_iff {N : ℕ} {P D : ℝ} {p d : Fin N → ℝ} :
    IsFeasiblePowerDistortion P D p d ↔
      (∑ i : Fin N, p i = P) ∧
      (∑ i : Fin N, d i + (N : ℝ) * (∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1) ≤
        ((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1)) ∧
      (∀ i : Fin N, 0 ≤ p i) ∧ (∀ i : Fin N, 0 ≤ d i) := Iff.rfl

/-- Pointwise quadratic convexity inequality $(a x + b y)^2 \le a x^2 + b y^2$ for $a, b \ge 0$
with $a + b = 1$. -/
private lemma sq_convex_comb_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (x - y) ^ 2 := by ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- For $N > 1$, the feasible power-distortion region
`{pd | IsFeasiblePowerDistortion P D pd.1 pd.2}` is convex (Section 4.2, line 391). -/
theorem convex_isFeasiblePowerDistortion {N : ℕ} (hN : 1 < N) (P D : ℝ) :
    Convex ℝ {pd : (Fin N → ℝ) × (Fin N → ℝ) | IsFeasiblePowerDistortion P D pd.1 pd.2} := by
  intro ⟨p₁, d₁⟩ h₁ ⟨p₂, d₂⟩ h₂ a b ha hb hab
  rcases h₁ with ⟨hp₁_sum, hd₁_ineq, hp₁_nonneg, hd₁_nonneg⟩
  rcases h₂ with ⟨hp₂_sum, hd₂_ineq, hp₂_nonneg, hd₂_nonneg⟩
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  refine ⟨?_, ?_, fun i ↦ add_nonneg (mul_nonneg ha (hp₁_nonneg i)) (mul_nonneg hb (hp₂_nonneg i)),
    fun i ↦ add_nonneg (mul_nonneg ha (hd₁_nonneg i)) (mul_nonneg hb (hd₂_nonneg i))⟩
  · simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp₁_sum, hp₂_sum]
    calc a * P + b * P = (a + b) * P := by ring
      _ = P := by rw [hab, one_mul]
  · simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq_sum : ∑ i : Fin N, (a * p₁ i + b * p₂ i) ^ 2 ≤
        a * (∑ i : Fin N, p₁ i ^ 2) + b * (∑ i : Fin N, p₂ i ^ 2) := by
      calc ∑ i : Fin N, (a * p₁ i + b * p₂ i) ^ 2
          ≤ ∑ i : Fin N, (a * p₁ i ^ 2 + b * p₂ i ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ sq_convex_comb_le ha hb hab
        _ = a * (∑ i : Fin N, p₁ i ^ 2) + b * (∑ i : Fin N, p₂ i ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hd_sum : ∑ i : Fin N, (a * d₁ i + b * d₂ i) =
        a * (∑ i : Fin N, d₁ i) + b * (∑ i : Fin N, d₂ i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hquad_le : (N : ℝ) * (∑ i : Fin N, (a * p₁ i + b * p₂ i) ^ 2) / ((N : ℝ) - 1) ≤
        a * ((N : ℝ) * (∑ i : Fin N, p₁ i ^ 2) / ((N : ℝ) - 1)) +
        b * ((N : ℝ) * (∑ i : Fin N, p₂ i ^ 2) / ((N : ℝ) - 1)) := by
      calc (N : ℝ) * (∑ i : Fin N, (a * p₁ i + b * p₂ i) ^ 2) / ((N : ℝ) - 1)
          ≤ (N : ℝ) * (a * (∑ i : Fin N, p₁ i ^ 2) + b * (∑ i : Fin N, p₂ i ^ 2)) /
              ((N : ℝ) - 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_sum hN0) hN1.le
        _ = a * ((N : ℝ) * (∑ i : Fin N, p₁ i ^ 2) / ((N : ℝ) - 1)) +
            b * ((N : ℝ) * (∑ i : Fin N, p₂ i ^ 2) / ((N : ℝ) - 1)) := by ring
    have hcomb1 := mul_le_mul_of_nonneg_left hd₁_ineq ha
    have hcomb2 := mul_le_mul_of_nonneg_left hd₂_ineq hb
    have hRHS : a * (((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1)) +
        b * (((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1)) =
        ((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1) := by
      calc a * (((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1)) +
          b * (((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1))
          = (a + b) * (((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1)) := by ring
        _ = ((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1) := by rw [hab, one_mul]
    linarith

/-- Uniform power allocation $p_i = P / N$ with zero excess fourth moment $d_i = 0$ is feasible
whenever $N > 1$, $P \ge 0$, and $D \ge 0$. -/
theorem isFeasiblePowerDistortion_uniformPowerAllocation {N : ℕ} (hN : 1 < N) {P D : ℝ}
    (hP : 0 ≤ P) (hD : 0 ≤ D) :
    IsFeasiblePowerDistortion P D (fun _ : Fin N ↦ P / (N : ℝ)) 0 := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  refine ⟨by simp [Finset.sum_const, mul_div_cancel₀ P hN0.ne'], ?_,
    fun _ ↦ div_nonneg hP hN0.le, fun _ ↦ le_rfl⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, zero_add]
  have hsq : (N : ℝ) * ((N : ℝ) * (P / (N : ℝ)) ^ 2) / ((N : ℝ) - 1) =
      P ^ 2 / ((N : ℝ) - 1) := by field_simp [hN0.ne', hN1.ne']
  rw [hsq]
  exact div_le_div_of_nonneg_right (by nlinarith) hN1.le

/-- The feasible power-distortion region is non-empty whenever $N > 1$, $P \ge 0$, and $D \ge 0$. -/
theorem nonempty_isFeasiblePowerDistortion {N : ℕ} (hN : 1 < N) {P D : ℝ}
    (hP : 0 ≤ P) (hD : 0 ≤ D) :
    {pd : (Fin N → ℝ) × (Fin N → ℝ) | IsFeasiblePowerDistortion P D pd.1 pd.2}.Nonempty :=
  ⟨(fun _ ↦ P / (N : ℝ), 0), isFeasiblePowerDistortion_uniformPowerAllocation hN hP hD⟩

end ConstraintReformulations

/-! ### 2. Conditional Gaussian channel density, MI subadditivity, and BA factorization -/

section ChannelAndBlahutArimoto

/-- Single-subcarrier conditional circularly symmetric complex AWGN density
$p_{\rv{y}_i|\rv{x}_i}(y_i|x_i) = \pi^{-1} \exp(-\|y_i - h_i x_i\|^2)$ (eq. (2), line 75). -/
noncomputable def subcarrierChannelPDF (h x y : ℂ) : ℝ :=
  Real.pi⁻¹ * Real.exp (-‖y - h * x‖ ^ 2)
/-- Definitional unfolding of `subcarrierChannelPDF`. -/
theorem subcarrierChannelPDF_def (h x y : ℂ) :
    subcarrierChannelPDF h x y = Real.pi⁻¹ * Real.exp (-‖y - h * x‖ ^ 2) := by rfl
/-- The single-subcarrier conditional AWGN density is strictly positive everywhere. -/
theorem subcarrierChannelPDF_pos (h x y : ℂ) : 0 < subcarrierChannelPDF h x y :=
  mul_pos (inv_pos.mpr Real.pi_pos) (Real.exp_pos _)
/-- The single-subcarrier conditional AWGN density is nonnegative everywhere. -/
theorem subcarrierChannelPDF_nonneg (h x y : ℂ) : 0 ≤ subcarrierChannelPDF h x y :=
  (subcarrierChannelPDF_pos h x y).le

/-- Multi-subcarrier conditional OFDM AWGN channel density
$p_{\RV{y}|\RV{x}}(\V{y}|\V{x}) = \pi^{-N} \exp(-\sum_{i=1}^N \|y_i - h_i x_i\|^2)$
(eq. (2) , line 86). -/
noncomputable def ofdmChannelPDF {N : ℕ} (h x y : Fin N → ℂ) : ℝ :=
  (Real.pi : ℝ) ^ (-(N : ℤ)) * Real.exp (-∑ i : Fin N, ‖y i - h i * x i‖ ^ 2)
/-- Definitional unfolding of `ofdmChannelPDF`. -/
theorem ofdmChannelPDF_def {N : ℕ} (h x y : Fin N → ℂ) :
    ofdmChannelPDF h x y =
      (Real.pi : ℝ) ^ (-(N : ℤ)) * Real.exp (-∑ i : Fin N, ‖y i - h i * x i‖ ^ 2) := by rfl

/-- Exact product factorization of the multi-subcarrier conditional OFDM channel density across
subcarriers (eq. (2)  and Section 3, line 203). -/
theorem ofdmChannelPDF_eq_prod {N : ℕ} (h x y : Fin N → ℂ) :
    ofdmChannelPDF h x y = ∏ i : Fin N, subcarrierChannelPDF (h i) (x i) (y i) := by
  simp only [ofdmChannelPDF_def, subcarrierChannelPDF_def, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum, ← Finset.sum_neg_distrib, zpow_neg, zpow_natCast, inv_pow]

/-- The multi-subcarrier conditional OFDM channel density is strictly positive everywhere. -/
theorem ofdmChannelPDF_pos {N : ℕ} (h x y : Fin N → ℂ) : 0 < ofdmChannelPDF h x y := by
  rw [ofdmChannelPDF_eq_prod]
  exact Finset.prod_pos fun i _ ↦ subcarrierChannelPDF_pos (h i) (x i) (y i)

/-- Replacing a single factor $p_i$ in a product $\prod_{j=1}^N p_j$ by $p_i \cdot c$ multiplies
the product by $c$. -/
private lemma prod_mul_single_factor {N : ℕ} [DecidableEq (Fin N)] (a : Fin N → ℝ) (i : Fin N)
    (c : ℝ) :
    (∏ j : Fin N, (if j = i then a i * c else a j)) = (∏ j : Fin N, a j) * c := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hcongr : ∏ j ∈ Finset.univ.erase i, (if j = i then a i * c else a j) =
      ∏ j ∈ Finset.univ.erase i, a j :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [hcongr, mul_right_comm, Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)]

/-- Replacing the $i$-th coordinate function in a product of densities by $p_i \cdot g$. -/
private lemma prod_mul_single_fn {N : ℕ} [DecidableEq (Fin N)] (p : Fin N → ℂ → ℝ)
    (i : Fin N) (g : ℂ → ℝ) (y : Fin N → ℂ) :
    (∏ j : Fin N, p j (y j)) * g (y i) =
      ∏ j : Fin N, (if j = i then p j (y j) * g (y j) else p j (y j)) := by
  have hcongr : (∏ j : Fin N, (if j = i then p i (y i) * g (y i) else p j (y j))) =
      ∏ j : Fin N, (if j = i then p j (y j) * g (y j) else p j (y j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; rfl
    · simp [hji]
  rw [← hcongr]
  exact (prod_mul_single_factor (fun j ↦ p j (y j)) i (g (y i))).symm

/-- Fubini expectation of a single-coordinate function $g(y_i)$ against a factorized density
$\prod_{j=1}^N p_j(y_j)$ when every factor $p_j$ ($j \ne i$) integrates to $1$. -/
theorem integral_prod_mul_single_coord {N : ℕ} (p : Fin N → ℂ → ℝ) (i : Fin N) (g : ℂ → ℝ)
    (hmass : ∀ j : Fin N, j ≠ i → ∫ z : ℂ, p j z = 1) :
    (∫ y : Fin N → ℂ, (∏ j : Fin N, p j (y j)) * g (y i)) = ∫ z : ℂ, p i z * g z := by
  classical
  let F : (j : Fin N) → ℂ → ℝ := fun j z ↦ if j = i then p j z * g z else p j z
  have hpt : ∀ y : Fin N → ℂ, (∏ j : Fin N, p j (y j)) * g (y i) = ∏ j : Fin N, F j (y j) :=
    fun y ↦ prod_mul_single_fn p i g y
  simp_rw [hpt, MeasureTheory.integral_fin_nat_prod_volume_eq_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hfirst : ∫ z : ℂ, F i z = ∫ z : ℂ, p i z * g z := by
    dsimp only [F]; simp only [↓reduceIte]
  have hrest : ∏ j ∈ Finset.univ.erase i, (∫ z : ℂ, F j z) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    dsimp only [F]; simp only [hne, ↓reduceIte]; exact hmass j hne
  rw [hfirst, hrest, mul_one]

/-- Integrability of $(y \mapsto (\prod_j p_j(y_j)) g(y_i))$ on `Fin N → ℂ` from coordinatewise
integrability. -/
theorem integrable_prod_mul_single_coord {N : ℕ} (p : Fin N → ℂ → ℝ) (i : Fin N) (g : ℂ → ℝ)
    (hp_int : ∀ j : Fin N, j ≠ i → Integrable (p j) volume)
    (hg_int : Integrable (fun z : ℂ ↦ p i z * g z) volume) :
    Integrable (fun y : Fin N → ℂ ↦ (∏ j : Fin N, p j (y j)) * g (y i)) volume := by
  classical
  let F : (j : Fin N) → ℂ → ℝ := fun j z ↦ if j = i then p j z * g z else p j z
  have hpt : (fun y : Fin N → ℂ ↦ (∏ j : Fin N, p j (y j)) * g (y i)) =
      fun y : Fin N → ℂ ↦ ∏ j : Fin N, F j (y j) :=
    funext fun y ↦ prod_mul_single_fn p i g y
  rw [hpt]
  refine MeasureTheory.Integrable.fin_nat_prod fun j ↦ ?_
  dsimp only [F]
  by_cases hji : j = i
  · subst hji; simp [hg_int]
  · simp [hji, hp_int j hji]

/-- **Additivity of differential entropy for factorized product densities on `Fin N → ℂ`**:
if each $p_i : \mathbb{C} \to \mathbb{R}$ is a strictly positive density integrating to $1$ with
integrable $p_i \ln p_i$, then $h(\prod_{i=1}^N p_i) = \sum_{i=1}^N h(p_i)$. -/
theorem densityDiffEntropy_prod_eq_sum {N : ℕ} (p : Fin N → ℂ → ℝ)
    (hp_pos : ∀ i z, 0 < p i z) (hp_int : ∀ i, Integrable (p i) volume)
    (hmass : ∀ i, ∫ z : ℂ, p i z = 1)
    (hlog_int : ∀ i, Integrable (fun z : ℂ ↦ p i z * Real.log (p i z)) volume) :
    densityDiffEntropy (volume : Measure (Fin N → ℂ))
      (fun y : Fin N → ℂ ↦ ∏ i : Fin N, p i (y i)) =
    ∑ i : Fin N, densityDiffEntropy (volume : Measure ℂ) (p i) := by
  have hpt : (fun y : Fin N → ℂ ↦ (∏ j : Fin N, p j (y j)) *
      Real.log (∏ j : Fin N, p j (y j))) =
      fun y : Fin N → ℂ ↦ ∑ i : Fin N, (∏ j : Fin N, p j (y j)) * Real.log (p i (y i)) := by
    ext y; rw [Real.log_prod fun j _ ↦ (hp_pos j (y j)).ne', Finset.mul_sum]
  rw [densityDiffEntropy_def, hpt,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_prod_mul_single_coord p i (fun z ↦ Real.log (p i z))
        (fun j _ ↦ hp_int j) (hlog_int i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_prod_mul_single_coord p i (fun z ↦ Real.log (p i z)) (fun j _ ↦ hmass j),
    densityDiffEntropy_def]

/-- **Exact KL divergence identity for joint vs. marginal differential entropy**:
for any joint density $p_Y$ on `Fin N → ℂ` and strictly positive marginal densities $p_{Y,i}$ on
$\mathbb{C}$ whose log-marginals have consistent expectations under $p_Y$ and $p_{Y,i}$,
$h(\RV{y}) - \sum_{i=1}^N h(\rv{y}_i) = -D_{\mathrm{KL}}(p_Y \parallel \prod_{i=1}^N p_{Y,i})$. -/
theorem densityDiffEntropy_sub_sum_eq_neg_densityRelEntropy {N : ℕ}
    (p_Y : (Fin N → ℂ) → ℝ) (p_Yi : Fin N → ℂ → ℝ) (hp_Yi_pos : ∀ i z, 0 < p_Yi i z)
    (hp_Y_log : Integrable (fun y : Fin N → ℂ ↦ p_Y y * Real.log (p_Y y)) volume)
    (hmarg_int : ∀ i : Fin N,
      Integrable (fun y : Fin N → ℂ ↦ p_Y y * Real.log (p_Yi i (y i))) volume)
    (hmarg_eq : ∀ i : Fin N,
      (∫ y : Fin N → ℂ, p_Y y * Real.log (p_Yi i (y i))) =
        ∫ z : ℂ, p_Yi i z * Real.log (p_Yi i z)) :
    densityDiffEntropy (volume : Measure (Fin N → ℂ)) p_Y -
      (∑ i : Fin N, densityDiffEntropy (volume : Measure ℂ) (p_Yi i)) =
    -densityRelEntropy (volume : Measure (Fin N → ℂ)) p_Y
      (fun y : Fin N → ℂ ↦ ∏ i : Fin N, p_Yi i (y i)) := by
  let q : (Fin N → ℂ) → ℝ := fun y ↦ ∏ i : Fin N, p_Yi i (y i)
  have hq_pos : ∀ᵐ y ∂(volume : Measure (Fin N → ℂ)), 0 < q y :=
    ae_of_all _ fun y ↦ Finset.prod_pos fun i _ ↦ hp_Yi_pos i (y i)
  have hq_log_eq : (fun y : Fin N → ℂ ↦ p_Y y * Real.log (q y)) =
      fun y : Fin N → ℂ ↦ ∑ i : Fin N, p_Y y * Real.log (p_Yi i (y i)) := by
    ext y; dsimp only [q]; rw [Real.log_prod fun i _ ↦ (hp_Yi_pos i (y i)).ne', Finset.mul_sum]
  have hq_log_int : Integrable (fun y : Fin N → ℂ ↦ p_Y y * Real.log (q y)) volume :=
    hq_log_eq ▸ integrable_finsetSum Finset.univ fun i _ ↦ hmarg_int i
  have hj := jaynesEntropy_eq_densityDiffEntropy_add_integral_mul_log hq_pos hp_Y_log hq_log_int
  rw [jaynesEntropy_eq_neg_densityRelEntropy, hq_log_eq,
    integral_finsetSum Finset.univ fun i _ ↦ hmarg_int i] at hj
  have hsum_ent : (∑ i : Fin N, ∫ y : Fin N → ℂ, p_Y y * Real.log (p_Yi i (y i))) =
      -∑ i : Fin N, densityDiffEntropy (volume : Measure ℂ) (p_Yi i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmarg_eq i, densityDiffEntropy_def, neg_neg]
  linarith

/-- **Mutual information subadditivity across subcarriers (eqs. (13a)–(13e), lines 183–189)**:
$$I(\RV{x}; \RV{y}) = h(\RV{y}) - \sum_{i=1}^N h(\rv{n}_i) \le
  \sum_{i=1}^N \left(h(\rv{y}_i) - h(\rv{n}_i)\right) = \sum_{i=1}^N I(\rv{x}_i; \rv{y}_i).$$ -/
theorem mutualInfo_subadditivity_subcarriers {N : ℕ}
    (p_Y : (Fin N → ℂ) → ℝ) (p_Yi : Fin N → ℂ → ℝ) (h_n : Fin N → ℝ)
    (hp_Y_nonneg : 0 ≤ᵐ[volume] p_Y) (hp_Yi_pos : ∀ i z, 0 < p_Yi i z)
    (hp_Y_int : Integrable p_Y volume) (hp_Yi_int : ∀ i, Integrable (p_Yi i) volume)
    (hp_Y_mass : ∫ y : Fin N → ℂ, p_Y y = 1) (hp_Yi_mass : ∀ i, ∫ z : ℂ, p_Yi i z = 1)
    (hp_Y_log : Integrable (fun y : Fin N → ℂ ↦ p_Y y * Real.log (p_Y y)) volume)
    (hmarg_int : ∀ i : Fin N,
      Integrable (fun y : Fin N → ℂ ↦ p_Y y * Real.log (p_Yi i (y i))) volume)
    (hmarg_eq : ∀ i : Fin N,
      (∫ y : Fin N → ℂ, p_Y y * Real.log (p_Yi i (y i))) =
        ∫ z : ℂ, p_Yi i z * Real.log (p_Yi i z)) :
    densityDiffEntropy (volume : Measure (Fin N → ℂ)) p_Y - (∑ i : Fin N, h_n i) ≤
      ∑ i : Fin N, (densityDiffEntropy (volume : Measure ℂ) (p_Yi i) - h_n i) := by
  let q : (Fin N → ℂ) → ℝ := fun y ↦ ∏ i : Fin N, p_Yi i (y i)
  have hq_pos : ∀ y : Fin N → ℂ, 0 < q y := fun y ↦ Finset.prod_pos fun i _ ↦ hp_Yi_pos i (y i)
  have hq_nonneg : 0 ≤ᵐ[volume] q := ae_of_all _ fun y ↦ (hq_pos y).le
  have hpq : ∀ᵐ y ∂(volume : Measure (Fin N → ℂ)), q y = 0 → p_Y y = 0 :=
    ae_of_all _ fun y h0 ↦ absurd h0 (hq_pos y).ne'
  have hq_int : Integrable q volume := MeasureTheory.Integrable.fin_nat_prod hp_Yi_int
  have hq_mass : ∫ y : Fin N → ℂ, q y = 1 := by
    dsimp only [q]
    rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod]
    exact Finset.prod_eq_one fun i _ ↦ hp_Yi_mass i
  have hq_log_eq : (fun y : Fin N → ℂ ↦ p_Y y * Real.log (q y)) =
      fun y : Fin N → ℂ ↦ ∑ i : Fin N, p_Y y * Real.log (p_Yi i (y i)) := by
    ext y; dsimp only [q]; rw [Real.log_prod fun i _ ↦ (hp_Yi_pos i (y i)).ne', Finset.mul_sum]
  have hq_log_int : Integrable (fun y : Fin N → ℂ ↦ p_Y y * Real.log (q y)) volume :=
    hq_log_eq ▸ integrable_finsetSum Finset.univ fun i _ ↦ hmarg_int i
  have hdiv_ae : (fun y : Fin N → ℂ ↦ p_Y y * Real.log (p_Y y / q y)) =ᵐ[volume]
      fun y : Fin N → ℂ ↦ p_Y y * Real.log (p_Y y) - p_Y y * Real.log (q y) := by
    refine ae_of_all _ fun y ↦ ?_
    by_cases hpy : p_Y y = 0
    · simp [hpy]
    · dsimp only
      rw [Real.log_div hpy (hq_pos y).ne', mul_sub]
  have hrel_nonneg := densityRelEntropy_nonneg hp_Y_nonneg hq_nonneg hpq hp_Y_int hq_int
    (hp_Y_mass.trans hq_mass.symm) ((hp_Y_log.sub hq_log_int).congr hdiv_ae.symm)
  have hdiff := densityDiffEntropy_sub_sum_eq_neg_densityRelEntropy p_Y p_Yi hp_Yi_pos hp_Y_log
    hmarg_int hmarg_eq
  rw [Finset.sum_sub_distrib]; linarith

/-- When the input density factorizes as $p_{\RV{x}}(\V{x}) = \prod_{i=1}^N p_{\rv{x}_i}(x_i)$
(eq. (14), line 193) and the channel transition density factorizes as
$\prod_{i=1}^N p_i(y_i|x_i)$, the marginal output density
$p_{\RV{y}}(\V{y}) = \int p_{\RV{x}}(\V{x}) p_{\RV{y}|\RV{x}}(\V{y}|\V{x})\,\mathrm{d}\V{x}$
factorizes as $\prod_{i=1}^N \int p_{\rv{x}_i}(x_i) p_i(y_i|x_i)\,\mathrm{d}x_i$. -/
theorem ofdmOutputPDF_prod_eq_prod {N : ℕ} (p_Xi : Fin N → ℂ → ℝ)
    (p_cond : Fin N → ℂ → ℂ → ℝ) (y : Fin N → ℂ) :
    (∫ x : Fin N → ℂ, (∏ i : Fin N, p_Xi i (x i)) * (∏ i : Fin N, p_cond i (x i) (y i))) =
      ∏ i : Fin N, ∫ x_i : ℂ, p_Xi i x_i * p_cond i x_i (y i) := by
  simp_rw [← Finset.prod_mul_distrib]
  exact MeasureTheory.integral_fin_nat_prod_volume_eq_prod
    (fun i x_i ↦ p_Xi i x_i * p_cond i x_i (y i))

/-- Equality in mutual information subadditivity (eqs. (13a)–(13e)) holds whenever the output
density factorizes as $p_{\RV{y}}(\V{y}) = \prod_{i=1}^N p_{\rv{y}_i}(y_i)$. -/
theorem mutualInfo_subadditivity_eq_of_prod {N : ℕ} (p_Yi : Fin N → ℂ → ℝ) (h_n : Fin N → ℝ)
    (hp_pos : ∀ i z, 0 < p_Yi i z) (hp_int : ∀ i, Integrable (p_Yi i) volume)
    (hmass : ∀ i, ∫ z : ℂ, p_Yi i z = 1)
    (hlog_int : ∀ i, Integrable (fun z : ℂ ↦ p_Yi i z * Real.log (p_Yi i z)) volume) :
    densityDiffEntropy (volume : Measure (Fin N → ℂ))
      (fun y : Fin N → ℂ ↦ ∏ i : Fin N, p_Yi i (y i)) - (∑ i : Fin N, h_n i) =
    ∑ i : Fin N, (densityDiffEntropy (volume : Measure ℂ) (p_Yi i) - h_n i) := by
  rw [densityDiffEntropy_prod_eq_sum p_Yi hp_pos hp_int hmass hlog_int, Finset.sum_sub_distrib]

/-- Single-subcarrier Blahut–Arimoto trial *a posteriori* update (eq. (17)
and Algorithm 1 line 225):
$$q_i(x_i|y_i) = \frac{r_i(x_i) p_{\rv{y}_i|\rv{x}_i}(y_i|x_i)}
  {\int r_i(x_i') p_{\rv{y}_i|\rv{x}_i}(y_i|x_i')\,\mathrm{d}x_i'}.$$ -/
noncomputable def baSubcarrierPosterior (r p_cond : ℂ → ℝ) (x : ℂ) : ℝ :=
  r x * p_cond x / ∫ x', r x' * p_cond x'
/-- Definitional unfolding of `baSubcarrierPosterior`. -/
theorem baSubcarrierPosterior_def (r p_cond : ℂ → ℝ) (x : ℂ) :
    baSubcarrierPosterior r p_cond x = r x * p_cond x / ∫ x', r x' * p_cond x' := by rfl

/-- Joint multi-subcarrier Blahut–Arimoto trial *a posteriori* update (eq. (11) ,
line 169):
$$q(\V{x}|\V{y}) = \frac{r(\V{x}) p_{\RV{y}|\RV{x}}(\V{y}|\V{x})}
  {\int r(\V{x}') p_{\RV{y}|\RV{x}}(\V{y}|\V{x}')\,\mathrm{d}\V{x}'}.$$ -/
noncomputable def baJointPosterior {N : ℕ} (r : (Fin N → ℂ) → ℝ)
    (p_cond : (Fin N → ℂ) → (Fin N → ℂ) → ℝ) (y x : Fin N → ℂ) : ℝ :=
  r x * p_cond x y / ∫ x', r x' * p_cond x' y
/-- Definitional unfolding of `baJointPosterior`. -/
theorem baJointPosterior_def {N : ℕ} (r : (Fin N → ℂ) → ℝ)
    (p_cond : (Fin N → ℂ) → (Fin N → ℂ) → ℝ) (y x : Fin N → ℂ) :
    baJointPosterior r p_cond y x = r x * p_cond x y / ∫ x', r x' * p_cond x' y := by rfl

/-- **Blahut–Arimoto Posterior Factorization Theorem (eqs. (11), (16)–(17), lines 200–207)**:
when the trial input density factorizes as $r(\V{x}) = \prod_{i=1}^N r_i(x_i)$ and the conditional
channel density factorizes as $p_{\RV{y}|\RV{x}}(\V{y}|\V{x}) = \prod_{i=1}^N p_i(y_i|x_i)$, the
joint BA posterior $q(\V{x}|\V{y})$ factorizes as $\prod_{i=1}^N q_i(x_i|y_i)$. -/
theorem baJointPosterior_prod_eq_prod {N : ℕ} (r_i : Fin N → ℂ → ℝ)
    (p_i : Fin N → ℂ → ℂ → ℝ) (y x : Fin N → ℂ) :
    baJointPosterior (fun x' ↦ ∏ i : Fin N, r_i i (x' i))
      (fun x' y' ↦ ∏ i : Fin N, p_i i (x' i) (y' i)) y x =
    ∏ i : Fin N, baSubcarrierPosterior (r_i i) (fun x_i ↦ p_i i x_i (y i)) (x i) := by
  simp only [baJointPosterior_def, baSubcarrierPosterior_def]
  simp_rw [← Finset.prod_mul_distrib]
  rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod
    (fun i x_i ↦ r_i i x_i * p_i i x_i (y i)), Finset.prod_div_distrib]

/-- Specialization of `baJointPosterior_prod_eq_prod` to `ofdmChannelPDF h`: the joint BA
posterior for the OFDM AWGN channel factorizes into the product of `baSubcarrierPosterior` over
subcarriers. -/
theorem baJointPosterior_ofdmChannelPDF_eq_prod {N : ℕ} (r_i : Fin N → ℂ → ℝ)
    (h y x : Fin N → ℂ) :
    baJointPosterior (fun x' ↦ ∏ i : Fin N, r_i i (x' i)) (ofdmChannelPDF h) y x =
    ∏ i : Fin N,
      baSubcarrierPosterior (r_i i) (fun x_i ↦ subcarrierChannelPDF (h i) x_i (y i)) (x i) := by
  have hcongr : ofdmChannelPDF h =
      fun x' y' : Fin N → ℂ ↦ ∏ i : Fin N, subcarrierChannelPDF (h i) (x' i) (y' i) :=
    funext fun x' ↦ funext fun y' ↦ ofdmChannelPDF_eq_prod h x' y'
  rw [hcongr]
  exact baJointPosterior_prod_eq_prod r_i (fun i x_i y_i ↦ subcarrierChannelPDF (h i) x_i y_i) y x

/-- Single-subcarrier Blahut–Arimoto exponent $g_i(x_i)$ (eq. (19)  and
Algorithm 1 line 226):
$$g_i(x_i) = \int p_{\rv{y}_i|\rv{x}_i}(y_i|x_i) \ln q_i(x_i|y_i)\,\mathrm{d}y_i -
  \lambda_i \|x_i\|^2 - \mu \|x_i\|^4.$$ -/
noncomputable def baSubcarrierExponent (p_cond : ℂ → ℂ → ℝ) (q : ℂ → ℂ → ℝ)
    (lam_i mu : ℝ) (x : ℂ) : ℝ :=
  (∫ y, p_cond x y * Real.log (q x y)) - lam_i * ‖x‖ ^ 2 - mu * ‖x‖ ^ 4
/-- Definitional unfolding of `baSubcarrierExponent`. -/
theorem baSubcarrierExponent_def (p_cond : ℂ → ℂ → ℝ) (q : ℂ → ℂ → ℝ)
    (lam_i mu : ℝ) (x : ℂ) :
    baSubcarrierExponent p_cond q lam_i mu x =
      (∫ y, p_cond x y * Real.log (q x y)) - lam_i * ‖x‖ ^ 2 - mu * ‖x‖ ^ 4 := by rfl

/-- Joint multi-subcarrier Blahut–Arimoto exponent in eq. (12) (,
line 173):
$$G(\V{x}) = \int p_{\RV{y}|\RV{x}}(\V{y}|\V{x}) \ln q(\V{x}|\V{y})\,\mathrm{d}\V{y} -
  \sum_{i=1}^N \lambda_i \|x_i\|^2 - \mu \sum_{i=1}^N \|x_i\|^4.$$ -/
noncomputable def baJointExponent {N : ℕ} (p_cond : (Fin N → ℂ) → (Fin N → ℂ) → ℝ)
    (q : (Fin N → ℂ) → (Fin N → ℂ) → ℝ) (lam : Fin N → ℝ) (mu : ℝ) (x : Fin N → ℂ) : ℝ :=
  (∫ y, p_cond x y * Real.log (q x y)) -
    (∑ i : Fin N, lam i * ‖x i‖ ^ 2) - mu * (∑ i : Fin N, ‖x i‖ ^ 4)
/-- Definitional unfolding of `baJointExponent`. -/
theorem baJointExponent_def {N : ℕ} (p_cond : (Fin N → ℂ) → (Fin N → ℂ) → ℝ)
    (q : (Fin N → ℂ) → (Fin N → ℂ) → ℝ) (lam : Fin N → ℝ) (mu : ℝ) (x : Fin N → ℂ) :
    baJointExponent p_cond q lam mu x =
      (∫ y, p_cond x y * Real.log (q x y)) -
        (∑ i : Fin N, lam i * ‖x i‖ ^ 2) - mu * (∑ i : Fin N, ‖x i‖ ^ 4) := by rfl

/-- Direct sum decomposition of the factorized Blahut–Arimoto exponent
(eq. (19) ):
$$\sum_{i=1}^N \int p_i(y_i|x_i) \ln q_i(x_i|y_i)\,\mathrm{d}y_i -
  \sum_{i=1}^N \lambda_i \|x_i\|^2 - \mu \sum_{i=1}^N \|x_i\|^4 = \sum_{i=1}^N g_i(x_i).$$ -/
theorem sum_baSubcarrierExponent_eq {N : ℕ} (p_i q_i : Fin N → ℂ → ℂ → ℝ)
    (lam : Fin N → ℝ) (mu : ℝ) (x : Fin N → ℂ) :
    (∑ i : Fin N, ∫ y_i : ℂ, p_i i (x i) y_i * Real.log (q_i i (x i) y_i)) -
      (∑ i : Fin N, lam i * ‖x i‖ ^ 2) - mu * (∑ i : Fin N, ‖x i‖ ^ 4) =
    ∑ i : Fin N, baSubcarrierExponent (p_i i) (q_i i) (lam i) mu (x i) := by
  simp only [baSubcarrierExponent_def, Finset.sum_sub_distrib, Finset.mul_sum]

/-- **Blahut–Arimoto Exponent Additivity Theorem (eqs. (12) & (19), lines 173 & 212–215)**:
when $p_{\RV{y}|\RV{x}}(\V{y}|\V{x}) = \prod_{j=1}^N p_j(y_j|x_j)$ with
$\int p_j(y_j|x_j)\,\mathrm{d}y_j = 1$ and $q(\V{x}|\V{y}) = \prod_{i=1}^N q_i(x_i|y_i)$ with
$q_i(x_i|y_i) > 0$, the joint BA exponent $G(\V{x})$ decomposes as $\sum_{i=1}^N g_i(x_i)$. -/
theorem baJointExponent_prod_eq_sum {N : ℕ} (p_i q_i : Fin N → ℂ → ℂ → ℝ)
    (lam : Fin N → ℝ) (mu : ℝ) (x : Fin N → ℂ)
    (hq_pos : ∀ i y_i, 0 < q_i i (x i) y_i)
    (hp_int : ∀ j, Integrable (fun y_j : ℂ ↦ p_i j (x j) y_j) volume)
    (hp_mass : ∀ j, ∫ y_j : ℂ, p_i j (x j) y_j = 1)
    (hlog_int : ∀ i,
      Integrable (fun y_i : ℂ ↦ p_i i (x i) y_i * Real.log (q_i i (x i) y_i)) volume) :
    baJointExponent (fun x' y ↦ ∏ j : Fin N, p_i j (x' j) (y j))
      (fun x' y ↦ ∏ i : Fin N, q_i i (x' i) (y i)) lam mu x =
    ∑ i : Fin N, baSubcarrierExponent (p_i i) (q_i i) (lam i) mu (x i) := by
  rw [baJointExponent_def, ← sum_baSubcarrierExponent_eq]; congr 2
  have hpt : (fun y : Fin N → ℂ ↦ (∏ j : Fin N, p_i j (x j) (y j)) *
      Real.log (∏ i : Fin N, q_i i (x i) (y i))) =
      fun y : Fin N → ℂ ↦
        ∑ i : Fin N, (∏ j : Fin N, p_i j (x j) (y j)) * Real.log (q_i i (x i) (y i)) := by
    ext y; rw [Real.log_prod fun i _ ↦ (hq_pos i (y i)).ne', Finset.mul_sum]
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
    integrable_prod_mul_single_coord (fun j y_j ↦ p_i j (x j) y_j) i
      (fun y_i ↦ Real.log (q_i i (x i) y_i)) (fun j _ ↦ hp_int j) (hlog_int i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_prod_mul_single_coord (fun j y_j ↦ p_i j (x j) y_j) i
    (fun y_i ↦ Real.log (q_i i (x i) y_i)) (fun j _ ↦ hp_mass j)

/-- Single-subcarrier Blahut–Arimoto trial input distribution update (eq. (18) and Algorithm 1
line 227):
$$r_i^+(x_i) = \frac{e^{g_i(x_i)}}{\int e^{g_i(x_i')}\,\mathrm{d}x_i'}.$$ -/
noncomputable def baSubcarrierInputUpdate (g : ℂ → ℝ) (x : ℂ) : ℝ :=
  Real.exp (g x) / ∫ x', Real.exp (g x')
/-- Definitional unfolding of `baSubcarrierInputUpdate`. -/
theorem baSubcarrierInputUpdate_def (g : ℂ → ℝ) (x : ℂ) :
    baSubcarrierInputUpdate g x = Real.exp (g x) / ∫ x', Real.exp (g x') := by rfl

/-- Joint multi-subcarrier Blahut–Arimoto trial input distribution update (eq. (12)
, line 173):
$$r^+(\V{x}) = \frac{e^{G(\V{x})}}{\int e^{G(\V{x}')}\,\mathrm{d}\V{x}'}.$$ -/
noncomputable def baJointInputUpdate {N : ℕ} (G : (Fin N → ℂ) → ℝ) (x : Fin N → ℂ) : ℝ :=
  Real.exp (G x) / ∫ x', Real.exp (G x')
/-- Definitional unfolding of `baJointInputUpdate`. -/
theorem baJointInputUpdate_def {N : ℕ} (G : (Fin N → ℂ) → ℝ) (x : Fin N → ℂ) :
    baJointInputUpdate G x = Real.exp (G x) / ∫ x', Real.exp (G x') := by rfl

/-- **Blahut–Arimoto Trial Input Update Factorization Theorem (eqs. (12) & (18), lines 208–210)**:
when the joint exponent decomposes additively as $G(\V{x}) = \sum_{i=1}^N g_i(x_i)$, the updated
joint trial input density factorizes as $\prod_{i=1}^N r_i^+(x_i)$. -/
theorem baJointInputUpdate_sum_eq_prod {N : ℕ} (g : Fin N → ℂ → ℝ) (x : Fin N → ℂ) :
    baJointInputUpdate (fun x' ↦ ∑ i : Fin N, g i (x' i)) x =
      ∏ i : Fin N, baSubcarrierInputUpdate (g i) (x i) := by
  simp only [baJointInputUpdate_def, baSubcarrierInputUpdate_def, Real.exp_sum]
  rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod (fun i x_i ↦ Real.exp (g i x_i)),
    Finset.prod_div_distrib]

end ChannelAndBlahutArimoto

/-! ### 3. Gradient projection QCQP and Karush–Kuhn–Tucker conditions -/

section GradientProjectionKKT

/-- Euclidean projection objective $\frac{1}{2}(\|\V{p} - \V{p}^{(0)}\|_2^2 +
\|\V{d} - \V{d}^{(0)}\|_2^2)$ in Problem (34) (, line 385). -/
noncomputable def projectionObjective {N : ℕ} (p0 d0 p d : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((∑ i : Fin N, (p i - p0 i) ^ 2) + (∑ i : Fin N, (d i - d0 i) ^ 2))
/-- Definitional unfolding of `projectionObjective`. -/
theorem projectionObjective_def {N : ℕ} (p0 d0 p d : Fin N → ℝ) :
    projectionObjective p0 d0 p d =
      (1 / 2 : ℝ) * ((∑ i : Fin N, (p i - p0 i) ^ 2) + (∑ i : Fin N, (d i - d0 i) ^ 2)) := by rfl
/-- The projection objective vanishes at $(p, d) = (p_0, d_0)$. -/
@[simp, grind =] theorem projectionObjective_self {N : ℕ} (p0 d0 : Fin N → ℝ) :
    projectionObjective p0 d0 p0 d0 = 0 := by simp [projectionObjective_def]
/-- The projection objective is always nonnegative. -/
theorem projectionObjective_nonneg {N : ℕ} (p0 d0 p d : Fin N → ℝ) :
    0 ≤ projectionObjective p0 d0 p d := by
  rw [projectionObjective_def]
  exact mul_nonneg (by norm_num)
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for the gradient projection QCQP (eqs.
(35a)–(35g), –, lines 393–402). -/
def IsProjectionKKT {N : ℕ} (P D : ℝ) (p0 d0 p d : Fin N → ℝ) (lam mu : ℝ)
    (zp zd : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, (p i - p0 i) + lam + (2 * (N : ℝ) * mu / ((N : ℝ) - 1)) * p i - zp i = 0) ∧
  (∀ i : Fin N, (d i - d0 i) + mu - zd i = 0) ∧
  ((∀ i : Fin N, 0 ≤ zp i) ∧ (∀ i : Fin N, 0 ≤ zd i) ∧ 0 ≤ mu) ∧
  (mu * ((∑ i : Fin N, d i) + (N : ℝ) * (∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1) -
    ((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1)) = 0) ∧
  (∀ i : Fin N, zp i * p i = 0) ∧ (∀ i : Fin N, zd i * d i = 0) ∧
  IsFeasiblePowerDistortion P D p d
/-- Definitional unfolding of `IsProjectionKKT`. -/
theorem isProjectionKKT_def {N : ℕ} (P D : ℝ) (p0 d0 p d : Fin N → ℝ) (lam mu : ℝ)
    (zp zd : Fin N → ℝ) :
    IsProjectionKKT P D p0 d0 p d lam mu zp zd ↔
      (∀ i : Fin N, (p i - p0 i) + lam + (2 * (N : ℝ) * mu / ((N : ℝ) - 1)) * p i - zp i = 0) ∧
      (∀ i : Fin N, (d i - d0 i) + mu - zd i = 0) ∧
      ((∀ i : Fin N, 0 ≤ zp i) ∧ (∀ i : Fin N, 0 ≤ zd i) ∧ 0 ≤ mu) ∧
      (mu * ((∑ i : Fin N, d i) + (N : ℝ) * (∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1) -
        ((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1)) = 0) ∧
      (∀ i : Fin N, zp i * p i = 0) ∧ (∀ i : Fin N, zd i * d i = 0) ∧
      IsFeasiblePowerDistortion P D p d := Iff.rfl
theorem isProjectionKKT_iff {N : ℕ} {P D : ℝ} {p0 d0 p d : Fin N → ℝ}
    {lam mu : ℝ} {zp zd : Fin N → ℝ} :
    IsProjectionKKT P D p0 d0 p d lam mu zp zd ↔
      (∀ i : Fin N, (p i - p0 i) + lam + (2 * (N : ℝ) * mu / ((N : ℝ) - 1)) * p i - zp i = 0) ∧
      (∀ i : Fin N, (d i - d0 i) + mu - zd i = 0) ∧
      ((∀ i : Fin N, 0 ≤ zp i) ∧ (∀ i : Fin N, 0 ≤ zd i) ∧ 0 ≤ mu) ∧
      (mu * ((∑ i : Fin N, d i) + (N : ℝ) * (∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1) -
        ((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1)) = 0) ∧
      (∀ i : Fin N, zp i * p i = 0) ∧ (∀ i : Fin N, zd i * d i = 0) ∧
      IsFeasiblePowerDistortion P D p d := Iff.rfl

/-- Scalar KKT complementary-slackness resolution: if $c x - b - z = 0$ with $c > 0$, $x \ge 0$,
$z \ge 0$, and $z x = 0$, then $x = (b)_+ / c$ and $z = (-b)_+$. -/
private lemma eq_div_posPart_of_kkt_scalar {c x b z : ℝ} (hc : 0 < c)
    (heq : c * x - b - z = 0) (hz : 0 ≤ z) (hx : 0 ≤ x) (hcomp : z * x = 0) :
    x = posPart b / c ∧ z = posPart (-b) := by
  rcases mul_eq_zero.mp hcomp with hz0 | hx0
  · subst hz0
    have hcx : c * x = b := by linarith
    have hb : 0 ≤ b := hcx ▸ mul_nonneg hc.le hx
    exact ⟨by rw [posPart_eq_self hb, ← hcx, mul_div_cancel_left₀ x hc.ne'],
      (posPart_eq_zero (by linarith : -b ≤ 0)).symm⟩
  · subst hx0
    exact ⟨by rw [posPart_eq_zero (by linarith : b ≤ 0), zero_div],
      by rw [posPart_eq_self (by linarith : 0 ≤ -b)]; linarith⟩

/-- **Closed-Form Primal Power Recovery from KKT (eq. (36) , line 405)**:
under `IsProjectionKKT` and $N > 1$,
$$p_i = \frac{N - 1}{N - 1 + 2 N \mu} \left(p_i^{(0)} - \lambda\right)_+.$$ -/
theorem p_eq_of_isProjectionKKT {N : ℕ} (hN : 1 < N) {P D : ℝ} {p0 d0 p d : Fin N → ℝ}
    {lam mu : ℝ} {zp zd : Fin N → ℝ} (hkkt : IsProjectionKKT P D p0 d0 p d lam mu zp zd)
    (i : Fin N) :
    p i = ((N : ℝ) - 1) / ((N : ℝ) - 1 + 2 * (N : ℝ) * mu) * posPart (p0 i - lam) := by
  rcases hkkt with ⟨hstat_p, _, ⟨hzp, _, hmu⟩, _, hcomp_p, _, _, _, hp_nonneg, _⟩
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  have hden : 0 < (N : ℝ) - 1 + 2 * (N : ℝ) * mu :=
    add_pos_of_pos_of_nonneg hN1 (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg N)) hmu)
  let c : ℝ := ((N : ℝ) - 1 + 2 * (N : ℝ) * mu) / ((N : ℝ) - 1)
  have hlin : c * p i - (p0 i - lam) - zp i = 0 := by
    have hrew : c * p i - (p0 i - lam) - zp i =
        (p i - p0 i) + lam + (2 * (N : ℝ) * mu / ((N : ℝ) - 1)) * p i - zp i := by
      dsimp only [c]; field_simp [hN1.ne']; ring
    rw [hrew, hstat_p i]
  rw [(eq_div_posPart_of_kkt_scalar (div_pos hden hN1) hlin (hzp i) (hp_nonneg i) (hcomp_p i)).1]
  change posPart (p0 i - lam) / (((N : ℝ) - 1 + 2 * (N : ℝ) * mu) / ((N : ℝ) - 1)) = _
  field_simp [hN1.ne', hden.ne']

/-- Dual multiplier recovery $z_{p,i} = (\lambda - p_i^{(0)})_+$ under `IsProjectionKKT` and
$N > 1$. -/
theorem zp_eq_of_isProjectionKKT {N : ℕ} (hN : 1 < N) {P D : ℝ} {p0 d0 p d : Fin N → ℝ}
    {lam mu : ℝ} {zp zd : Fin N → ℝ} (hkkt : IsProjectionKKT P D p0 d0 p d lam mu zp zd)
    (i : Fin N) :
    zp i = posPart (lam - p0 i) := by
  rcases hkkt with ⟨hstat_p, _, ⟨hzp, _, hmu⟩, _, hcomp_p, _, _, _, hp_nonneg, _⟩
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  have hden : 0 < (N : ℝ) - 1 + 2 * (N : ℝ) * mu :=
    add_pos_of_pos_of_nonneg hN1 (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg N)) hmu)
  let c : ℝ := ((N : ℝ) - 1 + 2 * (N : ℝ) * mu) / ((N : ℝ) - 1)
  have hlin : c * p i - (p0 i - lam) - zp i = 0 := by
    have hrew : c * p i - (p0 i - lam) - zp i =
        (p i - p0 i) + lam + (2 * (N : ℝ) * mu / ((N : ℝ) - 1)) * p i - zp i := by
      dsimp only [c]; field_simp [hN1.ne']; ring
    rw [hrew, hstat_p i]
  simpa [neg_sub] using
    (eq_div_posPart_of_kkt_scalar (div_pos hden hN1) hlin (hzp i) (hp_nonneg i) (hcomp_p i)).2

/-- **Closed-Form Primal Distortion Recovery from KKT (eq. (37) , line 409)**:
under `IsProjectionKKT`, $d_i = \left(d_i^{(0)} - \mu\right)_+$. -/
theorem d_eq_of_isProjectionKKT {N : ℕ} {P D : ℝ} {p0 d0 p d : Fin N → ℝ}
    {lam mu : ℝ} {zp zd : Fin N → ℝ} (hkkt : IsProjectionKKT P D p0 d0 p d lam mu zp zd)
    (i : Fin N) :
    d i = posPart (d0 i - mu) := by
  rcases hkkt with ⟨_, hstat_d, ⟨_, hzd, _⟩, _, _, hcomp_d, _, _, _, hd_nonneg⟩
  have hlin : (1 : ℝ) * d i - (d0 i - mu) - zd i = 0 := by linarith [hstat_d i]
  simpa using (eq_div_posPart_of_kkt_scalar zero_lt_one hlin (hzd i) (hd_nonneg i) (hcomp_d i)).1

/-- Dual multiplier recovery $z_{d,i} = (\mu - d_i^{(0)})_+$ under `IsProjectionKKT`. -/
theorem zd_eq_of_isProjectionKKT {N : ℕ} {P D : ℝ} {p0 d0 p d : Fin N → ℝ}
    {lam mu : ℝ} {zp zd : Fin N → ℝ} (hkkt : IsProjectionKKT P D p0 d0 p d lam mu zp zd)
    (i : Fin N) :
    zd i = posPart (mu - d0 i) := by
  rcases hkkt with ⟨_, hstat_d, ⟨_, hzd, _⟩, _, _, hcomp_d, _, _, _, hd_nonneg⟩
  have hlin : (1 : ℝ) * d i - (d0 i - mu) - zd i = 0 := by linarith [hstat_d i]
  simpa [neg_sub] using
    (eq_div_posPart_of_kkt_scalar zero_lt_one hlin (hzd i) (hd_nonneg i) (hcomp_d i)).2

/-- **Inactive Distortion Constraint Specialization ($\mu = 0$, lines 411–414)**:
when $\mu = 0$, $d_i = (d_i^{(0)})_+$. -/
theorem d_eq_posPart_of_isProjectionKKT_mu_zero {N : ℕ} {P D : ℝ} {p0 d0 p d : Fin N → ℝ}
    {lam : ℝ} {zp zd : Fin N → ℝ} (hkkt : IsProjectionKKT P D p0 d0 p d lam 0 zp zd)
    (i : Fin N) :
    d i = posPart (d0 i) := by
  simpa using d_eq_of_isProjectionKKT hkkt i

/-- When $\mu = 0$ and $d^{(0)} \succeq 0$ (as produced by the raw update in Algorithm 2 line 374),
the projection leaves $d^{(0)}$ unchanged: $d = d^{(0)}$ (Section 4.2, lines 411–412). -/
theorem d_eq_d0_of_isProjectionKKT_mu_zero {N : ℕ} {P D : ℝ} {p0 d0 p d : Fin N → ℝ}
    {lam : ℝ} {zp zd : Fin N → ℝ} (hkkt : IsProjectionKKT P D p0 d0 p d lam 0 zp zd)
    (hd0 : ∀ i : Fin N, 0 ≤ d0 i) :
    d = d0 :=
  funext fun i ↦ (d_eq_posPart_of_isProjectionKKT_mu_zero hkkt i).trans (posPart_eq_self (hd0 i))

/-- When $\mu = 0$ and $N > 1$, the power update reduces to standard water-filling
$p_i = (p_i^{(0)} - \lambda)_+$ with $\sum_{i=1}^N (p_i^{(0)} - \lambda)_+ = P$ (Section 4.2,
lines 413–414). -/
theorem p_eq_posPart_of_isProjectionKKT_mu_zero {N : ℕ} (hN : 1 < N) {P D : ℝ}
    {p0 d0 p d : Fin N → ℝ} {lam : ℝ} {zp zd : Fin N → ℝ}
    (hkkt : IsProjectionKKT P D p0 d0 p d lam 0 zp zd) :
    (∀ i : Fin N, p i = posPart (p0 i - lam)) ∧
      (∑ i : Fin N, posPart (p0 i - lam) = P) := by
  have hN1 : ((N : ℝ) - 1) ≠ 0 := (sub_pos.mpr (by exact_mod_cast hN)).ne'
  have hp : ∀ i : Fin N, p i = posPart (p0 i - lam) := fun i ↦ by
    have h := p_eq_of_isProjectionKKT hN hkkt i
    simpa [div_self hN1] using h
  refine ⟨hp, ?_⟩
  have hsum : ∑ i : Fin N, posPart (p0 i - lam) = ∑ i : Fin N, p i :=
    Finset.sum_congr rfl fun i _ ↦ (hp i).symm
  rw [hsum]
  exact hkkt.2.2.2.2.2.2.1

/-- **Converse KKT Construction Theorem (eqs. (35)–(37))**:
given dual multipliers $\lambda \in \mathbb{R}$ and $\mu \ge 0$ (for $N > 1$) such that
$p_i = \frac{N-1}{N-1+2N\mu}(p_i^{(0)} - \lambda)_+$ and $d_i = (d_i^{(0)} - \mu)_+$ are primal
feasible and satisfy complementary slackness (35d), setting $z_{p,i} = (\lambda - p_i^{(0)})_+$ and
$z_{d,i} = (\mu - d_i^{(0)})_+$ satisfies all KKT conditions `IsProjectionKKT`. -/
theorem isProjectionKKT_of_primal_dual {N : ℕ} (hN : 1 < N) {P D : ℝ} (p0 d0 p d : Fin N → ℝ)
    (lam mu : ℝ) (hmu : 0 ≤ mu)
    (hp_def : ∀ i : Fin N,
      p i = ((N : ℝ) - 1) / ((N : ℝ) - 1 + 2 * (N : ℝ) * mu) * posPart (p0 i - lam))
    (hd_def : ∀ i : Fin N, d i = posPart (d0 i - mu))
    (hfeas : IsFeasiblePowerDistortion P D p d)
    (hslack : mu * ((∑ i : Fin N, d i) + (N : ℝ) * (∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1) -
      ((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1)) = 0) :
    IsProjectionKKT P D p0 d0 p d lam mu
      (fun i ↦ posPart (lam - p0 i)) (fun i ↦ posPart (mu - d0 i)) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  have hden : 0 < (N : ℝ) - 1 + 2 * (N : ℝ) * mu :=
    add_pos_of_pos_of_nonneg hN1 (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg N)) hmu)
  refine ⟨?_, ?_, ⟨fun _ ↦ posPart_nonneg _, fun _ ↦ posPart_nonneg _, hmu⟩, hslack, ?_, ?_, hfeas⟩
  · intro i
    have hcoeff : (p i - p0 i) + lam + (2 * (N : ℝ) * mu / ((N : ℝ) - 1)) * p i -
        posPart (lam - p0 i) =
        (((N : ℝ) - 1 + 2 * (N : ℝ) * mu) / ((N : ℝ) - 1)) * p i - (p0 i - lam) -
          posPart (-(p0 i - lam)) := by
      rw [neg_sub]; field_simp [hN1.ne']; ring
    rw [hcoeff, hp_def i]
    have hmul : (((N : ℝ) - 1 + 2 * (N : ℝ) * mu) / ((N : ℝ) - 1)) *
        (((N : ℝ) - 1) / ((N : ℝ) - 1 + 2 * (N : ℝ) * mu) * posPart (p0 i - lam)) =
        posPart (p0 i - lam) := by field_simp [hN1.ne', hden.ne']
    rw [hmul, sub_right_comm, posPart_sub_posPart_neg, sub_self]
  · intro i
    dsimp only
    rw [hd_def i, show mu - d0 i = -(d0 i - mu) by ring]
    linarith [posPart_sub_posPart_neg (d0 i - mu)]
  · intro i
    dsimp only
    rw [hp_def i, show lam - p0 i = -(p0 i - lam) by ring, ← mul_assoc,
      mul_comm (posPart (-(p0 i - lam))), mul_assoc,
      mul_comm (posPart (-(p0 i - lam))) (posPart (p0 i - lam))]
    have hperp : posPart (p0 i - lam) * posPart (-(p0 i - lam)) = 0 :=
      posPart_mul_posPart_neg (p0 i - lam)
    rw [hperp, mul_zero]
  · intro i
    dsimp only
    rw [hd_def i, show mu - d0 i = -(d0 i - mu) by ring, mul_comm]
    exact posPart_mul_posPart_neg (d0 i - mu)

/-- **Strong Convexity Quadratic Lower Bound for the Gradient Projection QCQP (Problem (34))**:
if `IsProjectionKKT P D p0 d0 p d lam mu zp zd` holds, then for every feasible pair $(p', d')$
satisfying `IsFeasiblePowerDistortion P D p' d'`:
$$\mathrm{projectionObjective}\,p_0\,d_0\,p\,d +
  \frac{1}{2}\left(1 + \frac{2N\mu}{N-1}\right)\sum_{i=1}^N (p_i' - p_i)^2 +
  \frac{1}{2}\sum_{i=1}^N (d_i' - d_i)^2 \le
  \mathrm{projectionObjective}\,p_0\,d_0\,p'\,d'.$$ -/
theorem projectionObjective_quadratic_lower_bound_of_kkt {N : ℕ} (hN : 1 < N) {P D : ℝ}
    {p0 d0 p d p' d' : Fin N → ℝ} {lam mu : ℝ} {zp zd : Fin N → ℝ}
    (hkkt : IsProjectionKKT P D p0 d0 p d lam mu zp zd)
    (hfeas' : IsFeasiblePowerDistortion P D p' d') :
    projectionObjective p0 d0 p d +
      (1 / 2 : ℝ) * (1 + 2 * (N : ℝ) * mu / ((N : ℝ) - 1)) * (∑ i : Fin N, (p' i - p i) ^ 2) +
      (1 / 2 : ℝ) * (∑ i : Fin N, (d' i - d i) ^ 2) ≤
      projectionObjective p0 d0 p' d' := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  rcases hkkt with ⟨hstat_p, hstat_d, ⟨hzp, hzd, hmu⟩, hslack, hcomp_p, hcomp_d,
    hp_sum, _, _, _⟩
  rcases hfeas' with ⟨hp'_sum, hd'_ineq, hp'_nonneg, hd'_nonneg⟩
  let c : ℝ := 2 * (N : ℝ) * mu / ((N : ℝ) - 1)
  have hpt_p : ∀ i : Fin N,
      (1 / 2 : ℝ) * (p' i - p0 i) ^ 2 - (1 / 2 : ℝ) * (p i - p0 i) ^ 2 -
        (1 / 2 : ℝ) * (1 + c) * (p' i - p i) ^ 2 =
      zp i * p' i - lam * (p' i - p i) - (1 / 2 : ℝ) * c * (p' i ^ 2 - p i ^ 2) := fun i ↦ by
    have hsi : (p i - p0 i) + lam + c * p i - zp i = 0 := hstat_p i
    calc (1 / 2 : ℝ) * (p' i - p0 i) ^ 2 - (1 / 2 : ℝ) * (p i - p0 i) ^ 2 -
          (1 / 2 : ℝ) * (1 + c) * (p' i - p i) ^ 2
        = ((p i - p0 i) + lam + c * p i - zp i) * (p' i - p i) +
            zp i * p' i - zp i * p i - lam * (p' i - p i) -
            (1 / 2 : ℝ) * c * (p' i ^ 2 - p i ^ 2) := by ring
      _ = zp i * p' i - lam * (p' i - p i) - (1 / 2 : ℝ) * c * (p' i ^ 2 - p i ^ 2) := by
          rw [hsi, hcomp_p i, zero_mul, zero_add, sub_zero]
  have hpt_d : ∀ i : Fin N,
      (1 / 2 : ℝ) * (d' i - d0 i) ^ 2 - (1 / 2 : ℝ) * (d i - d0 i) ^ 2 -
        (1 / 2 : ℝ) * (d' i - d i) ^ 2 =
      zd i * d' i - mu * (d' i - d i) := fun i ↦ by
    have hsi : (d i - d0 i) + mu - zd i = 0 := hstat_d i
    calc (1 / 2 : ℝ) * (d' i - d0 i) ^ 2 - (1 / 2 : ℝ) * (d i - d0 i) ^ 2 -
          (1 / 2 : ℝ) * (d' i - d i) ^ 2
        = ((d i - d0 i) + mu - zd i) * (d' i - d i) +
            zd i * d' i - zd i * d i - mu * (d' i - d i) := by ring
      _ = zd i * d' i - mu * (d' i - d i) := by
          rw [hsi, hcomp_d i, zero_mul, zero_add, sub_zero]
  have hsum_p : (1 / 2 : ℝ) * (∑ i : Fin N, (p' i - p0 i) ^ 2) -
      (1 / 2 : ℝ) * (∑ i : Fin N, (p i - p0 i) ^ 2) -
      (1 / 2 : ℝ) * (1 + c) * (∑ i : Fin N, (p' i - p i) ^ 2) =
      (∑ i : Fin N, zp i * p' i) -
        (1 / 2 : ℝ) * c * ((∑ i : Fin N, p' i ^ 2) - (∑ i : Fin N, p i ^ 2)) := by
    have h1 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = Finset.univ)
      fun i _ ↦ hpt_p i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    rw [hp'_sum, hp_sum, sub_self, mul_zero, sub_zero] at h1; linarith
  have hsum_d : (1 / 2 : ℝ) * (∑ i : Fin N, (d' i - d0 i) ^ 2) -
      (1 / 2 : ℝ) * (∑ i : Fin N, (d i - d0 i) ^ 2) -
      (1 / 2 : ℝ) * (∑ i : Fin N, (d' i - d i) ^ 2) =
      (∑ i : Fin N, zd i * d' i) - mu * ((∑ i : Fin N, d' i) - (∑ i : Fin N, d i)) := by
    have h1 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = Finset.univ)
      fun i _ ↦ hpt_d i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1; linarith
  have hzp_nonneg : 0 ≤ ∑ i : Fin N, zp i * p' i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hzp i) (hp'_nonneg i)
  have hzd_nonneg : 0 ≤ ∑ i : Fin N, zd i * d' i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hzd i) (hd'_nonneg i)
  have hmu_gap : 0 ≤ -((1 / 2 : ℝ) * c * ((∑ i : Fin N, p' i ^ 2) - (∑ i : Fin N, p i ^ 2))) -
      mu * ((∑ i : Fin N, d' i) - (∑ i : Fin N, d i)) := by
    have hrew : -((1 / 2 : ℝ) * c * ((∑ i : Fin N, p' i ^ 2) - (∑ i : Fin N, p i ^ 2))) -
        mu * ((∑ i : Fin N, d' i) - (∑ i : Fin N, d i)) =
        mu * (((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1) -
          ((∑ i : Fin N, d' i) + (N : ℝ) * (∑ i : Fin N, p' i ^ 2) / ((N : ℝ) - 1))) +
        mu * ((∑ i : Fin N, d i) + (N : ℝ) * (∑ i : Fin N, p i ^ 2) / ((N : ℝ) - 1) -
          ((N : ℝ) * D + P ^ 2) / ((N : ℝ) - 1)) := by
      dsimp only [c]; field_simp [hN1.ne']; ring
    rw [hrew, hslack, add_zero]
    exact mul_nonneg hmu (sub_nonneg.mpr hd'_ineq)
  rw [projectionObjective_def, projectionObjective_def]
  dsimp only [c] at hsum_p hmu_gap; linarith

/-- **Global Optimality Theorem for Problem (34) (, lines 383–402)**:
any solution $(p, d)$ to the KKT system `IsProjectionKKT` (for $N > 1$) globally minimizes
`projectionObjective p0 d0` over the entire feasible region `IsFeasiblePowerDistortion P D`. -/
theorem projectionObjective_le_of_kkt {N : ℕ} (hN : 1 < N) {P D : ℝ}
    {p0 d0 p d p' d' : Fin N → ℝ} {lam mu : ℝ} {zp zd : Fin N → ℝ}
    (hkkt : IsProjectionKKT P D p0 d0 p d lam mu zp zd)
    (hfeas' : IsFeasiblePowerDistortion P D p' d') :
    projectionObjective p0 d0 p d ≤ projectionObjective p0 d0 p' d' := by
  have hlow := projectionObjective_quadratic_lower_bound_of_kkt hN hkkt hfeas'
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  have hdiv_nonneg : 0 ≤ 2 * (N : ℝ) * mu / ((N : ℝ) - 1) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg N)) hkkt.2.2.1.2.2) hN1.le
  have hcoeff : 0 ≤ (1 / 2 : ℝ) * (1 + 2 * (N : ℝ) * mu / ((N : ℝ) - 1)) :=
    mul_nonneg (by norm_num) (by linarith)
  have hterm_p : 0 ≤ (1 / 2 : ℝ) * (1 + 2 * (N : ℝ) * mu / ((N : ℝ) - 1)) *
      (∑ i : Fin N, (p' i - p i) ^ 2) :=
    mul_nonneg hcoeff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hterm_d : 0 ≤ (1 / 2 : ℝ) * (∑ i : Fin N, (d' i - d i) ^ 2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- **Unique Global Minimizer Theorem for Problem (34)**:
under `IsProjectionKKT` (for $N > 1$), a feasible pair $(p', d')$ attains the optimal projection
objective value if and only if $p' = p$ and $d' = d$. -/
theorem projectionObjective_eq_iff_of_kkt {N : ℕ} (hN : 1 < N) {P D : ℝ}
    {p0 d0 p d p' d' : Fin N → ℝ} {lam mu : ℝ} {zp zd : Fin N → ℝ}
    (hkkt : IsProjectionKKT P D p0 d0 p d lam mu zp zd)
    (hfeas' : IsFeasiblePowerDistortion P D p' d') :
    projectionObjective p0 d0 p' d' = projectionObjective p0 d0 p d ↔ p' = p ∧ d' = d := by
  refine ⟨fun heq ↦ ?_, fun ⟨hp, hd⟩ ↦ by rw [hp, hd]⟩
  have hlow := projectionObjective_quadratic_lower_bound_of_kkt hN hkkt hfeas'
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  have hdiv_nonneg : 0 ≤ 2 * (N : ℝ) * mu / ((N : ℝ) - 1) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg N)) hkkt.2.2.1.2.2) hN1.le
  have hcoeff : 0 < (1 / 2 : ℝ) * (1 + 2 * (N : ℝ) * mu / ((N : ℝ) - 1)) :=
    mul_pos (by norm_num) (by linarith)
  have hsq_p : 0 ≤ ∑ i : Fin N, (p' i - p i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_d : 0 ≤ ∑ i : Fin N, (d' i - d i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hterm_p : 0 ≤ (1 / 2 : ℝ) * (1 + 2 * (N : ℝ) * mu / ((N : ℝ) - 1)) *
      (∑ i : Fin N, (p' i - p i) ^ 2) := mul_nonneg hcoeff.le hsq_p
  have hterm_d : 0 ≤ (1 / 2 : ℝ) * (∑ i : Fin N, (d' i - d i) ^ 2) :=
    mul_nonneg (by norm_num) hsq_d
  have hp_sum_zero : ∑ i : Fin N, (p' i - p i) ^ 2 = 0 := by
    have h0 : (1 / 2 : ℝ) * (1 + 2 * (N : ℝ) * mu / ((N : ℝ) - 1)) *
        (∑ i : Fin N, (p' i - p i) ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hcoeff.ne'
  have hd_sum_zero : ∑ i : Fin N, (d' i - d i) ^ 2 = 0 := by linarith
  have hp_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (p' i - p i)).mp hp_sum_zero
  have hd_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (d' i - d i)).mp hd_sum_zero
  refine ⟨funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hp_zero i (Finset.mem_univ i))),
    funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hd_zero i (Finset.mem_univ i)))⟩

/-- Concrete non-degenerate 2-subcarrier KKT projection witness with active distortion constraint
($\mu = 1/2 > 0$), active nonnegativity boundary ($d_1 = 0, z_{d,1} = 1/2 > 0$), and interior
coordinate ($d_0 = 2 > 0, z_{d,0} = 0$), verifying `IsProjectionKKT` and strict global optimality
movement $(p, d) \ne (p_0, d_0)$. -/
theorem exists_nontrivial_projection_kkt_witness :
    ∃ (p0 d0 p d zp zd : Fin 2 → ℝ) (lam mu : ℝ),
      0 < mu ∧
      IsProjectionKKT 2 1 p0 d0 p d lam mu zp zd ∧
      p ≠ p0 ∧ d ≠ d0 ∧
      ∀ p' d' : Fin 2 → ℝ, IsFeasiblePowerDistortion 2 1 p' d' →
        projectionObjective p0 d0 p d ≤ projectionObjective p0 d0 p' d' := by
  let p0 : Fin 2 → ℝ := ![4, 4]
  let d0 : Fin 2 → ℝ := ![5 / 2, 0]
  let p : Fin 2 → ℝ := ![1, 1]
  let d : Fin 2 → ℝ := ![2, 0]
  let zp : Fin 2 → ℝ := ![0, 0]
  let zd : Fin 2 → ℝ := ![0, 1 / 2]
  have hkkt : IsProjectionKKT 2 1 p0 d0 p d 1 (1 / 2) zp zd := by
    refine ⟨?_, ?_, ⟨?_, ?_, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [p0, p, zp]
    · intro i; fin_cases i <;> norm_num [d0, d, zd]
    · intro i; fin_cases i <;> norm_num [zp]
    · intro i; fin_cases i <;> norm_num [zd]
    · norm_num [Fin.sum_univ_two, p, d]
    · intro i; fin_cases i <;> norm_num [zp, p]
    · intro i; fin_cases i <;> norm_num [zd, d]
    · norm_num [Fin.sum_univ_two, p]
    · norm_num [Fin.sum_univ_two, p, d]
    · intro i; fin_cases i <;> norm_num [p]
    · intro i; fin_cases i <;> norm_num [d]
  refine ⟨p0, d0, p, d, zp, zd, 1, 1 / 2, by norm_num, hkkt, ?_, ?_,
    fun p' d' hfeas' ↦ projectionObjective_le_of_kkt (by decide) hkkt hfeas'⟩
  · intro h; have h0 : p 0 = p0 0 := congrFun h 0; norm_num [p, p0] at h0
  · intro h; have h0 : d 0 = d0 0 := congrFun h 0; norm_num [d, d0] at h0

end GradientProjectionKKT

end Papers.arxiv_2604_26778
