module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Li, Raviraj Adve, Israfil Bahceci,
   Yahia Ahmed, "Scalable Distortion-Aware Clustering for Fronthaul-Limited Cell-Free MIMO
   Networks", arXiv:2610.04776 (v1), https://arxiv.org/abs/2610.04776. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.QuadraticFormTrace
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2610_04776.SystemModel

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Errata Counterexamples for Source Discrepancies in `arXiv:2610.04776v1`

This module formalizes four Case-1 errata counterexamples for `GC2026_FINAL_Oct2.tex`, showing
why each literal un-repaired source claim fails and confirming the corresponding repairs:

1. **Eq. (457) (`eq457_unrepaired_neq_sgnlDE`, `eq457_asymptotic_sgnl_witness`)**: literal
   Eq. (457) omits the transmit power factor `p_u` in `sgnlDE`, yielding `1` instead of `4` when
   `p u = 4`, whereas `p u * ‖b^H b‖^2 → 4 = sgnlDE` almost surely.
2. **Eq. (503) (`eq503_unrepaired_neq_qn4DE`, `qn4DE_eq_card_mul_singleApTerm_of_const`)**:
   literal Eq. (503) omits the cluster summation `∑ r ∈ C` in `qn4DE`, yielding `1 / 4` per AP
   instead of `1 / 2` on a two-AP cluster (a discrepancy of factor `C.card` in general).
3. **Lemma 1 (`lemma1_fails_without_higher_moments`)**: literal Lemma 1 (L426–432) omits
   higher-moment (`L⁴`/`L⁸`) hypotheses and fails almost surely even for row-wise i.i.d.
   centered entries of variance `(n + 1)⁻¹` and `A_n = 1`.
4. **Lemma 2 (`lemma2_fails_without_higher_moments`, `lemma2_rademacher_scaled_gap`)**: literal
   Lemma 2 (L436–444) inherits only the second-moment hypotheses of Lemma 1, under which the
   quartic form diverges almost surely on a sparse `±√(n + 1)` array; furthermore, bounded
   Rademacher `±(n + 1)^(-1/2)` entries exhibit a persistent scaled gap `((n + 1) : ℂ) * Δ_n = -1`
   reflecting the circular complex-Gaussian fourth moment `E[|b_i|^4] = 2 d_i^2` used in
   Appendix A.

## Main declarations

* `Papers.arxiv_2610_04776.eq457_unrepaired_neq_sgnlDE`
* `Papers.arxiv_2610_04776.eq457_asymptotic_sgnl_witness`
* `Papers.arxiv_2610_04776.eq503_unrepaired_neq_qn4DE`
* `Papers.arxiv_2610_04776.qn4DE_eq_card_mul_singleApTerm_of_const`
* `Papers.arxiv_2610_04776.lemma1_fails_without_higher_moments`
* `Papers.arxiv_2610_04776.lemma2_fails_without_higher_moments`
* `Papers.arxiv_2610_04776.lemma2_rademacher_scaled_gap`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder ComplexConjugate ENNReal MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2610_04776

section DeterministicEquivalentErrata

/-- Counterexample refuting literal Eq. (457): on a non-degenerate single-AP two-antenna cluster
(`M = 2`, `Ψ = 1`, `p u = 4`), the repaired deterministic equivalent `sgnlDE 2 C Ψ p u` equals
`4`, whereas the literal Eq. (457) expression without `p u` equals `1`. -/
theorem eq457_unrepaired_neq_sgnlDE :
    let C : Finset (Fin 1) := Finset.univ
    let Ψ : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ 1
    let p : Fin 1 → ℝ := fun _ ↦ 4
    let u : Fin 1 := 0
    let unrepaired : ℝ :=
      (1 / ((2 * C.card : ℕ) : ℝ) ^ 2) * (∑ r ∈ C, ((Ψ r u).trace).re) ^ 2
    C.Nonempty ∧
    (∀ r u', (Ψ r u').PosSemidef) ∧
    (∀ u', 0 < p u') ∧
    sgnlDE 2 C Ψ p u = 4 ∧
    unrepaired = 1 ∧
    sgnlDE 2 C Ψ p u ≠ unrepaired := by
  intro C Ψ p u unrepaired
  have hC : C.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hΨ : ∀ r u', (Ψ r u').PosSemidef := fun _ _ ↦ Matrix.PosSemidef.one
  have hp : ∀ u', 0 < p u' := fun _ ↦ by norm_num
  have hsgnl : sgnlDE 2 C Ψ p u = 4 := by
    rw [sgnlDE_def]
    simp [C, Ψ, p]
  have hunrep : unrepaired = 1 := by
    dsimp only [unrepaired]
    simp [C, Ψ]
  refine ⟨hC, hΨ, hp, hsgnl, hunrep, ?_⟩
  rw [hsgnl, hunrep]
  norm_num

/-- Asymptotic stochastic refutation of literal Eq. (457): for a single AP with `M n = n + 1`
antennas, `Ψ_n = 1`, `p u = 4`, and proper complex Gaussian normalized channels
`b n ~ CN(0, (n + 1)⁻¹ I)`, `p u * ‖b_n^H b_n‖^2 → 4 = sgnlDE (n + 1) C Ψ_n p u` almost surely,
whereas the unrepaired Eq. (457) formula equals `1` for every `n`. -/
theorem eq457_asymptotic_sgnl_witness :
    let C : Finset (Fin 1) := Finset.univ
    let Ψ : ∀ n, Fin 1 → Fin 1 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun _ _ _ ↦ 1
    let p : Fin 1 → ℝ := fun _ ↦ 4
    let u : Fin 1 := 0
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (b : ∀ n, Ω → Fin (n + 1) × ↥C → ℂ),
      (∀ n, HasLaw (b n) (TauCeti.Probability.properComplexGaussianMeasure 0
        ((Complex.ofReal (((n + 1) * C.card : ℕ) : ℝ)⁻¹) •
          clusterBlockDiag C (fun r ↦ Ψ n r u))) P) ∧
      (∀ n, sgnlDE (n + 1) C (Ψ n) p u = 4) ∧
      (∀ n, (1 / (((n + 1) * C.card : ℕ) : ℝ) ^ 2) *
        (∑ r ∈ C, ((Ψ n r u).trace).re) ^ 2 = 1) ∧
      (∀ᵐ ω ∂P, Tendsto
        (fun n ↦ p u * ‖star (b n ω) ⬝ᵥ b n ω‖ ^ 2) atTop (𝓝 4)) ∧
      (∀ᵐ ω ∂P, ¬ Tendsto (fun n ↦ p u * ‖star (b n ω) ⬝ᵥ b n ω‖ ^ 2) atTop (𝓝 1)) := by
  intro C Ψ p u
  let ι : ℕ → Type := fun n ↦ Fin (n + 1) × ↥C
  let μ : ∀ n, Measure (ι n → ℂ) := fun n ↦
    TauCeti.Probability.properComplexGaussianMeasure (0 : ι n → ℂ)
      ((Complex.ofReal (Fintype.card (ι n) : ℝ)⁻¹) • (1 : Matrix (ι n) (ι n) ℂ))
  let Ω := ∀ n : ℕ, ι n → ℂ
  let P : Measure Ω := Measure.infinitePi μ
  let z : ∀ n, Ω → ι n → ℂ := fun n ω ↦ ω n
  let b : ∀ n, Ω → ι n → ℂ := fun n ω ↦
    CFC.sqrt (clusterBlockDiag C (fun r ↦ Ψ n r u)) *ᵥ z n ω
  have hΨ_psd : ∀ n, ∀ r ∈ C, (Ψ n r u).PosSemidef := fun _ _ _ ↦ Matrix.PosSemidef.one
  have hbd_one : ∀ n, clusterBlockDiag C (fun r ↦ Ψ n r u) = 1 := fun n ↦ by
    rw [clusterBlockDiag_def]
    ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
    have hr : r₁ = r₂ := Subtype.ext (Subsingleton.elim r₁.1 r₂.1)
    subst hr
    simp [Ψ, Matrix.blockDiagonal_apply, Matrix.one_apply]
  have hz_law : ∀ n, HasLaw (z n) (μ n) P := fun n ↦
    ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval μ n⟩
  have hcard : ∀ n, Fintype.card (ι n) = n + 1 := fun n ↦ by
    simp [ι, C, Fintype.card_prod]
  have hb_law : ∀ n, HasLaw (b n)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((Complex.ofReal (((n + 1) * C.card : ℕ) : ℝ)⁻¹) •
          clusterBlockDiag C (fun r ↦ Ψ n r u))) P := fun n ↦ by
    have hcard' : Fintype.card (ι n) = (n + 1) * C.card := by
      simp [ι, Fintype.card_prod]
    have hz_n : HasLaw (z n) (TauCeti.Probability.properComplexGaussianMeasure (0 : ι n → ℂ)
        ((Complex.ofReal (((n + 1) * C.card : ℕ) : ℝ)⁻¹) • 1)) P := by
      simpa only [μ, hcard'] using hz_law n
    exact (hasLaw_clusterNormalizedAndEstimatedChannel C (hΨ_psd n) hz_n).1
  have hb_eq_z : ∀ n ω, b n ω = z n ω := fun n ω ↦ by
    dsimp only [b]
    rw [hbd_one n, CFC.sqrt_one, Matrix.one_mulVec]
  have hsum : Summable (fun n : ℕ ↦ ((Fintype.card (ι n) : ℝ) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [hcard, one_div, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr h2
  have hind : ∀ n, IndepFun (fun _ : Ω ↦ (1 : Matrix (ι n) (ι n) ℂ)) (z n) P := fun n ↦ by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    by_cases hs : (1 : Matrix (ι n) (ι n) ℂ) ∈ s <;> simp [hs]
  have hae_trace := tendsto_ae_star_dotProduct_mulVec_sub_trace_properComplexGaussian
    (ι := ι) (X := z) (A := fun n _ ↦ (1 : Matrix (ι n) (ι n) ℂ)) (K := 1)
    hsum (fun n ↦ by rw [hcard n]; omega) (fun _ ↦ aemeasurable_const) hind
    (fun _ ↦ .of_forall fun _ ↦ Matrix.l2_opNorm_one_le) hz_law (by norm_num)
  have hae_one : ∀ᵐ ω ∂P, Tendsto (fun n ↦ star (b n ω) ⬝ᵥ b n ω) atTop (𝓝 (1 : ℂ)) := by
    filter_upwards [hae_trace] with ω hω
    have hsub : ∀ n, star (z n ω) ⬝ᵥ ((1 : Matrix (ι n) (ι n) ℂ) *ᵥ z n ω) -
        ((Fintype.card (ι n) : ℝ)⁻¹ : ℂ) * (1 : Matrix (ι n) (ι n) ℂ).trace =
        star (b n ω) ⬝ᵥ b n ω - 1 := fun n ↦ by
      rw [hb_eq_z n ω, Matrix.one_mulVec, Matrix.trace_one, hcard n]
      have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      push_cast
      rw [inv_mul_cancel₀ hne]
    have hω' : Tendsto (fun n ↦ star (b n ω) ⬝ᵥ b n ω - 1) atTop (𝓝 (0 : ℂ)) :=
      hω.congr fun n ↦ hsub n
    simpa using hω'.add_const (1 : ℂ)
  have hae_four : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ p u * ‖star (b n ω) ⬝ᵥ b n ω‖ ^ 2) atTop (𝓝 4) := by
    filter_upwards [hae_one] with ω hω
    have hnorm : Tendsto (fun n ↦ p u * ‖star (b n ω) ⬝ᵥ b n ω‖ ^ 2) atTop
        (𝓝 (p u * ‖(1 : ℂ)‖ ^ 2)) :=
      tendsto_const_nhds.mul ((hω.norm).pow 2)
    simpa [p] using hnorm
  have hae_not_one : ∀ᵐ ω ∂P,
      ¬ Tendsto (fun n ↦ p u * ‖star (b n ω) ⬝ᵥ b n ω‖ ^ 2) atTop (𝓝 1) := by
    filter_upwards [hae_four] with ω hω h1
    have h41 : (4 : ℝ) = 1 := tendsto_nhds_unique hω h1
    norm_num at h41
  have hsgnl : ∀ n, sgnlDE (n + 1) C (Ψ n) p u = 4 := fun n ↦ by
    rw [sgnlDE_def]
    simp only [C, Ψ, p, Finset.card_univ, Fintype.card_fin, mul_one, Matrix.trace_one,
      Finset.sum_const, nsmul_eq_mul, Complex.natCast_re]
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hn]
    norm_num
  have hunrep : ∀ n, (1 / (((n + 1) * C.card : ℕ) : ℝ) ^ 2) *
      (∑ r ∈ C, ((Ψ n r u).trace).re) ^ 2 = 1 := fun n ↦ by
    simp only [C, Ψ, Finset.card_univ, Fintype.card_fin, mul_one, Matrix.trace_one,
      Finset.sum_const, nsmul_eq_mul, Complex.natCast_re]
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hn]
    norm_num
  exact ⟨Ω, inferInstance, P, inferInstance, b, hb_law, hsgnl, hunrep, hae_four, hae_not_one⟩

/-- Counterexample refuting literal Eq. (503): on a two-AP two-antenna cluster
(`R = Fin 2`, `C = Finset.univ`, `M = 2`, `p u = 1`, `κ r = 1`, `Ψ r u = 1`), the repaired
deterministic equivalent `qn4DE 2 C Ψ κ p u` equals `1 / 2`, whereas any single-AP term without
summing over `r ∈ C` equals `1 / 4`. -/
theorem eq503_unrepaired_neq_qn4DE :
    let C : Finset (Fin 2) := Finset.univ
    let Ψ : Fin 2 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ 1
    let κ : Fin 2 → ℝ := fun _ ↦ 1
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let u : Fin 1 := 0
    let singleApTerm : Fin 2 → ℝ := fun r ↦
      (2 * p u / ((2 * C.card : ℕ) : ℝ) ^ 2) *
        ((Ψ r u * (diagonalGainMatrix (κ r) 2 ⊙ Ψ r u)).trace).re
    C.Nonempty ∧
    (∀ r u', (Ψ r u').PosSemidef) ∧
    (∀ r, 0 < κ r) ∧
    (∀ u', 0 < p u') ∧
    qn4DE 2 C Ψ κ p u = 1 / 2 ∧
    (∀ r ∈ C, singleApTerm r = 1 / 4) ∧
    (∀ r ∈ C, qn4DE 2 C Ψ κ p u ≠ singleApTerm r) := by
  intro C Ψ κ p u singleApTerm
  have hsingle : ∀ r ∈ C, singleApTerm r = 1 / 4 := fun r _ ↦ by
    dsimp only [singleApTerm]
    simp [C, Ψ, κ, p, diagonalGainMatrix_def, Matrix.hadamard_one]
    norm_num
  have hqn4 : qn4DE 2 C Ψ κ p u = 1 / 2 := by
    rw [qn4DE_def]
    simp [C, Ψ, κ, p, diagonalGainMatrix_def, Matrix.hadamard_one]
    norm_num
  refine ⟨⟨0, Finset.mem_univ 0⟩, fun _ _ ↦ Matrix.PosSemidef.one, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, hqn4, hsingle, fun r hr ↦ ?_⟩
  rw [hqn4, hsingle r hr]
  norm_num

/-- In general, for spatially uniform per-AP parameters (`Ψ r u = Ψ₀`, `κ r = κ₀`), the repaired
`qn4DE` equals `C.card` times the unrepaired single-AP Eq. (503) term. -/
theorem qn4DE_eq_card_mul_singleApTerm_of_const {R U : Type*} (M : ℕ) (C : Finset R)
    (Ψ₀ : Matrix (Fin M) (Fin M) ℂ) (κ₀ : ℝ) (p : U → ℝ) (u : U) :
    qn4DE M C (fun _ _ ↦ Ψ₀) (fun _ ↦ κ₀) p u =
      (C.card : ℝ) * ((2 * p u / ((M * C.card : ℕ) : ℝ) ^ 2) *
        ((Ψ₀ * (diagonalGainMatrix κ₀ M ⊙ Ψ₀)).trace).re) := by
  rw [qn4DE_def, Finset.sum_const, nsmul_eq_mul]
  ring

end DeterministicEquivalentErrata

section LemmaOneAndTwoErrata

private lemma quarticForm_one_one {n : ℕ} (v : Fin (n + 1) → ℂ) :
    star v ⬝ᵥ
      ((CFC.sqrt (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
        ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ⊙
          (CFC.sqrt (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
            Matrix.vecMulVec v (star v) *
            CFC.sqrt (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))) *
        CFC.sqrt (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) *ᵥ v) =
      ∑ i : Fin (n + 1), ((‖v i‖ ^ 4 : ℝ) : ℂ) := by
  rw [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_hadamard]
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Matrix.diag_apply,
    Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]; rfl
  calc
    star (v i) * ((v i * star (v i)) * v i)
        = (star (v i) * v i) * (star (v i) * v i) := by ring
    _ = ((‖v i‖ ^ 2 : ℝ) : ℂ) * ((‖v i‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
    _ = ((‖v i‖ ^ 4 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      ring

private lemma traceTerm_one_one (n : ℕ) :
    ((2 / ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) *
      ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
        ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ⊙ 1)).trace =
      ((2 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [Matrix.hadamard_one, Matrix.diag_one, Matrix.diagonal_one', Matrix.mul_one,
    Matrix.trace_one, Fintype.card_fin]
  have hn : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  push_cast
  field_simp [hn]

private lemma iIndepFun_infinitePi_row_comp {α : Type*} [MeasurableSpace α]
    (μ : ℕ → Measure α) [∀ n, IsProbabilityMeasure (μ n)]
    (val : ℕ → α → ℂ) (hval : ∀ n, Measurable (val n)) (n : ℕ) :
    iIndepFun (fun (i : Fin (n + 1))
        (ω : ∀ m : ℕ, Fin (m + 1) → α) ↦ val n (ω n i))
      (Measure.infinitePi (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μ m)) := by
  have hind_coord : iIndepFun (fun i (r : Fin (n + 1) → α) ↦ r i)
      (Measure.pi fun _ : Fin (n + 1) ↦ μ n) := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmap : (Measure.infinitePi (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μ m)).map
      (fun ω ↦ ω n) = Measure.pi fun _ : Fin (n + 1) ↦ μ n :=
    Measure.infinitePi_map_eval (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μ m) n
  have hcomp : iIndepFun (fun i (r : Fin (n + 1) → α) ↦ val n (r i))
      (Measure.pi fun _ : Fin (n + 1) ↦ μ n) :=
    hind_coord.comp (fun _ ↦ val n) (fun _ ↦ hval n)
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s S hS ↦ ?_
  have hmeas_n : Measurable (fun ω : ∀ m, Fin (m + 1) → α ↦ ω n) := measurable_pi_apply n
  have hm_pre : ∀ i ∈ s,
      MeasurableSet ((fun r : Fin (n + 1) → α ↦ val n (r i)) ⁻¹' S i) := fun i hi ↦
    ((hval n).comp (measurable_pi_apply i)) (hS i hi)
  have hm_inter :
      MeasurableSet (⋂ i ∈ s, (fun r : Fin (n + 1) → α ↦ val n (r i)) ⁻¹' S i) :=
    Finset.measurableSet_biInter s hm_pre
  have hpre : (⋂ i ∈ s, (fun ω : ∀ m, Fin (m + 1) → α ↦ val n (ω n i)) ⁻¹' S i) =
      (fun ω : ∀ m, Fin (m + 1) → α ↦ ω n) ⁻¹'
        (⋂ i ∈ s, (fun r : Fin (n + 1) → α ↦ val n (r i)) ⁻¹' S i) := by
    ext ω; simp
  have hmap_inter := Measure.map_apply hmeas_n hm_inter (μ := Measure.infinitePi
    (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μ m))
  rw [hmap] at hmap_inter
  rw [hpre, ← hmap_inter]
  have h_each : ∀ i ∈ s,
      (Measure.infinitePi (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μ m))
          ((fun ω ↦ val n (ω n i)) ⁻¹' S i) =
        (Measure.pi fun _ : Fin (n + 1) ↦ μ n)
          ((fun r : Fin (n + 1) → α ↦ val n (r i)) ⁻¹' S i) := fun i hi ↦ by
    have hmap_i := Measure.map_apply hmeas_n (hm_pre i hi)
      (μ := Measure.infinitePi (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μ m))
    rw [hmap] at hmap_i
    rw [show (fun ω : ∀ m, Fin (m + 1) → α ↦ val n (ω n i)) ⁻¹' S i =
        (fun ω : ∀ m, Fin (m + 1) → α ↦ ω n) ⁻¹'
          ((fun r : Fin (n + 1) → α ↦ val n (r i)) ⁻¹' S i) from rfl, ← hmap_i]
  rw [Finset.prod_congr rfl h_each]
  exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hcomp s hS

private lemma map_infinitePi_coord {α : Type*} [MeasurableSpace α]
    (μ : ℕ → Measure α) [∀ k, IsProbabilityMeasure (μ k)]
    (n : ℕ) (i : Fin (n + 1)) :
    (Measure.infinitePi (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μ m)).map
      (fun ω : ∀ m, Fin (m + 1) → α ↦ ω n i) = μ n := by
  rw [show (fun ω : ∀ m, Fin (m + 1) → α ↦ ω n i) =
      (fun r : Fin (n + 1) → α ↦ r i) ∘ (fun ω ↦ ω n) from rfl,
    ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply n),
    Measure.infinitePi_map_eval (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μ m) n,
    (MeasureTheory.measurePreserving_eval _ i).map_eq]

private lemma identDistrib_infinitePi_row_comp {α : Type*} [MeasurableSpace α]
    (μ : ℕ → Measure α) [∀ k, IsProbabilityMeasure (μ k)]
    (val : ℕ → α → ℂ) (hval : ∀ k, Measurable (val k)) (n : ℕ) (i j : Fin (n + 1)) :
    IdentDistrib (fun ω : ∀ m, Fin (m + 1) → α ↦ val n (ω n i))
      (fun ω : ∀ m, Fin (m + 1) → α ↦ val n (ω n j))
      (Measure.infinitePi (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μ m))
      (Measure.infinitePi (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μ m)) := by
  have hmi : Measurable (fun ω : ∀ m, Fin (m + 1) → α ↦ val n (ω n i)) :=
    (hval n).comp ((measurable_pi_apply i).comp (measurable_pi_apply n))
  have hmj : Measurable (fun ω : ∀ m, Fin (m + 1) → α ↦ val n (ω n j)) :=
    (hval n).comp ((measurable_pi_apply j).comp (measurable_pi_apply n))
  refine ⟨hmi.aemeasurable, hmj.aemeasurable, ?_⟩
  have h_eq : ∀ k : Fin (n + 1),
      (Measure.infinitePi (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μ m)).map
        (fun ω : ∀ m, Fin (m + 1) → α ↦ val n (ω n k)) = (μ n).map (val n) := fun k ↦ by
    rw [show (fun ω : ∀ m, Fin (m + 1) → α ↦ val n (ω n k)) =
        val n ∘ (fun ω : ∀ m, Fin (m + 1) → α ↦ ω n k) from rfl,
      ← Measure.map_map (hval n) ((measurable_pi_apply k).comp (measurable_pi_apply n)),
      map_infinitePi_coord μ n k]
  rw [h_eq i, h_eq j]

private def symThreePMF (q : ℕ → ℝ) (hq0 : ∀ n, 0 ≤ q n) (hq1 : ∀ n, q n ≤ 1)
    (n : ℕ) : PMF (Fin 3) :=
  let pfun : Fin 3 → ℝ≥0∞ := fun k ↦
    match k with
    | 0 => ENNReal.ofReal (q n / 2)
    | 1 => ENNReal.ofReal (1 - q n)
    | 2 => ENNReal.ofReal (q n / 2)
  PMF.ofFintype pfun (by
    rw [Fin.sum_univ_three]
    dsimp only [pfun]
    have hq0n : 0 ≤ q n := hq0 n
    have h1n : 0 ≤ 1 - q n := sub_nonneg.mpr (hq1 n)
    rw [← ENNReal.ofReal_add (by positivity) h1n,
      ← ENNReal.ofReal_add (add_nonneg (by positivity) h1n) (by positivity)]
    have hsum : q n / 2 + (1 - q n) + q n / 2 = 1 := by ring
    rw [hsum, ENNReal.ofReal_one])

private lemma symThreeMeasure_real (q : ℕ → ℝ) (hq0 : ∀ n, 0 ≤ q n) (hq1 : ∀ n, q n ≤ 1)
    (n : ℕ) (k : Fin 3) :
    (symThreePMF q hq0 hq1 n).toMeasure.real {k} =
      match k with
      | 0 => q n / 2
      | 1 => 1 - q n
      | 2 => q n / 2 := by
  have hq0n : 0 ≤ q n := hq0 n
  have h1n : 0 ≤ 1 - q n := sub_nonneg.mpr (hq1 n)
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
    symThreePMF, PMF.ofFintype_apply]
  fin_cases k
  · exact ENNReal.toReal_ofReal (by positivity)
  · exact ENNReal.toReal_ofReal h1n
  · exact ENNReal.toReal_ofReal (by positivity)

private lemma symThree_infinitePi_moments (q a : ℕ → ℝ) (hq0 : ∀ n, 0 ≤ q n)
    (hq1 : ∀ n, q n ≤ 1) (ha_nn : ∀ n, 0 ≤ a n)
    (ha_sq : ∀ n, q n * (a n) ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹) :
    let μRow : ℕ → Measure (Fin 3) := fun n ↦ (symThreePMF q hq0 hq1 n).toMeasure
    let Ω := ∀ n : ℕ, Fin (n + 1) → Fin 3
    let P : Measure Ω := Measure.infinitePi (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μRow n)
    let val : ℕ → Fin 3 → ℂ := fun n ↦ ![-(a n : ℂ), 0, (a n : ℂ)]
    let X : ∀ n, Fin (n + 1) → Ω → ℂ := fun n i ω ↦ val n (ω n i)
    (∀ n, iIndepFun (X n) P) ∧
      (∀ n i j, IdentDistrib (X n i) (X n j) P P) ∧
      (∀ n i, MemLp (X n i) 2 P) ∧
      (∀ n i, ∫ ω, X n i ω ∂P = 0) ∧
      (∀ n i, ∫ ω, ‖X n i ω‖ ^ 2 ∂P = ((n + 1 : ℕ) : ℝ)⁻¹) := by
  intro μRow Ω P val X
  have hμRow : ∀ n, IsProbabilityMeasure (μRow n) := fun n ↦ PMF.toMeasure.isProbabilityMeasure _
  refine ⟨iIndepFun_infinitePi_row_comp μRow val (fun _ ↦ Measurable.of_discrete),
    identDistrib_infinitePi_row_comp μRow val (fun _ ↦ Measurable.of_discrete), ?_, ?_, ?_⟩
  · intro n i
    have hmeas : Measurable (X n i) :=
      (Measurable.of_discrete (f := val n)).comp
        ((measurable_pi_apply i).comp (measurable_pi_apply n))
    have hle : ∀ k : Fin 3, ‖val n k‖ ≤ a n := fun k ↦ by
      fin_cases k <;> simp [val, ha_nn n, abs_of_nonneg (ha_nn n)]
    exact MemLp.of_bound hmeas.aestronglyMeasurable (a n) (.of_forall fun ω ↦ hle (ω n i))
  · intro n i
    have hmeas_i : Measurable (fun ω : Ω ↦ ω n i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply n)
    have hI := (integral_map (μ := P) hmeas_i.aemeasurable
      (Measurable.of_discrete (f := val n)).aestronglyMeasurable).symm
    rw [map_infinitePi_coord μRow n i] at hI
    change ∫ ω, val n (ω n i) ∂P = 0
    rw [hI, integral_fintype Integrable.of_finite, Fin.sum_univ_three,
      symThreeMeasure_real q hq0 hq1 n 0, symThreeMeasure_real q hq0 hq1 n 1,
      symThreeMeasure_real q hq0 hq1 n 2]
    dsimp only [val]
    simp [smul_neg]
  · intro n i
    have hmeas_i : Measurable (fun ω : Ω ↦ ω n i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply n)
    have hI := (integral_map (μ := P) hmeas_i.aemeasurable
      (Measurable.of_discrete (f := fun k ↦ ‖val n k‖ ^ 2)).aestronglyMeasurable).symm
    rw [map_infinitePi_coord μRow n i] at hI
    change ∫ ω, (fun k : Fin 3 ↦ ‖val n k‖ ^ 2) (ω n i) ∂P = ((n + 1 : ℕ) : ℝ)⁻¹
    rw [hI, integral_fintype Integrable.of_finite, Fin.sum_univ_three,
      symThreeMeasure_real q hq0 hq1 n 0, symThreeMeasure_real q hq0 hq1 n 1,
      symThreeMeasure_real q hq0 hq1 n 2]
    dsimp only [val]
    simp only [Matrix.cons_val_zero, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ha_nn n), smul_eq_mul, Matrix.cons_val_one, Matrix.head_cons, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      Matrix.cons_val_two, Matrix.tail_cons]
    linarith [ha_sq n]

private lemma lemma1_limsup_all_one :
    let q : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
    let hq0 : ∀ n, 0 ≤ q n := fun n ↦ by positivity
    let hq1 : ∀ n, q n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (by norm_cast; omega)
    let μRow : ℕ → Measure (Fin 3) := fun n ↦ (symThreePMF q hq0 hq1 n).toMeasure
    let Ω := ∀ n : ℕ, Fin (n + 1) → Fin 3
    let P : Measure Ω := Measure.infinitePi (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μRow n)
    let E : ℕ → Set Ω := fun n ↦ {ω | ∀ i : Fin (n + 1), ω n i = 1}
    P (limsup E atTop) = 1 := by
  intro q hq0 hq1 μRow Ω P E
  have hμRow : ∀ n, IsProbabilityMeasure (μRow n) := fun n ↦ PMF.toMeasure.isProbabilityMeasure _
  have hmS (k : ℕ) : MeasurableSet {r : Fin (k + 1) → Fin 3 | ∀ i, r i = 1} := by
    rw [show {r : Fin (k + 1) → Fin 3 | ∀ i, r i = 1} =
        ⋂ i : Fin (k + 1), (fun r : Fin (k + 1) → Fin 3 ↦ r i) ⁻¹' {1} by ext r; simp]
    exact MeasurableSet.iInter fun i ↦ (measurableSet_singleton 1).preimage (measurable_pi_apply i)
  have hE_meas (n : ℕ) : MeasurableSet (E n) := (hmS n).preimage (measurable_pi_apply n)
  have hE_indep : Pairwise (fun m n ↦ IndepSet (E m) (E n) P) := by
    have hind_rows : iIndepFun (fun n (ω : Ω) ↦ ω n) P := iIndepFun_infinitePi fun _ ↦ measurable_id
    intro m n hmn
    exact (hind_rows.indepFun hmn).indepSet_of_measurableSet ⟨_, hmS m, rfl⟩ ⟨_, hmS n, rfl⟩
  have hE_prob (n : ℕ) : P.real (E n) = (1 - q n) ^ (n + 1) := by
    have hmap : P.map (fun ω ↦ ω n) = Measure.pi fun _ : Fin (n + 1) ↦ μRow n :=
      Measure.infinitePi_map_eval (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μRow m) n
    rw [measureReal_def, show E n = (fun ω : Ω ↦ ω n) ⁻¹' {r | ∀ i, r i = 1} from rfl,
      ← Measure.map_apply (measurable_pi_apply n) (hmS n), hmap,
      show {r : Fin (n + 1) → Fin 3 | ∀ i, r i = 1} =
        Set.univ.pi (fun _ : Fin (n + 1) ↦ ({1} : Set (Fin 3))) by ext r; simp,
      Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ← measureReal_def, μRow, symThreeMeasure_real q hq0 hq1 n 1]
  have htend : Tendsto (fun n : ℕ ↦ P.real (E n)) atTop (𝓝 (Real.exp (-1))) := by
    refine ((Real.tendsto_one_add_div_pow_exp (-1)).comp
      (tendsto_add_atTop_nat 1)).congr' (.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hE_prob n, neg_div, one_div, ← sub_eq_add_neg]
  have hexp_pos : (1 / 4 : ℝ) < Real.exp (-1) := by
    have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    have hsq : (1 / 4 : ℝ) < Real.exp (-1 / 2) ^ 2 := by nlinarith
    rwa [sq, ← Real.exp_add, show (-1 / 2 : ℝ) + (-1 / 2) = -1 by norm_num] at hsq
  have hev : ∀ᶠ n in atTop, (1 / 4 : ℝ) ≤ P.real (E n) :=
    (htend.eventually (lt_mem_nhds hexp_pos)).mono fun _ h ↦ h.le
  have h_not_sum : ¬ Summable (fun n ↦ P.real (E n)) := fun hs ↦
    absurd (ge_of_tendsto hs.tendsto_atTop_zero hev) (by norm_num)
  exact measure_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE_meas hE_indep h_not_sum

private lemma lemma2_limsup_exists_nonzero :
    let q : ℕ → ℝ := fun n ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹
    let hq0 : ∀ n, 0 ≤ q n := fun n ↦ by positivity
    let hq1 : ∀ n, q n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_cast; omega))
    let μRow : ℕ → Measure (Fin 3) := fun n ↦ (symThreePMF q hq0 hq1 n).toMeasure
    let Ω := ∀ n : ℕ, Fin (n + 1) → Fin 3
    let P : Measure Ω := Measure.infinitePi (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μRow n)
    let E : ℕ → Set Ω := fun n ↦ {ω | ∃ i : Fin (n + 1), ω n i ≠ 1}
    P (limsup E atTop) = 1 := by
  intro q hq0 hq1 μRow Ω P E
  have hμRow : ∀ n, IsProbabilityMeasure (μRow n) := fun n ↦ PMF.toMeasure.isProbabilityMeasure _
  have hEc : ∀ n, (E n)ᶜ = {ω | ∀ i : Fin (n + 1), ω n i = 1} := fun n ↦ by ext ω; simp [E]
  have hS_meas : ∀ k : ℕ, MeasurableSet {r : Fin (k + 1) → Fin 3 | ∀ i, r i = 1} := fun k ↦ by
    rw [show {r : Fin (k + 1) → Fin 3 | ∀ i, r i = 1} =
        ⋂ i : Fin (k + 1), (fun r : Fin (k + 1) → Fin 3 ↦ r i) ⁻¹' {1} by ext r; simp]
    exact MeasurableSet.iInter fun i ↦ (measurableSet_singleton 1).preimage (measurable_pi_apply i)
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦ by
    rw [← compl_compl (E n), hEc n]
    exact ((hS_meas n).preimage (measurable_pi_apply n)).compl
  have hE_indep : Pairwise (fun m n ↦ IndepSet (E m) (E n) P) := by
    have hind_rows : iIndepFun (fun n (ω : Ω) ↦ ω n) P := iIndepFun_infinitePi fun _ ↦ measurable_id
    intro m n hmn
    have hE_eq : ∀ k, E k = (fun ω : Ω ↦ ω k) ⁻¹' {r : Fin (k + 1) → Fin 3 | ∀ i, r i = 1}ᶜ :=
      fun k ↦ by ext ω; simp [E]
    exact (hind_rows.indepFun hmn).indepSet_of_measurableSet
      ⟨_, (hS_meas m).compl, (hE_eq m).symm⟩ ⟨_, (hS_meas n).compl, (hE_eq n).symm⟩
  have hE_prob : ∀ n : ℕ, P.real (E n) = 1 - (1 - q n) ^ (n + 1) := fun n ↦ by
    have hmap : P.map (fun ω ↦ ω n) = Measure.pi fun _ : Fin (n + 1) ↦ μRow n :=
      Measure.infinitePi_map_eval (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μRow m) n
    have hEc_prob : P.real (E n)ᶜ = (1 - q n) ^ (n + 1) := by
      rw [measureReal_def, hEc n,
        show {ω : Ω | ∀ i : Fin (n + 1), ω n i = 1} =
          (fun ω : Ω ↦ ω n) ⁻¹' {r | ∀ i, r i = 1} from rfl,
        ← Measure.map_apply (measurable_pi_apply n) (hS_meas n), hmap,
        show {r : Fin (n + 1) → Fin 3 | ∀ i, r i = 1} =
          Set.univ.pi (fun _ : Fin (n + 1) ↦ ({1} : Set (Fin 3))) by ext r; simp,
        Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
        ← measureReal_def, μRow, symThreeMeasure_real q hq0 hq1 n 1]
    have hcomp := probReal_compl_eq_one_sub (μ := P) (hE_meas n)
    linarith
  have hE_lb : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ)⁻¹ ≤ P.real (E n) := fun n ↦ by
    rw [hE_prob n]
    have hbern : 1 + ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (1 + q n) ^ (n + 1) := by
      have hb := one_add_mul_le_pow (a := q n) (by linarith [hq0 n]) (n + 1)
      have hmul : ((n + 1 : ℕ) : ℝ) * q n = ((n + 1 : ℕ) : ℝ)⁻¹ := by
        have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        dsimp only [q]; field_simp [hn]
      linarith
    have hprod_le : (1 - q n) ^ (n + 1) * (1 + q n) ^ (n + 1) ≤ 1 := by
      rw [← mul_pow]
      refine pow_le_one₀ (mul_nonneg (sub_nonneg.mpr (hq1 n)) (by linarith [hq0 n])) ?_
      nlinarith [sq_nonneg (q n)]
    have hpow_pos : 0 < (1 + q n) ^ (n + 1) := pow_pos (by linarith [hq0 n]) (n + 1)
    have hpow_le_inv : (1 - q n) ^ (n + 1) ≤ ((1 + q n) ^ (n + 1))⁻¹ :=
      ((le_mul_inv_iff₀ hpow_pos).mpr hprod_le).trans_eq (one_mul _)
    have hinv_le : ((1 + q n) ^ (n + 1))⁻¹ ≤ (1 + ((n + 1 : ℕ) : ℝ)⁻¹)⁻¹ :=
      inv_anti₀ (by positivity) hbern
    have h_id : 1 - (1 + ((n + 1 : ℕ) : ℝ)⁻¹)⁻¹ = ((n + 2 : ℕ) : ℝ)⁻¹ := by
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
      push_cast; field_simp [hn1, hn2]; ring
    linarith
  have h_not_sum : ¬ Summable (fun n ↦ P.real (E n)) := by
    intro hs
    have hs2 : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hE_lb hs
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 2).mp hs2)
  exact measure_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE_meas hE_indep h_not_sum

/-- Counterexample refuting literal Lemma 1 (L426–432) without higher-moment hypotheses: an array
of row-wise i.i.d. centered entries taking `{-1, 0, 1}` with probabilities
`((2 * (n + 1))⁻¹, 1 - (n + 1)⁻¹, (2 * (n + 1))⁻¹)` satisfies every stated hypothesis of Lemma 1
(`iIndepFun`, `IdentDistrib`, `IndepFun`, `E[X n i] = 0`, `E[‖X n i‖²] = (n + 1)⁻¹`, `A n = 1`
with `‖A n‖ = 1`), yet fails almost-sure convergence. -/
theorem lemma1_fails_without_higher_moments :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ∀ n, Fin (n + 1) → Ω → ℂ) (A : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      (∀ n, iIndepFun (X n) P) ∧
      (∀ n i j, IdentDistrib (X n i) (X n j) P P) ∧
      (∀ n, IndepFun (fun _ : Ω ↦ A n) (fun ω i ↦ X n i ω) P) ∧
      (∀ n i, MemLp (X n i) 2 P) ∧
      (∀ n i, ∫ ω, X n i ω ∂P = 0) ∧
      (∀ n i, ∫ ω, ‖X n i ω‖ ^ 2 ∂P = ((n + 1 : ℕ) : ℝ)⁻¹) ∧
      (∀ n, ‖A n‖ = 1) ∧
      ¬ ∀ᵐ ω ∂P, Tendsto (fun n ↦
        star (fun i ↦ X n i ω) ⬝ᵥ (A n *ᵥ fun i ↦ X n i ω) -
          (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (A n).trace) atTop (𝓝 0) := by
  let q : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  have hq0 : ∀ n, 0 ≤ q n := fun n ↦ by positivity
  have hq1 : ∀ n, q n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (by norm_cast; omega)
  let a : ℕ → ℝ := fun _ ↦ 1
  have ha_sq : ∀ n, q n * a n ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦ by simp [q, a]
  let μRow : ℕ → Measure (Fin 3) := fun n ↦ (symThreePMF q hq0 hq1 n).toMeasure
  have hμRow : ∀ n, IsProbabilityMeasure (μRow n) := fun n ↦ PMF.toMeasure.isProbabilityMeasure _
  let Ω := ∀ n : ℕ, Fin (n + 1) → Fin 3
  let P : Measure Ω := Measure.infinitePi (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μRow n)
  let val : ℕ → Fin 3 → ℂ := fun n ↦ ![-(a n : ℂ), 0, (a n : ℂ)]
  let X : ∀ n, Fin (n + 1) → Ω → ℂ := fun n i ω ↦ val n (ω n i)
  let A : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun _ ↦ 1
  obtain ⟨hind, hident, hL2, hmean, hvar⟩ :=
    symThree_infinitePi_moments q a hq0 hq1 (fun _ ↦ zero_le_one) ha_sq
  refine ⟨Ω, inferInstance, P, inferInstance, X, A, hind, hident, ?_, hL2, hmean, hvar,
    fun _ ↦ Matrix.l2_opNorm_one, ?_⟩
  · intro n
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    by_cases hs : A n ∈ s <;> simp [hs]
  · intro h_ae
    let E : ℕ → Set Ω := fun n ↦ {ω | ∀ i : Fin (n + 1), ω n i = 1}
    have h_bc : P (limsup E atTop) = 1 := lemma1_limsup_all_one
    have h_nonempty : (limsup E atTop ∩ {ω | Tendsto (fun n ↦
        star (fun i ↦ X n i ω) ⬝ᵥ (A n *ᵥ fun i ↦ X n i ω) -
          (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (A n).trace) atTop (𝓝 0)}).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      have h_sub : limsup E atTop ⊆ {ω | Tendsto (fun n ↦
          star (fun i ↦ X n i ω) ⬝ᵥ (A n *ᵥ fun i ↦ X n i ω) -
            (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (A n).trace) atTop (𝓝 0)}ᶜ :=
        fun ω hω hω' ↦ Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr h_empty) hω hω'
      have h1 : P (limsup E atTop) ≤ 0 := (measure_mono h_sub).trans_eq (ae_iff.mp h_ae)
      have hbot : (1 : ℝ≥0∞) ≤ 0 := h_bc ▸ h1
      norm_num at hbot
    rcases h_nonempty with ⟨ω, hω_lim, hω_ten⟩
    have h_freq : ∃ᶠ n in atTop, ω ∈ E n := by
      rw [limsup_eq_iInf_iSup_of_nat] at hω_lim
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hω_lim
      exact frequently_atTop.mpr fun a ↦ by obtain ⟨b, hb, hmem⟩ := hω_lim a; exact ⟨b, hb, hmem⟩
    have h_zero : Tendsto (fun n ↦ ‖star (fun i ↦ X n i ω) ⬝ᵥ (A n *ᵥ fun i ↦ X n i ω) -
        (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (A n).trace‖) atTop (𝓝 0) := by
      simpa using hω_ten.norm
    rcases (h_freq.and_eventually (h_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
      ).exists with ⟨n, hnE, hn_lt⟩
    have hval1 : ‖star (fun i ↦ X n i ω) ⬝ᵥ (A n *ᵥ fun i ↦ X n i ω) -
        (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (A n).trace‖ = 1 := by
      have hX0 : ∀ i, X n i ω = 0 := fun i ↦ by dsimp only [X, val]; rw [hnE i]; simp
      have htr : (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (A n).trace = 1 := by
        dsimp only [A]; rw [Matrix.trace_one, Fintype.card_fin]
        exact inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n)
      have hquad : star (fun i ↦ X n i ω) ⬝ᵥ (A n *ᵥ fun i ↦ X n i ω) = 0 := by
        simp [dotProduct, hX0]
      rw [hquad, zero_sub, norm_neg, htr, norm_one]
    linarith

/-- Counterexample refuting literal Lemma 2 (L436–444) without higher-moment or Gaussian-kurtosis
hypotheses: an array of row-wise i.i.d. centered entries taking `{-√(n+1), 0, √(n+1)}` with
probabilities `((2*(n+1)^2)⁻¹, 1 - (n+1)⁻², (2*(n+1)^2)⁻¹)` satisfies every stated hypothesis of
Lemma 2 (`E[X n i] = 0`, `E[‖X n i‖²] = (n+1)⁻¹`, `A n = B n = 1` PSD positive diagonal with
norm `1`), yet the quartic trace fluctuation diverges infinitely often with probability `1`. -/
theorem lemma2_fails_without_higher_moments :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ∀ n, Fin (n + 1) → Ω → ℂ)
      (A B : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      (∀ n, iIndepFun (X n) P) ∧
      (∀ n i j, IdentDistrib (X n i) (X n j) P P) ∧
      (∀ n i, MemLp (X n i) 2 P) ∧
      (∀ n i, ∫ ω, X n i ω ∂P = 0) ∧
      (∀ n i, ∫ ω, ‖X n i ω‖ ^ 2 ∂P = ((n + 1 : ℕ) : ℝ)⁻¹) ∧
      (∀ n, Matrix.IsDiag (A n)) ∧
      (∀ n i, 0 < (A n i i).re ∧ (A n i i).im = 0) ∧
      (∀ n, (B n).PosSemidef) ∧
      (∀ n, ‖A n‖ = 1) ∧
      (∀ n, ‖B n‖ = 1) ∧
      ¬ ∀ᵐ ω ∂P, Tendsto (fun n ↦
        star (fun i ↦ X n i ω) ⬝ᵥ
          ((CFC.sqrt (B n) *
            (A n ⊙ (CFC.sqrt (B n) *
              Matrix.vecMulVec (fun i ↦ X n i ω) (star (fun i ↦ X n i ω)) *
              CFC.sqrt (B n))) *
            CFC.sqrt (B n)) *ᵥ fun i ↦ X n i ω) -
          ((2 / ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (B n * (A n ⊙ B n)).trace)
        atTop (𝓝 0) := by
  let q : ℕ → ℝ := fun n ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have hq0 : ∀ n, 0 ≤ q n := fun n ↦ by positivity
  have hq1 : ∀ n, q n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_cast; omega))
  let a : ℕ → ℝ := fun n ↦ Real.sqrt ((n + 1 : ℕ) : ℝ)
  have ha_sq : ∀ n, q n * a n ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦ by
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    dsimp only [q, a]; rw [Real.sq_sqrt (Nat.cast_nonneg _)]; field_simp [hn]
  let μRow : ℕ → Measure (Fin 3) := fun n ↦ (symThreePMF q hq0 hq1 n).toMeasure
  have hμRow : ∀ n, IsProbabilityMeasure (μRow n) := fun n ↦ PMF.toMeasure.isProbabilityMeasure _
  let Ω := ∀ n : ℕ, Fin (n + 1) → Fin 3
  let P : Measure Ω := Measure.infinitePi (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μRow n)
  let val : ℕ → Fin 3 → ℂ := fun n ↦ ![-(a n : ℂ), 0, (a n : ℂ)]
  let X : ∀ n, Fin (n + 1) → Ω → ℂ := fun n i ω ↦ val n (ω n i)
  let A : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun _ ↦ 1
  let B : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun _ ↦ 1
  obtain ⟨hind, hident, hL2, hmean, hvar⟩ :=
    symThree_infinitePi_moments q a hq0 hq1 (fun n ↦ Real.sqrt_nonneg _) ha_sq
  refine ⟨Ω, inferInstance, P, inferInstance, X, A, B, hind, hident, hL2, hmean, hvar,
    fun _ ↦ Matrix.isDiag_one, fun _ _ ↦ ⟨by simp [A], by simp [A]⟩,
    fun _ ↦ Matrix.PosSemidef.one, fun _ ↦ Matrix.l2_opNorm_one, fun _ ↦ Matrix.l2_opNorm_one, ?_⟩
  intro h_ae
  let E : ℕ → Set Ω := fun n ↦ {ω | ∃ i : Fin (n + 1), ω n i ≠ 1}
  have h_bc : P (limsup E atTop) = 1 := lemma2_limsup_exists_nonzero
  have h_nonempty : (limsup E atTop ∩ {ω | Tendsto (fun n ↦
      star (fun i ↦ X n i ω) ⬝ᵥ
        ((CFC.sqrt (B n) *
          (A n ⊙ (CFC.sqrt (B n) *
            Matrix.vecMulVec (fun i ↦ X n i ω) (star (fun i ↦ X n i ω)) *
            CFC.sqrt (B n))) *
          CFC.sqrt (B n)) *ᵥ fun i ↦ X n i ω) -
        ((2 / ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (B n * (A n ⊙ B n)).trace)
      atTop (𝓝 0)}).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have h_sub : limsup E atTop ⊆ {ω | Tendsto (fun n ↦
        star (fun i ↦ X n i ω) ⬝ᵥ
          ((CFC.sqrt (B n) *
            (A n ⊙ (CFC.sqrt (B n) *
              Matrix.vecMulVec (fun i ↦ X n i ω) (star (fun i ↦ X n i ω)) *
              CFC.sqrt (B n))) *
            CFC.sqrt (B n)) *ᵥ fun i ↦ X n i ω) -
          ((2 / ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (B n * (A n ⊙ B n)).trace)
        atTop (𝓝 0)}ᶜ :=
      fun ω hω hω' ↦ Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr h_empty) hω hω'
    have h1_le : P (limsup E atTop) ≤ 0 := (measure_mono h_sub).trans_eq (ae_iff.mp h_ae)
    have hbot : (1 : ℝ≥0∞) ≤ 0 := h_bc ▸ h1_le
    norm_num at hbot
  rcases h_nonempty with ⟨ω, hω_lim, hω_ten⟩
  have h_freq : ∃ᶠ n in atTop, ω ∈ E n := by
    rw [limsup_eq_iInf_iSup_of_nat] at hω_lim
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hω_lim
    exact frequently_atTop.mpr fun a ↦ by obtain ⟨b, hb, hmem⟩ := hω_lim a; exact ⟨b, hb, hmem⟩
  have h_zero : Tendsto (fun n ↦ ‖star (fun i ↦ X n i ω) ⬝ᵥ
      ((CFC.sqrt (B n) *
        (A n ⊙ (CFC.sqrt (B n) *
          Matrix.vecMulVec (fun i ↦ X n i ω) (star (fun i ↦ X n i ω)) *
          CFC.sqrt (B n))) *
        CFC.sqrt (B n)) *ᵥ fun i ↦ X n i ω) -
      ((2 / ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (B n * (A n ⊙ B n)).trace‖)
      atTop (𝓝 0) := by
    simpa using hω_ten.norm
  have h_lt := (h_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
    (eventually_ge_atTop 1)
  rcases (h_freq.and_eventually h_lt).exists with ⟨n, hnE, hn_lt, hn1⟩
  rcases hnE with ⟨i₀, hi₀⟩
  have h_expr : star (fun i ↦ X n i ω) ⬝ᵥ
      ((CFC.sqrt (B n) *
        (A n ⊙ (CFC.sqrt (B n) *
          Matrix.vecMulVec (fun i ↦ X n i ω) (star (fun i ↦ X n i ω)) *
          CFC.sqrt (B n))) *
        CFC.sqrt (B n)) *ᵥ fun i ↦ X n i ω) -
      ((2 / ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (B n * (A n ⊙ B n)).trace =
      (((∑ i : Fin (n + 1), ‖X n i ω‖ ^ 4) - 2 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    dsimp only [A, B]
    rw [quarticForm_one_one, traceTerm_one_one, ← Complex.ofReal_sum, ← Complex.ofReal_sub]
  have h_i0_pow : ‖X n i₀ ω‖ ^ 4 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have h_sq : ‖X n i₀ ω‖ ^ 2 = ((n + 1 : ℕ) : ℝ) := by
      dsimp only [X, val]
      have hk : ω n i₀ = 0 ∨ ω n i₀ = 2 := by have := (ω n i₀).isLt; omega
      rcases hk with h0 | h2
      · rw [h0]; simp only [Matrix.cons_val_zero, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, a, Real.sq_sqrt (Nat.cast_nonneg _)]
      · rw [h2]; simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, a, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h_sq]
  have h_sum_ge : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ∑ i : Fin (n + 1), ‖X n i ω‖ ^ 4 := by
    rw [← h_i0_pow]
    exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (norm_nonneg (X n i ω)) 4)
      (Finset.mem_univ i₀)
  have hn_ge2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn1
  have h_sub_ge : (3 : ℝ) ≤ (∑ i : Fin (n + 1), ‖X n i ω‖ ^ 4) - 2 / ((n + 1 : ℕ) : ℝ) := by
    have h_sq_ge : (4 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h_div_le : 2 / ((n + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hn_ge2 (by positivity)
    linarith
  have h_norm_ge : (3 : ℝ) ≤ ‖star (fun i ↦ X n i ω) ⬝ᵥ
      ((CFC.sqrt (B n) *
        (A n ⊙ (CFC.sqrt (B n) *
          Matrix.vecMulVec (fun i ↦ X n i ω) (star (fun i ↦ X n i ω)) *
          CFC.sqrt (B n))) *
        CFC.sqrt (B n)) *ᵥ fun i ↦ X n i ω) -
      ((2 / ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (B n * (A n ⊙ B n)).trace‖ := by
    rw [h_expr, Complex.norm_real, Real.norm_eq_abs]; exact h_sub_ge.trans (le_abs_self _)
  linarith

/-- Discrepancy witness for Appendix A of `arXiv:2610.04776v1`: even with bounded i.i.d.
Rademacher entries `±(n + 1)^(-1/2)` (all `L^p` moments finite, zero mean, variance `(n + 1)⁻¹`),
the normalized quartic discrepancy `((n + 1) : ℂ) * (quarticExpr - traceTerm)` equals `-1 ≠ 0`
identically, reflecting the circular complex-Gaussian fourth moment `E[|b_i|^4] = 2 d_i^2`
required in Appendix A. -/
theorem lemma2_rademacher_scaled_gap :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ∀ n, Fin (n + 1) → Ω → ℂ)
      (A B : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      (∀ n, iIndepFun (X n) P) ∧
      (∀ n i j, IdentDistrib (X n i) (X n j) P P) ∧
      (∀ n i (p : ℝ≥0∞), MemLp (X n i) p P) ∧
      (∀ n i, ∫ ω, X n i ω ∂P = 0) ∧
      (∀ n i, ∫ ω, ‖X n i ω‖ ^ 2 ∂P = ((n + 1 : ℕ) : ℝ)⁻¹) ∧
      (∀ n, Matrix.IsDiag (A n) ∧ (∀ i, 0 < (A n i i).re ∧ (A n i i).im = 0) ∧
        (B n).PosSemidef ∧ ‖A n‖ = 1 ∧ ‖B n‖ = 1) ∧
      (∀ n ω,
        let quarticExpr : ℂ :=
          star (fun i ↦ X n i ω) ⬝ᵥ
            ((CFC.sqrt (B n) *
              (A n ⊙ (CFC.sqrt (B n) *
                Matrix.vecMulVec (fun i ↦ X n i ω) (star (fun i ↦ X n i ω)) *
                CFC.sqrt (B n))) *
              CFC.sqrt (B n)) *ᵥ fun i ↦ X n i ω)
        let traceTerm : ℂ :=
          ((2 / ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (B n * (A n ⊙ B n)).trace
        quarticExpr = (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) ∧
        traceTerm = ((2 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ∧
        ((n + 1 : ℕ) : ℂ) * (quarticExpr - traceTerm) = -1 ∧
        ((n + 1 : ℕ) : ℂ) * (quarticExpr - traceTerm) ≠ 0) := by
  let μB : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  let Ω := ∀ n : ℕ, Fin (n + 1) → Bool
  let P : Measure Ω := Measure.infinitePi (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μB)
  let s : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
  let val : ℕ → Bool → ℂ := fun n b ↦ if b then ((s n : ℝ) : ℂ) else -((s n : ℝ) : ℂ)
  let X : ∀ n, Fin (n + 1) → Ω → ℂ := fun n i ω ↦ val n (ω n i)
  let A : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun _ ↦ 1
  let B : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun _ ↦ 1
  have hs_pos : ∀ n, 0 < s n := fun n ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) _
  have hs_sq : ∀ n, s n ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦ by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
    rw [Real.rpow_neg_one]
  have hs_norm : ∀ n b, ‖val n b‖ = s n := fun n b ↦ by
    cases b <;> simp [val, (hs_pos n).le]
  have hμ_true : μB.real {true} = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
      (measurableSet_singleton true) (Set.mem_singleton true) (by decide)
  have hμ_false : μB.real {false} = 1 / 2 := by
    rw [show ({false} : Set Bool) = {true}ᶜ by ext x; cases x <;> simp,
      probReal_compl_eq_one_sub (measurableSet_singleton true), hμ_true]
    norm_num
  refine ⟨Ω, inferInstance, P, inferInstance, X, A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_infinitePi_row_comp (fun _ ↦ μB) val (fun _ ↦ Measurable.of_discrete)
  · exact identDistrib_infinitePi_row_comp (fun _ ↦ μB) val (fun _ ↦ Measurable.of_discrete)
  · intro n i p
    have hmeas : Measurable (X n i) :=
      (Measurable.of_discrete (f := val n)).comp
        ((measurable_pi_apply i).comp (measurable_pi_apply n))
    exact MemLp.of_bound hmeas.aestronglyMeasurable (s n)
      (.of_forall fun ω ↦ (hs_norm n (ω n i)).le)
  · intro n i
    have hmeas_i : Measurable (fun ω : Ω ↦ ω n i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply n)
    have hI := (integral_map (μ := P) hmeas_i.aemeasurable
      (Measurable.of_discrete (f := val n)).aestronglyMeasurable).symm
    rw [map_infinitePi_coord (fun _ ↦ μB) n i] at hI
    change ∫ ω, val n (ω n i) ∂P = 0
    rw [hI, integral_fintype (Integrable.of_finite)]
    simp only [Fintype.sum_bool, hμ_true, hμ_false]
    dsimp only [val]
    simp [smul_neg, add_neg_cancel]
  · intro n i
    have hmeas_i : Measurable (fun ω : Ω ↦ ω n i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply n)
    have hI := (integral_map (μ := P) hmeas_i.aemeasurable
      (Measurable.of_discrete (f := fun b ↦ ‖val n b‖ ^ 2)).aestronglyMeasurable).symm
    rw [map_infinitePi_coord (fun _ ↦ μB) n i] at hI
    change ∫ ω, (fun b : Bool ↦ ‖val n b‖ ^ 2) (ω n i) ∂P = ((n + 1 : ℕ) : ℝ)⁻¹
    rw [hI, integral_fintype (Integrable.of_finite)]
    simp only [Fintype.sum_bool, hs_norm, hs_sq, hμ_true, hμ_false, smul_eq_mul]
    ring
  · intro n
    exact ⟨Matrix.isDiag_one, fun _ ↦ ⟨by simp [A], by simp [A]⟩, Matrix.PosSemidef.one,
      Matrix.l2_opNorm_one, Matrix.l2_opNorm_one⟩
  · intro n ω quarticExpr traceTerm
    have hq : quarticExpr = (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) := by
      dsimp only [quarticExpr, A, B]
      rw [quarticForm_one_one]
      have hpow4 : ∀ i : Fin (n + 1), ‖X n i ω‖ ^ 4 = (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun i ↦ by
        dsimp only [X]
        rw [hs_norm, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs_sq, inv_pow]
      simp_rw [hpow4]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      push_cast
      field_simp [hn]
    have ht : traceTerm = ((2 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      dsimp only [traceTerm, A, B]
      exact traceTerm_one_one n
    have hgap : ((n + 1 : ℕ) : ℂ) * (quarticExpr - traceTerm) = -1 := by
      rw [hq, ht]
      have hn : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      push_cast
      field_simp [hn]
      ring
    exact ⟨hq, ht, hgap, by rw [hgap]; norm_num⟩

end LemmaOneAndTwoErrata

end Papers.arxiv_2610_04776
