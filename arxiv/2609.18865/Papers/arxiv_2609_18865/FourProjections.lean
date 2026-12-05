module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.WeylCriterion
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2609_18865.QuadraticCurve

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.NoncommRing

/-!
# Scalar Sums of Four Orthogonal Projections and KRS Parameter Quantization

Spectral reflection, dimension-independent parameter quantization on `(1, 2)`, explicit real
symmetric `m × m` projection realizations for all discrete parameters `α_m = 2 - 2 / m`, and the
complete Kruglyak–Rabanovich–Samoĭlenko (KRS) scalar-sum classification for four orthogonal
projections on a nonzero complex Hilbert space, for Minbo Gao, Zhengfeng Ji, and Chenghua Liu,
*"Quantum Behaviors Are Not Semialgebraic"* (`arXiv:2609.18865v1`).

## Main declarations

* `Papers.arxiv_2609_18865.projection_sub_sq_eq_add_mul_two_sub`,
  `Papers.arxiv_2609_18865.projection_add_mul_sub_eq`,
  `Papers.arxiv_2609_18865.spectral_reflection_add_isStarProjection`:
  reflection identities and midpoint symmetry of `spectrum ℂ (P + Q) ∩ (0, 2)`.
* `Papers.arxiv_2609_18865.exists_discreteAlpha_of_sum_four_projections`:
  dimension-independent quantization of `∑ i, P i = α • 1` on `(1, 2)` to `discreteAlpha m`
  (`m ≥ 3`).
* `Papers.arxiv_2609_18865.projPairBlockPlus`, `Papers.arxiv_2609_18865.projPairBlockMinus`,
  `Papers.arxiv_2609_18865.fourProjectionMatrix`,
  `Papers.arxiv_2609_18865.fourProjectionsFin`,
  `Papers.arxiv_2609_18865.exists_four_real_projections_fin`:
  explicit `2 × 2` blocks and `m × m` real symmetric projections summing to `discreteAlpha m • 1`.
* `Papers.arxiv_2609_18865.krsParameterSet`,
  `Papers.arxiv_2609_18865.mem_krsParameterSet_of_sum_four_projections`,
  `Papers.arxiv_2609_18865.exists_four_projections_sum_eq_iff`:
  full KRS parameter set `Σ_4 = {0, 1, 2, 3, 4} ∪ {2 ± 2 / m : m ≥ 3}` and classification under
  standard Lean axioms.

## Source correspondence

* `prl-Nonsemialgebraicity.tex`,  (L291–301),
  ,  (L708–738),
   (L740–786), , ,
   (L316–337, L788–818).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix Topology
open CStarAlgebra Set

namespace Papers.arxiv_2609_18865

/-! ### 1. Algebraic and Spectral Reflection for Two Orthogonal Projections -/

section Reflection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For orthogonal projections `P, Q`, `(P - Q)^2 = (P + Q)(2I - (P + Q))`. -/
theorem projection_sub_sq_eq_add_mul_two_sub {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    (P - Q) * (P - Q) = (P + Q) * ((2 : ℂ) • (1 : H →L[ℂ] H) - (P + Q)) := by
  have h2 : (2 : ℂ) • (1 : H →L[ℂ] H) = 2 := by ext x; simp [two_smul]
  rw [h2]; noncomm_ring
  simp only [hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]; abel

/-- Intertwining identity `(P + Q)(P - Q) = (P - Q)(2I - (P + Q))` for orthogonal projections. -/
theorem projection_add_mul_sub_eq {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    (P + Q) * (P - Q) = (P - Q) * ((2 : ℂ) • (1 : H →L[ℂ] H) - (P + Q)) := by
  have h2 : (2 : ℂ) • (1 : H →L[ℂ] H) = 2 := by ext x; simp [two_smul]
  rw [h2]; noncomm_ring
  simp only [hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]; abel

/-- Spectral reflection on `(0, 2)` for the sum of two orthogonal projections: if `μ ∈ (0, 2)`
lies in `spectrum ℂ (P + Q)`, then `2 - μ` also lies in `spectrum ℂ (P + Q)`. -/
theorem spectral_reflection_add_isStarProjection {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) {μ : ℝ}
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 2) (hspec : ((μ : ℝ) : ℂ) ∈ spectrum ℂ (P + Q)) :
    ((2 - μ : ℝ) : ℂ) ∈ spectrum ℂ (P + Q) :=
  ContinuousLinearMap.two_sub_mem_spectrum_add_of_isStarProjection hP hQ hμ hspec

end Reflection

/-! ### 2. Dimension-Independent Spectral Descent on `(1, 2)` -/

section Quantization

private lemma mem_spectrum_sub_of_eq_smul_sub
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H} {α : ℝ} (hB : B = (α : ℂ) • (1 : H →L[ℂ] H) - A) (μ : ℝ) :
    ((μ : ℝ) : ℂ) ∈ spectrum ℂ B ↔ ((α - μ : ℝ) : ℂ) ∈ spectrum ℂ A := by
  rw [spectrum.mem_iff, spectrum.mem_iff, hB]
  have heq : algebraMap ℂ (H →L[ℂ] H) (μ : ℂ) - ((α : ℂ) • (1 : H →L[ℂ] H) - A) =
      -(algebraMap ℂ (H →L[ℂ] H) ((α - μ : ℝ) : ℂ) - A) := by
    simp only [Algebra.algebraMap_eq_smul_one, Complex.ofReal_sub, sub_smul]; abel
  rw [heq]
  exact not_congr ⟨fun h ↦ by simpa using h.neg, IsUnit.neg⟩

private lemma nontrivial_clm_of_nontrivial
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] :
    Nontrivial (H →L[ℂ] H) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact ⟨⟨1, 0, fun h ↦ hv (by simpa using DFunLike.congr_fun h v)⟩⟩

/-- If four orthogonal projections on a nonzero complex Hilbert space satisfy
`∑ i : Input4, P i = α • 1` with `1 < α < 2`, then `α = discreteAlpha m = 2 - 2 / m` for an
integer `m ≥ 3`. -/
theorem exists_discreteAlpha_of_sum_four_projections
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (P : Input4 → H →L[ℂ] H) {α : ℝ}
    (hP : ∀ i, IsStarProjection (P i))
    (hsum : ∑ i : Input4, P i = (α : ℂ) • (1 : H →L[ℂ] H))
    (hα : α ∈ Set.Ioo (1 : ℝ) 2) :
    ∃ m : ℕ, 3 ≤ m ∧ α = discreteAlpha m := by
  set A : H →L[ℂ] H := P 0 + P 1
  set B : H →L[ℂ] H := P 2 + P 3
  have hAB : A + B = (α : ℂ) • (1 : H →L[ℂ] H) := by
    rw [← hsum, Fin.sum_univ_four]; dsimp [A, B]; abel
  have hB_eq : B = (α : ℂ) • (1 : H →L[ℂ] H) - A := eq_sub_of_add_eq' hAB
  set δ : ℝ := 4 - 2 * α
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith [hα.2]
  have hS_bounds : ∀ {μ : ℝ}, ((μ : ℝ) : ℂ) ∈ spectrum ℂ A → 0 ≤ μ ∧ μ ≤ α := fun {μ} hμ ↦ by
    have h0 := (ContinuousLinearMap.mem_spectrum_add_of_isStarProjection (hP 0) (hP 1) hμ).2.1
    rw [Complex.ofReal_re] at h0
    have hBμ : ((α - μ : ℝ) : ℂ) ∈ spectrum ℂ B := by
      rw [mem_spectrum_sub_of_eq_smul_sub hB_eq]
      have hsub : α - (α - μ) = μ := by ring
      rwa [hsub]
    have h1 := (ContinuousLinearMap.mem_spectrum_add_of_isStarProjection (hP 2) (hP 3) hBμ).2.1
    rw [Complex.ofReal_re] at h1
    exact ⟨h0, by linarith⟩
  have hdescent : ∀ {μ : ℝ}, ((μ : ℝ) : ℂ) ∈ spectrum ℂ A → μ ≠ 0 → μ ≠ δ / 2 →
      ((μ - δ : ℝ) : ℂ) ∈ spectrum ℂ A := fun {μ} hμ hne0 hne_half ↦ by
    obtain ⟨hμ_ge, hμ_le⟩ := hS_bounds hμ
    have hμ_Ioo : μ ∈ Set.Ioo (0 : ℝ) 2 :=
      ⟨lt_of_le_of_ne hμ_ge hne0.symm, lt_of_le_of_lt hμ_le hα.2⟩
    have hr_mem : ((2 - μ : ℝ) : ℂ) ∈ spectrum ℂ A :=
      spectral_reflection_add_isStarProjection (hP 0) (hP 1) hμ_Ioo hμ
    have hr_lt : 2 - μ < α := lt_of_le_of_ne (hS_bounds hr_mem).2
      (fun heq ↦ hne_half (by dsimp [δ]; linarith))
    have hν_Ioo : α - (2 - μ) ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith, by linarith [hα.2, hμ_Ioo.2]⟩
    have hν_mem : ((α - (2 - μ) : ℝ) : ℂ) ∈ spectrum ℂ B := by
      rw [mem_spectrum_sub_of_eq_smul_sub hB_eq]
      have hsub : α - (α - (2 - μ)) = 2 - μ := by ring
      rwa [hsub]
    have hreflB : ((2 - (α - (2 - μ)) : ℝ) : ℂ) ∈ spectrum ℂ B :=
      spectral_reflection_add_isStarProjection (hP 2) (hP 3) hν_Ioo hν_mem
    rw [mem_spectrum_sub_of_eq_smul_sub hB_eq] at hreflB
    have hshift : α - (2 - (α - (2 - μ))) = μ - δ := by dsimp [δ]; ring
    rwa [hshift] at hreflB
  have hlattice : ∀ {μ : ℝ}, ((μ : ℝ) : ℂ) ∈ spectrum ℂ A →
      ∃ j : ℕ, μ = (j : ℝ) * (δ / 2) := fun {μ} hμ ↦ by
    by_contra hnot
    have hind : ∀ k : ℕ, ((μ - (k : ℝ) * δ : ℝ) : ℂ) ∈ spectrum ℂ A := fun k ↦ by
      induction k with
      | zero => simpa using hμ
      | succ k ih =>
        set μk : ℝ := μ - (k : ℝ) * δ
        have hne0 : μk ≠ 0 := fun h0 ↦ hnot ⟨2 * k, by push_cast; dsimp [μk] at h0; linarith⟩
        have hneh : μk ≠ δ / 2 :=
          fun hh ↦ hnot ⟨2 * k + 1, by push_cast; dsimp [μk] at hh; linarith⟩
        have hstep := hdescent ih hne0 hneh
        have hcast : μk - δ = μ - ((k + 1 : ℕ) : ℝ) * δ := by dsimp [μk]; push_cast; ring
        rwa [hcast] at hstep
    obtain ⟨k, hk⟩ := exists_nat_gt (μ / δ)
    linarith [(div_lt_iff₀ hδ_pos).mp hk, (hS_bounds (hind k)).1]
  have hclm_nt : Nontrivial (H →L[ℂ] H) := nontrivial_clm_of_nontrivial
  have hex_pos : ∃ μ : ℝ, 0 < μ ∧ ((μ : ℝ) : ℂ) ∈ spectrum ℂ A := by
    by_contra hno
    have hsub0 : spectrum ℂ A ⊆ ({0} : Set ℂ) := fun z hz ↦ by
      obtain ⟨hz_re, hz_ge0, _⟩ :=
        ContinuousLinearMap.mem_spectrum_add_of_isStarProjection (hP 0) (hP 1) hz
      have hz_le0 : z.re ≤ 0 := le_of_not_gt fun hgt ↦ hno ⟨z.re, hgt, hz_re.symm ▸ hz⟩
      rw [Set.mem_singleton_iff, ← hz_re, le_antisymm hz_le0 hz_ge0, Complex.ofReal_zero]
    have hA0 : A = 0 := ContinuousLinearMap.eq_zero_of_isSelfAdjoint_of_spectrum_subset_zero
      ((hP 0).isSelfAdjoint.add (hP 1).isSelfAdjoint) hsub0
    have hB_smul : B = (α : ℂ) • (1 : H →L[ℂ] H) := by rw [hB_eq, hA0, sub_zero]
    have hα_memB : ((α : ℝ) : ℂ) ∈ spectrum ℂ B := by
      rw [spectrum.mem_iff, hB_smul, Algebra.algebraMap_eq_smul_one, sub_self]
      exact not_isUnit_zero
    have h2α_memB : ((2 - α : ℝ) : ℂ) ∈ spectrum ℂ B :=
      spectral_reflection_add_isStarProjection (hP 2) (hP 3) ⟨by linarith [hα.1], hα.2⟩ hα_memB
    rw [spectrum.mem_iff, hB_smul, Algebra.algebraMap_eq_smul_one, ← sub_smul] at h2α_memB
    set c : ℂ := ((2 - α : ℝ) : ℂ) - (α : ℂ)
    have hc_ne : c ≠ 0 := by
      intro hc; dsimp [c] at hc
      rw [← Complex.ofReal_sub, Complex.ofReal_eq_zero] at hc; linarith [hα.1]
    let u : (H →L[ℂ] H)ˣ :=
      ⟨c • 1, c⁻¹ • 1, by rw [smul_mul_smul, mul_inv_cancel₀ hc_ne, one_mul, one_smul],
        by rw [smul_mul_smul, inv_mul_cancel₀ hc_ne, one_mul, one_smul]⟩
    exact h2α_memB u.isUnit
  obtain ⟨μ, hμ_pos, hμ_mem⟩ := hex_pos
  have h2μ_mem : ((2 - μ : ℝ) : ℂ) ∈ spectrum ℂ A :=
    spectral_reflection_add_isStarProjection (hP 0) (hP 1)
      ⟨hμ_pos, lt_of_le_of_lt (hS_bounds hμ_mem).2 hα.2⟩ hμ_mem
  obtain ⟨j₁, hj₁⟩ := hlattice hμ_mem
  obtain ⟨j₂, hj₂⟩ := hlattice h2μ_mem
  set m : ℕ := j₁ + j₂
  have hm_eq : (m : ℝ) * (2 - α) = 2 := by
    have hadd : μ + (2 - μ) = ((j₁ : ℝ) + (j₂ : ℝ)) * (δ / 2) := by linear_combination hj₁ + hj₂
    have hm_cast : (m : ℝ) = (j₁ : ℝ) + (j₂ : ℝ) := by dsimp [m]; push_cast; rfl
    rw [← hm_cast] at hadd; dsimp [δ] at hadd; linear_combination -hadd
  have hm_pos : (0 : ℝ) < m := by
    by_contra! hm_le
    have hm0 : (m : ℝ) = 0 := le_antisymm hm_le (Nat.cast_nonneg m)
    rw [hm0, zero_mul] at hm_eq; linarith
  have hm3 : 3 ≤ m := by
    have hgt2 : (2 : ℝ) < m := by nlinarith [hα.1]
    have hlt_nat : 2 < m := by exact_mod_cast hgt2
    omega
  refine ⟨m, hm3, ?_⟩
  rw [discreteAlpha_def]; field_simp [hm_pos.ne']; linarith

end Quantization

/-! ### 3. Explicit `2 × 2` Blocks and `m × m` Real Symmetric Projections -/

section Construction

/-- Positive-sign `2 × 2` real symmetric projection block `R_λ`. -/
def projPairBlockPlus (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![lam / 2, Real.sqrt (lam * (2 - lam)) / 2; Real.sqrt (lam * (2 - lam)) / 2, (2 - lam) / 2]

theorem projPairBlockPlus_def (lam : ℝ) :
    projPairBlockPlus lam = !![lam / 2, Real.sqrt (lam * (2 - lam)) / 2;
      Real.sqrt (lam * (2 - lam)) / 2, (2 - lam) / 2] := by rfl

/-- Negative-sign `2 × 2` real symmetric projection block `T_λ`. -/
def projPairBlockMinus (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![lam / 2, -Real.sqrt (lam * (2 - lam)) / 2; -Real.sqrt (lam * (2 - lam)) / 2, (2 - lam) / 2]

theorem projPairBlockMinus_def (lam : ℝ) :
    projPairBlockMinus lam = !![lam / 2, -Real.sqrt (lam * (2 - lam)) / 2;
      -Real.sqrt (lam * (2 - lam)) / 2, (2 - lam) / 2] := by rfl

theorem isSymm_projPairBlockPlus (lam : ℝ) : (projPairBlockPlus lam).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projPairBlockPlus]

theorem isSymm_projPairBlockMinus (lam : ℝ) : (projPairBlockMinus lam).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projPairBlockMinus]

theorem mul_self_projPairBlockPlus {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 2) :
    projPairBlockPlus lam * projPairBlockPlus lam = projPairBlockPlus lam := by
  have hsq := Real.sq_sqrt (mul_nonneg hlam.1 (sub_nonneg.mpr hlam.2))
  rw [projPairBlockPlus_def]; generalize Real.sqrt (lam * (2 - lam)) = s at hsq ⊢
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [hsq]

theorem mul_self_projPairBlockMinus {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 2) :
    projPairBlockMinus lam * projPairBlockMinus lam = projPairBlockMinus lam := by
  have hsq := Real.sq_sqrt (mul_nonneg hlam.1 (sub_nonneg.mpr hlam.2))
  rw [projPairBlockMinus_def]; generalize Real.sqrt (lam * (2 - lam)) = s at hsq ⊢
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [hsq]

theorem projPairBlockPlus_add_projPairBlockMinus (lam : ℝ) :
    projPairBlockPlus lam + projPairBlockMinus lam = Matrix.diagonal ![lam, 2 - lam] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projPairBlockPlus, projPairBlockMinus] <;> ring

private def finRevPerm (m : ℕ) : Equiv.Perm (Fin m) where
  toFun j := ⟨m - 1 - j.1, by omega⟩
  invFun j := ⟨m - 1 - j.1, by omega⟩
  left_inv j := by ext; dsimp; omega
  right_inv j := by ext; dsimp; omega

private def diagHalfMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun j : Fin m ↦ (j.1 : ℝ) / (m : ℝ)

private def antiDiagPairMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k : Fin m ↦
    if j.1 + k.1 = m then Real.sqrt ((j.1 : ℝ) * (k.1 : ℝ)) / (m : ℝ) else 0

private lemma isSymm_antiDiagPairMatrix (m : ℕ) : (antiDiagPairMatrix m).IsSymm := by
  ext j k; simp [antiDiagPairMatrix, add_comm, mul_comm]

private lemma sq_diagHalfMatrix_add_sq_antiDiagPairMatrix (m : ℕ) :
    diagHalfMatrix m * diagHalfMatrix m + antiDiagPairMatrix m * antiDiagPairMatrix m =
      diagHalfMatrix m := by
  ext j k
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)).ne'
  rw [Matrix.add_apply, diagHalfMatrix, Matrix.diagonal_mul_diagonal]
  by_cases hjk : j = k
  · subst hjk
    simp only [Matrix.diagonal_apply_eq, Matrix.mul_apply, antiDiagPairMatrix, Matrix.of_apply]
    by_cases hj0 : j.1 = 0
    · simp [hj0]
    · let l₀ : Fin m := ⟨m - j.1, by omega⟩
      rw [Finset.sum_eq_single l₀]
      · have h1 : j.1 + l₀.1 = m := by dsimp [l₀]; omega
        have h2 : l₀.1 + j.1 = m := by dsimp [l₀]; omega
        simp only [h1, h2, ↓reduceIte]
        have hmul_eq : Real.sqrt ((l₀.1 : ℝ) * (j.1 : ℝ)) =
            Real.sqrt ((j.1 : ℝ) * (l₀.1 : ℝ)) := by rw [mul_comm]
        have hsq := Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg j.1) (Nat.cast_nonneg l₀.1))
        rw [hmul_eq, div_mul_div_comm, div_mul_div_comm, hsq,
          show (l₀.1 : ℝ) = (m : ℝ) - (j.1 : ℝ) from Nat.cast_sub j.2.le]
        field_simp [hm_ne]; ring
      · intro l _ hl; simp [show j.1 + l.1 ≠ m from fun heq ↦ hl (by ext; dsimp [l₀]; omega)]
      · simp
  · simp only [Matrix.diagonal_apply_ne _ hjk, zero_add, Matrix.mul_apply, antiDiagPairMatrix,
      Matrix.of_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases h1 : j.1 + l.1 = m
    · simp [h1, show l.1 + k.1 ≠ m from fun h2 ↦ hjk (by ext; omega)]
    · simp [h1]

private lemma diagHalfMatrix_mul_antiDiag_add (m : ℕ) :
    diagHalfMatrix m * antiDiagPairMatrix m + antiDiagPairMatrix m * diagHalfMatrix m =
      antiDiagPairMatrix m := by
  ext j k
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)).ne'
  rw [Matrix.add_apply, diagHalfMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [antiDiagPairMatrix, Matrix.of_apply]
  by_cases hsum : j.1 + k.1 = m
  · simp only [hsum, ↓reduceIte]
    have hcast : (j.1 : ℝ) + (k.1 : ℝ) = (m : ℝ) := by exact_mod_cast hsum
    calc ((j.1 : ℝ) / (m : ℝ)) * (Real.sqrt ((j.1 : ℝ) * (k.1 : ℝ)) / (m : ℝ)) +
          (Real.sqrt ((j.1 : ℝ) * (k.1 : ℝ)) / (m : ℝ)) * ((k.1 : ℝ) / (m : ℝ))
        = (((j.1 : ℝ) + (k.1 : ℝ)) / (m : ℝ)) *
            (Real.sqrt ((j.1 : ℝ) * (k.1 : ℝ)) / (m : ℝ)) := by ring
      _ = 1 * (Real.sqrt ((j.1 : ℝ) * (k.1 : ℝ)) / (m : ℝ)) := by rw [hcast, div_self hm_ne]
      _ = Real.sqrt ((j.1 : ℝ) * (k.1 : ℝ)) / (m : ℝ) := one_mul _
  · simp [hsum]

/-- Explicit real symmetric `m × m` projection matrices `P_0, P_1, P_2, P_3` summing to
`discreteAlpha m • 1` (`(2 - 2 / m) I_m`). -/
def fourProjectionMatrix (m : ℕ) (i : Input4) : Matrix (Fin m) (Fin m) ℝ :=
  match i with
  | 0 => diagHalfMatrix m + antiDiagPairMatrix m
  | 1 => diagHalfMatrix m - antiDiagPairMatrix m
  | 2 => (diagHalfMatrix m + antiDiagPairMatrix m).submatrix (finRevPerm m) (finRevPerm m)
  | 3 => (diagHalfMatrix m - antiDiagPairMatrix m).submatrix (finRevPerm m) (finRevPerm m)

theorem fourProjectionMatrix_def (m : ℕ) (i : Input4) :
    fourProjectionMatrix m i =
      match i with
      | 0 => Matrix.of fun j k : Fin m ↦ (if j = k then (j.1 : ℝ) / (m : ℝ) else 0) +
          (if j.1 + k.1 = m then Real.sqrt ((j.1 : ℝ) * (k.1 : ℝ)) / (m : ℝ) else 0)
      | 1 => Matrix.of fun j k : Fin m ↦ (if j = k then (j.1 : ℝ) / (m : ℝ) else 0) -
          (if j.1 + k.1 = m then Real.sqrt ((j.1 : ℝ) * (k.1 : ℝ)) / (m : ℝ) else 0)
      | 2 => (fourProjectionMatrix m 0).submatrix
          (fun j : Fin m ↦ ⟨m - 1 - j.1, by omega⟩) (fun j : Fin m ↦ ⟨m - 1 - j.1, by omega⟩)
      | 3 => (fourProjectionMatrix m 1).submatrix
          (fun j : Fin m ↦ ⟨m - 1 - j.1, by omega⟩) (fun j : Fin m ↦ ⟨m - 1 - j.1, by omega⟩) := by
  fin_cases i <;> ext j k <;>
    simp [fourProjectionMatrix, diagHalfMatrix, antiDiagPairMatrix, finRevPerm,
      Matrix.diagonal_apply]

@[simp]
theorem fourProjectionMatrix_zero_apply (m : ℕ) (j k : Fin m) :
    fourProjectionMatrix m 0 j k = (if j = k then (j.1 : ℝ) / (m : ℝ) else 0) +
      (if j.1 + k.1 = m then Real.sqrt ((j.1 : ℝ) * (k.1 : ℝ)) / (m : ℝ) else 0) := by
  simp [fourProjectionMatrix, diagHalfMatrix, antiDiagPairMatrix, Matrix.diagonal_apply]

@[simp]
theorem fourProjectionMatrix_one_apply (m : ℕ) (j k : Fin m) :
    fourProjectionMatrix m 1 j k = (if j = k then (j.1 : ℝ) / (m : ℝ) else 0) -
      (if j.1 + k.1 = m then Real.sqrt ((j.1 : ℝ) * (k.1 : ℝ)) / (m : ℝ) else 0) := by
  simp [fourProjectionMatrix, diagHalfMatrix, antiDiagPairMatrix, Matrix.diagonal_apply]

@[simp]
theorem fourProjectionMatrix_two_apply (m : ℕ) (j k : Fin m) :
    fourProjectionMatrix m 2 j k =
      fourProjectionMatrix m 0 ⟨m - 1 - j.1, by omega⟩ ⟨m - 1 - k.1, by omega⟩ := by rfl

@[simp]
theorem fourProjectionMatrix_three_apply (m : ℕ) (j k : Fin m) :
    fourProjectionMatrix m 3 j k =
      fourProjectionMatrix m 1 ⟨m - 1 - j.1, by omega⟩ ⟨m - 1 - k.1, by omega⟩ := by rfl

theorem isSymm_fourProjectionMatrix (m : ℕ) (i : Input4) :
    (fourProjectionMatrix m i).IsSymm := by
  have h0 : (diagHalfMatrix m + antiDiagPairMatrix m).IsSymm :=
    (Matrix.isSymm_diagonal _).add (isSymm_antiDiagPairMatrix m)
  have h1 : (diagHalfMatrix m - antiDiagPairMatrix m).IsSymm :=
    (Matrix.isSymm_diagonal _).sub (isSymm_antiDiagPairMatrix m)
  fin_cases i
  · exact h0
  · exact h1
  · exact h0.submatrix _
  · exact h1.submatrix _

@[simp]
theorem mul_self_fourProjectionMatrix (m : ℕ) (i : Input4) :
    fourProjectionMatrix m i * fourProjectionMatrix m i = fourProjectionMatrix m i := by
  have hsq := sq_diagHalfMatrix_add_sq_antiDiagPairMatrix m
  have hcross := diagHalfMatrix_mul_antiDiag_add m
  have h0 : (diagHalfMatrix m + antiDiagPairMatrix m) *
      (diagHalfMatrix m + antiDiagPairMatrix m) = diagHalfMatrix m + antiDiagPairMatrix m := by
    rw [show (diagHalfMatrix m + antiDiagPairMatrix m) * (diagHalfMatrix m + antiDiagPairMatrix m) =
      (diagHalfMatrix m * diagHalfMatrix m + antiDiagPairMatrix m * antiDiagPairMatrix m) +
      (diagHalfMatrix m * antiDiagPairMatrix m + antiDiagPairMatrix m * diagHalfMatrix m) by
      noncomm_ring, hsq, hcross]
  have h1 : (diagHalfMatrix m - antiDiagPairMatrix m) *
      (diagHalfMatrix m - antiDiagPairMatrix m) = diagHalfMatrix m - antiDiagPairMatrix m := by
    rw [show (diagHalfMatrix m - antiDiagPairMatrix m) * (diagHalfMatrix m - antiDiagPairMatrix m) =
      (diagHalfMatrix m * diagHalfMatrix m + antiDiagPairMatrix m * antiDiagPairMatrix m) -
      (diagHalfMatrix m * antiDiagPairMatrix m + antiDiagPairMatrix m * diagHalfMatrix m) by
      noncomm_ring, hsq, hcross]
  fin_cases i
  · exact h0
  · exact h1
  · dsimp only [Fin.isValue, fourProjectionMatrix]
    rw [Matrix.submatrix_mul_equiv _ _ _ (finRevPerm m) _, h0]
  · dsimp only [Fin.isValue, fourProjectionMatrix]
    rw [Matrix.submatrix_mul_equiv _ _ _ (finRevPerm m) _, h1]

@[simp]
theorem sum_fourProjectionMatrix (m : ℕ) :
    ∑ i : Input4, fourProjectionMatrix m i =
      discreteAlpha m • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext j k
  have hj_lt : j.1 < m := j.2
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj_lt)).ne'
  rw [Fin.sum_univ_four]
  simp only [fourProjectionMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.submatrix_apply,
    diagHalfMatrix, Matrix.smul_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one, finRevPerm,
      Equiv.coe_fn_mk, discreteAlpha_def]
    have hrev_cast : ((m - 1 - j.1 : ℕ) : ℝ) = (m : ℝ) - 1 - (j.1 : ℝ) := by
      rw [Nat.cast_sub (by omega : j.1 ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hrev_cast]; field_simp [hm_ne]; ring
  · have hrev_ne : finRevPerm m j ≠ finRevPerm m k := (finRevPerm m).injective.ne hjk
    simp only [Matrix.diagonal_apply_ne _ hjk, Matrix.diagonal_apply_ne _ hrev_ne,
      Matrix.one_apply_ne hjk, mul_zero]; ring

theorem isSymm_map_ofReal_fourProjectionMatrix (m : ℕ) (i : Input4) :
    ((fourProjectionMatrix m i).map Complex.ofReal).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, Matrix.map_apply]
  exact congrArg Complex.ofReal ((isSymm_fourProjectionMatrix m i).apply j k)

@[simp]
theorem transpose_map_ofReal_fourProjectionMatrix (m : ℕ) (i : Input4) :
    ((fourProjectionMatrix m i).map Complex.ofReal)ᵀ =
      (fourProjectionMatrix m i).map Complex.ofReal :=
  isSymm_map_ofReal_fourProjectionMatrix m i

theorem isHermitian_map_ofReal_fourProjectionMatrix (m : ℕ) (i : Input4) :
    ((fourProjectionMatrix m i).map Complex.ofReal).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal ((isSymm_fourProjectionMatrix m i).apply j k)

private def realMatCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  (Matrix.toEuclideanLin (M.map (Complex.ofRealHom : ℝ →+* ℂ))).toContinuousLinearMap

private lemma realMatCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : EuclideanSpace ℂ ι) (j : ι) :
    realMatCLM M v j = ∑ k : ι, (M j k : ℂ) * v k := by
  simp [realMatCLM, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma realMatCLM_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℝ) :
    realMatCLM (M * N) = realMatCLM M * realMatCLM N := by
  ext v j
  simp only [realMatCLM_apply, mul_apply_eq_comp, Matrix.mul_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma star_realMatCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    star (realMatCLM M) = realMatCLM Mᵀ := by
  change ContinuousLinearMap.adjoint (realMatCLM M) = realMatCLM Mᵀ
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  simp only [PiLp.inner_apply, realMatCLM_apply, Matrix.transpose_apply, RCLike.inner_apply]
  calc ∑ j : ι, y j * star (∑ k : ι, (M k j : ℂ) * x k)
      = ∑ j : ι, ∑ k : ι, y j * ((M k j : ℂ) * star (x k)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [star_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by
              rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    _ = ∑ k : ι, (∑ j : ι, (M k j : ℂ) * y j) * star (x k) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_single_realMatCLM_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (j k : ι) :
    ⟪PiLp.single 2 j (1 : ℂ), realMatCLM M (PiLp.single 2 k (1 : ℂ))⟫_ℂ = (M j k : ℂ) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j]
  · simp [realMatCLM_apply, mul_ite]
  · intro l _ hlj; simp [hlj]
  · simp

/-- The four explicit orthogonal projections on `EuclideanSpace ℂ (Fin m)` induced by the real
symmetric matrices `fourProjectionMatrix m i`. -/
def fourProjectionsFin (m : ℕ) (i : Input4) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  realMatCLM (fourProjectionMatrix m i)

theorem fourProjectionsFin_def (m : ℕ) (i : Input4) :
    fourProjectionsFin m i =
      (Matrix.toEuclideanLin
        ((fourProjectionMatrix m i).map (Complex.ofRealHom : ℝ →+* ℂ))).toContinuousLinearMap :=
  by rfl

@[simp]
theorem fourProjectionsFin_apply (m : ℕ) (i : Input4) (v : EuclideanSpace ℂ (Fin m)) (j : Fin m) :
    fourProjectionsFin m i v j = ∑ k : Fin m, (fourProjectionMatrix m i j k : ℂ) * v k :=
  realMatCLM_apply (fourProjectionMatrix m i) v j

@[simp]
theorem inner_single_fourProjectionsFin_single (m : ℕ) (i : Input4) (j k : Fin m) :
    ⟪PiLp.single 2 j (1 : ℂ), fourProjectionsFin m i (PiLp.single 2 k (1 : ℂ))⟫_ℂ =
      (fourProjectionMatrix m i j k : ℂ) :=
  inner_single_realMatCLM_single (fourProjectionMatrix m i) j k

@[simp]
theorem finTrace_fourProjectionsFin (m : ℕ) (i : Input4) :
    finTrace (fourProjectionsFin m i) = ((Matrix.trace (fourProjectionMatrix m i) : ℝ) : ℂ) := by
  simp [finTrace_def, Matrix.trace]

theorem finTrace_fourProjectionsFin_mul (m : ℕ) (i j : Input4) :
    finTrace (fourProjectionsFin m i * fourProjectionsFin m j) =
      ((Matrix.trace (fourProjectionMatrix m i * fourProjectionMatrix m j) : ℝ) : ℂ) := by
  have hmul : fourProjectionsFin m i * fourProjectionsFin m j =
      realMatCLM (fourProjectionMatrix m i * fourProjectionMatrix m j) :=
    (realMatCLM_mul _ _).symm
  rw [hmul, finTrace_def]
  simp [inner_single_realMatCLM_single, Matrix.trace]

theorem isStarProjection_fourProjectionsFin (m : ℕ) (i : Input4) :
    IsStarProjection (fourProjectionsFin m i) := by
  rw [isStarProjection_iff, fourProjectionsFin]
  exact ⟨by rw [IsIdempotentElem, ← realMatCLM_mul, mul_self_fourProjectionMatrix],
    by rw [IsSelfAdjoint, star_realMatCLM, (isSymm_fourProjectionMatrix m i).eq]⟩

@[simp]
theorem sum_fourProjectionsFin (m : ℕ) :
    ∑ i : Input4, fourProjectionsFin m i =
      (discreteAlpha m : ℂ) •
        (1 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) := by
  ext v j
  have hsum_entry : ∀ k : Fin m,
      (∑ i : Input4, (fourProjectionMatrix m i j k : ℂ)) =
        (discreteAlpha m : ℂ) * (if j = k then 1 else 0) := fun k ↦ by
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ (M j k : ℂ))
      (sum_fourProjectionMatrix m)
    simpa [Matrix.sum_apply, Matrix.one_apply, apply_ite Complex.ofReal] using h
  simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply, fourProjectionsFin_apply, smul_apply,
    one_apply_eq_self, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  calc ∑ k : Fin m, ∑ i : Input4, (fourProjectionMatrix m i j k : ℂ) * v k
      = ∑ k : Fin m, ((discreteAlpha m : ℂ) * (if j = k then 1 else 0)) * v k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul, hsum_entry k]
    _ = (discreteAlpha m : ℂ) * v j := by simp [ite_mul]

private lemma nontrivial_euclideanSpace_fin {m : ℕ} (hm : 1 ≤ m) :
    Nontrivial (EuclideanSpace ℂ (Fin m)) := by
  let i₀ : Fin m := ⟨0, by omega⟩
  refine ⟨⟨PiLp.single 2 i₀ (1 : ℂ), 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin m) ↦ v i₀) h
  simp [i₀] at h1

/-- For every integer `m ≥ 3`, `EuclideanSpace ℂ (Fin m)` is nontrivial, `discreteAlpha m ∈ (1, 2)`,
and `fourProjectionMatrix m` / `fourProjectionsFin m` yield four real symmetric orthogonal
projections on `ℂ^m` summing to `(2 - 2 / m) • 1`. -/
theorem exists_four_real_projections_fin {m : ℕ} (hm : 3 ≤ m) :
    Nontrivial (EuclideanSpace ℂ (Fin m)) ∧
    discreteAlpha m ∈ Set.Ioo (1 : ℝ) 2 ∧
    (∀ i, (fourProjectionMatrix m i).IsSymm) ∧
    (∀ i, fourProjectionMatrix m i * fourProjectionMatrix m i = fourProjectionMatrix m i) ∧
    (∀ i, IsStarProjection (fourProjectionsFin m i)) ∧
    ∑ i : Input4, fourProjectionsFin m i =
      (discreteAlpha m : ℂ) •
        (1 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
  ⟨nontrivial_euclideanSpace_fin (by omega), discreteAlpha_mem_Ioo hm,
    isSymm_fourProjectionMatrix m, mul_self_fourProjectionMatrix m,
    isStarProjection_fourProjectionsFin m, sum_fourProjectionsFin m⟩

end Construction

/-! ### 4. Complete KRS Scalar-Sum Classification -/

section KRSClassification

/-- The Kruglyak–Rabanovich–Samoĭlenko (KRS) allowed scalar-sum parameter set
`Σ_4 = {0, 1, 2, 3, 4} ∪ {2 ± 2 / m : m ≥ 3}` for four orthogonal projections on a nonzero complex
Hilbert space. -/
def krsParameterSet : Set ℝ :=
  ({0, 1, 2, 3, 4} : Set ℝ) ∪
    {α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ (α = discreteAlpha m ∨ α = 4 - discreteAlpha m)}

theorem krsParameterSet_def :
    krsParameterSet =
      ({0, 1, 2, 3, 4} : Set ℝ) ∪
        {α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ (α = discreteAlpha m ∨ α = 4 - discreteAlpha m)} := by rfl

@[simp, grind =]
theorem mem_krsParameterSet_iff {α : ℝ} :
    α ∈ krsParameterSet ↔
      (α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 ∨ α = 4) ∨
        ∃ m : ℕ, 3 ≤ m ∧ (α = discreteAlpha m ∨ α = 4 - discreteAlpha m) := by
  simp [krsParameterSet]

theorem four_sub_discreteAlpha (m : ℕ) :
    4 - discreteAlpha m = 2 + 2 / (m : ℝ) := by rw [discreteAlpha_def]; ring

private lemma inner_isStarProjection_re_eq_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) (v : H) :
    (⟪v, Q v⟫_ℂ).re = ‖Q v‖ ^ 2 := by
  have heq : ⟪v, Q v⟫_ℂ = ((‖Q v‖ : ℂ) ^ 2) := by
    calc ⟪v, Q v⟫_ℂ
        = ⟪v, (Q * Q) v⟫_ℂ := by rw [hQ.isIdempotentElem.eq]
      _ = ⟪Q.adjoint v, Q v⟫_ℂ := (Q.adjoint_inner_left (Q v) v).symm
      _ = ⟪Q v, Q v⟫_ℂ := by rw [hQ.isSelfAdjoint.adjoint_eq]
      _ = ((‖Q v‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K (Q v)
  rw [heq, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma sum_one_sub_four_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : Input4 → H →L[ℂ] H) {α : ℝ}
    (hsum : ∑ i : Input4, P i = (α : ℂ) • (1 : H →L[ℂ] H)) :
    ∑ i : Input4, ((1 : H →L[ℂ] H) - P i) = ((4 - α : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have h4 : ∑ _ : Input4, (1 : H →L[ℂ] H) = (4 : ℂ) • (1 : H →L[ℂ] H) := by
    rw [Fin.sum_univ_four]; ext x
    simp only [add_apply, smul_apply, one_apply_eq_self]
    module
  rw [Finset.sum_sub_distrib, h4, hsum, Complex.ofReal_sub, Complex.ofReal_ofNat, sub_smul]

private lemma eq_zero_of_sum_four_projections_lt_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (P : Input4 → H →L[ℂ] H) {α : ℝ}
    (hP : ∀ i, IsStarProjection (P i))
    (hsum : ∑ i : Input4, P i = (α : ℂ) • (1 : H →L[ℂ] H))
    (hα : α < 1) : α = 0 := by
  have hunit : ∀ {x : H}, x ≠ 0 → ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := fun {x} hx ↦ by
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hsum_norm : ∀ v : H, ‖v‖ = 1 → ∑ i : Input4, ‖P i v‖ ^ 2 = α := fun v hv ↦ by
    have h1 : (⟪v, (∑ i : Input4, P i) v⟫_ℂ).re = α := by
      rw [hsum, smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
      simp
    rw [sum_apply, inner_sum, Complex.re_sum] at h1; rw [← h1]
    exact Finset.sum_congr rfl fun i _ ↦ (inner_isStarProjection_re_eq_norm_sq (hP i) v).symm
  have hall_zero : ∀ i x, P i x = 0 := fun i x ↦ by
    by_contra hx
    let v : H := ((‖P i x‖⁻¹ : ℝ) : ℂ) • P i x
    have hv_norm : ‖v‖ = 1 := hunit hx
    have hPw : P i (P i x) = P i x := by
      change (P i * P i) x = P i x; rw [(hP i).isIdempotentElem.eq]
    have hPv : P i v = v := by
      change P i (((‖P i x‖⁻¹ : ℝ) : ℂ) • P i x) = v; rw [ContinuousLinearMap.map_smul, hPw]
    have hle : (1 : ℝ) ≤ ∑ j : Input4, ‖P j v‖ ^ 2 := by
      rw [show (1 : ℝ) = ‖P i v‖ ^ 2 by rw [hPv, hv_norm, one_pow]]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖P j v‖) (Finset.mem_univ i)
    linarith [hsum_norm v hv_norm]
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have h0 := hsum_norm (((‖u‖⁻¹ : ℝ) : ℂ) • u) (hunit hu)
  simp [hall_zero] at h0
  exact h0.symm

/-- Universe-polymorphic necessity half of the KRS classification: if four orthogonal projections on
a nonzero complex Hilbert space satisfy `∑ i, P i = α • 1`, then `α ∈ krsParameterSet`. -/
theorem mem_krsParameterSet_of_sum_four_projections
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (P : Input4 → H →L[ℂ] H) {α : ℝ}
    (hP : ∀ i, IsStarProjection (P i))
    (hsum : ∑ i : Input4, P i = (α : ℂ) • (1 : H →L[ℂ] H)) :
    α ∈ krsParameterSet := by
  rw [mem_krsParameterSet_iff]
  let Q : Input4 → H →L[ℂ] H := fun i ↦ 1 - P i
  have hQ : ∀ i, IsStarProjection (Q i) := fun i ↦ (hP i).one_sub
  have hQ_sum := sum_one_sub_four_eq P hsum
  rcases lt_trichotomy α 1 with hlt1 | rfl | hgt1
  · exact Or.inl (Or.inl (eq_zero_of_sum_four_projections_lt_one P hP hsum hlt1))
  · exact Or.inl (Or.inr (Or.inl rfl))
  · rcases lt_trichotomy α 2 with hlt2 | rfl | hgt2
    · obtain ⟨m, hm, rfl⟩ := exists_discreteAlpha_of_sum_four_projections P hP hsum ⟨hgt1, hlt2⟩
      exact Or.inr ⟨m, hm, Or.inl rfl⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · rcases lt_trichotomy α 3 with hlt3 | rfl | hgt3
      · obtain ⟨m, hm, hm_eq⟩ :=
          exists_discreteAlpha_of_sum_four_projections Q hQ hQ_sum ⟨by linarith, by linarith⟩
        exact Or.inr ⟨m, hm, Or.inr (by linarith)⟩
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · have h4 := eq_zero_of_sum_four_projections_lt_one Q hQ hQ_sum (by linarith)
        exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))

/-- **KRS four-projection scalar-sum classification.** There exist four orthogonal projections
`P_0, P_1, P_2, P_3` on a nonzero complex Hilbert space `H` satisfying `∑ i, P_i = α • 1` if and
only if `α ∈ krsParameterSet` (`{0, 1, 2, 3, 4} ∪ {2 ± 2 / m : m ≥ 3}`). -/
theorem exists_four_projections_sum_eq_iff (α : ℝ) :
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (P : Input4 → H →L[ℂ] H),
      (∀ i, IsStarProjection (P i)) ∧
      ∑ i : Input4, P i = (α : ℂ) • (1 : H →L[ℂ] H)) ↔
      α ∈ krsParameterSet := by
  constructor
  · rintro ⟨H, _, _, _, _, P, hP, hsum⟩
    exact mem_krsParameterSet_of_sum_four_projections P hP hsum
  · rw [mem_krsParameterSet_iff]
    let H₁ : Type := EuclideanSpace ℂ (Fin 1)
    have hnt₁ : Nontrivial H₁ := nontrivial_euclideanSpace_fin le_rfl
    have hfin5 : ∀ k : ℕ, k ≤ 4 →
        ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
          (_ : Nontrivial H) (P : Input4 → H →L[ℂ] H),
          (∀ i, IsStarProjection (P i)) ∧
          ∑ i : Input4, P i = ((k : ℕ) : ℂ) • (1 : H →L[ℂ] H) := fun k hk ↦ by
      refine ⟨H₁, inferInstance, inferInstance, inferInstance, hnt₁,
        fun i ↦ if i.1 < k then 1 else 0, fun i ↦ ?_, ?_⟩
      · dsimp only; split_ifs
        · exact @IsStarProjection.one (H₁ →L[ℂ] H₁) _ _
        · exact @IsStarProjection.zero (H₁ →L[ℂ] H₁) _ _
      · rw [Fin.sum_univ_four]
        refine ContinuousLinearMap.ext fun x ↦ ?_
        interval_cases k <;> simp <;> module
    rintro ((rfl | rfl | rfl | rfl | rfl) | ⟨m, hm, rfl | rfl⟩)
    · simpa using hfin5 0 (by omega)
    · simpa using hfin5 1 (by omega)
    · simpa using hfin5 2 (by omega)
    · simpa using hfin5 3 (by omega)
    · simpa using hfin5 4 (by omega)
    · exact ⟨EuclideanSpace ℂ (Fin m), inferInstance, inferInstance, inferInstance,
        nontrivial_euclideanSpace_fin (by omega), fourProjectionsFin m,
        isStarProjection_fourProjectionsFin m, sum_fourProjectionsFin m⟩
    · exact ⟨EuclideanSpace ℂ (Fin m), inferInstance, inferInstance, inferInstance,
        nontrivial_euclideanSpace_fin (by omega), fun i ↦ 1 - fourProjectionsFin m i,
        fun i ↦ (isStarProjection_fourProjectionsFin m i).one_sub,
        sum_one_sub_four_eq (fourProjectionsFin m) (sum_fourProjectionsFin m)⟩

end KRSClassification

end Papers.arxiv_2609_18865
