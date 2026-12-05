module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Townsend, Christopher Wang, "Oblivious
   Subspace Injection Is Not Enough for Relative Error", arXiv:2604.10215 (v2),
   https://arxiv.org/abs/2604.10215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10215.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Probability.ProbabilityMassFunction.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Weak Oblivious Subspace Embeddings from OSI and Sharpness

This module formalizes Section 2 of Townsend and Wang (`arXiv:2604.10215v2`), quantifying the
precise gap between Euclidean oblivious subspace injections (`IsOSI`) and two-sided Euclidean
oblivious subspace embeddings (`IsOSE`):

1. **Proposition 2.1 (`isOSE_of_isOSI`)**: Every `(s, α, ρ)`-OSI is an
   `(s, α, α + s (1 - α + α ρ) / τ, ρ + τ)`-OSE for every `0 < τ < 1 - ρ`, obtained by applying
   Markov's inequality to the shifted subspace Gram trace `tr(Uᵀ Ω Ωᵀ U) - α s`.
2. **Proposition 2.2 (`exists_isOSI_sharp_upper_distortion`)**: When `ρ = 0`, the excess upper
   distortion scaling `s (1 - α) / q` is sharp: for any `s ≥ 1`, `α ∈ (0, 1)`, and `q ∈ (0, 1)`,
   there exists an `(s, α, 0)`-OSI `Ω` whose squared operator norm equals `α + s (1 - α) / q`
   with probability `q` (and never exceeds it).

## Main declarations

- `isOSE_of_isOSI`: Proposition 2.1 (`prop:osi-markov-ose`).
- `exists_isOSI_sharp_upper_distortion`: Proposition 2.2 (`prop:osi-markov-sharp`).

## Source correspondence

- `OSI.tex` (`arXiv:2604.10215v2`):
  - Section 2, Proposition 2.1 (`\label{prop:osi-markov-ose}`): `isOSE_of_isOSI`.
  - Section 2, Proposition 2.2 (`\label{prop:osi-markov-sharp}`):
    `exists_isOSI_sharp_upper_distortion`.
-/

public section

namespace Papers.arxiv_2604_10215

open MeasureTheory
open scoped InnerProductSpace ENNReal Matrix

/-! ### 1. Elementary Gram Matrix and PSD Trace Bounds -/

section GramBounds

private lemma exists_orthonormalCols_basis {n s : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hV : Module.finrank ℝ V = s) :
    ∃ U : Matrix (Fin n) (Fin s) ℝ,
      Uᵀ * U = 1 ∧
      (∀ y : EuclideanSpace ℝ (Fin s), U.toEuclideanLin y ∈ V) ∧
      (∀ y : EuclideanSpace ℝ (Fin s), ‖U.toEuclideanLin y‖ = ‖y‖) ∧
      (∀ x ∈ V, ∃ y : EuclideanSpace ℝ (Fin s), U.toEuclideanLin y = x) := by
  let e : OrthonormalBasis (Fin s) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  let U : Matrix (Fin n) (Fin s) ℝ :=
    Matrix.of fun i r ↦ (e r : EuclideanSpace ℝ (Fin n)).ofLp i
  have hU_ortho : Uᵀ * U = 1 := by
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ⟪e r₁, e r₂⟫_ℝ = ∑ i : Fin n, U i r₁ * U i r₂ := by
      rw [Submodule.coe_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [U, mul_comm]
    simp only [Matrix.transpose_apply]
    rw [← hinner, orthonormal_iff_ite.mp e.orthonormal]
  have hU_apply (y : EuclideanSpace ℝ (Fin s)) :
      U.toEuclideanLin y = ∑ r : Fin s, y.ofLp r • (e r : EuclideanSpace ℝ (Fin n)) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [U, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.sum_apply, mul_comm]
  have hU_mem (y : EuclideanSpace ℝ (Fin s)) : U.toEuclideanLin y ∈ V := by
    rw [hU_apply]
    exact Submodule.sum_mem V fun r _ ↦ V.smul_mem _ (e r).2
  have hU_norm (y : EuclideanSpace ℝ (Fin s)) : ‖U.toEuclideanLin y‖ = ‖y‖ := by
    have hsq1 : ‖U.toEuclideanLin y‖ ^ 2 = ∑ r : Fin s, y.ofLp r ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hU_apply, sum_inner]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single r]
      · rw [real_inner_smul_left, real_inner_smul_right, ← Submodule.coe_inner,
          real_inner_self_eq_norm_sq, e.orthonormal.1 r]; ring
      · intro r' _ hr'
        rw [real_inner_smul_left, real_inner_smul_right, ← Submodule.coe_inner,
          orthonormal_iff_ite.mp e.orthonormal,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hr' h.symm))]; ring
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
    have hsq2 : ‖y‖ ^ 2 = ∑ r : Fin s, y.ofLp r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hsq : ‖U.toEuclideanLin y‖ ^ 2 = ‖y‖ ^ 2 := hsq1.trans hsq2.symm
    nlinarith [norm_nonneg (U.toEuclideanLin y), norm_nonneg y]
  have hU_surj : ∀ x ∈ V, ∃ y : EuclideanSpace ℝ (Fin s), U.toEuclideanLin y = x := by
    intro x hx
    refine ⟨WithLp.toLp 2 (fun r ↦ e.repr ⟨x, hx⟩ r), ?_⟩
    rw [hU_apply]
    have hrepr : (⟨x, hx⟩ : V) = ∑ r : Fin s, e.repr ⟨x, hx⟩ r • e r :=
      (e.sum_repr ⟨x, hx⟩).symm
    simpa using congrArg Subtype.val hrepr.symm
  exact ⟨U, hU_ortho, hU_mem, hU_norm, hU_surj⟩

private lemma norm_sq_transpose_toEuclideanLin_eq_dotProduct {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Mᵀ.toEuclideanLin v‖ ^ 2 = dotProduct v.ofLp ((M * Mᵀ) *ᵥ v.ofLp) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_gram_mulVec {n k s : ℕ} (M : Matrix (Fin n) (Fin k) ℝ)
    (U : Matrix (Fin n) (Fin s) ℝ) (y : EuclideanSpace ℝ (Fin s)) :
    dotProduct y.ofLp ((Uᵀ * (M * Mᵀ) * U) *ᵥ y.ofLp) =
      ‖Mᵀ.toEuclideanLin (U.toEuclideanLin y)‖ ^ 2 := by
  rw [norm_sq_transpose_toEuclideanLin_eq_dotProduct]
  have hUy : (U.toEuclideanLin y).ofLp = U *ᵥ y.ofLp := rfl
  rw [hUy, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ by ring

private lemma gram_isSymm {n k s : ℕ} (M : Matrix (Fin n) (Fin k) ℝ)
    (U : Matrix (Fin n) (Fin s) ℝ) : (Uᵀ * (M * Mᵀ) * U).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, ← Matrix.mul_assoc]

private lemma psd_diag_nonneg {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hpsd : ∀ w : Fin s → ℝ, 0 ≤ dotProduct w (H *ᵥ w)) (r : Fin s) : 0 ≤ H r r := by
  have h := hpsd (Pi.single r 1)
  have hval : dotProduct (Pi.single r (1 : ℝ)) (H *ᵥ Pi.single r 1) = H r r := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  linarith

private lemma psd_quad_expand {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hSymm : H.IsSymm)
    (i j : Fin s) (t : ℝ) :
    dotProduct (t • Pi.single i 1 + Pi.single j 1)
      (H *ᵥ (t • Pi.single i 1 + Pi.single j 1)) =
      t ^ 2 * H i i + 2 * t * H i j + H j j := by
  have hji : H j i = H i j := hSymm.apply i j
  have hsingle (a b : Fin s) :
      dotProduct (Pi.single a (1 : ℝ)) (H *ᵥ Pi.single b 1) = H a b := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    hsingle, hsingle, hsingle, hsingle, hji]
  simp only [smul_eq_mul]
  ring

private lemma psd_offDiag_sq_le {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hSymm : H.IsSymm)
    (hpsd : ∀ w : Fin s → ℝ, 0 ≤ dotProduct w (H *ᵥ w)) (i j : Fin s) :
    (H i j) ^ 2 ≤ H i i * H j j := by
  have hii : 0 ≤ H i i := psd_diag_nonneg hpsd i
  have hjj : 0 ≤ H j j := psd_diag_nonneg hpsd j
  rcases eq_or_lt_of_le hii with hii0 | hii_pos
  · by_cases hij : H i j = 0
    · simp [hij, ← hii0]
    · exfalso
      have h := hpsd ((-(H j j + 1) / (2 * H i j)) • Pi.single i 1 + Pi.single j 1)
      rw [psd_quad_expand hSymm, ← hii0] at h
      have hcancel : 2 * (-(H j j + 1) / (2 * H i j)) * H i j = -(H j j + 1) := by
        field_simp [hij]
      linarith
  · have h := hpsd ((-H i j / H i i) • Pi.single i 1 + Pi.single j 1)
    rw [psd_quad_expand hSymm] at h
    have hmul : 0 ≤ H i i * ((-H i j / H i i) ^ 2 * H i i + 2 * (-H i j / H i i) * H i j + H j j) :=
      mul_nonneg hii_pos.le h
    have hident :
        H i i * ((-H i j / H i i) ^ 2 * H i i + 2 * (-H i j / H i i) * H i j + H j j) =
          H i i * H j j - (H i j) ^ 2 := by
      field_simp [hii_pos.ne']
      ring
    linarith

private lemma psd_dotProduct_le_sq_mul_trace {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hSymm : H.IsSymm) (hpsd : ∀ w : Fin s → ℝ, 0 ≤ dotProduct w (H *ᵥ w)) (y : Fin s → ℝ) :
    dotProduct y (H *ᵥ y) ≤ (∑ r : Fin s, y r ^ 2) * Matrix.trace H := by
  have hdiag : ∀ r : Fin s, 0 ≤ H r r := psd_diag_nonneg hpsd
  have habs : ∀ i j : Fin s, |H i j| ≤ Real.sqrt (H i i) * Real.sqrt (H j j) := by
    intro i j
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hdiag i)]
    exact Real.sqrt_le_sqrt (psd_offDiag_sq_le hSymm hpsd i j)
  have hstep1 : dotProduct y (H *ᵥ y) ≤
      ∑ i : Fin s, ∑ j : Fin s, (|y i| * Real.sqrt (H i i)) * (|y j| * Real.sqrt (H j j)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hle1 : y i * (H i j * y j) ≤ |y i * (H i j * y j)| := le_abs_self _
    rw [abs_mul, abs_mul] at hle1
    have hle2 : |y i| * (|H i j| * |y j|) ≤
        |y i| * (Real.sqrt (H i i) * Real.sqrt (H j j) * |y j|) := by
      gcongr
      exact habs i j
    linarith
  have hfact :
      (∑ i : Fin s, ∑ j : Fin s, (|y i| * Real.sqrt (H i i)) * (|y j| * Real.sqrt (H j j))) =
        (∑ r : Fin s, |y r| * Real.sqrt (H r r)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun r : Fin s ↦ |y r|) (fun r : Fin s ↦ Real.sqrt (H r r))
  have hsq_eq : (∑ r : Fin s, |y r| ^ 2) * (∑ r : Fin s, Real.sqrt (H r r) ^ 2) =
      (∑ r : Fin s, y r ^ 2) * Matrix.trace H := by
    change (∑ r : Fin s, |y r| ^ 2) * (∑ r : Fin s, Real.sqrt (H r r) ^ 2) =
      (∑ r : Fin s, y r ^ 2) * ∑ r : Fin s, H r r
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ sq_abs (y r)
    · refine Finset.sum_congr rfl fun r _ ↦ Real.sq_sqrt (hdiag r)
  linarith

end GramBounds

/-! ### 2. Proposition 2.1: Weak OSE from OSI via Markov's Inequality -/

section Proposition2_1

private lemma integrable_finset_sum_aux {X ι : Type*} [MeasurableSpace X] {P : Measure X}
    (S : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ S, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ S, f i ω) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : Integrable (fun ω ↦ f a ω + ∑ i ∈ s, f i ω) P := h1.add h2
    simpa [Finset.sum_insert ha] using hadd

private lemma integral_finset_sum_aux {X ι : Type*} [MeasurableSpace X] {P : Measure X}
    (S : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ S, Integrable (f i) P) :
    (∫ ω, (∑ i ∈ S, f i ω) ∂P) = ∑ i ∈ S, ∫ ω, f i ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma gram_trace_nonneg {n k s : ℕ} (M : Matrix (Fin n) (Fin k) ℝ)
    (U : Matrix (Fin n) (Fin s) ℝ) :
    0 ≤ Matrix.trace (Uᵀ * (M * Mᵀ) * U) := by
  change 0 ≤ ∑ r : Fin s, (Uᵀ * (M * Mᵀ) * U) r r
  refine Finset.sum_nonneg fun r _ ↦ ?_
  have h := dotProduct_gram_mulVec M U (WithLp.toLp 2 (Pi.single r 1))
  have hval : dotProduct (WithLp.toLp 2 (Pi.single r (1 : ℝ))).ofLp
      ((Uᵀ * (M * Mᵀ) * U) *ᵥ (WithLp.toLp 2 (Pi.single r 1)).ofLp) =
      (Uᵀ * (M * Mᵀ) * U) r r := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  linarith [sq_nonneg ‖Mᵀ.toEuclideanLin (U.toEuclideanLin (WithLp.toLp 2 (Pi.single r 1)))‖]

private lemma gram_sub_alpha_trace_and_upper {n k s : ℕ} {M : Matrix (Fin n) (Fin k) ℝ}
    {U : Matrix (Fin n) (Fin s) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hU_mem : ∀ y : EuclideanSpace ℝ (Fin s), U.toEuclideanLin y ∈ V)
    (hU_norm : ∀ y : EuclideanSpace ℝ (Fin s), ‖U.toEuclideanLin y‖ = ‖y‖)
    (hU_surj : ∀ x ∈ V, ∃ y : EuclideanSpace ℝ (Fin s), U.toEuclideanLin y = x)
    {α : ℝ} (hlow : ∀ x ∈ V, α * ‖x‖ ^ 2 ≤ ‖Mᵀ.toEuclideanLin x‖ ^ 2) :
    0 ≤ Matrix.trace (Uᵀ * (M * Mᵀ) * U) - α * (s : ℝ) ∧
      ∀ x ∈ V, ‖Mᵀ.toEuclideanLin x‖ ^ 2 ≤
        (α + (Matrix.trace (Uᵀ * (M * Mᵀ) * U) - α * (s : ℝ))) * ‖x‖ ^ 2 := by
  let G : Matrix (Fin s) (Fin s) ℝ := Uᵀ * (M * Mᵀ) * U
  let H : Matrix (Fin s) (Fin s) ℝ := G - α • 1
  have hSymm : H.IsSymm := (gram_isSymm M U).sub (Matrix.isSymm_one.smul α)
  have hquad (y : EuclideanSpace ℝ (Fin s)) : dotProduct y.ofLp (H *ᵥ y.ofLp) =
      ‖Mᵀ.toEuclideanLin (U.toEuclideanLin y)‖ ^ 2 - α * ‖U.toEuclideanLin y‖ ^ 2 := by
    have hH : dotProduct y.ofLp (H *ᵥ y.ofLp) =
        dotProduct y.ofLp (G *ᵥ y.ofLp) - α * dotProduct y.ofLp y.ofLp := by
      simp [H, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct y.ofLp y.ofLp = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hH, ← dotProduct_gram_mulVec M U y, hdot, hU_norm y]
  have hpsd : ∀ w : Fin s → ℝ, 0 ≤ dotProduct w (H *ᵥ w) := fun w ↦ by
    have h := hquad (WithLp.toLp 2 w)
    linarith [hlow (U.toEuclideanLin (WithLp.toLp 2 w)) (hU_mem (WithLp.toLp 2 w))]
  have htrH : Matrix.trace H = Matrix.trace G - α * (s : ℝ) := by
    simp [H, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have htr_nonneg : 0 ≤ Matrix.trace G - α * (s : ℝ) := by
    rw [← htrH]
    exact Finset.sum_nonneg fun r _ ↦ psd_diag_nonneg hpsd r
  refine ⟨htr_nonneg, fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hU_surj x hx
  have hbound := psd_dotProduct_le_sq_mul_trace hSymm hpsd y.ofLp
  have hsum_sq : (∑ r : Fin s, y.ofLp r ^ 2) = ‖U.toEuclideanLin y‖ ^ 2 := by
    rw [hU_norm y, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hquad y, hsum_sq, htrH] at hbound
  nlinarith [sq_nonneg ‖U.toEuclideanLin y‖]

private lemma integrable_and_integral_gram_trace {X : Type*} [MeasurableSpace X] {n k s : ℕ}
    {P : Measure X} {Ω : X → Matrix (Fin n) (Fin k) ℝ}
    (hiso : ∀ i j : Fin n,
      Integrable (fun ω ↦ (Ω ω * (Ω ω).transpose) i j) P ∧
        (∫ ω, (Ω ω * (Ω ω).transpose) i j ∂P) = (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1) :
    Integrable (fun ω ↦ Matrix.trace (Uᵀ * (Ω ω * (Ω ω).transpose) * U)) P ∧
      (∫ ω, Matrix.trace (Uᵀ * (Ω ω * (Ω ω).transpose) * U) ∂P) = (s : ℝ) := by
  have hentry_exp (M : Matrix (Fin n) (Fin n) ℝ) (r : Fin s) :
      (Uᵀ * M * U) r r = ∑ i : Fin n, ∑ j : Fin n, U i r * (M i j * U j r) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hdiag_int (r : Fin s) :
      Integrable (fun ω ↦ (Uᵀ * (Ω ω * (Ω ω).transpose) * U) r r) P := by
    simp_rw [hentry_exp]
    refine integrable_finset_sum_aux Finset.univ fun i _ ↦
      integrable_finset_sum_aux Finset.univ fun j _ ↦ ?_
    exact ((hiso i j).1.mul_const (U j r)).const_mul (U i r)
  have hdiag_val (r : Fin s) :
      (∫ ω, (Uᵀ * (Ω ω * (Ω ω).transpose) * U) r r ∂P) = 1 := by
    simp_rw [hentry_exp]
    rw [integral_finset_sum_aux Finset.univ fun i _ ↦
      integrable_finset_sum_aux Finset.univ fun j _ ↦
        ((hiso i j).1.mul_const (U j r)).const_mul (U i r)]
    have hinner (i : Fin n) :
        (∫ ω, ∑ j : Fin n, U i r * ((Ω ω * (Ω ω).transpose) i j * U j r) ∂P) =
          ∑ j : Fin n, U i r * ((1 : Matrix (Fin n) (Fin n) ℝ) i j * U j r) := by
      rw [integral_finset_sum_aux Finset.univ fun j _ ↦
        ((hiso i j).1.mul_const (U j r)).const_mul (U i r)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_mul_const, (hiso i j).2]
    simp_rw [hinner, ← hentry_exp]
    rw [Matrix.mul_one, hU, Matrix.one_apply_eq]
  refine ⟨integrable_finset_sum_aux Finset.univ fun r _ ↦ hdiag_int r, ?_⟩
  change (∫ ω, ∑ r : Fin s, (Uᵀ * (Ω ω * (Ω ω).transpose) * U) r r ∂P) = (s : ℝ)
  rw [integral_finset_sum_aux Finset.univ fun r _ ↦ hdiag_int r]
  simp [hdiag_val]

/-- **Proposition 2.1 (`prop:osi-markov-ose`).** If `Ω : X → Matrix (Fin n) (Fin k) ℝ` is an
`(s, α, ρ)`-oblivious subspace injection, then for every `0 < τ < 1 - ρ`, `Ω` is an
`(s, α, α + (s : ℝ) * (1 - α + α * ρ) / τ, ρ + τ)`-oblivious subspace embedding. -/
theorem isOSE_of_isOSI {X : Type*} [MeasurableSpace X] {n k s : ℕ} {P : Measure X}
    {Ω : X → Matrix (Fin n) (Fin k) ℝ} {α ρ τ : ℝ}
    (hOSI : IsOSI P Ω s α ρ) (hτ0 : 0 < τ) (hτ1 : τ < 1 - ρ) :
    IsOSE P Ω s α (α + (s : ℝ) * (1 - α + α * ρ) / τ) (ρ + τ) := by
  rw [isOSI_iff] at hOSI
  obtain ⟨hP, hs1, hsn, hk1, hα0, hα1, hρ0, hρ1, hΩ, hiso, hinj⟩ := hOSI
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hnum_nonneg : 0 ≤ 1 - α + α * ρ := by nlinarith
  have hτ_lt_one : τ < 1 := by linarith
  have hβ_ge_one : 1 ≤ α + (s : ℝ) * (1 - α + α * ρ) / τ := by
    have h1 : 1 - α ≤ (1 - α + α * ρ) / τ := by
      rw [le_div_iff₀ hτ0]
      nlinarith
    have h2 : (1 - α + α * ρ) / τ ≤ (s : ℝ) * ((1 - α + α * ρ) / τ) := by
      simpa using mul_le_mul_of_nonneg_right hs_real (div_nonneg hnum_nonneg hτ0.le)
    rw [← mul_div_assoc] at h2
    linarith
  rw [isOSE_iff]
  refine ⟨hP, hs1, hsn, hk1, hα0, hα1, hβ_ge_one, by linarith, by linarith, hΩ, fun V hV ↦ ?_⟩
  obtain ⟨U, hU_ortho, hU_mem, hU_norm, hU_surj⟩ := exists_orthonormalCols_basis V hV
  let trG : X → ℝ := fun ω ↦ Matrix.trace (Uᵀ * (Ω ω * (Ω ω).transpose) * U)
  have ⟨htrG_int, htrG_exp⟩ := integrable_and_integral_gram_trace hiso U hU_ortho
  let E_V : Set X := {ω : X | ∀ x ∈ V, α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2}
  have hE_meas : MeasurableSet E_V := measurableSet_subspaceLowerBound hΩ V α
  let f : X → ℝ := E_V.indicator (fun ω ↦ trG ω - α * (s : ℝ))
  have hf_nonneg : ∀ ω : X, 0 ≤ f ω := by
    intro ω
    by_cases hω : ω ∈ E_V
    · simp only [f, Set.indicator_of_mem hω]
      exact (gram_sub_alpha_trace_and_upper hU_mem hU_norm hU_surj hω).1
    · simp [f, Set.indicator_of_notMem hω]
  have hf_int : Integrable f P := (htrG_int.sub (integrable_const (α * (s : ℝ)))).indicator hE_meas
  let c : ℝ := (s : ℝ) * (1 - α + α * ρ)
  have hc_nonneg : 0 ≤ c := mul_nonneg (Nat.cast_nonneg s) hnum_nonneg
  have hf_le_dom : ∀ ω : X, f ω ≤ trG ω - α * (s : ℝ) * E_V.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ E_V
    · simp [f, Set.indicator_of_mem hω]
    · simp only [f, Set.indicator_of_notMem hω, mul_zero, sub_zero]
      exact gram_trace_nonneg (Ω ω) U
  have hdom_int : Integrable (fun ω ↦ trG ω - α * (s : ℝ) * E_V.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    htrG_int.sub ((integrable_const (1 : ℝ)).indicator hE_meas |>.const_mul (α * (s : ℝ)))
  have hf_exp_le : ∫ ω, f ω ∂P ≤ c := by
    have h1 : ∫ ω, f ω ∂P ≤
        ∫ ω, (trG ω - α * (s : ℝ) * E_V.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
      integral_mono hf_int hdom_int hf_le_dom
    have h2 : (∫ ω, (trG ω - α * (s : ℝ) * E_V.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P) =
        (s : ℝ) - α * (s : ℝ) * P.real E_V := by
      rw [integral_sub htrG_int
        (((integrable_const (1 : ℝ)).indicator hE_meas).const_mul (α * (s : ℝ)))]
      rw [integral_const_mul, integral_indicator_const (1 : ℝ) hE_meas, smul_eq_mul, mul_one,
        htrG_exp, Measure.real_def]
    have h3 : 1 - ρ ≤ P.real E_V := hinj V hV
    have hαs_nonneg : 0 ≤ α * (s : ℝ) := mul_nonneg hα0.le (Nat.cast_nonneg s)
    dsimp only [c]
    nlinarith
  let B : Set X := {ω : X | c / τ < trG ω - α * (s : ℝ)}
  have hbad_le : P.real (E_V ∩ B) ≤ τ := by
    rcases eq_or_lt_of_le hc_nonneg with hc0 | hc_pos
    · have hae : f =ᵐ[P] 0 := by
        rw [← integral_eq_zero_iff_of_nonneg hf_nonneg hf_int]
        linarith [show ∫ ω, f ω ∂P ≥ 0 from integral_nonneg hf_nonneg]
      have hsub_supp : E_V ∩ B ⊆ {ω : X | f ω ≠ 0} := by
        intro ω ⟨hωE, hωB⟩
        simp only [Set.mem_ofPred_eq, f, Set.indicator_of_mem hωE]
        simp only [B, Set.mem_ofPred_eq, ← hc0, zero_div] at hωB
        linarith
      have hzero : P {ω : X | f ω ≠ 0} = 0 := ae_iff.mp hae
      have hEB_zero : P (E_V ∩ B) = 0 := measure_mono_null hsub_supp hzero
      simp [Measure.real, hEB_zero, hτ0.le]
    · have hthresh_pos : 0 < c / τ := div_pos hc_pos hτ0
      have hsub_ge : E_V ∩ B ⊆ {ω : X | c / τ ≤ f ω} := by
        intro ω ⟨hωE, hωB⟩
        simp only [Set.mem_ofPred_eq, f, Set.indicator_of_mem hωE]
        exact le_of_lt hωB
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall hf_nonneg) hf_int (c / τ)
      have hmeas_le : P.real {ω : X | c / τ ≤ f ω} ≤ τ := by
        have hmul : (c / τ) * P.real {ω : X | c / τ ≤ f ω} ≤ c := hmarkov.trans hf_exp_le
        have hmul' : (τ / c) * ((c / τ) * P.real {ω : X | c / τ ≤ f ω}) ≤ (τ / c) * c :=
          mul_le_mul_of_nonneg_left hmul (div_pos hτ0 hc_pos).le
        have hcancel1 : (τ / c) * ((c / τ) * P.real {ω : X | c / τ ≤ f ω}) =
            P.real {ω : X | c / τ ≤ f ω} := by
          field_simp [hc_pos.ne', hτ0.ne']
        have hcancel2 : (τ / c) * c = τ := by
          field_simp [hc_pos.ne']
        linarith
      exact (measureReal_mono hsub_ge).trans hmeas_le
  let G_ev : Set X := {ω : X | ∀ x ∈ V,
    α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ∧
      ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ≤ (α + c / τ) * ‖x‖ ^ 2}
  have hdiff_sub : E_V \ B ⊆ G_ev := by
    intro ω ⟨hωE, hωnB⟩ x hx
    refine ⟨hωE x hx, ?_⟩
    have hle_ct : trG ω - α * (s : ℝ) ≤ c / τ := not_lt.mp hωnB
    have hup := (gram_sub_alpha_trace_and_upper hU_mem hU_norm hU_surj hωE).2 x hx
    nlinarith [sq_nonneg ‖x‖]
  have hunion_sub : E_V ⊆ G_ev ∪ (E_V ∩ B) := by
    intro ω hωE
    by_cases hωB : ω ∈ B
    · exact Or.inr ⟨hωE, hωB⟩
    · exact Or.inl (hdiff_sub ⟨hωE, hωB⟩)
  have hEV_le : P.real E_V ≤ P.real G_ev + P.real (E_V ∩ B) :=
    (measureReal_mono hunion_sub).trans (measureReal_union_le G_ev (E_V ∩ B))
  have hEV_ge : 1 - ρ ≤ P.real E_V := hinj V hV
  change 1 - (ρ + τ) ≤ P.real G_ev
  linarith

end Proposition2_1

/-! ### 3. Proposition 2.2: Sharpness of the Upper Distortion Bound for `ρ = 0` -/

section Proposition2_2

private noncomputable def sharpWeight (s : ℕ) (q : ℝ) (ω : Fin s × Bool) : ℝ :=
  (if ω.2 then q else 1 - q) / (s : ℝ)

private lemma sharpWeight_nonneg {s : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ω : Fin s × Bool) : 0 ≤ sharpWeight s q ω := by
  dsimp only [sharpWeight]; split_ifs <;> positivity

private lemma sum_sharpWeight {s : ℕ} (hs : 1 ≤ s) {q : ℝ} :
    ∑ ω : Fin s × Bool, sharpWeight s q ω = 1 := by
  have hs_ne : (s : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sharpWeight, ↓reduceIte, Bool.false_eq_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hs_ne]; ring

private noncomputable def sharpPMF {s : ℕ} (hs : 1 ≤ s) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    PMF (Fin s × Bool) :=
  ⟨fun ω ↦ ENNReal.ofReal (sharpWeight s q ω), by
    simpa [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ sharpWeight_nonneg hq0 hq1 ω),
      sum_sharpWeight hs] using hasSum_fintype (fun ω ↦ ENNReal.ofReal (sharpWeight s q ω))⟩

private noncomputable def sharpSketch {s : ℕ} (α q : ℝ) (ω : Fin s × Bool) :
    Matrix (Fin s) (Fin s) ℝ :=
  Real.sqrt α • 1 +
    (if ω.2 then (Real.sqrt (α + (s : ℝ) * (1 - α) / q) - Real.sqrt α) •
      Matrix.single ω.1 ω.1 1 else 0)

private lemma sharpSketch_mul_transpose {s : ℕ} {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q) (ω : Fin s × Bool) :
    sharpSketch α q ω * (sharpSketch α q ω).transpose =
      α • 1 + (if ω.2 then ((s : ℝ) * (1 - α) / q) • Matrix.single ω.1 ω.1 1 else 0) := by
  let β : ℝ := α + (s : ℝ) * (1 - α) / q
  let c : ℝ := Real.sqrt β - Real.sqrt α
  have hβ_nonneg : 0 ≤ β := by dsimp only [β]; positivity
  have hsq_c : 2 * Real.sqrt α * c + c ^ 2 = (s : ℝ) * (1 - α) / q := by
    have hsum : Real.sqrt α + c = Real.sqrt β := by dsimp only [c]; ring
    have hsq1 : (Real.sqrt α + c) ^ 2 = β := by rw [hsum, Real.sq_sqrt hβ_nonneg]
    have hsq2 : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0.le
    dsimp only [β] at hsq1; linarith
  cases hb : ω.2
  · have hΩ : sharpSketch α q ω = Real.sqrt α • 1 := by simp [sharpSketch, hb]
    rw [hΩ, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, Real.mul_self_sqrt hα0.le]
    simp
  · have hΩ : sharpSketch α q ω = Real.sqrt α • 1 + c • Matrix.single ω.1 ω.1 1 := by
      simp [sharpSketch, hb, c, β]
    have hsingle_T : (Matrix.single ω.1 ω.1 (1 : ℝ)).transpose = Matrix.single ω.1 ω.1 1 := by
      ext i j; simp [Matrix.transpose_apply, Matrix.single_apply, and_comm]
    have hsingle_sq :
        Matrix.single ω.1 ω.1 (1 : ℝ) * Matrix.single ω.1 ω.1 1 = Matrix.single ω.1 ω.1 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    rw [hΩ, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_smul, hsingle_T, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hsingle_sq, smul_smul, smul_smul, smul_smul, smul_smul,
      Real.mul_self_sqrt hα0.le]
    simp only [↓reduceIte, ← add_smul, ← sq]
    rw [add_assoc, ← add_smul, show Real.sqrt α * c + (c * Real.sqrt α + c ^ 2) =
      (s : ℝ) * (1 - α) / q by linarith]

private lemma sharpSketch_norm_sq {s : ℕ} {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q)
    (ω : Fin s × Bool) (x : EuclideanSpace ℝ (Fin s)) :
    ‖(sharpSketch α q ω).transpose.toEuclideanLin x‖ ^ 2 =
      α * ‖x‖ ^ 2 + (if ω.2 then ((s : ℝ) * (1 - α) / q) * (x.ofLp ω.1) ^ 2 else 0) := by
  rw [norm_sq_transpose_toEuclideanLin_eq_dotProduct, sharpSketch_mul_transpose hα0 hα1 hq0]
  have hnorm : dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hnorm]
  congr 1
  cases hb : ω.2
  · simp [Matrix.mulVec, dotProduct]
  · simp only [↓reduceIte, Matrix.mulVec, dotProduct, Matrix.single_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single ω.1]
    · rw [Finset.sum_eq_single ω.1]
      · simp only [and_self, ↓reduceIte]; ring
      · intro j _ hj; simp [hj.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ ω.1))
    · intro i _ hi; simp [hi.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ ω.1))

/-- **Proposition 2.2 (`prop:osi-markov-sharp`).** For any integer `s ≥ 1` and parameters
`α ∈ (0, 1)` and `q ∈ (0, 1)`, there exists an `(s, α, 0)`-oblivious subspace injection `Ω`
such that `‖Ωᵀ x‖₂² ≤ (α + s (1 - α) / q) ‖x‖₂²` everywhere and the maximum Rayleigh quotient
`sup_{x ≠ 0} ‖Ωᵀ x‖₂² / ‖x‖₂²` equals `α + s (1 - α) / q` with probability `q`. -/
theorem exists_isOSI_sharp_upper_distortion {s : ℕ} (hs : 1 ≤ s) {α q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (X : Type) (_ : MeasurableSpace X) (P : Measure X) (Ω : X → Matrix (Fin s) (Fin s) ℝ),
      IsOSI P Ω s α 0 ∧
      (∀ ω : X, ∀ x : EuclideanSpace ℝ (Fin s),
        ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ≤ (α + (s : ℝ) * (1 - α) / q) * ‖x‖ ^ 2) ∧
      P.real {ω : X |
        sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin s), x ≠ 0 ∧
          r = ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 / ‖x‖ ^ 2} =
          α + (s : ℝ) * (1 - α) / q} = q := by
  let instMS : MeasurableSpace (Fin s × Bool) := ⊤
  have instMSC : MeasurableSingletonClass (Fin s × Bool) := ⟨fun _ ↦ trivial⟩
  let μ : PMF (Fin s × Bool) := sharpPMF hs hq0 hq1
  let P : Measure (Fin s × Bool) := μ.toMeasure
  have instProb : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure μ
  let Ω : Fin s × Bool → Matrix (Fin s) (Fin s) ℝ := sharpSketch α q
  let β : ℝ := α + (s : ℝ) * (1 - α) / q
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hexcess_pos : 0 < (s : ℝ) * (1 - α) / q := by positivity
  have hint_any (g : Fin s × Bool → ℝ) : Integrable g P := by
    rw [show g = fun ω ↦ ∑ ω₀ : Fin s × Bool,
        ({ω₀} : Set (Fin s × Bool)).indicator (fun _ ↦ g ω₀) ω by ext ω; simp]
    refine integrable_finset_sum_aux Finset.univ fun ω₀ _ ↦ ?_
    rw [integrable_indicator_iff (measurableSet_singleton ω₀)]
    refine integrableOn_const (hs := ?_)
    simp [P, PMF.toMeasure_apply_singleton μ ω₀ (measurableSet_singleton ω₀), PMF.apply_ne_top]
  have hP_single (ω : Fin s × Bool) : P.real {ω} = sharpWeight s q ω := by
    rw [Measure.real, PMF.toMeasure_apply_singleton μ ω (measurableSet_singleton ω)]
    exact ENNReal.toReal_ofReal (sharpWeight_nonneg hq0 hq1 ω)
  have hlow_all (ω : Fin s × Bool) (x : EuclideanSpace ℝ (Fin s)) :
      α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 := by
    dsimp only [Ω]; rw [sharpSketch_norm_sq hα0 hα1 hq0]
    have htail : 0 ≤ (if ω.2 then ((s : ℝ) * (1 - α) / q) * (x.ofLp ω.1) ^ 2 else 0) := by
      split_ifs <;> positivity
    linarith
  have hup_all (ω : Fin s × Bool) (x : EuclideanSpace ℝ (Fin s)) :
      ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ≤ β * ‖x‖ ^ 2 := by
    dsimp only [Ω, β]; rw [sharpSketch_norm_sq hα0 hα1 hq0]
    have hcoord_le : (x.ofLp ω.1) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hle := Finset.single_le_sum (f := fun r : Fin s ↦ ‖x.ofLp r‖ ^ 2)
        (fun r _ ↦ sq_nonneg ‖x.ofLp r‖) (Finset.mem_univ ω.1)
      simpa [Real.norm_eq_abs, sq_abs] using hle
    have htail : (if ω.2 then ((s : ℝ) * (1 - α) / q) * (x.ofLp ω.1) ^ 2 else 0) ≤
        ((s : ℝ) * (1 - α) / q) * ‖x‖ ^ 2 := by
      split_ifs
      · exact mul_le_mul_of_nonneg_left hcoord_le hexcess_pos.le
      · exact mul_nonneg hexcess_pos.le (sq_nonneg ‖x‖)
    nlinarith
  have hOSI : IsOSI P Ω s α 0 := by
    rw [isOSI_iff]
    refine ⟨instProb, hs, le_rfl, hs, hα0, hα1.le, le_rfl, zero_lt_one,
      fun _ _ ↦ trivial, fun i j ↦ ⟨hint_any _, ?_⟩, fun V _ ↦ ?_⟩
    · rw [integral_fintype]
      · simp_rw [smul_eq_mul, hP_single, Ω, sharpSketch_mul_transpose hα0 hα1 hq0]
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, sharpWeight, ↓reduceIte, Bool.false_eq_true, Matrix.add_apply,
          Matrix.smul_apply, Matrix.zero_apply, Matrix.single_apply, smul_eq_mul, add_zero]
        have hterm : ∀ j₀ : Fin s,
            (q / (s : ℝ)) * (α * (1 : Matrix (Fin s) (Fin s) ℝ) i j +
              ((s : ℝ) * (1 - α) / q) * (if j₀ = i ∧ j₀ = j then (1 : ℝ) else 0)) +
            ((1 - q) / (s : ℝ)) * (α * (1 : Matrix (Fin s) (Fin s) ℝ) i j) =
            (α / (s : ℝ)) * (1 : Matrix (Fin s) (Fin s) ℝ) i j +
              (if j₀ = i ∧ j₀ = j then 1 - α else 0) := by
          intro j₀; split_ifs
          · field_simp [hs_pos.ne', hq0.ne']; ring
          · ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hdiag_sum : (∑ j₀ : Fin s, if j₀ = i ∧ j₀ = j then (1 - α : ℝ) else 0) =
            (1 - α) * (1 : Matrix (Fin s) (Fin s) ℝ) i j := by
          simp only [Matrix.one_apply]
          by_cases hij : i = j
          · subst hij; simp
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)), mul_zero]
            refine Finset.sum_eq_zero fun j₀ _ ↦ ?_
            split_ifs with h
            · exact False.elim (hij (h.1.symm.trans h.2))
            · rfl
        rw [hdiag_sum]; field_simp [hs_pos.ne']; ring
      · exact hint_any _
    · have huniv : {ω : Fin s × Bool | ∀ x ∈ V,
          α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact fun x _ ↦ hlow_all ω x
      rw [huniv, sub_zero]; simp [Measure.real]
  have hevent_eq : {ω : Fin s × Bool |
      sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin s), x ≠ 0 ∧
        r = ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 / ‖x‖ ^ 2} = β} =
      {ω : Fin s × Bool | ω.2 = true} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    let R : Set ℝ := {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin s), x ≠ 0 ∧
      r = ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 / ‖x‖ ^ 2}
    let x₀ : EuclideanSpace ℝ (Fin s) := EuclideanSpace.single ω.1 (1 : ℝ)
    have hx₀_ne : x₀ ≠ 0 := by simp [x₀]
    have hx₀_norm : ‖x₀‖ ^ 2 = 1 := by simp [x₀]
    have hx₀_coord : x₀.ofLp ω.1 = 1 := by simp [x₀]
    cases hb : ω.2
    · simp only [Bool.false_eq_true, iff_false]
      have hR_eq : R = {α} := by
        ext val; simp only [R, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
          have hnorm_x : ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 = α * ‖x‖ ^ 2 := by
            dsimp only [Ω]; rw [sharpSketch_norm_sq hα0 hα1 hq0, hb]; simp
          rw [hnorm_x, mul_div_cancel_right₀ α hx_pos.ne']
        · intro hval; rw [hval]; refine ⟨x₀, hx₀_ne, ?_⟩
          have hnorm_x₀ : ‖(Ω ω).transpose.toEuclideanLin x₀‖ ^ 2 = α := by
            dsimp only [Ω]; rw [sharpSketch_norm_sq hα0 hα1 hq0, hb, hx₀_norm]; simp
          rw [hnorm_x₀, hx₀_norm, div_one]
      change sSup R ≠ β; rw [hR_eq, csSup_singleton]; dsimp only [β]; linarith
    · simp only [iff_true]
      have hβ_mem : β ∈ R := by
        refine ⟨x₀, hx₀_ne, ?_⟩
        have hnorm_x₀ : ‖(Ω ω).transpose.toEuclideanLin x₀‖ ^ 2 = β := by
          dsimp only [Ω, β]; rw [sharpSketch_norm_sq hα0 hα1 hq0, hb, hx₀_norm, hx₀_coord]; simp
        rw [hnorm_x₀, hx₀_norm, div_one]
      have hle_β : ∀ val ∈ R, val ≤ β := by
        rintro val ⟨x, hx, rfl⟩
        exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr (hup_all ω x)
      exact le_antisymm (csSup_le ⟨β, hβ_mem⟩ hle_β) (le_csSup ⟨β, hle_β⟩ hβ_mem)
  have hprob_eq : P.real {ω : Fin s × Bool |
      sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin s), x ≠ 0 ∧
        r = ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 / ‖x‖ ^ 2} = β} = q := by
    rw [hevent_eq, show ({ω : Fin s × Bool | ω.2 = true} : Set (Fin s × Bool)) =
        ↑(Finset.univ.filter fun ω : Fin s × Bool ↦ ω.2 = true) by ext ω; simp,
      ← sum_measureReal_singleton]
    simp_rw [hP_single]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, sharpWeight, ↓reduceIte, Bool.false_eq_true, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hs_pos.ne']
  exact ⟨Fin s × Bool, instMS, P, Ω, hOSI, hup_all, hprob_eq⟩

end Proposition2_2

end Papers.arxiv_2604_10215
