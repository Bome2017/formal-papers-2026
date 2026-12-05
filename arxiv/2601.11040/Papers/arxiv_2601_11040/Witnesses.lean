module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, "Certifying unknown-basis
   pure-state entanglement dimensionality with few measurement settings", arXiv:2601.11040,
   https://arxiv.org/abs/2601.11040. Original paper copyright (c) 2026 Changhao Yi, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11040.ComputationalBasis
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2601.11040`)

This module constructs concrete, non-degenerate quantum-information instances (`d = 2, χ = 2`
maximally entangled two-qubit Bell state with the 1-qubit Pauli operator basis, and explicit
sub-Gaussian noise) demonstrating joint non-vacuity of all headline hypotheses in `PauliBasis`,
`CorrelationMatrix`, `FrameReduction`, `MainTheorems`, and `ComputationalBasis`.

## Main definitions
- `bellState`: the maximally entangled two-qubit Bell state
  `(|00⟩ + |11⟩) / √2 ∈ ℂ^{Fin 2 × Fin 2}` (Schmidt rank `χ = 2`).
- `fin2PauliBasis`: the 1-qubit Pauli basis `{I, X, Z, Y}` indexed by `Fin 4` on `Fin 2`.

## Main results
- `schmidtRank_bellState`: `schmidtRank bellState = 2`.
- `witness_lemma1_bellState`: Lemma 1 on `bellState` gives `rank(T) = 4`.
- `witness_theorem_main_bellState`, `witness_corollary_main_bellState`: non-vacuous
  instantiations of Theorem 2 (`theorem:main`) and Corollary 1 (`coro:main`) on `d = 2, χ = 2`.
- `witness_computational_basis_bell`: non-vacuous instantiation of Lemma 5 (Appendix E) and
  worst-case coherence sharpness `μ₀ = 4` on `n = 1, A = {0, 1}`.
- `witness_proposition1_noise`: non-vacuous instantiation of Proposition 1 on `m = Fin 2`
  with deterministic zero-mean sub-Gaussian error proxy `ε = 1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2601_11040

/-- The standard `Fin 2` basis vector `|i⟩ ∈ ℂ²`. -/
@[expose] def fin2Ket (i : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single i 1

/-- The `Fin 2` computational basis is orthonormal. -/
theorem orthonormal_fin2Ket : Orthonormal ℂ fin2Ket := by
  rw [orthonormal_iff_ite]
  intro i j
  simp [fin2Ket, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply, eq_comm]

/-- The maximally entangled two-qubit Bell state `(|00⟩ + |11⟩) / √2 ∈ ℂ^{Fin 2 × Fin 2}`. -/
@[expose] def bellState : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  ∑ i : Fin 2, (Real.sqrt (1 / 2 : ℝ) : ℂ) • Cslib.Quantum.prodState (fin2Ket i) (fin2Ket i)

/-- The Bell state has exact Schmidt rank `2`. -/
theorem schmidtRank_bellState : schmidtRank bellState = 2 := by
  exact schmidtRank_eq_of_schmidtDecomposition
    (lam := fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
    orthonormal_fin2Ket orthonormal_fin2Ket rfl

private def fin2BoolEquiv : Fin 2 ≃ Bool where
  toFun := fun i ↦ i = 1
  invFun := fun b ↦ if b then 1 else 0
  left_inv := fun i ↦ by fin_cases i <;> rfl
  right_inv := fun b ↦ by cases b <;> rfl

private def fin2PauliIdx : Fin 4 → Bool × Bool
  | ⟨0, _⟩ => (false, false)
  | ⟨1, _⟩ => (true, false)
  | ⟨2, _⟩ => (false, true)
  | ⟨3, _⟩ => (true, true)

/-- The canonical 1-qubit Pauli basis on `Fin 2`, indexed by `Fin 4` (`0 ↦ I`, `1 ↦ X`,
`2 ↦ Z`, `3 ↦ Y`). -/
def fin2Pauli (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (singlePauli (fin2PauliIdx k).1 (fin2PauliIdx k).2).submatrix fin2BoolEquiv fin2BoolEquiv

/-- Each `fin2Pauli k` is Hermitian. -/
theorem isHermitian_fin2Pauli (k : Fin 4) : (fin2Pauli k).IsHermitian := by
  ext i j
  have h := congr_fun (congr_fun (isHermitian_singlePauli (fin2PauliIdx k).1 (fin2PauliIdx k).2).eq
    (fin2BoolEquiv i)) (fin2BoolEquiv j)
  simpa [fin2Pauli, Matrix.conjTranspose_apply] using h

/-- Each `fin2Pauli k` squares to the identity. -/
theorem fin2Pauli_mul_self (k : Fin 4) : fin2Pauli k * fin2Pauli k = 1 := by
  ext i j
  have hmul : (fin2Pauli k * fin2Pauli k) i j =
      (singlePauli (fin2PauliIdx k).1 (fin2PauliIdx k).2 *
        singlePauli (fin2PauliIdx k).1 (fin2PauliIdx k).2)
        (fin2BoolEquiv i) (fin2BoolEquiv j) := by
    simp only [fin2Pauli, Matrix.mul_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv fin2BoolEquiv _ _ fun _ ↦ rfl
  rw [hmul, singlePauli_mul_self]
  simp [Matrix.one_apply, fin2BoolEquiv.injective.eq_iff]

/-- Each `fin2Pauli k` belongs to the unitary group `U(2)`. -/
theorem fin2Pauli_mem_unitaryGroup (k : Fin 4) : fin2Pauli k ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (isHermitian_fin2Pauli k).eq,
    fin2Pauli_mul_self]

/-- Each `fin2Pauli k` has operator norm at most `1`. -/
theorem norm_fin2Pauli_le_one (k : Fin 4) : ‖fin2Pauli k‖ ≤ 1 :=
  l2_opNorm_le_one_of_mem_unitaryGroup (fin2Pauli_mem_unitaryGroup k)

/-- `fin2Pauli` is a Hermitian operator basis on `Fin 2` with `idIdx = 0`. -/
theorem isHermitianOperatorBasis_fin2Pauli : IsHermitianOperatorBasis fin2Pauli (0 : Fin 4) where
  card_eq := by simp
  isHermitian := isHermitian_fin2Pauli
  trace_mul a b := by
    have hmul (i j : Fin 2) : (fin2Pauli a * fin2Pauli b) i j =
        (singlePauli (fin2PauliIdx a).1 (fin2PauliIdx a).2 *
          singlePauli (fin2PauliIdx b).1 (fin2PauliIdx b).2)
          (fin2BoolEquiv i) (fin2BoolEquiv j) := by
      simp only [fin2Pauli, Matrix.mul_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv fin2BoolEquiv _ _ fun _ ↦ rfl
    have htr : (fin2Pauli a * fin2Pauli b).trace =
        (singlePauli (fin2PauliIdx a).1 (fin2PauliIdx a).2 *
          singlePauli (fin2PauliIdx b).1 (fin2PauliIdx b).2).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, hmul]
      exact Fintype.sum_equiv fin2BoolEquiv _ _ fun _ ↦ rfl
    rw [htr, trace_singlePauli_mul]
    have hiff : ((fin2PauliIdx a).1 = (fin2PauliIdx b).1 ∧
        (fin2PauliIdx a).2 = (fin2PauliIdx b).2) ↔ a = b := by
      fin_cases a <;> fin_cases b <;> decide
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    by_cases hab : a = b
    · simp [hab]
    · have hnot : ¬((fin2PauliIdx a).1 = (fin2PauliIdx b).1 ∧
          (fin2PauliIdx a).2 = (fin2PauliIdx b).2) := fun h ↦ hab (hiff.mp h)
      simp [hab, hnot]
  apply_idIdx := by
    ext i j
    simp [fin2Pauli, fin2PauliIdx, singlePauli_apply, Matrix.one_apply,
      fin2BoolEquiv.injective.eq_iff]

/-- Non-vacuity witness for **Lemma 1** (`rank_correlationMatrix_eq_sq`):
the full correlation matrix of `bellState` has exact rank `4 = 2²`. -/
theorem witness_lemma1_bellState :
    (correlationMatrix fin2Pauli bellState).rank = 4 := by
  have h := rank_correlationMatrix_eq_sq isHermitianOperatorBasis_fin2Pauli bellState
  rw [schmidtRank_bellState] at h
  simpa using h

/-- Non-vacuity witness for **Theorem 2** (`theorem_main`) on `d = 2, χ = 2, η = 1/2, K = 50`. -/
theorem witness_theorem_main_bellState :
    (1 : ℝ) / 2 ≤
      (have : Nonempty {a : Fin 4 // a ≠ 0} := ⟨⟨1, by decide⟩⟩
       (nonIdUniformSample (0 : Fin 4) 50).real
        {ω | Module.finrank ℂ
          (Submodule.span ℂ (Set.range fun k : Fin 50 ↦
            projFrameVec fin2Ket (fin2Pauli (ω k).1))) = 3}) := by
  have : Nonempty {a : Fin 4 // a ≠ 0} := ⟨⟨1, by decide⟩⟩
  have hmu : muZero fin2Pauli 0 fin2Ket ≤ 4 := by
    have h := muZero_le_card_mul_chi (idIdx := (0 : Fin 4)) fin2Pauli_mem_unitaryGroup
      orthonormal_fin2Ket
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    linarith
  have hlog : Real.log ((2 : ℝ) / (1 / 2 : ℝ)) < 2 := by
    have h4 : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
    rw [h4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    linarith
  have hK : 6 * muZero fin2Pauli 0 fin2Ket * Real.log ((2 : ℝ) / (1 / 2 : ℝ)) < (50 : ℝ) := by
    have hmu0 : 0 ≤ muZero fin2Pauli 0 fin2Ket := muZero_nonneg _ _ _
    have hlog0 : 0 ≤ Real.log ((2 : ℝ) / (1 / 2 : ℝ)) :=
      Real.log_nonneg (by norm_num)
    nlinarith
  have hmain := theorem_main isHermitianOperatorBasis_fin2Pauli (by simp : 2 ≤ Fintype.card (Fin 2))
    (by omega : 2 ≤ 2) orthonormal_fin2Ket (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hK
  norm_num at hmain ⊢
  exact hmain

/-- Non-vacuity witness for **Corollary 1** (`corollary_main`) on `d = 2, χ = 2, η = 1/2`. -/
theorem witness_corollary_main_bellState :
    ∃ K : ℕ, 1 / 2 ≤
      (have : Nonempty {a : Fin 4 // a ≠ 0} := ⟨⟨1, by decide⟩⟩
       ((haarUnitaryMeasure 2).prod (nonIdUniformSample (0 : Fin 4) K)).real
        {p | Module.finrank ℂ
          (Submodule.span ℂ (Set.range fun k : Fin K ↦
            projFrameVec fin2Ket ((p.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * fin2Pauli (p.2 k).1 *
              (p.1 : Matrix (Fin 2) (Fin 2) ℂ)))) = 3}) := by
  have : Nonempty {a : Fin 4 // a ≠ 0} := ⟨⟨1, by decide⟩⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (2880 * Real.pi ^ 2 * (2 : ℝ) ^ 2 *
    Real.log ((2 : ℝ) * (2 : ℝ) ^ 2 / (1 / 2 : ℝ)) * Real.log ((2 : ℝ) / (1 / 2 : ℝ)))
  refine ⟨K, ?_⟩
  have h := corollary_main (by omega : 2 ≤ 2) (by omega : 2 ≤ 2)
    isHermitianOperatorBasis_fin2Pauli norm_fin2Pauli_le_one orthonormal_fin2Ket
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hK
  norm_num at h ⊢
  exact h

/-- Non-vacuity witness for **Lemma 5** (Appendix E, `computational_basis_block_full_rank` and
`muZero_computational_basis_eq`) on `n = 1`, `A = Finset.univ` (`|A| = 2`), `x = 0`, `η = 1/2`. -/
theorem witness_computational_basis_bell :
    (1 : ℝ) / 2 ≤ (uniformTupleMeasure (Fin 1 → ZMod 2) 20).real
        {ω | Module.finrank ℂ
          (Submodule.span ℂ (Set.range fun k : Fin 20 ↦
            compFrameVec (Finset.univ : Finset (Fin 1 → ZMod 2)) 0 (ω k))) = 2} := by
  have hx : (0 : Fin 1 → ZMod 2) ∈ sumset (Finset.univ : Finset (Fin 1 → ZMod 2)) := by
    rw [mem_sumset_iff_inter_nonempty]
    refine ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_univ _, mem_shiftedSet_iff.mpr (Finset.mem_univ _)⟩⟩
  have hcard : (Finset.univ : Finset (Fin 1 → ZMod 2)).card = 2 := by
    simp [Fintype.card_pi, ZMod.card]
  have hinter : ((Finset.univ : Finset (Fin 1 → ZMod 2)) ∩
      shiftedSet (Finset.univ : Finset (Fin 1 → ZMod 2)) 0).card = 2 := by
    have heq : shiftedSet (Finset.univ : Finset (Fin 1 → ZMod 2)) 0 = Finset.univ := by
      ext a; simp [mem_shiftedSet_iff]
    rw [heq, Finset.inter_self, hcard]
  have hlog : Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)) < 3 := by
    have h8 : 2 * (2 : ℝ) / (1 / 2 : ℝ) = 8 := by norm_num
    rw [h8, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat]
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    linarith
  have hN : 2 * ((Finset.univ : Finset (Fin 1 → ZMod 2)).card : ℝ) *
      Real.log (2 * ((Finset.univ : Finset (Fin 1 → ZMod 2)).card : ℝ) / (1 / 2 : ℝ)) <
      (20 : ℝ) := by
    rw [hcard]; norm_num at hlog ⊢; linarith
  have h := computational_basis_block_full_rank (Finset.univ : Finset (Fin 1 → ZMod 2))
    hx (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hN
  rw [hinter] at h
  norm_num at h ⊢
  exact h

/-- Non-vacuity witness for **Proposition 1** (`noise_singularValues_high_prob`) on `m = Fin 2`
with independent symmetric Rademacher entries (`±1` with probability `1/2`, sub-Gaussian proxy
`ε = 1`). -/
theorem witness_proposition1_noise :
    (uniformTupleMeasure (Fin 2 × Fin 2 → Bool) 1).real
        {ω | ∃ k : ℕ, 24 * Real.sqrt 2 * (1 : ℝ) <
          (Matrix.toEuclideanLin
            (Matrix.of fun i j : Fin 2 ↦ if ω 0 (i, j) then (1 : ℝ) else -1)).singularValues k} ≤
      2 * Real.exp (-2) := by
  let μ := (Cslib.Probability.PMF.uniformOfFintype (Fin 2 × Fin 2 → Bool)).toMeasure
  have : IsProbabilityMeasure μ := inferInstance
  have hpi : μ = Measure.pi (fun _ : Fin 2 × Fin 2 ↦
      (Cslib.Probability.PMF.uniformOfFintype Bool).toMeasure) := by
    have hpmf : Cslib.Probability.PMF.uniformOfFintype (Fin 2 × Fin 2 → Bool) =
        Cslib.Probability.PMF.pi (fun _ : Fin 2 × Fin 2 ↦
          Cslib.Probability.PMF.uniformOfFintype Bool) := by
      ext b
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Cslib.Probability.PMF.pi_apply,
        Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ]
      rw [← ENNReal.inv_pow]
      norm_num
    dsimp only [μ]
    rw [hpmf, Cslib.Probability.PMF.toMeasure_pi]
  let δT : (Fin 2 × Fin 2 → Bool) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun b ↦ Matrix.of fun i j ↦ if b (i, j) then (1 : ℝ) else -1
  have hindep : iIndepFun (fun p : Fin 2 × Fin 2 ↦ fun b ↦ δT b p.1 p.2) μ := by
    rw [hpi]
    have hbase := ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Fin 2 × Fin 2 ↦ (Cslib.Probability.PMF.uniformOfFintype Bool).toMeasure)
      (X := fun _ (x : Bool) ↦ if x then (1 : ℝ) else -1)
      (fun _ ↦ (measurable_of_countable _).aemeasurable)
    simpa [δT] using hbase
  have hsub (i j : Fin 2) : HasSubgaussianMGF (fun b ↦ δT b i j) ((1 : ℝ≥0) ^ 2) μ := by
    have hmean : ∫ b, δT b i j ∂μ = 0 := by
      rw [hpi]
      have hmp := measurePreserving_eval
        (fun _ : Fin 2 × Fin 2 ↦ (Cslib.Probability.PMF.uniformOfFintype Bool).toMeasure) (i, j)
      have hint : ∫ b, (fun x : Bool ↦ if x then (1 : ℝ) else -1) (b (i, j))
            ∂Measure.pi (fun _ : Fin 2 × Fin 2 ↦
              (Cslib.Probability.PMF.uniformOfFintype Bool).toMeasure) =
          ∫ x, (if x then (1 : ℝ) else -1)
            ∂(Cslib.Probability.PMF.uniformOfFintype Bool).toMeasure := by
        conv_rhs => rw [← hmp.map_eq]
        rw [integral_map (measurable_pi_apply (i, j)).aemeasurable
          MeasureTheory.AEStronglyMeasurable.of_discrete]
      simp only [δT, Matrix.of_apply]
      rw [hint, MeasureTheory.integral_fintype (Integrable.of_finite)]
      have hmass (x : Bool) :
          ((Cslib.Probability.PMF.uniformOfFintype Bool).toMeasure).real {x} = 1 / 2 := by
        rw [Measure.real, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
          Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        norm_num
      simp [hmass]
    have hmem : ∀ᵐ b ∂μ, δT b i j ∈ Set.Icc (-1 : ℝ) 1 :=
      Filter.Eventually.of_forall fun b ↦ by
        simp only [δT, Matrix.of_apply, Set.mem_Icc]
        cases b (i, j) <;> norm_num
    have hhoeff := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := -1) (b := 1)
      (by exact (measurable_of_countable _).aemeasurable) hmem
    simp only [hmean, sub_zero] at hhoeff
    convert hhoeff using 1
    ext; norm_num
  have hmain := noise_singularValues_high_prob hindep hsub
  -- Push forward from `Fin 1 → (Fin 2 × Fin 2 → Bool)` to `Fin 2 × Fin 2 → Bool`.
  have hmp : MeasurePreserving (fun ω : Fin 1 → (Fin 2 × Fin 2 → Bool) ↦ ω 0)
      (uniformTupleMeasure (Fin 2 × Fin 2 → Bool) 1) μ := by
    rw [uniformTupleMeasure_eq_pi]
    exact measurePreserving_eval _ 0
  have hpre : (uniformTupleMeasure (Fin 2 × Fin 2 → Bool) 1).real
      {ω | ∃ k : ℕ, 24 * Real.sqrt 2 * (1 : ℝ) <
        (Matrix.toEuclideanLin (δT (ω 0))).singularValues k} =
      μ.real {b | ∃ k : ℕ, 24 * Real.sqrt 2 * (1 : ℝ) <
        (Matrix.toEuclideanLin (δT b)).singularValues k} := by
    rw [Measure.real, Measure.real]
    have : DiscreteMeasurableSpace (Fin 2 × Fin 2 → Bool) :=
      MeasurableSingletonClass.toDiscreteMeasurableSpace
    rw [← hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
    rfl
  simpa [δT, Fintype.card_fin] using hpre.le.trans hmain

end Papers.arxiv_2601_11040
