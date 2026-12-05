module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwen Fu, Ming Xiao, "Resource-efficient
   Semantic Coding Schemes with Manifold-constrained Hyper-connections", arXiv:2608.13253 (v1),
   https://arxiv.org/abs/2608.13253. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2608_13253.DoublyStochasticDet

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Differential Entropy Under Doubly Stochastic Stream Mixing and Entropy Bottleneck Rates

Vectorized differential entropy of continuous multi-stream feature matrices, the Kronecker-`vec`
Jacobian identity for linear stream mixing, entropy non-increasing behavior and permutation-matrix
equality characterization under doubly stochastic mixing, ideal versus model-based entropy
bottleneck coding rates via Kullback-Leibler divergence, and a concrete joint non-vacuity witness
on `S = Fin 4`, `D = Fin 2`, proved under standard Lean axioms for Fu and Xiao
(`arXiv:2608.13253v1`).

## Main declarations

- `Papers.arxiv_2608_13253.vecDiffEntropyEReal`,
  `Papers.arxiv_2608_13253.vecDiffEntropy`,
  `Papers.arxiv_2608_13253.vecDiffEntropy_eq_neg_integral_rnDeriv_mul_log`:
  extended-real and real-valued differential entropy of columnwise-vectorized random matrices
  `Z : Ω → Matrix S D ℝ` with respect to Lebesgue `volume`.
- `Papers.arxiv_2608_13253.vec_mul_eq_one_kronecker_mulVec`,
  `Papers.arxiv_2608_13253.det_one_kronecker_eq_pow`,
  `Papers.arxiv_2608_13253.relDiffEntropy_map_mulVec`,
  `Papers.arxiv_2608_13253.absolutelyContinuous_and_integrable_rnDeriv_mul_log_map_mulVec`:
  Kronecker-vectorization identity, Kronecker power determinant, and Lebesgue differential entropy
  scaling under invertible linear transformations on `ι → ℝ`.
- `Papers.arxiv_2608_13253.vecDiffEntropyEReal_mul_eq`,
  `Papers.arxiv_2608_13253.vecDiffEntropy_mul_eq`:
  exact differential entropy change `d * log |det H|` under non-singular stream mixing `H * Z`.
- `Papers.arxiv_2608_13253.vecDiffEntropyEReal_mul_le_of_mem_doublyStochastic`,
  `Papers.arxiv_2608_13253.vecDiffEntropy_mul_le_of_mem_doublyStochastic`,
  `Papers.arxiv_2608_13253.vecDiffEntropy_mul_eq_iff_isPermutationMatrix`,
  `Papers.arxiv_2608_13253.vecDiffEntropy_mul_lt_iff_not_isPermutationMatrix`:
  entropy non-increasing property of doubly stochastic mixing and permutation characterization of
  equality.
- `Papers.arxiv_2608_13253.ebIdealRate`, `Papers.arxiv_2608_13253.ebModelRate`,
  `Papers.arxiv_2608_13253.pmfCrossEntropy_eq_ofReal_log_two_mul_ebIdealRate_add_klDiv_top`,
  `Papers.arxiv_2608_13253.ebModelRate_eq_ebIdealRate_add_klDiv`,
  `Papers.arxiv_2608_13253.ebIdealRate_le_ebModelRate`,
  `Papers.arxiv_2608_13253.ebModelRate_eq_ebIdealRate_iff`,
  `Papers.arxiv_2608_13253.sum_mul_ebCodeLength_eq_ebModelRate_pi`:
  ideal and model-based entropy bottleneck bit rates, Kullback-Leibler mismatch decomposition,
  Gibbs optimality, and factorized `PMF.pi` coding-length bridge.
- `Papers.arxiv_2608_13253.unitCubeMeasureFin2Fin4`,
  `Papers.arxiv_2608_13253.unitCubeMatrixFin4Fin2`,
  `Papers.arxiv_2608_13253.unitCube_strictMixingFin4_joint_nonvacuity`:
  joint intended-domain witness on `Fin 4 × Fin 2` exhibiting strict differential entropy
  reduction under `strictMixingFin4`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2608.13253v1`):
  - `\label{thm:lin_entropy_main}` and
    `\label{app:proof_lin_entropy}`: `vecDiffEntropyEReal`, `vecDiffEntropy`,
    `vecDiffEntropy_eq_neg_integral_rnDeriv_mul_log`, `vec_mul_eq_one_kronecker_mulVec`,
    `det_one_kronecker_eq_pow`, `relDiffEntropy_map_mulVec`, `vecDiffEntropyEReal_mul_eq`,
    `vecDiffEntropy_mul_eq`.
  - `\label{cor:entropy_noninc_main}`: `vecDiffEntropyEReal_mul_le_of_mem_doublyStochastic`,
    `vecDiffEntropy_mul_le_of_mem_doublyStochastic`,
    `vecDiffEntropy_mul_eq_iff_isPermutationMatrix`,
    `vecDiffEntropy_mul_lt_iff_not_isPermutationMatrix`.
  - `\label{sec:theory_rate}`: `ebIdealRate`, `ebModelRate`,
    `pmfCrossEntropy_eq_ofReal_log_two_mul_ebIdealRate_add_klDiv_top`,
    `ebModelRate_eq_ebIdealRate_add_klDiv`, `ebIdealRate_le_ebModelRate`,
    `ebModelRate_eq_ebIdealRate_iff`, `sum_mul_ebCodeLength_eq_ebModelRate_pi`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2608_13253

open Matrix Finset MeasureTheory ProbabilityTheory BigOperators
open scoped Kronecker ENNReal NNReal

/-! ### Vectorized Differential Entropy of Multi-Stream Random Matrices -/

section VectorizedDifferentialEntropy

/-- Extended-real Lebesgue differential entropy `h(vec(Z)) ∈ [-∞, +∞]` of a random matrix
`Z : Ω → Matrix S D ℝ` under `P : Measure Ω`, defined via `InformationTheory.relDiffEntropy`
with respect to `volume` on `D × S → ℝ`. -/
noncomputable def vecDiffEntropyEReal {Ω S D : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype D]
    (P : Measure Ω) (Z : Ω → Matrix S D ℝ) : EReal :=
  InformationTheory.relDiffEntropy volume (P.map fun ω ↦ (Z ω).vec)

theorem vecDiffEntropyEReal_def {Ω S D : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype D]
    (P : Measure Ω) :
    vecDiffEntropyEReal (S := S) (D := D) P =
      fun Z ↦ InformationTheory.relDiffEntropy volume (P.map fun ω ↦ (Z ω).vec) := by rfl

@[simp, grind =]
theorem vecDiffEntropyEReal_apply {Ω S D : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype D]
    (P : Measure Ω) (Z : Ω → Matrix S D ℝ) :
    vecDiffEntropyEReal P Z =
      InformationTheory.relDiffEntropy volume (P.map fun ω ↦ (Z ω).vec) := by rfl

/-- Real-valued Lebesgue differential entropy `h(vec(Z)) ∈ ℝ` of a random matrix
`Z : Ω → Matrix S D ℝ` under `P : Measure Ω`. -/
noncomputable def vecDiffEntropy {Ω S D : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype D]
    (P : Measure Ω) (Z : Ω → Matrix S D ℝ) : ℝ :=
  (vecDiffEntropyEReal P Z).toReal

theorem vecDiffEntropy_def {Ω S D : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype D]
    (P : Measure Ω) (Z : Ω → Matrix S D ℝ) :
    vecDiffEntropy P Z = (vecDiffEntropyEReal P Z).toReal := by rfl

@[simp, grind =]
theorem vecDiffEntropy_apply {Ω S D : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype D]
    (P : Measure Ω) (Z : Ω → Matrix S D ℝ) :
    vecDiffEntropy P Z =
      (InformationTheory.relDiffEntropy volume (P.map fun ω ↦ (Z ω).vec)).toReal := by rfl

/-- When the law of `vec(Z)` is absolutely continuous with respect to Lebesgue `volume` and its
Radon-Nikodym density `ρ` satisfies `Integrable (ρ * log ρ) volume`, `vecDiffEntropy P Z` equals
`-∫ z, ρ(z) log ρ(z) dz`. -/
theorem vecDiffEntropy_eq_neg_integral_rnDeriv_mul_log {Ω S D : Type*} [MeasurableSpace Ω]
    [Fintype S] [Fintype D] (P : Measure Ω) {Z : Ω → Matrix S D ℝ}
    (hAC : P.map (fun ω ↦ (Z ω).vec) ≪ volume)
    (hInt : Integrable (fun z ↦
      ((P.map fun ω ↦ (Z ω).vec).rnDeriv volume z).toReal *
        Real.log (((P.map fun ω ↦ (Z ω).vec).rnDeriv volume z).toReal)) volume) :
    vecDiffEntropy P Z =
      -∫ z, ((P.map fun ω ↦ (Z ω).vec).rnDeriv volume z).toReal *
        Real.log (((P.map fun ω ↦ (Z ω).vec).rnDeriv volume z).toReal) ∂volume := by
  rw [vecDiffEntropy_apply, InformationTheory.relDiffEntropy_of_integrable hAC hInt,
    EReal.toReal_coe]

/-- Measurability of columnwise vectorization `Matrix.vec : Matrix S D α → (D × S → α)`. -/
private lemma measurable_matrix_vec {S D α : Type*} [MeasurableSpace α] :
    Measurable (Matrix.vec : Matrix S D α → D × S → α) :=
  Measurable.of_eval fun p : D × S ↦ Matrix.measurable_apply (i := p.2) (j := p.1)

end VectorizedDifferentialEntropy

/-! ### Kronecker-Vectorization Identities and Linear Differential Entropy Scaling -/

section LinearScaling

/-- Columnwise vectorization of left stream mixing `H * Z` acts via the Kronecker product
`(1 ⊗ₖ H) *ᵥ Z.vec`. -/
theorem vec_mul_eq_one_kronecker_mulVec {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    (H : Matrix S S ℝ) (Z : Matrix S D ℝ) :
    (H * Z).vec = ((1 : Matrix D D ℝ) ⊗ₖ H) *ᵥ Z.vec :=
  Matrix.vec_mul_eq_mulVec H Z

/-- Determinant of the Kronecker stream-mixing operator `(1 : Matrix D D ℝ) ⊗ₖ H` equals
`H.det ^ Fintype.card D`. -/
theorem det_one_kronecker_eq_pow {S D : Type*} [Fintype S] [DecidableEq S]
    [Fintype D] [DecidableEq D] (H : Matrix S S ℝ) :
    ((1 : Matrix D D ℝ) ⊗ₖ H).det = H.det ^ Fintype.card D := by
  rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]

/-- Invariance of `TauCeti.boltzmannEntropy` under simultaneous pushforward of both the reference
and target measures along a `MeasurableEmbedding`. -/
private lemma boltzmannEntropy_map_measurableEmbedding {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {m μ : Measure X} [SigmaFinite m] [SigmaFinite μ] {f : X → Y}
    (hf : MeasurableEmbedding f) :
    TauCeti.boltzmannEntropy (m.map f) (μ.map f) = TauCeti.boltzmannEntropy m μ := by
  have _ := hf.sigmaFinite_map (μ := m)
  have _ := hf.sigmaFinite_map (μ := μ)
  by_cases hac : μ ≪ m
  · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hf.absolutelyContinuous_map hac),
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
      TauCeti.potentialEnergy_map (by fun_prop) hf.measurable.aemeasurable]
    exact TauCeti.potentialEnergy_congr_ae ((hf.rnDeriv_map μ m).mono fun x hx ↦ by simp [hx])
  · have hac' : ¬ μ.map f ≪ m.map f := fun h ↦ hac fun s hs ↦ by
      have hμs := h (by rw [hf.map_apply, hf.injective.preimage_image]; exact hs)
      rwa [hf.map_apply, hf.injective.preimage_image] at hμs
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac',
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac]

/-- Rescaling the reference measure by `c : ℝ≥0` (`c ≠ 0`) shifts `TauCeti.boltzmannEntropy` by
`-Real.log c` for any probability measure `μ`. -/
private lemma boltzmannEntropy_smul_ref {X : Type*} [MeasurableSpace X] {m μ : Measure X}
    [SigmaFinite m] [IsProbabilityMeasure μ] {c : ℝ≥0} (hc : c ≠ 0) :
    TauCeti.boltzmannEntropy (c • m) μ =
      TauCeti.boltzmannEntropy m μ - (Real.log c : EReal) := by
  by_cases hac : μ ≪ m
  · have hac' : μ ≪ c • m :=
      Measure.coe_nnreal_smul c m ▸ hac.trans (Measure.absolutelyContinuous_smul (by simpa))
    rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hac',
      TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hac,
      TauCeti.potentialEnergy_congr_ae (llr_smul_nnreal_right hac c hc),
      show (fun x ↦ llr μ m x - Real.log c) = fun x ↦ llr μ m x + (-Real.log c) from
        funext fun _ ↦ sub_eq_add_neg _ _,
      TauCeti.potentialEnergy_add_of_integrable
        (measurable_llr μ m).aestronglyMeasurable (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, EReal.coe_neg, ← sub_eq_add_neg]
  · have hac' : ¬ μ ≪ c • m := fun h ↦ hac fun s hs ↦ h (by simp [hs])
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac',
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac, EReal.top_sub_coe]

/-- Auxiliary Boltzmann-entropy scaling and volume Jacobian identity for `z ↦ A *ᵥ z` on `ι → ℝ`. -/
private lemma boltzmannEntropy_map_mulVec_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) :
    (μ ≪ volume → μ.map (fun z ↦ A *ᵥ z) ≪ volume) ∧
      TauCeti.boltzmannEntropy volume (μ.map fun z ↦ A *ᵥ z) =
        TauCeti.boltzmannEntropy volume μ - (Real.log |A.det| : EReal) := by
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.toLin' A
  have hLdet : LinearMap.det L = A.det := LinearMap.det_toLin' A
  have hL : LinearMap.det L ≠ 0 := hLdet ▸ hA
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
    (L.equivOfDetNeZero hL).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : (e : (ι → ℝ) → (ι → ℝ)) = fun z ↦ A *ᵥ z := funext fun z ↦ Matrix.toLin'_apply A z
  have heL : (e : (ι → ℝ) → (ι → ℝ)) = L := funext fun _ ↦ rfl
  have hmap_vol : (volume : Measure (ι → ℝ)).map e = ENNReal.ofReal |A.det|⁻¹ • volume := by
    rw [heL, Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hL (volume : Measure (ι → ℝ)),
      hLdet, abs_inv]
  have hvol : (volume : Measure (ι → ℝ)) =
      |A.det|.toNNReal • (volume : Measure (ι → ℝ)).map e := by
    rw [hmap_vol, ← Measure.coe_nnreal_smul, smul_smul, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (abs_nonneg A.det), ← ENNReal.ofReal_mul (abs_nonneg A.det),
      mul_inv_cancel₀ (abs_ne_zero.mpr hA), ENNReal.ofReal_one, one_smul]
  have _ : SigmaFinite ((volume : Measure (ι → ℝ)).map e) :=
    e.measurableEmbedding.sigmaFinite_map
  refine ⟨fun hac ↦ ?_, ?_⟩
  · rw [← he]
    refine (e.measurableEmbedding.absolutelyContinuous_map hac).trans ?_
    rw [hmap_vol]
    exact Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by simp [hs]
  · rw [← he]
    nth_rw 1 [hvol]
    rw [boltzmannEntropy_smul_ref (Real.toNNReal_pos.mpr (abs_pos.mpr hA)).ne',
      boltzmannEntropy_map_measurableEmbedding e.measurableEmbedding,
      Real.coe_toNNReal _ (abs_nonneg A.det)]

/-- Under any invertible real matrix `A : Matrix ι ι ℝ` (`A.det ≠ 0`), Lebesgue differential
entropy on `ι → ℝ` satisfies
`relDiffEntropy volume (μ.map fun z ↦ A *ᵥ z) = relDiffEntropy volume μ + Real.log |A.det|`. -/
theorem relDiffEntropy_map_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) :
    InformationTheory.relDiffEntropy volume (μ.map fun z ↦ A *ᵥ z) =
      InformationTheory.relDiffEntropy volume μ + (Real.log |A.det| : EReal) := by
  rw [InformationTheory.relDiffEntropy_def, InformationTheory.relDiffEntropy_def,
    (boltzmannEntropy_map_mulVec_aux μ hA).2, EReal.neg_sub_coe, sub_eq_add_neg, add_comm]

/-- Invertible linear pushforward `μ.map (fun z ↦ A *ᵥ z)` preserves both absolute continuity with
respect to Lebesgue `volume` and integrability of `ρ * log ρ`. -/
theorem absolutelyContinuous_and_integrable_rnDeriv_mul_log_map_mulVec {ι : Type*}
    [Fintype ι] [DecidableEq ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (hAC : μ ≪ volume)
    (hInt : Integrable (fun z ↦
      (μ.rnDeriv volume z).toReal * Real.log (μ.rnDeriv volume z).toReal) volume) :
    μ.map (fun z ↦ A *ᵥ z) ≪ volume ∧
      Integrable (fun z ↦
        ((μ.map fun z ↦ A *ᵥ z).rnDeriv volume z).toReal *
          Real.log (((μ.map fun z ↦ A *ᵥ z).rnDeriv volume z).toReal)) volume := by
  have haux := boltzmannEntropy_map_mulVec_aux μ hA
  have hAC' : μ.map (fun z ↦ A *ᵥ z) ≪ volume := haux.1 hAC
  refine ⟨hAC', (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hAC').mpr ?_⟩
  rw [haux.2, TauCeti.boltzmannEntropy_of_integrable hAC hInt, ← EReal.coe_sub]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

end LinearScaling

/-! ### Differential Entropy Under Non-Singular and Doubly Stochastic Stream Mixing -/

section StreamMixingEntropy

/-- Extended-real differential entropy under non-singular linear stream mixing `H * Z`:
`h(vec(H Z)) = h(vec(Z)) + d * log |det H|`. -/
theorem vecDiffEntropyEReal_mul_eq {Ω S D : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [Fintype D] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Matrix S D ℝ} (hZ : AEMeasurable Z P) {H : Matrix S S ℝ} (hDet : H.det ≠ 0) :
    vecDiffEntropyEReal P (fun ω ↦ H * Z ω) =
      vecDiffEntropyEReal P Z + (((Fintype.card D : ℝ) * Real.log |H.det| : ℝ) : EReal) := by
  classical
  let A : Matrix (D × S) (D × S) ℝ := (1 : Matrix D D ℝ) ⊗ₖ H
  have hZvec : AEMeasurable (fun ω ↦ (Z ω).vec) P := measurable_matrix_vec.comp_aemeasurable hZ
  have hA_meas : Measurable (fun z : D × S → ℝ ↦ A *ᵥ z) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' A)).measurable
  have hmap : P.map (fun ω ↦ (H * Z ω).vec) =
      (P.map fun ω ↦ (Z ω).vec).map (fun z ↦ A *ᵥ z) := by
    rw [show (fun ω ↦ (H * Z ω).vec) = (fun z ↦ A *ᵥ z) ∘ (fun ω ↦ (Z ω).vec) from
      funext fun ω ↦ vec_mul_eq_one_kronecker_mulVec H (Z ω),
      AEMeasurable.map_map_of_aemeasurable hA_meas.aemeasurable hZvec]
  have _ : IsProbabilityMeasure (P.map fun ω ↦ (Z ω).vec) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZvec MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hAdet : A.det = H.det ^ Fintype.card D := det_one_kronecker_eq_pow H
  have hAdet_ne : A.det ≠ 0 := hAdet ▸ pow_ne_zero (Fintype.card D) hDet
  rw [vecDiffEntropyEReal_apply, vecDiffEntropyEReal_apply, hmap,
    relDiffEntropy_map_mulVec (P.map fun ω ↦ (Z ω).vec) hAdet_ne, hAdet, abs_pow, Real.log_pow]

/-- Real-valued differential entropy under non-singular linear stream mixing `H * Z` for a
continuous random matrix `Z` with well-defined finite differential entropy:
`vecDiffEntropy P (fun ω ↦ H * Z ω) = vecDiffEntropy P Z + d * log |det H|`. -/
theorem vecDiffEntropy_mul_eq {Ω S D : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [Fintype D] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Matrix S D ℝ} (hZ : AEMeasurable Z P) (hAC : P.map (fun ω ↦ (Z ω).vec) ≪ volume)
    (hInt : Integrable (fun z ↦
      ((P.map fun ω ↦ (Z ω).vec).rnDeriv volume z).toReal *
        Real.log (((P.map fun ω ↦ (Z ω).vec).rnDeriv volume z).toReal)) volume)
    {H : Matrix S S ℝ} (hDet : H.det ≠ 0) :
    vecDiffEntropy P (fun ω ↦ H * Z ω) =
      vecDiffEntropy P Z + (Fintype.card D : ℝ) * Real.log |H.det| := by
  have hfin : vecDiffEntropyEReal P Z = ((vecDiffEntropy P Z : ℝ) : EReal) := by
    rw [vecDiffEntropy_eq_neg_integral_rnDeriv_mul_log P hAC hInt, vecDiffEntropyEReal_apply,
      InformationTheory.relDiffEntropy_of_integrable hAC hInt]
  have hereal := vecDiffEntropyEReal_mul_eq P hZ hDet
  rw [hfin, ← EReal.coe_add] at hereal
  rw [vecDiffEntropy_def, hereal, EReal.toReal_coe]

/-- Non-singular stream mixing `H * Z` preserves absolute continuity and finite Boltzmann
integrability of `vec(Z)`. -/
theorem absolutelyContinuous_and_integrable_map_vec_mul {Ω S D : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [Fintype D] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Matrix S D ℝ} (hZ : AEMeasurable Z P) (hAC : P.map (fun ω ↦ (Z ω).vec) ≪ volume)
    (hInt : Integrable (fun z ↦
      ((P.map fun ω ↦ (Z ω).vec).rnDeriv volume z).toReal *
        Real.log (((P.map fun ω ↦ (Z ω).vec).rnDeriv volume z).toReal)) volume)
    {H : Matrix S S ℝ} (hDet : H.det ≠ 0) :
    P.map (fun ω ↦ (H * Z ω).vec) ≪ volume ∧
      Integrable (fun z ↦
        ((P.map fun ω ↦ (H * Z ω).vec).rnDeriv volume z).toReal *
          Real.log (((P.map fun ω ↦ (H * Z ω).vec).rnDeriv volume z).toReal)) volume := by
  classical
  let A : Matrix (D × S) (D × S) ℝ := (1 : Matrix D D ℝ) ⊗ₖ H
  have hZvec : AEMeasurable (fun ω ↦ (Z ω).vec) P := measurable_matrix_vec.comp_aemeasurable hZ
  have hA_meas : Measurable (fun z : D × S → ℝ ↦ A *ᵥ z) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' A)).measurable
  have hmap : P.map (fun ω ↦ (H * Z ω).vec) =
      (P.map fun ω ↦ (Z ω).vec).map (fun z ↦ A *ᵥ z) := by
    rw [show (fun ω ↦ (H * Z ω).vec) = (fun z ↦ A *ᵥ z) ∘ (fun ω ↦ (Z ω).vec) from
      funext fun ω ↦ vec_mul_eq_one_kronecker_mulVec H (Z ω),
      AEMeasurable.map_map_of_aemeasurable hA_meas.aemeasurable hZvec]
  have _ : IsProbabilityMeasure (P.map fun ω ↦ (Z ω).vec) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZvec MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hAdet_ne : A.det ≠ 0 :=
    det_one_kronecker_eq_pow (D := D) H ▸ pow_ne_zero (Fintype.card D) hDet
  rw [hmap]
  exact absolutelyContinuous_and_integrable_rnDeriv_mul_log_map_mulVec
    (P.map fun ω ↦ (Z ω).vec) hAdet_ne hAC hInt

/-- Extended-real differential entropy is non-increasing under non-singular doubly stochastic
stream mixing: `vecDiffEntropyEReal P (fun ω ↦ H * Z ω) ≤ vecDiffEntropyEReal P Z`. -/
theorem vecDiffEntropyEReal_mul_le_of_mem_doublyStochastic {Ω S D : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [Fintype D] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Matrix S D ℝ} (hZ : AEMeasurable Z P) {H : Matrix S S ℝ}
    (hH : H ∈ doublyStochastic ℝ S) (hDet : H.det ≠ 0) :
    vecDiffEntropyEReal P (fun ω ↦ H * Z ω) ≤ vecDiffEntropyEReal P Z := by
  rw [vecDiffEntropyEReal_mul_eq P hZ hDet]
  have hlog_le : (Fintype.card D : ℝ) * Real.log |H.det| ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (Real.log_nonpos (abs_pos.mpr hDet).le (abs_det_le_one_of_mem_doublyStochastic hH))
  calc
    vecDiffEntropyEReal P Z + (((Fintype.card D : ℝ) * Real.log |H.det| : ℝ) : EReal)
        ≤ vecDiffEntropyEReal P Z + ((0 : ℝ) : EReal) :=
          add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hlog_le)
    _ = vecDiffEntropyEReal P Z := by simp

/-- Real-valued differential entropy is non-increasing under non-singular doubly stochastic stream
mixing: `vecDiffEntropy P (fun ω ↦ H * Z ω) ≤ vecDiffEntropy P Z`. -/
theorem vecDiffEntropy_mul_le_of_mem_doublyStochastic {Ω S D : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [Fintype D] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Matrix S D ℝ} (hZ : AEMeasurable Z P) (hAC : P.map (fun ω ↦ (Z ω).vec) ≪ volume)
    (hInt : Integrable (fun z ↦
      ((P.map fun ω ↦ (Z ω).vec).rnDeriv volume z).toReal *
        Real.log (((P.map fun ω ↦ (Z ω).vec).rnDeriv volume z).toReal)) volume)
    {H : Matrix S S ℝ} (hH : H ∈ doublyStochastic ℝ S) (hDet : H.det ≠ 0) :
    vecDiffEntropy P (fun ω ↦ H * Z ω) ≤ vecDiffEntropy P Z := by
  rw [vecDiffEntropy_mul_eq P hZ hAC hInt hDet]
  have hlog_le : (Fintype.card D : ℝ) * Real.log |H.det| ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (Real.log_nonpos (abs_pos.mpr hDet).le (abs_det_le_one_of_mem_doublyStochastic hH))
  linarith

/-- For nonempty feature dimension `D` and non-singular `H ∈ doublyStochastic ℝ S`, differential
entropy is preserved (`vecDiffEntropy P (fun ω ↦ H * Z ω) = vecDiffEntropy P Z`) if and only if
`H` is a permutation matrix. -/
theorem vecDiffEntropy_mul_eq_iff_isPermutationMatrix {Ω S D : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [Fintype D] [Nonempty D] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Matrix S D ℝ} (hZ : AEMeasurable Z P) (hAC : P.map (fun ω ↦ (Z ω).vec) ≪ volume)
    (hInt : Integrable (fun z ↦
      ((P.map fun ω ↦ (Z ω).vec).rnDeriv volume z).toReal *
        Real.log (((P.map fun ω ↦ (Z ω).vec).rnDeriv volume z).toReal)) volume)
    {H : Matrix S S ℝ} (hH : H ∈ doublyStochastic ℝ S) (hDet : H.det ≠ 0) :
    vecDiffEntropy P (fun ω ↦ H * Z ω) = vecDiffEntropy P Z ↔ H.IsPermutationMatrix := by
  have hd_ne : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have habs_pos : 0 < |H.det| := abs_pos.mpr hDet
  rw [vecDiffEntropy_mul_eq P hZ hAC hInt hDet, add_eq_left, mul_eq_zero,
    or_iff_right hd_ne, Real.log_eq_zero,
    or_iff_right habs_pos.ne', or_iff_left (by linarith : |H.det| ≠ -1),
    abs_det_eq_one_iff_isPermutationMatrix hH]

/-- For nonempty feature dimension `D` and non-singular `H ∈ doublyStochastic ℝ S`, strict
differential entropy reduction holds if and only if `H` is not a permutation matrix. -/
theorem vecDiffEntropy_mul_lt_iff_not_isPermutationMatrix {Ω S D : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [Fintype D] [Nonempty D] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Matrix S D ℝ} (hZ : AEMeasurable Z P) (hAC : P.map (fun ω ↦ (Z ω).vec) ≪ volume)
    (hInt : Integrable (fun z ↦
      ((P.map fun ω ↦ (Z ω).vec).rnDeriv volume z).toReal *
        Real.log (((P.map fun ω ↦ (Z ω).vec).rnDeriv volume z).toReal)) volume)
    {H : Matrix S S ℝ} (hH : H ∈ doublyStochastic ℝ S) (hDet : H.det ≠ 0) :
    vecDiffEntropy P (fun ω ↦ H * Z ω) < vecDiffEntropy P Z ↔ ¬ H.IsPermutationMatrix := by
  rw [← vecDiffEntropy_mul_eq_iff_isPermutationMatrix P hZ hAC hInt hH hDet]
  exact ⟨ne_of_lt, lt_of_le_of_ne (vecDiffEntropy_mul_le_of_mem_doublyStochastic P hZ hAC hInt hH
    hDet)⟩

end StreamMixingEntropy

/-! ### Ideal vs. Model-Based Entropy Bottleneck Bit Rates -/

section EntropyBottleneckRates

/-- Ideal entropy-coding bit rate `H_2(p)` of a quantized feature distribution `p : PMF α`. -/
noncomputable def ebIdealRate {α : Type*} [Fintype α] (p : PMF α) : ℝ :=
  InformationTheory.pmfEntropyBase 2 p

theorem ebIdealRate_def {α : Type*} [Fintype α] :
    ebIdealRate (α := α) = InformationTheory.pmfEntropyBase 2 := by rfl

@[simp, grind =]
theorem ebIdealRate_apply {α : Type*} [Fintype α] (p : PMF α) :
    ebIdealRate p = InformationTheory.pmfEntropyBase 2 p := by rfl

/-- Realized entropy-bottleneck bit rate `∑ z, -p(z) log_2 q(z)` under true feature distribution
`p : PMF α` and parametric entropy-model prior `q : PMF α`. -/
noncomputable def ebModelRate {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  ∑ z : α, -(p z).toReal * Real.logb 2 (q z).toReal

theorem ebModelRate_def {α : Type*} [Fintype α] (p q : PMF α) :
    ebModelRate p q = ∑ z : α, -(p z).toReal * Real.logb 2 (q z).toReal := by rfl

@[simp, grind =]
theorem ebModelRate_apply {α : Type*} [Fintype α] (p q : PMF α) :
    ebModelRate p q = ∑ z : α, -(p z).toReal * Real.logb 2 (q z).toReal := by rfl

/-- Extended-nonnegative-real cross-entropy decomposition of the ideal entropy-bottleneck rate and
measure-theoretic Kullback-Leibler divergence on `⊤`. -/
theorem pmfCrossEntropy_eq_ofReal_log_two_mul_ebIdealRate_add_klDiv_top {α : Type*} [Fintype α]
    (p q : PMF α) :
    InformationTheory.pmfCrossEntropy p q =
      ENNReal.ofReal (Real.log 2 * ebIdealRate p) +
        @InformationTheory.klDiv α ⊤ (@PMF.toMeasure α ⊤ p) (@PMF.toMeasure α ⊤ q) := by
  rw [InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top p q, ebIdealRate_apply,
    InformationTheory.pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase (by decide : 2 ≤ 2) p,
    Nat.cast_ofNat]

/-- When `p.support ⊆ q.support`, natural-nat discrete cross-entropy `pmfCrossEntropy p q` equals
`ENNReal.ofReal (Real.log 2 * ebModelRate p q)`. -/
theorem pmfCrossEntropy_eq_ofReal_log_two_mul_ebModelRate {α : Type*} [Fintype α]
    {p q : PMF α} (hsub : p.support ⊆ q.support) :
    InformationTheory.pmfCrossEntropy p q =
      ENNReal.ofReal (Real.log 2 * ebModelRate p q) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [InformationTheory.pmfCrossEntropy_fintype hsub, ebModelRate_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Real.logb]
  exact (show Real.log 2 * (-(p z).toReal * (Real.log (q z).toReal / Real.log 2)) =
    -(p z).toReal * Real.log (q z).toReal * Real.log 2 / Real.log 2 by ring).trans
    (mul_div_cancel_right₀ _ hlog2) |>.symm

/-- Decomposition of the realized entropy-bottleneck bit rate into the ideal entropy rate plus
base-`2` Kullback-Leibler divergence when `p.support ⊆ q.support`:
`ebModelRate p q = ebIdealRate p + discreteKLDiv p q / Real.log 2`. -/
theorem ebModelRate_eq_ebIdealRate_add_klDiv {α : Type*} [Fintype α] {p q : PMF α}
    (hsub : p.support ⊆ q.support) :
    ebModelRate p q =
      ebIdealRate p +
        InformationTheory.discreteKLDiv (fun z ↦ (p z).toReal) (fun z ↦ (q z).toReal) /
          Real.log 2 := by
  rw [ebModelRate_def, ebIdealRate_apply, InformationTheory.pmfEntropyBase_def,
    InformationTheory.discreteKLDiv_eq_sum, Nat.cast_ofNat, ← add_div, ← Finset.sum_add_distrib]
  have hdiv : (∑ z : α, -(p z).toReal * Real.logb 2 (q z).toReal) =
      (∑ z : α, -(p z).toReal * Real.log (q z).toReal) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Real.logb, mul_div_assoc]
  rw [hdiv]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hpz : p z = 0
  · simp [hpz]
  · have hqz : q z ≠ 0 := hsub ((p.mem_support_iff z).mpr hpz)
    have hp_ne : (p z).toReal ≠ 0 := (ENNReal.toReal_pos hpz (p.apply_ne_top z)).ne'
    have hq_ne : (q z).toReal ≠ 0 := (ENNReal.toReal_pos hqz (q.apply_ne_top z)).ne'
    rw [Real.negMulLog, Real.log_div hp_ne hq_ne]
    ring

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ z : α, (p z).toReal = 1 := by
  have hsum : ∑ z : α, p z = 1 := by simpa [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum fun z _ ↦ p.apply_ne_top z, hsum, ENNReal.toReal_one]

/-- Gibbs rate optimality: whenever `p.support ⊆ q.support`, the ideal entropy rate is a lower
bound on the model-based rate (`ebIdealRate p ≤ ebModelRate p q`). -/
theorem ebIdealRate_le_ebModelRate {α : Type*} [Fintype α] {p q : PMF α}
    (hsub : p.support ⊆ q.support) :
    ebIdealRate p ≤ ebModelRate p q := by
  rw [ebModelRate_eq_ebIdealRate_add_klDiv hsub]
  have hsupp : ∀ z : α, (q z).toReal = 0 → (p z).toReal = 0 := fun z hq0 ↦ by
    have hqz : q z = 0 :=
      ((ENNReal.toReal_eq_zero_iff (q z)).mp hq0).resolve_right (q.apply_ne_top z)
    have hpz : p z = 0 := by
      by_contra hp_ne
      exact (hsub ((p.mem_support_iff z).mpr hp_ne)) hqz
    simp [hpz]
  have hkl : 0 ≤ InformationTheory.discreteKLDiv (fun z ↦ (p z).toReal) (fun z ↦ (q z).toReal) :=
    InformationTheory.discreteKLDiv_nonneg
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (pmf_sum_toReal_eq_one p) (pmf_sum_toReal_eq_one q) hsupp
  exact le_add_of_nonneg_right (div_nonneg hkl (Real.log_pos one_lt_two).le)

/-- When `p.support ⊆ q.support`, the model-based rate achieves the ideal rate
(`ebModelRate p q = ebIdealRate p`) if and only if the modeled distribution matches the true
distribution (`p = q`). -/
theorem ebModelRate_eq_ebIdealRate_iff {α : Type*} [Fintype α] {p q : PMF α}
    (hsub : p.support ⊆ q.support) :
    ebModelRate p q = ebIdealRate p ↔ p = q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by
    subst h
    rw [ebModelRate_eq_ebIdealRate_add_klDiv Set.Subset.rfl, InformationTheory.discreteKLDiv_self,
      zero_div, add_zero]⟩
  have hp_fin : InformationTheory.pmfShannonEntropy p ≠ ∞ := by
    rw [InformationTheory.pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase (by decide : 2 ≤ 2) p]
    exact ENNReal.ofReal_ne_top
  refine (InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_iff hp_fin).mp ?_
  rw [pmfCrossEntropy_eq_ofReal_log_two_mul_ebModelRate hsub, heq, ebIdealRate_apply,
    InformationTheory.pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase (by decide : 2 ≤ 2) p,
    Nat.cast_ofNat]

/-- Expected per-sample factorized entropy-bottleneck coding length `ebCodeLength` under `p`
coincides with `ebModelRate p (PMF.pi q)` for a coordinatewise factorized prior `PMF.pi q`
satisfying `p.support ⊆ (PMF.pi q).support`. -/
theorem sum_mul_ebCodeLength_eq_ebModelRate_pi {K β : Type*} [DecidableEq K] [Fintype K]
    [Fintype β] {p : PMF (K → β)} {q : K → PMF β} (hsub : p.support ⊆ (PMF.pi q).support) :
    ∑ z : K → β, (p z).toReal * ebCodeLength (fun i b ↦ (q i b).toReal) z =
      ebModelRate p (PMF.pi q) := by
  rw [ebModelRate_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hpz : p z = 0
  · simp [hpz]
  · have hz_pi : z ∈ (PMF.pi q).support := hsub ((p.mem_support_iff z).mpr hpz)
    rw [PMF.support_pi] at hz_pi
    have hqi_ne : ∀ i : K, (q i (z i)).toReal ≠ 0 := fun i ↦ by
      have hqi0 : q i (z i) ≠ 0 := (q i).mem_support_iff (z i) |>.mp (hz_pi i trivial)
      exact (ENNReal.toReal_pos hqi0 ((q i).apply_ne_top (z i))).ne'
    rw [ebCodeLength_apply, PMF.pi_apply, ENNReal.toReal_prod, Real.logb,
      Real.log_prod (fun i _ ↦ hqi_ne i), Finset.sum_div, Finset.mul_sum]
    have hneg : -(p z).toReal * ∑ i : K, Real.log (q i (z i)).toReal / Real.log 2 =
        ∑ i : K, (p z).toReal * -Real.logb 2 (q i (z i)).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.logb]
      ring
    exact hneg.symm

end EntropyBottleneckRates

/-! ### Joint Intended-Domain Non-Vacuity Witness on $S = 4$, $D = 2$ -/

section JointNonVacuity

/-- Uniform probability measure on the unit hypercube `[0, 1]^{Fin 2 × Fin 4}` in
`Fin 2 × Fin 4 → ℝ`. -/
noncomputable def unitCubeMeasureFin2Fin4 : Measure (Fin 2 × Fin 4 → ℝ) :=
  Measure.pi fun _ : Fin 2 × Fin 4 ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

theorem unitCubeMeasureFin2Fin4_def :
    unitCubeMeasureFin2Fin4 =
      Measure.pi fun _ : Fin 2 × Fin 4 ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
  rfl

/-- Canonical continuous random `4 × 2` stream-feature matrix on `Fin 2 × Fin 4 → ℝ` whose
columnwise vectorization `vec` is the identity map. -/
def unitCubeMatrixFin4Fin2 (ω : Fin 2 × Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun s j ↦ ω (j, s)

theorem unitCubeMatrixFin4Fin2_def (ω : Fin 2 × Fin 4 → ℝ) :
    unitCubeMatrixFin4Fin2 ω = Matrix.of fun s j ↦ ω (j, s) := by rfl

@[simp, grind =]
theorem unitCubeMatrixFin4Fin2_apply (ω : Fin 2 × Fin 4 → ℝ) (s : Fin 4) (j : Fin 2) :
    unitCubeMatrixFin4Fin2 ω s j = ω (j, s) := by rfl

/-- `unitCubeMeasureFin2Fin4` is a genuine probability measure on `Fin 2 × Fin 4 → ℝ`. -/
instance instIsProbabilityMeasureUnitCubeFin2Fin4 :
    IsProbabilityMeasure unitCubeMeasureFin2Fin4 := by
  rw [unitCubeMeasureFin2Fin4_def]
  have _ : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  infer_instance

/-- Joint intended-domain non-vacuity witness on `S = Fin 4`, `D = Fin 2`: the uniform unit-cube
law `unitCubeMeasureFin2Fin4`, random feature matrix `unitCubeMatrixFin4Fin2`, and strictly mixing
matrix `strictMixingFin4` jointly satisfy all regularity and non-singularity hypotheses while
exhibiting strict differential entropy decrease (`-2 * log 2 < 0`). -/
theorem unitCube_strictMixingFin4_joint_nonvacuity :
    Measurable unitCubeMatrixFin4Fin2 ∧
      unitCubeMeasureFin2Fin4.map (fun ω ↦ (unitCubeMatrixFin4Fin2 ω).vec) ≪ volume ∧
      Integrable (fun z ↦
        ((unitCubeMeasureFin2Fin4.map
          fun ω ↦ (unitCubeMatrixFin4Fin2 ω).vec).rnDeriv volume z).toReal *
          Real.log (((unitCubeMeasureFin2Fin4.map
            fun ω ↦ (unitCubeMatrixFin4Fin2 ω).vec).rnDeriv volume z).toReal)) volume ∧
      IsNonsingularDoublyStochastic strictMixingFin4 ∧
      ¬ strictMixingFin4.IsPermutationMatrix ∧
      vecDiffEntropy unitCubeMeasureFin2Fin4
        (fun ω ↦ strictMixingFin4 * unitCubeMatrixFin4Fin2 ω) <
        vecDiffEntropy unitCubeMeasureFin2Fin4 unitCubeMatrixFin4Fin2 := by
  have hMeas : Measurable unitCubeMatrixFin4Fin2 :=
    Measurable.of_eval_matrix _ fun s j ↦ measurable_pi_apply (j, s)
  have hvec_id : (fun ω ↦ (unitCubeMatrixFin4Fin2 ω).vec) = id :=
    funext fun ω ↦ funext fun ⟨j, s⟩ ↦ rfl
  let Q : Set (Fin 2 × Fin 4 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hP_eq : unitCubeMeasureFin2Fin4 = (volume : Measure (Fin 2 × Fin 4 → ℝ)).restrict Q := by
    rw [unitCubeMeasureFin2Fin4_def, ← Measure.restrict_pi_pi, ← volume_pi]
  have hmap_eq :
      unitCubeMeasureFin2Fin4.map (fun ω ↦ (unitCubeMatrixFin4Fin2 ω).vec) =
        (volume : Measure (Fin 2 × Fin 4 → ℝ)).restrict Q := by
    rw [hvec_id, Measure.map_id, hP_eq]
  have hAC : unitCubeMeasureFin2Fin4.map (fun ω ↦ (unitCubeMatrixFin4Fin2 ω).vec) ≪ volume := by
    rw [hmap_eq]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hae_zero :
      (fun z ↦
        ((unitCubeMeasureFin2Fin4.map
          fun ω ↦ (unitCubeMatrixFin4Fin2 ω).vec).rnDeriv volume z).toReal *
          Real.log (((unitCubeMeasureFin2Fin4.map
            fun ω ↦ (unitCubeMatrixFin4Fin2 ω).vec).rnDeriv volume z).toReal)) =ᵐ[volume] 0 := by
    rw [hmap_eq]
    refine (Measure.rnDeriv_restrict_self (volume : Measure (Fin 2 × Fin 4 → ℝ)) hQ).mono
      fun z hz ↦ ?_
    dsimp only [Pi.zero_apply]
    rw [hz]
    by_cases hzq : z ∈ Q <;> simp [hzq]
  have hInt :
      Integrable (fun z ↦
        ((unitCubeMeasureFin2Fin4.map
          fun ω ↦ (unitCubeMatrixFin4Fin2 ω).vec).rnDeriv volume z).toReal *
          Real.log (((unitCubeMeasureFin2Fin4.map
            fun ω ↦ (unitCubeMatrixFin4Fin2 ω).vec).rnDeriv volume z).toReal)) volume :=
    (integrable_zero _ _ volume).congr hae_zero.symm
  have hNonsing : IsNonsingularDoublyStochastic strictMixingFin4 :=
    isNonsingularDoublyStochastic_strictMixingFin4
  have hNotPerm : ¬ strictMixingFin4.IsPermutationMatrix :=
    not_isPermutationMatrix_strictMixingFin4
  have hLt :
      vecDiffEntropy unitCubeMeasureFin2Fin4
        (fun ω ↦ strictMixingFin4 * unitCubeMatrixFin4Fin2 ω) <
        vecDiffEntropy unitCubeMeasureFin2Fin4 unitCubeMatrixFin4Fin2 :=
    (vecDiffEntropy_mul_lt_iff_not_isPermutationMatrix unitCubeMeasureFin2Fin4
      hMeas.aemeasurable hAC hInt hNonsing.mem_doublyStochastic hNonsing.det_ne_zero).mpr hNotPerm
  exact ⟨hMeas, hAC, hInt, hNonsing, hNotPerm, hLt⟩

end JointNonVacuity

end Papers.arxiv_2608_13253
