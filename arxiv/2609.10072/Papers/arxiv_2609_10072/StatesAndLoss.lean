module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, Ayanava Dasgupta, Naqueeb
   Ahmad Warsi, "Haar-Bayesian Pure-State Prediction under Relative-Entropy Loss:
   Arbitrary-Effect Reduction and Global Optimality", arXiv:2609.10072 (v1),
   https://arxiv.org/abs/2609.10072v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.PlanarCocycle
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import TauCeti.LinearAlgebra.Projectivization.HermitianProjector
public import TauCeti.Topology.Algebra.Projectivization

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.PointSpectrum
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Geometry.RealAlgebraic.HermitianProjectorEmbedding
import TauCeti.Topology.Instances.Matrix

/-!
# Pure States, Density-State Polish Topology, and Relative-Entropy Loss

Formalizes the quantum-state and relative-entropy loss foundations for `arXiv:2609.10072v1`
(Section 2, Subsection 2.1), under standard Lean axioms.

## Main declarations

- `pureState`, `IsPureState`, `nCopyPureState`, `DensityState`: pure-state rank-one projectors on
  `ℙ ℂ (ι → ℂ)`, their `n`-copy tensor powers, and the compact Polish space of density matrices.
- `kerProjector`, `matrixReLoss`, `reLoss`: kernel orthogonal projection, Umegaki relative-entropy
  loss in `ℝ≥0∞` (retaining `⊤` outside support), entropy continuity, and joint Borel
  measurability.

## Source correspondence

- `main.tex`: Subsection `subsec:general_model` (L221-260).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Topology Filter
open scoped ENNReal Kronecker ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2609_10072

/-! ### 1. Pure states, `n`-copy tensor powers, and density-matrix carriers -/

section PureStates

/-- Polish structure on `Matrix ι ι ℂ` for finite `ι`. -/
private lemma polishSpace_matrix_complex {ι : Type*} [Finite ι] : PolishSpace (Matrix ι ι ℂ) :=
  inferInstanceAs (PolishSpace (ι → ι → ℂ))

/-- Polish structure on `ℙ ℂ (ι → ℂ)` induced by the closed embedding `hermitianProjector`. -/
scoped instance instPolishSpaceProjectivization {ι : Type*} [Finite ι] :
    PolishSpace (ℙ ℂ (ι → ℂ)) := by
  have := Fintype.ofFinite ι
  have := polishSpace_matrix_complex (ι := ι)
  exact (Projectivization.isClosedEmbedding_hermitianProjector (ι := ι) (𝕜 := ℂ)).polishSpace

/-- Borel structure on `ℙ ℂ (ι → ℂ)` inherited from the quotient measurable structure. -/
scoped instance instBorelSpaceProjectivization {ι : Type*} [Finite ι] :
    BorelSpace (ℙ ℂ (ι → ℂ)) := by
  have := Fintype.ofFinite ι
  exact Projectivization.instBorelSpace

/-- Standard Borel structure on `ℙ ℂ (ι → ℂ)` from its Polish Borel topology. -/
scoped instance instStandardBorelSpaceProjectivization {ι : Type*} [Finite ι] :
    StandardBorelSpace (ℙ ℂ (ι → ℂ)) :=
  inferInstance

variable {ι : Type*} [Fintype ι]

/-- The pure density matrix `ρ_φ = |φ⟩⟨φ|` associated with a projective ray `φ : ℙ ℂ (ι → ℂ)`. -/
def pureState (φ : ℙ ℂ (ι → ℂ)) : Matrix ι ι ℂ :=
  Projectivization.hermitianProjector φ

theorem pureState_def (φ : ℙ ℂ (ι → ℂ)) :
    pureState φ = Projectivization.hermitianProjector φ := by rfl

@[simp]
theorem pureState_mk (x : ι → ℂ) (hx : x ≠ 0) :
    pureState (Projectivization.mk ℂ x hx) = TauCeti.rankOneHermitianProjector x := by
  rw [pureState_def, Projectivization.hermitianProjector_mk]

theorem pureState_isStarProjection (φ : ℙ ℂ (ι → ℂ)) : IsStarProjection (pureState φ) :=
  (TauCeti.mem_hermitianProjectorLocus.mp
    (Projectivization.hermitianProjector_mem_hermitianProjectorLocus φ)).1

theorem pureState_isHermitian (φ : ℙ ℂ (ι → ℂ)) : (pureState φ).IsHermitian :=
  (pureState_isStarProjection φ).isSelfAdjoint

theorem pureState_posSemidef (φ : ℙ ℂ (ι → ℂ)) : (pureState φ).PosSemidef := by
  have hsp := pureState_isStarProjection φ
  have hmul : (pureState φ)ᴴ * pureState φ = pureState φ := by
    change star (pureState φ) * pureState φ = pureState φ
    rw [hsp.isSelfAdjoint.star_eq]
    exact hsp.isIdempotentElem
  rw [← hmul]
  exact Matrix.posSemidef_conjTranspose_mul_self (pureState φ)

@[simp]
theorem pureState_trace (φ : ℙ ℂ (ι → ℂ)) : (pureState φ).trace = 1 :=
  (TauCeti.mem_hermitianProjectorLocus.mp
    (Projectivization.hermitianProjector_mem_hermitianProjectorLocus φ)).2

theorem pureState_isDensityMatrix (φ : ℙ ℂ (ι → ℂ)) : (pureState φ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨pureState_posSemidef φ, pureState_trace φ⟩

@[simp]
theorem pureState_mul_self (φ : ℙ ℂ (ι → ℂ)) : pureState φ * pureState φ = pureState φ :=
  (pureState_isStarProjection φ).isIdempotentElem

/-- Every eigenvalue of a pure-state projector `pureState φ` is `0` or `1`. -/
theorem pureState_eigenvalue_zero_or_one [DecidableEq ι] (φ : ℙ ℂ (ι → ℂ)) (i : ι) :
    (pureState_isHermitian φ).eigenvalues i = 0 ∨
      (pureState_isHermitian φ).eigenvalues i = 1 := by
  have hH := pureState_isHermitian φ
  have heig := hH.mulVec_eigenvectorBasis i
  have hsq : (pureState φ * pureState φ) *ᵥ ⇑(hH.eigenvectorBasis i) =
      (hH.eigenvalues i * hH.eigenvalues i) • ⇑(hH.eigenvectorBasis i) := by
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul]
  rw [pureState_mul_self, heig] at hsq
  have hne : (⇑(hH.eigenvectorBasis i) : ι → ℂ) ≠ 0 := by
    intro h0
    have hnorm := hH.eigenvectorBasis.orthonormal.1 i
    have hb0 : hH.eigenvectorBasis i = 0 := by ext j; exact congrFun h0 j
    simp [hb0] at hnorm
  have hreq : hH.eigenvalues i = hH.eigenvalues i * hH.eigenvalues i :=
    smul_left_injective ℝ hne hsq
  have hsub : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hsub with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

@[simp]
theorem vonNeumannEntropy_pureState [DecidableEq ι] (φ : ℙ ℂ (ι → ℂ)) :
    (pureState φ).vonNeumannEntropy = 0 := by
  rw [(pureState_isHermitian φ).vonNeumannEntropy_eq_sum_negMulLog]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases pureState_eigenvalue_zero_or_one φ i with h0 | h1
  · simp [h0]
  · simp [h1]

theorem continuous_pureState : Continuous (pureState (ι := ι)) :=
  Projectivization.continuous_hermitianProjector

theorem pureState_injective : Function.Injective (pureState (ι := ι)) :=
  Projectivization.hermitianProjector_injective

theorem isClosedEmbedding_pureState : IsClosedEmbedding (pureState (ι := ι)) :=
  Projectivization.isClosedEmbedding_hermitianProjector

theorem measurable_pureState : Measurable (pureState (ι := ι)) :=
  continuous_pureState.measurable

/-- Predicate characterizing pure density matrices as images of projective rays. -/
def IsPureState (ρ : Matrix ι ι ℂ) : Prop :=
  ∃ φ : ℙ ℂ (ι → ℂ), ρ = pureState φ

theorem isPureState_def (ρ : Matrix ι ι ℂ) :
    IsPureState ρ ↔ ∃ φ : ℙ ℂ (ι → ℂ), ρ = pureState φ := by rfl

theorem isPureState_iff {ρ : Matrix ι ι ℂ} :
    IsPureState ρ ↔ IsStarProjection ρ ∧ ρ.trace = 1 := by
  rw [isPureState_def, ← TauCeti.mem_hermitianProjectorLocus,
    ← Projectivization.range_hermitianProjector (ι := ι) (𝕜 := ℂ)]
  simp only [Set.mem_range, pureState_def, eq_comm]

theorem IsPureState.isDensityMatrix {ρ : Matrix ι ι ℂ} (hρ : IsPureState ρ) :
    ρ.IsDensityMatrix := by
  obtain ⟨φ, rfl⟩ := hρ
  exact pureState_isDensityMatrix φ

theorem pureState_isPureState (φ : ℙ ℂ (ι → ℂ)) : IsPureState (pureState φ) :=
  ⟨φ, rfl⟩

/-- The `n`-copy tensor power state `ρ_φ^{\otimes n}` on `Fin n → ι`. -/
def nCopyPureState (n : ℕ) (φ : ℙ ℂ (ι → ℂ)) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.piKronecker fun _ : Fin n ↦ pureState φ

theorem nCopyPureState_def (n : ℕ) (φ : ℙ ℂ (ι → ℂ)) :
    nCopyPureState n φ = Matrix.piKronecker fun _ : Fin n ↦ pureState φ := by rfl

@[simp]
theorem nCopyPureState_apply (n : ℕ) (φ : ℙ ℂ (ι → ℂ)) (a b : Fin n → ι) :
    nCopyPureState n φ a b = ∏ k : Fin n, pureState φ (a k) (b k) := by
  rw [nCopyPureState_def, Matrix.piKronecker_apply]

theorem nCopyPureState_isHermitian (n : ℕ) (φ : ℙ ℂ (ι → ℂ)) :
    (nCopyPureState n φ).IsHermitian :=
  Matrix.IsHermitian.piKronecker fun _ ↦ pureState_isHermitian φ

theorem nCopyPureState_posSemidef (n : ℕ) (φ : ℙ ℂ (ι → ℂ)) :
    (nCopyPureState n φ).PosSemidef := by
  classical
  exact Matrix.PosSemidef.piKronecker fun _ ↦ pureState_posSemidef φ

@[simp]
theorem nCopyPureState_trace (n : ℕ) (φ : ℙ ℂ (ι → ℂ)) :
    (nCopyPureState n φ).trace = 1 := by
  classical
  simp [nCopyPureState_def, Matrix.trace_piKronecker, pureState_trace]

theorem nCopyPureState_isDensityMatrix (n : ℕ) (φ : ℙ ℂ (ι → ℂ)) :
    (nCopyPureState n φ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨nCopyPureState_posSemidef n φ, nCopyPureState_trace n φ⟩

theorem continuous_nCopyPureState (n : ℕ) : Continuous (nCopyPureState (ι := ι) n) := by
  have hps : ∀ i j : ι, Continuous (fun φ : ℙ ℂ (ι → ℂ) ↦ pureState φ i j) :=
    fun i j ↦ ((continuous_apply j).comp (continuous_apply i)).comp continuous_pureState
  refine continuous_matrix fun a b ↦ ?_
  simp only [nCopyPureState_apply]
  fun_prop

theorem measurable_nCopyPureState (n : ℕ) : Measurable (nCopyPureState (ι := ι) n) :=
  (continuous_nCopyPureState n).measurable

end PureStates

/-- The subtype of single-copy density matrices `S(H) ⊂ Matrix ι ι ℂ`. -/
abbrev DensityState (ι : Type*) [Fintype ι] :=
  {σ : Matrix ι ι ℂ // σ.IsDensityMatrix}

section DensityStates

variable {ι : Type*} [Fintype ι]

theorem isClosed_setOf_isDensityMatrix :
    IsClosed {σ : Matrix ι ι ℂ | σ.IsDensityMatrix} := by
  have htr : IsClosed {σ : Matrix ι ι ℂ | σ.trace = 1} :=
    isClosed_eq (Continuous.matrix_trace continuous_id) continuous_const
  have hpsd : IsClosed {σ : Matrix ι ι ℂ | σ.PosSemidef} := by
    have heq : {σ : Matrix ι ι ℂ | σ.PosSemidef} =
        {σ | σᴴ = σ} ∩ ⋂ x : ι → ℂ, {σ | 0 ≤ (star x ⬝ᵥ σ *ᵥ x).re} := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro hσ
        exact ⟨hσ.isHermitian, fun x ↦ (Complex.le_def.mp (hσ.dotProduct_mulVec_nonneg x)).1⟩
      · rintro ⟨hH, hx⟩
        refine ⟨hH, fun x ↦ ?_⟩
        have h1 : star ⇑x ⬝ᵥ σ *ᵥ ⇑x = ∑ i, ∑ j, star (x i) * σ i j * x j := by
          simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
        have hs : star (star ⇑x ⬝ᵥ σ *ᵥ ⇑x) = star ⇑x ⬝ᵥ σ *ᵥ ⇑x := by
          rw [h1]
          simp only [star_sum, star_mul, star_star]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hji : star (σ j i) = σ i j := by simpa using congrFun (congrFun hH i) j
          rw [hji]
          ring
        have hsum_eq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * σ i j * xj) =
            star ⇑x ⬝ᵥ σ *ᵥ ⇑x := by
          rw [h1, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        rw [hsum_eq]
        exact Complex.le_def.mpr ⟨by simpa using hx ⇑x,
          by simpa using (Complex.conj_eq_iff_im.mp hs).symm⟩
    rw [heq]
    refine (isClosed_eq (Continuous.matrix_conjTranspose continuous_id) continuous_id).inter ?_
    refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
    have hquad_cont : Continuous (fun σ : Matrix ι ι ℂ ↦ (star x ⬝ᵥ σ *ᵥ x).re) := by
      simp only [dotProduct, mulVec]
      fun_prop
    exact hquad_cont
  simpa only [Matrix.isDensityMatrix_iff, Set.ofPred_and] using hpsd.inter htr

/-- Entrywise norm bound `‖σ i j‖ ≤ 2` for every density matrix `σ`. -/
theorem densityMatrix_entry_norm_le_two {σ : Matrix ι ι ℂ} (hσ : σ.IsDensityMatrix)
    (i j : ι) : ‖σ i j‖ ≤ 2 := by
  classical
  have hdiag : ∀ k : ι, 0 ≤ (σ k k).re ∧ (σ k k).re ≤ 1 := by
    intro k
    have hk : 0 ≤ (σ k k).re := (Complex.le_def.mp (hσ.posSemidef.diag_nonneg (i := k))).1
    have hsum : ∑ l : ι, (σ l l).re = 1 := by
      simpa [Matrix.trace] using congrArg Complex.re hσ.trace
    refine ⟨hk, ?_⟩
    rw [← hsum]
    exact Finset.single_le_sum (f := fun l ↦ (σ l l).re)
      (fun l _ ↦ (Complex.le_def.mp (hσ.posSemidef.diag_nonneg (i := l))).1) (Finset.mem_univ k)
  by_cases hij : i = j
  · subst hij
    have him : (σ i i).im = 0 :=
      Complex.conj_eq_iff_im.mp (by simpa using hσ.isHermitian.apply i i)
    have hnorm : ‖σ i i‖ = |(σ i i).re| := by
      conv_lhs => rw [← Complex.re_add_im (σ i i), him]
      simp
    rw [hnorm, abs_of_nonneg (hdiag i).1]
    linarith [(hdiag i).2]
  · have hquad : ∀ z : ℂ, 0 ≤ ‖z‖ ^ 2 * (σ i i).re + (σ j j).re + 2 * (z * σ i j).re := by
      intro z
      let w : ι → ℂ := Pi.single i (star z) + Pi.single j 1
      have hw : 0 ≤ (star w ⬝ᵥ σ *ᵥ w).re := by
        simpa using (Complex.le_def.mp (hσ.posSemidef.dotProduct_mulVec_nonneg w)).1
      have hw_mul : σ *ᵥ w = star z • σ.col i + σ.col j := by
        simp [w, mulVec_add, mulVec_single]
      have hexpw : star w ⬝ᵥ σ *ᵥ w =
          (z * star z) * σ i i + σ j j + z * σ i j + star z * σ j i := by
        rw [hw_mul]
        simp only [w, star_add, add_dotProduct, dotProduct_add]
        have h1 : star (Pi.single i (star z)) ⬝ᵥ (star z • σ.col i) = (z * star z) * σ i i := by
          simp; ring
        have h2 : star (Pi.single i (star z)) ⬝ᵥ σ.col j = z * σ i j := by simp
        have h3 : star (Pi.single j (1 : ℂ)) ⬝ᵥ (star z • σ.col i) = star z * σ j i := by simp
        have h4 : star (Pi.single j (1 : ℂ)) ⬝ᵥ σ.col j = σ j j := by simp
        rw [h1, h2, h3, h4]
        ring
      have hji : σ j i = star (σ i j) := (hσ.isHermitian.apply j i).symm
      have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj z
      have hzs : star z * star (σ i j) = star (z * σ i j) := by simp
      have hstar_re : (star (z * σ i j)).re = (z * σ i j).re := Complex.conj_re _
      have hrew : (star w ⬝ᵥ σ *ᵥ w).re =
          ‖z‖ ^ 2 * (σ i i).re + (σ j j).re + 2 * (z * σ i j).re := by
        rw [hexpw, hji, hzz, hzs]
        simp only [Complex.add_re, hstar_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      linarith
    have hre1 := hquad 1
    have hre2 := hquad (-1)
    have him1 := hquad (-Complex.I)
    have him2 := hquad Complex.I
    simp only [norm_one, norm_neg, Complex.norm_I, one_pow, one_mul, neg_mul, Complex.neg_re,
      Complex.I_mul_re] at hre1 hre2 him1 him2
    have habs_re : |(σ i j).re| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hdiag i).2, (hdiag j).2], by linarith [(hdiag i).2, (hdiag j).2]⟩
    have habs_im : |(σ i j).im| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hdiag i).2, (hdiag j).2], by linarith [(hdiag i).2, (hdiag j).2]⟩
    exact (Complex.norm_le_abs_re_add_abs_im (σ i j)).trans (by linarith)

theorem isCompact_setOf_isDensityMatrix :
    IsCompact {σ : Matrix ι ι ℂ | σ.IsDensityMatrix} := by
  have hcomp : IsCompact
      (Set.pi Set.univ fun _ : ι ↦ Set.pi Set.univ fun _ : ι ↦ Metric.closedBall (0 : ℂ) 2) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 2
  refine hcomp.of_isClosed_subset isClosed_setOf_isDensityMatrix fun σ hσ i _ j _ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact densityMatrix_entry_norm_le_two hσ i j

/-- Compactness of `DensityState ι`. -/
scoped instance instCompactSpaceDensityState : CompactSpace (DensityState ι) :=
  isCompact_iff_compactSpace.mp isCompact_setOf_isDensityMatrix

/-- Polish structure on `DensityState ι` as a closed subspace of `Matrix ι ι ℂ`. -/
scoped instance instPolishSpaceDensityState : PolishSpace (DensityState ι) :=
  have := polishSpace_matrix_complex (ι := ι)
  isClosed_setOf_isDensityMatrix.polishSpace

/-- Borel measurable structure on `DensityState ι`. -/
scoped instance instBorelSpaceDensityState : BorelSpace (DensityState ι) :=
  Subtype.borelSpace _

/-- Standard Borel structure on `DensityState ι`. -/
scoped instance instStandardBorelSpaceDensityState : StandardBorelSpace (DensityState ι) :=
  inferInstance

/-- Pure states embed continuously into `DensityState ι`. -/
def pureDensityState (φ : ℙ ℂ (ι → ℂ)) : DensityState ι :=
  ⟨pureState φ, pureState_isDensityMatrix φ⟩

theorem pureDensityState_def (φ : ℙ ℂ (ι → ℂ)) :
    pureDensityState φ = ⟨pureState φ, pureState_isDensityMatrix φ⟩ := by rfl

@[simp]
theorem coe_pureDensityState (φ : ℙ ℂ (ι → ℂ)) :
    (pureDensityState φ : Matrix ι ι ℂ) = pureState φ := by rfl

theorem continuous_pureDensityState : Continuous (pureDensityState (ι := ι)) :=
  continuous_pureState.subtype_mk _

theorem measurable_pureDensityState : Measurable (pureDensityState (ι := ι)) :=
  continuous_pureDensityState.measurable

end DensityStates

/-! ### 2. Kernel projector, entropy continuity, and Borel measurability of relative entropy -/

section EntropyLoss

theorem re_trace_mul_posSemidef_nonneg {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ RCLike.re (A * B).trace := by
  classical
  have hEq : A * B = cfc (fun x : ℝ ↦ x) A * cfc (fun x : ℝ ↦ x) B := by
    rw [cfc_id' ℝ A hA.1.isSelfAdjoint, cfc_id' ℝ B hB.1.isSelfAdjoint]
  rw [hEq, hA.1.re_trace_cfc_mul_cfc hB.1]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (mul_nonneg (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j)) (sq_nonneg _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuity of the von Neumann entropy on Hermitian matrices. -/
theorem continuousOn_vonNeumannEntropy_isHermitian :
    ContinuousOn (Matrix.vonNeumannEntropy (n := ι) (𝕜 := ℂ))
      {ρ : Matrix ι ι ℂ | ρ.IsHermitian} := by
  have heq : (Matrix.vonNeumannEntropy : Matrix ι ι ℂ → ℝ) =
      (fun A : Matrix ι ι ℂ ↦ RCLike.re A.trace) ∘ cfc Real.negMulLog :=
    funext Matrix.vonNeumannEntropy_def
  rw [heq]
  have htr : Continuous (fun A : Matrix ι ι ℂ ↦ RCLike.re A.trace) :=
    Complex.continuous_re.comp (Continuous.matrix_trace continuous_id)
  exact htr.comp_continuousOn (TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog)

theorem measurable_vonNeumannEntropy :
    Measurable (Matrix.vonNeumannEntropy (n := ι) (𝕜 := ℂ)) := by
  have heq : (Matrix.vonNeumannEntropy : Matrix ι ι ℂ → ℝ) =
      (fun A : Matrix ι ι ℂ ↦ RCLike.re A.trace) ∘ cfc Real.negMulLog :=
    funext Matrix.vonNeumannEntropy_def
  rw [heq]
  have htr : Measurable (fun A : Matrix ι ι ℂ ↦ RCLike.re A.trace) :=
    (Complex.continuous_re.comp (Continuous.matrix_trace continuous_id)).measurable
  exact htr.comp (TauCeti.measurable_matrix_cfc Real.continuous_negMulLog)

theorem continuous_vonNeumannEntropy_densityState :
    Continuous (fun σ : DensityState ι ↦ (σ : Matrix ι ι ℂ).vonNeumannEntropy) :=
  continuousOn_vonNeumannEntropy_isHermitian.comp_continuous continuous_subtype_val
    fun σ ↦ σ.2.isHermitian

/-- Orthogonal spectral projection `P_{ker σ} = cfc (1_{0}) σ` onto the kernel of a Hermitian
matrix `σ`. -/
def kerProjector (σ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (Set.indicator {(0 : ℝ)} 1) σ

theorem kerProjector_def (σ : Matrix ι ι ℂ) :
    kerProjector σ = cfc (Set.indicator {(0 : ℝ)} 1) σ := by rfl

theorem measurable_kerProjector : Measurable (kerProjector (ι := ι)) := by
  have heq : (kerProjector : Matrix ι ι ℂ → Matrix ι ι ℂ) = cfc (Set.indicator {(0 : ℝ)} 1) :=
    funext kerProjector_def
  rw [heq]
  exact TauCeti.measurable_matrix_cfc_indicator isClosed_singleton

theorem kerProjector_isStarProjection {σ : Matrix ι ι ℂ} :
    IsStarProjection (kerProjector σ) := by
  rw [kerProjector_def]
  by_cases hσ : σ.IsHermitian
  · have hcont : ContinuousOn (Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ)) (spectrum ℝ σ) :=
      σ.finite_real_spectrum.continuousOn _
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, ← _root_.cfc_mul _ _ σ hcont hcont]
      refine cfc_congr fun x _ ↦ ?_
      by_cases hx : x = 0 <;> simp [hx]
    · rw [isSelfAdjoint_iff, ← cfc_star]
      refine cfc_congr fun x _ ↦ ?_
      by_cases hx : x = 0 <;> simp [hx]
  · have hσ' : ¬IsSelfAdjoint σ := by rwa [← Matrix.isHermitian_iff_isSelfAdjoint]
    rw [cfc_apply_of_not_predicate σ hσ']
    exact ⟨IsIdempotentElem.zero, IsSelfAdjoint.zero _⟩

theorem kerProjector_isHermitian (σ : Matrix ι ι ℂ) : (kerProjector σ).IsHermitian :=
  kerProjector_isStarProjection.isSelfAdjoint

theorem kerProjector_posSemidef (σ : Matrix ι ι ℂ) : (kerProjector σ).PosSemidef := by
  have hsp := kerProjector_isStarProjection (σ := σ)
  have hmul : (kerProjector σ)ᴴ * kerProjector σ = kerProjector σ := by
    change star (kerProjector σ) * kerProjector σ = kerProjector σ
    rw [hsp.isSelfAdjoint.star_eq]
    exact hsp.isIdempotentElem
  rw [← hmul]
  exact Matrix.posSemidef_conjTranspose_mul_self (kerProjector σ)

theorem ker_le_iff_re_trace_mul_kerProjector_eq_zero {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ↔
      RCLike.re (ρ * kerProjector σ).trace = 0 := by
  have htr : RCLike.re (ρ * kerProjector σ).trace =
      ∑ i, ∑ j, hρ.1.eigenvalues i * (Set.indicator {(0 : ℝ)} 1 (hσ.1.eigenvalues j)) *
        ‖⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
    have hρ_id : ρ = cfc (fun x : ℝ ↦ x) ρ := (cfc_id' ℝ ρ hρ.1.isSelfAdjoint).symm
    conv_lhs => rw [kerProjector_def, hρ_id]
    exact hρ.1.re_trace_cfc_mul_cfc hσ.1 (fun x : ℝ ↦ x) (Set.indicator {(0 : ℝ)} 1)
  have hterm_nn : ∀ i j : ι, 0 ≤ hρ.1.eigenvalues i *
      (Set.indicator {(0 : ℝ)} 1 (hσ.1.eigenvalues j)) *
      ‖⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
    intro i j
    have hind : 0 ≤ (Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ) (hσ.1.eigenvalues j)) := by
      by_cases h0 : hσ.1.eigenvalues j = 0 <;> simp [h0]
    exact mul_nonneg (mul_nonneg (hρ.eigenvalues_nonneg i) hind) (sq_nonneg _)
  rw [htr, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hterm_nn i j]
  simp_rw [Finset.mem_univ, true_implies,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn _ j, Finset.mem_univ, true_implies]
  constructor
  · intro hle i j
    by_cases hj : hσ.1.eigenvalues j = 0
    · by_cases hij : ⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_ℂ = 0
      · simp [hij]
      · have hi := hρ.1.eigenvalues_eq_zero_of_inner_ne_zero hσ.1 hle hij hj
        simp [hi]
    · simp [hj]
  · intro hall v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    let w : EuclideanSpace ℂ ι := WithLp.toLp 2 v
    have hexp : w = ∑ j : ι, ⟪hσ.1.eigenvectorBasis j, w⟫_ℂ • hσ.1.eigenvectorBasis j :=
      (hσ.1.eigenvectorBasis.sum_repr' w).symm
    have hv_sum : v = ∑ j : ι, ⟪hσ.1.eigenvectorBasis j, w⟫_ℂ • ⇑(hσ.1.eigenvectorBasis j) := by
      simpa [w] using congrArg WithLp.ofLp hexp
    rw [hv_sum, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.mulVec_smul]
    by_cases hj : hσ.1.eigenvalues j = 0
    · have hρvj : toEuclideanLin ρ (hσ.1.eigenvectorBasis j) = 0 := by
        rw [← hρ.1.eigenvectorBasis.sum_repr' (toEuclideanLin ρ (hσ.1.eigenvectorBasis j))]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hinner : ⟪hρ.1.eigenvectorBasis i, toEuclideanLin ρ (hσ.1.eigenvectorBasis j)⟫_ℂ =
            0 := by
          have hsymm := isSymmetric_toEuclideanLin_iff.mpr hρ.1 (hρ.1.eigenvectorBasis i)
            (hσ.1.eigenvectorBasis j)
          rw [← hsymm, hρ.1.toEuclideanLin_eigenvectorBasis, inner_smul_left]
          have hprod := hall i j
          simp only [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hj), Pi.one_apply, mul_one,
            mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hprod
          rcases hprod with hi0 | hij0
          · simp [hi0]
          · simp [hij0]
        rw [hinner, zero_smul]
      have hρvj' : ρ *ᵥ ⇑(hσ.1.eigenvectorBasis j) = 0 := by
        simpa [toLpLin_apply] using congrArg WithLp.ofLp hρvj
      rw [hρvj', smul_zero]
    · have hcoeff : ⟪hσ.1.eigenvectorBasis j, w⟫_ℂ = 0 := by
        have hsymm := isSymmetric_toEuclideanLin_iff.mpr hσ.1 (hσ.1.eigenvectorBasis j) w
        have hσw : toEuclideanLin σ w = 0 := by
          ext k; simpa [toLpLin_apply, w] using congrFun hv k
        rw [hσ.1.toEuclideanLin_eigenvectorBasis, inner_smul_left, hσw, inner_zero_right] at hsymm
        have hj' : (starRingEnd ℂ) (hσ.1.eigenvalues j : ℂ) ≠ 0 := by simpa using hj
        exact (mul_eq_zero.mp hsymm).resolve_left hj'
      rw [hcoeff, zero_smul]

theorem measurable_cfc_log :
    Measurable (cfc Real.log : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
  let F : ℕ → ℝ → ℝ := fun k t ↦
    min (|t| * ((k : ℝ) + 1)) 1 * Real.log (max |t| (((k : ℝ) + 1)⁻¹))
  have hF_cont : ∀ k : ℕ, Continuous (F k) := by
    intro k
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    refine Continuous.mul ?_ ?_
    · exact (continuous_abs.mul continuous_const).min continuous_const
    · refine Real.continuousOn_log.comp_continuous (continuous_abs.max continuous_const) ?_
      intro t
      exact ne_of_gt (lt_of_lt_of_le hk_pos (le_max_right _ _))
  have hF_tendsto : ∀ t : ℝ, Tendsto (fun k ↦ F k t) atTop (𝓝 (Real.log t)) := by
    intro t
    by_cases ht : t = 0
    · subst ht
      have h0 : (fun k ↦ F k 0) = fun _ ↦ 0 := by ext k; simp [F]
      rw [h0, Real.log_zero]
      exact tendsto_const_nhds
    · have hpos : 0 < |t| := abs_pos.mpr ht
      have hev : (fun _ : ℕ ↦ Real.log t) =ᶠ[atTop] fun k ↦ F k t := by
        have hlt : ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 1)⁻¹ < |t| := by
          simpa only [one_div] using
            tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hpos)
        filter_upwards [hlt] with k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hge : 1 ≤ |t| * ((k : ℝ) + 1) := by
          linarith [(inv_lt_iff_one_lt_mul₀' hk_pos).mp hk]
        have hle : ((k : ℝ) + 1)⁻¹ ≤ |t| := hk.le
        change Real.log t = min (|t| * ((k : ℝ) + 1)) 1 * Real.log (max |t| (((k : ℝ) + 1)⁻¹))
        rw [min_eq_right hge, max_eq_left hle, one_mul, Real.log_abs]
      exact tendsto_const_nhds.congr' hev
  exact TauCeti.measurable_matrix_cfc_of_tendsto hF_cont hF_tendsto

/-- Extended-nonnegative-real Umegaki relative entropy `(D(ρ ‖ σ)).toENNReal` between matrices. -/
def matrixReLoss (ρ σ : Matrix ι ι ℂ) : ℝ≥0∞ :=
  (Matrix.relativeEntropy ρ σ).toENNReal

theorem matrixReLoss_def (ρ σ : Matrix ι ι ℂ) :
    matrixReLoss ρ σ = (Matrix.relativeEntropy ρ σ).toENNReal := by rfl

@[simp]
theorem matrixReLoss_self (ρ : Matrix ι ι ℂ) : matrixReLoss ρ ρ = 0 := by
  simp [matrixReLoss_def]

theorem matrixReLoss_eq_top_iff {ρ σ : Matrix ι ι ℂ} :
    matrixReLoss ρ σ = ⊤ ↔ ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  rw [matrixReLoss_def, EReal.toENNReal_eq_top_iff, Matrix.relativeEntropy_eq_top_iff]

theorem matrixReLoss_of_ker_le {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    matrixReLoss ρ σ =
      ENNReal.ofReal (-ρ.vonNeumannEntropy - RCLike.re (ρ * cfc Real.log σ).trace) := by
  rw [matrixReLoss_def, hρ.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker,
    EReal.real_coe_toENNReal]

theorem matrixReLoss_posSemidef_eq_ite {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    matrixReLoss ρ σ =
      if RCLike.re (ρ * kerProjector σ).trace = 0 then
        ENNReal.ofReal (-ρ.vonNeumannEntropy - RCLike.re (ρ * cfc Real.log σ).trace)
      else ⊤ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have htr := (ker_le_iff_re_trace_mul_kerProjector_eq_zero hρ hσ).mp hker
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h htr),
      matrixReLoss_of_ker_le hρ.isHermitian hker]
  · have htr : RCLike.re (ρ * kerProjector σ).trace ≠ 0 :=
      mt (ker_le_iff_re_trace_mul_kerProjector_eq_zero hρ hσ).mpr hker
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (htr h), matrixReLoss_eq_top_iff.mpr hker]

theorem measurable_matrixReLoss_densityState :
    Measurable (fun p : DensityState ι × DensityState ι ↦
      matrixReLoss (p.1 : Matrix ι ι ℂ) (p.2 : Matrix ι ι ℂ)) := by
  have heq : (fun p : DensityState ι × DensityState ι ↦
      matrixReLoss (p.1 : Matrix ι ι ℂ) (p.2 : Matrix ι ι ℂ)) =
      fun p ↦ if RCLike.re ((p.1 : Matrix ι ι ℂ) * kerProjector (p.2 : Matrix ι ι ℂ)).trace = 0
        then ENNReal.ofReal (-(p.1 : Matrix ι ι ℂ).vonNeumannEntropy -
          RCLike.re ((p.1 : Matrix ι ι ℂ) * cfc Real.log (p.2 : Matrix ι ι ℂ)).trace)
        else ⊤ := by
    ext p
    exact matrixReLoss_posSemidef_eq_ite p.1.2.posSemidef p.2.2.posSemidef
  rw [heq]
  have hm1 : Measurable (fun p : DensityState ι × DensityState ι ↦ (p.1 : Matrix ι ι ℂ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hm2 : Measurable (fun p : DensityState ι × DensityState ι ↦ (p.2 : Matrix ι ι ℂ)) :=
    measurable_subtype_coe.comp measurable_snd
  have htr : Measurable (fun A : Matrix ι ι ℂ ↦ RCLike.re A.trace) :=
    (Complex.continuous_re.comp (Continuous.matrix_trace continuous_id)).measurable
  have hcond : MeasurableSet {p : DensityState ι × DensityState ι |
      RCLike.re ((p.1 : Matrix ι ι ℂ) * kerProjector (p.2 : Matrix ι ι ℂ)).trace = 0} :=
    measurableSet_eq_fun (htr.comp (hm1.mul (measurable_kerProjector.comp hm2))) measurable_const
  refine Measurable.ite hcond ?_ measurable_const
  refine ENNReal.measurable_ofReal.comp ?_
  exact (measurable_vonNeumannEntropy.comp hm1).neg.sub
    (htr.comp (hm1.mul (measurable_cfc_log.comp hm2)))

/-- Umegaki relative-entropy loss `D(ρ_φ ‖ σ)` in `ℝ≥0∞` between a true ray `φ` and an announced
density state `σ`. -/
def reLoss (φ : ℙ ℂ (ι → ℂ)) (σ : DensityState ι) : ℝ≥0∞ :=
  matrixReLoss (pureState φ) (σ : Matrix ι ι ℂ)

theorem reLoss_def (φ : ℙ ℂ (ι → ℂ)) (σ : DensityState ι) :
    reLoss φ σ = matrixReLoss (pureState φ) (σ : Matrix ι ι ℂ) := by rfl

theorem measurable_reLoss :
    Measurable (fun p : ℙ ℂ (ι → ℂ) × DensityState ι ↦ reLoss p.1 p.2) :=
  measurable_matrixReLoss_densityState.comp (measurable_pureDensityState.prodMap measurable_id)

theorem reLoss_of_ker_le (φ : ℙ ℂ (ι → ℂ)) (σ : DensityState ι)
    (hker : LinearMap.ker (σ : Matrix ι ι ℂ).mulVecLin ≤ LinearMap.ker (pureState φ).mulVecLin) :
    reLoss φ σ =
      ENNReal.ofReal (-RCLike.re (pureState φ * cfc Real.log (σ : Matrix ι ι ℂ)).trace) := by
  rw [reLoss_def, matrixReLoss_of_ker_le (pureState_isHermitian φ) hker,
    vonNeumannEntropy_pureState, neg_zero, zero_sub]

theorem reLoss_eq_top_iff (φ : ℙ ℂ (ι → ℂ)) (σ : DensityState ι) :
    reLoss φ σ = ⊤ ↔
      ¬LinearMap.ker (σ : Matrix ι ι ℂ).mulVecLin ≤ LinearMap.ker (pureState φ).mulVecLin := by
  rw [reLoss_def, matrixReLoss_eq_top_iff]

end EntropyLoss

end Papers.arxiv_2609_10072
