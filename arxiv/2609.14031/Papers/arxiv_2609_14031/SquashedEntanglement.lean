module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rabsan Galib Ahmed and Graeme Smith,
"No cardinality bound for squashed entanglement", arXiv:2609.14031 (v1),
https://arxiv.org/abs/2609.14031v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2609_14031.EntropyAndCMI

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Trace.Partial
import TauCeti.Topology.Instances.Matrix

/-!
# Dimensionally Bounded Squashed Entanglement and Compactness Attainment

This module formalizes zero-padding of conditioning systems, compactness of the density-matrix
state space, dimensionally bounded squashed entanglement `E_D(ρ_{AB})`, and compactness attainment
of the `D`-dimensional infimum from Rabsan Galib Ahmed and Graeme Smith,
*"No cardinality bound for squashed entanglement"* (`arXiv:2609.14031v1`):

1. **Zero-padding of conditioning systems** (`padFin`, `padIsometry`), isometric conjugation,
   and invariance of density matrices, von Neumann entropy, `AB` marginals, and conditional mutual
   information under embedding `Fin d` into `Fin D` (`d ≤ D`).
2. **Compactness of the set of density matrices** (`isClosed_setOf_isDensityMatrix`,
   `isBounded_setOf_isDensityMatrix`, `isCompact_setOf_isDensityMatrix`).
3. **Squashed entanglement and dimensionally bounded squashed entanglement** (`trivialExtension`,
   `dimBoundedSquashedEntanglement`, `squashedEntanglement`), universal CMI lower bound,
   compactness attainment (`exists_extension_eq_dimBoundedSquashedEntanglement`), antitonicity
   in `D`, and the infimum identity `squashedEntanglement_eq_iInf_dimBoundedSquashedEntanglement`.

## Main declarations

* `Papers.arxiv_2609_14031.padFin`, `Papers.arxiv_2609_14031.padIsometry`,
  `Papers.arxiv_2609_14031.isDensityMatrix_padFin`,
  `Papers.arxiv_2609_14031.condMutualInfo_padFin`.
* `Papers.arxiv_2609_14031.isCompact_setOf_isDensityMatrix`.
* `Papers.arxiv_2609_14031.dimBoundedSquashedEntanglement`,
  `Papers.arxiv_2609_14031.squashedEntanglement`,
  `Papers.arxiv_2609_14031.exists_extension_eq_dimBoundedSquashedEntanglement`,
  `Papers.arxiv_2609_14031.squashedEntanglement_eq_iInf_dimBoundedSquashedEntanglement`,
  `Papers.arxiv_2609_14031.squashedEntanglement_eq_sInf_fintype`.

## Source correspondence

* `main.tex`, Section 1 (lines 45–54):
  eq. (2) (`squashedEntanglement`), line 52 (`dimBoundedSquashedEntanglement`),
  line 53 (`squashedEntanglement_eq_iInf_dimBoundedSquashedEntanglement`).
* `main.tex`, Section 2 (line 226):
  line 226 (`exists_extension_eq_dimBoundedSquashedEntanglement`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Topology Matrix
open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2609_14031

section SquashedEntanglementDefs

/-- Zero-padding of a matrix indexed by `X × Fin d` to `X × Fin D` along `h : d ≤ D`. -/
def padFin {X : Type*} {d D : ℕ} (_h : d ≤ D)
    (M : Matrix (X × Fin d) (X × Fin d) ℂ) : Matrix (X × Fin D) (X × Fin D) ℂ :=
  fun (x₁, k₁) (x₂, k₂) ↦
    if hk₁ : k₁.1 < d then
      if hk₂ : k₂.1 < d then M (x₁, ⟨k₁.1, hk₁⟩) (x₂, ⟨k₂.1, hk₂⟩) else 0
    else 0

theorem padFin_def {X : Type*} {d D : ℕ} (h : d ≤ D) (M : Matrix (X × Fin d) (X × Fin d) ℂ) :
    padFin h M = fun (x₁, k₁) (x₂, k₂) ↦
      if hk₁ : k₁.1 < d then
        if hk₂ : k₂.1 < d then M (x₁, ⟨k₁.1, hk₁⟩) (x₂, ⟨k₂.1, hk₂⟩) else 0
      else 0 := by rfl

@[simp, grind =] theorem padFin_apply {X : Type*} {d D : ℕ} (h : d ≤ D)
    (M : Matrix (X × Fin d) (X × Fin d) ℂ) (x₁ x₂ : X) (k₁ k₂ : Fin D) :
    padFin h M (x₁, k₁) (x₂, k₂) =
      if hk₁ : k₁.1 < d then
        if hk₂ : k₂.1 < d then M (x₁, ⟨k₁.1, hk₁⟩) (x₂, ⟨k₂.1, hk₂⟩) else 0
      else 0 := by rfl

/-- The rectangular block-embedding isometry `V : Matrix (X × Fin D) (X × Fin d) ℂ` induced by
`Prod.map id (Fin.castLE h)`. -/
def padIsometry (X : Type*) [DecidableEq X] {d D : ℕ} (h : d ≤ D) :
    Matrix (X × Fin D) (X × Fin d) ℂ :=
  (1 : Matrix (X × Fin D) (X × Fin D) ℂ).submatrix id (Prod.map id (Fin.castLE h))

@[simp] theorem conjTranspose_mul_self_padIsometry (X : Type*) [Fintype X] [DecidableEq X]
    {d D : ℕ} (h : d ≤ D) :
    (padIsometry X h)ᴴ * padIsometry X h = 1 := by
  ext ⟨x₁, i₁⟩ ⟨x₂, i₂⟩
  simp only [padIsometry, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq,
    Prod.map_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Fintype.sum_eq_single (x₁, Fin.castLE h i₁)]
  · simp [Fin.castLE_inj]
  · rintro ⟨x, k⟩ hne
    have hnot : ¬(x = x₁ ∧ k = Fin.castLE h i₁) := by rintro ⟨rfl, rfl⟩; exact hne rfl
    simp [hnot]

/-- `padFin h M` equals the isometric conjugation `padIsometry X h * M * (padIsometry X h)ᴴ`. -/
theorem padFin_eq_conj {X : Type*} [Fintype X] [DecidableEq X] {d D : ℕ} (h : d ≤ D)
    (M : Matrix (X × Fin d) (X × Fin d) ℂ) :
    padFin h M = padIsometry X h * M * (padIsometry X h)ᴴ := by
  ext ⟨x₁, k₁⟩ ⟨x₂, k₂⟩
  rw [padFin_apply, Matrix.mul_apply]
  have hentry (x : X) (k : Fin D) (y : X × Fin d) :
      padIsometry X h (x, k) y = if x = y.1 ∧ k = Fin.castLE h y.2 then 1 else 0 := by
    simp [padIsometry, Matrix.one_apply, Prod.ext_iff]
  have hconj (y : X × Fin d) (x : X) (k : Fin D) :
      (padIsometry X h)ᴴ y (x, k) = if x = y.1 ∧ k = Fin.castLE h y.2 then 1 else 0 := by
    rw [conjTranspose_apply, hentry]; split_ifs <;> simp
  simp only [Matrix.mul_apply, hentry, hconj]
  split_ifs with hk₁ hk₂
  · rw [Fintype.sum_eq_single (x₂, ⟨k₂.1, hk₂⟩)]
    · rw [Fintype.sum_eq_single (x₁, ⟨k₁.1, hk₁⟩)]
      · have hk₁' : k₁ = Fin.castLE h ⟨k₁.1, hk₁⟩ := Fin.ext rfl
        have hk₂' : k₂ = Fin.castLE h ⟨k₂.1, hk₂⟩ := Fin.ext rfl
        simp [← hk₁', ← hk₂']
      · rintro ⟨x, i⟩ hne
        have : ¬(x₁ = x ∧ k₁ = Fin.castLE h i) := by rintro ⟨rfl, rfl⟩; exact hne rfl
        simp [this]
    · rintro ⟨x, j⟩ hne
      have : ¬(x₂ = x ∧ k₂ = Fin.castLE h j) := by rintro ⟨rfl, rfl⟩; exact hne rfl
      simp [this]
  · symm; refine Finset.sum_eq_zero fun y _ ↦ ?_
    have : ¬(x₂ = y.1 ∧ k₂ = Fin.castLE h y.2) := by rintro ⟨-, rfl⟩; exact hk₂ y.2.2
    simp [this]
  · symm; refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hsum0 : ∑ z : X × Fin d,
        (if x₁ = z.1 ∧ k₁ = Fin.castLE h z.2 then (1 : ℂ) else 0) * M z y = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have : ¬(x₁ = z.1 ∧ k₁ = Fin.castLE h z.2) := by rintro ⟨-, rfl⟩; exact hk₁ z.2.2
      simp [this]
    simp only [hsum0, zero_mul]

@[simp, grind =] theorem isDensityMatrix_padFin {X : Type*} [Fintype X] {d D : ℕ} (h : d ≤ D)
    {M : Matrix (X × Fin d) (X × Fin d) ℂ} :
    (padFin h M).IsDensityMatrix ↔ M.IsDensityMatrix := by
  classical
  rw [padFin_eq_conj]
  exact isDensityMatrix_conj_iff_of_conjTranspose_mul_self (conjTranspose_mul_self_padIsometry X h)

theorem IsDensityMatrix.padFin {X : Type*} [Fintype X] {d D : ℕ} (h : d ≤ D)
    {M : Matrix (X × Fin d) (X × Fin d) ℂ} (hM : M.IsDensityMatrix) :
    (Papers.arxiv_2609_14031.padFin h M).IsDensityMatrix := (isDensityMatrix_padFin h).mpr hM

@[simp, grind =] theorem vonNeumannEntropyTwo_padFin {X : Type*} [Fintype X] [DecidableEq X]
    {d D : ℕ} (h : d ≤ D) (M : Matrix (X × Fin d) (X × Fin d) ℂ) :
    (padFin h M).vonNeumannEntropyTwo = M.vonNeumannEntropyTwo := by
  rw [padFin_eq_conj,
    vonNeumannEntropyTwo_conj_of_conjTranspose_mul_self (conjTranspose_mul_self_padIsometry X h)]

@[simp, grind =] theorem partialTraceRight_padFin {X : Type*} {d D : ℕ} (h : d ≤ D)
    (M : Matrix (X × Fin d) (X × Fin d) ℂ) :
    (padFin h M).partialTraceRight = M.partialTraceRight := by
  ext x₁ x₂; rw [partialTraceRight_apply, partialTraceRight_apply]; simp only [padFin_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨Fin.castLE h,
    Fin.castLE_injective h⟩))]
  · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  · intro k _ hk
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hk
    have hnot : ¬k.1 < d := fun hlt ↦ hk ⟨⟨k.1, hlt⟩, Fin.ext rfl⟩
    simp [hnot]

variable {A B : Type*}

@[simp, grind =] theorem reducedAE_padFin [Fintype B] {d D : ℕ} (h : d ≤ D)
    (ω : Matrix ((A × B) × Fin d) ((A × B) × Fin d) ℂ) :
    reducedAE (padFin h ω) = padFin h (reducedAE ω) := by
  ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩; rw [reducedAE_apply, padFin_apply]
  simp only [padFin_apply, reducedAE_apply]; split_ifs <;> simp

@[simp, grind =] theorem reducedBE_padFin [Fintype A] {d D : ℕ} (h : d ≤ D)
    (ω : Matrix ((A × B) × Fin d) ((A × B) × Fin d) ℂ) :
    reducedBE (padFin h ω) = padFin h (reducedBE ω) := by
  ext ⟨b₁, k₁⟩ ⟨b₂, k₂⟩; rw [reducedBE_apply, padFin_apply]
  simp only [padFin_apply, reducedBE_apply]; split_ifs <;> simp

@[simp, grind =] theorem condMutualInfo_padFin [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {d D : ℕ} (h : d ≤ D)
    (ω : Matrix ((A × B) × Fin d) ((A × B) × Fin d) ℂ) :
    condMutualInfo (padFin h ω) = condMutualInfo ω := by
  have hE : (reducedE (padFin h ω)).vonNeumannEntropyTwo = (reducedE ω).vonNeumannEntropyTwo := by
    let e (n : ℕ) : Unit × Fin n ≃ Fin n := Equiv.punitProd (Fin n)
    have hsub : (reducedE (padFin h ω)).submatrix (e D) (e D) =
        padFin h ((reducedE ω).submatrix (e d) (e d)) := by
      ext ⟨⟨⟩, k₁⟩ ⟨⟨⟩, k₂⟩; rw [submatrix_apply, padFin_apply]
      simp only [e, Equiv.punitProd_apply, reducedE_apply, padFin_apply, submatrix_apply]
      split_ifs <;> simp
    simpa using congrArg Matrix.vonNeumannEntropyTwo hsub
  simp [condMutualInfo_def, hE]

section Compactness

open scoped Matrix.Norms.Elementwise

/-- The set of `m × m` complex density matrices is closed. -/
theorem isClosed_setOf_isDensityMatrix (m : Type*) [Fintype m] :
    IsClosed {ω : Matrix m m ℂ | ω.IsDensityMatrix} := by
  have heq : {ω : Matrix m m ℂ | ω.IsDensityMatrix} =
      ({ω : Matrix m m ℂ | ωᴴ = ω} ∩
        ⋂ x : m → ℂ, ({ω : Matrix m m ℂ | 0 ≤ (star x ⬝ᵥ ω *ᵥ x).re} ∩
          {ω : Matrix m m ℂ | (star x ⬝ᵥ ω *ᵥ x).im = 0})) ∩
      {ω : Matrix m m ℂ | ω.trace = 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isDensityMatrix_iff,
      posSemidef_iff_dotProduct_mulVec, IsHermitian, Complex.nonneg_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, fun x ↦ ⟨(h2 x).1, (h2 x).2.symm⟩⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, fun x ↦ ⟨(h2 x).1, (h2 x).2.symm⟩⟩, h3⟩⟩
  rw [heq]
  have hquad (x : m → ℂ) : Continuous (fun ω : Matrix m m ℂ ↦ star x ⬝ᵥ ω *ᵥ x) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  refine ((isClosed_eq (by fun_prop) continuous_id).inter ?_).inter
    (isClosed_eq (continuous_id.matrix_trace) continuous_const)
  refine isClosed_iInter fun x ↦ ?_
  exact (isClosed_le continuous_const (Complex.continuous_re.comp (hquad x))).inter
    (isClosed_eq (Complex.continuous_im.comp (hquad x)) continuous_const)

private lemma sqrt_cfc_mul_self {m : Type*} [Fintype m] [DecidableEq m]
    {ω : Matrix m m ℂ} (hω : ω.PosSemidef) :
    cfc Real.sqrt ω * cfc Real.sqrt ω = ω := by
  rw [← cfc_mul Real.sqrt Real.sqrt ω (ω.finite_real_spectrum.continuousOn _)
    (ω.finite_real_spectrum.continuousOn _)]
  refine (cfc_congr fun x hx ↦ ?_).trans (cfc_id' ℝ ω hω.isHermitian.isSelfAdjoint)
  rw [hω.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Real.mul_self_sqrt (hω.eigenvalues_nonneg i)

/-- The set of `m × m` complex density matrices is bounded in the elementwise matrix norm. -/
theorem isBounded_setOf_isDensityMatrix (m : Type*) [Fintype m] :
    Bornology.IsBounded {ω : Matrix m m ℂ | ω.IsDensityMatrix} := by
  classical
  rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix m m ℂ)]
  refine ⟨Fintype.card m, fun ω hω ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff (Nat.cast_nonneg _)]
  intro i j
  let R : Matrix m m ℂ := cfc Real.sqrt ω
  have hR_herm : R.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt ω)
  have hR_sq : R * R = ω := sqrt_cfc_mul_self hω.posSemidef
  have hdiag (k : m) : RCLike.re (ω k k) = ∑ l : m, ‖R k l‖ ^ 2 := by
    have hk := congrFun (congrFun hR_sq k) k
    have hmul : (R * R) k k = ∑ l : m, ((‖R k l‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have heq : R l k = (starRingEnd ℂ) (R k l) := (congrFun (congrFun hR_herm.eq l) k).symm
      rw [heq, Complex.mul_conj', Complex.ofReal_pow]
    rw [← hk, hmul, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ Complex.ofReal_re (‖R k l‖ ^ 2)
  have hdiag_nonneg (k : m) : 0 ≤ RCLike.re (ω k k) := by
    rw [hdiag k]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hR_le (k l : m) : ‖R k l‖ ≤ 1 := by
    have h1 : ‖R k l‖ ^ 2 ≤ RCLike.re (ω k k) := by
      rw [hdiag k]
      exact Finset.single_le_sum (fun l' _ ↦ sq_nonneg (‖R k l'‖)) (Finset.mem_univ l)
    have h2 : RCLike.re (ω k k) ≤ 1 := by
      have htr : ∑ k' : m, RCLike.re (ω k' k') = 1 := by simpa [Matrix.trace] using hω.re_trace
      rw [← htr]
      exact Finset.single_le_sum (fun k' _ ↦ hdiag_nonneg k') (Finset.mem_univ k)
    nlinarith [h1.trans h2, norm_nonneg (R k l)]
  have hij := congrFun (congrFun hR_sq i) j
  rw [← hij, Matrix.mul_apply]
  calc ‖∑ k : m, R i k * R k j‖
      ≤ ∑ k : m, ‖R i k * R k j‖ := norm_sum_le _ _
    _ = ∑ k : m, ‖R i k‖ * ‖R k j‖ := by simp
    _ ≤ ∑ _k : m, (1 : ℝ) * 1 :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul (hR_le i k) (hR_le k j) (norm_nonneg _) zero_le_one
    _ = Fintype.card m := by simp

/-- The set of `m × m` complex density matrices is compact. -/
theorem isCompact_setOf_isDensityMatrix (m : Type*) [Fintype m] :
    IsCompact {ω : Matrix m m ℂ | ω.IsDensityMatrix} :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_setOf_isDensityMatrix m, isBounded_setOf_isDensityMatrix m⟩

end Compactness

section EntanglementMeasures

/-- Product extension `ρ ⊗ |0⟩⟨0|` of a bipartite state `ρ` on `(A × B) × Fin D` for `1 ≤ D`. -/
def trivialExtension {D : ℕ} (hD : 1 ≤ D)
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix ((A × B) × Fin D) ((A × B) × Fin D) ℂ :=
  ρ ⊗ₖ Matrix.single (⟨0, hD⟩ : Fin D) ⟨0, hD⟩ 1

@[simp, grind =] theorem partialTraceRight_trivialExtension {D : ℕ} (hD : 1 ≤ D)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (trivialExtension hD ρ).partialTraceRight = ρ := by simp [trivialExtension]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
theorem isDensityMatrix_trivialExtension {D : ℕ} (hD : 1 ≤ D)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.IsDensityMatrix) :
    (trivialExtension hD ρ).IsDensityMatrix := by
  let e₀ : Fin D := ⟨0, hD⟩
  let v : Matrix (Fin D) Unit ℂ := fun i _ ↦ if e₀ = i then 1 else 0
  have hsingle : Matrix.single e₀ e₀ (1 : ℂ) = v * vᴴ := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_unique, conjTranspose_apply]
    simp only [Matrix.single, v]
    by_cases hi : e₀ = i <;> by_cases hj : e₀ = j
    · subst hi; subst hj; simp
    · subst hi; simp [hj]
    · subst hj; simp [hi]
    · simp [hi, hj]
  have hpos : (Matrix.single e₀ e₀ (1 : ℂ)).PosSemidef := by
    rw [hsingle]; exact posSemidef_self_mul_conjTranspose v
  have htr : (Matrix.single e₀ e₀ (1 : ℂ)).trace = 1 := by simp
  refine isDensityMatrix_iff.mpr ⟨hρ.posSemidef.kronecker hpos, ?_⟩
  rw [trivialExtension, trace_kronecker, hρ.trace, htr, mul_one]

/-- The **dimensionally bounded squashed entanglement** `E_D(ρ_{AB})` (`main.tex` line 52):
the infimum of `(1 / 2) I(A : B | E)_ω` over all extensions `ω` of `ρ` on a conditioning system
`E = Fin d` of dimension `1 ≤ d ≤ D`. -/
def dimBoundedSquashedEntanglement (D : ℕ)
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ d : ℕ, 1 ≤ d ∧ d ≤ D ∧
    ∃ ω : Matrix ((A × B) × Fin d) ((A × B) × Fin d) ℂ,
      ω.IsDensityMatrix ∧ ω.partialTraceRight = ρ ∧
      x = (1 / 2 : ℝ) * condMutualInfo ω}

theorem dimBoundedSquashedEntanglement_def (D : ℕ) (ρ : Matrix (A × B) (A × B) ℂ) :
    dimBoundedSquashedEntanglement D ρ =
      sInf {x : ℝ | ∃ d : ℕ, 1 ≤ d ∧ d ≤ D ∧
        ∃ ω : Matrix ((A × B) × Fin d) ((A × B) × Fin d) ℂ,
          ω.IsDensityMatrix ∧ ω.partialTraceRight = ρ ∧
          x = (1 / 2 : ℝ) * condMutualInfo ω} := by rfl

/-- The **squashed entanglement** `E_{sq}(ρ_{AB})` (`main.tex` eq. (2), line 47):
the infimum of `(1 / 2) I(A : B | E)_ω` over all finite-dimensional extensions `ω` of `ρ`. -/
def squashedEntanglement (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ d : ℕ, 1 ≤ d ∧
    ∃ ω : Matrix ((A × B) × Fin d) ((A × B) × Fin d) ℂ,
      ω.IsDensityMatrix ∧ ω.partialTraceRight = ρ ∧
      x = (1 / 2 : ℝ) * condMutualInfo ω}

theorem squashedEntanglement_def (ρ : Matrix (A × B) (A × B) ℂ) :
    squashedEntanglement ρ =
      sInf {x : ℝ | ∃ d : ℕ, 1 ≤ d ∧
        ∃ ω : Matrix ((A × B) × Fin d) ((A × B) × Fin d) ℂ,
          ω.IsDensityMatrix ∧ ω.partialTraceRight = ρ ∧
          x = (1 / 2 : ℝ) * condMutualInfo ω} := by rfl

/-- By zero-padding (`padFin`), the optimization in `dimBoundedSquashedEntanglement D ρ` over
`1 ≤ d ≤ D` equals the optimization at fixed dimension `Fin D`. -/
theorem dimBoundedSquashedEntanglement_eq_sInf_fin (D : ℕ) (ρ : Matrix (A × B) (A × B) ℂ) :
    dimBoundedSquashedEntanglement D ρ =
      sInf {x : ℝ | ∃ ω : Matrix ((A × B) × Fin D) ((A × B) × Fin D) ℂ,
        ω.IsDensityMatrix ∧ ω.partialTraceRight = ρ ∧
        x = (1 / 2 : ℝ) * condMutualInfo ω} := by
  rw [dimBoundedSquashedEntanglement_def]; congr 1; ext x; simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨d, _, hdD, ω, hω, htr, rfl⟩
    exact ⟨padFin hdD ω, IsDensityMatrix.padFin hdD hω, by simp [htr], by simp⟩
  · rintro ⟨ω, hω, htr, rfl⟩
    have hne : Nonempty ((A × B) × Fin D) := hω.nonempty
    exact ⟨D, Nat.succ_le_of_lt (Fin.pos (Classical.arbitrary ((A × B) × Fin D)).2),
      le_rfl, ω, hω, htr, rfl⟩

/-- Universal lower bound on `condMutualInfo ω` for any density matrix `ω`:
`-2 * log₂ (card B) ≤ condMutualInfo ω`. -/
theorem neg_two_mul_log_card_le_condMutualInfo {E : Type*} [Fintype E]
    [DecidableEq E] {ω : Matrix ((A × B) × E) ((A × B) × E) ℂ} (hω : ω.IsDensityMatrix) :
    -(2 * (Real.log (Fintype.card B) / Real.log 2)) ≤ condMutualInfo ω := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hABE_le : ω.vonNeumannEntropyTwo ≤
      (reducedAE ω).vonNeumannEntropyTwo + Real.log (Fintype.card B) / Real.log 2 := by
    let ω' := ω.submatrix (equivSwapBC A B E).symm (equivSwapBC A B E).symm
    have hω' : ω'.IsDensityMatrix := (isDensityMatrix_submatrix_equiv _).mpr hω
    have hsub := div_le_div_of_nonneg_right
      (hω'.posSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft hω'.trace) hlog2
    rw [add_div] at hsub
    have h1 : ω'.vonNeumannEntropy / Real.log 2 = ω.vonNeumannEntropyTwo := by
      rw [← Matrix.vonNeumannEntropyTwo_def]
      exact Matrix.vonNeumannEntropyTwo_submatrix_equiv _ ω
    have h2 : ω'.partialTraceRight.vonNeumannEntropy / Real.log 2 =
        (reducedAE ω).vonNeumannEntropyTwo := by
      rw [← Matrix.vonNeumannEntropyTwo_def]
      refine congrArg Matrix.vonNeumannEntropyTwo ?_
      ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
      simp [ω', partialTraceRight_apply, reducedAE_apply, equivSwapBC_symm_apply]
    have hB : ω'.partialTraceLeft.IsDensityMatrix :=
      isDensityMatrix_iff.mpr
        ⟨hω'.posSemidef.partialTraceLeft, (trace_partialTraceLeft ω').trans hω'.trace⟩
    have h3 : ω'.partialTraceLeft.vonNeumannEntropy / Real.log 2 ≤
        Real.log (Fintype.card B) / Real.log 2 := by
      rw [← Matrix.vonNeumannEntropyTwo_def]
      exact hB.vonNeumannEntropyTwo_le_log_card
    linarith
  have hE_le : (reducedE ω).vonNeumannEntropyTwo ≤
      (reducedBE ω).vonNeumannEntropyTwo + Real.log (Fintype.card B) / Real.log 2 := by
    let M : Matrix (B × E) (B × E) ℂ := reducedBE ω
    have hM : M.IsDensityMatrix := IsDensityMatrix.reducedBE hω
    let R : Matrix (B × E) (B × E) ℂ := cfc Real.sqrt M
    have hR_herm : R.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt M)
    have hR_sq : R * R = M := sqrt_cfc_mul_self hM.posSemidef
    let C : Matrix E (B × (B × E)) ℂ := fun e p ↦ R (p.1, e) p.2
    have hCC : C * Cᴴ = reducedE ω := by
      ext e₁ e₂
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hM_sum : ∑ b : B, M (b, e₁) (b, e₂) = reducedE ω e₁ e₂ := by
        simp only [M, reducedBE_apply, reducedE_apply, Fintype.sum_prod_type]
        exact Finset.sum_comm (f := fun b a ↦ ω ((a, b), e₁) ((a, b), e₂))
      rw [← hM_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hprod := congrFun (congrFun hR_sq (b, e₁)) (b, e₂)
      rw [Matrix.mul_apply] at hprod
      rw [← hprod]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change R (b, e₁) x * star (R (b, e₂) x) = R (b, e₁) x * R x (b, e₂)
      have heq : star (R (b, e₂) x) = R x (b, e₂) :=
        congrFun (congrFun hR_herm.eq x) (b, e₂)
      rw [heq]
    have htrC : (Cᴴ * C).trace = 1 := by
      rw [trace_mul_comm, hCC, (IsDensityMatrix.reducedE hω).trace]
    have hposC : (Cᴴ * C).PosSemidef := posSemidef_conjTranspose_mul_self C
    have hsubC := div_le_div_of_nonneg_right
      (hposC.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft htrC) hlog2
    rw [add_div] at hsubC
    have hEntC : (Cᴴ * C).vonNeumannEntropy / Real.log 2 = (reducedE ω).vonNeumannEntropyTwo := by
      rw [Matrix.vonNeumannEntropyTwo_def, ← Matrix.vonNeumannEntropy_mul_conjTranspose_eq, hCC]
    have hRight : (Cᴴ * C).partialTraceRight.IsDensityMatrix :=
      isDensityMatrix_iff.mpr ⟨hposC.partialTraceRight, (trace_partialTraceRight _).trans htrC⟩
    have hLeft : (Cᴴ * C).partialTraceLeft = M := by
      ext x₁ x₂
      rw [partialTraceLeft_apply]
      have hterm (b : B) : ((Cᴴ * C) (b, x₁) (b, x₂)) =
          ∑ e : E, R x₁ (b, e) * R (b, e) x₂ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        change star (R (b, e) x₁) * R (b, e) x₂ = R x₁ (b, e) * R (b, e) x₂
        have heq : star (R (b, e) x₁) = R x₁ (b, e) :=
          congrFun (congrFun hR_herm.eq x₁) (b, e)
        rw [heq]
      simp_rw [hterm]
      have hprod := congrFun (congrFun hR_sq x₁) x₂
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at hprod
      exact hprod
    have hRight_le : (Cᴴ * C).partialTraceRight.vonNeumannEntropy / Real.log 2 ≤
        Real.log (Fintype.card B) / Real.log 2 := by
      rw [← Matrix.vonNeumannEntropyTwo_def]
      exact hRight.vonNeumannEntropyTwo_le_log_card
    have hLeft_eq : (Cᴴ * C).partialTraceLeft.vonNeumannEntropy / Real.log 2 =
        (reducedBE ω).vonNeumannEntropyTwo := by rw [hLeft, Matrix.vonNeumannEntropyTwo_def]
    linarith
  rw [condMutualInfo_def]; linarith

/-- **Compactness attainment for dimensionally bounded squashed entanglement** (`main.tex`
line 226): for `1 ≤ D` and any density matrix `ρ`, there exists a `D`-dimensional extension `ω`
of `ρ` attaining `dimBoundedSquashedEntanglement D ρ = (1 / 2) * condMutualInfo ω`. -/
theorem exists_extension_eq_dimBoundedSquashedEntanglement {D : ℕ} (hD : 1 ≤ D)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ ω : Matrix ((A × B) × Fin D) ((A × B) × Fin D) ℂ,
      ω.IsDensityMatrix ∧ ω.partialTraceRight = ρ ∧
      (1 / 2 : ℝ) * condMutualInfo ω = dimBoundedSquashedEntanglement D ρ ∧
      ∀ ⦃d : ℕ⦄ (_hdD : d ≤ D) (ω' : Matrix ((A × B) × Fin d) ((A × B) × Fin d) ℂ),
        ω'.IsDensityMatrix → ω'.partialTraceRight = ρ →
        dimBoundedSquashedEntanglement D ρ ≤ (1 / 2 : ℝ) * condMutualInfo ω' := by
  let S : Set (Matrix ((A × B) × Fin D) ((A × B) × Fin D) ℂ) :=
    {ω | ω.IsDensityMatrix} ∩ {ω | ω.partialTraceRight = ρ}
  have hS_compact : IsCompact S :=
    (isCompact_setOf_isDensityMatrix _).inter_right
      (isClosed_eq
        (continuous_matrix fun i j ↦ by simp only [partialTraceRight_apply]; fun_prop)
        continuous_const)
  have hS_nonempty : S.Nonempty :=
    ⟨trivialExtension hD ρ, isDensityMatrix_trivialExtension hD hρ,
      partialTraceRight_trivialExtension hD ρ⟩
  let f : Matrix ((A × B) × Fin D) ((A × B) × Fin D) ℂ → ℝ := fun ω ↦ (1 / 2 : ℝ) * condMutualInfo ω
  have hf_cont : ContinuousOn f S :=
    (continuousOn_const.mul continuousOn_condMutualInfo).mono fun _ hω ↦ hω.1.isHermitian
  obtain ⟨ω, hωS, hmin⟩ := hS_compact.exists_isMinOn hS_nonempty hf_cont
  have himg : {x : ℝ | ∃ ω' : Matrix ((A × B) × Fin D) ((A × B) × Fin D) ℂ,
      ω'.IsDensityMatrix ∧ ω'.partialTraceRight = ρ ∧ x = (1 / 2 : ℝ) * condMutualInfo ω'} =
      f '' S := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, S, Set.mem_inter_iff, f]
    exact ⟨fun ⟨ω', h1, h2, h3⟩ ↦ ⟨ω', ⟨h1, h2⟩, h3.symm⟩,
      fun ⟨ω', ⟨h1, h2⟩, h3⟩ ↦ ⟨ω', h1, h2, h3.symm⟩⟩
  have hLeast : IsLeast (f '' S) (f ω) := by
    refine ⟨Set.mem_image_of_mem f hωS, ?_⟩
    rintro _ ⟨ω', hω'S, rfl⟩; exact isMinOn_iff.mp hmin ω' hω'S
  have hsInf : dimBoundedSquashedEntanglement D ρ = f ω := by
    rw [dimBoundedSquashedEntanglement_eq_sInf_fin, himg, hLeast.csInf_eq]
  refine ⟨ω, hωS.1, hωS.2, hsInf.symm, fun d hdD ω' hω' htr' ↦ ?_⟩
  rw [hsInf]
  have hpadS : padFin hdD ω' ∈ S := ⟨IsDensityMatrix.padFin hdD hω', by simp [htr']⟩
  simpa [f] using isMinOn_iff.mp hmin (padFin hdD ω') hpadS

/-- `dimBoundedSquashedEntanglement D ρ` is antitone in the dimension bound `D ≥ 1`. -/
theorem dimBoundedSquashedEntanglement_antitone {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁) (hD : D₁ ≤ D₂)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.IsDensityMatrix) :
    dimBoundedSquashedEntanglement D₂ ρ ≤ dimBoundedSquashedEntanglement D₁ ρ := by
  obtain ⟨ω₁, hω₁, htr₁, hval₁, -⟩ := exists_extension_eq_dimBoundedSquashedEntanglement hD₁ hρ
  obtain ⟨_, -, -, -, hle₂⟩ :=
    exists_extension_eq_dimBoundedSquashedEntanglement (hD₁.trans hD) hρ
  rw [← hval₁]; exact hle₂ hD ω₁ hω₁ htr₁

/-- For every `D ≥ 1` and density matrix `ρ`,
`squashedEntanglement ρ ≤ dimBoundedSquashedEntanglement D ρ`. -/
theorem squashedEntanglement_le_dimBoundedSquashedEntanglement {D : ℕ} (hD : 1 ≤ D)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.IsDensityMatrix) :
    squashedEntanglement ρ ≤ dimBoundedSquashedEntanglement D ρ := by
  obtain ⟨ω, hω, htr, hval, -⟩ := exists_extension_eq_dimBoundedSquashedEntanglement hD hρ
  rw [← hval, squashedEntanglement_def]
  refine csInf_le ?_ ⟨D, hD, ω, hω, htr, rfl⟩
  refine ⟨-(Real.log (Fintype.card B) / Real.log 2), ?_⟩
  rintro x ⟨d, _, ω', hω', -, rfl⟩
  linarith [neg_two_mul_log_card_le_condMutualInfo hω']

/-- For any extension `ω` of a density matrix `ρ` on `Fin D` (`1 ≤ D`),
`squashedEntanglement ρ ≤ (1 / 2) * condMutualInfo ω`. -/
theorem squashedEntanglement_le_half_condMutualInfo {D : ℕ}
    {ω : Matrix ((A × B) × Fin D) ((A × B) × Fin D) ℂ}
    {ρ : Matrix (A × B) (A × B) ℂ} (hω : ω.IsDensityMatrix) (htr : ω.partialTraceRight = ρ) :
    squashedEntanglement ρ ≤ (1 / 2 : ℝ) * condMutualInfo ω := by
  have hne : Nonempty ((A × B) × Fin D) := hω.nonempty
  have hD : 1 ≤ D := Nat.succ_le_of_lt (Fin.pos (Classical.arbitrary ((A × B) × Fin D)).2)
  have hρ : ρ.IsDensityMatrix := htr ▸ hω.partialTraceRight
  obtain ⟨_, -, -, -, hle⟩ := exists_extension_eq_dimBoundedSquashedEntanglement hD hρ
  exact (squashedEntanglement_le_dimBoundedSquashedEntanglement hD hρ).trans (hle le_rfl ω hω htr)

/-- **Squashed entanglement as the infimum of dimensionally bounded squashed entanglement**
(`main.tex` line 53: `E_{sq}(ρ_{AB}) = inf_{D ≥ 1} E_D(ρ_{AB})`). -/
theorem squashedEntanglement_eq_iInf_dimBoundedSquashedEntanglement
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.IsDensityMatrix) :
    squashedEntanglement ρ =
      ⨅ D : {D : ℕ // 1 ≤ D}, dimBoundedSquashedEntanglement D.1 ρ := by
  have : Nonempty {D : ℕ // 1 ≤ D} := ⟨⟨1, le_rfl⟩⟩
  have hbdd : BddBelow (Set.range fun D : {D : ℕ // 1 ≤ D} ↦
      dimBoundedSquashedEntanglement D.1 ρ) := by
    refine ⟨squashedEntanglement ρ, ?_⟩
    rintro _ ⟨D, rfl⟩; exact squashedEntanglement_le_dimBoundedSquashedEntanglement D.2 hρ
  refine le_antisymm
    (le_ciInf fun D ↦ squashedEntanglement_le_dimBoundedSquashedEntanglement D.2 hρ) ?_
  rw [squashedEntanglement_def]
  refine le_csInf ⟨(1 / 2 : ℝ) * condMutualInfo (trivialExtension le_rfl ρ),
    1, le_rfl, trivialExtension le_rfl ρ, isDensityMatrix_trivialExtension le_rfl hρ,
    partialTraceRight_trivialExtension le_rfl ρ, rfl⟩ ?_
  rintro x ⟨d, hd, ω, hω, htr, rfl⟩
  obtain ⟨_, -, -, -, hle⟩ := exists_extension_eq_dimBoundedSquashedEntanglement hd hρ
  exact (ciInf_le hbdd ⟨d, hd⟩).trans (hle le_rfl ω hω htr)

universe u in
/-- Universe-polymorphic equivalence: `squashedEntanglement ρ` equals the infimum of
`(1 / 2) * I(A : B | E)_ω` over all finite conditioning types `E : Type u` (`main.tex` eq. (2),
line 47). -/
theorem squashedEntanglement_eq_sInf_fintype (ρ : Matrix (A × B) (A × B) ℂ) :
    squashedEntanglement ρ =
      sInf {x : ℝ | ∃ (E : Type u) (_ : Fintype E) (_ : DecidableEq E),
        ∃ ω : Matrix ((A × B) × E) ((A × B) × E) ℂ,
          ω.IsDensityMatrix ∧ ω.partialTraceRight = ρ ∧
          x = (1 / 2 : ℝ) * condMutualInfo ω} := by
  rw [squashedEntanglement_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨d, _, ω, hω, htr, rfl⟩
    let e : ULift.{u} (Fin d) ≃ Fin d := Equiv.ulift
    refine ⟨ULift.{u} (Fin d), inferInstance, inferInstance,
      ω.submatrix (Equiv.prodCongrRight fun _ ↦ e) (Equiv.prodCongrRight fun _ ↦ e),
      (Matrix.isDensityMatrix_submatrix_equiv _).mpr hω, ?_, ?_⟩
    · rw [partialTraceRight_submatrix_prodCongrRight, htr]
    · rw [condMutualInfo_submatrix_prodCongrRight]
  · rintro ⟨E, _, _, ω, hω, htr, rfl⟩
    have hne : Nonempty ((A × B) × E) := hω.nonempty
    have : Nonempty E := ⟨(Classical.arbitrary ((A × B) × E)).2⟩
    let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
    refine ⟨Fintype.card E, Fintype.card_pos,
      ω.submatrix (Equiv.prodCongrRight fun _ ↦ e) (Equiv.prodCongrRight fun _ ↦ e),
      (Matrix.isDensityMatrix_submatrix_equiv _).mpr hω, ?_, ?_⟩
    · rw [partialTraceRight_submatrix_prodCongrRight, htr]
    · rw [condMutualInfo_submatrix_prodCongrRight]

universe u in
/-- Universe-polymorphic equivalence: `dimBoundedSquashedEntanglement D ρ` equals the infimum
of `(1 / 2) * I(A : B | E)_ω` over all finite conditioning types `E : Type u` with
`1 ≤ Fintype.card E` and `Fintype.card E ≤ D` (`main.tex` line 52). -/
theorem dimBoundedSquashedEntanglement_eq_sInf_fintype (D : ℕ)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    dimBoundedSquashedEntanglement D ρ =
      sInf {x : ℝ | ∃ (E : Type u) (_ : Fintype E) (_ : DecidableEq E),
        1 ≤ Fintype.card E ∧ Fintype.card E ≤ D ∧
        ∃ ω : Matrix ((A × B) × E) ((A × B) × E) ℂ,
          ω.IsDensityMatrix ∧ ω.partialTraceRight = ρ ∧
          x = (1 / 2 : ℝ) * condMutualInfo ω} := by
  rw [dimBoundedSquashedEntanglement_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd1, hdD, ω, hω, htr, rfl⟩
    let e : ULift.{u} (Fin d) ≃ Fin d := Equiv.ulift
    refine ⟨ULift.{u} (Fin d), inferInstance, inferInstance,
      by simpa using hd1, by simpa using hdD,
      ω.submatrix (Equiv.prodCongrRight fun _ ↦ e) (Equiv.prodCongrRight fun _ ↦ e),
      (Matrix.isDensityMatrix_submatrix_equiv _).mpr hω, ?_, ?_⟩
    · rw [partialTraceRight_submatrix_prodCongrRight, htr]
    · rw [condMutualInfo_submatrix_prodCongrRight]
  · rintro ⟨E, _, _, hE1, hED, ω, hω, htr, rfl⟩
    let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
    refine ⟨Fintype.card E, hE1, hED,
      ω.submatrix (Equiv.prodCongrRight fun _ ↦ e) (Equiv.prodCongrRight fun _ ↦ e),
      (Matrix.isDensityMatrix_submatrix_equiv _).mpr hω, ?_, ?_⟩
    · rw [partialTraceRight_submatrix_prodCongrRight, htr]
    · rw [condMutualInfo_submatrix_prodCongrRight]

end EntanglementMeasures

end SquashedEntanglementDefs

end Papers.arxiv_2609_14031
