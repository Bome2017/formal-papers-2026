module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Lukas Neumann, Ander Biguri,
   Gyeongha Hwang, Markus Haltmeier, Johannes Schwab, "Design Choices in Splitting-Based
   Self-Supervised Sparse-View CT Reconstruction", arXiv:2607.10898 (v1),
   https://arxiv.org/abs/2607.10898v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Order.Partition.Finpartition

/-!
# Sinogram Masking, Frobenius Geometry, and Partition Invariance

This module formalizes the sinogram masking algebra, Euclidean/Frobenius sinogram geometry, and
partition-invariance predicates and assembly operators from Section II-A–B of Gruber et al.,
*Design Choices in Splitting-Based Self-Supervised Sparse-View CT Reconstruction*
(`arXiv:2607.10898v1`). All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_10898.sinogramMask` and `Papers.arxiv_2607_10898.maskSinogram`:
  binary indicator matrix $\mathbf{M}_\Omega \in \{0, 1\}^{m \times n}$ and entrywise Hadamard
  masking $\mathbf{M}_\Omega \odot y$.
* `Papers.arxiv_2607_10898.sinogramMask_compl`,
  `Papers.arxiv_2607_10898.maskSinogram_add_compl`, and
  `Papers.arxiv_2607_10898.sum_parts_maskSinogram`: complement identity
  $\mathbf{M}_{\Omega^c} = \mathbf{1} - \mathbf{M}_\Omega$ and partition-of-unity sinogram
  decompositions.
* `Papers.arxiv_2607_10898.sinogramToEuclidean`, `Papers.arxiv_2607_10898.frobeniusNormSq`,
  and `Papers.arxiv_2607_10898.frobeniusInner`: linear isomorphism with `EuclideanSpace ℝ (ι × κ)`
  and squared Euclidean (Frobenius) norm $\|y\|_2^2$ and inner product $\langle u, v \rangle$.
* `Papers.arxiv_2607_10898.IsOmegaInvariant`, `Papers.arxiv_2607_10898.IsPartitionInvariant`,
  and `Papers.arxiv_2607_10898.assembleMap`: $\Omega$-invariance, $\mathcal{P}$-invariance,
  and the canonical $\mathcal{P}$-invariant assembly operator $f^{\mathcal{P}}$.
* `Papers.arxiv_2607_10898.isPartitionInvariant_assembleMap`: proof that $f^{\mathcal{P}}$ is
  $\mathcal{P}$-invariant for every finite partition $\mathcal{P}$.

## Source correspondence

* `manuscript.tex:152-175`: sinogram masks
  $\mathbf{M}_\Omega$, complement identity $\mathbf{M}_{\Omega^c} = \mathbf{1} - \mathbf{M}_\Omega$,
  $\Omega$-invariance, $\mathcal{P}$-invariance, and the assembly map $f^{\mathcal{P}}$.
-/

@[expose] public section

namespace Papers.arxiv_2607_10898

open Finset Matrix
open scoped BigOperators Matrix

section MaskingAlgebra

variable {ι κ : Type*}

/-- Binary sinogram mask $\mathbf{M}_\Omega \in \{0, 1\}^{\iota \times \kappa}$ associated with a
coordinate subset $\Omega \subseteq \iota \times \kappa$, equal to $1$ on $\Omega$ and $0$ on its
complement. -/
noncomputable def sinogramMask (Ω : Finset (ι × κ)) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ @ite _ ((i, j) ∈ Ω) (Classical.propDecidable _) 1 0

theorem sinogramMask_def (Ω : Finset (ι × κ)) :
    sinogramMask Ω =
      Matrix.of fun i j ↦ @ite _ ((i, j) ∈ Ω) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =]
theorem sinogramMask_apply (Ω : Finset (ι × κ)) (i : ι) (j : κ) :
    sinogramMask Ω i j = @ite _ ((i, j) ∈ Ω) (Classical.propDecidable _) 1 0 := rfl

theorem sinogramMask_apply_of_mem {Ω : Finset (ι × κ)} {i : ι} {j : κ} (h : (i, j) ∈ Ω) :
    sinogramMask Ω i j = 1 := by
  simp [sinogramMask_apply, h]

theorem sinogramMask_apply_of_notMem {Ω : Finset (ι × κ)} {i : ι} {j : κ} (h : (i, j) ∉ Ω) :
    sinogramMask Ω i j = 0 := by
  simp [sinogramMask_apply, h]

@[simp]
theorem sinogramMask_empty : sinogramMask (∅ : Finset (ι × κ)) = 0 := by
  ext i j
  simp [sinogramMask_apply]

@[simp]
theorem sinogramMask_univ [Fintype ι] [Fintype κ] :
    sinogramMask (Finset.univ : Finset (ι × κ)) = Matrix.of 1 := by
  ext i j
  simp [sinogramMask_apply]

/-- Entrywise (Hadamard) masking $\mathbf{M}_\Omega \odot y$ of a sinogram $y \in \mathbb{R}^{\iota
\times \kappa}$ by a coordinate subset $\Omega$. -/
noncomputable def maskSinogram (Ω : Finset (ι × κ)) (y : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  sinogramMask Ω ⊙ y

theorem maskSinogram_def (Ω : Finset (ι × κ)) (y : Matrix ι κ ℝ) :
    maskSinogram Ω y = sinogramMask Ω ⊙ y := rfl

@[simp, grind =]
theorem maskSinogram_apply (Ω : Finset (ι × κ)) (y : Matrix ι κ ℝ) (i : ι) (j : κ) :
    maskSinogram Ω y i j = @ite _ ((i, j) ∈ Ω) (Classical.propDecidable _) (y i j) 0 := by
  simp only [maskSinogram, hadamard_apply, sinogramMask_apply]
  split_ifs <;> ring

theorem maskSinogram_apply_of_mem {Ω : Finset (ι × κ)} (y : Matrix ι κ ℝ) {i : ι} {j : κ}
    (h : (i, j) ∈ Ω) :
    maskSinogram Ω y i j = y i j := by
  simp [maskSinogram_apply, h]

theorem maskSinogram_apply_of_notMem {Ω : Finset (ι × κ)} (y : Matrix ι κ ℝ) {i : ι} {j : κ}
    (h : (i, j) ∉ Ω) :
    maskSinogram Ω y i j = 0 := by
  simp [maskSinogram_apply, h]

@[simp]
theorem maskSinogram_zero (Ω : Finset (ι × κ)) : maskSinogram Ω (0 : Matrix ι κ ℝ) = 0 := by
  ext i j
  simp

@[simp]
theorem maskSinogram_empty (y : Matrix ι κ ℝ) : maskSinogram ∅ y = 0 := by
  ext i j
  simp

@[simp]
theorem maskSinogram_univ [Fintype ι] [Fintype κ] (y : Matrix ι κ ℝ) :
    maskSinogram Finset.univ y = y := by
  ext i j
  simp

theorem maskSinogram_add (Ω : Finset (ι × κ)) (y z : Matrix ι κ ℝ) :
    maskSinogram Ω (y + z) = maskSinogram Ω y + maskSinogram Ω z := by
  simp [maskSinogram_def, hadamard_add]

theorem maskSinogram_sub (Ω : Finset (ι × κ)) (y z : Matrix ι κ ℝ) :
    maskSinogram Ω (y - z) = maskSinogram Ω y - maskSinogram Ω z := by
  ext i j
  classical
  rw [Matrix.sub_apply]
  simp only [maskSinogram_apply, Matrix.sub_apply]
  split_ifs <;> ring

theorem maskSinogram_smul (Ω : Finset (ι × κ)) (c : ℝ) (y : Matrix ι κ ℝ) :
    maskSinogram Ω (c • y) = c • maskSinogram Ω y := by
  simp [maskSinogram_def, hadamard_smul]

@[simp]
theorem maskSinogram_idem (Ω : Finset (ι × κ)) (y : Matrix ι κ ℝ) :
    maskSinogram Ω (maskSinogram Ω y) = maskSinogram Ω y := by
  ext i j
  classical
  simp only [maskSinogram_apply]
  split_ifs <;> rfl

theorem maskSinogram_inter (Ω₁ Ω₂ : Finset (ι × κ)) [DecidableEq (ι × κ)] (y : Matrix ι κ ℝ) :
    maskSinogram Ω₁ (maskSinogram Ω₂ y) = maskSinogram (Ω₁ ∩ Ω₂) y := by
  ext i j
  simp only [maskSinogram_apply, Finset.mem_inter]
  split_ifs with h₁ h₂ h₁₂ <;> simp_all

theorem maskSinogram_eq_of_subset {Ω₁ Ω₂ : Finset (ι × κ)} (hsub : Ω₁ ⊆ Ω₂)
    (y : Matrix ι κ ℝ) :
    maskSinogram Ω₁ (maskSinogram Ω₂ y) = maskSinogram Ω₁ y := by
  ext i j
  classical
  simp only [maskSinogram_apply]
  split_ifs with h₁ h₂
  · rfl
  · exact False.elim (h₂ (hsub h₁))
  · rfl

theorem maskSinogram_disjoint {Ω₁ Ω₂ : Finset (ι × κ)} (hdisj : Disjoint Ω₁ Ω₂)
    (y : Matrix ι κ ℝ) :
    maskSinogram Ω₁ (maskSinogram Ω₂ y) = 0 := by
  ext i j
  classical
  rw [Matrix.zero_apply]
  simp only [maskSinogram_apply]
  split_ifs with h₁ h₂
  · exact False.elim (Finset.disjoint_left.mp hdisj h₁ h₂)
  · rfl
  · rfl

/-- Complement identity $\mathbf{M}_{\Omega^c} = \mathbf{1} - \mathbf{M}_\Omega$ on a finite
sinogram grid $\iota \times \kappa$. -/
theorem sinogramMask_compl [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Ω : Finset (ι × κ)) :
    sinogramMask Ωᶜ = Matrix.of 1 - sinogramMask Ω := by
  ext i j
  rw [Matrix.sub_apply, Matrix.of_apply]
  simp only [sinogramMask_apply, Finset.mem_compl, Pi.one_apply]
  by_cases h : (i, j) ∈ Ω <;> simp [h]

/-- Pointwise decomposition $y = \mathbf{M}_\Omega y + \mathbf{M}_{\Omega^c} y$. -/
theorem maskSinogram_add_compl [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Ω : Finset (ι × κ)) (y : Matrix ι κ ℝ) :
    maskSinogram Ω y + maskSinogram Ωᶜ y = y := by
  ext i j
  rw [Matrix.add_apply]
  by_cases h : (i, j) ∈ Ω
  · have hc : (i, j) ∉ Ωᶜ := by simp [h]
    rw [maskSinogram_apply_of_mem y h, maskSinogram_apply_of_notMem y hc, add_zero]
  · have hc : (i, j) ∈ Ωᶜ := by simp [h]
    rw [maskSinogram_apply_of_notMem y h, maskSinogram_apply_of_mem y hc, zero_add]

/-- Equivalence of masked sinograms with pointwise equality on the active index set $\Omega$. -/
theorem maskSinogram_eq_iff {Ω : Finset (ι × κ)} {y z : Matrix ι κ ℝ} :
    maskSinogram Ω y = maskSinogram Ω z ↔ ∀ i j, (i, j) ∈ Ω → y i j = z i j := by
  classical
  constructor
  · intro h i j hij
    have hij_eq := congr_fun (congr_fun h i) j
    simpa [maskSinogram_apply, hij] using hij_eq
  · intro h
    ext i j
    simp only [maskSinogram_apply]
    split_ifs with hij
    · exact h i j hij
    · rfl

/-- Partition decomposition of the identity sinogram mask: $\sum_{\Omega \in \mathcal{P}}
\mathbf{M}_\Omega y = y$. -/
theorem sum_parts_maskSinogram [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P : Finpartition (Finset.univ : Finset (ι × κ))) (y : Matrix ι κ ℝ) :
    ∑ Ω ∈ P.parts, maskSinogram Ω y = y := by
  ext i j
  have hmem : (i, j) ∈ (Finset.univ : Finset (ι × κ)) := Finset.mem_univ _
  obtain ⟨Ω₀, hΩ₀, hij₀⟩ := P.exists_mem hmem
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single Ω₀]
  · exact maskSinogram_apply_of_mem y hij₀
  · intro Ω' hΩ' hne
    have hnot : (i, j) ∉ Ω' := fun hij' ↦ hne (P.eq_of_mem_parts hΩ' hΩ₀ hij' hij₀)
    exact maskSinogram_apply_of_notMem y hnot
  · intro hnotMem
    exact False.elim (hnotMem hΩ₀)

end MaskingAlgebra

section SinogramEquiv

variable {ι κ : Type*}

/-- Canonical linear equivalence flattening a sinogram matrix into `EuclideanSpace ℝ (ι × κ)`. -/
noncomputable def sinogramToEuclidean : Matrix ι κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (ι × κ) :=
  { toFun := fun y ↦ WithLp.toLp 2 (fun p : ι × κ ↦ y p.1 p.2)
    invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
    left_inv := fun y ↦ by ext i j; rfl
    right_inv := fun v ↦ by ext ⟨i, j⟩; rfl
    map_add' := fun x y ↦ by ext ⟨i, j⟩; rfl
    map_smul' := fun c x ↦ by ext ⟨i, j⟩; rfl }

@[simp]
theorem sinogramToEuclidean_apply (y : Matrix ι κ ℝ) (p : ι × κ) :
    sinogramToEuclidean y p = y p.1 p.2 := rfl

@[simp]
theorem sinogramToEuclidean_symm_apply (v : EuclideanSpace ℝ (ι × κ)) (i : ι) (j : κ) :
    sinogramToEuclidean.symm v i j = v (i, j) := rfl

end SinogramEquiv

section FrobeniusGeometry

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Euclidean / Frobenius inner product $\langle u, v \rangle = \sum_{i, j} u_{i, j} v_{i, j}$ on
sinograms $u, v \in \mathbb{R}^{\iota \times \kappa}$. -/
def frobeniusInner (u v : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, u i j * v i j

theorem frobeniusInner_def (u v : Matrix ι κ ℝ) :
    frobeniusInner u v = ∑ i : ι, ∑ j : κ, u i j * v i j := rfl

/-- Squared Euclidean / Frobenius norm $\|y\|_2^2 = \sum_{i, j} y_{i, j}^2$ on sinogram space
$\mathbb{R}^{\iota \times \kappa}$. -/
def frobeniusNormSq (y : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, (y i j) ^ 2

theorem frobeniusNormSq_def (y : Matrix ι κ ℝ) :
    frobeniusNormSq y = ∑ i : ι, ∑ j : κ, (y i j) ^ 2 := rfl

/-- `frobeniusNormSq` coincides with the squared $L^2$ norm on `EuclideanSpace ℝ (ι × κ)`. -/
theorem frobeniusNormSq_eq_euclidean_norm_sq (y : Matrix ι κ ℝ) :
    frobeniusNormSq y = ‖sinogramToEuclidean y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  rfl

/-- `frobeniusInner` coincides with the standard inner product on `EuclideanSpace ℝ (ι × κ)`. -/
theorem frobeniusInner_eq_euclidean_inner (u v : Matrix ι κ ℝ) :
    frobeniusInner u v = inner ℝ (sinogramToEuclidean u) (sinogramToEuclidean v) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp [frobeniusInner_def, mul_comm]

theorem frobeniusNormSq_nonneg (y : Matrix ι κ ℝ) : 0 ≤ frobeniusNormSq y := by
  rw [frobeniusNormSq_eq_euclidean_norm_sq]
  positivity

@[simp]
theorem frobeniusNormSq_zero : frobeniusNormSq (0 : Matrix ι κ ℝ) = 0 := by
  simp [frobeniusNormSq_def]

@[simp]
theorem frobeniusInner_self (y : Matrix ι κ ℝ) : frobeniusInner y y = frobeniusNormSq y := by
  simp [frobeniusInner_def, frobeniusNormSq_def, sq]

theorem frobeniusInner_comm (u v : Matrix ι κ ℝ) :
    frobeniusInner u v = frobeniusInner v u := by
  simp only [frobeniusInner_def, mul_comm]

/-- Polarization / squared-norm expansion $\|u - v\|_2^2 = \|u\|_2^2 + \|v\|_2^2 - 2\langle u, v
\rangle$ on sinogram matrices (`supplement.tex:55-83`). -/
theorem frobeniusNormSq_sub (u v : Matrix ι κ ℝ) :
    frobeniusNormSq (u - v) =
      frobeniusNormSq u + frobeniusNormSq v - 2 * frobeniusInner u v := by
  have hrow : ∀ i : ι, ∑ j : κ, ((u - v) i j) ^ 2 =
      (∑ j : κ, (u i j) ^ 2) + (∑ j : κ, (v i j) ^ 2) - 2 * ∑ j : κ, u i j * v i j := by
    intro i
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sub_apply]
    ring
  rw [frobeniusNormSq_def, frobeniusNormSq_def, frobeniusNormSq_def, frobeniusInner_def]
  simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Masked Frobenius norm squared as a single sum over the active coordinates $\Omega$. -/
theorem frobeniusNormSq_maskSinogram (Ω : Finset (ι × κ)) (y : Matrix ι κ ℝ) :
    frobeniusNormSq (maskSinogram Ω y) = ∑ p ∈ Ω, (y p.1 p.2) ^ 2 := by
  classical
  rw [frobeniusNormSq_def, ← Fintype.sum_prod_type']
  have hfilter :
      (∑ p : ι × κ, (maskSinogram Ω y p.1 p.2) ^ 2) =
        ∑ p ∈ Finset.univ.filter (· ∈ Ω), (y p.1 p.2) ^ 2 := by
    rw [Finset.sum_filter]
    refine Fintype.sum_congr _ _ fun p ↦ ?_
    rcases p with ⟨i, j⟩
    simp only [maskSinogram_apply]
    split_ifs <;> ring
  rw [hfilter]
  congr 1
  ext p
  simp

/-- Masked Frobenius inner product as a single sum over the active coordinates $\Omega$. -/
theorem frobeniusInner_maskSinogram (Ω : Finset (ι × κ)) (u v : Matrix ι κ ℝ) :
    frobeniusInner (maskSinogram Ω u) (maskSinogram Ω v) = ∑ p ∈ Ω, u p.1 p.2 * v p.1 p.2 := by
  classical
  rw [frobeniusInner_def, ← Fintype.sum_prod_type']
  have hfilter :
      (∑ p : ι × κ, maskSinogram Ω u p.1 p.2 * maskSinogram Ω v p.1 p.2) =
        ∑ p ∈ Finset.univ.filter (· ∈ Ω), u p.1 p.2 * v p.1 p.2 := by
    rw [Finset.sum_filter]
    refine Fintype.sum_congr _ _ fun p ↦ ?_
    rcases p with ⟨i, j⟩
    simp only [maskSinogram_apply]
    split_ifs <;> ring
  rw [hfilter]
  congr 1
  ext p
  simp

/-- Additive decomposition of squared Frobenius norm across a partition $\mathcal{P}$:
$\sum_{\Omega \in \mathcal{P}} \|\mathbf{M}_\Omega y\|_2^2 = \|y\|_2^2$. -/
theorem sum_parts_frobeniusNormSq_maskSinogram [DecidableEq ι] [DecidableEq κ]
    (P : Finpartition (Finset.univ : Finset (ι × κ))) (y : Matrix ι κ ℝ) :
    ∑ Ω ∈ P.parts, frobeniusNormSq (maskSinogram Ω y) = frobeniusNormSq y := by
  let sqEntry : ι × κ → ℝ := fun p ↦ (y p.1 p.2) ^ 2
  have hterm : ∀ Ω ∈ P.parts, frobeniusNormSq (maskSinogram Ω y) = ∑ p ∈ id Ω, sqEntry p := by
    intro Ω _
    exact frobeniusNormSq_maskSinogram Ω y
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_biUnion P.disjoint, P.biUnion_parts]
  simpa [sqEntry, frobeniusNormSq_def] using (Fintype.sum_prod_type sqEntry)

end FrobeniusGeometry

section PartitionInvariance

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A sinogram mapping $F : \mathbb{R}^{\iota \times \kappa} \to \mathbb{R}^{\iota \times \kappa}$
is $\Omega$-invariant (`manuscript.tex:166`) if $\mathbf{M}_\Omega F(z)$ depends only on the
complementary measurements $\mathbf{M}_{\Omega^c} z$. -/
def IsOmegaInvariant (Ω : Finset (ι × κ)) (F : Matrix ι κ ℝ → Matrix ι κ ℝ) : Prop :=
  ∀ y z : Matrix ι κ ℝ, maskSinogram Ωᶜ y = maskSinogram Ωᶜ z →
    maskSinogram Ω (F y) = maskSinogram Ω (F z)

@[simp, grind =]
theorem isOmegaInvariant_iff (Ω : Finset (ι × κ)) (F : Matrix ι κ ℝ → Matrix ι κ ℝ) :
    IsOmegaInvariant Ω F ↔
      ∀ y z : Matrix ι κ ℝ, maskSinogram Ωᶜ y = maskSinogram Ωᶜ z →
        maskSinogram Ω (F y) = maskSinogram Ω (F z) := Iff.rfl

/-- Equivalent formulation: $F(z) = F(\mathbf{M}_{\Omega^c} z)$ on $\Omega$ characterizes
$\Omega$-invariance. -/
theorem isOmegaInvariant_iff_eq_mask_compl (Ω : Finset (ι × κ))
    (F : Matrix ι κ ℝ → Matrix ι κ ℝ) :
    IsOmegaInvariant Ω F ↔
      ∀ y : Matrix ι κ ℝ, maskSinogram Ω (F y) = maskSinogram Ω (F (maskSinogram Ωᶜ y)) := by
  constructor
  · intro h y
    apply h
    rw [maskSinogram_idem]
  · intro h y z hyz
    rw [h y, hyz, ← h z]

/-- Monotonicity of $\Omega$-invariance with respect to subsets: if $F$ is $\Omega$-invariant and
$\tilde{\Omega} \subseteq \Omega$, then $F$ is $\tilde{\Omega}$-invariant
(`supplement.tex:14-20`). -/
theorem IsOmegaInvariant.mono {Ω₁ Ω₂ : Finset (ι × κ)} (hsub : Ω₁ ⊆ Ω₂)
    {F : Matrix ι κ ℝ → Matrix ι κ ℝ} (hF : IsOmegaInvariant Ω₂ F) :
    IsOmegaInvariant Ω₁ F := by
  intro y z hyz
  have hcompl_sub : Ω₂ᶜ ⊆ Ω₁ᶜ := Finset.compl_subset_compl.mpr hsub
  have hyz₂ : maskSinogram Ω₂ᶜ y = maskSinogram Ω₂ᶜ z := by
    rw [← maskSinogram_eq_of_subset hcompl_sub y, hyz, maskSinogram_eq_of_subset hcompl_sub z]
  have hF₂ := hF y z hyz₂
  rw [← maskSinogram_eq_of_subset hsub (F y), hF₂, maskSinogram_eq_of_subset hsub (F z)]

theorem IsOmegaInvariant.add {Ω : Finset (ι × κ)} {F G : Matrix ι κ ℝ → Matrix ι κ ℝ}
    (hF : IsOmegaInvariant Ω F) (hG : IsOmegaInvariant Ω G) :
    IsOmegaInvariant Ω (fun y ↦ F y + G y) := by
  intro y z hyz
  rw [maskSinogram_add, maskSinogram_add, hF y z hyz, hG y z hyz]

theorem IsOmegaInvariant.smul {Ω : Finset (ι × κ)} (c : ℝ) {F : Matrix ι κ ℝ → Matrix ι κ ℝ}
    (hF : IsOmegaInvariant Ω F) :
    IsOmegaInvariant Ω (fun y ↦ c • F y) := by
  intro y z hyz
  rw [maskSinogram_smul, maskSinogram_smul, hF y z hyz]

theorem IsOmegaInvariant.sum {α : Type*} (s : Finset α) {Ω : Finset (ι × κ)}
    {F : α → Matrix ι κ ℝ → Matrix ι κ ℝ} (hF : ∀ a ∈ s, IsOmegaInvariant Ω (F a)) :
    IsOmegaInvariant Ω (fun y ↦ ∑ a ∈ s, F a y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro y z _
    simp
  | @insert a s ha ih =>
    intro y z hyz
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)) y z hyz

/-- A sinogram mapping $F$ is $\mathcal{P}$-invariant (`manuscript.tex:166`) if it is
$\Omega$-invariant for every part $\Omega \in \mathcal{P}$. -/
def IsPartitionInvariant (P : Finpartition (Finset.univ : Finset (ι × κ)))
    (F : Matrix ι κ ℝ → Matrix ι κ ℝ) : Prop :=
  ∀ Ω ∈ P.parts, IsOmegaInvariant Ω F

@[simp, grind =]
theorem isPartitionInvariant_iff (P : Finpartition (Finset.univ : Finset (ι × κ)))
    (F : Matrix ι κ ℝ → Matrix ι κ ℝ) :
    IsPartitionInvariant P F ↔ ∀ Ω ∈ P.parts, IsOmegaInvariant Ω F := Iff.rfl

/-- Refinement monotonicity: if $Q \le P$ in the partition refinement order (every part of $Q$ is
contained in a part of $P$) and $F$ is $P$-invariant, then $F$ is $Q$-invariant. -/
theorem IsPartitionInvariant.mono {Q P : Finpartition (Finset.univ : Finset (ι × κ))}
    (hle : Q ≤ P) {F : Matrix ι κ ℝ → Matrix ι κ ℝ} (hF : IsPartitionInvariant P F) :
    IsPartitionInvariant Q F := by
  intro Ω hΩ
  obtain ⟨Ω', hΩ', hsub⟩ := hle hΩ
  exact (hF Ω' hΩ').mono hsub

/-- Canonical $\mathcal{P}$-invariant assembly (`manuscript.tex:169-171`):
$f^{\mathcal{P}}(y) = \sum_{\Omega \in \mathcal{P}} \mathbf{M}_\Omega
f(\mathbf{M}_{\Omega^c} y)$. -/
noncomputable def assembleMap (P : Finpartition (Finset.univ : Finset (ι × κ)))
    (f : Matrix ι κ ℝ → Matrix ι κ ℝ) (y : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  ∑ Ω ∈ P.parts, maskSinogram Ω (f (maskSinogram Ωᶜ y))

theorem assembleMap_def (P : Finpartition (Finset.univ : Finset (ι × κ)))
    (f : Matrix ι κ ℝ → Matrix ι κ ℝ) :
    assembleMap P f = fun y ↦ ∑ Ω ∈ P.parts, maskSinogram Ω (f (maskSinogram Ωᶜ y)) := rfl

@[simp]
theorem assembleMap_apply_part {P : Finpartition (Finset.univ : Finset (ι × κ))}
    {Ω : Finset (ι × κ)} (hΩ : Ω ∈ P.parts) (f : Matrix ι κ ℝ → Matrix ι κ ℝ)
    (y : Matrix ι κ ℝ) :
    maskSinogram Ω (assembleMap P f y) = maskSinogram Ω (f (maskSinogram Ωᶜ y)) := by
  unfold assembleMap
  have hlin : maskSinogram Ω (∑ Ω' ∈ P.parts, maskSinogram Ω' (f (maskSinogram Ω'ᶜ y))) =
      ∑ Ω' ∈ P.parts, maskSinogram Ω (maskSinogram Ω' (f (maskSinogram Ω'ᶜ y))) := by
    ext i j
    classical
    rw [Matrix.sum_apply]
    by_cases h : (i, j) ∈ Ω
    · rw [maskSinogram_apply_of_mem _ h, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun Ω' _ ↦ (maskSinogram_apply_of_mem _ h).symm
    · rw [maskSinogram_apply_of_notMem _ h]
      exact (Finset.sum_eq_zero fun Ω' _ ↦ maskSinogram_apply_of_notMem _ h).symm
  rw [hlin, Finset.sum_eq_single Ω]
  · exact maskSinogram_idem Ω _
  · intro Ω' hΩ' hne
    exact maskSinogram_disjoint (P.disjoint hΩ hΩ' hne.symm) _
  · intro hnotMem
    exact False.elim (hnotMem hΩ)

/-- Pointwise evaluation of `assembleMap` at coordinates $(i, j)$ in terms of the unique part
`P.part (i, j)` containing $(i, j)$. -/
theorem assembleMap_apply (P : Finpartition (Finset.univ : Finset (ι × κ)))
    (f : Matrix ι κ ℝ → Matrix ι κ ℝ) (y : Matrix ι κ ℝ) (i : ι) (j : κ) :
    assembleMap P f y i j = f (maskSinogram (P.part (i, j))ᶜ y) i j := by
  have hpart_mem : P.part (i, j) ∈ P.parts := P.part_mem.mpr (Finset.mem_univ _)
  have hij_mem : (i, j) ∈ P.part (i, j) := P.mem_part_self.mpr (Finset.mem_univ _)
  have hmask := congr_fun (congr_fun (assembleMap_apply_part hpart_mem f y) i) j
  simpa [maskSinogram_apply, hij_mem] using hmask

/-- Every assembled mapping $f^{\mathcal{P}}$ (`manuscript.tex:170`) is
$\mathcal{P}$-invariant (`manuscript.tex:172`). -/
theorem isPartitionInvariant_assembleMap (P : Finpartition (Finset.univ : Finset (ι × κ)))
    (f : Matrix ι κ ℝ → Matrix ι κ ℝ) :
    IsPartitionInvariant P (assembleMap P f) := by
  intro Ω hΩ y z hyz
  rw [assembleMap_apply_part hΩ, assembleMap_apply_part hΩ, hyz]

end PartitionInvariance

end Papers.arxiv_2607_10898
