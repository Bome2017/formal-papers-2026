module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhabrata Das, Partha Sarathi Ghosh,
   "Stability of Haagerup property under graph product", arXiv:2602.03568,
   https://arxiv.org/abs/2602.03568, DOI: https://doi.org/10.1007/s00013-023-01904-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Amenable.HaagerupProperty.Basic
public import PaperLib.GroupTheory.Amenable.HaagerupProperty.Characterization
public import TauCeti.RepresentationTheory.Continuous.Unitary.PositiveDefinite

/-!
# Positive-Definite Kernels, Schoenberg's Criterion, and Haagerup Equivalences on Groups

This module formalizes Section 2 of Shubhabrata Das and Partha Sarathi Ghosh,
*Stability of Haagerup Property under Graph Product* (`arXiv:2602.03568v1`), establishing the
kernel-theoretic and group-theoretic foundations of positive-definite functions, conditionally
negative-definite functions, Hilbert squared-distance realizations, and sequential versus
conditionally negative-definite characterizations of the Haagerup property on discrete and finitely
generated groups.

## Main declarations

- **Left-invariant induced kernels and diagonal recovery**:
  `Papers.arxiv_2602_03568.leftInvKernel`, `Papers.arxiv_2602_03568.IsLeftInvKernel`,
  `Papers.arxiv_2602_03568.isLeftInvKernel_iff_mul_left`,
  `Papers.arxiv_2602_03568.kernelDiagFun`,
  `Papers.arxiv_2602_03568.kernelDiagFun_leftInvKernel`,
  `Papers.arxiv_2602_03568.leftInvKernel_kernelDiagFun`.
- **Positive-definite functions and unitary GNS representations**:
  `Papers.arxiv_2602_03568.IsPosDefGroupFun`,
  `Papers.arxiv_2602_03568.IsPosDefGroupFun.conj_inv`,
  `Papers.arxiv_2602_03568.isPosDefGroupFun_iff_posSemidef_leftInvKernel`,
  `Papers.arxiv_2602_03568.isPosDefGroupFun_iff_posSemidef`,
  `Papers.arxiv_2602_03568.isPosDefGroupFun_kernelDiagFun_iff`,
  `Papers.arxiv_2602_03568.isPosDefGroupFun_iff_exists_isUnitary`,
  `Papers.arxiv_2602_03568.isPosDefGroupFun_and_map_one_iff_exists_unit_isUnitary`.
- **Conditionally negative-definite functions and Hilbert squared-distance realizations**:
  `Papers.arxiv_2602_03568.IsComplexCNDGroupFun`,
  `Papers.arxiv_2602_03568.IsRealCNDGroupFun`,
  `Papers.arxiv_2602_03568.IsRealCNDGroupFun.symm`,
  `Papers.arxiv_2602_03568.isRealCNDGroupFun_and_map_one_iff_exists_hilbert_map`,
  `Papers.arxiv_2602_03568.isRealCNDGroupFun_and_map_one_iff_exists_normalized_hilbert_map`.
- **Schoenberg's exponential theorem and single-scale converse counterexample**:
  `Papers.arxiv_2602_03568.posSemidef_cexp_neg_of_isComplexConditionallyNegDef`,
  `Papers.arxiv_2602_03568.isPosDefGroupFun_cexp_neg_of_isComplexCNDGroupFun`,
  `Papers.arxiv_2602_03568.schoenberg_complex_kernel_iff`,
  `Papers.arxiv_2602_03568.isComplexCNDGroupFun_iff_forall_pos_isPosDefGroupFun`,
  `Papers.arxiv_2602_03568.schoenberg_single_scale_converse_counterexample`.
- **Sequential, word-length, proper conditionally negative-definite, and Hilbert Haagerup
  characterizations**:
  `Papers.arxiv_2602_03568.hasSequentialHaagerup_iff_isPosDefGroupFun`,
  `Papers.arxiv_2602_03568.hasSequentialHaagerup_iff_wordLength`,
  `Papers.arxiv_2602_03568.tendsto_exp_neg_div_one`,
  `Papers.arxiv_2602_03568.tendsto_exp_neg_div_cofinite_zero`,
  `Papers.arxiv_2602_03568.tendsto_exp_neg_div_wordLength_zero`,
  `Papers.arxiv_2602_03568.isPosDefGroupFun_exp_neg_div`,
  `Papers.arxiv_2602_03568.isNormalizedSequentialHaagerupApprox_exp_neg_div`,
  `Papers.arxiv_2602_03568.countable_of_fg`,
  `Papers.arxiv_2602_03568.hasHaagerupProperty_iff_hasSequentialHaagerup_of_fg`,
  `Papers.arxiv_2602_03568.hasHaagerupProperty_iff_hasProperSymmetricCND_of_fg`,
  `Papers.arxiv_2602_03568.hasSequentialHaagerup_iff_hasProperSymmetricCND_of_fg`,
  `Papers.arxiv_2602_03568.hasHaagerupProperty_iff_exists_isHaagerupRealization_of_fg`.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2602.03568v1`, Section 2):

- Induced kernel $k_\phi(g, h) = \phi(h^{-1} g)$ and left-invariant diagonal recovery
  $\phi_k(g) = k(g, e)$ (`main.tex:159, 172`): `Papers.arxiv_2602_03568.leftInvKernel`,
  `Papers.arxiv_2602_03568.IsLeftInvKernel`, `Papers.arxiv_2602_03568.kernelDiagFun`,
  `Papers.arxiv_2602_03568.kernelDiagFun_leftInvKernel`,
  `Papers.arxiv_2602_03568.leftInvKernel_kernelDiagFun`,
  `Papers.arxiv_2602_03568.isPosDefGroupFun_kernelDiagFun_iff`,
  `Papers.arxiv_2602_03568.isComplexCNDGroupFun_kernelDiagFun_iff`,
  `Papers.arxiv_2602_03568.isRealCNDGroupFun_kernelDiagFun_iff`.
- Positive-definite functions $\sum_{i,j=1}^n c_i \overline{c_j} k_\phi(g_i, g_j) \ge 0$ and the
  unitary representation characterization $\phi(g) = \langle \pi(g)\xi, \xi \rangle$
  (`main.tex:159–162`): `Papers.arxiv_2602_03568.IsPosDefGroupFun`,
  `Papers.arxiv_2602_03568.isPosDefGroupFun_iff_posSemidef`,
  `Papers.arxiv_2602_03568.isPosDefGroupFun_iff_exists_isUnitary`,
  `Papers.arxiv_2602_03568.isPosDefGroupFun_and_map_one_iff_exists_unit_isUnitary` (noting that
  Mathlib's inner product `⟪ξ, π g ξ⟫_ℂ` is conjugate-linear in its first slot and linear in its
  second slot, matching the paper's first-slot-linear $\langle \pi(g)\xi, \xi \rangle$).
- Conditionally negative-definite functions and Equation (1)
  ($k_\phi(g, h) = \phi(h^{-1} g) = \|R(g) - R(h)\|^2$, `main.tex:163–169`):
  `Papers.arxiv_2602_03568.IsComplexCNDGroupFun`, `Papers.arxiv_2602_03568.IsRealCNDGroupFun`,
  `Papers.arxiv_2602_03568.isRealCNDGroupFun_and_map_one_iff_exists_hilbert_map`,
  `Papers.arxiv_2602_03568.isRealCNDGroupFun_and_map_one_iff_exists_normalized_hilbert_map`.
- Lemma 2.1 (`main.tex:174–176`):
  `Papers.arxiv_2602_03568.posSemidef_cexp_neg_of_isComplexConditionallyNegDef`,
  `Papers.arxiv_2602_03568.schoenberg_complex_kernel_iff`,
  `Papers.arxiv_2602_03568.schoenberg_single_scale_converse_counterexample`.
- Definition 2.2 (`main.tex:178–185`), the exponential sequence
  $\phi_n = e^{-\phi / n}$ (`main.tex:186`, indexed from $n + 1$ on `ℕ`), Definition 2.3
  (`main.tex:187–189`), and Haagerup Hilbert realizations
  (`main.tex:191`): `Papers.arxiv_2602_03568.hasSequentialHaagerup_iff_wordLength`,
  `Papers.arxiv_2602_03568.tendsto_exp_neg_div_one`,
  `Papers.arxiv_2602_03568.tendsto_exp_neg_div_cofinite_zero`,
  `Papers.arxiv_2602_03568.isPosDefGroupFun_exp_neg_div`,
  `Papers.arxiv_2602_03568.isNormalizedSequentialHaagerupApprox_exp_neg_div`,
  `Papers.arxiv_2602_03568.hasSequentialHaagerup_iff_hasProperSymmetricCND_of_fg`,
  `Papers.arxiv_2602_03568.hasHaagerupProperty_iff_exists_isHaagerupRealization_of_fg`.
-/

public section

namespace Papers.arxiv_2602_03568

open Filter InnerProductSpace Set Topology
open PaperLib
open scoped ComplexConjugate ComplexOrder Matrix RealInnerProductSpace

/-! ### Left-invariant induced kernels and diagonal recovery -/

section LeftInvKernel
variable {G α : Type*}

/-- Left-invariant kernel `k_φ(g, h) = φ(h⁻¹ * g)` on `G × G` induced by a function `φ : G → α`. -/
def leftInvKernel [Group G] (φ : G → α) (g h : G) : α :=
  φ (h⁻¹ * g)

/-- Definitional unfolding of `leftInvKernel`. -/
theorem leftInvKernel_def [Group G] (φ : G → α) :
    leftInvKernel φ = fun g h ↦ φ (h⁻¹ * g) := by
  rfl

/-- Pointwise evaluation of `leftInvKernel`. -/
@[simp, grind =]
theorem leftInvKernel_apply [Group G] (φ : G → α) (g h : G) :
    leftInvKernel φ g h = φ (h⁻¹ * g) := by
  rfl

/-- Left-translation invariance `k_φ(f * g, f * h) = k_φ(g, h)` of `leftInvKernel`. -/
theorem leftInvKernel_mul_left [Group G] (φ : G → α) (f g h : G) :
    leftInvKernel φ (f * g) (f * h) = leftInvKernel φ g h := by
  have hmul : (f * h)⁻¹ * (f * g) = h⁻¹ * g := by group
  rw [leftInvKernel_apply, leftInvKernel_apply, hmul]

/-- Evaluating `leftInvKernel φ` at `(g, 1)` recovers `φ g`. -/
theorem leftInvKernel_one_right [Group G] (φ : G → α) (g : G) :
    leftInvKernel φ g 1 = φ g := by
  rw [leftInvKernel_apply, inv_one, one_mul]

/-- Evaluating `leftInvKernel φ` on the diagonal `(g, g)` yields `φ 1`. -/
theorem leftInvKernel_self [Group G] (φ : G → α) (g : G) :
    leftInvKernel φ g g = φ 1 := by
  rw [leftInvKernel_apply, inv_mul_cancel]

/-- A kernel `k : G → G → α` on a group `G` is left-invariant if `k g h = k (h⁻¹ * g) 1` for all
`g, h : G`. -/
def IsLeftInvKernel [Group G] (k : G → G → α) : Prop :=
  ∀ g h : G, k g h = k (h⁻¹ * g) 1

/-- Definitional unfolding of `IsLeftInvKernel`. -/
theorem isLeftInvKernel_def [Group G] (k : G → G → α) :
    IsLeftInvKernel k = ∀ g h : G, k g h = k (h⁻¹ * g) 1 := by
  rfl

/-- Characterization of `IsLeftInvKernel`. -/
@[simp, grind =]
theorem isLeftInvKernel_iff [Group G] {k : G → G → α} :
    IsLeftInvKernel k ↔ ∀ g h : G, k g h = k (h⁻¹ * g) 1 := by
  rfl

/-- A kernel `k : G → G → α` satisfies `k g h = k (h⁻¹ * g) 1` for all `g, h : G` if and only if it
is invariant under simultaneous left multiplication `k (f * g) (f * h) = k g h`. -/
theorem isLeftInvKernel_iff_mul_left [Group G] {k : G → G → α} :
    IsLeftInvKernel k ↔ ∀ f g h : G, k (f * g) (f * h) = k g h := by
  rw [isLeftInvKernel_iff]
  refine ⟨fun hk f g h ↦ ?_, fun hmul g h ↦ ?_⟩
  · have hgrp : (f * h)⁻¹ * (f * g) = h⁻¹ * g := by group
    rw [hk (f * g) (f * h), hk g h, hgrp]
  · simpa only [inv_mul_cancel] using (hmul h⁻¹ g h).symm

/-- Every kernel of the form `leftInvKernel φ` satisfies `IsLeftInvKernel`. -/
theorem isLeftInvKernel_leftInvKernel [Group G] (φ : G → α) :
    IsLeftInvKernel (leftInvKernel φ) :=
  fun g h ↦ by rw [leftInvKernel_apply, leftInvKernel_apply, inv_one, one_mul]

/-- Function `φ_k(g) = k(g, 1)` on `G` extracted from a kernel `k : G → G → α` along the
right-identity slice. -/
def kernelDiagFun [One G] (k : G → G → α) (g : G) : α :=
  k g 1

/-- Definitional unfolding of `kernelDiagFun`. -/
theorem kernelDiagFun_def [One G] (k : G → G → α) :
    kernelDiagFun k = fun g ↦ k g 1 := by
  rfl

/-- Pointwise evaluation of `kernelDiagFun`. -/
@[simp, grind =]
theorem kernelDiagFun_apply [One G] (k : G → G → α) (g : G) :
    kernelDiagFun k g = k g 1 := by
  rfl

/-- Extracting the right-identity slice of `leftInvKernel φ` recovers `φ`. -/
theorem kernelDiagFun_leftInvKernel [Group G] (φ : G → α) :
    kernelDiagFun (leftInvKernel φ) = φ := by
  ext g
  exact leftInvKernel_one_right φ g

/-- Rebuilding `leftInvKernel` from `kernelDiagFun k` recovers any left-invariant kernel `k`. -/
theorem leftInvKernel_kernelDiagFun [Group G] {k : G → G → α} (hk : IsLeftInvKernel k) :
    leftInvKernel (kernelDiagFun k) = k := by
  ext g h
  rw [leftInvKernel_apply, kernelDiagFun_apply, ← hk g h]

end LeftInvKernel

/-! ### Positive-definite functions and unitary GNS representations -/

section PositiveDefinite
universe u

/-- A complex-valued function `φ : G → ℂ` on a group `G` is **positive definite** if for every
finite family `g : Fin n → G` and `c : Fin n → ℂ`, the quadratic form
`∑ i, ∑ j, c i * conj (c j) * leftInvKernel φ (g i) (g j)` is real and nonnegative in the
`ComplexOrder` partial order. -/
def IsPosDefGroupFun {G : Type*} [Group G] (φ : G → ℂ) : Prop :=
  ∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
    0 ≤ ∑ i, ∑ j, c i * conj (c j) * leftInvKernel φ (g i) (g j)

/-- Definitional unfolding of `IsPosDefGroupFun`. -/
theorem isPosDefGroupFun_def {G : Type*} [Group G] (φ : G → ℂ) :
    IsPosDefGroupFun φ =
      ∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
        0 ≤ ∑ i, ∑ j, c i * conj (c j) * leftInvKernel φ (g i) (g j) := by
  rfl

/-- Characterization of `IsPosDefGroupFun` via finite Hermitian sums. -/
@[simp, grind =]
theorem isPosDefGroupFun_iff {G : Type*} [Group G] {φ : G → ℂ} :
    IsPosDefGroupFun φ ↔
      ∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
        0 ≤ ∑ i, ∑ j, c i * conj (c j) * leftInvKernel φ (g i) (g j) := by
  rfl

/-- Every positive-definite function `φ : G → ℂ` satisfies `0 ≤ φ 1` in the `ComplexOrder` partial
order. -/
theorem IsPosDefGroupFun.map_one_nonneg {G : Type*} [Group G] {φ : G → ℂ}
    (hφ : IsPosDefGroupFun φ) : 0 ≤ φ 1 := by
  simpa using (isPosDefGroupFun_iff.mp hφ) 1 ![1] ![1]

/-- The value `φ 1` of a positive-definite function `φ : G → ℂ` has zero imaginary part. -/
theorem IsPosDefGroupFun.map_one_im {G : Type*} [Group G] {φ : G → ℂ}
    (hφ : IsPosDefGroupFun φ) : (φ 1).im = 0 :=
  (Complex.nonneg_iff.mp hφ.map_one_nonneg).2.symm

/-- Polarization on `2 × 2` principal minors forces Hermitian inversion symmetry
`conj (φ g) = φ g⁻¹` for every positive-definite function `φ : G → ℂ`. -/
theorem IsPosDefGroupFun.conj_inv {G : Type*} [Group G] {φ : G → ℂ}
    (hφ : IsPosDefGroupFun φ) (g : G) : conj (φ g) = φ g⁻¹ := by
  have him0 : (φ 1).im = 0 := hφ.map_one_im
  have h1 := (Complex.nonneg_iff.mp ((isPosDefGroupFun_iff.mp hφ) 2 ![1, g] ![1, 1])).2
  have hI := (Complex.nonneg_iff.mp ((isPosDefGroupFun_iff.mp hφ) 2 ![1, g] ![1, Complex.I])).2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, leftInvKernel_apply,
    inv_one, one_mul, mul_one, inv_mul_cancel, map_one, Complex.conj_I, Complex.add_im,
    Complex.mul_im, Complex.neg_im, Complex.neg_re, Complex.I_re, Complex.I_im, him0,
    zero_mul, one_mul, mul_zero, add_zero] at h1 hI
  apply Complex.ext
  · simp only [Complex.conj_re]
    linarith
  · simp only [Complex.conj_im]
    linarith

/-- A function `φ : G → ℂ` satisfies `IsPosDefGroupFun φ` if and only if its left-invariant kernel
`leftInvKernel φ` is positive semidefinite. -/
theorem isPosDefGroupFun_iff_posSemidef_leftInvKernel {G : Type*} [Group G] {φ : G → ℂ} :
    IsPosDefGroupFun φ ↔ Matrix.PosSemidef (leftInvKernel φ) := by
  rw [TauCeti.posSemidef_iff_finite_sum.{_, _, 0}]
  refine ⟨fun hφ ↦ ⟨fun x y ↦ ?_, fun {ι : Type} _ v c ↦ ?_⟩,
    fun ⟨_, hpos⟩ ↦ isPosDefGroupFun_iff.mpr fun n g c ↦ ?_⟩
  · have hinv : (y⁻¹ * x)⁻¹ = x⁻¹ * y := by group
    simpa only [RCLike.star_def, leftInvKernel_apply, hinv] using hφ.conj_inv (y⁻¹ * x)
  · classical
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    refine ((isPosDefGroupFun_iff.mp hφ) (Fintype.card ι) (fun i ↦ v (e i))
      (fun i ↦ star (c (e i)))).trans_eq ?_
    refine Fintype.sum_equiv e _ (fun i ↦ ∑ j, star (c i) * leftInvKernel φ (v i) (v j) * c j)
      fun i ↦ ?_
    refine Fintype.sum_equiv e _
      (fun j ↦ star (c (e i)) * leftInvKernel φ (v (e i)) (v j) * c j) fun j ↦ ?_
    simp only [RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  · refine (hpos g (fun i ↦ star (c i))).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring

/-- A function `φ : G → ℂ` satisfies `IsPosDefGroupFun φ` if and only if the right-quotient kernel
`(g, h) ↦ φ (g⁻¹ * h)` is positive semidefinite. -/
theorem isPosDefGroupFun_iff_posSemidef {G : Type*} [Group G] {φ : G → ℂ} :
    IsPosDefGroupFun φ ↔ (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef := by
  change IsPosDefGroupFun φ ↔ Matrix.PosSemidef (fun g h : G ↦ φ (g⁻¹ * h))
  rw [TauCeti.posSemidef_iff_finite_sum.{_, _, 0}]
  refine ⟨fun hφ ↦ ⟨fun x y ↦ ?_, fun {ι : Type} _ v c ↦ ?_⟩,
    fun ⟨_, hpos⟩ ↦ isPosDefGroupFun_iff.mpr fun n g c ↦ ?_⟩
  · have hinv : (x⁻¹ * y)⁻¹ = y⁻¹ * x := by group
    simpa only [RCLike.star_def, hinv] using hφ.conj_inv (x⁻¹ * y)
  · classical
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    refine ((isPosDefGroupFun_iff.mp hφ) (Fintype.card ι) (fun i ↦ v (e i))
      (fun i ↦ c (e i))).trans_eq ?_
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv e _ (fun i ↦ ∑ j, star (c i) * φ ((v i)⁻¹ * v j) * c j) fun i ↦ ?_
    refine Fintype.sum_equiv e _ (fun j ↦ star (c (e i)) * φ ((v (e i))⁻¹ * v j) * c j) fun j ↦ ?_
    simp only [leftInvKernel_apply, RCLike.star_def]
    ring
  · refine (hpos g c).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [leftInvKernel_apply, RCLike.star_def]
    ring

/-- For a left-invariant kernel `k : G → G → ℂ`, its diagonal slice `kernelDiagFun k` is positive
definite on `G` if and only if `k` is positive semidefinite. -/
theorem isPosDefGroupFun_kernelDiagFun_iff {G : Type*} [Group G] {k : G → G → ℂ}
    (hk : IsLeftInvKernel k) :
    IsPosDefGroupFun (kernelDiagFun k) ↔ Matrix.PosSemidef k := by
  rw [isPosDefGroupFun_iff_posSemidef_leftInvKernel, leftInvKernel_kernelDiagFun hk]

/-- **GNS unitary characterization of positive-definite functions.** A function `φ : G → ℂ` on a
group `G` is positive definite if and only if there exist a complex Hilbert space `H` (in the same
universe as `G`), a unitary representation `π : ContRepresentation ℂ G H`, and a vector `ξ : H`
such that `φ g = ⟪ξ, π g ξ⟫_ℂ` for all `g : G`. -/
theorem isPosDefGroupFun_iff_exists_isUnitary {G : Type u} [Group G] {φ : G → ℂ} :
    IsPosDefGroupFun φ ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (π : ContRepresentation ℂ G H) (ξ : H),
        π.IsUnitary ∧ ∀ g, φ g = ⟪ξ, π g ξ⟫_ℂ := by
  rw [isPosDefGroupFun_iff_posSemidef]
  exact TauCeti.posSemidef_inv_mul_iff_exists_isUnitary.{0, u}

/-- **Unit-sphere GNS characterization of normalized positive-definite functions.** A function
`φ : G → ℂ` is positive definite with `φ 1 = 1` if and only if there exist a complex Hilbert space
`H` (in the same universe as `G`), a unitary representation `π : ContRepresentation ℂ G H`, and a
unit vector `ξ : H` (`‖ξ‖ = 1`) such that `φ g = ⟪ξ, π g ξ⟫_ℂ` for all `g : G`. -/
theorem isPosDefGroupFun_and_map_one_iff_exists_unit_isUnitary {G : Type u} [Group G]
    {φ : G → ℂ} :
    (IsPosDefGroupFun φ ∧ φ 1 = 1) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (π : ContRepresentation ℂ G H) (ξ : H),
        ‖ξ‖ = 1 ∧ π.IsUnitary ∧ ∀ g, φ g = ⟪ξ, π g ξ⟫_ℂ := by
  refine ⟨fun ⟨hφ, h1⟩ ↦ ?_, fun ⟨H, inst₁, inst₂, inst₃, π, ξ, hnorm, hπ, hcoeff⟩ ↦ ?_⟩
  · obtain ⟨H, inst₁, inst₂, inst₃, π, ξ, hπ, hcoeff⟩ :=
      isPosDefGroupFun_iff_exists_isUnitary.mp hφ
    refine ⟨H, inst₁, inst₂, inst₃, π, ξ, ?_, hπ, hcoeff⟩
    have hinner : ⟪ξ, ξ⟫_ℂ = 1 := by
      have h := hcoeff 1
      rwa [h1, map_one, one_apply_eq_self, eq_comm] at h
    have hsq : ‖ξ‖ ^ 2 = 1 := by
      have hre : (⟪ξ, ξ⟫_ℂ).re = 1 := by rw [hinner, Complex.one_re]
      rwa [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq (𝕜 := ℂ)] at hre
    nlinarith [norm_nonneg ξ]
  · refine ⟨isPosDefGroupFun_iff_exists_isUnitary.mpr ⟨H, inst₁, inst₂, inst₃, π, ξ, hπ, hcoeff⟩,
      ?_⟩
    rw [hcoeff 1, map_one, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hnorm]
    simp

end PositiveDefinite

/-! ### Conditionally negative-definite functions and Hilbert squared-distance realizations -/

section ConditionallyNegDef
universe u

/-- A complex-valued function `φ : G → ℂ` on a group `G` is **complex conditionally negative
definite** if its left-invariant kernel `leftInvKernel φ` is complex Hermitian conditionally
negative definite. -/
def IsComplexCNDGroupFun {G : Type*} [Group G] (φ : G → ℂ) : Prop :=
  HaagerupProperty.IsComplexConditionallyNegDef (leftInvKernel φ)

/-- Definitional unfolding of `IsComplexCNDGroupFun`. -/
theorem isComplexCNDGroupFun_def {G : Type*} [Group G] (φ : G → ℂ) :
    IsComplexCNDGroupFun φ = HaagerupProperty.IsComplexConditionallyNegDef (leftInvKernel φ) := by
  rfl

/-- Characterization of `IsComplexCNDGroupFun`. -/
@[simp, grind =]
theorem isComplexCNDGroupFun_iff {G : Type*} [Group G] {φ : G → ℂ} :
    IsComplexCNDGroupFun φ ↔ HaagerupProperty.IsComplexConditionallyNegDef (leftInvKernel φ) := by
  rfl

/-- Every complex conditionally negative-definite function satisfies `conj (φ g) = φ g⁻¹`. -/
theorem IsComplexCNDGroupFun.conj_inv {G : Type*} [Group G] {φ : G → ℂ}
    (hφ : IsComplexCNDGroupFun φ) (g : G) : conj (φ g) = φ g⁻¹ := by
  simpa only [RCLike.star_def, leftInvKernel_apply, inv_one, one_mul, mul_one] using
    (isComplexCNDGroupFun_iff.mp hφ).symm g 1

/-- For a left-invariant complex kernel `k : G → G → ℂ`, its diagonal slice `kernelDiagFun k` is
complex conditionally negative definite on `G` if and only if `k` is complex conditionally negative
definite. -/
theorem isComplexCNDGroupFun_kernelDiagFun_iff {G : Type*} [Group G] {k : G → G → ℂ}
    (hk : IsLeftInvKernel k) :
    IsComplexCNDGroupFun (kernelDiagFun k) ↔ HaagerupProperty.IsComplexConditionallyNegDef k := by
  rw [isComplexCNDGroupFun_iff, leftInvKernel_kernelDiagFun hk]

/-- A real-valued function `φ : G → ℝ` on a group `G` is **conditionally negative definite** if its
left-invariant kernel `leftInvKernel φ` is symmetric conditionally negative definite. -/
def IsRealCNDGroupFun {G : Type*} [Group G] (φ : G → ℝ) : Prop :=
  TauCeti.IsConditionallyNegDef (leftInvKernel φ)

/-- Definitional unfolding of `IsRealCNDGroupFun`. -/
theorem isRealCNDGroupFun_def {G : Type*} [Group G] (φ : G → ℝ) :
    IsRealCNDGroupFun φ = TauCeti.IsConditionallyNegDef (leftInvKernel φ) := by
  rfl

/-- Characterization of `IsRealCNDGroupFun`. -/
@[simp, grind =]
theorem isRealCNDGroupFun_iff {G : Type*} [Group G] {φ : G → ℝ} :
    IsRealCNDGroupFun φ ↔ TauCeti.IsConditionallyNegDef (leftInvKernel φ) := by
  rfl

/-- Coercing a real function `φ : G → ℝ` to `ℂ` yields a complex conditionally negative-definite
function if and only if `φ` satisfies `IsRealCNDGroupFun φ`. -/
theorem isComplexCNDGroupFun_ofReal_iff {G : Type*} [Group G] {φ : G → ℝ} :
    IsComplexCNDGroupFun (fun g : G ↦ (φ g : ℂ)) ↔ IsRealCNDGroupFun φ := by
  rw [isComplexCNDGroupFun_iff, isRealCNDGroupFun_iff]
  exact HaagerupProperty.isComplexConditionallyNegDef_ofReal_iff (K := leftInvKernel φ)

/-- Every real conditionally negative-definite function on a group is symmetric (`φ g⁻¹ = φ g`). -/
theorem IsRealCNDGroupFun.symm {G : Type*} [Group G] {φ : G → ℝ}
    (hφ : IsRealCNDGroupFun φ) (g : G) : φ g⁻¹ = φ g := by
  simpa only [leftInvKernel_apply, inv_one, one_mul, mul_one] using
    (isRealCNDGroupFun_iff.mp hφ).symm 1 g

/-- Every real conditionally negative-definite function achieves its global minimum at `1 : G`:
`φ 1 ≤ φ g` for all `g : G`. -/
theorem IsRealCNDGroupFun.le_apply {G : Type*} [Group G] {φ : G → ℝ}
    (hφ : IsRealCNDGroupFun φ) (g : G) : φ 1 ≤ φ g := by
  have hc : ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i = 0 := by simp [Fin.sum_univ_two]
  have hle := (isRealCNDGroupFun_iff.mp hφ).fin_sum_nonpos (![1, g] : Fin 2 → G) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, leftInvKernel_apply,
    inv_one, mul_one, one_mul, inv_mul_cancel, hφ.symm g] at hle
  linarith

/-- For a left-invariant real kernel `k : G → G → ℝ`, its diagonal slice `kernelDiagFun k` satisfies
`IsRealCNDGroupFun` if and only if `k` is conditionally negative definite. -/
theorem isRealCNDGroupFun_kernelDiagFun_iff {G : Type*} [Group G] {k : G → G → ℝ}
    (hk : IsLeftInvKernel k) :
    IsRealCNDGroupFun (kernelDiagFun k) ↔ TauCeti.IsConditionallyNegDef k := by
  rw [isRealCNDGroupFun_iff, leftInvKernel_kernelDiagFun hk]

/-- **Hilbert squared-distance characterization of real conditionally negative-definite functions
vanishing at the identity.** For `φ : G → ℝ`, `φ` is conditionally negative definite with `φ 1 = 0`
if and only if there exist a complete real Hilbert space `H` (in the same universe as `G`) and a map
`R : G → H` such that `leftInvKernel φ g h = ‖R g - R h‖ ^ 2` for all `g, h : G`. -/
theorem isRealCNDGroupFun_and_map_one_iff_exists_hilbert_map {G : Type u} [Group G]
    {φ : G → ℝ} :
    (IsRealCNDGroupFun φ ∧ φ 1 = 0) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (R : G → H),
        ∀ g h : G, leftInvKernel φ g h = ‖R g - R h‖ ^ 2 := by
  have hdiag_iff : (∀ g : G, leftInvKernel φ g g = 0) ↔ φ 1 = 0 :=
    ⟨fun h ↦ by simpa only [leftInvKernel_self] using h 1,
      fun h1 g ↦ by rw [leftInvKernel_self, h1]⟩
  rw [isRealCNDGroupFun_iff, ← hdiag_iff]
  exact HaagerupProperty.exists_hilbert_norm_sub_sq_iff

/-- **Pointed Hilbert squared-distance characterization (`R 1 = 0`).** For `φ : G → ℝ`, `φ` is
conditionally negative definite with `φ 1 = 0` if and only if there exist a complete real Hilbert
space `H` (in the same universe as `G`) and a map `R : G → H` satisfying `R 1 = 0` and
`leftInvKernel φ g h = ‖R g - R h‖ ^ 2` for all `g, h : G`. -/
theorem isRealCNDGroupFun_and_map_one_iff_exists_normalized_hilbert_map {G : Type u} [Group G]
    {φ : G → ℝ} :
    (IsRealCNDGroupFun φ ∧ φ 1 = 0) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (R : G → H),
        R 1 = 0 ∧ ∀ g h : G, leftInvKernel φ g h = ‖R g - R h‖ ^ 2 := by
  refine ⟨fun ⟨hφ, h1⟩ ↦ HaagerupProperty.exists_hilbert_norm_sub_sq_pointed (1 : G)
    (isRealCNDGroupFun_iff.mp hφ) (fun g ↦ by rw [leftInvKernel_self, h1]),
    fun ⟨H, inst₁, inst₂, inst₃, R, _, hR⟩ ↦
      isRealCNDGroupFun_and_map_one_iff_exists_hilbert_map.mpr ⟨H, inst₁, inst₂, inst₃, R, hR⟩⟩

end ConditionallyNegDef

/-! ### Schoenberg's exponential theorem and single-scale converse counterexample -/

section Schoenberg

/-- **Forward direction of Schoenberg's criterion at `t = 1`.** For every complex Hermitian
conditionally negative-definite kernel `k : G → G → ℂ`, the exponential kernel
`(g, h) ↦ Complex.exp (-k g h)` is positive semidefinite. -/
theorem posSemidef_cexp_neg_of_isComplexConditionallyNegDef {G : Type*}
    {k : G → G → ℂ} (hk : HaagerupProperty.IsComplexConditionallyNegDef k) :
    Matrix.PosSemidef (fun g h : G ↦ Complex.exp (-k g h)) :=
  hk.posSemidef_exp_neg

/-- If `φ : G → ℂ` is complex conditionally negative definite on `G`, then `g ↦ Complex.exp (-φ g)`
is a positive-definite function on `G`. -/
theorem isPosDefGroupFun_cexp_neg_of_isComplexCNDGroupFun {G : Type*} [Group G] {φ : G → ℂ}
    (hφ : IsComplexCNDGroupFun φ) :
    IsPosDefGroupFun (fun g : G ↦ Complex.exp (-φ g)) := by
  rw [isPosDefGroupFun_iff_posSemidef_leftInvKernel]
  exact (isComplexCNDGroupFun_iff.mp hφ).posSemidef_exp_neg

/-- **Schoenberg's exponential kernel theorem.** A complex kernel `k : G → G → ℂ` is complex
Hermitian conditionally negative definite if and only if
`(g, h) ↦ Complex.exp (-(t : ℂ) * k g h)` is positive semidefinite for every `t > 0`. -/
theorem schoenberg_complex_kernel_iff {G : Type*} {k : G → G → ℂ} :
    HaagerupProperty.IsComplexConditionallyNegDef k ↔
      ∀ t : ℝ, 0 < t → Matrix.PosSemidef (fun g h : G ↦ Complex.exp (-(t : ℂ) * k g h)) :=
  HaagerupProperty.isComplexConditionallyNegDef_iff_posSemidef_exp_pos

/-- **Schoenberg's exponential theorem for group functions.** A function `φ : G → ℂ` on a group `G`
is complex conditionally negative definite if and only if `g ↦ Complex.exp (-(t : ℂ) * φ g)` is
positive definite on `G` for every `t > 0`. -/
theorem isComplexCNDGroupFun_iff_forall_pos_isPosDefGroupFun {G : Type*} [Group G] {φ : G → ℂ} :
    IsComplexCNDGroupFun φ ↔
      ∀ t : ℝ, 0 < t → IsPosDefGroupFun (fun g : G ↦ Complex.exp (-(t : ℂ) * φ g)) := by
  rw [isComplexCNDGroupFun_iff, schoenberg_complex_kernel_iff]
  refine forall_congr' fun t ↦ forall_congr' fun _ ↦ ?_
  rw [isPosDefGroupFun_iff_posSemidef_leftInvKernel, leftInvKernel_def, leftInvKernel_def]

/-- **Failure of the single-scale (`t = 1`) converse to Schoenberg's theorem on a finitely
generated infinite group.** The group `Multiplicative ℤ` is finitely generated and infinite, and
admits a left-invariant, zero-diagonal kernel `k : Multiplicative ℤ → Multiplicative ℤ → ℂ` whose
single-scale exponential `(g, h) ↦ Complex.exp (-k g h)` is positive semidefinite even though `k` is
not complex conditionally negative definite. -/
theorem schoenberg_single_scale_converse_counterexample :
    Group.FG (Multiplicative ℤ) ∧ Infinite (Multiplicative ℤ) ∧
      ∃ k : Multiplicative ℤ → Multiplicative ℤ → ℂ,
        IsLeftInvKernel k ∧ (∀ g, k g g = 0) ∧
          Matrix.PosSemidef (fun g h ↦ Complex.exp (-k g h)) ∧
          ¬ HaagerupProperty.IsComplexConditionallyNegDef k := by
  refine ⟨AddGroup.fg_iff_mul_fg.mp inferInstance,
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective,
    fun g h ↦ (HaagerupProperty.schoenbergIntKernel g h : ℂ), ?_, fun g ↦ by simp,
    HaagerupProperty.posSemidef_cexp_neg_schoenbergIntKernel,
    HaagerupProperty.not_isComplexConditionallyNegDef_schoenbergIntKernel⟩
  exact isLeftInvKernel_iff_mul_left.mpr fun f g h ↦
    congrArg Complex.ofReal (HaagerupProperty.schoenbergIntKernel_mul_left f g h)

end Schoenberg

/-! ### Sequential, word-length, proper CND, and Hilbert Haagerup characterizations -/

section HaagerupEquivalences
universe u

/-- Sequential Haagerup property characterized directly via `IsPosDefGroupFun`: existence of a
sequence `φ : ℕ → G → ℂ` converging pointwise to `1`, vanishing at infinity along `cofinite`, and
consisting of positive-definite functions. -/
theorem hasSequentialHaagerup_iff_isPosDefGroupFun {G : Type*} [Group G] :
    HaagerupProperty.HasSequentialHaagerup G ↔
      ∃ φ : ℕ → G → ℂ,
        (∀ g : G, Tendsto (fun n ↦ φ n g) atTop (𝓝 1)) ∧
          (∀ n : ℕ, Tendsto (φ n) cofinite (𝓝 0)) ∧
          (∀ n : ℕ, IsPosDefGroupFun (φ n)) := by
  rw [HaagerupProperty.hasSequentialHaagerup_iff]
  refine exists_congr fun φ ↦ ?_
  rw [HaagerupProperty.isSequentialHaagerupApprox_iff]
  simp_rw [isPosDefGroupFun_iff_posSemidef]
  tauto

/-- **Word-length characterization of the sequential Haagerup property on finitely generated
groups.** For any finite generating subset `A ⊆ G` (`Subgroup.closure A = ⊤`, `A.Finite`), `G` has
the sequential Haagerup property if and only if there exists a sequence `φ : ℕ → G → ℂ` of
positive-definite functions converging pointwise to `1` such that each `φ n` tends to `0` as the
word length `Group.wordLength A g` tends to `∞`. -/
theorem hasSequentialHaagerup_iff_wordLength {G : Type*} [Group G] {A : Set G}
    (hA : Subgroup.closure A = ⊤) (hAFin : A.Finite) :
    HaagerupProperty.HasSequentialHaagerup G ↔
      ∃ φ : ℕ → G → ℂ,
        (∀ g : G, Tendsto (fun n ↦ φ n g) atTop (𝓝 1)) ∧
          (∀ n : ℕ, Tendsto (φ n) (Filter.comap (Group.wordLength A) atTop) (𝓝 0)) ∧
          (∀ n : ℕ, IsPosDefGroupFun (φ n)) := by
  rw [hasSequentialHaagerup_iff_isPosDefGroupFun]
  refine exists_congr fun φ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact forall_congr' fun n ↦
    (HaagerupProperty.tendsto_wordLength_atTop_iff_tendsto_cofinite hA hAFin).symm

/-- For any function `φ : G → ℝ` and any `g : G`, the rescaled exponential sequence
`n ↦ exp(-φ g / (n + 1))` converges to `1` in `ℂ` as `n → ∞`. -/
theorem tendsto_exp_neg_div_one {G : Type*} (φ : G → ℝ) (g : G) :
    Tendsto (fun n : ℕ ↦ (Real.exp (-φ g / (n + 1 : ℝ)) : ℂ)) atTop (𝓝 1) := by
  have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hdiv : Tendsto (fun n : ℕ ↦ -φ g / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  exact (Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).comp
    ((Real.continuous_exp.tendsto' 0 1 Real.exp_zero).comp hdiv)

/-- If `φ : G → ℝ` tends to `+∞` along `cofinite`, then for every `n : ℕ` the function
`g ↦ exp(-φ g / (n + 1))` vanishes at infinity along `cofinite`. -/
theorem tendsto_exp_neg_div_cofinite_zero {G : Type*} {φ : G → ℝ}
    (hproper : Tendsto φ cofinite atTop) (n : ℕ) :
    Tendsto (fun g : G ↦ (Real.exp (-φ g / (n + 1 : ℝ)) : ℂ)) cofinite (𝓝 0) := by
  have hc : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hscale : Tendsto (fun g : G ↦ -φ g / (n + 1 : ℝ)) cofinite atBot :=
    (tendsto_neg_atTop_atBot.comp (hproper.atTop_mul_const hc)).congr fun g ↦ by
      simp only [Function.comp_apply]; ring
  exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp
    (Real.tendsto_exp_atBot.comp hscale)

/-- On a group generated by a finite subset `A ⊆ G`, if `φ : G → ℝ` tends to `+∞` as word length
grows, then each `g ↦ exp(-φ g / (n + 1))` tends to `0` as word length grows. -/
theorem tendsto_exp_neg_div_wordLength_zero {G : Type*} [Group G] {A : Set G}
    (hA : Subgroup.closure A = ⊤) (hAFin : A.Finite) {φ : G → ℝ}
    (hproper : Tendsto φ (Filter.comap (Group.wordLength A) atTop) atTop) (n : ℕ) :
    Tendsto (fun g : G ↦ (Real.exp (-φ g / (n + 1 : ℝ)) : ℂ))
      (Filter.comap (Group.wordLength A) atTop) (𝓝 0) := by
  rw [HaagerupProperty.tendsto_wordLength_atTop_iff_tendsto_cofinite hA hAFin] at hproper ⊢
  exact tendsto_exp_neg_div_cofinite_zero hproper n

/-- If `φ : G → ℝ` is conditionally negative definite on `G`, then for every `n : ℕ` the rescaled
exponential `g ↦ exp(-φ g / (n + 1))` is positive definite on `G`. -/
theorem isPosDefGroupFun_exp_neg_div {G : Type*} [Group G] {φ : G → ℝ}
    (hφ : IsRealCNDGroupFun φ) (n : ℕ) :
    IsPosDefGroupFun (fun g : G ↦ (Real.exp (-φ g / (n + 1 : ℝ)) : ℂ)) := by
  rw [isPosDefGroupFun_iff_posSemidef_leftInvKernel]
  have hpos : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  have heq : (leftInvKernel fun g : G ↦ (Real.exp (-φ g / (n + 1 : ℝ)) : ℂ)) =
      fun g h : G ↦ (Real.exp (-(((n : ℝ) + 1)⁻¹ * leftInvKernel φ g h)) : ℂ) := by
    ext g h
    simp only [leftInvKernel_apply, Complex.ofReal_inj]
    congr 1
    ring
  rw [heq]
  exact (isRealCNDGroupFun_iff.mp hφ).posSemidef_exp_of_nonneg hpos

/-- For any real conditionally negative-definite function `φ : G → ℝ` tending to `+∞` along
`cofinite`, the sequence `n ↦ (g ↦ exp(-φ g / (n + 1)))` is a sequential Haagerup approximation on
`G`. -/
theorem isSequentialHaagerupApprox_exp_neg_div {G : Type*} [Group G] {φ : G → ℝ}
    (hφ : IsRealCNDGroupFun φ) (hproper : Tendsto φ cofinite atTop) :
    HaagerupProperty.IsSequentialHaagerupApprox
      (fun n g ↦ (Real.exp (-φ g / (n + 1 : ℝ)) : ℂ)) := by
  rw [HaagerupProperty.isSequentialHaagerupApprox_iff]
  exact ⟨fun n ↦ isPosDefGroupFun_iff_posSemidef.mp (isPosDefGroupFun_exp_neg_div hφ n),
    tendsto_exp_neg_div_cofinite_zero hproper, tendsto_exp_neg_div_one φ⟩

/-- When `φ : G → ℝ` is proper symmetric conditionally negative definite with `φ 1 = 0`, the
exponential sequence `n ↦ (g ↦ exp(-φ g / (n + 1)))` is a normalized sequential Haagerup
approximation on `G`. -/
theorem isNormalizedSequentialHaagerupApprox_exp_neg_div {G : Type*} [Group G] {φ : G → ℝ}
    (hφ : HaagerupProperty.IsProperSymmetricCND φ) (h1 : φ 1 = 0) :
    HaagerupProperty.IsNormalizedSequentialHaagerupApprox
      (fun n g ↦ (Real.exp (-φ g / (n + 1 : ℝ)) : ℂ)) :=
  hφ.isSequentialHaagerupApprox_exp h1

/-- `HaagerupProperty.IsProperSymmetricCND φ` is equivalent to `IsRealCNDGroupFun φ` together with
cofinite divergence `Tendsto φ cofinite atTop` (symmetry `φ g⁻¹ = φ g` being automatic). -/
theorem isProperSymmetricCND_iff_isRealCNDGroupFun {G : Type*} [Group G] {φ : G → ℝ} :
    HaagerupProperty.IsProperSymmetricCND φ ↔ IsRealCNDGroupFun φ ∧ Tendsto φ cofinite atTop := by
  rw [HaagerupProperty.isProperSymmetricCND_iff, isRealCNDGroupFun_iff, leftInvKernel_def]
  exact ⟨fun ⟨hcnd, _, hlim⟩ ↦ ⟨hcnd, hlim⟩,
    fun ⟨hcnd, hlim⟩ ↦ ⟨hcnd, (isRealCNDGroupFun_iff.mpr hcnd).symm, hlim⟩⟩

/-- On a group generated by a finite subset `A ⊆ G`, `HaagerupProperty.IsProperSymmetricCND φ` is
equivalent to `IsRealCNDGroupFun φ` together with `φ g → +∞` as `Group.wordLength A g → ∞`. -/
theorem isProperSymmetricCND_iff_wordLength {G : Type*} [Group G] {A : Set G}
    (hA : Subgroup.closure A = ⊤) (hAFin : A.Finite) {φ : G → ℝ} :
    HaagerupProperty.IsProperSymmetricCND φ ↔
      IsRealCNDGroupFun φ ∧ Tendsto φ (Filter.comap (Group.wordLength A) atTop) atTop := by
  rw [isProperSymmetricCND_iff_isRealCNDGroupFun,
    HaagerupProperty.tendsto_wordLength_atTop_iff_tendsto_cofinite hA hAFin]

/-- Every finitely generated group `[Group.FG G]` is countable. -/
theorem countable_of_fg (G : Type*) [Group G] [hG : Group.FG G] : Countable G := by
  obtain ⟨S, hS, hSFin⟩ := Group.fg_iff.mp hG
  exact HaagerupProperty.countable_of_closure_eq_top_of_finite hS hSFin

/-- On any countable discrete group `G`, the sequential Haagerup property is equivalent to the
existence of a proper symmetric conditionally negative-definite function on `G`. -/
theorem hasSequentialHaagerup_iff_hasProperSymmetricCND_of_countable {G : Type u} [Group G]
    [Countable G] :
    HaagerupProperty.HasSequentialHaagerup G ↔ HaagerupProperty.HasProperSymmetricCND G :=
  HaagerupProperty.hasHaagerupProperty_iff_hasSequentialHaagerup.symm.trans
    HaagerupProperty.hasHaagerupProperty_iff_hasProperSymmetricCND

/-- On any finitely generated group `[Group.FG G]`, `TauCeti.HasHaagerupProperty G` is equivalent to
`HaagerupProperty.HasSequentialHaagerup G`. -/
theorem hasHaagerupProperty_iff_hasSequentialHaagerup_of_fg {G : Type u} [Group G] [Group.FG G] :
    TauCeti.HasHaagerupProperty G ↔ HaagerupProperty.HasSequentialHaagerup G := by
  let _ : Countable G := countable_of_fg G
  exact HaagerupProperty.hasHaagerupProperty_iff_hasSequentialHaagerup

/-- On any finitely generated group `[Group.FG G]`, `TauCeti.HasHaagerupProperty G` is equivalent to
`HaagerupProperty.HasProperSymmetricCND G`. -/
theorem hasHaagerupProperty_iff_hasProperSymmetricCND_of_fg {G : Type u} [Group G] [Group.FG G] :
    TauCeti.HasHaagerupProperty G ↔ HaagerupProperty.HasProperSymmetricCND G := by
  let _ : Countable G := countable_of_fg G
  exact HaagerupProperty.hasHaagerupProperty_iff_hasProperSymmetricCND

/-- On any finitely generated group `[Group.FG G]`, the sequential Haagerup characterization is
equivalent to the proper symmetric conditionally negative-definite characterization. -/
theorem hasSequentialHaagerup_iff_hasProperSymmetricCND_of_fg {G : Type u} [Group G] [Group.FG G] :
    HaagerupProperty.HasSequentialHaagerup G ↔ HaagerupProperty.HasProperSymmetricCND G := by
  let _ : Countable G := countable_of_fg G
  exact hasSequentialHaagerup_iff_hasProperSymmetricCND_of_countable

/-- On any finitely generated group `[Group.FG G]`, `TauCeti.HasHaagerupProperty G` is equivalent to
the existence of a complete real Hilbert space `H` (in the same universe as `G`), a proper
symmetric conditionally negative-definite function `φ : G → ℝ`, and a normalized Hilbert map
`R : G → H` realizing `leftInvKernel φ g h = ‖R g - R h‖ ^ 2`
(`HaagerupProperty.IsHaagerupRealization φ R`). -/
theorem hasHaagerupProperty_iff_exists_isHaagerupRealization_of_fg {G : Type u} [Group G]
    [Group.FG G] :
    TauCeti.HasHaagerupProperty G ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (φ : G → ℝ) (R : G → H),
        HaagerupProperty.IsHaagerupRealization φ R := by
  let _ : Countable G := countable_of_fg G
  exact HaagerupProperty.hasHaagerupProperty_iff_exists_isHaagerupRealization

end HaagerupEquivalences

end Papers.arxiv_2602_03568
