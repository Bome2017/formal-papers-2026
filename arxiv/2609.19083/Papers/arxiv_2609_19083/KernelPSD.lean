module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus M. Noack, Maher B. Alghalayini, Mark
   D. Risser, "A General Kernel Framework for Non-CND Distance Measures Using |D|-Dimensional
   Sparse Landmark Embeddings", arXiv:2609.19083 (v2), https://arxiv.org/abs/2609.19083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19083.Defs
public import PaperLib.Analysis.PositiveDefinite.Universal
public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.Analysis.Fourier.MaternSobolev

/-!
# Positive Semi-Definiteness of SLE Kernels

Formalization of the positive semi-definiteness (PSD) guarantees for composed feature-map kernels
and Sparse Landmark Embedding (SLE) kernels from `arXiv:2609.19083v2`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General composed kernels and CND background** (Section 3, Section 4.1 Eq. (1)–(2), Remark 1):
   pullback of any PSD kernel `h : Y → Y → ℝ` along an arbitrary feature map `φ : X → Y` is PSD
   (`posSemidef_composedKernel`) and satisfies the finite-sample quadratic-form nonnegativity of
   Eq. (2) (`quadraticForm_composedKernel_nonneg`), with no assumptions on the distance `d`
   (Remark 1). For conditionally negative-definite kernels, Schoenberg's theorem recovers PSD
   exponential kernels (`posSemidef_composedKernel_of_isConditionallyNegDef`).
2. **SLE-RBF and SLE-Matérn kernels** (Section 4.4 Eq. (6) and Appendix A.1, Theorem 1):
   positive semi-definiteness of the Euclidean RBF kernel on any real inner-product space
   (`posSemidef_rbfKernel`), composed RBF kernels (`posSemidef_rbfKernel_embedding`),
   heterogeneous and stationary SLE-RBF kernels (`posSemidef_sleRbfKernel`,
   `posSemidef_sleStationaryRbfKernel`), and SLE kernels with Matérn inner kernels
   (`posSemidef_sleMaternKernel`, `posSemidef_sleStationaryMaternKernel`).
3. **Non-stationary SLE kernels** (Appendix B, Eq. (7)–(8), Proposition 2, and Appendix B.1):
   positive semi-definiteness with spatially varying bump parameters `a(·), r(·), β(·)`
   (`posSemidef_sleNsRbfKernel`) and spatially varying signal amplitude `σ(·)`
   (`posSemidef_sleNsVarRbfKernel`), plus specialization back to the stationary kernel.

## Main declarations

* `Papers.arxiv_2609_19083.posSemidef_composedKernel`,
  `Papers.arxiv_2609_19083.quadraticForm_composedKernel_nonneg`,
  `Papers.arxiv_2609_19083.posSemidef_composedKernel_of_isConditionallyNegDef`,
  `Papers.arxiv_2609_19083.posSemidef_rbf_of_sq_isConditionallyNegDef`.
* `Papers.arxiv_2609_19083.posSemidef_rbfKernel`,
  `Papers.arxiv_2609_19083.posSemidef_rbfKernel_embedding`,
  `Papers.arxiv_2609_19083.posSemidef_sleRbfKernel`,
  `Papers.arxiv_2609_19083.posSemidef_sleStationaryRbfKernel`,
  `Papers.arxiv_2609_19083.quadraticForm_sleRbfKernel_nonneg`,
  `Papers.arxiv_2609_19083.posSemidef_sleMaternKernel`,
  `Papers.arxiv_2609_19083.posSemidef_sleStationaryMaternKernel`.
* `Papers.arxiv_2609_19083.posSemidef_sleNsRbfKernel`,
  `Papers.arxiv_2609_19083.posSemidef_sleNsVarRbfKernel`,
  `Papers.arxiv_2609_19083.sleNsRbfKernel_const`,
  `Papers.arxiv_2609_19083.sleNsVarRbfKernel_const`.

## Source correspondence

`sle_paper_revised.tex` (`arXiv:2609.19083v2`):
* Section 3 (lines 215–224): `posSemidef_rbf_of_sq_isConditionallyNegDef`.
* Section 4.1, Eq. (1)–(2) (lines 251–262) & Remark 1 (`rem:distreq`, lines 270–272):
  `posSemidef_composedKernel`, `quadraticForm_composedKernel_nonneg`,
  `posSemidef_composedKernel_of_isConditionallyNegDef`.
* Section 4.4, Eq. (6) (`eq:sle`, lines 397–406) & Appendix A.1, Theorem 1 (`thm:psd`,
  lines 666–684): `posSemidef_rbfKernel`, `posSemidef_rbfKernel_embedding`,
  `posSemidef_sleRbfKernel`, `posSemidef_sleStationaryRbfKernel`,
  `quadraticForm_sleRbfKernel_nonneg`, `posSemidef_sleMaternKernel`,
  `posSemidef_sleStationaryMaternKernel`.
* Appendix B, Eq. (7)–(8) & Proposition 2 (`prop:ns_psd`, lines 984–1016) &
  Appendix B.1 (lines 1045–1050): `posSemidef_sleNsRbfKernel`, `posSemidef_sleNsVarRbfKernel`,
  `sleNsRbfKernel_const`, `sleNsVarRbfKernel_const`.
-/

public section

namespace Papers.arxiv_2609_19083

open scoped InnerProductSpace Matrix

/-! ### General Composed Kernels and CND Background -/

/-- Pullback of any positive semi-definite kernel `h : Y → Y → ℝ` along an arbitrary feature
map `φ : X → Y` is positive semi-definite without any assumptions on `X` or `φ`. -/
theorem posSemidef_composedKernel {X Y : Type*} {h : Y → Y → ℝ} (hh : Matrix.PosSemidef h)
    (φ : X → Y) : Matrix.PosSemidef (composedKernel h φ) := by
  have heq : composedKernel h φ = (Matrix.of h).submatrix φ φ := by
    ext x x'
    rw [composedKernel_def, Matrix.submatrix_apply, Matrix.of_apply]
  rw [heq]
  exact hh.submatrix φ

/-- Finite-sample quadratic-form nonnegativity for any composed kernel `h(φ(·), φ(·))` with
`h` positive semi-definite. -/
theorem quadraticForm_composedKernel_nonneg {X Y : Type*} {h : Y → Y → ℝ}
    (hh : Matrix.PosSemidef h) (φ : X → Y) {N : ℕ} (pts : Fin N → X) (c : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * c j * composedKernel h φ (pts i) (pts j) := by
  have hpsd := (TauCeti.posSemidef_iff_finite_sum.mp (posSemidef_composedKernel hh φ)).2 pts c
  refine hpsd.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [star_trivial]
  ring

/-- If `d : X → X → ℝ` is conditionally negative definite and `0 < ℓ`, then the exponential
kernel `σ ^ 2 * exp (-(d x x' / (2 * ℓ ^ 2)))` is positive semi-definite. -/
theorem posSemidef_composedKernel_of_isConditionallyNegDef {X : Type*} {d : X → X → ℝ}
    (hd : TauCeti.IsConditionallyNegDef d) (σ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Matrix.PosSemidef (fun x x' ↦ σ ^ 2 * Real.exp (-(d x x' / (2 * ℓ ^ 2)))) := by
  have ht : 0 ≤ 1 / (2 * ℓ ^ 2) := (div_pos one_pos (mul_pos two_pos (sq_pos_of_pos hℓ))).le
  have hexp := hd.posSemidef_real_exp_of_nonneg ht
  have hsmul := hexp.smul (sq_nonneg σ)
  have heq : σ ^ 2 • Matrix.of (fun x x' : X ↦ Real.exp (-(1 / (2 * ℓ ^ 2) * d x x'))) =
      fun x x' ↦ σ ^ 2 * Real.exp (-(d x x' / (2 * ℓ ^ 2))) := by
    ext x x'
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    congr 2
    ring
  exact heq ▸ hsmul

/-- Schoenberg's theorem for squared distances: if `d(x, x')^2` is conditionally negative
definite and `0 < ℓ`, then `σ ^ 2 * exp (-(d x x' ^ 2 / (2 * ℓ ^ 2)))` is positive
semi-definite. -/
theorem posSemidef_rbf_of_sq_isConditionallyNegDef {X : Type*} {d : X → X → ℝ}
    (hd : TauCeti.IsConditionallyNegDef (fun x x' ↦ d x x' ^ 2)) (σ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Matrix.PosSemidef (fun x x' ↦ σ ^ 2 * Real.exp (-(d x x' ^ 2 / (2 * ℓ ^ 2)))) :=
  posSemidef_composedKernel_of_isConditionallyNegDef hd σ hℓ

/-! ### SLE-RBF and SLE-Matérn Positive Semi-Definiteness -/

/-- Positive semi-definiteness of the Euclidean RBF kernel `rbfKernel` on any real inner-product
space `E`. -/
theorem posSemidef_rbfKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ ℓ : ℝ) : Matrix.PosSemidef (rbfKernel (E := E) σ ℓ) := by
  have hexp : Matrix.PosSemidef (fun z z' : E ↦ Real.exp (-(1 / (2 * ℓ ^ 2)) * ‖z - z'‖ ^ 2)) :=
    TauCeti.posSemidef_exp_neg_mul_sq_dist (E := E) (c := 1 / (2 * ℓ ^ 2)) (by positivity)
  have hsmul := hexp.smul (sq_nonneg σ)
  have heq : σ ^ 2 • Matrix.of (fun z z' : E ↦ Real.exp (-(1 / (2 * ℓ ^ 2)) * ‖z - z'‖ ^ 2)) =
      rbfKernel (E := E) σ ℓ := by
    ext z z'
    rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, rbfKernel_def]
    congr 2
    ring
  exact heq ▸ hsmul

/-- For any space `X` and any mapping `φ : X → EuclideanSpace ℝ (Fin m)`, the composed RBF kernel
`composedKernel (rbfKernel σ ℓ) φ` is positive semi-definite on `X`. -/
theorem posSemidef_rbfKernel_embedding {X : Type*} {m : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin m)) (σ ℓ : ℝ) :
    Matrix.PosSemidef (composedKernel (rbfKernel σ ℓ) φ) :=
  posSemidef_composedKernel (posSemidef_rbfKernel σ ℓ) φ

/-- The heterogeneous-parameter SLE-RBF kernel `sleRbfKernel` is positive semi-definite for any
type `X` and arbitrary `d : X → X → ℝ`. -/
theorem posSemidef_sleRbfKernel {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : Fin m → ℝ) (σ ℓ : ℝ) :
    Matrix.PosSemidef (sleRbfKernel d landmarks a r β σ ℓ) := by
  have heq : sleRbfKernel d landmarks a r β σ ℓ =
      composedKernel (rbfKernel σ ℓ) (sleEmbedding d landmarks a r β) := by
    ext x x'
    rw [sleRbfKernel_def, composedKernel_def]
  rw [heq]
  exact posSemidef_rbfKernel_embedding (sleEmbedding d landmarks a r β) σ ℓ

/-- Finite-sample quadratic-form nonnegativity for `sleRbfKernel` on arbitrary point collections. -/
theorem quadraticForm_sleRbfKernel_nonneg {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ) (σ ℓ : ℝ) {N : ℕ} (pts : Fin N → X)
    (c : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N,
      c i * c j * sleRbfKernel d landmarks a r β σ ℓ (pts i) (pts j) := by
  have heq : ∀ x x', sleRbfKernel d landmarks a r β σ ℓ x x' =
      composedKernel (rbfKernel σ ℓ) (sleEmbedding d landmarks a r β) x x' := fun x x' ↦ by
    rw [sleRbfKernel_def, composedKernel_def]
  simp_rw [heq]
  exact quadraticForm_composedKernel_nonneg (posSemidef_rbfKernel σ ℓ)
    (sleEmbedding d landmarks a r β) pts c

/-- The stationary SLE-RBF kernel `sleStationaryRbfKernel` is positive semi-definite for any
`d : X → X → ℝ`. -/
theorem posSemidef_sleStationaryRbfKernel {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β σ ℓ : ℝ) :
    Matrix.PosSemidef (sleStationaryRbfKernel d landmarks a r β σ ℓ) := by
  have heq : sleStationaryRbfKernel d landmarks a r β σ ℓ =
      composedKernel (rbfKernel σ ℓ) (sleStationaryEmbedding d landmarks a r β) := by
    ext x x'
    rw [sleStationaryRbfKernel_def, composedKernel_def]
  rw [heq]
  exact posSemidef_rbfKernel_embedding (sleStationaryEmbedding d landmarks a r β) σ ℓ

/-- The SLE-Matérn kernel is positive semi-definite on `X` for any distance `d : X → X → ℝ`,
smoothness `0 < ν`, and inverse scale `0 < ℓ`. -/
theorem posSemidef_sleMaternKernel {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : Fin m → ℝ) {ν ℓ : ℝ} (hν : 0 < ν) (hℓ : 0 < ℓ) :
    Matrix.PosSemidef
      (composedKernel (Real.maternKernel (E := EuclideanSpace ℝ (Fin m)) ν ℓ)
        (sleEmbedding d landmarks a r β)) :=
  posSemidef_composedKernel (Real.posSemidef_maternKernel hν hℓ) (sleEmbedding d landmarks a r β)

/-- The stationary SLE-Matérn kernel is positive semi-definite on `X` for any `d : X → X → ℝ`,
smoothness `0 < ν`, and inverse scale `0 < ℓ`. -/
theorem posSemidef_sleStationaryMaternKernel {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : ℝ) {ν ℓ : ℝ} (hν : 0 < ν) (hℓ : 0 < ℓ) :
    Matrix.PosSemidef
      (composedKernel (Real.maternKernel (E := EuclideanSpace ℝ (Fin m)) ν ℓ)
        (sleStationaryEmbedding d landmarks a r β)) :=
  posSemidef_composedKernel (Real.posSemidef_maternKernel hν hℓ)
    (sleStationaryEmbedding d landmarks a r β)

/-! ### Non-Stationary SLE Positive Semi-Definiteness -/

/-- The non-stationary SLE-RBF kernel `sleNsRbfKernel` with spatially varying `a, r, β : X → ℝ`
is positive semi-definite on `X` for any `d : X → X → ℝ`. -/
theorem posSemidef_sleNsRbfKernel {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : X → ℝ) (σ ℓ : ℝ) :
    Matrix.PosSemidef (sleNsRbfKernel d landmarks a r β σ ℓ) := by
  have heq : sleNsRbfKernel d landmarks a r β σ ℓ =
      composedKernel (rbfKernel σ ℓ) (sleNsEmbedding d landmarks a r β) := by
    ext x x'
    rw [sleNsRbfKernel_def, composedKernel_def]
  rw [heq]
  exact posSemidef_rbfKernel_embedding (sleNsEmbedding d landmarks a r β) σ ℓ

/-- The non-stationary SLE-RBF kernel with spatially varying signal amplitude `σ : X → ℝ` is
positive semi-definite on `X` for any `d : X → X → ℝ`. -/
theorem posSemidef_sleNsVarRbfKernel {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β σ : X → ℝ) (ℓ : ℝ) :
    Matrix.PosSemidef (sleNsVarRbfKernel d landmarks a r β σ ℓ) := by
  let A : Matrix X X ℝ := Matrix.of fun x x' ↦ σ x * σ x'
  let B : Matrix X X ℝ := Matrix.of (sleNsRbfKernel d landmarks a r β 1 ℓ)
  have hσ : A.PosSemidef :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := σ) fun x x' ↦ by
      simp [A, RCLike.inner_apply, mul_comm]
  have hrbf : B.PosSemidef := posSemidef_sleNsRbfKernel d landmarks a r β 1 ℓ
  have hhad : (A ⊙ B).PosSemidef := hσ.hadamard hrbf
  have heq : A ⊙ B = sleNsVarRbfKernel d landmarks a r β σ ℓ := by
    ext x x'
    rw [Matrix.hadamard_apply]
    change (σ x * σ x') * sleNsRbfKernel d landmarks a r β 1 ℓ x x' = _
    rw [sleNsRbfKernel_def, rbfKernel_def, sleNsVarRbfKernel_def, one_pow, one_mul]
  exact heq ▸ hhad

/-- Constant parameter fields recover `sleStationaryRbfKernel` from `sleNsRbfKernel`. -/
@[simp]
theorem sleNsRbfKernel_const {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β σ ℓ : ℝ) :
    sleNsRbfKernel d landmarks (fun _ ↦ a) (fun _ ↦ r) (fun _ ↦ β) σ ℓ =
      sleStationaryRbfKernel d landmarks a r β σ ℓ := by
  ext x x'
  simp [sleNsRbfKernel_def, sleStationaryRbfKernel_def, sleNsEmbedding_def,
    sleStationaryEmbedding_def]

/-- Constant signal amplitude recovers `sleNsRbfKernel` from `sleNsVarRbfKernel`. -/
@[simp]
theorem sleNsVarRbfKernel_const {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : X → ℝ) (σ ℓ : ℝ) :
    sleNsVarRbfKernel d landmarks a r β (fun _ ↦ σ) ℓ =
      sleNsRbfKernel d landmarks a r β σ ℓ := by
  ext x x'
  simp [sleNsVarRbfKernel_def, sleNsRbfKernel_def, rbfKernel_def, sq]

end Papers.arxiv_2609_19083
