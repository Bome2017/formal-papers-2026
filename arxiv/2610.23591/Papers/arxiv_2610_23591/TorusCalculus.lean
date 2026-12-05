module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Fourier.Torus.Smooth

/-!
# Smooth Periodic Fields and Normalized Differential Calculus on the Torus

This module formalizes the spatial torus $\mathbb{T}^d$, real and complex Euclidean vector and
matrix fibers, integer frequency norm $|n|^2$, smooth periodic scalar/vector/matrix fields, and
$[0, 2\pi)^d$-normalized differential operators ($\partial_i$, $\nabla\cdot$, $\nabla$,
$(u\cdot\nabla)v$, $u \otimes v$, $\Delta$) with exact Fourier multiplier identities from
Section 1.2 of Niko Nikov and Leonardo Tolomeo, *"Gaussian measures
under the Navier-Stokes and heat flows are mutually singular"*, `arXiv:2610.23591`.

Under the coordinate rescaling $y = 2\pi z$ identifying $\mathbb{T}^d = [0, 2\pi)^d / \sim$ with
normalized Lebesgue measure $(2\pi)^{-d}\,\mathrm{d}y$ and `UnitAddTorus (Fin d)` with normalized
Haar `volume`, the Fourier basis $\mathrm{e}^{\mathrm{i} n \cdot y}$ corresponds to
`UnitAddTorus.mFourier n` and $\partial_{y_i}$ corresponds to $(2\pi)^{-1} \partial_{z_i}$.

## Main declarations

* `Torus`, `Vec`, `CVec`, `Mat`, `CMat`, `freqSq`, `cvecDot`, `freqCVec`, `cvecConj`: spatial
  torus, real/complex vector and matrix fibers, integer frequency norm $|n|^2$, and complex
  bilinear dot product.
* `IsSmoothScalar`, `IsSmoothVec`, `IsSmoothMat`, `torusPartial`, `torusDiv`, `torusGrad`,
  `torusVecGrad`, `torusMatDiv`, `torusAdvect`, `torusOuter`, `torusVecLaplacian`: $[0, 2\pi)^d$
  differential calculus on smooth periodic fields and exact Fourier multiplier identities.
* `vecFourierCoeff`, `matFourierCoeff`: vector and matrix Fourier coefficients on $\mathbb{T}^d$.

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 1.2 (`\label{subsec:notation}`, lines 242–269).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus
open scoped Real InnerProductSpace ComplexConjugate Topology ENNReal ContDiff

/-! ### 1. Spatial Torus, Fiber Spaces, and Frequency Norm -/

/-- The $d$-dimensional flat torus $\mathbb{T}^d$, canonically represented by `UnitAddTorus (Fin d)`
with normalized Haar probability measure `volume`. -/
abbrev Torus (d : ℕ) : Type := UnitAddTorus (Fin d)

/-- Real $d$-dimensional Euclidean vector fiber $\mathbb{R}^d$. -/
abbrev Vec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Complex $d$-dimensional Euclidean vector fiber $\mathbb{C}^d$. -/
abbrev CVec (d : ℕ) : Type := EuclideanSpace ℂ (Fin d)

/-- Real $d \times d$ Euclidean matrix/tensor fiber $(\mathbb{R}^d)^{\otimes 2}$. -/
abbrev Mat (d : ℕ) : Type := EuclideanSpace ℝ (Fin d × Fin d)

/-- Complex $d \times d$ Euclidean matrix/tensor fiber $(\mathbb{C}^d)^{\otimes 2}$. -/
abbrev CMat (d : ℕ) : Type := EuclideanSpace ℂ (Fin d × Fin d)

/-- Squared Euclidean norm $|n|^2 = \sum_{i=1}^d |n_i|^2$ of an integer frequency
$n \in \mathbb{Z}^d$. -/
def freqSq {d : ℕ} (n : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (n i).natAbs ^ 2

theorem freqSq_def {d : ℕ} (n : Fin d → ℤ) :
    freqSq n = ∑ i : Fin d, (n i).natAbs ^ 2 := by rfl

@[simp]
theorem freqSq_zero {d : ℕ} : freqSq (0 : Fin d → ℤ) = 0 := by
  simp [freqSq]

@[simp]
theorem freqSq_neg {d : ℕ} (n : Fin d → ℤ) : freqSq (-n) = freqSq n := by
  simp [freqSq]

@[simp]
theorem freqSq_eq_zero_iff {d : ℕ} {n : Fin d → ℤ} : freqSq n = 0 ↔ n = 0 := by
  simp [freqSq, Finset.sum_eq_zero_iff, funext_iff]

theorem freqSq_pos_iff {d : ℕ} {n : Fin d → ℤ} : 0 < freqSq n ↔ n ≠ 0 :=
  Nat.pos_iff_ne_zero.trans (not_congr freqSq_eq_zero_iff)

theorem one_le_freqSq_iff {d : ℕ} {n : Fin d → ℤ} : 1 ≤ freqSq n ↔ n ≠ 0 :=
  Nat.one_le_iff_ne_zero.trans (not_congr freqSq_eq_zero_iff)

theorem cast_freqSq_real {d : ℕ} (n : Fin d → ℤ) :
    (freqSq n : ℝ) = ∑ i : Fin d, (n i : ℝ) ^ 2 := by
  rw [freqSq, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

theorem cast_freqSq_complex {d : ℕ} (n : Fin d → ℤ) :
    (freqSq n : ℂ) = ∑ i : Fin d, (n i : ℂ) ^ 2 := by
  have h := congrArg (Complex.ofReal : ℝ → ℂ) (cast_freqSq_real n)
  simpa [Complex.ofReal_sum] using h

theorem cast_freqSq_eq_norm_sq {d : ℕ} (n : Fin d → ℤ) :
    (freqSq n : ℝ) = ‖WithLp.toLp 2 (fun i : Fin d ↦ (n i : ℝ))‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    cast_freqSq_real]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_pi_le_sqrt_freqSq {d : ℕ} (n : Fin d → ℤ) :
    ‖n‖ ≤ Real.sqrt (freqSq n : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Int.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [cast_freqSq_real]
  have hsq : ((n i : ℤ) : ℝ) ^ 2 ≤ ∑ j : Fin d, (n j : ℝ) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (n j : ℝ)) (Finset.mem_univ i)
  simpa using hsq

theorem norm_pi_sq_le_freqSq {d : ℕ} (n : Fin d → ℤ) :
    ‖n‖ ^ 2 ≤ (freqSq n : ℝ) := by
  have h := norm_pi_le_sqrt_freqSq n
  nlinarith [norm_nonneg n, Real.sqrt_nonneg (freqSq n : ℝ),
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (freqSq n))]

theorem freqSq_le_card_mul_norm_pi_sq {d : ℕ} (n : Fin d → ℤ) :
    (freqSq n : ℝ) ≤ d * ‖n‖ ^ 2 := by
  rw [cast_freqSq_real]
  calc
    ∑ i : Fin d, (n i : ℝ) ^ 2 ≤ ∑ _i : Fin d, ‖n‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : |(n i : ℝ)| ≤ ‖n‖ := by
        simpa [Int.norm_eq_abs] using norm_le_pi_norm n i
      nlinarith [abs_nonneg (n i : ℝ), sq_abs (n i : ℝ)]
    _ = d * ‖n‖ ^ 2 := by simp

/-- Complex bilinear (unconjugated) dot product $u \cdot v = \sum_{i=1}^d u_i v_i$ on
$\mathbb{C}^d$. -/
def cvecDot {d : ℕ} (u v : CVec d) : ℂ :=
  ∑ i : Fin d, u i * v i

theorem cvecDot_def {d : ℕ} (u v : CVec d) :
    cvecDot u v = ∑ i : Fin d, u i * v i := by rfl

/-- Integer frequency vector $n \in \mathbb{Z}^d$ embedded into $\mathbb{C}^d$. -/
def freqCVec {d : ℕ} (n : Fin d → ℤ) : CVec d :=
  WithLp.toLp 2 fun i ↦ (n i : ℂ)

theorem freqCVec_def {d : ℕ} (n : Fin d → ℤ) :
    freqCVec n = WithLp.toLp 2 fun i ↦ (n i : ℂ) := by rfl

/-- Coordinatewise complex conjugation $\bar{u}$ on $\mathbb{C}^d$. -/
def cvecConj {d : ℕ} (u : CVec d) : CVec d :=
  WithLp.toLp 2 fun i ↦ conj (u i)

theorem cvecConj_def {d : ℕ} (u : CVec d) :
    cvecConj u = WithLp.toLp 2 fun i ↦ conj (u i) := by rfl

@[simp]
theorem freqCVec_apply {d : ℕ} (n : Fin d → ℤ) (i : Fin d) :
    freqCVec n i = (n i : ℂ) := by rfl

@[simp]
theorem freqCVec_zero {d : ℕ} : freqCVec (0 : Fin d → ℤ) = 0 := by
  ext i; simp

@[simp]
theorem freqCVec_neg {d : ℕ} (n : Fin d → ℤ) : freqCVec (-n) = -freqCVec n := by
  ext i; simp

@[simp]
theorem freqCVec_add {d : ℕ} (m n : Fin d → ℤ) :
    freqCVec (m + n) = freqCVec m + freqCVec n := by
  ext i; simp

@[simp]
theorem freqCVec_sub {d : ℕ} (m n : Fin d → ℤ) :
    freqCVec (m - n) = freqCVec m - freqCVec n := by
  ext i; simp

@[simp]
theorem cvecConj_apply {d : ℕ} (u : CVec d) (i : Fin d) :
    cvecConj u i = conj (u i) := by rfl

@[simp]
theorem cvecConj_conj {d : ℕ} (u : CVec d) : cvecConj (cvecConj u) = u := by
  ext i; simp

@[simp]
theorem cvecConj_zero {d : ℕ} : cvecConj (0 : CVec d) = 0 := by
  ext i; simp

@[simp]
theorem cvecConj_neg {d : ℕ} (u : CVec d) : cvecConj (-u) = -cvecConj u := by
  ext i; simp

@[simp]
theorem cvecConj_add {d : ℕ} (u v : CVec d) :
    cvecConj (u + v) = cvecConj u + cvecConj v := by
  ext i; simp

@[simp]
theorem cvecConj_sub {d : ℕ} (u v : CVec d) :
    cvecConj (u - v) = cvecConj u - cvecConj v := by
  ext i; simp

@[simp]
theorem cvecConj_smul {d : ℕ} (c : ℂ) (u : CVec d) :
    cvecConj (c • u) = conj c • cvecConj u := by
  ext i; simp

@[simp]
theorem cvecConj_real_smul {d : ℕ} (r : ℝ) (u : CVec d) :
    cvecConj (r • u) = r • cvecConj u := by
  ext i; simp [Complex.real_smul]

@[simp]
theorem cvecConj_freqCVec {d : ℕ} (n : Fin d → ℤ) :
    cvecConj (freqCVec n) = freqCVec n := by
  ext i; simp

@[simp]
theorem norm_cvecConj {d : ℕ} (u : CVec d) : ‖cvecConj u‖ = ‖u‖ := by
  simp [EuclideanSpace.norm_eq]

theorem norm_freqCVec_sq {d : ℕ} (n : Fin d → ℤ) :
    ‖freqCVec n‖ ^ 2 = (freqSq n : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    cast_freqSq_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq_abs]

theorem norm_freqCVec {d : ℕ} (n : Fin d → ℤ) :
    ‖freqCVec n‖ = Real.sqrt (freqSq n : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_freqCVec_sq]

theorem cvecDot_comm {d : ℕ} (u v : CVec d) : cvecDot u v = cvecDot v u := by
  simp only [cvecDot, mul_comm]

@[simp]
theorem cvecDot_zero_left {d : ℕ} (v : CVec d) : cvecDot 0 v = 0 := by
  simp [cvecDot]

@[simp]
theorem cvecDot_zero_right {d : ℕ} (u : CVec d) : cvecDot u 0 = 0 := by
  simp [cvecDot]

@[simp]
theorem cvecDot_neg_left {d : ℕ} (u v : CVec d) : cvecDot (-u) v = -cvecDot u v := by
  simp [cvecDot, Finset.sum_neg_distrib]

@[simp]
theorem cvecDot_neg_right {d : ℕ} (u v : CVec d) : cvecDot u (-v) = -cvecDot u v := by
  simp [cvecDot, Finset.sum_neg_distrib]

theorem cvecDot_add_left {d : ℕ} (u₁ u₂ v : CVec d) :
    cvecDot (u₁ + u₂) v = cvecDot u₁ v + cvecDot u₂ v := by
  simp [cvecDot, add_mul, Finset.sum_add_distrib]

theorem cvecDot_add_right {d : ℕ} (u v₁ v₂ : CVec d) :
    cvecDot u (v₁ + v₂) = cvecDot u v₁ + cvecDot u v₂ := by
  simp [cvecDot, mul_add, Finset.sum_add_distrib]

theorem cvecDot_sub_left {d : ℕ} (u₁ u₂ v : CVec d) :
    cvecDot (u₁ - u₂) v = cvecDot u₁ v - cvecDot u₂ v := by
  simp [cvecDot, sub_mul, Finset.sum_sub_distrib]

theorem cvecDot_sub_right {d : ℕ} (u v₁ v₂ : CVec d) :
    cvecDot u (v₁ - v₂) = cvecDot u v₁ - cvecDot u v₂ := by
  simp [cvecDot, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem cvecDot_smul_left {d : ℕ} (c : ℂ) (u v : CVec d) :
    cvecDot (c • u) v = c * cvecDot u v := by
  simp [cvecDot, mul_assoc, Finset.mul_sum]

@[simp]
theorem cvecDot_smul_right {d : ℕ} (c : ℂ) (u v : CVec d) :
    cvecDot u (c • v) = c * cvecDot u v := by
  simp [cvecDot, mul_left_comm, Finset.mul_sum]

@[simp]
theorem conj_cvecDot {d : ℕ} (u v : CVec d) :
    conj (cvecDot u v) = cvecDot (cvecConj u) (cvecConj v) := by
  simp [cvecDot]

theorem inner_eq_cvecDot_conj {d : ℕ} (u v : CVec d) :
    ⟪u, v⟫_ℂ = cvecDot (cvecConj u) v := by
  simp [PiLp.inner_apply, cvecDot, mul_comm]

@[simp]
theorem cvecDot_freqCVec_self {d : ℕ} (n : Fin d → ℤ) :
    cvecDot (freqCVec n) (freqCVec n) = (freqSq n : ℂ) := by
  simp [cvecDot, ← sq, cast_freqSq_complex]

theorem norm_cvecDot_le {d : ℕ} (u v : CVec d) : ‖cvecDot u v‖ ≤ ‖u‖ * ‖v‖ := by
  have h : cvecDot u v = ⟪cvecConj u, v⟫_ℂ := by
    rw [inner_eq_cvecDot_conj, cvecConj_conj]
  rw [h, ← norm_cvecConj u]
  exact norm_inner_le_norm (cvecConj u) v

/-! ### 2. Smooth Periodic Fields and $[0, 2\pi)$-Normalized Differential Operators -/

/-- Smoothness predicate $f \in C^\infty(\mathbb{T}^d; \mathbb{R})$ for periodic scalar fields. -/
def IsSmoothScalar {d : ℕ} (f : Torus d → ℝ) : Prop :=
  (fun z ↦ (f z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d)

theorem isSmoothScalar_def {d : ℕ} (f : Torus d → ℝ) :
    IsSmoothScalar f ↔ (fun z ↦ (f z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) := by
  rfl

theorem isSmoothScalar_iff_contDiff {d : ℕ} {f : Torus d → ℝ} :
    IsSmoothScalar f ↔
      ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ f (fun i ↦ (x i : UnitAddCircle))) := by
  rw [IsSmoothScalar, TauCeti.UnitAddTorus.mem_smoothFunctions]
  constructor
  · intro hf
    exact Complex.reCLM.contDiff.comp hf
  · intro hf
    exact Complex.ofRealCLM.contDiff.comp hf

/-- Smoothness predicate $f \in C^\infty(\mathbb{T}^d; \mathbb{R}^d)$ for periodic vector fields. -/
def IsSmoothVec {d : ℕ} (f : Torus d → Vec d) : Prop :=
  ∀ i : Fin d, IsSmoothScalar (fun z ↦ f z i)

theorem isSmoothVec_def {d : ℕ} (f : Torus d → Vec d) :
    IsSmoothVec f ↔ ∀ i : Fin d, IsSmoothScalar (fun z ↦ f z i) := by rfl

theorem isSmoothVec_iff_contDiff {d : ℕ} {f : Torus d → Vec d} :
    IsSmoothVec f ↔
      ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ f (fun i ↦ (x i : UnitAddCircle))) := by
  simp only [IsSmoothVec, isSmoothScalar_iff_contDiff]
  constructor
  · intro hf
    have hpi : ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ fun i : Fin d ↦
        f (fun j ↦ (x j : UnitAddCircle)) i) := contDiff_pi.mpr hf
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp hpi
  · intro hf i
    exact ((EuclideanSpace.proj i : StrongDual ℝ (Vec d)).contDiff).comp hf

/-- Smoothness predicate $F \in C^\infty(\mathbb{T}^d; (\mathbb{R}^d)^{\otimes 2})$ for periodic
matrix/tensor fields. -/
def IsSmoothMat {d : ℕ} (F : Torus d → Mat d) : Prop :=
  ∀ p : Fin d × Fin d, IsSmoothScalar (fun z ↦ F z p)

theorem isSmoothMat_def {d : ℕ} (F : Torus d → Mat d) :
    IsSmoothMat F ↔ ∀ p : Fin d × Fin d, IsSmoothScalar (fun z ↦ F z p) := by rfl

theorem isSmoothMat_iff_contDiff {d : ℕ} {F : Torus d → Mat d} :
    IsSmoothMat F ↔
      ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ F (fun i ↦ (x i : UnitAddCircle))) := by
  simp only [IsSmoothMat, isSmoothScalar_iff_contDiff]
  constructor
  · intro hF
    have hpi : ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ fun p : Fin d × Fin d ↦
        F (fun j ↦ (x j : UnitAddCircle)) p) := contDiff_pi.mpr hF
    exact (EuclideanSpace.equiv (Fin d × Fin d) ℝ).symm.contDiff.comp hpi
  · intro hF p
    exact ((EuclideanSpace.proj p : StrongDual ℝ (Mat d)).contDiff).comp hF

theorem IsSmoothScalar.continuous {d : ℕ} {f : Torus d → ℝ} (hf : IsSmoothScalar f) :
    Continuous f :=
  Complex.continuous_re.comp (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf)

theorem IsSmoothScalar.integrable {d : ℕ} {f : Torus d → ℝ} (hf : IsSmoothScalar f) :
    Integrable f :=
  Complex.reCLM.integrable_comp (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hf)

theorem isSmoothScalar_const {d : ℕ} (c : ℝ) : IsSmoothScalar (fun _ : Torus d ↦ c) := by
  rw [isSmoothScalar_iff_contDiff]
  exact contDiff_const

@[simp]
theorem isSmoothScalar_zero {d : ℕ} : IsSmoothScalar (0 : Torus d → ℝ) :=
  isSmoothScalar_const 0

theorem IsSmoothScalar.add {d : ℕ} {f g : Torus d → ℝ}
    (hf : IsSmoothScalar f) (hg : IsSmoothScalar g) : IsSmoothScalar (f + g) := by
  rw [isSmoothScalar_iff_contDiff] at hf hg ⊢
  exact hf.add hg

theorem IsSmoothScalar.sub {d : ℕ} {f g : Torus d → ℝ}
    (hf : IsSmoothScalar f) (hg : IsSmoothScalar g) : IsSmoothScalar (f - g) := by
  rw [isSmoothScalar_iff_contDiff] at hf hg ⊢
  exact hf.sub hg

theorem IsSmoothScalar.neg {d : ℕ} {f : Torus d → ℝ} (hf : IsSmoothScalar f) :
    IsSmoothScalar (-f) := by
  rw [isSmoothScalar_iff_contDiff] at hf ⊢
  exact hf.neg

theorem IsSmoothScalar.smul {d : ℕ} (c : ℝ) {f : Torus d → ℝ} (hf : IsSmoothScalar f) :
    IsSmoothScalar (c • f) := by
  rw [isSmoothScalar_iff_contDiff] at hf ⊢
  exact contDiff_const.smul hf

theorem IsSmoothScalar.mul {d : ℕ} {f g : Torus d → ℝ}
    (hf : IsSmoothScalar f) (hg : IsSmoothScalar g) :
    IsSmoothScalar (fun z ↦ f z * g z) := by
  rw [isSmoothScalar_iff_contDiff] at hf hg ⊢
  exact hf.mul hg

theorem isSmoothScalar_sum {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Torus d → ℝ}
    (hf : ∀ i ∈ s, IsSmoothScalar (f i)) :
    IsSmoothScalar (fun z ↦ ∑ i ∈ s, f i z) := by
  rw [isSmoothScalar_iff_contDiff]
  exact ContDiff.sum fun i hi ↦ isSmoothScalar_iff_contDiff.mp (hf i hi)

theorem isSmoothScalar_mFourier_re {d : ℕ} (n : Fin d → ℤ) :
    IsSmoothScalar (fun z : Torus d ↦ (mFourier n z).re) := by
  rw [isSmoothScalar_iff_contDiff]
  exact Complex.reCLM.contDiff.comp
    (TauCeti.UnitAddTorus.mem_smoothFunctions.mp
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions n))

theorem isSmoothScalar_mFourier_im {d : ℕ} (n : Fin d → ℤ) :
    IsSmoothScalar (fun z : Torus d ↦ (mFourier n z).im) := by
  rw [isSmoothScalar_iff_contDiff]
  exact Complex.imCLM.contDiff.comp
    (TauCeti.UnitAddTorus.mem_smoothFunctions.mp
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions n))

theorem IsSmoothVec.continuous {d : ℕ} {f : Torus d → Vec d} (hf : IsSmoothVec f) :
    Continuous f := by
  have hpi : Continuous (fun z : Torus d ↦ fun i : Fin d ↦ f z i) :=
    continuous_pi fun i ↦ (hf i).continuous
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hpi

theorem IsSmoothVec.integrable {d : ℕ} {f : Torus d → Vec d} (hf : IsSmoothVec f) :
    Integrable f :=
  hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem isSmoothVec_const {d : ℕ} (v : Vec d) : IsSmoothVec (fun _ : Torus d ↦ v) :=
  fun i ↦ isSmoothScalar_const (v i)

@[simp]
theorem isSmoothVec_zero {d : ℕ} : IsSmoothVec (0 : Torus d → Vec d) :=
  fun _ ↦ isSmoothScalar_zero

theorem IsSmoothVec.add {d : ℕ} {f g : Torus d → Vec d}
    (hf : IsSmoothVec f) (hg : IsSmoothVec g) : IsSmoothVec (f + g) :=
  fun i ↦ (hf i).add (hg i)

theorem IsSmoothVec.sub {d : ℕ} {f g : Torus d → Vec d}
    (hf : IsSmoothVec f) (hg : IsSmoothVec g) : IsSmoothVec (f - g) :=
  fun i ↦ (hf i).sub (hg i)

theorem IsSmoothVec.neg {d : ℕ} {f : Torus d → Vec d} (hf : IsSmoothVec f) :
    IsSmoothVec (-f) :=
  fun i ↦ (hf i).neg

theorem IsSmoothVec.smul {d : ℕ} (c : ℝ) {f : Torus d → Vec d} (hf : IsSmoothVec f) :
    IsSmoothVec (c • f) :=
  fun i ↦ (hf i).smul c

theorem IsSmoothMat.continuous {d : ℕ} {F : Torus d → Mat d} (hF : IsSmoothMat F) :
    Continuous F := by
  have hpi : Continuous (fun z : Torus d ↦ fun p : Fin d × Fin d ↦ F z p) :=
    continuous_pi fun p ↦ (hF p).continuous
  exact (EuclideanSpace.equiv (Fin d × Fin d) ℝ).symm.continuous.comp hpi

theorem IsSmoothMat.integrable {d : ℕ} {F : Torus d → Mat d} (hF : IsSmoothMat F) :
    Integrable F :=
  hF.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

@[simp]
theorem isSmoothMat_zero {d : ℕ} : IsSmoothMat (0 : Torus d → Mat d) :=
  fun _ ↦ isSmoothScalar_zero

theorem IsSmoothMat.add {d : ℕ} {F G : Torus d → Mat d}
    (hF : IsSmoothMat F) (hG : IsSmoothMat G) : IsSmoothMat (F + G) :=
  fun p ↦ (hF p).add (hG p)

theorem IsSmoothMat.sub {d : ℕ} {F G : Torus d → Mat d}
    (hF : IsSmoothMat F) (hG : IsSmoothMat G) : IsSmoothMat (F - G) :=
  fun p ↦ (hF p).sub (hG p)

theorem IsSmoothMat.neg {d : ℕ} {F : Torus d → Mat d} (hF : IsSmoothMat F) :
    IsSmoothMat (-F) :=
  fun p ↦ (hF p).neg

theorem IsSmoothMat.smul {d : ℕ} (c : ℝ) {F : Torus d → Mat d} (hF : IsSmoothMat F) :
    IsSmoothMat (c • F) :=
  fun p ↦ (hF p).smul c

/-- Coordinate partial derivative $\partial_{y_i} = (2\pi)^{-1} \partial_{z_i}$ on
$\mathbb{T}^d = [0, 2\pi)^d / \sim$. -/
def torusPartial {d : ℕ} (i : Fin d) (f : Torus d → ℝ) : Torus d → ℝ :=
  fun z ↦ (UnitAddTorus.lineDeriv (fun w ↦ (f w : ℂ)) ((2 * Real.pi)⁻¹ • Pi.single i 1) z).re

theorem torusPartial_def {d : ℕ} (i : Fin d) (f : Torus d → ℝ) :
    torusPartial i f =
      fun z ↦
        (UnitAddTorus.lineDeriv (fun w ↦ (f w : ℂ)) ((2 * Real.pi)⁻¹ • Pi.single i 1) z).re := by
  rfl

private theorem hasDerivAt_torusPartial_aux {d : ℕ} {f : Torus d → ℝ} (hf : IsSmoothScalar f)
    (i : Fin d) (z : Torus d) :
    HasDerivAt
      (fun t : ℝ ↦ f (z + fun j ↦ ((t * (((2 * Real.pi)⁻¹ • Pi.single i (1 : ℝ)) j) : ℝ) :
        UnitAddCircle)))
      (torusPartial i f z) 0 ∧
    (torusPartial i f z : ℂ) =
      UnitAddTorus.lineDeriv (fun w ↦ (f w : ℂ)) ((2 * Real.pi)⁻¹ • Pi.single i 1) z := by
  choose x hx using fun j : Fin d ↦ QuotientAddGroup.mk_surjective (z j)
  obtain rfl : z = fun j ↦ (x j : UnitAddCircle) := funext fun j ↦ (hx j).symm
  set w : Fin d → ℝ := (2 * Real.pi)⁻¹ • Pi.single i 1
  have hcomp :
      (fun t : ℝ ↦ f ((fun j ↦ (x j : UnitAddCircle)) +
        fun j ↦ ((t * w j : ℝ) : UnitAddCircle))) =
      (fun y : Fin d → ℝ ↦ f fun j ↦ (y j : UnitAddCircle)) ∘ (fun t : ℝ ↦ x + t • w) := by
    funext t; simp; rfl
  have hdiff : DifferentiableAt ℝ
      (fun t : ℝ ↦ f ((fun j ↦ (x j : UnitAddCircle)) +
        fun j ↦ ((t * w j : ℝ) : UnitAddCircle))) 0 := by
    rw [hcomp]
    exact DifferentiableAt.comp 0
      ((isSmoothScalar_iff_contDiff.mp hf).differentiable (by simp) _) (by fun_prop)
  have hd := hdiff.hasDerivAt
  have hdc := hd.ofReal_comp
  have hld := UnitAddTorus.hasDerivAt_lineDeriv hf w (z := fun j ↦ (x j : UnitAddCircle))
  have heq := hdc.unique hld
  have hre : deriv (fun t : ℝ ↦ f ((fun j ↦ (x j : UnitAddCircle)) +
      fun j ↦ ((t * w j : ℝ) : UnitAddCircle))) 0 =
      torusPartial i f (fun j ↦ (x j : UnitAddCircle)) := by
    have := congrArg Complex.re heq
    simpa [torusPartial, w] using this
  exact ⟨hre ▸ hd, hre ▸ heq⟩

private theorem hasDerivAt_torusPartial {d : ℕ} {f : Torus d → ℝ} (hf : IsSmoothScalar f)
    (i : Fin d) (z : Torus d) :
    HasDerivAt
      (fun t : ℝ ↦ f (z + fun j ↦ ((t * (((2 * Real.pi)⁻¹ • Pi.single i (1 : ℝ)) j) : ℝ) :
        UnitAddCircle)))
      (torusPartial i f z) 0 :=
  (hasDerivAt_torusPartial_aux hf i z).1

private theorem ofReal_torusPartial_eq_lineDeriv {d : ℕ} {f : Torus d → ℝ}
    (hf : IsSmoothScalar f) (i : Fin d) :
    (fun z ↦ (torusPartial i f z : ℂ)) =
      UnitAddTorus.lineDeriv (fun w ↦ (f w : ℂ)) ((2 * Real.pi)⁻¹ • Pi.single i 1) :=
  funext fun z ↦ (hasDerivAt_torusPartial_aux hf i z).2

theorem IsSmoothScalar.torusPartial {d : ℕ} {f : Torus d → ℝ} (hf : IsSmoothScalar f)
    (i : Fin d) : IsSmoothScalar (torusPartial i f) := by
  rw [IsSmoothScalar, ofReal_torusPartial_eq_lineDeriv hf i]
  exact UnitAddTorus.lineDeriv_mem_smoothFunctions hf _

theorem mFourierCoeff_torusPartial {d : ℕ} {f : Torus d → ℝ} (hf : IsSmoothScalar f)
    (i : Fin d) (n : Fin d → ℤ) :
    mFourierCoeff (fun z ↦ (torusPartial i f z : ℂ)) n =
      I * (n i : ℂ) * mFourierCoeff (fun z ↦ (f z : ℂ)) n := by
  rw [ofReal_torusPartial_eq_lineDeriv hf i, UnitAddTorus.mFourierCoeff_lineDeriv hf]
  congr 1
  have hsum : (∑ j : Fin d, (n j : ℂ) * (((2 * Real.pi)⁻¹ • Pi.single i (1 : ℝ)) j : ℂ)) =
      (n i : ℂ) * ((2 * Real.pi : ℂ)⁻¹) := by
    rw [Fintype.sum_eq_single i]
    · simp [Pi.single_eq_same]
    · intro j hj
      simp [Pi.single_eq_of_ne hj]
  rw [hsum]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [hpi]

@[simp]
theorem torusPartial_const {d : ℕ} (i : Fin d) (c : ℝ) :
    torusPartial i (fun _ : Torus d ↦ c) = 0 := by
  funext z
  simp [torusPartial]

theorem torusPartial_add {d : ℕ} (i : Fin d) {f g : Torus d → ℝ}
    (hf : IsSmoothScalar f) (hg : IsSmoothScalar g) :
    torusPartial i (f + g) = torusPartial i f + torusPartial i g := by
  funext z
  exact (hasDerivAt_torusPartial (hf.add hg) i z).unique
    ((hasDerivAt_torusPartial hf i z).add (hasDerivAt_torusPartial hg i z))

theorem torusPartial_sub {d : ℕ} (i : Fin d) {f g : Torus d → ℝ}
    (hf : IsSmoothScalar f) (hg : IsSmoothScalar g) :
    torusPartial i (f - g) = torusPartial i f - torusPartial i g := by
  funext z
  exact (hasDerivAt_torusPartial (hf.sub hg) i z).unique
    ((hasDerivAt_torusPartial hf i z).sub (hasDerivAt_torusPartial hg i z))

theorem torusPartial_neg {d : ℕ} (i : Fin d) {f : Torus d → ℝ} (hf : IsSmoothScalar f) :
    torusPartial i (-f) = -torusPartial i f := by
  funext z
  exact (hasDerivAt_torusPartial hf.neg i z).unique (hasDerivAt_torusPartial hf i z).neg

theorem torusPartial_smul {d : ℕ} (i : Fin d) (c : ℝ) {f : Torus d → ℝ}
    (hf : IsSmoothScalar f) :
    torusPartial i (c • f) = c • torusPartial i f := by
  funext z
  exact (hasDerivAt_torusPartial (hf.smul c) i z).unique
    ((hasDerivAt_torusPartial hf i z).const_mul c)

theorem torusPartial_mul {d : ℕ} (i : Fin d) {f g : Torus d → ℝ}
    (hf : IsSmoothScalar f) (hg : IsSmoothScalar g) (z : Torus d) :
    torusPartial i (fun w ↦ f w * g w) z =
      torusPartial i f z * g z + f z * torusPartial i g z := by
  have hprod := (hasDerivAt_torusPartial hf i z).mul (hasDerivAt_torusPartial hg i z)
  have hfg := hasDerivAt_torusPartial (hf.mul hg) i z
  have hz0 : (z + fun j : Fin d ↦
      ((0 * (((2 * Real.pi)⁻¹ • Pi.single i (1 : ℝ)) j) : ℝ) : UnitAddCircle)) = z := by
    ext j; simp
  have hu := hfg.unique hprod
  rwa [hz0] at hu

/-- Spatial divergence $\nabla \cdot f = \sum_{i=1}^d \partial_{y_i} f_i$. -/
def torusDiv {d : ℕ} (f : Torus d → Vec d) : Torus d → ℝ :=
  fun z ↦ ∑ i : Fin d, torusPartial i (fun w ↦ f w i) z

theorem torusDiv_def {d : ℕ} (f : Torus d → Vec d) :
    torusDiv f = fun z ↦ ∑ i : Fin d, torusPartial i (fun w ↦ f w i) z := by rfl

@[simp]
theorem torusDiv_apply {d : ℕ} (f : Torus d → Vec d) (z : Torus d) :
    torusDiv f z = ∑ i : Fin d, torusPartial i (fun w ↦ f w i) z := by rfl

/-- Spatial scalar gradient $\nabla \psi = (\partial_{y_1} \psi, \dots, \partial_{y_d} \psi)$. -/
def torusGrad {d : ℕ} (ψ : Torus d → ℝ) : Torus d → Vec d :=
  fun z ↦ WithLp.toLp 2 fun i ↦ torusPartial i ψ z

theorem torusGrad_def {d : ℕ} (ψ : Torus d → ℝ) :
    torusGrad ψ = fun z ↦ WithLp.toLp 2 fun i ↦ torusPartial i ψ z := by rfl

@[simp]
theorem torusGrad_apply {d : ℕ} (ψ : Torus d → ℝ) (z : Torus d) (i : Fin d) :
    torusGrad ψ z i = torusPartial i ψ z := by rfl

/-- Spatial vector gradient $(\nabla u)_{(j, i)} = \partial_{y_j} u_i$. -/
def torusVecGrad {d : ℕ} (u : Torus d → Vec d) : Torus d → Mat d :=
  fun z ↦ WithLp.toLp 2 fun p : Fin d × Fin d ↦ torusPartial p.1 (fun w ↦ u w p.2) z

theorem torusVecGrad_def {d : ℕ} (u : Torus d → Vec d) :
    torusVecGrad u =
      fun z ↦ WithLp.toLp 2 fun p : Fin d × Fin d ↦ torusPartial p.1 (fun w ↦ u w p.2) z := by
  rfl

@[simp]
theorem torusVecGrad_apply {d : ℕ} (u : Torus d → Vec d) (z : Torus d) (p : Fin d × Fin d) :
    torusVecGrad u z p = torusPartial p.1 (fun w ↦ u w p.2) z := by rfl

/-- Matrix divergence $(\nabla \cdot F)_i = \sum_{j=1}^d \partial_{y_j} F_{(j, i)}$. -/
def torusMatDiv {d : ℕ} (F : Torus d → Mat d) : Torus d → Vec d :=
  fun z ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin d, torusPartial j (fun w ↦ F w (j, i)) z

theorem torusMatDiv_def {d : ℕ} (F : Torus d → Mat d) :
    torusMatDiv F =
      fun z ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin d, torusPartial j (fun w ↦ F w (j, i)) z := by
  rfl

@[simp]
theorem torusMatDiv_apply {d : ℕ} (F : Torus d → Mat d) (z : Torus d) (i : Fin d) :
    torusMatDiv F z i = ∑ j : Fin d, torusPartial j (fun w ↦ F w (j, i)) z := by rfl

/-- Advection $((u \cdot \nabla) v)_i = \sum_{j=1}^d u_j \partial_{y_j} v_i$. -/
def torusAdvect {d : ℕ} (u v : Torus d → Vec d) : Torus d → Vec d :=
  fun z ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin d, u z j * torusPartial j (fun w ↦ v w i) z

theorem torusAdvect_def {d : ℕ} (u v : Torus d → Vec d) :
    torusAdvect u v =
      fun z ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin d, u z j * torusPartial j (fun w ↦ v w i) z := by
  rfl

@[simp]
theorem torusAdvect_apply {d : ℕ} (u v : Torus d → Vec d) (z : Torus d) (i : Fin d) :
    torusAdvect u v z i = ∑ j : Fin d, u z j * torusPartial j (fun w ↦ v w i) z := by rfl

/-- Tensor outer product $(u \otimes v)_{(j, i)} = u_j v_i$. -/
def torusOuter {d : ℕ} (u v : Torus d → Vec d) : Torus d → Mat d :=
  fun z ↦ WithLp.toLp 2 fun p : Fin d × Fin d ↦ u z p.1 * v z p.2

theorem torusOuter_def {d : ℕ} (u v : Torus d → Vec d) :
    torusOuter u v = fun z ↦ WithLp.toLp 2 fun p : Fin d × Fin d ↦ u z p.1 * v z p.2 := by
  rfl

@[simp]
theorem torusOuter_apply {d : ℕ} (u v : Torus d → Vec d) (z : Torus d) (p : Fin d × Fin d) :
    torusOuter u v z p = u z p.1 * v z p.2 := by rfl

/-- Vector Laplacian $(\Delta u)_i = \sum_{j=1}^d \partial_{y_j}^2 u_i$. -/
def torusVecLaplacian {d : ℕ} (u : Torus d → Vec d) : Torus d → Vec d :=
  fun z ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin d, torusPartial j (torusPartial j (fun w ↦ u w i)) z

theorem torusVecLaplacian_def {d : ℕ} (u : Torus d → Vec d) :
    torusVecLaplacian u =
      fun z ↦
        WithLp.toLp 2 fun i ↦ ∑ j : Fin d, torusPartial j (torusPartial j (fun w ↦ u w i)) z := by
  rfl

@[simp]
theorem torusVecLaplacian_apply {d : ℕ} (u : Torus d → Vec d) (z : Torus d) (i : Fin d) :
    torusVecLaplacian u z i =
      ∑ j : Fin d, torusPartial j (torusPartial j (fun w ↦ u w i)) z := by rfl

theorem IsSmoothVec.torusDiv {d : ℕ} {f : Torus d → Vec d} (hf : IsSmoothVec f) :
    IsSmoothScalar (torusDiv f) :=
  isSmoothScalar_sum Finset.univ fun i _ ↦ (hf i).torusPartial i

theorem IsSmoothScalar.torusGrad {d : ℕ} {ψ : Torus d → ℝ} (hψ : IsSmoothScalar ψ) :
    IsSmoothVec (torusGrad ψ) :=
  fun i ↦ hψ.torusPartial i

theorem IsSmoothVec.torusVecGrad {d : ℕ} {u : Torus d → Vec d} (hu : IsSmoothVec u) :
    IsSmoothMat (torusVecGrad u) :=
  fun p ↦ (hu p.2).torusPartial p.1

theorem IsSmoothMat.torusMatDiv {d : ℕ} {F : Torus d → Mat d} (hF : IsSmoothMat F) :
    IsSmoothVec (torusMatDiv F) :=
  fun i ↦ isSmoothScalar_sum Finset.univ fun j _ ↦ (hF (j, i)).torusPartial j

theorem IsSmoothVec.torusAdvect {d : ℕ} {u v : Torus d → Vec d}
    (hu : IsSmoothVec u) (hv : IsSmoothVec v) :
    IsSmoothVec (torusAdvect u v) :=
  fun i ↦ isSmoothScalar_sum Finset.univ fun j _ ↦ (hu j).mul ((hv i).torusPartial j)

theorem IsSmoothVec.torusOuter {d : ℕ} {u v : Torus d → Vec d}
    (hu : IsSmoothVec u) (hv : IsSmoothVec v) :
    IsSmoothMat (torusOuter u v) :=
  fun p ↦ (hu p.1).mul (hv p.2)

theorem IsSmoothVec.torusVecLaplacian {d : ℕ} {u : Torus d → Vec d} (hu : IsSmoothVec u) :
    IsSmoothVec (torusVecLaplacian u) :=
  fun i ↦ isSmoothScalar_sum Finset.univ fun j _ ↦ ((hu i).torusPartial j).torusPartial j

/-- Fourier coefficient vector $\hat{f}(n) \in \mathbb{C}^d$ of a periodic vector field
$f : \mathbb{T}^d \to \mathbb{R}^d$. -/
def vecFourierCoeff {d : ℕ} (f : Torus d → Vec d) (n : Fin d → ℤ) : CVec d :=
  WithLp.toLp 2 fun i ↦ mFourierCoeff (fun z ↦ (f z i : ℂ)) n

theorem vecFourierCoeff_def {d : ℕ} (f : Torus d → Vec d) (n : Fin d → ℤ) :
    vecFourierCoeff f n = WithLp.toLp 2 fun i ↦ mFourierCoeff (fun z ↦ (f z i : ℂ)) n := by
  rfl

@[simp]
theorem vecFourierCoeff_apply {d : ℕ} (f : Torus d → Vec d) (n : Fin d → ℤ) (i : Fin d) :
    vecFourierCoeff f n i = mFourierCoeff (fun z ↦ (f z i : ℂ)) n := by rfl

/-- Fourier coefficient matrix $\hat{F}(n) \in (\mathbb{C}^d)^{\otimes 2}$ of a periodic matrix
field $F : \mathbb{T}^d \to (\mathbb{R}^d)^{\otimes 2}$. -/
def matFourierCoeff {d : ℕ} (F : Torus d → Mat d) (n : Fin d → ℤ) : CMat d :=
  WithLp.toLp 2 fun p ↦ mFourierCoeff (fun z ↦ (F z p : ℂ)) n

theorem matFourierCoeff_def {d : ℕ} (F : Torus d → Mat d) (n : Fin d → ℤ) :
    matFourierCoeff F n = WithLp.toLp 2 fun p ↦ mFourierCoeff (fun z ↦ (F z p : ℂ)) n := by
  rfl

@[simp]
theorem matFourierCoeff_apply {d : ℕ} (F : Torus d → Mat d) (n : Fin d → ℤ) (p : Fin d × Fin d) :
    matFourierCoeff F n p = mFourierCoeff (fun z ↦ (F z p : ℂ)) n := by rfl

private theorem mFourierCoeff_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Torus d → ℝ) (hg : ∀ j ∈ s, IsSmoothScalar (g j)) (n : Fin d → ℤ) :
    mFourierCoeff (fun z : Torus d ↦ ((∑ j ∈ s, g j z : ℝ) : ℂ)) n =
      ∑ j ∈ s, mFourierCoeff (fun z : Torus d ↦ (g j z : ℂ)) n := by
  induction s using Finset.cons_induction with
  | empty => simp [mFourierCoeff]
  | cons a s ha ih =>
    have ha_int : Integrable (fun z : Torus d ↦ (g a z : ℂ)) :=
      TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions (hg a (Finset.mem_cons_self a s))
    have hs_smooth : IsSmoothScalar (fun z : Torus d ↦ ∑ j ∈ s, g j z) :=
      isSmoothScalar_sum s fun j hj ↦ hg j (Finset.mem_cons_of_mem hj)
    have hs_int : Integrable (fun z : Torus d ↦ ((∑ j ∈ s, g j z : ℝ) : ℂ)) :=
      TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hs_smooth
    have hfun : (fun z : Torus d ↦ ((∑ j ∈ Finset.cons a s ha, g j z : ℝ) : ℂ)) =
        (fun z ↦ (g a z : ℂ)) + (fun z ↦ ((∑ j ∈ s, g j z : ℝ) : ℂ)) := by
      funext z; simp [Finset.sum_cons]
    rw [hfun, UnitAddTorus.mFourierCoeff_add ha_int hs_int n, Finset.sum_cons,
      ih (fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))]

@[simp]
theorem vecFourierCoeff_zero_fun {d : ℕ} (n : Fin d → ℤ) :
    vecFourierCoeff (0 : Torus d → Vec d) n = 0 := by
  ext i; simp [mFourierCoeff]

theorem vecFourierCoeff_add {d : ℕ} {f g : Torus d → Vec d}
    (hf : Integrable f) (hg : Integrable g) (n : Fin d → ℤ) :
    vecFourierCoeff (f + g) n = vecFourierCoeff f n + vecFourierCoeff g n := by
  ext i
  have hfi : Integrable (fun z ↦ (f z i : ℂ)) :=
    Complex.ofRealCLM.integrable_comp
      (((EuclideanSpace.proj i : StrongDual ℝ (Vec d)).integrable_comp hf))
  have hgi : Integrable (fun z ↦ (g z i : ℂ)) :=
    Complex.ofRealCLM.integrable_comp
      (((EuclideanSpace.proj i : StrongDual ℝ (Vec d)).integrable_comp hg))
  have hfg : (fun z : Torus d ↦ (((f + g) z i : ℝ) : ℂ)) =
      (fun z ↦ (f z i : ℂ)) + (fun z ↦ (g z i : ℂ)) := by
    funext z; simp
  simp only [vecFourierCoeff_apply, PiLp.add_apply, hfg]
  exact UnitAddTorus.mFourierCoeff_add hfi hgi n

theorem vecFourierCoeff_smul {d : ℕ} (c : ℝ) (f : Torus d → Vec d) (n : Fin d → ℤ) :
    vecFourierCoeff (c • f) n = c • vecFourierCoeff f n := by
  ext i
  have hcf : (fun z : Torus d ↦ (((c • f) z i : ℝ) : ℂ)) =
      (c : ℂ) • (fun z ↦ (f z i : ℂ)) := by
    funext z; simp
  simp only [vecFourierCoeff_apply, PiLp.smul_apply, hcf,
    UnitAddTorus.mFourierCoeff_smul, Complex.real_smul, smul_eq_mul]

theorem cvecConj_vecFourierCoeff {d : ℕ} (f : Torus d → Vec d) (n : Fin d → ℤ) :
    cvecConj (vecFourierCoeff f n) = vecFourierCoeff f (-n) := by
  ext i
  simp only [cvecConj_apply, vecFourierCoeff_apply, mFourierCoeff, smul_eq_mul]
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [UnitAddTorus.mFourier_neg]

theorem mFourierCoeff_torusDiv {d : ℕ} {f : Torus d → Vec d} (hf : IsSmoothVec f)
    (n : Fin d → ℤ) :
    mFourierCoeff (fun z ↦ (torusDiv f z : ℂ)) n =
      I * cvecDot (vecFourierCoeff f n) (freqCVec n) := by
  simp only [torusDiv_apply]
  rw [mFourierCoeff_finset_sum Finset.univ
    (fun i z ↦ torusPartial i (fun w ↦ f w i) z) (fun i _ ↦ (hf i).torusPartial i) n]
  simp only [mFourierCoeff_torusPartial (hf _), cvecDot, vecFourierCoeff_apply, freqCVec_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem vecFourierCoeff_torusGrad {d : ℕ} {ψ : Torus d → ℝ} (hψ : IsSmoothScalar ψ)
    (n : Fin d → ℤ) :
    vecFourierCoeff (torusGrad ψ) n =
      (I * mFourierCoeff (fun z ↦ (ψ z : ℂ)) n) • freqCVec n := by
  ext i
  simp only [vecFourierCoeff_apply, torusGrad_apply, mFourierCoeff_torusPartial hψ,
    PiLp.smul_apply, freqCVec_apply, smul_eq_mul]
  ring

theorem matFourierCoeff_torusVecGrad {d : ℕ} {u : Torus d → Vec d} (hu : IsSmoothVec u)
    (n : Fin d → ℤ) (p : Fin d × Fin d) :
    matFourierCoeff (torusVecGrad u) n p = I * (n p.1 : ℂ) * vecFourierCoeff u n p.2 := by
  simp [mFourierCoeff_torusPartial (hu p.2)]

theorem norm_matFourierCoeff_torusVecGrad_sq {d : ℕ} {u : Torus d → Vec d} (hu : IsSmoothVec u)
    (n : Fin d → ℤ) :
    ‖matFourierCoeff (torusVecGrad u) n‖ ^ 2 = (freqSq n : ℝ) * ‖vecFourierCoeff u n‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fintype.sum_prod_type, cast_freqSq_real, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matFourierCoeff_torusVecGrad hu n (j, i), norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_intCast, mul_pow, sq_abs]

theorem vecFourierCoeff_torusMatDiv {d : ℕ} {F : Torus d → Mat d} (hF : IsSmoothMat F)
    (n : Fin d → ℤ) (i : Fin d) :
    vecFourierCoeff (torusMatDiv F) n i =
      ∑ j : Fin d, I * (n j : ℂ) * matFourierCoeff F n (j, i) := by
  simp only [vecFourierCoeff_apply, torusMatDiv_apply]
  rw [mFourierCoeff_finset_sum Finset.univ
    (fun j z ↦ torusPartial j (fun w ↦ F w (j, i)) z) (fun j _ ↦ (hF (j, i)).torusPartial j) n]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mFourierCoeff_torusPartial (hF (j, i))]

theorem vecFourierCoeff_torusVecLaplacian {d : ℕ} {u : Torus d → Vec d} (hu : IsSmoothVec u)
    (n : Fin d → ℤ) :
    vecFourierCoeff (torusVecLaplacian u) n = -(freqSq n : ℂ) • vecFourierCoeff u n := by
  ext i
  simp only [vecFourierCoeff_apply, torusVecLaplacian_apply, PiLp.smul_apply, smul_eq_mul]
  rw [mFourierCoeff_finset_sum Finset.univ
    (fun j z ↦ torusPartial j (torusPartial j (fun w ↦ u w i)) z)
    (fun j _ ↦ ((hu i).torusPartial j).torusPartial j) n]
  have hterms : ∀ j : Fin d,
      mFourierCoeff (fun z ↦ (torusPartial j (torusPartial j (fun w ↦ u w i)) z : ℂ)) n =
        -((n j : ℂ) ^ 2) * mFourierCoeff (fun z ↦ (u z i : ℂ)) n := by
    intro j
    rw [mFourierCoeff_torusPartial ((hu i).torusPartial j), mFourierCoeff_torusPartial (hu i)]
    ring_nf
    simp
  simp only [hterms, ← Finset.sum_mul, Finset.sum_neg_distrib, ← cast_freqSq_complex, neg_mul]

theorem torusMatDiv_torusOuter_eq_add {d : ℕ} {u v : Torus d → Vec d}
    (hu : IsSmoothVec u) (hv : IsSmoothVec v) (z : Torus d) :
    torusMatDiv (torusOuter u v) z = torusDiv u z • v z + torusAdvect u v z := by
  ext i
  simp only [torusMatDiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusDiv_apply,
    torusAdvect_apply, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact torusPartial_mul j (hu j) (hv i) z

theorem torusMatDiv_torusOuter_of_divFree {d : ℕ} {u v : Torus d → Vec d}
    (hu : IsSmoothVec u) (hv : IsSmoothVec v) (hdiv : torusDiv u = 0) :
    torusMatDiv (torusOuter u v) = torusAdvect u v := by
  funext z
  have hz : torusDiv u z = 0 := congrFun hdiv z
  rw [torusMatDiv_torusOuter_eq_add hu hv z, hz, zero_smul, zero_add]

end Papers.arxiv_2610_23591
