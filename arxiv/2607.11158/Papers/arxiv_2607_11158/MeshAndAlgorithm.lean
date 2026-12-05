module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrice Koehl, Stephan Tillmann, "An
   Edge-Based Formulation for the Exact Computation of High-Order Zernike Moments of 2D Shapes
   and Images", arXiv:2607.11158, https://arxiv.org/abs/2607.11158. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11158.EdgeIntegrand
public import PaperLib.Analysis.OrthogonalPolynomials.Zernike.DiskBasis
public import PaperLib.NumericalAnalysis.Quadrature.ClenshawCurtis.BanachQuadrature
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# 2D Mesh Cancellation, Raster Images, Algorithm 1 Exactness, and Zernike Invariants

This module formalizes the complex Zernike basis recalls, finite-order reconstruction, $L^2$
completeness, normalized mean-square error $\epsilon^2$, contour Hausdorff distance $d_H$,
Zernike invariants $I_n^m$ and their Euclidean classification metric, ghost-pixel antipodal
even/odd parity balance, pixel grid geometry, internal edge cancellation ($\Delta I_e$), and
Algorithm 1 Clenshaw–Curtis exactness on raster images from `arXiv:2607.11158v1`.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_11158.zernikeRadialCoeff`,
  `Papers.arxiv_2607_11158.zernikeRadialPoly`, `Papers.arxiv_2607_11158.zernikeBasis`,
  `Papers.arxiv_2607_11158.zernikeMoment`, `Papers.arxiv_2607_11158.zernikeBasis_orthonormal`,
  `Papers.arxiv_2607_11158.zernikeMoment_rot_invariance`,
  `Papers.arxiv_2607_11158.zernikeBasis_antipodal_parity`: 1:1 recalls of §§1–2.1.
* `Papers.arxiv_2607_11158.complexZernikeRecon`,
  `Papers.arxiv_2607_11158.complexZernikeRecon_moment_eq`,
  `Papers.arxiv_2607_11158.complexZernikeRecon_hasSum_L2`,
  `Papers.arxiv_2607_11158.complexNormalizedMSE`,
  `Papers.arxiv_2607_11158.contourHausdorffDist`: complex reconstruction (`eq:reconC`),
  $L^2$ completeness, normalized MSE (`eq:epsilon`), and Hausdorff distance.
* `Papers.arxiv_2607_11158.zernikeInvariant`,
  `Papers.arxiv_2607_11158.zernikeInvariantDist`,
  `Papers.arxiv_2607_11158.complexZernikeReconEven`,
  `Papers.arxiv_2607_11158.complexZernikeReconOdd`,
  `Papers.arxiv_2607_11158.antipodal_ghost_balance_iff`: rotation/conjugation invariants and
  antipodal ghost-pixel balance.
* `Papers.arxiv_2607_11158.pixelCenter`, `Papers.arxiv_2607_11158.pixelRect`,
  `Papers.arxiv_2607_11158.pixelDiscreteMoment`,
  `Papers.arxiv_2607_11158.pixelDiscreteMomentNormalized`,
  `Papers.arxiv_2607_11158.pixelDiscreteMoment_eq_polar`,
  `Papers.arxiv_2607_11158.rectEdgeContributionSum`,
  `Papers.arxiv_2607_11158.rasterField`,
  `Papers.arxiv_2607_11158.internal_edge_cancellation`,
  `Papers.arxiv_2607_11158.algo1_raster_exactness`: pixel geometry, rectangle Green identity,
  internal edge cancellation, and Algorithm 1 Clenshaw–Curtis exactness.
-/

public section

namespace Papers.arxiv_2607_11158

open Finset Polynomial MeasureTheory Set TauCeti TauCeti.Green

/-! ### Section 1: 1:1 Recalls of Zernike Basis, Moments, Orthonormality, and Symmetries -/

/-- Recall of the Zernike radial polynomial coefficient `Zernike.radialCoeff`. -/
abbrev zernikeRadialCoeff : ℕ → ℕ → ℕ → ℕ := Zernike.radialCoeff

/-- Recall of the Zernike radial polynomial `Zernike.radialPoly`. -/
noncomputable abbrev zernikeRadialPoly (K : Type*) [CommRing K] : ℕ → ℤ → K[X] :=
  Zernike.radialPoly K

/-- Recall of the $L^2$-normalized complex Zernike disk basis `Zernike.basis`. -/
noncomputable abbrev zernikeBasis : ℕ → ℤ → ℂ → ℂ := Zernike.basis

/-- Recall of the continuous Zernike moment `Zernike.moment` on the closed unit disk. -/
noncomputable abbrev zernikeMoment : ℕ → ℤ → (ℂ → ℂ) → ℂ := Zernike.moment

/-- Unit-disk $L^2$ orthonormality of the Zernike basis functions (§2.1). -/
theorem zernikeBasis_orthonormal {n p : ℕ} {m q : ℤ}
    (hn : Zernike.Admissible n m) (hp : Zernike.Admissible p q) :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
        starRingEnd ℂ (Zernike.basis n m z) * Zernike.basis p q z) =
      if n = p ∧ m = q then 1 else 0 :=
  Zernike.integral_conj_basis_mul_basis hn hp

/-- Phase-shift equivariance $Z_n^m(f \circ R_{-\alpha}) = e^{-im\alpha} Z_n^m(f)$ of complex
Zernike moments under planar rotation $z \mapsto e^{-i\alpha} z$ (`Zernike2D.tex:292`). -/
theorem zernikeMoment_rot (n : ℕ) (m : ℤ) (α : ℝ) (f : ℂ → ℂ) :
    Zernike.moment n m (fun z ↦ f (Complex.exp (-Complex.I * α) * z)) =
      Complex.exp (-Complex.I * m * α) * Zernike.moment n m f :=
  Zernike.moment_rot n m α f

/-- Rotational invariance of Zernike moment magnitudes under planar rotation
$z \mapsto e^{-i\alpha} z$ (`Zernike2D.tex:292`). -/
theorem zernikeMoment_rot_invariance (n : ℕ) (m : ℤ) (α : ℝ) (f : ℂ → ℂ) :
    ‖Zernike.moment n m (fun z ↦ f (Complex.exp (-Complex.I * α) * z))‖ =
      ‖Zernike.moment n m f‖ := by
  rw [Zernike.moment_rot, norm_mul,
    show -Complex.I * (m : ℂ) * (α : ℂ) = (((-(m : ℝ) * α : ℝ) : ℂ) * Complex.I) by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Antipodal parity $Z_n^m(-z) = (-1)^n Z_n^m(z)$ of the Zernike basis (§4.3.1). -/
theorem zernikeBasis_antipodal_parity (n : ℕ) (m : ℤ) (z : ℂ) :
    Zernike.basis n m (-z) = (-1 : ℂ) ^ n * Zernike.basis n m z :=
  Zernike.basis_neg n m z

/-! ### Section 2: Complex Reconstruction, $L^2$ Completeness, MSE, and Hausdorff Distance -/

/-- Truncated complex Zernike reconstruction up to radial order $M$ (`eq:reconC`), summing
$c_n^m Z_n^m(z)$ over $0 \le n \le M$ and $-n \le m \le n$ (inadmissible terms vanish
automatically). -/
@[expose] noncomputable def complexZernikeRecon (M : ℕ) (c : ℕ → ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (M + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), c n m * Zernike.basis n m z

/-- Unapplied definitional expansion of `complexZernikeRecon`. -/
theorem complexZernikeRecon_def (M : ℕ) (c : ℕ → ℤ → ℂ) :
    complexZernikeRecon M c = fun z : ℂ ↦
      ∑ n ∈ Finset.range (M +
        1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), c n m * Zernike.basis n m z :=
  rfl

/-- Pointwise evaluation of `complexZernikeRecon`. -/
@[simp, grind =]
theorem complexZernikeRecon_apply (M : ℕ) (c : ℕ → ℤ → ℂ) (z : ℂ) :
    complexZernikeRecon M c z =
      ∑ n ∈ Finset.range (M +
        1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), c n m * Zernike.basis n m z :=
  rfl

private lemma integrableOn_finset_sum_mem {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} {S : Set ℂ}
    (hg : ∀ q ∈ s, IntegrableOn (g q) S) :
    IntegrableOn (fun z : ℂ ↦ ∑ q ∈ s, g q z) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hg a (Finset.mem_insert_self a s')).add
      (ih fun q hq ↦ hg q (Finset.mem_insert_of_mem hq))

/-- Exact finite-order moment recovery: for every admissible index $(n, m)$ with $n \le M$, the
$(n, m)$-th Zernike moment of `complexZernikeRecon M c` equals `c n m`. -/
theorem complexZernikeRecon_moment_eq {M n : ℕ} {m : ℤ}
    (hnM : n ≤ M) (hnm : Zernike.Admissible n m) (c : ℕ → ℤ → ℂ) :
    Zernike.moment n m (complexZernikeRecon M c) = c n m := by
  rw [Zernike.moment_def]
  have hterm_int : ∀ p ∈ Finset.range (M + 1), ∀ q ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
      IntegrableOn (fun z : ℂ ↦
        (c p q * Zernike.basis p q z) * starRingEnd ℂ (Zernike.basis n m z))
        (Metric.closedBall (0 : ℂ) 1) := fun p _ q _ ↦
    ((continuous_const.mul (Zernike.continuous_basis p q)).mul
      (Complex.conjCLE.continuous.comp (Zernike.continuous_basis n m))).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 1)
  have hsum : ∀ z : ℂ, complexZernikeRecon M c z * starRingEnd ℂ (Zernike.basis n m z) =
      ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
        (c p q * Zernike.basis p q z) * starRingEnd ℂ (Zernike.basis n m z) := by
    intro z; rw [complexZernikeRecon_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_mul _ _ _
  simp_rw [hsum]
  rw [MeasureTheory.integral_finsetSum _ fun p hp ↦
    integrableOn_finset_sum_mem _ fun q hq ↦ hterm_int p hp q hq]
  have hinner : ∀ p ∈ Finset.range (M + 1),
      (∫ z in Metric.closedBall (0 : ℂ) 1, ∑ q ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
        (c p q * Zernike.basis p q z) * starRingEnd ℂ (Zernike.basis n m z)) =
      if p = n then c n m else 0 := by
    intro p hp
    rw [MeasureTheory.integral_finsetSum _ fun q hq ↦ hterm_int p hp q hq]
    have hq_term : ∀ q ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
        (∫ z in Metric.closedBall (0 : ℂ) 1,
          (c p q * Zernike.basis p q z) * starRingEnd ℂ (Zernike.basis n m z)) =
        if p = n ∧ q = m then c n m else 0 := by
      intro q _
      have heq : (fun z : ℂ ↦
            (c p q * Zernike.basis p q z) * starRingEnd ℂ (Zernike.basis n m z)) =
          fun z : ℂ ↦ c p q * (starRingEnd ℂ (Zernike.basis n m z) * Zernike.basis p q z) := by
        ext z; ring
      rw [heq, MeasureTheory.integral_const_mul, Zernike.integral_conj_basis_mul_basis_general]
      by_cases hpq : p = n ∧ q = m
      · obtain ⟨rfl, rfl⟩ := hpq
        simp only [hnm, and_self, ↓reduceIte, mul_one]
      · have hnot : ¬ (Zernike.Admissible n m ∧ n = p ∧ m = q) := by
          rintro ⟨_, rfl, rfl⟩; exact hpq ⟨rfl, rfl⟩
        simp only [hnot, hpq, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hq_term]
    by_cases hpn : p = n
    · subst hpn
      have hm_mem : m ∈ Finset.Icc (-(p : ℤ)) (p : ℤ) := by
        rw [Finset.mem_Icc]; have := hnm.1; omega
      rw [Finset.sum_eq_single m]
      · simp
      · intro q _ hqm; simp [hqm]
      · intro hnot; exact False.elim (hnot hm_mem)
    · simp [hpn]
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single n]
  · simp
  · intro p _ hpn; simp [hpn]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hnM)))

/-- Unconditional $L^2(\overline{\mathbb{D}})$ Zernike completeness expansion: every
$f \in L^2(\overline{\mathbb{D}})$ equals the unconditional Hilbert-basis sum of its Zernike
moments against `Zernike.basisLp`. -/
theorem complexZernikeRecon_hasSum_L2
    (f : Lp ℂ 2 (volume.restrict (Metric.closedBall (0 : ℂ) 1))) :
    HasSum (fun idx : Zernike.Index ↦ Zernike.moment idx.1.1 idx.1.2 f • Zernike.basisLp idx) f :=
  Zernike.hasSum_repr f

/-- Discrete normalized mean-square error $\epsilon^2$ (`eq:epsilon`) between a reference complex
image $I_0$ and a reconstructed image $I_c$ on a finite pixel index type $\iota$. -/
@[expose] noncomputable def complexNormalizedMSE {ι : Type*} [Fintype ι]
    (I₀ Ic : ι → ℂ) : ℝ :=
  (∑ p : ι, ‖I₀ p - Ic p‖ ^ 2) / (∑ p : ι, ‖I₀ p‖ ^ 2)

/-- Unapplied definitional expansion of `complexNormalizedMSE`. -/
theorem complexNormalizedMSE_def {ι : Type*} [Fintype ι] :
    complexNormalizedMSE (ι := ι) =
      fun I₀ Ic ↦ (∑ p : ι, ‖I₀ p - Ic p‖ ^ 2) / (∑ p : ι, ‖I₀ p‖ ^ 2) := rfl

/-- Pointwise evaluation of `complexNormalizedMSE`. -/
@[simp, grind =]
theorem complexNormalizedMSE_apply {ι : Type*} [Fintype ι] (I₀ Ic : ι → ℂ) :
    complexNormalizedMSE I₀ Ic =
      (∑ p : ι, ‖I₀ p - Ic p‖ ^ 2) / (∑ p : ι, ‖I₀ p‖ ^ 2) := rfl

/-- Nonnegativity of `complexNormalizedMSE`. -/
theorem complexNormalizedMSE_nonneg {ι : Type*} [Fintype ι] (I₀ Ic : ι → ℂ) :
    0 ≤ complexNormalizedMSE I₀ Ic :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero complex reconstruction error when $I_c = I_0$. -/
@[grind =]
theorem complexNormalizedMSE_self {ι : Type*} [Fintype ι] (I₀ : ι → ℂ) :
    complexNormalizedMSE I₀ I₀ = 0 := by
  simp [complexNormalizedMSE_apply]

/-- For any nonzero reference image $I_0$, `complexNormalizedMSE I₀ Ic = 0` if and only if
$I_c = I_0$ pixelwise. -/
theorem complexNormalizedMSE_eq_zero_iff {ι : Type*} [Fintype ι]
    {I₀ Ic : ι → ℂ} (hI₀ : ∃ p : ι, I₀ p ≠ 0) :
    complexNormalizedMSE I₀ Ic = 0 ↔ Ic = I₀ := by
  obtain ⟨p₀, hp₀⟩ := hI₀
  have hden_pos : 0 < ∑ p : ι, ‖I₀ p‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨p₀, Finset.mem_univ p₀, sq_pos_of_pos (norm_pos_iff.mpr hp₀)⟩
  rw [complexNormalizedMSE_apply, div_eq_zero_iff]
  simp only [hden_pos.ne', or_false, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun p ↦ (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (h p (Finset.mem_univ p))))).symm, by rintro rfl p _; simp⟩

/-- Contour Hausdorff distance $d_H(A, B)$ recalling `Metric.hausdorffDist`. -/
noncomputable abbrev contourHausdorffDist {α : Type*} [PseudoMetricSpace α] (A B : Set α) : ℝ :=
  Metric.hausdorffDist A B

/-- Nonnegativity of `contourHausdorffDist`. -/
theorem contourHausdorffDist_nonneg {α : Type*} [PseudoMetricSpace α] (A B : Set α) :
    0 ≤ contourHausdorffDist A B :=
  Metric.hausdorffDist_nonneg

/-- For nonempty compact sets $A, B$ in a metric space, $d_H(A, B) = 0$ if and only if $A = B$. -/
theorem contourHausdorffDist_eq_zero_iff {α : Type*} [MetricSpace α] {A B : Set α}
    (hA : A.Nonempty) (hAc : IsCompact A) (hB : B.Nonempty) (hBc : IsCompact B) :
    contourHausdorffDist A B = 0 ↔ A = B :=
  hAc.isClosed.hausdorffDist_zero_iff_eq hBc.isClosed
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hAc.isBounded hBc.isBounded)

/-! ### Section 3: Zernike Invariants and Ghost-Pixel Antipodal Parity Balance -/

/-- Normalized Zernike invariant $I_n^m(f) = |c_n^m(f)| / |c_0^0(f)|$ (§4.3.3). -/
@[expose] noncomputable def zernikeInvariant (n : ℕ) (m : ℤ) (f : ℂ → ℂ) : ℝ :=
  ‖Zernike.moment n m f‖ / ‖Zernike.moment 0 0 f‖

/-- Unapplied definitional expansion of `zernikeInvariant`. -/
theorem zernikeInvariant_def (n : ℕ) (m : ℤ) :
    zernikeInvariant n m = fun f : ℂ → ℂ ↦ ‖Zernike.moment n m f‖ / ‖Zernike.moment 0 0 f‖ := rfl

/-- Pointwise evaluation of `zernikeInvariant`. -/
@[simp, grind =]
theorem zernikeInvariant_apply (n : ℕ) (m : ℤ) (f : ℂ → ℂ) :
    zernikeInvariant n m f = ‖Zernike.moment n m f‖ / ‖Zernike.moment 0 0 f‖ := rfl

/-- Nonnegativity of `zernikeInvariant`. -/
theorem zernikeInvariant_nonneg (n : ℕ) (m : ℤ) (f : ℂ → ℂ) :
    0 ≤ zernikeInvariant n m f :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Rotational invariance of `zernikeInvariant` under $z \mapsto e^{-i\alpha} z$. -/
theorem zernikeInvariant_rot (n : ℕ) (m : ℤ) (α : ℝ) (f : ℂ → ℂ) :
    zernikeInvariant n m (fun z ↦ f (Complex.exp (-Complex.I * α) * z)) =
      zernikeInvariant n m f := by
  simp only [zernikeInvariant_apply, zernikeMoment_rot_invariance]

/-- Azimuthal reflection symmetry $I_n^{-m}(f) = I_n^m(f)$ for real-valued images (§4.3.3). -/
theorem zernikeInvariant_neg_of_realValued (n : ℕ) (m : ℤ) {f : ℂ → ℂ}
    (hf : ∀ z, (f z).im = 0) :
    zernikeInvariant n (-m) f = zernikeInvariant n m f := by
  simp only [zernikeInvariant_apply, Zernike.moment_conj_of_realValued n m hf, Complex.norm_conj]

/-- Finite set of non-negative azimuthal admissible index pairs $(n, m)$ with $n \le M$,
$0 \le m \le n$, and $n - m$ even (§4.3.3). -/
@[expose] def zernikeInvariantIndexSet (M : ℕ) : Finset (ℕ × ℤ) :=
  ((Finset.range (M + 1)) ×ˢ (Finset.Icc (0 : ℤ) (M : ℤ))).filter
    (fun p ↦ p.2 ≤ (p.1 : ℤ) ∧ Even (p.1 - p.2.natAbs))

/-- Euclidean distance between Zernike invariant vectors up to order $M$ (§4.3.3). -/
@[expose] noncomputable def zernikeInvariantDist (M : ℕ) (f g : ℂ → ℂ) : ℝ :=
  Real.sqrt (∑ p ∈ zernikeInvariantIndexSet M,
    (zernikeInvariant p.1 p.2 f - zernikeInvariant p.1 p.2 g) ^ 2)

/-- Unapplied definitional expansion of `zernikeInvariantDist`. -/
theorem zernikeInvariantDist_def (M : ℕ) :
    zernikeInvariantDist M = fun f g : ℂ → ℂ ↦
      Real.sqrt (∑ p ∈ zernikeInvariantIndexSet M,
        (zernikeInvariant p.1 p.2 f - zernikeInvariant p.1 p.2 g) ^ 2) := rfl

/-- Pointwise evaluation of `zernikeInvariantDist`. -/
@[simp, grind =]
theorem zernikeInvariantDist_apply (M : ℕ) (f g : ℂ → ℂ) :
    zernikeInvariantDist M f g =
      Real.sqrt (∑ p ∈ zernikeInvariantIndexSet M,
        (zernikeInvariant p.1 p.2 f - zernikeInvariant p.1 p.2 g) ^ 2) := rfl

/-- Nonnegativity of `zernikeInvariantDist`. -/
theorem zernikeInvariantDist_nonneg (M : ℕ) (f g : ℂ → ℂ) :
    0 ≤ zernikeInvariantDist M f g :=
  Real.sqrt_nonneg _

/-- Self-distance vanishes for `zernikeInvariantDist`. -/
theorem zernikeInvariantDist_self (M : ℕ) (f : ℂ → ℂ) :
    zernikeInvariantDist M f f = 0 := by
  simp [zernikeInvariantDist_apply]

/-- Symmetry of `zernikeInvariantDist`. -/
theorem zernikeInvariantDist_comm (M : ℕ) (f g : ℂ → ℂ) :
    zernikeInvariantDist M f g = zernikeInvariantDist M g f := by
  simp only [zernikeInvariantDist_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

private noncomputable def invariantVec (M : ℕ) (f : ℂ → ℂ) :
    EuclideanSpace ℝ ↥(zernikeInvariantIndexSet M) :=
  (WithLp.equiv 2 (↥(zernikeInvariantIndexSet M) → ℝ)).symm
    (fun p ↦ zernikeInvariant p.1.1 p.1.2 f)

private lemma norm_sub_invariantVec (M : ℕ) (f g : ℂ → ℂ) :
    ‖invariantVec M f - invariantVec M g‖ = zernikeInvariantDist M f g := by
  rw [EuclideanSpace.norm_eq, zernikeInvariantDist_apply]
  congr 1
  have hsum : (∑ i : ↥(zernikeInvariantIndexSet M),
        ‖(invariantVec M f - invariantVec M g) i‖ ^ 2) =
      ∑ p ∈ zernikeInvariantIndexSet M,
        (zernikeInvariant p.1 p.2 f - zernikeInvariant p.1 p.2 g) ^ 2 := by
    rw [← Finset.sum_coe_sort (zernikeInvariantIndexSet M)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [invariantVec, Real.norm_eq_abs, sq_abs]
  exact hsum

/-- Triangle inequality for `zernikeInvariantDist`. -/
theorem zernikeInvariantDist_triangle (M : ℕ) (f g h : ℂ → ℂ) :
    zernikeInvariantDist M f h ≤ zernikeInvariantDist M f g + zernikeInvariantDist M g h := by
  rw [← norm_sub_invariantVec, ← norm_sub_invariantVec, ← norm_sub_invariantVec]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Even-degree subseries of `complexZernikeRecon` (§4.3.1). -/
@[expose] noncomputable def complexZernikeReconEven (M : ℕ) (c : ℕ → ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ (Finset.range (M + 1)).filter Even,
    ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      c n m * Zernike.basis n m z

/-- Odd-degree subseries of `complexZernikeRecon` (§4.3.1). -/
@[expose] noncomputable def complexZernikeReconOdd (M : ℕ) (c : ℕ → ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ (Finset.range (M + 1)).filter Odd,
    ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      c n m * Zernike.basis n m z

/-- Decomposition of `complexZernikeRecon` into even-order and odd-order parts. -/
theorem complexZernikeRecon_eq_even_add_odd (M : ℕ) (c : ℕ → ℤ → ℂ) (z : ℂ) :
    complexZernikeRecon M c z =
      complexZernikeReconEven M c z + complexZernikeReconOdd M c z := by
  rw [complexZernikeRecon_apply, complexZernikeReconEven, complexZernikeReconOdd]
  have hodd : (Finset.range (M + 1)).filter (fun n ↦ ¬ Even n) =
      (Finset.range (M + 1)).filter Odd := by
    ext n; simp [Nat.not_even_iff_odd]
  rw [← hodd]
  exact (Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) Even
    (fun n ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), c n m * Zernike.basis n m z)).symm

/-- Antipodal evaluation of `complexZernikeRecon` subtracts the odd-order part from the
even-order part (§4.3.1). -/
theorem complexZernikeRecon_neg_eq_even_sub_odd (M : ℕ) (c : ℕ → ℤ → ℂ) (z : ℂ) :
    complexZernikeRecon M c (-z) =
      complexZernikeReconEven M c z - complexZernikeReconOdd M c z := by
  rw [complexZernikeRecon_eq_even_add_odd, complexZernikeReconEven, complexZernikeReconOdd,
    complexZernikeReconEven, complexZernikeReconOdd]
  have heven :
      (∑ n ∈ (Finset.range (M + 1)).filter Even,
        ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), c n m * Zernike.basis n m (-z)) =
      ∑ n ∈ (Finset.range (M + 1)).filter Even,
        ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), c n m * Zernike.basis n m z := by
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hn_even : Even n := (Finset.mem_filter.mp hn).2
    rw [Zernike.basis_neg, hn_even.neg_one_pow, one_mul]
  have hodd :
      (∑ n ∈ (Finset.range (M + 1)).filter Odd,
        ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), c n m * Zernike.basis n m (-z)) =
      - ∑ n ∈ (Finset.range (M + 1)).filter Odd,
          ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), c n m * Zernike.basis n m z := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hn_odd : Odd n := (Finset.mem_filter.mp hn).2
    rw [Zernike.basis_neg, hn_odd.neg_one_pow]
    ring
  rw [heven, hodd, sub_eq_add_neg]

/-- **Ghost-pixel antipodal parity balance**: the reconstructed intensity at $-z$ vanishes if and
only if the even-degree and odd-degree Zernike subseries balance exactly at $z$ (§4.3.1). -/
theorem antipodal_ghost_balance_iff (M : ℕ) (c : ℕ → ℤ → ℂ) (z : ℂ) :
    complexZernikeRecon M c (-z) = 0 ↔
      complexZernikeReconEven M c z = complexZernikeReconOdd M c z := by
  rw [complexZernikeRecon_neg_eq_even_sub_odd, sub_eq_zero]

/-! ### Section 4: Pixel Grid Geometry, Internal Edge Cancellation, and Algorithm 1 Exactness -/

/-- Enclosing disk radius $R = \sqrt{(N_x/2)^2 + (N_y/2)^2}$ of an $N_x \times N_y$ raster
grid (§2.2, §3.4). -/
@[expose] noncomputable def pixelRadius (Nx Ny : ℕ) : ℝ :=
  Real.sqrt (((Nx : ℝ) / 2) ^ 2 + ((Ny : ℝ) / 2) ^ 2)

/-- Horizontal grid coordinate $(k - N_x/2) / R$ of column boundary $k \in \{0, \dots, N_x\}$. -/
@[expose] noncomputable def pixelXCoord (Nx Ny k : ℕ) : ℝ :=
  ((k : ℝ) - (Nx : ℝ) / 2) / pixelRadius Nx Ny

/-- Vertical grid coordinate $(l - N_y/2) / R$ of row boundary $l \in \{0, \dots, N_y\}$. -/
@[expose] noncomputable def pixelYCoord (Nx Ny l : ℕ) : ℝ :=
  ((l : ℝ) - (Ny : ℝ) / 2) / pixelRadius Nx Ny

/-- Grid vertex $(x_k, y_l) \in \mathbb{C}$ on the normalized pixel mesh. -/
@[expose] noncomputable def pixelGridVertex (Nx Ny k l : ℕ) : ℂ :=
  ⟨pixelXCoord Nx Ny k, pixelYCoord Nx Ny l⟩

/-- Center of pixel $(i, j)$ mapped into the closed unit disk (§2.2, §3.4). -/
@[expose] noncomputable def pixelCenter (Nx Ny : ℕ) (i : Fin Nx) (j : Fin Ny) : ℂ :=
  ⟨(((i : ℕ) : ℝ) + 1 / 2 - (Nx : ℝ) / 2) / pixelRadius Nx Ny,
   (((j : ℕ) : ℝ) + 1 / 2 - (Ny : ℝ) / 2) / pixelRadius Nx Ny⟩

/-- Closed pixel rectangle $[(i - c_x)/R, (i + 1 - c_x)/R] \times [(j - c_y)/R, (j + 1 - c_y)/R]$
in $\mathbb{C}$. -/
@[expose] def pixelRect (Nx Ny : ℕ) (i : Fin Nx) (j : Fin Ny) : Set ℂ :=
  {z : ℂ | pixelXCoord Nx Ny i ≤ z.re ∧ z.re ≤ pixelXCoord Nx Ny (i + 1) ∧
           pixelYCoord Nx Ny j ≤ z.im ∧ z.im ≤ pixelYCoord Nx Ny (j + 1)}

/-- Definitional expansion of `pixelRect`. -/
theorem pixelRect_def (Nx Ny : ℕ) (i : Fin Nx) (j : Fin Ny) :
    pixelRect Nx Ny i j =
      {z : ℂ | pixelXCoord Nx Ny i ≤ z.re ∧ z.re ≤ pixelXCoord Nx Ny (i + 1) ∧
               pixelYCoord Nx Ny j ≤ z.im ∧ z.im ≤ pixelYCoord Nx Ny (j + 1)} :=
  rfl

/-- Half-open pixel rectangle $[x_i, x_{i+1}) \times [y_j, y_{j+1})$ providing a pairwise disjoint
partition of the image domain. -/
@[expose] def pixelHalfOpenRect (Nx Ny : ℕ) (i : Fin Nx) (j : Fin Ny) : Set ℂ :=
  {z : ℂ | pixelXCoord Nx Ny i ≤ z.re ∧ z.re < pixelXCoord Nx Ny (i + 1) ∧
           pixelYCoord Nx Ny j ≤ z.im ∧ z.im < pixelYCoord Nx Ny (j + 1)}

private lemma pixelRadius_pos {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) :
    0 < pixelRadius Nx Ny := by
  have hx : (0 : ℝ) < (Nx : ℝ) / 2 := by positivity
  have hy : (0 : ℝ) < (Ny : ℝ) / 2 := by positivity
  exact Real.sqrt_pos.mpr (by positivity)

private lemma pixelXCoord_strictMono {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) :
    StrictMono (pixelXCoord Nx Ny) := by
  intro a b hab
  have hR := pixelRadius_pos hNx hNy
  refine div_lt_div_of_pos_right ?_ hR
  exact sub_lt_sub_right (Nat.cast_lt.mpr hab) _

private lemma pixelYCoord_strictMono {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) :
    StrictMono (pixelYCoord Nx Ny) := by
  intro a b hab
  have hR := pixelRadius_pos hNx hNy
  refine div_lt_div_of_pos_right ?_ hR
  exact sub_lt_sub_right (Nat.cast_lt.mpr hab) _

/-- Every pixel rectangle `pixelRect Nx Ny i j` lies inside `Metric.closedBall (0 : ℂ) 1`. -/
theorem pixelRect_subset_closedBall (Nx Ny : ℕ) (i : Fin Nx) (j : Fin Ny) :
    pixelRect Nx Ny i j ⊆ Metric.closedBall (0 : ℂ) 1 := by
  intro z ⟨hx0, hx1, hy0, hy1⟩
  have hNx : 0 < Nx := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hNy : 0 < Ny := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hR : 0 < pixelRadius Nx Ny := pixelRadius_pos hNx hNy
  have hx_bound : |z.re| ≤ ((Nx : ℝ) / 2) / pixelRadius Nx Ny := by
    rw [abs_le]
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hi1 : ((i : ℕ) + 1 : ℝ) ≤ Nx := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    constructor
    · rw [← neg_div]
      exact le_trans (div_le_div_of_nonneg_right (by linarith) hR.le) hx0
    · exact le_trans hx1 (div_le_div_of_nonneg_right (by push_cast; linarith) hR.le)
  have hy_bound : |z.im| ≤ ((Ny : ℝ) / 2) / pixelRadius Nx Ny := by
    rw [abs_le]
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have hj1 : ((j : ℕ) + 1 : ℝ) ≤ Ny := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    constructor
    · rw [← neg_div]
      exact le_trans (div_le_div_of_nonneg_right (by linarith) hR.le) hy0
    · exact le_trans hy1 (div_le_div_of_nonneg_right (by push_cast; linarith) hR.le)
  have hsqx : z.re ^ 2 ≤ (((Nx : ℝ) / 2) / pixelRadius Nx Ny) ^ 2 := by
    nlinarith [sq_abs z.re, abs_nonneg z.re]
  have hsqy : z.im ^ 2 ≤ (((Ny : ℝ) / 2) / pixelRadius Nx Ny) ^ 2 := by
    nlinarith [sq_abs z.im, abs_nonneg z.im]
  have hRsq : pixelRadius Nx Ny ^ 2 = ((Nx : ℝ) / 2) ^ 2 + ((Ny : ℝ) / 2) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hnsq : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_apply, ← sq, ← sq]
    calc z.re ^ 2 + z.im ^ 2
        ≤ (((Nx : ℝ) / 2) / pixelRadius Nx Ny) ^ 2 +
            (((Ny : ℝ) / 2) / pixelRadius Nx Ny) ^ 2 := add_le_add hsqx hsqy
      _ = (((Nx : ℝ) / 2) ^ 2 + ((Ny : ℝ) / 2) ^ 2) / pixelRadius Nx Ny ^ 2 := by ring
      _ = 1 := by rw [hRsq, div_self (by positivity)]
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_def, Real.sqrt_le_one]
  exact hnsq

/-- The pixel center `pixelCenter Nx Ny i j` lies inside `pixelRect Nx Ny i j`. -/
theorem pixelCenter_mem_pixelRect (Nx Ny : ℕ) (i : Fin Nx) (j : Fin Ny) :
    pixelCenter Nx Ny i j ∈ pixelRect Nx Ny i j := by
  have hNx : 0 < Nx := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hNy : 0 < Ny := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hR : 0 < pixelRadius Nx Ny := pixelRadius_pos hNx hNy
  refine ⟨div_le_div_of_nonneg_right ?_ hR.le, div_le_div_of_nonneg_right ?_ hR.le,
    div_le_div_of_nonneg_right ?_ hR.le, div_le_div_of_nonneg_right ?_ hR.le⟩
  · linarith
  · push_cast; linarith
  · linarith
  · push_cast; linarith

/-- Every pixel center `pixelCenter Nx Ny i j` lies inside the closed unit disk. -/
theorem pixelCenter_mem_closedBall (Nx Ny : ℕ) (i : Fin Nx) (j : Fin Ny) :
    pixelCenter Nx Ny i j ∈ Metric.closedBall (0 : ℂ) 1 :=
  pixelRect_subset_closedBall Nx Ny i j (pixelCenter_mem_pixelRect Nx Ny i j)

/-- Classical point-mass pixel-based discrete Zernike moment (`eqn:imD2` at `Zernike2D.tex:309`),
using the unnormalized radial-azimuthal kernel
$P_n^{|m|}(|z|^2) \cdot (\bar{z}^m \text{ or } z^{|m|}) = R_n^{|m|}(|z|) e^{-i m \arg z}$
without the $L^2$ normalization prefactor $\sqrt{(n+1)/\pi}$. -/
@[expose] noncomputable def pixelDiscreteMoment (n : ℕ) (m : ℤ) (Nx Ny : ℕ)
    (I : Fin Nx → Fin Ny → ℂ) : ℂ :=
  ((Nx * Ny : ℕ) : ℂ)⁻¹ *
    ∑ i : Fin Nx, ∑ j : Fin Ny,
      I i j *
        (((Zernike.radialSqPart ℝ n m).eval
            (Complex.normSq (pixelCenter Nx Ny i j)) : ℝ) : ℂ) *
          (if 0 ≤ m then (starRingEnd ℂ (pixelCenter Nx Ny i j)) ^ m.natAbs
           else (pixelCenter Nx Ny i j) ^ m.natAbs)

/-- Unapplied definitional expansion of `pixelDiscreteMoment`. -/
theorem pixelDiscreteMoment_def (n : ℕ) (m : ℤ) (Nx Ny : ℕ) :
    pixelDiscreteMoment n m Nx Ny = fun I ↦
      ((Nx * Ny : ℕ) : ℂ)⁻¹ *
        ∑ i : Fin Nx, ∑ j : Fin Ny,
          I i j *
            (((Zernike.radialSqPart ℝ n m).eval
                (Complex.normSq (pixelCenter Nx Ny i j)) : ℝ) : ℂ) *
              (if 0 ≤ m then (starRingEnd ℂ (pixelCenter Nx Ny i j)) ^ m.natAbs
               else (pixelCenter Nx Ny i j) ^ m.natAbs) :=
  rfl

/-- $L^2$-normalized point-mass pixel discrete Zernike moment using `Zernike.basis` ($V_n^m$),
corresponding to the point-mass discretization of `eqn:imD1` (`Zernike2D.tex:304`). -/
@[expose] noncomputable def pixelDiscreteMomentNormalized (n : ℕ) (m : ℤ) (Nx Ny : ℕ)
    (I : Fin Nx → Fin Ny → ℂ) : ℂ :=
  ((Nx * Ny : ℕ) : ℂ)⁻¹ *
    ∑ i : Fin Nx, ∑ j : Fin Ny,
      I i j * starRingEnd ℂ (Zernike.basis n m (pixelCenter Nx Ny i j))

/-- Unapplied definitional expansion of `pixelDiscreteMomentNormalized`. -/
theorem pixelDiscreteMomentNormalized_def (n : ℕ) (m : ℤ) (Nx Ny : ℕ) :
    pixelDiscreteMomentNormalized n m Nx Ny = fun I ↦
      ((Nx * Ny : ℕ) : ℂ)⁻¹ *
        ∑ i : Fin Nx, ∑ j : Fin Ny,
          I i j * starRingEnd ℂ (Zernike.basis n m (pixelCenter Nx Ny i j)) :=
  rfl

private lemma conj_zernikeBasis_eq_sqrt_mul_kernel (n : ℕ) (m : ℤ) (z : ℂ) :
    starRingEnd ℂ (Zernike.basis n m z) =
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        ((((Zernike.radialSqPart ℝ n m).eval (Complex.normSq z) : ℝ) : ℂ) *
          (if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs)) := by
  rw [Zernike.basis_apply, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  have haz :
      starRingEnd ℂ (if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs) =
        if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs := by
    split_ifs <;> simp [map_pow]
  rw [haz, mul_assoc]

/-- Exact scaling relation between `pixelDiscreteMomentNormalized` (`eqn:imD1` point-mass) and
`pixelDiscreteMoment` (`eqn:imD2`). -/
theorem pixelDiscreteMomentNormalized_eq_sqrt_mul (n : ℕ) (m : ℤ) (Nx Ny : ℕ)
    (I : Fin Nx → Fin Ny → ℂ) :
    pixelDiscreteMomentNormalized n m Nx Ny I =
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        pixelDiscreteMoment n m Nx Ny I := by
  rw [pixelDiscreteMomentNormalized, pixelDiscreteMoment]
  simp_rw [conj_zernikeBasis_eq_sqrt_mul_kernel]
  have hterm : ∀ (i : Fin Nx) (j : Fin Ny),
      I i j * (((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
          ((((Zernike.radialSqPart ℝ n m).eval
              (Complex.normSq (pixelCenter Nx Ny i j)) : ℝ) : ℂ) *
            (if 0 ≤ m then (starRingEnd ℂ (pixelCenter Nx Ny i j)) ^ m.natAbs
             else (pixelCenter Nx Ny i j) ^ m.natAbs))) =
        ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
          (I i j * (((Zernike.radialSqPart ℝ n m).eval
              (Complex.normSq (pixelCenter Nx Ny i j)) : ℝ) : ℂ) *
            (if 0 ≤ m then (starRingEnd ℂ (pixelCenter Nx Ny i j)) ^ m.natAbs
             else (pixelCenter Nx Ny i j) ^ m.natAbs)) := fun i j ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Polar coordinate formula matching `eqn:imD2` (`Zernike2D.tex:309`) verbatim at every pixel
center `z = pixelCenter Nx Ny i j`, evaluating
$\frac{1}{N_x N_y} \sum_{i,j} I(i,j) R_n^{|m|}(r) e^{-i m \theta}$. -/
theorem pixelDiscreteMoment_eq_polar (n : ℕ) (m : ℤ) (Nx Ny : ℕ)
    (I : Fin Nx → Fin Ny → ℂ) :
    pixelDiscreteMoment n m Nx Ny I =
      ((Nx * Ny : ℕ) : ℂ)⁻¹ *
        ∑ i : Fin Nx, ∑ j : Fin Ny,
          I i j *
            (((Zernike.radialPoly ℝ n m).eval ‖pixelCenter Nx Ny i j‖ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (m : ℂ) * ((pixelCenter Nx Ny i j).arg : ℂ)) := by
  have hpt : ∀ z : ℂ,
      (((Zernike.radialSqPart ℝ n m).eval (Complex.normSq z) : ℝ) : ℂ) *
          (if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs) =
        (((Zernike.radialPoly ℝ n m).eval ‖z‖ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (m : ℂ) * (z.arg : ℂ)) := by
    intro z
    have hsqrt_pos : 0 < Real.sqrt (((n : ℝ) + 1) / Real.pi) :=
      Real.sqrt_pos.mpr (div_pos (by positivity) Real.pi_pos)
    have hc : (((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    have hcm : circleMap 0 ‖z‖ z.arg = z := by
      rw [circleMap_zero, Complex.norm_mul_exp_arg_mul_I]
    have hpol :=
      congrArg (starRingEnd ℂ) (Zernike.basis_circleMap (n := n) (m := m) (norm_nonneg z) z.arg)
    rw [hcm, conj_zernikeBasis_eq_sqrt_mul_kernel, Complex.ofReal_mul, map_mul, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul,
      Complex.conj_I, map_intCast, Complex.conj_ofReal] at hpol
    exact mul_left_cancel₀ hc (by simpa [mul_assoc] using hpol)
  rw [pixelDiscreteMoment]
  refine congrArg (((Nx * Ny : ℕ) : ℂ)⁻¹ * ·) ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, hpt (pixelCenter Nx Ny i j), ← mul_assoc]

/-- Conjugate symmetry of `pixelDiscreteMoment` for real-valued raster images:
$Z_n^{-m}(I) = \overline{Z_n^m(I)}$. -/
theorem pixelDiscreteMoment_conj_of_realValued (n : ℕ) (m : ℤ) (Nx Ny : ℕ)
    {I : Fin Nx → Fin Ny → ℂ} (hI : ∀ i j, starRingEnd ℂ (I i j) = I i j) :
    pixelDiscreteMoment n (-m) Nx Ny I =
      starRingEnd ℂ (pixelDiscreteMoment n m Nx Ny I) := by
  rw [pixelDiscreteMoment, pixelDiscreteMoment, map_mul]
  have hinv : starRingEnd ℂ (((Nx * Ny : ℕ) : ℂ)⁻¹) = (((Nx * Ny : ℕ) : ℂ)⁻¹) := by
    rw [map_inv₀, map_natCast]
  rw [hinv, map_sum]
  refine congrArg (((Nx * Ny : ℕ) : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, hI i j, Complex.conj_ofReal, Zernike.radialSqPart_neg, Int.natAbs_neg]
  congr 1
  split_ifs with hneg hpos
  · have hm0 : m = 0 := by omega
    simp [hm0]
  · simp [map_pow]
  · simp [map_pow]
  · exact False.elim (by omega)

/-- Sum of `edgeContribution n m` along the four counterclockwise edges of the axis-aligned
rectangle `[x₀, x₁] × [y₀, y₁]`. -/
@[expose] noncomputable def rectEdgeContributionSum (n : ℕ) (m : ℤ) (x₀ x₁ y₀ y₁ : ℝ) : ℂ :=
  edgeContribution n m ⟨x₀, y₀⟩ ⟨x₁, y₀⟩ +
  edgeContribution n m ⟨x₁, y₀⟩ ⟨x₁, y₁⟩ +
  edgeContribution n m ⟨x₁, y₁⟩ ⟨x₀, y₁⟩ +
  edgeContribution n m ⟨x₀, y₁⟩ ⟨x₀, y₀⟩

/-- Definitional expansion of `rectEdgeContributionSum`. -/
theorem rectEdgeContributionSum_def (n : ℕ) (m : ℤ) (x₀ x₁ y₀ y₁ : ℝ) :
    rectEdgeContributionSum n m x₀ x₁ y₀ y₁ =
      edgeContribution n m ⟨x₀, y₀⟩ ⟨x₁, y₀⟩ +
      edgeContribution n m ⟨x₁, y₀⟩ ⟨x₁, y₁⟩ +
      edgeContribution n m ⟨x₁, y₁⟩ ⟨x₀, y₁⟩ +
      edgeContribution n m ⟨x₀, y₁⟩ ⟨x₀, y₀⟩ :=
  rfl

private lemma curveIntegral_oneForm_horiz (P Q : ℂ → ℝ) (x₀ x₁ y : ℝ) :
    curveIntegral (oneForm P Q) (Path.segment ⟨x₀, y⟩ ⟨x₁, y⟩) =
      ∫ x in x₀..x₁, P ⟨x, y⟩ := by
  have hline := curveIntegral_segment_line (oneForm P Q) ⟨0, y⟩ (1 : ℂ) x₀ x₁
  have hpt : ∀ t : ℝ, oneForm P Q (⟨0, y⟩ + t • (1 : ℂ)) (1 : ℂ) = P ⟨t, y⟩ := fun t ↦ by
    have hxy : (⟨0, y⟩ : ℂ) + t • (1 : ℂ) = ⟨t, y⟩ := by apply Complex.ext <;> simp
    rw [hxy, oneForm_apply]; simp
  simp_rw [hpt] at hline
  have hA : (⟨0, y⟩ : ℂ) + x₀ • (1 : ℂ) = ⟨x₀, y⟩ := by apply Complex.ext <;> simp
  have hB : (⟨0, y⟩ : ℂ) + x₁ • (1 : ℂ) = ⟨x₁, y⟩ := by apply Complex.ext <;> simp
  rwa [hA, hB] at hline

private lemma curveIntegral_oneForm_vert (P Q : ℂ → ℝ) (x y₀ y₁ : ℝ) :
    curveIntegral (oneForm P Q) (Path.segment ⟨x, y₀⟩ ⟨x, y₁⟩) =
      ∫ y in y₀..y₁, Q ⟨x, y⟩ := by
  have hline := curveIntegral_segment_line (oneForm P Q) ⟨x, 0⟩ Complex.I y₀ y₁
  have hpt : ∀ t : ℝ, oneForm P Q (⟨x, 0⟩ + t • Complex.I) Complex.I = Q ⟨x, t⟩ := fun t ↦ by
    have hxy : (⟨x, 0⟩ : ℂ) + t • Complex.I = ⟨x, t⟩ := by apply Complex.ext <;> simp
    rw [hxy, oneForm_apply]; simp
  simp_rw [hpt] at hline
  have hA : (⟨x, 0⟩ : ℂ) + y₀ • Complex.I = ⟨x, y₀⟩ := by apply Complex.ext <;> simp
  have hB : (⟨x, 0⟩ : ℂ) + y₁ • Complex.I = ⟨x, y₁⟩ := by apply Complex.ext <;> simp
  rwa [hA, hB] at hline

private lemma rect_boundary_integral_eq_curl_integral
    {P Q : ℂ → ℝ} (hP : ContDiff ℝ ⊤ P) (hQ : ContDiff ℝ ⊤ Q)
    {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    ((∫ x in x₀..x₁, P ⟨x, y₀⟩) - ∫ x in x₀..x₁, P ⟨x, y₁⟩) +
      ((∫ y in y₀..y₁, Q ⟨x₁, y⟩) - ∫ y in y₀..y₁, Q ⟨x₀, y⟩) =
    ∫ z in {z : ℂ | x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁}, curl P Q z := by
  let f : ℝ × ℝ → ℝ := fun p ↦ Q ⟨p.1, p.2⟩
  let g : ℝ × ℝ → ℝ := fun p ↦ -P ⟨p.1, p.2⟩
  have hpair : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.contDiff
  have hf_diff : ContDiff ℝ ⊤ f := hQ.comp hpair
  have hg_diff : ContDiff ℝ ⊤ g := (hP.comp hpair).neg
  have hcurl_prod : ∀ p : ℝ × ℝ,
      fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1) = curl P Q ⟨p.1, p.2⟩ := by
    intro p
    rw [curl_eq_deriv_slices (hP.differentiable (by simp) ⟨p.1, p.2⟩)
      (hQ.differentiable (by simp) ⟨p.1, p.2⟩)]
    have hx_raw := ((hf_diff.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    have hx_slice : deriv (fun x : ℝ ↦ Q ⟨x, p.2⟩) p.1 = fderiv ℝ f p (1, 0) :=
      hx_raw
    have hy_raw := ((hg_diff.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv
    have hy_slice : deriv (fun y : ℝ ↦ -P ⟨p.1, y⟩) p.2 = fderiv ℝ g p (0, 1) :=
      hy_raw
    have hy_neg : deriv (fun y : ℝ ↦ P ⟨p.1, y⟩) p.2 = -fderiv ℝ g p (0, 1) := by
      rw [← hy_slice, show (fun y : ℝ ↦ -P ⟨p.1, y⟩) = -(fun y : ℝ ↦ P ⟨p.1, y⟩) from rfl,
        deriv.neg, neg_neg]
    rw [hx_slice, hy_neg]
    ring
  have hcont_div : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1)) :=
    ((hf_diff.continuous_fderiv (by simp)).clm_apply continuous_const).add
      ((hg_diff.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g
    (fun p ↦ fderiv ℝ f p) (fun p ↦ fderiv ℝ g p) (x₀, y₀) (x₁, y₁) ⟨hx.le, hy.le⟩
    hf_diff.continuous.continuousOn hg_diff.continuous.continuousOn
    (fun p _ ↦ (hf_diff.differentiable (by simp) p).hasFDerivAt)
    (fun p _ ↦ (hg_diff.differentiable (by simp) p).hasFDerivAt)
    (hcont_div.continuousOn.integrableOn_compact isCompact_Icc)
  have hpre : Complex.measurableEquivRealProd ⁻¹' Icc (x₀, y₀) (x₁, y₁) =
      {z : ℂ | x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁} := by
    ext z; simp [Set.mem_Icc, Prod.le_def]; tauto
  have hvol := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ ↦ curl P Q ⟨p.1, p.2⟩) (Icc (x₀, y₀) (x₁, y₁))
  rw [hpre] at hvol
  have hvol_rhs : (∫ z in {z : ℂ | x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁},
        curl P Q ⟨(Complex.measurableEquivRealProd z).1, (Complex.measurableEquivRealProd z).2⟩) =
      ∫ z in {z : ℂ | x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁}, curl P Q z := by
    refine setIntegral_congr_fun ?_ fun z _ ↦ by simp [Complex.eta]
    exact (measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_le Complex.continuous_re.measurable measurable_const).inter
        ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
          (measurableSet_le Complex.continuous_im.measurable measurable_const)))
  rw [hvol_rhs] at hvol
  simp_rw [hcurl_prod] at hdiv
  rw [hvol, hdiv]
  simp only [f, g, intervalIntegral.integral_neg]
  ring

private lemma rectEdgeContributionSum_comp_eq (n : ℕ) (m : ℤ)
    (L : ℂ →L[ℝ] ℝ) {P Q : ℂ → ℝ} (hP : ContDiff ℝ ⊤ P) (hQ : ContDiff ℝ ⊤ Q)
    (hseg : ∀ A B : ℂ,
      L (edgeContribution n m A B) = curveIntegral (oneForm P Q) (Path.segment A B))
    (hcurl : ∀ z : ℂ, curl P Q z = L (starRingEnd ℂ (Zernike.basis n m z)))
    {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    L (rectEdgeContributionSum n m x₀ x₁ y₀ y₁) =
      ∫ z in {z : ℂ | x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁},
        L (starRingEnd ℂ (Zernike.basis n m z)) := by
  rw [rectEdgeContributionSum, map_add, map_add, map_add, hseg, hseg, hseg, hseg,
    curveIntegral_oneForm_horiz, curveIntegral_oneForm_vert,
    curveIntegral_oneForm_horiz, curveIntegral_oneForm_vert,
    intervalIntegral.integral_symm x₀ x₁, intervalIntegral.integral_symm y₀ y₁]
  have hsum : (∫ x in x₀..x₁, P ⟨x, y₀⟩) + (∫ y in y₀..y₁, Q ⟨x₁, y⟩) +
        -(∫ x in x₀..x₁, P ⟨x, y₁⟩) + -(∫ y in y₀..y₁, Q ⟨x₀, y⟩) =
      ((∫ x in x₀..x₁, P ⟨x, y₀⟩) - ∫ x in x₀..x₁, P ⟨x, y₁⟩) +
      ((∫ y in y₀..y₁, Q ⟨x₁, y⟩) - ∫ y in y₀..y₁, Q ⟨x₀, y⟩) := by ring
  rw [hsum, rect_boundary_integral_eq_curl_integral hP hQ hx hy]
  simp_rw [hcurl]

/-- **Rectangle Green identity**: for $x_0 < x_1$ and $y_0 < y_1$, the counterclockwise boundary sum
`rectEdgeContributionSum n m x₀ x₁ y₀ y₁` equals the 2D integral of $\overline{Z_n^m(z)}$ over
the closed rectangle $[x_0, x_1] \times [y_0, y_1]$. -/
theorem rectEdgeContributionSum_eq_integral (n : ℕ) (m : ℤ)
    {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    rectEdgeContributionSum n m x₀ x₁ y₀ y₁ =
      ∫ z in {z : ℂ | x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁},
        starRingEnd ℂ (Zernike.basis n m z) := by
  let R : Set ℂ := {z : ℂ | x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁}
  have hR_compact : IsCompact R := by
    have heq : R = Complex.measurableEquivRealProd ⁻¹' Icc (x₀, y₀) (x₁, y₁) := by
      ext z; simp [R, Set.mem_Icc, Prod.le_def]; tauto
    rw [heq]
    exact (Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage).mpr isCompact_Icc
  have hint : IntegrableOn (fun z : ℂ ↦ starRingEnd ℂ (Zernike.basis n m z)) R :=
    (Complex.conjCLE.continuous.comp
      (Zernike.continuous_basis n m)).continuousOn.integrableOn_compact hR_compact
  have hre := rectEdgeContributionSum_comp_eq n m Complex.reCLM
    (contDiff_zernikeGreenFormP n m) (contDiff_zernikeGreenFormQ n m)
    (fun A B ↦ (curveIntegral_zernikeGreenForm_segment_eq n m A B).symm)
    (curl_zernikeGreenForm_eq n m) hx hy
  have him := rectEdgeContributionSum_comp_eq n m Complex.imCLM
    (contDiff_zernikeGreenFormPIm n m) (contDiff_zernikeGreenFormQIm n m)
    (fun A B ↦ (curveIntegral_zernikeGreenFormIm_segment_eq n m A B).symm)
    (curl_zernikeGreenFormIm_eq n m) hx hy
  apply Complex.ext
  · rw [← Complex.reCLM_apply, hre, Complex.reCLM.integral_comp_comm hint]
    rfl
  · rw [← Complex.imCLM_apply, him, Complex.imCLM.integral_comp_comm hint]
    rfl

/-- Piecewise-constant complex intensity field associated with an $N_x \times N_y$ raster image
$I$, supported on the half-open pixel cells `pixelHalfOpenRect Nx Ny i j`. -/
@[expose] noncomputable def rasterField (Nx Ny : ℕ) (I : Fin Nx → Fin Ny → ℂ) (z : ℂ) : ℂ :=
  ∑ i : Fin Nx, ∑ j : Fin Ny, (pixelHalfOpenRect Nx Ny i j).indicator (fun _ ↦ I i j) z

private lemma volume_re_eq_zero (c : ℝ) : volume {z : ℂ | z.re = c} = 0 := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' ({c} ×ˢ Set.univ) = {z : ℂ | z.re = c} := by
    ext z; simp
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_im_eq_zero (c : ℝ) : volume {z : ℂ | z.im = c} = 0 := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ {c}) = {z : ℂ | z.im = c} := by
    ext z; simp
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton c)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma ae_eq_pixelHalfOpenRect_pixelRect (Nx Ny : ℕ) (i : Fin Nx) (j : Fin Ny) :
    (pixelHalfOpenRect Nx Ny i j : Set ℂ) =ᵐ[volume] (pixelRect Nx Ny i j : Set ℂ) := by
  have hsub : pixelHalfOpenRect Nx Ny i j ⊆ pixelRect Nx Ny i j := fun z ⟨h1, h2, h3, h4⟩ ↦
    ⟨h1, h2.le, h3, h4.le⟩
  have hdiff : pixelRect Nx Ny i j \ pixelHalfOpenRect Nx Ny i j ⊆
      {z : ℂ | z.re = pixelXCoord Nx Ny (i + 1)} ∪
        {z : ℂ | z.im = pixelYCoord Nx Ny (j + 1)} := by
    rintro z ⟨⟨h1, h2, h3, h4⟩, hn⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
    exact hn ⟨h1, lt_of_le_of_ne h2 hnot.1, h3, lt_of_le_of_ne h4 hnot.2⟩
  have hnull : volume (pixelRect Nx Ny i j \ pixelHalfOpenRect Nx Ny i j) = 0 :=
    measure_mono_null hdiff (measure_union_null (volume_re_eq_zero _) (volume_im_eq_zero _))
  exact MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp), hnull⟩

private lemma measurableSet_pixelHalfOpenRect (Nx Ny : ℕ) (i : Fin Nx) (j : Fin Ny) :
    MeasurableSet (pixelHalfOpenRect Nx Ny i j) :=
  (measurableSet_le measurable_const Complex.continuous_re.measurable).inter
    ((measurableSet_lt Complex.continuous_re.measurable measurable_const).inter
      ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
        (measurableSet_lt Complex.continuous_im.measurable measurable_const)))

private lemma moment_rasterField_eq_sum (n : ℕ) (m : ℤ) (Nx Ny : ℕ)
    (I : Fin Nx → Fin Ny → ℂ) :
    Zernike.moment n m (rasterField Nx Ny I) =
      ∑ i : Fin Nx, ∑ j : Fin Ny,
        I i j * rectEdgeContributionSum n m
          (pixelXCoord Nx Ny i) (pixelXCoord Nx Ny (i + 1))
          (pixelYCoord Nx Ny j) (pixelYCoord Nx Ny (j + 1)) := by
  rw [Zernike.moment_def]
  have hprod : ∀ z : ℂ, rasterField Nx Ny I z * starRingEnd ℂ (Zernike.basis n m z) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, (pixelHalfOpenRect Nx Ny i j).indicator
        (fun w ↦ I i j * starRingEnd ℂ (Zernike.basis n m w)) z := by
    intro z
    rw [rasterField, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hz : z ∈ pixelHalfOpenRect Nx Ny i j <;> simp [hz]
  simp_rw [hprod]
  have hint_term : ∀ i : Fin Nx, ∀ j : Fin Ny,
      IntegrableOn ((pixelHalfOpenRect Nx Ny i j).indicator
        (fun w ↦ I i j * starRingEnd ℂ (Zernike.basis n m w)))
        (Metric.closedBall (0 : ℂ) 1) := fun i j ↦
    ((continuous_const.mul (Complex.conjCLE.continuous.comp
      (Zernike.continuous_basis n m))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1) |>.mono_set
      (show pixelHalfOpenRect Nx Ny i j ⊆ Metric.closedBall (0 : ℂ) 1 from
        fun z ⟨h1, h2, h3, h4⟩ ↦ pixelRect_subset_closedBall Nx Ny i j ⟨h1, h2.le, h3, h4.le⟩)
      |>.integrable_indicator (measurableSet_pixelHalfOpenRect Nx Ny i j)).integrableOn
  rw [MeasureTheory.integral_finsetSum Finset.univ
    fun i _ ↦ integrableOn_finset_sum_mem Finset.univ fun j _ ↦ hint_term i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_term i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hNx : 0 < Nx := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hNy : 0 < Ny := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hx : pixelXCoord Nx Ny i < pixelXCoord Nx Ny (i + 1) :=
    pixelXCoord_strictMono hNx hNy (Nat.lt_succ_self _)
  have hy : pixelYCoord Nx Ny j < pixelYCoord Nx Ny (j + 1) :=
    pixelYCoord_strictMono hNx hNy (Nat.lt_succ_self _)
  rw [MeasureTheory.setIntegral_indicator (measurableSet_pixelHalfOpenRect Nx Ny i j)]
  have hinter : Metric.closedBall (0 : ℂ) 1 ∩ pixelHalfOpenRect Nx Ny i j =
      pixelHalfOpenRect Nx Ny i j :=
    Set.inter_eq_right.mpr
      (fun z ⟨h1, h2, h3, h4⟩ ↦ pixelRect_subset_closedBall Nx Ny i j ⟨h1, h2.le, h3, h4.le⟩)
  rw [hinter, MeasureTheory.setIntegral_congr_set (ae_eq_pixelHalfOpenRect_pixelRect Nx Ny i j),
    MeasureTheory.integral_const_mul, rectEdgeContributionSum_eq_integral n m hx hy]
  rfl

/-- **Internal edge cancellation** (`eq:deltaI`): two adjacent pixels with intensities $I_1$ and
$I_2$ traverse their shared edge $(A, B)$ in opposite directions $(A, B)$ and $(B, A)$, so their
combined contribution is $(I_1 - I_2)\, Z_n^m(A, B)$. -/
theorem internal_edge_cancellation (n : ℕ) (m : ℤ) (I₁ I₂ : ℂ) (A B : ℂ) :
    I₁ * edgeContribution n m A B + I₂ * edgeContribution n m B A =
      (I₁ - I₂) * edgeContribution n m A B := by
  rw [edgeContribution_swap]
  ring

/-- When two adjacent pixels have identical intensity $I_1 = I_2$, their shared edge contributions
cancel identically (`eq:deltaI`). -/
theorem internal_edge_cancellation_of_eq (n : ℕ) (m : ℤ) {I₁ I₂ : ℂ} (hI : I₁ = I₂) (A B : ℂ) :
    I₁ * edgeContribution n m A B + I₂ * edgeContribution n m B A = 0 := by
  rw [internal_edge_cancellation, hI, sub_self, zero_mul]

/-- Zero-padded intensity array indexed on `{0, ..., Nx + 1} × {0, ..., Ny + 1}` so that
`pixelIntensityPad Nx Ny I (i + 1) (j + 1) = I i j` and boundary padding entries vanish. -/
@[expose] def pixelIntensityPad (Nx Ny : ℕ) (I : Fin Nx → Fin Ny → ℂ) (k l : ℕ) : ℂ :=
  if hk : 1 ≤ k ∧ k ≤ Nx then
    if hl : 1 ≤ l ∧ l ≤ Ny then I ⟨k - 1, by omega⟩ ⟨l - 1, by omega⟩ else 0
  else 0

/-- Directional intensity difference $\Delta I_e$ across the horizontal mesh edge from
$(i, j)$ to $(i + 1, j)$ (for $i < N_x$ and $0 \le j \le N_y$). -/
@[expose] def rasterHorizEdgeDelta (Nx Ny : ℕ) (I : Fin Nx → Fin Ny → ℂ)
    (i : Fin Nx) (j : Fin (Ny + 1)) : ℂ :=
  pixelIntensityPad Nx Ny I ((i : ℕ) + 1) ((j : ℕ) + 1) -
    pixelIntensityPad Nx Ny I ((i : ℕ) + 1) (j : ℕ)

/-- Directional intensity difference $\Delta I_e$ across the vertical mesh edge from
$(i, j)$ to $(i, j + 1)$ (for $0 \le i \le N_x$ and $j < N_y$). -/
@[expose] def rasterVertEdgeDelta (Nx Ny : ℕ) (I : Fin Nx → Fin Ny → ℂ)
    (i : Fin (Nx + 1)) (j : Fin Ny) : ℂ :=
  pixelIntensityPad Nx Ny I (i : ℕ) ((j : ℕ) + 1) -
    pixelIntensityPad Nx Ny I ((i : ℕ) + 1) ((j : ℕ) + 1)

private lemma telescope_sub_edge {N : ℕ} {f g : ℕ → ℂ} (hf0 : f 0 = 0) (hfN : f (N + 1) = 0) :
    (∑ k ∈ Finset.range N, f (k + 1) * (g k - g (k + 1))) =
      ∑ k ∈ Finset.range (N + 1), (f (k + 1) - f k) * g k := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ k ∈ Finset.range N, f (k + 1) * g k) =
      ∑ k ∈ Finset.range (N + 1), f (k + 1) * g k := by
    rw [Finset.sum_range_succ, hfN, zero_mul, add_zero]
  have h2 : (∑ k ∈ Finset.range N, f (k + 1) * g (k + 1)) =
      ∑ k ∈ Finset.range (N + 1), f k * g k := by
    rw [Finset.sum_range_succ', hf0, zero_mul, add_zero]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma telescope_edge_sub {N : ℕ} {f g : ℕ → ℂ} (hf0 : f 0 = 0) (hfN : f (N + 1) = 0) :
    (∑ k ∈ Finset.range N, f (k + 1) * (g (k + 1) - g k)) =
      ∑ k ∈ Finset.range (N + 1), (f k - f (k + 1)) * g k := by
  have h := telescope_sub_edge (N := N) (f := f) (g := g) hf0 hfN
  have hneg := congrArg Neg.neg h
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib] at hneg
  convert hneg using 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Algorithm 1 raster exactness (`algo:alg1`)**: for every quadrature order $N_c \ge n$, the
sum over all horizontal and vertical mesh edges of the intensity difference $\Delta I_e$ times
the $(N_c + 1)$-point Clenshaw–Curtis quadrature of the polynomial edge integrand equals the exact
continuous Zernike moment `Zernike.moment n m (rasterField Nx Ny I)`. -/
theorem algo1_raster_exactness {n N_c : ℕ} (hN : n ≤ N_c) (m : ℤ)
    {Nx Ny : ℕ} (I : Fin Nx → Fin Ny → ℂ) :
    (∑ i : Fin Nx, ∑ j : Fin (Ny + 1),
      rasterHorizEdgeDelta Nx Ny I i j *
        (((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
          Polynomial.Chebyshev.clenshawCurtisQuadratureE N_c
            (fun t : ℝ ↦ (edgeIntegrandPoly n m (pixelGridVertex Nx Ny i j)
              (pixelGridVertex Nx Ny (i + 1) j)).eval (t : ℂ)))) +
    (∑ i : Fin (Nx + 1), ∑ j : Fin Ny,
      rasterVertEdgeDelta Nx Ny I i j *
        (((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
          Polynomial.Chebyshev.clenshawCurtisQuadratureE N_c
            (fun t : ℝ ↦ (edgeIntegrandPoly n m (pixelGridVertex Nx Ny i j)
              (pixelGridVertex Nx Ny i (j + 1))).eval (t : ℂ)))) =
      Zernike.moment n m (rasterField Nx Ny I) := by
  simp_rw [← edgeContribution_eq_clenshawCurtis hN m]
  rw [moment_rasterField_eq_sum]
  let H : ℕ → ℕ → ℂ := fun i j ↦
    edgeContribution n m (pixelGridVertex Nx Ny i j) (pixelGridVertex Nx Ny (i + 1) j)
  let V : ℕ → ℕ → ℂ := fun i j ↦
    edgeContribution n m (pixelGridVertex Nx Ny i j) (pixelGridVertex Nx Ny i (j + 1))
  have hrect : ∀ (i : Fin Nx) (j : Fin Ny),
      rectEdgeContributionSum n m
        (pixelXCoord Nx Ny i) (pixelXCoord Nx Ny (i + 1))
        (pixelYCoord Nx Ny j) (pixelYCoord Nx Ny (j + 1)) =
      (H i j - H i (j + 1)) + (V (i + 1) j - V i j) := by
    intro i j
    rw [rectEdgeContributionSum_def]
    change edgeContribution n m (pixelGridVertex Nx Ny i j) (pixelGridVertex Nx Ny (i + 1) j) +
      edgeContribution n m (pixelGridVertex Nx Ny (i + 1) j)
        (pixelGridVertex Nx Ny (i + 1) (j + 1)) +
      edgeContribution n m (pixelGridVertex Nx Ny (i + 1) (j + 1))
        (pixelGridVertex Nx Ny i (j + 1)) +
      edgeContribution n m (pixelGridVertex Nx Ny i (j + 1)) (pixelGridVertex Nx Ny i j) = _
    rw [edgeContribution_swap n m (pixelGridVertex Nx Ny i (j + 1))
          (pixelGridVertex Nx Ny (i + 1) (j + 1)),
        edgeContribution_swap n m (pixelGridVertex Nx Ny i j)
          (pixelGridVertex Nx Ny i (j + 1))]
    dsimp [H, V]
    ring
  simp_rw [hrect, mul_add, Finset.sum_add_distrib]
  have hhoriz :
      (∑ i : Fin Nx, ∑ j : Fin (Ny + 1),
        rasterHorizEdgeDelta Nx Ny I i j * H i j) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, I i j * (H i j - H i (j + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [rasterHorizEdgeDelta]
    have hfin_r :
        (∑ j : Fin Ny, I i j * (H i j - H i (j + 1))) =
          ∑ j ∈ Finset.range Ny,
            pixelIntensityPad Nx Ny I (i + 1) (j + 1) * (H i j - H i (j + 1)) := by
      have hcast :
          (∑ j : Fin Ny, I i j * (H i j - H i (j + 1))) =
            ∑ j : Fin Ny,
              (if hj : (j : ℕ) < Ny then I i ⟨j, hj⟩ else 0) * (H i j - H i (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [j.isLt]
      rw [hcast, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        (if hj : j < Ny then I i ⟨j, hj⟩ else 0) * (H i j - H i (j + 1)))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < Ny := Finset.mem_range.mp hj
      have hi_le : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ Nx := ⟨by omega, i.isLt⟩
      have hj_le : 1 ≤ j + 1 ∧ j + 1 ≤ Ny := ⟨by omega, hj_lt⟩
      simp [pixelIntensityPad, hi_le, hj_le, hj_lt]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (pixelIntensityPad Nx Ny I (i + 1) (j + 1) -
          pixelIntensityPad Nx Ny I (i + 1) j) * H i j), hfin_r]
    have hf0 : pixelIntensityPad Nx Ny I (i + 1) 0 = 0 := by simp [pixelIntensityPad]
    have hfN : pixelIntensityPad Nx Ny I (i + 1) (Ny + 1) = 0 := by
      simp [pixelIntensityPad, show ¬ (Ny + 1 ≤ Ny) by omega]
    rw [← telescope_sub_edge (N := Ny) (g := H i) hf0 hfN]
  have hvert :
      (∑ i : Fin (Nx + 1), ∑ j : Fin Ny,
        rasterVertEdgeDelta Nx Ny I i j * V i j) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, I i j * (V (i + 1) j - V i j) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin Nx))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [rasterVertEdgeDelta]
    have hfin_r :
        (∑ i : Fin Nx, I i j * (V (i + 1) j - V i j)) =
          ∑ i ∈ Finset.range Nx,
            pixelIntensityPad Nx Ny I (i + 1) (j + 1) * (V (i + 1) j - V i j) := by
      have hcast :
          (∑ i : Fin Nx, I i j * (V (i + 1) j - V i j)) =
            ∑ i : Fin Nx,
              (if hi : (i : ℕ) < Nx then I ⟨i, hi⟩ j else 0) * (V (i + 1) j - V i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [i.isLt]
      rw [hcast, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
        (if hi : i < Nx then I ⟨i, hi⟩ j else 0) * (V (i + 1) j - V i j))]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < Nx := Finset.mem_range.mp hi
      have hi_le : 1 ≤ i + 1 ∧ i + 1 ≤ Nx := ⟨by omega, hi_lt⟩
      have hj_le : 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ Ny := ⟨by omega, j.isLt⟩
      simp [pixelIntensityPad, hi_le, hj_le, hi_lt]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (pixelIntensityPad Nx Ny I i (j + 1) -
          pixelIntensityPad Nx Ny I (i + 1) (j + 1)) * V i j), hfin_r]
    have hf0 : pixelIntensityPad Nx Ny I 0 (j + 1) = 0 := by simp [pixelIntensityPad]
    have hfN : pixelIntensityPad Nx Ny I (Nx + 1) (j + 1) = 0 := by
      simp [pixelIntensityPad, show ¬ (Nx + 1 ≤ Nx) by omega]
    rw [← telescope_edge_sub (N := Nx) (g := fun i ↦ V i j) hf0 hfN]
  rw [hhoriz, hvert]

/-- **Dyadic Algorithm 1 exactness**: for every dyadic Clenshaw–Curtis level $N_c = 2^k \ge n$,
Algorithm 1 evaluates the exact Zernike moment of the raster image without discretization error. -/
theorem algo1_raster_exactness_dyadic {n k : ℕ} (hN : n ≤ 2 ^ k) (m : ℤ)
    {Nx Ny : ℕ} (I : Fin Nx → Fin Ny → ℂ) :
    (∑ i : Fin Nx, ∑ j : Fin (Ny + 1),
      rasterHorizEdgeDelta Nx Ny I i j *
        (((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
          Polynomial.Chebyshev.clenshawCurtisQuadratureE (2 ^ k)
            (fun t : ℝ ↦ (edgeIntegrandPoly n m (pixelGridVertex Nx Ny i j)
              (pixelGridVertex Nx Ny (i + 1) j)).eval (t : ℂ)))) +
    (∑ i : Fin (Nx + 1), ∑ j : Fin Ny,
      rasterVertEdgeDelta Nx Ny I i j *
        (((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
          Polynomial.Chebyshev.clenshawCurtisQuadratureE (2 ^ k)
            (fun t : ℝ ↦ (edgeIntegrandPoly n m (pixelGridVertex Nx Ny i j)
              (pixelGridVertex Nx Ny i (j + 1))).eval (t : ℂ)))) =
      Zernike.moment n m (rasterField Nx Ny I) :=
  algo1_raster_exactness hN m I

/-- **Signed triangle decomposition around the origin** (`Figures/ShapeZM.pdf`, Panel B,
`Zernike2D.tex:355-360`): for arbitrary vertices $A, B, C \in \mathbb{C}$ (even when the triangle
$\triangle ABC$ does not contain the origin), the origin-referenced signed decomposition
$Z_n^m(OAB) + Z_n^m(OBC) - Z_n^m(OAC)$ equals the counterclockwise boundary edge sum around
$(A, B, C)$ and computes
$\mathrm{sign}(\det(B - A, C - A)) \int_{\triangle ABC} \overline{Z_n^m(z)}\,dz$. -/
theorem triangle_edgeContribution_add_sub (n : ℕ) (m : ℤ) (A B C : ℂ) :
    edgeContribution n m A B + edgeContribution n m B C - edgeContribution n m A C =
      edgeContribution n m A B + edgeContribution n m B C + edgeContribution n m C A ∧
    edgeContribution n m A B + edgeContribution n m B C - edgeContribution n m A C =
      ((Real.sign (TauCeti.Green.triangleDet A B C) : ℝ) : ℂ) *
        ∫ z in convexHull ℝ ({A, B, C} : Set ℂ), starRingEnd ℂ (Zernike.basis n m z) := by
  have hswap : edgeContribution n m A B + edgeContribution n m B C - edgeContribution n m A C =
      edgeContribution n m A B + edgeContribution n m B C + edgeContribution n m C A := by
    rw [edgeContribution_swap n m C A, sub_neg_eq_add]
  refine ⟨hswap, ?_⟩
  have htri_re := TauCeti.Green.green_triangle A B C isOpen_univ (Set.subset_univ _)
    ((contDiff_zernikeGreenFormP n m).of_le (by simp)).contDiffOn
    ((contDiff_zernikeGreenFormQ n m).of_le (by simp)).contDiffOn
  have htri_im := TauCeti.Green.green_triangle A B C isOpen_univ (Set.subset_univ _)
    ((contDiff_zernikeGreenFormPIm n m).of_le (by simp)).contDiffOn
    ((contDiff_zernikeGreenFormQIm n m).of_le (by simp)).contDiffOn
  have hre := htri_re.2
  rw [curveIntegral_zernikeGreenForm_segment_eq, curveIntegral_zernikeGreenForm_segment_eq,
    curveIntegral_zernikeGreenForm_segment_eq] at hre
  have him := htri_im.2
  rw [curveIntegral_zernikeGreenFormIm_segment_eq, curveIntegral_zernikeGreenFormIm_segment_eq,
    curveIntegral_zernikeGreenFormIm_segment_eq] at him
  simp_rw [curl_zernikeGreenForm_eq] at hre
  simp_rw [curl_zernikeGreenFormIm_eq] at him
  have hint : IntegrableOn (fun z : ℂ ↦ starRingEnd ℂ (Zernike.basis n m z))
      (convexHull ℝ ({A, B, C} : Set ℂ)) :=
    (Complex.conjCLE.continuous.comp
      (Zernike.continuous_basis n m)).continuousOn.integrableOn_compact
      (({A, B, C} : Set ℂ).toFinite.isCompact_convexHull ℝ)
  apply Complex.ext
  · rw [Complex.sub_re, Complex.add_re, hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    change (Real.sign (triangleDet A B C) : ℝ) *
        ∫ z in convexHull ℝ ({A, B, C} : Set ℂ), (starRingEnd ℂ (Zernike.basis n m z)).re =
      (Real.sign (triangleDet A B C) : ℝ) *
        Complex.reCLM (∫ z in convexHull ℝ ({A, B, C} : Set ℂ),
          starRingEnd ℂ (Zernike.basis n m z))
    rw [← Complex.reCLM.integral_comp_comm hint]
    rfl
  · rw [Complex.sub_im, Complex.add_im, him, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    change (Real.sign (triangleDet A B C) : ℝ) *
        ∫ z in convexHull ℝ ({A, B, C} : Set ℂ), (starRingEnd ℂ (Zernike.basis n m z)).im =
      (Real.sign (triangleDet A B C) : ℝ) *
        Complex.imCLM (∫ z in convexHull ℝ ({A, B, C} : Set ℂ),
          starRingEnd ℂ (Zernike.basis n m z))
    rw [← Complex.imCLM.integral_comp_comm hint]
    rfl

end Papers.arxiv_2607_11158
