module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Miao, Changjian Xie, "Efficient
   Hermitian and skew-Hermitian splitting methods for linear systems in micromagnetic
   simulations", arXiv:2608.24576 (v1), https://arxiv.org/abs/2608.24576v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Taylor
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Fourth-Order Finite Differences and Discrete Neumann Laplacians

Fourth-order centered finite-difference stencils (`O(h^4)` consistency), third-order homogeneous
Neumann ghost-cell extrapolation at both boundaries, 1D/3D fourth-order discrete Neumann Laplacian
matrices, discrete gradient norms, and the continuous 3D fourth-order spatial Laplacian from
Section 2.1 of `arXiv:2608.24576 (v1)` (note: line 267 of the preprint prints $f_{i-1,j,k,k}$
for $f_{i-1,j,k}$). Verified under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2608_24576
open scoped Matrix Topology

/-- Second-order centered first-difference operator `\tilde{D}_x` on a 1D grid sequence. -/
noncomputable def centeredDiff1Seq (h : ℝ) (g : ℤ → ℝ) (i : ℤ) : ℝ :=
  (g (i + 1) - g (i - 1)) / (2 * h)
theorem centeredDiff1Seq_def (h : ℝ) (g : ℤ → ℝ) :
    centeredDiff1Seq h g = fun i ↦ (g (i + 1) - g (i - 1)) / (2 * h) := by rfl
@[simp, grind =] theorem centeredDiff1Seq_apply (h : ℝ) (g : ℤ → ℝ) (i : ℤ) :
    centeredDiff1Seq h g i = (g (i + 1) - g (i - 1)) / (2 * h) := by rfl
/-- Second-order centered second-difference operator `D_x^2` on a 1D grid sequence. -/
noncomputable def centeredDiff2Seq (h : ℝ) (g : ℤ → ℝ) (i : ℤ) : ℝ :=
  (g (i + 1) - 2 * g i + g (i - 1)) / (h ^ 2)
theorem centeredDiff2Seq_def (h : ℝ) (g : ℤ → ℝ) :
    centeredDiff2Seq h g = fun i ↦ (g (i + 1) - 2 * g i + g (i - 1)) / (h ^ 2) := by rfl
@[simp, grind =] theorem centeredDiff2Seq_apply (h : ℝ) (g : ℤ → ℝ) (i : ℤ) :
    centeredDiff2Seq h g i = (g (i + 1) - 2 * g i + g (i - 1)) / (h ^ 2) := by rfl
/-- Fourth-order first-derivative stencil `\mathcal{D}_{x,(4)}^1` on a 1D grid sequence. -/
noncomputable def fourthOrderDiff1Seq (h : ℝ) (g : ℤ → ℝ) (i : ℤ) : ℝ :=
  centeredDiff1Seq h (fun j ↦ g j - (h ^ 2 / 6) * centeredDiff2Seq h g j) i
theorem fourthOrderDiff1Seq_def (h : ℝ) (g : ℤ → ℝ) : fourthOrderDiff1Seq h g =
    centeredDiff1Seq h (fun j ↦ g j - (h ^ 2 / 6) * centeredDiff2Seq h g j) := by rfl
@[simp, grind =] theorem fourthOrderDiff1Seq_apply (h g i) : fourthOrderDiff1Seq h g i =
    centeredDiff1Seq h (fun j ↦ g j - (h ^ 2 / 6) * centeredDiff2Seq h g j) i := by rfl
/-- Fourth-order second-derivative stencil `\mathcal{D}_{x,(4)}^2` on a 1D grid sequence. -/
noncomputable def fourthOrderDiff2Seq (h : ℝ) (g : ℤ → ℝ) (i : ℤ) : ℝ :=
  centeredDiff2Seq h (fun j ↦ g j - (h ^ 2 / 12) * centeredDiff2Seq h g j) i
theorem fourthOrderDiff2Seq_def (h : ℝ) (g : ℤ → ℝ) : fourthOrderDiff2Seq h g =
    centeredDiff2Seq h (fun j ↦ g j - (h ^ 2 / 12) * centeredDiff2Seq h g j) := by rfl
@[simp, grind =] theorem fourthOrderDiff2Seq_apply (h g i) : fourthOrderDiff2Seq h g i =
    centeredDiff2Seq h (fun j ↦ g j - (h ^ 2 / 12) * centeredDiff2Seq h g j) i := by rfl
/-- **Five-point stencil expansion for `\mathcal{D}_{x,(4)}^1`** when `h ≠ 0`. -/
theorem fourthOrderDiff1Seq_eq_stencil {h : ℝ} (hh : h ≠ 0) (g : ℤ → ℝ) (i : ℤ) :
    fourthOrderDiff1Seq h g i =
      (g (i - 2) - 8 * g (i - 1) + 8 * g (i + 1) - g (i + 2)) / (12 * h) := by
  simp only [fourthOrderDiff1Seq_apply, centeredDiff1Seq_apply, centeredDiff2Seq_apply]
  rw [show i + 1 + 1 = i + 2 by omega, show i + 1 - 1 = i by omega,
    show i - 1 + 1 = i by omega, show i - 1 - 1 = i - 2 by omega]; field_simp [hh]; ring
/-- **Five-point stencil expansion for `\mathcal{D}_{x,(4)}^2`** when `h ≠ 0`. -/
theorem fourthOrderDiff2Seq_eq_stencil {h : ℝ} (hh : h ≠ 0) (g : ℤ → ℝ) (i : ℤ) :
    fourthOrderDiff2Seq h g i =
      (-g (i - 2) + 16 * g (i - 1) - 30 * g i + 16 * g (i + 1) - g (i + 2)) / (12 * h ^ 2) := by
  simp only [fourthOrderDiff2Seq_apply, centeredDiff2Seq_apply]
  rw [show i + 1 + 1 = i + 2 by omega, show i + 1 - 1 = i by omega,
    show i - 1 + 1 = i by omega, show i - 1 - 1 = i - 2 by omega]; field_simp [hh]; ring
/-- Continuous-function fourth-order first-derivative five-point stencil operator. -/
noncomputable def fourthOrderDiff1Cont (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (u (x - 2 * h) - 8 * u (x - h) + 8 * u (x + h) - u (x + 2 * h)) / (12 * h)
theorem fourthOrderDiff1Cont_def (h : ℝ) (u : ℝ → ℝ) : fourthOrderDiff1Cont h u = fun x ↦
    (u (x - 2 * h) - 8 * u (x - h) + 8 * u (x + h) - u (x + 2 * h)) / (12 * h) := by rfl
@[simp, grind =] theorem fourthOrderDiff1Cont_apply (h u x) : fourthOrderDiff1Cont h u x =
    (u (x - 2 * h) - 8 * u (x - h) + 8 * u (x + h) - u (x + 2 * h)) / (12 * h) := by rfl
/-- Continuous-function fourth-order second-derivative five-point stencil operator. -/
noncomputable def fourthOrderDiff2Cont (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-u (x - 2 * h) + 16 * u (x - h) - 30 * u x + 16 * u (x + h) - u (x + 2 * h)) / (12 * h ^ 2)
theorem fourthOrderDiff2Cont_def (h : ℝ) (u : ℝ → ℝ) : fourthOrderDiff2Cont h u = fun x ↦
    (-u (x - 2 * h) + 16 * u (x - h) - 30 * u x + 16 * u (x + h) -
      u (x + 2 * h)) / (12 * h ^ 2) := by rfl
@[simp, grind =] theorem fourthOrderDiff2Cont_apply (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fourthOrderDiff2Cont h u x = (-u (x - 2 * h) + 16 * u (x - h) - 30 * u x +
      16 * u (x + h) - u (x + 2 * h)) / (12 * h ^ 2) := by rfl
/-- Bridge from `fourthOrderDiff2Cont` to `NumericalAnalysis.truncatedArsinhLaplacian1D 2`. -/
theorem fourthOrderDiff2Cont_eq_truncatedArsinhLaplacian1D {h : ℝ} (hh : h ≠ 0)
    (u : ℝ → ℝ) (x : ℝ) :
    fourthOrderDiff2Cont h u x = NumericalAnalysis.truncatedArsinhLaplacian1D 2 h u x := by
  rw [NumericalAnalysis.truncatedArsinhLaplacian1D_def,
    show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton, NumericalAnalysis.arsinhHalfSqCoeff_one,
    NumericalAnalysis.arsinhHalfSqCoeff_two, NumericalAnalysis.evenCenteredDiff_one,
    NumericalAnalysis.evenCenteredDiff_two, fourthOrderDiff2Cont_apply]
  simp only [nsmul_eq_mul, zsmul_eq_mul, Nat.cast_ofNat, Int.cast_ofNat, zpow_neg, zpow_ofNat]
  field_simp [hh]; ring
/-- **Fourth-order $O(h^4)$ consistency of `fourthOrderDiff2Cont`** for $C^6$ functions. -/
theorem fourthOrderDiff2Cont_sub_iteratedDeriv_two_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 6 u)
    (x : ℝ) : (fun h ↦ fourthOrderDiff2Cont h u x - iteratedDeriv 2 u x) =O[𝓝[≠] 0] (· ^ 4) :=
  (NumericalAnalysis.truncatedArsinhLaplacian1D_sub_deriv2_isBigO (p := 2) (by omega) hu x).congr'
    (by filter_upwards [self_mem_nhdsWithin] with h hh
        rw [fourthOrderDiff2Cont_eq_truncatedArsinhLaplacian1D hh]) .rfl
/-- **Fourth-order $O(h^4)$ consistency of `fourthOrderDiff1Cont`** for $C^5$ functions. -/
theorem fourthOrderDiff1Cont_sub_deriv_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (x : ℝ) :
    (fun h ↦ fourthOrderDiff1Cont h u x - deriv u x) =O[𝓝[≠] 0] (fun h ↦ h ^ 4) := by
  refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h⁻¹) (𝓝[≠] 0)).mul
    ((((NumericalAnalysis.oddAvgDiff_taylor_isBigO hu x).sub
      ((NumericalAnalysis.oddMixedCenteredDiff_one_taylor_isBigO hu x).const_mul_left
        (1 / 6 : ℝ))).congr_left fun h ↦ by rw [iteratedDeriv_one]).mono
      nhdsWithin_le_nhds)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [NumericalAnalysis.oddAvgDiff_def, NumericalAnalysis.oddMixedCenteredDiff_one,
      fourthOrderDiff1Cont_apply, smul_eq_mul]
    simp only [zsmul_eq_mul, Int.cast_ofNat]; field_simp [hh]; ring
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [show h ^ 5 = h * h ^ 4 by ring, inv_mul_cancel_left₀ hh]
/-- Continuous `d`-dimensional fourth-order spatial Laplacian `\Delta_h` on vector fields. -/
noncomputable def fourthOrderSpatialLaplacianCont {d : ℕ} (h : ℝ)
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin 3) :=
  ∑ r : Fin d, WithLp.toLp 2 fun a : Fin 3 ↦
    fourthOrderDiff2Cont h (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1) a) 0
theorem fourthOrderSpatialLaplacianCont_def {d : ℕ} (h : ℝ)
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    fourthOrderSpatialLaplacianCont h m = fun x ↦ ∑ r : Fin d, WithLp.toLp 2 fun a : Fin 3 ↦
      fourthOrderDiff2Cont h (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1) a) 0 := by rfl
@[simp, grind =] theorem fourthOrderSpatialLaplacianCont_apply {d : ℕ} (h : ℝ)
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin d)) :
    fourthOrderSpatialLaplacianCont h m x = ∑ r : Fin d, WithLp.toLp 2 fun a : Fin 3 ↦
      fourthOrderDiff2Cont h (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1) a) 0 := by rfl
/-- **Fourth-order $O(h^4)$ consistency of `fourthOrderSpatialLaplacianCont`** for $C^6$ fields. -/
theorem fourthOrderSpatialLaplacianCont_sub_isBigO {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} (hm : ContDiff ℝ 6 m)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fun h : ℝ ↦ fourthOrderSpatialLaplacianCont h m x -
      ∑ r : Fin d, iteratedDeriv 2 (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1)) 0)
      =O[𝓝[≠] 0] (· ^ 4) := by
  have hcoord : ∀ (r : Fin d) (a : Fin 3),
      (fun h : ℝ ↦ fourthOrderDiff2Cont h (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1) a) 0 -
        iteratedDeriv 2 (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1)) 0 a)
        =O[𝓝[≠] 0] (· ^ 4) := fun r a ↦ by
    set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ m (x + s • EuclideanSpace.single r 1)
    have hγ : ContDiff ℝ 6 γ := hm.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hγ2 : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) γ := hγ.of_le (by decide)
    rw [show (((1 : ℕ) + 1 : ℕ) : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl,
      contDiff_succ_iff_deriv] at hγ2
    have hproj : ContDiff ℝ 6 (fun s : ℝ ↦ γ s a) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).contDiff.comp hγ
    have hderiv1 : ∀ s : ℝ, deriv (fun t : ℝ ↦ γ t a) s = (deriv γ s) a := fun s ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).hasFDerivAt.comp_hasDerivAt s
        (hγ2.1 s).hasDerivAt).deriv
    have hderiv2 : iteratedDeriv 2 (fun s : ℝ ↦ γ s a) 0 = (iteratedDeriv 2 γ 0) a := by
      have hγ' : Differentiable ℝ (deriv γ) := hγ2.2.2.differentiable (by decide)
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun s : ℝ ↦ γ s a) = fun s : ℝ ↦ (deriv γ s) a from funext hderiv1]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).hasFDerivAt.comp_hasDerivAt 0
        (hγ' 0).hasDerivAt).deriv
    simpa [γ, hderiv2] using fourthOrderDiff2Cont_sub_iteratedDeriv_two_isBigO hproj 0
  have hterm : ∀ r : Fin d, (fun h : ℝ ↦
      (WithLp.toLp 2 fun a : Fin 3 ↦
        fourthOrderDiff2Cont h (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1) a) 0) -
      iteratedDeriv 2 (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1)) 0)
      =O[𝓝[≠] 0] (· ^ 4) := fun r ↦ by
    have hsum : (fun h : ℝ ↦ ∑ a ∈ (Finset.univ : Finset (Fin 3)), ‖fourthOrderDiff2Cont h
        (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1) a) 0 -
        iteratedDeriv 2 (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1)) 0 a‖)
        =O[𝓝[≠] 0] (· ^ 4) :=
      (Asymptotics.IsBigO.sum (s := (Finset.univ : Finset (Fin 3))) fun a _ ↦
        (hcoord r a).norm_left).congr_left fun h ↦ by simp only [Finset.sum_apply]
    rcases hsum.bound with ⟨c, hc⟩
    refine Asymptotics.IsBigO.of_bound c (hc.mono fun h hh ↦ ?_)
    have hle : ‖(WithLp.toLp 2 fun a : Fin 3 ↦
        fourthOrderDiff2Cont h (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1) a) 0) -
        iteratedDeriv 2 (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1)) 0‖ ≤
        ∑ a ∈ (Finset.univ : Finset (Fin 3)), ‖fourthOrderDiff2Cont h
          (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1) a) 0 -
          iteratedDeriv 2 (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1)) 0 a‖ := by
      have hsub : ∀ a : Fin 3, ((WithLp.toLp 2 fun a : Fin 3 ↦
          fourthOrderDiff2Cont h (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1) a) 0) -
          iteratedDeriv 2 (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1)) 0).ofLp a =
          fourthOrderDiff2Cont h (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1) a) 0 -
          iteratedDeriv 2 (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1)) 0 a := fun a ↦ rfl
      rw [PiLp.norm_eq_of_L2]; simp_rw [hsub, Real.norm_eq_abs]
      exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _⟩
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hh
    exact hle.trans hh
  exact (Asymptotics.IsBigO.sum (s := (Finset.univ : Finset (Fin d))) fun r _ ↦
    hterm r).congr_left fun h ↦ by
    rw [fourthOrderSpatialLaplacianCont_apply, Finset.sum_apply, Finset.sum_sub_distrib]
/-- Third-order homogeneous Neumann ghost-cell extension of `v : Fin N → ℝ` to `ℤ`. -/
def neumannGhostExtend (N : ℕ) (v : Fin N → ℝ) (i : ℤ) : ℝ :=
  if h0 : 0 ≤ i ∧ i < (N : ℤ) then v ⟨i.toNat, by omega⟩
  else if h1 : i = -1 ∧ 1 ≤ N then v ⟨0, by omega⟩
  else if h2 : i = -2 ∧ 2 ≤ N then v ⟨1, by omega⟩
  else if h3 : i = (N : ℤ) ∧ 1 ≤ N then v ⟨N - 1, by omega⟩
  else if h4 : i = (N : ℤ) + 1 ∧ 2 ≤ N then v ⟨N - 2, by omega⟩ else 0
theorem neumannGhostExtend_def (N v i) : neumannGhostExtend N v i =
    if h0 : 0 ≤ i ∧ i < (N : ℤ) then v ⟨i.toNat, by omega⟩
    else if h1 : i = -1 ∧ 1 ≤ N then v ⟨0, by omega⟩
    else if h2 : i = -2 ∧ 2 ≤ N then v ⟨1, by omega⟩
    else if h3 : i = (N : ℤ) ∧ 1 ≤ N then v ⟨N - 1, by omega⟩
    else if h4 : i = (N : ℤ) + 1 ∧ 2 ≤ N then v ⟨N - 2, by omega⟩ else 0 := by rfl
@[simp] theorem neumannGhostExtend_coe (N : ℕ) (v : Fin N → ℝ) (i : Fin N) :
    neumannGhostExtend N v (i : ℤ) = v i := by
  rw [neumannGhostExtend_def,
    dite_eq_left_of_eq_true (eq_true ⟨Int.natCast_nonneg i.1, Int.ofNat_lt.mpr i.2⟩)]; congr 1
@[simp] theorem neumannGhostExtend_neg_one {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) :
    neumannGhostExtend N v (-1) = v ⟨0, by omega⟩ := by
  rw [neumannGhostExtend_def]; split_ifs <;> first | rfl | omega
@[simp] theorem neumannGhostExtend_neg_two {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) :
    neumannGhostExtend N v (-2) = v ⟨1, by omega⟩ := by
  rw [neumannGhostExtend_def]; split_ifs <;> first | rfl | omega
@[simp] theorem neumannGhostExtend_natCast {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) :
    neumannGhostExtend N v (N : ℤ) = v ⟨N - 1, by omega⟩ := by
  rw [neumannGhostExtend_def, dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true ⟨rfl, hN⟩)]
@[simp] theorem neumannGhostExtend_natCast_add_one {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) :
    neumannGhostExtend N v ((N : ℤ) + 1) = v ⟨N - 2, by omega⟩ := by
  rw [neumannGhostExtend_def]; split_ifs <;> first | rfl | (exfalso; omega)
/-- **Third-order boundary extrapolation accuracy** (`O(h^3)`) at `0` when `u'(0) = 0`. -/
theorem neumannGhostExtend_even_sub_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hderiv : deriv u 0 = 0) (c : ℝ) :
    (fun h : ℝ ↦ u (c * h) - u (-c * h)) =O[𝓝 0] (· ^ 3) := by
  have htay : (fun y : ℝ ↦ u y - taylorWithinEval u 2 Set.univ 0 y) =O[𝓝 0]
      (fun y : ℝ ↦ (y - 0) ^ 3) :=
    ((taylor_isLittleO_univ (x₀ := 0) (n := 3) hu).isBigO.add
      ((Asymptotics.isBigO_refl (fun y : ℝ ↦ (y - 0) ^ 3) (𝓝 (0 : ℝ))).const_mul_left
        ((Nat.factorial 3 : ℝ)⁻¹ * iteratedDerivWithin 3 u Set.univ 0))).congr_left
      fun y ↦ by rw [taylorWithinEval_succ, smul_eq_mul]; ring
  have hcomp : ∀ a : ℝ, (fun h : ℝ ↦ u (a * h) - taylorWithinEval u 2 Set.univ 0 (a * h)) =O[𝓝 0]
      (· ^ 3) := fun a ↦
    (htay.comp_tendsto (by simpa using (continuous_id.const_mul a).tendsto 0)).trans
      (((Asymptotics.isBigO_refl (· ^ 3) (𝓝 (0 : ℝ))).const_mul_left (a ^ 3)).congr_left
        fun h ↦ by dsimp; ring)
  exact ((hcomp c).sub (hcomp (-c))).congr_left fun h ↦ by
    simp only [taylor_within_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, sub_zero, iteratedDerivWithin_univ, iteratedDeriv_one, hderiv, smul_eq_mul]; ring
/-- **Third-order right-boundary extrapolation accuracy** (`O(h^3)`) at `L` when `u'(L) = 0`. -/
theorem neumannGhostExtend_right_even_sub_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    {L : ℝ} (hderiv : deriv u L = 0) (c : ℝ) :
    (fun h : ℝ ↦ u (L + c * h) - u (L - c * h)) =O[𝓝 0] (· ^ 3) := by
  have hv : ContDiff ℝ 3 (fun t : ℝ ↦ u (L + t)) :=
    hu.comp (contDiff_const.add contDiff_id)
  have hdv : deriv (fun t : ℝ ↦ u (L + t)) 0 = 0 := by
    rw [deriv_comp_const_add, add_zero, hderiv]
  simpa [sub_eq_add_neg, neg_mul] using neumannGhostExtend_even_sub_isBigO hv hdv c
/-- 1D fourth-order discrete Neumann Laplacian `-(h ^ 2)⁻¹ • (L_N + (1 / 12) • L_N ^ 2)`. -/
noncomputable def fourthOrderNeumannLaplacian1D (N : ℕ) (h : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  -(h ^ 2)⁻¹ • (Matrix.neumannLaplacian1D N + (1 / 12 : ℝ) • (Matrix.neumannLaplacian1D N) ^ 2)
theorem fourthOrderNeumannLaplacian1D_def (N h) : fourthOrderNeumannLaplacian1D N h =
    -(h ^ 2)⁻¹ • (Matrix.neumannLaplacian1D N +
      (1 / 12 : ℝ) • (Matrix.neumannLaplacian1D N) ^ 2) := by rfl
@[simp, grind =] theorem fourthOrderNeumannLaplacian1D_apply (N h i j) :
    fourthOrderNeumannLaplacian1D N h i j = -(h ^ 2)⁻¹ * (Matrix.neumannLaplacian1D N i j +
      (1 / 12 : ℝ) * ((Matrix.neumannLaplacian1D N) ^ 2) i j) := by
  simp [fourthOrderNeumannLaplacian1D_def]
private lemma neumannLaplacian1D_mulVec_apply_explicit {N : ℕ} (hN : 2 ≤ N)
    (v : Fin N → ℝ) (i : Fin N) : (Matrix.neumannLaplacian1D N *ᵥ v) i =
      2 * v i - (if h1 : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else v ⟨0, by omega⟩) -
        (if h2 : i.1 + 1 < N then v ⟨i.1 + 1, by omega⟩ else v ⟨N - 1, by omega⟩) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.neumannLaplacian1D_apply]
  have hpt : ∀ j : Fin N, (if i.1 = j.1 then
        if N ≤ 1 then (0 : ℝ) else if i.1 = 0 ∨ i.1 + 1 = N then 1 else 2
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0) * v j =
      (if j = i then (if i.1 = 0 ∨ i.1 + 1 = N then 1 else 2) * v i else 0) -
      (if j = ⟨i.1 - 1, by omega⟩ then if 0 < i.1 then v j else 0 else 0) -
      (if h2 : i.1 + 1 < N then if j = ⟨i.1 + 1, h2⟩ then v j else 0 else 0) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [Fin.ext_iff]; split_ifs <;> first | omega | ring
    · simp only [Fin.ext_iff] at hji ⊢; split_ifs <;> first | omega | ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h1 : 0 < i.1 <;> by_cases h2 : i.1 + 1 < N
  · simp [h1, h2, show ¬(i.1 = 0 ∨ i.1 + 1 = N) by omega]
  · have : v i = v ⟨N - 1, by omega⟩ := congrArg v (Fin.ext (by have := i.2; dsimp; omega))
    simp [h1, h2, show i.1 = 0 ∨ i.1 + 1 = N by omega]; linarith
  · have : v i = v ⟨0, by omega⟩ := congrArg v (Fin.ext (by dsimp; omega))
    simp [h1, h2, show i.1 = 0 ∨ i.1 + 1 = N by omega]; linarith
  · omega
theorem centeredDiff2Seq_neumannGhostExtend_coe {N : ℕ} (hN : 2 ≤ N) (h : ℝ)
    (v : Fin N → ℝ) (i : Fin N) : centeredDiff2Seq h (neumannGhostExtend N v) (i : ℤ) =
      -(h ^ 2)⁻¹ * (Matrix.neumannLaplacian1D N *ᵥ v) i := by
  rw [centeredDiff2Seq_apply, neumannGhostExtend_coe, neumannLaplacian1D_mulVec_apply_explicit hN]
  have := i.2; split_ifs with h1 h2
  · rw [show ((i : ℤ) - 1) = ((⟨i.1 - 1, by omega⟩ : Fin N) : ℤ) by simp; omega,
      show ((i : ℤ) + 1) = ((⟨i.1 + 1, by omega⟩ : Fin N) : ℤ) by simp, neumannGhostExtend_coe,
      neumannGhostExtend_coe, div_eq_mul_inv]; ring
  · rw [show ((i : ℤ) - 1) = ((⟨i.1 - 1, by omega⟩ : Fin N) : ℤ) by simp; omega,
      show (i : ℤ) + 1 = (N : ℤ) by omega, neumannGhostExtend_coe,
      neumannGhostExtend_natCast (by omega), div_eq_mul_inv]; ring
  · rw [show (i : ℤ) - 1 = -1 by omega, show ((i : ℤ) + 1) = ((⟨i.1 + 1, by omega⟩ : Fin N) : ℤ)
      by simp, neumannGhostExtend_neg_one (by omega), neumannGhostExtend_coe, div_eq_mul_inv]; ring
  · omega
private lemma centeredDiff2Seq_neumannGhostExtend_neg_one {N : ℕ} (hN : 2 ≤ N) (h : ℝ)
    (v : Fin N → ℝ) : centeredDiff2Seq h (neumannGhostExtend N v) (-1) =
      centeredDiff2Seq h (neumannGhostExtend N v) 0 := by
  simp only [centeredDiff2Seq_apply]
  rw [show (-1 : ℤ) + 1 = ((⟨0, by omega⟩ : Fin N) : ℤ) by simp, show (-1 : ℤ) - 1 = -2 by omega,
    show (0 : ℤ) + 1 = ((⟨1, by omega⟩ : Fin N) : ℤ) by simp, show (0 : ℤ) - 1 = -1 by omega,
    show (0 : ℤ) = ((⟨0, by omega⟩ : Fin N) : ℤ) by simp, neumannGhostExtend_coe,
    neumannGhostExtend_coe, neumannGhostExtend_neg_one (by omega),
    neumannGhostExtend_neg_two hN]; ring
private lemma centeredDiff2Seq_neumannGhostExtend_natCast {N : ℕ} (hN : 2 ≤ N) (h : ℝ)
    (v : Fin N → ℝ) : centeredDiff2Seq h (neumannGhostExtend N v) (N : ℤ) =
      centeredDiff2Seq h (neumannGhostExtend N v) ((N - 1 : ℕ) : ℤ) := by
  simp only [centeredDiff2Seq_apply]
  rw [show ((N - 1 : ℕ) : ℤ) - 1 = ((⟨N - 2, by omega⟩ : Fin N) : ℤ) by simp; omega,
    show ((N - 1 : ℕ) : ℤ) + 1 = (N : ℤ) by omega,
    show ((N - 1 : ℕ) : ℤ) = ((⟨N - 1, by omega⟩ : Fin N) : ℤ) by simp,
    show (N : ℤ) - 1 = ((⟨N - 1, by omega⟩ : Fin N) : ℤ) by simp; omega,
    neumannGhostExtend_natCast_add_one hN, neumannGhostExtend_natCast (by omega),
    neumannGhostExtend_coe, neumannGhostExtend_coe]; ring
/-- **Matrix-stencil equivalence for the 1D fourth-order homogeneous Neumann Laplacian**. -/
theorem fourthOrderNeumannLaplacian1D_mulVec_eq_fourthOrderDiff2Seq
    {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : h ≠ 0) (v : Fin N → ℝ) (i : Fin N) :
    (fourthOrderNeumannLaplacian1D N h *ᵥ v) i =
      fourthOrderDiff2Seq h (neumannGhostExtend N v) (i : ℤ) := by
  set L := Matrix.neumannLaplacian1D N; set w : Fin N → ℝ := v + (1 / 12 : ℝ) • (L *ᵥ v)
  let g₁ : ℤ → ℝ := fun j ↦
    neumannGhostExtend N v j - (h ^ 2 / 12) * centeredDiff2Seq h (neumannGhostExtend N v) j
  have hcoe : ∀ k : Fin N, g₁ k = w k := fun k ↦ by
    dsimp only [g₁]; rw [neumannGhostExtend_coe, centeredDiff2Seq_neumannGhostExtend_coe hN h v k]
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hh]; ring
  have hagree : ∀ j : ℤ, -1 ≤ j → j ≤ (N : ℤ) → g₁ j = neumannGhostExtend N w j := by
    intro j hj1 hj2; by_cases hj0 : 0 ≤ j
    · by_cases hjN : j < (N : ℤ)
      · rw [show j = ((⟨j.toNat, by omega⟩ : Fin N) : ℤ) by simp; omega,
          neumannGhostExtend_coe]; exact hcoe ⟨j.toNat, by omega⟩
      · rw [show j = (N : ℤ) by omega, neumannGhostExtend_natCast (by omega),
          ← hcoe ⟨N - 1, by omega⟩]
        dsimp only [g₁]
        rw [neumannGhostExtend_natCast (by omega),
          show ((N - 1 : ℕ) : ℤ) = ((⟨N - 1, by omega⟩ : Fin N) : ℤ) from rfl,
          neumannGhostExtend_coe, centeredDiff2Seq_neumannGhostExtend_natCast hN h v]
    · rw [show j = -1 by omega, neumannGhostExtend_neg_one (by omega), ← hcoe ⟨0, by omega⟩]
      dsimp only [g₁]
      rw [neumannGhostExtend_neg_one (by omega),
        show ((0 : ℕ) : ℤ) = ((⟨0, by omega⟩ : Fin N) : ℤ) from rfl,
        neumannGhostExtend_coe, centeredDiff2Seq_neumannGhostExtend_neg_one hN h v]; rfl
  have := i.2; change _ = centeredDiff2Seq h g₁ (i : ℤ)
  rw [centeredDiff2Seq_apply, hagree ((i : ℤ) + 1) (by omega) (by omega),
    hagree (i : ℤ) (by omega) (by omega), hagree ((i : ℤ) - 1) (by omega) (by omega),
    ← centeredDiff2Seq_apply, centeredDiff2Seq_neumannGhostExtend_coe hN h w i]
  simp only [fourthOrderNeumannLaplacian1D_def, L, w, sq, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]
theorem isSymm_fourthOrderNeumannLaplacian1D (N : ℕ) (h : ℝ) :
    (fourthOrderNeumannLaplacian1D N h).IsSymm := by
  have hL := Matrix.isSymm_neumannLaplacian1D N
  rw [fourthOrderNeumannLaplacian1D_def]; exact (hL.add ((by
    rw [Matrix.IsSymm, sq, Matrix.transpose_mul, hL.eq] :
      ((Matrix.neumannLaplacian1D N) ^ 2).IsSymm).smul (1 / 12 : ℝ))).smul (-(h ^ 2)⁻¹)
theorem posSemidef_neg_fourthOrderNeumannLaplacian1D (N : ℕ) (h : ℝ) :
    (-fourthOrderNeumannLaplacian1D N h).PosSemidef := by
  rw [fourthOrderNeumannLaplacian1D_def, neg_smul, neg_neg]
  have hL := Matrix.posSemidef_neumannLaplacian1D N
  exact (hL.add ((hL.pow 2).smul (by positivity))).smul (inv_nonneg.mpr (sq_nonneg h))
theorem fourthOrderNeumannLaplacian1D_mulVec_const_eq_zero (N : ℕ) (h c : ℝ) :
    fourthOrderNeumannLaplacian1D N h *ᵥ Function.const (Fin N) c = 0 := by
  rw [fourthOrderNeumannLaplacian1D_def, sq (Matrix.neumannLaplacian1D N), Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.neumannLaplacian1D_mulVec_const_eq_zero,
    Matrix.mulVec_zero, smul_zero, add_zero, smul_zero]
theorem fourthOrderNeumannLaplacian1D_ne_zero {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : h ≠ 0) :
    fourthOrderNeumannLaplacian1D N h ≠ 0 := fun hzero ↦ by
  let v : Fin N → ℝ := fun i ↦ (i.1 : ℝ)
  have hv_pos : 0 < dotProduct v (Matrix.neumannLaplacian1D N *ᵥ v) := by
    rw [Matrix.dotProduct_neumannLaplacian1D_mulVec]; exact lt_of_lt_of_le (by simp [v])
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin (N - 1))))
  have hv2 : 0 ≤ dotProduct v (((Matrix.neumannLaplacian1D N) ^ 2) *ᵥ v) := by
    simpa using ((Matrix.posSemidef_neumannLaplacian1D N).pow 2).dotProduct_mulVec_nonneg v
  have hquad : dotProduct v ((-fourthOrderNeumannLaplacian1D N h) *ᵥ v) = 0 := by simp [hzero]
  rw [fourthOrderNeumannLaplacian1D_def, neg_smul, neg_neg, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_add, dotProduct_smul] at hquad
  simp only [smul_eq_mul] at hquad
  have hpos : 0 < (h ^ 2)⁻¹ * (dotProduct v (Matrix.neumannLaplacian1D N *ᵥ v) +
      1 / 12 * dotProduct v (((Matrix.neumannLaplacian1D N) ^ 2) *ᵥ v)) :=
    mul_pos (inv_pos.mpr (pow_two_pos_of_ne_zero hh))
      (add_pos_of_pos_of_nonneg hv_pos (mul_nonneg (by norm_num) hv2))
  linarith
theorem fourthOrderNeumannLaplacian1D_diag_neg {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : h ≠ 0)
    (i : Fin N) : fourthOrderNeumannLaplacian1D N h i i < 0 := by
  rw [fourthOrderNeumannLaplacian1D_apply]
  have hL : 0 < Matrix.neumannLaplacian1D N i i := by
    rw [Matrix.neumannLaplacian1D_apply]; split_ifs <;> first | omega | norm_num
  have hL2 : 0 ≤ ((Matrix.neumannLaplacian1D N) ^ 2) i i := by
    rw [sq, Matrix.mul_apply]; exact Finset.sum_nonneg fun j _ ↦ by
      rw [(Matrix.isSymm_neumannLaplacian1D N).apply j i, ← sq]; exact sq_nonneg _
  have hinv : 0 < (h ^ 2)⁻¹ := inv_pos.mpr (pow_two_pos_of_ne_zero hh); nlinarith

/-- Three-dimensional fourth-order discrete Neumann Laplacian on `Fin Nx × Fin Ny × Fin Nz`. -/
noncomputable def fourthOrderNeumannLaplacian3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    Matrix (Fin Nx × Fin Ny × Fin Nz) (Fin Nx × Fin Ny × Fin Nz) ℝ := Matrix.of fun p q ↦
  (if p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 then fourthOrderNeumannLaplacian1D Nx hx p.1 q.1 else 0) +
  (if p.1 = q.1 ∧ p.2.2 = q.2.2 then fourthOrderNeumannLaplacian1D Ny hy p.2.1 q.2.1 else 0) +
  (if p.1 = q.1 ∧ p.2.1 = q.2.1 then fourthOrderNeumannLaplacian1D Nz hz p.2.2 q.2.2 else 0)
theorem fourthOrderNeumannLaplacian3D_def (Nx Ny Nz hx hy hz) :
    fourthOrderNeumannLaplacian3D Nx Ny Nz hx hy hz = Matrix.of fun p q ↦
  (if p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 then fourthOrderNeumannLaplacian1D Nx hx p.1 q.1 else 0) +
  (if p.1 = q.1 ∧ p.2.2 = q.2.2 then fourthOrderNeumannLaplacian1D Ny hy p.2.1 q.2.1 else 0) +
  (if p.1 = q.1 ∧ p.2.1 = q.2.1 then
    fourthOrderNeumannLaplacian1D Nz hz p.2.2 q.2.2 else 0) := by rfl
@[simp, grind =] theorem fourthOrderNeumannLaplacian3D_apply (Nx Ny Nz hx hy hz p q) :
    fourthOrderNeumannLaplacian3D Nx Ny Nz hx hy hz p q =
  (if p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 then fourthOrderNeumannLaplacian1D Nx hx p.1 q.1 else 0) +
  (if p.1 = q.1 ∧ p.2.2 = q.2.2 then fourthOrderNeumannLaplacian1D Ny hy p.2.1 q.2.1 else 0) +
  (if p.1 = q.1 ∧ p.2.1 = q.2.1 then
    fourthOrderNeumannLaplacian1D Nz hz p.2.2 q.2.2 else 0) := by rfl
theorem isSymm_fourthOrderNeumannLaplacian3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    (fourthOrderNeumannLaplacian3D Nx Ny Nz hx hy hz).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, fourthOrderNeumannLaplacian3D_apply,
    (isSymm_fourthOrderNeumannLaplacian1D Nx hx).apply p.1 q.1,
    (isSymm_fourthOrderNeumannLaplacian1D Ny hy).apply p.2.1 q.2.1,
    (isSymm_fourthOrderNeumannLaplacian1D Nz hz).apply p.2.2 q.2.2,
    eq_comm (a := q.1), eq_comm (a := q.2.1), eq_comm (a := q.2.2)]
private lemma sum_ite_eq_two {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a₀ : α) (b₀ : β) (f : α → β → ℝ) :
    (∑ a : α, ∑ b : β, if a₀ = a ∧ b₀ = b then f a b else 0) = f a₀ b₀ := by simp [ite_and]
theorem fourthOrderNeumannLaplacian3D_mulVec_apply (Nx Ny Nz : ℕ) (hx hy hz : ℝ)
    (u : Fin Nx × Fin Ny × Fin Nz → ℝ) (p : Fin Nx × Fin Ny × Fin Nz) :
    (fourthOrderNeumannLaplacian3D Nx Ny Nz hx hy hz *ᵥ u) p =
      (fourthOrderNeumannLaplacian1D Nx hx *ᵥ fun i ↦ u (i, p.2.1, p.2.2)) p.1 +
      (fourthOrderNeumannLaplacian1D Ny hy *ᵥ fun j ↦ u (p.1, j, p.2.2)) p.2.1 +
      (fourthOrderNeumannLaplacian1D Nz hz *ᵥ fun k ↦ u (p.1, p.2.1, k)) p.2.2 := by
  rcases p with ⟨i₀, j₀, k₀⟩; simp only [Matrix.mulVec, dotProduct,
    fourthOrderNeumannLaplacian3D_apply, Fintype.sum_prod_type, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ sum_ite_eq_two j₀ k₀ _)
    (by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ sum_ite_eq_two i₀ k₀ _)) ?_
  rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin Ny))]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ sum_ite_eq_two i₀ j₀ _
/-- **Matrix-stencil equivalence for the 3D fourth-order homogeneous Neumann Laplacian**. -/
theorem fourthOrderNeumannLaplacian3D_mulVec_eq_sum_fourthOrderDiff2Seq {Nx Ny Nz : ℕ}
    (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hNz : 2 ≤ Nz) {hx hy hz : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (hhz : hz ≠ 0) (u : Fin Nx × Fin Ny × Fin Nz → ℝ) (p : Fin Nx × Fin Ny × Fin Nz) :
    (fourthOrderNeumannLaplacian3D Nx Ny Nz hx hy hz *ᵥ u) p =
      fourthOrderDiff2Seq hx (neumannGhostExtend Nx fun i ↦ u (i, p.2.1, p.2.2)) (p.1 : ℤ) +
      fourthOrderDiff2Seq hy (neumannGhostExtend Ny fun j ↦ u (p.1, j, p.2.2)) (p.2.1 : ℤ) +
      fourthOrderDiff2Seq hz (neumannGhostExtend Nz fun k ↦ u (p.1, p.2.1, k)) (p.2.2 : ℤ) := by
  rw [fourthOrderNeumannLaplacian3D_mulVec_apply,
    fourthOrderNeumannLaplacian1D_mulVec_eq_fourthOrderDiff2Seq hNx hhx _ p.1,
    fourthOrderNeumannLaplacian1D_mulVec_eq_fourthOrderDiff2Seq hNy hhy _ p.2.1,
    fourthOrderNeumannLaplacian1D_mulVec_eq_fourthOrderDiff2Seq hNz hhz _ p.2.2]
private lemma posSemidef_fiberDiag {α β : Type*} [Finite α] [Finite β] [DecidableEq β]
    {A : Matrix α α ℝ} (hA : A.PosSemidef) :
    (Matrix.of fun p q : α × β ↦ if p.2 = q.2 then A p.1 q.1 else 0).PosSemidef := by
  cases nonempty_fintype α; cases nonempty_fintype β
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · ext p q; have hH := hA.isHermitian.apply p.1 q.1
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply] at hH ⊢
    by_cases h : p.2 = q.2 <;> simp [h, eq_comm, hH]
  · rw [show star u ⬝ᵥ ((Matrix.of fun p q : α × β ↦
        if p.2 = q.2 then A p.1 q.1 else 0) *ᵥ u) =
        ∑ b : β, star (fun a ↦ u (a, b)) ⬝ᵥ (A *ᵥ fun a ↦ u (a, b)) by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_prod_type, star_trivial,
        ite_mul, zero_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a₁ _ ↦
        by congr 1; rw [Finset.sum_comm]; simp]
    exact Finset.sum_nonneg fun b _ ↦ hA.dotProduct_mulVec_nonneg _
theorem posSemidef_neg_fourthOrderNeumannLaplacian3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    (-fourthOrderNeumannLaplacian3D Nx Ny Nz hx hy hz).PosSemidef := by
  convert (((posSemidef_fiberDiag (β := Fin Ny × Fin Nz)
    (posSemidef_neg_fourthOrderNeumannLaplacian1D Nx hx)).submatrix
      fun p : Fin Nx × Fin Ny × Fin Nz ↦ (p.1, (p.2.1, p.2.2))).add
    ((posSemidef_fiberDiag (β := Fin Nx × Fin Nz)
      (posSemidef_neg_fourthOrderNeumannLaplacian1D Ny hy)).submatrix
        fun p : Fin Nx × Fin Ny × Fin Nz ↦ (p.2.1, (p.1, p.2.2)))).add
    ((posSemidef_fiberDiag (β := Fin Nx × Fin Ny)
      (posSemidef_neg_fourthOrderNeumannLaplacian1D Nz hz)).submatrix
        fun p : Fin Nx × Fin Ny × Fin Nz ↦ (p.2.2, (p.1, p.2.1))) using 1
  ext p q; simp only [Matrix.neg_apply, fourthOrderNeumannLaplacian3D_apply, Matrix.add_apply,
    Matrix.submatrix_apply, Matrix.of_apply, Prod.mk.injEq]; split_ifs <;> ring
theorem fourthOrderNeumannLaplacian3D_ne_zero {Nx Ny Nz : ℕ}
    (hNx : 2 ≤ Nx) (hNy : 1 ≤ Ny) (hNz : 1 ≤ Nz) {hx : ℝ} (hhx : hx ≠ 0) (hy hz : ℝ) :
    fourthOrderNeumannLaplacian3D Nx Ny Nz hx hy hz ≠ 0 := fun h0 ↦
  fourthOrderNeumannLaplacian1D_ne_zero hNx hhx <| Matrix.ext fun i₁ i₂ ↦ by
    have hv := congr_fun (congrArg (fun M ↦
      M *ᵥ fun p : Fin Nx × Fin Ny × Fin Nz ↦ (Pi.single i₂ (1 : ℝ) : Fin Nx → ℝ) p.1) h0)
      (i₁, ⟨0, hNy⟩, ⟨0, hNz⟩)
    rw [fourthOrderNeumannLaplacian3D_mulVec_apply, Matrix.zero_mulVec, Pi.zero_apply,
      show (fun i ↦ (Pi.single i₂ (1 : ℝ) : Fin Nx → ℝ) i) = Pi.single i₂ 1 from rfl,
      Matrix.mulVec_single_one, Matrix.col_apply,
      show (fun _ : Fin Ny ↦ (Pi.single i₂ (1 : ℝ) : Fin Nx → ℝ) i₁) = Function.const _ _ from rfl,
      show (fun _ : Fin Nz ↦ (Pi.single i₂ (1 : ℝ) : Fin Nx → ℝ) i₁) = Function.const _ _ from rfl,
      fourthOrderNeumannLaplacian1D_mulVec_const_eq_zero,
      fourthOrderNeumannLaplacian1D_mulVec_const_eq_zero] at hv
    simpa using hv
theorem fourthOrderNeumannLaplacian3D_diag_neg {Nx Ny Nz : ℕ}
    (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hNz : 2 ≤ Nz)
    {hx hy hz : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0) (hhz : hz ≠ 0)
    (p : Fin Nx × Fin Ny × Fin Nz) : fourthOrderNeumannLaplacian3D Nx Ny Nz hx hy hz p p < 0 := by
  simp only [fourthOrderNeumannLaplacian3D_apply, and_self, ite_true]
  linarith [fourthOrderNeumannLaplacian1D_diag_neg hNx hhx p.1,
    fourthOrderNeumannLaplacian1D_diag_neg hNy hhy p.2.1,
    fourthOrderNeumannLaplacian1D_diag_neg hNz hhz p.2.2]
/-- Squared discrete fourth-order gradient norm `|\tilde{\nabla}_{h,(4)} m_i|^2` in 1D. -/
noncomputable def fourthOrderNeumannGradNormSq1D (N : ℕ) (h : ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) : ℝ :=
  ∑ a : Fin 3, (fourthOrderDiff1Seq h (neumannGhostExtend N fun r ↦ m r a) (i : ℤ)) ^ 2
theorem fourthOrderNeumannGradNormSq1D_def (N : ℕ) (h : ℝ) (m : Fin N → EuclideanSpace ℝ (Fin 3)) :
    fourthOrderNeumannGradNormSq1D N h m = fun i : Fin N ↦ ∑ a : Fin 3,
      (fourthOrderDiff1Seq h (neumannGhostExtend N fun r ↦ m r a) (i : ℤ)) ^ 2 := by rfl
@[simp, grind =] theorem fourthOrderNeumannGradNormSq1D_apply (N : ℕ) (h : ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    fourthOrderNeumannGradNormSq1D N h m i = ∑ a : Fin 3,
      (fourthOrderDiff1Seq h (neumannGhostExtend N fun r ↦ m r a) (i : ℤ)) ^ 2 := by rfl
theorem fourthOrderNeumannGradNormSq1D_nonneg (N : ℕ) (h : ℝ)
    (m : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    0 ≤ fourthOrderNeumannGradNormSq1D N h m i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Squared discrete fourth-order gradient norm `|\tilde{\nabla}_{h,(4)} m_p|^2` in 3D. -/
noncomputable def fourthOrderNeumannGradNormSq3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ)
    (m : Fin Nx × Fin Ny × Fin Nz → EuclideanSpace ℝ (Fin 3)) (p : Fin Nx × Fin Ny × Fin Nz) : ℝ :=
  ∑ a : Fin 3,
    ((fourthOrderDiff1Seq hx (neumannGhostExtend Nx fun i ↦ m (i, p.2.1, p.2.2) a) (p.1 : ℤ)) ^ 2 +
    (fourthOrderDiff1Seq hy (neumannGhostExtend Ny fun j ↦ m (p.1, j, p.2.2) a) (p.2.1 : ℤ)) ^ 2 +
    (fourthOrderDiff1Seq hz (neumannGhostExtend Nz fun k ↦ m (p.1, p.2.1, k) a) (p.2.2 : ℤ)) ^ 2)
theorem fourthOrderNeumannGradNormSq3D_def (Nx Ny Nz hx hy hz m) :
    fourthOrderNeumannGradNormSq3D Nx Ny Nz hx hy hz m = fun p ↦ ∑ a : Fin 3,
  ((fourthOrderDiff1Seq hx (neumannGhostExtend Nx fun i ↦ m (i, p.2.1, p.2.2) a) (p.1 : ℤ)) ^ 2 +
  (fourthOrderDiff1Seq hy (neumannGhostExtend Ny fun j ↦ m (p.1, j, p.2.2) a) (p.2.1 : ℤ)) ^ 2 +
  (fourthOrderDiff1Seq hz (neumannGhostExtend Nz fun k ↦ m (p.1, p.2.1, k) a)
    (p.2.2 : ℤ)) ^ 2) := by rfl
@[simp, grind =] theorem fourthOrderNeumannGradNormSq3D_apply (Nx Ny Nz hx hy hz m p) :
    fourthOrderNeumannGradNormSq3D Nx Ny Nz hx hy hz m p = ∑ a : Fin 3,
  ((fourthOrderDiff1Seq hx (neumannGhostExtend Nx fun i ↦ m (i, p.2.1, p.2.2) a) (p.1 : ℤ)) ^ 2 +
  (fourthOrderDiff1Seq hy (neumannGhostExtend Ny fun j ↦ m (p.1, j, p.2.2) a) (p.2.1 : ℤ)) ^ 2 +
  (fourthOrderDiff1Seq hz (neumannGhostExtend Nz fun k ↦ m (p.1, p.2.1, k) a)
    (p.2.2 : ℤ)) ^ 2) := by rfl
theorem fourthOrderNeumannGradNormSq3D_nonneg (Nx Ny Nz hx hy hz m p) :
    0 ≤ fourthOrderNeumannGradNormSq3D Nx Ny Nz hx hy hz m p :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

end Papers.arxiv_2608_24576
