module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Discrepancy
   and Fisher information", arXiv:2605.13107, https://arxiv.org/abs/2605.13107. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13107.DirichletEigenvalue
public import PaperLib.Analysis.PDE.RectangleSpectrum

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cube Discrepancy, Product Cosine Density, and First Dirichlet Eigenvalue

Formalization of Section 1.6 and Corollary 1.3 of Smirnov and Vershynin (*Discrepancy and Fisher
information*) under standard Lean axioms: the symmetric cube $K = [-T, T]^d$ and its open PDE
domain $(-T, T)^d$, the exact principal Dirichlet eigenvalue $\lambda_1((-T, T)^d) =
\lambda_1([-T, T]^d) = \frac{\pi^2 d}{4 T^2}$, the $C^1$ product cosine probability density
$\pi = \psi^2$, exact diagonal Fisher information matrix $\mathcal{I}_\pi = \frac{\pi^2}{T^2} I_d$,
the dimension-free cube discrepancy bound, the $10\%$ discard bound at $T = 16$, and
intended-domain non-vacuity instantiations on $d = 2, n = 2$.

## Main declarations

* `cube`, `cubeOpenBox`, `isLeast_isDirichletEigenvalue_cubeOpenBox`,
  `firstDirichletEigenvalue_cubeOpenBox`, `dirichletFirstEigenvalue_cube`: the cube $[-T, T]^d$,
  its open interior $(-T, T)^d$, and its exact principal Dirichlet eigenvalue $\pi^2 d / (4 T^2)$.
* `cubeFactorPi`, `cubeDensity`, `contDiff_cubeFactorPi`, `contDiff_cubeDensity`,
  `support_cubeDensity_subset_interior`, `integral_cubeFactorPi_eq_one`,
  `integral_cubeDensity_eq_one`: the $C^1$ product cosine density supported in $(-T, T)^d$.
* `integral_sq_deriv_div_cubeFactorPi`, `integral_deriv_cubeFactorPi`,
  `integrable_fisherInfo_cubeDensity`, `fisherInfoMatrix_cubeDensity`, `fisherQuad_cubeDensity`,
  `sqrt_fisherQuad_cubeDensity`, `cubeEigenfunction`, `cubeEigenfunction_sq_eq_cubeDensity`,
  `cubeEigenfunction_satisfies_pde_trace`: exact Fisher information calculus and PDE trace
  instantiation for `cubeDensity` and `cubeEigenfunction`.
* `corollary_cube_discrepancy`, `corollary_cube_online_metropolis`, `corollary_cube_ten_percent`:
  online cube discrepancy bounds and the $10\%$ discard rate at $T = 16$.
* `cube_nonvacuity_d2_n2`: concrete $d = 2, n = 2$ intended-domain non-vacuity instantiation.

## Source correspondence

* Section 1.6 (Dirichlet eigenvalue and eigenfunction of the cube): `cube`, `cubeOpenBox`,
  `isLeast_isDirichletEigenvalue_cubeOpenBox`, `firstDirichletEigenvalue_cubeOpenBox`,
  `dirichletFirstEigenvalue_cube`, `cubeFactorPi`, `cubeDensity`, `cubeEigenfunction`,
  `cubeEigenfunction_satisfies_pde_trace`, `fisherInfoMatrix_cubeDensity`.
* Corollary 1.3: `corollary_cube_discrepancy`,
  `corollary_cube_online_metropolis`.
* Section 1.6 unit-vector $10\%$ bound ($T = 16$): `corollary_cube_ten_percent`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Distributions ENNReal Matrix NNReal Pointwise Real Topology

namespace Papers.arxiv_2605_13107

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### The cube $K = [-T, T]^d$ and its open Dirichlet domain -/

section CubeGeometry

/-- The closed coordinate cube $[-T, T]^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def cube (T : ℝ) (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i| ≤ T}

/-- Definitional unfolding of `Papers.arxiv_2605_13107.cube`. -/
theorem cube_def (T : ℝ) (d : ℕ) :
    cube T d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ T} := rfl

/-- Membership characterization for `Papers.arxiv_2605_13107.cube`. -/
@[simp, grind =]
theorem mem_cube_iff (T : ℝ) (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ cube T d ↔ ∀ i : Fin d, |x i| ≤ T := Iff.rfl

/-- Convexity of the coordinate cube $[-T, T]^d$. -/
theorem convex_cube (T : ℝ) (d : ℕ) : Convex ℝ (cube T d) := by
  intro x hx y hy a b ha hb hab i
  have h1 : |(a • x + b • y) i| = |a * x i + b * y i| := by simp
  rw [h1]
  calc
    |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * T + b * T := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
        (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = T := by rw [← add_mul, hab, one_mul]

/-- Central symmetry of the coordinate cube $[-T, T]^d$. -/
theorem cube_symm (T : ℝ) (d : ℕ) : ∀ x ∈ cube T d, -x ∈ cube T d := fun x hx i ↦ by
  simpa [abs_neg] using hx i

/-- Compactness of the coordinate cube $[-T, T]^d$. -/
theorem isCompact_cube (T : ℝ) (d : ℕ) : IsCompact (cube T d) := by
  have hclosed : IsClosed (cube T d) := by
    rw [show cube T d = ⋂ i : Fin d, {x : Euc d | |x i| ≤ T} by ext x; simp]
    exact isClosed_iInter fun i ↦
      isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).abs) continuous_const
  have hbd : Bornology.IsBounded (cube T d) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨∑ _ : Fin d, |T|, fun x hx ↦ ?_⟩
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    calc
      ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _ : Fin d, |T| ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hx i).trans (le_abs_self T)) 2
      _ ≤ (∑ _ : Fin d, |T|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbd

/-- Interior of the coordinate cube $[-T, T]^d$. -/
theorem interior_cube (T : ℝ) (d : ℕ) :
    interior (cube T d) = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| < T} := by
  refine subset_antisymm ?_ (interior_maximal (fun x hx i ↦ (hx i).le) ?_)
  · intro x hx i
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let e : Euc d := EuclideanSpace.single i 1
    have he : ‖e‖ = 1 := by simp [e]
    have hy : x + (r / 2) • e ∈ cube T d := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr), he, mul_one]
      exact half_lt_self hr
    have hz : x - (r / 2) • e ∈ cube T d := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_self_sub_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr), he, mul_one]
      exact half_lt_self hr
    have hyi : |x i + r / 2| ≤ T := by
      simpa [e] using hy i
    have hzi : |x i - r / 2| ≤ T := by
      simpa [e] using hz i
    have h1 : x i + r / 2 ≤ T := (le_abs_self _).trans hyi
    have h2 : -(x i - r / 2) ≤ T := (neg_le_abs _).trans hzi
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rw [show {x : Euc d | ∀ i : Fin d, |x i| < T} = ⋂ i : Fin d, {x : Euc d | |x i| < T} by
      ext x; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).abs) continuous_const

/-- Nonemptiness of `interior (cube T d)` for `0 < T`. -/
theorem nonempty_interior_cube {T : ℝ} (hT : 0 < T) (d : ℕ) :
    (interior (cube T d)).Nonempty :=
  ⟨0, by rw [interior_cube]; intro i; simpa using hT⟩

/-- Coordinatewise characterization of the dilated cube $2[-T, T]^d$. -/
theorem mem_two_smul_cube_iff (T : ℝ) (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ (2 : ℝ) • cube T d ↔ ∀ i : Fin d, |x i| ≤ 2 * T := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simpa [abs_mul, abs_of_pos (zero_lt_two' ℝ)] using mul_le_mul_of_nonneg_left (hy i) zero_le_two
  · intro hx
    refine ⟨(1 / 2 : ℝ) • x, fun i ↦ ?_, by simp⟩
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [hx i]

private lemma ofLp_norm_le_iff {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x.ofLp‖ ≤ r ↔ ∀ i : Fin d, |x i| ≤ r := by
  simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg hr (x := x.ofLp))

/-- Equivalence between membership in $2[-T, T]^d$ and `‖x.ofLp‖ ≤ 2 * T` for `0 ≤ T`. -/
theorem mem_two_smul_cube_iff_ofLp_norm_le {T : ℝ} (hT : 0 ≤ T) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ (2 : ℝ) • cube T d ↔ ‖x.ofLp‖ ≤ 2 * T :=
  (mem_two_smul_cube_iff T d x).trans (ofLp_norm_le_iff (mul_nonneg zero_le_two hT) x).symm

/-- Open coordinate cube $(-T, T)^d$ as a `TopologicalSpace.Opens` domain. -/
def cubeOpenBox (T : ℝ) (d : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.PDE.openBox (fun _ ↦ -T) (fun _ ↦ T)

/-- Definitional unfolding of `Papers.arxiv_2605_13107.cubeOpenBox`. -/
theorem cubeOpenBox_def (T : ℝ) (d : ℕ) :
    cubeOpenBox T d = TauCeti.PDE.openBox (fun _ ↦ -T) (fun _ ↦ T) := rfl

/-- Identification of `cubeOpenBox T d` with `interior (cube T d)`. -/
theorem coe_cubeOpenBox_eq_interior (T : ℝ) (d : ℕ) :
    (cubeOpenBox T d : Set (EuclideanSpace ℝ (Fin d))) = interior (cube T d) := by
  rw [cubeOpenBox_def, TauCeti.PDE.coe_openBox, interior_cube]
  ext x
  simp [abs_lt]

/-- Boundedness of the open cube `cubeOpenBox T d`. -/
theorem isBounded_cubeOpenBox (T : ℝ) (d : ℕ) :
    Bornology.IsBounded (cubeOpenBox T d : Set (EuclideanSpace ℝ (Fin d))) :=
  TauCeti.PDE.isBounded_openBox (fun _ ↦ -T) (fun _ ↦ T)

/-- Nonemptiness of `cubeOpenBox T d` for `0 < T`. -/
theorem nonempty_cubeOpenBox {T : ℝ} (hT : 0 < T) (d : ℕ) :
    (cubeOpenBox T d : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  (TauCeti.PDE.nonempty_openBox_iff (fun _ ↦ -T) (fun _ ↦ T)).mpr fun _ ↦ by linarith

/-- Exact least Dirichlet eigenvalue of $-\Delta$ on $(-T, T)^d$:
$\lambda_1((-T, T)^d) = \frac{\pi^2 d}{4 T^2}$. -/
theorem isLeast_isDirichletEigenvalue_cubeOpenBox {T : ℝ} (hT : 0 < T) (d : ℕ) :
    IsLeast {κ | TauCeti.PDE.IsDirichletEigenvalue volume (cubeOpenBox T d) (fun _ ↦ 1) 0 0 κ}
      (Real.pi ^ 2 * d / (4 * T ^ 2)) := by
  have hab : ∀ _ : Fin d, -T < T := fun _ ↦ by linarith
  have hsum : (∑ _ : Fin d, (Real.pi / (T - -T)) ^ 2) = Real.pi ^ 2 * d / (4 * T ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simpa only [cubeOpenBox_def, hsum] using
    TauCeti.PDE.isLeast_isDirichletEigenvalue_laplacian_openBox hab

/-- Exact principal Dirichlet eigenvalue of $-\Delta$ on $(-T, T)^d$ for any coefficient and
coercivity witnesses: $\lambda_1((-T, T)^d) = \frac{\pi^2 d}{4 T^2}$. -/
theorem firstDirichletEigenvalue_cubeOpenBox {T : ℝ} (hT : 0 < T) (d : ℕ)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)
        ((0 : EuclideanSpace ℝ (Fin d) → ℝ) x)) ⊤
        (volume.restrict (cubeOpenBox T d : Set (EuclideanSpace ℝ (Fin d)))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff)) :
    TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive =
      Real.pi ^ 2 * d / (4 * T ^ 2) := by
  have hab : ∀ _ : Fin d, -T < T := fun _ ↦ by linarith
  have hsum : (∑ _ : Fin d, (Real.pi / (T - -T)) ^ 2) = Real.pi ^ 2 * d / (4 * T ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← hsum]
  exact TauCeti.PDE.firstDirichletEigenvalue_laplacian_openBox hab hcoeff hcoercive

/-- Exact variational first Dirichlet eigenvalue of the closed cube $[-T, T]^d$:
$\lambda_1([-T, T]^d) = \frac{\pi^2 d}{4 T^2}$ for `0 < T` and all $d \in \mathbb{N}$. -/
theorem dirichletFirstEigenvalue_cube {T : ℝ} (hT : 0 < T) (d : ℕ) :
    dirichletFirstEigenvalue (cube T d) = Real.pi ^ 2 * d / (4 * T ^ 2) := by
  cases d with
  | zero =>
    have h0 : dirichletFirstEigenvalue (cube T 0) ≤ 0 := by
      have hcs : HasCompactSupport (fun _ : Euc 0 ↦ (1 : ℝ)) :=
        HasCompactSupport.intro (isCompact_singleton (x := (0 : Euc 0))) fun x hx ↦
          False.elim (hx (Subsingleton.elim x 0))
      have hsupp : tsupport (fun _ : Euc 0 ↦ (1 : ℝ)) ⊆ interior (cube T 0) := fun _ _ ↦ by
        rw [interior_cube]; intro i; exact Fin.elim0 i
      let φ : 𝓓(⟨interior (cube T 0), isOpen_interior⟩, ℝ) :=
        ⟨fun _ ↦ 1, contDiff_const, hcs, hsupp⟩
      have hφ_ne : φ ≠ 0 := fun h ↦ by
        have hval := congrArg (fun q : 𝓓(⟨interior (cube T 0), isOpen_interior⟩, ℝ) ↦ q 0) h
        simp [φ] at hval
      have hgrad0 : ∀ x : Euc 0, gradient (φ : Euc 0 → ℝ) x = 0 := fun x ↦ by
        ext i; exact Fin.elim0 i
      have hle := dirichletFirstEigenvalue_le_div_of_testFunction φ hφ_ne
      simpa [hgrad0] using hle
    have hzero : dirichletFirstEigenvalue (cube T 0) = 0 :=
      le_antisymm h0 (dirichletFirstEigenvalue_nonneg _)
    simpa using hzero
  | succ m =>
    let Ω : TopologicalSpace.Opens (Euc (m + 1)) := ⟨interior (cube T (m + 1)), isOpen_interior⟩
    have hΩ : Ω = cubeOpenBox T (m + 1) :=
      TopologicalSpace.Opens.ext (coe_cubeOpenBox_eq_interior T (m + 1)).symm
    obtain ⟨hcoeff, hcoercive⟩ := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (Omega := Ω)
      ((isCompact_cube T (m + 1)).isBounded.subset interior_subset)
    have heq := dirichletFirstEigenvalue_eq_firstDirichletEigenvalue
      (isCompact_cube T (m + 1)).isBounded (nonempty_interior_cube hT (m + 1)) hcoeff hcoercive
    have hbridge : ∀ (Ω' : TopologicalSpace.Opens (Euc (m + 1))), Ω' = cubeOpenBox T (m + 1) →
        ∀ (hc1 : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
            ((fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) x)
            ((0 : Euc (m + 1) → Euc (m + 1)) x) ((0 : Euc (m + 1) → ℝ) x)) ⊤
            (volume.restrict (Ω' : Set (Euc (m + 1)))))
          (hc2 : IsCoercive (TauCeti.PDE.energyFormH1L0 hc1)),
        TauCeti.PDE.firstDirichletEigenvalue hc1 hc2 =
          Real.pi ^ 2 * ↑(m + 1) / (4 * T ^ 2) := fun Ω' hΩ' hc1 hc2 ↦ by
      subst hΩ'
      exact firstDirichletEigenvalue_cubeOpenBox hT (m + 1) hc1 hc2
    exact heq.trans (hbridge Ω hΩ hcoeff hcoercive)

end CubeGeometry

/-! ### Product cosine density on $(-T, T)^d$ and its Fisher information -/

section CubeDensity

/-- One-dimensional cosine-squared probability density on $(-T, T)$, extended by $0$ outside:
$p_T(t) = \frac{1}{T}\cos^2\!\left(\frac{\pi t}{2 T}\right) \mathbf{1}_{(-T, T)}(t)$. -/
def cubeFactorPi (T t : ℝ) : ℝ :=
  if t ∈ Set.Ioo (-T) T then (1 / T) * (Real.cos (Real.pi * t / (2 * T))) ^ 2 else 0

/-- Definitional unfolding of `Papers.arxiv_2605_13107.cubeFactorPi`. -/
theorem cubeFactorPi_def (T t : ℝ) :
    cubeFactorPi T t =
      if t ∈ Set.Ioo (-T) T then (1 / T) * (Real.cos (Real.pi * t / (2 * T))) ^ 2 else 0 := rfl

/-- Evaluation of `cubeFactorPi` inside $(-T, T)$. -/
theorem cubeFactorPi_of_mem {T t : ℝ} (ht : t ∈ Set.Ioo (-T) T) :
    cubeFactorPi T t = (1 / T) * (Real.cos (Real.pi * t / (2 * T))) ^ 2 := by
  simp [cubeFactorPi_def, ht]

/-- Evaluation of `cubeFactorPi` outside $(-T, T)$. -/
theorem cubeFactorPi_of_not_mem {T t : ℝ} (ht : t ∉ Set.Ioo (-T) T) :
    cubeFactorPi T t = 0 := by
  simp [cubeFactorPi_def, ht]

/-- Nonnegativity of `cubeFactorPi` for `0 ≤ T`. -/
theorem cubeFactorPi_nonneg {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : 0 ≤ cubeFactorPi T t := by
  rw [cubeFactorPi_def]
  split_ifs
  · exact mul_nonneg (one_div_nonneg.mpr hT) (sq_nonneg _)
  · exact le_rfl

/-- Strict positivity of `cubeFactorPi` inside $(-T, T)$ for `0 < T`. -/
theorem cubeFactorPi_pos_of_mem {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Set.Ioo (-T) T) :
    0 < cubeFactorPi T t := by
  rw [cubeFactorPi_of_mem ht]
  have harg : Real.pi * t / (2 * T) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [ht.1, Real.pi_pos]
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [ht.2, Real.pi_pos]
  exact mul_pos (one_div_pos.mpr hT) (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo harg))

private noncomputable def cubeFactorPiRaw (T t : ℝ) : ℝ :=
  (1 / T) * (Real.cos (Real.pi * t / (2 * T))) ^ 2

private noncomputable def cubeFactorPiDeriv (T t : ℝ) : ℝ :=
  if t ∈ Set.Ioo (-T) T then -(Real.pi / (2 * T ^ 2)) * Real.sin (Real.pi * t / T) else 0

private lemma hasDerivAt_cubeFactorPiRaw {T : ℝ} (hT : 0 < T) (t : ℝ) :
    HasDerivAt (cubeFactorPiRaw T)
      (-(Real.pi / (2 * T ^ 2)) * Real.sin (Real.pi * t / T)) t := by
  unfold cubeFactorPiRaw
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * s / (2 * T)) (Real.pi / (2 * T)) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul Real.pi).div_const (2 * T)
  have h2 := (h1.cos.pow 2).const_mul (1 / T)
  have hsin : Real.sin (Real.pi * t / T) =
      2 * Real.sin (Real.pi * t / (2 * T)) * Real.cos (Real.pi * t / (2 * T)) := by
    rw [show Real.pi * t / T = 2 * (Real.pi * t / (2 * T)) by field_simp [hT.ne'],
      Real.sin_two_mul]
  refine h2.congr_deriv ?_
  rw [hsin]
  field_simp [hT.ne']
  ring

private lemma hasDerivAt_cubeFactorPi {T : ℝ} (hT : 0 < T) (t : ℝ) :
    HasDerivAt (cubeFactorPi T) (cubeFactorPiDeriv T t) t := by
  by_cases ht_in : t ∈ Set.Ioo (-T) T
  · simp only [cubeFactorPiDeriv, ht_in, ↓reduceIte]
    refine (hasDerivAt_cubeFactorPiRaw hT t).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht_in] with s hs
    exact cubeFactorPi_of_mem hs
  · have hslope_bound : ∀ s : ℝ, s ≠ t → cubeFactorPi T t = 0 → cubeFactorPiRaw T t = 0 →
        ‖slope (cubeFactorPi T) t s‖ ≤ ‖slope (cubeFactorPiRaw T) t s‖ := by
      intro s _ hft hgt
      rw [slope_def_module, slope_def_module, hft, hgt, sub_zero, sub_zero, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h0 : 0 ≤ cubeFactorPi T s := cubeFactorPi_nonneg hT.le s
      have hle : cubeFactorPi T s ≤ cubeFactorPiRaw T s := by
        rw [cubeFactorPi_def]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (one_div_nonneg.mpr hT.le) (sq_nonneg _)
      rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)]
      exact hle
    have hderiv_zero_of_bound : cubeFactorPi T t = 0 → cubeFactorPiRaw T t = 0 →
        HasDerivAt (cubeFactorPiRaw T) 0 t → HasDerivAt (cubeFactorPi T) 0 t := by
      intro hft hgt hg
      rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa using hg.norm)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hslope_bound s hs hft hgt
    simp only [cubeFactorPiDeriv, ht_in, ↓reduceIte]
    rcases lt_or_ge t (-T) with ht_lt | ht_ge
    · refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds ht_lt] with s hs
      exact cubeFactorPi_of_not_mem fun h ↦ absurd (hs.trans h.1) (lt_irrefl _)
    · rcases eq_or_lt_of_le ht_ge with rfl | ht_gt
      · refine hderiv_zero_of_bound (cubeFactorPi_of_not_mem (by simp)) ?_ ?_
        · rw [cubeFactorPiRaw, show Real.pi * (-T) / (2 * T) = -(Real.pi / 2) by
              field_simp [hT.ne'],
            Real.cos_neg, Real.cos_pi_div_two]
          simp
        · convert hasDerivAt_cubeFactorPiRaw hT (-T) using 1
          rw [show Real.pi * (-T) / T = -Real.pi by field_simp [hT.ne'], Real.sin_neg,
            Real.sin_pi]
          simp
      · have hT_le : T ≤ t := by
          by_contra hlt
          exact ht_in ⟨ht_gt, lt_of_not_ge hlt⟩
        rcases eq_or_lt_of_le hT_le with rfl | hT_lt
        · refine hderiv_zero_of_bound (cubeFactorPi_of_not_mem (by simp)) ?_ ?_
          · rw [cubeFactorPiRaw, show Real.pi * T / (2 * T) = Real.pi / 2 by field_simp [hT.ne'],
              Real.cos_pi_div_two]
            simp
          · convert hasDerivAt_cubeFactorPiRaw hT T using 1
            rw [show Real.pi * T / T = Real.pi by field_simp [hT.ne'], Real.sin_pi]
            simp
        · refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioi.mem_nhds hT_lt] with s hs
          exact cubeFactorPi_of_not_mem fun h ↦ absurd (h.2.trans hs) (lt_irrefl _)

private lemma continuous_cubeFactorPiDeriv {T : ℝ} (hT : 0 < T) :
    Continuous (cubeFactorPiDeriv T) := by
  have hcont : Continuous (fun t : ℝ ↦ -(Real.pi / (2 * T ^ 2)) * Real.sin (Real.pi * t / T)) := by
    fun_prop
  refine Continuous.if (fun t ht ↦ ?_) hcont continuous_const
  change t ∈ frontier (Set.Ioo (-T) T) at ht
  rw [frontier_Ioo (by linarith : -T < T)] at ht
  rcases ht with h1 | h2
  · rw [h1, show Real.pi * (-T) / T = -Real.pi by field_simp [hT.ne'], Real.sin_neg, Real.sin_pi]
    simp
  · rw [h2, show Real.pi * T / T = Real.pi by field_simp [hT.ne'], Real.sin_pi]
    simp

/-- Exact derivative of `Papers.arxiv_2605_13107.cubeFactorPi` everywhere on $\mathbb{R}$. -/
theorem deriv_cubeFactorPi {T : ℝ} (hT : 0 < T) (t : ℝ) :
    deriv (cubeFactorPi T) t =
      if t ∈ Set.Ioo (-T) T then -(Real.pi / (2 * T ^ 2)) * Real.sin (Real.pi * t / T) else 0 :=
  (hasDerivAt_cubeFactorPi hT t).deriv

/-- Continuous differentiability ($C^1$) of `cubeFactorPi` everywhere on $\mathbb{R}$. -/
theorem contDiff_cubeFactorPi {T : ℝ} (hT : 0 < T) : ContDiff ℝ 1 (cubeFactorPi T) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_cubeFactorPi hT t).differentiableAt, ?_⟩
  rw [show deriv (cubeFactorPi T) = cubeFactorPiDeriv T from funext fun t ↦
    (hasDerivAt_cubeFactorPi hT t).deriv]
  exact continuous_cubeFactorPiDeriv hT

/-- Product cosine probability density on $(-T, T)^d \subset \mathbb{R}^d$:
$\pi(x) = \prod_{i=1}^d p_T(x_i)$. -/
def cubeDensity {d : ℕ} (T : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, cubeFactorPi T (x i)

/-- Definitional unfolding of `Papers.arxiv_2605_13107.cubeDensity`. -/
theorem cubeDensity_def {d : ℕ} (T : ℝ) :
    cubeDensity (d := d) T = fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, cubeFactorPi T (x i) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2605_13107.cubeDensity`. -/
@[simp, grind =]
theorem cubeDensity_apply {d : ℕ} (T : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cubeDensity T x = ∏ i : Fin d, cubeFactorPi T (x i) := rfl

/-- Identification of `cubeDensity T` with the squared first Dirichlet eigenfunction on
`cubeOpenBox T d`. -/
theorem cubeDensity_eq_sq_normalizedBoxSineMode {d : ℕ} {T : ℝ} (hT : 0 < T)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (cubeOpenBox T d : Set (EuclideanSpace ℝ (Fin d)))) :
    cubeDensity T x =
      (TauCeti.PDE.normalizedBoxSineMode (fun _ ↦ -T) (fun _ ↦ T) (fun _ ↦ 1) x) ^ 2 := by
  rw [cubeDensity_apply, TauCeti.PDE.normalizedBoxSineMode_apply, TauCeti.PDE.boxSineMode_apply,
    mul_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hxi : x i ∈ Set.Ioo (-T) T := (TauCeti.PDE.mem_openBox_iff _ _ x).mp hx i
  rw [cubeFactorPi_of_mem hxi, Real.sq_sqrt (div_nonneg zero_le_two (by linarith))]
  have hsin : Real.sin ((1 : ℕ) * Real.pi * (x i - -T) / (T - -T)) =
      Real.cos (Real.pi * x i / (2 * T)) := by
    rw [Nat.cast_one, one_mul,
      show Real.pi * (x i - -T) / (T - -T) = Real.pi * x i / (2 * T) + Real.pi / 2 by
        field_simp [hT.ne']; ring,
      Real.sin_add_pi_div_two]
  rw [hsin, show (2 : ℝ) / (T - -T) = 1 / T by field_simp [hT.ne']; ring]

/-- Continuous differentiability ($C^1$) of `cubeDensity` on $\mathbb{R}^d$. -/
theorem contDiff_cubeDensity {d : ℕ} {T : ℝ} (hT : 0 < T) :
    ContDiff ℝ 1 (cubeDensity (d := d) T) :=
  contDiff_prod fun i _ ↦
    (contDiff_cubeFactorPi hT).comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.of_le le_top)

/-- Nonnegativity of `cubeDensity` for `0 ≤ T`. -/
theorem cubeDensity_nonneg {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cubeDensity T x :=
  Finset.prod_nonneg fun i _ ↦ cubeFactorPi_nonneg hT (x i)

/-- Exact support characterization: $\mathrm{supp}(\pi) = \mathrm{int}([-T, T]^d)$ for `0 < T`. -/
theorem support_cubeDensity_eq_interior {d : ℕ} {T : ℝ} (hT : 0 < T) :
    Function.support (cubeDensity (d := d) T) = interior (cube T d) := by
  ext x
  rw [Function.mem_support, cubeDensity_apply, Finset.prod_ne_zero_iff, interior_cube]
  simp only [Finset.mem_univ, true_implies, mem_ofPred_eq]
  refine ⟨fun h i ↦ ?_, fun h i ↦ (cubeFactorPi_pos_of_mem hT (abs_lt.mp (h i))).ne'⟩
  by_contra hnot
  exact h i (cubeFactorPi_of_not_mem fun hi ↦ hnot (abs_lt.mpr hi))

/-- Support inclusion $\mathrm{supp}(\pi) \subseteq \mathrm{int}([-T, T]^d)$ for `0 < T`. -/
theorem support_cubeDensity_subset_interior {d : ℕ} {T : ℝ} (hT : 0 < T) :
    Function.support (cubeDensity (d := d) T) ⊆ interior (cube T d) :=
  (support_cubeDensity_eq_interior hT).subset

/-- Integrability of `cubeFactorPi` on $\mathbb{R}$. -/
theorem integrable_cubeFactorPi (T : ℝ) : Integrable (cubeFactorPi T) := by
  have hind : cubeFactorPi T = (Set.Ioo (-T) T).indicator (cubeFactorPiRaw T) := by
    ext t; simp [cubeFactorPi_def, cubeFactorPiRaw, Set.indicator]
  rw [hind, integrable_indicator_iff measurableSet_Ioo]
  have hcont : Continuous (cubeFactorPiRaw T) := by unfold cubeFactorPiRaw; fun_prop
  exact (hcont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- Normalization $\int_{\mathbb{R}} p_T(t)\,\mathrm{d}t = 1$ for `0 < T`. -/
theorem integral_cubeFactorPi_eq_one {T : ℝ} (hT : 0 < T) :
    ∫ t, cubeFactorPi T t = 1 := by
  have hind : cubeFactorPi T = (Set.Ioo (-T) T).indicator (cubeFactorPiRaw T) := by
    ext t; simp [cubeFactorPi_def, cubeFactorPiRaw, Set.indicator]
  rw [hind, integral_indicator measurableSet_Ioo, integral_Ioc_eq_integral_Ioo.symm,
    ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  let F : ℝ → ℝ := fun t ↦ (1 / (2 * T)) * (t + (T / Real.pi) * Real.sin (Real.pi * t / T))
  have hF : ∀ t ∈ Set.uIcc (-T) T, HasDerivAt F (cubeFactorPiRaw T t) t := fun t _ ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ Real.pi * s / T) (Real.pi / T) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul Real.pi).div_const T
    have hderiv := (((hasDerivAt_id t).add (hs.sin.const_mul (T / Real.pi))).const_mul
      (1 / (2 * T)))
    refine hderiv.congr_deriv ?_
    have hcos : Real.cos (Real.pi * t / T) = 2 * Real.cos (Real.pi * t / (2 * T)) ^ 2 - 1 := by
      rw [show Real.pi * t / T = 2 * (Real.pi * t / (2 * T)) by field_simp [hT.ne'],
        Real.cos_two_mul]
    rw [hcos]
    simp only [cubeFactorPiRaw]
    field_simp [hT.ne', Real.pi_ne_zero]
    ring
  have hcont : Continuous (cubeFactorPiRaw T) := by unfold cubeFactorPiRaw; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable (-T) T)]
  simp only [F]
  rw [show Real.pi * T / T = Real.pi by field_simp [hT.ne'],
    show Real.pi * (-T) / T = -Real.pi by field_simp [hT.ne'], Real.sin_neg, Real.sin_pi]
  field_simp [hT.ne']
  ring

/-- Normalization $\int_{\mathbb{R}^d} \pi(x)\,\mathrm{d}x = 1$ for all $d \in \mathbb{N}$ and
`0 < T`. -/
theorem integral_cubeDensity_eq_one {d : ℕ} {T : ℝ} (hT : 0 < T) :
    ∫ x : EuclideanSpace ℝ (Fin d), cubeDensity T x = 1 := by
  let Φ := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  refine (hmp.integral_comp Φ.measurableEmbedding
    (fun y : Fin d → ℝ ↦ ∏ i : Fin d, cubeFactorPi T (y i))).trans ?_
  rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod,
    Finset.prod_eq_one fun _ _ ↦ integral_cubeFactorPi_eq_one hT]

/-- Integrability of `deriv (cubeFactorPi T)` on $\mathbb{R}$. -/
theorem integrable_deriv_cubeFactorPi {T : ℝ} (hT : 0 < T) :
    Integrable (deriv (cubeFactorPi T)) := by
  have hind : deriv (cubeFactorPi T) = (Set.Ioo (-T) T).indicator
      (fun t ↦ -(Real.pi / (2 * T ^ 2)) * Real.sin (Real.pi * t / T)) := by
    ext t; rw [deriv_cubeFactorPi hT t]; simp [Set.indicator]
  rw [hind, integrable_indicator_iff measurableSet_Ioo]
  have hcont : Continuous (fun t : ℝ ↦ -(Real.pi / (2 * T ^ 2)) * Real.sin (Real.pi * t / T)) := by
    fun_prop
  exact (hcont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- Zero-mean identity $\int_{\mathbb{R}} p_T'(t)\,\mathrm{d}t = 0$. -/
theorem integral_deriv_cubeFactorPi {T : ℝ} (hT : 0 < T) :
    ∫ t, deriv (cubeFactorPi T) t = 0 := by
  have hind : deriv (cubeFactorPi T) =
      (Set.Ioo (-T) T).indicator (deriv (cubeFactorPi T)) := by
    ext t
    simp only [Set.indicator_apply]
    rw [deriv_cubeFactorPi hT t]
    split_ifs <;> rfl
  have hder : ∀ t ∈ Set.uIcc (-T) T, HasDerivAt (cubeFactorPi T) (deriv (cubeFactorPi T) t) t :=
    fun t _ ↦ by
      have hd := hasDerivAt_cubeFactorPi hT t
      exact hd.deriv.symm ▸ hd
  have hcont : Continuous (deriv (cubeFactorPi T)) :=
    (contDiff_cubeFactorPi hT).continuous_deriv le_rfl
  rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable (-T) T),
    cubeFactorPi_of_not_mem (by simp), cubeFactorPi_of_not_mem (by simp), sub_self]

private noncomputable def cubeFactorFisher1D (T t : ℝ) : ℝ :=
  (Real.pi ^ 2 / T ^ 3) * (Real.sin (Real.pi * t / (2 * T))) ^ 2

private lemma sq_deriv_div_cubeFactorPi_eq {T : ℝ} (hT : 0 < T) (t : ℝ) :
    (deriv (cubeFactorPi T) t) ^ 2 / cubeFactorPi T t =
      (Set.Ioo (-T) T).indicator (cubeFactorFisher1D T) t := by
  by_cases ht : t ∈ Set.Ioo (-T) T
  · have hpos := cubeFactorPi_pos_of_mem hT ht
    rw [cubeFactorPi_of_mem ht] at hpos
    have hcos_ne : Real.cos (Real.pi * t / (2 * T)) ≠ 0 := fun hc ↦ by simp [hc] at hpos
    rw [Set.indicator_of_mem ht, deriv_cubeFactorPi hT t]
    simp only [ht, ↓reduceIte]
    rw [cubeFactorPi_of_mem ht, cubeFactorFisher1D]
    have hsin : Real.sin (Real.pi * t / T) =
        2 * Real.sin (Real.pi * t / (2 * T)) * Real.cos (Real.pi * t / (2 * T)) := by
      rw [show Real.pi * t / T = 2 * (Real.pi * t / (2 * T)) by field_simp [hT.ne'],
        Real.sin_two_mul]
    rw [hsin]
    field_simp [hT.ne', hcos_ne]
  · rw [Set.indicator_of_notMem ht, cubeFactorPi_of_not_mem ht, div_zero]

/-- Integrability of $(p_T'(t))^2 / p_T(t)$ on $\mathbb{R}$. -/
theorem integrable_sq_deriv_div_cubeFactorPi {T : ℝ} (hT : 0 < T) :
    Integrable (fun t ↦ (deriv (cubeFactorPi T) t) ^ 2 / cubeFactorPi T t) := by
  simp_rw [sq_deriv_div_cubeFactorPi_eq hT]
  rw [integrable_indicator_iff measurableSet_Ioo]
  have hcont : Continuous (cubeFactorFisher1D T) := by unfold cubeFactorFisher1D; fun_prop
  exact (hcont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- Exact 1D Fisher information $\int_{\mathbb{R}} \frac{(p_T'(t))^2}{p_T(t)}\,\mathrm{d}t =
\frac{\pi^2}{T^2}$ for `0 < T`. -/
theorem integral_sq_deriv_div_cubeFactorPi {T : ℝ} (hT : 0 < T) :
    ∫ t, (deriv (cubeFactorPi T) t) ^ 2 / cubeFactorPi T t = Real.pi ^ 2 / T ^ 2 := by
  simp_rw [sq_deriv_div_cubeFactorPi_eq hT]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  let G : ℝ → ℝ := fun t ↦
    (Real.pi ^ 2 / (2 * T ^ 3)) * (t - (T / Real.pi) * Real.sin (Real.pi * t / T))
  have hG : ∀ t ∈ Set.uIcc (-T) T, HasDerivAt G (cubeFactorFisher1D T t) t := fun t _ ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ Real.pi * s / T) (Real.pi / T) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul Real.pi).div_const T
    have hderiv := (((hasDerivAt_id t).sub (hs.sin.const_mul (T / Real.pi))).const_mul
      (Real.pi ^ 2 / (2 * T ^ 3)))
    refine hderiv.congr_deriv ?_
    have hcos : Real.cos (Real.pi * t / T) = 1 - 2 * Real.sin (Real.pi * t / (2 * T)) ^ 2 := by
      rw [show Real.pi * t / T = 2 * (Real.pi * t / (2 * T)) by field_simp [hT.ne'],
        Real.cos_two_mul]
      have h1 := Real.sin_sq_add_cos_sq (Real.pi * t / (2 * T))
      linarith
    rw [hcos]
    simp only [cubeFactorFisher1D]
    field_simp [hT.ne', Real.pi_ne_zero]
    ring
  have hcont : Continuous (cubeFactorFisher1D T) := by unfold cubeFactorFisher1D; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable (-T) T)]
  simp only [G]
  rw [show Real.pi * T / T = Real.pi by field_simp [hT.ne'],
    show Real.pi * (-T) / T = -Real.pi by field_simp [hT.ne'], Real.sin_neg, Real.sin_pi]
  field_simp [hT.ne']
  ring

private lemma gradient_cubeDensity_apply {d : ℕ} {T : ℝ} (hT : 0 < T)
    (x : Euc d) (i : Fin d) :
    gradient (cubeDensity T) x i =
      deriv (cubeFactorPi T) (x i) * ∏ j ∈ Finset.univ.erase i, cubeFactorPi T (x j) := by
  let e : Euc d := EuclideanSpace.single i 1
  have he_apply : ∀ j : Fin d, e j = if j = i then 1 else 0 := fun j ↦ by
    simp [e, PiLp.single_apply, eq_comm]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have h1 : HasDerivAt (fun t : ℝ ↦ cubeDensity T (x + t • e))
      (fderiv ℝ (cubeDensity T) x e) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0
      (((contDiff_cubeDensity hT).differentiable one_ne_zero) x).hasFDerivAt hline (by simp)
  have hsplit : ∀ t : ℝ, cubeDensity T (x + t • e) =
      (∏ j ∈ Finset.univ.erase i, cubeFactorPi T (x j)) * cubeFactorPi T (x i + t) := fun t ↦ by
    rw [cubeDensity_apply, mul_comm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j hj ↦ ?_)
    · simp [he_apply i]
    · simp [he_apply j, Finset.ne_of_mem_erase hj]
  have hshift : HasDerivAt (fun t : ℝ ↦ x i + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
  have h2 : HasDerivAt (fun t : ℝ ↦ cubeDensity T (x + t • e))
      ((∏ j ∈ Finset.univ.erase i, cubeFactorPi T (x j)) *
        deriv (cubeFactorPi T) (x i)) 0 := by
    have hraw := ((hasDerivAt_cubeFactorPi hT (x i)).comp_of_eq 0 hshift (by simp)).const_mul
      (∏ j ∈ Finset.univ.erase i, cubeFactorPi T (x j))
    rw [mul_one, ← (hasDerivAt_cubeFactorPi hT (x i)).deriv] at hraw
    exact hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall hsplit)
  have hgrad_inner : gradient (cubeDensity T) x i = fderiv ℝ (cubeDensity T) x e := by
    rw [← inner_gradient_left, PiLp.inner_apply]
    simp [he_apply]
  rw [hgrad_inner, h1.unique h2, mul_comm]

private lemma deriv_cubeFactorPi_eq_zero_of_eq_zero {T : ℝ} (hT : 0 < T) {t : ℝ}
    (ht : cubeFactorPi T t = 0) : deriv (cubeFactorPi T) t = 0 := by
  have hmin : IsLocalMin (cubeFactorPi T) t :=
    .of_forall fun s ↦ by simpa [ht] using cubeFactorPi_nonneg hT.le s
  exact hmin.deriv_eq_zero

private lemma gradient_sq_div_cubeDensity_eq {d : ℕ} {T : ℝ} (hT : 0 < T)
    (x : Euc d) (i : Fin d) :
    (gradient (cubeDensity T) x i) ^ 2 / cubeDensity T x =
      ∏ m : Fin d, if m = i then
        (deriv (cubeFactorPi T) (x m)) ^ 2 / cubeFactorPi T (x m)
      else cubeFactorPi T (x m) := by
  let P := ∏ j ∈ Finset.univ.erase i, cubeFactorPi T (x j)
  have hsplit : cubeDensity T x = cubeFactorPi T (x i) * P := by
    rw [cubeDensity_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hprod : (∏ m : Fin d, if m = i then
      (deriv (cubeFactorPi T) (x m)) ^ 2 / cubeFactorPi T (x m) else cubeFactorPi T (x m)) =
      ((deriv (cubeFactorPi T) (x i)) ^ 2 / cubeFactorPi T (x i)) * P := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j hj ↦ ?_)
    simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
  rw [gradient_cubeDensity_apply hT x i, hsplit, hprod]
  by_cases hP : P = 0
  · simp [hP]
  · by_cases hp : cubeFactorPi T (x i) = 0
    · simp [hp]
    · dsimp only [P] at hP ⊢
      field_simp [hP, hp]

private lemma gradient_mul_div_cubeDensity_of_ne {d : ℕ} {T : ℝ} (hT : 0 < T)
    (x : Euc d) {i j : Fin d} (hij : i ≠ j) :
    (gradient (cubeDensity T) x i * gradient (cubeDensity T) x j) / cubeDensity T x =
      ∏ m : Fin d, if m = i ∨ m = j then deriv (cubeFactorPi T) (x m)
        else cubeFactorPi T (x m) := by
  let S := (Finset.univ.erase i).erase j
  let Q := ∏ m ∈ S, cubeFactorPi T (x m)
  have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hi_er : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
  have hS_comm : (Finset.univ.erase j).erase i = S := by ext m; simp [S, and_comm]
  have hPi : (∏ m ∈ Finset.univ.erase i, cubeFactorPi T (x m)) = cubeFactorPi T (x j) * Q :=
    (Finset.mul_prod_erase _ _ hj_er).symm
  have hPj : (∏ m ∈ Finset.univ.erase j, cubeFactorPi T (x m)) = cubeFactorPi T (x i) * Q := by
    rw [← Finset.mul_prod_erase _ _ hi_er, hS_comm]
  have hden : cubeDensity T x = cubeFactorPi T (x i) * (cubeFactorPi T (x j) * Q) := by
    rw [cubeDensity_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hPi]
  have hprod : (∏ m : Fin d, if m = i ∨ m = j then deriv (cubeFactorPi T) (x m)
      else cubeFactorPi T (x m)) =
      deriv (cubeFactorPi T) (x i) * (deriv (cubeFactorPi T) (x j) * Q) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ hj_er]
    simp only [true_or, or_true, ↓reduceIte]
    refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.prod_congr rfl fun m hm ↦ ?_))
    have hm' := Finset.mem_erase.mp hm
    have hm'' := Finset.mem_erase.mp hm'.2
    simp only [not_or.mpr ⟨hm''.1, hm'.1⟩, ↓reduceIte]
  rw [gradient_cubeDensity_apply hT x i, gradient_cubeDensity_apply hT x j, hPi, hPj, hden, hprod]
  by_cases hpi : cubeFactorPi T (x i) = 0
  · rw [deriv_cubeFactorPi_eq_zero_of_eq_zero hT hpi]
    simp [hpi]
  · by_cases hpj : cubeFactorPi T (x j) = 0
    · rw [deriv_cubeFactorPi_eq_zero_of_eq_zero hT hpj]
      simp [hpj]
    · by_cases hQ : Q = 0
      · simp [hQ]
      · dsimp only [Q] at hQ ⊢
        field_simp [hpi, hpj, hQ]

/-- Finite total Fisher information $\int \|\nabla \pi(x)\|^2 / \pi(x)\,\mathrm{d}x < \infty$ for
`cubeDensity T` when `0 < T`. -/
theorem integrable_fisherInfo_cubeDensity {d : ℕ} {T : ℝ} (hT : 0 < T) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖gradient (cubeDensity T) x‖ ^ 2 / cubeDensity T x) := by
  let Φ := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hsum : (fun x : Euc d ↦ ‖gradient (cubeDensity T) x‖ ^ 2 / cubeDensity T x) =
      fun x ↦ ∑ i : Fin d, (gradient (cubeDensity T) x i) ^ 2 / cubeDensity T x := by
    ext x
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hsum]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  simp_rw [gradient_sq_div_cubeDensity_eq hT]
  let f : Fin d → ℝ → ℝ := fun m t ↦
    if m = i then (deriv (cubeFactorPi T) t) ^ 2 / cubeFactorPi T t else cubeFactorPi T t
  have hf_int : ∀ m : Fin d, Integrable (f m) := fun m ↦ by
    by_cases hm : m = i
    · simp only [f, hm, ↓reduceIte]
      exact integrable_sq_deriv_div_cubeFactorPi hT
    · simp only [f, hm, ↓reduceIte]
      exact integrable_cubeFactorPi T
  have hpi : Integrable (fun y : Fin d → ℝ ↦ ∏ m : Fin d, f m (y m)) := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fin_nat_prod hf_int
  exact (hmp.integrable_comp_emb Φ.measurableEmbedding).mpr hpi

/-- Exact diagonal Fisher information matrix $\mathcal{I}_\pi = \frac{\pi^2}{T^2} I_d$ for
`cubeDensity T`. -/
theorem fisherInfoMatrix_cubeDensity {d : ℕ} {T : ℝ} (hT : 0 < T) :
    fisherInfoMatrix (cubeDensity (d := d) T) =
      (Real.pi ^ 2 / T ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let Φ := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  ext i j
  rw [fisherInfoMatrix_eq_integral_div (contDiff_cubeDensity hT) (cubeDensity_nonneg hT.le)
    (integral_cubeDensity_eq_one hT), Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    simp_rw [← sq, gradient_sq_div_cubeDensity_eq hT]
    let f : Fin d → ℝ → ℝ := fun m t ↦
      if m = i then (deriv (cubeFactorPi T) t) ^ 2 / cubeFactorPi T t else cubeFactorPi T t
    refine (hmp.integral_comp Φ.measurableEmbedding
      (fun y : Fin d → ℝ ↦ ∏ m : Fin d, f m (y m))).trans ?_
    rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hfac : ∀ m ∈ Finset.univ.erase i, ∫ t, f m t = 1 := fun m hm ↦ by
      simp only [f, Finset.ne_of_mem_erase hm, ↓reduceIte]
      exact integral_cubeFactorPi_eq_one hT
    rw [Finset.prod_eq_one hfac, mul_one]
    simp only [f, ↓reduceIte]
    exact integral_sq_deriv_div_cubeFactorPi hT
  · simp only [hij, ↓reduceIte, mul_zero]
    simp_rw [gradient_mul_div_cubeDensity_of_ne hT _ hij]
    let f : Fin d → ℝ → ℝ := fun m t ↦
      if m = i ∨ m = j then deriv (cubeFactorPi T) t else cubeFactorPi T t
    refine (hmp.integral_comp Φ.measurableEmbedding
      (fun y : Fin d → ℝ ↦ ∏ m : Fin d, f m (y m))).trans ?_
    rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      simp only [f, true_or, ↓reduceIte]
      exact integral_deriv_cubeFactorPi hT)

/-- Exact Fisher quadratic form $v^{\mathsf{T}} \mathcal{I}_\pi v = \frac{\pi^2}{T^2}\|v\|_2^2$
for `cubeDensity T`. -/
theorem fisherQuad_cubeDensity {d : ℕ} {T : ℝ} (hT : 0 < T) (v : EuclideanSpace ℝ (Fin d)) :
    fisherQuad (cubeDensity T) v = (Real.pi ^ 2 / T ^ 2) * ‖v‖ ^ 2 := by
  rw [fisherQuad_def, fisherInfoMatrix_cubeDensity hT, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- Exact square root of the Fisher quadratic form:
$\sqrt{v^{\mathsf{T}} \mathcal{I}_\pi v} = \frac{\pi}{T} \|v\|_2$. -/
theorem sqrt_fisherQuad_cubeDensity {d : ℕ} {T : ℝ} (hT : 0 < T)
    (v : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (fisherQuad (cubeDensity T) v) = (Real.pi / T) * ‖v‖ := by
  rw [fisherQuad_cubeDensity hT v, show (Real.pi ^ 2 / T ^ 2) * ‖v‖ ^ 2 =
      ((Real.pi / T) * ‖v‖) ^ 2 by ring]
  exact Real.sqrt_sq (mul_nonneg (div_nonneg Real.pi_pos.le hT.le) (norm_nonneg _))

/-- First Dirichlet eigenfunction $\psi_T$ of $[-T, T]^d$, equal to
$T^{-d/2} \prod_{i=1}^d \cos(\pi x_i / (2T))$ on $(-T, T)^d$ and extended by $0$ outside. -/
def cubeEigenfunction {d : ℕ} (T : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (interior (cube T d)).indicator
    (TauCeti.PDE.normalizedBoxSineMode (fun _ ↦ -T) (fun _ ↦ T) (fun _ ↦ 1)) x

/-- Definitional unfolding of `Papers.arxiv_2605_13107.cubeEigenfunction`. -/
theorem cubeEigenfunction_def {d : ℕ} (T : ℝ) :
    cubeEigenfunction (d := d) T = (interior (cube T d)).indicator
      (TauCeti.PDE.normalizedBoxSineMode (fun _ ↦ -T) (fun _ ↦ T) (fun _ ↦ 1)) := rfl

/-- Squaring `cubeEigenfunction T` recovers `cubeDensity T` everywhere on $\mathbb{R}^d$ for
`0 < T`. -/
theorem cubeEigenfunction_sq_eq_cubeDensity {d : ℕ} {T : ℝ} (hT : 0 < T) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ cubeEigenfunction T x ^ 2) = cubeDensity T := by
  ext x
  by_cases hx : x ∈ interior (cube T d)
  · have hx_box : x ∈ (cubeOpenBox T d : Set (Euc d)) := by
      simpa [coe_cubeOpenBox_eq_interior] using hx
    rw [cubeEigenfunction, Set.indicator_of_mem hx,
      (cubeDensity_eq_sq_normalizedBoxSineMode hT hx_box).symm]
  · have hpi0 : cubeDensity T x = 0 :=
      Function.notMem_support.mp fun h ↦ hx (support_cubeDensity_subset_interior hT h)
    rw [cubeEigenfunction, Set.indicator_of_notMem hx, zero_pow two_ne_zero, hpi0]

/-- Instantiation of `trace_fisherInfoMatrix_eigenfunction_eq_of_pde` on the first Dirichlet
eigenfunction `cubeEigenfunction T` of `cube T (m + 1)`. -/
theorem cubeEigenfunction_satisfies_pde_trace {m : ℕ} {T : ℝ} (hT : 0 < T) :
    ∫ x in interior (cube T (m + 1)), ‖gradient (cubeEigenfunction T) x‖ ^ 2 =
      dirichletFirstEigenvalue (cube T (m + 1)) ∧
    (fisherInfoMatrix (fun x ↦ cubeEigenfunction (d := m + 1) T x ^ 2)).trace =
      4 * dirichletFirstEigenvalue (cube T (m + 1)) := by
  let u := TauCeti.PDE.normalizedBoxSineMode (fun _ : Fin (m + 1) ↦ -T) (fun _ ↦ T) (fun _ ↦ 1)
  have hu_cd2 : ContDiffOn ℝ 2 u (interior (cube T (m + 1))) :=
    ((TauCeti.PDE.contDiff_normalizedBoxSineMode
      (fun _ : Fin (m + 1) ↦ -T) (fun _ ↦ T) (fun _ ↦ 1)).of_le le_top).contDiffOn
  have heq_on : Set.EqOn (cubeEigenfunction T) u (interior (cube T (m + 1))) := fun x hx ↦
    Set.indicator_of_mem hx u
  have hψ_cd2 : ContDiffOn ℝ 2 (cubeEigenfunction T) (interior (cube T (m + 1))) :=
    hu_cd2.congr heq_on
  have hπ_cd1 : ContDiff ℝ 1 (fun x ↦ cubeEigenfunction (d := m + 1) T x ^ 2) := by
    rw [cubeEigenfunction_sq_eq_cubeDensity hT]
    exact contDiff_cubeDensity hT
  have hψ_supp : Function.support (cubeEigenfunction (d := m + 1) T) ⊆ interior (cube T (m + 1)) :=
    Set.support_indicator_subset
  have hψ_int : ∫ x : Euc (m + 1), cubeEigenfunction T x ^ 2 = 1 := by
    simp_rw [cubeEigenfunction_sq_eq_cubeDensity hT]
    exact integral_cubeDensity_eq_one hT
  have hψ_pde : ∀ x ∈ interior (cube T (m + 1)),
      Laplacian.laplacian (cubeEigenfunction T) x =
        -dirichletFirstEigenvalue (cube T (m + 1)) * cubeEigenfunction T x := by
    intro x hx
    have hev : cubeEigenfunction T =ᶠ[𝓝 x] u :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨interior (cube T (m + 1)), isOpen_interior.mem_nhds hx, heq_on⟩
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
      TauCeti.PDE.laplacian_normalizedBoxSineMode, dirichletFirstEigenvalue_cube hT (m + 1),
      heq_on hx]
    have hsum : (∑ _ : Fin (m + 1), ((1 : ℕ) * Real.pi / (T - -T)) ^ 2) =
        Real.pi ^ 2 * ↑(m + 1) / (4 * T ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul]
      ring
    rw [hsum]
  exact trace_fisherInfoMatrix_eigenfunction_eq_of_pde (isCompact_cube T (m + 1)).isBounded
    hψ_cd2 hπ_cd1 hψ_supp hψ_int hψ_pde

end CubeDensity

/-! ### Cube discrepancy corollaries and $10\%$ bound -/

section CubeDiscrepancyCorollaries

/-- Explicit online Metropolis cube discrepancy theorem using `cubeDensity T` and coordinatewise
$\ell^\infty$ bound $2T$. -/
theorem corollary_cube_online_metropolis {d n : ℕ} {T : ℝ} (hT : 0 < T)
    (v : Fin n → EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Fin n → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P) :
    (∀ ω (seed : EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)) (k : Fin n) (i : Fin d),
      |(metroAcceptedSignSum (fun j pε ↦ metroOnlineAcceptSign (cubeDensity T) v j pε seed) v
        (fun j ↦ ε j ω) k) i| ≤ 2 * T) ∧
    ∫ p : Ω × (EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)),
      (metroDiscardedCount (fun j pε ↦ metroOnlineAcceptSign (cubeDensity T) v j pε p.2)
        (fun j ↦ ε j p.1) : ℝ) ∂(P.prod (metroSeedMeasure (cubeDensity T) n)) ≤
      (Real.pi / (2 * T)) * ∑ j : Fin n, ‖v j‖ := by
  have hmain := theorem_main_online_metropolis (convex_cube T d) (cube_symm T d)
    (nonempty_interior_cube hT d) v hε_indep hε_law (contDiff_cubeDensity hT)
    (cubeDensity_nonneg hT.le) (integral_cubeDensity_eq_one hT)
    (support_cubeDensity_subset_interior hT) (integrable_fisherInfo_cubeDensity hT)
  refine ⟨fun ω seed k ↦ (mem_two_smul_cube_iff T d _).mp (hmain.1 ω seed k), ?_⟩
  have hbd := hmain.2
  simp_rw [sqrt_fisherQuad_cubeDensity hT, ← Finset.mul_sum] at hbd
  refine hbd.trans_eq ?_
  ring

/-- Deterministic causal online cube discrepancy bound:
all accepted signed partial sums have $\ell^\infty$ norm at most $2T$ deterministically, and the
expected number of discarded steps is at most $\frac{\pi}{2T} \sum_{j=1}^n \|v_j\|_2$. -/
theorem corollary_cube_discrepancy {d n : ℕ} {T : ℝ} (hT : 0 < T)
    (v : Fin n → EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Fin n → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P) :
    ∃ accept : (k : Fin n) → (Fin (k.1 + 1) → ℝ) → Bool,
      (∀ k : Fin n, Measurable (accept k)) ∧
      Integrable (fun ω ↦ (metroDiscardedCount accept (fun j ↦ ε j ω) : ℝ)) P ∧
      (∀ ω (k : Fin n),
        ‖(metroAcceptedSignSum accept v (fun j ↦ ε j ω) k).ofLp‖ ≤ 2 * T) ∧
      ∫ ω, (metroDiscardedCount accept (fun j ↦ ε j ω) : ℝ) ∂P ≤
        (Real.pi / (2 * T)) * ∑ j : Fin n, ‖v j‖ := by
  obtain ⟨accept, hacc_meas, hacc_int, hmem, hbd⟩ := theorem_main_deterministic_online
    (convex_cube T d) (cube_symm T d) (nonempty_interior_cube hT d) v hε_indep hε_law
    (contDiff_cubeDensity hT) (cubeDensity_nonneg hT.le) (integral_cubeDensity_eq_one hT)
    (support_cubeDensity_subset_interior hT) (integrable_fisherInfo_cubeDensity hT)
  simp_rw [sqrt_fisherQuad_cubeDensity hT, ← Finset.mul_sum] at hbd
  refine ⟨accept, hacc_meas, hacc_int,
    fun ω k ↦ (mem_two_smul_cube_iff_ofLp_norm_le hT.le _).mp (hmem ω k), ?_⟩
  refine hbd.trans_eq ?_
  ring

/-- Unit-vector $10\%$ discard bound at $T = 16$: if $\|v_j\|_2 = 1$ for all $j$, a causal online
algorithm keeps all accepted partial sums bounded by $32$ in every coordinate while discarding at
most $\frac{1}{10} n$ steps in expectation. -/
theorem corollary_cube_ten_percent {d n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (hv : ∀ j : Fin n, ‖v j‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Fin n → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P) :
    ∃ accept : (k : Fin n) → (Fin (k.1 + 1) → ℝ) → Bool,
      (∀ k : Fin n, Measurable (accept k)) ∧
      Integrable (fun ω ↦ (metroDiscardedCount accept (fun j ↦ ε j ω) : ℝ)) P ∧
      (∀ ω (k : Fin n),
        ‖(metroAcceptedSignSum accept v (fun j ↦ ε j ω) k).ofLp‖ ≤ 32) ∧
      ∫ ω, (metroDiscardedCount accept (fun j ↦ ε j ω) : ℝ) ∂P ≤ (1 / 10 : ℝ) * n := by
  obtain ⟨accept, hacc_meas, hacc_int, hmem, hbd⟩ :=
    corollary_cube_discrepancy (T := 16) (by norm_num) v hε_indep hε_law
  refine ⟨accept, hacc_meas, hacc_int, fun ω k ↦ by linarith [hmem ω k], ?_⟩
  have hsum : ∑ j : Fin n, ‖v j‖ = (n : ℝ) := by
    simp [hv]
  rw [hsum] at hbd
  have hpi : Real.pi / (2 * (16 : ℝ)) ≤ (1 / 10 : ℝ) := by
    linarith [Real.pi_lt_d2]
  exact hbd.trans (mul_le_mul_of_nonneg_right hpi (Nat.cast_nonneg n))

end CubeDiscrepancyCorollaries

/-! ### Intended-domain non-vacuity instantiations ($d = 2, n = 2$) -/

section NonVacuity

/-- Fair coin probability measure on `Bool` for the two-dimensional non-vacuity witness. -/
def cubeNonvacCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0) • Measure.dirac true + (1 / 2 : ℝ≥0) • Measure.dirac false

/-- Probability measure instance for `cubeNonvacCoinMeasure`. -/
instance : IsProbabilityMeasure cubeNonvacCoinMeasure := by
  refine ⟨?_⟩
  simp only [cubeNonvacCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, ← add_smul]
  norm_num

/-- Product measure of two independent fair coins on `Fin 2 → Bool`. -/
def cubeNonvacRademacherProduct : Measure (Fin 2 → Bool) :=
  Measure.pi fun _ : Fin 2 ↦ cubeNonvacCoinMeasure

/-- Probability measure instance for `cubeNonvacRademacherProduct`. -/
instance : IsProbabilityMeasure cubeNonvacRademacherProduct := by
  unfold cubeNonvacRademacherProduct; infer_instance

/-- Coordinate Rademacher sign variable on `Fin 2 → Bool`. -/
def cubeNonvacSign (j : Fin 2) (ω : Fin 2 → Bool) : ℝ :=
  if ω j then 1 else -1

/-- Orthogonal unit coordinate vectors in `EuclideanSpace ℝ (Fin 2)`. -/
def cubeNonvacVecs : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)]

private lemma iIndepFun_cubeNonvacSign :
    iIndepFun cubeNonvacSign cubeNonvacRademacherProduct := by
  let X : Fin 2 → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  exact ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 2 ↦ cubeNonvacCoinMeasure) (X := X)
    fun _ ↦ (measurable_of_finite _).aemeasurable

private lemma hasLaw_cubeNonvacSign (j : Fin 2) :
    HasLaw (cubeNonvacSign j) TauCeti.Probability.rademacherMeasure
      cubeNonvacRademacherProduct := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hmap : cubeNonvacCoinMeasure.map f = TauCeti.Probability.rademacherMeasure := by
    have hf : Measurable f := measurable_of_finite f
    rw [cubeNonvacCoinMeasure, Measure.map_add _ _ hf,
      Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable,
      Measure.map_dirac' hf, Measure.map_dirac' hf, TauCeti.Probability.rademacherMeasure_eq]
    simp [f, add_comm]
  exact (⟨(measurable_of_finite f).aemeasurable, hmap⟩ :
    HasLaw f TauCeti.Probability.rademacherMeasure cubeNonvacCoinMeasure).comp
    (measurePreserving_eval (fun _ : Fin 2 ↦ cubeNonvacCoinMeasure) j).hasLaw

private lemma norm_cubeNonvacVecs (j : Fin 2) : ‖cubeNonvacVecs j‖ = 1 := by
  fin_cases j <;> simp [cubeNonvacVecs]

private lemma inner_cubeNonvacVecs :
    inner ℝ (cubeNonvacVecs 0) (cubeNonvacVecs 1) = 0 := by
  simp [cubeNonvacVecs, PiLp.inner_apply, PiLp.single_apply]

/-- Non-vacuity witness on $d = 2, n = 2$: concrete Rademacher product space and orthogonal unit
vectors jointly inhabit `theorem_main_online_metropolis`, `theorem_main_deterministic_online`,
`corollary_cube_discrepancy`, `corollary_cube_ten_percent`, `firstDirichletEigenvalue_cubeOpenBox`,
`dirichletFirstEigenvalue_cube`, and `trace_fisherInfoMatrix_eigenfunction_eq_of_pde` via
`cubeEigenfunction`. -/
theorem cube_nonvacuity_d2_n2 :
    (inner ℝ (cubeNonvacVecs 0) (cubeNonvacVecs 1) = 0 ∧
      ∀ j : Fin 2, ‖cubeNonvacVecs j‖ = 1) ∧
    ((∀ ω (seed : EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ)) (k : Fin 2),
      metroAcceptedSignSum
        (fun j pε ↦ metroOnlineAcceptSign (cubeDensity 16) cubeNonvacVecs j pε seed)
        cubeNonvacVecs (fun j ↦ cubeNonvacSign j ω) k ∈ (2 : ℝ) • cube 16 2) ∧
      ∫ p : (Fin 2 → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ)),
        (metroDiscardedCount
          (fun j pε ↦ metroOnlineAcceptSign (cubeDensity 16) cubeNonvacVecs j pε p.2)
          (fun j ↦ cubeNonvacSign j p.1) : ℝ)
          ∂(cubeNonvacRademacherProduct.prod (metroSeedMeasure (cubeDensity 16) 2)) ≤
        (1 / 2 : ℝ) * ∑ j : Fin 2, Real.sqrt (fisherQuad (cubeDensity 16) (cubeNonvacVecs j))) ∧
    (∃ accept : (k : Fin 2) → (Fin (k.1 + 1) → ℝ) → Bool,
      (∀ k : Fin 2, Measurable (accept k)) ∧
      Integrable (fun ω ↦ (metroDiscardedCount accept (fun j ↦ cubeNonvacSign j ω) : ℝ))
        cubeNonvacRademacherProduct ∧
      (∀ ω (k : Fin 2), metroAcceptedSignSum accept cubeNonvacVecs
        (fun j ↦ cubeNonvacSign j ω) k ∈ (2 : ℝ) • cube 16 2) ∧
      ∫ ω, (metroDiscardedCount accept (fun j ↦ cubeNonvacSign j ω) : ℝ)
        ∂cubeNonvacRademacherProduct ≤
        (1 / 2 : ℝ) * ∑ j : Fin 2, Real.sqrt (fisherQuad (cubeDensity 16) (cubeNonvacVecs j))) ∧
    (∃ accept : (k : Fin 2) → (Fin (k.1 + 1) → ℝ) → Bool,
      (∀ k : Fin 2, Measurable (accept k)) ∧
      Integrable (fun ω ↦ (metroDiscardedCount accept (fun j ↦ cubeNonvacSign j ω) : ℝ))
        cubeNonvacRademacherProduct ∧
      (∀ ω (k : Fin 2),
        ‖(metroAcceptedSignSum accept cubeNonvacVecs (fun j ↦ cubeNonvacSign j ω) k).ofLp‖ ≤
          2 * (16 : ℝ)) ∧
      ∫ ω, (metroDiscardedCount accept (fun j ↦ cubeNonvacSign j ω) : ℝ)
        ∂cubeNonvacRademacherProduct ≤
        (Real.pi / (2 * (16 : ℝ))) * ∑ j : Fin 2, ‖cubeNonvacVecs j‖) ∧
    (∃ accept : (k : Fin 2) → (Fin (k.1 + 1) → ℝ) → Bool,
      (∀ k : Fin 2, Measurable (accept k)) ∧
      Integrable (fun ω ↦ (metroDiscardedCount accept (fun j ↦ cubeNonvacSign j ω) : ℝ))
        cubeNonvacRademacherProduct ∧
      (∀ ω (k : Fin 2),
        ‖(metroAcceptedSignSum accept cubeNonvacVecs (fun j ↦ cubeNonvacSign j ω) k).ofLp‖ ≤
          32) ∧
      ∫ ω, (metroDiscardedCount accept (fun j ↦ cubeNonvacSign j ω) : ℝ)
        ∂cubeNonvacRademacherProduct ≤ (1 / 10 : ℝ) * 2) ∧
    (∃ (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤
        (volume.restrict (cubeOpenBox 16 2 : Set (EuclideanSpace ℝ (Fin 2)))))
      (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff)),
      TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive =
        Real.pi ^ 2 * 2 / (4 * (16 : ℝ) ^ 2)) ∧
    dirichletFirstEigenvalue (cube 16 2) = Real.pi ^ 2 * 2 / (4 * (16 : ℝ) ^ 2) ∧
    (∫ x in interior (cube 16 2), ‖gradient (cubeEigenfunction 16) x‖ ^ 2 =
        dirichletFirstEigenvalue (cube 16 2) ∧
      (fisherInfoMatrix (fun x ↦ cubeEigenfunction (d := 2) 16 x ^ 2)).trace =
        4 * dirichletFirstEigenvalue (cube 16 2)) := by
  have hT : (0 : ℝ) < 16 := by norm_num
  have h1 := theorem_main_online_metropolis (convex_cube 16 2) (cube_symm 16 2)
    (nonempty_interior_cube hT 2) cubeNonvacVecs iIndepFun_cubeNonvacSign hasLaw_cubeNonvacSign
    (contDiff_cubeDensity hT) (cubeDensity_nonneg hT.le) (integral_cubeDensity_eq_one hT)
    (support_cubeDensity_subset_interior hT) (integrable_fisherInfo_cubeDensity hT)
  have h2 := theorem_main_deterministic_online (convex_cube 16 2) (cube_symm 16 2)
    (nonempty_interior_cube hT 2) cubeNonvacVecs iIndepFun_cubeNonvacSign hasLaw_cubeNonvacSign
    (contDiff_cubeDensity hT) (cubeDensity_nonneg hT.le) (integral_cubeDensity_eq_one hT)
    (support_cubeDensity_subset_interior hT) (integrable_fisherInfo_cubeDensity hT)
  have h3 := corollary_cube_discrepancy hT cubeNonvacVecs iIndepFun_cubeNonvacSign
    hasLaw_cubeNonvacSign
  have h4 := corollary_cube_ten_percent cubeNonvacVecs norm_cubeNonvacVecs
    iIndepFun_cubeNonvacSign hasLaw_cubeNonvacSign
  obtain ⟨hcoeff, hcoercive⟩ := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (n := 1)
    (isBounded_cubeOpenBox 16 2)
  exact ⟨⟨inner_cubeNonvacVecs, norm_cubeNonvacVecs⟩, h1, h2, h3, h4,
    ⟨hcoeff, hcoercive, by simpa using firstDirichletEigenvalue_cubeOpenBox hT 2 hcoeff hcoercive⟩,
    by simpa using dirichletFirstEigenvalue_cube hT 2,
    cubeEigenfunction_satisfies_pde_trace (m := 1) hT⟩

end NonVacuity

end Papers.arxiv_2605_13107
