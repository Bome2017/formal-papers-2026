module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Papers.arxiv_2610_28224.DiskHardy
public import Papers.arxiv_2610_28224.ModelSpace

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Polynomial Fitting Application (§7.1 and Appendix A.3)

Formalization of Section 7.1 and Appendix A.3 of
*Norm-optimal model order reduction in reproducing kernel Hilbert spaces* (`arXiv:2610.28224`):

- `PolyRKHS n` (`ℙ_n((-1, 1))`) on `Set.Ioo (-1 : ℝ) 1`, orthonormal monomial basis `polyMonomial`,
  reproducing kernel formulas (`eq:polker`), and real-analytic / `C^∞` smoothness
  (`polyKernel_smooth`, `polyKernel_contDiffOn`, `polyKernel_slice_smooth`).
- Exact Vandermonde interpolation (`existsUnique_polyRKHS_interp`), linear independence and spanning
  of kernel slices, and real generalized model space `realGenModelSpace`.
- Pointwise error bound (`thm:errInterp`) and generalizations (`polyRKHS_pointwise_error_le`,
  `polyRKHS_pointwise_error_le_morError`, `polyRKHS_pointwise_error_le_weakCompanion`).
- Mean squared error (`eq:MSE`) bound via `morError`, and Moore–Penrose least-squares polynomial
  fitting (`eq:lsqFit`) with uniqueness for `r ≤ n` and distinct nodes.
-/

public section
noncomputable section

open Filter InnerProductSpace Matrix Set Submodule
open scoped InnerProductSpace Matrix Polynomial

namespace Papers.arxiv_2610_28224

/-- Real `n`-dimensional polynomial RKHS `ℙ_n((-1, 1))` of polynomials of degree at most `n - 1`
with the `ℓ²` coefficient inner product (`§7.1`). -/
@[ext]
structure PolyRKHS (n : ℕ) where
  /-- Coefficient vector `(f_0, ..., f_{n-1}) ∈ ℝ^n` representing `x ↦ ∑ k, f_k x^k`. -/
  coeffs : EuclideanSpace ℝ (Fin n)

namespace PolyRKHS

variable {n : ℕ}

instance instNormedAddCommGroup : NormedAddCommGroup (PolyRKHS n) where
  add u v := ⟨u.coeffs + v.coeffs⟩
  zero := ⟨0⟩
  neg u := ⟨-u.coeffs⟩
  sub u v := ⟨u.coeffs - v.coeffs⟩
  nsmul k u := ⟨k • u.coeffs⟩
  zsmul k u := ⟨k • u.coeffs⟩
  add_assoc _ _ _ := PolyRKHS.ext (add_assoc _ _ _)
  zero_add _ := PolyRKHS.ext (zero_add _)
  add_zero _ := PolyRKHS.ext (add_zero _)
  nsmul_zero _ := PolyRKHS.ext (zero_nsmul _)
  nsmul_succ _ _ := PolyRKHS.ext (succ_nsmul _ _)
  zsmul_zero' _ := PolyRKHS.ext (zero_zsmul _)
  zsmul_succ' _ _ := PolyRKHS.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := PolyRKHS.ext (SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg _ _ := PolyRKHS.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := PolyRKHS.ext (neg_add_cancel _)
  add_comm _ _ := PolyRKHS.ext (add_comm _ _)
  norm u := ‖u.coeffs‖
  dist u v := dist u.coeffs v.coeffs
  dist_self _ := dist_self _
  dist_comm _ _ := dist_comm _ _
  dist_triangle _ _ _ := dist_triangle _ _ _
  eq_of_dist_eq_zero h := PolyRKHS.ext (eq_of_dist_eq_zero h)
  dist_eq u v := by
    change dist u.coeffs v.coeffs = ‖-u.coeffs + v.coeffs‖
    rw [dist_eq_norm_sub, norm_sub_rev, sub_eq_add_neg, add_comm]

instance instSMul : SMul ℝ (PolyRKHS n) where smul c u := ⟨c • u.coeffs⟩

instance instNormedSpace : NormedSpace ℝ (PolyRKHS n) where
  one_smul u := PolyRKHS.ext (one_smul ℝ u.coeffs)
  mul_smul a b u := PolyRKHS.ext (mul_smul a b u.coeffs)
  smul_zero a := PolyRKHS.ext (smul_zero a)
  smul_add a u v := PolyRKHS.ext (smul_add a u.coeffs v.coeffs)
  add_smul a b u := PolyRKHS.ext (add_smul a b u.coeffs)
  zero_smul u := PolyRKHS.ext (zero_smul ℝ u.coeffs)
  norm_smul_le a u := norm_smul_le a u.coeffs

instance instInner : Inner ℝ (PolyRKHS n) where inner u v := ⟪u.coeffs, v.coeffs⟫_ℝ

instance instInnerProductSpace : InnerProductSpace ℝ (PolyRKHS n) where
  norm_sq_eq_re_inner u := InnerProductSpace.norm_sq_eq_re_inner u.coeffs
  conj_inner_symm u v := InnerProductSpace.conj_inner_symm u.coeffs v.coeffs
  add_left u v w := InnerProductSpace.add_left u.coeffs v.coeffs w.coeffs
  smul_left u v a := InnerProductSpace.smul_left u.coeffs v.coeffs a

/-- Linear isometric equivalence between `PolyRKHS n` and `EuclideanSpace ℝ (Fin n)`. -/
def toEuclideanEquiv (n : ℕ) : PolyRKHS n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := u.coeffs
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =]
theorem toEuclideanEquiv_apply (u : PolyRKHS n) : toEuclideanEquiv n u = u.coeffs := by rfl

@[simp, grind =]
theorem toEuclideanEquiv_symm_apply (c : EuclideanSpace ℝ (Fin n)) :
    (toEuclideanEquiv n).symm c = ⟨c⟩ := by rfl

instance instCompleteSpace : CompleteSpace (PolyRKHS n) :=
  (toEuclideanEquiv n).toIsometryEquiv.completeSpace_iff.mpr inferInstance

instance instFiniteDimensional : FiniteDimensional ℝ (PolyRKHS n) :=
  Module.Finite.equiv (toEuclideanEquiv n).toLinearEquiv.symm

/-- Explicit coefficient inner product formula `⟪G, F⟫_ℝ = ∑ k, g_k f_k` (`§7.1`). -/
theorem inner_eq (G F : PolyRKHS n) : ⟪G, F⟫_ℝ = ∑ k : Fin n, G.coeffs k * F.coeffs k := by
  change ⟪G.coeffs, F.coeffs⟫_ℝ = _
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]

/-- Algebraic polynomial `ℝ[X]` associated with an element `f : PolyRKHS n`. -/
def toPolynomial (f : PolyRKHS n) : ℝ[X] := Polynomial.ofFn n f.coeffs.ofLp

theorem toPolynomial_def (f : PolyRKHS n) :
    f.toPolynomial = Polynomial.ofFn n f.coeffs.ofLp := by rfl

theorem toPolynomial_eval (f : PolyRKHS n) (x : ℝ) :
    f.toPolynomial.eval x = ∑ k : Fin n, f.coeffs k * x ^ k.1 := by
  rw [toPolynomial_def, Polynomial.ofFn_eq_sum_monomial]
  change (Polynomial.evalRingHom x) (∑ i : Fin n, Polynomial.monomial i.1 (f.coeffs.ofLp i)) = _
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
    change Polynomial.eval x (Polynomial.monomial k.1 (f.coeffs k)) = _
    rw [Polynomial.eval_monomial]

theorem toPolynomial_natDegree_lt (hn : 1 ≤ n) (f : PolyRKHS n) :
    f.toPolynomial.natDegree < n := by
  rw [toPolynomial_def]; exact Polynomial.ofFn_natDegree_lt hn f.coeffs.ofLp

/-- Reproducing kernel Hilbert space structure on `PolyRKHS n` over `Set.Ioo (-1 : ℝ) 1`. -/
instance instRKHS (n : ℕ) : RKHS ℝ (PolyRKHS n) ↥(Set.Ioo (-1 : ℝ) 1) ℝ where
  coeCLM :=
    { toLinearMap :=
        { toFun := fun f x ↦ ∑ k : Fin n, f.coeffs k * x.1 ^ k.1
          map_add' := fun f g ↦ by
            ext x; change ∑ k : Fin n, (f.coeffs + g.coeffs) k * x.1 ^ k.1 = _
            simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib, Pi.add_apply]
          map_smul' := fun c f ↦ by
            ext x; change ∑ k : Fin n, (c • f.coeffs) k * x.1 ^ k.1 = _
            simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
              RingHom.id_apply, Pi.smul_apply] }
      cont :=
        have hcoeffs : Continuous (fun u : PolyRKHS n ↦ u.coeffs) :=
          Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ h ↦ h⟩
        continuous_pi fun x ↦ continuous_finsetSum Finset.univ fun k _ ↦
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).comp hcoeffs).mul continuous_const }
  coeCLM_injective := by
    intro u v huv; rw [← sub_eq_zero]; let d : PolyRKHS n := u - v
    have hd_eval : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, d.toPolynomial.eval x = 0 := fun x hx ↦ by
      have hpt := congrFun huv ⟨x, hx⟩; dsimp only at hpt; rw [toPolynomial_eval]
      have hsub : ∀ k : Fin n, d.coeffs k = u.coeffs k - v.coeffs k := fun _ ↦ rfl
      simp_rw [hsub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]; exact hpt
    have hp0 : d.toPolynomial = 0 := by
      by_contra hne
      obtain ⟨S, hS_sub, hS_card⟩ :=
        (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).exists_subset_card_eq
          (d.toPolynomial.natDegree + 1)
      have hle := Polynomial.card_le_degree_of_subset_roots (p := d.toPolynomial) (Z := S)
        fun x hx ↦ (Polynomial.mem_roots hne).mpr (hd_eval x (hS_sub (Finset.mem_val.mp hx)))
      omega
    have hc : d.coeffs.ofLp = 0 :=
      Polynomial.injective_ofFn n (by rw [Polynomial.ofFn_zero, ← toPolynomial_def]; exact hp0)
    ext k; exact congrFun hc k

@[simp, grind =]
theorem coe_apply (f : PolyRKHS n) (x : ↥(Set.Ioo (-1 : ℝ) 1)) :
    f x = ∑ k : Fin n, f.coeffs k * x.1 ^ k.1 := by rfl

theorem coe_eq_eval_toPolynomial (f : PolyRKHS n) (x : ↥(Set.Ioo (-1 : ℝ) 1)) :
    f x = f.toPolynomial.eval x.1 := by rw [coe_apply, toPolynomial_eval]

end PolyRKHS

/-- Orthonormal monomial `φ_k(x) = x^k` in `PolyRKHS n` (`§7.1`). -/
def polyMonomial (n : ℕ) (k : Fin n) : PolyRKHS n := ⟨EuclideanSpace.single k 1⟩

theorem polyMonomial_def (n : ℕ) (k : Fin n) :
    polyMonomial n k = ⟨EuclideanSpace.single k 1⟩ := by rfl

theorem polyMonomial_apply (n : ℕ) (k : Fin n) (x : ↥(Set.Ioo (-1 : ℝ) 1)) :
    polyMonomial n k x = x.1 ^ k.1 := by
  rw [PolyRKHS.coe_apply, polyMonomial_def]
  change ∑ j : Fin n, (EuclideanSpace.single k (1 : ℝ)) j * x.1 ^ j.1 = x.1 ^ k.1
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [EuclideanSpace.single, hjk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp [EuclideanSpace.single]

/-- The monomials `φ_0, ..., φ_{n-1}` form an orthonormal family in `PolyRKHS n` (`§7.1`). -/
theorem polyMonomial_orthonormal (n : ℕ) : Orthonormal ℝ (polyMonomial n) := by
  have hbas := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
  rw [orthonormal_iff_ite] at hbas ⊢
  intro i j; have h := hbas i j
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply] at h
  change ⟪(polyMonomial n i).coeffs, (polyMonomial n j).coeffs⟫_ℝ = _
  simpa only [polyMonomial_def] using h

/-- Hilbert-space dimension `Module.finrank ℝ (PolyRKHS n) = n` (`§7.1`). -/
theorem polyRKHS_dim (n : ℕ) : Module.finrank ℝ (PolyRKHS n) = n := by
  rw [(PolyRKHS.toEuclideanEquiv n).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-- Explicit reproducing kernel formula `ξ(x, y) = ∑ k, x^k y^k` (`eq:polker`). -/
theorem scalarKer_polyRKHS_apply (n : ℕ) (y x : ↥(Set.Ioo (-1 : ℝ) 1)) :
    RKHS.scalarKer (PolyRKHS n) y x = ∑ k : Fin n, x.1 ^ k.1 * y.1 ^ k.1 := by
  let ky : PolyRKHS n := ⟨WithLp.toLp 2 fun k : Fin n ↦ y.1 ^ k.1⟩
  have hker : RKHS.scalarKer (PolyRKHS n) y = ky := ext_inner_right ℝ fun f ↦ by
    rw [RKHS.inner_scalarKer_left, PolyRKHS.coe_apply, PolyRKHS.inner_eq]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hker, PolyRKHS.coe_apply]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Kernel slice expansion in the monomial basis: `ξ_λ = ∑ k, λ^k φ_k` (`§7.1`). -/
theorem scalarKer_polyRKHS_eq_sum_monomial (n : ℕ) (lam : ↥(Set.Ioo (-1 : ℝ) 1)) :
    RKHS.scalarKer (PolyRKHS n) lam = ∑ k : Fin n, lam.1 ^ k.1 • polyMonomial n k := by
  apply RKHS.ext; intro x
  rw [scalarKer_polyRKHS_apply, ← RKHS.coeCLM_apply, map_sum, Finset.sum_apply]
  simp only [RKHS.coeCLM_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, polyMonomial_apply,
    mul_comm]

/-- Reproducing evaluation against monomials: `⟪φ_j, ξ_λ⟫_ℝ = λ^j` (`§7.1`). -/
theorem inner_polyMonomial_scalarKer (n : ℕ) (j : Fin n) (lam : ↥(Set.Ioo (-1 : ℝ) 1)) :
    ⟪polyMonomial n j, RKHS.scalarKer (PolyRKHS n) lam⟫_ℝ = lam.1 ^ j.1 := by
  rw [RKHS.inner_scalarKer_right, starRingEnd_apply, star_trivial, polyMonomial_apply]

/-- Geometric-series closed form `ξ(x, y) = (1 - (x * y)^n) / (1 - x * y)` (`eq:polker`). -/
theorem scalarKer_polyRKHS_eq_geom (n : ℕ) (y x : ↥(Set.Ioo (-1 : ℝ) 1)) :
    RKHS.scalarKer (PolyRKHS n) y x = (1 - (x.1 * y.1) ^ n) / (1 - x.1 * y.1) := by
  rw [scalarKer_polyRKHS_apply]
  have hx : |x.1| < 1 := abs_lt.mpr x.2; have hy : |y.1| < 1 := abs_lt.mpr y.2
  have hxy : |x.1 * y.1| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg x.1, abs_nonneg y.1]
  have hden : 1 - x.1 * y.1 ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hxy).2.ne'
  have hsum : ∑ k : Fin n, x.1 ^ k.1 * y.1 ^ k.1 = ∑ k ∈ Finset.range n, (x.1 * y.1) ^ k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (x.1 * y.1) ^ k)]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_pow x.1 y.1 k.1).symm
  rw [hsum, eq_div_iff hden]; exact geom_sum_mul_neg (x.1 * y.1) n

/-- The bivariate polynomial reproducing kernel is real-analytic (`C^ω`, hence `C^∞`). -/
theorem polyKernel_smooth (n : ℕ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ ∑ k : Fin n, p.1 ^ k.1 * p.2 ^ k.1) :=
  ContDiff.sum fun k _ ↦ (contDiff_fst.pow k.1).mul (contDiff_snd.pow k.1)

/-- The extended `PolyRKHS n` reproducing kernel is real-analytic (`C^ω`, hence `C^∞`) on
`(-1, 1) × (-1, 1)`. -/
theorem polyKernel_contDiffOn (n : ℕ) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞)
      (fun p : ℝ × ℝ ↦ if hp : p ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 then
        RKHS.scalarKer (PolyRKHS n) ⟨p.2, hp.2⟩ ⟨p.1, hp.1⟩ else 0)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  classical
  refine (polyKernel_smooth n).contDiffOn.congr fun p hp ↦ ?_
  split_ifs; exact scalarKer_polyRKHS_apply n ⟨p.2, hp.2⟩ ⟨p.1, hp.1⟩

/-- The kernel slice map is real-analytic (`C^ω`, hence `C^∞`) on `ℝ`. -/
theorem polyKernel_slice_smooth (n : ℕ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun lam : ℝ ↦
      (⟨WithLp.toLp 2 fun k : Fin n ↦ lam ^ k.1⟩ : PolyRKHS n)) := by
  have heq : (fun lam : ℝ ↦ (⟨WithLp.toLp 2 fun k : Fin n ↦ lam ^ k.1⟩ : PolyRKHS n)) =
      fun lam : ℝ ↦ ∑ k : Fin n, lam ^ k.1 • polyMonomial n k := by
    ext lam k
    have hsum : (PolyRKHS.toEuclideanEquiv n) (∑ j : Fin n, lam ^ j.1 • polyMonomial n j) =
        ∑ j : Fin n, lam ^ j.1 • EuclideanSpace.single j (1 : ℝ) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp k) hsum
    rw [PolyRKHS.toEuclideanEquiv_apply, WithLp.ofLp_sum, Finset.sum_apply] at hk
    simp only [PiLp.smul_apply, smul_eq_mul] at hk
    change lam ^ k.1 = (∑ j : Fin n, lam ^ j.1 • polyMonomial n j).coeffs.ofLp k
    rw [hk, Finset.sum_eq_single k (fun j _ hjk ↦ by simp [EuclideanSpace.single, hjk])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp [EuclideanSpace.single]
  rw [heq]; exact ContDiff.sum fun k _ ↦ ContDiff.smul (f := fun lam : ℝ ↦ lam ^ k.1)
    (g := fun _ : ℝ ↦ polyMonomial n k) (contDiff_id.pow k.1) contDiff_const

/-- Tuple set `Ω_{\neq}^n` of pairwise distinct `n`-tuples in `Ω ⊆ ℝ`. -/
def realOmegaNeq (Ω : Set ℝ) (n : ℕ) : Set (Fin n → ↥Ω) := {lam | Function.Injective lam}

theorem realOmegaNeq_def (Ω : Set ℝ) (n : ℕ) :
    realOmegaNeq Ω n = {lam : Fin n → ↥Ω | Function.Injective lam} := by rfl

@[simp, grind =]
theorem mem_realOmegaNeq_iff {Ω : Set ℝ} {n : ℕ} {lam : Fin n → ↥Ω} :
    lam ∈ realOmegaNeq Ω n ↔ Function.Injective lam := by rfl

/-- Real-RKHS generalized model space `\mathfrak{G}_\xi^n` (`def:gmodspace` on `Ω ⊆ ℝ`). -/
def realGenModelSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ω : Set ℝ) [RKHS ℝ H ↥Ω ℝ] (n : ℕ) : Set H :=
  {G | ∃ lam ∈ realOmegaNeq Ω n,
    G ∈ Submodule.span ℝ (Set.range fun j : Fin n ↦ RKHS.scalarKer H (lam j))}

theorem realGenModelSpace_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Ω : Set ℝ) [RKHS ℝ H ↥Ω ℝ] (n : ℕ) :
    realGenModelSpace H Ω n =
      {G | ∃ lam ∈ realOmegaNeq Ω n,
        G ∈ Submodule.span ℝ (Set.range fun j : Fin n ↦ RKHS.scalarKer H (lam j))} := by rfl

@[simp, grind =]
theorem mem_realGenModelSpace_iff {Ω : Set ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥Ω ℝ] {n : ℕ} {G : H} :
    G ∈ realGenModelSpace H Ω n ↔
      ∃ lam ∈ realOmegaNeq Ω n,
        G ∈ Submodule.span ℝ (Set.range fun j : Fin n ↦ RKHS.scalarKer H (lam j)) := by rfl

/-- Exact Vandermonde interpolation in `PolyRKHS n` (`§7.1`). -/
theorem existsUnique_polyRKHS_interp {n : ℕ} {x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)}
    (hx : Function.Injective x) (y : Fin n → ℝ) :
    ∃! G : PolyRKHS n, ∀ m : Fin n, G (x m) = y m := by
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.vandermonde fun m ↦ (x m).1
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr (Subtype.val_injective.comp hx))
  let G : PolyRKHS n := ⟨WithLp.toLp 2 (V⁻¹ *ᵥ y)⟩
  refine ⟨G, fun m ↦ ?_, fun G' hG' ↦ ?_⟩
  · rw [PolyRKHS.coe_apply]
    have hmul : ∑ k : Fin n, G.coeffs k * (x m).1 ^ k.1 = (V *ᵥ (V⁻¹ *ᵥ y)) m := by
      simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, G]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV, Matrix.one_mulVec]
  · have heq : V *ᵥ G'.coeffs.ofLp = y := funext fun m ↦ by
      rw [← hG' m, PolyRKHS.coe_apply]
      simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hcoeff : G'.coeffs.ofLp = V⁻¹ *ᵥ y := by
      rw [← Matrix.one_mulVec G'.coeffs.ofLp, ← Matrix.nonsing_inv_mul V hV,
        ← Matrix.mulVec_mulVec, heq]
    ext k; exact congrFun hcoeff k

/-- Kernel slices at pairwise distinct nodes `lam : Fin n → (-1, 1)` are linearly independent in
`PolyRKHS n` (`§7.1`). -/
theorem polyRKHS_scalarKer_linearIndependent {n : ℕ} {lam : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)}
    (hlam : Function.Injective lam) :
    LinearIndependent ℝ (fun k : Fin n ↦ RKHS.scalarKer (PolyRKHS n) (lam k)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : ∀ j : Fin n, ∑ k : Fin n, c k * (lam k).1 ^ j.1 = 0 := fun j ↦ by
    have hin : ⟪polyMonomial n j, ∑ k : Fin n, c k • RKHS.scalarKer (PolyRKHS n) (lam k)⟫_ℝ = 0 :=
      by rw [hc, inner_zero_right]
    rw [inner_sum] at hin; simp_rw [inner_smul_right, inner_polyMonomial_scalarKer] at hin
    exact hin
  exact fun k ↦ congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (Subtype.val_injective.comp hlam) hsum) k

/-- Kernel slices at any `n` distinct nodes span `PolyRKHS n` (`§7.1`). -/
theorem span_polyRKHS_scalarKer_eq_top {n : ℕ} {lam : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)}
    (hlam : Function.Injective lam) :
    Submodule.span ℝ (Set.range fun k : Fin n ↦ RKHS.scalarKer (PolyRKHS n) (lam k)) = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_span_eq_card (polyRKHS_scalarKer_linearIndependent hlam), Fintype.card_fin,
    polyRKHS_dim]

/-- Every `G : PolyRKHS n` has a unique expansion `G = ∑ k, c_k • ξ_{λ_k}` (`§7.1`). -/
theorem polyRKHS_existsUnique_sum_scalarKer {n : ℕ} {lam : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)}
    (hlam : Function.Injective lam) (G : PolyRKHS n) :
    ∃! c : Fin n → ℝ, G = ∑ k : Fin n, c k • RKHS.scalarKer (PolyRKHS n) (lam k) := by
  have hmem :
      G ∈ Submodule.span ℝ (Set.range fun k : Fin n ↦ RKHS.scalarKer (PolyRKHS n) (lam k)) := by
    rw [span_polyRKHS_scalarKer_eq_top hlam]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  refine ⟨c, hc.symm, fun c' hc' ↦ ?_⟩
  have hdiff : ∑ k : Fin n, (c' k - c k) • RKHS.scalarKer (PolyRKHS n) (lam k) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hc', ← hc, sub_self]
  ext k; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
    (polyRKHS_scalarKer_linearIndependent hlam) (fun k ↦ c' k - c k) hdiff k)

/-- Explicit injective `n`-tuple in `Set.Ioo (-1 : ℝ) 1`. -/
def canonicalPolyNodes (n : ℕ) : Fin n → ↥(Set.Ioo (-1 : ℝ) 1) :=
  fun k ↦ ⟨(k.1 : ℝ) / ((n : ℝ) + 1), by
    refine ⟨by linarith [show (0 : ℝ) ≤ (k.1 : ℝ) / ((n : ℝ) + 1) by positivity], ?_⟩
    rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_succ_of_lt k.2⟩

@[simp, grind =]
theorem canonicalPolyNodes_apply (n : ℕ) (k : Fin n) :
    (canonicalPolyNodes n k).1 = (k.1 : ℝ) / ((n : ℝ) + 1) := by rfl

theorem canonicalPolyNodes_injective (n : ℕ) : Function.Injective (canonicalPolyNodes n) := by
  intro i j hij
  have hval : (i.1 : ℝ) / ((n : ℝ) + 1) = (j.1 : ℝ) / ((n : ℝ) + 1) := congrArg Subtype.val hij
  exact Fin.ext (Nat.cast_injective ((div_left_inj₀ (by positivity)).mp hval))

/-- Every `G : PolyRKHS n` lies in `realGenModelSpace (PolyRKHS n) (Set.Ioo (-1 : ℝ) 1) n`
(`§7.1`). -/
theorem polyRKHS_mem_realGenModelSpace (n : ℕ) (G : PolyRKHS n) :
    G ∈ realGenModelSpace (PolyRKHS n) (Set.Ioo (-1 : ℝ) 1) n := by
  refine ⟨canonicalPolyNodes n, canonicalPolyNodes_injective n, ?_⟩
  rw [span_polyRKHS_scalarKer_eq_top (canonicalPolyNodes_injective n)]; trivial

/-- Exact data-interpolating FOM in kernel-center expansion form (`§7.1`). -/
theorem existsUnique_polyRKHS_interp_in_modelSpace {n : ℕ}
    {x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)} (hx : Function.Injective x) (y : Fin n → ℝ) :
    ∃! G : PolyRKHS n,
      (∀ m : Fin n, G (x m) = y m) ∧
        G ∈ realGenModelSpace (PolyRKHS n) (Set.Ioo (-1 : ℝ) 1) n := by
  obtain ⟨G, hG, huniq⟩ := existsUnique_polyRKHS_interp hx y
  exact ⟨G, ⟨hG, polyRKHS_mem_realGenModelSpace n G⟩, fun G' ⟨hG', _⟩ ↦ huniq G' hG'⟩

/-- Exact squared norm of a kernel slice: `‖ξ_x‖^2 = ∑_{k=0}^{n-1} (x^2)^k` (`app:errInterp`). -/
theorem norm_sq_scalarKer_polyRKHS_eq (n : ℕ) (x : ↥(Set.Ioo (-1 : ℝ) 1)) :
    ‖RKHS.scalarKer (PolyRKHS n) x‖ ^ 2 = ∑ k : Fin n, (x.1 ^ 2) ^ k.1 := by
  rw [← real_inner_self_eq_norm_sq, RKHS.inner_scalarKer_left, scalarKer_polyRKHS_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_pow, ← sq]

/-- Uniform kernel-slice bound `‖ξ_x‖^2 ≤ n` for `x ∈ (-1, 1)` (`app:errInterp`). -/
theorem norm_sq_scalarKer_polyRKHS_le (n : ℕ) (x : ↥(Set.Ioo (-1 : ℝ) 1)) :
    ‖RKHS.scalarKer (PolyRKHS n) x‖ ^ 2 ≤ n := by
  rw [norm_sq_scalarKer_polyRKHS_eq]
  have hx : |x.1| < 1 := abs_lt.mpr x.2
  have hx2 : x.1 ^ 2 ≤ 1 := (by nlinarith [abs_nonneg x.1, sq_abs x.1] : x.1 ^ 2 < 1).le
  simpa using (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    pow_le_one₀ (sq_nonneg x.1) hx2 : ∑ k : Fin n, (x.1 ^ 2) ^ k.1 ≤ ∑ _k : Fin n, (1 : ℝ))

/-- Pointwise polynomial-fitting error bound (`thm:errInterp`, `app:errInterp`), generalizing
the model-space hypotheses (`r < n`, `G ∈ 𝔊_ξ^n`, `G_r ∈ 𝔊_ξ^r`, witnessed in
`exists_polyRKHS_rom_witness`): `|G(x) - G_r(x)| ≤ √n ‖G - G_r‖` for all
`G, G_r ∈ ℙ_n((-1, 1))` and `x ∈ (-1, 1)`. -/
theorem polyRKHS_pointwise_error_le {n : ℕ} (G Gr : PolyRKHS n)
    (x : ↥(Set.Ioo (-1 : ℝ) 1)) :
    |G x - Gr x| ≤ Real.sqrt n * ‖G - Gr‖ := by
  have hsq : |G x - Gr x| ^ 2 ≤ (Real.sqrt n * ‖G - Gr‖) ^ 2 := by
    calc |G x - Gr x| ^ 2
        = |⟪RKHS.scalarKer (PolyRKHS n) x, G - Gr⟫_ℝ| ^ 2 := by
          rw [← Pi.sub_apply, ← RKHS.coe_sub, RKHS.inner_scalarKer_left]
      _ ≤ ‖RKHS.scalarKer (PolyRKHS n) x‖ ^ 2 * ‖G - Gr‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ ≤ (Real.sqrt n * ‖G - Gr‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          exact mul_le_mul_of_nonneg_right (norm_sq_scalarKer_polyRKHS_le n x) (sq_nonneg _)
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Generalization of `thm:errInterp` (`experiments.tex:44-50`) in terms of `morError`:
`|G(x) - G_r(x)| ≤ √n E(G, G_r)` for arbitrary `G, G_r : PolyRKHS n` and `x ∈ (-1, 1)`. -/
theorem polyRKHS_pointwise_error_le_morError {n : ℕ} (G Gr : PolyRKHS n)
    (x : ↥(Set.Ioo (-1 : ℝ) 1)) :
    |G x - Gr x| ≤ Real.sqrt n * morError G Gr :=
  polyRKHS_pointwise_error_le G Gr x

private lemma hardyBasis_sum_im_zero {n : ℕ} (c : Fin n → ℝ) (m : ℕ) :
    (TauCeti.hardyBasis.repr (∑ k : Fin n, (c k : ℂ) • TauCeti.hardyBasis k.1) m).im = 0 := by
  rw [map_sum, lp.coeFn_sum, Finset.sum_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self, lp.single_apply]
  by_cases h : m = k.1 <;> simp [h]

/-- Isometric embedding of `PolyRKHS n` into `RealDiskHardy` (`H_{2,ℝ}`, `eq:realH2`). -/
def polyToRealDiskHardy (n : ℕ) : PolyRKHS n →ₗᵢ[ℝ] RealDiskHardy where
  toFun f := ⟨∑ k : Fin n, (f.coeffs k : ℂ) • TauCeti.hardyBasis k.1,
    hardyBasis_sum_im_zero f.coeffs⟩
  map_add' f g := by
    ext1; change ∑ k : Fin n, ((f.coeffs + g.coeffs) k : ℂ) • TauCeti.hardyBasis k.1 = _
    simp only [PiLp.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]; rfl
  map_smul' c f := by
    ext1; change ∑ k : Fin n, ((c • f.coeffs) k : ℂ) • TauCeti.hardyBasis k.1 =
      (c : ℂ) • ∑ k : Fin n, (f.coeffs k : ℂ) • TauCeti.hardyBasis k.1
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, ← smul_smul, ← Finset.smul_sum]
  norm_map' f := by
    have horth := TauCeti.hardyBasis.orthonormal
    have hsq : ‖∑ k : Fin n, (f.coeffs k : ℂ) • TauCeti.hardyBasis k.1‖ ^ 2 = ‖f.coeffs‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
      have hterm : ∀ k : Fin n, ⟪(f.coeffs k : ℂ) • TauCeti.hardyBasis k.1,
            ∑ j : Fin n, (f.coeffs j : ℂ) • TauCeti.hardyBasis j.1⟫_ℂ =
          ((f.coeffs k ^ 2 : ℝ) : ℂ) := fun k ↦ by
        rw [inner_sum, Finset.sum_eq_single k (fun j _ hjk ↦ by
            rw [inner_smul_left, inner_smul_right, horth.2 (Fin.val_ne_of_ne hjk.symm),
              mul_zero, mul_zero]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
        rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, horth.1 k.1]; simp [sq]
      simp_rw [hterm, ← Complex.ofReal_sum]
      change (Complex.ofReal (∑ k : Fin n, f.coeffs k ^ 2)).re = ‖f.coeffs‖ ^ 2
      rw [Complex.ofReal_re, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Pointwise agreement `(polyToRealDiskHardy n f) x = f x` on `(-1, 1)`. -/
@[grind =]
theorem polyToRealDiskHardy_apply (n : ℕ) (f : PolyRKHS n) (x : ↥(Set.Ioo (-1 : ℝ) 1)) :
    (polyToRealDiskHardy n f) x = f x := by
  rw [RealDiskHardy.coe_apply, PolyRKHS.coe_apply]
  have hx1 : ‖(x.1 : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact x.2
  have heval : ∀ (S : Finset (Fin n)),
      (∑ k ∈ S, (f.coeffs k : ℂ) • TauCeti.hardyBasis k.1).diskFunction (x.1 : ℂ) =
        ∑ k ∈ S, (f.coeffs k : ℂ) * (x.1 : ℂ) ^ k.1 := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp [TauCeti.HardySpace.diskFunction_zero]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, TauCeti.HardySpace.diskFunction_add _ _ hx1,
        TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis, ih]
  change ((∑ k : Fin n, (f.coeffs k : ℂ) • TauCeti.hardyBasis k.1).diskFunction (x.1 : ℂ)).re = _
  rw [heval Finset.univ]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Adjoint pullback of the `RealDiskHardy` Szegő slice equals the `PolyRKHS n` kernel slice. -/
theorem polyToRealDiskHardy_adjoint_scalarKer (n : ℕ) (lam : ↥(Set.Ioo (-1 : ℝ) 1)) :
    (polyToRealDiskHardy n).toContinuousLinearMap.adjoint (RKHS.scalarKer RealDiskHardy lam) =
      RKHS.scalarKer (PolyRKHS n) lam := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
    RKHS.inner_scalarKer_left, polyToRealDiskHardy_apply, RKHS.inner_scalarKer_left]

/-- Exact relation between the truncated polynomial kernel and the real Szegő kernel
(`eq:polker` vs `eq:realH2`). -/
theorem scalarKer_polyRKHS_eq_realDiskHardy_mul (n : ℕ) (y x : ↥(Set.Ioo (-1 : ℝ) 1)) :
    RKHS.scalarKer (PolyRKHS n) y x =
      (1 - (x.1 * y.1) ^ n) * RKHS.scalarKer RealDiskHardy y x := by
  rw [scalarKer_polyRKHS_eq_geom, scalarKer_realDiskHardy_apply, mul_comm y.1 x.1, div_eq_mul_inv]

/-- Weak/GMT companion error bound (`experiments.tex:44-56`) for any linear isometry
`F : PolyRKHS n →ₗᵢ[ℝ] RealDiskHardy`, generalizing the `r < n` model-space case to arbitrary
`G : PolyRKHS n` and `Ghat_r : RealDiskHardy`. -/
theorem polyRKHS_pointwise_error_le_weakCompanion {n : ℕ}
    (F : PolyRKHS n →ₗᵢ[ℝ] RealDiskHardy) (G : PolyRKHS n) (Ghat_r : RealDiskHardy)
    (x : ↥(Set.Ioo (-1 : ℝ) 1)) :
    let Gr := F.toContinuousLinearMap.adjoint Ghat_r
    |G x - Gr x| ≤ Real.sqrt n * morError (F G) Ghat_r := by
  intro Gr
  have hG_adj : F.toContinuousLinearMap.adjoint (F G) = G := ext_inner_right ℝ fun f ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
      F.inner_map_map]
  have hnorm_le : ‖G - Gr‖ ≤ ‖F G - Ghat_r‖ := by
    let w := F.toContinuousLinearMap.adjoint (F G - Ghat_r)
    have hw_sq : ‖w‖ ^ 2 ≤ ‖w‖ * ‖F G - Ghat_r‖ := by
      calc ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
        _ = ⟪F G - Ghat_r, F w⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
        _ ≤ ‖w‖ * ‖F G - Ghat_r‖ := by rw [mul_comm, ← F.norm_map w]; exact real_inner_le_norm _ _
    have hw_eq : G - Gr = w := by simp only [w, map_sub, hG_adj, Gr]
    rw [hw_eq]; nlinarith [norm_nonneg w, norm_nonneg (F G - Ghat_r)]
  exact (polyRKHS_pointwise_error_le G Gr x).trans
    (mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _))

/-- Non-vacuity witness for `thm:errInterp`: for every `1 ≤ n` and `r < n`, nontrivial FOM/ROM
models exist in `PolyRKHS n` and `RealDiskHardy`. -/
theorem exists_polyRKHS_rom_witness {n r : ℕ} (hn : 1 ≤ n) (hr : r < n) :
    ∃ (G Gr : PolyRKHS n) (Ghat_r : RealDiskHardy),
      G ≠ 0 ∧ G ≠ Gr ∧ G ∈ realGenModelSpace (PolyRKHS n) (Set.Ioo (-1 : ℝ) 1) n ∧
        Gr ∈ realGenModelSpace (PolyRKHS n) (Set.Ioo (-1 : ℝ) 1) r ∧
        Ghat_r ∈ realGenModelSpace RealDiskHardy (Set.Ioo (-1 : ℝ) 1) r := by
  let lam_r : Fin r → ↥(Set.Ioo (-1 : ℝ) 1) := fun j ↦ canonicalPolyNodes n ⟨j.1, lt_trans j.2 hr⟩
  have hlam_r : Function.Injective lam_r := fun i j hij ↦
    Fin.ext (congrArg (Fin.val : Fin n → ℕ) (canonicalPolyNodes_injective n hij))
  let G : PolyRKHS n := ⟨WithLp.toLp 2 fun k : Fin n ↦ if k.1 = n - 1 then 1 else 0⟩
  have hG_ne : G ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun u : PolyRKHS n ↦ u.coeffs ⟨n - 1, Nat.sub_lt hn one_pos⟩) h0
    change (if n - 1 = n - 1 then (1 : ℝ) else 0) = 0 at hc; simp at hc
  exact ⟨G, 0, 0, hG_ne, hG_ne, polyRKHS_mem_realGenModelSpace n G,
    ⟨lam_r, hlam_r, Submodule.zero_mem _⟩, ⟨lam_r, hlam_r, Submodule.zero_mem _⟩⟩

/-- Mean squared error `ℰ_MSE^D(G_r) = (1/n) ∑_{m=0}^{n-1} (G_r(x_m) - y_m)^2` (`eq:MSE`). -/
def polyMSE {n : ℕ} (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)) (y : Fin n → ℝ)
    (Gr : PolyRKHS n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ m : Fin n, (Gr (x m) - y m) ^ 2

theorem polyMSE_def {n : ℕ} (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)) (y : Fin n → ℝ)
    (Gr : PolyRKHS n) :
    polyMSE x y Gr = (n : ℝ)⁻¹ * ∑ m : Fin n, (Gr (x m) - y m) ^ 2 := by rfl

theorem polyMSE_nonneg {n : ℕ} (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)) (y : Fin n → ℝ)
    (Gr : PolyRKHS n) : 0 ≤ polyMSE x y Gr :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- An exact interpolant achieves zero MSE (`eq:MSE`). -/
theorem polyMSE_eq_zero_of_interp {n : ℕ} {x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)} {y : Fin n → ℝ}
    {Gr : PolyRKHS n} (hinterp : ∀ m : Fin n, Gr (x m) = y m) :
    polyMSE x y Gr = 0 := by rw [polyMSE_def]; simp [hinterp]

/-- Combining `eq:MSE` with `thm:errInterp`: if `G : PolyRKHS n` interpolates `(x, y)`, then for
every `G_r : PolyRKHS n`, `ℰ_MSE^D(G_r) ≤ n * E_r(G_r)^2`. -/
theorem polyMSE_le_sq_morError {n : ℕ} {x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)} {y : Fin n → ℝ}
    {G Gr : PolyRKHS n} (hG : ∀ m : Fin n, G (x m) = y m) :
    polyMSE x y Gr ≤ (n : ℝ) * morError G Gr ^ 2 := by
  rw [polyMSE_def, morError_def]
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hterm : ∀ m : Fin n, (Gr (x m) - y m) ^ 2 ≤ (n : ℝ) * ‖G - Gr‖ ^ 2 := fun m ↦ by
      rw [← hG m]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (polyRKHS_pointwise_error_le G Gr (x m)) 2
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq_abs, ← neg_sub (Gr (x m)), neg_sq] at hsq
    have hsum : ∑ m : Fin n, (Gr (x m) - y m) ^ 2 ≤ (n : ℝ) * ((n : ℝ) * ‖G - Gr‖ ^ 2) :=
      (Finset.sum_le_sum fun m _ ↦ hterm m).trans_eq (by simp)
    calc (n : ℝ)⁻¹ * ∑ m : Fin n, (Gr (x m) - y m) ^ 2
        ≤ (n : ℝ)⁻¹ * (↑n * (↑n * ‖G - Gr‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
      _ = (n : ℝ) * ‖G - Gr‖ ^ 2 := by field_simp [hpos.ne']

/-- Vandermonde design operator `X : ℝ^r →L ℝ^n` with `(X p)_m = ∑ k, p_k x_m^k` (`eq:lsqFit`). -/
def polyDesignCLM {n : ℕ} (r : ℕ) (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 fun m : Fin n ↦ ∑ k : Fin r, p k * (x m).1 ^ k.1
      map_add' := fun p q ↦ by
        ext m; change ∑ k : Fin r, (p + q) k * (x m).1 ^ k.1 = _
        simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c p ↦ by
        ext m; change ∑ k : Fin r, (c • p) k * (x m).1 ^ k.1 = _
        simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }

@[simp, grind =]
theorem polyDesignCLM_apply {n : ℕ} (r : ℕ) (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1))
    (p : EuclideanSpace ℝ (Fin r)) (m : Fin n) :
    polyDesignCLM r x p m = ∑ k : Fin r, p k * (x m).1 ^ k.1 := by rfl

theorem isClosed_range_polyDesignCLM {n : ℕ} (r : ℕ) (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)) :
    IsClosed ((polyDesignCLM r x).range : Set (EuclideanSpace ℝ (Fin n))) :=
  Submodule.isClosed_of_finiteDimensional _

/-- Residual norm squared of the design operator equals the discrete least-squares sum
(`eq:lsqFit`). -/
theorem polyDesignCLM_norm_sub_sq {n : ℕ} (r : ℕ) (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1))
    (p : EuclideanSpace ℝ (Fin r)) (y : EuclideanSpace ℝ (Fin n)) :
    ‖polyDesignCLM r x p - y‖ ^ 2 =
      ∑ m : Fin n, (∑ k : Fin r, p k * (x m).1 ^ k.1 - y m) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl

/-- Least-squares polynomial coefficients `p = X^+ y` (`eq:lsqFit`). -/
def polyLSQCoeffs {n : ℕ} (r : ℕ) (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1))
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin r) :=
  (polyDesignCLM r x).moorePenrose (isClosed_range_polyDesignCLM r x) y

theorem polyLSQCoeffs_def {n : ℕ} (r : ℕ) (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1))
    (y : EuclideanSpace ℝ (Fin n)) : polyLSQCoeffs r x y =
      (polyDesignCLM r x).moorePenrose (isClosed_range_polyDesignCLM r x) y := by rfl

/-- `polyLSQCoeffs` agrees with `TauCeti`'s finite-dimensional `LinearMap.moorePenroseInverse`. -/
theorem polyLSQCoeffs_eq_linearMap_moorePenroseInverse {n : ℕ} (r : ℕ)
    (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)) (y : EuclideanSpace ℝ (Fin n)) :
    polyLSQCoeffs r x y = (polyDesignCLM r x :
      EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).moorePenroseInverse y := by
  rw [polyLSQCoeffs_def, ← ContinuousLinearMap.moorePenrose_eq_linearMap_moorePenroseInverse]; rfl

/-- Baseline degree-`(r - 1)` least-squares polynomial `G_r^{LSQ}(z) = ∑_{k=0}^{r-1} p_k z^k`
(`eq:lsqFit`). -/
def polyLSQFun {n : ℕ} (r : ℕ) (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1))
    (y : EuclideanSpace ℝ (Fin n)) (z : ℝ) : ℝ :=
  ∑ k : Fin r, polyLSQCoeffs r x y k * z ^ k.1

theorem polyLSQFun_def {n : ℕ} (r : ℕ) (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1))
    (y : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    polyLSQFun r x y z = ∑ k : Fin r, polyLSQCoeffs r x y k * z ^ k.1 := by rfl

/-- `polyLSQCoeffs r x y` minimizes `‖X p - y‖` and the discrete squared residual (`eq:lsqFit`). -/
theorem polyLSQCoeffs_isLeastSquares {n : ℕ} (r : ℕ) (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1))
    (y : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin r)) :
    ‖polyDesignCLM r x (polyLSQCoeffs r x y) - y‖ ≤ ‖polyDesignCLM r x p - y‖ ∧
      ∑ m : Fin n, (∑ k : Fin r, polyLSQCoeffs r x y k * (x m).1 ^ k.1 - y m) ^ 2 ≤
        ∑ m : Fin n, (∑ k : Fin r, p k * (x m).1 ^ k.1 - y m) ^ 2 := by
  have hls := (polyDesignCLM r x).moorePenrose_isLeastSquares (isClosed_range_polyDesignCLM r x) y p
  refine ⟨hls, ?_⟩
  rw [← polyDesignCLM_norm_sub_sq, ← polyDesignCLM_norm_sub_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hls 2

/-- `polyLSQCoeffs r x y` has minimum norm among all least-squares minimizers (`eq:lsqFit`). -/
theorem polyLSQCoeffs_minNorm {n : ℕ} (r : ℕ) (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1))
    (y : EuclideanSpace ℝ (Fin n)) {p : EuclideanSpace ℝ (Fin r)}
    (hp : ∀ q, ‖polyDesignCLM r x p - y‖ ≤ ‖polyDesignCLM r x q - y‖) :
    ‖polyLSQCoeffs r x y‖ ≤ ‖p‖ :=
  (polyDesignCLM r x).norm_moorePenrose_le_of_isLeastSquares (isClosed_range_polyDesignCLM r x) hp

/-- Uniqueness of minimum-norm least-squares coefficients (`eq:lsqFit`). -/
theorem eq_polyLSQCoeffs_of_isLeastSquares_of_norm_le {n : ℕ} (r : ℕ)
    (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)) (y : EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin r)}
    (hp : ∀ q, ‖polyDesignCLM r x p - y‖ ≤ ‖polyDesignCLM r x q - y‖)
    (hnorm : ‖p‖ ≤ ‖polyLSQCoeffs r x y‖) : p = polyLSQCoeffs r x y :=
  (polyDesignCLM r x).eq_moorePenrose_of_isLeastSquares_of_norm_le
    (isClosed_range_polyDesignCLM r x) hp hnorm

private lemma sum_fin_ite_lt_eq {r n : ℕ} (hr : r ≤ n) (g : Fin r → ℝ) :
    (∑ k : Fin n, if hk : k.1 < r then g ⟨k.1, hk⟩ else 0) = ∑ k : Fin r, g k := by
  let f : ℕ → ℝ := fun k ↦ if hk : k < r then g ⟨k, hk⟩ else 0
  have h1 : (∑ k : Fin n, if hk : k.1 < r then g ⟨k.1, hk⟩ else 0) = ∑ k ∈ Finset.range n, f k :=
    by rw [← Fin.sum_univ_eq_sum_range f]
  have hsub : ∑ k ∈ Finset.range n, f k = ∑ k ∈ Finset.range r, f k := by
    symm; refine Finset.sum_subset (Finset.range_mono hr) fun k _ hkr ↦ ?_
    have hnk : ¬ k < r := fun hk ↦ hkr (Finset.mem_range.mpr hk); simp [f, hnk]
  rw [h1, hsub, ← Fin.sum_univ_eq_sum_range f]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [f, k.2]

/-- Isometric embedding of degree-`< r` coefficient vectors into `PolyRKHS n` for `r ≤ n`. -/
def polyEmbed {r n : ℕ} (hr : r ≤ n) : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] PolyRKHS n where
  toFun p := ⟨WithLp.toLp 2 fun k : Fin n ↦ if hk : k.1 < r then p ⟨k.1, hk⟩ else 0⟩
  map_add' p q := by
    ext k; change (if hk : k.1 < r then (p + q) ⟨k.1, hk⟩ else 0) =
      (if hk : k.1 < r then p ⟨k.1, hk⟩ else 0) + (if hk : k.1 < r then q ⟨k.1, hk⟩ else 0)
    split_ifs <;> simp
  map_smul' c p := by
    ext k; change (if hk : k.1 < r then (c • p) ⟨k.1, hk⟩ else 0) =
      c * (if hk : k.1 < r then p ⟨k.1, hk⟩ else 0)
    split_ifs <;> simp
  norm_map' p := by
    let v : PolyRKHS n :=
      ⟨WithLp.toLp 2 fun k : Fin n ↦ if hk : k.1 < r then p ⟨k.1, hk⟩ else 0⟩
    have hsq : ‖v‖ ^ 2 = ‖p‖ ^ 2 := by
      change ‖v.coeffs‖ ^ 2 = ‖p‖ ^ 2
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
      have hite : ∀ k : Fin n, v.coeffs k ^ 2 = if hk : k.1 < r then p ⟨k.1, hk⟩ ^ 2 else 0 :=
        fun k ↦ by change (if hk : k.1 < r then p ⟨k.1, hk⟩ else 0) ^ 2 = _; split_ifs <;> simp
      simp_rw [hite]; exact sum_fin_ite_lt_eq hr (fun k ↦ p k ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg p)).mp hsq

/-- Evaluation of `polyEmbed hr p` on `(-1, 1)` matches `∑ k, p_k x^k`. -/
theorem polyEmbed_apply {r n : ℕ} (hr : r ≤ n) (p : EuclideanSpace ℝ (Fin r))
    (z : ↥(Set.Ioo (-1 : ℝ) 1)) : (polyEmbed hr p) z = ∑ k : Fin r, p k * z.1 ^ k.1 := by
  rw [PolyRKHS.coe_apply]
  have hite : ∀ k : Fin n, (polyEmbed hr p).coeffs k * z.1 ^ k.1 =
      if hk : k.1 < r then p ⟨k.1, hk⟩ * z.1 ^ k.1 else 0 := fun k ↦ by
    change (if hk : k.1 < r then p ⟨k.1, hk⟩ else 0) * z.1 ^ k.1 = _; split_ifs <;> simp
  simp_rw [hite]; exact sum_fin_ite_lt_eq hr (fun k ↦ p k * z.1 ^ k.1)

/-- Least-squares polynomial `G_r^{LSQ}` embedded as an element of `PolyRKHS n` for `r ≤ n`
(`eq:lsqFit`). -/
def polyLSQ_elem {n r : ℕ} (hr : r ≤ n) (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1))
    (y : EuclideanSpace ℝ (Fin n)) : PolyRKHS n :=
  polyEmbed hr (polyLSQCoeffs r x y)

theorem polyLSQ_elem_def {n r : ℕ} (hr : r ≤ n) (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1))
    (y : EuclideanSpace ℝ (Fin n)) :
    polyLSQ_elem hr x y = polyEmbed hr (polyLSQCoeffs r x y) := by rfl

theorem polyLSQ_elem_apply {n r : ℕ} (hr : r ≤ n) (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1))
    (y : EuclideanSpace ℝ (Fin n)) (z : ↥(Set.Ioo (-1 : ℝ) 1)) :
    polyLSQ_elem hr x y z = polyLSQFun r x y z.1 := by
  rw [polyLSQ_elem_def, polyEmbed_apply, polyLSQFun_def]

/-- `polyLSQ_elem` minimizes `polyMSE` among all degree-`< r` polynomials in `PolyRKHS n`
(`eq:MSE`, `eq:lsqFit`). -/
theorem polyMSE_polyLSQ_elem_le {n r : ℕ} (hr : r ≤ n) (x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1))
    (y : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin r)) :
    polyMSE x (fun m ↦ y m) (polyLSQ_elem hr x y) ≤
      polyMSE x (fun m ↦ y m) (polyEmbed hr p) := by
  rw [polyMSE_def, polyMSE_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  simp_rw [polyLSQ_elem_apply, polyLSQFun_def, polyEmbed_apply]
  exact (polyLSQCoeffs_isLeastSquares r x y p).2

/-- When `r ≤ n` and the nodes `x : Fin n → (-1, 1)` are pairwise distinct, the Vandermonde design
operator `polyDesignCLM r x` is injective (`eq:lsqFit`). -/
theorem polyDesignCLM_injective_of_le {n r : ℕ} (hr : r ≤ n)
    {x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)} (hx : Function.Injective x) :
    Function.Injective (polyDesignCLM r x) := by
  rw [injective_iff_map_eq_zero]; intro p hp
  have hsub : ∀ j : Fin r, ∑ k : Fin r, p k * (x (Fin.castLE hr j)).1 ^ k.1 = 0 := fun j ↦ by
    simpa [polyDesignCLM_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦
      v (Fin.castLE hr j)) hp
  have hx' : Function.Injective (fun j : Fin r ↦ (x (Fin.castLE hr j)).1) := fun i j hij ↦
    Fin.ext (congrArg (Fin.val : Fin n → ℕ) (hx (Subtype.ext hij)))
  ext k; exact congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hx' hsub) k

/-- When `r ≤ n` and the nodes `x` are pairwise distinct, `polyLSQCoeffs r x y` is the unique
least-squares minimizer for `‖X p - y‖` and the discrete MSE objective (`eq:lsqFit`). -/
theorem polyLSQ_unique_of_injective {n r : ℕ} (hr : r ≤ n)
    {x : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)} (hx : Function.Injective x)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃! p : EuclideanSpace ℝ (Fin r), ∀ q : EuclideanSpace ℝ (Fin r),
      ∑ m : Fin n, (∑ k : Fin r, p k * (x m).1 ^ k.1 - y m) ^ 2 ≤
        ∑ m : Fin n, (∑ k : Fin r, q k * (x m).1 ^ k.1 - y m) ^ 2 := by
  refine ⟨polyLSQCoeffs r x y, fun q ↦ (polyLSQCoeffs_isLeastSquares r x y q).2, fun p hp ↦ ?_⟩
  have hnorm : ∀ q, ‖polyDesignCLM r x p - y‖ ≤ ‖polyDesignCLM r x q - y‖ := fun q ↦ by
    have hsq := hp q; rw [← polyDesignCLM_norm_sub_sq, ← polyDesignCLM_norm_sub_sq] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hp_proj := ((polyDesignCLM r x).norm_sub_le_iff_apply_eq_starProjection p y).mp hnorm
  have hlsq_proj := (polyDesignCLM r x).apply_moorePenrose_eq_starProjection
    (isClosed_range_polyDesignCLM r x) y
  exact polyDesignCLM_injective_of_le hr hx (hp_proj.trans hlsq_proj.symm)

end Papers.arxiv_2610_28224
