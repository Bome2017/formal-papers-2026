module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Birke, Christian Engwer, Sandra May,
   Louis Petri, Hendrik Ranocha, "An Energy-Preserving Domain of Dependence Stabilization for
   the Linear Wave Equation on Cut-Cell Meshes", arXiv:2601.19877,
   https://arxiv.org/abs/2601.19877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.CaffarelliSilvestre.Growth
public import PaperLib.NumericalAnalysis.HybridHighOrder.Mesh
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Wave Equation Fluxes, Polynomial Vectors, and Mirroring Operators

Formalizes the polynomial vector spaces `PolyVec r`, the 2D acoustic wave equation flux matrices
`A₁`, `A₂`, `Aₙ` with their symmetry and eigenvalues `0, ±c`, and the pointwise and polynomial
reflecting-wall mirroring operators `Mₙ` with skew symmetry (`eq: boundary reflection skew
symmetry`) from Section 2 of Birke, Engwer, May, Petri, and Ranocha (`arXiv:2601.19877`).

## Main declarations

* `Papers.arxiv_2601_19877.PolyVec`, `evalPolyVec`, `contDiff_evalPolyVec`,
  `eq_zero_of_evalEuclidean_eqOn_open`, `eq_of_evalPolyVec_eqOn_open`
* `Papers.arxiv_2601_19877.fluxMat1`, `fluxMat2`, `dirFluxMat`, `physFlux`, `dirFlux`,
  `inner_dirFlux_symm`, `isSymm_dirFluxMat`, `hasEigenvalue_dirFluxMat`
* `Papers.arxiv_2601_19877.mirrorState`, `mirrorState_involutive`, `inner_mirrorState_symm`,
  `inner_dirFlux_mirrorState`, `inner_dirFlux_mirrorState_self`,
  `projHyperplane`, `mirrorPolyVec`, `evalPolyVec_mirrorPolyVec`,
  `evalPolyVec_mirrorPolyVec_on_hyperplane`, `mirrorPolyVec_involutive`

## Source correspondence

* `main.tex`:
  `eq:state-vector`, `eq:physical-flux`, `eq: directional flux matrix`,
  `eq: reflecting wall boundary operator`, `eq: generalized reflecting wall boundary operator`,
  `eq: boundary reflection skew symmetry`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Matrix Metric Module PaperLib.Analysis.PDE.CaffarelliSilvestre Set TauCeti TauCeti.PDE
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2601_19877

/-! ### 1. Polynomial Vector Fields on `EuclideanSpace ℝ (Fin 2)` -/

section PolyVec

/-- Vector-valued polynomials of total degree at most `r` in two spatial variables. -/
abbrev PolyVec (r : ℕ) : Type :=
  Fin 3 → HybridHighOrder.polySpace 2 r

/-- Evaluate a polynomial state vector `u : PolyVec r` at `x : EuclideanSpace ℝ (Fin 2)`. -/
def evalPolyVec {r : ℕ} (u : PolyVec r) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun a ↦ evalEuclidean (u a : MvPolynomial (Fin 2) ℝ) x

theorem evalPolyVec_def {r : ℕ} (u : PolyVec r) (x : EuclideanSpace ℝ (Fin 2)) :
    evalPolyVec u x =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun a ↦ evalEuclidean (u a : MvPolynomial (Fin 2) ℝ) x :=
  by rfl

@[simp, grind =]
theorem evalPolyVec_apply {r : ℕ} (u : PolyVec r) (x : EuclideanSpace ℝ (Fin 2)) (a : Fin 3) :
    evalPolyVec u x a = evalEuclidean (u a : MvPolynomial (Fin 2) ℝ) x := by
  rfl

@[simp, grind =]
theorem evalPolyVec_zero (r : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    evalPolyVec (0 : PolyVec r) x = 0 := by
  ext a; simp [evalEuclidean_def]

@[simp, grind =]
theorem evalPolyVec_add {r : ℕ} (u v : PolyVec r) (x : EuclideanSpace ℝ (Fin 2)) :
    evalPolyVec (u + v) x = evalPolyVec u x + evalPolyVec v x := by
  ext a; simp [evalEuclidean_def]

@[simp, grind =]
theorem evalPolyVec_sub {r : ℕ} (u v : PolyVec r) (x : EuclideanSpace ℝ (Fin 2)) :
    evalPolyVec (u - v) x = evalPolyVec u x - evalPolyVec v x := by
  ext a; simp [evalEuclidean_def]

@[simp, grind =]
theorem evalPolyVec_neg {r : ℕ} (u : PolyVec r) (x : EuclideanSpace ℝ (Fin 2)) :
    evalPolyVec (-u) x = -evalPolyVec u x := by
  ext a; simp [evalEuclidean_def]

@[simp, grind =]
theorem evalPolyVec_smul {r : ℕ} (k : ℝ) (u : PolyVec r) (x : EuclideanSpace ℝ (Fin 2)) :
    evalPolyVec (k • u) x = k • evalPolyVec u x := by
  ext a; simp [evalEuclidean_def]

/-- Evaluating a `PolyVec r` defines a `C^n` map `ℝ² → ℝ³`. -/
theorem contDiff_evalPolyVec {r : ℕ} (u : PolyVec r) (n : WithTop ℕ∞) :
    ContDiff ℝ n (evalPolyVec u) := by
  let L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap
  have hpi : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦
      fun a : Fin 3 ↦ evalEuclidean (u a : MvPolynomial (Fin 2) ℝ) x) :=
    contDiff_pi.2 fun a ↦ contDiff_evalEuclidean (u a : MvPolynomial (Fin 2) ℝ) n
  have heq : evalPolyVec u = L ∘ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      fun a : Fin 3 ↦ evalEuclidean (u a : MvPolynomial (Fin 2) ℝ) x) := by
    ext x a; rfl
  rw [heq]
  exact L.contDiff.comp hpi

/-- Evaluating a `PolyVec r` is continuous. -/
theorem continuous_evalPolyVec {r : ℕ} (u : PolyVec r) : Continuous (evalPolyVec u) :=
  (contDiff_evalPolyVec u 0).continuous

/-- Evaluating a `PolyVec r` is differentiable everywhere. -/
theorem differentiable_evalPolyVec {r : ℕ} (u : PolyVec r) : Differentiable ℝ (evalPolyVec u) :=
  (contDiff_evalPolyVec u 1).differentiable (by norm_num)

/-- If a multivariate polynomial vanishes on a nonempty open set `U ⊆ EuclideanSpace ℝ (Fin d)`,
then it is identically zero. -/
theorem eq_zero_of_evalEuclidean_eqOn_open {d : ℕ} {p : MvPolynomial (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUo : IsOpen U) (hUne : U.Nonempty)
    (h0 : ∀ x ∈ U, evalEuclidean p x = 0) : p = 0 := by
  apply evalEuclidean_injective
  ext y
  rw [evalEuclidean_def (0 : MvPolynomial (Fin d) ℝ) y, map_zero]
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo x₀ hx₀
  let e : EuclideanSpace ℝ (Fin d) := y - x₀
  by_cases he : e = 0
  · have hy : y = x₀ := sub_eq_zero.1 he
    simpa [hy] using h0 x₀ hx₀
  · let q : Polynomial ℝ := polyAlongLine x₀ e p
    have hq_zero : q = 0 := by
      by_contra hqne
      let N := q.natDegree + 1
      let t : Fin N → ℝ := fun k ↦ ((k : ℝ) + 1) * (δ / (2 * (N : ℝ) * ‖e‖))
      have ht_inj : Function.Injective t := fun i j hij ↦ by
        have hpos : 0 < δ / (2 * (N : ℝ) * ‖e‖) := by positivity
        have h' : (i : ℝ) + 1 = (j : ℝ) + 1 := mul_right_cancel₀ hpos.ne' hij
        exact Fin.ext (by exact_mod_cast add_right_cancel h')
      have ht_root : ∀ k : Fin N, q.eval (t k) = 0 := fun k ↦ by
        rw [eval_polyAlongLine]
        apply h0
        apply hball
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have hk_le : (k : ℝ) + 1 ≤ (N : ℝ) := by
          have : k.1 + 1 ≤ N := k.isLt
          exact_mod_cast this
        calc t k * ‖e‖
            = ((k : ℝ) + 1) / (N : ℝ) * (δ / 2) := by
              dsimp [t]; field_simp
          _ ≤ 1 * (δ / 2) := by
              gcongr; exact (div_le_one (by positivity)).2 hk_le
          _ < δ := by linarith
      have hsub : Finset.image t Finset.univ ⊆ q.roots.toFinset := by
        intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨k, _, rfl⟩ := hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hqne]
        exact ht_root k
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ ht_inj, Finset.card_fin] at hcard
      have hle := q.roots.toFinset_card_le.trans (Polynomial.card_roots' q)
      omega
    have hev := congrArg (fun r : Polynomial ℝ ↦ r.eval 1) hq_zero
    simpa [q, e, eval_polyAlongLine] using hev

/-- Two `PolyVec r` agreeing on a nonempty open set are equal. -/
theorem eq_of_evalPolyVec_eqOn_open {r : ℕ} {u v : PolyVec r}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hUo : IsOpen U) (hUne : U.Nonempty)
    (heq : ∀ x ∈ U, evalPolyVec u x = evalPolyVec v x) : u = v := by
  ext a : 1
  apply Subtype.ext
  rw [← sub_eq_zero]
  apply eq_zero_of_evalEuclidean_eqOn_open hUo hUne
  intro x hx
  have ha := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w a) (heq x hx)
  simpa [evalEuclidean_def] using sub_eq_zero.2 ha

end PolyVec

/-! ### 2. Physical Fluxes `A₁`, `A₂`, `Aₙ` and Eigenvalues -/

section PhysicalFlux

/-- First physical flux matrix `A₁` for the 2D acoustic wave equation with sound speed `c`. -/
def fluxMat1 (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then c
    else if i = 1 ∧ j = 0 then c
    else 0

/-- Second physical flux matrix `A₂` for the 2D acoustic wave equation with sound speed `c`. -/
def fluxMat2 (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then c
    else if i = 2 ∧ j = 0 then c
    else 0

/-- Directional flux matrix `Aₙ = n₀ A₁ + n₁ A₂` along `n : EuclideanSpace ℝ (Fin 2)`. -/
def dirFluxMat (c : ℝ) (n : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  n 0 • fluxMat1 c + n 1 • fluxMat2 c

theorem fluxMat1_def (c : ℝ) :
    fluxMat1 c = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then c else if i = 1 ∧ j = 0 then c else 0 := by rfl

theorem fluxMat2_def (c : ℝ) :
    fluxMat2 c = Matrix.of fun i j ↦
      if i = 0 ∧ j = 2 then c else if i = 2 ∧ j = 0 then c else 0 := by rfl

theorem dirFluxMat_def (c : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    dirFluxMat c n = n 0 • fluxMat1 c + n 1 • fluxMat2 c := by rfl

@[simp, grind =]
theorem fluxMat1_apply (c : ℝ) (i j : Fin 3) :
    fluxMat1 c i j = if i = 0 ∧ j = 1 then c else if i = 1 ∧ j = 0 then c else 0 := by rfl

@[simp, grind =]
theorem fluxMat2_apply (c : ℝ) (i j : Fin 3) :
    fluxMat2 c i j = if i = 0 ∧ j = 2 then c else if i = 2 ∧ j = 0 then c else 0 := by rfl

@[simp, grind =]
theorem dirFluxMat_apply (c : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (i j : Fin 3) :
    dirFluxMat c n i j = n 0 * fluxMat1 c i j + n 1 * fluxMat2 c i j := by rfl

theorem isSymm_fluxMat1 (c : ℝ) : (fluxMat1 c).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem isSymm_fluxMat2 (c : ℝ) : (fluxMat2 c).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem isSymm_dirFluxMat (c : ℝ) (n : EuclideanSpace ℝ (Fin 2)) : (dirFluxMat c n).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Component flux operator `f_k(u) = A_k u` on `EuclideanSpace ℝ (Fin 3)` for `k : Fin 2`. -/
def physFlux (c : ℝ) (k : Fin 2) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ((if k = 0 then fluxMat1 c else fluxMat2 c) *ᵥ u.ofLp)
  map_add' u v := by ext a; simp [Matrix.mulVec_add]
  map_smul' r u := by ext a; simp [Matrix.mulVec_smul]

theorem physFlux_def (c : ℝ) (k : Fin 2) (u : EuclideanSpace ℝ (Fin 3)) :
    physFlux c k u = (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ((if k = 0 then fluxMat1 c else fluxMat2 c) *ᵥ u.ofLp) := by rfl

/-- Directional flux operator `fₙ(u) = Aₙ u = n₀ f₀(u) + n₁ f₁(u)` on `ℝ³`. -/
def dirFlux (c : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  n 0 • physFlux c 0 + n 1 • physFlux c 1

theorem dirFlux_def (c : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    dirFlux c n = n 0 • physFlux c 0 + n 1 • physFlux c 1 := by rfl

@[simp, grind =]
theorem physFlux_zero_apply (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    physFlux c 0 u a =
      if a = 0 then c * u 1 else if a = 1 then c * u 0 else 0 := by
  fin_cases a <;> simp [physFlux_def, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem physFlux_one_apply (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    physFlux c 1 u a =
      if a = 0 then c * u 2 else if a = 2 then c * u 0 else 0 := by
  fin_cases a <;> simp [physFlux_def, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem dirFlux_apply (c : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    dirFlux c n u a =
      if a = 0 then c * (n 0 * u 1 + n 1 * u 2)
      else if a = 1 then c * n 0 * u 0
      else c * n 1 * u 0 := by
  fin_cases a <;> simp [dirFlux_def] <;> ring

theorem dirFlux_eq_mulVec (c : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 3)) :
    dirFlux c n u = (WithLp.equiv 2 (Fin 3 → ℝ)).symm (dirFluxMat c n *ᵥ u.ofLp) := by
  ext a
  fin_cases a
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp only [Fin.mk_one, dirFlux_apply, one_ne_zero, ite_false, ite_true,
      WithLp.equiv_symm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      dirFluxMat_apply, fluxMat1_apply, fluxMat2_apply, Fin.isValue,
      (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
      false_and, true_and]
    ring
  · simp only [Fin.reduceFinMk, dirFlux_apply, (by decide : (2 : Fin 3) ≠ 0),
      (by decide : (2 : Fin 3) ≠ 1), ite_false, ite_true, WithLp.equiv_symm_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, dirFluxMat_apply, fluxMat1_apply, fluxMat2_apply,
      Fin.isValue, one_ne_zero, false_and, true_and]
    ring

@[simp, grind =]
theorem dirFlux_neg (c : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    dirFlux c (-n) = -dirFlux c n := by
  ext u a
  fin_cases a <;> simp
  ring

@[simp, grind =]
theorem dirFlux_add_normal (c : ℝ) (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) :
    dirFlux c (n₁ + n₂) = dirFlux c n₁ + dirFlux c n₂ := by
  ext u a
  fin_cases a <;> simp <;> ring

@[simp, grind =]
theorem dirFlux_smul_normal (c r : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    dirFlux c (r • n) = r • dirFlux c n := by
  ext u a
  fin_cases a <;> simp <;> ring

/-- Symmetry of `physFlux c k` with respect to the Euclidean inner product on `ℝ³`. -/
theorem inner_physFlux_symm (c : ℝ) (k : Fin 2) (u w : EuclideanSpace ℝ (Fin 3)) :
    ⟪physFlux c k u, w⟫ = ⟪u, physFlux c k w⟫ := by
  fin_cases k <;>
    simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three] <;> ring

/-- Symmetry of `dirFlux c n` with respect to the Euclidean inner product on `ℝ³`. -/
theorem inner_dirFlux_symm (c : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (u w : EuclideanSpace ℝ (Fin 3)) :
    ⟪dirFlux c n u, w⟫ = ⟪u, dirFlux c n w⟫ := by
  simp only [dirFlux_def, LinearMap.add_apply, LinearMap.smul_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_physFlux_symm]

/-- Explicit eigenvectors of `dirFluxMat c n` for eigenvalues `0`, `c`, and `-c` when `‖n‖ = 1`,
giving the exact spectrum `{0, c, -c}` with spectral radius `|c|`. -/
theorem hasEigenvalue_dirFluxMat {c : ℝ} {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (μ : ℝ) :
    Module.End.HasEigenvalue (dirFluxMat c n).toLin' μ ↔ μ = 0 ∨ μ = c ∨ μ = -c := by
  have hnorm2 : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have hsq : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
    simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
  constructor
  · intro hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have h0 : n 0 * c * v 1 + n 1 * c * v 2 = μ * v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv_mem 0
    have h1 : n 0 * c * v 0 = μ * v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv_mem 1
    have h2 : n 1 * c * v 0 = μ * v 2 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv_mem 2
    by_cases hμ0 : μ = 0
    · exact Or.inl hμ0
    · right
      have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv_ne (by
        ext i; fin_cases i
        · exact hv0
        · exact mul_left_cancel₀ hμ0 (by simpa [hv0] using h1.symm)
        · exact mul_left_cancel₀ hμ0 (by simpa [hv0] using h2.symm))
      have hsq : μ ^ 2 * v 0 = c ^ 2 * v 0 := by
        calc μ ^ 2 * v 0 = μ * (μ * v 0) := by ring
          _ = μ * (n 0 * c * v 1 + n 1 * c * v 2) := by rw [← h0]
          _ = n 0 * c * (μ * v 1) + n 1 * c * (μ * v 2) := by ring
          _ = n 0 * c * (n 0 * c * v 0) + n 1 * c * (n 1 * c * v 0) := by rw [← h1, ← h2]
          _ = c ^ 2 * (n 0 ^ 2 + n 1 ^ 2) * v 0 := by ring
          _ = c ^ 2 * v 0 := by rw [hnorm2]; ring
      exact sq_eq_sq_iff_eq_or_eq_neg.1 (mul_right_cancel₀ hv0 hsq)
  · intro h
    rcases h with h | h | h <;> rw [h]
    · have hn_ne : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
        by_contra h
        push Not at h
        rw [h.1, h.2] at hnorm2
        norm_num at hnorm2
      let v₀ : Fin 3 → ℝ := ![0, -n 1, n 0]
      have hv₀ : v₀ ≠ 0 := fun h ↦ by
        rcases hn_ne with h0 | h1
        · exact h0 (by simpa [v₀] using congrFun h 2)
        · exact h1 (neg_eq_zero.1 (by simpa [v₀] using congrFun h 1))
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv₀⟩
      rw [Module.End.mem_eigenspace_iff, zero_smul]
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v₀]; ring
    · let v₁ : Fin 3 → ℝ := ![1, n 0, n 1]
      have hv₁ : v₁ ≠ 0 := fun h ↦ by
        have := congrFun h 0
        simp [v₁] at this
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv₁⟩
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i
      · suffices n 0 * c * n 0 + n 1 * c * n 1 = c by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v₁] using this
        calc n 0 * c * n 0 + n 1 * c * n 1 = c * (n 0 ^ 2 + n 1 ^ 2) := by ring
          _ = c := by rw [hnorm2, mul_one]
      · simp [Matrix.mulVec, dotProduct, v₁]; ring
      · simp [Matrix.mulVec, dotProduct, v₁]; ring
    · let v₂ : Fin 3 → ℝ := ![1, -n 0, -n 1]
      have hv₂ : v₂ ≠ 0 := fun h ↦ by
        have := congrFun h 0
        simp [v₂] at this
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv₂⟩
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i
      · suffices -(n 0 * c * n 0) + -(n 1 * c * n 1) = -c by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v₂] using this
        calc -(n 0 * c * n 0) + -(n 1 * c * n 1) = -c * (n 0 ^ 2 + n 1 ^ 2) := by ring
          _ = -c := by rw [hnorm2, mul_one]
      · simp [Matrix.mulVec, dotProduct, v₂]; ring
      · simp [Matrix.mulVec, dotProduct, v₂]; ring

end PhysicalFlux

/-! ### 3. Mirroring Operators `Mₙ` and Skew Symmetry -/

section Mirroring

/-- Pointwise reflecting-wall mirroring operator `Mₙ(p, v) = (p, v - 2 (v · n) n)`. -/
def mirrorState (n : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun a ↦
    if a = 0 then u 0
    else if a = 1 then u 1 - 2 * (u 1 * n 0 + u 2 * n 1) * n 0
    else u 2 - 2 * (u 1 * n 0 + u 2 * n 1) * n 1
  map_add' u v := by
    ext a; fin_cases a <;> simp <;> ring
  map_smul' r u := by
    ext a; fin_cases a <;> simp <;> ring

theorem mirrorState_def (n : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 3)) :
    mirrorState n u = (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun a ↦
      if a = 0 then u 0
      else if a = 1 then u 1 - 2 * (u 1 * n 0 + u 2 * n 1) * n 0
      else u 2 - 2 * (u 1 * n 0 + u 2 * n 1) * n 1 := by rfl

@[simp, grind =]
theorem mirrorState_apply_zero (n : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 3)) :
    mirrorState n u 0 = u 0 := by rfl

@[simp, grind =]
theorem mirrorState_apply_one (n : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 3)) :
    mirrorState n u 1 = u 1 - 2 * (u 1 * n 0 + u 2 * n 1) * n 0 := by rfl

@[simp, grind =]
theorem mirrorState_apply_two (n : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 3)) :
    mirrorState n u 2 = u 2 - 2 * (u 1 * n 0 + u 2 * n 1) * n 1 := by rfl

/-- When `‖n‖ = 1`, `mirrorState n` is an involution. -/
theorem mirrorState_involutive {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (u : EuclideanSpace ℝ (Fin 3)) :
    mirrorState n (mirrorState n u) = u := by
  have hnorm2 : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have hsq : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
    simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
  ext a
  fin_cases a
  · simp
  · simp only [Fin.mk_one, mirrorState_apply_one, mirrorState_apply_two]
    calc u 1 - 2 * (u 1 * n 0 + u 2 * n 1) * n 0 -
          2 * ((u 1 - 2 * (u 1 * n 0 + u 2 * n 1) * n 0) * n 0 +
               (u 2 - 2 * (u 1 * n 0 + u 2 * n 1) * n 1) * n 1) * n 0
        = u 1 - 4 * (u 1 * n 0 + u 2 * n 1) * n 0 * (1 - (n 0 ^ 2 + n 1 ^ 2)) := by ring
      _ = u 1 := by rw [hnorm2]; ring
  · simp only [Fin.reduceFinMk, mirrorState_apply_one, mirrorState_apply_two]
    calc u 2 - 2 * (u 1 * n 0 + u 2 * n 1) * n 1 -
          2 * ((u 1 - 2 * (u 1 * n 0 + u 2 * n 1) * n 0) * n 0 +
               (u 2 - 2 * (u 1 * n 0 + u 2 * n 1) * n 1) * n 1) * n 1
        = u 2 - 4 * (u 1 * n 0 + u 2 * n 1) * n 1 * (1 - (n 0 ^ 2 + n 1 ^ 2)) := by ring
      _ = u 2 := by rw [hnorm2]; ring

/-- Consistency of `mirrorState n` with the reflecting wall boundary condition `v · n = 0`. -/
theorem mirrorState_eq_self_of_vel_dot_zero {n : EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 3)} (hvn : u 1 * n 0 + u 2 * n 1 = 0) :
    mirrorState n u = u := by
  ext a; fin_cases a <;> simp [hvn]

/-- `mirrorState n` is symmetric with respect to the Euclidean inner product on `ℝ³`. -/
theorem inner_mirrorState_symm (n : EuclideanSpace ℝ (Fin 2))
    (u w : EuclideanSpace ℝ (Fin 3)) :
    ⟪mirrorState n u, w⟫ = ⟪u, mirrorState n w⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    mirrorState_apply_zero, mirrorState_apply_one, mirrorState_apply_two]
  ring

/-- Skew symmetry of `Aₙ ∘ Mₙ` for unit normals (`eq: boundary reflection skew symmetry`):
`⟨Aₙ Mₙ(u), w⟩ = -⟨Aₙ u, Mₙ(w)⟩`. -/
theorem inner_dirFlux_mirrorState (c : ℝ) {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (u w : EuclideanSpace ℝ (Fin 3)) :
    ⟪dirFlux c n (mirrorState n u), w⟫ = -⟪dirFlux c n u, mirrorState n w⟫ := by
  have hnorm2 : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have hsq : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
    simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    dirFlux_apply, Fin.isValue, ite_true, one_ne_zero, ite_false,
    (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
    mirrorState_apply_zero, mirrorState_apply_one, mirrorState_apply_two]
  have h1 : n 0 * (u 1 - 2 * (u 1 * n 0 + u 2 * n 1) * n 0) +
      n 1 * (u 2 - 2 * (u 1 * n 0 + u 2 * n 1) * n 1) =
      -(u 1 * n 0 + u 2 * n 1) := by
    calc n 0 * (u 1 - 2 * (u 1 * n 0 + u 2 * n 1) * n 0) +
          n 1 * (u 2 - 2 * (u 1 * n 0 + u 2 * n 1) * n 1)
        = (u 1 * n 0 + u 2 * n 1) * (1 - 2 * (n 0 ^ 2 + n 1 ^ 2)) := by ring
      _ = -(u 1 * n 0 + u 2 * n 1) := by rw [hnorm2]; ring
  have h2 : (w 1 - 2 * (w 1 * n 0 + w 2 * n 1) * n 0) * n 0 +
      (w 2 - 2 * (w 1 * n 0 + w 2 * n 1) * n 1) * n 1 =
      -(w 1 * n 0 + w 2 * n 1) := by
    calc (w 1 - 2 * (w 1 * n 0 + w 2 * n 1) * n 0) * n 0 +
          (w 2 - 2 * (w 1 * n 0 + w 2 * n 1) * n 1) * n 1
        = (w 1 * n 0 + w 2 * n 1) * (1 - 2 * (n 0 ^ 2 + n 1 ^ 2)) := by ring
      _ = -(w 1 * n 0 + w 2 * n 1) := by rw [hnorm2]; ring
  calc w 0 * (c * (n 0 * (u 1 - 2 * (u 1 * n 0 + u 2 * n 1) * n 0) +
        n 1 * (u 2 - 2 * (u 1 * n 0 + u 2 * n 1) * n 1))) +
        w 1 * (c * n 0 * u 0) + w 2 * (c * n 1 * u 0)
      = w 0 * (c * -(u 1 * n 0 + u 2 * n 1)) +
        c * u 0 * (w 1 * n 0 + w 2 * n 1) := by rw [h1]; ring
    _ = -w 0 * (c * (u 1 * n 0 + u 2 * n 1)) -
        c * u 0 * ((w 1 - 2 * (w 1 * n 0 + w 2 * n 1) * n 0) * n 0 +
          (w 2 - 2 * (w 1 * n 0 + w 2 * n 1) * n 1) * n 1) := by rw [h2]; ring
    _ = -(w 0 * (c * (n 0 * u 1 + n 1 * u 2)) +
        (w 1 - 2 * (w 1 * n 0 + w 2 * n 1) * n 0) * (c * n 0 * u 0) +
        (w 2 - 2 * (w 1 * n 0 + w 2 * n 1) * n 1) * (c * n 1 * u 0)) := by ring

/-- Diagonal consequence of skew symmetry: `⟨Aₙ Mₙ(u), u⟩ = 0` for all `u : ℝ³`. -/
theorem inner_dirFlux_mirrorState_self (c : ℝ) {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (u : EuclideanSpace ℝ (Fin 3)) :
    ⟪dirFlux c n (mirrorState n u), u⟫ = 0 := by
  have h := inner_dirFlux_mirrorState c hn u u
  rw [inner_dirFlux_symm c n u (mirrorState n u),
    real_inner_comm (dirFlux c n (mirrorState n u)) u] at h
  linarith

/-- Coordinate polynomials for the orthogonal projection `x ↦ x - (⟪x, n⟫ - offset) n`
onto the hyperplane `{x | ⟪x, n⟫ = offset}`. -/
def projHyperplaneCoordPoly (n : EuclideanSpace ℝ (Fin 2)) (offset : ℝ) (k : Fin 2) :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X k -
    (MvPolynomial.C (n 0) * MvPolynomial.X 0 + MvPolynomial.C (n 1) * MvPolynomial.X 1 -
      MvPolynomial.C offset) * MvPolynomial.C (n k)

theorem projHyperplaneCoordPoly_totalDegree_le_one (n : EuclideanSpace ℝ (Fin 2)) (offset : ℝ)
    (k : Fin 2) : (projHyperplaneCoordPoly n offset k).totalDegree ≤ 1 := by
  dsimp [projHyperplaneCoordPoly]
  have hXk : (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_X k).le
  have hX0 : (MvPolynomial.C (n 0) * MvPolynomial.X 0 :
      MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (n 0)) (MvPolynomial.X (0 : Fin 2))
    have h2 := MvPolynomial.totalDegree_C (σ := Fin 2) (n 0)
    have h3 := MvPolynomial.totalDegree_X (R := ℝ) (0 : Fin 2)
    omega
  have hX1 : (MvPolynomial.C (n 1) * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (n 1)) (MvPolynomial.X (1 : Fin 2))
    have h2 := MvPolynomial.totalDegree_C (σ := Fin 2) (n 1)
    have h3 := MvPolynomial.totalDegree_X (R := ℝ) (1 : Fin 2)
    omega
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hXk ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : (MvPolynomial.C (n k) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 0 :=
    (MvPolynomial.totalDegree_C (n k)).le
  have hCoff : (MvPolynomial.C offset : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_C offset).le.trans (by norm_num)
  have hlin : (MvPolynomial.C (n 0) * MvPolynomial.X 0 +
      MvPolynomial.C (n 1) * MvPolynomial.X 1 -
      MvPolynomial.C offset : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le hX0 hX1)) hCoff)
  omega

@[simp]
theorem evalEuclidean_projHyperplaneCoordPoly (n : EuclideanSpace ℝ (Fin 2)) (offset : ℝ)
    (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    evalEuclidean (projHyperplaneCoordPoly n offset k) x =
      x k - (⟪x, n⟫ - offset) * n k := by
  simp [evalEuclidean_def, projHyperplaneCoordPoly, PiLp.inner_apply, RCLike.inner_apply,
    Fin.sum_univ_two]

/-- Orthogonal projection of `x` onto `{y | ⟪y, n⟫ = offset}`. -/
def projHyperplane (n : EuclideanSpace ℝ (Fin 2)) (offset : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x - (⟪x, n⟫ - offset) • n

theorem projHyperplane_def (n : EuclideanSpace ℝ (Fin 2)) (offset : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    projHyperplane n offset x = x - (⟪x, n⟫ - offset) • n := by rfl

@[simp]
theorem projHyperplane_apply (n : EuclideanSpace ℝ (Fin 2)) (offset : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    projHyperplane n offset x k = x k - (⟪x, n⟫ - offset) * n k := by rfl

theorem projHyperplane_eq_self {n : EuclideanSpace ℝ (Fin 2)} {offset : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ⟪x, n⟫ = offset) :
    projHyperplane n offset x = x := by
  simp [projHyperplane_def, hx]

/-- Pull back a scalar polynomial `q ∈ PolySpace 2 r` along `projHyperplane n offset`. -/
def pullbackProjPoly (n : EuclideanSpace ℝ (Fin 2)) (offset : ℝ) {r : ℕ}
    (q : HybridHighOrder.polySpace 2 r) : HybridHighOrder.polySpace 2 r :=
  ⟨MvPolynomial.aeval (projHyperplaneCoordPoly n offset) (q : MvPolynomial (Fin 2) ℝ),
    MvPolynomial.aeval_mem_restrictTotalDegree
      (projHyperplaneCoordPoly_totalDegree_le_one n offset) q.2⟩

theorem pullbackProjPoly_add (n : EuclideanSpace ℝ (Fin 2)) (offset : ℝ) {r : ℕ}
    (p q : HybridHighOrder.polySpace 2 r) :
    pullbackProjPoly n offset (p + q) =
      pullbackProjPoly n offset p + pullbackProjPoly n offset q := by
  apply Subtype.ext
  simp [pullbackProjPoly, map_add]

theorem pullbackProjPoly_smul (n : EuclideanSpace ℝ (Fin 2)) (offset : ℝ) {r : ℕ}
    (c : ℝ) (q : HybridHighOrder.polySpace 2 r) :
    pullbackProjPoly n offset (c • q) = c • pullbackProjPoly n offset q := by
  apply Subtype.ext
  change MvPolynomial.aeval (projHyperplaneCoordPoly n offset) (c • (q : MvPolynomial (Fin 2) ℝ)) =
    c • MvPolynomial.aeval (projHyperplaneCoordPoly n offset) (q : MvPolynomial (Fin 2) ℝ)
  exact map_smul (MvPolynomial.aeval (projHyperplaneCoordPoly n offset)) c _

@[simp]
theorem evalEuclidean_pullbackProjPoly (n : EuclideanSpace ℝ (Fin 2)) (offset : ℝ) {r : ℕ}
    (q : HybridHighOrder.polySpace 2 r) (x : EuclideanSpace ℝ (Fin 2)) :
    evalEuclidean (pullbackProjPoly n offset q : MvPolynomial (Fin 2) ℝ) x =
      evalEuclidean (q : MvPolynomial (Fin 2) ℝ) (projHyperplane n offset x) := by
  change MvPolynomial.eval x.ofLp
      (MvPolynomial.aeval (projHyperplaneCoordPoly n offset) (q : MvPolynomial (Fin 2) ℝ)) =
    MvPolynomial.eval (projHyperplane n offset x).ofLp (q : MvPolynomial (Fin 2) ℝ)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  have hcomp : (MvPolynomial.eval x.ofLp).comp (algebraMap ℝ (MvPolynomial (Fin 2) ℝ)) =
      RingHom.id ℝ := by
    ext c
    simp
  have hfun : (fun k ↦ MvPolynomial.eval x.ofLp (projHyperplaneCoordPoly n offset k)) =
      (projHyperplane n offset x).ofLp := by
    ext k
    have h := evalEuclidean_projHyperplaneCoordPoly n offset k x
    simpa [evalEuclidean_def] using h
  rw [hcomp, hfun]
  rfl

/-- Generalized polynomial mirroring operator (`eq: generalized reflecting wall boundary operator`):
maps `(p, v)` to `x ↦ (p(x), v(x) - 2 (v(x^⊥) · n) n)` in `PolyVec r`. -/
def mirrorPolyVec {r : ℕ} (n : EuclideanSpace ℝ (Fin 2)) (offset : ℝ) :
    PolyVec r →ₗ[ℝ] PolyVec r where
  toFun u := fun a ↦
    if a = 0 then u 0
    else if a = 1 then
      u 1 - (2 * n 0) • (n 0 • pullbackProjPoly n offset (u 1) +
        n 1 • pullbackProjPoly n offset (u 2))
    else
      u 2 - (2 * n 1) • (n 0 • pullbackProjPoly n offset (u 1) +
        n 1 • pullbackProjPoly n offset (u 2))
  map_add' u v := by
    ext a : 1
    fin_cases a
    · simp
    · simp only [Fin.mk_one, Pi.add_apply, one_ne_zero, ite_false, ite_true,
        pullbackProjPoly_add, smul_add]
      abel
    · simp only [Fin.reduceFinMk, Pi.add_apply, (by decide : (2 : Fin 3) ≠ 0),
        (by decide : (2 : Fin 3) ≠ 1), ite_false, pullbackProjPoly_add, smul_add]
      abel
  map_smul' c u := by
    ext a : 1
    fin_cases a
    · simp
    · simp only [Fin.mk_one, Pi.smul_apply, RingHom.id_apply, one_ne_zero, ite_false, ite_true,
        pullbackProjPoly_smul, smul_sub, smul_add, smul_comm c]
    · simp only [Fin.reduceFinMk, Pi.smul_apply, RingHom.id_apply,
        (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ite_false,
        pullbackProjPoly_smul, smul_sub, smul_add, smul_comm c]

theorem evalPolyVec_mirrorPolyVec {r : ℕ} (n : EuclideanSpace ℝ (Fin 2)) (offset : ℝ)
    (u : PolyVec r) (x : EuclideanSpace ℝ (Fin 2)) :
    evalPolyVec (mirrorPolyVec n offset u) x =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun a ↦
        if a = 0 then evalPolyVec u x 0
        else if a = 1 then
          evalPolyVec u x 1 -
            2 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
                 evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 0
        else
          evalPolyVec u x 2 -
            2 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
                 evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 1 := by
  ext a
  fin_cases a
  · simp [mirrorPolyVec]
  · simp [mirrorPolyVec]; ring
  · simp [mirrorPolyVec]; ring

/-- On the reflecting hyperplane `{x | ⟪x, n⟫ = offset}`, `mirrorPolyVec` coincides with
the pointwise mirroring operator `mirrorState n`. -/
theorem evalPolyVec_mirrorPolyVec_on_hyperplane {r : ℕ} {n : EuclideanSpace ℝ (Fin 2)}
    {offset : ℝ} (u : PolyVec r) {x : EuclideanSpace ℝ (Fin 2)} (hx : ⟪x, n⟫ = offset) :
    evalPolyVec (mirrorPolyVec n offset u) x = mirrorState n (evalPolyVec u x) := by
  rw [evalPolyVec_mirrorPolyVec, projHyperplane_eq_self hx]
  ext a; fin_cases a <;> simp

/-- When `‖n‖ = 1`, `mirrorPolyVec n offset` is an involution on `PolyVec r`. -/
theorem mirrorPolyVec_involutive {r : ℕ} {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (offset : ℝ) (u : PolyVec r) :
    mirrorPolyVec n offset (mirrorPolyVec n offset u) = u := by
  apply eq_of_evalPolyVec_eqOn_open isOpen_univ ⟨0, trivial⟩
  intro x _
  have hnorm2 : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have hsq : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
    simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
  have hproj_mem : ⟪projHyperplane n offset x, n⟫ = offset := by
    simp only [projHyperplane_def, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    ring
  have h1 := evalPolyVec_mirrorPolyVec n offset (mirrorPolyVec n offset u) x
  have h2 := evalPolyVec_mirrorPolyVec n offset u x
  have h3 := evalPolyVec_mirrorPolyVec_on_hyperplane u hproj_mem
  rw [h1]
  ext a; fin_cases a
  · simp [h2]
  · have h21 : evalPolyVec (mirrorPolyVec n offset u) x 1 = evalPolyVec u x 1 -
        2 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
             evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 0 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) h2
    have h31 : evalPolyVec (mirrorPolyVec n offset u) (projHyperplane n offset x) 1 =
        evalPolyVec u (projHyperplane n offset x) 1 -
          2 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
               evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 0 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) h3
    have h32 : evalPolyVec (mirrorPolyVec n offset u) (projHyperplane n offset x) 2 =
        evalPolyVec u (projHyperplane n offset x) 2 -
          2 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
               evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 1 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) h3
    change evalPolyVec (mirrorPolyVec n offset u) x 1 -
        2 * (evalPolyVec (mirrorPolyVec n offset u) (projHyperplane n offset x) 1 * n 0 +
             evalPolyVec (mirrorPolyVec n offset u) (projHyperplane n offset x) 2 * n 1) * n 0 =
      evalPolyVec u x 1
    rw [h21, h31, h32]
    calc evalPolyVec u x 1 -
          2 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
               evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 0 -
          2 * ((evalPolyVec u (projHyperplane n offset x) 1 -
                2 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
                     evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 0) * n 0 +
               (evalPolyVec u (projHyperplane n offset x) 2 -
                2 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
                     evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 1) * n 1) * n 0
        = evalPolyVec u x 1 - 4 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
            evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 0 *
            (1 - (n 0 ^ 2 + n 1 ^ 2)) := by ring
      _ = evalPolyVec u x 1 := by rw [hnorm2]; ring
  · have h22 : evalPolyVec (mirrorPolyVec n offset u) x 2 = evalPolyVec u x 2 -
        2 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
             evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 1 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) h2
    have h31 : evalPolyVec (mirrorPolyVec n offset u) (projHyperplane n offset x) 1 =
        evalPolyVec u (projHyperplane n offset x) 1 -
          2 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
               evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 0 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) h3
    have h32 : evalPolyVec (mirrorPolyVec n offset u) (projHyperplane n offset x) 2 =
        evalPolyVec u (projHyperplane n offset x) 2 -
          2 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
               evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 1 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) h3
    change evalPolyVec (mirrorPolyVec n offset u) x 2 -
        2 * (evalPolyVec (mirrorPolyVec n offset u) (projHyperplane n offset x) 1 * n 0 +
             evalPolyVec (mirrorPolyVec n offset u) (projHyperplane n offset x) 2 * n 1) * n 1 =
      evalPolyVec u x 2
    rw [h22, h31, h32]
    calc evalPolyVec u x 2 -
          2 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
               evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 1 -
          2 * ((evalPolyVec u (projHyperplane n offset x) 1 -
                2 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
                     evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 0) * n 0 +
               (evalPolyVec u (projHyperplane n offset x) 2 -
                2 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
                     evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 1) * n 1) * n 1
        = evalPolyVec u x 2 - 4 * (evalPolyVec u (projHyperplane n offset x) 1 * n 0 +
            evalPolyVec u (projHyperplane n offset x) 2 * n 1) * n 1 *
            (1 - (n 0 ^ 2 + n 1 ^ 2)) := by ring
      _ = evalPolyVec u x 2 := by rw [hnorm2]; ring

end Mirroring

end Papers.arxiv_2601_19877
