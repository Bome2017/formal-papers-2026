module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Consonni, Luca Magri, "Precursors
   of extreme events and critical transitions", arXiv:2604.12869 (v1),
   https://arxiv.org/abs/2604.12869v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2604_12869.CLVEquation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Invariant Sets and Rotational Orbits of the CLV Projection Dynamics

This module formalizes Section V.A (`\ref{sec: fixed point and limit cycles}`) of Consonni and
Magri (`arXiv:2604.12869v1`), characterizing the invariant sets of the covariant Lyapunov vector
(CLV) projection equation `u̇ = f_J(u)` on the unit sphere `S^{d-1}`, developed under standard Lean
axioms:

1. **Proposition 1 (Real Eigenvectors and Antipodal Fixed Points)**: unit vectors `v` and `-v` are
   equilibria of `f_J` if and only if `v` is a real eigenvector of `J`, with eigenvalue equal to the
   Rayleigh quotient `⟪v, J v⟫` (and `ile J v`). Along a time-varying Jacobian `J(t)`, `v` is a
   stationary CLV solution if and only if `v` is an eigenvector of `J(t)` for every `t`. Moreover,
   `k` unit eigenvectors with pairwise distinct eigenvalues yield `2k` pairwise distinct fixed
   points `±v_i` on `S^{d-1}`.
2. **Proposition 2 (Degenerate Real Eigenspaces and Equator Fixed-Point Manifolds)**: if `E` is a
   subspace contained in the real `μ`-eigenspace of `J`, then every point in `E ∩ S^{d-1}` is a
   fixed point of `f_J`.
3. **Proposition 3 (Complex-Conjugate Eigenpairs and Great-Circle Rotations)**: for a complex
   eigenvector `v` of `J` with eigenvalue `μ + i ω` (`ω ≠ 0`), the real vectors `q = 2 Re(v)` and
   `p = -2 Im(v)` satisfy `J q = μ q + ω p` and `J p = μ p - ω q`, are linearly independent when
   `v ≠ 0`, and span a `2`-plane `E` invariant under `f_J`. Its intersection `E ∩ S^{d-1}` is
   flow-invariant and carries explicit periodic rotational orbits of period `2π / |ω|`.
-/

@[expose] public section

namespace Papers.arxiv_2604_12869

open scoped InnerProductSpace

/-! ### Proposition 1: Real Eigenvectors and Antipodal Fixed Points -/

/-- When `v` is a unit eigenvector of `J` with real eigenvalue `μ`, `μ` equals the inner product
`⟪v, J v⟫`. -/
theorem prop1_eigenvalue_eq_inner {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {μ : ℝ}
    (hJv : Matrix.toEuclideanLin J v = μ • v) :
    μ = ⟪v, Matrix.toEuclideanLin J v⟫_ℝ := by
  rw [hJv, inner_smul_right, real_inner_self_eq_norm_sq, hv]
  ring

/-- When `v` is a unit eigenvector of `J` with real eigenvalue `μ`, the instantaneous Lyapunov
exponent `ile J v` equals `μ`. -/
theorem prop1_ile_eq_eigenvalue {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {μ : ℝ}
    (hJv : Matrix.toEuclideanLin J v = μ • v) :
    ile J v = μ := by
  rw [ile_of_norm_eq_one J hv, real_inner_comm, ← prop1_eigenvalue_eq_inner J hv hJv]

/-- A unit vector `v` is a zero of `clvRhs J` if and only if `v` is a real eigenvector of `J`. -/
theorem prop1_fixed_point_self_iff {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    clvRhs J v = 0 ↔ ∃ μ : ℝ, Matrix.toEuclideanLin J v = μ • v := by
  constructor
  · intro hfixed
    refine ⟨⟪v, Matrix.toEuclideanLin J v⟫_ℝ, ?_⟩
    rw [clvRhs_def, sub_eq_zero] at hfixed
    exact hfixed
  · rintro ⟨μ, hJv⟩
    have hμ : μ = ⟪v, Matrix.toEuclideanLin J v⟫_ℝ := prop1_eigenvalue_eq_inner J hv hJv
    rw [clvRhs_def, ← hμ, hJv, sub_self]

/-- **Proposition 1 (Fixed-Point Characterization)**: for a unit vector `v ∈ S^{d-1}`, both `v` and
`-v` are fixed points of the CLV vector field `clvRhs J` if and only if `v` is a real eigenvector
of `J`. -/
theorem prop1_fixed_point_iff {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    (clvRhs J v = 0 ∧ clvRhs J (-v) = 0) ↔
      ∃ μ : ℝ, Matrix.toEuclideanLin J v = μ • v := by
  constructor
  · intro h
    exact (prop1_fixed_point_self_iff J hv).mp h.1
  · intro h
    have hv0 : clvRhs J v = 0 := (prop1_fixed_point_self_iff J hv).mpr h
    refine ⟨hv0, ?_⟩
    rw [clvRhs_neg, hv0, neg_zero]

/-- **Proposition 1 (Stationary Trajectory Characterization)**: along a time-dependent Jacobian
family `J(t)`, a constant unit vector `v` solves `u̇ = clvRhs (J t) u` for all `t : ℝ` if and only
if `v` is an eigenvector of `J(t)` at every instant `t : ℝ`. -/
theorem prop1_stationary_solution_iff {d : ℕ} (J : ℝ → Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ v) (clvRhs (J t) v) t) ↔
      ∀ t : ℝ, ∃ μ : ℝ, Matrix.toEuclideanLin (J t) v = μ • v := by
  constructor
  · intro hsol t
    have hzero : clvRhs (J t) v = 0 := (hsol t).unique (hasDerivAt_const t v)
    exact (prop1_fixed_point_self_iff (J t) hv).mp hzero
  · intro heig t
    have hzero : clvRhs (J t) v = 0 := (prop1_fixed_point_self_iff (J t) hv).mpr (heig t)
    simpa [hzero] using hasDerivAt_const t v

/-- Antipodal companion to `prop1_stationary_solution_iff`: when `v` is a stationary unit
eigenvector of `J(t)`, the constant antipodal trajectory `-v` also solves the CLV equation. -/
theorem prop1_stationary_antipodal_solution_iff {d : ℕ} (J : ℝ → Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ -v) (clvRhs (J t) (-v)) t) ↔
      ∀ t : ℝ, ∃ μ : ℝ, Matrix.toEuclideanLin (J t) v = μ • v := by
  have hnv : ‖-v‖ = 1 := by simp [hv]
  rw [prop1_stationary_solution_iff J hnv]
  refine forall_congr' fun t ↦ ?_
  constructor
  · rintro ⟨μ, h⟩
    refine ⟨μ, ?_⟩
    rw [map_neg, smul_neg, neg_inj] at h
    exact h
  · rintro ⟨μ, h⟩
    refine ⟨μ, ?_⟩
    rw [map_neg, h, smul_neg]

/-- Unit eigenvectors `v₁` and `v₂` of `J` with distinct real eigenvalues `μ₁ ≠ μ₂` are neither
equal nor antipodal (`v₁ ≠ v₂` and `v₁ ≠ -v₂`). -/
theorem prop1_distinct_eigenvalues_antipodal_inj {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v₁ v₂ : EuclideanSpace ℝ (Fin d)} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    {μ₁ μ₂ : ℝ} (hJv₁ : Matrix.toEuclideanLin J v₁ = μ₁ • v₁)
    (hJv₂ : Matrix.toEuclideanLin J v₂ = μ₂ • v₂) (hμ : μ₁ ≠ μ₂) :
    v₁ ≠ v₂ ∧ v₁ ≠ -v₂ := by
  have h1 : μ₁ = ⟪v₁, Matrix.toEuclideanLin J v₁⟫_ℝ := prop1_eigenvalue_eq_inner J hv₁ hJv₁
  have h2 : μ₂ = ⟪v₂, Matrix.toEuclideanLin J v₂⟫_ℝ := prop1_eigenvalue_eq_inner J hv₂ hJv₂
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact hμ (h1.trans h2.symm)
  · rintro rfl
    apply hμ
    rw [h1, h2, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- `k` unit eigenvectors of `J` with pairwise distinct real eigenvalues generate `2k` pairwise
distinct fixed points `±v_i` on the unit sphere `S^{d-1}`. -/
theorem prop1_distinct_eigenvalues_antipodal_family_inj {d k : ℕ}
    (J : Matrix (Fin d) (Fin d) ℝ) (v : Fin k → EuclideanSpace ℝ (Fin d))
    (μ : Fin k → ℝ) (hv : ∀ i, ‖v i‖ = 1)
    (hJv : ∀ i, Matrix.toEuclideanLin J (v i) = μ i • v i)
    (hμ : Function.Injective μ) :
    Function.Injective (Sum.elim v (fun i ↦ -v i)) := by
  have hv_inj : Function.Injective v := by
    intro i j hij
    apply hμ
    have hi := prop1_eigenvalue_eq_inner J (hv i) (hJv i)
    have hj := prop1_eigenvalue_eq_inner J (hv j) (hJv j)
    rw [hi, hj, hij]
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (hv_inj h)
  · exfalso
    dsimp at h
    by_cases hij : i = j
    · subst hij
      have hzero : v i = 0 := by
        have h2 : (2 : ℝ) • v i = 0 := by
          rw [two_smul]
          calc
            v i + v i = -v i + v i := congrArg (· + v i) h
            _ = 0 := neg_add_cancel _
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hnorm := hv i
      simp [hzero] at hnorm
    · exact (prop1_distinct_eigenvalues_antipodal_inj J (hv i) (hv j) (hJv i) (hJv j)
        (fun hμij ↦ hij (hμ hμij))).2 h
  · exfalso
    dsimp at h
    by_cases hij : i = j
    · subst hij
      have hzero : v i = 0 := by
        have h2 : (2 : ℝ) • v i = 0 := by
          rw [two_smul]
          calc
            v i + v i = v i + -v i := congrArg (v i + ·) h.symm
            _ = 0 := add_neg_cancel _
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hnorm := hv i
      simp [hzero] at hnorm
    · exact (prop1_distinct_eigenvalues_antipodal_inj J (hv j) (hv i) (hJv j) (hJv i)
        (fun hμji ↦ hij (hμ hμji).symm)).2 h.symm
  · exact congrArg Sum.inr (hv_inj (neg_inj.mp h))

/-! ### Proposition 2: Real Eigenspaces and Equator Fixed-Point Manifolds -/

/-- **Proposition 2 (Eigenspace Sphere Fixed-Point Set)**: if `E` is a subspace contained in the
real `μ`-eigenspace of `J`, then every point `u ∈ E ∩ S^{d-1}` is a fixed point of `clvRhs J`. -/
theorem prop2_eigenspace_sphere_fixed {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (μ : ℝ) (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hE : E ≤ Module.End.eigenspace (Matrix.toEuclideanLin J) μ)
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ (E : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.sphere 0 1) :
    clvRhs J u = 0 := by
  rcases hu with ⟨huE, huS⟩
  have hnorm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using huS
  have heig : Matrix.toEuclideanLin J u = μ • u :=
    Module.End.mem_eigenspace_iff.mp (hE huE)
  exact (prop1_fixed_point_self_iff J hnorm).mpr ⟨μ, heig⟩

/-- Stationary eigenspace trajectory corollary to Proposition 2: if `E` lies in the
`μ(t)`-eigenspace of `J(t)` for all `t : ℝ`, then every `u ∈ E ∩ S^{d-1}` defines a stationary CLV
solution. -/
theorem prop2_stationary_eigenspace_solution {d : ℕ} (J : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (μ : ℝ → ℝ) (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hE : ∀ t : ℝ, E ≤ Module.End.eigenspace (Matrix.toEuclideanLin (J t)) (μ t))
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ (E : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.sphere 0 1) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ u) (clvRhs (J t) u) t := by
  have hzero : clvRhs (J t) u = 0 := prop2_eigenspace_sphere_fixed (J t) (μ t) E (hE t) hu
  simpa [hzero] using hasDerivAt_const t u

/-! ### Proposition 3: Complex-Conjugate Eigenpairs and Great-Circle Rotations -/

/-- Entrywise real part of a complex Euclidean vector `v : EuclideanSpace ℂ (Fin d)`. -/
noncomputable def realPartVec {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (v.ofLp i).re)

/-- Entrywise imaginary part of a complex Euclidean vector `v : EuclideanSpace ℂ (Fin d)`. -/
noncomputable def imagPartVec {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (v.ofLp i).im)

theorem realPartVec_def {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    realPartVec v = WithLp.toLp 2 (fun i ↦ (v.ofLp i).re) :=
  rfl

theorem imagPartVec_def {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    imagPartVec v = WithLp.toLp 2 (fun i ↦ (v.ofLp i).im) :=
  rfl

@[simp]
theorem realPartVec_apply {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    (realPartVec v).ofLp i = (v.ofLp i).re :=
  rfl

@[simp]
theorem imagPartVec_apply {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    (imagPartVec v).ofLp i = (v.ofLp i).im :=
  rfl

@[simp]
theorem realPartVec_zero {d : ℕ} :
    realPartVec (0 : EuclideanSpace ℂ (Fin d)) = 0 := by
  ext i
  simp

@[simp]
theorem imagPartVec_zero {d : ℕ} :
    imagPartVec (0 : EuclideanSpace ℂ (Fin d)) = 0 := by
  ext i
  simp

theorem eq_zero_of_realPartVec_eq_zero_of_imagPartVec_eq_zero {d : ℕ}
    {v : EuclideanSpace ℂ (Fin d)}
    (hre : realPartVec v = 0) (him : imagPartVec v = 0) :
    v = 0 := by
  ext i
  apply Complex.ext
  · exact congrFun (congrArg WithLp.ofLp hre) i
  · exact congrFun (congrArg WithLp.ofLp him) i

/-- Real basis vector `q = v + v* = 2 Re(v)` associated with a complex vector `v`. -/
noncomputable def conjPairQ {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (2 : ℝ) • realPartVec v

/-- Real basis vector `p = i(v - v*) = -2 Im(v)` associated with a complex vector `v`. -/
noncomputable def conjPairP {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (-2 : ℝ) • imagPartVec v

theorem conjPairQ_def {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    conjPairQ v = (2 : ℝ) • realPartVec v :=
  rfl

theorem conjPairP_def {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    conjPairP v = (-2 : ℝ) • imagPartVec v :=
  rfl

/-- Real subspace `E = span {q, p}` spanned by a complex-conjugate eigenvector pair. -/
noncomputable def conjPairSubspace {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ {conjPairQ v, conjPairP v}

theorem conjPairSubspace_def {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    conjPairSubspace v = Submodule.span ℝ {conjPairQ v, conjPairP v} :=
  rfl

private theorem toEuclideanLin_realPartVec_of_eig {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℂ (Fin d)} {μ ω : ℝ}
    (hJv : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) v = (μ + ω * Complex.I) • v) :
    Matrix.toEuclideanLin J (realPartVec v) = μ • realPartVec v - ω • imagPartVec v := by
  ext i
  have hi := congrArg Complex.re (congrFun (congrArg WithLp.ofLp hJv) i)
  simpa [Matrix.mulVec, dotProduct, Complex.mul_re] using hi

private theorem toEuclideanLin_imagPartVec_of_eig {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℂ (Fin d)} {μ ω : ℝ}
    (hJv : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) v = (μ + ω * Complex.I) • v) :
    Matrix.toEuclideanLin J (imagPartVec v) = μ • imagPartVec v + ω • realPartVec v := by
  ext i
  have hi := congrArg Complex.im (congrFun (congrArg WithLp.ofLp hJv) i)
  simpa [Matrix.mulVec, dotProduct, Complex.mul_im, add_comm] using hi

/-- **Proposition 3 (Basis Action)**: for a complex eigenvector `v` of a real matrix `J` with
eigenvalue `μ + i ω`, the real vectors `q = 2 Re(v)` and `p = -2 Im(v)` satisfy
`J q = μ q + ω p` and `J p = μ p - ω q`. -/
theorem prop3_action_on_basis {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℂ (Fin d)} {μ ω : ℝ}
    (hJv : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) v = (μ + ω * Complex.I) • v) :
    Matrix.toEuclideanLin J ((2 : ℝ) • realPartVec v) =
        μ • ((2 : ℝ) • realPartVec v) + ω • ((-2 : ℝ) • imagPartVec v) ∧
      Matrix.toEuclideanLin J ((-2 : ℝ) • imagPartVec v) =
        μ • ((-2 : ℝ) • imagPartVec v) - ω • ((2 : ℝ) • realPartVec v) := by
  have hre := toEuclideanLin_realPartVec_of_eig J hJv
  have him := toEuclideanLin_imagPartVec_of_eig J hJv
  refine ⟨?_, ?_⟩
  · rw [map_smul, hre]
    module
  · rw [map_smul, him]
    module

/-- **Proposition 3 (Linear Independence)**: when `v ≠ 0` and `ω ≠ 0`, the real vectors
`q = 2 Re(v)` and `p = -2 Im(v)` are linearly independent over `ℝ`. -/
theorem prop3_linearIndependent {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℂ (Fin d)} {μ ω : ℝ}
    (hJv : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) v = (μ + ω * Complex.I) • v)
    (hv : v ≠ 0) (hω : ω ≠ 0) :
    LinearIndependent ℝ ![((2 : ℝ) • realPartVec v), ((-2 : ℝ) • imagPartVec v)] := by
  rcases prop3_action_on_basis J hJv with ⟨hJq, hJp⟩
  set q : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • realPartVec v
  set p : EuclideanSpace ℝ (Fin d) := (-2 : ℝ) • imagPartVec v
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hlin : g 0 • q + g 1 • p = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hJlin : Matrix.toEuclideanLin J (g 0 • q + g 1 • p) = 0 := by
    rw [hlin, map_zero]
  rw [map_add, map_smul (Matrix.toEuclideanLin J) (g 0) q,
    map_smul (Matrix.toEuclideanLin J) (g 1) p, hJq, hJp] at hJlin
  have hrot_scaled : ω • ((-g 1) • q + g 0 • p) = 0 := by
    calc
      ω • ((-g 1) • q + g 0 • p)
          = (g 0 • (μ • q + ω • p) + g 1 • (μ • p - ω • q)) - μ • (g 0 • q + g 1 • p) := by
            module
      _ = 0 := by rw [hJlin, hlin, smul_zero, sub_zero]
  have hrot : (-g 1) • q + g 0 • p = 0 :=
    (smul_eq_zero.mp hrot_scaled).resolve_left hω
  have hsq_q : (g 0 ^ 2 + g 1 ^ 2) • q = 0 := by
    calc
      (g 0 ^ 2 + g 1 ^ 2) • q = g 0 • (g 0 • q + g 1 • p) - g 1 • ((-g 1) • q + g 0 • p) := by
        module
      _ = 0 := by rw [hlin, hrot, smul_zero, smul_zero, sub_zero]
  have hsq_p : (g 0 ^ 2 + g 1 ^ 2) • p = 0 := by
    calc
      (g 0 ^ 2 + g 1 ^ 2) • p = g 1 • (g 0 • q + g 1 • p) + g 0 • ((-g 1) • q + g 0 • p) := by
        module
      _ = 0 := by rw [hlin, hrot, smul_zero, smul_zero, add_zero]
  have hcoeff : g 0 ^ 2 + g 1 ^ 2 = 0 := by
    by_contra hne
    have hq0 : q = 0 := (smul_eq_zero.mp hsq_q).resolve_left hne
    have hp0 : p = 0 := (smul_eq_zero.mp hsq_p).resolve_left hne
    have hre0 : realPartVec v = 0 :=
      (smul_eq_zero.mp hq0).resolve_left (by norm_num)
    have him0 : imagPartVec v = 0 :=
      (smul_eq_zero.mp hp0).resolve_left (by norm_num)
    exact hv (eq_zero_of_realPartVec_eq_zero_of_imagPartVec_eq_zero hre0 him0)
  have hg0 : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
  have hg1 : g 1 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- **Proposition 3 (Two-Dimensional Real Eigenspace)**: when `v ≠ 0` and `ω ≠ 0`, the real
subspace `E = span {2 Re(v), -2 Im(v)}` has dimension `2`. -/
theorem prop3_finrank_subspace {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℂ (Fin d)} {μ ω : ℝ}
    (hJv : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) v = (μ + ω * Complex.I) • v)
    (hv : v ≠ 0) (hω : ω ≠ 0) :
    Module.finrank ℝ
        (Submodule.span ℝ {((2 : ℝ) • realPartVec v), ((-2 : ℝ) • imagPartVec v)}) = 2 := by
  have hli := prop3_linearIndependent J hJv hv hω
  have hrange :
      Set.range ![((2 : ℝ) • realPartVec v), ((-2 : ℝ) • imagPartVec v)] =
        {((2 : ℝ) • realPartVec v), ((-2 : ℝ) • imagPartVec v)} := by
    ext x
    simp [or_comm]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Proposition 3 (Vector-Field Invariance of `E`)**: the real subspace
`E = span {2 Re(v), -2 Im(v)}` is invariant under the nonlinear CLV vector field `clvRhs J`. -/
theorem prop3_subspace_invariant {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℂ (Fin d)} {μ ω : ℝ}
    (hJv : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) v = (μ + ω * Complex.I) • v)
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Submodule.span ℝ {((2 : ℝ) • realPartVec v), ((-2 : ℝ) • imagPartVec v)}) :
    clvRhs J u ∈ Submodule.span ℝ {((2 : ℝ) • realPartVec v), ((-2 : ℝ) • imagPartVec v)} := by
  set q : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • realPartVec v
  set p : EuclideanSpace ℝ (Fin d) := (-2 : ℝ) • imagPartVec v
  set E : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ {q, p}
  rcases prop3_action_on_basis J hJv with ⟨hJq, hJp⟩
  rcases Submodule.mem_span_pair.mp hu with ⟨a, b, rfl⟩
  have hqE : q ∈ E := Submodule.subset_span (by simp)
  have hpE : p ∈ E := Submodule.subset_span (by simp)
  have hJuE : Matrix.toEuclideanLin J (a • q + b • p) ∈ E := by
    have hcomb :
        Matrix.toEuclideanLin J (a • q + b • p) =
          (a * μ - b * ω) • q + (a * ω + b * μ) • p := by
      rw [map_add, map_smul (Matrix.toEuclideanLin J) a q,
        map_smul (Matrix.toEuclideanLin J) b p, hJq, hJp]
      module
    rw [hcomb]
    exact E.add_mem (E.smul_mem _ hqE) (E.smul_mem _ hpE)
  rw [clvRhs_def]
  exact E.sub_mem hJuE (E.smul_mem _ hu)

/-- Explicit solution curve `w(t)` in `E = span {q, p}` evolving under the linear variational
equation `ẇ = J w` for a complex-conjugate eigenvalue pair `μ ± i ω`. -/
noncomputable def rotationalVariationalCurve {d : ℕ} (q p : EuclideanSpace ℝ (Fin d))
    (μ ω a b t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  Real.exp (μ * t) •
    ((a * Real.cos (ω * t) - b * Real.sin (ω * t)) • q +
      (a * Real.sin (ω * t) + b * Real.cos (ω * t)) • p)

private theorem rotationalVariationalCurve_mem {d : ℕ} (q p : EuclideanSpace ℝ (Fin d))
    (μ ω a b t : ℝ) :
    rotationalVariationalCurve q p μ ω a b t ∈ Submodule.span ℝ {q, p} := by
  set E := Submodule.span ℝ {q, p}
  have hqE : q ∈ E := Submodule.subset_span (by simp)
  have hpE : p ∈ E := Submodule.subset_span (by simp)
  exact E.smul_mem _ (E.add_mem (E.smul_mem _ hqE) (E.smul_mem _ hpE))

private theorem rotationalVariationalCurve_ne_zero {d : ℕ} {q p : EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ ![q, p]) (μ ω a b : ℝ) (hab : a • q + b • p ≠ 0) (t : ℝ) :
    rotationalVariationalCurve q p μ ω a b t ≠ 0 := by
  rw [rotationalVariationalCurve, smul_ne_zero_iff]
  refine ⟨Real.exp_ne_zero _, ?_⟩
  intro hzero
  set c : ℝ := Real.cos (ω * t)
  set s : ℝ := Real.sin (ω * t)
  have hlin := Fintype.linearIndependent_iff.mp hli
    ![a * c - b * s, a * s + b * c] (by simpa [Fin.sum_univ_two] using hzero)
  have hc0 : a * c - b * s = 0 := hlin 0
  have hs0 : a * s + b * c = 0 := hlin 1
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (ω * t)
  have ha : a = 0 := by
    calc
      a = a * (c ^ 2 + s ^ 2) := by rw [hcs, mul_one]
      _ = c * (a * c - b * s) + s * (a * s + b * c) := by ring
      _ = 0 := by rw [hc0, hs0]; ring
  have hb : b = 0 := by
    calc
      b = b * (c ^ 2 + s ^ 2) := by rw [hcs, mul_one]
      _ = -s * (a * c - b * s) + c * (a * s + b * c) := by ring
      _ = 0 := by rw [hc0, hs0]; ring
  exact hab (by simp [ha, hb])

private theorem rotationalVariationalCurve_hasDerivAt {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {q p : EuclideanSpace ℝ (Fin d)} {μ ω : ℝ}
    (hJq : Matrix.toEuclideanLin J q = μ • q + ω • p)
    (hJp : Matrix.toEuclideanLin J p = μ • p - ω • q) (a b t : ℝ) :
    HasDerivAt (rotationalVariationalCurve q p μ ω a b)
      (Matrix.toEuclideanLin J (rotationalVariationalCurve q p μ ω a b t)) t := by
  have hωt : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hωt
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hωt
  have hα : HasDerivAt (fun s : ℝ ↦ a * Real.cos (ω * s) - b * Real.sin (ω * s))
      (-ω * (a * Real.sin (ω * t) + b * Real.cos (ω * t))) t := by
    convert (hcos.const_mul a).sub (hsin.const_mul b) using 1
    ring
  have hβ : HasDerivAt (fun s : ℝ ↦ a * Real.sin (ω * s) + b * Real.cos (ω * s))
      (ω * (a * Real.cos (ω * t) - b * Real.sin (ω * t))) t := by
    convert (hsin.const_mul a).add (hcos.const_mul b) using 1
    ring
  have hy : HasDerivAt
      (fun s : ℝ ↦
        (a * Real.cos (ω * s) - b * Real.sin (ω * s)) • q +
          (a * Real.sin (ω * s) + b * Real.cos (ω * s)) • p)
      ((-ω * (a * Real.sin (ω * t) + b * Real.cos (ω * t))) • q +
        (ω * (a * Real.cos (ω * t) - b * Real.sin (ω * t))) • p) t :=
    (hα.smul_const q).add (hβ.smul_const p)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (Real.exp (μ * t) * μ) t := by
    have hμt : HasDerivAt (fun s : ℝ ↦ μ * s) μ t := by
      simpa using (hasDerivAt_id t).const_mul μ
    exact hμt.exp
  refine (hexp.smul hy).congr_deriv ?_
  rw [rotationalVariationalCurve, map_smul, map_add,
    map_smul (Matrix.toEuclideanLin J) _ q, map_smul (Matrix.toEuclideanLin J) _ p, hJq, hJp]
  module

private theorem normalized_rotationalVariationalCurve_periodic {d : ℕ}
    (q p : EuclideanSpace ℝ (Fin d)) (μ : ℝ) {ω : ℝ} (hω : ω ≠ 0) (a b t : ℝ) :
    let w := rotationalVariationalCurve q p μ ω a b
    let u := fun s : ℝ ↦ ‖w s‖⁻¹ • w s
    u (t + 2 * Real.pi / |ω|) = u t := by
  intro w u
  set T : ℝ := 2 * Real.pi / |ω|
  have habs_ne : |ω| ≠ 0 := abs_ne_zero.mpr hω
  have hangle : ω * (t + T) = ω * t + 2 * Real.pi ∨ ω * (t + T) = ω * t - 2 * Real.pi := by
    rcases lt_or_gt_of_ne hω with hneg | hpos
    · right
      have hmul : ω * T = -(2 * Real.pi) := by
        dsimp [T]
        rw [abs_of_neg hneg]
        field_simp [hω]
      linarith
    · left
      have hmul : ω * T = 2 * Real.pi := by
        dsimp [T]
        rw [abs_of_pos hpos]
        field_simp [hω]
      linarith
  have hcos_per : Real.cos (ω * (t + T)) = Real.cos (ω * t) := by
    rcases hangle with hplus | hminus
    · rw [hplus, Real.cos_add_two_pi]
    · rw [hminus, Real.cos_sub_two_pi]
  have hsin_per : Real.sin (ω * (t + T)) = Real.sin (ω * t) := by
    rcases hangle with hplus | hminus
    · rw [hplus, Real.sin_add_two_pi]
    · rw [hminus, Real.sin_sub_two_pi]
  have hw_shift : w (t + T) = Real.exp (μ * T) • w t := by
    dsimp [w, rotationalVariationalCurve]
    rw [hcos_per, hsin_per, mul_add, Real.exp_add, mul_comm (Real.exp (μ * t)), smul_smul]
  have hc_pos : 0 < Real.exp (μ * T) := Real.exp_pos _
  dsimp [u]
  rw [hw_shift, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, smul_smul]
  congr 1
  field_simp [hc_pos.ne']

private theorem normalized_rotationalVariationalCurve_hasDerivAt {d : ℕ}
    (J : Matrix (Fin d) (Fin d) ℝ) {q p : EuclideanSpace ℝ (Fin d)} {μ ω : ℝ}
    (hJq : Matrix.toEuclideanLin J q = μ • q + ω • p)
    (hJp : Matrix.toEuclideanLin J p = μ • p - ω • q)
    (hli : LinearIndependent ℝ ![q, p]) (a b : ℝ) (hab : a • q + b • p ≠ 0) (t : ℝ) :
    ‖‖rotationalVariationalCurve q p μ ω a b t‖⁻¹ •
        rotationalVariationalCurve q p μ ω a b t‖ = 1 ∧
      HasDerivAt (fun s : ℝ ↦ ‖rotationalVariationalCurve q p μ ω a b s‖⁻¹ •
        rotationalVariationalCurve q p μ ω a b s)
        (clvRhs J (‖rotationalVariationalCurve q p μ ω a b t‖⁻¹ •
          rotationalVariationalCurve q p μ ω a b t)) t :=
  hasDerivAt_normalize_variational (J := fun _ ↦ J)
    (rotationalVariationalCurve_hasDerivAt J hJq hJp a b t)
    (rotationalVariationalCurve_ne_zero hli μ ω a b hab t)

/-- **Proposition 3 (Great-Circle Invariance and Periodic Rotation on `E ∩ S^{d-1}`)**:
1. Every unit vector `u ∈ E ∩ S^{d-1}` satisfies `clvRhs J u ∈ E` and `⟪clvRhs J u, u⟫ = 0`.
2. For any `a, b : ℝ` with `a • q + b • p ≠ 0`, the explicit variational trajectory
   `w(t) = exp(μ t) ((a cos(ω t) - b sin(ω t)) q + (a sin(ω t) + b cos(ω t)) p)`
   remains nonzero in `E`, solves `ẇ(t) = J w(t)`, and its normalization `u(t) = ‖w(t)‖⁻¹ • w(t)`
   lies in `E ∩ S^{d-1}`, solves the CLV equation `u̇(t) = clvRhs J (u(t))`, and is periodic of
   period `2π / |ω|`. -/
theorem prop3_sphere_intersection_invariant {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℂ (Fin d)} {μ ω : ℝ}
    (hJv : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) v = (μ + ω * Complex.I) • v)
    (hv : v ≠ 0) (hω : ω ≠ 0) :
    let q : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • realPartVec v
    let p : EuclideanSpace ℝ (Fin d) := (-2 : ℝ) • imagPartVec v
    let E : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ {q, p}
    (∀ u ∈ (E : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.sphere 0 1,
      clvRhs J u ∈ E ∧ ⟪clvRhs J u, u⟫_ℝ = 0) ∧
    (∀ a b : ℝ, a • q + b • p ≠ 0 →
      let w : ℝ → EuclideanSpace ℝ (Fin d) := rotationalVariationalCurve q p μ ω a b
      let u : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ‖w t‖⁻¹ • w t
      (∀ t : ℝ, w t ≠ 0) ∧
      (∀ t : ℝ, w t ∈ E) ∧
      (∀ t : ℝ, HasDerivAt w (Matrix.toEuclideanLin J (w t)) t) ∧
      (∀ t : ℝ, u t ∈ E) ∧
      (∀ t : ℝ, ‖u t‖ = 1) ∧
      (∀ t : ℝ, HasDerivAt u (clvRhs J (u t)) t) ∧
      (∀ t : ℝ, u (t + 2 * Real.pi / |ω|) = u t)) := by
  dsimp only
  rcases prop3_action_on_basis J hJv with ⟨hJq, hJp⟩
  have hli := prop3_linearIndependent J hJv hv hω
  refine ⟨?_, ?_⟩
  · rintro u ⟨huE, huS⟩
    have hnorm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using huS
    exact ⟨prop3_subspace_invariant J hJv huE, inner_clvRhs_self_of_norm_eq_one J hnorm⟩
  · intro a b hab
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun t ↦ rotationalVariationalCurve_ne_zero hli μ ω a b hab t
    · exact fun t ↦ rotationalVariationalCurve_mem
        ((2 : ℝ) • realPartVec v) ((-2 : ℝ) • imagPartVec v) μ ω a b t
    · exact fun t ↦ rotationalVariationalCurve_hasDerivAt J hJq hJp a b t
    · exact fun t ↦
        (Submodule.span ℝ {((2 : ℝ) • realPartVec v), ((-2 : ℝ) • imagPartVec v)}).smul_mem
          _ (rotationalVariationalCurve_mem
            ((2 : ℝ) • realPartVec v) ((-2 : ℝ) • imagPartVec v) μ ω a b t)
    · exact fun t ↦
        (normalized_rotationalVariationalCurve_hasDerivAt J hJq hJp hli a b hab t).1
    · exact fun t ↦
        (normalized_rotationalVariationalCurve_hasDerivAt J hJq hJp hli a b hab t).2
    · exact fun t ↦ normalized_rotationalVariationalCurve_periodic
        ((2 : ℝ) • realPartVec v) ((-2 : ℝ) • imagPartVec v) μ hω a b t

end Papers.arxiv_2604_12869
