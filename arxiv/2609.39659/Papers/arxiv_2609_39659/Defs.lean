module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Aouichaoui, Eun-Young Lee, "A
   Grassmann formula for the spectral order of matrices", arXiv:2609.39659,
   https://arxiv.org/abs/2609.39659. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianSpectralCount
public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Spectral Projections, Orthogonal Projection Lattice, and Olson's Spectral Order

This module formalizes the foundational definitions and Section 2 prerequisites of
Aouichaoui and Lee, *A Grassmann formula for the spectral order of matrices* (`arXiv:2609.39659`):

- **Unitary equivalence (`UnitarilyEquiv`)**: $X \simeq Y \iff \exists U \in U(n), X = U Y U^*$,
  with its spectral characterization via sorted eigenvalues `Matrix.IsHermitian.eigenvalues₀` and
  eigenvalue-threshold counting functions.
- **Euclidean matrix range (`matRange`) and orthogonal projection lattice (`subspaceProj`,
  `projJoin`, `projMeet`)**: for orthogonal projections $P, Q$, $P \vee Q$ and $P \wedge Q$ are the
  orthogonal projections onto $\mathrm{Ran}\,P + \mathrm{Ran}\,Q$ and
  $\mathrm{Ran}\,P \cap \mathrm{Ran}\,Q$, satisfying the Grassmann dimension formula
  $\mathrm{rank}(P \vee Q) + \mathrm{rank}(P \wedge Q) = \mathrm{rank}\,P + \mathrm{rank}\,Q$.
- **Spectral projections (`spectralProj`, `spectralSubspace`)**: for a Hermitian matrix $X$ and
  $t \in \mathbb{R}$, $E_X(t) = \mathbf{1}_{(t,\infty)}(X)$, whose rank counts the eigenvalues of
  $X$ strictly larger than $t$.
- **Olson's spectral order (`SpectralLE`, `spectralJoin`, `spectralMeet`)**:
  $A \preceq B \iff \forall t \in \mathbb{R},\, E_A(t) \le E_B(t)$, together with Olson's lattice
  formulas $E_{A \vee B}(t) = E_A(t) \vee E_B(t)$ and $E_{A \wedge B}(t) = E_A(t) \wedge E_B(t)$
  (equation `(2.1)`) and the positive semidefinite range formulas
  $\mathrm{Ran}(A \vee B) = \mathrm{Ran}\,A + \mathrm{Ran}\,B$ and
  $\mathrm{Ran}(A \wedge B) = \mathrm{Ran}\,A \cap \mathrm{Ran}\,B$ (equation `(2.2)`).
-/

public section

noncomputable section

open Matrix Filter Set Topology
open scoped Finset InnerProductSpace MatrixOrder ComplexOrder Polynomial

namespace Papers.arxiv_2609_39659

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-! ### 1. Unitary Equivalence and Eigenvalue-Threshold Counting -/

section UnitaryEquivalence

variable [Fintype m] [DecidableEq m]

/-- Two square matrices $X, Y \in \mathbb{M}_m(\mathbb{K})$ are **unitarily equivalent**
($X \simeq Y$) if $X = U Y U^*$ for some unitary matrix $U \in U(m, \mathbb{K})$. -/
def UnitarilyEquiv (X Y : Matrix m m 𝕜) : Prop :=
  ∃ U : Matrix.unitaryGroup m 𝕜, X = (U : Matrix m m 𝕜) * Y * star (U : Matrix m m 𝕜)

theorem unitarilyEquiv_def (X Y : Matrix m m 𝕜) :
    UnitarilyEquiv X Y ↔
      ∃ U : Matrix.unitaryGroup m 𝕜, X = (U : Matrix m m 𝕜) * Y * star (U : Matrix m m 𝕜) := by
  rfl

@[simp]
theorem unitarilyEquiv_iff (X Y : Matrix m m 𝕜) :
    UnitarilyEquiv X Y ↔
      ∃ U : Matrix.unitaryGroup m 𝕜, X = (U : Matrix m m 𝕜) * Y * (U : Matrix m m 𝕜)ᴴ := by
  rfl

@[refl]
theorem UnitarilyEquiv.refl (X : Matrix m m 𝕜) : UnitarilyEquiv X X :=
  ⟨1, by simp⟩

@[symm]
theorem UnitarilyEquiv.symm {X Y : Matrix m m 𝕜} (h : UnitarilyEquiv X Y) :
    UnitarilyEquiv Y X := by
  rcases h with ⟨U, rfl⟩
  refine ⟨star U, ?_⟩
  rw [Unitary.coe_star, star_star, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.mul_one]

@[trans]
theorem UnitarilyEquiv.trans {X Y Z : Matrix m m 𝕜}
    (hXY : UnitarilyEquiv X Y) (hYZ : UnitarilyEquiv Y Z) :
    UnitarilyEquiv X Z := by
  rcases hXY with ⟨U, rfl⟩
  rcases hYZ with ⟨V, rfl⟩
  refine ⟨U * V, ?_⟩
  simp [Matrix.mul_assoc]

/-- Unitary equivalence preserves trace. -/
theorem UnitarilyEquiv.trace_eq {X Y : Matrix m m 𝕜} (h : UnitarilyEquiv X Y) :
    X.trace = Y.trace := by
  rcases h with ⟨U, rfl⟩
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]

/-- Unitary equivalence preserves the characteristic polynomial. -/
theorem UnitarilyEquiv.charpoly_eq {X Y : Matrix m m 𝕜} (h : UnitarilyEquiv X Y) :
    X.charpoly = Y.charpoly := by
  rcases h with ⟨U, rfl⟩
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

/-- Unitary equivalence preserves Schatten $p$-norms. -/
theorem UnitarilyEquiv.schattenNorm_eq {X Y : Matrix m m 𝕜} (h : UnitarilyEquiv X Y) (p : ℝ) :
    Matrix.schattenNorm p X = Matrix.schattenNorm p Y := by
  rcases h with ⟨U, rfl⟩
  rw [← Unitary.coe_star, Matrix.schattenNorm_mul_unitary p ((U : Matrix m m 𝕜) * Y) (star U),
    Matrix.schattenNorm_unitary_mul]

/-- Two Hermitian matrices have the same eigenvalues iff they are unitarily equivalent. -/
theorem unitarilyEquiv_iff_eigenvalues_eq {X Y : Matrix m m 𝕜}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    UnitarilyEquiv X Y ↔ hX.eigenvalues = hY.eigenvalues := by
  refine ⟨fun h ↦ (hX.eigenvalues_eq_eigenvalues_iff hY).mpr h.charpoly_eq, fun heig ↦ ?_⟩
  refine ⟨hX.eigenvectorUnitary * star hY.eigenvectorUnitary, ?_⟩
  have hspecX := hX.spectral_theorem
  have hspecY := hY.conjStarAlgAut_star_eigenvectorUnitary
  simp only [Unitary.conjStarAlgAut_apply] at hspecX hspecY
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) =
      (star hY.eigenvectorUnitary : Matrix m m 𝕜) * Y *
        star (star hY.eigenvectorUnitary : Matrix m m 𝕜) := by
    rw [heig, ← hspecY, Unitary.coe_star]
  calc X = (hX.eigenvectorUnitary : Matrix m m 𝕜) *
        Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) *
        star (hX.eigenvectorUnitary : Matrix m m 𝕜) := hspecX
    _ = ((hX.eigenvectorUnitary * star hY.eigenvectorUnitary : Matrix.unitaryGroup m 𝕜) :
          Matrix m m 𝕜) * Y *
        star ((hX.eigenvectorUnitary * star hY.eigenvectorUnitary : Matrix.unitaryGroup m 𝕜) :
          Matrix m m 𝕜) := by
        rw [hdiag]
        simp [Matrix.mul_assoc]

/-- Two Hermitian matrices are unitarily equivalent iff their sorted eigenvalues `eigenvalues₀`
coincide. -/
theorem unitarilyEquiv_iff_eigenvalues₀_eq {X Y : Matrix m m 𝕜}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    UnitarilyEquiv X Y ↔ hX.eigenvalues₀ = hY.eigenvalues₀ := by
  rw [unitarilyEquiv_iff_eigenvalues_eq hX hY]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hX k,
      ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hY k, h]
  · obtain ⟨k, rfl⟩ := e.surjective i
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hX k,
      Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hY k, h]

private lemma antitone_eq_of_card_gt_eq {N : ℕ} {u v : Fin N → ℝ}
    (hu : Antitone u) (hv : Antitone v)
    (hcard : ∀ t : ℝ, #{k : Fin N | t < u k} = #{k : Fin N | t < v k}) :
    u = v := by
  ext k
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : #{j : Fin N | u k < u j} ≤ k.val := by
      rw [← Fin.card_Iio k]
      refine Finset.card_le_card fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hj ⊢
      by_contra hge
      exact not_le_of_gt hj (hu (not_lt.mp hge))
    have h2 : k.val + 1 ≤ #{j : Fin N | u k < v j} := by
      rw [← Fin.card_Iic k]
      refine Finset.card_le_card fun j hj ↦ ?_
      simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le hlt (hv hj)
    have h3 := hcard (u k)
    omega
  · have h1 : #{j : Fin N | v k < v j} ≤ k.val := by
      rw [← Fin.card_Iio k]
      refine Finset.card_le_card fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hj ⊢
      by_contra hge
      exact not_le_of_gt hj (hv (not_lt.mp hge))
    have h2 : k.val + 1 ≤ #{j : Fin N | v k < u j} := by
      rw [← Fin.card_Iic k]
      refine Finset.card_le_card fun j hj ↦ ?_
      simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le hgt (hu hj)
    have h3 := hcard (v k)
    omega

/-- Two Hermitian matrices with the same strict upper eigenvalue-counting function on $\mathbb{R}$
are unitarily equivalent. -/
theorem unitarilyEquiv_of_card_eigenvalues_gt_eq {X Y : Matrix m m 𝕜}
    (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hcard : ∀ t : ℝ, #{i : m | t < hX.eigenvalues i} = #{i : m | t < hY.eigenvalues i}) :
    UnitarilyEquiv X Y := by
  rw [unitarilyEquiv_iff_eigenvalues₀_eq hX hY]
  refine antitone_eq_of_card_gt_eq hX.eigenvalues₀_antitone hY.eigenvalues₀_antitone fun t ↦ ?_
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  have hcount_eq (A : Matrix m m 𝕜) (hA : A.IsHermitian) :
      #{k : Fin (Fintype.card m) | t < hA.eigenvalues₀ k} = #{i : m | t < hA.eigenvalues i} := by
    refine Finset.card_bij (fun k _ ↦ e k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun i hi ↦ ⟨e.symm i, ?_, e.apply_symm_apply i⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rwa [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hA]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hA, e.apply_symm_apply]
  rw [hcount_eq X hX, hcount_eq Y hY, hcard t]

end UnitaryEquivalence

/-! ### 2. Matrix Range, Orthogonal Projection Lattice, and Grassmann Dimension Formula -/

section OrthogonalProjectionLattice

variable [Fintype n] [DecidableEq n]

/-- The Euclidean range $\mathrm{Ran}\,A \le \mathbb{K}^n$ of a square matrix $A$, viewed as a
submodule of `EuclideanSpace 𝕜 n` via `Matrix.toEuclideanLin`. -/
def matRange (A : Matrix n n 𝕜) : Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
  LinearMap.range A.toEuclideanLin

theorem matRange_def (A : Matrix n n 𝕜) :
    matRange A = LinearMap.range A.toEuclideanLin := by
  rfl

@[simp]
theorem mem_matRange_iff {A : Matrix n n 𝕜} {y : EuclideanSpace 𝕜 n} :
    y ∈ matRange A ↔ ∃ x : EuclideanSpace 𝕜 n, A.toEuclideanLin x = y := by
  rfl

@[simp]
theorem matRange_zero : matRange (0 : Matrix n n 𝕜) = ⊥ := by
  simp [matRange]

@[simp]
theorem matRange_one : matRange (1 : Matrix n n 𝕜) = ⊤ := by
  simp [matRange]

/-- The rank of a matrix equals the dimension of its Euclidean range `matRange A`. -/
theorem rank_eq_finrank_matRange (A : Matrix n n 𝕜) :
    A.rank = Module.finrank 𝕜 (matRange A) :=
  A.rank_eq_finrank_range_toEuclideanLin

/-- The orthogonal projection matrix onto a subspace $U \le \mathbb{K}^n$. -/
def subspaceProj (U : Submodule 𝕜 (EuclideanSpace 𝕜 n)) : Matrix n n 𝕜 :=
  (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm U.starProjection

theorem subspaceProj_def (U : Submodule 𝕜 (EuclideanSpace 𝕜 n)) :
    subspaceProj U = (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm U.starProjection := by
  rfl

@[simp]
theorem toEuclideanCLM_subspaceProj (U : Submodule 𝕜 (EuclideanSpace 𝕜 n)) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (subspaceProj U) = U.starProjection :=
  (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)).apply_symm_apply U.starProjection

@[simp]
theorem toEuclideanLin_subspaceProj (U : Submodule 𝕜 (EuclideanSpace 𝕜 n)) :
    (subspaceProj U).toEuclideanLin = (U.starProjection : EuclideanSpace 𝕜 n →ₗ[𝕜] _) := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_subspaceProj]

@[simp]
theorem subspaceProj_bot : subspaceProj (⊥ : Submodule 𝕜 (EuclideanSpace 𝕜 n)) = 0 := by
  simp [subspaceProj]

@[simp]
theorem subspaceProj_top : subspaceProj (⊤ : Submodule 𝕜 (EuclideanSpace 𝕜 n)) = 1 := by
  rw [subspaceProj, Submodule.starProjection_top', map_one]

/-- If $U \le V$, then `subspaceProj U * subspaceProj V = subspaceProj U`. -/
theorem subspaceProj_mul_of_le {U V : Submodule 𝕜 (EuclideanSpace 𝕜 n)} (h : U ≤ V) :
    subspaceProj U * subspaceProj V = subspaceProj U := by
  apply Matrix.toEuclideanLin.injective
  ext1 x
  have hcomp := DFunLike.congr_fun
    (Submodule.starProjection_comp_starProjection_of_le h) x
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    toEuclideanLin_subspaceProj, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply] using hcomp

/-- For every subspace $U \le \mathbb{K}^n$, `subspaceProj U` is Hermitian. -/
theorem isHermitian_subspaceProj (U : Submodule 𝕜 (EuclideanSpace 𝕜 n)) :
    (subspaceProj U).IsHermitian :=
  Matrix.isSymmetric_toEuclideanLin_iff.mp <| by
    rw [toEuclideanLin_subspaceProj]
    exact U.starProjection_isSymmetric

/-- For every subspace $U \le \mathbb{K}^n$, `subspaceProj U` is a star projection
(Hermitian idempotent). -/
theorem isStarProjection_subspaceProj (U : Submodule 𝕜 (EuclideanSpace 𝕜 n)) :
    IsStarProjection (subspaceProj U) := by
  rw [isStarProjection_iff']
  exact ⟨subspaceProj_mul_of_le le_rfl, (isHermitian_subspaceProj U).eq⟩

theorem posSemidef_subspaceProj (U : Submodule 𝕜 (EuclideanSpace 𝕜 n)) :
    (subspaceProj U).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (subspaceProj U)
  rwa [(isHermitian_subspaceProj U).eq,
    (isStarProjection_subspaceProj U).isIdempotentElem.eq] at h

@[simp]
theorem matRange_subspaceProj (U : Submodule 𝕜 (EuclideanSpace 𝕜 n)) :
    matRange (subspaceProj U) = U := by
  rw [matRange, toEuclideanLin_subspaceProj]
  exact U.range_starProjection

@[simp]
theorem rank_subspaceProj (U : Submodule 𝕜 (EuclideanSpace 𝕜 n)) :
    (subspaceProj U).rank = Module.finrank 𝕜 U := by
  rw [rank_eq_finrank_matRange, matRange_subspaceProj]

/-- Every star projection matrix $P$ is the orthogonal projection onto its own range. -/
theorem subspaceProj_matRange_of_isStarProjection {P : Matrix n n 𝕜}
    (hP : IsStarProjection P) : subspaceProj (matRange P) = P := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_subspaceProj]
  have hsymm : P.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
  have hidem : IsIdempotentElem P.toEuclideanLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same,
      hP.isIdempotentElem.eq]
  have hproj : P.toEuclideanLin.IsSymmetricProjection := ⟨hidem, hsymm⟩
  obtain ⟨_, heq⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hproj
  exact heq.symm

/-- `subspaceProj` is injective on subspaces of `EuclideanSpace 𝕜 n`. -/
theorem subspaceProj_injective :
    Function.Injective (subspaceProj : Submodule 𝕜 (EuclideanSpace 𝕜 n) → Matrix n n 𝕜) :=
  fun _ _ h ↦ by simpa using congrArg matRange h

/-- If $U \le V$, then `subspaceProj V * subspaceProj U = subspaceProj U`. -/
theorem mul_subspaceProj_of_le {U V : Submodule 𝕜 (EuclideanSpace 𝕜 n)} (h : U ≤ V) :
    subspaceProj V * subspaceProj U = subspaceProj U := by
  have h1 := congrArg Matrix.conjTranspose (subspaceProj_mul_of_le h)
  rwa [Matrix.conjTranspose_mul, (isHermitian_subspaceProj U).eq,
    (isHermitian_subspaceProj V).eq] at h1

/-- Orthogonal projections are ordered in the Loewner partial order if and only if their range
subspaces are ordered by inclusion. -/
theorem subspaceProj_le_iff {U V : Submodule 𝕜 (EuclideanSpace 𝕜 n)} :
    subspaceProj U ≤ subspaceProj V ↔ U ≤ V := by
  refine ⟨fun hle x hx ↦ ?_, fun hUV ↦ ?_⟩
  · rw [Matrix.le_iff] at hle
    have hinner := hle.re_dotProduct_nonneg x.ofLp
    have hre (W : Submodule 𝕜 (EuclideanSpace 𝕜 n)) :
        RCLike.re (star x.ofLp ⬝ᵥ ((subspaceProj W) *ᵥ x.ofLp)) = ‖W.starProjection x‖ ^ 2 := by
      have h1 : (star x.ofLp ⬝ᵥ ((subspaceProj W) *ᵥ x.ofLp)) =
          ⟪x, (subspaceProj W).toEuclideanLin x⟫_𝕜 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rfl
      have h2 : (subspaceProj W).toEuclideanLin x = W.starProjection x := by
        rw [toEuclideanLin_subspaceProj, ContinuousLinearMap.coe_coe]
      have h3 : W.starProjection (W.starProjection x) = W.starProjection x :=
        DFunLike.congr_fun W.isIdempotentElem_starProjection.eq x
      have h4 : ⟪x, W.starProjection (W.starProjection x)⟫_𝕜 =
          ⟪W.starProjection x, W.starProjection x⟫_𝕜 :=
        (W.starProjection_isSymmetric x (W.starProjection x)).symm
      rw [h1, h2]
      conv_lhs => rw [← h3]
      rw [h4, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hdiff :
        RCLike.re (star x.ofLp ⬝ᵥ ((subspaceProj V - subspaceProj U) *ᵥ x.ofLp)) =
          ‖V.starProjection x‖ ^ 2 - ‖U.starProjection x‖ ^ 2 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, hre V, hre U]
    rw [hdiff, Submodule.starProjection_eq_self_iff.mpr hx] at hinner
    have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection x V
    have hzero : ‖Vᗮ.starProjection x‖ = 0 := by
      nlinarith [sq_nonneg ‖Vᗮ.starProjection x‖, norm_nonneg (Vᗮ.starProjection x)]
    have horth : Vᗮ.starProjection x = 0 := norm_eq_zero.mp hzero
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := V) x
    rw [horth, add_zero] at hsum
    exact Submodule.starProjection_eq_self_iff.mp hsum
  · rw [Matrix.le_iff]
    have hproj : IsStarProjection (subspaceProj V - subspaceProj U) :=
      (isStarProjection_subspaceProj U).sub_of_mul_eq_left
        (isStarProjection_subspaceProj V) (subspaceProj_mul_of_le hUV)
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self (subspaceProj V - subspaceProj U)
    rwa [hproj.isHermitian.eq, hproj.isIdempotentElem.eq] at hpsd

/-- For two orthogonal projections $P$ and $Q$, $P \le Q$ in the Loewner order iff
$\mathrm{Ran}\,P \le \mathrm{Ran}\,Q$. -/
theorem le_iff_matRange_le_of_isStarProjection {P Q : Matrix n n 𝕜}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P ≤ Q ↔ matRange P ≤ matRange Q := by
  conv_lhs => rw [← subspaceProj_matRange_of_isStarProjection hP,
    ← subspaceProj_matRange_of_isStarProjection hQ]
  exact subspaceProj_le_iff

/-- The **join** $P \vee Q$ of two orthogonal projections, defined as the orthogonal projection
onto $\mathrm{Ran}\,P + \mathrm{Ran}\,Q$. -/
def projJoin (P Q : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  subspaceProj (matRange P ⊔ matRange Q)

/-- The **meet** $P \wedge Q$ of two orthogonal projections, defined as the orthogonal projection
onto $\mathrm{Ran}\,P \cap \mathrm{Ran}\,Q$. -/
def projMeet (P Q : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  subspaceProj (matRange P ⊓ matRange Q)

theorem projJoin_def (P Q : Matrix n n 𝕜) :
    projJoin P Q = subspaceProj (matRange P ⊔ matRange Q) := by
  rfl

theorem projMeet_def (P Q : Matrix n n 𝕜) :
    projMeet P Q = subspaceProj (matRange P ⊓ matRange Q) := by
  rfl

theorem isStarProjection_projJoin (P Q : Matrix n n 𝕜) :
    IsStarProjection (projJoin P Q) :=
  isStarProjection_subspaceProj _

theorem isStarProjection_projMeet (P Q : Matrix n n 𝕜) :
    IsStarProjection (projMeet P Q) :=
  isStarProjection_subspaceProj _

@[simp]
theorem matRange_projJoin (P Q : Matrix n n 𝕜) :
    matRange (projJoin P Q) = matRange P ⊔ matRange Q :=
  matRange_subspaceProj _

@[simp]
theorem matRange_projMeet (P Q : Matrix n n 𝕜) :
    matRange (projMeet P Q) = matRange P ⊓ matRange Q :=
  matRange_subspaceProj _

@[simp]
theorem projJoin_zero_zero : projJoin (0 : Matrix n n 𝕜) 0 = 0 := by
  simp [projJoin]

@[simp]
theorem projMeet_zero_zero : projMeet (0 : Matrix n n 𝕜) 0 = 0 := by
  simp [projMeet]

@[simp]
theorem projJoin_one_one : projJoin (1 : Matrix n n 𝕜) 1 = 1 := by
  simp [projJoin]

@[simp]
theorem projMeet_one_one : projMeet (1 : Matrix n n 𝕜) 1 = 1 := by
  simp [projMeet]

theorem projJoin_comm (P Q : Matrix n n 𝕜) : projJoin P Q = projJoin Q P := by
  simp [projJoin, sup_comm]

theorem projMeet_comm (P Q : Matrix n n 𝕜) : projMeet P Q = projMeet Q P := by
  simp [projMeet, inf_comm]

theorem projJoin_mono {P₁ P₂ Q₁ Q₂ : Matrix n n 𝕜}
    (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hQ₁ : IsStarProjection Q₁) (hQ₂ : IsStarProjection Q₂)
    (hP : P₁ ≤ P₂) (hQ : Q₁ ≤ Q₂) :
    projJoin P₁ Q₁ ≤ projJoin P₂ Q₂ := by
  rw [projJoin_def, projJoin_def, subspaceProj_le_iff]
  exact sup_le_sup ((le_iff_matRange_le_of_isStarProjection hP₁ hP₂).mp hP)
    ((le_iff_matRange_le_of_isStarProjection hQ₁ hQ₂).mp hQ)

theorem projMeet_mono {P₁ P₂ Q₁ Q₂ : Matrix n n 𝕜}
    (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hQ₁ : IsStarProjection Q₁) (hQ₂ : IsStarProjection Q₂)
    (hP : P₁ ≤ P₂) (hQ : Q₁ ≤ Q₂) :
    projMeet P₁ Q₁ ≤ projMeet P₂ Q₂ := by
  rw [projMeet_def, projMeet_def, subspaceProj_le_iff]
  exact inf_le_inf ((le_iff_matRange_le_of_isStarProjection hP₁ hP₂).mp hP)
    ((le_iff_matRange_le_of_isStarProjection hQ₁ hQ₂).mp hQ)

/-- **Grassmann dimension formula for orthogonal projections** (Section 2, proof of Theorem 2.1):
$$\mathrm{rank}(P \vee Q) + \mathrm{rank}(P \wedge Q) = \mathrm{rank}\,P + \mathrm{rank}\,Q.$$ -/
theorem rank_projJoin_add_rank_projMeet (P Q : Matrix n n 𝕜) :
    (projJoin P Q).rank + (projMeet P Q).rank = P.rank + Q.rank := by
  rw [projJoin_def, projMeet_def, rank_subspaceProj, rank_subspaceProj,
    rank_eq_finrank_matRange P, rank_eq_finrank_matRange Q]
  exact Submodule.finrank_sup_add_finrank_inf_eq (matRange P) (matRange Q)

end OrthogonalProjectionLattice

/-! ### 3. Spectral Projections $E_X(t) = \mathbf{1}_{(t,\infty)}(X)$ and Eigenvalue Counting -/

section SpectralProjections

variable [Fintype n] [DecidableEq n]

/-- The strict upper spectral subspace $W_X(t) = \bigoplus_{\lambda > t} \ker(X - \lambda I)$
of a square matrix $X$ at threshold $t \in \mathbb{R}$. -/
def spectralSubspace (X : Matrix n n 𝕜) (t : ℝ) : Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
  Module.End.pointSpectralSubspace X.toEuclideanLin (Set.Ioi t)

/-- The strict upper **spectral projection** $E_X(t) = \mathbf{1}_{(t,\infty)}(X)$ of a square
matrix $X$ at threshold $t \in \mathbb{R}$, defined via the real continuous functional calculus. -/
def spectralProj (X : Matrix n n 𝕜) (t : ℝ) : Matrix n n 𝕜 :=
  cfc ((Set.Ioi t).indicator (1 : ℝ → ℝ)) X

theorem spectralSubspace_def (X : Matrix n n 𝕜) (t : ℝ) :
    spectralSubspace X t = Module.End.pointSpectralSubspace X.toEuclideanLin (Set.Ioi t) := by
  rfl

theorem spectralProj_def (X : Matrix n n 𝕜) (t : ℝ) :
    spectralProj X t = cfc ((Set.Ioi t).indicator (1 : ℝ → ℝ)) X := by
  rfl

/-- Every spectral projection $E_X(t)$ is a star projection. -/
theorem isStarProjection_spectralProj (X : Matrix n n 𝕜) (t : ℝ) :
    IsStarProjection (spectralProj X t) :=
  TauCeti.isStarProjection_cfc_indicator X (Set.Ioi t)

theorem isHermitian_spectralProj (X : Matrix n n 𝕜) (t : ℝ) :
    (spectralProj X t).IsHermitian :=
  (isStarProjection_spectralProj X t).isHermitian

theorem posSemidef_spectralProj (X : Matrix n n 𝕜) (t : ℝ) :
    (spectralProj X t).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (spectralProj X t)
  rwa [(isHermitian_spectralProj X t).eq,
    (isStarProjection_spectralProj X t).isIdempotentElem.eq] at h

/-- For a Hermitian matrix $X$, the spectral projection $E_X(t)$ is the orthogonal projection
onto the spectral subspace $W_X(t)$. -/
theorem spectralProj_eq_subspaceProj {X : Matrix n n 𝕜}
    (hX : X.IsHermitian) (t : ℝ) :
    spectralProj X t = subspaceProj (spectralSubspace X t) := by
  apply Matrix.toEuclideanLin.injective
  rw [spectralProj_def, hX.toEuclideanLin_cfc_indicator (Set.Ioi t),
    toEuclideanLin_subspaceProj, spectralSubspace_def]

/-- For a Hermitian matrix $X$, the range of $E_X(t)$ is $W_X(t)$. -/
theorem matRange_spectralProj {X : Matrix n n 𝕜}
    (hX : X.IsHermitian) (t : ℝ) :
    matRange (spectralProj X t) = spectralSubspace X t := by
  rw [spectralProj_eq_subspaceProj hX, matRange_subspaceProj]

/-- The spectral projections $t \mapsto E_X(t)$ of a Hermitian matrix $X$ are antitone in $t$. -/
theorem spectralProj_antitone {X : Matrix n n 𝕜}
    (hX : X.IsHermitian) {s t : ℝ} (hst : s ≤ t) :
    spectralProj X t ≤ spectralProj X s := by
  rw [spectralProj_eq_subspaceProj hX t, spectralProj_eq_subspaceProj hX s, subspaceProj_le_iff]
  exact Module.End.pointSpectralSubspace_mono (Set.Ioi_subset_Ioi hst)

/-- For a Hermitian matrix $X$, $\mathrm{rank}\,E_X(t)$ counts the eigenvalues of $X$ strictly
larger than $t$ (Section 2, proof of Theorem 2.1). -/
theorem rank_spectralProj {X : Matrix n n 𝕜}
    (hX : X.IsHermitian) (t : ℝ) :
    (spectralProj X t).rank = #{i : n | t < hX.eigenvalues i} := by
  have htr1 : RCLike.re (spectralProj X t).trace = ((spectralProj X t).rank : ℝ) :=
    Matrix.isStarProjection_re_trace_eq_rank (isStarProjection_spectralProj X t)
  have htr2 : RCLike.re (spectralProj X t).trace = (#{i : n | t < hX.eigenvalues i} : ℝ) := by
    rw [spectralProj_def, hX.trace_cfc, map_sum]
    simp only [RCLike.ofReal_re, Set.indicator_apply, Set.mem_Ioi, Pi.one_apply,
       Finset.card_filter]
    norm_cast
  exact_mod_cast htr1.symm.trans htr2

/-- If $t$ is strictly below every element of `spectrum ℝ X`, then $E_X(t) = 1$. -/
theorem spectralProj_eq_one_of_forall_lt {X : Matrix n n 𝕜}
    (hX : X.IsHermitian) {t : ℝ} (ht : ∀ μ ∈ spectrum ℝ X, t < μ) :
    spectralProj X t = 1 := by
  rw [spectralProj_def, ← cfc_one ℝ X hX.isSelfAdjoint]
  exact cfc_congr fun x hx ↦ Set.indicator_of_mem (ht x hx) 1

/-- If every element of `spectrum ℝ X` is $\le t$, then $E_X(t) = 0$. -/
theorem spectralProj_eq_zero_of_forall_le {X : Matrix n n 𝕜}
    {t : ℝ} (ht : ∀ μ ∈ spectrum ℝ X, μ ≤ t) :
    spectralProj X t = 0 := by
  rw [spectralProj_def, ← cfc_zero ℝ X]
  exact cfc_congr fun x hx ↦ Set.indicator_of_notMem (not_lt.mpr (ht x hx)) 1

/-- If $s$ and $t$ have the same elements of `spectrum ℝ X` strictly above them, then
$E_X(s) = E_X(t)$. -/
theorem spectralProj_eq_of_forall_iff {X : Matrix n n 𝕜}
    {s t : ℝ} (hst : ∀ μ ∈ spectrum ℝ X, s < μ ↔ t < μ) :
    spectralProj X s = spectralProj X t := by
  rw [spectralProj_def, spectralProj_def]
  refine cfc_congr fun x hx ↦ ?_
  by_cases hsx : s < x
  · rw [Set.indicator_of_mem hsx, Set.indicator_of_mem ((hst x hx).mp hsx)]
  · rw [Set.indicator_of_notMem hsx, Set.indicator_of_notMem (mt (hst x hx).mpr hsx)]

end SpectralProjections

end Papers.arxiv_2609_39659

end
