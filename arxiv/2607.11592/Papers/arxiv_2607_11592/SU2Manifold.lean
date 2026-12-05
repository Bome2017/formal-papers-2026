module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "The Lorentzian
   Problem on the Group $SU(2)$", arXiv:2607.11592, https://arxiv.org/abs/2607.11592. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.Subgroup.SpecialUnitary
public import TauCeti.Geometry.Lie.Tangent.LeftInvariantDerivation
public import TauCeti.RepresentationTheory.SU2.LieAlgebra

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# The Lorentzian Problem on $SU(2)$: Parametrization and Lie-Group Manifold

Parametrization, topology, and smooth $\mathbb{R}^3$-modeled Lie-group structure on
$\mathrm{SU}(2)$ (`TauCeti.SU2`):
1. Explicit $(z_1, z_2)$ and $(x_1, y_1, x_2, y_2)$ parametrizations (`su2MatrixOfPair`,
   `su2OfRealCoords`), homeomorphism `su2HomeomorphSphere` with $S^3$, and path-connectedness
   (`su2ConnectedSpace`).
2. Smooth $\mathbb{R}^3$-modeled Lie-group structure (`su2ChartedSpace`, `su2IsManifold`,
   `su2LieGroup`, `isSmoothEmbedding_su2Entries`) with entrywise regularity characterizations
   (`contMDiffWithinAt_su2_iff_entries`, `contMDiffOn_su2_iff_entries`,
   `contMDiffAt_su2_iff_entries`, `contMDiff_su2_iff_entries`, `contMDiffOn_real_su2_iff_entries`).
3. Lie-algebra bridge (`pauliDeriv`, `pauliDeriv_lie`, `coe_lieExp_pauliDeriv`,
   `mfderiv_entries_pauliDeriv_one`) identifying $\mathbb{R}^3$ with left-invariant derivations.

## Main declarations

* `Papers.«arxiv-2607.11592».su2MatrixOfPair`, `Papers.«arxiv-2607.11592».su2OfRealCoords`
* `Papers.«arxiv-2607.11592».su2HomeomorphSphere`, `Papers.«arxiv-2607.11592».su2ConnectedSpace`
* `Papers.«arxiv-2607.11592».su2ChartedSpace`, `Papers.«arxiv-2607.11592».su2IsManifold`,
  `Papers.«arxiv-2607.11592».su2LieGroup`
* `Papers.«arxiv-2607.11592».pauliDeriv`, `Papers.«arxiv-2607.11592».pauliDeriv_lie`,
  `Papers.«arxiv-2607.11592».coe_lieExp_pauliDeriv`

## Source correspondence

* `main.tex` (`arXiv:2607.11592v1`), Section 1.

## Formalization notes

None.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace Papers.arxiv_2607_11592

open TauCeti TauCeti.Lie TauCeti.Manifold

/-! ### 1. Matrix and Unit-Sphere Parametrization of `SU(2)` -/

/-- The $2 \times 2$ complex matrix $\begin{pmatrix} z_1 & z_2 \\ -\bar z_2 & \bar z_1
\end{pmatrix}$ parametrizing $\mathrm{SU}(2)$ on $|z_1|^2 + |z_2|^2 = 1$. -/
def su2MatrixOfPair (z₁ z₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![z₁, z₂], ![-star z₂, star z₁]]

/-- The $(0,0)$ entry of `su2MatrixOfPair z₁ z₂` equals `z₁`. -/
@[simp] theorem su2MatrixOfPair_apply_zero_zero (z₁ z₂ : ℂ) : su2MatrixOfPair z₁ z₂ 0 0 = z₁ := by
  simp [su2MatrixOfPair]

/-- The $(0,1)$ entry of `su2MatrixOfPair z₁ z₂` equals `z₂`. -/
@[simp] theorem su2MatrixOfPair_apply_zero_one (z₁ z₂ : ℂ) : su2MatrixOfPair z₁ z₂ 0 1 = z₂ := by
  simp [su2MatrixOfPair]

/-- The $(1,0)$ entry of `su2MatrixOfPair z₁ z₂` equals `-star z₂`. -/
@[simp] theorem su2MatrixOfPair_apply_one_zero (z₁ z₂ : ℂ) :
    su2MatrixOfPair z₁ z₂ 1 0 = -star z₂ := by simp [su2MatrixOfPair]

/-- The $(1,1)$ entry of `su2MatrixOfPair z₁ z₂` equals `star z₁`. -/
@[simp] theorem su2MatrixOfPair_apply_one_one (z₁ z₂ : ℂ) :
    su2MatrixOfPair z₁ z₂ 1 1 = star z₁ := by simp [su2MatrixOfPair]

/-- The $2 \times 2$ complex matrix associated with real coordinates
$(x_1, y_1, x_2, y_2) \in \mathbb{R}^4$ via $z_1 = x_1 + i y_1$ and $z_2 = x_2 + i y_2$. -/
def su2MatrixOfRealCoords (x₁ y₁ x₂ y₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2MatrixOfPair ⟨x₁, y₁⟩ ⟨x₂, y₂⟩

/-- Unfolding of `su2MatrixOfRealCoords` in terms of `su2MatrixOfPair`. -/
@[simp] theorem su2MatrixOfRealCoords_def (x₁ y₁ x₂ y₂ : ℝ) :
    su2MatrixOfRealCoords x₁ y₁ x₂ y₂ = su2MatrixOfPair ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ := by
  rw [su2MatrixOfRealCoords]

private theorem su2MatrixOfPair_mul_star (z₁ z₂ : ℂ) :
    su2MatrixOfPair z₁ z₂ * star (su2MatrixOfPair z₁ z₂) =
      ((Complex.normSq z₁ + Complex.normSq z₂ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2MatrixOfPair, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.star_eq_conjTranspose, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] <;> ring

private theorem star_su2MatrixOfPair_mul (z₁ z₂ : ℂ) :
    star (su2MatrixOfPair z₁ z₂) * su2MatrixOfPair z₁ z₂ =
      ((Complex.normSq z₁ + Complex.normSq z₂ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2MatrixOfPair, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.star_eq_conjTranspose, Complex.conj_mul',
    Complex.normSq_eq_norm_sq] <;> ring

private theorem det_su2MatrixOfPair (z₁ z₂ : ℂ) :
    (su2MatrixOfPair z₁ z₂).det = ((Complex.normSq z₁ + Complex.normSq z₂ : ℝ) : ℂ) := by
  simp [Matrix.det_fin_two, su2MatrixOfPair, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Characterization of `Matrix.specialUnitaryGroup (Fin 2) ℂ` as pairs `(z₁, z₂)` on the
unit sphere in $\mathbb{C}^2$. -/
theorem mem_specialUnitaryGroup_iff_exists_pair {A : Matrix (Fin 2) (Fin 2) ℂ} :
    A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔
      ∃ z₁ z₂ : ℂ, Complex.normSq z₁ + Complex.normSq z₂ = 1 ∧ A = su2MatrixOfPair z₁ z₂ := by
  constructor
  · intro hA; have hstar := Matrix.specialUnitaryGroup.star_eq_adjugate ⟨A, hA⟩
    have h10 : A 1 0 = -star (A 0 1) := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.adjugate_fin_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ star (M 0 1)) hstar
    have h11 : A 1 1 = star (A 0 0) := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.adjugate_fin_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ star (M 1 1)) hstar
    have heq : A = su2MatrixOfPair (A 0 0) (A 0 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h11]
    have hdet : A.det = 1 := hA.2; rw [heq, det_su2MatrixOfPair] at hdet
    exact ⟨A 0 0, A 0 1, by exact_mod_cast hdet, heq⟩
  · rintro ⟨z₁, z₂, hnorm, rfl⟩; refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [star_su2MatrixOfPair_mul, hnorm, Complex.ofReal_one, one_smul]
    · rw [su2MatrixOfPair_mul_star, hnorm, Complex.ofReal_one, one_smul]
    · change (su2MatrixOfPair z₁ z₂).det = 1; rw [det_su2MatrixOfPair, hnorm, Complex.ofReal_one]

/-- Entrywise characterization of membership in `Matrix.specialUnitaryGroup (Fin 2) ℂ`. -/
theorem mem_specialUnitaryGroup_iff_entries {A : Matrix (Fin 2) (Fin 2) ℂ} :
    A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔
      A 1 0 = -star (A 0 1) ∧ A 1 1 = star (A 0 0) ∧
        Complex.normSq (A 0 0) + Complex.normSq (A 0 1) = 1 := by
  refine ⟨fun hA ↦ ?_, fun ⟨h10, h11, hnorm⟩ ↦
      mem_specialUnitaryGroup_iff_exists_pair.mpr ⟨A 0 0, A 0 1, hnorm, by
        ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h11]⟩⟩
  rcases mem_specialUnitaryGroup_iff_exists_pair.mp hA with ⟨z₁, z₂, hnorm, rfl⟩; simp [hnorm]

/-- `su2MatrixOfRealCoords x₁ y₁ x₂ y₂` lies in $\mathrm{SU}(2)$ if and only if
$x_1^2 + y_1^2 + x_2^2 + y_2^2 = 1$. -/
theorem su2MatrixOfRealCoords_mem_iff (x₁ y₁ x₂ y₂ : ℝ) :
    su2MatrixOfRealCoords x₁ y₁ x₂ y₂ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔
      x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2 = 1 := by
  rw [su2MatrixOfRealCoords_def, mem_specialUnitaryGroup_iff_entries]
  simp [Complex.normSq_apply, pow_two]; ring_nf

/-- Element of `SU2` constructed from real coordinates on the unit sphere $S^3 \subset
\mathbb{R}^4$. -/
def su2OfRealCoords (x₁ y₁ x₂ y₂ : ℝ) (h : x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2 = 1) : SU2 :=
  ⟨su2MatrixOfRealCoords x₁ y₁ x₂ y₂, (su2MatrixOfRealCoords_mem_iff x₁ y₁ x₂ y₂).mpr h⟩

/-- Underlying matrix of `su2OfRealCoords x₁ y₁ x₂ y₂ h`. -/
@[simp] theorem coe_su2OfRealCoords (x₁ y₁ x₂ y₂ : ℝ)
    (h : x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2 = 1) :
    (su2OfRealCoords x₁ y₁ x₂ y₂ h : Matrix (Fin 2) (Fin 2) ℂ) =
      su2MatrixOfRealCoords x₁ y₁ x₂ y₂ := by rw [su2OfRealCoords]

/-- Explicit homeomorphism from `SU2` to the unit sphere $S^3 \subset \mathbb{R}^4$. -/
def su2HomeomorphSphere : SU2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun q := ⟨WithLp.toLp 2 ![(q.1 0 0).re, (q.1 0 0).im, (q.1 0 1).re, (q.1 0 1).im], by
    have hq := (mem_specialUnitaryGroup_iff_entries.mp q.2).2.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin 4, ‖(WithLp.toLp 2
        ![(q.1 0 0).re, (q.1 0 0).im, (q.1 0 1).re, (q.1 0 1).im]) i‖ ^ 2) = 1 := by
      simp only [Fin.sum_univ_four]
      change ‖(q.1 0 0).re‖ ^ 2 + ‖(q.1 0 0).im‖ ^ 2 +
          ‖(q.1 0 1).re‖ ^ 2 + ‖(q.1 0 1).im‖ ^ 2 = 1
      simpa [Real.norm_eq_abs, sq_abs, Complex.normSq_apply, pow_two, add_assoc] using hq
    rw [hsum, Real.sqrt_one]⟩
  invFun s := su2OfRealCoords (s.1 0) (s.1 1) (s.1 2) (s.1 3) (by
    have hs : √(∑ i : Fin 4, ‖s.1 i‖ ^ 2) = 1 := by
      simpa only [mem_sphere_zero_iff_norm, dist_zero_right, EuclideanSpace.norm_eq] using s.2
    have hsq := congrArg (· ^ 2) hs
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow, Fin.sum_univ_four] at hsq
    simpa [Real.norm_eq_abs, sq_abs, add_assoc] using hsq)
  left_inv q := by
    apply Subtype.ext; have hq := mem_specialUnitaryGroup_iff_entries.mp q.2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [su2OfRealCoords, su2MatrixOfRealCoords, su2MatrixOfPair, hq.1, hq.2.1]
  right_inv s := by apply Subtype.ext; ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ ?_)) _
    have he (a b : Fin 2) : Continuous (fun q : SU2 ↦ q.1 a b) :=
      (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
    fin_cases i <;> [exact Complex.continuous_re.comp (he 0 0);
      exact Complex.continuous_im.comp (he 0 0);
      exact Complex.continuous_re.comp (he 0 1);
      exact Complex.continuous_im.comp (he 0 1)]
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    have hc (k : Fin 4) : Continuous (fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        s.1 k) := (PiLp.continuous_apply 2 (fun _ ↦ ℝ) k).comp continuous_subtype_val
    have hi (k₁ k₂ : Fin 4) : Continuous (fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        (⟨s.1 k₁, s.1 k₂⟩ : ℂ)) :=
      (Complex.equivRealProdCLM.symm.continuous.comp ((hc k₁).prodMk (hc k₂))).congr fun _ ↦ rfl
    fin_cases i <;> fin_cases j
    · exact (hi 0 1).congr fun _ ↦ rfl
    · exact (hi 2 3).congr fun _ ↦ rfl
    · exact (hi 2 3).star.neg.congr fun _ ↦ by simp [su2MatrixOfRealCoords]
    · exact (hi 0 1).star.congr fun _ ↦ by simp [su2MatrixOfRealCoords]

/-- The group `SU2` is path-connected, inherited from `su2HomeomorphSphere`. -/
theorem isPathConnected_su2 : IsPathConnected (Set.univ : Set SU2) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have _ := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 4)) (r := 1) (by norm_num))
  let _ : PathConnectedSpace SU2 :=
    su2HomeomorphSphere.symm.surjective.pathConnectedSpace su2HomeomorphSphere.symm.continuous
  exact isPathConnected_univ (X := SU2)

/-- Connectedness instance on `SU2`. -/
scoped instance su2ConnectedSpace : ConnectedSpace SU2 where
  isPreconnected_univ := isPathConnected_su2.isConnected.isPreconnected; toNonempty := ⟨1⟩

/-! ### 2. Lie-Group Structure on `SU(2)` Modeled on `Fin 3 → ℝ` -/

/-- Canonical group homomorphism embedding `SU2` into `GL (Fin 2) ℂ`. -/
def su2ToGL : SU2 →* GL (Fin 2) ℂ where
  toFun A := ⟨A.1, (A⁻¹).1, A.2.1.2, A.2.1.1⟩
  map_one' := Units.ext rfl; map_mul' _ _ := Units.ext rfl

/-- The underlying $2 \times 2$ matrix of `su2ToGL A` equals `A.1`. -/
@[simp] theorem coe_su2ToGL (A : SU2) : (su2ToGL A : Matrix (Fin 2) (Fin 2) ℂ) = A.1 := by
  rw [su2ToGL]; rfl

/-- Every element in the image of `su2ToGL` lies in `GLSpecialUnitary (Fin 2) ℂ`. -/
theorem su2ToGL_mem_GLSpecialUnitary (A : SU2) : su2ToGL A ∈ GLSpecialUnitary (Fin 2) ℂ :=
  GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mpr A.2

/-- Topological group isomorphism between `SU2` and `GLSpecialUnitary (Fin 2) ℂ`. -/
def su2EquivGLSpecialUnitary : SU2 ≃ₜ* GLSpecialUnitary (Fin 2) ℂ where
  toFun A := ⟨su2ToGL A, su2ToGL_mem_GLSpecialUnitary A⟩
  invFun B := ⟨(B : GL (Fin 2) ℂ).1, GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mp B.2⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)
  continuous_toFun := continuous_induced_rng.2
    (Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_subtype_val.star⟩)
  continuous_invFun := continuous_induced_rng.2 (Units.continuous_val.comp continuous_subtype_val)

private structure SU2LieGroupAtlas (c : ChartedSpace (Fin 3 → ℝ) SU2) where
  isManifold : let _ := c; IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2
  lieGroup : let _ := c; LieGroup 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2
  isSmoothEmbedding_entries : let _ := c
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
      (fun q : SU2 ↦ fun i j : Fin 2 ↦ q.1 i j)
  pauliDeriv : let _ := c; (Fin 3 → ℝ) ≃ₗ[ℝ] LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2
  pauliDeriv_lie : let _ := c; ∀ x y : Fin 3 → ℝ, ⁅pauliDeriv x, pauliDeriv y⁆ = pauliDeriv (x ⨯₃ y)
  coe_lieExp_pauliDeriv : let _ := c; ∀ x : Fin 3 → ℝ,
    ((lieExp (pauliDeriv x) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-Complex.I / 2) • pauli x)
  mfderiv_entries_pauliDeriv_one : let _ := c; ∀ x : Fin 3 → ℝ,
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ)
      (fun q : SU2 ↦ fun i j : Fin 2 ↦ q.1 i j) (1 : SU2)
      (leftInvariantDerivationEquivGroupLieAlgebra
        (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞) (by simp) (1 : SU2))
        (pauliDeriv x)) = fun i j : Fin 2 ↦ ((-Complex.I / 2) • pauli x) i j

section MatrixTopEquiv
open scoped Matrix.Norms.Operator
private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
private abbrev piMatTop : TopologicalSpace M₂ := inferInstance
private abbrev piMatTopRing : @IsTopologicalRing M₂ piMatTop _ := inferInstance
private theorem matrix_linftyOpTopologicalSpace_eq_pi :
    Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ) = piMatTop := by
  let e : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℝ] M₂ :=
    ⟨⟨⟨Matrix.of, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun A i j ↦ A i j, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let T₁ := Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ)
  have hc1 : @Continuous M₂ M₂ T₁ piMatTop id := by
    let _ : TopologicalSpace M₂ := T₁
    let _ : NormedAddCommGroup M₂ := Matrix.linftyOpNormedAddCommGroup
    let _ : NormedSpace ℝ M₂ := Matrix.linftyOpNormedSpace; let _ := Module.Finite.equiv e
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun A : M₂ ↦ A i j, map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } : M₂ →ₗ[ℝ] ℂ)
  have hc2 : @Continuous M₂ M₂ piMatTop T₁ id := by
    let _ : TopologicalSpace M₂ := T₁
    let _ : NormedAddCommGroup M₂ := Matrix.linftyOpNormedAddCommGroup
    let _ : NormedSpace ℝ M₂ := Matrix.linftyOpNormedSpace
    exact LinearMap.continuous_of_finiteDimensional (e.toLinearMap : (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] M₂)
  exact TopologicalSpace.ext_iff.mpr fun s ↦
    ⟨fun hs ↦ hc2.isOpen_preimage s hs, fun hs ↦ hc1.isOpen_preimage s hs⟩
private theorem matrix_exp_of_top_eq {T₁ T₂ : TopologicalSpace M₂} (hT : T₁ = T₂)
    (hR₁ : @IsTopologicalRing M₂ T₁ _) (hR₂ : @IsTopologicalRing M₂ T₂ _) (A : M₂) :
    @NormedSpace.exp M₂ _ T₁ hR₁ A = @NormedSpace.exp M₂ _ T₂ hR₂ A := by subst hT; rfl
private theorem matrix_exp_linfty_eq_pi (A : M₂) :
    @NormedSpace.exp M₂ _ (Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ)) _ A =
      @NormedSpace.exp M₂ _ piMatTop piMatTopRing A :=
  matrix_exp_of_top_eq matrix_linftyOpTopologicalSpace_eq_pi
    (by let _ := Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ)
        let _ : NormedRing M₂ := Matrix.linftyOpNormedRing; infer_instance) piMatTopRing A
end MatrixTopEquiv

section Construction
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance 2000] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing
private abbrev Gsu := GLSpecialUnitary (Fin 2) ℂ
private abbrev su₂Sub := lieSubalgebraOfSubgroup (I := 𝓘(ℝ, M₂)) (Gsu : Subgroup (GL (Fin 2) ℂ))
private def pauliPaperLieEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] su₂Sub where
  toLinearMap :=
    SU2.pauliLieAlgebraEquiv.toLinearMap.comp (LinearMap.lsmul ℝ (Fin 3 → ℝ) (-1 / 2 : ℝ))
  invFun X := (-2 : ℝ) • SU2.pauliLieAlgebraEquiv.symm X
  left_inv x := by
    change (-2 : ℝ) • SU2.pauliLieAlgebraEquiv.symm (SU2.pauliLieAlgebraEquiv ((-1/2 : ℝ) • x)) = x
    rw [LinearEquiv.symm_apply_apply, smul_smul]; norm_num
  right_inv X := by
    change SU2.pauliLieAlgebraEquiv ((-1/2 : ℝ) • ((-2 : ℝ) • SU2.pauliLieAlgebraEquiv.symm X)) = X
    rw [smul_smul]; norm_num
private theorem pauliPaperLieEquiv_lie (x y : Fin 3 → ℝ) :
    ⁅pauliPaperLieEquiv x, pauliPaperLieEquiv y⁆ = pauliPaperLieEquiv (x ⨯₃ y) := by
  apply Subtype.ext
  change ⁅SU2.pauliLieAlgebraEquiv ((-1/2 : ℝ) • x), SU2.pauliLieAlgebraEquiv ((-1/2 : ℝ) • y)⁆.1
    = (SU2.pauliLieAlgebraEquiv ((-1/2 : ℝ) • (x ⨯₃ y))).1
  rw [SU2.lie_pauliLieAlgebraEquiv]; congr 2; ext i; fin_cases i <;> simp [cross_apply] <;> ring
private theorem unitsLieAlgebraLieEquiv_pauliPaperLieEquiv (x : Fin 3 → ℝ) :
    unitsLieAlgebraLieEquiv (R := M₂)
        (pauliPaperLieEquiv x : LeftInvariantDerivation 𝓘(ℝ, M₂) (GL (Fin 2) ℂ)) =
      (-Complex.I / 2) • pauli x := by
  change unitsLieAlgebraLieEquiv (R := M₂) (SU2.pauliLieAlgebraEquiv ((-1 / 2 : ℝ) • x)).1 = _
  rw [SU2.unitsLieAlgebraLieEquiv_pauliLieAlgebraEquiv, map_smul]
  ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; push_cast; ring
@[instance_reducible] private def chartedSpaceMapModel {E₁ E₂ M : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace M] (c₁ : ChartedSpace E₁ M) (L : E₁ ≃L[ℝ] E₂) : ChartedSpace E₂ M where
  atlas := (fun φ : OpenPartialHomeomorph M E₁ ↦
    φ.trans L.toHomeomorph.toOpenPartialHomeomorph) '' c₁.atlas
  chartAt x := (c₁.chartAt x).trans L.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by simp [c₁.mem_chart_source x]
  chart_mem_atlas x := ⟨c₁.chartAt x, c₁.chart_mem_atlas x, rfl⟩
private theorem isManifold_chartedSpaceMapModel {E₁ E₂ M : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace M] (c₁ : ChartedSpace E₁ M)
    (hM₁ : @IsManifold ℝ _ E₁ _ _ E₁ _ 𝓘(ℝ, E₁) ∞ M _ c₁) (L : E₁ ≃L[ℝ] E₂) :
    let _ := chartedSpaceMapModel c₁ L; IsManifold 𝓘(ℝ, E₂) ∞ M := by
  let _ := chartedSpaceMapModel c₁ L; refine isManifold_of_contDiffOn 𝓘(ℝ, E₂) ∞ M ?_
  rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩; let Le := L.toHomeomorph.toOpenPartialHomeomorph
  have hcont : ContDiffOn ℝ ∞ (φ.symm.trans ψ) (φ.symm.trans ψ).source := by
    let _ := c₁; let _ := hM₁
    have hm := contMDiffOn_of_mem_contDiffGroupoid
      (StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℝ, E₁)) hφ hψ)
    rw [contMDiffOn_iff_contDiffOn] at hm
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_def] using hm
  have hsub : ↑𝓘(ℝ, E₂).symm ⁻¹' ((φ.trans Le).symm.trans (ψ.trans Le)).source ∩ range ↑𝓘(ℝ, E₂) ⊆
      L.symm ⁻¹' (φ.symm.trans ψ).source := fun y hy ↦ by
    have h1 := hy.1; simp only [Set.mem_preimage, modelWithCornersSelf_coe_symm, id_eq,
      OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.trans_target] at h1
    exact ⟨by simpa [Le] using h1.1.2, by simpa [Le] using h1.2.1⟩
  convert (L.contDiff.contDiffOn.comp (hcont.comp L.symm.contDiff.contDiffOn
    (mapsTo_preimage _ _)) (mapsTo_univ _ _)).mono hsub using 1; ext y; simp
private structure ModelCarrier (M : Type*) where val : M
private instance : TopologicalSpace (ModelCarrier SU2) :=
  TopologicalSpace.induced ModelCarrier.val inferInstance
private instance : Group (ModelCarrier SU2) where
  mul a b := ⟨a.val * b.val⟩; one := ⟨1⟩; inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := congrArg ModelCarrier.mk (mul_assoc a.val b.val c.val)
  one_mul a := congrArg ModelCarrier.mk (one_mul a.val)
  mul_one a := congrArg ModelCarrier.mk (mul_one a.val)
  inv_mul_cancel a := congrArg ModelCarrier.mk (inv_mul_cancel a.val)
private def eCarrier : ModelCarrier SU2 ≃ₜ* Gsu where
  toFun a := su2EquivGLSpecialUnitary a.val; invFun b := ⟨su2EquivGLSpecialUnitary.symm b⟩
  left_inv a := by simp
  right_inv b := by simp
  map_mul' a b := map_mul su2EquivGLSpecialUnitary a.val b.val
  continuous_toFun := su2EquivGLSpecialUnitary.continuous.comp continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 su2EquivGLSpecialUnitary.symm.continuous
private def eRaw : ModelCarrier SU2 ≃ₜ SU2 where
  toFun := ModelCarrier.val; invFun := ModelCarrier.mk; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id
private def gsuData : EmbeddedLieSubgroupData 𝓘(ℝ, M₂) Gsu su₂Sub.toSubmodule :=
  EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, M₂)) (isClosed_GLSpecialUnitary (Fin 2) ℂ)
@[instance_reducible] private instance instGsuCharted :
    ChartedSpace su₂Sub.toSubmodule Gsu := gsuData.chartedSpace
private instance instGsuLieGroup : LieGroup 𝓘(ℝ, su₂Sub.toSubmodule) ∞ Gsu := gsuData.lieGroup
@[instance_reducible] private instance instCarrierCharted :
    ChartedSpace su₂Sub.toSubmodule (ModelCarrier SU2) := eCarrier.toHomeomorph.pullbackChartedSpace
private instance instCarrierIsManifold : IsManifold 𝓘(ℝ, su₂Sub.toSubmodule) ∞ (ModelCarrier SU2) :=
  eCarrier.toHomeomorph.pullback_isManifold (I := 𝓘(ℝ, su₂Sub.toSubmodule)) ∞
private instance instCarrierLieGroup : LieGroup 𝓘(ℝ, su₂Sub.toSubmodule) ∞ (ModelCarrier SU2) :=
  eCarrier.lieGroup_pullbackChartedSpace (I := 𝓘(ℝ, su₂Sub.toSubmodule)) (n := ∞)
private instance instFinDimSu2Sub : FiniteDimensional ℝ su₂Sub.toSubmodule :=
  FiniteDimensional.of_injective pauliPaperLieEquiv.symm.toLinearMap
    pauliPaperLieEquiv.symm.injective
private def su2ModelEquiv : su₂Sub.toSubmodule ≃L[ℝ] (Fin 3 → ℝ) :=
  let _ : FiniteDimensional ℝ ↥su₂Sub := instFinDimSu2Sub
  pauliPaperLieEquiv.symm.toContinuousLinearEquiv
@[instance_reducible] private def su2RawCharted :
    ChartedSpace su₂Sub.toSubmodule SU2 := eRaw.symm.pullbackChartedSpace
private theorem su2RawIsManifold :
    @IsManifold ℝ _ su₂Sub.toSubmodule _ _ su₂Sub.toSubmodule _ 𝓘(ℝ, su₂Sub.toSubmodule) ∞ SU2 _
      su2RawCharted := eRaw.symm.pullback_isManifold (I := 𝓘(ℝ, su₂Sub.toSubmodule)) ∞
@[instance_reducible] private def su2TargetCharted :
    ChartedSpace (Fin 3 → ℝ) SU2 := chartedSpaceMapModel su2RawCharted su2ModelEquiv
section AtlasInstances
@[instance_reducible] private local instance instLocalSU2Charted :
    ChartedSpace (Fin 3 → ℝ) SU2 := su2TargetCharted
private theorem su2TargetIsManifold : IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2 :=
  isManifold_chartedSpaceMapModel su2RawCharted su2RawIsManifold su2ModelEquiv
private local instance instLocalSU2Manifold :
    IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2 := su2TargetIsManifold
private def su2Diffeo : ModelCarrier SU2 ≃ₘ^∞⟮𝓘(ℝ, su₂Sub.toSubmodule), 𝓘(ℝ, Fin 3 → ℝ)⟯ SU2 where
  toEquiv := eRaw.toEquiv
  contMDiff_toFun x := by
    rw [contMDiffAt_iff]; refine ⟨eRaw.continuous.continuousAt,
      su2ModelEquiv.contDiff.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_⟩
    · filter_upwards [nhdsWithin_le_nhds ((chartAt su₂Sub.toSubmodule x).open_target.mem_nhds
        ((chartAt su₂Sub.toSubmodule x).map_source (mem_chart_source _ x)))] with y hy
      change su2ModelEquiv ((chartAt su₂Sub.toSubmodule x) ((chartAt su₂Sub.toSubmodule x).symm y))
        = _; rw [(chartAt su₂Sub.toSubmodule x).right_inv hy]
    · rw [extChartAt_coe]
      change su2ModelEquiv ((chartAt su₂Sub.toSubmodule x) ((chartAt su₂Sub.toSubmodule x).symm
        ((chartAt su₂Sub.toSubmodule x) x))) = su2ModelEquiv ((chartAt su₂Sub.toSubmodule x) x)
      rw [(chartAt su₂Sub.toSubmodule x).right_inv
        ((chartAt su₂Sub.toSubmodule x).map_source (mem_chart_source _ x))]
  contMDiff_invFun x := by
    rw [contMDiffAt_iff]; refine ⟨eRaw.symm.continuous.continuousAt,
      su2ModelEquiv.symm.contDiff.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_⟩
    · filter_upwards [nhdsWithin_le_nhds ((instLocalSU2Charted.chartAt x).open_target.mem_nhds
        ((instLocalSU2Charted.chartAt x).map_source
          (instLocalSU2Charted.mem_chart_source x)))] with y hy
      have hy' : su2ModelEquiv.symm y ∈ (su2RawCharted.chartAt x).target := by
        simpa [ChartedSpace.chartAt, instLocalSU2Charted, su2TargetCharted, chartedSpaceMapModel,
          su2RawCharted] using hy
      change (su2RawCharted.chartAt x) ((su2RawCharted.chartAt x).symm (su2ModelEquiv.symm y)) = _
      rw [(su2RawCharted.chartAt x).right_inv hy']
    · simp only [extChartAt_coe]
      change (su2RawCharted.chartAt x) ((su2RawCharted.chartAt x).symm
        (su2ModelEquiv.symm ((instLocalSU2Charted.chartAt x) x))) = _
      rw [(su2RawCharted.chartAt x).right_inv (by simp [ChartedSpace.chartAt])]; rfl
private theorem su2TargetLieGroup : LieGroup 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2 :=
  IsLocalDiffeomorph.lieGroup (MonoidHom.mk' ModelCarrier.val (fun _ _ ↦ rfl))
    su2Diffeo.isLocalDiffeomorph eRaw.surjective
private local instance instLocalSU2LieGroup : LieGroup 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2 := su2TargetLieGroup
private local instance instLocalSU2LieGroupMin :
    LieGroup 𝓘(ℝ, Fin 3 → ℝ) (minSmoothness ℝ 3) SU2 := su2TargetLieGroup.of_le (by simp)
private def su2Psi := eCarrier.toHomeomorph.pullbackDiffeomorph 𝓘(ℝ, su₂Sub.toSubmodule) ∞
private def su2PhiInv : ContMDiffMonoidMorphism 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, su₂Sub.toSubmodule) ∞
    SU2 (ModelCarrier SU2) :=
  ⟨MonoidHom.mk' ModelCarrier.mk (fun _ _ ↦ rfl), su2Diffeo.symm.contMDiff⟩
private def su2CarrierMorphism : ContMDiffMonoidMorphism 𝓘(ℝ, su₂Sub.toSubmodule)
    𝓘(ℝ, su₂Sub.toSubmodule) ∞ (ModelCarrier SU2) Gsu where
  toMonoidHom := eCarrier.toMulEquiv.toMonoidHom
  contMDiff_toFun := su2Psi.contMDiff.congr fun x ↦ (congrFun
    (eCarrier.toHomeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, su₂Sub.toSubmodule) ∞) x).symm
private def su2ToGLHom : ContMDiffMonoidMorphism 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, M₂) ∞ SU2 (GL (Fin 2) ℂ) :=
  gsuData.subtypeVal.comp (su2CarrierMorphism.comp su2PhiInv)
private theorem su2ToGLHom_coe (q : SU2) : ((su2ToGLHom q : GL (Fin 2) ℂ) : M₂) = q.1 := by
  simp only [su2ToGLHom, ContMDiffMonoidMorphism.coe_comp, Function.comp_apply,
    gsuData.subtypeVal_apply]; rfl
private theorem su2ToGLHom_eq :
    (fun q : SU2 ↦ (su2ToGLHom q : GL (Fin 2) ℂ)) =
      ((fun g : Gsu ↦ (g : GL (Fin 2) ℂ)) ∘ su2Psi) ∘ su2Diffeo.symm := by
  funext q; simp only [Function.comp_apply, su2ToGLHom, ContMDiffMonoidMorphism.coe_comp,
    gsuData.subtypeVal_apply]
  exact congrArg (fun g : Gsu ↦ (g : GL (Fin 2) ℂ)) (congrFun
    (eCarrier.toHomeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, su₂Sub.toSubmodule) ∞) (su2PhiInv q)).symm
private def su2MatrixToEntries : M₂ ≃L[ℝ] (Fin 2 → Fin 2 → ℂ) where
  toFun := fun A i j ↦ A i j; invFun := Matrix.of; map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl; left_inv := fun _ ↦ rfl; right_inv := fun _ ↦ rfl
  continuous_toFun := by
    rw [matrix_linftyOpTopologicalSpace_eq_pi]
    exact continuous_pi fun _ ↦ continuous_pi fun _ ↦ (continuous_apply _).comp (continuous_apply _)
  continuous_invFun := by
    rw [matrix_linftyOpTopologicalSpace_eq_pi]
    exact continuous_matrix fun _ _ ↦ (continuous_apply _).comp (continuous_apply _)
private theorem su2Entries_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
      (fun q : SU2 ↦ fun i j : Fin 2 ↦ q.1 i j) := by
  have hsub := TauCeti.isSmoothEmbedding_comp_isLocalDiffeomorph su2Psi.isLocalDiffeomorph
    su2Psi.toHomeomorph.isEmbedding gsuData.isSmoothEmbedding_subtypeVal
  have hGL : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, M₂) ∞ (fun q : SU2 ↦ (su2ToGLHom q : GL (Fin 2) ℂ)) :=
    su2ToGLHom_eq ▸ hsub.contMDiff.comp su2Diffeo.symm.contMDiff
  have hfun : (fun q : SU2 ↦ fun i j : Fin 2 ↦ q.1 i j) =
      (su2MatrixToEntries ∘ Units.val) ∘ (fun q : SU2 ↦ (su2ToGLHom q : GL (Fin 2) ℂ)) := by
    funext q; change su2MatrixToEntries q.1 = su2MatrixToEntries (su2ToGLHom q).1
    rw [su2ToGLHom_coe]
  have hCont : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
      (fun q : SU2 ↦ fun i j : Fin 2 ↦ q.1 i j) := by
    rw [hfun]; exact ((su2MatrixToEntries.contDiff.contMDiff (n := ∞)).comp
      (Units.contMDiff_val (n := ∞))).comp hGL
  refine ⟨hCont.isImmersion_of_injective_mfderiv (by simp) fun q ↦ ?_,
    Topology.IsEmbedding.subtypeVal⟩
  have hmd_diffeo := (su2Diffeo.symm.contMDiff.mdifferentiable (by simp)).mdifferentiableAt (x := q)
  have hmd_sub :=
    (hsub.contMDiff.mdifferentiable (by simp)).mdifferentiableAt (x := su2Diffeo.symm q)
  have hinj_GL : Function.Injective
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, M₂) (fun g : SU2 ↦ (su2ToGLHom g : GL (Fin 2) ℂ)) q) := by
    rw [su2ToGLHom_eq, mfderiv_comp q hmd_sub hmd_diffeo]
    exact (hsub.isImmersion.mfderiv_injective (by simp) (su2Diffeo.symm q)).comp (by
      rw [← su2Diffeo.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (su2Diffeo.symm.mfderivToContinuousLinearEquiv (by simp) q).injective)
  have hmd1 := (hGL.mdifferentiable (by simp)).mdifferentiableAt (x := q)
  have hmd2 := (((su2MatrixToEntries.contDiff.contMDiff (n := ∞)).comp
    (Units.contMDiff_val (n := ∞))).mdifferentiable (by simp)).mdifferentiableAt
    (x := su2ToGLHom q)
  rw [hfun, mfderiv_comp (I := 𝓘(ℝ, Fin 3 → ℝ)) (I' := 𝓘(ℝ, M₂))
    (I'' := 𝓘(ℝ, Fin 2 → Fin 2 → ℂ)) q hmd2 hmd1]
  have hval_inj : Function.Injective
      (mfderiv 𝓘(ℝ, M₂) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) (su2MatrixToEntries ∘ Units.val)
        (su2ToGLHom q)) := by
    let inv := ((Units.isOpenEmbedding_val (R := M₂)).toOpenPartialHomeomorph Units.val).symm
    have hinv : ContMDiffAt 𝓘(ℝ, M₂) 𝓘(ℝ, M₂) ∞ inv (su2ToGLHom q).1 :=
      (contMDiffOn_isOpenEmbedding_symm Units.isOpenEmbedding_val).contMDiffAt
        ((Units.isOpenEmbedding_val (R := M₂)).isOpen_range.mem_nhds ⟨su2ToGLHom q, rfl⟩)
    have hleft : MDifferentiableAt 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) 𝓘(ℝ, M₂)
        (inv ∘ su2MatrixToEntries.symm) (su2MatrixToEntries (su2ToGLHom q).1) :=
      (hinv.comp (su2MatrixToEntries (su2ToGLHom q).1)
        (su2MatrixToEntries.symm.contDiff.contMDiff.contMDiffAt
          (x := su2MatrixToEntries (su2ToGLHom q).1))).mdifferentiableAt (by simp)
    have hid : (inv ∘ su2MatrixToEntries.symm) ∘ (su2MatrixToEntries ∘ Units.val) = id := by
      funext v; simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact ((Units.isOpenEmbedding_val (R := M₂)).toOpenPartialHomeomorph Units.val).left_inv
        (by simp)
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, M₂)) (I' := 𝓘(ℝ, Fin 2 → Fin 2 → ℂ)) (I'' := 𝓘(ℝ, M₂))
      (su2ToGLHom q) hleft hmd2
    rw [hid, mfderiv_id] at hcomp
    exact Function.HasLeftInverse.injective
      ⟨mfderiv 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) 𝓘(ℝ, M₂) (inv ∘ su2MatrixToEntries.symm) _,
        fun w ↦ congrArg (fun L : TangentSpace 𝓘(ℝ, M₂) (su2ToGLHom q) →L[ℝ]
          TangentSpace 𝓘(ℝ, M₂) (su2ToGLHom q) ↦ L w) hcomp.symm⟩
  exact hval_inj.comp hinj_GL
private def su2LieEquivSub : LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2 ≃ₗ⁅ℝ⁆ su₂Sub :=
  have hmPhiAt : IsLocalDiffeomorphAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, su₂Sub.toSubmodule) ∞ su2PhiInv 1 := by
    change IsLocalDiffeomorphAt _ _ _ (⇑su2Diffeo.symm) 1; exact su2Diffeo.symm.isLocalDiffeomorph 1
  have hmCarrierAt : IsLocalDiffeomorphAt 𝓘(ℝ, su₂Sub.toSubmodule) 𝓘(ℝ, su₂Sub.toSubmodule) ∞
      su2CarrierMorphism 1 := by
    have h : (⇑su2CarrierMorphism : ModelCarrier SU2 → Gsu) = su2Psi :=
      (eCarrier.toHomeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, su₂Sub.toSubmodule) ∞).symm
    change IsLocalDiffeomorphAt _ _ _ (⇑su2CarrierMorphism) 1
    rw [h]; exact su2Psi.isLocalDiffeomorph 1
  (lieEquivOfIsLocalDiffeomorphAt su2PhiInv hmPhiAt).trans
    ((lieEquivOfIsLocalDiffeomorphAt su2CarrierMorphism hmCarrierAt).trans
      gsuData.lieEquivLieSubalgebraOfSubgroup)
private theorem su2LieEquivSub_apply (X : LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2) :
    (su2LieEquivSub X : LeftInvariantDerivation 𝓘(ℝ, M₂) (GL (Fin 2) ℂ)) = lieMap su2ToGLHom X := by
  simp only [su2LieEquivSub, LieEquiv.trans_apply, gsuData.lieEquivLieSubalgebraOfSubgroup_apply,
    EmbeddedLieSubgroupData.lieMapSubtypeVal_apply, lieEquivOfIsLocalDiffeomorphAt_apply,
    su2ToGLHom, lieMap_comp, LieHom.comp_apply]
private def su2PauliDeriv : (Fin 3 → ℝ) ≃ₗ[ℝ] LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2 :=
  pauliPaperLieEquiv.trans su2LieEquivSub.symm.toLinearEquiv
private theorem su2PauliDeriv_lie (x y : Fin 3 → ℝ) :
    ⁅su2PauliDeriv x, su2PauliDeriv y⁆ = su2PauliDeriv (x ⨯₃ y) := by
  have h1 (z : Fin 3 → ℝ) : su2LieEquivSub (su2PauliDeriv z) = pauliPaperLieEquiv z :=
    su2LieEquivSub.apply_symm_apply _
  apply su2LieEquivSub.injective
  change (su2LieEquivSub : _ → _) ⁅su2PauliDeriv x, su2PauliDeriv y⁆ =
    su2LieEquivSub (su2PauliDeriv (x ⨯₃ y))
  rw [LieEquiv.map_lie, h1, h1, h1, pauliPaperLieEquiv_lie]
private theorem su2_coe_lieExp (x : Fin 3 → ℝ) :
    ((lieExp (su2PauliDeriv x) : SU2) : M₂) =
      @NormedSpace.exp M₂ _ piMatTop piMatTopRing ((-Complex.I / 2) • pauli x) := by
  have hlie : lieMap su2ToGLHom (su2PauliDeriv x) =
      (pauliPaperLieEquiv x : LeftInvariantDerivation 𝓘(ℝ, M₂) (GL (Fin 2) ℂ)) := by
    rw [← su2LieEquivSub_apply]; simp [su2PauliDeriv]
  have hcoe := congrArg (fun u : GL (Fin 2) ℂ ↦ (u : M₂)) (map_lieExp su2ToGLHom (su2PauliDeriv x))
  rw [su2ToGLHom_coe, hlie, lieExp_eq_expUnit, TauCeti.expUnit_coe, ← unitsLieAlgebraLieEquiv_apply,
    unitsLieAlgebraLieEquiv_pauliPaperLieEquiv, matrix_exp_linfty_eq_pi] at hcoe; exact hcoe
private theorem su2_mfderiv_entries_one (x : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ)
      (fun q : SU2 ↦ fun i j : Fin 2 ↦ q.1 i j) (1 : SU2)
      (leftInvariantDerivationEquivGroupLieAlgebra
        (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞) (by simp) (1 : SU2))
        (su2PauliDeriv x)) = fun i j : Fin 2 ↦ ((-Complex.I / 2) • pauli x) i j := by
  let h1 := ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞) (by simp) (1 : SU2)
  let e := leftInvariantDerivationEquivGroupLieAlgebra h1
  let γ : ℝ → SU2 := fun t ↦ lieExp (t • su2PauliDeriv x)
  have hγ0 : γ 0 = 1 := by simp [γ]
  have hγ_exp : γ = fun t ↦ mulInvariantExp (I := 𝓘(ℝ, Fin 3 → ℝ)) (G := SU2)
      (t • e (su2PauliDeriv x)) := by
    funext t; change lieExp (t • su2PauliDeriv x) = _
    rw [lieExp_eq_mulInvariantExp]; congr 1; exact map_smul e t (su2PauliDeriv x)
  have hmd_comp := ((su2Entries_isSmoothEmbedding.contMDiff.contMDiffAt
    (x := γ 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 (by
      rw [hγ_exp]; exact hasMFDerivAt_mulInvariantExp_smul_zero _)
  rw [hγ0] at hmd_comp
  have hd1 : HasDerivAt (fun t : ℝ ↦ fun i j : Fin 2 ↦ (γ t).1 i j)
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ)
        (fun q : SU2 ↦ fun i j : Fin 2 ↦ q.1 i j) (1 : SU2) (e (su2PauliDeriv x))) 0 :=
    ((hasMFDerivAt_iff_hasFDerivAt (E := ℝ) (E' := Fin 2 → Fin 2 → ℂ)
        (f := (fun q : SU2 ↦ fun i j : Fin 2 ↦ q.1 i j) ∘ γ) (x := (0 : ℝ)).mp
      hmd_comp).comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))).congr_deriv
      (congrArg (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ)
        (fun q : SU2 ↦ fun i j : Fin 2 ↦ q.1 i j) (1 : SU2)) (one_smul ℝ (e (su2PauliDeriv x))))
  have hfun_exp : (fun t : ℝ ↦ fun i j : Fin 2 ↦ (γ t).1 i j) =
      fun t ↦ su2MatrixToEntries (@NormedSpace.exp M₂ _
        (Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ)) _
        (t • ((-Complex.I / 2) • pauli x))) := by
    funext t; change su2MatrixToEntries ((lieExp (t • su2PauliDeriv x) : SU2) : M₂) = _
    rw [(su2PauliDeriv.map_smul t x).symm, su2_coe_lieExp (t • x), ← matrix_exp_linfty_eq_pi,
      map_smul, smul_comm]
  have hbase := hasDerivAt_exp_smul_const ((-Complex.I / 2) • pauli x) (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hbase; rw [hfun_exp] at hd1
  exact hd1.unique (su2MatrixToEntries.hasFDerivAt.comp_hasDerivAt 0 hbase)
private theorem exists_su2AtlasData :
    ∃ c : ChartedSpace (Fin 3 → ℝ) SU2, Nonempty (SU2LieGroupAtlas c) :=
  ⟨instLocalSU2Charted, ⟨{
    isManifold := su2TargetIsManifold, lieGroup := su2TargetLieGroup
    isSmoothEmbedding_entries := su2Entries_isSmoothEmbedding, pauliDeriv := su2PauliDeriv
    pauliDeriv_lie := su2PauliDeriv_lie, coe_lieExp_pauliDeriv := su2_coe_lieExp
    mfderiv_entries_pauliDeriv_one := su2_mfderiv_entries_one }⟩⟩
end AtlasInstances
end Construction

private theorem exists_su2ChartedSpace_data :
    ∃ c : ChartedSpace (Fin 3 → ℝ) SU2,
      ∃ m : @IsManifold ℝ _ (Fin 3 → ℝ) _ _ (Fin 3 → ℝ) _ 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2 _ c,
      let _ := c; let _ := m; ∃ _ : LieGroup 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2,
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
        (fun q : SU2 ↦ (q.1 · ·)) ∧
      ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2, ∀ x y,
        ⁅e x, e y⁆ = e (x ⨯₃ y) ∧ ((lieExp (e x) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
          NormedSpace.exp ((-Complex.I / 2) • pauli x) ∧ mfderiv 𝓘(ℝ, Fin 3 → ℝ)
            𝓘(ℝ, Fin 2 → Fin 2 → ℂ) (fun q : SU2 ↦ (q.1 · ·)) 1
            (leftInvariantDerivationEquivGroupLieAlgebra (ContMDiffMul.isInteriorPoint
              (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞) (by simp) 1) (e x)) =
            ((-Complex.I / 2) • pauli x · ·) := by
  rcases exists_su2AtlasData with ⟨c, ⟨a⟩⟩
  exact ⟨c, a.isManifold, a.lieGroup, a.isSmoothEmbedding_entries, a.pauliDeriv, fun x y ↦
    ⟨a.pauliDeriv_lie x y, a.coe_lieExp_pauliDeriv x, a.mfderiv_entries_pauliDeriv_one x⟩⟩

/-- Smooth $\mathbb{R}^3$-modeled charted space structure on `SU2`. -/
scoped instance su2ChartedSpace : ChartedSpace (Fin 3 → ℝ) SU2 := Classical.choose (show
  ∃ c : ChartedSpace (Fin 3 → ℝ) SU2,
    ∃ m : @IsManifold ℝ _ (Fin 3 → ℝ) _ _ (Fin 3 → ℝ) _ 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2 _ c,
    let _ := c; let _ := m; ∃ _ : LieGroup 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2,
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
      (fun q : SU2 ↦ (q.1 · ·)) ∧
    ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2, ∀ x y,
      ⁅e x, e y⁆ = e (x ⨯₃ y) ∧ ((lieExp (e x) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        NormedSpace.exp ((-Complex.I / 2) • pauli x) ∧ mfderiv 𝓘(ℝ, Fin 3 → ℝ)
          𝓘(ℝ, Fin 2 → Fin 2 → ℂ) (fun q : SU2 ↦ (q.1 · ·)) 1
          (leftInvariantDerivationEquivGroupLieAlgebra (ContMDiffMul.isInteriorPoint
            (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞) (by simp) 1) (e x)) =
          ((-Complex.I / 2) • pauli x · ·) from by exact exists_su2ChartedSpace_data)

private theorem su2Manifold_exists : ∃ m : IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2, let _ := m
    ∃ _ : LieGroup 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2, Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℝ)
      𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞ (fun q : SU2 ↦ (q.1 · ·)) ∧ ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ]
      LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2, ∀ x y, ⁅e x, e y⁆ = e (x ⨯₃ y) ∧
      ((lieExp (e x) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        NormedSpace.exp ((-Complex.I / 2) • pauli x) ∧ mfderiv 𝓘(ℝ, Fin 3 → ℝ)
          𝓘(ℝ, Fin 2 → Fin 2 → ℂ) (fun q : SU2 ↦ (q.1 · ·)) 1
          (leftInvariantDerivationEquivGroupLieAlgebra (ContMDiffMul.isInteriorPoint
            (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞) (by simp) 1) (e x)) =
          ((-Complex.I / 2) • pauli x · ·) := by
  exact Classical.choose_spec exists_su2ChartedSpace_data

/-- Smooth manifold structure on `SU2` modeled on `𝓘(ℝ, Fin 3 → ℝ)`. -/
scoped instance su2IsManifold : IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2 := Classical.choose (show
  ∃ m : IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2, let _ := m; ∃ _ : LieGroup 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2,
  Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
    (fun q : SU2 ↦ (q.1 · ·)) ∧
  ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2, ∀ x y,
    ⁅e x, e y⁆ = e (x ⨯₃ y) ∧ ((lieExp (e x) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-Complex.I / 2) • pauli x) ∧ mfderiv 𝓘(ℝ, Fin 3 → ℝ)
        𝓘(ℝ, Fin 2 → Fin 2 → ℂ) (fun q : SU2 ↦ (q.1 · ·)) 1
        (leftInvariantDerivationEquivGroupLieAlgebra (ContMDiffMul.isInteriorPoint
          (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞) (by simp) 1) (e x)) = ((-Complex.I / 2) • pauli x · ·)
  from by exact su2Manifold_exists)

private theorem su2LieGroup_exists : ∃ _ : LieGroup 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2,
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
      (fun q : SU2 ↦ (q.1 · ·)) ∧ ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ]
      LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2, ∀ x y, ⁅e x, e y⁆ = e (x ⨯₃ y) ∧
      ((lieExp (e x) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        NormedSpace.exp ((-Complex.I / 2) • pauli x) ∧ mfderiv 𝓘(ℝ, Fin 3 → ℝ)
          𝓘(ℝ, Fin 2 → Fin 2 → ℂ) (fun q : SU2 ↦ (q.1 · ·)) 1
          (leftInvariantDerivationEquivGroupLieAlgebra (ContMDiffMul.isInteriorPoint
            (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞) (by simp) 1) (e x)) =
          ((-Complex.I / 2) • pauli x · ·) := by
  exact Classical.choose_spec su2Manifold_exists

/-- Smooth Lie-group structure on `SU2` modeled on `𝓘(ℝ, Fin 3 → ℝ)`. -/
scoped instance su2LieGroup : LieGroup 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2 := Classical.choose (show
  ∃ _ : LieGroup 𝓘(ℝ, Fin 3 → ℝ) ∞ SU2, Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℝ)
    𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞ (fun q : SU2 ↦ (q.1 · ·)) ∧ ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ]
    LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2, ∀ x y, ⁅e x, e y⁆ = e (x ⨯₃ y) ∧
    ((lieExp (e x) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-Complex.I / 2) • pauli x) ∧ mfderiv 𝓘(ℝ, Fin 3 → ℝ)
        𝓘(ℝ, Fin 2 → Fin 2 → ℂ) (fun q : SU2 ↦ (q.1 · ·)) 1
        (leftInvariantDerivationEquivGroupLieAlgebra (ContMDiffMul.isInteriorPoint
          (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞) (by simp) 1) (e x)) =
        ((-Complex.I / 2) • pauli x · ·) from by exact su2LieGroup_exists)

/-- Lie-group structure on `SU2` at smoothness `minSmoothness ℝ 3`. -/
scoped instance su2LieGroup_minSmoothness : LieGroup 𝓘(ℝ, Fin 3 → ℝ) (minSmoothness ℝ 3) SU2 :=
  su2LieGroup.of_le (by simp)

private theorem su2LieGroup_data :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
      (fun q : SU2 ↦ fun i j : Fin 2 ↦ q.1 i j) ∧
    ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2, ∀ x y,
      ⁅e x, e y⁆ = e (x ⨯₃ y) ∧ ((lieExp (e x) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        NormedSpace.exp ((-Complex.I / 2) • pauli x) ∧ mfderiv 𝓘(ℝ, Fin 3 → ℝ)
          𝓘(ℝ, Fin 2 → Fin 2 → ℂ) (fun q : SU2 ↦ (q.1 · ·)) 1
          (leftInvariantDerivationEquivGroupLieAlgebra (ContMDiffMul.isInteriorPoint
            (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞) (by simp) 1) (e x)) =
          ((-Complex.I / 2) • pauli x · ·) := by
  exact Classical.choose_spec su2LieGroup_exists

/-- The entry inclusion `q ↦ fun i j ↦ q.1 i j` is a smooth embedding of `SU2` into
$2 \times 2$ complex matrices. -/
theorem isSmoothEmbedding_su2Entries :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
      (fun q : SU2 ↦ fun i j : Fin 2 ↦ q.1 i j) := su2LieGroup_data.1

/-- Each matrix entry `q ↦ q.1 i j` is smooth on `SU2`. -/
theorem contMDiff_su2_entry (i j : Fin 2) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℂ) ∞ (fun q : SU2 ↦ q.1 i j) :=
  (contMDiff_pi_module_iff.mp
    ((contMDiff_pi_module_iff.mp isSmoothEmbedding_su2Entries.contMDiff) i)) j

/-- A map into `SU2` is `ContMDiffWithinAt` at order `n ≤ ∞` iff each matrix entry is. -/
theorem contMDiffWithinAt_su2_iff_entries {E₀ H₀ M₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    {n : ℕ∞ω} (hn : n ≤ ∞) {f : M₀ → SU2} {s : Set M₀} {x : M₀} :
    ContMDiffWithinAt J 𝓘(ℝ, Fin 3 → ℝ) n f s x ↔
      ∀ i j : Fin 2, ContMDiffWithinAt J 𝓘(ℝ, ℂ) n (fun y ↦ (f y).1 i j) s x := by
  refine ⟨fun hf i j ↦ (contMDiff_su2_entry i j).contMDiffAt.of_le hn
      |>.comp_contMDiffWithinAt x hf, fun hf ↦ ?_⟩
  have hcomp : ContMDiffWithinAt J 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) n
      (fun y ↦ fun i j : Fin 2 ↦ (f y).1 i j) s x :=
    contMDiffWithinAt_pi_module_iff.mpr fun i ↦ contMDiffWithinAt_pi_module_iff.mpr fun j ↦ hf i j
  have hcont : ContinuousWithinAt f s x :=
    Topology.IsEmbedding.subtypeVal.continuousWithinAt_iff.mpr
      (continuousWithinAt_pi.mpr fun i ↦ continuousWithinAt_pi.mpr fun j ↦
        (hf i j).continuousWithinAt)
  have himm := isSmoothEmbedding_su2Entries.isImmersion.isImmersionAt (f x)
  rw [contMDiffWithinAt_iff_of_mem_maximalAtlas'
    (IsManifold.maximalAtlas_subset_of_le hn himm.domChart_mem_maximalAtlas)
    himm.mem_domChart_source]
  refine ⟨hcont, ?_⟩
  have hcod := (himm.codChart.contMDiffAt_extend himm.codChart_mem_maximalAtlas
    himm.mem_codChart_source).of_le hn
  have hleft := ((contDiff_fst.comp himm.equiv.symm.contDiff).of_le le_top).contMDiff.contMDiffAt
    |>.comp_contMDiffWithinAt x (hcod.comp_contMDiffWithinAt x hcomp)
  have hval_at (y : M₀) (hy : f y ∈ himm.domChart.source) :
      (himm.domChart.extend 𝓘(ℝ, Fin 3 → ℝ) ∘ f) y =
        ((Prod.fst ∘ himm.equiv.symm) ∘ (himm.codChart.extend 𝓘(ℝ, Fin 2 → Fin 2 → ℂ)) ∘
          (fun z ↦ fun i j : Fin 2 ↦ (f z).1 i j)) y := by
    simp only [Function.comp_apply]
    have hwr := himm.writtenInCharts
      ((himm.domChart.extend 𝓘(ℝ, Fin 3 → ℝ)).map_source (by simpa using hy))
    have hleft_inv := (himm.domChart.extend 𝓘(ℝ, Fin 3 → ℝ)).left_inv (by simpa using hy)
    simp only [Function.comp_apply, hleft_inv] at hwr
    change himm.domChart.extend 𝓘(ℝ, Fin 3 → ℝ) (f y) =
      (himm.equiv.symm (himm.codChart.extend 𝓘(ℝ, Fin 2 → Fin 2 → ℂ)
        (fun i j ↦ (f y).1 i j))).1
    rw [hwr]; simp
  have hev : (himm.domChart.extend 𝓘(ℝ, Fin 3 → ℝ) ∘ f) =ᶠ[𝓝[s] x]
      ((Prod.fst ∘ himm.equiv.symm) ∘ (himm.codChart.extend 𝓘(ℝ, Fin 2 → Fin 2 → ℂ)) ∘
        (fun y ↦ fun i j : Fin 2 ↦ (f y).1 i j)) := by
    filter_upwards [hcont.preimage_mem_nhdsWithin
      (himm.domChart.open_source.mem_nhds himm.mem_domChart_source)] with y hy
    exact hval_at y hy
  exact (contMDiffWithinAt_iff.mp
    (hleft.congr_of_eventuallyEq hev (hval_at x himm.mem_domChart_source))).2

/-- A map into `SU2` is `ContMDiffOn` at order `n ≤ ∞` iff each matrix entry is. -/
theorem contMDiffOn_su2_iff_entries {E₀ H₀ M₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    {n : ℕ∞ω} (hn : n ≤ ∞) {f : M₀ → SU2} {s : Set M₀} :
    ContMDiffOn J 𝓘(ℝ, Fin 3 → ℝ) n f s ↔
      ∀ i j : Fin 2, ContMDiffOn J 𝓘(ℝ, ℂ) n (fun y ↦ (f y).1 i j) s :=
  ⟨fun hf i j x hx ↦ (contMDiffWithinAt_su2_iff_entries hn).mp (hf x hx) i j,
    fun hf x hx ↦ (contMDiffWithinAt_su2_iff_entries hn).mpr fun i j ↦ hf i j x hx⟩

/-- A map into `SU2` is `ContMDiffAt` at order `n ≤ ∞` iff each matrix entry is. -/
theorem contMDiffAt_su2_iff_entries {E₀ H₀ M₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    {n : ℕ∞ω} (hn : n ≤ ∞) {f : M₀ → SU2} {x : M₀} :
    ContMDiffAt J 𝓘(ℝ, Fin 3 → ℝ) n f x ↔
      ∀ i j : Fin 2, ContMDiffAt J 𝓘(ℝ, ℂ) n (fun y ↦ (f y).1 i j) x := by
  simp only [← contMDiffWithinAt_univ, contMDiffWithinAt_su2_iff_entries hn]

/-- A map into `SU2` is `ContMDiff` at order `n ≤ ∞` iff each matrix entry is. -/
theorem contMDiff_su2_iff_entries {E₀ H₀ M₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    {n : ℕ∞ω} (hn : n ≤ ∞) {f : M₀ → SU2} :
    ContMDiff J 𝓘(ℝ, Fin 3 → ℝ) n f ↔
      ∀ i j : Fin 2, ContMDiff J 𝓘(ℝ, ℂ) n (fun y ↦ (f y).1 i j) := by
  simp only [← contMDiffOn_univ, contMDiffOn_su2_iff_entries hn]

/-- A real curve `γ : ℝ → SU2` is `ContMDiffOn` at order `n ≤ ∞` iff each matrix entry is
`ContDiffOn` of order `n`. -/
theorem contMDiffOn_real_su2_iff_entries {n : ℕ∞ω} (hn : n ≤ ∞) {γ : ℝ → SU2} {s : Set ℝ} :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) n γ s ↔
      ∀ i j : Fin 2, ContDiffOn ℝ n (fun t ↦ (γ t).1 i j) s := by
  simp only [contMDiffOn_su2_iff_entries hn, contMDiffOn_iff_contDiffOn]

/-- Linear isomorphism identifying $\mathbb{R}^3$ with the Lie algebra of left-invariant
derivations on `SU2` via the skew-Hermitian Pauli basis $x \mapsto -\frac{i}{2}\sum x_k\sigma_k$.
-/
def pauliDeriv : (Fin 3 → ℝ) ≃ₗ[ℝ] LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2 := by
  exact Classical.choose su2LieGroup_data.2

private theorem pauliDeriv_spec : ∀ x y : Fin 3 → ℝ,
    ⁅pauliDeriv x, pauliDeriv y⁆ = pauliDeriv (x ⨯₃ y) ∧
      ((lieExp (pauliDeriv x) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        NormedSpace.exp ((-Complex.I / 2) • pauli x) ∧
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) (fun q : SU2 ↦ (q.1 · ·)) 1
        (leftInvariantDerivationEquivGroupLieAlgebra (ContMDiffMul.isInteriorPoint
          (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞) (by simp) 1) (pauliDeriv x)) =
        ((-Complex.I / 2) • pauli x · ·) := by
  exact Classical.choose_spec su2LieGroup_data.2

/-- The Lie bracket on `pauliDeriv` agrees with the cross product on $\mathbb{R}^3$. -/
@[simp] theorem pauliDeriv_lie (x y : Fin 3 → ℝ) :
    ⁅pauliDeriv x, pauliDeriv y⁆ = pauliDeriv (x ⨯₃ y) := (pauliDeriv_spec x y).1

/-- The Lie exponential of `pauliDeriv x` equals the matrix exponential of `(-I / 2) • pauli x`. -/
@[simp] theorem coe_lieExp_pauliDeriv (x : Fin 3 → ℝ) :
    ((lieExp (pauliDeriv x) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-Complex.I / 2) • pauli x) := (pauliDeriv_spec x 0).2.1

/-- Differential at the identity `1 : SU2` of the entry embedding along `pauliDeriv x`. -/
theorem mfderiv_entries_pauliDeriv_one (x : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ)
      (fun q : SU2 ↦ fun i j : Fin 2 ↦ q.1 i j) (1 : SU2)
      (leftInvariantDerivationEquivGroupLieAlgebra
        (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞) (by simp) (1 : SU2))
        (pauliDeriv x)) = fun i j : Fin 2 ↦ ((-Complex.I / 2) • pauli x) i j :=
  (pauliDeriv_spec x 0).2.2

end Papers.arxiv_2607_11592

end
