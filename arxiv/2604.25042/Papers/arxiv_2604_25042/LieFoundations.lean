module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Weinberg, Narayanan Rengaswamy,
   "Stabilizers for Compiling Logical Circuits under Hardware Constraints", arXiv:2604.25042
   (v1), https://arxiv.org/abs/2604.25042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Lie.Subgroup.SpecialUnitary
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Topology.Algebra.UnitaryGroup

import TauCeti.Algebra.Lie.GeneralLinear.Killing
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialUnitary
import TauCeti.LinearAlgebra.Matrix.Trace.LinearMap

/-!
# Special Unitary Lie Group, Lie Algebra, Killing Form, and Matrix Vectorization

This module formalizes the Lie-theoretic and Hilbert--Schmidt foundations of `arXiv:2604.25042v1`
under standard Lean axioms. It establishes the smooth real Lie group structure on
`Matrix.specialUnitaryGroup N ℂ`, the real Lie algebra `𝔰𝔲(N)` of traceless skew-Hermitian
matrices, the exact Killing form identity `κ(X, Y) = 2 N Re(tr(X Y)) = -2 N ⟨X, Y⟩_HS` and its
negative-definiteness on `𝔰𝔲(N)`, the isometric identification of the Hilbert--Schmidt inner
product with the standard inner product on vectorized matrices in `EuclideanSpace ℂ (m × n)`,
and the matrix exponential identities for one-parameter subgroups, unitary conjugation, and
traceless projection.

## Main declarations

* `Papers.arxiv_2604_25042.IsRealLieGroupHom`: smooth (`C^∞`) group homomorphisms between
  real Lie groups.
* `Papers.arxiv_2604_25042.mem_specialUnitaryGroup_iff_conjTranspose_mul_and_det`:
  characterization of `Matrix.specialUnitaryGroup N ℂ` via `U * Uᴴ = 1`, `Uᴴ * U = 1`, and
  `U.det = 1`.
* `Papers.arxiv_2604_25042.specialUnitaryGroupGLSpecialUnitaryEquiv`,
  `Papers.arxiv_2604_25042.specialUnitaryGroupGLSpecialUnitaryHomeomorph`: group and
  topological isomorphisms between `Matrix.specialUnitaryGroup N ℂ` and
  `TauCeti.GLSpecialUnitary N ℂ`.
* `Papers.arxiv_2604_25042.specialUnitaryModel`,
  `Papers.arxiv_2604_25042.instChartedSpaceSpecialUnitaryGroup`,
  `Papers.arxiv_2604_25042.instIsManifoldSpecialUnitaryGroup`,
  `Papers.arxiv_2604_25042.instLieGroupSpecialUnitaryGroup`,
  `Papers.arxiv_2604_25042.contMDiff_coe_specialUnitaryGroup`: real manifold and Lie group
  structures on `Matrix.specialUnitaryGroup N ℂ` and smoothness of its matrix inclusion.
* `Papers.arxiv_2604_25042.suLieSubalgebra`,
  `Papers.arxiv_2604_25042.mem_suLieSubalgebra_iff`,
  `Papers.arxiv_2604_25042.adjointEnd`: the real Lie subalgebra `𝔰𝔲(N)` of traceless
  skew-Hermitian matrices and its adjoint endomorphism `ad_X`.
* `Papers.arxiv_2604_25042.hsInner`, `Papers.arxiv_2604_25042.hsInnerReal`,
  `Papers.arxiv_2604_25042.hsInner_conj_unitary`,
  `Papers.arxiv_2604_25042.hsInner_conj_unitary_square`,
  `Papers.arxiv_2604_25042.hsInnerReal_conj_unitary_square`: complex and real
  Hilbert--Schmidt inner products on matrices, unitary invariance, and agreement with
  `LieAlgebra.Unitary.traceBilinForm` and `Matrix.Norms.Frobenius`.
* `Papers.arxiv_2604_25042.killingForm_su_eq_two_mul_card_mul_re_trace`,
  `Papers.arxiv_2604_25042.killingForm_su_eq_neg_two_mul_card_mul_hsInnerReal`,
  `Papers.arxiv_2604_25042.killingForm_su_self_neg_of_ne_zero`,
  `Papers.arxiv_2604_25042.killingForm_su_eq_zero_iff_hsInnerReal_eq_zero`: exact Killing form
  formula on `𝔰𝔲(N)`, proportionality with the real Hilbert--Schmidt inner product,
  negative-definiteness, and equivalence of orthogonalities.
* `Papers.arxiv_2604_25042.vecMatrix`,
  `Papers.arxiv_2604_25042.hsInner_eq_inner_vecMatrix`,
  `Papers.arxiv_2604_25042.hsInnerReal_eq_real_inner_vecMatrix`: matrix vectorization into
  `EuclideanSpace ℂ (m × n)` and inner-product isometries.
* `Papers.arxiv_2604_25042.exp_mem_specialUnitaryGroup_of_mem_su`,
  `Papers.arxiv_2604_25042.forall_exp_smul_mem_specialUnitaryGroup_iff_mem_su`,
  `Papers.arxiv_2604_25042.lieSubalgebraGLSpecialUnitaryEquivSu`,
  `Papers.arxiv_2604_25042.exp_conj_unitary`,
  `Papers.arxiv_2604_25042.exp_conj_specialUnitary`,
  `Papers.arxiv_2604_25042.exp_tracelessProj`,
  `Papers.arxiv_2604_25042.exp_tracelessProj_mem_specialUnitaryGroup`: matrix exponential
  correspondence for `SU(N)`, unitary conjugation equivariance, and exponential factorization
  of traceless projection.

## Source correspondence

`main.tex` (`arXiv:2604.25042v1`):

* Section 2 (`sec:Technical-Background`), Subsection 2.1 (`subsec:Lie-Theory`):
  Definitions 2.1–2.2 and Proposition 2.3 (`IsRealLieGroupHom`,
  `mem_specialUnitaryGroup_iff_conjTranspose_mul_and_det`, `instLieGroupSpecialUnitaryGroup`);
  Definitions 2.4–2.8 and Proposition 2.9 (`suLieSubalgebra`, `adjointEnd`,
  `killingForm_su_eq_two_mul_card_mul_re_trace`, `killingForm_su_self_neg_of_ne_zero`);
  Equation (11) and Proposition 2.10 (`exp_mem_specialUnitaryGroup_of_mem_su`,
  `forall_exp_smul_mem_specialUnitaryGroup_iff_mem_su`, `lieSubalgebraGLSpecialUnitaryEquivSu`).
* Section 3 (`sec:Theoretical-Results`), Subsection 3.1 (`subsec:Problem-Setup`):
  Lemma 3.3 (`killingForm_su_eq_neg_two_mul_card_mul_hsInnerReal`),
  Corollary 3.4 (`killingForm_su_eq_zero_iff_hsInnerReal_eq_zero`),
  Lemma 3.5 (`vecMatrix`, `hsInner_eq_inner_vecMatrix`, `hsInnerReal_eq_real_inner_vecMatrix`),
  and Remark 3.9 (`exp_conj_unitary`, `exp_conj_specialUnitary`).
* Section 4 (`sec:Example`), Equations (52)–(53):
  `exp_tracelessProj`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ContDiff InnerProductSpace Manifold Matrix

namespace Papers.arxiv_2604_25042

/-! ### Real Lie group homomorphisms and the special unitary group -/

/-- A homomorphism of real Lie groups is a group homomorphism `φ : G →* G'` that is smooth
(`C^∞`) with respect to the smooth manifold structures on `G` and `G'`. -/
def IsRealLieGroupHom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
    (φ : G →* G') : Prop :=
  ContMDiff I I' ∞ φ

/-- Characterization of `IsRealLieGroupHom` as smoothness of the underlying group homomorphism. -/
@[simp, grind =]
theorem isRealLieGroupHom_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
    (φ : G →* G') :
    IsRealLieGroupHom I I' φ ↔ ContMDiff I I' ∞ φ :=
  Iff.rfl

/-- The identity homomorphism on a real Lie group is a real Lie group homomorphism. -/
theorem isRealLieGroupHom_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] :
    IsRealLieGroupHom I I (MonoidHom.id G) :=
  contMDiff_id

/-- The composition of two real Lie group homomorphisms is a real Lie group homomorphism. -/
theorem IsRealLieGroupHom.comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
    {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Group G'']
    {ψ : G' →* G''} {φ : G →* G'}
    (hψ : IsRealLieGroupHom I' I'' ψ) (hφ : IsRealLieGroupHom I I' φ) :
    IsRealLieGroupHom I I'' (MonoidHom.comp ψ φ) := by
  rw [isRealLieGroupHom_iff] at hψ hφ ⊢
  exact hψ.comp hφ

/-- A complex `N × N` matrix belongs to `Matrix.specialUnitaryGroup N ℂ` if and only if
`U * Uᴴ = 1`, `Uᴴ * U = 1`, and `U.det = 1`. -/
theorem mem_specialUnitaryGroup_iff_conjTranspose_mul_and_det
    {N : Type*} [Fintype N] [DecidableEq N] (U : Matrix N N ℂ) :
    U ∈ Matrix.specialUnitaryGroup N ℂ ↔ U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ U.det = 1 := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Unitary.mem_iff, Matrix.star_eq_conjTranspose]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, h1⟩, h3⟩⟩

/-- Canonical group isomorphism between `Matrix.specialUnitaryGroup N ℂ` and the special unitary
subgroup `TauCeti.GLSpecialUnitary N ℂ` of `GL N ℂ`. -/
@[expose]
def specialUnitaryGroupGLSpecialUnitaryEquiv (N : Type*) [Fintype N] [DecidableEq N] :
    Matrix.specialUnitaryGroup N ℂ ≃* TauCeti.GLSpecialUnitary N ℂ where
  toFun U :=
    ⟨Unitary.toUnits ⟨U.1, U.2.1⟩,
      TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mpr U.2⟩
  invFun g :=
    ⟨(g.1 : Matrix N N ℂ),
      TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mp g.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)

/-- Evaluation of `specialUnitaryGroupGLSpecialUnitaryEquiv` in `GL N ℂ`. -/
@[simp, grind =]
theorem coe_specialUnitaryGroupGLSpecialUnitaryEquiv_apply
    {N : Type*} [Fintype N] [DecidableEq N] (U : Matrix.specialUnitaryGroup N ℂ) :
    ((specialUnitaryGroupGLSpecialUnitaryEquiv N U : GL N ℂ) : Matrix N N ℂ) = U.1 :=
  rfl

/-- Evaluation of the inverse of `specialUnitaryGroupGLSpecialUnitaryEquiv`. -/
@[simp, grind =]
theorem coe_specialUnitaryGroupGLSpecialUnitaryEquiv_symm_apply
    {N : Type*} [Fintype N] [DecidableEq N] (g : TauCeti.GLSpecialUnitary N ℂ) :
    ((specialUnitaryGroupGLSpecialUnitaryEquiv N).symm g : Matrix N N ℂ) =
      (g.1 : Matrix N N ℂ) :=
  rfl

/-- Canonical homeomorphism between `Matrix.specialUnitaryGroup N ℂ` and
`TauCeti.GLSpecialUnitary N ℂ`. -/
@[expose]
def specialUnitaryGroupGLSpecialUnitaryHomeomorph (N : Type*) [Fintype N] [DecidableEq N] :
    Matrix.specialUnitaryGroup N ℂ ≃ₜ TauCeti.GLSpecialUnitary N ℂ where
  toEquiv := (specialUnitaryGroupGLSpecialUnitaryEquiv N).toEquiv
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact continuous_subtype_val
    · have hinv :
          (fun U : Matrix.specialUnitaryGroup N ℂ ↦
              (((specialUnitaryGroupGLSpecialUnitaryEquiv N U : GL N ℂ)⁻¹ : GL N ℂ) :
                Matrix N N ℂ)) =
            fun U : Matrix.specialUnitaryGroup N ℂ ↦ star U.1 := by
        funext U
        exact (congrArg (fun g : TauCeti.GLSpecialUnitary N ℂ ↦ (g.1 : Matrix N N ℂ))
          (map_inv (specialUnitaryGroupGLSpecialUnitaryEquiv N) U)).symm
      change Continuous fun U : Matrix.specialUnitaryGroup N ℂ ↦
        (((specialUnitaryGroupGLSpecialUnitaryEquiv N U : GL N ℂ)⁻¹ : GL N ℂ) : Matrix N N ℂ)
      rw [hinv]
      exact continuous_subtype_val.star
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    exact Units.continuous_val.comp continuous_subtype_val

section SpecialUnitaryManifold

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- The real Lie-algebra model space of `Matrix.specialUnitaryGroup N ℂ`, inherited from the
embedded special unitary subgroup of `GL N ℂ`. -/
abbrev specialUnitaryModel (N : Type*) [Fintype N] [DecidableEq N] : Type _ :=
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix N N ℂ))
    (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)).toSubmodule

/-- The norm on `specialUnitaryModel N` inherited from the ambient Lie algebra of `GL N ℂ`. -/
scoped instance instNormedAddCommGroupSpecialUnitaryModel (N : Type*) [Fintype N]
    [DecidableEq N] : NormedAddCommGroup (specialUnitaryModel N) :=
  inferInstance

/-- The real normed vector-space structure on `specialUnitaryModel N`. -/
scoped instance instNormedSpaceSpecialUnitaryModel (N : Type*) [Fintype N] [DecidableEq N] :
    NormedSpace ℝ (specialUnitaryModel N) :=
  inferInstance

private theorem exists_specialUnitaryAtlas (N : Type*) [Fintype N] [DecidableEq N] :
    ∃ c : ChartedSpace (specialUnitaryModel N) (Matrix.specialUnitaryGroup N ℂ),
      let _ := c
      IsManifold 𝓘(ℝ, specialUnitaryModel N) ∞ (Matrix.specialUnitaryGroup N ℂ) ∧
        LieGroup 𝓘(ℝ, specialUnitaryModel N) ∞ (Matrix.specialUnitaryGroup N ℂ) ∧
        ContMDiff 𝓘(ℝ, specialUnitaryModel N) 𝓘(ℝ, Matrix N N ℂ) ∞
          (fun U : Matrix.specialUnitaryGroup N ℂ ↦
            (show (Matrix N N ℂ)ˣ from (specialUnitaryGroupGLSpecialUnitaryEquiv N U).1)) := by
  let _ : T2Space (Matrix N N ℂ)ˣ := (𝓘(ℝ, Matrix N N ℂ)).t2Space_of_lieGroup ∞
  let d : TauCeti.Lie.EmbeddedLieSubgroupData (I := 𝓘(ℝ, Matrix N N ℂ))
      (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)
      (specialUnitaryModel N) :=
    TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix N N ℂ))
      (TauCeti.isClosed_GLSpecialUnitary N ℂ)
  let _ := d.chartedSpace
  let _ := d.lieGroup
  let e : Matrix.specialUnitaryGroup N ℂ ≃ₜ
      ↥(TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) :=
    specialUnitaryGroupGLSpecialUnitaryHomeomorph N
  let c := e.pullbackChartedSpace (H := specialUnitaryModel N)
  let _ : ChartedSpace (specialUnitaryModel N) (Matrix.specialUnitaryGroup N ℂ) := c
  have hm : IsManifold 𝓘(ℝ, specialUnitaryModel N) ∞ (Matrix.specialUnitaryGroup N ℂ) :=
    e.pullback_isManifold 𝓘(ℝ, specialUnitaryModel N) ∞
  let f : Matrix.specialUnitaryGroup N ℂ ≃ₜ*
      ↥(TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) :=
    { specialUnitaryGroupGLSpecialUnitaryEquiv N with
      continuous_toFun := e.continuous_toFun
      continuous_invFun := e.continuous_invFun }
  have hlie : LieGroup 𝓘(ℝ, specialUnitaryModel N) ∞ (Matrix.specialUnitaryGroup N ℂ) :=
    f.lieGroup_pullbackChartedSpace (I := 𝓘(ℝ, specialUnitaryModel N)) (n := ∞)
  let φ := e.pullbackDiffeomorph 𝓘(ℝ, specialUnitaryModel N) ∞
  have hcont : ContMDiff 𝓘(ℝ, specialUnitaryModel N) 𝓘(ℝ, Matrix N N ℂ) ∞
      (fun U : Matrix.specialUnitaryGroup N ℂ ↦
        (show (Matrix N N ℂ)ˣ from (specialUnitaryGroupGLSpecialUnitaryEquiv N U).1)) :=
    (d.contMDiff_subtypeVal.comp φ.contMDiff).congr fun _ ↦ by
      simp only [φ, Homeomorph.coe_pullbackDiffeomorph]
      rfl
  exact ⟨c, hm, hlie, hcont⟩

/-- Charted space structure on `Matrix.specialUnitaryGroup N ℂ` pulled back from the embedded
special unitary subgroup of `GL N ℂ`. -/
@[instance_reducible]
scoped instance instChartedSpaceSpecialUnitaryGroup (N : Type*) [Fintype N] [DecidableEq N] :
    ChartedSpace (specialUnitaryModel N) (Matrix.specialUnitaryGroup N ℂ) :=
  Classical.choose (show ∃ c : ChartedSpace (specialUnitaryModel N)
      (Matrix.specialUnitaryGroup N ℂ),
    let _ := c
    IsManifold 𝓘(ℝ, specialUnitaryModel N) ∞ (Matrix.specialUnitaryGroup N ℂ) ∧
      LieGroup 𝓘(ℝ, specialUnitaryModel N) ∞ (Matrix.specialUnitaryGroup N ℂ) ∧
      ContMDiff 𝓘(ℝ, specialUnitaryModel N) 𝓘(ℝ, Matrix N N ℂ) ∞
        (fun U : Matrix.specialUnitaryGroup N ℂ ↦
          (show (Matrix N N ℂ)ˣ from (specialUnitaryGroupGLSpecialUnitaryEquiv N U).1)) from by
    exact exists_specialUnitaryAtlas N)

/-- Smooth real manifold structure on `Matrix.specialUnitaryGroup N ℂ`. -/
scoped instance instIsManifoldSpecialUnitaryGroup (N : Type*) [Fintype N] [DecidableEq N] :
    IsManifold 𝓘(ℝ, specialUnitaryModel N) ∞ (Matrix.specialUnitaryGroup N ℂ) :=
  (Classical.choose_spec (exists_specialUnitaryAtlas N)).1

/-- Real Lie group structure on `Matrix.specialUnitaryGroup N ℂ`. -/
scoped instance instLieGroupSpecialUnitaryGroup (N : Type*) [Fintype N] [DecidableEq N] :
    LieGroup 𝓘(ℝ, specialUnitaryModel N) ∞ (Matrix.specialUnitaryGroup N ℂ) :=
  (Classical.choose_spec (exists_specialUnitaryAtlas N)).2.1

/-- The canonical embedding of `Matrix.specialUnitaryGroup N ℂ` into `GL N ℂ` is smooth (`C^∞`). -/
theorem contMDiff_toGL_specialUnitaryGroup (N : Type*) [Fintype N] [DecidableEq N] :
    ContMDiff 𝓘(ℝ, specialUnitaryModel N) 𝓘(ℝ, Matrix N N ℂ) ∞
      (fun U : Matrix.specialUnitaryGroup N ℂ ↦
        (show (Matrix N N ℂ)ˣ from (specialUnitaryGroupGLSpecialUnitaryEquiv N U).1)) :=
  (Classical.choose_spec (exists_specialUnitaryAtlas N)).2.2

/-- The canonical matrix inclusion `Matrix.specialUnitaryGroup N ℂ → Matrix N N ℂ` is smooth
(`C^∞`). -/
theorem contMDiff_coe_specialUnitaryGroup (N : Type*) [Fintype N] [DecidableEq N] :
    ContMDiff 𝓘(ℝ, specialUnitaryModel N) 𝓘(ℝ, Matrix N N ℂ) ∞
      (fun U : Matrix.specialUnitaryGroup N ℂ ↦ (U : Matrix N N ℂ)) :=
  (Units.contMDiff_val.comp (contMDiff_toGL_specialUnitaryGroup N)).congr fun _ ↦ rfl

end SpecialUnitaryManifold

/-! ### Special unitary Lie algebra, adjoint endomorphism, and Hilbert--Schmidt pairing -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The special unitary Lie algebra `𝔰𝔲(N)` of traceless skew-Hermitian `N × N` complex matrices,
realized as a real Lie subalgebra of `Matrix N N ℂ`. -/
abbrev suLieSubalgebra (N : Type*) [Fintype N] [DecidableEq N] :
    LieSubalgebra ℝ (Matrix N N ℂ) :=
  LieAlgebra.Unitary.su N

/-- Definitional equality identifying `suLieSubalgebra N` with `LieAlgebra.Unitary.su N`. -/
theorem suLieSubalgebra_def (N : Type*) [Fintype N] [DecidableEq N] :
    suLieSubalgebra N = LieAlgebra.Unitary.su N := by rfl

/-- Membership in `suLieSubalgebra N` characterizes traceless skew-Hermitian matrices. -/
theorem mem_suLieSubalgebra_iff {N : Type*} [Fintype N] [DecidableEq N] {A : Matrix N N ℂ} :
    A ∈ suLieSubalgebra N ↔ Aᴴ = -A ∧ A.trace = 0 :=
  LieAlgebra.Unitary.mem_su

/-- The adjoint action `ad_X : 𝔰𝔲(N) → 𝔰𝔲(N)` of an element `X ∈ 𝔰𝔲(N)`. -/
@[expose]
def adjointEnd (N : Type*) [Fintype N] [DecidableEq N] (X : suLieSubalgebra N) :
    Module.End ℝ (suLieSubalgebra N) :=
  LieAlgebra.ad ℝ (suLieSubalgebra N) X

/-- Evaluation of `adjointEnd N X` at `Y : suLieSubalgebra N`. -/
@[simp, grind =]
theorem adjointEnd_apply {N : Type*} [Fintype N] [DecidableEq N] (X Y : suLieSubalgebra N) :
    adjointEnd N X Y = ⁅X, Y⁆ :=
  rfl

/-- The complex Hilbert--Schmidt inner product `⟨A, B⟩_HS = tr(Aᴴ B)` on `m × n` complex
matrices. -/
@[expose]
def hsInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) : ℂ :=
  Matrix.trace (Aᴴ * B)

/-- Definitional formula for `hsInner`. -/
theorem hsInner_def {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    hsInner A B = Matrix.trace (Aᴴ * B) := by rfl

/-- The real Hilbert--Schmidt inner product `Re(tr(Aᴴ B))` on `m × n` complex matrices. -/
@[expose]
def hsInnerReal {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) : ℝ :=
  (Matrix.trace (Aᴴ * B)).re

/-- Definitional formula for `hsInnerReal`. -/
theorem hsInnerReal_def {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    hsInnerReal A B = (Matrix.trace (Aᴴ * B)).re := by rfl

/-- `hsInnerReal A B` is the real part of `hsInner A B`. -/
theorem hsInnerReal_eq_re_hsInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    hsInnerReal A B = (hsInner A B).re :=
  rfl

/-- On square matrices, `hsInnerReal` coincides with `LieAlgebra.Unitary.traceBilinForm`. -/
theorem hsInnerReal_eq_traceBilinForm {N : Type*} [Fintype N] (A B : Matrix N N ℂ) :
    hsInnerReal A B = LieAlgebra.Unitary.traceBilinForm N A B :=
  (LieAlgebra.Unitary.traceBilinForm_apply A B).symm

open scoped Matrix.Norms.Frobenius in
/-- `hsInner` coincides with the complex Frobenius inner product on `Matrix m n ℂ`. -/
theorem hsInner_eq_frobenius_inner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    hsInner A B = ⟪A, B⟫_ℂ :=
  (Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B).symm

open scoped Matrix.Norms.Frobenius in
/-- `hsInnerReal` coincides with the real Frobenius inner product on `Matrix m n ℂ`. -/
theorem hsInnerReal_eq_real_frobenius_inner {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    hsInnerReal A B = ⟪A, B⟫_ℝ := by
  rw [hsInnerReal_eq_re_hsInner, hsInner_eq_frobenius_inner, Matrix.frobenius_inner_def,
    Matrix.frobenius_inner_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (real_inner_eq_re_inner ℂ (A i j) (B i j)).symm

/-- `hsInnerReal` is symmetric. -/
theorem hsInnerReal_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    hsInnerReal A B = hsInnerReal B A := by
  open scoped Matrix.Norms.Frobenius in
  rw [hsInnerReal_eq_real_frobenius_inner, hsInnerReal_eq_real_frobenius_inner, real_inner_comm]

/-- `hsInnerReal A A` is nonnegative. -/
theorem hsInnerReal_self_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ hsInnerReal A A := by
  open scoped Matrix.Norms.Frobenius in
  rw [hsInnerReal_eq_real_frobenius_inner]
  exact real_inner_self_nonneg

/-- `hsInnerReal A A` vanishes if and only if `A = 0`. -/
theorem hsInnerReal_self_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    hsInnerReal A A = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [hsInnerReal_eq_real_frobenius_inner, inner_self_eq_zero]

/-- Left multiplication by a unitary matrix preserves `hsInner`. -/
theorem hsInner_conj_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (A B : Matrix m n ℂ) :
    hsInner (U * A) (U * B) = hsInner A B := by
  have hunit : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  simp only [hsInner_def, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U B,
    hunit, Matrix.one_mul]

/-- Unitary conjugation preserves `hsInner` on square matrices. -/
theorem hsInner_conj_unitary_square {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ) (A B : Matrix N N ℂ) :
    hsInner (U * A * Uᴴ) (U * B * Uᴴ) = hsInner A B := by
  have hunit : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hmul : (U * A * Uᴴ)ᴴ * (U * B * Uᴴ) = U * (Aᴴ * B) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ U, hunit, Matrix.one_mul]
  rw [hsInner_def, hsInner_def, hmul, Matrix.trace_mul_cycle, hunit, Matrix.one_mul]

/-- Unitary conjugation preserves `hsInnerReal` on square matrices. -/
theorem hsInnerReal_conj_unitary_square {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ) (A B : Matrix N N ℂ) :
    hsInnerReal (U * A * Uᴴ) (U * B * Uᴴ) = hsInnerReal A B := by
  rw [hsInnerReal_eq_re_hsInner, hsInnerReal_eq_re_hsInner,
    hsInner_conj_unitary_square hU A B]

/-! ### Killing form on `𝔰𝔲(N)` and negative-definiteness -/

private noncomputable def negConjTransposeLm (N : Type*) : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ where
  toFun Z := -Zᴴ
  map_add' Z W := by rw [Matrix.conjTranspose_add, neg_add]
  map_smul' r Z := by
    simp only [RingHom.id_apply]
    ext i j
    simp [Matrix.conjTranspose_apply, Complex.real_smul]

private theorem negConjTransposeLm_apply {N : Type*} (Z : Matrix N N ℂ) :
    negConjTransposeLm N Z = -Zᴴ :=
  rfl

private theorem negConjTransposeLm_smul_I {N : Type*} (Z : Matrix N N ℂ) :
    negConjTransposeLm N (Complex.I • Z) = -(Complex.I • negConjTransposeLm N Z) := by
  simp only [negConjTransposeLm_apply, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_I, neg_smul, smul_neg, neg_neg]

private noncomputable def symmetrizeULm (N : Type*) [Fintype N] [DecidableEq N] :
    Matrix N N ℂ →ₗ[ℝ] LieAlgebra.Unitary.u N where
  toFun Z := ⟨Z + negConjTransposeLm N Z, by
    rw [LieAlgebra.Unitary.mem_u, Matrix.conjTranspose_add, negConjTransposeLm_apply,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose]
    abel⟩
  map_add' Z W := by
    ext1
    change (Z + W) + negConjTransposeLm N (Z + W) =
      (Z + negConjTransposeLm N Z) + (W + negConjTransposeLm N W)
    rw [map_add]
    abel
  map_smul' r Z := by
    ext1
    simp only [map_smul, RingHom.id_apply, SetLike.val_smul, smul_add]

private theorem trace_real_negConjTransposeLm_comp_lsmul_I
    {N : Type*} [Finite N] (L : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) :
    LinearMap.trace ℝ (Matrix N N ℂ)
      ((LinearMap.lsmul ℂ (Matrix N N ℂ) Complex.I).restrictScalars ℝ ∘ₗ
        (negConjTransposeLm N ∘ₗ L.restrictScalars ℝ)) = 0 := by
  let J : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ :=
    (LinearMap.lsmul ℂ (Matrix N N ℂ) Complex.I).restrictScalars ℝ
  let T : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ := negConjTransposeLm N ∘ₗ L.restrictScalars ℝ
  have hTJ : T ∘ₗ J = -(J ∘ₗ T) := by
    ext1 Z
    simp only [T, J, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.lsmul_apply, LinearMap.neg_apply, map_smul, negConjTransposeLm_smul_I]
  have htr : LinearMap.trace ℝ (Matrix N N ℂ) (J ∘ₗ T) =
      -LinearMap.trace ℝ (Matrix N N ℂ) (J ∘ₗ T) := by
    calc
      LinearMap.trace ℝ (Matrix N N ℂ) (J ∘ₗ T)
        = LinearMap.trace ℝ (Matrix N N ℂ) (T ∘ₗ J) := (LinearMap.trace_comp_comm' J T).symm
      _ = LinearMap.trace ℝ (Matrix N N ℂ) (-(J ∘ₗ T)) := by rw [hTJ]
      _ = -LinearMap.trace ℝ (Matrix N N ℂ) (J ∘ₗ T) := map_neg _ _
  linarith

private theorem trace_real_negConjTransposeLm_comp
    {N : Type*} [Finite N] (L : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) :
    LinearMap.trace ℝ (Matrix N N ℂ) (negConjTransposeLm N ∘ₗ L.restrictScalars ℝ) = 0 := by
  have h0 := trace_real_negConjTransposeLm_comp_lsmul_I ((-Complex.I) • L)
  have hEq :
      (LinearMap.lsmul ℂ (Matrix N N ℂ) Complex.I).restrictScalars ℝ ∘ₗ
        (negConjTransposeLm N ∘ₗ ((-Complex.I) • L).restrictScalars ℝ) =
      -(negConjTransposeLm N ∘ₗ L.restrictScalars ℝ) := by
    ext1 Z
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
      neg_smul, map_neg, negConjTransposeLm_smul_I, neg_neg, LinearMap.lsmul_apply,
      smul_smul, Complex.I_mul_I, LinearMap.neg_apply]
    simp
  rw [hEq, map_neg, neg_eq_zero] at h0
  exact h0

private noncomputable def realMatrixBasis (N : Type*) [Fintype N] :
    Module.Basis ((N × N) × Fin 2) ℝ (Matrix N N ℂ) :=
  Module.Basis.ofEquivFun
    { toFun := fun A p ↦ if p.2 = 0 then (A p.1.1 p.1.2).re else (A p.1.1 p.1.2).im
      invFun := fun c ↦ Matrix.of fun i j ↦ ⟨c ((i, j), 0), c ((i, j), 1)⟩
      left_inv := fun A ↦ by ext i j; simp
      right_inv := fun c ↦ by ext ⟨⟨i, j⟩, k⟩; fin_cases k <;> simp
      map_add' := fun A B ↦ by ext ⟨⟨i, j⟩, k⟩; fin_cases k <;> simp
      map_smul' := fun r A ↦ by ext ⟨⟨i, j⟩, k⟩; fin_cases k <;> simp }

private theorem realMatrixBasis_apply_zero {N : Type*} [Fintype N] [DecidableEq N] (i j : N) :
    realMatrixBasis N ((i, j), 0) = Matrix.single i j (1 : ℂ) := by
  apply (realMatrixBasis N).repr.injective
  ext ⟨⟨a, b⟩, k⟩
  simp only [Module.Basis.repr_self, Finsupp.single_apply, realMatrixBasis,
    Module.Basis.ofEquivFun_repr_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.single_apply]
  fin_cases k <;> by_cases h : (a, b) = (i, j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  · have h' : ¬(i = a ∧ j = b) := fun ⟨h1, h2⟩ ↦ h (Prod.ext h1.symm h2.symm)
    simp [h']
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  · have h' : ¬(i = a ∧ j = b) := fun ⟨h1, h2⟩ ↦ h (Prod.ext h1.symm h2.symm)
    simp [h']

private theorem realMatrixBasis_apply_one {N : Type*} [Fintype N] [DecidableEq N] (i j : N) :
    realMatrixBasis N ((i, j), 1) = Complex.I • Matrix.single i j (1 : ℂ) := by
  apply (realMatrixBasis N).repr.injective
  ext ⟨⟨a, b⟩, k⟩
  simp only [Module.Basis.repr_self, Finsupp.single_apply, realMatrixBasis,
    Module.Basis.ofEquivFun_repr_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.smul_apply, Matrix.single_apply]
  fin_cases k <;> by_cases h : (a, b) = (i, j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  · have h' : ¬(i = a ∧ j = b) := fun ⟨h1, h2⟩ ↦ h (Prod.ext h1.symm h2.symm)
    simp [h']
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  · have h' : ¬(i = a ∧ j = b) := fun ⟨h1, h2⟩ ↦ h (Prod.ext h1.symm h2.symm)
    simp [h']

private theorem trace_real_restrictScalars {N : Type*} [Finite N]
    (L : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) :
    LinearMap.trace ℝ (Matrix N N ℂ) (L.restrictScalars ℝ) =
      2 * (LinearMap.trace ℂ (Matrix N N ℂ) L).re := by
  classical
  have : Fintype N := Fintype.ofFinite N
  rw [LinearMap.trace_eq_matrix_trace ℝ (realMatrixBasis N),
    LinearMap.trace_eq_sum_apply_single_apply, Matrix.trace, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, realMatrixBasis_apply_zero,
    realMatrixBasis_apply_one, LinearMap.restrictScalars_apply, map_smul]
  simp only [realMatrixBasis, Module.Basis.ofEquivFun_repr_apply, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, one_ne_zero, Matrix.smul_apply, smul_eq_mul,
    Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add]
  ring

private theorem killingForm_u_of_trace_eq_zero {N : Type*} [Fintype N] [DecidableEq N]
    (X Y : LieAlgebra.Unitary.u N) (hX : X.1.trace = 0) :
    killingForm ℝ (LieAlgebra.Unitary.u N) X Y =
      2 * (Fintype.card N : ℝ) * (X.1 * Y.1).trace.re := by
  let L_ℂ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ :=
    LieAlgebra.ad ℂ (Matrix N N ℂ) X.1 ∘ₗ LieAlgebra.ad ℂ (Matrix N N ℂ) Y.1
  let L : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ := L_ℂ.restrictScalars ℝ
  have h1 :
      symmetrizeULm N ∘ₗ L ∘ₗ (LieAlgebra.Unitary.u N).incl.toLinearMap =
        (2 : ℝ) • (LieAlgebra.ad ℝ (LieAlgebra.Unitary.u N) X ∘ₗ
          LieAlgebra.ad ℝ (LieAlgebra.Unitary.u N) Y) := by
    ext1 W
    have hW : negConjTransposeLm N (L W.1) = L W.1 := by
      have hmem : L W.1 ∈ LieAlgebra.Unitary.u N :=
        (LieAlgebra.Unitary.u N).lie_mem X.2 ((LieAlgebra.Unitary.u N).lie_mem Y.2 W.2)
      rw [negConjTransposeLm_apply, LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hmem,
        neg_neg]
    apply Subtype.ext
    change (L W.1 + negConjTransposeLm N (L W.1)) = (2 : ℝ) • ⁅X, ⁅Y, W⁆⁆.1
    rw [hW, ← two_smul ℝ (L W.1)]
    rfl
  have h2 :
      (LieAlgebra.Unitary.u N).incl.toLinearMap ∘ₗ symmetrizeULm N =
        LinearMap.id + negConjTransposeLm N := by
    ext1 Z
    rfl
  have htrace :
      LinearMap.trace ℝ _
        (symmetrizeULm N ∘ₗ L ∘ₗ (LieAlgebra.Unitary.u N).incl.toLinearMap) =
      LinearMap.trace ℝ _ L + LinearMap.trace ℝ _ (negConjTransposeLm N ∘ₗ L) := by
    rw [← LinearMap.comp_assoc, ← LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, h2,
      LinearMap.add_comp, map_add, LinearMap.id_comp]
  rw [h1, map_smul, smul_eq_mul, ← killingForm_apply_apply] at htrace
  have hanti : LinearMap.trace ℝ _ (negConjTransposeLm N ∘ₗ L) = 0 :=
    trace_real_negConjTransposeLm_comp L_ℂ
  have htrL : LinearMap.trace ℝ _ L =
      4 * (Fintype.card N : ℝ) * (X.1 * Y.1).trace.re := by
    rw [trace_real_restrictScalars L_ℂ, ← killingForm_apply_apply, Matrix.killingForm_apply, hX]
    simp only [zero_mul, mul_zero, sub_zero, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im]
    ring
  rw [htrL, hanti, add_zero] at htrace
  linarith

private noncomputable def projSuLm (N : Type*) [Fintype N] [DecidableEq N] :
    LieAlgebra.Unitary.u N →ₗ[ℝ] suLieSubalgebra N where
  toFun Z := ⟨LieAlgebra.Unitary.tracelessProj Z.1, LieAlgebra.Unitary.tracelessProj_mem_su Z.2⟩
  map_add' Z W := by
    ext1
    exact LieAlgebra.Unitary.tracelessProj_add Z.1 W.1
  map_smul' r Z := by
    ext1
    exact LieAlgebra.Unitary.tracelessProj_smul_real r Z.1

private theorem killingForm_su_eq_killingForm_u {N : Type*} [Fintype N] [DecidableEq N]
    (X Y : suLieSubalgebra N) :
    killingForm ℝ (suLieSubalgebra N) X Y =
      killingForm ℝ (LieAlgebra.Unitary.u N)
        ⟨X.1, LieAlgebra.Unitary.su_le_u N X.2⟩
        ⟨Y.1, LieAlgebra.Unitary.su_le_u N Y.2⟩ := by
  let incl : suLieSubalgebra N →ₗ[ℝ] LieAlgebra.Unitary.u N :=
    (LieSubalgebra.inclusion (LieAlgebra.Unitary.su_le_u N)).toLinearMap
  let X_u : LieAlgebra.Unitary.u N := ⟨X.1, LieAlgebra.Unitary.su_le_u N X.2⟩
  let Y_u : LieAlgebra.Unitary.u N := ⟨Y.1, LieAlgebra.Unitary.su_le_u N Y.2⟩
  let T_u : LieAlgebra.Unitary.u N →ₗ[ℝ] LieAlgebra.Unitary.u N :=
    LieAlgebra.ad ℝ (LieAlgebra.Unitary.u N) X_u ∘ₗ
      LieAlgebra.ad ℝ (LieAlgebra.Unitary.u N) Y_u
  let T_su : suLieSubalgebra N →ₗ[ℝ] suLieSubalgebra N :=
    LieAlgebra.ad ℝ (suLieSubalgebra N) X ∘ₗ LieAlgebra.ad ℝ (suLieSubalgebra N) Y
  have h_left : incl ∘ₗ (projSuLm N ∘ₗ T_u) = T_u := by
    ext1 Z
    apply Subtype.ext
    have htr : Matrix.trace (T_u Z).1 = 0 := by
      change Matrix.trace (X.1 * (Y.1 * Z.1 - Z.1 * Y.1) - (Y.1 * Z.1 - Z.1 * Y.1) * X.1) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm X.1 (Y.1 * Z.1 - Z.1 * Y.1), sub_self]
    exact LieAlgebra.Unitary.tracelessProj_eq_self_of_trace_eq_zero htr
  have h_right : (projSuLm N ∘ₗ T_u) ∘ₗ incl = T_su := by
    ext1 W
    apply Subtype.ext
    exact LieAlgebra.Unitary.tracelessProj_eq_self_of_trace_eq_zero
      (mem_suLieSubalgebra_iff.mp (T_su W).2).2
  rw [killingForm_apply_apply, killingForm_apply_apply]
  change LinearMap.trace ℝ _ T_su = LinearMap.trace ℝ _ T_u
  rw [← h_right, LinearMap.trace_comp_comm', h_left]

/-- Exact formula for the Killing form on `𝔰𝔲(N)`: `κ(X, Y) = 2 N Re(tr(X Y))`. -/
theorem killingForm_su_eq_two_mul_card_mul_re_trace
    {N : Type*} [Fintype N] [DecidableEq N] (X Y : suLieSubalgebra N) :
    killingForm ℝ (suLieSubalgebra N) X Y =
      2 * (Fintype.card N : ℝ) * (Matrix.trace (X.1 * Y.1)).re := by
  rw [killingForm_su_eq_killingForm_u X Y,
    killingForm_u_of_trace_eq_zero _ _ (mem_suLieSubalgebra_iff.mp X.2).2]

/-- Proportionality between the Killing form and the real Hilbert--Schmidt inner product on
`𝔰𝔲(N)`: `κ(X, Y) = -2 N ⟨X, Y⟩_HS`. -/
theorem killingForm_su_eq_neg_two_mul_card_mul_hsInnerReal
    {N : Type*} [Fintype N] [DecidableEq N] (X Y : suLieSubalgebra N) :
    killingForm ℝ (suLieSubalgebra N) X Y =
      -(2 * (Fintype.card N : ℝ)) * hsInnerReal X.1 Y.1 := by
  rw [killingForm_su_eq_two_mul_card_mul_re_trace, hsInnerReal_def]
  have hX : X.1 = -X.1ᴴ := by rw [(mem_suLieSubalgebra_iff.mp X.2).1, neg_neg]
  calc
    2 * (Fintype.card N : ℝ) * (Matrix.trace (X.1 * Y.1)).re
      = 2 * (Fintype.card N : ℝ) * (Matrix.trace ((-X.1ᴴ) * Y.1)).re := by nth_rw 1 [hX]
    _ = 2 * (Fintype.card N : ℝ) * -(Matrix.trace (X.1ᴴ * Y.1)).re := by
          rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
    _ = -(2 * (Fintype.card N : ℝ)) * (Matrix.trace (X.1ᴴ * Y.1)).re := by ring

/-- For skew-Hermitian matrices `X, Y ∈ 𝔰𝔲(N)`, the matrix trace `tr(X Y)` has zero imaginary
part (`tr(X Y)` is real). -/
theorem trace_mul_im_eq_zero_of_mem_su
    {N : Type*} [Fintype N] [DecidableEq N] (X Y : suLieSubalgebra N) :
    (Matrix.trace (X.1 * Y.1)).im = 0 := by
  have hX := (mem_suLieSubalgebra_iff.mp X.2).1
  have hY := (mem_suLieSubalgebra_iff.mp Y.2).1
  have hstar : star (Matrix.trace (X.1 * Y.1)) = Matrix.trace (X.1 * Y.1) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hY, hX, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hstar
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Complex-valued Killing form identity on `𝔰𝔲(N)`: `κ(X, Y) = 2 N tr(X Y)` without taking real
parts, since `tr(X Y)` is automatically real on `𝔰𝔲(N)`. -/
theorem coe_killingForm_su_eq_two_mul_card_mul_trace
    {N : Type*} [Fintype N] [DecidableEq N] (X Y : suLieSubalgebra N) :
    ((killingForm ℝ (suLieSubalgebra N) X Y : ℝ) : ℂ) =
      2 * (Fintype.card N : ℂ) * Matrix.trace (X.1 * Y.1) := by
  rw [killingForm_su_eq_two_mul_card_mul_re_trace]
  apply Complex.ext
  · simp [Complex.mul_re]
  · simp [Complex.mul_im, trace_mul_im_eq_zero_of_mem_su X Y]

/-- Complex-valued proportionality between the Killing form and `hsInner` on `𝔰𝔲(N)`:
`κ(X, Y) = -2 N ⟨X, Y⟩_HS`. -/
theorem coe_killingForm_su_eq_neg_two_mul_card_mul_hsInner
    {N : Type*} [Fintype N] [DecidableEq N] (X Y : suLieSubalgebra N) :
    ((killingForm ℝ (suLieSubalgebra N) X Y : ℝ) : ℂ) =
      -(2 * (Fintype.card N : ℝ)) * hsInner X.1 Y.1 := by
  rw [coe_killingForm_su_eq_two_mul_card_mul_trace, hsInner_def]
  have hX : X.1 = -X.1ᴴ := by rw [(mem_suLieSubalgebra_iff.mp X.2).1, neg_neg]
  conv_lhs => rw [hX]
  rw [Matrix.neg_mul, Matrix.trace_neg]
  push_cast
  ring

/-- The Killing form on `𝔰𝔲(N)` is strictly negative definite for every index type `N`. -/
theorem killingForm_su_self_neg_of_ne_zero
    {N : Type*} [Fintype N] [DecidableEq N] {X : suLieSubalgebra N} (hX : X ≠ 0) :
    killingForm ℝ (suLieSubalgebra N) X X < 0 := by
  rw [killingForm_su_eq_neg_two_mul_card_mul_hsInnerReal]
  have hX1 : X.1 ≠ 0 := fun h ↦ hX (Subtype.ext h)
  have hcard : 0 < Fintype.card N := by
    by_contra! h0
    have hempty : IsEmpty N := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
    exact hX1 (Matrix.ext fun i ↦ (IsEmpty.false i).elim)
  have hpos_card : 0 < 2 * (Fintype.card N : ℝ) := by positivity
  have hpos_hs : 0 < hsInnerReal X.1 X.1 :=
    lt_of_le_of_ne (hsInnerReal_self_nonneg X.1)
      (fun h ↦ hX1 ((hsInnerReal_self_eq_zero_iff X.1).mp h.symm))
  nlinarith

/-- Orthogonality with respect to the Killing form on `𝔰𝔲(N)` coincides unconditionally with
orthogonality with respect to the real Hilbert--Schmidt inner product. -/
theorem killingForm_su_eq_zero_iff_hsInnerReal_eq_zero
    {N : Type*} [Fintype N] [DecidableEq N] (X Y : suLieSubalgebra N) :
    killingForm ℝ (suLieSubalgebra N) X Y = 0 ↔ hsInnerReal X.1 Y.1 = 0 := by
  by_cases hN : 0 < Fintype.card N
  · rw [killingForm_su_eq_neg_two_mul_card_mul_hsInnerReal, mul_eq_zero]
    have hc : -(2 * (Fintype.card N : ℝ)) ≠ 0 := neg_ne_zero.mpr (by positivity)
    exact or_iff_right hc
  · have hempty : IsEmpty N := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (not_lt.mp hN))
    have hX0 : X = 0 := Subtype.ext (Matrix.ext fun i ↦ (IsEmpty.false i).elim)
    subst hX0
    simp [hsInnerReal_def]

/-- Orthogonality with respect to the Killing form on `𝔰𝔲(N)` coincides unconditionally with
orthogonality with respect to the complex Hilbert--Schmidt inner product `hsInner`. -/
theorem killingForm_su_eq_zero_iff_hsInner_eq_zero
    {N : Type*} [Fintype N] [DecidableEq N] (X Y : suLieSubalgebra N) :
    killingForm ℝ (suLieSubalgebra N) X Y = 0 ↔ hsInner X.1 Y.1 = 0 := by
  by_cases hN : 0 < Fintype.card N
  · rw [← Complex.ofReal_eq_zero, coe_killingForm_su_eq_neg_two_mul_card_mul_hsInner, mul_eq_zero]
    have hc : (-(2 * (Fintype.card N : ℝ)) : ℂ) ≠ 0 := by
      exact_mod_cast (neg_ne_zero.mpr (by positivity : (2 * (Fintype.card N : ℝ)) ≠ 0))
    exact or_iff_right hc
  · have hempty : IsEmpty N := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (not_lt.mp hN))
    have hX0 : X = 0 := Subtype.ext (Matrix.ext fun i ↦ (IsEmpty.false i).elim)
    subst hX0
    simp [hsInner_def]

/-! ### Vectorization isometry -/

/-- Vectorization of an `m × n` complex matrix into `EuclideanSpace ℂ (m × n)` by stacking its
entries. -/
@[expose]
def vecMatrix {m n : Type*} (A : Matrix m n ℂ) : EuclideanSpace ℂ (m × n) :=
  WithLp.toLp 2 (fun p : m × n ↦ A p.1 p.2)

/-- Definitional expansion of `vecMatrix`. -/
theorem vecMatrix_def {m n : Type*} (A : Matrix m n ℂ) :
    vecMatrix A = WithLp.toLp 2 (fun p : m × n ↦ A p.1 p.2) := by rfl

/-- Entrywise evaluation of `vecMatrix A`. -/
@[simp, grind =]
theorem vecMatrix_apply {m n : Type*} (A : Matrix m n ℂ) (p : m × n) :
    (vecMatrix A).ofLp p = A p.1 p.2 :=
  rfl

/-- `vecMatrix` preserves addition. -/
@[simp]
theorem vecMatrix_add {m n : Type*} (A B : Matrix m n ℂ) :
    vecMatrix (A + B) = vecMatrix A + vecMatrix B :=
  rfl

/-- `vecMatrix` preserves complex scalar multiplication. -/
@[simp]
theorem vecMatrix_smul {m n : Type*} (c : ℂ) (A : Matrix m n ℂ) :
    vecMatrix (c • A) = c • vecMatrix A :=
  rfl

/-- `vecMatrix` preserves real scalar multiplication. -/
@[simp]
theorem vecMatrix_real_smul {m n : Type*} (r : ℝ) (A : Matrix m n ℂ) :
    vecMatrix (r • A) = r • vecMatrix A :=
  rfl

/-- Vectorization is an isometry for the complex Hilbert--Schmidt inner product. -/
theorem hsInner_eq_inner_vecMatrix {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    hsInner A B = ⟪vecMatrix A, vecMatrix B⟫_ℂ := by
  open scoped Matrix.Norms.Frobenius in
  rw [hsInner_eq_frobenius_inner, Matrix.frobenius_inner_def, PiLp.inner_apply,
    Fintype.sum_prod_type]
  rfl

/-- Vectorization is an isometry for the real Hilbert--Schmidt inner product. -/
theorem hsInnerReal_eq_real_inner_vecMatrix {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    hsInnerReal A B = ⟪vecMatrix A, vecMatrix B⟫_ℝ := by
  open scoped Matrix.Norms.Frobenius in
  rw [hsInnerReal_eq_real_frobenius_inner, Matrix.frobenius_inner_def, PiLp.inner_apply,
    Fintype.sum_prod_type]
  rfl

/-! ### Exponential map, Lie correspondence, unitary conjugation, and traceless projection -/

private theorem exp_congr_top {N : Type*} [Fintype N] [DecidableEq N]
    {τ₁ τ₂ : TopologicalSpace (Matrix N N ℂ)} (hτ : τ₁ = τ₂)
    (h₁ : @IsTopologicalRing (Matrix N N ℂ) τ₁ _)
    (h₂ : @IsTopologicalRing (Matrix N N ℂ) τ₂ _)
    (A : Matrix N N ℂ) :
    @NormedSpace.exp (Matrix N N ℂ) _ τ₁ h₁ A =
      @NormedSpace.exp (Matrix N N ℂ) _ τ₂ h₂ A := by
  subst hτ
  rfl

private theorem exp_linftyOp_eq_exp {N : Type*} [Fintype N] [DecidableEq N] (A : Matrix N N ℂ) :
    (open scoped Matrix.Norms.Operator in
      let _ := Matrix.linftyOpTopologicalSpace N N ℂ; NormedSpace.exp A) =
      NormedSpace.exp A :=
  exp_congr_top (Matrix.linftyOpTopologicalSpace_eq N N ℂ)
    (open scoped Matrix.Norms.Operator in
      let _ := Matrix.linftyOpTopologicalSpace N N ℂ; inferInstance)
    inferInstance A

/-- The matrix exponential of any element of `𝔰𝔲(N)` lies in `Matrix.specialUnitaryGroup N ℂ`. -/
theorem exp_mem_specialUnitaryGroup_of_mem_su {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℂ} (hA : A ∈ suLieSubalgebra N) :
    NormedSpace.exp A ∈ Matrix.specialUnitaryGroup N ℂ := by
  rw [← exp_linftyOp_eq_exp]
  have hA' := mem_suLieSubalgebra_iff.mp hA
  exact Matrix.exp_mem_specialUnitaryGroup_of_conjTranspose_eq_neg_of_trace_eq_zero hA'.1 hA'.2

/-- A complex `N × N` matrix generates a one-parameter subgroup of `Matrix.specialUnitaryGroup N ℂ`
if and only if it belongs to `suLieSubalgebra N`. -/
theorem forall_exp_smul_mem_specialUnitaryGroup_iff_mem_su
    {N : Type*} [Fintype N] [DecidableEq N] (A : Matrix N N ℂ) :
    (∀ t : ℝ, NormedSpace.exp (t • A) ∈ Matrix.specialUnitaryGroup N ℂ) ↔
      A ∈ suLieSubalgebra N := by
  have h :=
    Matrix.forall_exp_smul_mem_specialUnitaryGroup_iff_conjTranspose_eq_neg_and_trace_eq_zero A
  simp_rw [exp_linftyOp_eq_exp] at h
  exact h.trans mem_suLieSubalgebra_iff.symm

section LieCorrespondence

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Canonical real Lie algebra isomorphism between the Lie subalgebra of
`TauCeti.GLSpecialUnitary N ℂ` and `suLieSubalgebra N`. -/
def lieSubalgebraGLSpecialUnitaryEquivSu (N : Type*) [Fintype N] [DecidableEq N] :
    TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix N N ℂ))
      (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) ≃ₗ⁅ℝ⁆ suLieSubalgebra N :=
  (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix N N ℂ)).ofSubalgebras
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix N N ℂ))
      (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ))
    (suLieSubalgebra N)
    (SetLike.ext fun A ↦ by
      rw [LieSubalgebra.mem_map, mem_suLieSubalgebra_iff,
        ← TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff]
      exact ⟨by rintro ⟨X, hX, rfl⟩; rwa [LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply],
        fun hA ↦ ⟨_, hA, LieEquiv.apply_symm_apply _ _⟩⟩)

/-- Evaluation of `lieSubalgebraGLSpecialUnitaryEquivSu` in `Matrix N N ℂ`. -/
@[simp, grind =]
theorem coe_lieSubalgebraGLSpecialUnitaryEquivSu_apply
    {N : Type*} [Fintype N] [DecidableEq N]
    (X : TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix N N ℂ))
      (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
    (lieSubalgebraGLSpecialUnitaryEquivSu N X : Matrix N N ℂ) =
      TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix N N ℂ) X.1 := by
  simp only [lieSubalgebraGLSpecialUnitaryEquivSu, LieEquiv.ofSubalgebras_apply]

/-- Evaluation of the inverse of `lieSubalgebraGLSpecialUnitaryEquivSu` as a derivation. -/
@[simp, grind =]
theorem coe_lieSubalgebraGLSpecialUnitaryEquivSu_symm_apply
    {N : Type*} [Fintype N] [DecidableEq N] (Y : suLieSubalgebra N) :
    ((lieSubalgebraGLSpecialUnitaryEquivSu N).symm Y :
      LeftInvariantDerivation 𝓘(ℝ, Matrix N N ℂ) (Matrix N N ℂ)ˣ) =
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix N N ℂ)).symm Y.1 := by
  have h := coe_lieSubalgebraGLSpecialUnitaryEquivSu_apply
    ((lieSubalgebraGLSpecialUnitaryEquivSu N).symm Y)
  rw [LieEquiv.apply_symm_apply] at h
  exact (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix N N ℂ)).injective
    (h.symm.trans (LieEquiv.apply_symm_apply _ _).symm)

end LieCorrespondence

/-- Unitary conjugation commutes with the matrix exponential:
`exp (U * A * Uᴴ) = U * exp A * Uᴴ` for `U ∈ Matrix.unitaryGroup N ℂ`. -/
theorem exp_conj_unitary {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ) (A : Matrix N N ℂ) :
    NormedSpace.exp (U * A * Uᴴ) = U * NormedSpace.exp A * Uᴴ := by
  let u : (Matrix N N ℂ)ˣ := Unitary.toUnits ⟨U, hU⟩
  have hu : (u : Matrix N N ℂ) = U := rfl
  have hunit : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have huinv : (↑u⁻¹ : Matrix N N ℂ) = Uᴴ := by
    calc
      (↑u⁻¹ : Matrix N N ℂ) = (↑u⁻¹ : Matrix N N ℂ) * 1 := (Matrix.mul_one _).symm
      _ = (↑u⁻¹ : Matrix N N ℂ) * (U * Uᴴ) := by rw [hunit]
      _ = ((↑u⁻¹ : Matrix N N ℂ) * (u : Matrix N N ℂ)) * Uᴴ := by
            rw [← hu, Matrix.mul_assoc]
      _ = Uᴴ := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  simpa only [hu, huinv] using Matrix.exp_units_conj u A

/-- Special unitary conjugation commutes with the matrix exponential:
`exp (U * A * Uᴴ) = U * exp A * Uᴴ` for `U ∈ Matrix.specialUnitaryGroup N ℂ`. -/
theorem exp_conj_specialUnitary {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU : U ∈ Matrix.specialUnitaryGroup N ℂ) (A : Matrix N N ℂ) :
    NormedSpace.exp (U * A * Uᴴ) = U * NormedSpace.exp A * Uᴴ :=
  exp_conj_unitary (Matrix.specialUnitaryGroup_le_unitaryGroup hU) A

/-- Matrix exponential of the traceless projection `H - (tr H / |N|) • 1`:
`exp (tracelessProj H) = Complex.exp (-tr H / |N|) • exp H`. -/
theorem exp_tracelessProj {N : Type*} [Fintype N] [DecidableEq N]
    (H : Matrix N N ℂ) :
    NormedSpace.exp (LieAlgebra.Unitary.tracelessProj H) =
      Complex.exp (-Matrix.trace H / (Fintype.card N : ℂ)) • NormedSpace.exp H := by
  let c : ℂ := -Matrix.trace H / (Fintype.card N : ℂ)
  have hdecomp : LieAlgebra.Unitary.tracelessProj H = H + c • (1 : Matrix N N ℂ) := by
    rw [LieAlgebra.Unitary.tracelessProj_def, sub_eq_add_neg, ← neg_smul, ← neg_div]
  have hcomm : Commute H (c • (1 : Matrix N N ℂ)) :=
    (Commute.one_right H).smul_right c
  have hdiag : c • (1 : Matrix N N ℂ) = Matrix.diagonal (fun _ : N ↦ c) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hexp_diag : NormedSpace.exp (c • (1 : Matrix N N ℂ)) =
      Complex.exp c • (1 : Matrix N N ℂ) := by
    rw [hdiag, Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hdecomp, Matrix.exp_add_of_commute H (c • (1 : Matrix N N ℂ)) hcomm, hexp_diag,
    Matrix.mul_smul, Matrix.mul_one]

/-- The matrix exponential of the traceless projection of any skew-Hermitian matrix lies in
`Matrix.specialUnitaryGroup N ℂ`. -/
theorem exp_tracelessProj_mem_specialUnitaryGroup {N : Type*} [Fintype N] [DecidableEq N]
    {H : Matrix N N ℂ} (hH : H ∈ LieAlgebra.Unitary.u N) :
    NormedSpace.exp (LieAlgebra.Unitary.tracelessProj H) ∈ Matrix.specialUnitaryGroup N ℂ :=
  exp_mem_specialUnitaryGroup_of_mem_su (LieAlgebra.Unitary.tracelessProj_mem_su hH)

end Papers.arxiv_2604_25042
