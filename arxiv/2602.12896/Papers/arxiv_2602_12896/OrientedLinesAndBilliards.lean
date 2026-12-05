module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Albach, Jean-François Barraud,
   Misha Bialy, Johanna Bimmermann, Ana Chávez Cáliz, Mihai Damian, Lina Deschamps, Umberto
   Hryniewicz, Vincent Humilière, Boris Khesin, Levin Maier, Agustin Moreno, Alexandru Oancea,
   Olga Paris-Romaskevich, Alfonso Sorrentino, Serge Tabachnikov, "Open problems in billiards
   and quantitative symplectic geometry", arXiv:2602.12896, https://arxiv.org/abs/2602.12896v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Integral.KinematicMeasure
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Space of Oriented Lines and Billiard Domains (`Moreno.tex`)

Lean 4 formalization of the geometric constructions and properties in Agustin Moreno's
contribution (`Contributions/Moreno.tex`, lines 11–25) to
*Open problems in billiards and quantitative symplectic geometry* (`arXiv:2602.12896v1`):

- **Space of oriented lines `ℒ ≅ T*S^n` (`Moreno.tex`, line 11)**: built directly on the
  canonical `PaperLib` oriented-line carrier `OrientedLine (EuclideanSpace ℝ (Fin (n + 1)))`
  (`PaperLib.Geometry.Integral.KinematicMeasure`), `CanonicalOrientedLine n` consists of
  oriented lines `ℓ` whose basepoint coincides with the canonical orthogonal footpoint
  `ℓ.orthBase ∈ (ℝ ∙ (ℓ.dir : E))ᗮ`. An oriented line in `CanonicalOrientedLine n` is uniquely
  determined by its direction `ℓ.1.dir` and its geometric carrier `ℓ.1.carrier`
  (`canonicalOrientedLine_ext_of_eq_carrier`), and `canonicalOrientedLineEquivCotangentSphere`
  constructed the canonical bijection `ℒ ≃ T*S^n`
  (`TauCeti.CotangentBundle (𝓡 n) (Metric.sphere 0 1)`).
- **Billiard domains and fiberwise structure (`Moreno.tex`, lines 12–15)**: for any table
  `T ⊂ ℝ^(n+1)`, `billiardDomain T = { ℓ ∈ ℒ | ℓ.1.carrier ∩ T ≠ ∅ }` has fiber
  `billiardDomainFiber T u` over `u ∈ S^n` equal to the orthogonal projection of `T` onto `uᗮ`
  (`mem_billiardDomainFiber_iff_exists_orthProj`). Whenever `T` is convex or compact, every fiber
  is convex (`convex_billiardDomainFiber`) or compact (`isCompact_billiardDomainFiber`), and for
  `T = Metric.closedBall 0 R` (`R ≥ 0`), `billiardDomain T` is the radius-`R` disc bundle
  `𝔻*_R S^n` (`billiardDomainFiber_closedBall`).
- **Unit-ball billiard reflection (`Moreno.tex`, lines 16–19)**: for `T = Metric.closedBall 0 1`,
  `ballBilliardReflection` maps an intersecting oriented line
  `ℓ ∈ billiardDomain (closedBall 0 1)` to its billiard reflection across the outward normal at
  the exit impact point `x = ℓ.1.orthBase + √(1 - ‖ℓ.1.orthBase‖²) • ℓ.1.dir`, preserving
  `billiardDomain (closedBall 0 1)` (`ballBilliardReflection_mem_billiardDomain_closedBall`) and
  the impact radius (`ballBilliardReflection_norm_orthBase`).

## Main declarations

- `Papers.arxiv_2602_12896.CanonicalOrientedLine`,
  `Papers.arxiv_2602_12896.canonicalOrientedLine_ext_of_eq_carrier`,
  `Papers.arxiv_2602_12896.canonicalOrientedLineEquivCotangentSphere`.
- `Papers.arxiv_2602_12896.billiardDomain`,
  `Papers.arxiv_2602_12896.billiardDomainFiber`,
  `Papers.arxiv_2602_12896.mem_billiardDomain_iff_mem_billiardDomainFiber`,
  `Papers.arxiv_2602_12896.mem_billiardDomainFiber_iff_exists_orthProj`,
  `Papers.arxiv_2602_12896.convex_billiardDomainFiber`,
  `Papers.arxiv_2602_12896.isCompact_billiardDomainFiber`,
  `Papers.arxiv_2602_12896.billiardDomainFiber_closedBall`.
- `Papers.arxiv_2602_12896.ballBilliardReflection`,
  `Papers.arxiv_2602_12896.ballBilliardReflection_mem_billiardDomain_closedBall`,
  `Papers.arxiv_2602_12896.ballBilliardReflection_norm_orthBase`.

## Source correspondence

- `Contributions/Moreno.tex` (lines 11–25).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bundle Set TauCeti
open scoped Manifold RealInnerProductSpace

namespace Papers.arxiv_2602_12896

/-! ### Space of oriented lines `ℒ ≅ T*S^n` (`Moreno.tex`, line 11) -/

/-- The manifold `ℒ` of oriented lines in `ℝ^(n+1)`, represented via canonical orthogonal
basepoints `line.base = line.orthBase` on `OrientedLine (EuclideanSpace ℝ (Fin (n + 1)))`. -/
@[ext]
structure CanonicalOrientedLine (n : ℕ) where
  /-- Underlying oriented line `(dir, base)` in `ℝ^(n+1)`. -/
  line : OrientedLine (EuclideanSpace ℝ (Fin (n + 1)))
  /-- Canonical orthogonal footpoint gauge `base = orthBase`. -/
  base_eq_orthBase : line.base = line.orthBase

/-- Construct a `CanonicalOrientedLine` from a unit direction `u ∈ S^n` and an orthogonal
footpoint `q ∈ (ℝ ∙ (u : E))ᗮ`. -/
def CanonicalOrientedLine.mkOfOrth {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (q : (ℝ ∙ (u : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) : CanonicalOrientedLine n where
  line := (u, (q : EuclideanSpace ℝ (Fin (n + 1))))
  base_eq_orthBase := by
    rw [OrientedLine.orthBase_mk,
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) q.2,
      zero_smul, sub_zero]
    rfl

@[simp]
theorem CanonicalOrientedLine.mkOfOrth_dir {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (q : (ℝ ∙ (u : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) :
    (CanonicalOrientedLine.mkOfOrth u q).line.dir = u :=
  rfl

@[simp]
theorem CanonicalOrientedLine.mkOfOrth_base {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (q : (ℝ ∙ (u : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) :
    (CanonicalOrientedLine.mkOfOrth u q).line.base = (q : EuclideanSpace ℝ (Fin (n + 1))) :=
  rfl

@[simp]
theorem CanonicalOrientedLine.mkOfOrth_orthBase {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (q : (ℝ ∙ (u : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) :
    (CanonicalOrientedLine.mkOfOrth u q).line.orthBase = (q : EuclideanSpace ℝ (Fin (n + 1))) :=
  (CanonicalOrientedLine.mkOfOrth u q).base_eq_orthBase.symm

/-- Two canonical oriented lines with the same direction and the same affine carrier in `ℝ^(n+1)`
are equal. -/
theorem canonicalOrientedLine_ext_of_eq_carrier {n : ℕ} {ℓ₁ ℓ₂ : CanonicalOrientedLine n}
    (hdir : ℓ₁.line.dir = ℓ₂.line.dir) (hcar : ℓ₁.line.carrier = ℓ₂.line.carrier) :
    ℓ₁ = ℓ₂ := by
  have hmem : ℓ₁.line.orthBase ∈ ℓ₂.line.carrier := by
    rw [← hcar]
    exact ⟨0, by simp⟩
  obtain ⟨t, ht⟩ := (OrientedLine.mem_carrier_iff ℓ₂.line).1 hmem
  have ht0 : t = 0 := by
    have hinner : inner ℝ (ℓ₂.line.dir : EuclideanSpace ℝ (Fin (n + 1)))
        (ℓ₂.line.orthBase + t • (ℓ₂.line.dir : EuclideanSpace ℝ (Fin (n + 1)))) =
      inner ℝ (ℓ₂.line.dir : EuclideanSpace ℝ (Fin (n + 1))) ℓ₁.line.orthBase := by rw [ht]
    rw [inner_add_right, OrientedLine.inner_dir_orthBase, zero_add, inner_smul_right,
      OrientedLine.inner_dir_self, mul_one, ← hdir, OrientedLine.inner_dir_orthBase] at hinner
    exact hinner
  apply CanonicalOrientedLine.ext
  apply Prod.ext hdir
  change ℓ₁.line.base = ℓ₂.line.base
  rw [ℓ₁.base_eq_orthBase, ℓ₂.base_eq_orthBase, ht, ht0, zero_smul, add_zero]

/-- Canonical linear equivalence `T_u S^n ≃ₗ[ℝ] (ℝ ∙ u)ᗮ` induced by the embedding `S^n ↪ E`. -/
@[irreducible]
def sphereTangentOrthEquiv {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TangentSpace (𝓡 n) u ≃ₗ[ℝ] (ℝ ∙ (u : EuclideanSpace ℝ (Fin (n + 1))))ᗮ :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  (LinearEquiv.ofInjective
    (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin (n + 1))) u)
    (injective_mvfderiv_subtypeVal_sphere u)).trans
    (LinearEquiv.ofEq _ _ (range_mvfderiv_subtypeVal u))

/-- Continuous linear map `T_u S^n →L[ℝ] (ℝ ∙ u)ᗮ` induced by `sphereTangentOrthEquiv`. -/
@[irreducible]
def sphereTangentOrthCLM {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TangentSpace (𝓡 n) u →L[ℝ] (ℝ ∙ (u : EuclideanSpace ℝ (Fin (n + 1))))ᗮ :=
  (sphereTangentOrthEquiv u).toLinearMap.toContinuousLinearMap

/-- Continuous linear map `(ℝ ∙ u)ᗮ →L[ℝ] T_u S^n` induced by `(sphereTangentOrthEquiv u).symm`. -/
@[irreducible]
def sphereTangentOrthSymmCLM {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (ℝ ∙ (u : EuclideanSpace ℝ (Fin (n + 1))))ᗮ →L[ℝ] TangentSpace (𝓡 n) u :=
  (sphereTangentOrthEquiv u).symm.toLinearMap.toContinuousLinearMap

@[simp]
theorem sphereTangentOrthCLM_symm {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (w : (ℝ ∙ (u : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) :
    sphereTangentOrthCLM u (sphereTangentOrthSymmCLM u w) = w := by
  unfold sphereTangentOrthCLM sphereTangentOrthSymmCLM
  exact (sphereTangentOrthEquiv u).apply_symm_apply w

@[simp]
theorem sphereTangentOrthSymmCLM_self {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v : TangentSpace (𝓡 n) u) :
    sphereTangentOrthSymmCLM u (sphereTangentOrthCLM u v) = v := by
  unfold sphereTangentOrthCLM sphereTangentOrthSymmCLM
  exact (sphereTangentOrthEquiv u).symm_apply_apply v

/-- **Canonical identification `ℒ ≃ T*S^n` (`Moreno.tex`, line 11)**:
every oriented line in `CanonicalOrientedLine n` corresponds bijectively to a covector in
`TauCeti.CotangentBundle (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)` via the
canonical isomorphism `T_u S^n ≃ (ℝ ∙ u)ᗮ` and the Euclidean Riesz duality
`(ℝ ∙ u)ᗮ ≃ ((ℝ ∙ u)ᗮ)*`. -/
def canonicalOrientedLineEquivCotangentSphere (n : ℕ) :
    CanonicalOrientedLine n ≃
      CotangentBundle (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) where
  toFun ℓ :=
    let u := ℓ.line.dir
    let α : (ℝ ∙ (u : EuclideanSpace ℝ (Fin (n + 1))))ᗮ →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin (n + 1))))ᗮ
        ℓ.line.orthBaseSubmodule
    ⟨u, α.comp (sphereTangentOrthCLM u)⟩
  invFun z :=
    let α : (ℝ ∙ (z.proj : EuclideanSpace ℝ (Fin (n + 1))))ᗮ →L[ℝ] ℝ :=
      z.2.comp (sphereTangentOrthSymmCLM z.proj)
    let qSub : (ℝ ∙ (z.proj : EuclideanSpace ℝ (Fin (n + 1))))ᗮ :=
      (InnerProductSpace.toDual ℝ (ℝ ∙ (z.proj : EuclideanSpace ℝ (Fin (n + 1))))ᗮ).symm α
    CanonicalOrientedLine.mkOfOrth z.proj qSub
  left_inv ℓ := by
    apply CanonicalOrientedLine.ext
    refine Prod.ext rfl ?_
    dsimp only [CanonicalOrientedLine.mkOfOrth]
    let d := InnerProductSpace.toDual ℝ (ℝ ∙ (ℓ.line.dir : EuclideanSpace ℝ (Fin (n + 1))))ᗮ
    have hcomp :
        ((d ℓ.line.orthBaseSubmodule).comp (sphereTangentOrthCLM ℓ.line.dir)).comp
          (sphereTangentOrthSymmCLM ℓ.line.dir) = d ℓ.line.orthBaseSubmodule := by
      ext w
      simp
    have hsub : d.symm
        (((d ℓ.line.orthBaseSubmodule).comp (sphereTangentOrthCLM ℓ.line.dir)).comp
          (sphereTangentOrthSymmCLM ℓ.line.dir)) = ℓ.line.orthBaseSubmodule := by
      rw [hcomp]
      exact d.symm_apply_apply _
    exact (congrArg Subtype.val hsub).trans ℓ.base_eq_orthBase.symm
  right_inv z := by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    let d := InnerProductSpace.toDual ℝ (ℝ ∙ (z.proj : EuclideanSpace ℝ (Fin (n + 1))))ᗮ
    let q0 : (ℝ ∙ (z.proj : EuclideanSpace ℝ (Fin (n + 1))))ᗮ :=
      d.symm (z.2.comp (sphereTangentOrthSymmCLM z.proj))
    have hq0_orth :
        OrientedLine.orthBaseSubmodule (z.proj, (q0 : EuclideanSpace ℝ (Fin (n + 1)))) = q0 := by
      apply Subtype.ext
      change (q0 : EuclideanSpace ℝ (Fin (n + 1))) -
        inner ℝ (z.proj : EuclideanSpace ℝ (Fin (n + 1)))
          (q0 : EuclideanSpace ℝ (Fin (n + 1))) •
          (z.proj : EuclideanSpace ℝ (Fin (n + 1))) = (q0 : EuclideanSpace ℝ (Fin (n + 1)))
      rw [Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) q0.2,
        zero_smul, sub_zero]
    change
      ((d (OrientedLine.orthBaseSubmodule (z.proj, (q0 : EuclideanSpace ℝ (Fin (n + 1)))))).comp
        (sphereTangentOrthCLM z.proj) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
      (z.2 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    exact ContinuousLinearMap.ext (fun v => by
      change (d (OrientedLine.orthBaseSubmodule (z.proj, (q0 : EuclideanSpace ℝ (Fin (n + 1))))))
        (sphereTangentOrthCLM z.proj v) = z.2 v
      rw [hq0_orth]
      dsimp only [q0]
      rw [d.apply_symm_apply]
      exact congrArg z.2 (sphereTangentOrthSymmCLM_self z.proj (v : TangentSpace (𝓡 n) z.proj)))

/-! ### Billiard domains `W_T` and fiberwise structure (`Moreno.tex`, lines 12–15) -/

/-- Billiard domain `W_T = { ℓ ∈ ℒ | ℓ ∩ T ≠ ∅ }` associated to a billiard table `T ⊂ ℝ^(n+1)`. -/
def billiardDomain {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    Set (CanonicalOrientedLine n) :=
  { ℓ | (ℓ.line.carrier ∩ T).Nonempty }

/-- Membership characterization for `billiardDomain`. -/
@[simp]
theorem mem_billiardDomain {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ℓ : CanonicalOrientedLine n} :
    ℓ ∈ billiardDomain T ↔ (ℓ.line.carrier ∩ T).Nonempty :=
  Iff.rfl

/-- Fiber of the billiard domain `W_T` over direction `u ∈ S^n`:
`{ q ∈ (ℝ ∙ u)ᗮ | ∃ t : ℝ, q + t u ∈ T }`. -/
def billiardDomainFiber {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  { q | inner ℝ (u : EuclideanSpace ℝ (Fin (n + 1))) q = 0 ∧
    ∃ t : ℝ, q + t • (u : EuclideanSpace ℝ (Fin (n + 1))) ∈ T }

/-- Membership characterization for `billiardDomainFiber`. -/
@[simp]
theorem mem_billiardDomainFiber {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    {q : EuclideanSpace ℝ (Fin (n + 1))} :
    q ∈ billiardDomainFiber T u ↔
      inner ℝ (u : EuclideanSpace ℝ (Fin (n + 1))) q = 0 ∧
        ∃ t : ℝ, q + t • (u : EuclideanSpace ℝ (Fin (n + 1))) ∈ T :=
  Iff.rfl

/-- An oriented line `ℓ ∈ ℒ` lies in `W_T` if and only if its orthogonal footpoint
`ℓ.line.orthBase` lies in the fiber over `ℓ.line.dir`. -/
theorem mem_billiardDomain_iff_mem_billiardDomainFiber {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin (n + 1)))} {ℓ : CanonicalOrientedLine n} :
    ℓ ∈ billiardDomain T ↔ ℓ.line.orthBase ∈ billiardDomainFiber T ℓ.line.dir := by
  constructor
  · rintro ⟨x, hxcar, hxT⟩
    obtain ⟨t, rfl⟩ := (OrientedLine.mem_carrier_iff ℓ.line).1 hxcar
    exact ⟨OrientedLine.inner_dir_orthBase ℓ.line, t, hxT⟩
  · rintro ⟨_, t, htT⟩
    exact ⟨ℓ.line.param t, (OrientedLine.mem_carrier_iff ℓ.line).2 ⟨t, rfl⟩, htT⟩

private def orthProjHyperplaneCLM {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ContinuousLinearMap.id ℝ _ -
    (InnerProductSpace.toDual ℝ _ (u : EuclideanSpace ℝ (Fin (n + 1)))).smulRight
      (u : EuclideanSpace ℝ (Fin (n + 1)))

/-- The fiber of `W_T` over `u ∈ S^n` is the orthogonal projection of `T` onto `(ℝ ∙ u)ᗮ`:
`q ∈ billiardDomainFiber T u ↔ ∃ x ∈ T, q = OrientedLine.orthBase (u, x)`. -/
theorem mem_billiardDomainFiber_iff_exists_orthProj {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    {q : EuclideanSpace ℝ (Fin (n + 1))} :
    q ∈ billiardDomainFiber T u ↔ ∃ x ∈ T, q = OrientedLine.orthBase (u, x) := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := norm_eq_of_mem_sphere u
  constructor
  · rintro ⟨hq, t, ht⟩
    refine ⟨q + t • (u : EuclideanSpace ℝ (Fin (n + 1))), ht, ?_⟩
    rw [OrientedLine.orthBase_mk, inner_add_right, hq, zero_add, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, add_sub_cancel_right]
  · rintro ⟨x, hxT, rfl⟩
    refine ⟨OrientedLine.inner_dir_orthBase (u, x),
      inner ℝ (u : EuclideanSpace ℝ (Fin (n + 1))) x, ?_⟩
    rw [OrientedLine.orthBase_mk, sub_add_cancel]
    exact hxT

private lemma billiardDomainFiber_eq_image_orthProj {n : ℕ}
    (T : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    billiardDomainFiber T u = orthProjHyperplaneCLM u '' T := by
  ext q
  rw [mem_billiardDomainFiber_iff_exists_orthProj]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- If `T` is convex, then every fiber `billiardDomainFiber T u` of `W_T` is convex
(`Moreno.tex`, line 15). -/
theorem convex_billiardDomainFiber {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hT : Convex ℝ T) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Convex ℝ (billiardDomainFiber T u) := by
  rw [billiardDomainFiber_eq_image_orthProj T u]
  exact hT.linear_image (orthProjHyperplaneCLM u).toLinearMap

/-- If `T` is compact, then every fiber `billiardDomainFiber T u` of `W_T` is compact. -/
theorem isCompact_billiardDomainFiber {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hT : IsCompact T) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    IsCompact (billiardDomainFiber T u) := by
  rw [billiardDomainFiber_eq_image_orthProj T u]
  exact hT.image (orthProjHyperplaneCLM u).continuous

/-- For a ball `T = Metric.closedBall 0 R` (`R ≥ 0`), the fiber of `W_T` over `u ∈ S^n` is the
closed disc of radius `R` in `(ℝ ∙ u)ᗮ`, realizing `W_T` as `𝔻*_R S^n` (`Moreno.tex`, line 15). -/
theorem billiardDomainFiber_closedBall {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    billiardDomainFiber (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R) u =
      { q | inner ℝ (u : EuclideanSpace ℝ (Fin (n + 1))) q = 0 ∧ ‖q‖ ≤ R } := by
  ext q
  simp only [mem_billiardDomainFiber, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hq, t, ht⟩
    refine ⟨hq, ?_⟩
    have hsq : ‖q‖ ^ 2 ≤ ‖q + t • (u : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, real_inner_comm, hq, mul_zero, mul_zero,
        add_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hqR : ‖q‖ ^ 2 ≤ R ^ 2 := hsq.trans (pow_le_pow_left₀ (norm_nonneg _) ht 2)
    nlinarith [norm_nonneg q, hR]
  · rintro ⟨hq, hqR⟩
    exact ⟨hq, 0, by simpa using hqR⟩

/-! ### Unit-ball billiard map `f_T : W_T → W_T` (`Moreno.tex`, lines 16–19) -/

/-- Explicit billiard reflection map `f_T : W_T → W_T` on the unit-ball billiard domain
`W_{B(0, 1)}`: an oriented line `ℓ` with `‖ℓ.line.orthBase‖ ≤ 1` exits the unit sphere at
`x = ℓ.line.orthBase + √(1 - ‖ℓ.line.orthBase‖²) • ℓ.line.dir` and reflects across the outward unit
normal `x` to direction `u' = ℓ.line.dir - 2 s x` with canonical orthogonal basepoint
`OrientedLine.orthBase (u', x)`. -/
def ballBilliardReflection {n : ℕ} (ℓ : CanonicalOrientedLine n)
    (hℓ : ℓ ∈ billiardDomain (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    CanonicalOrientedLine n :=
  let u : EuclideanSpace ℝ (Fin (n + 1)) := ℓ.line.dir
  let q : EuclideanSpace ℝ (Fin (n + 1)) := ℓ.line.orthBase
  let s := Real.sqrt (1 - ‖q‖ ^ 2)
  let x := q + s • u
  let u' := u - (2 * s) • x
  have hq : ‖q‖ ≤ 1 :=
    ((billiardDomainFiber_closedBall zero_le_one ℓ.line.dir ▸
      (mem_billiardDomain_iff_mem_billiardDomainFiber.1 hℓ))).2
  have hu : ‖u‖ = 1 := norm_eq_of_mem_sphere ℓ.line.dir
  have huq : inner ℝ u q = 0 := OrientedLine.inner_dir_orthBase ℓ.line
  have hs2 : s ^ 2 = 1 - ‖q‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg q])
  have hx_norm2 : ‖x‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_right, real_inner_comm, huq, mul_zero, mul_zero,
      add_zero, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs, hs2]
    ring
  have hux : inner ℝ u x = s := by
    rw [inner_add_right, huq, zero_add, inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one]
  have hu'_norm2 : ‖u'‖ ^ 2 = 1 := by
    rw [norm_sub_sq_real, inner_smul_right, hux, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hu, one_pow, hx_norm2, mul_one]
    ring
  have hu'1 : u' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg u']
  let u'Sphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨u', hu'1⟩
  ⟨(u'Sphere, OrientedLine.orthBase (u'Sphere, x)),
    (OrientedLine.orthBase_orthBase (u'Sphere, x)).symm⟩

/-- The reflected line `ballBilliardReflection ℓ hℓ` preserves the impact parameter
`‖ℓ.line.orthBase‖`. -/
theorem ballBilliardReflection_norm_orthBase {n : ℕ} {ℓ : CanonicalOrientedLine n}
    (hℓ : ℓ ∈ billiardDomain (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    ‖(ballBilliardReflection ℓ hℓ).line.orthBase‖ = ‖ℓ.line.orthBase‖ := by
  have hu'1 : ‖((ballBilliardReflection ℓ hℓ).line.dir : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
    norm_eq_of_mem_sphere _
  have hq : ‖ℓ.line.orthBase‖ ≤ 1 :=
    ((billiardDomainFiber_closedBall zero_le_one ℓ.line.dir ▸
      (mem_billiardDomain_iff_mem_billiardDomainFiber.1 hℓ))).2
  set u : EuclideanSpace ℝ (Fin (n + 1)) := (ℓ.line.dir : EuclideanSpace ℝ (Fin (n + 1)))
  set q : EuclideanSpace ℝ (Fin (n + 1)) := ℓ.line.orthBase
  have hu : ‖u‖ = 1 := norm_eq_of_mem_sphere ℓ.line.dir
  have huq : inner ℝ u q = 0 := OrientedLine.inner_dir_orthBase ℓ.line
  set s := Real.sqrt (1 - ‖q‖ ^ 2)
  have hs2 : s ^ 2 = 1 - ‖q‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg q])
  set x := q + s • u
  have hx_norm2 : ‖x‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_right, real_inner_comm, huq, mul_zero, mul_zero,
      add_zero, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs, hs2]
    ring
  have hux : inner ℝ u x = s := by
    rw [inner_add_right, huq, zero_add, inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one]
  set u' := u - (2 * s) • x
  have hu'1' : ‖u'‖ = 1 := hu'1
  have hu'x : inner ℝ u' x = -s := by
    rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, hux,
      real_inner_self_eq_norm_sq, hx_norm2]
    ring
  have hq'_norm2 : ‖x - inner ℝ u' x • u'‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hu'1', one_pow, hx_norm2, real_inner_comm u' x, hu'x]
    nlinarith [hs2]
  have horth_eq : (ballBilliardReflection ℓ hℓ).line.orthBase = x - inner ℝ u' x • u' := by
    have hbase : (ballBilliardReflection ℓ hℓ).line.base =
        OrientedLine.orthBase ((ballBilliardReflection ℓ hℓ).line.dir, x) := rfl
    rw [← (ballBilliardReflection ℓ hℓ).base_eq_orthBase, hbase, OrientedLine.orthBase_mk]
    rfl
  rw [horth_eq]
  nlinarith [norm_nonneg (x - inner ℝ u' x • u'), norm_nonneg q]

/-- The unit-ball billiard reflection `ballBilliardReflection` maps `W_{B(0, 1)}` into itself. -/
theorem ballBilliardReflection_mem_billiardDomain_closedBall {n : ℕ} {ℓ : CanonicalOrientedLine n}
    (hℓ : ℓ ∈ billiardDomain (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    ballBilliardReflection ℓ hℓ ∈
      billiardDomain (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  rw [mem_billiardDomain_iff_mem_billiardDomainFiber,
    billiardDomainFiber_closedBall zero_le_one]
  have hq : ‖ℓ.line.orthBase‖ ≤ 1 :=
    ((billiardDomainFiber_closedBall zero_le_one ℓ.line.dir ▸
      (mem_billiardDomain_iff_mem_billiardDomainFiber.1 hℓ))).2
  refine ⟨OrientedLine.inner_dir_orthBase _, ?_⟩
  rw [ballBilliardReflection_norm_orthBase]
  exact hq

end Papers.arxiv_2602_12896
