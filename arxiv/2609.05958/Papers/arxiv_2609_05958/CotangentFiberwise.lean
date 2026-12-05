/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zeng, "Single Lie Brackets on Closed
   Manifolds", arXiv:2609.05958, https://arxiv.org/abs/2609.05958. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import Papers.arxiv_2609_05958.FiniteTransport
import TauCeti.Geometry.Manifold.VectorBundle.DoubleDual
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Fiberwise Linear Functions on the Cotangent Bundle and Their Poisson Brackets

Formalization of the cotangent-bundle correspondence and Poisson-bracket identity from Section 7
("A cotangent-bundle consequence") of Zeyu Zeng, *Single Lie Brackets on Closed Manifolds*
(`arXiv:2609.05958`, `main.tex`, lines 854–875).

For a vector field `V` on a manifold `M`, fiberwise evaluation defines a function
`ℓ_V : T*M → ℝ` sending a covector `z` over `x` to `z.2 (V x)`
(`TauCeti.CotangentBundle.cotangentEval`). When `V` is smooth, `ℓ_V` is smooth and fiberwise
linear; conversely, on a finite-dimensional smooth manifold (and hence on any closed manifold),
every smooth fiberwise linear function on `T*M` arises from a unique smooth vector field `V`.
With respect to the canonical cotangent symplectic form `ω = -dλ`
(`TauCeti.CotangentBundle.symplecticForm`) and its Poisson bracket
(`TauCeti.SmoothTwoForm.poissonBracket`), fiberwise evaluation intertwines the Poisson bracket
with minus the manifold Lie bracket: `{ℓ_U, ℓ_V} = -ℓ_{[U, V]}`.

## Main declarations

- `TauCeti.CotangentBundle.cotangentEval`:
  the fiberwise evaluation `ℓ_V(z) = z.2 (V z.proj)` of covectors on a vector field `V`.
- `TauCeti.CotangentBundle.contMDiff_cotangentEval`:
  a `C^n` vector field `V` defines a `C^n` function `cotangentEval V` on `T*M`.
- `TauCeti.CotangentBundle.IsFiberwiseLinear`:
  predicate that `F : T*M → ℝ` is `ℝ`-linear on each cotangent fiber.
- `TauCeti.CotangentBundle.cotangentEval_injective`:
  uniqueness of the vector field representing a fiberwise linear function via Hahn–Banach.
- `TauCeti.CotangentBundle.existsUnique_cotangentEval_eq` and
  `TauCeti.CotangentBundle.existsUnique_cotangentEval_eq_of_compactSpace`:
  every smooth fiberwise linear function on `T*M` is `cotangentEval V` for a unique smooth vector
  field `V`, on finite-dimensional smooth manifolds and on closed smooth manifolds.
- `TauCeti.CotangentBundle.isFiberwiseLinear_iff_exists_vectorField` and
  `TauCeti.CotangentBundle.isFiberwiseLinear_iff_exists_vectorField_of_compactSpace`:
  characterization of smooth fiberwise linear functions on `T*M` as `cotangentEval V`.
- `TauCeti.CotangentBundle.poissonBracket_cotangentEval` and
  `TauCeti.CotangentBundle.poissonBracket_cotangentEval_of_compactSpace`:
  the Poisson bracket identity `{ℓ_U, ℓ_V} = -ℓ_{[U, V]}` and its swapped form
  `ℓ_{[U, V]} = {ℓ_V, ℓ_U}`.

## Source correspondence

- Section 7 (`\label{sec:cotangent}`, lines 856–860), definition and smoothness of `ℓ_V`:
  `TauCeti.CotangentBundle.cotangentEval`, `TauCeti.CotangentBundle.contMDiff_cotangentEval`.
- Section 7 (`\label{sec:cotangent}`, lines 856–861), fiberwise linear characterization and
  uniqueness `F = ℓ_V`:
  `TauCeti.CotangentBundle.IsFiberwiseLinear`,
  `TauCeti.CotangentBundle.cotangentEval_injective`,
  `TauCeti.CotangentBundle.existsUnique_cotangentEval_eq`,
  `TauCeti.CotangentBundle.existsUnique_cotangentEval_eq_of_compactSpace`,
  `TauCeti.CotangentBundle.isFiberwiseLinear_iff_exists_vectorField`,
  `TauCeti.CotangentBundle.isFiberwiseLinear_iff_exists_vectorField_of_compactSpace`.
- Section 7 (`\label{sec:cotangent}`, lines 861–875), Poisson bracket formula
  `{ℓ_U, ℓ_V} = -ℓ_{[U, V]}`:
  `TauCeti.CotangentBundle.poissonBracket_cotangentEval`,
  `TauCeti.CotangentBundle.cotangentEval_mlieBracket_eq_poissonBracket`,
  `TauCeti.CotangentBundle.poissonBracket_cotangentEval_of_compactSpace`,
  `TauCeti.CotangentBundle.cotangentEval_mlieBracket_eq_poissonBracket_of_compactSpace`.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Topology

open TauCeti TauCeti.CotangentBundle

namespace Papers.arxiv_2609_05958

open _root_.Manifold _root_.VectorField

namespace Cotangent

section Algebraic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- For a vector field `V` on `M`, the function `ℓ_V : T*M → ℝ` on the cotangent bundle sending
each covector `z` to `z.2 (V z.proj)`. -/
def cotangentEval (V : Π x : M, TangentSpace I x) (z : CotangentBundle I M) : ℝ :=
  z.2 (V z.proj)

/-- Unfolding characterization of `cotangentEval`. -/
theorem cotangentEval_def (V : Π x : M, TangentSpace I x) :
    cotangentEval V = fun z : CotangentBundle I M ↦ z.2 (V z.proj) := by
  rfl

@[simp, grind =]
theorem cotangentEval_apply (V : Π x : M, TangentSpace I x) (z : CotangentBundle I M) :
    cotangentEval V z = z.2 (V z.proj) := by
  rfl

/-- Evaluating covectors on the zero vector field gives the zero function on `T*M`. -/
theorem cotangentEval_zero :
    cotangentEval (0 : Π x : M, TangentSpace I x) = 0 := by
  funext z
  simp

/-- Fiberwise covector evaluation is additive in the vector field. -/
theorem cotangentEval_add (U V : Π x : M, TangentSpace I x) :
    cotangentEval (U + V) = cotangentEval U + cotangentEval V := by
  funext z
  simp

/-- Fiberwise covector evaluation commutes with negation of the vector field. -/
theorem cotangentEval_neg (V : Π x : M, TangentSpace I x) :
    cotangentEval (-V) = -cotangentEval V := by
  funext z
  simp

/-- Fiberwise covector evaluation commutes with subtraction of vector fields. -/
theorem cotangentEval_sub (U V : Π x : M, TangentSpace I x) :
    cotangentEval (U - V) = cotangentEval U - cotangentEval V := by
  funext z
  simp

/-- Fiberwise covector evaluation commutes with real scalar multiplication of the vector field. -/
theorem cotangentEval_smul (c : ℝ) (V : Π x : M, TangentSpace I x) :
    cotangentEval (c • V) = c • cotangentEval V := by
  funext z
  simp

/-- A real-valued function `F` on the cotangent bundle `T*M` is **fiberwise linear** if on every
cotangent fiber over `x : M`, the map `p ↦ F ⟨x, p⟩` is `ℝ`-linear. -/
def IsFiberwiseLinear (F : CotangentBundle I M → ℝ) : Prop :=
  (∀ (x : M) (p q : TangentSpace I x →L[ℝ] ℝ), F ⟨x, p + q⟩ = F ⟨x, p⟩ + F ⟨x, q⟩) ∧
    ∀ (x : M) (c : ℝ) (p : TangentSpace I x →L[ℝ] ℝ), F ⟨x, c • p⟩ = c * F ⟨x, p⟩

/-- Unfolding characterization of `IsFiberwiseLinear`. -/
theorem isFiberwiseLinear_def (F : CotangentBundle I M → ℝ) :
    IsFiberwiseLinear F =
      ((∀ (x : M) (p q : TangentSpace I x →L[ℝ] ℝ), F ⟨x, p + q⟩ = F ⟨x, p⟩ + F ⟨x, q⟩) ∧
        ∀ (x : M) (c : ℝ) (p : TangentSpace I x →L[ℝ] ℝ), F ⟨x, c • p⟩ = c * F ⟨x, p⟩) := by
  rfl

theorem isFiberwiseLinear_iff {F : CotangentBundle I M → ℝ} :
    IsFiberwiseLinear F ↔
      (∀ (x : M) (p q : TangentSpace I x →L[ℝ] ℝ), F ⟨x, p + q⟩ = F ⟨x, p⟩ + F ⟨x, q⟩) ∧
        ∀ (x : M) (c : ℝ) (p : TangentSpace I x →L[ℝ] ℝ), F ⟨x, c • p⟩ = c * F ⟨x, p⟩ := by
  rfl

namespace IsFiberwiseLinear

/-- A fiberwise linear function is additive on each cotangent fiber. -/
theorem map_add {F : CotangentBundle I M → ℝ} (hF : IsFiberwiseLinear F) (x : M)
    (p q : TangentSpace I x →L[ℝ] ℝ) :
    F ⟨x, p + q⟩ = F ⟨x, p⟩ + F ⟨x, q⟩ :=
  hF.1 x p q

/-- A fiberwise linear function is homogeneous on each cotangent fiber. -/
theorem map_smul {F : CotangentBundle I M → ℝ} (hF : IsFiberwiseLinear F) (x : M) (c : ℝ)
    (p : TangentSpace I x →L[ℝ] ℝ) :
    F ⟨x, c • p⟩ = c * F ⟨x, p⟩ :=
  hF.2 x c p

/-- A fiberwise linear function vanishes along the zero section of `T*M`. -/
theorem map_zero {F : CotangentBundle I M → ℝ} (hF : IsFiberwiseLinear F) (x : M) :
    F ⟨x, 0⟩ = 0 := by
  have h := hF.map_smul x 0 0
  simpa using h

/-- A fiberwise linear function commutes with negation on each cotangent fiber. -/
theorem map_neg {F : CotangentBundle I M → ℝ} (hF : IsFiberwiseLinear F) (x : M)
    (p : TangentSpace I x →L[ℝ] ℝ) :
    F ⟨x, -p⟩ = -F ⟨x, p⟩ := by
  have h := hF.map_smul x (-1) p
  simpa using h

/-- Restricting a fiberwise linear function `F` to the cotangent fiber over `x` as an `ℝ`-linear
functional. -/
def toLinearMap {F : CotangentBundle I M → ℝ} (hF : IsFiberwiseLinear F) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun p := F ⟨x, p⟩
  map_add' := hF.map_add x
  map_smul' c p := by
    rw [RingHom.id_apply, smul_eq_mul]
    exact hF.map_smul x c p

@[simp]
theorem toLinearMap_apply {F : CotangentBundle I M → ℝ} (hF : IsFiberwiseLinear F) (x : M)
    (p : TangentSpace I x →L[ℝ] ℝ) :
    hF.toLinearMap x p = F ⟨x, p⟩ := by
  rfl

/-- Sums of fiberwise linear functions are fiberwise linear. -/
theorem add {F G : CotangentBundle I M → ℝ} (hF : IsFiberwiseLinear F)
    (hG : IsFiberwiseLinear G) :
    IsFiberwiseLinear (F + G) :=
  ⟨fun x p q ↦ by simp only [Pi.add_apply, hF.map_add, hG.map_add]; ring,
    fun x c p ↦ by simp only [Pi.add_apply, hF.map_smul, hG.map_smul]; ring⟩

/-- Negations of fiberwise linear functions are fiberwise linear. -/
theorem neg {F : CotangentBundle I M → ℝ} (hF : IsFiberwiseLinear F) :
    IsFiberwiseLinear (-F) :=
  ⟨fun x p q ↦ by simp only [Pi.neg_apply, hF.map_add]; ring,
    fun x c p ↦ by simp only [Pi.neg_apply, hF.map_smul]; ring⟩

/-- Differences of fiberwise linear functions are fiberwise linear. -/
theorem sub {F G : CotangentBundle I M → ℝ} (hF : IsFiberwiseLinear F)
    (hG : IsFiberwiseLinear G) :
    IsFiberwiseLinear (F - G) := by
  rw [sub_eq_add_neg]
  exact hF.add hG.neg

/-- Scalar multiples of fiberwise linear functions are fiberwise linear. -/
theorem smul {F : CotangentBundle I M → ℝ} (c : ℝ) (hF : IsFiberwiseLinear F) :
    IsFiberwiseLinear (c • F) :=
  ⟨fun x p q ↦ by simp only [Pi.smul_apply, smul_eq_mul, hF.map_add]; ring,
    fun x a p ↦ by simp only [Pi.smul_apply, smul_eq_mul, hF.map_smul]; ring⟩

end IsFiberwiseLinear

/-- The zero function on `T*M` is fiberwise linear. -/
@[simp]
theorem isFiberwiseLinear_zero : IsFiberwiseLinear (0 : CotangentBundle I M → ℝ) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- For every vector field `V` on `M`, `cotangentEval V` is fiberwise linear on `T*M`. -/
@[simp]
theorem isFiberwiseLinear_cotangentEval (V : Π x : M, TangentSpace I x) :
    IsFiberwiseLinear (cotangentEval V) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

end Algebraic

section RegularityAndUniqueness

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- If `V` is a `C^n` vector field on a `C¹` manifold `M`, then `cotangentEval V` is a `C^n`
real-valued function on `CotangentBundle I M`. -/
theorem contMDiff_cotangentEval {n : WithTop ℕ∞} {V : Π x : M, TangentSpace I x}
    (hV : ContMDiff I I.tangent n (fun x ↦ (⟨x, V x⟩ : TangentBundle I M))) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) n (cotangentEval V) := by
  have hid : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun z : CotangentBundle I M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x) z.proj z.2) :=
    contMDiff_id
  have hpair := ContMDiff.clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) hid
    (hV.comp (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)))
  intro z
  exact (contMDiffAt_totalSpace_iff.1 (hpair z)).2

/-- **Uniqueness of the representing vector field**: fiberwise covector evaluation is injective on
vector fields, because continuous linear functionals separate points of the model normed space `E`
by Hahn–Banach. -/
theorem cotangentEval_injective :
    Function.Injective (cotangentEval (I := I) (M := M)) := by
  intro U V hUV
  funext x
  let e := (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)
  refine e.injective (sub_eq_zero.1 ?_)
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
  have hp := congr_fun hUV ⟨x, φ.comp e.toContinuousLinearMap⟩
  simp only [cotangentEval_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] at hp
  rw [map_sub, hp, sub_self]

/-- Two vector fields with the same fiberwise evaluation on `T*M` are equal. -/
theorem eq_of_cotangentEval_eq {U V : Π x : M, TangentSpace I x}
    (h : cotangentEval U = cotangentEval V) : U = V :=
  cotangentEval_injective h

end RegularityAndUniqueness

section Bijection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section FiniteDimensional

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **Existence and uniqueness of representing vector fields**: on a finite-dimensional smooth
manifold `M`, every smooth fiberwise linear function `F` on `CotangentBundle I M` has the form
`cotangentEval V` for a unique smooth vector field `V`. -/
theorem existsUnique_cotangentEval_eq {F : CotangentBundle I M → ℝ}
    (hF_smooth : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ F)
    (hF_lin : IsFiberwiseLinear F) :
    ∃! V : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯, cotangentEval V = F := by
  let Φ : Π x : M, StrongDual ℝ (StrongDual ℝ (TangentSpace I x)) := fun x ↦
    { toLinearMap := hF_lin.toLinearMap x
      cont := hF_smooth.continuous.comp
        (FiberBundle.continuous_totalSpaceMk (E →L[ℝ] ℝ)
          (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) }
  have hΦ_total : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ)) ∞
      (fun z : CotangentBundle I M ↦
        TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) z.proj (Φ z.proj z.2)) := fun z ↦
    contMDiffAt_totalSpace_iff.2
      ⟨Bundle.contMDiffAt_proj (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ), hF_smooth z⟩
  have hΦ_smooth : ContMDiff I (I.prod 𝓘(ℝ, StrongDual ℝ (StrongDual ℝ E))) ∞
      (fun x : M ↦ TotalSpace.mk' (StrongDual ℝ (StrongDual ℝ E))
        (E := fun y : M ↦ (TangentSpace I y →L[ℝ] ℝ) →L[ℝ] Bundle.Trivial M ℝ y) x (Φ x)) :=
    (TauCeti.contMDiff_hom_bundle_iff (F₁ := E →L[ℝ] ℝ) (F₂ := ℝ)
      (E₁ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) (E₂ := Bundle.Trivial M ℝ) Φ).2 hΦ_total
  let V_fn : Π x : M, TangentSpace I x :=
    fun x ↦ (TauCeti.bundleDoubleDualEquiv (F := E) (TangentSpace I) x).symm (Φ x)
  have hV_smooth : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, V_fn x⟩ : TangentBundle I M)) :=
    (TauCeti.contMDiff_bundleDoubleDualEquiv_symm (𝕜 := ℝ) (F := E) (I := I) (n := ∞)
      (TangentSpace I)).clm_bundle_apply hΦ_smooth
  let V : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := ⟨V_fn, hV_smooth⟩
  have hVF : cotangentEval V = F := by
    funext z
    exact TauCeti.apply_bundleDoubleDualEquiv_symm (TangentSpace I) z.proj (Φ z.proj) z.2
  refine ⟨V, hVF, fun W hWF ↦ ?_⟩
  exact DFunLike.coe_injective (cotangentEval_injective (hWF.trans hVF.symm))

/-- On a finite-dimensional smooth manifold `M`, a smooth function `F` on `CotangentBundle I M` is
fiberwise linear if and only if `F = cotangentEval V` for some smooth vector field `V`. -/
theorem isFiberwiseLinear_iff_exists_vectorField {F : CotangentBundle I M → ℝ}
    (hF : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ F) :
    IsFiberwiseLinear F ↔
      ∃ V : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯, cotangentEval V = F :=
  ⟨fun hlin ↦ (existsUnique_cotangentEval_eq hF hlin).exists,
    fun ⟨V, hV⟩ ↦ hV ▸ isFiberwiseLinear_cotangentEval V⟩

end FiniteDimensional

section ClosedManifold

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- **Existence and uniqueness of representing vector fields on a closed manifold**: without
assuming finite dimensionality of the model space `E` up front, every smooth fiberwise linear
function `F` on `CotangentBundle I M` has the form `cotangentEval V` for a unique smooth vector
field `V`. -/
theorem existsUnique_cotangentEval_eq_of_compactSpace {F : CotangentBundle I M → ℝ}
    (hF_smooth : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ F)
    (hF_lin : IsFiberwiseLinear F) :
    ∃! V : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯, cotangentEval V = F := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨0, funext fun z ↦ isEmptyElim z.proj, fun W _ ↦ ?_⟩
    exact ContMDiffSection.ext fun x ↦ isEmptyElim x
  have : FiniteDimensional ℝ E := Manifold.finiteDimensional_of_compact_boundaryless I M
  exact existsUnique_cotangentEval_eq hF_smooth hF_lin

/-- On a closed smooth manifold `M`, a smooth function `F` on `CotangentBundle I M` is fiberwise
linear if and only if `F = cotangentEval V` for some smooth vector field `V`. -/
theorem isFiberwiseLinear_iff_exists_vectorField_of_compactSpace {F : CotangentBundle I M → ℝ}
    (hF : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ F) :
    IsFiberwiseLinear F ↔
      ∃ V : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯, cotangentEval V = F :=
  ⟨fun hlin ↦ (existsUnique_cotangentEval_eq_of_compactSpace hF hlin).exists,
    fun ⟨V, hV⟩ ↦ hV ▸ isFiberwiseLinear_cotangentEval V⟩

end ClosedManifold

end Bijection

section PoissonBracket

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Coordinate expression of a vector field `W` in the preferred chart at `x`. -/
private def coordField (x : M) (W : Π y : M, TangentSpace I y) : E → E :=
  fun q ↦ VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm W (Set.range I) q

private lemma coordField_eq_trivializationAt {x : M} (W : Π y : M, TangentSpace I y) {q : E}
    (hq : q ∈ (extChartAt I x).target) :
    coordField x W q =
      (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ
        ((extChartAt I x).symm q) (W ((extChartAt I x).symm q)) := by
  let y := (extChartAt I x).symm q
  have hy : y ∈ (extChartAt I x).source := (extChartAt I x).map_target hq
  have hx : y ∈ (chartAt H x).source := by simpa [extChartAt_source] using hy
  have hinv :
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) (extChartAt I x y)).inverse =
        mfderiv I 𝓘(ℝ, E) (extChartAt I x) y :=
    ContinuousLinearMap.inverse_eq
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hy)
      (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hy)
  rw [(extChartAt I x).right_inv hq] at hinv
  have htriv := TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hx
  have happly := DFunLike.congr_fun hinv (W y)
  change coordField x W q = mfderiv I 𝓘(ℝ, E) (extChartAt I x) y (W y) at happly
  rw [happly, ← htriv]
  rfl

/-- Candidate Hamiltonian vector of `cotangentEval W` at `z` in the preferred chart at `z`. -/
private def cotangentHamVec (z : CotangentBundle I M) (W : Π y : M, TangentSpace I y) :
    TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z :=
  (coordField z.proj W (extChartAt I z.proj z.proj),
    -(extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z z).2.comp
      (fderiv ℝ (coordField z.proj W) (extChartAt I z.proj z.proj)))

variable [I.Boundaryless]

private lemma cotangentEval_comp_extChartAt_symm_eventuallyEq (z : CotangentBundle I M)
    (W : Π y : M, TangentSpace I y) :
    (cotangentEval W ∘ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z).symm)
      =ᶠ[𝓝 (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z z)]
        fun w : E × (E →L[ℝ] ℝ) ↦ w.2 (coordField z.proj W w.1) := by
  have hrange : Set.range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) = Set.univ := by
    rw [ModelWithCorners.range_prod, I.range_eq_univ, ModelWithCorners.range_eq_univ,
      Set.univ_prod_univ]
  have hmem : (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z).target ∈
      𝓝 (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z z) := by
    have h := extChartAt_target_mem_nhdsWithin (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z
    rwa [hrange, nhdsWithin_univ] at h
  filter_upwards [hmem] with w hw
  have hq : w.1 ∈ (extChartAt I z.proj).target := Bundle.fst_mem_extChartAt_target z hw
  rw [Function.comp_apply, extChartAt_symm_apply z w.2 hq, cotangentEval_apply]
  change w.2 ((trivializationAt E (TangentSpace I) z.proj).continuousLinearMapAt ℝ
    ((extChartAt I z.proj).symm w.1) (W ((extChartAt I z.proj).symm w.1))) =
    w.2 (coordField z.proj W w.1)
  rw [coordField_eq_trivializationAt W hq]

private lemma mvfderiv_cotangentEval_apply [CompleteSpace E] (z : CotangentBundle I M)
    {W : Π y : M, TangentSpace I y}
    (hW : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, W y⟩ : TangentBundle I M)) z.proj)
    (δ : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (cotangentEval W) z δ =
      (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z z).2
        (fderiv ℝ (coordField z.proj W) (extChartAt I z.proj z.proj) δ.1) +
        δ.2 (coordField z.proj W (extChartAt I z.proj z.proj)) := by
  have hJ : (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).Boundaryless := ⟨by
    rw [ModelWithCorners.range_prod, I.range_eq_univ, ModelWithCorners.range_eq_univ,
      Set.univ_prod_univ]⟩
  have hw₀_fst : (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z z).1 = extChartAt I z.proj z.proj :=
    congrArg Prod.fst (extChartAt_apply z z)
  have hu : DifferentiableAt ℝ (coordField z.proj W)
      (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z z).1 := by
    have h1 : DifferentiableWithinAt ℝ (coordField z.proj W)
        ((extChartAt I z.proj).symm ⁻¹' Set.univ ∩ Set.range I) (extChartAt I z.proj z.proj) :=
      (hW.mdifferentiableWithinAt (s := Set.univ))
        |>.differentiableWithinAt_mpullbackWithin_vectorField
    rw [Set.preimage_univ, Set.univ_inter, I.range_eq_univ, differentiableWithinAt_univ] at h1
    rwa [hw₀_fst]
  let w₀ := extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z z
  have hg : HasFDerivAt (fun w : E × (E →L[ℝ] ℝ) ↦ w.2 (coordField z.proj W w.1))
      (w₀.2.comp ((fderiv ℝ (coordField z.proj W) w₀.1).comp
          (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))) +
        (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).flip (coordField z.proj W w₀.1)) w₀ :=
    hasFDerivAt_snd.clm_apply (hu.hasFDerivAt.comp w₀ hasFDerivAt_fst)
  rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm,
    (cotangentEval_comp_extChartAt_symm_eventuallyEq z W).fderiv_eq, hg.fderiv]
  let δ' : E × (E →L[ℝ] ℝ) := δ
  change (w₀.2.comp ((fderiv ℝ (coordField z.proj W) w₀.1).comp
      (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))) +
    (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).flip (coordField z.proj W w₀.1)) δ' =
    w₀.2 (fderiv ℝ (coordField z.proj W) (extChartAt I z.proj z.proj) δ'.1) +
      δ'.2 (coordField z.proj W (extChartAt I z.proj z.proj))
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd']
  dsimp only [w₀]
  rw [hw₀_fst]

private lemma hamiltonianVectorField_cotangentEval_apply [FiniteDimensional ℝ E]
    (z : CotangentBundle I M) {W : Π y : M, TangentSpace I y}
    (hW : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, W y⟩ : TangentBundle I M)) z.proj) :
    (symplecticForm I M).hamiltonianVectorField (cotangentEval W) z =
      cotangentHamVec z W := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hnondeg := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  refine (hnondeg.isInvertible_flat z).injective (ContinuousLinearMap.ext fun δ ↦ ?_)
  have hω : SmoothBundleForm.eval₂ (symplecticForm I M) z (cotangentHamVec z W) δ =
      δ.2 (cotangentHamVec z W).1 - (cotangentHamVec z W).2 δ.1 :=
    (eval₂_symplecticForm z (cotangentHamVec z W) δ).trans
      (strongDualCotangentSymplecticForm_apply _ _)
  rw [hnondeg.flat_hamiltonianVectorField, SmoothTwoForm.flat_apply, hω,
    mvfderiv_cotangentEval_apply z hW δ]
  have h1 : (cotangentHamVec z W).1 = coordField z.proj W (extChartAt I z.proj z.proj) := rfl
  have h2 : (cotangentHamVec z W).2 =
      -(extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z z).2.comp
        (fderiv ℝ (coordField z.proj W) (extChartAt I z.proj z.proj)) := rfl
  rw [h1, h2, neg_apply, ContinuousLinearMap.comp_apply]
  ring

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **Pointwise Poisson bracket of fiberwise linear functions**: on a finite-dimensional
boundaryless smooth manifold `M`, if vector fields `U` and `V` are differentiable at `z.proj`, then
`{ℓ_U, ℓ_V}(z) = -ℓ_{[U, V]}(z)` for the canonical symplectic form `ω = -dλ` on `T*M`. -/
theorem poissonBracket_cotangentEval_apply (z : CotangentBundle I M)
    {U V : Π y : M, TangentSpace I y}
    (hU : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, U y⟩ : TangentBundle I M)) z.proj)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) z.proj) :
    (symplecticForm I M).poissonBracket (cotangentEval U) (cotangentEval V) z =
      -cotangentEval (VectorField.mlieBracket I U V) z := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hnondeg := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  let x := z.proj
  let q₀ := extChartAt I x x
  let p₀ := (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z z).2
  rw [hnondeg.poissonBracket_eq_mvfderiv, hamiltonianVectorField_cotangentEval_apply z hV,
    mvfderiv_cotangentEval_apply z hU]
  have hbr := VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm U V Set.univ x
  rw [Set.preimage_univ, Set.univ_inter, VectorField.mlieBracketWithin_univ] at hbr
  have hbr' : VectorField.lieBracketWithin ℝ (coordField x U) (coordField x V) (Set.range I) q₀ =
      (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x
        (VectorField.mlieBracket I U V x) := by
    rw [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
    exact hbr
  rw [VectorField.lieBracketWithin, I.range_eq_univ, fderivWithin_univ, fderivWithin_univ] at hbr'
  have hp₀_lie :
      p₀ ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x
        (VectorField.mlieBracket I U V x)) =
      cotangentEval (VectorField.mlieBracket I U V) z := by
    have hp₀_def : p₀ = z.2 ∘L (trivializationAt E (TangentSpace I) x).symmL ℝ x :=
      congrArg Prod.snd (extChartAt_apply z z)
    rw [hp₀_def, ContinuousLinearMap.comp_apply,
      (trivializationAt E (TangentSpace I) x).symmL_continuousLinearMapAt
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x),
      cotangentEval_apply]
  have h1 : (cotangentHamVec z V).1 = coordField x V q₀ := rfl
  have h2 : (cotangentHamVec z V).2 = -(p₀.comp (fderiv ℝ (coordField x V) q₀)) := rfl
  rw [h1, h2, neg_apply, ContinuousLinearMap.comp_apply]
  change p₀ (fderiv ℝ (coordField x U) q₀ (coordField x V q₀)) +
    -p₀ (fderiv ℝ (coordField x V) q₀ (coordField x U q₀)) =
    -cotangentEval (VectorField.mlieBracket I U V) z
  rw [← hp₀_lie, ← hbr', map_sub]
  ring

/-- **Poisson bracket of fiberwise linear functions**: on a finite-dimensional boundaryless smooth
manifold `M`, for smooth vector fields `U` and `V`, `{ℓ_U, ℓ_V} = -ℓ_{[U, V]}` with respect to the
canonical symplectic form `ω = -dλ` on `CotangentBundle I M`. -/
theorem poissonBracket_cotangentEval
    (U V : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    (symplecticForm I M).poissonBracket (cotangentEval U) (cotangentEval V) =
      -cotangentEval (VectorField.mlieBracket I U V) :=
  funext fun z ↦ poissonBracket_cotangentEval_apply z
    (U.contMDiff.mdifferentiableAt (by simp))
    (V.contMDiff.mdifferentiableAt (by simp))

/-- **Swapped Poisson bracket representation of a Lie bracket**: on a finite-dimensional
boundaryless smooth manifold `M`, for smooth vector fields `U` and `V`,
`ℓ_{[U, V]} = {ℓ_V, ℓ_U}`. -/
theorem cotangentEval_mlieBracket_eq_poissonBracket
    (U V : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    cotangentEval (VectorField.mlieBracket I U V) =
      (symplecticForm I M).poissonBracket (cotangentEval V) (cotangentEval U) := by
  funext z
  rw [← (symplecticForm I M).neg_poissonBracket, poissonBracket_cotangentEval, Pi.neg_apply,
    neg_neg]

end FiniteDimensional

section ClosedManifold

variable [T2Space M] [CompactSpace M]

/-- **Poisson bracket of fiberwise linear functions on a closed manifold**: without assuming finite
dimensionality of `E` up front, `{ℓ_U, ℓ_V} = -ℓ_{[U, V]}` for smooth vector fields `U` and `V` on
a closed smooth manifold `M`. -/
theorem poissonBracket_cotangentEval_of_compactSpace
    (U V : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    (symplecticForm I M).poissonBracket (cotangentEval U) (cotangentEval V) =
      -cotangentEval (VectorField.mlieBracket I U V) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact funext fun z ↦ isEmptyElim z.proj
  have : FiniteDimensional ℝ E := Manifold.finiteDimensional_of_compact_boundaryless I M
  exact poissonBracket_cotangentEval U V

/-- **Swapped Poisson bracket representation on a closed manifold**: without assuming finite
dimensionality of `E` up front, `ℓ_{[U, V]} = {ℓ_V, ℓ_U}` for smooth vector fields `U` and `V` on a
closed smooth manifold `M`. -/
theorem cotangentEval_mlieBracket_eq_poissonBracket_of_compactSpace
    (U V : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    cotangentEval (VectorField.mlieBracket I U V) =
      (symplecticForm I M).poissonBracket (cotangentEval V) (cotangentEval U) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact funext fun z ↦ isEmptyElim z.proj
  have : FiniteDimensional ℝ E := Manifold.finiteDimensional_of_compact_boundaryless I M
  exact cotangentEval_mlieBracket_eq_poissonBracket U V

end ClosedManifold

end PoissonBracket

end Cotangent

end Papers.arxiv_2609_05958
