module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Anju, P. G. Romeo, "Cross-connections of
   the normed algebra of finite rank bounded operators on a Hilbert space", arXiv:2606.17796,
   https://arxiv.org/abs/2606.17796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17796.FinDimSubspaces
public import Papers.arxiv_2606_17796.BoundedNormalDual
public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_4.Approximation
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-! # Compact Operators, Proper Subspace Cones $\mathscr{P}(H)$, and $F\mathscr{P}(H)$
Sound definitions and theorems of Section 4 (`sn-article.tex:350–387`) of Anju–Romeo
(`arXiv:2606.17796`), including the normed-algebra isomorphism $\phi : B\mathscr{F}(H) \cong
F\mathscr{P}(H)$ (`boundedConeToFiniteRankProperConeNonUnitalAlgEquiv`) and the sharp point-spectrum
ONB theorem (`Refutations.lean` handles lines 352, 367–369, `σ(T)` in 371–373, and `K(H)` closure
at 385–387). -/

public section
namespace Papers.arxiv_2606_17796
open CategoryTheory Semigroup

attribute [local instance] FinDimSubspaceCat.finiteDimensional
/-! ### 1. Category $\mathscr{P}(H)$ of Proper Subspaces -/
/-- Objects of $\mathscr{P}(H)$: proper $\mathbf{K}$-subspaces of $H$. -/
@[ext] structure ProperSubspaceCat (𝕜 H : Type*) [DivisionRing 𝕜] [AddCommGroup H]
    [Module 𝕜 H] where
  /-- Underlying $\mathbf{K}$-submodule of $H$. -/
  toSubmodule : Submodule 𝕜 H
  ne_top : toSubmodule ≠ ⊤
namespace ProperSubspaceCat
section CategoryAndSubobjects
variable {𝕜 H : Type*} [DivisionRing 𝕜] [AddCommGroup H] [Module 𝕜 H]
instance instCategory : Category (ProperSubspaceCat 𝕜 H) :=
  { Hom := fun M N ↦ M.toSubmodule →ₗ[𝕜] N.toSubmodule,
    id := fun _ ↦ LinearMap.id, comp := fun f g ↦ g.comp f }
/-- Underlying $\mathbf{K}$-linear map of a morphism in $\mathscr{P}(H)$. -/
abbrev hom {M N : ProperSubspaceCat 𝕜 H} (f : M ⟶ N) : M.toSubmodule →ₗ[𝕜] N.toSubmodule := f
/-- Construct a morphism in $\mathscr{P}(H)$ from a $\mathbf{K}$-linear map. -/
abbrev mkHom {M N : ProperSubspaceCat 𝕜 H} (f : M.toSubmodule →ₗ[𝕜] N.toSubmodule) : M ⟶ N := f
@[simp, grind =] theorem id_apply (M : ProperSubspaceCat 𝕜 H) (x : M.toSubmodule) :
    hom (𝟙 M : M ⟶ M) x = x := rfl
@[simp, grind =] theorem comp_apply {L M N : ProperSubspaceCat 𝕜 H} (f : L ⟶ M) (g : M ⟶ N)
    (x : L.toSubmodule) : hom (f ≫ g) x = hom g (hom f x) := rfl
theorem hom_ext {M N : ProperSubspaceCat 𝕜 H} {f g : M ⟶ N}
    (h : ∀ x : M.toSubmodule, hom f x = hom g x) : f = g := LinearMap.ext h
@[simp] theorem eqToHom_apply_coe {M N : ProperSubspaceCat 𝕜 H} (h : M = N)
    (x : M.toSubmodule) : (hom (eqToHom h : M ⟶ N) x : H) = (x : H) := by subst h; rfl
instance instSubobjectCategory : SubobjectCategory (ProperSubspaceCat 𝕜 H) :=
  { subLE := fun M N ↦ M.toSubmodule ≤ N.toSubmodule, subLE_refl := fun _ ↦ le_rfl,
    subLE_trans := fun h₁ h₂ ↦ h₁.trans h₂,
    subLE_antisymm := fun h₁ h₂ ↦ ProperSubspaceCat.ext (le_antisymm h₁ h₂),
    incl := fun h ↦ Submodule.inclusion h, incl_refl := fun _ ↦ hom_ext fun _ ↦ rfl,
    incl_comp := fun _ _ ↦ hom_ext fun _ ↦ rfl,
    mono_incl := fun {_ N} _ ↦ ⟨fun {P} _ _ hEq ↦ hom_ext fun x ↦
      Subtype.ext (congrArg (fun φ : P ⟶ N ↦ (hom φ x : H)) hEq)⟩,
    incl_of_comp := fun {L M _} _ _ k hEq ↦ ⟨fun x hx ↦ by
      have hk := congrArg (fun φ : L ⟶ M ↦ (hom φ ⟨x, hx⟩ : H)) hEq
      change (hom k ⟨x, hx⟩ : H) = x at hk; rw [← hk]; exact (hom k ⟨x, hx⟩).2,
      hom_ext fun x ↦ Subtype.ext (congrArg (fun φ : L ⟶ M ↦ (hom φ x : H)) hEq)⟩ }
@[simp, grind =] theorem subLE_iff {M N : ProperSubspaceCat 𝕜 H} :
    subLE M N ↔ M.toSubmodule ≤ N.toSubmodule := Iff.rfl
@[simp, grind =] theorem incl_apply_coe {M N : ProperSubspaceCat 𝕜 H} (h : subLE M N)
    (x : M.toSubmodule) : (hom (incl h : M ⟶ N) x : H) = (x : H) := rfl
theorem epi_of_surjective {M N : ProperSubspaceCat 𝕜 H} {f : M ⟶ N}
    (hf : Function.Surjective (hom f)) : Epi f :=
  ⟨fun _ _ h ↦ hom_ext fun y ↦ let ⟨x, hx⟩ := hf y; hx ▸ congrArg (fun φ ↦ hom φ x) h⟩
/-- Construct an isomorphism in $\mathscr{P}(H)$ from a bijective morphism. -/
noncomputable def isoOfBijective {M N : ProperSubspaceCat 𝕜 H} {f : M ⟶ N}
    (hf : Function.Bijective (hom f)) : M ≅ N := let e := LinearEquiv.ofBijective (hom f) hf
  ⟨f, mkHom e.symm.toLinearMap, hom_ext e.left_inv, hom_ext e.right_inv⟩
end CategoryAndSubobjects
section NormalInstance
variable {𝕜 H : Type*} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H]
private noncomputable def mapSubmoduleEquiv (A : Submodule 𝕜 H) (S : Submodule 𝕜 A) :
    S ≃ₗ[𝕜] Submodule.map A.subtype S := LinearEquiv.ofBijective
  ((A.subtype.domRestrict S).codRestrict (Submodule.map A.subtype S) fun m ↦ ⟨m.1, m.2, rfl⟩)
  ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ (z.1 : H)) h)),
    fun ⟨_, ⟨m, hm, hm_eq⟩⟩ ↦ ⟨⟨m, hm⟩, Subtype.ext hm_eq⟩⟩
/-- $\mathscr{P}(H)$ is a normal category via algebraic complements. -/
noncomputable instance instNormalCategory : NormalCategory (ProperSubspaceCat 𝕜 H) where
  toSubobjectCategory := instSubobjectCategory
  split_incl {M N} _ := by obtain ⟨K, hK⟩ := Submodule.exists_isCompl M.toSubmodule; exact
    ⟨mkHom ((M.toSubmodule.projectionOnto K hK).comp N.toSubmodule.subtype),
      hom_ext (M.toSubmodule.projectionOnto_apply_left hK)⟩
  has_normal_fac {M N} f := by
    let f' := hom f; obtain ⟨eSub, heSub⟩ := Submodule.exists_isCompl (LinearMap.ker f')
    have he_le : Submodule.map M.toSubmodule.subtype eSub ≤ M.toSubmodule :=
      fun _ ⟨m, _, hm⟩ ↦ hm ▸ m.2
    have hd_le : Submodule.map N.toSubmodule.subtype (LinearMap.range f') ≤ N.toSubmodule :=
      fun _ ⟨n, _, hn⟩ ↦ hn ▸ n.2
    let e : ProperSubspaceCat 𝕜 H := ⟨_, fun h ↦ M.ne_top (top_unique (h ▸ he_le))⟩
    let d : ProperSubspaceCat 𝕜 H := ⟨_, fun h ↦ N.ne_top (top_unique (h ▸ hd_le))⟩
    let eEq := mapSubmoduleEquiv M.toSubmodule eSub
    let dEq := mapSubmoduleEquiv N.toSubmodule (LinearMap.range f')
    let proj := eSub.projectionOnto (LinearMap.ker f') heSub.symm
    have hfm : ∀ m, f' (proj m : M.toSubmodule) = f' m := fun m ↦ (sub_eq_zero.mp ((f'.map_sub
      m _).symm.trans (LinearMap.mem_ker.mp (Submodule.sub_projection_mem heSub.symm m)))).symm
    let u : e ⟶ d := mkHom (dEq.toLinearMap.comp
      (f'.rangeRestrict.comp (eSub.subtype.comp eEq.symm.toLinearMap)))
    let uIso := isoOfBijective (f := u) ⟨fun x₁ x₂ h ↦ eEq.symm.injective (Subtype.ext
      (sub_eq_zero.mp ((Submodule.mem_bot 𝕜).mp (heSub.disjoint.eq_bot ▸ ⟨LinearMap.mem_ker.mpr
        ((f'.map_sub _ _).trans (sub_eq_zero.mpr (Subtype.ext (congrArg
          (fun w : d.toSubmodule ↦ (w : H)) h)))),
        eSub.sub_mem (eEq.symm x₁).2 (eEq.symm x₂).2⟩)))), fun y ↦ by
      obtain ⟨m, hm⟩ := (dEq.symm y).2; refine ⟨eEq (proj m), dEq.symm.injective (Subtype.ext ?_)⟩
      change (dEq.symm (dEq (f'.rangeRestrict (eEq.symm (eEq (proj m))).1))).1 = (dEq.symm y).1
      rw [dEq.symm_apply_apply]; change f' (eEq.symm (eEq (proj m))).1 = (dEq.symm y).1
      rw [eEq.symm_apply_apply, hfm m]; exact hm⟩
    refine ⟨e, d, mkHom (eEq.toLinearMap.comp proj), u, hd_le, ⟨he_le, hom_ext fun y ↦ ?_⟩,
      ⟨⟨uIso.inv, uIso.hom_inv_id, uIso.inv_hom_id⟩⟩, hom_ext fun m ↦ Subtype.ext ?_⟩
    · obtain ⟨m, hm, hm_eq⟩ := y.2; refine Subtype.ext ?_
      change (eEq (proj ⟨y.1, he_le y.2⟩) : H) = (y : H)
      rw [show (⟨y.1, he_le y.2⟩ : M.toSubmodule) = m from Subtype.ext hm_eq.symm,
        eSub.projectionOnto_apply_left heSub.symm ⟨m, hm⟩]; exact hm_eq
    · change (f' m : H) = (f' (eEq.symm (eEq (proj m))).1 : H)
      rw [eEq.symm_apply_apply]; exact congrArg Subtype.val (hfm m).symm
  exists_idempotent_cone M := by
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl M.toSubmodule
    have hp : mkHom ((M.toSubmodule.projectionOnto K hK).comp M.toSubmodule.subtype) = 𝟙 M :=
      hom_ext (M.toSubmodule.projectionOnto_apply_left hK)
    exact ⟨⟨M, fun N ↦ mkHom ((M.toSubmodule.projectionOnto K hK).comp N.toSubmodule.subtype),
      fun _ ↦ hom_ext fun _ ↦ rfl, ⟨M, by rw [hp]; infer_instance⟩⟩, rfl, hp⟩
end NormalInstance
end ProperSubspaceCat

/-! ### 2. Operator Cones in $\mathscr{P}(H)$ and Finite-Dimensional Spectrum -/
section GeneralField
variable {𝕜 H : Type*} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H]
/-- Predicate expressing that `T : H →ₗ[𝕜] H` induces a normal cone in $\mathscr{P}(H)$. -/
def IsOperatorCone (T : H →ₗ[𝕜] H) : Prop :=
  ∃ δ : Cone (ProperSubspaceCat 𝕜 H), LinearMap.range T ≤ δ.vertex.toSubmodule ∧
    ∀ (M : ProperSubspaceCat 𝕜 H) (x : M.toSubmodule),
      (ProperSubspaceCat.hom (δ.app M) x : H) = T x
theorem isOperatorCone_def (T : H →ₗ[𝕜] H) : IsOperatorCone T =
    (∃ δ : Cone (ProperSubspaceCat 𝕜 H), LinearMap.range T ≤ δ.vertex.toSubmodule ∧
      ∀ (M : ProperSubspaceCat 𝕜 H) (x : M.toSubmodule),
        (ProperSubspaceCat.hom (δ.app M) x : H) = T x) := by rfl
/-- Normal cone $\delta^T$ in $\mathscr{P}(H)$ when `range T ≠ ⊤` and `ker T ≠ ⊥`. -/
noncomputable def coneOfProperOp {T : H →ₗ[𝕜] H} (hrng : LinearMap.range T ≠ ⊤)
    (hker : LinearMap.ker T ≠ ⊥) : Cone (ProperSubspaceCat 𝕜 H) where
  vertex := ⟨LinearMap.range T, hrng⟩
  app M := ProperSubspaceCat.mkHom (T.rangeRestrict.comp M.toSubmodule.subtype)
  naturality' _ := ProperSubspaceCat.hom_ext fun _ ↦ rfl
  exists_isIso' := by
    obtain ⟨Msub, hMc⟩ := Submodule.exists_isCompl (LinearMap.ker T)
    have hMne : Msub ≠ ⊤ := fun ht ↦ hker (by simpa [ht] using hMc.disjoint.eq_bot)
    let uIso := ProperSubspaceCat.isoOfBijective (f := (ProperSubspaceCat.mkHom
      (T.rangeRestrict.comp Msub.subtype) : (⟨Msub, hMne⟩ : ProperSubspaceCat 𝕜 H) ⟶ ⟨_, hrng⟩))
      ⟨fun x₁ x₂ hEq ↦ Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot 𝕜).mp
        (hMc.disjoint.eq_bot ▸ ⟨LinearMap.mem_ker.mpr ((T.map_sub x₁.1 x₂.1).trans
          (sub_eq_zero.mpr (congrArg Subtype.val hEq))), Msub.sub_mem x₁.2 x₂.2⟩))),
      fun ⟨_, z, rfl⟩ ↦ let ⟨u, v, huv, _⟩ := Submodule.existsUnique_add_of_isCompl hMc z
        ⟨v, Subtype.ext (by change T (v : H) = T z; rw [← huv, map_add,
          LinearMap.mem_ker.mp u.2, zero_add])⟩⟩
    exact ⟨⟨Msub, hMne⟩, ⟨⟨uIso.inv, uIso.hom_inv_id, uIso.inv_hom_id⟩⟩⟩
@[simp, grind =] theorem coneOfProperOp_vertex {T : H →ₗ[𝕜] H} (hrng : LinearMap.range T ≠ ⊤)
    (hker : LinearMap.ker T ≠ ⊥) :
    (coneOfProperOp hrng hker).vertex = ⟨LinearMap.range T, hrng⟩ := by rfl
@[simp, grind =] theorem coneOfProperOp_app_apply_coe {T : H →ₗ[𝕜] H}
    (hrng : LinearMap.range T ≠ ⊤) (hker : LinearMap.ker T ≠ ⊥)
    (M : ProperSubspaceCat 𝕜 H) (x : M.toSubmodule) :
    (ProperSubspaceCat.hom ((coneOfProperOp hrng hker).app M) x : H) = T x := by rfl
theorem cone_vertex_eq_range_of_isOperatorCone {T : H →ₗ[𝕜] H} {δ : Cone (ProperSubspaceCat 𝕜 H)}
    (hle : LinearMap.range T ≤ δ.vertex.toSubmodule)
    (hδ : ∀ (M : ProperSubspaceCat 𝕜 H) (x : M.toSubmodule),
      (ProperSubspaceCat.hom (δ.app M) x : H) = T x) :
    δ.vertex.toSubmodule = LinearMap.range T := by
  refine le_antisymm ?_ hle; obtain ⟨M, hIso⟩ := δ.exists_isIso; let _ := hIso; intro y hy
  let x := ProperSubspaceCat.hom (inv (δ.app M)) ⟨y, hy⟩
  exact ⟨(x : H), (hδ M x).symm.trans (congrArg (fun φ : δ.vertex ⟶ δ.vertex ↦
    (ProperSubspaceCat.hom φ ⟨y, hy⟩ : H)) (IsIso.inv_hom_id (δ.app M)))⟩
@[simp, grind =] theorem isOperatorCone_iff {T : H →ₗ[𝕜] H} :
    IsOperatorCone T ↔ LinearMap.range T ≠ ⊤ ∧ LinearMap.ker T ≠ ⊥ := by
  refine ⟨fun ⟨δ, hle, hδ⟩ ↦ ⟨fun ht ↦ δ.vertex.ne_top (top_unique (ht ▸ hle)), ?_⟩,
    fun ⟨hr, hk⟩ ↦ ⟨coneOfProperOp hr hk, by rw [coneOfProperOp_vertex], fun M x ↦ by simp⟩⟩
  obtain ⟨M, hIso⟩ := δ.exists_isIso; let _ := hIso
  obtain ⟨x, hxM⟩ := not_forall.mp fun h ↦ M.ne_top (eq_top_iff.mpr fun z _ ↦ h z)
  let m := ProperSubspaceCat.hom (inv (δ.app M)) ⟨T x, hle ⟨x, rfl⟩⟩
  have hkm : x - (m : H) ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, ← hδ M m]; exact (congrArg (fun φ : δ.vertex ⟶
      δ.vertex ↦ (ProperSubspaceCat.hom φ ⟨T x, hle ⟨x, rfl⟩⟩ : H)) (IsIso.inv_hom_id _)).symm
  intro hbot; rw [hbot, Submodule.mem_bot, sub_eq_zero] at hkm; exact hxM (hkm ▸ m.2)
theorem isOperatorCone_iff_exists_cone_eqOn (hdim : ∀ x : H, Submodule.span 𝕜 {x} ≠ ⊤)
    {T : H →ₗ[𝕜] H} : IsOperatorCone T ↔ ∃ δ : Cone (ProperSubspaceCat 𝕜 H),
      ∀ (M : ProperSubspaceCat 𝕜 H) (x : M.toSubmodule),
        (ProperSubspaceCat.hom (δ.app M) x : H) = T x :=
  ⟨fun ⟨δ, _, hδ⟩ ↦ ⟨δ, hδ⟩, fun ⟨δ, hδ⟩ ↦ ⟨δ, fun _ ⟨x, hx⟩ ↦ hx ▸ by
    let M : ProperSubspaceCat 𝕜 H := ⟨Submodule.span 𝕜 {x}, hdim x⟩
    rw [← hδ M ⟨x, Submodule.mem_span_singleton_self x⟩]
    exact (ProperSubspaceCat.hom (δ.app M) ⟨x, Submodule.mem_span_singleton_self x⟩).2, hδ⟩⟩
theorem coneOfProperOp_injective {T₁ T₂ : H →ₗ[𝕜] H} (h1r : LinearMap.range T₁ ≠ ⊤)
    (h1k : LinearMap.ker T₁ ≠ ⊥) (h2r : LinearMap.range T₂ ≠ ⊤) (h2k : LinearMap.ker T₂ ≠ ⊥)
    (hEq : coneOfProperOp h1r h1k = coneOfProperOp h2r h2k) : T₁ = T₂ := by
  by_cases hspan : ∀ x : H, Submodule.span 𝕜 {x} ≠ ⊤
  · ext x; let M : ProperSubspaceCat 𝕜 H := ⟨Submodule.span 𝕜 {x}, hspan x⟩
    simpa [ProperSubspaceCat.comp_apply] using congrArg (fun φ : M ⟶ _ ↦
      (ProperSubspaceCat.hom φ ⟨x, Submodule.mem_span_singleton_self x⟩ : H))
      ((Cone.ext_iff.mp hEq).2 M)
  · push Not at hspan; obtain ⟨x₀, hx₀⟩ := hspan
    have hz : ∀ {T : H →ₗ[𝕜] H}, LinearMap.range T ≠ ⊤ → T = 0 := fun {T} hTr ↦ by
      have hm : ∀ z : H, ∃ c : 𝕜, c • x₀ = z :=
        fun z ↦ Submodule.mem_span_singleton.mp (hx₀ ▸ Submodule.mem_top : z ∈ _)
      obtain ⟨a, ha⟩ := hm (T x₀); by_cases ha0 : a = 0
      · ext y; obtain ⟨c, rfl⟩ := hm y; simp [map_smul, ← ha, ha0]
      · exact False.elim (hTr (eq_top_iff.mpr fun z _ ↦ let ⟨b, hb⟩ := hm z; ⟨(b * a⁻¹) • x₀,
          by rw [map_smul, ← ha, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one, hb]⟩))
    exact (hz h1r).trans (hz h2r).symm
theorem coneOfProperOp_mul {T₁ T₂ : H →ₗ[𝕜] H} (h1r : LinearMap.range T₁ ≠ ⊤)
    (h1k : LinearMap.ker T₁ ≠ ⊥) (h2r : LinearMap.range T₂ ≠ ⊤) (_h2k : LinearMap.ker T₂ ≠ ⊥)
    (h12r : LinearMap.range (T₂.comp T₁) ≠ ⊤) (h12k : LinearMap.ker (T₂.comp T₁) ≠ ⊥) :
    coneOfProperOp h1r h1k * coneOfProperOp h2r _h2k = coneOfProperOp h12r h12k := by
  let V₁₂ : ProperSubspaceCat 𝕜 H := ⟨LinearMap.range (T₂.comp T₁), h12r⟩
  have hle : subLE V₁₂ ⟨LinearMap.range T₂, h2r⟩ := fun _ ⟨x, hx⟩ ↦ ⟨T₁ x, hx⟩
  let q : ⟨LinearMap.range T₁, h1r⟩ ⟶ V₁₂ := ProperSubspaceCat.mkHom
    { toFun := fun y ↦ ⟨T₂ y.1, let ⟨x, hx⟩ := y.2; ⟨x, hx ▸ rfl⟩⟩,
      map_add' := fun _ _ ↦ Subtype.ext (T₂.map_add _ _),
      map_smul' := fun _ _ ↦ Subtype.ext (T₂.map_smul _ _) }
  have hq : Epi q := ProperSubspaceCat.epi_of_surjective fun ⟨_, ⟨x, rfl⟩⟩ ↦
    ⟨⟨T₁ x, ⟨x, rfl⟩⟩, Subtype.ext rfl⟩
  have hfac : q ≫ incl hle = (coneOfProperOp h2r _h2k).app (coneOfProperOp h1r h1k).vertex :=
    ProperSubspaceCat.hom_ext fun _ ↦ Subtype.ext rfl
  have him : im ((coneOfProperOp h2r _h2k).app (coneOfProperOp h1r h1k).vertex) = V₁₂ :=
    @im_eq_of_epi_comp_incl _ _ _ _ _ _ _ q hq hle hfac
  have hepi : epiPart ((coneOfProperOp h2r _h2k).app (coneOfProperOp h1r h1k).vertex) ≫
      eqToHom him = q := @epiPart_eq_of_epi_comp_incl _ _ _ _ _ _ _ q hq hle hfac
  refine Cone.ext_of_vertex_eq him fun M ↦ ProperSubspaceCat.hom_ext fun x ↦ Subtype.ext (by
    change (ProperSubspaceCat.hom (((coneOfProperOp h1r h1k).app M ≫ epiPart
      ((coneOfProperOp h2r _h2k).app (coneOfProperOp h1r h1k).vertex)) ≫ eqToHom him) x : H) =
      T₂ (T₁ x); rw [Category.assoc, hepi]; rfl)
theorem range_ne_top_of_hasFiniteRange (hinf : ¬ FiniteDimensional 𝕜 H) {T : H →ₗ[𝕜] H}
    (hT : T.HasFiniteRange) : LinearMap.range T ≠ ⊤ := fun htop ↦
  let _ := Module.Finite.iff_fg.mpr (LinearMap.hasFiniteRange_iff_range.mp hT)
  hinf (LinearEquiv.ofTop _ htop).finiteDimensional
theorem ker_ne_bot_of_hasFiniteRange (hinf : ¬ FiniteDimensional 𝕜 H) {T : H →ₗ[𝕜] H}
    (hT : T.HasFiniteRange) : LinearMap.ker T ≠ ⊥ := fun hbot ↦
  let _ := Module.Finite.iff_fg.mpr (LinearMap.hasFiniteRange_iff_range.mp hT)
  hinf (LinearEquiv.ofInjective T (LinearMap.ker_eq_bot.mp hbot)).symm.finiteDimensional
theorem isOperatorCone_of_finiteRank (hinf : ¬ FiniteDimensional 𝕜 H) {T : H →ₗ[𝕜] H}
    (hT : T.HasFiniteRange) : IsOperatorCone T := isOperatorCone_iff.mpr
  ⟨range_ne_top_of_hasFiniteRange hinf hT, ker_ne_bot_of_hasFiniteRange hinf hT⟩
theorem isOperatorCone_iff_of_finiteDimensional [FiniteDimensional 𝕜 H] (T : H →ₗ[𝕜] H) :
    IsOperatorCone T ↔ LinearMap.range T ≠ ⊤ :=
  isOperatorCone_iff.trans ⟨And.left, fun hrng ↦ ⟨hrng, fun hbot ↦ hrng (LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
      (LinearMap.ker_eq_bot.mp hbot)))⟩⟩
end GeneralField
section FiniteDimSpectrum
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H]
/-- Spectrum via $\mathscr{P}(H)$ in finite dimensions (`sn-article.tex:356–359`). -/
theorem mem_spectrum_iff_isOperatorCone_of_finiteDimensional (T : H →L[𝕜] H) (lam : 𝕜) :
    lam ∈ spectrum 𝕜 T ↔ IsOperatorCone ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H) := by
  have _ : CompleteSpace H := FiniteDimensional.completeSpace 𝕜 H
  rw [isOperatorCone_iff_of_finiteDimensional, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    ← neg_sub T (lam • (1 : H →L[𝕜] H)), IsUnit.neg_iff, ContinuousLinearMap.isUnit_iff_bijective]
  refine not_congr ⟨fun h ↦ LinearMap.range_eq_top.mpr h.2, fun htop ↦
    let hs := LinearMap.range_eq_top.mp htop
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hs, hs⟩⟩
theorem spectrum_eq_setOf_isOperatorCone_of_finiteDimensional (T : H →L[𝕜] H) :
    spectrum 𝕜 T = {lam : 𝕜 | IsOperatorCone ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H)} :=
  Set.ext (mem_spectrum_iff_isOperatorCone_of_finiteDimensional T)
end FiniteDimSpectrum

/-! ### 3. Non-Zero Point Spectrum and Spectral Theorem via $\mathscr{P}(H)$ -/
section CompactSpectrum
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
open Module.End ContinuousLinearMap
open scoped InnerProduct
theorem mem_spectrum_adjoint_iff (T : H →L[𝕜] H) (lam : 𝕜) :
    star lam ∈ spectrum 𝕜 (T†) ↔ lam ∈ spectrum 𝕜 T := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, ← isUnit_star]; simp [star_eq_adjoint]
/-- Non-zero eigenvalues of a compact operator via normal cones (`sn-article.tex:362–365`). -/
theorem hasEigenvalue_iff_isOperatorCone_adjoint_sub {T : H →L[𝕜] H} (hT : IsCompactOperator T)
    {lam : 𝕜} (hlam : lam ≠ 0) : HasEigenvalue (T : Module.End 𝕜 H) lam ↔
      IsOperatorCone ((T† - star lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H) := by
  have hTadj := isCompactOperator_adjoint_iff.mpr hT; have hsn := star_ne_zero.mpr hlam
  have hiff : HasEigenvalue (T : Module.End 𝕜 H) lam ↔ HasEigenvalue (T† : Module.End 𝕜 H)
      (star lam) := (hT.hasEigenvalue_iff_mem_spectrum hlam).trans ((mem_spectrum_adjoint_iff T
    lam).symm.trans (hTadj.hasEigenvalue_iff_mem_spectrum hsn).symm)
  have hker : LinearMap.ker ((T† - star lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H) =
      eigenspace (T† : Module.End 𝕜 H) (star lam) := by rw [eigenspace_def]; rfl
  refine ⟨fun heig ↦ isOperatorCone_iff.mpr ⟨fun htop ↦ hasEigenvalue_iff.mp heig (by
    have ho : (T† - star lam • (1 : H →L[𝕜] H)).rangeᗮ = ⊥ :=
      htop ▸ Submodule.top_orthogonal_eq_bot
    rw [ContinuousLinearMap.orthogonal_range, show (T† - star lam • (1 : H →L[𝕜] H))† =
      T - lam • 1 from by simp [← star_eq_adjoint]] at ho; rw [eigenspace_def]; exact ho),
    hker ▸ hasEigenvalue_iff.mp (hiff.mp heig)⟩,
    fun hc ↦ hiff.mpr (hasEigenvalue_iff.mpr (hker ▸ (isOperatorCone_iff.mp hc).2))⟩
theorem pointSpectrum_diff_zero_eq {T : H →L[𝕜] H} (hT : IsCompactOperator T) :
    {lam : 𝕜 | lam ≠ 0 ∧ HasEigenvalue (T : Module.End 𝕜 H) lam} =
      {lam : 𝕜 | lam ≠ 0 ∧ IsOperatorCone ((T† - star lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H)} :=
  Set.ext fun _ ↦ and_congr_right fun hlam ↦ hasEigenvalue_iff_isOperatorCone_adjoint_sub hT hlam
theorem orthogonal_range_sub_eq_eigenspace_of_isSymmetric {T : H →L[𝕜] H}
    (hTsymm : (T : H →ₗ[𝕜] H).IsSymmetric) (lam : 𝕜) :
    (LinearMap.range ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H))ᗮ =
      eigenspace (T : Module.End 𝕜 H) lam := by
  rw [ContinuousLinearMap.orthogonal_range, show (T - lam • (1 : H →L[𝕜] H))† =
    T - star lam • 1 from by rw [← star_eq_adjoint, star_sub, star_smul, star_one,
      star_eq_adjoint, hTsymm.clm_adjoint_eq],
    show ((T - star lam • (1 : H →L[𝕜] H)).ker : Submodule 𝕜 H) =
      eigenspace (T : Module.End 𝕜 H) (star lam) by rw [eigenspace_def]; rfl]
  by_cases hc : star lam = lam; · rw [hc]
  · have hne : ∀ mu : 𝕜, star mu ≠ mu → eigenspace (T : Module.End 𝕜 H) mu = ⊥ := fun mu h ↦
      by_contra fun hbot ↦ h (hTsymm.conj_eigenvalue_eq_self (hasEigenvalue_iff.mpr hbot))
    rw [hne (star lam) (fun h ↦ hc (by simpa using h.symm)), hne lam hc]
theorem orthogonal_vertex_eq_eigenspace {T : H →L[𝕜] H} (hTsymm : (T : H →ₗ[𝕜] H).IsSymmetric)
    {lam : 𝕜} {δ : Cone (ProperSubspaceCat 𝕜 H)}
    (hle : LinearMap.range ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H) ≤ δ.vertex.toSubmodule)
    (hδ : ∀ (M : ProperSubspaceCat 𝕜 H) (x : M.toSubmodule),
      (ProperSubspaceCat.hom (δ.app M) x : H) = (T - lam • 1 : H →L[𝕜] H) x) :
    (δ.vertex.toSubmodule)ᗮ = eigenspace (T : Module.End 𝕜 H) lam :=
  (cone_vertex_eq_range_of_isOperatorCone hle hδ) ▸
    orthogonal_range_sub_eq_eigenspace_of_isSymmetric hTsymm lam
theorem hasEigenvalue_iff_isOperatorCone_sub_of_isSymmetric {T : H →L[𝕜] H}
    (hTsymm : (T : H →ₗ[𝕜] H).IsSymmetric) (lam : 𝕜) :
    HasEigenvalue (T : Module.End 𝕜 H) lam ↔
      IsOperatorCone ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H) := by
  rw [isOperatorCone_iff, show LinearMap.ker ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H) =
    eigenspace (T : Module.End 𝕜 H) lam by rw [eigenspace_def]; rfl]
  refine ⟨fun he ↦ ⟨fun ht ↦ hasEigenvalue_iff.mp he (by rw [←
    orthogonal_range_sub_eq_eigenspace_of_isSymmetric hTsymm lam, ht,
    Submodule.top_orthogonal_eq_bot]), hasEigenvalue_iff.mp he⟩, fun h ↦ hasEigenvalue_iff.mpr h.2⟩
theorem mem_spectrum_iff_isOperatorCone_sub_of_isSymmetric_of_ne_zero {T : H →L[𝕜] H}
    (hT : IsCompactOperator T) (hTsymm : (T : H →ₗ[𝕜] H).IsSymmetric) {lam : 𝕜} (hlam : lam ≠ 0) :
    lam ∈ spectrum 𝕜 T ↔ IsOperatorCone ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H) :=
  (hT.hasEigenvalue_iff_mem_spectrum hlam).symm.trans
    (hasEigenvalue_iff_isOperatorCone_sub_of_isSymmetric hTsymm lam)
private abbrev ConeSubProp (T : H →L[𝕜] H) (lam : 𝕜) (δ : Cone (ProperSubspaceCat 𝕜 H)) : Prop :=
  LinearMap.range ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H) ≤ δ.vertex.toSubmodule ∧
    ∀ (M : ProperSubspaceCat 𝕜 H) (x : M.toSubmodule),
      (ProperSubspaceCat.hom (δ.app M) x : H) = (T - lam • 1 : H →L[𝕜] H) x
private lemma orthonormal_cone_family {T : H →L[𝕜] H} (hTsymm : (T : H →ₗ[𝕜] H).IsSymmetric)
    {P : 𝕜 → Prop} (δ : {lam : 𝕜 // P lam} → Cone (ProperSubspaceCat 𝕜 H))
    (hδ : ∀ lam, ConeSubProp T lam.1 (δ lam)) {ι : {lam : 𝕜 // P lam} → Type*}
    (B : ∀ lam, HilbertBasis (ι lam) 𝕜 ↥((δ lam).vertex.toSubmodule)ᗮ) : Orthonormal 𝕜
      (fun p : Σ lam : {lam : 𝕜 // P lam}, ι lam ↦ ((B p.1 p.2 : _) : H)) := by
  refine ⟨fun ⟨l, i⟩ ↦ (B l).orthonormal.1 i, fun ⟨l₁, i₁⟩ ⟨l₂, i₂⟩ hne ↦ ?_⟩
  by_cases hl : l₁ = l₂
  · subst hl; exact (B l₁).orthonormal.2 fun hi ↦ hne (congrArg (Sigma.mk l₁) hi)
  · exact hTsymm.orthogonalFamily_eigenspaces (fun h ↦ hl (Subtype.ext h))
      ⟨_, (orthogonal_vertex_eq_eigenspace hTsymm (hδ l₁).1 (hδ l₁).2) ▸ (B l₁ i₁).2⟩
      ⟨_, (orthogonal_vertex_eq_eigenspace hTsymm (hδ l₂).1 (hδ l₂).2) ▸ (B l₂ i₂).2⟩
private lemma eq_zero_of_orthogonal_cone_family {T : H →L[𝕜] H} (hT : IsCompactOperator T)
    (hTsymm : (T : H →ₗ[𝕜] H).IsSymmetric) {P : 𝕜 → Prop}
    (δ : {lam : 𝕜 // P lam} → Cone (ProperSubspaceCat 𝕜 H))
    (hδ : ∀ lam, ConeSubProp T lam.1 (δ lam)) {ι : {lam : 𝕜 // P lam} → Type*}
    (B : ∀ lam, HilbertBasis (ι lam) 𝕜 ↥((δ lam).vertex.toSubmodule)ᗮ) {x : H}
    (hx_orth : ∀ p : Σ lam : {lam : 𝕜 // P lam}, ι lam, inner 𝕜 x ((B p.1 p.2 : _) : H) = 0)
    (hx_notP : ∀ mu : 𝕜, ¬ P mu → x ∈ (eigenspace (T : Module.End 𝕜 H) mu)ᗮ) : x = 0 := by
  have hx_iSup : x ∈ (⨆ mu, eigenspace (T : Module.End 𝕜 H) mu)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]; intro mu
    by_cases hmu : P mu
    · rw [Submodule.mem_orthogonal']; intro y hy
      rw [← orthogonal_vertex_eq_eigenspace hTsymm (hδ ⟨mu, hmu⟩).1 (hδ ⟨mu, hmu⟩).2] at hy
      exact (B ⟨mu, hmu⟩).inner_eq_zero_of_forall_inner_eq_zero (fun i ↦ hx_orth ⟨_, i⟩) hy
    · exact hx_notP mu hmu
  rwa [orthogonalComplement_iSup_eigenspaces_eq_bot hT hTsymm, Submodule.mem_bot] at hx_iSup
private lemma hasEigenvector_of_cone_basis {T : H →L[𝕜] H} (hTsymm : (T : H →ₗ[𝕜] H).IsSymmetric)
    {lam : 𝕜} {δ : Cone (ProperSubspaceCat 𝕜 H)} (hδ : ConeSubProp T lam δ)
    {ι : Type*} (B : HilbertBasis ι 𝕜 ↥(δ.vertex.toSubmodule)ᗮ) (i : ι) :
    HasEigenvector (T : Module.End 𝕜 H) lam ((B i : ↥(δ.vertex.toSubmodule)ᗮ) : H) :=
  Module.End.hasEigenvector_iff.mpr
    ⟨(orthogonal_vertex_eq_eigenspace hTsymm hδ.1 hδ.2) ▸ (B i).2,
      fun h0 ↦ B.orthonormal.ne_zero i (Subtype.ext h0)⟩
private lemma choose_cone_bases {T : H →L[𝕜] H} {P : 𝕜 → Prop}
    (hP : ∀ lam, P lam → IsOperatorCone ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H)) :
    ∃ (δ : {lam : 𝕜 // P lam} → Cone (ProperSubspaceCat 𝕜 H)) (w : {lam : 𝕜 // P lam} → Set H)
      (_ : ∀ lam, HilbertBasis (w lam) 𝕜 ↥((δ lam).vertex.toSubmodule)ᗮ),
      ∀ lam, ConeSubProp T lam.1 (δ lam) := by
  classical choose δ hδ using fun lam : {lam : 𝕜 // P lam} ↦ hP lam.1 lam.2
  have hbw : ∀ lam, ∃ w : Set H, Nonempty (HilbertBasis w 𝕜 ↥((δ lam).vertex.toSubmodule)ᗮ) :=
    fun lam ↦ by
      have _ : CompleteSpace ↥((δ lam).vertex.toSubmodule)ᗮ :=
        (Submodule.isClosed_orthogonal _).completeSpace_coe
      obtain ⟨w₀, bw₀, _⟩ := exists_hilbertBasis 𝕜 ↥((δ lam).vertex.toSubmodule)ᗮ
      let e := Equiv.Set.image Subtype.val w₀ Subtype.val_injective
      refine ⟨_, ⟨HilbertBasis.mkOfOrthogonalEqBot
        (bw₀.orthonormal.comp e.symm e.symm.injective) ?_⟩⟩
      rw [Submodule.eq_bot_iff]; intro x hx; rw [← bw₀.repr.map_eq_zero_iff]; ext i
      rw [bw₀.repr_apply_apply]
      exact (Submodule.mem_orthogonal _ x).mp hx _
        (Submodule.subset_span ⟨e i, congrArg bw₀ (e.symm_apply_apply i)⟩)
  choose w bw using hbw; exact ⟨δ, w, fun lam ↦ Classical.choice (bw lam), hδ⟩
private lemma orthonormal_ker_cone_family {T : H →L[𝕜] H} (hTsymm : (T : H →ₗ[𝕜] H).IsSymmetric)
    (δ : {lam : 𝕜 // lam ≠ 0 ∧ lam ∈ spectrum 𝕜 T} → Cone (ProperSubspaceCat 𝕜 H))
    (hδ : ∀ lam, ConeSubProp T lam.1 (δ lam))
    {ι : {lam : 𝕜 // lam ≠ 0 ∧ lam ∈ spectrum 𝕜 T} → Type*}
    (B : ∀ lam, HilbertBasis (ι lam) 𝕜 ↥((δ lam).vertex.toSubmodule)ᗮ)
    (hmem : ∀ p : Σ lam : {lam : 𝕜 // lam ≠ 0 ∧ lam ∈ spectrum 𝕜 T}, ι lam,
      ((B p.1 p.2 : _) : H) ∈ (LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ) : Orthonormal 𝕜
      (fun p ↦ (⟨((B p.1 p.2 : _) : H), hmem p⟩ : ↥(LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ)) :=
  let h := orthonormal_cone_family hTsymm δ hδ B; ⟨h.1, h.2⟩
section SpectralPart1
variable {T : H →L[𝕜] H} (hT : IsCompactOperator T) (hTsymm : (T : H →ₗ[𝕜] H).IsSymmetric)
  (δ : {lam : 𝕜 // lam ≠ 0 ∧ lam ∈ spectrum 𝕜 T} → Cone (ProperSubspaceCat 𝕜 H))
  (hδ : ∀ lam, LinearMap.range ((T - lam.1 • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H) ≤
      (δ lam).vertex.toSubmodule ∧
    ∀ (M : ProperSubspaceCat 𝕜 H) (x : M.toSubmodule),
      (ProperSubspaceCat.hom ((δ lam).app M) x : H) = (T - lam.1 • 1 : H →L[𝕜] H) x)
  {ι : {lam : 𝕜 // lam ≠ 0 ∧ lam ∈ spectrum 𝕜 T} → Type*}
  (B : ∀ lam, HilbertBasis (ι lam) 𝕜 ↥((δ lam).vertex.toSubmodule)ᗮ)
/-- **Spectral theorem (Part 1, `sn-article.tex:371–373`)**: `HilbertBasis` of `(ker T)ᗮ`. -/
noncomputable def hilbertBasis_orthogonal_ker_of_isCompact_isSymmetric :
    HilbertBasis (Σ lam : {lam : 𝕜 // lam ≠ 0 ∧ lam ∈ spectrum 𝕜 T}, ι lam) 𝕜
      ↥(LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ :=
  have hmem : ∀ p : Σ lam : {lam : 𝕜 // lam ≠ 0 ∧ lam ∈ spectrum 𝕜 T}, ι lam,
      ((B p.1 p.2 : _) : H) ∈ (LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ := fun p ↦ by
    rw [← eigenspace_zero]; intro w hw
    simpa using hTsymm.orthogonalFamily_eigenspaces p.1.2.1.symm ⟨w, hw⟩
      ⟨_, (orthogonal_vertex_eq_eigenspace hTsymm (hδ p.1).1 (hδ p.1).2) ▸ (B p.1 p.2).2⟩
  have hsp : (Submodule.span 𝕜 (Set.range fun p ↦ (⟨((B p.1 p.2 : _) : H), hmem p⟩ :
      ↥(LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ)))ᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦
    Subtype.ext <| eq_zero_of_orthogonal_cone_family hT hTsymm δ hδ B
      (fun p ↦ (Submodule.mem_orthogonal' _ x).mp hx _ (Submodule.subset_span ⟨p, rfl⟩))
      fun mu hmu ↦ by
        by_cases hmu0 : mu = 0
        · subst hmu0; rw [eigenspace_zero]; exact x.2
        · rw [show eigenspace (T : Module.End 𝕜 H) mu = ⊥ from by_contra fun hne ↦ hmu
            ⟨hmu0, (hT.hasEigenvalue_iff_mem_spectrum hmu0).mp (hasEigenvalue_iff.mpr hne)⟩,
            Submodule.bot_orthogonal_eq_top]; trivial
  have _ := (Submodule.isClosed_orthogonal (LinearMap.ker (T : H →ₗ[𝕜] H))).completeSpace_coe
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_ker_cone_family hTsymm δ hδ B hmem) hsp
@[simp, grind =] theorem hilbertBasis_orthogonal_ker_apply_coe (p : Σ lam :
    {lam : 𝕜 // lam ≠ 0 ∧ lam ∈ spectrum 𝕜 T}, ι lam) :
    ((hilbertBasis_orthogonal_ker_of_isCompact_isSymmetric hT hTsymm δ hδ B p :
      ↥(LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ) : H) =
      ((B p.1 p.2 : ↥((δ p.1).vertex.toSubmodule)ᗮ) : H) := by
  have _ := (Submodule.isClosed_orthogonal (LinearMap.ker (T : H →ₗ[𝕜] H))).completeSpace_coe
  dsimp only [hilbertBasis_orthogonal_ker_of_isCompact_isSymmetric]
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
theorem hilbertBasis_orthogonal_ker_hasEigenvector (p : Σ lam :
    {lam : 𝕜 // lam ≠ 0 ∧ lam ∈ spectrum 𝕜 T}, ι lam) : HasEigenvector (T : Module.End 𝕜 H) p.1.1
      ((hilbertBasis_orthogonal_ker_of_isCompact_isSymmetric hT hTsymm δ hδ B p :
        ↥(LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ) : H) :=
  (hilbertBasis_orthogonal_ker_apply_coe hT hTsymm δ hδ B p).symm ▸
    hasEigenvector_of_cone_basis hTsymm (hδ p.1) (B p.1) p.2
end SpectralPart1
theorem exists_hilbertBasis_orthogonal_ker_of_isCompact_isSymmetric {T : H →L[𝕜] H}
    (hT : IsCompactOperator T) (hTsymm : (T : H →ₗ[𝕜] H).IsSymmetric) :
    ∃ (δ : {lam : 𝕜 // lam ≠ 0 ∧ lam ∈ spectrum 𝕜 T} → Cone (ProperSubspaceCat 𝕜 H))
      (w : {lam : 𝕜 // lam ≠ 0 ∧ lam ∈ spectrum 𝕜 T} → Set H)
      (b : HilbertBasis (Σ lam : {lam : 𝕜 // lam ≠ 0 ∧ lam ∈ spectrum 𝕜 T}, w lam) 𝕜
        ↥(LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ), (∀ lam, LinearMap.range
        ((T - lam.1 • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H) ≤ (δ lam).vertex.toSubmodule ∧
        ∀ (M : ProperSubspaceCat 𝕜 H) (x : M.toSubmodule), (ProperSubspaceCat.hom ((δ lam).app M)
          x : H) = (T - lam.1 • 1 : H →L[𝕜] H) x) ∧ ∀ p, HasEigenvector (T : Module.End 𝕜 H) p.1.1
        ((b p : ↥(LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ) : H) := by
  obtain ⟨δ, w, B, hδ⟩ := choose_cone_bases (T := T)
    (P := fun lam ↦ lam ≠ 0 ∧ lam ∈ spectrum 𝕜 T) fun _ ⟨h0, hmem⟩ ↦
    (mem_spectrum_iff_isOperatorCone_sub_of_isSymmetric_of_ne_zero hT hTsymm h0).mp hmem
  exact ⟨δ, w, hilbertBasis_orthogonal_ker_of_isCompact_isSymmetric hT hTsymm δ hδ B, hδ,
    fun p ↦ hilbertBasis_orthogonal_ker_hasEigenvector hT hTsymm δ hδ B p⟩
section SpectralPart2
variable {T : H →L[𝕜] H} (hT : IsCompactOperator T) (hTsymm : (T : H →ₗ[𝕜] H).IsSymmetric)
  (δ : {lam : 𝕜 // IsOperatorCone ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H)} →
    Cone (ProperSubspaceCat 𝕜 H))
  (hδ : ∀ lam, LinearMap.range ((T - lam.1 • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H) ≤
      (δ lam).vertex.toSubmodule ∧
    ∀ (M : ProperSubspaceCat 𝕜 H) (x : M.toSubmodule),
      (ProperSubspaceCat.hom ((δ lam).app M) x : H) = (T - lam.1 • 1 : H →L[𝕜] H) x)
  {ι : {lam : 𝕜 // IsOperatorCone ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H)} → Type*}
  (B : ∀ lam, HilbertBasis (ι lam) 𝕜 ↥((δ lam).vertex.toSubmodule)ᗮ)
/-- **Sharp point-spectrum spectral theorem (repaired Part 2, `sn-article.tex:371–373`)**:
`HilbertBasis` of `H` over `σ_p(T) = {lam | IsOperatorCone (T - lam • 1)}`. -/
noncomputable def hilbertBasis_of_isCompact_isSymmetric_cones :
    HilbertBasis
      (Σ lam : {lam : 𝕜 // IsOperatorCone ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H)}, ι lam) 𝕜 H :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_cone_family hTsymm δ hδ B)
    ((Submodule.eq_bot_iff _).mpr fun x hx ↦ eq_zero_of_orthogonal_cone_family hT hTsymm δ hδ B
      (fun p ↦ (Submodule.mem_orthogonal' _ x).mp hx _ (Submodule.subset_span ⟨p, rfl⟩))
      fun mu hmu ↦ by rw [show eigenspace (T : Module.End 𝕜 H) mu = ⊥ from by_contra fun hne ↦
        hmu ((hasEigenvalue_iff_isOperatorCone_sub_of_isSymmetric hTsymm mu).mp
          (hasEigenvalue_iff.mpr hne)), Submodule.bot_orthogonal_eq_top]; trivial)
@[grind =] theorem hilbertBasis_cones_apply (p : Σ lam : {lam : 𝕜 // IsOperatorCone
    ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H)}, ι lam) :
    hilbertBasis_of_isCompact_isSymmetric_cones hT hTsymm δ hδ B p =
      ((B p.1 p.2 : ↥((δ p.1).vertex.toSubmodule)ᗮ) : H) := by
  dsimp only [hilbertBasis_of_isCompact_isSymmetric_cones]
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
theorem hilbertBasis_cones_hasEigenvector (p : Σ lam : {lam : 𝕜 // IsOperatorCone
    ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H)}, ι lam) : HasEigenvector (T : Module.End 𝕜 H) p.1.1
      (hilbertBasis_of_isCompact_isSymmetric_cones hT hTsymm δ hδ B p) :=
  (hilbertBasis_cones_apply hT hTsymm δ hδ B p).symm ▸
    hasEigenvector_of_cone_basis hTsymm (hδ p.1) (B p.1) p.2
end SpectralPart2
theorem exists_hilbertBasis_of_isCompact_isSymmetric_cones {T : H →L[𝕜] H}
    (hT : IsCompactOperator T) (hTsymm : (T : H →ₗ[𝕜] H).IsSymmetric) :
    ∃ (δ : {lam : 𝕜 // IsOperatorCone ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H)} →
        Cone (ProperSubspaceCat 𝕜 H))
      (w : {lam : 𝕜 // IsOperatorCone ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H)} → Set H)
      (b : HilbertBasis
        (Σ lam : {lam : 𝕜 // IsOperatorCone ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H)}, w lam) 𝕜 H),
      (∀ lam, LinearMap.range ((T - lam.1 • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H) ≤
          (δ lam).vertex.toSubmodule ∧ ∀ (M : ProperSubspaceCat 𝕜 H) (x : M.toSubmodule),
          (ProperSubspaceCat.hom ((δ lam).app M) x : H) = (T - lam.1 • 1 : H →L[𝕜] H) x) ∧
      ∀ p, HasEigenvector (T : Module.End 𝕜 H) p.1.1 (b p) := by
  obtain ⟨δ, w, B, hδ⟩ := choose_cone_bases (T := T)
    (P := fun lam ↦ IsOperatorCone ((T - lam • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H)) fun _ h ↦ h
  exact ⟨δ, w, hilbertBasis_of_isCompact_isSymmetric_cones hT hTsymm δ hδ B, hδ,
    fun p ↦ hilbertBasis_cones_hasEigenvector hT hTsymm δ hδ B p⟩
end CompactSpectrum

/-! ### 4. Bounded Normal Cones $B\mathscr{P}(H)$, Convergence, and $F\mathscr{P}(H)$ -/
section BoundedConePred
variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
/-- Cone $\delta^T$ in $\mathscr{P}(H)$ of a bounded non-surjective non-injective operator. -/
def IsBoundedProperCone (δ : Cone (ProperSubspaceCat 𝕜 H)) : Prop :=
  ∃ (T : H →L[𝕜] H) (hrng : LinearMap.range (T : H →ₗ[𝕜] H) ≠ ⊤)
    (hker : LinearMap.ker (T : H →ₗ[𝕜] H) ≠ ⊥), δ = coneOfProperOp hrng hker
theorem isBoundedProperCone_def (δ : Cone (ProperSubspaceCat 𝕜 H)) : IsBoundedProperCone δ =
    (∃ (T : H →L[𝕜] H) (hrng : LinearMap.range (T : H →ₗ[𝕜] H) ≠ ⊤)
      (hker : LinearMap.ker (T : H →ₗ[𝕜] H) ≠ ⊥), δ = coneOfProperOp hrng hker) := by rfl
@[simp, grind =] theorem isBoundedProperCone_iff (δ : Cone (ProperSubspaceCat 𝕜 H)) :
    IsBoundedProperCone δ ↔ ∃ (T : H →L[𝕜] H) (hrng : LinearMap.range (T : H →ₗ[𝕜] H) ≠ ⊤)
      (hker : LinearMap.ker (T : H →ₗ[𝕜] H) ≠ ⊥), δ = coneOfProperOp hrng hker := Iff.rfl
theorem isBoundedProperCone_iff_bounded_app (hdim : ∀ x : H, Submodule.span 𝕜 {x} ≠ ⊤)
    {δ : Cone (ProperSubspaceCat 𝕜 H)} {T : H →ₗ[𝕜] H}
    (hle : LinearMap.range T ≤ δ.vertex.toSubmodule)
    (hδ : ∀ (M : ProperSubspaceCat 𝕜 H) (x : M.toSubmodule),
      (ProperSubspaceCat.hom (δ.app M) x : H) = T x) :
    IsBoundedProperCone δ ↔ ∃ C : ℝ, ∀ (M : ProperSubspaceCat 𝕜 H) (x : M.toSubmodule),
      ‖(ProperSubspaceCat.hom (δ.app M) x : H)‖ ≤ C * ‖(x : H)‖ := by
  refine ⟨fun ⟨S, _, _, h⟩ ↦ ⟨‖S‖, fun M x ↦ by
    subst h; rw [coneOfProperOp_app_apply_coe]; exact S.le_opNorm _⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  let S : H →L[𝕜] H := T.mkContinuous C fun x ↦ by
    let M : ProperSubspaceCat 𝕜 H := ⟨Submodule.span 𝕜 {x}, hdim x⟩
    simpa [hδ M ⟨x, Submodule.mem_span_singleton_self x⟩] using
      hC M ⟨x, Submodule.mem_span_singleton_self x⟩
  have hST : (S : H →ₗ[𝕜] H) = T := LinearMap.ext fun _ ↦ rfl
  obtain ⟨hrng, hker⟩ := isOperatorCone_iff.mp ⟨δ, hle, hδ⟩
  exact ⟨S, hST ▸ hrng, hST ▸ hker, Cone.ext_of_vertex_eq (ProperSubspaceCat.ext
    (cone_vertex_eq_range_of_isOperatorCone hle hδ)) fun M ↦ ProperSubspaceCat.hom_ext fun x ↦
    Subtype.ext (by rw [ProperSubspaceCat.comp_apply, ProperSubspaceCat.eqToHom_apply_coe,
      coneOfProperOp_app_apply_coe, hδ M x]; rfl)⟩
theorem range_comp_ne_top_of_left {T₁ T₂ : H →L[𝕜] H}
    (h2 : LinearMap.range (T₂ : H →ₗ[𝕜] H) ≠ ⊤) :
    LinearMap.range ((T₂ * T₁ : H →L[𝕜] H) : H →ₗ[𝕜] H) ≠ ⊤ :=
  fun ht ↦ h2 (top_unique (ht ▸ fun _ ⟨x, hx⟩ ↦ ⟨T₁ x, hx⟩))
theorem ker_comp_ne_bot_of_right {T₁ T₂ : H →L[𝕜] H} (h1 : LinearMap.ker (T₁ : H →ₗ[𝕜] H) ≠ ⊥) :
    LinearMap.ker ((T₂ * T₁ : H →L[𝕜] H) : H →ₗ[𝕜] H) ≠ ⊥ := fun hb ↦ h1 (eq_bot_iff.mpr fun x
  hx ↦ hb ▸ show T₂ ((T₁ : H →ₗ[𝕜] H) x) = 0 by rw [LinearMap.mem_ker.mp hx, map_zero])
end BoundedConePred
/-- Semigroup $B\mathscr{P}(H)$ of bounded normal cones in $\mathscr{P}(H)$. -/
@[ext] structure BoundedProperCone (𝕜 H : Type*)
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H] where
  /-- Underlying normal cone in $\mathscr{P}(H)$. -/
  toCone : Cone (ProperSubspaceCat 𝕜 H)
  isBoundedProperCone : IsBoundedProperCone toCone
/-- Subsemigroup of bounded linear operators with non-top range and non-bot kernel. -/
def nonSurjectiveNontrivialKerSubsemigroup (𝕜 H : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] : Subsemigroup (H →L[𝕜] H) :=
  ⟨{T | LinearMap.range (T : H →ₗ[𝕜] H) ≠ ⊤ ∧ LinearMap.ker (T : H →ₗ[𝕜] H) ≠ ⊥},
    fun h₁ h₂ ↦ ⟨range_comp_ne_top_of_left h₁.1, ker_comp_ne_bot_of_right h₂.2⟩⟩
section BoundedCones
variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
/-- Bounded linear operator representing a bounded normal cone in $B\mathscr{P}(H)$. -/
noncomputable def boundedProperConeOp (δ : BoundedProperCone 𝕜 H) : H →L[𝕜] H :=
  Classical.choose ((isBoundedProperCone_iff _).mp δ.isBoundedProperCone)
theorem boundedProperConeOp_def (δ : BoundedProperCone 𝕜 H) : boundedProperConeOp δ =
    Classical.choose ((isBoundedProperCone_iff _).mp δ.isBoundedProperCone) := by rfl
theorem boundedProperConeOp_range_ne_top (δ : BoundedProperCone 𝕜 H) :
    LinearMap.range ((boundedProperConeOp δ : H →L[𝕜] H) : H →ₗ[𝕜] H) ≠ ⊤ :=
  (Classical.choose_spec ((isBoundedProperCone_iff _).mp δ.isBoundedProperCone)).choose
theorem boundedProperConeOp_ker_ne_bot (δ : BoundedProperCone 𝕜 H) :
    LinearMap.ker ((boundedProperConeOp δ : H →L[𝕜] H) : H →ₗ[𝕜] H) ≠ ⊥ := (Classical.choose_spec
  ((isBoundedProperCone_iff _).mp δ.isBoundedProperCone)).choose_spec.choose
theorem coneOfProperOp_boundedProperConeOp (δ : BoundedProperCone 𝕜 H) :
    coneOfProperOp (boundedProperConeOp_range_ne_top δ) (boundedProperConeOp_ker_ne_bot δ) =
      δ.toCone := (Classical.choose_spec
  ((isBoundedProperCone_iff _).mp δ.isBoundedProperCone)).choose_spec.choose_spec.symm
/-- Bounded normal cone $\delta^T \in B\mathscr{P}(H)$ induced by a continuous linear map. -/
noncomputable def boundedProperConeOfOp (T : H →L[𝕜] H)
    (hrng : LinearMap.range (T : H →ₗ[𝕜] H) ≠ ⊤) (hker : LinearMap.ker (T : H →ₗ[𝕜] H) ≠ ⊥) :
    BoundedProperCone 𝕜 H :=
  ⟨coneOfProperOp hrng hker, (isBoundedProperCone_iff _).mpr ⟨T, hrng, hker, rfl⟩⟩
theorem boundedProperConeOfOp_def (T : H →L[𝕜] H) (hrng : LinearMap.range (T : H →ₗ[𝕜] H) ≠ ⊤)
    (hker : LinearMap.ker (T : H →ₗ[𝕜] H) ≠ ⊥) : boundedProperConeOfOp T hrng hker =
      ⟨coneOfProperOp hrng hker, (isBoundedProperCone_iff _).mpr ⟨T, hrng, hker, rfl⟩⟩ := by rfl
@[simp, grind =] theorem boundedProperConeOfOp_toCone (T : H →L[𝕜] H)
    (hrng : LinearMap.range (T : H →ₗ[𝕜] H) ≠ ⊤) (hker : LinearMap.ker (T : H →ₗ[𝕜] H) ≠ ⊥) :
    (boundedProperConeOfOp T hrng hker).toCone = coneOfProperOp hrng hker := by rfl
@[simp, grind =] theorem boundedProperConeOp_boundedProperConeOfOp (T : H →L[𝕜] H)
    (hrng : LinearMap.range (T : H →ₗ[𝕜] H) ≠ ⊤) (hker : LinearMap.ker (T : H →ₗ[𝕜] H) ≠ ⊥) :
    boundedProperConeOp (boundedProperConeOfOp T hrng hker) = T :=
  ContinuousLinearMap.coe_injective (coneOfProperOp_injective _ _ hrng hker
    ((coneOfProperOp_boundedProperConeOp _).trans (boundedProperConeOfOp_toCone _ _ _)))
@[simp, grind =] theorem boundedProperConeOfOp_boundedProperConeOp (δ : BoundedProperCone 𝕜 H) :
    boundedProperConeOfOp (boundedProperConeOp δ) (boundedProperConeOp_range_ne_top δ)
      (boundedProperConeOp_ker_ne_bot δ) = δ :=
  BoundedProperCone.ext (coneOfProperOp_boundedProperConeOp δ)
theorem boundedProperConeOp_injective :
    Function.Injective (boundedProperConeOp (𝕜 := 𝕜) (H := H)) := fun δ₁ δ₂ hEq ↦ by
  have hc : ∀ {S₁ S₂ : H →L[𝕜] H}, S₁ = S₂ → ∀ h1r h1k h2r h2k,
      boundedProperConeOfOp S₁ h1r h1k = boundedProperConeOfOp S₂ h2r h2k :=
    fun h _ _ _ _ ↦ by subst h; rfl
  rw [← boundedProperConeOfOp_boundedProperConeOp δ₁,
    ← boundedProperConeOfOp_boundedProperConeOp δ₂]; exact hc hEq _ _ _ _
noncomputable instance BoundedProperCone.instSemigroup : Semigroup (BoundedProperCone 𝕜 H) where
  mul δ₁ δ₂ := ⟨δ₁.toCone * δ₂.toCone, (isBoundedProperCone_iff _).mpr
    ⟨boundedProperConeOp δ₂ * boundedProperConeOp δ₁,
      range_comp_ne_top_of_left (boundedProperConeOp_range_ne_top δ₂),
      ker_comp_ne_bot_of_right (boundedProperConeOp_ker_ne_bot δ₁), by
      rw [← coneOfProperOp_boundedProperConeOp δ₁, ← coneOfProperOp_boundedProperConeOp δ₂]
      exact coneOfProperOp_mul _ _ _ _ _ _⟩⟩
  mul_assoc _ _ _ := BoundedProperCone.ext (mul_assoc _ _ _)
@[simp, grind =] theorem boundedProperCone_mul_toCone (δ₁ δ₂ : BoundedProperCone 𝕜 H) :
    (δ₁ * δ₂).toCone = δ₁.toCone * δ₂.toCone := by rfl
@[simp, grind =] theorem boundedProperConeOp_mul (δ₁ δ₂ : BoundedProperCone 𝕜 H) :
    boundedProperConeOp (δ₁ * δ₂) = boundedProperConeOp δ₂ * boundedProperConeOp δ₁ := by
  refine ContinuousLinearMap.coe_injective (coneOfProperOp_injective
    (boundedProperConeOp_range_ne_top _) (boundedProperConeOp_ker_ne_bot _)
    (range_comp_ne_top_of_left (boundedProperConeOp_range_ne_top δ₂))
    (ker_comp_ne_bot_of_right (boundedProperConeOp_ker_ne_bot δ₁)) ?_)
  rw [coneOfProperOp_boundedProperConeOp, boundedProperCone_mul_toCone,
    ← coneOfProperOp_boundedProperConeOp δ₁, ← coneOfProperOp_boundedProperConeOp δ₂]
  exact coneOfProperOp_mul _ _ _ _ _ _
@[simp, grind =] theorem boundedProperConeOfOp_mul {T₁ T₂ : H →L[𝕜] H}
    (h1r : LinearMap.range (T₁ : H →ₗ[𝕜] H) ≠ ⊤) (h1k : LinearMap.ker (T₁ : H →ₗ[𝕜] H) ≠ ⊥)
    (h2r : LinearMap.range (T₂ : H →ₗ[𝕜] H) ≠ ⊤) (h2k : LinearMap.ker (T₂ : H →ₗ[𝕜] H) ≠ ⊥) :
    boundedProperConeOfOp T₁ h1r h1k * boundedProperConeOfOp T₂ h2r h2k =
      boundedProperConeOfOp (T₂ * T₁) (range_comp_ne_top_of_left h2r)
        (ker_comp_ne_bot_of_right h1k) :=
  BoundedProperCone.ext (coneOfProperOp_mul h1r h1k h2r h2k
    (range_comp_ne_top_of_left h2r) (ker_comp_ne_bot_of_right h1k))
theorem exists_boundedProperConeOfOp (T : H →L[𝕜] H) :
    (∃ δ : BoundedProperCone 𝕜 H, boundedProperConeOp δ = T) ↔
      LinearMap.range (T : H →ₗ[𝕜] H) ≠ ⊤ ∧ LinearMap.ker (T : H →ₗ[𝕜] H) ≠ ⊥ :=
  ⟨fun ⟨δ, hδ⟩ ↦ hδ ▸ ⟨boundedProperConeOp_range_ne_top δ, boundedProperConeOp_ker_ne_bot δ⟩,
    fun ⟨hr, hk⟩ ↦ ⟨_, boundedProperConeOp_boundedProperConeOfOp T hr hk⟩⟩
@[simp, grind =] theorem mem_nonSurjectiveNontrivialKerSubsemigroup_iff (T : H →L[𝕜] H) :
    T ∈ nonSurjectiveNontrivialKerSubsemigroup 𝕜 H ↔
      LinearMap.range (T : H →ₗ[𝕜] H) ≠ ⊤ ∧ LinearMap.ker (T : H →ₗ[𝕜] H) ≠ ⊥ := Iff.rfl
/-- Isomorphism $B\mathscr{P}(H) \simeq* (\text{non-surj., nontrivial ker})^{\mathrm{op}}$
(`sn-article.tex:374`). -/
noncomputable def boundedProperConeMulEquiv :
    BoundedProperCone 𝕜 H ≃* (nonSurjectiveNontrivialKerSubsemigroup 𝕜 H)ᵐᵒᵖ :=
  { toFun := fun δ ↦ MulOpposite.op ⟨boundedProperConeOp δ,
      boundedProperConeOp_range_ne_top δ, boundedProperConeOp_ker_ne_bot δ⟩,
    invFun := fun T ↦ boundedProperConeOfOp T.unop.1
      ((mem_nonSurjectiveNontrivialKerSubsemigroup_iff _).mp T.unop.2).1
      ((mem_nonSurjectiveNontrivialKerSubsemigroup_iff _).mp T.unop.2).2,
    left_inv := boundedProperConeOfOp_boundedProperConeOp,
    right_inv := fun _ ↦ MulOpposite.unop_injective (Subtype.ext (by simp)),
    map_mul' := fun _ _ ↦ MulOpposite.unop_injective (Subtype.ext (by simp)) }
@[simp, grind =] theorem boundedProperConeMulEquiv_apply (δ : BoundedProperCone 𝕜 H) :
    (boundedProperConeMulEquiv δ).unop.1 = boundedProperConeOp δ := by rfl
@[simp, grind =] theorem boundedProperConeMulEquiv_symm_apply
    (T : (nonSurjectiveNontrivialKerSubsemigroup 𝕜 H)ᵐᵒᵖ) :
    boundedProperConeMulEquiv.symm T = boundedProperConeOfOp T.unop.1
      ((mem_nonSurjectiveNontrivialKerSubsemigroup_iff _).mp T.unop.2).1
      ((mem_nonSurjectiveNontrivialKerSubsemigroup_iff _).mp T.unop.2).2 := by rfl
/-- Convergence in $B\mathscr{P}(H)$ (`sn-article.tex:375–377`): `‖T_n - T‖ → 0`. -/
def ProperConeConvergesTo (δ : ℕ → BoundedProperCone 𝕜 H) (δlim : BoundedProperCone 𝕜 H) : Prop :=
  Filter.Tendsto (fun n ↦ ‖boundedProperConeOp (δ n) - boundedProperConeOp δlim‖)
    Filter.atTop (nhds 0)
theorem properConeConvergesTo_def (δ : ℕ → BoundedProperCone 𝕜 H) (δlim : BoundedProperCone 𝕜 H) :
    ProperConeConvergesTo δ δlim = Filter.Tendsto (fun n ↦
      ‖boundedProperConeOp (δ n) - boundedProperConeOp δlim‖) Filter.atTop (nhds 0) := by rfl
@[simp, grind =] theorem properConeConvergesTo_iff (δ : ℕ → BoundedProperCone 𝕜 H)
    (δlim : BoundedProperCone 𝕜 H) : ProperConeConvergesTo δ δlim ↔ Filter.Tendsto (fun n ↦
      ‖boundedProperConeOp (δ n) - boundedProperConeOp δlim‖) Filter.atTop (nhds 0) := Iff.rfl
theorem properConeConvergesTo_iff_tendsto_nhds (δ : ℕ → BoundedProperCone 𝕜 H)
    (δlim : BoundedProperCone 𝕜 H) : ProperConeConvergesTo δ δlim ↔ Filter.Tendsto
      (fun n ↦ boundedProperConeOp (δ n)) Filter.atTop (nhds (boundedProperConeOp δlim)) :=
  (properConeConvergesTo_iff δ δlim).trans tendsto_iff_norm_sub_tendsto_zero.symm
end BoundedCones
theorem range_ne_top_of_isCompactOperator {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (hinf : ¬ FiniteDimensional 𝕜 H)
    {T : H →L[𝕜] H} (hT : IsCompactOperator T) : LinearMap.range (T : H →ₗ[𝕜] H) ≠ ⊤ := by
  intro htop; obtain ⟨K, hK, hKV⟩ := hT
  have _ : LocallyCompactSpace H := LocallyCompactSpace.of_isCompactOperator_id ⟨K, hK,
    Filter.mem_of_superset (by simpa [map_zero] using (T.isOpenMap
      (LinearMap.range_eq_top.mp htop)).image_mem_nhds hKV) (Set.image_preimage_subset T K)⟩
  exact hinf (FiniteDimensional.of_locallyCompactSpace 𝕜)
/-- **Approximation property in $B\mathscr{P}(H)$ (`sn-article.tex:378`)**. -/
theorem exists_finiteRank_convergesTo_boundedProperCone_of_isCompactOperator {𝕜 H : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional 𝕜 H) {T : H →L[𝕜] H} (hT : IsCompactOperator T)
    (hker : LinearMap.ker (T : H →ₗ[𝕜] H) ≠ ⊥) :
    ∃ (S : ℕ → finiteRankSubalgebra 𝕜 H)
      (hr : ∀ n, LinearMap.range ((S n : H →L[𝕜] H) : H →ₗ[𝕜] H) ≠ ⊤)
      (hk : ∀ n, LinearMap.ker ((S n : H →L[𝕜] H) : H →ₗ[𝕜] H) ≠ ⊥),
      ProperConeConvergesTo (fun n ↦ boundedProperConeOfOp (S n : H →L[𝕜] H) (hr n) (hk n))
        (boundedProperConeOfOp T (range_ne_top_of_isCompactOperator hinf hT) hker) := by
  obtain ⟨R, hRfin, hRtend⟩ :=
    TauCeti.IsCompactOperator.exists_seq_hasFiniteRange_tendsto_of_innerProductSpace hT
  refine ⟨fun n ↦ ⟨R n, mem_finiteRankSubalgebra_iff.mpr (hRfin n)⟩,
    fun n ↦ range_ne_top_of_hasFiniteRange hinf (hRfin n),
    fun n ↦ ker_ne_bot_of_hasFiniteRange hinf (hRfin n), (properConeConvergesTo_iff_tendsto_nhds
      _ _).mpr (by simpa [boundedProperConeOp_boundedProperConeOfOp] using hRtend)⟩
/-- Normed subsemigroup $F\mathscr{P}(H) = \{\delta^T \in B\mathscr{P}(H) \mid T \in \mathcal{S}\}$
(`sn-article.tex:378–385`). -/
@[ext] structure FiniteRankProperCone (𝕜 H : Type*)
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H] where
  /-- Underlying bounded normal cone in $B\mathscr{P}(H)$. -/
  toBoundedProperCone : BoundedProperCone 𝕜 H
  mem_finiteRankSubalgebra : boundedProperConeOp toBoundedProperCone ∈ finiteRankSubalgebra 𝕜 H
section FiniteRankProperCones
variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
/-- Finite-rank bounded operator representing a cone in $F\mathscr{P}(H)$. -/
noncomputable def finiteRankProperConeOp (δ : FiniteRankProperCone 𝕜 H) :
    finiteRankSubalgebra 𝕜 H :=
  ⟨boundedProperConeOp δ.toBoundedProperCone, δ.mem_finiteRankSubalgebra⟩
theorem finiteRankProperConeOp_def (δ : FiniteRankProperCone 𝕜 H) : finiteRankProperConeOp δ =
    ⟨boundedProperConeOp δ.toBoundedProperCone, δ.mem_finiteRankSubalgebra⟩ := by rfl
@[simp, grind =] theorem finiteRankProperConeOp_coe (δ : FiniteRankProperCone 𝕜 H) :
    (finiteRankProperConeOp δ : H →L[𝕜] H) = boundedProperConeOp δ.toBoundedProperCone := by rfl
theorem finiteRankProperConeOp_injective :
    Function.Injective (finiteRankProperConeOp (𝕜 := 𝕜) (H := H)) := fun _ _ hEq ↦
  FiniteRankProperCone.ext (boundedProperConeOp_injective (congrArg Subtype.val hEq))
namespace FiniteRankProperCone
noncomputable instance instSemigroup : Semigroup (FiniteRankProperCone 𝕜 H) where
  mul δ₁ δ₂ := ⟨δ₁.toBoundedProperCone * δ₂.toBoundedProperCone, by
    rw [boundedProperConeOp_mul]; exact (finiteRankSubalgebra 𝕜 H).mul_mem δ₂.2 δ₁.2⟩
  mul_assoc _ _ _ := FiniteRankProperCone.ext (mul_assoc _ _ _)
@[simp, grind =] theorem mul_toBoundedProperCone (δ₁ δ₂ : FiniteRankProperCone 𝕜 H) :
    (δ₁ * δ₂).toBoundedProperCone = δ₁.toBoundedProperCone * δ₂.toBoundedProperCone := by rfl
noncomputable instance instNorm : Norm (FiniteRankProperCone 𝕜 H) :=
  ⟨fun δ ↦ ‖boundedProperConeOp δ.toBoundedProperCone‖⟩
theorem norm_def (δ : FiniteRankProperCone 𝕜 H) :
    ‖δ‖ = ‖boundedProperConeOp δ.toBoundedProperCone‖ := by rfl
@[simp, grind =] theorem norm_eq_norm_op (δ : FiniteRankProperCone 𝕜 H) :
    ‖δ‖ = ‖finiteRankProperConeOp δ‖ := by rfl
noncomputable instance instMetricSpace : MetricSpace (FiniteRankProperCone 𝕜 H) :=
  MetricSpace.induced (fun δ ↦ boundedProperConeOp δ.toBoundedProperCone)
    (fun _ _ h ↦ FiniteRankProperCone.ext (boundedProperConeOp_injective h)) inferInstance
theorem dist_eq_norm_sub (δ₁ δ₂ : FiniteRankProperCone 𝕜 H) : dist δ₁ δ₂ = ‖boundedProperConeOp
    δ₁.toBoundedProperCone - boundedProperConeOp δ₂.toBoundedProperCone‖ :=
  dist_eq_norm (boundedProperConeOp δ₁.toBoundedProperCone) _
end FiniteRankProperCone
@[simp, grind =] theorem finiteRankProperConeOp_mul (δ₁ δ₂ : FiniteRankProperCone 𝕜 H) :
    finiteRankProperConeOp (δ₁ * δ₂) = finiteRankProperConeOp δ₂ * finiteRankProperConeOp δ₁ :=
  Subtype.ext (boundedProperConeOp_mul δ₁.toBoundedProperCone δ₂.toBoundedProperCone)
section InfiniteDimAlgebra
variable [Fact (¬ FiniteDimensional 𝕜 H)]
/-- Finite-rank normal cone $\delta^T \in F\mathscr{P}(H)$ induced by $T \in \mathcal{S}$. -/
noncomputable def finiteRankProperConeOfOp (T : finiteRankSubalgebra 𝕜 H) :
    FiniteRankProperCone 𝕜 H where
  toBoundedProperCone := boundedProperConeOfOp (T : H →L[𝕜] H)
    (range_ne_top_of_hasFiniteRange Fact.out (mem_finiteRankSubalgebra_iff.mp T.2))
    (ker_ne_bot_of_hasFiniteRange Fact.out (mem_finiteRankSubalgebra_iff.mp T.2))
  mem_finiteRankSubalgebra := by rw [boundedProperConeOp_boundedProperConeOfOp]; exact T.2
theorem finiteRankProperConeOfOp_def (T : finiteRankSubalgebra 𝕜 H) : finiteRankProperConeOfOp T =
    ⟨boundedProperConeOfOp (T : H →L[𝕜] H) (range_ne_top_of_hasFiniteRange Fact.out
      (mem_finiteRankSubalgebra_iff.mp T.2)) (ker_ne_bot_of_hasFiniteRange Fact.out
      (mem_finiteRankSubalgebra_iff.mp T.2)), by simp⟩ := by rfl
@[simp, grind =] theorem finiteRankProperConeOp_finiteRankProperConeOfOp
    (T : finiteRankSubalgebra 𝕜 H) : finiteRankProperConeOp (finiteRankProperConeOfOp T) = T :=
  Subtype.ext (boundedProperConeOp_boundedProperConeOfOp (T : H →L[𝕜] H) _ _)
@[simp, grind =] theorem finiteRankProperConeOfOp_finiteRankProperConeOp
    (δ : FiniteRankProperCone 𝕜 H) : finiteRankProperConeOfOp (finiteRankProperConeOp δ) = δ :=
  finiteRankProperConeOp_injective (finiteRankProperConeOp_finiteRankProperConeOfOp _)
theorem finiteRankProperConeOfOp_injective :
    Function.Injective (finiteRankProperConeOfOp (𝕜 := 𝕜) (H := H)) :=
  fun _ _ hEq ↦ by simpa using congrArg finiteRankProperConeOp hEq
noncomputable instance FiniteRankProperCone.instNonUnitalRing :
    NonUnitalRing (FiniteRankProperCone 𝕜 H) :=
  let op := finiteRankProperConeOp (𝕜 := 𝕜) (H := H)
  let of := finiteRankProperConeOfOp (𝕜 := 𝕜) (H := H)
  let _ : Zero (FiniteRankProperCone 𝕜 H) := ⟨of 0⟩
  let _ : Add (FiniteRankProperCone 𝕜 H) := ⟨fun a b ↦ of (op a + op b)⟩
  let _ : Neg (FiniteRankProperCone 𝕜 H) := ⟨fun a ↦ of (-op a)⟩
  let _ : Sub (FiniteRankProperCone 𝕜 H) := ⟨fun a b ↦ of (op a - op b)⟩
  let _ : SMul ℕ (FiniteRankProperCone 𝕜 H) := ⟨fun n a ↦ of (n • op a)⟩
  let _ : SMul ℤ (FiniteRankProperCone 𝕜 H) := ⟨fun z a ↦ of (z • op a)⟩
  have hOp : ∀ T : finiteRankSubalgebra 𝕜 H, MulOpposite.op (op (of T)) = MulOpposite.op T :=
    fun _ ↦ by simp [op, of]
  (MulOpposite.op_injective.comp finiteRankProperConeOp_injective).nonUnitalRing
    (fun δ ↦ MulOpposite.op (op δ)) ((hOp 0).trans MulOpposite.op_zero) (fun _ _ ↦ hOp _)
    (fun _ _ ↦ by simp [op, MulOpposite.op_mul]) (fun _ ↦ hOp _) (fun _ _ ↦ hOp _)
    (fun _ _ ↦ hOp _) (fun _ _ ↦ hOp _)
@[simp, grind =] theorem finiteRankProperConeOp_zero :
    finiteRankProperConeOp (0 : FiniteRankProperCone 𝕜 H) = 0 :=
  finiteRankProperConeOp_finiteRankProperConeOfOp 0
@[simp, grind =] theorem finiteRankProperConeOp_add (δ₁ δ₂ : FiniteRankProperCone 𝕜 H) :
    finiteRankProperConeOp (δ₁ + δ₂) = finiteRankProperConeOp δ₁ + finiteRankProperConeOp δ₂ :=
  finiteRankProperConeOp_finiteRankProperConeOfOp _
@[simp, grind =] theorem finiteRankProperConeOp_neg (δ : FiniteRankProperCone 𝕜 H) :
    finiteRankProperConeOp (-δ) = -finiteRankProperConeOp δ :=
  finiteRankProperConeOp_finiteRankProperConeOfOp _
@[simp, grind =] theorem finiteRankProperConeOp_sub (δ₁ δ₂ : FiniteRankProperCone 𝕜 H) :
    finiteRankProperConeOp (δ₁ - δ₂) = finiteRankProperConeOp δ₁ - finiteRankProperConeOp δ₂ :=
  finiteRankProperConeOp_finiteRankProperConeOfOp _
/-- Non-unital normed ring structure on $F\mathscr{P}(H)$ (`sn-article.tex:380–385`). -/
noncomputable instance FiniteRankProperCone.instNonUnitalNormedRing :
    NonUnitalNormedRing (FiniteRankProperCone 𝕜 H) :=
  { toNonUnitalRing := instNonUnitalRing, toNorm := instNorm, toMetricSpace := instMetricSpace,
    dist_eq := fun δ₁ δ₂ ↦ by rw [dist_eq_norm_sub, norm_eq_norm_op, finiteRankProperConeOp_add,
      finiteRankProperConeOp_neg]; simp [neg_add_eq_sub, norm_sub_rev],
    norm_mul_le := fun δ₁ δ₂ ↦ by
      rw [norm_def, norm_def, norm_def, mul_toBoundedProperCone, boundedProperConeOp_mul]
      exact (norm_mul_le _ _).trans_eq (mul_comm _ _) }
noncomputable instance FiniteRankProperCone.instSMul : SMul 𝕜 (FiniteRankProperCone 𝕜 H) :=
  ⟨fun c δ ↦ finiteRankProperConeOfOp (c • finiteRankProperConeOp δ)⟩
@[simp, grind =] theorem finiteRankProperConeOp_smul (c : 𝕜) (δ : FiniteRankProperCone 𝕜 H) :
    finiteRankProperConeOp (c • δ) = c • finiteRankProperConeOp δ :=
  finiteRankProperConeOp_finiteRankProperConeOfOp _
@[simp, grind =] theorem finiteRankProperConeOfOp_zero :
    finiteRankProperConeOfOp (0 : finiteRankSubalgebra 𝕜 H) = 0 :=
  finiteRankProperConeOp_injective (by simp)
@[simp, grind =] theorem finiteRankProperConeOfOp_add (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    finiteRankProperConeOfOp (T₁ + T₂) =
      finiteRankProperConeOfOp T₁ + finiteRankProperConeOfOp T₂ :=
  finiteRankProperConeOp_injective (by simp)
@[simp, grind =] theorem finiteRankProperConeOfOp_neg (T : finiteRankSubalgebra 𝕜 H) :
    finiteRankProperConeOfOp (-T) = -finiteRankProperConeOfOp T :=
  finiteRankProperConeOp_injective (by simp)
@[simp, grind =] theorem finiteRankProperConeOfOp_sub (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    finiteRankProperConeOfOp (T₁ - T₂) =
      finiteRankProperConeOfOp T₁ - finiteRankProperConeOfOp T₂ :=
  finiteRankProperConeOp_injective (by simp)
@[simp, grind =] theorem finiteRankProperConeOfOp_smul (c : 𝕜) (T : finiteRankSubalgebra 𝕜 H) :
    finiteRankProperConeOfOp (c • T) = c • finiteRankProperConeOfOp T :=
  finiteRankProperConeOp_injective (by simp)
@[simp, grind =] theorem finiteRankProperConeOfOp_mul (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    finiteRankProperConeOfOp T₁ * finiteRankProperConeOfOp T₂ =
      finiteRankProperConeOfOp (T₂ * T₁) := finiteRankProperConeOp_injective (by simp)
@[grind =] theorem norm_finiteRankProperConeOfOp (T : finiteRankSubalgebra 𝕜 H) :
    ‖finiteRankProperConeOfOp T‖ = ‖(T : H →L[𝕜] H)‖ := by
  rw [FiniteRankProperCone.norm_eq_norm_op, finiteRankProperConeOp_finiteRankProperConeOfOp]; rfl
noncomputable instance FiniteRankProperCone.instNormedSpace :
    NormedSpace 𝕜 (FiniteRankProperCone 𝕜 H) :=
  { one_smul := fun _ ↦ finiteRankProperConeOp_injective (by simp),
    mul_smul := fun _ _ _ ↦ finiteRankProperConeOp_injective (by simp [mul_smul]),
    smul_zero := fun _ ↦ finiteRankProperConeOp_injective (by simp),
    smul_add := fun _ _ _ ↦ finiteRankProperConeOp_injective (by simp [smul_add]),
    add_smul := fun _ _ _ ↦ finiteRankProperConeOp_injective (by simp [add_smul]),
    zero_smul := fun _ ↦ finiteRankProperConeOp_injective (by simp),
    norm_smul_le := fun c δ ↦ by
      simpa [FiniteRankProperCone.norm_eq_norm_op] using norm_smul_le c (finiteRankProperConeOp δ) }
noncomputable instance FiniteRankProperCone.instSMulCommClass :
    SMulCommClass 𝕜 (FiniteRankProperCone 𝕜 H) (FiniteRankProperCone 𝕜 H) :=
  ⟨fun _ _ _ ↦ finiteRankProperConeOp_injective (by simp [smul_mul_assoc])⟩
noncomputable instance FiniteRankProperCone.instIsScalarTower :
    IsScalarTower 𝕜 (FiniteRankProperCone 𝕜 H) (FiniteRankProperCone 𝕜 H) :=
  ⟨fun _ _ _ ↦ finiteRankProperConeOp_injective (by simp [mul_smul_comm])⟩
/-- Ring isomorphism $F\mathscr{P}(H) \simeq+* \mathcal{S}^{\mathrm{op}}$ (`380–385`). -/
noncomputable def finiteRankProperConeRingEquivOp :
    FiniteRankProperCone 𝕜 H ≃+* (finiteRankSubalgebra 𝕜 H)ᵐᵒᵖ :=
  { toFun := fun δ ↦ MulOpposite.op (finiteRankProperConeOp δ), invFun := fun T ↦
      finiteRankProperConeOfOp T.unop, left_inv := finiteRankProperConeOfOp_finiteRankProperConeOp,
    right_inv := fun _ ↦ MulOpposite.unop_injective (by simp),
    map_mul' := fun _ _ ↦ by simp, map_add' := fun _ _ ↦ by simp }
@[simp, grind =] theorem finiteRankProperConeRingEquivOp_apply (δ : FiniteRankProperCone 𝕜 H) :
    finiteRankProperConeRingEquivOp δ = MulOpposite.op (finiteRankProperConeOp δ) := by rfl
@[simp, grind =] theorem finiteRankProperConeRingEquivOp_symm_apply
    (T : (finiteRankSubalgebra 𝕜 H)ᵐᵒᵖ) :
    finiteRankProperConeRingEquivOp.symm T = finiteRankProperConeOfOp T.unop := by rfl
/-- Linear isometry $F\mathscr{P}(H) \simeqₗᵢ[\mathbf{K}] \mathcal{S}$ (`380–385`). -/
noncomputable def finiteRankProperConeLinearIsometryEquiv :
    FiniteRankProperCone 𝕜 H ≃ₗᵢ[𝕜] finiteRankSubalgebra 𝕜 H :=
  { toFun := finiteRankProperConeOp, invFun := finiteRankProperConeOfOp,
    left_inv := finiteRankProperConeOfOp_finiteRankProperConeOp,
    right_inv := finiteRankProperConeOp_finiteRankProperConeOfOp,
    map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp, norm_map' := fun _ ↦ by simp }
@[simp, grind =] theorem finiteRankProperConeLinearIsometryEquiv_apply
    (δ : FiniteRankProperCone 𝕜 H) :
    finiteRankProperConeLinearIsometryEquiv δ = finiteRankProperConeOp δ := by rfl
@[simp, grind =] theorem finiteRankProperConeLinearIsometryEquiv_symm_apply
    (T : finiteRankSubalgebra 𝕜 H) :
    finiteRankProperConeLinearIsometryEquiv.symm T = finiteRankProperConeOfOp T := by rfl
theorem tendsto_iff_properConeConvergesTo (δ : ℕ → FiniteRankProperCone 𝕜 H)
    (δlim : FiniteRankProperCone 𝕜 H) : Filter.Tendsto δ Filter.atTop (nhds δlim) ↔
      ProperConeConvergesTo (fun n ↦ (δ n).toBoundedProperCone) δlim.toBoundedProperCone := by
  rw [tendsto_iff_norm_sub_tendsto_zero, properConeConvergesTo_iff]; exact Filter.tendsto_congr
    fun n ↦ by rw [FiniteRankProperCone.norm_eq_norm_op, finiteRankProperConeOp_sub]; rfl
/-- Compact approximation inside $F\mathscr{P}(H)$ (`sn-article.tex:378`). -/
theorem exists_finiteRankProperCone_tendsto_of_isCompactOperator {𝕜' H' : Type*}
    [RCLike 𝕜'] [NormedAddCommGroup H'] [InnerProductSpace 𝕜' H'] [CompleteSpace H']
    [Fact (¬ FiniteDimensional 𝕜' H')] {T : H' →L[𝕜'] H'} (hT : IsCompactOperator T)
    (hker : LinearMap.ker (T : H' →ₗ[𝕜'] H') ≠ ⊥) :
    ∃ δseq : ℕ → FiniteRankProperCone 𝕜' H', ProperConeConvergesTo
      (fun n ↦ (δseq n).toBoundedProperCone)
      (boundedProperConeOfOp T (range_ne_top_of_isCompactOperator Fact.out hT) hker) := by
  obtain ⟨S, _, _, hconv⟩ :=
    exists_finiteRank_convergesTo_boundedProperCone_of_isCompactOperator Fact.out hT hker
  exact ⟨fun n ↦ finiteRankProperConeOfOp (S n), by simpa [properConeConvergesTo_iff,
    finiteRankProperConeOfOp_def, boundedProperConeOp_boundedProperConeOfOp] using hconv⟩
end InfiniteDimAlgebra
/-- Inclusion of finite-dimensional subspaces into $\mathscr{P}(H)$ in infinite dimension. -/
@[expose] def FinDimSubspaceCat.toProperSubspaceCat {𝕜' H' : Type*} [Field 𝕜'] [AddCommGroup H']
    [Module 𝕜' H'] (hinf : ¬ FiniteDimensional 𝕜' H') (M : FinDimSubspaceCat 𝕜' H') :
    ProperSubspaceCat 𝕜' H' := ⟨M.toSubmodule, fun ht ↦ let _ := M.finiteDimensional
  hinf (LinearEquiv.ofTop M.toSubmodule ht).finiteDimensional⟩
@[simp, grind =] theorem FinDimSubspaceCat.toProperSubspaceCat_toSubmodule {𝕜' H' : Type*}
    [Field 𝕜'] [AddCommGroup H'] [Module 𝕜' H'] (hinf : ¬ FiniteDimensional 𝕜' H')
    (M : FinDimSubspaceCat 𝕜' H') : (M.toProperSubspaceCat hinf).toSubmodule = M.toSubmodule := rfl
theorem finiteRankProperCone_restrict_eq_coneOfFiniteRankOp [Fact (¬ FiniteDimensional 𝕜 H)]
    (T : finiteRankSubalgebra 𝕜 H) :
    (finiteRankProperConeOfOp T).toBoundedProperCone.toCone.vertex.toSubmodule =
        (coneOfFiniteRankOp (toFiniteRankLinearOp T)).vertex.toSubmodule ∧
      ∀ (M : FinDimSubspaceCat 𝕜 H) (x : M.toSubmodule),
        (ProperSubspaceCat.hom ((finiteRankProperConeOfOp T).toBoundedProperCone.toCone.app
          (M.toProperSubspaceCat Fact.out)) x : H) =
        (FinDimSubspaceCat.hom ((coneOfFiniteRankOp (toFiniteRankLinearOp T)).app M) x : H) :=
  ⟨rfl, fun _ _ ↦ rfl⟩
end FiniteRankProperCones

section BoundedConeToProper
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [Fact (¬ FiniteDimensional 𝕜 H)]

/-- Normed-algebra isomorphism $\phi : B\mathscr{F}(H) \simeq_{\mathrm{na}} F\mathscr{P}(H)$
sending $\gamma^T \mapsto \delta^T$ (`sn-article.tex:384`). -/
noncomputable def boundedConeToFiniteRankProperConeNonUnitalAlgEquiv :
    BoundedCone 𝕜 H ≃ₙₐ[𝕜] FiniteRankProperCone 𝕜 H where
  toFun γ := finiteRankProperConeOfOp (boundedConeOp γ)
  invFun δ := boundedConeOfOp (finiteRankProperConeOp δ)
  left_inv := fun _ ↦ by simp
  right_inv := fun _ ↦ by simp
  map_mul' γ₁ γ₂ := by
    simp only [BoundedCone.boundedConeOp_mul, finiteRankProperConeOfOp_mul]
  map_add' γ₁ γ₂ := by
    simp only [BoundedCone.boundedConeOp_add, finiteRankProperConeOfOp_add]
  map_smul' c γ := by
    simp only [BoundedCone.boundedConeOp_smul, finiteRankProperConeOfOp_smul]

@[simp, grind =]
theorem boundedConeToFiniteRankProperConeNonUnitalAlgEquiv_apply (γ : BoundedCone 𝕜 H) :
    boundedConeToFiniteRankProperConeNonUnitalAlgEquiv γ =
      finiteRankProperConeOfOp (boundedConeOp γ) := by rfl

@[simp, grind =]
theorem boundedConeToFiniteRankProperConeNonUnitalAlgEquiv_symm_apply
    (δ : FiniteRankProperCone 𝕜 H) :
    boundedConeToFiniteRankProperConeNonUnitalAlgEquiv.symm δ =
      boundedConeOfOp (finiteRankProperConeOp δ) := by rfl

@[grind =]
theorem boundedConeToFiniteRankProperCone_boundedConeOfOp (T : finiteRankSubalgebra 𝕜 H) :
    boundedConeToFiniteRankProperConeNonUnitalAlgEquiv (boundedConeOfOp T) =
      finiteRankProperConeOfOp T := by simp

theorem norm_boundedConeToFiniteRankProperCone (γ : BoundedCone 𝕜 H) :
    ‖boundedConeToFiniteRankProperConeNonUnitalAlgEquiv γ‖ = ‖γ‖ := by
  simp only [boundedConeToFiniteRankProperConeNonUnitalAlgEquiv_apply,
    norm_finiteRankProperConeOfOp, BoundedCone.norm_def]

theorem isometry_boundedConeToFiniteRankProperConeNonUnitalAlgEquiv :
    Isometry (boundedConeToFiniteRankProperConeNonUnitalAlgEquiv (𝕜 := 𝕜) (H := H)) := by
  refine Isometry.of_dist_eq fun γ₁ γ₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_boundedConeToFiniteRankProperCone (γ₁ - γ₂)

/-- Linear isometric equivalence $\phi : B\mathscr{F}(H) \simeq_{\mathrm{li}} F\mathscr{P}(H)$
(`sn-article.tex:384`). -/
noncomputable def boundedConeToFiniteRankProperConeLinearIsometryEquiv :
    BoundedCone 𝕜 H ≃ₗᵢ[𝕜] FiniteRankProperCone 𝕜 H where
  toFun γ := finiteRankProperConeOfOp (boundedConeOp γ)
  invFun δ := boundedConeOfOp (finiteRankProperConeOp δ)
  left_inv := fun _ ↦ by simp
  right_inv := fun _ ↦ by simp
  map_add' γ₁ γ₂ := by
    simp only [BoundedCone.boundedConeOp_add, finiteRankProperConeOfOp_add]
  map_smul' c γ := by
    simp only [BoundedCone.boundedConeOp_smul, finiteRankProperConeOfOp_smul, RingHom.id_apply]
  norm_map' γ := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      norm_finiteRankProperConeOfOp, BoundedCone.norm_def]

@[simp, grind =]
theorem boundedConeToFiniteRankProperConeLinearIsometryEquiv_apply (γ : BoundedCone 𝕜 H) :
    boundedConeToFiniteRankProperConeLinearIsometryEquiv γ =
      finiteRankProperConeOfOp (boundedConeOp γ) := by rfl

@[simp, grind =]
theorem boundedConeToFiniteRankProperConeLinearIsometryEquiv_symm_apply
    (δ : FiniteRankProperCone 𝕜 H) :
    boundedConeToFiniteRankProperConeLinearIsometryEquiv.symm δ =
      boundedConeOfOp (finiteRankProperConeOp δ) := by rfl

end BoundedConeToProper

/-! ### 5. Non-Vacuity Witness on $\ell^2(\mathbb{N}, \mathbb{C})$ -/
/-- Intended-domain witness on `ℓ²(ℕ, ℂ)`. -/
theorem l2NatComplex_properCone_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ∃ (T : H →L[ℂ] H) (hT : T ∈ finiteRankSubalgebra ℂ H), IsCompactOperator T ∧
      (T : H →ₗ[ℂ] H).IsSymmetric ∧ LinearMap.ker (T : H →ₗ[ℂ] H) ≠ ⊥ ∧
      LinearMap.range (T : H →ₗ[ℂ] H) ≠ ⊤ ∧
      let _ : Fact (¬ FiniteDimensional ℂ H) := ⟨lp.not_finiteDimensional_l2_nat_complex⟩
      ‖finiteRankProperConeOfOp ⟨T, hT⟩‖ ≠ 0 ∧
      IsOperatorCone ((T - (1 : ℂ) • 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) ∧
      Module.End.HasEigenvalue (T : Module.End ℂ H) 1 ∧
      ∃ (δseq : ℕ → FiniteRankProperCone ℂ H) (hr : LinearMap.range (T : H →ₗ[ℂ] H) ≠ ⊤)
        (hk : LinearMap.ker (T : H →ₗ[ℂ] H) ≠ ⊥), ProperConeConvergesTo
          (fun n ↦ (δseq n).toBoundedProperCone) (boundedProperConeOfOp T hr hk) := by
  intro H; let _ : Fact (¬ FiniteDimensional ℂ H) := ⟨lp.not_finiteDimensional_l2_nat_complex⟩
  let e₀ : H := lp.single 2 0 (1 : ℂ); let S := FinDimSubspaceCat.spanSingleton ℂ e₀
  let P := starProjSubalgebra S; let T : H →L[ℂ] H := P
  have hTcomp := ContinuousLinearMap.isCompactOperator_of_mem_finiteRankTwoSidedIdeal P.2
  have hTsymm := S.toSubmodule.starProjection_isSymmetric
  have hTe₀ : T e₀ = e₀ := S.toSubmodule.starProjection_eq_self_iff.mpr (by simp [S])
  have hker := ker_ne_bot_of_hasFiniteRange lp.not_finiteDimensional_l2_nat_complex
    (mem_finiteRankSubalgebra_iff.mp P.2)
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congrArg (fun f : H ↦ f 0) h0
  have heig1 : Module.End.HasEigenvalue (T : Module.End ℂ H) 1 :=
    Module.End.hasEigenvalue_iff.mpr fun hb ↦ he₀ ((Submodule.mem_bot ℂ).mp
      (hb ▸ Module.End.mem_eigenspace_iff.mpr (hTe₀.trans (one_smul ℂ e₀).symm)))
  obtain ⟨δseq, hconv⟩ := exists_finiteRankProperCone_tendsto_of_isCompactOperator hTcomp hker
  exact ⟨T, P.2, hTcomp, hTsymm, hker, range_ne_top_of_hasFiniteRange
    lp.not_finiteDimensional_l2_nat_complex (mem_finiteRankSubalgebra_iff.mp P.2),
    by simpa using fun h0 ↦ he₀ (by simpa [h0] using hTe₀.symm),
    (hasEigenvalue_iff_isOperatorCone_sub_of_isSymmetric hTsymm 1).mp heig1, heig1, δseq, _,
    hker, hconv⟩
end Papers.arxiv_2606_17796
