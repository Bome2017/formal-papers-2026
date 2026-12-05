module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "On $q$-pre-Lie
   algebras", arXiv:2607.08389v3, https://arxiv.org/abs/2607.08389. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08389/README.md.
-/

public import PaperLib.Algebra.Lie.DeltaDerivation.Basic
public import Papers.arxiv_2607_08389.OOperators
public import Papers.arxiv_2607_08389.Sl2RootGraded

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility

/-!
# Parametrization and Isomorphism Criterion on $\mathfrak{sl}_2(\mathbb{C})$ (Section 4.2)

Formalizes Proposition `\ref{prop:sl2-existence-parametrization}`, Proposition
`\ref{prop:sl2-same-structure}`, the
isomorphism criterion (`\label{eq:isomorphism-criterion}`, lines 1714–1748), and the
non-root-graded compatible `(-1)`-pre-Lie example (lines 1707–1713) on
$\mathfrak{sl}_2(\mathbb{C})$ from Section 4.2 of Chengyang Lu and Yanyong Hong, "On $q$-pre-Lie
algebras" (`arXiv:2607.08389v3`), proved over standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_08389

open LieAlgebra LieModule LinearMap Module

section QDerivMul

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- The bilinear product `a ∘_φ b := q⁻¹ • φ.symm ⁅a, φ b⁆` induced by `q : ℂ` and a linear
automorphism `φ : L ≃ₗ[ℂ] L`. -/
noncomputable def sl2QDerivMul (q : ℂ) (φ : L ≃ₗ[ℂ] L) : L →ₗ[ℂ] L →ₗ[ℂ] L where
  toFun a := q⁻¹ • (φ.symm.toLinearMap.comp ((LieAlgebra.ad ℂ L a).comp φ.toLinearMap))
  map_add' a₁ a₂ := by
    ext b
    change q⁻¹ • φ.symm ⁅a₁ + a₂, φ b⁆ = q⁻¹ • φ.symm ⁅a₁, φ b⁆ + q⁻¹ • φ.symm ⁅a₂, φ b⁆
    rw [add_lie, map_add, smul_add]
  map_smul' r a := by
    ext b
    change q⁻¹ • φ.symm ⁅r • a, φ b⁆ = r • (q⁻¹ • φ.symm ⁅a, φ b⁆)
    rw [smul_lie, map_smul, smul_comm]

/-- Definitional unfolding of `sl2QDerivMul`. -/
theorem sl2QDerivMul_def (q : ℂ) (φ : L ≃ₗ[ℂ] L) (a : L) :
    sl2QDerivMul q φ a =
      q⁻¹ • (φ.symm.toLinearMap.comp ((LieAlgebra.ad ℂ L a).comp φ.toLinearMap)) := by
  unfold sl2QDerivMul; rfl

/-- Evaluation formula for `sl2QDerivMul`. -/
@[simp] theorem sl2QDerivMul_apply (q : ℂ) (φ : L ≃ₗ[ℂ] L) (a b : L) :
    sl2QDerivMul q φ a b = q⁻¹ • φ.symm ⁅a, φ b⁆ := by
  unfold sl2QDerivMul; rfl

/-- When `q = 2` and `φ = k • id` with `k ≠ 0`, `sl2QDerivMul 2 φ` agrees with `halfBracketMul`. -/
theorem sl2QDerivMul_eq_halfBracketMul_of_smul_id {φ : L ≃ₗ[ℂ] L} {k : ℂ} (hk : k ≠ 0)
    (hφ : φ.toLinearMap = k • LinearMap.id) :
    sl2QDerivMul (2 : ℂ) φ = halfBracketMul (k := ℂ) (L := L) := by
  have hφ_apply : ∀ x : L, φ x = k • x := fun x ↦ by simpa using LinearMap.congr_fun hφ x
  have hsymm : ∀ y : L, φ.symm y = k⁻¹ • y := fun y ↦ by
    apply φ.injective
    rw [φ.apply_symm_apply, hφ_apply, smul_smul, mul_inv_cancel₀ hk, one_smul]
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
  rw [sl2QDerivMul_apply, halfBracketMul_apply, hφ_apply, lie_smul, map_smul, hsymm, smul_smul,
    smul_smul, mul_assoc, mul_inv_cancel₀ hk, mul_one]

end QDerivMul

section SchurLemma

/-- Schur's lemma on finite-dimensional irreducible complex Lie modules: every `L`-module
endomorphism is a scalar multiple of the identity. -/
theorem lieModuleHom_eq_smul_id_of_isIrreducible {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    [FiniteDimensional ℂ M] [hIrr : LieModule.IsIrreducible ℂ L M] (f : M →ₗ⁅ℂ,L⁆ M) :
    ∃ lam : ℂ, (f : M →ₗ[ℂ] M) = lam • LinearMap.id := by
  have hnt : Nontrivial M := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hIrr.bot_ne_top (SetLike.ext fun x ↦ by simp [Subsingleton.elim x 0])
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (f : M →ₗ[ℂ] M)
  obtain ⟨v, hv_mem, hv_ne⟩ := hlam.exists_hasEigenvector
  let E : LieSubmodule ℂ L M :=
    { carrier := {x : M | f x = lam • x}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        change f (x + y) = lam • (x + y); rw [map_add, hx, hy, smul_add]
      smul_mem' := fun c {x} hx ↦ by
        change f (c • x) = lam • (c • x); rw [map_smul, hx, smul_comm]
      lie_mem := fun {a x} hx ↦ by
        change f ⁅a, x⁆ = lam • ⁅a, x⁆; rw [f.map_lie, hx, lie_smul] }
  have hE_ne_bot : E ≠ ⊥ := fun hbot ↦ by
    have hvE : v ∈ E := Module.End.mem_eigenspace_iff.mp hv_mem
    rw [hbot, LieSubmodule.mem_bot] at hvE
    exact hv_ne hvE
  have hE_top : E = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top E).resolve_left hE_ne_bot
  refine ⟨lam, LinearMap.ext fun x ↦ ?_⟩
  have hxE : x ∈ E := by rw [hE_top]; trivial
  exact hxE

/-- Specialization of Schur's lemma to `sl₂(ℂ)`: any linear automorphism commuting with `ad(a)`
for all `a ∈ sl₂(ℂ)` is a nonzero scalar multiple of the identity. -/
theorem sl2_ad_comm_equiv_eq_smul_id
    (g : SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ)
    (hcomm : ∀ a b : SpecialLinear.sl (Fin 2) ℂ, g ⁅a, b⁆ = ⁅a, g b⁆) :
    ∃ lam : ℂ, lam ≠ 0 ∧ g.toLinearMap = lam • LinearMap.id := by
  have : LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpecialLinear.sl (Fin 2) ℂ) :=
    sl2_adjoint_isIrreducible
  let f : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ,SpecialLinear.sl (Fin 2) ℂ⁆
      SpecialLinear.sl (Fin 2) ℂ :=
    { toLinearMap := g.toLinearMap, map_lie' := fun {a b} ↦ hcomm a b }
  obtain ⟨lam, hlam⟩ := lieModuleHom_eq_smul_id_of_isIrreducible f
  refine ⟨lam, fun h0 ↦ ?_, hlam⟩
  have hh1 : g sl2H1 = 0 := by simpa [f, h0] using LinearMap.congr_fun hlam sl2H1
  exact sl2H1_ne_zero (g.injective (by rw [hh1, map_zero]))

end SchurLemma

section ExistenceParametrization

/-- Backward direction of Proposition `\ref{prop:sl2-existence-parametrization}`: any invertible
`q⁻¹`-derivation `φ` of a complex Lie algebra `L` induces a compatible `q`-pre-Lie algebra
structure `sl2QDerivMul q φ` on `L`. -/
theorem isCompatibleQPreLie_sl2QDerivMul {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {q : ℂ} (hq : q ≠ 0) {φ : L ≃ₗ[ℂ] L}
    (hφ : LieAlgebra.IsDeltaDerivation q⁻¹ φ.toLinearMap) :
    IsCompatibleQPreLie q (sl2QDerivMul q φ) := by
  have hcomm : ∀ a b : L, commBracket (sl2QDerivMul q φ) a b = ⁅a, b⁆ := fun a b ↦ by
    apply φ.injective
    rw [commBracket_apply, sl2QDerivMul_apply, sl2QDerivMul_apply, map_sub, map_smul, map_smul,
      φ.apply_symm_apply, φ.apply_symm_apply, ← smul_sub, ← lie_skew b (φ a), sub_neg_eq_add,
      add_comm]
    exact (hφ a b).symm
  have hlie : IsLieAdmissible (sl2QDerivMul q φ) := fun a b c ↦ by
    simp only [cyclicSum_apply, hcomm]; exact lie_jacobi a b c
  have hqmul : ∀ a b : L, q • sl2QDerivMul q φ a b = φ.symm ⁅a, φ b⁆ := fun a b ↦ by
    rw [sl2QDerivMul_apply, smul_smul, mul_inv_cancel₀ hq, one_smul]
  rw [isCompatibleQPreLie_def]
  refine ⟨(isQPreLie_iff_lieModule hq (sl2QDerivMul q φ)).mpr ⟨hlie, fun a b c ↦ ?_⟩, hcomm⟩
  rw [hcomm a b, hqmul, hqmul, hqmul, hqmul, hqmul, φ.apply_symm_apply, φ.apply_symm_apply,
    ← map_sub, lie_lie]

/-- Private type synonym equipping `sl₂(ℂ)` with the scaled left-multiplication `sl₂(ℂ)`-action
`a ↦ q • mul a`, avoiding instance diamonds with the adjoint representation. -/
private def Sl2ScaledRep {q : ℂ}
    {mul : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      SpecialLinear.sl (Fin 2) ℂ} (_hmul : IsCompatibleQPreLie q mul) :=
  SpecialLinear.sl (Fin 2) ℂ

section Sl2ScaledRepInstances

variable {q : ℂ}
  {mul : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
    SpecialLinear.sl (Fin 2) ℂ} {hmul : IsCompatibleQPreLie q mul}

private instance instAddCommGroupSl2ScaledRep : AddCommGroup (Sl2ScaledRep hmul) :=
  inferInstanceAs (AddCommGroup (SpecialLinear.sl (Fin 2) ℂ))
private instance instModuleSl2ScaledRep : Module ℂ (Sl2ScaledRep hmul) :=
  inferInstanceAs (Module ℂ (SpecialLinear.sl (Fin 2) ℂ))
private instance instFiniteDimensionalSl2ScaledRep : FiniteDimensional ℂ (Sl2ScaledRep hmul) :=
  inferInstanceAs (FiniteDimensional ℂ (SpecialLinear.sl (Fin 2) ℂ))

private def sl2ScaledRepEquiv (hmul : IsCompatibleQPreLie q mul) :
    Sl2ScaledRep hmul ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ :=
  LinearEquiv.refl ℂ (SpecialLinear.sl (Fin 2) ℂ)

private instance instLieRingModuleSl2ScaledRep :
    LieRingModule (SpecialLinear.sl (Fin 2) ℂ) (Sl2ScaledRep hmul) where
  bracket a x := (sl2ScaledRepEquiv hmul).symm (q • mul a (sl2ScaledRepEquiv hmul x))
  add_lie a b x := (sl2ScaledRepEquiv hmul).injective <| by
    simp only [map_add, LinearEquiv.apply_symm_apply, LinearMap.add_apply, smul_add]
  lie_add a x y := (sl2ScaledRepEquiv hmul).injective <| by
    simp only [map_add, LinearEquiv.apply_symm_apply, smul_add]
  leibniz_lie a b x := (sl2ScaledRepEquiv hmul).injective <| by
    simp only [map_add, LinearEquiv.apply_symm_apply]
    have hrep := ((isQPreLie_iff_lieModule hmul.ne_zero mul).mp hmul.isQPreLie).2 a b
      (sl2ScaledRepEquiv hmul x)
    rw [((isCompatibleQPreLie_def q mul).mp hmul).2 a b] at hrep
    exact eq_add_of_sub_eq hrep.symm

private lemma sl2ScaledRepEquiv_lie (a : SpecialLinear.sl (Fin 2) ℂ) (x : Sl2ScaledRep hmul) :
    sl2ScaledRepEquiv hmul ⁅a, x⁆ = q • mul a (sl2ScaledRepEquiv hmul x) :=
  (sl2ScaledRepEquiv hmul).apply_symm_apply _

private instance instLieModuleSl2ScaledRep :
    LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) (Sl2ScaledRep hmul) where
  smul_lie c a x := (sl2ScaledRepEquiv hmul).injective <| by
    rw [sl2ScaledRepEquiv_lie, map_smul, LinearMap.smul_apply, smul_comm,
      ← sl2ScaledRepEquiv_lie, ← map_smul]
  lie_smul c a x := (sl2ScaledRepEquiv hmul).injective <| by
    rw [sl2ScaledRepEquiv_lie, map_smul, map_smul, smul_comm, ← sl2ScaledRepEquiv_lie, ← map_smul]

private lemma sl2_finrank_eq_three : Module.finrank ℂ (SpecialLinear.sl (Fin 2) ℂ) = 3 := by
  rw [Module.finrank_eq_card_basis (TauCeti.slFinTwoBasis ℂ), Fintype.card_fin]

private lemma sl2ScaledRep_finrank_eq_three (hmul : IsCompatibleQPreLie q mul) :
    Module.finrank ℂ (Sl2ScaledRep hmul) = 3 := by
  rw [(sl2ScaledRepEquiv hmul).finrank_eq, sl2_finrank_eq_three]

private lemma sl2_lie_eq_zero_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    (hdim : Module.finrank ℂ V = 1) (a : SpecialLinear.sl (Fin 2) ℂ) (x : V) : ⁅a, x⁆ = 0 := by
  let b := Module.finBasisOfFinrankEq ℂ V hdim
  have hv_span : ∀ y : V, ∃ c : ℂ, c • b 0 = y := fun y ↦
    ⟨b.repr y 0, by simpa using b.sum_repr y⟩
  have hbr : ∀ u w : SpecialLinear.sl (Fin 2) ℂ, ⁅⁅u, w⁆, b 0⁆ = 0 := fun u w ↦ by
    obtain ⟨cu, hcu⟩ := hv_span ⁅u, b 0⁆; obtain ⟨cw, hcw⟩ := hv_span ⁅w, b 0⁆
    rw [lie_lie, ← hcw, ← hcu, lie_smul, lie_smul, ← hcu, ← hcw, smul_smul, smul_smul,
      mul_comm cw cu, sub_self]
  have hh1 : ⁅sl2H1, b 0⁆ = 0 := by rw [← lie_sl2E12_sl2E21]; exact hbr sl2E12 sl2E21
  have he12 : ⁅sl2E12, b 0⁆ = 0 := by
    have h := hbr sl2H1 sl2E12; rw [lie_sl2H1_sl2E12, smul_lie] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have he21 : ⁅sl2E21, b 0⁆ = 0 := by
    have h := hbr sl2H1 sl2E21; rw [lie_sl2H1_sl2E21, neg_lie, smul_lie, neg_eq_zero] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hav : ⁅a, b 0⁆ = 0 := by
    conv_lhs => rw [sl2_eq_smul_add a]
    simp only [add_lie, smul_lie, he12, he21, hh1, smul_zero, add_zero]
  obtain ⟨c, rfl⟩ := hv_span x; rw [lie_smul, hav, smul_zero]

private lemma sl2ScaledRep_isIrreducible (hmul : IsCompatibleQPreLie q mul) :
    LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) (Sl2ScaledRep hmul) := by
  have : Nontrivial (Sl2ScaledRep hmul) :=
    ⟨⟨(sl2ScaledRepEquiv hmul).symm sl2H1, 0, fun h ↦
      sl2H1_ne_zero (by simpa using congrArg (sl2ScaledRepEquiv hmul) h)⟩⟩
  have toSub_isCompl : ∀ {A B : LieSubmodule ℂ (SpecialLinear.sl (Fin 2) ℂ) (Sl2ScaledRep hmul)},
      IsCompl A B → IsCompl A.toSubmodule B.toSubmodule := fun hC ↦
    ⟨disjoint_iff.mpr (by rw [← LieSubmodule.inf_toSubmodule, hC.inf_eq_bot]; rfl),
     codisjoint_iff.mpr (by rw [← LieSubmodule.sup_toSubmodule, hC.sup_eq_top]; rfl)⟩
  have finrank_pos : ∀ M : LieSubmodule ℂ (SpecialLinear.sl (Fin 2) ℂ) (Sl2ScaledRep hmul),
      M ≠ ⊥ → 0 < Module.finrank ℂ M.toSubmodule := fun M hM ↦ by
    rw [Module.finrank_pos_iff (R := ℂ)]
    obtain ⟨x, hxM, hx0⟩ : ∃ x ∈ M, x ≠ 0 := by
      by_contra! hcon
      exact hM (le_antisymm (fun y hy ↦ (LieSubmodule.mem_bot _).mpr (hcon y hy)) bot_le)
    exact ⟨⟨⟨x, hxM⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  by_contra hN_top
  obtain ⟨N', hcompl⟩ := TauCeti.exists_isCompl_sl_fin_two N
  have hsum : Module.finrank ℂ N.toSubmodule + Module.finrank ℂ N'.toSubmodule = 3 := by
    have h := Submodule.finrank_add_eq_of_isCompl (toSub_isCompl hcompl)
    rwa [sl2ScaledRep_finrank_eq_three hmul] at h
  have hN_pos := finrank_pos N hN
  have hN'_pos := finrank_pos N' fun hbot ↦ hN_top (by simpa [hbot] using hcompl.sup_eq_top)
  obtain ⟨N₁, N₂, hC, hdim1⟩ :
      ∃ N₁ N₂ : LieSubmodule ℂ (SpecialLinear.sl (Fin 2) ℂ) (Sl2ScaledRep hmul),
        IsCompl N₁ N₂ ∧ Module.finrank ℂ N₁.toSubmodule = 1 :=
    if h1 : Module.finrank ℂ N.toSubmodule = 1 then ⟨N, N', hcompl, h1⟩
    else ⟨N', N, hcompl.symm, by omega⟩
  have hC_sub := toSub_isCompl hC
  let p := N₁.toSubmodule.projectionOnto N₂.toSubmodule hC_sub
  let p' := p.comp (sl2ScaledRepEquiv hmul).symm.toLinearMap
  have hp_lie : ∀ (a : SpecialLinear.sl (Fin 2) ℂ) (x : Sl2ScaledRep hmul), p ⁅a, x⁆ = 0 := by
    intro a x
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ N₁.toSubmodule ⊔ N₂.toSubmodule by rw [hC_sub.sup_eq_top]; trivial)
    have hx₁_zero : ⁅a, x₁⁆ = 0 :=
      congrArg Subtype.val (sl2_lie_eq_zero_of_finrank_eq_one (V := N₁) hdim1 a ⟨x₁, hx₁⟩)
    rw [lie_add, hx₁_zero, zero_add]
    exact Submodule.projectionOnto_apply_right hC_sub ⟨⁅a, x₂⁆, N₂.lie_mem hx₂⟩
  have hp_mul : ∀ a b : SpecialLinear.sl (Fin 2) ℂ, p' (mul a b) = 0 := fun a b ↦ by
    have hlie := hp_lie a ((sl2ScaledRepEquiv hmul).symm b)
    have heq : ⁅a, (sl2ScaledRepEquiv hmul).symm b⁆ =
        (sl2ScaledRepEquiv hmul).symm (q • mul a b) := (sl2ScaledRepEquiv hmul).injective <| by
      rw [sl2ScaledRepEquiv_lie, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have h : p' (q • mul a b) = 0 := by rw [heq] at hlie; exact hlie
    rw [map_smul] at h; exact (smul_eq_zero.mp h).resolve_left hmul.ne_zero
  have hp_br : ∀ a b : SpecialLinear.sl (Fin 2) ℂ, p' ⁅a, b⁆ = 0 := fun a b ↦ by
    rw [← ((isCompatibleQPreLie_iff q mul).mp hmul).2 a b, map_sub, hp_mul a b, hp_mul b a,
      sub_self]
  have hp_all : ∀ x : SpecialLinear.sl (Fin 2) ℂ, p' x = 0 := fun x ↦ by
    have hh1 : p' sl2H1 = 0 := by rw [← lie_sl2E12_sl2E21]; exact hp_br sl2E12 sl2E21
    have he12 : p' sl2E12 = 0 := by
      have h := hp_br sl2H1 sl2E12; rw [lie_sl2H1_sl2E12, map_smul] at h
      exact (smul_eq_zero.mp h).resolve_left (by norm_num)
    have he21 : p' sl2E21 = 0 := by
      have h := hp_br sl2H1 sl2E21; rw [lie_sl2H1_sl2E21, map_neg, map_smul, neg_eq_zero] at h
      exact (smul_eq_zero.mp h).resolve_left (by norm_num)
    conv_lhs => rw [sl2_eq_smul_add x]
    rw [map_add, map_add, map_smul, map_smul, map_smul, he12, he21, hh1,
      smul_zero, smul_zero, smul_zero, add_zero, add_zero]
  have hN₁_nt : Nontrivial N₁.toSubmodule := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : N₁.toSubmodule)
  have h1 : p v.1 = v := Submodule.projectionOnto_apply_left hC_sub v
  have h2 : p v.1 = p' (sl2ScaledRepEquiv hmul v.1) := by simp [p']
  rw [h2, hp_all] at h1; exact hv_ne h1.symm

end Sl2ScaledRepInstances

/-- Forward direction of Proposition `\ref{prop:sl2-existence-parametrization}`: every compatible
`q`-pre-Lie algebra structure on `sl₂(ℂ)` arises from an invertible `q⁻¹`-derivation `φ` via
`sl2QDerivMul q φ`. -/
theorem exists_equiv_isDeltaDerivation_of_isCompatibleQPreLie_sl2 {q : ℂ}
    {mul : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      SpecialLinear.sl (Fin 2) ℂ} (hmul : IsCompatibleQPreLie q mul) :
    ∃ φ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ,
      LieAlgebra.IsDeltaDerivation q⁻¹ φ.toLinearMap ∧ mul = sl2QDerivMul q φ := by
  have : LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) (Sl2ScaledRep hmul) :=
    sl2ScaledRep_isIrreducible hmul
  have : LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpecialLinear.sl (Fin 2) ℂ) :=
    sl2_adjoint_isIrreducible
  obtain ⟨e₁⟩ := sl2_irreducible_iso_sl2Std (V := Sl2ScaledRep hmul) (m := 2)
    (sl2ScaledRep_finrank_eq_three hmul)
  obtain ⟨e₂⟩ := sl2_irreducible_iso_sl2Std (V := SpecialLinear.sl (Fin 2) ℂ) (m := 2)
    sl2_finrank_eq_three
  let e : Sl2ScaledRep hmul ≃ₗ⁅ℂ,SpecialLinear.sl (Fin 2) ℂ⁆ SpecialLinear.sl (Fin 2) ℂ :=
    e₁.trans e₂.symm
  let φ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ :=
    (sl2ScaledRepEquiv hmul).symm.trans e.toLinearEquiv
  have hφ_action : ∀ a b : SpecialLinear.sl (Fin 2) ℂ, φ (q • mul a b) = ⁅a, φ b⁆ :=
    fun a b ↦ e.map_lie a b
  have hmul_eq : mul = sl2QDerivMul q φ := by
    refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
    rw [sl2QDerivMul_apply]; apply φ.injective; rw [map_smul, φ.apply_symm_apply]
    have h := hφ_action a b; rw [map_smul] at h
    rw [← h, smul_smul, inv_mul_cancel₀ hmul.ne_zero, one_smul]
  refine ⟨φ, fun a b ↦ ?_, hmul_eq⟩
  have hcomm := ((isCompatibleQPreLie_iff q mul).mp hmul).2 a b
  have h1 : q • φ ⁅a, b⁆ = ⁅φ a, b⁆ + ⁅a, φ b⁆ := by
    rw [← hcomm, ← map_smul, smul_sub, map_sub, hφ_action a b, hφ_action b a,
      ← lie_skew b (φ a), sub_neg_eq_add, add_comm]
  calc φ ⁅a, b⁆ = q⁻¹ • (q • φ ⁅a, b⁆) := by rw [smul_smul, inv_mul_cancel₀ hmul.ne_zero, one_smul]
    _ = q⁻¹ • (⁅φ a, b⁆ + ⁅a, φ b⁆) := by rw [h1]

/-- Proposition `\ref{prop:sl2-existence-parametrization}`: for `q ≠ 0`, `sl₂(ℂ)` admits a
compatible `q`-pre-Lie algebra structure iff it admits an invertible `q⁻¹`-derivation. -/
theorem exists_isCompatibleQPreLie_sl2_iff {q : ℂ} (hq : q ≠ 0) :
    (∃ mul : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
        SpecialLinear.sl (Fin 2) ℂ, IsCompatibleQPreLie q mul) ↔
      ∃ φ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ,
        LieAlgebra.IsDeltaDerivation q⁻¹ φ.toLinearMap :=
  ⟨fun ⟨_, hmul⟩ ↦ let ⟨φ, hφ, _⟩ := exists_equiv_isDeltaDerivation_of_isCompatibleQPreLie_sl2 hmul
    ⟨φ, hφ⟩,
   fun ⟨φ, hφ⟩ ↦ ⟨sl2QDerivMul q φ, isCompatibleQPreLie_sl2QDerivMul hq hφ⟩⟩

end ExistenceParametrization

section SameStructureAndIsomorphism

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Proposition `\ref{prop:sl2-same-structure}`: for `q ≠ 0` and invertible `q⁻¹`-derivations
`φ₁, φ₂` of `sl₂(ℂ)`, `sl2QDerivMul q φ₁ = sl2QDerivMul q φ₂` iff `φ₂ = lam • φ₁` (`lam ≠ 0`). -/
theorem sl2QDerivMul_eq_iff {q : ℂ} (hq : q ≠ 0)
    {φ₁ φ₂ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ}
    (h₁ : LieAlgebra.IsDeltaDerivation q⁻¹ φ₁.toLinearMap)
    (h₂ : LieAlgebra.IsDeltaDerivation q⁻¹ φ₂.toLinearMap) :
    sl2QDerivMul q φ₁ = sl2QDerivMul q φ₂ ↔
      ∃ lam : ℂ, lam ≠ 0 ∧ φ₂.toLinearMap = lam • φ₁.toLinearMap := by
  constructor
  · intro heq
    let g := φ₁.symm.trans φ₂
    have hcomm : ∀ a b : SpecialLinear.sl (Fin 2) ℂ, g ⁅a, b⁆ = ⁅a, g b⁆ := fun a b ↦ by
      have hL1 := compatibleLeftMulScaledHom_apply
        (isCompatibleQPreLie_sl2QDerivMul hq h₁) a (φ₁.symm b)
      have hL2 := compatibleLeftMulScaledHom_apply
        (isCompatibleQPreLie_sl2QDerivMul hq h₂) a (φ₁.symm b)
      have hqeq := congrArg (fun m ↦ q • m a (φ₁.symm b)) heq
      rw [← hL1, ← hL2] at hqeq
      rw [hL1, hL2, sl2QDerivMul_apply, sl2QDerivMul_apply, smul_smul, smul_smul,
        mul_inv_cancel₀ hq, one_smul, one_smul, φ₁.apply_symm_apply] at hqeq
      simpa [g] using congrArg φ₂ hqeq
    obtain ⟨lam, hlam, hg⟩ := sl2_ad_comm_equiv_eq_smul_id g hcomm
    exact ⟨lam, hlam, LinearMap.ext fun x ↦ by simpa [g] using LinearMap.congr_fun hg (φ₁ x)⟩
  · rintro ⟨lam, hlam, hφ₂⟩
    have hφ₂_apply : ∀ x, φ₂ x = lam • φ₁ x := fun x ↦ by simpa using LinearMap.congr_fun hφ₂ x
    have hφ₂_symm : ∀ y, φ₂.symm y = lam⁻¹ • φ₁.symm y := fun y ↦ φ₂.injective <| by
      rw [φ₂.apply_symm_apply, hφ₂_apply, map_smul, φ₁.apply_symm_apply, smul_smul,
        mul_inv_cancel₀ hlam, one_smul]
    refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
    rw [sl2QDerivMul_apply, sl2QDerivMul_apply, hφ₂_apply, lie_smul, map_smul, hφ₂_symm,
      smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hlam, mul_one]

/-- General `q ≠ 0` isomorphism criterion for `sl2QDerivMul`: two compatible `q`-pre-Lie algebra
structures on `sl₂(ℂ)` from invertible `q⁻¹`-derivations `φ₁, φ₂` are isomorphic iff
`φ₂ = lam • (ψ ∘ φ₁ ∘ ψ⁻¹)` for some `lam ≠ 0` and Lie automorphism `ψ` of `sl₂(ℂ)`. -/
theorem isQPreLieAlgEquiv_sl2QDerivMul_iff_of_ne_zero {q : ℂ} (hq : q ≠ 0)
    {φ₁ φ₂ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ}
    (h₁ : LieAlgebra.IsDeltaDerivation q⁻¹ φ₁.toLinearMap)
    (h₂ : LieAlgebra.IsDeltaDerivation q⁻¹ φ₂.toLinearMap) :
    IsQPreLieAlgEquiv (sl2QDerivMul q φ₁) (sl2QDerivMul q φ₂) ↔
      ∃ (lam : ℂ) (ψ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ),
        lam ≠ 0 ∧
          φ₂.toLinearMap =
            lam • (ψ.toLinearMap.comp (φ₁.toLinearMap.comp ψ.symm.toLinearMap)) := by
  have hc₁ := isCompatibleQPreLie_sl2QDerivMul hq h₁
  have hc₂ := isCompatibleQPreLie_sl2QDerivMul hq h₂
  rw [isQPreLieAlgEquiv_iff]
  constructor
  · rintro ⟨e, he⟩
    let ψ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ :=
      { e with
        map_lie' := fun {a b} ↦ by
          change e ⁅a, b⁆ = ⁅e a, e b⁆
          rw [← ((isCompatibleQPreLie_iff q _).mp hc₁).2 a b, map_sub, he a b, he b a,
            ((isCompatibleQPreLie_iff q _).mp hc₂).2 (e a) (e b)] }
    let g := φ₁.symm.trans (ψ.toLinearEquiv.trans (φ₂.trans ψ.symm.toLinearEquiv))
    have hcomm : ∀ a y : SpecialLinear.sl (Fin 2) ℂ, g ⁅a, y⁆ = ⁅a, g y⁆ := fun a y ↦ by
      have h : q • ψ (sl2QDerivMul q φ₁ a (φ₁.symm y)) =
          q • sl2QDerivMul q φ₂ (ψ a) (ψ (φ₁.symm y)) := congrArg (q • ·) (he a (φ₁.symm y))
      simp only [sl2QDerivMul_apply, map_smul, smul_smul, mul_inv_cancel₀ hq, one_smul,
        φ₁.apply_symm_apply] at h
      have h2 := congrArg (fun z ↦ ψ.symm (φ₂ z)) h
      simp only [φ₂.apply_symm_apply] at h2
      exact h2.trans
        (by simpa [g, ψ.symm_apply_apply] using ψ.symm.map_lie (ψ a) (φ₂ (ψ (φ₁.symm y))))
    obtain ⟨lam, hlam, hg⟩ := sl2_ad_comm_equiv_eq_smul_id g hcomm
    exact ⟨lam, ψ, hlam, LinearMap.ext fun z ↦ by
      simpa [g] using congrArg ψ (LinearMap.congr_fun hg (φ₁ (ψ.symm z)))⟩
  · rintro ⟨lam, ψ, hlam, hφ₂⟩
    have hφ₂_apply : ∀ z, φ₂ z = lam • ψ (φ₁ (ψ.symm z)) := fun z ↦ by
      simpa using LinearMap.congr_fun hφ₂ z
    have hφ₂_symm : ∀ y, φ₂.symm y = lam⁻¹ • ψ (φ₁.symm (ψ.symm y)) := fun y ↦ φ₂.injective <| by
      rw [φ₂.apply_symm_apply, hφ₂_apply, map_smul, ψ.symm_apply_apply, map_smul,
        φ₁.apply_symm_apply, map_smul, ψ.apply_symm_apply, smul_smul, mul_inv_cancel₀ hlam,
        one_smul]
    refine ⟨ψ.toLinearEquiv, fun a b ↦ ?_⟩
    change ψ (sl2QDerivMul q φ₁ a b) = sl2QDerivMul q φ₂ (ψ a) (ψ b)
    rw [sl2QDerivMul_apply, sl2QDerivMul_apply, hφ₂_apply, ψ.symm_apply_apply, lie_smul,
      ← ψ.map_lie, hφ₂_symm, map_smul, map_smul, map_smul, map_smul, ψ.symm_apply_apply,
      smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hlam, mul_one]

/-- Proposition (Section 4.2, lines 1714–1748): two compatible
`(-1)`-pre-Lie algebra structures on `sl₂(ℂ)` given by invertible `(-1)`-derivations `φ₁, φ₂`
are isomorphic iff `φ₂ = lam • (ψ ∘ φ₁ ∘ ψ⁻¹)` for some `lam ≠ 0` and `ψ ∈ Aut(sl₂(ℂ))`. -/
theorem isQPreLieAlgEquiv_sl2QDerivMul_iff
    {φ₁ φ₂ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ}
    (h₁ : LieAlgebra.IsDeltaDerivation (-1 : ℂ) φ₁.toLinearMap)
    (h₂ : LieAlgebra.IsDeltaDerivation (-1 : ℂ) φ₂.toLinearMap) :
    IsQPreLieAlgEquiv (sl2QDerivMul (-1) φ₁) (sl2QDerivMul (-1) φ₂) ↔
      ∃ (lam : ℂ) (ψ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ),
        lam ≠ 0 ∧
          φ₂.toLinearMap =
            lam • (ψ.toLinearMap.comp (φ₁.toLinearMap.comp ψ.symm.toLinearMap)) :=
  isQPreLieAlgEquiv_sl2QDerivMul_iff_of_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (by simpa using h₁) (by simpa using h₂)

end SameStructureAndIsomorphism

section NonRootGradedExample

private noncomputable def sl2NonRootGradedPhiFun :
    SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ :=
  (TauCeti.slFinTwoBasis ℂ).constr ℂ ![-sl2E12, sl2E12 - sl2E21, (2 : ℂ) • sl2H1]
private noncomputable def sl2NonRootGradedPhiInv :
    SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ :=
  (TauCeti.slFinTwoBasis ℂ).constr ℂ ![-sl2E12, -sl2E12 - sl2E21, (2⁻¹ : ℂ) • sl2H1]
private lemma sl2NonRootGradedPhiFun_e12 : sl2NonRootGradedPhiFun sl2E12 = -sl2E12 := by
  (conv_lhs => rw [sl2E12_def, sl2NonRootGradedPhiFun, Basis.constr_basis]); rfl
private lemma sl2NonRootGradedPhiFun_e21 : sl2NonRootGradedPhiFun sl2E21 = sl2E12 - sl2E21 := by
  (conv_lhs => rw [sl2E21_def, sl2NonRootGradedPhiFun, Basis.constr_basis]); rfl
private lemma sl2NonRootGradedPhiFun_h1 : sl2NonRootGradedPhiFun sl2H1 = (2 : ℂ) • sl2H1 := by
  (conv_lhs => rw [sl2H1_def, sl2NonRootGradedPhiFun, Basis.constr_basis]); rfl
private lemma sl2NonRootGradedPhiInv_e12 : sl2NonRootGradedPhiInv sl2E12 = -sl2E12 := by
  (conv_lhs => rw [sl2E12_def, sl2NonRootGradedPhiInv, Basis.constr_basis]); rfl
private lemma sl2NonRootGradedPhiInv_e21 : sl2NonRootGradedPhiInv sl2E21 = -sl2E12 - sl2E21 := by
  (conv_lhs => rw [sl2E21_def, sl2NonRootGradedPhiInv, Basis.constr_basis]); rfl
private lemma sl2NonRootGradedPhiInv_h1 : sl2NonRootGradedPhiInv sl2H1 = (2⁻¹ : ℂ) • sl2H1 := by
  (conv_lhs => rw [sl2H1_def, sl2NonRootGradedPhiInv, Basis.constr_basis]); rfl
private lemma sl2_linearMap_eq_id {f : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ}
    (he : f sl2E12 = sl2E12) (hf : f sl2E21 = sl2E21) (hh : f sl2H1 = sl2H1) :
    f = LinearMap.id := LinearMap.ext fun x ↦ by
  conv_lhs => rw [sl2_eq_smul_add x]
  rw [map_add, map_add, map_smul, map_smul, map_smul, he, hf, hh, ← sl2_eq_smul_add x]; rfl

/-- Section 4.2 second Example (lines 1707–1713): the invertible `(-1)`-derivation `φ` of
`sl₂(ℂ)` sending `e ↦ -e`, `f ↦ e - f`, `h ↦ 2h`. -/
noncomputable def sl2NonRootGradedPhi :
    SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ :=
  LinearEquiv.ofLinearMap sl2NonRootGradedPhiFun sl2NonRootGradedPhiInv
    (sl2_linearMap_eq_id
      (by simp [sl2NonRootGradedPhiInv_e12, sl2NonRootGradedPhiFun_e12])
      (by simp [sl2NonRootGradedPhiInv_e21, sl2NonRootGradedPhiFun_e12, sl2NonRootGradedPhiFun_e21])
      (by simp [sl2NonRootGradedPhiInv_h1, sl2NonRootGradedPhiFun_h1, smul_smul]))
    (sl2_linearMap_eq_id
      (by simp [sl2NonRootGradedPhiFun_e12, sl2NonRootGradedPhiInv_e12])
      (by simp [sl2NonRootGradedPhiFun_e21, sl2NonRootGradedPhiInv_e12, sl2NonRootGradedPhiInv_e21])
      (by simp [sl2NonRootGradedPhiFun_h1, sl2NonRootGradedPhiInv_h1, smul_smul]))

/-- `sl2NonRootGradedPhi e = -e`. -/
@[simp] theorem sl2NonRootGradedPhi_e12 : sl2NonRootGradedPhi sl2E12 = -sl2E12 :=
  sl2NonRootGradedPhiFun_e12
/-- `sl2NonRootGradedPhi f = e - f`. -/
@[simp] theorem sl2NonRootGradedPhi_e21 : sl2NonRootGradedPhi sl2E21 = sl2E12 - sl2E21 :=
  sl2NonRootGradedPhiFun_e21
/-- `sl2NonRootGradedPhi h = 2 • h`. -/
@[simp] theorem sl2NonRootGradedPhi_h1 : sl2NonRootGradedPhi sl2H1 = (2 : ℂ) • sl2H1 :=
  sl2NonRootGradedPhiFun_h1
/-- `sl2NonRootGradedPhi.symm e = -e`. -/
@[simp] theorem sl2NonRootGradedPhi_symm_e12 : sl2NonRootGradedPhi.symm sl2E12 = -sl2E12 :=
  sl2NonRootGradedPhiInv_e12
/-- `sl2NonRootGradedPhi.symm f = -e - f`. -/
@[simp] theorem sl2NonRootGradedPhi_symm_e21 :
    sl2NonRootGradedPhi.symm sl2E21 = -sl2E12 - sl2E21 := sl2NonRootGradedPhiInv_e21
/-- `sl2NonRootGradedPhi.symm h = 2⁻¹ • h`. -/
@[simp] theorem sl2NonRootGradedPhi_symm_h1 :
    sl2NonRootGradedPhi.symm sl2H1 = (2⁻¹ : ℂ) • sl2H1 := sl2NonRootGradedPhiInv_h1

/-- `sl2NonRootGradedPhi` is a `(-1)`-derivation of `sl₂(ℂ)`. -/
theorem isDeltaDerivation_sl2NonRootGradedPhi :
    LieAlgebra.IsDeltaDerivation (-1 : ℂ) sl2NonRootGradedPhi.toLinearMap := by
  let P (x y : SpecialLinear.sl (Fin 2) ℂ) : Prop :=
    sl2NonRootGradedPhi ⁅x, y⁆ =
      (-1 : ℂ) • (⁅sl2NonRootGradedPhi x, y⁆ + ⁅x, sl2NonRootGradedPhi y⁆)
  have hself : ∀ x, P x x := fun x ↦ by
    dsimp only [P]
    rw [lie_self, map_zero, ← lie_skew (sl2NonRootGradedPhi x) x, neg_add_cancel, smul_zero]
  have hskew : ∀ {x y}, P x y → P y x := fun {x y} h ↦ by
    have hsw : ∀ u v : SpecialLinear.sl (Fin 2) ℂ, ⁅v, u⁆ = -⁅u, v⁆ := fun u v ↦ by
      rw [← lie_skew u v, neg_neg]
    dsimp only [P] at h ⊢; rw [hsw x y, map_neg, h, hsw x _, hsw _ y]; module
  have h01 : P sl2E12 sl2E21 := by
    dsimp only [P]; simp only [sl2NonRootGradedPhi_e12, sl2NonRootGradedPhi_e21, lie_sl2E12_sl2E21,
      sl2NonRootGradedPhi_h1, neg_lie, lie_sub, lie_self]; module
  have h02 : P sl2E12 sl2H1 := by
    dsimp only [P]; simp only [sl2NonRootGradedPhi_e12, sl2NonRootGradedPhi_h1, lie_sl2E12_sl2H1,
      map_neg, map_smul, neg_lie, lie_smul]; module
  have h12 : P sl2E21 sl2H1 := by
    dsimp only [P]; simp only [sl2NonRootGradedPhi_e21, sl2NonRootGradedPhi_h1, lie_sl2E21_sl2H1,
      map_smul, sub_lie, lie_smul, lie_sl2E12_sl2H1]; module
  have h10 := hskew h01; have h20 := hskew h02; have h21 := hskew h12
  dsimp only [P] at hself h01 h02 h10 h12 h20 h21
  intro a b
  change sl2NonRootGradedPhi ⁅a, b⁆ =
    (-1 : ℂ) • (⁅sl2NonRootGradedPhi a, b⁆ + ⁅a, sl2NonRootGradedPhi b⁆)
  conv_lhs => rw [sl2_eq_smul_add a, sl2_eq_smul_add b]
  conv_rhs => rw [sl2_eq_smul_add a, sl2_eq_smul_add b]
  simp only [add_lie, lie_add, smul_lie, lie_smul, map_add, map_smul, hself sl2E12, hself sl2E21,
    hself sl2H1, h01, h02, h10, h12, h20, h21]; module

/-- Section 4.2 second Example (lines 1707–1713): the compatible `(-1)`-pre-Lie multiplication on
`sl₂(ℂ)` associated to `sl2NonRootGradedPhi`. -/
noncomputable def sl2NonRootGradedMul :
    SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      SpecialLinear.sl (Fin 2) ℂ :=
  sl2QDerivMul (-1 : ℂ) sl2NonRootGradedPhi

/-- Definitional unfolding of `sl2NonRootGradedMul`. -/
theorem sl2NonRootGradedMul_def :
    sl2NonRootGradedMul = sl2QDerivMul (-1 : ℂ) sl2NonRootGradedPhi := by
  unfold sl2NonRootGradedMul; rfl

/-- `e ∘ f = (1/2) h` for `sl2NonRootGradedMul`. -/
@[simp] theorem sl2NonRootGradedMul_e12_e21 :
    sl2NonRootGradedMul sl2E12 sl2E21 = (2⁻¹ : ℂ) • sl2H1 := by
  rw [sl2NonRootGradedMul_def, sl2QDerivMul_apply, sl2NonRootGradedPhi_e21, lie_sub, lie_self,
    zero_sub, lie_sl2E12_sl2E21, map_neg, sl2NonRootGradedPhi_symm_h1]; module
/-- `e ∘ h = -4 e` for `sl2NonRootGradedMul`. -/
@[simp] theorem sl2NonRootGradedMul_e12_h1 :
    sl2NonRootGradedMul sl2E12 sl2H1 = (-4 : ℂ) • sl2E12 := by
  rw [sl2NonRootGradedMul_def, sl2QDerivMul_apply, sl2NonRootGradedPhi_h1, lie_smul,
    lie_sl2E12_sl2H1, map_smul, map_neg, map_smul, sl2NonRootGradedPhi_symm_e12]; module
/-- `f ∘ e = -(1/2) h` for `sl2NonRootGradedMul`. -/
@[simp] theorem sl2NonRootGradedMul_e21_e12 :
    sl2NonRootGradedMul sl2E21 sl2E12 = (-(2⁻¹ : ℂ)) • sl2H1 := by
  rw [sl2NonRootGradedMul_def, sl2QDerivMul_apply, sl2NonRootGradedPhi_e12, lie_neg,
    lie_sl2E21_sl2E12, neg_neg, sl2NonRootGradedPhi_symm_h1]; module
/-- `f ∘ f = (1/2) h` for `sl2NonRootGradedMul`. -/
@[simp] theorem sl2NonRootGradedMul_e21_e21 :
    sl2NonRootGradedMul sl2E21 sl2E21 = (2⁻¹ : ℂ) • sl2H1 := by
  rw [sl2NonRootGradedMul_def, sl2QDerivMul_apply, sl2NonRootGradedPhi_e21, lie_sub, lie_self,
    sub_zero, lie_sl2E21_sl2E12, map_neg, sl2NonRootGradedPhi_symm_h1]; module
/-- `f ∘ h = 4 e + 4 f` for `sl2NonRootGradedMul`. -/
@[simp] theorem sl2NonRootGradedMul_e21_h1 :
    sl2NonRootGradedMul sl2E21 sl2H1 = (4 : ℂ) • sl2E12 + (4 : ℂ) • sl2E21 := by
  rw [sl2NonRootGradedMul_def, sl2QDerivMul_apply, sl2NonRootGradedPhi_h1, lie_smul,
    lie_sl2E21_sl2H1, map_smul, map_smul, sl2NonRootGradedPhi_symm_e21]; module
/-- `h ∘ e = -2 e` for `sl2NonRootGradedMul`. -/
@[simp] theorem sl2NonRootGradedMul_h1_e12 :
    sl2NonRootGradedMul sl2H1 sl2E12 = (-2 : ℂ) • sl2E12 := by
  rw [sl2NonRootGradedMul_def, sl2QDerivMul_apply, sl2NonRootGradedPhi_e12, lie_neg,
    lie_sl2H1_sl2E12, map_neg, map_smul, sl2NonRootGradedPhi_symm_e12]; module
/-- `h ∘ f = 4 e + 2 f` for `sl2NonRootGradedMul`. -/
@[simp] theorem sl2NonRootGradedMul_h1_e21 :
    sl2NonRootGradedMul sl2H1 sl2E21 = (4 : ℂ) • sl2E12 + (2 : ℂ) • sl2E21 := by
  rw [sl2NonRootGradedMul_def, sl2QDerivMul_apply, sl2NonRootGradedPhi_e21, lie_sub,
    lie_sl2H1_sl2E12, lie_sl2H1_sl2E21, sub_neg_eq_add, map_add, map_smul, map_smul,
    sl2NonRootGradedPhi_symm_e12, sl2NonRootGradedPhi_symm_e21]; module
/-- `e ∘ e = 0` for `sl2NonRootGradedMul`. -/
@[simp] theorem sl2NonRootGradedMul_e12_e12 : sl2NonRootGradedMul sl2E12 sl2E12 = 0 := by
  rw [sl2NonRootGradedMul_def, sl2QDerivMul_apply, sl2NonRootGradedPhi_e12, lie_neg, lie_self,
    neg_zero, map_zero, smul_zero]
/-- `h ∘ h = 0` for `sl2NonRootGradedMul`. -/
@[simp] theorem sl2NonRootGradedMul_h1_h1 : sl2NonRootGradedMul sl2H1 sl2H1 = 0 := by
  rw [sl2NonRootGradedMul_def, sl2QDerivMul_apply, sl2NonRootGradedPhi_h1, lie_smul, lie_self,
    smul_zero, map_zero, smul_zero]

/-- Section 4.2 second Example: `(sl₂(ℂ), sl2NonRootGradedMul)` is a compatible `(-1)`-pre-Lie
algebra structure on `sl₂(ℂ)`. -/
theorem isCompatibleQPreLie_sl2NonRootGradedMul :
    IsCompatibleQPreLie (-1 : ℂ) sl2NonRootGradedMul := by
  rw [sl2NonRootGradedMul_def]
  exact isCompatibleQPreLie_sl2QDerivMul (neg_ne_zero.mpr one_ne_zero)
    (by simpa using isDeltaDerivation_sl2NonRootGradedPhi)

/-- Section 4.2 second Example (line 1712): `(sl₂(ℂ), sl2NonRootGradedMul)` is not root-graded
relative to the diagonal Cartan subalgebra `TauCeti.slTwoDiagonalCartan ℂ`. -/
theorem not_isRootGradedQPreLie_sl2NonRootGradedMul :
    ¬ IsRootGradedQPreLie (TauCeti.slTwoDiagonalCartan ℂ) (-1 : ℂ) sl2NonRootGradedMul := by
  intro hrg
  have hmem :=
    hrg.mul_mem_rootSpace sl2E21_mem_rootSpace_neg_slTwoRoot sl2E21_mem_rootSpace_neg_slTwoRoot
  have hne : ∀ χ : TauCeti.slTwoDiagonalCartan ℂ → ℂ, χ (TauCeti.slTwoCartanGenerator ℂ) ≠ -4 →
      (-(TauCeti.slTwoRoot ℂ : TauCeti.slTwoDiagonalCartan ℂ → ℂ) +
        -(TauCeti.slTwoRoot ℂ : TauCeti.slTwoDiagonalCartan ℂ → ℂ)) ≠ χ := fun χ hχ h ↦ by
    have hv := congrFun h (TauCeti.slTwoCartanGenerator ℂ)
    simp only [Pi.add_apply, Pi.neg_apply, TauCeti.slTwoRoot_slTwoCartanGenerator] at hv
    exact hχ (by rw [← hv]; norm_num)
  rw [rootSpace_slTwoDiagonalCartan_eq_bot
      (hne 0 (by simp only [Pi.zero_apply]; norm_num))
      (hne _ (by rw [TauCeti.slTwoRoot_slTwoCartanGenerator]; norm_num))
      (hne _ (by simp only [Pi.neg_apply, TauCeti.slTwoRoot_slTwoCartanGenerator]; norm_num)),
    LieSubmodule.mem_bot, sl2NonRootGradedMul_e21_e21] at hmem
  exact sl2H1_ne_zero ((smul_eq_zero.mp hmem).resolve_left (by norm_num))

end NonRootGradedExample

end Papers.arxiv_2607_08389
