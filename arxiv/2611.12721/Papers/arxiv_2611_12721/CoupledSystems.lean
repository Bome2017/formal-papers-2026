module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Lorena Bociu, Birgit Jacob
   and Kirsten Morris, "On Solvability of Irregular Infinite-Dimensional Differential-Algebraic
   Equations", arXiv:2611.12721 (v1), https://arxiv.org/abs/2611.12721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12721.Defs
public import Papers.arxiv_2611_12721.IrregularWellposedness

public import Papers.arxiv_2611_12721.GraphRadiality
import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.Semigroups.Resolvent.Complex
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Coupled DAE Systems and Algebraic Reconstruction

This module formalizes Proposition 3 and the decoupled right-shift example of `arXiv:2611.12721v1`:
1. Proposition 3 (`\label{prop:coupled}`, `coupled_system_wellposed_and_eRadial`): coupled DAE
   systems `(ṗ, 0) = (A₁(p, y), A₂(p, y))` with bounded algebraic reconstruction `y = A_a p`.
2. Remark and decoupled right-shift counterexample (`coupled_decoupled_sufficient`,
   `coupled_noninvertible_example`): sufficiency of a bounded extension of `-A₄⁻¹ A₃`, and an `ℓ²`
   example where `A₄ = S` (unilateral right shift) is non-surjective yet Proposition 3 applies.

## Source correspondence

* `Manuscript.tex` (`arXiv:2611.12721v1`), lines 837--962.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2611_12721

/-! ### Proposition 3: Coupled DAE systems -/

section Proposition3

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

/-- The coupled operator `A(p, y) = (A₁(p, y), A₂(p, y))` with domain `D(A₁) ⊓ D(A₂)`. -/
def coupledOp (A₁ A₂ : WithLp 2 (Z × Z) →ₗ.[ℂ] Z) :
    WithLp 2 (Z × Z) →ₗ.[ℂ] WithLp 2 (Z × Z) where
  domain := A₁.domain ⊓ A₂.domain
  toFun :=
    { toFun := fun x ↦
        WithLp.toLp 2 (A₁ ⟨x.1, (Submodule.mem_inf.mp x.2).1⟩,
          A₂ ⟨x.1, (Submodule.mem_inf.mp x.2).2⟩)
      map_add' := fun x y ↦ by
        refine (WithLp.prodContinuousLinearEquiv 2 ℂ Z Z).injective (Prod.ext ?_ ?_)
        · have h1 :
              (⟨((x + y : _) : WithLp 2 (Z × Z)),
                (Submodule.mem_inf.mp (x + y).2).1⟩ : A₁.domain) =
                ⟨x.1, (Submodule.mem_inf.mp x.2).1⟩ +
                ⟨y.1, (Submodule.mem_inf.mp y.2).1⟩ := by
            ext; rfl
          change A₁ ⟨((x + y : _) : WithLp 2 (Z × Z)), _⟩ =
            A₁ ⟨x.1, (Submodule.mem_inf.mp x.2).1⟩ + A₁ ⟨y.1, (Submodule.mem_inf.mp y.2).1⟩
          rw [congrArg A₁ h1, A₁.map_add]
        · have h2 :
              (⟨((x + y : _) : WithLp 2 (Z × Z)),
                (Submodule.mem_inf.mp (x + y).2).2⟩ : A₂.domain) =
                ⟨x.1, (Submodule.mem_inf.mp x.2).2⟩ +
                ⟨y.1, (Submodule.mem_inf.mp y.2).2⟩ := by
            ext; rfl
          change A₂ ⟨((x + y : _) : WithLp 2 (Z × Z)), _⟩ =
            A₂ ⟨x.1, (Submodule.mem_inf.mp x.2).2⟩ + A₂ ⟨y.1, (Submodule.mem_inf.mp y.2).2⟩
          rw [congrArg A₂ h2, A₂.map_add]
      map_smul' := fun c x ↦ by
        refine (WithLp.prodContinuousLinearEquiv 2 ℂ Z Z).injective (Prod.ext ?_ ?_)
        · have h1 :
              (⟨((c • x : _) : WithLp 2 (Z × Z)),
                (Submodule.mem_inf.mp (c • x).2).1⟩ : A₁.domain) =
                c • ⟨x.1, (Submodule.mem_inf.mp x.2).1⟩ := by
            ext; rfl
          change A₁ ⟨((c • x : _) : WithLp 2 (Z × Z)), _⟩ =
            c • A₁ ⟨x.1, (Submodule.mem_inf.mp x.2).1⟩
          rw [congrArg A₁ h1, A₁.map_smul]
        · have h2 :
              (⟨((c • x : _) : WithLp 2 (Z × Z)),
                (Submodule.mem_inf.mp (c • x).2).2⟩ : A₂.domain) =
                c • ⟨x.1, (Submodule.mem_inf.mp x.2).2⟩ := by
            ext; rfl
          change A₂ ⟨((c • x : _) : WithLp 2 (Z × Z)), _⟩ =
            c • A₂ ⟨x.1, (Submodule.mem_inf.mp x.2).2⟩
          rw [congrArg A₂ h2, A₂.map_smul] }

@[simp]
theorem coupledOp_domain (A₁ A₂ : WithLp 2 (Z × Z) →ₗ.[ℂ] Z) :
    (coupledOp A₁ A₂).domain = A₁.domain ⊓ A₂.domain := by
  rfl

@[simp]
theorem coupledOp_apply (A₁ A₂ : WithLp 2 (Z × Z) →ₗ.[ℂ] Z)
    (x : (coupledOp A₁ A₂).domain) (hx₁ : (x : WithLp 2 (Z × Z)) ∈ A₁.domain)
    (hx₂ : (x : WithLp 2 (Z × Z)) ∈ A₂.domain) :
    coupledOp A₁ A₂ x = WithLp.toLp 2 (A₁ ⟨x.1, hx₁⟩, A₂ ⟨x.1, hx₂⟩) := by
  rfl

/-- Constrained domain `D := { (p, y) ∈ D(A₁) ⊓ D(A₂) : A₂(p, y) = 0 }`. -/
def coupledDom (A₁ A₂ : WithLp 2 (Z × Z) →ₗ.[ℂ] Z) : Submodule ℂ (WithLp 2 (Z × Z)) where
  carrier := { x : WithLp 2 (Z × Z) | ∃ hx : x ∈ A₁.domain ⊓ A₂.domain, A₂ ⟨x, hx.2⟩ = 0 }
  zero_mem' := ⟨(A₁.domain ⊓ A₂.domain).zero_mem, A₂.map_zero⟩
  add_mem' := by
    rintro x y ⟨hx, hx0⟩ ⟨hy, hy0⟩
    refine ⟨(A₁.domain ⊓ A₂.domain).add_mem hx hy, ?_⟩
    have h : (⟨x + y, ((A₁.domain ⊓ A₂.domain).add_mem hx hy).2⟩ : A₂.domain) =
        ⟨x, hx.2⟩ + ⟨y, hy.2⟩ := rfl
    rw [h, A₂.map_add, hx0, hy0, add_zero]
  smul_mem' := by
    rintro c x ⟨hx, hx0⟩
    refine ⟨(A₁.domain ⊓ A₂.domain).smul_mem c hx, ?_⟩
    have h : (⟨c • x, ((A₁.domain ⊓ A₂.domain).smul_mem c hx).2⟩ : A₂.domain) =
        c • ⟨x, hx.2⟩ := rfl
    rw [h, A₂.map_smul, hx0, smul_zero]

theorem mem_coupledDom_iff (A₁ A₂ : WithLp 2 (Z × Z) →ₗ.[ℂ] Z) (x : WithLp 2 (Z × Z)) :
    x ∈ coupledDom A₁ A₂ ↔ ∃ hx : x ∈ A₁.domain ⊓ A₂.domain, A₂ ⟨x, hx.2⟩ = 0 := by
  rfl

theorem coupledDom_eq_constrainedDom [CompleteSpace Z] (A₁ A₂ : WithLp 2 (Z × Z) →ₗ.[ℂ] Z) :
    coupledDom A₁ A₂ =
      constrainedDom (blockE (X₂ := Z) (ContinuousLinearMap.id ℂ Z))
        (ContinuousLinearEquiv.refl ℂ (WithLp 2 (Z × Z))) (coupledOp A₁ A₂) := by
  let E := blockE (X₂ := Z) (ContinuousLinearMap.id ℂ Z)
  let Q := ContinuousLinearEquiv.refl ℂ (WithLp 2 (Z × Z))
  have hQblk : Q = blockQ (ContinuousLinearEquiv.refl ℂ Z) (ContinuousLinearEquiv.refl ℂ Z) := by
    apply ContinuousLinearEquiv.ext
    ext p
    refine (WithLp.prodContinuousLinearEquiv 2 ℂ Z Z).injective (Prod.ext ?_ ?_)
    · simp [blockQ_fst, Q]
    · simp [blockQ_snd, Q]
  ext x
  rw [mem_coupledDom_iff, mem_constrainedDom_iff]
  constructor
  · rintro ⟨hx, hA₂⟩
    have hx' : x ∈ (coupledOp A₁ A₂).domain := coupledOp_domain A₁ A₂ ▸ hx
    refine ⟨hx', ?_⟩
    have hQid : (Q : WithLp 2 (Z × Z) →L[ℂ] WithLp 2 (Z × Z)) =
        ContinuousLinearMap.id ℂ _ := rfl
    change (Q : WithLp 2 (Z × Z) →L[ℂ] WithLp 2 (Z × Z)).adjoint
      (coupledOp A₁ A₂ ⟨x, hx'⟩) ∈ dynSubspace E Q
    rw [hQid, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    have hmem : coupledOp A₁ A₂ ⟨x, hx'⟩ ∈
        dynSubspace (blockE (X₂ := Z) (1 : Z →L[ℂ] Z))
          (blockQ (ContinuousLinearEquiv.refl ℂ Z) (ContinuousLinearEquiv.refl ℂ Z)) := by
      rw [mem_dynSubspace_block_iff isUnit_one, coupledOp_apply A₁ A₂ ⟨x, hx'⟩ hx.1 hx.2,
        WithLp.toLp_snd]
      exact hA₂
    have hEeq : E = blockE (X₂ := Z) (1 : Z →L[ℂ] Z) := rfl
    rw [hQblk, hEeq]
    exact hmem
  · rintro ⟨hx, hDyn⟩
    have hx' : x ∈ A₁.domain ⊓ A₂.domain := (coupledOp_domain A₁ A₂).symm ▸ hx
    refine ⟨hx', ?_⟩
    have hQid : (Q : WithLp 2 (Z × Z) →L[ℂ] WithLp 2 (Z × Z)) =
        ContinuousLinearMap.id ℂ _ := rfl
    change (Q : WithLp 2 (Z × Z) →L[ℂ] WithLp 2 (Z × Z)).adjoint
      (coupledOp A₁ A₂ ⟨Q x, hx⟩) ∈ dynSubspace E Q at hDyn
    rw [hQid, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at hDyn
    have hEeq : E = blockE (X₂ := Z) (1 : Z →L[ℂ] Z) := rfl
    have hDyn' :
        coupledOp A₁ A₂ ⟨Q x, hx⟩ ∈
          dynSubspace (blockE (X₂ := Z) (1 : Z →L[ℂ] Z))
            (blockQ (ContinuousLinearEquiv.refl ℂ Z) (ContinuousLinearEquiv.refl ℂ Z)) := by
      rw [← hQblk, ← hEeq]
      exact hDyn
    rw [mem_dynSubspace_block_iff isUnit_one] at hDyn'
    have hdomEq : (⟨Q x, hx⟩ : (coupledOp A₁ A₂).domain) = ⟨x, hx⟩ := rfl
    rw [hdomEq, coupledOp_apply A₁ A₂ ⟨x, hx⟩ hx'.1 hx'.2, WithLp.toLp_snd] at hDyn'
    exact hDyn'

/-- Reduced operator `A_r p = A₁(p, A_a p)` on `Z` with domain `{ p | (p, A_a p) ∈ D }`. -/
def coupledReducedOp (A₁ A₂ : WithLp 2 (Z × Z) →ₗ.[ℂ] Z) (A_a : Z →L[ℂ] Z) :
    Z →ₗ.[ℂ] Z where
  domain :=
    (coupledDom A₁ A₂).comap
      (((WithLp.prodContinuousLinearEquiv 2 ℂ Z Z).symm.toLinearMap).comp
        ((LinearMap.id : Z →ₗ[ℂ] Z).prod (A_a : Z →ₗ[ℂ] Z)))
  toFun :=
    { toFun := fun p ↦
        A₁ ⟨WithLp.toLp 2 (p.1, A_a p.1), p.2.choose.1⟩
      map_add' := fun p q ↦ by
        have hpq :
            (⟨WithLp.toLp 2 (((p + q : _) : Z), A_a ((p + q : _) : Z)),
                (p + q).2.choose.1⟩ : A₁.domain) =
              ⟨WithLp.toLp 2 (p.1, A_a p.1), p.2.choose.1⟩ +
              ⟨WithLp.toLp 2 (q.1, A_a q.1), q.2.choose.1⟩ := by
          apply Subtype.ext
          exact (WithLp.prodContinuousLinearEquiv 2 ℂ Z Z).injective
            (Prod.ext rfl (map_add A_a p.1 q.1))
        change A₁ ⟨WithLp.toLp 2 (((p + q : _) : Z), A_a ((p + q : _) : Z)), _⟩ =
          A₁ ⟨WithLp.toLp 2 (p.1, A_a p.1), p.2.choose.1⟩ +
          A₁ ⟨WithLp.toLp 2 (q.1, A_a q.1), q.2.choose.1⟩
        rw [congrArg A₁ hpq, A₁.map_add]
      map_smul' := fun c p ↦ by
        have hcp :
            (⟨WithLp.toLp 2 (((c • p : _) : Z), A_a ((c • p : _) : Z)),
                (c • p).2.choose.1⟩ : A₁.domain) =
              c • ⟨WithLp.toLp 2 (p.1, A_a p.1), p.2.choose.1⟩ := by
          apply Subtype.ext
          exact (WithLp.prodContinuousLinearEquiv 2 ℂ Z Z).injective
            (Prod.ext rfl (map_smul A_a c p.1))
        change A₁ ⟨WithLp.toLp 2 (((c • p : _) : Z), A_a ((c • p : _) : Z)), _⟩ =
          c • A₁ ⟨WithLp.toLp 2 (p.1, A_a p.1), p.2.choose.1⟩
        rw [congrArg A₁ hcp, A₁.map_smul] }

@[simp]
theorem mem_coupledReducedOp_domain_iff (A₁ A₂ : WithLp 2 (Z × Z) →ₗ.[ℂ] Z)
    (A_a : Z →L[ℂ] Z) (p : Z) :
    p ∈ (coupledReducedOp A₁ A₂ A_a).domain ↔
      WithLp.toLp 2 (p, A_a p) ∈ coupledDom A₁ A₂ := by
  rfl

@[simp]
theorem coupledReducedOp_apply (A₁ A₂ : WithLp 2 (Z × Z) →ₗ.[ℂ] Z) (A_a : Z →L[ℂ] Z)
    (p : (coupledReducedOp A₁ A₂ A_a).domain) (hp : WithLp.toLp 2 (p.1, A_a p.1) ∈ A₁.domain) :
    coupledReducedOp A₁ A₂ A_a p = A₁ ⟨WithLp.toLp 2 (p.1, A_a p.1), hp⟩ := by
  rfl

/-- **Proposition 3**: for the coupled system `(ṗ, 0) = (A₁(p, y),
A₂(p, y))`, under (1) dissipativity of `A|_D`, (2) `Z × {0} ⊆ ran(E - A)`, and (3) bounded
reconstruction `y = A_a p` on `D`, the reduced operator `A_r p = A₁(p, A_a p)` generates a
contraction semigroup on `Z`, and `A|_D` is closed, densely defined, and `E`-radial on
`(X_c, Z_c)`. -/
theorem coupled_system_wellposed_and_eRadial [CompleteSpace Z]
    (A₁ A₂ : WithLp 2 (Z × Z) →ₗ.[ℂ] Z)
    (hdiss : ∀ p : (coupledOp A₁ A₂).domain, (p : WithLp 2 (Z × Z)) ∈ coupledDom A₁ A₂ →
      (⟪coupledOp A₁ A₂ p, (p : WithLp 2 (Z × Z))⟫_ℂ).re ≤ 0)
    (hrange : ∀ q : Z, ∃ p : (coupledOp A₁ A₂).domain,
      blockE (X₂ := Z) (ContinuousLinearMap.id ℂ Z) (p : WithLp 2 (Z × Z)) -
        coupledOp A₁ A₂ p = WithLp.toLp 2 (q, (0 : Z)))
    (A_a : Z →L[ℂ] Z)
    (hAa : ∀ p ∈ coupledDom A₁ A₂, p.snd = A_a p.fst) :
    GeneratesContractionSemigroup (coupledReducedOp A₁ A₂ A_a) ∧
      (constrainedOpXc (coupledOp A₁ A₂) A_a).IsClosed ∧
      Dense ((constrainedOpXc (coupledOp A₁ A₂) A_a).domain : Set (XcSubmodule A_a)) ∧
      IsERadial (blockERestrictXc A_a) (constrainedOpXc (coupledOp A₁ A₂) A_a) := by
  have hAr : GeneratesContractionSemigroup (coupledReducedOp A₁ A₂ A_a) := by
    refine (hilbert_lumer_phillips (coupledReducedOp A₁ A₂ A_a)).mpr ⟨?_, ?_⟩
    · intro p
      have hpD : WithLp.toLp 2 ((p : Z), A_a (p : Z)) ∈ coupledDom A₁ A₂ := p.2
      obtain ⟨hpdom, hA₂⟩ := (mem_coupledDom_iff A₁ A₂ _).mp hpD
      have hpdom' : WithLp.toLp 2 ((p : Z), A_a (p : Z)) ∈ (coupledOp A₁ A₂).domain :=
        coupledOp_domain A₁ A₂ ▸ hpdom
      have hAr_eq :
          coupledReducedOp A₁ A₂ A_a p =
            A₁ ⟨WithLp.toLp 2 ((p : Z), A_a (p : Z)), hpdom.1⟩ := rfl
      have hdiss_p := hdiss ⟨WithLp.toLp 2 ((p : Z), A_a (p : Z)), hpdom'⟩ hpD
      have hinner :
          ⟪coupledOp A₁ A₂ ⟨WithLp.toLp 2 ((p : Z), A_a (p : Z)), hpdom'⟩,
            WithLp.toLp 2 ((p : Z), A_a (p : Z))⟫_ℂ =
            ⟪coupledReducedOp A₁ A₂ A_a p, (p : Z)⟫_ℂ := by
        rw [WithLp.prod_inner_apply, coupledOp_apply A₁ A₂ _ hpdom.1 hpdom.2]
        dsimp only
        rw [hA₂, inner_zero_left, add_zero, hAr_eq]
      rw [← hinner]
      exact hdiss_p
    · intro q
      obtain ⟨p, hpEq⟩ := hrange q
      have hpdom : (p : WithLp 2 (Z × Z)) ∈ A₁.domain ⊓ A₂.domain := by
        rw [← coupledOp_domain A₁ A₂]
        exact p.2
      have hAsnd : A₂ ⟨(p : WithLp 2 (Z × Z)), hpdom.2⟩ = 0 := by
        have hsnd := congrArg WithLp.snd hpEq
        rw [WithLp.sub_snd, blockE_snd, zero_sub,
          coupledOp_apply A₁ A₂ p hpdom.1 hpdom.2, WithLp.toLp_snd, WithLp.toLp_snd] at hsnd
        exact neg_eq_zero.mp hsnd
      have hpD : (p : WithLp 2 (Z × Z)) ∈ coupledDom A₁ A₂ := ⟨hpdom, hAsnd⟩
      have hpsnd : (p : WithLp 2 (Z × Z)).snd = A_a (p : WithLp 2 (Z × Z)).fst :=
        hAa (p : WithLp 2 (Z × Z)) hpD
      have hp_eq : WithLp.toLp 2 ((p : WithLp 2 (Z × Z)).fst,
          A_a (p : WithLp 2 (Z × Z)).fst) = (p : WithLp 2 (Z × Z)) :=
        (WithLp.prodContinuousLinearEquiv 2 ℂ Z Z).injective (Prod.ext rfl hpsnd.symm)
      have hp1D : (p : WithLp 2 (Z × Z)).fst ∈ (coupledReducedOp A₁ A₂ A_a).domain := by
        rw [mem_coupledReducedOp_domain_iff, hp_eq]
        exact hpD
      refine ⟨⟨(p : WithLp 2 (Z × Z)).fst, hp1D⟩, ?_⟩
      have hfst := congrArg WithLp.fst hpEq
      rw [WithLp.sub_fst, blockE_fst, ContinuousLinearMap.id_apply,
        coupledOp_apply A₁ A₂ p hpdom.1 hpdom.2, WithLp.toLp_fst, WithLp.toLp_fst] at hfst
      have hp1_dom : WithLp.toLp 2 ((p : WithLp 2 (Z × Z)).fst,
          A_a (p : WithLp 2 (Z × Z)).fst) ∈ A₁.domain := by
        rw [hp_eq]; exact hpdom.1
      change (p : WithLp 2 (Z × Z)).fst - coupledReducedOp A₁ A₂ A_a ⟨_, hp1D⟩ = q
      rw [coupledReducedOp_apply A₁ A₂ A_a ⟨_, hp1D⟩ hp1_dom]
      have hdomEq :
          (⟨WithLp.toLp 2 ((p : WithLp 2 (Z × Z)).fst, A_a (p : WithLp 2 (Z × Z)).fst),
            hp1_dom⟩ : A₁.domain) = ⟨(p : WithLp 2 (Z × Z)), hpdom.1⟩ :=
        Subtype.ext hp_eq
      rw [congrArg A₁ hdomEq]
      exact hfst
  let E := blockE (X₂ := Z) (ContinuousLinearMap.id ℂ Z)
  let Q := ContinuousLinearEquiv.refl ℂ (WithLp 2 (Z × Z))
  have hker : algSubspace E ⊓ constrainedDom E Q (coupledOp A₁ A₂) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro p ⟨hp2, hpD⟩
    rw [← coupledDom_eq_constrainedDom] at hpD
    have hpfst : p.fst = 0 := (mem_algSubspace_block_iff isUnit_one p).mp hp2
    have hpsnd : p.snd = 0 := by rw [hAa p hpD, hpfst, map_zero]
    exact (WithLp.prodContinuousLinearEquiv 2 ℂ Z Z).injective (Prod.ext hpfst hpsnd)
  have hThm4 := constrained_graph_eRadial (coupledOp A₁ A₂)
    (fun x hx ↦ by
      have hx' : x ∈ coupledDom A₁ A₂ := (coupledDom_eq_constrainedDom A₁ A₂).symm ▸ hx
      exact hdiss ⟨x, ((mem_constrainedDom_iff _ _ _ x).mp hx).1⟩ hx')
    hker
    (fun y ↦ by
      obtain ⟨p, hpEq⟩ := hrange y.fst
      refine ⟨p.1, p.2, ?_⟩
      have hEy : E y = WithLp.toLp 2 (y.fst, (0 : Z)) := by
        refine (WithLp.prodContinuousLinearEquiv 2 ℂ Z Z).injective (Prod.ext ?_ ?_)
        · change (E y).fst = y.fst; rw [blockE_fst, ContinuousLinearMap.id_apply]
        · change (E y).snd = (0 : Z); rw [blockE_snd]
      rw [hEy]
      exact hpEq)
    A_a
    (fun x hx ↦ by
      rw [← coupledDom_eq_constrainedDom] at hx
      exact hAa x hx)
  exact ⟨hAr, hThm4.2.2.1, hThm4.2.2.2.1, hThm4.2.2.2.2⟩

end Proposition3

/-! ### Remark and decoupled right-shift counterexample -/

section CoupledRemarkAndExample

/-- Bounded inverse `A₄⁻¹ ∈ L(Z)` of a closed bijective operator `A₄ : D(A₄) ⊂ Z → Z`
(closed graph theorem). -/
def closedInv {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (A₄ : Z →ₗ.[ℂ] Z) (hA₄_closed : A₄.IsClosed)
    (hA₄_bij : Function.Bijective A₄) : Z →L[ℂ] Z :=
  have _ : CompleteSpace A₄.graph := hA₄_closed.completeSpace_coe
  let T : A₄.graph →L[ℂ] Z :=
    { toFun := fun p ↦ p.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_snd.comp continuous_subtype_val }
  have hTbij : Function.Bijective T := by
    constructor
    · intro p q hpq
      obtain ⟨⟨y, z⟩, hyz⟩ := p
      obtain ⟨⟨y', z'⟩, hyz'⟩ := q
      obtain ⟨u, hu, rfl⟩ := A₄.mem_graph_iff.mp hyz
      obtain ⟨u', hu', rfl⟩ := A₄.mem_graph_iff.mp hyz'
      subst hu hu'
      have heq := hA₄_bij.1 hpq
      subst heq
      rfl
    · intro z
      obtain ⟨y, hy⟩ := hA₄_bij.2 z
      exact ⟨⟨((y : Z), A₄ y), A₄.mem_graph y⟩, hy⟩
  let Teq : A₄.graph ≃L[ℂ] Z :=
    ContinuousLinearEquiv.ofBijective T
      ((LinearMap.ker_eq_bot).mpr hTbij.1)
      ((LinearMap.range_eq_top).mpr hTbij.2)
  ((ContinuousLinearMap.fst ℂ Z Z).comp A₄.graph.subtypeL).comp Teq.symm.toContinuousLinearMap

theorem closedInv_mem_domain {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [CompleteSpace Z] (A₄ : Z →ₗ.[ℂ] Z) (hA₄_closed : A₄.IsClosed)
    (hA₄_bij : Function.Bijective A₄) (z : Z) :
    closedInv A₄ hA₄_closed hA₄_bij z ∈ A₄.domain := by
  have _ : CompleteSpace A₄.graph := hA₄_closed.completeSpace_coe
  let T : A₄.graph →L[ℂ] Z :=
    { toFun := fun p ↦ p.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_snd.comp continuous_subtype_val }
  have hTbij : Function.Bijective T := by
    constructor
    · intro p q hpq
      obtain ⟨⟨y, w⟩, hyw⟩ := p
      obtain ⟨⟨y', w'⟩, hyw'⟩ := q
      obtain ⟨u, hu, rfl⟩ := A₄.mem_graph_iff.mp hyw
      obtain ⟨u', hu', rfl⟩ := A₄.mem_graph_iff.mp hyw'
      subst hu hu'
      have heq := hA₄_bij.1 hpq
      subst heq
      rfl
    · intro w
      obtain ⟨y, hy⟩ := hA₄_bij.2 w
      exact ⟨⟨((y : Z), A₄ y), A₄.mem_graph y⟩, hy⟩
  let Teq : A₄.graph ≃L[ℂ] Z :=
    ContinuousLinearEquiv.ofBijective T
      ((LinearMap.ker_eq_bot).mpr hTbij.1)
      ((LinearMap.range_eq_top).mpr hTbij.2)
  obtain ⟨y, hy, _⟩ := A₄.mem_graph_iff.mp (Teq.symm z).2
  change ((Teq.symm z : A₄.graph) : Z × Z).1 ∈ A₄.domain
  rw [← hy]
  exact y.2

theorem closedInv_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (A₄ : Z →ₗ.[ℂ] Z) (hA₄_closed : A₄.IsClosed) (hA₄_bij : Function.Bijective A₄)
    (y : A₄.domain) :
    closedInv A₄ hA₄_closed hA₄_bij (A₄ y) = (y : Z) := by
  have _ : CompleteSpace A₄.graph := hA₄_closed.completeSpace_coe
  let T : A₄.graph →L[ℂ] Z :=
    { toFun := fun p ↦ p.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_snd.comp continuous_subtype_val }
  have hTbij : Function.Bijective T := by
    constructor
    · intro p q hpq
      obtain ⟨⟨u, w⟩, huw⟩ := p
      obtain ⟨⟨u', w'⟩, huw'⟩ := q
      obtain ⟨v, hv, rfl⟩ := A₄.mem_graph_iff.mp huw
      obtain ⟨v', hv', rfl⟩ := A₄.mem_graph_iff.mp huw'
      subst hv hv'
      have heq := hA₄_bij.1 hpq
      subst heq
      rfl
    · intro w
      obtain ⟨v, hv⟩ := hA₄_bij.2 w
      exact ⟨⟨((v : Z), A₄ v), A₄.mem_graph v⟩, hv⟩
  let Teq : A₄.graph ≃L[ℂ] Z :=
    ContinuousLinearEquiv.ofBijective T
      ((LinearMap.ker_eq_bot).mpr hTbij.1)
      ((LinearMap.range_eq_top).mpr hTbij.2)
  let p : A₄.graph := ⟨((y : Z), A₄ y), A₄.mem_graph y⟩
  have hsym : Teq.symm (A₄ y) = p := Teq.symm_apply_apply p
  change (((Teq.symm (A₄ y) : A₄.graph) : Z × Z).1) = (y : Z)
  rw [hsym]

/-- **Remark (sufficient condition for Proposition 3(3))**: if `A₂(p, y) = A₃ p + A₄ y` on
`D(A₁) ⊓ D(A₂)`, `A₄` is closed and bijective, and `B_ext ∈ L(Z)` extends `-A₄⁻¹ A₃`, then
`y = B_ext p` for all `(p, y) ∈ D`. -/
theorem coupled_decoupled_sufficient {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℂ Z] [CompleteSpace Z] (A₁ A₂ : WithLp 2 (Z × Z) →ₗ.[ℂ] Z)
    (A₃ A₄ : Z →ₗ.[ℂ] Z) (hA₄_closed : A₄.IsClosed) (hA₄_bij : Function.Bijective A₄)
    (hrep : ∀ (x : WithLp 2 (Z × Z)) (hx : x ∈ A₁.domain ⊓ A₂.domain),
      ∃ hp : x.fst ∈ A₃.domain, ∃ hy : x.snd ∈ A₄.domain,
        A₂ ⟨x, (Submodule.mem_inf.mp hx).2⟩ = A₃ ⟨x.fst, hp⟩ + A₄ ⟨x.snd, hy⟩)
    (B_ext : Z →L[ℂ] Z)
    (hB : ∀ p : A₃.domain, B_ext (p : Z) = -closedInv A₄ hA₄_closed hA₄_bij (A₃ p)) :
    ∀ x ∈ coupledDom A₁ A₂, x.snd = B_ext x.fst := by
  intro x hx
  obtain ⟨hxdom, hA₂⟩ := (mem_coupledDom_iff A₁ A₂ x).mp hx
  obtain ⟨hp, hy, hEq⟩ := hrep x hxdom
  have hsum0 : A₃ ⟨x.fst, hp⟩ + A₄ ⟨x.snd, hy⟩ = 0 := by
    rw [← hEq]
    exact hA₂
  have hA₄y : A₄ ⟨x.snd, hy⟩ = -A₃ ⟨x.fst, hp⟩ := eq_neg_of_add_eq_zero_right hsum0
  have hinv := congrArg (closedInv A₄ hA₄_closed hA₄_bij) hA₄y
  rw [closedInv_apply A₄ hA₄_closed hA₄_bij ⟨x.snd, hy⟩, map_neg] at hinv
  dsimp only at hinv
  rw [hinv, hB ⟨x.fst, hp⟩]

private def rightShiftSeq (y : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => y n

private lemma rightShift_memLp (y : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (rightShiftSeq y) 2 := by
  have h0 : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hs : Summable (fun n : ℕ ↦ ‖rightShiftSeq y (n + 1)‖ ^ 2) := by
    have h := (lp.memℓp y).summable h0
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h
  have hs' : Summable (fun n : ℕ ↦ ‖rightShiftSeq y n‖ ^ 2) := (summable_nat_add_iff 1).mp hs
  rw [memℓp_gen_iff (by simp)]
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hs'

private lemma rightShift_norm_sq (y : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖(⟨rightShiftSeq y, rightShift_memLp y⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2 = ‖y‖ ^ 2 := by
  have h0 : 0 < (2 : ℝ≥0∞).toReal := by simp
  let sy : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨rightShiftSeq y, rightShift_memLp y⟩
  have hsy_sum : Summable (fun n : ℕ ↦ ‖sy n‖ ^ 2) := by
    have h := (lp.memℓp sy).summable h0
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h
  have hsy_sq : ‖sy‖ ^ 2 = ∑' n : ℕ, ‖sy n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum h0 sy
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h
  have hy_sq : ‖y‖ ^ 2 = ∑' n : ℕ, ‖y n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum h0 y
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h
  rw [hsy_sq, hy_sq, Summable.tsum_eq_zero_add hsy_sum]
  have hz : ‖sy 0‖ ^ 2 = 0 := by simp [sy, rightShiftSeq]
  rw [hz, zero_add]
  rfl

/-- Unilateral right shift `S : ℓ² →L[ℂ] ℓ²` (`(S y)₀ = 0`, `(S y)_{n+1} = y_n`). -/
def rightShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨rightShiftSeq y, rightShift_memLp y⟩
      map_add' := fun y₁ y₂ ↦ by
        ext n
        change rightShiftSeq (fun i ↦ y₁ i + y₂ i) n =
          rightShiftSeq y₁ n + rightShiftSeq y₂ n
        cases n <;> simp [rightShiftSeq]
      map_smul' := fun c y ↦ by
        ext n
        change rightShiftSeq (fun i ↦ c * y i) n = c * rightShiftSeq y n
        cases n <;> simp [rightShiftSeq] }
    1
    (fun y ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      exact (rightShift_norm_sq y).le)

@[simp]
theorem rightShift_apply_zero (y : lp (fun _ : ℕ ↦ ℂ) 2) : rightShift y 0 = 0 := by
  rfl

@[simp]
theorem rightShift_apply_succ (y : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    rightShift y (n + 1) = y n := by
  rfl

theorem rightShift_injective : Function.Injective rightShift := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  ext n
  have hn := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z (n + 1)) hy
  simpa using hn

theorem rightShift_not_surjective : ¬ Function.Surjective rightShift := by
  intro hsurj
  obtain ⟨y, hy⟩ := hsurj (lp.single 2 0 (1 : ℂ))
  have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z 0) hy
  rw [rightShift_apply_zero, lp.single_apply_self] at h0
  exact zero_ne_one h0

/-- **Decoupled Right-Shift Counterexample** (`Manuscript.tex` L931--962):
On `Z = ℓ²(ℕ)` with `E = diag(I, 0)` and `A(p, y) = (-2p + y, -Sp + Sy)`, the algebraic
block `A₄ = S` is injective but not surjective, yet all assumptions of Proposition 3 hold with
`A_a = I` and `A_r = -I` generates a contraction semigroup. -/
theorem coupled_noninvertible_example :
    let Z := lp (fun _ : ℕ ↦ ℂ) 2
    let S := rightShift
    let A₁clm : WithLp 2 (Z × Z) →L[ℂ] Z :=
      (-2 : ℂ) • WithLp.fstL 2 ℂ Z Z + WithLp.sndL 2 ℂ Z Z
    let A₂clm : WithLp 2 (Z × Z) →L[ℂ] Z :=
      -(S.comp (WithLp.fstL 2 ℂ Z Z)) + S.comp (WithLp.sndL 2 ℂ Z Z)
    let A₁ : WithLp 2 (Z × Z) →ₗ.[ℂ] Z := A₁clm.toLinearMap.toPMap ⊤
    let A₂ : WithLp 2 (Z × Z) →ₗ.[ℂ] Z := A₂clm.toLinearMap.toPMap ⊤
    Function.Injective S ∧
      ¬ Function.Surjective S ∧
      (∀ x ∈ coupledDom A₁ A₂, x.snd = (ContinuousLinearMap.id ℂ Z) x.fst) ∧
      (∀ p : (coupledOp A₁ A₂).domain, (p : WithLp 2 (Z × Z)) ∈ coupledDom A₁ A₂ →
        (⟪coupledOp A₁ A₂ p, (p : WithLp 2 (Z × Z))⟫_ℂ).re ≤ 0) ∧
      (∀ q : Z, ∃ p : (coupledOp A₁ A₂).domain,
        blockE (X₂ := Z) (ContinuousLinearMap.id ℂ Z) (p : WithLp 2 (Z × Z)) -
          coupledOp A₁ A₂ p = WithLp.toLp 2 (q, (0 : Z))) ∧
      coupledReducedOp A₁ A₂ (ContinuousLinearMap.id ℂ Z) =
        ((-ContinuousLinearMap.id ℂ Z : Z →L[ℂ] Z).toLinearMap).toPMap ⊤ ∧
      GeneratesContractionSemigroup (coupledReducedOp A₁ A₂ (ContinuousLinearMap.id ℂ Z)) ∧
      IsERadial (blockERestrictXc (ContinuousLinearMap.id ℂ Z))
        (constrainedOpXc (coupledOp A₁ A₂) (ContinuousLinearMap.id ℂ Z)) := by
  let Z := lp (fun _ : ℕ ↦ ℂ) 2
  let S := rightShift
  let A₁clm : WithLp 2 (Z × Z) →L[ℂ] Z :=
    (-2 : ℂ) • WithLp.fstL 2 ℂ Z Z + WithLp.sndL 2 ℂ Z Z
  let A₂clm : WithLp 2 (Z × Z) →L[ℂ] Z :=
    -(S.comp (WithLp.fstL 2 ℂ Z Z)) + S.comp (WithLp.sndL 2 ℂ Z Z)
  let A₁ : WithLp 2 (Z × Z) →ₗ.[ℂ] Z := A₁clm.toLinearMap.toPMap ⊤
  let A₂ : WithLp 2 (Z × Z) →ₗ.[ℂ] Z := A₂clm.toLinearMap.toPMap ⊤
  have hAa : ∀ x ∈ coupledDom A₁ A₂, x.snd = (ContinuousLinearMap.id ℂ Z) x.fst := by
    intro x hx
    obtain ⟨_, hA₂⟩ := (mem_coupledDom_iff A₁ A₂ x).mp hx
    have hS : -(S x.fst) + S x.snd = 0 := hA₂
    have h1 : -(S x.fst) = -(S x.snd) := add_eq_zero_iff_eq_neg.mp hS
    exact rightShift_injective (neg_inj.mp h1).symm
  have hdiss : ∀ p : (coupledOp A₁ A₂).domain, (p : WithLp 2 (Z × Z)) ∈ coupledDom A₁ A₂ →
      (⟪coupledOp A₁ A₂ p, (p : WithLp 2 (Z × Z))⟫_ℂ).re ≤ 0 := by
    intro p hpD
    have hpdom := ((mem_coupledDom_iff A₁ A₂ _).mp hpD).1
    have hpsnd : (p : WithLp 2 (Z × Z)).snd = (p : WithLp 2 (Z × Z)).fst := hAa p hpD
    have hA₂ : A₂ ⟨(p : WithLp 2 (Z × Z)), hpdom.2⟩ = 0 :=
      ((mem_coupledDom_iff A₁ A₂ _).mp hpD).2
    have hA₁ : A₁ ⟨(p : WithLp 2 (Z × Z)), hpdom.1⟩ =
        -(p : WithLp 2 (Z × Z)).fst := by
      change (-2 : ℂ) • (p : WithLp 2 (Z × Z)).fst + (p : WithLp 2 (Z × Z)).snd =
        -(p : WithLp 2 (Z × Z)).fst
      rw [hpsnd, neg_smul, two_smul]
      abel
    rw [WithLp.prod_inner_apply, coupledOp_apply A₁ A₂ p hpdom.1 hpdom.2]
    rw [hA₁, hA₂, inner_zero_left, add_zero, inner_neg_left, Complex.neg_re]
    have hnn : 0 ≤ (⟪(p : WithLp 2 (Z × Z)).fst, (p : WithLp 2 (Z × Z)).fst⟫_ℂ).re := by
      rw [← RCLike.re_to_complex, ← @norm_sq_eq_re_inner ℂ]
      exact sq_nonneg _
    change -(⟪(p : WithLp 2 (Z × Z)).fst, (p : WithLp 2 (Z × Z)).fst⟫_ℂ).re ≤ 0
    linarith
  have hrange : ∀ q : Z, ∃ p : (coupledOp A₁ A₂).domain,
      blockE (X₂ := Z) (ContinuousLinearMap.id ℂ Z) (p : WithLp 2 (Z × Z)) -
        coupledOp A₁ A₂ p = WithLp.toLp 2 (q, (0 : Z)) := by
    intro q
    let p : WithLp 2 (Z × Z) := WithLp.toLp 2 ((1 / 2 : ℂ) • q, (1 / 2 : ℂ) • q)
    have hpdom : p ∈ (coupledOp A₁ A₂).domain :=
      coupledOp_domain A₁ A₂ ▸ Submodule.mem_inf.mpr ⟨Submodule.mem_top, Submodule.mem_top⟩
    refine ⟨⟨p, hpdom⟩, ?_⟩
    refine (WithLp.prodContinuousLinearEquiv 2 ℂ Z Z).injective (Prod.ext ?_ ?_)
    · change (blockE (X₂ := Z) (ContinuousLinearMap.id ℂ Z) p -
        coupledOp A₁ A₂ ⟨p, hpdom⟩).fst = (WithLp.toLp 2 (q, (0 : Z))).fst
      rw [WithLp.sub_fst, blockE_fst, ContinuousLinearMap.id_apply,
        coupledOp_apply A₁ A₂ ⟨p, hpdom⟩ Submodule.mem_top Submodule.mem_top,
        WithLp.toLp_fst, WithLp.toLp_fst]
      change (1 / 2 : ℂ) • q - ((-2 : ℂ) • ((1 / 2 : ℂ) • q) + (1 / 2 : ℂ) • q) = q
      module
    · change (blockE (X₂ := Z) (ContinuousLinearMap.id ℂ Z) p -
        coupledOp A₁ A₂ ⟨p, hpdom⟩).snd = (WithLp.toLp 2 (q, (0 : Z))).snd
      rw [WithLp.sub_snd, blockE_snd,
        coupledOp_apply A₁ A₂ ⟨p, hpdom⟩ Submodule.mem_top Submodule.mem_top,
        WithLp.toLp_snd, WithLp.toLp_snd]
      change (0 : Z) - (-(S ((1 / 2 : ℂ) • q)) + S ((1 / 2 : ℂ) • q)) = 0
      rw [neg_add_cancel, sub_zero]
  have hAr_eq :
      coupledReducedOp A₁ A₂ (ContinuousLinearMap.id ℂ Z) =
        ((-ContinuousLinearMap.id ℂ Z : Z →L[ℂ] Z).toLinearMap).toPMap ⊤ := by
    refine LinearPMap.ext ?_ ?_
    · ext p
      rw [mem_coupledReducedOp_domain_iff, mem_coupledDom_iff]
      have htop : p ∈ (((-ContinuousLinearMap.id ℂ Z : Z →L[ℂ] Z).toLinearMap).toPMap ⊤).domain :=
        Submodule.mem_top
      constructor
      · intro _; exact htop
      · intro _
        refine ⟨Submodule.mem_inf.mpr ⟨Submodule.mem_top, Submodule.mem_top⟩, ?_⟩
        change -(S p) + S p = 0
        exact neg_add_cancel _
    · intro p hp _
      change (-2 : ℂ) • (p : Z) + (p : Z) = -(p : Z)
      rw [neg_smul, two_smul]
      abel
  have hprop := coupled_system_wellposed_and_eRadial A₁ A₂ hdiss hrange
    (ContinuousLinearMap.id ℂ Z) hAa
  exact ⟨rightShift_injective, rightShift_not_surjective, hAa, hdiss, hrange, hAr_eq,
    hprop.1, hprop.2.2.2⟩

end CoupledRemarkAndExample

end Papers.arxiv_2611_12721

end
