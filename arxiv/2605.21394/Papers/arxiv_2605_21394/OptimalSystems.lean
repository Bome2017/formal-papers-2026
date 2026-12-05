module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abbas Jaber Al Furaiji, Ghorbanali
   Haghighatdoost, Mustafa Bazghandi, "Similarity Solutions for the Flux limited Keller Segel
   System with Time Varying Chemical Decay Rate", arXiv:2605.21394 (arXiv:2605.21394v2),
   https://arxiv.org/abs/2605.21394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.ProjectiveOptimalSystem
public import Papers.arxiv_2605_21394.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimal Systems of One-Dimensional Symmetry Subalgebras

Ovsiannikov optimal 1D subalgebra systems for Section 5 of Al-Furaiji, Haghighatdoost, and
Bazghandi (`arXiv:2605.21394v2`) under standard Lean axioms:
1. Generic decay (`𝔤^gen_κ = ⟨X₁, G_κ⟩`): 2D Abelian, connected and reflection-extended.
2. Constant nonzero decay (`A_{κ₀} = ⟨X₁, X₂, X₃⟩`, `0 < τ`, `κ₀ ≠ 0`): 3D solvable non-Abelian,
   `constConnectedInnerAutSet`, 5-branch connected and reflection-extended optimal systems.
3. Zero decay (`A_0 = ⟨∂_x, ∂_v, ∂_t⟩`): trivial inner action, projective systems, comparisons.

## Source correspondence
`Flux-limited_KS_3.tex` (`arXiv:2605.21394v2`), Section 5
(`\ref{sec:optimal-systems}`, 703--1049): 5.1 (740--817), 5.2
(`\eqref{eq:optimal-constant-commutators}`, 818--955), 5.3 (956--973), 5.4 (974--1017), 5.5
(1018--1038).

## Formalization Notes
None in this module.
-/

public section
open scoped ContDiff
namespace Papers.arxiv_2605_21394

private lemma repr_fin2_ext_iff {M : Type*} [AddCommGroup M] [Module ℝ M]
    (b : Module.Basis (Fin 2) ℝ M) (x y : M) :
    x = y ↔ b.repr x 0 = b.repr y 0 ∧ b.repr x 1 = b.repr y 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩,
    fun ⟨_, _⟩ ↦ b.repr.injective <| Finsupp.ext fun i ↦ by fin_cases i <;> assumption⟩
private lemma repr_fin3_ext_iff {M : Type*} [AddCommGroup M] [Module ℝ M]
    (b : Module.Basis (Fin 3) ℝ M) (x y : M) :
    x = y ↔ b.repr x 0 = b.repr y 0 ∧ b.repr x 1 = b.repr y 1 ∧ b.repr x 2 = b.repr y 2 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩,
    fun ⟨_, _, _⟩ ↦ b.repr.injective <| Finsupp.ext fun i ↦ by fin_cases i <;> assumption⟩
private lemma repr_equivFun_symm {M : Type*} [AddCommGroup M] [Module ℝ M] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ M) (v : Fin n → ℝ) (i : Fin n) :
    b.repr (b.equivFun.symm v) i = v i := by
  change b.equivFun (b.equivFun.symm v) i = v i; rw [LinearEquiv.apply_symm_apply]
private lemma basis_repr_self_fin {M : Type*} [AddCommGroup M] [Module ℝ M] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ M) (i j : Fin n) :
    b.repr (b i) j = if i = j then 1 else 0 := by rw [b.repr_self, Finsupp.single_apply]
private lemma ne_of_repr_ne {M : Type*} [AddCommGroup M] [Module ℝ M] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ M) {x y : M} (i : Fin n) (h : b.repr x i ≠ b.repr y i) :
    x ≠ y := fun hxy ↦ h (congrArg (fun v ↦ b.repr v i) hxy)
private lemma repr_eq_of_eq {M : Type*} [AddCommGroup M] [Module ℝ M] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ M) (i : Fin n) {x y : M} (h : x = y) :
    b.repr x i = b.repr y i := congrArg (fun v ↦ b.repr v i) h
private lemma nonneg_eq_zero_of_eq_neg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = -a) :
    a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
private lemma isAutSubgroup_adjoin_involution {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {G : Set (L ≃ₗ⁅ℝ⁆ L)} (hG : LieSubalgebra.IsAutSubgroup G) {r : L ≃ₗ⁅ℝ⁆ L}
    (hr : r.trans r = LieEquiv.refl) (hcomm : ∀ g ∈ G, r.trans g = g.trans r) :
    LieSubalgebra.IsAutSubgroup (G ∪ (fun g ↦ g.trans r) '' G) := by
  have hrr (x) : r (r x) = x := congrArg (fun k : _ ≃ₗ⁅ℝ⁆ _ ↦ k x) hr
  have hc {g} (hg : g ∈ G) (x) : g (r x) = r (g x) :=
    congrArg (fun k : _ ≃ₗ⁅ℝ⁆ _ ↦ k x) (hcomm g hg)
  refine ⟨Or.inl hG.refl_mem, ?_, ?_⟩
  · rintro _ (hg | ⟨g, hg, rfl⟩)
    · exact Or.inl (hG.symm_mem hg)
    · refine Or.inr ⟨g.symm, hG.symm_mem hg, LieEquiv.ext fun x ↦ (g.trans r).injective ?_⟩
      change r (g (r (g.symm x))) = (g.trans r) ((g.trans r).symm x)
      rw [LieEquiv.apply_symm_apply, hc hg, LieEquiv.apply_symm_apply, hrr]
  · rintro k₁ (hg₁ | ⟨g₁, hg₁, rfl⟩) k₂ (hg₂ | ⟨g₂, hg₂, rfl⟩)
    · exact Or.inl (hG.trans_mem hg₁ hg₂)
    · exact Or.inr ⟨k₁.trans g₂, hG.trans_mem hg₁ hg₂, LieEquiv.ext fun _ ↦ rfl⟩
    · exact Or.inr ⟨g₁.trans k₂, hG.trans_mem hg₁ hg₂, LieEquiv.ext fun x ↦ (hc hg₂ _).symm⟩
    · exact Or.inl <| (LieEquiv.ext fun x ↦ by
        change r (g₂ (r (g₁ x))) = g₂ (g₁ x); rw [hc hg₂, hrr] :
        (g₁.trans r).trans (g₂.trans r) = g₁.trans g₂) ▸ hG.trans_mem hg₁ hg₂
private lemma isOptimalOneDimSystem_adjoin_involution {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {G : Set (L ≃ₗ⁅ℝ⁆ L)} {r : L ≃ₗ⁅ℝ⁆ L} {S_conn S_ext : Set L}
    (hconn : LieAlgebra.IsOptimalOneDimSystem G S_conn) (hsub : S_ext ⊆ S_conn)
    (hcomm : ∀ g ∈ G, r.trans g = g.trans r)
    (hcov : ∀ y ∈ S_conn, y ∈ S_ext ∨ ∃ y' ∈ S_ext, ∃ d : ℝ, d ≠ 0 ∧ r y = d • y')
    (huniq : ∀ x ∈ S_ext, ∃ x' ∈ S_conn, ∃ d : ℝ, d ≠ 0 ∧ r x = d • x' ∧
      (x' ∈ S_ext → x' = x)) :
    LieAlgebra.IsOptimalOneDimSystem (G ∪ (fun g ↦ g.trans r) '' G) S_ext := by
  refine ⟨fun x hx ↦ hconn.1 x (hsub hx), fun x hx ↦ ?_, fun x hx y hy ⟨g, hg, c, hc, hgx⟩ ↦ ?_⟩
  · obtain ⟨y, hy, g, hg, c, hc, hgx⟩ := hconn.2.1 x hx
    rcases hcov y hy with hy' | ⟨y', hy', d, hd, hry⟩
    · exact ⟨y, hy', g, Or.inl hg, c, hc, hgx⟩
    · exact ⟨y', hy', g.trans r, Or.inr ⟨g, hg, rfl⟩, c * d, mul_ne_zero hc hd, by
        change r (g x) = _; rw [hgx, map_smul, hry, smul_smul]⟩
  · rcases hg with hg | ⟨g, hg, rfl⟩
    · exact hconn.2.2 x (hsub hx) y (hsub hy) ⟨g, hg, c, hc, hgx⟩
    · obtain ⟨x', hx', d, hd, hrx, hmatch⟩ := huniq x hx
      have hcommx : g (r x) = r (g x) := congrArg (fun k : _ ≃ₗ⁅ℝ⁆ _ ↦ k x) (hcomm g hg)
      have hg' : g x' = (d⁻¹ * c) • y := by
        have h1 : d • g x' = c • y := by rw [← map_smul, ← hrx, hcommx]; exact hgx
        simpa [smul_smul, inv_mul_cancel₀ hd] using congrArg (d⁻¹ • ·) h1
      have hxy := hconn.2.2 x' hx' y (hsub hy)
        ⟨g, hg, d⁻¹ * c, mul_ne_zero (inv_ne_zero hd) hc, hg'⟩
      exact (hmatch (hxy ▸ hy)).symm.trans hxy

/-! ### 1. Generic two-dimensional Abelian symmetry algebra -/

section Generic
variable (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ)
/-- The adjoint homomorphism on `genericSymmetrySubalgebra` vanishes. -/
@[simp] theorem ad_genericSymmetrySubalgebra_eq_zero :
    LieAlgebra.ad ℝ (genericSymmetrySubalgebra τ κ hκ t₀) = 0 :=
  LieAlgebra.ad_hom_eq_zero_of_isLieAbelian ℝ _
/-- Connected optimal generator set `{G_κ} ∪ {X₁ + σ • G_κ | σ ∈ ℝ}` for generic decay. -/
noncomputable def genericOptimalVecConnected : Set (genericSymmetrySubalgebra τ κ hκ t₀) :=
  {genericBasis τ κ hκ t₀ 1} ∪
    Set.range (fun σ : ℝ ↦ genericBasis τ κ hκ t₀ 0 + σ • genericBasis τ κ hκ t₀ 1)
/-- Membership in `genericOptimalVecConnected`. -/
@[simp] lemma mem_genericOptimalVecConnected_iff (x : genericSymmetrySubalgebra τ κ hκ t₀) :
    x ∈ genericOptimalVecConnected τ κ hκ t₀ ↔ x = genericBasis τ κ hκ t₀ 1 ∨
      ∃ σ : ℝ, genericBasis τ κ hκ t₀ 0 + σ • genericBasis τ κ hκ t₀ 1 = x := by rfl
/-- `genericOptimalVecConnected` coincides with `LieAlgebra.twoDimProjectiveVecSet`. -/
theorem genericOptimalVecConnected_eq_twoDimProjectiveVecSet :
    genericOptimalVecConnected τ κ hκ t₀ =
      LieAlgebra.twoDimProjectiveVecSet (genericBasis τ κ hκ t₀) := by
  ext x; simp only [mem_genericOptimalVecConnected_iff, LieAlgebra.mem_twoDimProjectiveVecSet_iff]
  exact or_congr_right ⟨fun ⟨σ, h⟩ ↦ ⟨-σ, by simpa [neg_smul] using h⟩,
    fun ⟨γ, h⟩ ↦ ⟨-γ, by simpa [neg_smul, sub_eq_add_neg] using h⟩⟩
/-- Spatial translation `X₁` belongs to `genericOptimalVecConnected` at `σ = 0`. -/
theorem genericBasis_zero_mem_genericOptimalVecConnected :
    genericBasis τ κ hκ t₀ 0 ∈ genericOptimalVecConnected τ κ hκ t₀ := Or.inr ⟨0, by simp⟩
/-- **Connected optimal one-dimensional system (generic decay)** under `{LieEquiv.refl}`. -/
theorem isOptimalOneDimSystem_genericConnected :
    LieAlgebra.IsOptimalOneDimSystem ({LieEquiv.refl} : Set
      (genericSymmetrySubalgebra τ κ hκ t₀ ≃ₗ⁅ℝ⁆ genericSymmetrySubalgebra τ κ hκ t₀))
      (genericOptimalVecConnected τ κ hκ t₀) :=
  (genericOptimalVecConnected_eq_twoDimProjectiveVecSet τ κ hκ t₀).symm ▸
    LieAlgebra.isOptimalOneDimSystem_twoDimProjectiveVecSet _
/-- **Connected optimal subalgebra system (generic decay)** under `{LieEquiv.refl}`. -/
theorem isOptimalSubalgebraSystem_genericConnected :
    LieSubalgebra.IsOptimalSubalgebraSystem ({LieEquiv.refl} : Set
      (genericSymmetrySubalgebra τ κ hκ t₀ ≃ₗ⁅ℝ⁆ genericSymmetrySubalgebra τ κ hκ t₀))
      (LieAlgebra.oneDimSubalgebras ℝ (genericSymmetrySubalgebra τ κ hκ t₀))
      (LieAlgebra.oneDimSubalgebra ℝ '' genericOptimalVecConnected τ κ hκ t₀) :=
  (isOptimalOneDimSystem_genericConnected τ κ hκ t₀).isOptimalSubalgebraSystem rfl
/-- Distinct mixed parameters `σ₁ ≠ σ₂` yield non-conjugate lines under `{LieEquiv.refl}`. -/
theorem not_areConjugateUnder_genericConnected_of_ne {σ₁ σ₂ : ℝ} (hσ : σ₁ ≠ σ₂) :
    ¬ LieSubalgebra.AreConjugateUnder ({LieEquiv.refl} : Set
        (genericSymmetrySubalgebra τ κ hκ t₀ ≃ₗ⁅ℝ⁆ genericSymmetrySubalgebra τ κ hκ t₀))
        (LieAlgebra.oneDimSubalgebra ℝ (genericBasis τ κ hκ t₀ 0 + σ₁ • genericBasis τ κ hκ t₀ 1))
        (LieAlgebra.oneDimSubalgebra ℝ
          (genericBasis τ κ hκ t₀ 0 + σ₂ • genericBasis τ κ hκ t₀ 1)) := by
  rw [LieSubalgebra.areConjugateUnder_singleton_refl_iff]; intro heq
  have hsub (σ : ℝ) : genericBasis τ κ hκ t₀ 0 + σ • genericBasis τ κ hκ t₀ 1 =
      genericBasis τ κ hκ t₀ 0 - (-σ) • genericBasis τ κ hκ t₀ 1 := by simp [neg_smul]
  rw [hsub σ₁, hsub σ₂, LieAlgebra.oneDimSubalgebra_basis_sub_smul_eq_iff] at heq
  exact hσ (neg_injective heq)
/-- Involutive Lie automorphism on `genericSymmetrySubalgebra` (`X₁ ↦ -X₁`, `G_κ ↦ G_κ`). -/
noncomputable def genericSpaceReflection :
    genericSymmetrySubalgebra τ κ hκ t₀ ≃ₗ⁅ℝ⁆ genericSymmetrySubalgebra τ κ hκ t₀ :=
  let F : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun u ↦ ![-u 0, u 1], invFun := fun u ↦ ![-u 0, u 1]
      left_inv := fun u ↦ by ext i; fin_cases i <;> simp
      right_inv := fun u ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [neg_add_rev]; ring
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp }
  { __ := (genericBasis τ κ hκ t₀).equivFun.trans (F.trans (genericBasis τ κ hκ t₀).equivFun.symm)
    map_lie' := fun {x y} ↦ by rw [trivial_lie_zero _ _ x y, trivial_lie_zero]; simp }
@[simp] private lemma repr_genericSpaceReflection (x : genericSymmetrySubalgebra τ κ hκ t₀)
    (i : Fin 2) : (genericBasis τ κ hκ t₀).repr (genericSpaceReflection τ κ hκ t₀ x) i =
      if i = 0 then -(genericBasis τ κ hκ t₀).repr x 0 else (genericBasis τ κ hκ t₀).repr x 1 := by
  change (genericBasis τ κ hκ t₀).repr ((genericBasis τ κ hκ t₀).equivFun.symm _) i = _
  rw [repr_equivFun_symm]; fin_cases i <;> simp
/-- `genericSpaceReflection` negates `X₁`. -/
@[simp] lemma genericSpaceReflection_apply_zero :
    genericSpaceReflection τ κ hκ t₀ (genericBasis τ κ hκ t₀ 0) = -genericBasis τ κ hκ t₀ 0 := by
  rw [repr_fin2_ext_iff (genericBasis τ κ hκ t₀)]; simp
/-- `genericSpaceReflection` fixes `G_κ`. -/
@[simp] lemma genericSpaceReflection_apply_one :
    genericSpaceReflection τ κ hκ t₀ (genericBasis τ κ hκ t₀ 1) = genericBasis τ κ hκ t₀ 1 := by
  rw [repr_fin2_ext_iff (genericBasis τ κ hκ t₀)]; simp
/-- `genericSpaceReflection` is an involution under composition. -/
@[simp] theorem genericSpaceReflection_trans_self :
    (genericSpaceReflection τ κ hκ t₀).trans (genericSpaceReflection τ κ hκ t₀) =
      LieEquiv.refl :=
  LieEquiv.ext fun x ↦ by rw [repr_fin2_ext_iff (genericBasis τ κ hκ t₀)]; simp
/-- `genericSpaceReflection` equals its own inverse. -/
@[simp] theorem genericSpaceReflection_symm :
    (genericSpaceReflection τ κ hκ t₀).symm = genericSpaceReflection τ κ hκ t₀ := by rfl
/-- Reflection-extended automorphism subgroup `{refl, genericSpaceReflection}`. -/
noncomputable def genericExtendedAutSet :
    Set (genericSymmetrySubalgebra τ κ hκ t₀ ≃ₗ⁅ℝ⁆ genericSymmetrySubalgebra τ κ hκ t₀) :=
  {LieEquiv.refl, genericSpaceReflection τ κ hκ t₀}
/-- `genericExtendedAutSet` is an automorphism subgroup of `genericSymmetrySubalgebra`. -/
theorem isAutSubgroup_genericExtendedAutSet :
    LieSubalgebra.IsAutSubgroup (genericExtendedAutSet τ κ hκ t₀) :=
  ⟨Or.inl rfl, by rintro g (rfl | rfl) <;> simp [genericExtendedAutSet],
    by rintro g (rfl | rfl) h (rfl | rfl) <;> simp [genericExtendedAutSet, LieEquiv.ext_iff]⟩
/-- Reflection-extended optimal generator set `{G_κ} ∪ {X₁ + σ • G_κ | 0 ≤ σ}`. -/
noncomputable def genericOptimalVecExtended : Set (genericSymmetrySubalgebra τ κ hκ t₀) :=
  {genericBasis τ κ hκ t₀ 1} ∪
    (fun σ : ℝ ↦ genericBasis τ κ hκ t₀ 0 + σ • genericBasis τ κ hκ t₀ 1) '' {σ : ℝ | 0 ≤ σ}
/-- Membership in `genericOptimalVecExtended`. -/
@[simp] lemma mem_genericOptimalVecExtended_iff (x : genericSymmetrySubalgebra τ κ hκ t₀) :
    x ∈ genericOptimalVecExtended τ κ hκ t₀ ↔ x = genericBasis τ κ hκ t₀ 1 ∨
      ∃ σ : ℝ, 0 ≤ σ ∧ genericBasis τ κ hκ t₀ 0 + σ • genericBasis τ κ hκ t₀ 1 = x := by rfl
/-- **Reflection-extended optimal one-dimensional system (generic decay)**. -/
theorem isOptimalOneDimSystem_genericExtended :
    LieAlgebra.IsOptimalOneDimSystem (genericExtendedAutSet τ κ hκ t₀)
      (genericOptimalVecExtended τ κ hκ t₀) := by
  rw [show genericExtendedAutSet τ κ hκ t₀ = {LieEquiv.refl} ∪
      (fun g : genericSymmetrySubalgebra τ κ hκ t₀ ≃ₗ⁅ℝ⁆ _ ↦
        g.trans (genericSpaceReflection τ κ hκ t₀)) '' {LieEquiv.refl} from by
    ext e; simp [genericExtendedAutSet, or_comm, LieEquiv.ext_iff]]
  refine isOptimalOneDimSystem_adjoin_involution (isOptimalOneDimSystem_genericConnected τ κ hκ t₀)
    (fun _ hx ↦ hx.imp id fun ⟨σ, _, h⟩ ↦ ⟨σ, h⟩)
    (by rintro _ rfl; exact LieEquiv.ext fun _ ↦ rfl) ?_ ?_
  · rintro _ (rfl | ⟨σ, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · rcases le_or_gt 0 σ with hσ | hσ
      · exact Or.inl (Or.inr ⟨σ, hσ, rfl⟩)
      · exact Or.inr ⟨_, Or.inr ⟨-σ, neg_nonneg.mpr hσ.le, rfl⟩, -1, by norm_num,
          by simp [neg_smul]⟩
  · rintro _ (rfl | ⟨σ₁, hσ₁, rfl⟩)
    · exact ⟨_, Or.inl rfl, 1, one_ne_zero, by simp, fun _ ↦ rfl⟩
    · refine ⟨_, Or.inr ⟨-σ₁, rfl⟩, -1, by norm_num, by simp [neg_smul], ?_⟩
      rintro (heq | ⟨σ₂, hσ₂, heq⟩)
      · exact absurd heq (ne_of_repr_ne (genericBasis τ κ hκ t₀) 0 (by simp))
      · have h1 : σ₂ = -σ₁ := by simpa using repr_eq_of_eq (genericBasis τ κ hκ t₀) 1 heq
        rcases nonneg_eq_zero_of_eq_neg hσ₁ hσ₂ h1 with ⟨rfl, rfl⟩; simp
/-- **Reflection-extended optimal subalgebra system (generic decay)**. -/
theorem isOptimalSubalgebraSystem_genericExtended :
    LieSubalgebra.IsOptimalSubalgebraSystem (genericExtendedAutSet τ κ hκ t₀)
      (LieAlgebra.oneDimSubalgebras ℝ (genericSymmetrySubalgebra τ κ hκ t₀))
      (LieAlgebra.oneDimSubalgebra ℝ '' genericOptimalVecExtended τ κ hκ t₀) :=
  (isOptimalOneDimSystem_genericExtended τ κ hκ t₀).isOptimalSubalgebraSystem
    (isAutSubgroup_genericExtendedAutSet τ κ hκ t₀).refl_mem
end Generic

/-! ### 2. Constant-decay symmetry algebra: structure and adjoint automorphisms -/

section ConstDecay
variable (τ κ₀ : ℝ)
/-- Basis commutator `⁅X₁, X₂⁆ = 0`. -/
@[simp] theorem lie_constDecayBasis_zero_one :
    ⁅constDecayBasis τ κ₀ 0, constDecayBasis τ κ₀ 1⁆ = 0 := by ext1; simp
/-- Basis commutator `⁅X₂, X₁⁆ = 0`. -/
@[simp] theorem lie_constDecayBasis_one_zero :
    ⁅constDecayBasis τ κ₀ 1, constDecayBasis τ κ₀ 0⁆ = 0 := by ext1; simp
/-- Basis commutator `⁅X₁, X₃⁆ = 0`. -/
@[simp] theorem lie_constDecayBasis_zero_two :
    ⁅constDecayBasis τ κ₀ 0, constDecayBasis τ κ₀ 2⁆ = 0 := by ext1; simp
/-- Basis commutator `⁅X₃, X₁⁆ = 0`. -/
@[simp] theorem lie_constDecayBasis_two_zero :
    ⁅constDecayBasis τ κ₀ 2, constDecayBasis τ κ₀ 0⁆ = 0 := by ext1; simp
/-- Basis commutator `⁅X₂, X₃⁆ = (κ₀ / τ) • X₂`. -/
@[simp] theorem lie_constDecayBasis_one_two :
    ⁅constDecayBasis τ κ₀ 1, constDecayBasis τ κ₀ 2⁆ = (κ₀ / τ) • constDecayBasis τ κ₀ 1 := by
  ext1; simp
/-- Basis commutator `⁅X₃, X₂⁆ = -(κ₀ / τ) • X₂`. -/
@[simp] theorem lie_constDecayBasis_two_one :
    ⁅constDecayBasis τ κ₀ 2, constDecayBasis τ κ₀ 1⁆ = -(κ₀ / τ) • constDecayBasis τ κ₀ 1 := by
  ext1; simp
private lemma lie_constDecay_eq_smul (x y : constDecaySymmetrySubalgebra τ κ₀) :
    ⁅x, y⁆ = ((κ₀ / τ) * ((constDecayBasis τ κ₀).repr x 1 * (constDecayBasis τ κ₀).repr y 2 -
      (constDecayBasis τ κ₀).repr x 2 * (constDecayBasis τ κ₀).repr y 1)) •
      constDecayBasis τ κ₀ 1 := by
  have hd (z) := ((constDecayBasis τ κ₀).sum_repr z).symm
  conv_lhs => rw [hd x, hd y]
  simp only [Fin.sum_univ_three, add_lie, lie_add, smul_lie, lie_smul, lie_self,
    lie_constDecayBasis_zero_one, lie_constDecayBasis_one_zero, lie_constDecayBasis_zero_two,
    lie_constDecayBasis_two_zero, lie_constDecayBasis_one_two, lie_constDecayBasis_two_one,
    smul_zero, add_zero, zero_add, smul_neg, neg_smul, smul_smul]
  rw [repr_fin3_ext_iff (constDecayBasis τ κ₀)]; exact ⟨by simp, by simp; ring, by simp⟩
/-- The adjoint operator `ad(X₁)` vanishes identically on `constDecaySymmetrySubalgebra`. -/
@[simp] theorem ad_constDecayBasis_zero :
    LieAlgebra.ad ℝ (constDecaySymmetrySubalgebra τ κ₀) (constDecayBasis τ κ₀ 0) = 0 :=
  LinearMap.ext fun y ↦ by rw [LieAlgebra.ad_apply, lie_constDecay_eq_smul]; simp
/-- Spatial translation `X₁` lies in the center of `constDecaySymmetrySubalgebra`. -/
theorem constDecayBasis_zero_mem_center :
    constDecayBasis τ κ₀ 0 ∈ LieAlgebra.center ℝ (constDecaySymmetrySubalgebra τ κ₀) := by
  rw [LieModule.mem_maxTrivSubmodule]; intro y; rw [lie_constDecay_eq_smul]; simp
/-- Two-dimensional subspace `⟨X₁, X₂⟩` as a `LieIdeal` of `constDecaySymmetrySubalgebra`. -/
noncomputable def constDecayAbelianIdeal : LieIdeal ℝ (constDecaySymmetrySubalgebra τ κ₀) where
  __ := Submodule.span ℝ {constDecayBasis τ κ₀ 0, constDecayBasis τ κ₀ 1}
  lie_mem {x m} _ := by
    change ⁅x, m⁆ ∈ Submodule.span ℝ {constDecayBasis τ κ₀ 0, constDecayBasis τ κ₀ 1}
    rw [lie_constDecay_eq_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
/-- `constDecayAbelianIdeal` is an Abelian Lie algebra (`[X₁, X₂] = 0`). -/
instance instIsLieAbelianConstDecayAbelianIdeal :
    IsLieAbelian (constDecayAbelianIdeal τ κ₀) := by
  constructor; rintro ⟨x, hx⟩ ⟨y, hy⟩; apply Subtype.ext
  have hz : ∀ v ∈ constDecayAbelianIdeal τ κ₀, (constDecayBasis τ κ₀).repr v 2 = 0 := by
    intro v hv; rcases Submodule.mem_span_pair.mp hv with ⟨a, b, rfl⟩; simp
  change ⁅x, y⁆ = 0; rw [lie_constDecay_eq_smul, hz x hx, hz y hy]; simp
/-- `constDecayAbelianIdeal` has `ℝ`-dimension `2`. -/
@[simp] theorem finrank_constDecayAbelianIdeal :
    Module.finrank ℝ (constDecayAbelianIdeal τ κ₀) = 2 := by
  change Module.finrank ℝ (Submodule.span ℝ {constDecayBasis τ κ₀ 0, constDecayBasis τ κ₀ 1}) = 2
  have hli : LinearIndependent ℝ ![constDecayBasis τ κ₀ 0, constDecayBasis τ κ₀ 1] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    · simpa [Fin.sum_univ_two] using repr_eq_of_eq (constDecayBasis τ κ₀) 0 hg
    · simpa [Fin.sum_univ_two] using repr_eq_of_eq (constDecayBasis τ κ₀) 1 hg
  rw [show Submodule.span ℝ {constDecayBasis τ κ₀ 0, constDecayBasis τ κ₀ 1} =
      Submodule.span ℝ (Set.range ![constDecayBasis τ κ₀ 0, constDecayBasis τ κ₀ 1]) from by
    congr 1; ext v; simp [or_comm], finrank_span_eq_card hli, Fintype.card_fin]
/-- `constDecaySymmetrySubalgebra τ κ₀` is solvable of derived length `≤ 2`. -/
instance instIsSolvableConstDecaySymmetrySubalgebra :
    LieAlgebra.IsSolvable (constDecaySymmetrySubalgebra τ κ₀) := by
  have hle : LieAlgebra.derivedSeries ℝ (constDecaySymmetrySubalgebra τ κ₀) 1 ≤
      constDecayAbelianIdeal τ κ₀ := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro u _ v _; change ⁅u, v⁆ ∈ Submodule.span ℝ {constDecayBasis τ κ₀ 0, constDecayBasis τ κ₀ 1}
    rw [lie_constDecay_eq_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  refine LieAlgebra.IsSolvable.mk (R := ℝ) (k := 2) ?_
  change ⁅LieAlgebra.derivedSeries ℝ (constDecaySymmetrySubalgebra τ κ₀) 1,
    LieAlgebra.derivedSeries ℝ (constDecaySymmetrySubalgebra τ κ₀) 1⁆ = ⊥
  rw [eq_bot_iff, LieSubmodule.lie_le_iff]; intro u hu v hv; rw [LieSubmodule.mem_bot]
  exact congrArg Subtype.val (trivial_lie_zero (constDecayAbelianIdeal τ κ₀)
    (constDecayAbelianIdeal τ κ₀) ⟨u, hle hu⟩ ⟨v, hle hv⟩)
private noncomputable def constAffineLieEquiv (ε : ℝ) (hε : ε ≠ 0) (s : ℝ) (hs : s ≠ 0) (μ : ℝ) :
    constDecaySymmetrySubalgebra τ κ₀ ≃ₗ⁅ℝ⁆ constDecaySymmetrySubalgebra τ κ₀ :=
  let F : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun u ↦ ![ε * u 0, s * u 1 + μ * u 2, u 2]
      invFun := fun u ↦ ![ε⁻¹ * u 0, s⁻¹ * (u 1 - μ * u 2), u 2]
      left_inv := fun u ↦ by
        ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hε, inv_mul_cancel_left₀ hs]
      right_inv := fun u ↦ by
        ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hε, mul_inv_cancel_left₀ hs]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp <;> ring }
  let L := (constDecayBasis τ κ₀).equivFun.trans (F.trans (constDecayBasis τ κ₀).equivFun.symm)
  { __ := L
    map_lie' := fun {x y} ↦ by
      have hr (z) (i : Fin 3) : (constDecayBasis τ κ₀).repr (L z) i =
          ![ε * (constDecayBasis τ κ₀).repr z 0,
            s * (constDecayBasis τ κ₀).repr z 1 + μ * (constDecayBasis τ κ₀).repr z 2,
            (constDecayBasis τ κ₀).repr z 2] i := by
        change (constDecayBasis τ κ₀).repr ((constDecayBasis τ κ₀).equivFun.symm (F _)) i = _
        rw [repr_equivFun_symm]; fin_cases i <;> rfl
      change L ⁅x, y⁆ = ⁅L x, L y⁆
      rw [repr_fin3_ext_iff (constDecayBasis τ κ₀), lie_constDecay_eq_smul τ κ₀ x y,
        lie_constDecay_eq_smul τ κ₀ _ _]
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hr, basis_repr_self_fin, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨trivial, by ring, trivial⟩ }
@[simp] private lemma repr_constAffineLieEquiv (ε : ℝ) (hε : ε ≠ 0) (s : ℝ) (hs : s ≠ 0) (μ : ℝ)
    (x : constDecaySymmetrySubalgebra τ κ₀) (i : Fin 3) :
    (constDecayBasis τ κ₀).repr (constAffineLieEquiv τ κ₀ ε hε s hs μ x) i = match i with
      | 0 => ε * (constDecayBasis τ κ₀).repr x 0
      | 1 => s * (constDecayBasis τ κ₀).repr x 1 + μ * (constDecayBasis τ κ₀).repr x 2
      | 2 => (constDecayBasis τ κ₀).repr x 2 := by
  change (constDecayBasis τ κ₀).repr ((constDecayBasis τ κ₀).equivFun.symm _) i = _
  rw [repr_equivFun_symm]; fin_cases i <;> simp
private lemma constAffine_eq_smul_iff {ε : ℝ} (hε : ε ≠ 0) {s : ℝ} (hs : s ≠ 0) (μ r : ℝ)
    (x y : constDecaySymmetrySubalgebra τ κ₀) :
    constAffineLieEquiv τ κ₀ ε hε s hs μ x = r • y ↔
      ε * (constDecayBasis τ κ₀).repr x 0 = r * (constDecayBasis τ κ₀).repr y 0 ∧
      s * (constDecayBasis τ κ₀).repr x 1 + μ * (constDecayBasis τ κ₀).repr x 2 =
        r * (constDecayBasis τ κ₀).repr y 1 ∧
      (constDecayBasis τ κ₀).repr x 2 = r * (constDecayBasis τ κ₀).repr y 2 := by
  rw [repr_fin3_ext_iff (constDecayBasis τ κ₀)]; simp
private lemma constAffineLieEquiv_ext {τ κ₀ ε₁ : ℝ} {hε₁ : ε₁ ≠ 0} {s₁ : ℝ} {hs₁ : s₁ ≠ 0}
    {μ₁ ε₂ : ℝ} {hε₂ : ε₂ ≠ 0} {s₂ : ℝ} {hs₂ : s₂ ≠ 0} {μ₂ : ℝ}
    (hε : ε₁ = ε₂) (hs : s₁ = s₂) (hμ : μ₁ = μ₂) :
    constAffineLieEquiv τ κ₀ ε₁ hε₁ s₁ hs₁ μ₁ = constAffineLieEquiv τ κ₀ ε₂ hε₂ s₂ hs₂ μ₂ := by
  subst hε; subst hs; subst hμ; rfl
private lemma constAffineLieEquiv_one :
    constAffineLieEquiv τ κ₀ 1 one_ne_zero 1 one_ne_zero 0 = LieEquiv.refl :=
  LieEquiv.ext fun x ↦ by rw [repr_fin3_ext_iff (constDecayBasis τ κ₀)]; simp
private lemma constAffineLieEquiv_trans (ε₁ : ℝ) (hε₁ : ε₁ ≠ 0) (s₁ : ℝ) (hs₁ : s₁ ≠ 0)
    (μ₁ ε₂ : ℝ) (hε₂ : ε₂ ≠ 0) (s₂ : ℝ) (hs₂ : s₂ ≠ 0) (μ₂ : ℝ) :
    (constAffineLieEquiv τ κ₀ ε₁ hε₁ s₁ hs₁ μ₁).trans
      (constAffineLieEquiv τ κ₀ ε₂ hε₂ s₂ hs₂ μ₂) =
    constAffineLieEquiv τ κ₀ (ε₂ * ε₁) (mul_ne_zero hε₂ hε₁) (s₂ * s₁) (mul_ne_zero hs₂ hs₁)
      (s₂ * μ₁ + μ₂) :=
  LieEquiv.ext fun x ↦ by
    rw [repr_fin3_ext_iff (constDecayBasis τ κ₀)]; exact ⟨by simp; ring, by simp; ring, by simp⟩
private lemma constAffineLieEquiv_symm (ε : ℝ) (hε : ε ≠ 0) (s : ℝ) (hs : s ≠ 0) (μ : ℝ) :
    (constAffineLieEquiv τ κ₀ ε hε s hs μ).symm =
    constAffineLieEquiv τ κ₀ ε⁻¹ (inv_ne_zero hε) s⁻¹ (inv_ne_zero hs) (-(s⁻¹ * μ)) :=
  LieEquiv.ext fun x ↦ EquivLike.injective (constAffineLieEquiv τ κ₀ ε hε s hs μ) <| by
    rw [LieEquiv.apply_symm_apply, repr_fin3_ext_iff (constDecayBasis τ κ₀)]
    exact ⟨by simp [mul_inv_cancel_left₀ hε], by simp; field_simp [hs]; ring, by simp⟩
/-- One-parameter inner Lie automorphism `Ad(exp(ε X₂))` on `constDecaySymmetrySubalgebra τ κ₀`. -/
noncomputable def constAdExpX2 (ε : ℝ) :
    constDecaySymmetrySubalgebra τ κ₀ ≃ₗ⁅ℝ⁆ constDecaySymmetrySubalgebra τ κ₀ :=
  constAffineLieEquiv τ κ₀ 1 one_ne_zero 1 one_ne_zero (κ₀ / τ * ε)
/-- `constAdExpX2` fixes `X₁`. -/
@[simp] lemma constAdExpX2_apply_zero (ε : ℝ) :
    constAdExpX2 τ κ₀ ε (constDecayBasis τ κ₀ 0) = constDecayBasis τ κ₀ 0 := by
  rw [repr_fin3_ext_iff (constDecayBasis τ κ₀), constAdExpX2]; simp
/-- `constAdExpX2` fixes `X₂`. -/
@[simp] lemma constAdExpX2_apply_one (ε : ℝ) :
    constAdExpX2 τ κ₀ ε (constDecayBasis τ κ₀ 1) = constDecayBasis τ κ₀ 1 := by
  rw [repr_fin3_ext_iff (constDecayBasis τ κ₀), constAdExpX2]; simp
/-- `constAdExpX2` maps `X₃` to `X₃ + (κ₀ / τ * ε) • X₂`. -/
@[simp] lemma constAdExpX2_apply_two (ε : ℝ) :
    constAdExpX2 τ κ₀ ε (constDecayBasis τ κ₀ 2) =
      constDecayBasis τ κ₀ 2 + (κ₀ / τ * ε) • constDecayBasis τ κ₀ 1 := by
  rw [repr_fin3_ext_iff (constDecayBasis τ κ₀), constAdExpX2]; simp
/-- Nilpotency `(ad X₂)² = 0` on `constDecaySymmetrySubalgebra`. -/
@[simp] theorem ad_constDecayBasis_one_sq_eq_zero (x : constDecaySymmetrySubalgebra τ κ₀) :
    ⁅constDecayBasis τ κ₀ 1, ⁅constDecayBasis τ κ₀ 1, x⁆⁆ = 0 := by
  rw [lie_constDecay_eq_smul τ κ₀ (constDecayBasis τ κ₀ 1) x, lie_smul, lie_self, smul_zero]
/-- Truncated Lie series formula `Ad(exp(ε X₂))(x) = x + ε • ⁅X₂, x⁆`. -/
theorem constAdExpX2_eq_add_smul_lie (ε : ℝ) (x : constDecaySymmetrySubalgebra τ κ₀) :
    constAdExpX2 τ κ₀ ε x = x + ε • ⁅constDecayBasis τ κ₀ 1, x⁆ := by
  rw [repr_fin3_ext_iff (constDecayBasis τ κ₀), constAdExpX2, lie_constDecay_eq_smul]
  exact ⟨by simp, by simp; ring, by simp⟩
/-- One-parameter inner Lie automorphism `Ad(exp(ε X₃))` on `constDecaySymmetrySubalgebra τ κ₀`. -/
noncomputable def constAdExpX3 (ε : ℝ) :
    constDecaySymmetrySubalgebra τ κ₀ ≃ₗ⁅ℝ⁆ constDecaySymmetrySubalgebra τ κ₀ :=
  constAffineLieEquiv τ κ₀ 1 one_ne_zero (Real.exp (-(κ₀ * ε / τ))) (Real.exp_ne_zero _) 0
/-- `constAdExpX3` fixes `X₁`. -/
@[simp] lemma constAdExpX3_apply_zero (ε : ℝ) :
    constAdExpX3 τ κ₀ ε (constDecayBasis τ κ₀ 0) = constDecayBasis τ κ₀ 0 := by
  rw [repr_fin3_ext_iff (constDecayBasis τ κ₀), constAdExpX3]; simp
/-- `constAdExpX3` rescales `X₂` by `exp(-(κ₀ * ε / τ))`. -/
@[simp] lemma constAdExpX3_apply_one (ε : ℝ) :
    constAdExpX3 τ κ₀ ε (constDecayBasis τ κ₀ 1) =
      Real.exp (-(κ₀ * ε / τ)) • constDecayBasis τ κ₀ 1 := by
  rw [repr_fin3_ext_iff (constDecayBasis τ κ₀), constAdExpX3]; simp
/-- `constAdExpX3` fixes `X₃`. -/
@[simp] lemma constAdExpX3_apply_two (ε : ℝ) :
    constAdExpX3 τ κ₀ ε (constDecayBasis τ κ₀ 2) = constDecayBasis τ κ₀ 2 := by
  rw [repr_fin3_ext_iff (constDecayBasis τ κ₀), constAdExpX3]; simp
/-- Affine-rescaling Lie automorphism `(a, b_c, c) ↦ (a, s * b_c + μ * c, c)` (`0 < s`). -/
noncomputable def constInnerAut (s : ℝ) (hs : 0 < s) (μ : ℝ) :
    constDecaySymmetrySubalgebra τ κ₀ ≃ₗ⁅ℝ⁆ constDecaySymmetrySubalgebra τ κ₀ :=
  constAffineLieEquiv τ κ₀ 1 one_ne_zero s hs.ne' μ
/-- Connected inner automorphism subgroup generated by `{constAdExpX2, constAdExpX3}`. -/
noncomputable def constConnectedInnerAutSet :
    Set (constDecaySymmetrySubalgebra τ κ₀ ≃ₗ⁅ℝ⁆ constDecaySymmetrySubalgebra τ κ₀) :=
  {e | ∃ ε₂ ε₃ : ℝ, (constAdExpX2 τ κ₀ ε₂).trans (constAdExpX3 τ κ₀ ε₃) = e}
private lemma constAdExpX2_trans_constAdExpX3 (ε₂ ε₃ : ℝ) :
    (constAdExpX2 τ κ₀ ε₂).trans (constAdExpX3 τ κ₀ ε₃) =
      constAffineLieEquiv τ κ₀ 1 one_ne_zero (Real.exp (-(κ₀ * ε₃ / τ))) (Real.exp_ne_zero _)
        (Real.exp (-(κ₀ * ε₃ / τ)) * (κ₀ / τ * ε₂)) := by
  rw [constAdExpX2, constAdExpX3, constAffineLieEquiv_trans]
  exact constAffineLieEquiv_ext (by ring) (by ring) (by ring)
/-- `constAdExpX2 τ κ₀ ε` belongs to `constConnectedInnerAutSet τ κ₀`. -/
theorem constAdExpX2_mem_constConnectedInnerAutSet (ε : ℝ) :
    constAdExpX2 τ κ₀ ε ∈ constConnectedInnerAutSet τ κ₀ :=
  ⟨ε, 0, by rw [constAdExpX2_trans_constAdExpX3, constAdExpX2]
            exact constAffineLieEquiv_ext rfl (by simp) (by simp)⟩
/-- `constAdExpX3 τ κ₀ ε` belongs to `constConnectedInnerAutSet τ κ₀`. -/
theorem constAdExpX3_mem_constConnectedInnerAutSet (ε : ℝ) :
    constAdExpX3 τ κ₀ ε ∈ constConnectedInnerAutSet τ κ₀ :=
  ⟨0, ε, by rw [constAdExpX2_trans_constAdExpX3, constAdExpX3]
            exact constAffineLieEquiv_ext rfl rfl (by simp)⟩
/-- `constConnectedInnerAutSet τ κ₀` is an automorphism subgroup for all `τ, κ₀ : ℝ`. -/
theorem isAutSubgroup_constConnectedInnerAutSet :
    LieSubalgebra.IsAutSubgroup (constConnectedInnerAutSet τ κ₀) := by
  refine ⟨⟨0, 0, by rw [constAdExpX2_trans_constAdExpX3, ← constAffineLieEquiv_one τ κ₀]
                    exact constAffineLieEquiv_ext rfl (by simp) (by simp)⟩, ?_, ?_⟩
  · rintro _ ⟨ε₂, ε₃, rfl⟩; refine ⟨-ε₂ * Real.exp (-(κ₀ * ε₃ / τ)), -ε₃, ?_⟩
    rw [constAdExpX2_trans_constAdExpX3, constAdExpX2_trans_constAdExpX3, constAffineLieEquiv_symm]
    have hneg : Real.exp (-(κ₀ * -ε₃ / τ)) = (Real.exp (-(κ₀ * ε₃ / τ)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    refine constAffineLieEquiv_ext (by simp) hneg ?_
    rw [hneg]; field_simp [Real.exp_ne_zero (-(κ₀ * ε₃ / τ))]
  · rintro _ ⟨a₂, a₃, rfl⟩ _ ⟨b₂, b₃, rfl⟩
    refine ⟨a₂ + b₂ * Real.exp (κ₀ * a₃ / τ), a₃ + b₃, ?_⟩
    simp only [constAdExpX2_trans_constAdExpX3, constAffineLieEquiv_trans]
    have hsum : Real.exp (-(κ₀ * (a₃ + b₃) / τ)) =
        Real.exp (-(κ₀ * b₃ / τ)) * Real.exp (-(κ₀ * a₃ / τ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hneg : Real.exp (κ₀ * a₃ / τ) = (Real.exp (-(κ₀ * a₃ / τ)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    refine constAffineLieEquiv_ext (by ring) hsum ?_
    rw [hsum, hneg]; field_simp [Real.exp_ne_zero (-(κ₀ * a₃ / τ))]
end ConstDecay

/-- For `0 < τ` and `κ₀ ≠ 0`, `constConnectedInnerAutSet τ κ₀` equals all `constInnerAut`. -/
theorem constConnectedInnerAutSet_eq_constInnerAut {τ κ₀ : ℝ} (hτ : 0 < τ) (hκ₀ : κ₀ ≠ 0) :
    constConnectedInnerAutSet τ κ₀ =
      {e | ∃ (s : ℝ) (hs : 0 < s) (μ : ℝ), constInnerAut τ κ₀ s hs μ = e} := by
  ext e; constructor
  · rintro ⟨ε₂, ε₃, rfl⟩
    exact ⟨Real.exp (-(κ₀ * ε₃ / τ)), Real.exp_pos _,
      Real.exp (-(κ₀ * ε₃ / τ)) * (κ₀ / τ * ε₂), (constAdExpX2_trans_constAdExpX3 τ κ₀ ε₂ ε₃).symm⟩
  · rintro ⟨s, hs, μ, rfl⟩; refine ⟨μ / s * (τ / κ₀), -(τ / κ₀ * Real.log s), ?_⟩
    rw [constAdExpX2_trans_constAdExpX3, constInnerAut]
    have hs_eq : Real.exp (-(κ₀ * -(τ / κ₀ * Real.log s) / τ)) = s := by
      rw [show -(κ₀ * -(τ / κ₀ * Real.log s) / τ) = Real.log s by field_simp [hτ.ne', hκ₀],
        Real.exp_log hs]
    refine constAffineLieEquiv_ext rfl hs_eq ?_; rw [hs_eq]; field_simp [hs.ne', hτ.ne', hκ₀]

/-! ### 3. Optimal systems for constant nonzero decay (`0 < τ`, `κ₀ ≠ 0`) -/

/-- Connected optimal generator set `{X₂, X₁, X₁ + X₂, X₁ - X₂} ∪ {X₃ + c • X₁ | c ∈ ℝ}`. -/
noncomputable def constOptimalVecConnected (τ κ₀ : ℝ) :
    Set (constDecaySymmetrySubalgebra τ κ₀) :=
  {constDecayBasis τ κ₀ 1, constDecayBasis τ κ₀ 0,
    constDecayBasis τ κ₀ 0 + constDecayBasis τ κ₀ 1,
    constDecayBasis τ κ₀ 0 - constDecayBasis τ κ₀ 1} ∪
    Set.range (fun c : ℝ ↦ constDecayBasis τ κ₀ 2 + c • constDecayBasis τ κ₀ 0)
/-- Definitional unfolding of `constOptimalVecConnected`. -/
lemma constOptimalVecConnected_def (τ κ₀ : ℝ) :
    constOptimalVecConnected τ κ₀ =
      {constDecayBasis τ κ₀ 1, constDecayBasis τ κ₀ 0,
        constDecayBasis τ κ₀ 0 + constDecayBasis τ κ₀ 1,
        constDecayBasis τ κ₀ 0 - constDecayBasis τ κ₀ 1} ∪
        Set.range (fun c : ℝ ↦ constDecayBasis τ κ₀ 2 + c • constDecayBasis τ κ₀ 0) := by rfl
private lemma constOptimalVecConnected_ne_zero (τ κ₀ : ℝ)
    {x : constDecaySymmetrySubalgebra τ κ₀} (hx : x ∈ constOptimalVecConnected τ κ₀) :
    x ≠ 0 := by
  rw [constOptimalVecConnected_def] at hx; rintro rfl
  rcases hx with (h | h | h | h) | ⟨c, h⟩
  · exact absurd h.symm (ne_of_repr_ne (constDecayBasis τ κ₀) 1 (by simp))
  · exact absurd h.symm (ne_of_repr_ne (constDecayBasis τ κ₀) 0 (by simp))
  · exact absurd h.symm (ne_of_repr_ne (constDecayBasis τ κ₀) 0 (by simp))
  · exact absurd h (ne_of_repr_ne (constDecayBasis τ κ₀) 0 (by simp))
  · exact absurd h (ne_of_repr_ne (constDecayBasis τ κ₀) 2 (by simp))
private lemma constInnerAut_hit {τ κ₀ : ℝ} (s : ℝ) (hs : 0 < s) (μ c : ℝ) (hc : c ≠ 0)
    {x y : constDecaySymmetrySubalgebra τ κ₀}
    (h0 : (constDecayBasis τ κ₀).repr x 0 = c * (constDecayBasis τ κ₀).repr y 0)
    (h1 : s * (constDecayBasis τ κ₀).repr x 1 + μ * (constDecayBasis τ κ₀).repr x 2 =
      c * (constDecayBasis τ κ₀).repr y 1)
    (h2 : (constDecayBasis τ κ₀).repr x 2 = c * (constDecayBasis τ κ₀).repr y 2) :
    ∃ g ∈ {e | ∃ (s : ℝ) (hs : 0 < s) (μ : ℝ), constInnerAut τ κ₀ s hs μ = e},
      ∃ r : ℝ, r ≠ 0 ∧ g x = r • y :=
  ⟨constInnerAut τ κ₀ s hs μ, ⟨s, hs, μ, rfl⟩, c, hc,
    (constAffine_eq_smul_iff τ κ₀ one_ne_zero hs.ne' μ c x y).mpr ⟨by simpa using h0, h1, h2⟩⟩
/-- **Connected optimal one-dimensional system (constant nonzero decay)** (`0 < τ`, `κ₀ ≠ 0`). -/
theorem isOptimalOneDimSystem_constConnected {τ κ₀ : ℝ} (hτ : 0 < τ) (hκ₀ : κ₀ ≠ 0) :
    LieAlgebra.IsOptimalOneDimSystem (constConnectedInnerAutSet τ κ₀)
      (constOptimalVecConnected τ κ₀) := by
  rw [constConnectedInnerAutSet_eq_constInnerAut hτ hκ₀]
  refine ⟨fun _ hx ↦ constOptimalVecConnected_ne_zero τ κ₀ hx, fun x hx ↦ ?_, ?_⟩
  · rw [constOptimalVecConnected_def]
    set u₀ := (constDecayBasis τ κ₀).repr x 0; set u₁ := (constDecayBasis τ κ₀).repr x 1
    set u₂ := (constDecayBasis τ κ₀).repr x 2
    by_cases hu₂ : u₂ ≠ 0
    · exact ⟨_, Or.inr ⟨u₀ / u₂, rfl⟩, constInnerAut_hit 1 one_pos (-u₁ / u₂) u₂ hu₂
        (by simp [u₀, mul_div_cancel₀ _ hu₂])
        (by simp [u₁, u₂, neg_div, neg_mul, div_mul_cancel₀ _ hu₂]) (by simp [u₂])⟩
    · push Not at hu₂; by_cases hu₀ : u₀ ≠ 0
      · by_cases hu₁ : u₁ = 0
        · exact ⟨_, Or.inl (Or.inr (Or.inl rfl)), constInnerAut_hit 1 one_pos 0 u₀ hu₀
            (by simp [u₀]) (by simp [u₁, u₂, hu₁, hu₂]) (by simp [u₂, hu₂])⟩
        · rcases lt_or_gt_of_ne (div_ne_zero hu₀ hu₁) with hneg | hpos
          · exact ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))),
              constInnerAut_hit (-(u₀ / u₁)) (neg_pos.mpr hneg) 0 u₀ hu₀ (by simp [u₀])
                (by simp [u₁, u₀, u₂, hu₂, neg_mul, div_mul_cancel₀ _ hu₁]) (by simp [u₂, hu₂])⟩
          · exact ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))),
              constInnerAut_hit (u₀ / u₁) hpos 0 u₀ hu₀ (by simp [u₀])
                (by simp [u₁, u₀, u₂, hu₂, div_mul_cancel₀ _ hu₁]) (by simp [u₂, hu₂])⟩
      · push Not at hu₀
        have hu₁ : u₁ ≠ 0 := fun h ↦ hx <| (repr_fin3_ext_iff (constDecayBasis τ κ₀) x 0).mpr
          ⟨by simp [u₀, hu₀], by simp [u₁, h], by simp [u₂, hu₂]⟩
        exact ⟨_, Or.inl (Or.inl rfl), constInnerAut_hit 1 one_pos 0 u₁ hu₁
          (by simp [u₀, hu₀]) (by simp [u₁, u₂, hu₂]) (by simp [u₂, hu₂])⟩
  · rintro x hx y hy ⟨_, ⟨s, hs, μ, rfl⟩, c, hc, hgx⟩
    rw [constOptimalVecConnected_def] at hx hy
    rw [constInnerAut, constAffine_eq_smul_iff] at hgx; rcases hgx with ⟨e0, e1, e2⟩
    rcases hx with hx_d | ⟨γ₁, rfl⟩ <;> rcases hy with hy_d | ⟨γ₂, rfl⟩
    · rcases hx_d with rfl | rfl | rfl | rfl <;> rcases hy_d with rfl | rfl | rfl | rfl <;>
        simp at e0 e1 <;> first | rfl | nlinarith [sq_pos_of_ne_zero hc, hs]
    · rcases hx_d with rfl | rfl | rfl | rfl <;> simp at e2 <;> exact absurd e2.symm hc
    · rcases hy_d with rfl | rfl | rfl | rfl <;> simp at e2
    · simp only [map_add, Finsupp.coe_add, Pi.add_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, basis_repr_self_fin, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
        add_zero, zero_add, one_mul] at e0 e2
      rw [← e2, one_mul] at e0; rw [e0]
/-- **Connected optimal subalgebra system (constant nonzero decay)** (`0 < τ`, `κ₀ ≠ 0`). -/
theorem isOptimalSubalgebraSystem_constConnected {τ κ₀ : ℝ} (hτ : 0 < τ) (hκ₀ : κ₀ ≠ 0) :
    LieSubalgebra.IsOptimalSubalgebraSystem (constConnectedInnerAutSet τ κ₀)
      (LieAlgebra.oneDimSubalgebras ℝ (constDecaySymmetrySubalgebra τ κ₀))
      (LieAlgebra.oneDimSubalgebra ℝ '' constOptimalVecConnected τ κ₀) :=
  (isOptimalOneDimSystem_constConnected hτ hκ₀).isOptimalSubalgebraSystem
    (isAutSubgroup_constConnectedInnerAutSet τ κ₀).refl_mem
/-- Involutive spatial reflection `x ↦ -x` (`X₁ ↦ -X₁`, `X₂ ↦ X₂`, `X₃ ↦ X₃`) on
`constDecaySymmetrySubalgebra τ κ₀`. -/
noncomputable def constSpaceReflection (τ κ₀ : ℝ) :
    constDecaySymmetrySubalgebra τ κ₀ ≃ₗ⁅ℝ⁆ constDecaySymmetrySubalgebra τ κ₀ :=
  constAffineLieEquiv τ κ₀ (-1) (by norm_num) 1 one_ne_zero 0
/-- `constSpaceReflection` negates `X₁`. -/
@[simp] lemma constSpaceReflection_apply_zero (τ κ₀ : ℝ) :
    constSpaceReflection τ κ₀ (constDecayBasis τ κ₀ 0) = -constDecayBasis τ κ₀ 0 := by
  rw [repr_fin3_ext_iff (constDecayBasis τ κ₀), constSpaceReflection]; simp
/-- `constSpaceReflection` fixes `X₂`. -/
@[simp] lemma constSpaceReflection_apply_one (τ κ₀ : ℝ) :
    constSpaceReflection τ κ₀ (constDecayBasis τ κ₀ 1) = constDecayBasis τ κ₀ 1 := by
  rw [repr_fin3_ext_iff (constDecayBasis τ κ₀), constSpaceReflection]; simp
/-- `constSpaceReflection` fixes `X₃`. -/
@[simp] lemma constSpaceReflection_apply_two (τ κ₀ : ℝ) :
    constSpaceReflection τ κ₀ (constDecayBasis τ κ₀ 2) = constDecayBasis τ κ₀ 2 := by
  rw [repr_fin3_ext_iff (constDecayBasis τ κ₀), constSpaceReflection]; simp
/-- `constSpaceReflection` is an involution under composition. -/
@[simp] theorem constSpaceReflection_trans_self (τ κ₀ : ℝ) :
    (constSpaceReflection τ κ₀).trans (constSpaceReflection τ κ₀) = LieEquiv.refl := by
  rw [constSpaceReflection, constAffineLieEquiv_trans, ← constAffineLieEquiv_one τ κ₀]
  exact constAffineLieEquiv_ext (by norm_num) (by norm_num) (by norm_num)
/-- `constSpaceReflection` equals its own inverse. -/
@[simp] theorem constSpaceReflection_symm (τ κ₀ : ℝ) :
    (constSpaceReflection τ κ₀).symm = constSpaceReflection τ κ₀ := by
  rw [constSpaceReflection, constAffineLieEquiv_symm]
  exact constAffineLieEquiv_ext (by norm_num) (by norm_num) (by norm_num)
private lemma constSpaceReflection_comm_mem (τ κ₀ : ℝ)
    {g : constDecaySymmetrySubalgebra τ κ₀ ≃ₗ⁅ℝ⁆ constDecaySymmetrySubalgebra τ κ₀}
    (hg : g ∈ constConnectedInnerAutSet τ κ₀) :
    (constSpaceReflection τ κ₀).trans g = g.trans (constSpaceReflection τ κ₀) := by
  rcases hg with ⟨ε₂, ε₃, rfl⟩
  simp only [constAdExpX2_trans_constAdExpX3, constSpaceReflection, constAffineLieEquiv_trans]
  exact constAffineLieEquiv_ext (by ring) (by ring) (by ring)
/-- Signed affine-rescaling Lie automorphism `(a, b_c, c) ↦ (ε * a, s * b_c + μ * c, c)`
(`ε ^ 2 = 1`, `0 < s`). -/
noncomputable def constExtendedAut (τ κ₀ ε : ℝ) (hε : ε ^ 2 = 1) (s : ℝ) (hs : 0 < s) (μ : ℝ) :
    constDecaySymmetrySubalgebra τ κ₀ ≃ₗ⁅ℝ⁆ constDecaySymmetrySubalgebra τ κ₀ :=
  constAffineLieEquiv τ κ₀ ε (fun h0 ↦ by norm_num [h0] at hε) s hs.ne' μ
/-- Reflection-extended automorphism subgroup generated by `constConnectedInnerAutSet` and
`constSpaceReflection`. -/
noncomputable def constExtendedAutSet (τ κ₀ : ℝ) :
    Set (constDecaySymmetrySubalgebra τ κ₀ ≃ₗ⁅ℝ⁆ constDecaySymmetrySubalgebra τ κ₀) :=
  constConnectedInnerAutSet τ κ₀ ∪
    (fun g ↦ g.trans (constSpaceReflection τ κ₀)) '' constConnectedInnerAutSet τ κ₀
/-- `constSpaceReflection τ κ₀` belongs to `constExtendedAutSet τ κ₀`. -/
theorem constSpaceReflection_mem_constExtendedAutSet (τ κ₀ : ℝ) :
    constSpaceReflection τ κ₀ ∈ constExtendedAutSet τ κ₀ :=
  Or.inr ⟨LieEquiv.refl, (isAutSubgroup_constConnectedInnerAutSet τ κ₀).refl_mem,
    LieEquiv.ext fun _ ↦ rfl⟩
/-- `constExtendedAutSet τ κ₀` is an automorphism subgroup for all `τ, κ₀ : ℝ`. -/
theorem isAutSubgroup_constExtendedAutSet (τ κ₀ : ℝ) :
    LieSubalgebra.IsAutSubgroup (constExtendedAutSet τ κ₀) :=
  isAutSubgroup_adjoin_involution (isAutSubgroup_constConnectedInnerAutSet τ κ₀)
    (constSpaceReflection_trans_self τ κ₀) (fun _ ↦ constSpaceReflection_comm_mem τ κ₀)
/-- For `0 < τ` and `κ₀ ≠ 0`, `constExtendedAutSet τ κ₀` equals all `constExtendedAut`. -/
theorem constExtendedAutSet_eq_constExtendedAut {τ κ₀ : ℝ} (hτ : 0 < τ) (hκ₀ : κ₀ ≠ 0) :
    constExtendedAutSet τ κ₀ =
      {e | ∃ (ε : ℝ) (hε : ε ^ 2 = 1) (s : ℝ) (hs : 0 < s) (μ : ℝ),
        constExtendedAut τ κ₀ ε hε s hs μ = e} := by
  have hcomp (s : ℝ) (hs : 0 < s) (μ : ℝ) (h1 : (-1 : ℝ) ^ 2 = 1) :
      (constInnerAut τ κ₀ s hs μ).trans (constSpaceReflection τ κ₀) =
        constExtendedAut τ κ₀ (-1) h1 s hs μ := by
    rw [constInnerAut, constSpaceReflection, constAffineLieEquiv_trans, constExtendedAut]
    exact constAffineLieEquiv_ext (by ring) (by ring) (by ring)
  ext e; rw [constExtendedAutSet, constConnectedInnerAutSet_eq_constInnerAut hτ hκ₀]
  constructor
  · rintro (⟨s, hs, μ, rfl⟩ | ⟨_, ⟨s, hs, μ, rfl⟩, rfl⟩)
    · exact ⟨1, by norm_num, s, hs, μ, rfl⟩
    · exact ⟨-1, by norm_num, s, hs, μ, (hcomp s hs μ (by norm_num)).symm⟩
  · rintro ⟨ε, hε, s, hs, μ, rfl⟩
    rcases sq_eq_one_iff.mp hε with rfl | rfl
    · exact Or.inl ⟨s, hs, μ, rfl⟩
    · exact Or.inr ⟨_, ⟨s, hs, μ, rfl⟩, hcomp s hs μ hε⟩
/-- Reflection-extended optimal generator set `{X₂, X₁, X₁ + X₂} ∪ {X₃ + c • X₁ | 0 ≤ c}`. -/
noncomputable def constOptimalVecExtended (τ κ₀ : ℝ) :
    Set (constDecaySymmetrySubalgebra τ κ₀) :=
  {constDecayBasis τ κ₀ 1, constDecayBasis τ κ₀ 0,
    constDecayBasis τ κ₀ 0 + constDecayBasis τ κ₀ 1} ∪
    (fun c : ℝ ↦ constDecayBasis τ κ₀ 2 + c • constDecayBasis τ κ₀ 0) '' {c : ℝ | 0 ≤ c}
/-- Definitional unfolding of `constOptimalVecExtended`. -/
lemma constOptimalVecExtended_def (τ κ₀ : ℝ) :
    constOptimalVecExtended τ κ₀ =
      {constDecayBasis τ κ₀ 1, constDecayBasis τ κ₀ 0,
        constDecayBasis τ κ₀ 0 + constDecayBasis τ κ₀ 1} ∪
        (fun c : ℝ ↦ constDecayBasis τ κ₀ 2 + c • constDecayBasis τ κ₀ 0) ''
          {c : ℝ | 0 ≤ c} := by rfl
/-- **Reflection-extended optimal one-dimensional system (constant nonzero decay)**. -/
theorem isOptimalOneDimSystem_constExtended {τ κ₀ : ℝ} (hτ : 0 < τ) (hκ₀ : κ₀ ≠ 0) :
    LieAlgebra.IsOptimalOneDimSystem (constExtendedAutSet τ κ₀)
      (constOptimalVecExtended τ κ₀) := by
  have hsub : constOptimalVecExtended τ κ₀ ⊆ constOptimalVecConnected τ κ₀ := by
    rintro x ((rfl | rfl | rfl) | ⟨c, _, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr ⟨c, rfl⟩
  refine isOptimalOneDimSystem_adjoin_involution (isOptimalOneDimSystem_constConnected hτ hκ₀)
    hsub (fun _ ↦ constSpaceReflection_comm_mem τ κ₀) ?_ ?_
  · rw [constOptimalVecConnected_def, constOptimalVecExtended_def]
    rintro _ ((rfl | rfl | rfl | rfl) | ⟨γ, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
    · exact Or.inr ⟨_, Or.inl (Or.inr (Or.inr rfl)), -1, by norm_num, by simp; abel⟩
    · rcases le_or_gt 0 γ with hγ | hγ
      · exact Or.inl (Or.inr ⟨γ, hγ, rfl⟩)
      · exact Or.inr ⟨_, Or.inr ⟨-γ, neg_nonneg.mpr hγ.le, rfl⟩, 1, one_ne_zero, by simp [neg_smul]⟩
  · rw [constOptimalVecConnected_def, constOptimalVecExtended_def]
    rintro _ ((rfl | rfl | rfl) | ⟨γ₁, hγ₁, rfl⟩)
    · exact ⟨_, Or.inl (Or.inl rfl), 1, one_ne_zero, by simp, fun _ ↦ rfl⟩
    · exact ⟨_, Or.inl (Or.inr (Or.inl rfl)), -1, by norm_num, by simp, fun _ ↦ rfl⟩
    · refine ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), -1, by norm_num, by simp; abel, ?_⟩
      rintro ((heq | heq | heq) | ⟨γ₂, _, heq⟩)
      · exact absurd heq (ne_of_repr_ne (constDecayBasis τ κ₀) 0 (by simp))
      · exact absurd heq (ne_of_repr_ne (constDecayBasis τ κ₀) 1 (by simp))
      · have h1 : (-1 : ℝ) = 1 := by simpa using repr_eq_of_eq (constDecayBasis τ κ₀) 1 heq
        norm_num at h1
      · exact absurd heq (ne_of_repr_ne (constDecayBasis τ κ₀) 2 (by simp))
    · refine ⟨_, Or.inr ⟨-γ₁, rfl⟩, 1, one_ne_zero, by simp [neg_smul], ?_⟩
      rintro ((heq | heq | heq) | ⟨γ₂, hγ₂, heq⟩)
      · exact absurd heq (ne_of_repr_ne (constDecayBasis τ κ₀) 2 (by simp))
      · exact absurd heq (ne_of_repr_ne (constDecayBasis τ κ₀) 2 (by simp))
      · exact absurd heq (ne_of_repr_ne (constDecayBasis τ κ₀) 2 (by simp))
      · have h0 : γ₂ = -γ₁ := by simpa using repr_eq_of_eq (constDecayBasis τ κ₀) 0 heq
        rcases nonneg_eq_zero_of_eq_neg hγ₁ hγ₂ h0 with ⟨rfl, rfl⟩; simp
/-- **Reflection-extended optimal subalgebra system (constant nonzero decay)**. -/
theorem isOptimalSubalgebraSystem_constExtended {τ κ₀ : ℝ} (hτ : 0 < τ) (hκ₀ : κ₀ ≠ 0) :
    LieSubalgebra.IsOptimalSubalgebraSystem (constExtendedAutSet τ κ₀)
      (LieAlgebra.oneDimSubalgebras ℝ (constDecaySymmetrySubalgebra τ κ₀))
      (LieAlgebra.oneDimSubalgebra ℝ '' constOptimalVecExtended τ κ₀) :=
  (isOptimalOneDimSystem_constExtended hτ hκ₀).isOptimalSubalgebraSystem
    (isAutSubgroup_constExtendedAutSet τ κ₀).refl_mem

/-! ### 4. Zero-decay three-dimensional Abelian symmetry algebra and regime comparisons -/

/-- At `κ₀ = 0`, the adjoint representation of `constDecaySymmetrySubalgebra τ 0` vanishes. -/
@[simp] theorem ad_zeroDecaySymmetrySubalgebra_eq_zero (τ : ℝ) :
    LieAlgebra.ad ℝ (constDecaySymmetrySubalgebra τ 0) = 0 :=
  LieAlgebra.ad_hom_eq_zero_of_isLieAbelian ℝ (constDecaySymmetrySubalgebra τ 0)
/-- At `κ₀ = 0`, `constConnectedInnerAutSet τ 0` collapses to `{LieEquiv.refl}`. -/
@[simp] theorem constConnectedInnerAutSet_zero (τ : ℝ) :
    constConnectedInnerAutSet τ 0 = {LieEquiv.refl} := by
  ext e; constructor
  · rintro ⟨ε₂, ε₃, rfl⟩
    rw [Set.mem_singleton_iff, constAdExpX2_trans_constAdExpX3, ← constAffineLieEquiv_one τ 0]
    exact constAffineLieEquiv_ext rfl (by simp) (by simp)
  · rintro rfl; exact (isAutSubgroup_constConnectedInnerAutSet τ 0).refl_mem
/-- Connected projective optimal generator set
`{X₂} ∪ {X₁ + σ • X₂ | σ ∈ ℝ} ∪ {X₃ + c • X₁ + d • X₂ | c, d ∈ ℝ}` for zero decay. -/
noncomputable def zeroDecayOptimalVecConnected (τ : ℝ) :
    Set (constDecaySymmetrySubalgebra τ 0) :=
  {constDecayBasis τ 0 1} ∪
    Set.range (fun σ : ℝ ↦ constDecayBasis τ 0 0 + σ • constDecayBasis τ 0 1) ∪
    {x | ∃ c d : ℝ,
      constDecayBasis τ 0 2 + c • constDecayBasis τ 0 0 + d • constDecayBasis τ 0 1 = x}
/-- Definitional unfolding of `zeroDecayOptimalVecConnected`. -/
lemma zeroDecayOptimalVecConnected_def (τ : ℝ) :
    zeroDecayOptimalVecConnected τ =
      {constDecayBasis τ 0 1} ∪
        Set.range (fun σ : ℝ ↦ constDecayBasis τ 0 0 + σ • constDecayBasis τ 0 1) ∪
        {x | ∃ c d : ℝ,
          constDecayBasis τ 0 2 + c • constDecayBasis τ 0 0 + d • constDecayBasis τ 0 1 = x} := by
  rfl
private def fin3RotPerm : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]; invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
private theorem zeroDecayOptimalVecConnected_eq_schubert (τ : ℝ) :
    zeroDecayOptimalVecConnected τ =
      LieAlgebra.schubertOneDimSet ((constDecayBasis τ 0).reindex fin3RotPerm) := by
  ext x; rw [zeroDecayOptimalVecConnected_def, LieAlgebra.mem_schubertOneDimSet_iff]
  simp only [Module.Basis.repr_reindex_apply]; constructor
  · rintro ((rfl | ⟨σ, rfl⟩) | ⟨c, d, rfl⟩)
    · exact ⟨2, by simp [fin3RotPerm], fun j hj ↦ by
        fin_cases j <;> first | exact absurd hj (by decide) | simp [fin3RotPerm]⟩
    · exact ⟨1, by simp [fin3RotPerm], fun j hj ↦ by
        fin_cases j <;> first | exact absurd hj (by decide) | simp [fin3RotPerm]⟩
    · exact ⟨0, by simp [fin3RotPerm], fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩
  · rintro ⟨i, hi1, hi0⟩; fin_cases i
    · refine Or.inr ⟨(constDecayBasis τ 0).repr x 0, (constDecayBasis τ 0).repr x 1, ?_⟩
      rw [repr_fin3_ext_iff (constDecayBasis τ 0)]
      exact ⟨by simp, by simp, by simpa [fin3RotPerm] using hi1.symm⟩
    · refine Or.inl (Or.inr ⟨(constDecayBasis τ 0).repr x 1, ?_⟩)
      have h2 : (constDecayBasis τ 0).repr x 2 = 0 := by simpa [fin3RotPerm] using hi0 0 (by decide)
      have h1 : (constDecayBasis τ 0).repr x 0 = 1 := by simpa [fin3RotPerm] using hi1
      rw [repr_fin3_ext_iff (constDecayBasis τ 0)]; exact ⟨by simp [h1], by simp, by simp [h2]⟩
    · refine Or.inl (Or.inl ?_)
      have h2 : (constDecayBasis τ 0).repr x 2 = 0 := by simpa [fin3RotPerm] using hi0 0 (by decide)
      have h0 : (constDecayBasis τ 0).repr x 0 = 0 := by simpa [fin3RotPerm] using hi0 1 (by decide)
      have h1 : (constDecayBasis τ 0).repr x 1 = 1 := by simpa [fin3RotPerm] using hi1
      change x = constDecayBasis τ 0 1
      rw [repr_fin3_ext_iff (constDecayBasis τ 0)]; exact ⟨by simp [h0], by simp [h1], by simp [h2]⟩
/-- **Connected optimal one-dimensional system (zero decay)** under `{LieEquiv.refl}`. -/
theorem isOptimalOneDimSystem_zeroDecayConnected (τ : ℝ) :
    LieAlgebra.IsOptimalOneDimSystem
      ({LieEquiv.refl} : Set (constDecaySymmetrySubalgebra τ 0 ≃ₗ⁅ℝ⁆
        constDecaySymmetrySubalgebra τ 0))
      (zeroDecayOptimalVecConnected τ) := by
  rw [zeroDecayOptimalVecConnected_eq_schubert]
  exact LieAlgebra.isOptimalOneDimSystem_schubertOneDimSet _
/-- **Connected optimal subalgebra system (zero decay)** under `{LieEquiv.refl}`. -/
theorem isOptimalSubalgebraSystem_zeroDecayConnected (τ : ℝ) :
    LieSubalgebra.IsOptimalSubalgebraSystem
      ({LieEquiv.refl} : Set (constDecaySymmetrySubalgebra τ 0 ≃ₗ⁅ℝ⁆
        constDecaySymmetrySubalgebra τ 0))
      (LieAlgebra.oneDimSubalgebras ℝ (constDecaySymmetrySubalgebra τ 0))
      (LieAlgebra.oneDimSubalgebra ℝ '' zeroDecayOptimalVecConnected τ) :=
  (isOptimalOneDimSystem_zeroDecayConnected τ).isOptimalSubalgebraSystem rfl
/-- Reflection-extended automorphism subgroup `{refl, constSpaceReflection τ 0}` for zero decay. -/
noncomputable def zeroDecayExtendedAutSet (τ : ℝ) :
    Set (constDecaySymmetrySubalgebra τ 0 ≃ₗ⁅ℝ⁆ constDecaySymmetrySubalgebra τ 0) :=
  {LieEquiv.refl, constSpaceReflection τ 0}
/-- At `κ₀ = 0`, `constExtendedAutSet τ 0` reduces to `zeroDecayExtendedAutSet τ`. -/
@[simp] theorem constExtendedAutSet_zero (τ : ℝ) :
    constExtendedAutSet τ 0 = zeroDecayExtendedAutSet τ := by
  ext e
  simp only [constExtendedAutSet, constConnectedInnerAutSet_zero, Set.image_singleton,
    zeroDecayExtendedAutSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
  rw [show LieEquiv.refl.trans (constSpaceReflection τ 0) = constSpaceReflection τ 0 from
    LieEquiv.ext fun _ ↦ rfl]
/-- `zeroDecayExtendedAutSet τ` is an automorphism subgroup. -/
theorem isAutSubgroup_zeroDecayExtendedAutSet (τ : ℝ) :
    LieSubalgebra.IsAutSubgroup (zeroDecayExtendedAutSet τ) := by
  rw [← constExtendedAutSet_zero]; exact isAutSubgroup_constExtendedAutSet τ 0
/-- Reflection-extended optimal generator set
`{X₂} ∪ {X₁ + σ • X₂ | 0 ≤ σ} ∪ {X₃ + c • X₁ + d • X₂ | 0 ≤ c, d ∈ ℝ}` for zero decay. -/
noncomputable def zeroDecayOptimalVecExtended (τ : ℝ) :
    Set (constDecaySymmetrySubalgebra τ 0) :=
  {constDecayBasis τ 0 1} ∪
    (fun σ : ℝ ↦ constDecayBasis τ 0 0 + σ • constDecayBasis τ 0 1) '' {σ : ℝ | 0 ≤ σ} ∪
    {x | ∃ c d : ℝ, 0 ≤ c ∧
      constDecayBasis τ 0 2 + c • constDecayBasis τ 0 0 + d • constDecayBasis τ 0 1 = x}
/-- Definitional unfolding of `zeroDecayOptimalVecExtended`. -/
lemma zeroDecayOptimalVecExtended_def (τ : ℝ) :
    zeroDecayOptimalVecExtended τ =
      {constDecayBasis τ 0 1} ∪
        (fun σ : ℝ ↦ constDecayBasis τ 0 0 + σ • constDecayBasis τ 0 1) '' {σ : ℝ | 0 ≤ σ} ∪
        {x | ∃ c d : ℝ, 0 ≤ c ∧
          constDecayBasis τ 0 2 + c • constDecayBasis τ 0 0 + d • constDecayBasis τ 0 1 = x} := by
  rfl
/-- **Reflection-extended optimal one-dimensional system (zero decay)**. -/
theorem isOptimalOneDimSystem_zeroDecayExtended (τ : ℝ) :
    LieAlgebra.IsOptimalOneDimSystem (zeroDecayExtendedAutSet τ)
      (zeroDecayOptimalVecExtended τ) := by
  rw [← constExtendedAutSet_zero, constExtendedAutSet, constConnectedInnerAutSet_zero]
  have hsub : zeroDecayOptimalVecExtended τ ⊆ zeroDecayOptimalVecConnected τ := by
    rintro x ((rfl | ⟨σ, _, rfl⟩) | ⟨c, d, _, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨σ, rfl⟩)
    · exact Or.inr ⟨c, d, rfl⟩
  refine isOptimalOneDimSystem_adjoin_involution (isOptimalOneDimSystem_zeroDecayConnected τ)
    hsub (by rintro _ rfl; exact LieEquiv.ext fun _ ↦ rfl) ?_ ?_
  · rw [zeroDecayOptimalVecConnected_def, zeroDecayOptimalVecExtended_def]
    rintro _ ((rfl | ⟨σ, rfl⟩) | ⟨c, d, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · rcases le_or_gt 0 σ with hσ | hσ
      · exact Or.inl (Or.inl (Or.inr ⟨σ, hσ, rfl⟩))
      · exact Or.inr ⟨_, Or.inl (Or.inr ⟨-σ, neg_nonneg.mpr hσ.le, rfl⟩), -1, by norm_num, by
          simp [neg_smul]⟩
    · rcases le_or_gt 0 c with hc | hc
      · exact Or.inl (Or.inr ⟨c, d, hc, rfl⟩)
      · exact Or.inr ⟨_, Or.inr ⟨-c, d, neg_nonneg.mpr hc.le, rfl⟩, 1, one_ne_zero, by
          simp [neg_smul]⟩
  · rw [zeroDecayOptimalVecConnected_def, zeroDecayOptimalVecExtended_def]
    rintro _ ((rfl | ⟨σ₁, hσ₁, rfl⟩) | ⟨c₁, d₁, hc₁, rfl⟩)
    · exact ⟨_, Or.inl (Or.inl rfl), 1, one_ne_zero, by simp, fun _ ↦ rfl⟩
    · refine ⟨_, Or.inl (Or.inr ⟨-σ₁, rfl⟩), -1, by norm_num, by simp [neg_smul], ?_⟩
      rintro ((heq | ⟨σ₂, hσ₂, heq⟩) | ⟨c₂, d₂, _, heq⟩)
      · exact absurd heq (ne_of_repr_ne (constDecayBasis τ 0) 0 (by simp))
      · have h1 : σ₂ = -σ₁ := by simpa using repr_eq_of_eq (constDecayBasis τ 0) 1 heq
        rcases nonneg_eq_zero_of_eq_neg hσ₁ hσ₂ h1 with ⟨rfl, rfl⟩; simp
      · exact absurd heq (ne_of_repr_ne (constDecayBasis τ 0) 2 (by simp))
    · refine ⟨_, Or.inr ⟨-c₁, d₁, rfl⟩, 1, one_ne_zero, by simp [neg_smul], ?_⟩
      rintro ((heq | ⟨σ₂, _, heq⟩) | ⟨c₂, d₂, hc₂, heq⟩)
      · exact absurd heq (ne_of_repr_ne (constDecayBasis τ 0) 2 (by simp))
      · exact absurd heq (ne_of_repr_ne (constDecayBasis τ 0) 2 (by simp))
      · have h0 : c₂ = -c₁ := by simpa using repr_eq_of_eq (constDecayBasis τ 0) 0 heq
        rcases nonneg_eq_zero_of_eq_neg hc₁ hc₂ h0 with ⟨rfl, rfl⟩
        rw [repr_fin3_ext_iff (constDecayBasis τ 0)]; simp
/-- **Reflection-extended optimal subalgebra system (zero decay)**. -/
theorem isOptimalSubalgebraSystem_zeroDecayExtended (τ : ℝ) :
    LieSubalgebra.IsOptimalSubalgebraSystem (zeroDecayExtendedAutSet τ)
      (LieAlgebra.oneDimSubalgebras ℝ (constDecaySymmetrySubalgebra τ 0))
      (LieAlgebra.oneDimSubalgebra ℝ '' zeroDecayOptimalVecExtended τ) :=
  (isOptimalOneDimSystem_zeroDecayExtended τ).isOptimalSubalgebraSystem
    (isAutSubgroup_zeroDecayExtendedAutSet τ).refl_mem
/-- Under constant nonzero decay (`0 < τ`, `κ₀ ≠ 0`), `⟨X₁ + X₂⟩` and `⟨X₁ - X₂⟩` are not
conjugate under `constConnectedInnerAutSet τ κ₀`. -/
theorem not_areConjugateUnder_constConnected_add_sub {τ κ₀ : ℝ} (hτ : 0 < τ) (hκ₀ : κ₀ ≠ 0) :
    ¬ LieSubalgebra.AreConjugateUnder (constConnectedInnerAutSet τ κ₀)
        (LieAlgebra.oneDimSubalgebra ℝ (constDecayBasis τ κ₀ 0 + constDecayBasis τ κ₀ 1))
        (LieAlgebra.oneDimSubalgebra ℝ (constDecayBasis τ κ₀ 0 - constDecayBasis τ κ₀ 1)) := by
  intro hconj
  have heq := (isOptimalSubalgebraSystem_constConnected hτ hκ₀).2.2 _
    ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))), rfl⟩ _
    ⟨_, Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl⟩ hconj
  have hvec := (isOptimalOneDimSystem_constConnected hτ hκ₀).injOn_oneDimSubalgebra
    (isAutSubgroup_constConnectedInnerAutSet τ κ₀).refl_mem
    (Or.inl (Or.inr (Or.inr (Or.inl rfl)))) (Or.inl (Or.inr (Or.inr (Or.inr rfl)))) heq
  have h1 : (1 : ℝ) = -1 := by simpa using repr_eq_of_eq (constDecayBasis τ κ₀) 1 hvec
  norm_num at h1
/-- Including spatial reflection merges `⟨X₁ + X₂⟩` and `⟨X₁ - X₂⟩` under `constExtendedAutSet`. -/
theorem areConjugateUnder_constExtended_add_sub (τ κ₀ : ℝ) :
    LieSubalgebra.AreConjugateUnder (constExtendedAutSet τ κ₀)
      (LieAlgebra.oneDimSubalgebra ℝ (constDecayBasis τ κ₀ 0 + constDecayBasis τ κ₀ 1))
      (LieAlgebra.oneDimSubalgebra ℝ (constDecayBasis τ κ₀ 0 - constDecayBasis τ κ₀ 1)) := by
  refine ⟨constSpaceReflection τ κ₀, constSpaceReflection_mem_constExtendedAutSet τ κ₀, ?_⟩
  rw [LieAlgebra.map_oneDimSubalgebra]
  have hne := constOptimalVecConnected_ne_zero τ κ₀ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  refine ((LieAlgebra.oneDimSubalgebra_eq_iff hne).mpr ⟨-1, by norm_num, ?_⟩).symm
  simp; abel
/-- Under constant nonzero decay (`0 < τ`, `κ₀ ≠ 0`), distinct parameters `c₁ ≠ c₂` yield
non-conjugate subalgebras `⟨X₃ + c₁ X₁⟩` and `⟨X₃ + c₂ X₁⟩` under
`constConnectedInnerAutSet τ κ₀`. -/
theorem not_areConjugateUnder_constConnected_timeSpace_of_ne {τ κ₀ c₁ c₂ : ℝ} (hτ : 0 < τ)
    (hκ₀ : κ₀ ≠ 0) (hc : c₁ ≠ c₂) :
    ¬ LieSubalgebra.AreConjugateUnder (constConnectedInnerAutSet τ κ₀)
        (LieAlgebra.oneDimSubalgebra ℝ (constDecayBasis τ κ₀ 2 + c₁ • constDecayBasis τ κ₀ 0))
        (LieAlgebra.oneDimSubalgebra ℝ
          (constDecayBasis τ κ₀ 2 + c₂ • constDecayBasis τ κ₀ 0)) := by
  intro hconj
  have heq := (isOptimalSubalgebraSystem_constConnected hτ hκ₀).2.2 _
    ⟨_, Or.inr ⟨c₁, rfl⟩, rfl⟩ _ ⟨_, Or.inr ⟨c₂, rfl⟩, rfl⟩ hconj
  have hvec := (isOptimalOneDimSystem_constConnected hτ hκ₀).injOn_oneDimSubalgebra
    (isAutSubgroup_constConnectedInnerAutSet τ κ₀).refl_mem
    (Or.inr ⟨c₁, rfl⟩) (Or.inr ⟨c₂, rfl⟩) heq
  exact hc (by simpa using repr_eq_of_eq (constDecayBasis τ κ₀) 0 hvec)
/-- Including spatial reflection merges `⟨X₃ + c X₁⟩` and `⟨X₃ - c X₁⟩` under
`constExtendedAutSet`. -/
theorem areConjugateUnder_constExtended_timeSpace_neg (τ κ₀ c : ℝ) :
    LieSubalgebra.AreConjugateUnder (constExtendedAutSet τ κ₀)
      (LieAlgebra.oneDimSubalgebra ℝ (constDecayBasis τ κ₀ 2 + c • constDecayBasis τ κ₀ 0))
      (LieAlgebra.oneDimSubalgebra ℝ (constDecayBasis τ κ₀ 2 - c • constDecayBasis τ κ₀ 0)) := by
  refine ⟨constSpaceReflection τ κ₀, constSpaceReflection_mem_constExtendedAutSet τ κ₀, ?_⟩
  rw [LieAlgebra.map_oneDimSubalgebra]
  simp [sub_eq_add_neg, smul_neg]
/-- Sharpness of `κ₀ ≠ 0`: at `κ₀ = 0`, `constOptimalVecConnected τ 0` is not optimal under
`constConnectedInnerAutSet τ 0` (`X₁ + 2 • X₂` is omitted). -/
theorem not_isOptimalOneDimSystem_constConnected_zero (τ : ℝ) :
    ¬ LieAlgebra.IsOptimalOneDimSystem (constConnectedInnerAutSet τ 0)
        (constOptimalVecConnected τ 0) := by
  rw [constConnectedInnerAutSet_zero, LieAlgebra.isOptimalOneDimSystem_singleton_refl_iff]
  rintro ⟨_, hcov, _⟩
  have hne : constDecayBasis τ 0 0 + (2 : ℝ) • constDecayBasis τ 0 1 ≠ 0 :=
    ne_of_repr_ne (constDecayBasis τ 0) 0 (by simp)
  obtain ⟨y, hy, c, hc, heq⟩ := hcov _ hne
  rw [constOptimalVecConnected_def] at hy; rw [repr_fin3_ext_iff (constDecayBasis τ 0)] at heq
  rcases heq with ⟨e0, e1, e2⟩
  rcases hy with (rfl | rfl | rfl | rfl) | ⟨γ, rfl⟩ <;> simp at e0 e1 e2 <;>
    nlinarith [sq_pos_of_ne_zero hc]

end Papers.arxiv_2605_21394
