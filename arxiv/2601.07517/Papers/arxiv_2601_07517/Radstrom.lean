module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Durea, Elena-Cristina Stamate,
   "Dually cone-boundedness of a set and applications", arXiv:2601.07517,
   https://arxiv.org/abs/2601.07517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import Papers.arxiv_2601_07517.Cancellation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

import PaperLib.Optimization.Conic.FinitelyGenerated
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Conic Rådström Embedding, Extended Hausdorff Norm, and Locally Convex Topology (Section 4.2)

Formalization of Section 4.2 (`Durea_Stamate_db_arxiv.tex:1220-1696`) of Marius Durea and
Elena-Cristina Stamate, *"Dually cone-boundedness of a set and applications"*
(`arXiv:2601.07517v1`):
- Monoids `ConeBoundedHull`, `DuallyConeBoundedHull`, `GoossensMonoid`, and `IsNonemptyGoossens`.
- Rådström spaces `RadstromDuallySpace`, `RadstromConeBoundedSpace`, `RadstromGoossensSpace`,
  `radstromEmb`, `radstromEmbCone`, `orderingConeDually`, `orderingConeBounded`, and pointedness.
- Comparison maps `psiLinearMap` (injectivity and Remark L1405) and `omegaLinearEquiv`.
- Extended Hausdorff norm `radstromHausdorffNorm` (`pr_norm_inf_wellDef`, `pr_norm_inf_eq_top`,
  `hausdorffEDist_cone_lt_top_iff`, `rmk_norm_inf_interior_witness`).
- Seminorm topology `tauP` (`radstromLinearFunctional`, `radstromSeminormFamily`,
  `withSeminorms_tauP`, `pr_con_cl_isClosed`, `pr_con_cl_interior_empty`).

## Formalization Notes

None in the declarations of this module (in `pr_con_cl_interior_empty`, the `lam • u` ray argument
avoids the unproved closure claim `cl(Ã + ⋂ ker x_i^*) ∈ C_{K^+}(X)` at source line 1628).
-/

@[expose] public section

namespace Papers.arxiv_2601_07517

open Filter Set Topology
open Algebra.GrothendieckAddGroup (of lift)
open scoped Pointwise NNReal ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section MonoidsAndHulls

private lemma nnreal_coe_pos {c : ℝ≥0} (hc : c ≠ 0) : (0 : ℝ) < c :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)

private lemma isConeBounded_smul_pos (K : ProperCone ℝ X) {A : Set X} {t : ℝ} (ht : 0 < t)
    (hA : IsConeBounded K A) : IsConeBounded K (t • A) := by
  obtain ⟨ℓ, hℓ, hsub⟩ := hA; refine ⟨t * ℓ, mul_nonneg ht.le hℓ, ?_⟩
  rintro _ ⟨a, ha, rfl⟩; obtain ⟨u, hu, k, hk, rfl⟩ := hsub ha
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  exact ⟨t • u, by simpa [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg ht.le] using mul_le_mul_of_nonneg_left hu ht.le,
    t • k, K.smul_mem hk ht.le, (smul_add t u k).symm⟩

private lemma isConeBounded_of_smul_pos {K : ProperCone ℝ X} {A : Set X} {t : ℝ} (ht : 0 < t)
    (htA : IsConeBounded K (t • A)) : IsConeBounded K A := by
  simpa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using
    isConeBounded_smul_pos K (inv_pos.mpr ht) htA

private lemma isConeBounded_closedBall (K : ProperCone ℝ X) {r : ℝ} (hr : 0 ≤ r) :
    IsConeBounded K (Metric.closedBall (0 : X) r) :=
  ⟨r, hr, fun x hx ↦ ⟨x, hx, 0, K.zero_mem, add_zero x⟩⟩

private lemma smul_cone_eq_self (K : ProperCone ℝ X) {t : ℝ} (ht : 0 < t) :
    t • (K : Set X) = (K : Set X) :=
  Set.Subset.antisymm (fun _ ⟨_, hk, h⟩ ↦ h ▸ K.smul_mem hk ht.le)
    fun x hx ↦ ⟨t⁻¹ • x, K.smul_mem hx (inv_nonneg.mpr ht.le), smul_inv_smul₀ ht.ne' x⟩

private lemma tilde_cone_eq (K : ProperCone ℝ X) : tilde K (K : Set X) = K := by
  rw [← tilde_singleton_zero K, tilde_idem]

private lemma cancelAdd_of_inj {M N : Type*} [Add M] [Add N] [IsCancelAdd N] (f : M → N)
    (hf : Function.Injective f) (hadd : ∀ a b : M, f (a + b) = f a + f b) : IsCancelAdd M where
  add_left_cancel _ _ _ h := hf (add_left_cancel (by simpa only [hadd] using congrArg f h))
  add_right_cancel _ _ _ h := hf (add_right_cancel (by simpa only [hadd] using congrArg f h))

private lemma not_isConeBounded_tilde_add_left (K : ProperCone ℝ X) {A B : Set X}
    (hA : A.Nonempty) (hAno : ¬ IsConeBounded K A) (hB : B.Nonempty) :
    ¬ IsConeBounded K (tilde K (A + B)) := by
  rw [isConeBounded_tilde_iff, prop1_i_iff_ii]; rintro ⟨ρ, hρ⟩
  obtain ⟨b₀, hb₀⟩ := hB; apply hAno; rw [prop1_i_iff_ii]
  refine ⟨ρ - ‖b₀‖, fun xS hxS hnorm ↦ ?_⟩
  have hB_le : mFun B xS ≤ (‖b₀‖ : EReal) := (mFun_le_apply hb₀).trans <|
    EReal.coe_le_coe_iff.mpr <| (Real.le_norm_self _).trans <|
      (xS.le_opNorm b₀).trans (mul_le_of_le_one_left (norm_nonneg b₀) hnorm)
  have h1 := (mFun_add hA ⟨b₀, hb₀⟩ xS ▸ hρ xS hxS hnorm).trans (add_le_add_right hB_le _)
  have hnb : mFun A xS ≠ ⊥ := fun hb ↦ by
    rw [hb, EReal.bot_add] at h1; exact EReal.coe_ne_bot ρ (le_bot_iff.mp h1)
  have hcoe : ((mFun A xS).toReal : EReal) = mFun A xS := EReal.coe_toReal (mFun_ne_top hA xS) hnb
  rw [← hcoe] at h1 ⊢; rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- The family `\mathcal{C}_{K^+}(X) = \{ \tilde{A} \mid A \neq \emptyset,\text{ dually }
K\text{-bounded} \}` of closed convex `K`-upper-invariant hulls of dually `K`-bounded sets. -/
@[ext] structure DuallyConeBoundedHull (K : ProperCone ℝ X) where
  /-- Underlying closed convex `K`-invariant carrier set `\tilde{A}`. -/
  carrier : Set X
  nonempty' : carrier.Nonempty
  duallyConeBounded' : IsDuallyConeBounded K carrier
  isTilde' : tilde K carrier = carrier

/-- The family `\mathcal{C}_K(X) = \{ \tilde{A} \mid A \neq \emptyset, K\text{-bounded} \}` of
closed convex `K`-upper-invariant hulls of `K`-bounded sets. -/
@[ext] structure ConeBoundedHull (K : ProperCone ℝ X) where
  /-- Underlying closed convex `K`-invariant carrier set `\tilde{A}`. -/
  carrier : Set X
  nonempty' : carrier.Nonempty
  coneBounded' : IsConeBounded K carrier
  isTilde' : tilde K carrier = carrier

/-- The Goossens monoid `\mathcal{C}_G(X) \cup \{K\}` consisting of hulls of nonempty dually
`K`-bounded sets that are not `K`-bounded, together with the cone `K` itself. -/
@[ext] structure GoossensMonoid (K : ProperCone ℝ X) where
  /-- Underlying closed convex `K`-invariant carrier set `\tilde{A}`. -/
  carrier : Set X
  nonempty' : carrier.Nonempty
  duallyConeBounded' : IsDuallyConeBounded K carrier
  not_coneBounded_or_eq' : ¬ IsConeBounded K carrier ∨ carrier = (K : Set X)
  isTilde' : tilde K carrier = carrier

/-- Nonemptiness of Goossens' class `\mathcal{C}_G(X)`. -/
def IsNonemptyGoossens (K : ProperCone ℝ X) : Prop :=
  ∃ A : DuallyConeBoundedHull K, ¬ IsConeBounded K A.carrier

lemma isNonemptyGoossens_iff (K : ProperCone ℝ X) :
    IsNonemptyGoossens K ↔
      ∃ A : Set X, A.Nonempty ∧ IsDuallyConeBounded K A ∧ ¬ IsConeBounded K A :=
  ⟨fun ⟨A, hA⟩ ↦ ⟨A.carrier, A.nonempty', A.duallyConeBounded', hA⟩,
    fun ⟨A, hAne, hAdu, hAno⟩ ↦ ⟨⟨tilde K A, (tilde_nonempty_iff K A).mpr hAne,
      (isDuallyConeBounded_tilde_iff K A).mpr hAdu, tilde_idem K A⟩,
      by rwa [isConeBounded_tilde_iff]⟩⟩

namespace DuallyConeBoundedHull

lemma isClosed {K : ProperCone ℝ X} (A : DuallyConeBoundedHull K) : IsClosed A.carrier :=
  A.isTilde' ▸ isClosed_tilde K A.carrier
lemma convex {K : ProperCone ℝ X} (A : DuallyConeBoundedHull K) : Convex ℝ A.carrier :=
  A.isTilde' ▸ convex_tilde K A.carrier
lemma add_cone {K : ProperCone ℝ X} (A : DuallyConeBoundedHull K) :
    A.carrier + (K : Set X) = A.carrier := A.isTilde' ▸ tilde_add_cone K A.carrier

private lemma subset_of_tilde_add_subset {K : ProperCone ℝ X} {A B C : DuallyConeBoundedHull K}
    (h : tilde K (A.carrier + C.carrier) ⊆ tilde K (B.carrier + C.carrier)) :
    A.carrier ⊆ B.carrier := by
  have hcl : tilde K (B.carrier + C.carrier) = closure (C.carrier + B.carrier + (K : Set X)) := by
    rw [tilde_def, add_assoc B.carrier, C.add_cone, (B.convex.add C.convex).convexHull_eq,
      add_comm C.carrier B.carrier, add_assoc, C.add_cone]
  rw [← B.isTilde']
  exact pr_Rad_conic_dual K A.nonempty' B.nonempty' C.nonempty' C.duallyConeBounded'
    (hcl ▸ (subset_tilde K (A.carrier + C.carrier)).trans h)

/-- Neutral element `K` of `DuallyConeBoundedHull K`. -/
instance instZero {K : ProperCone ℝ X} : Zero (DuallyConeBoundedHull K) :=
  ⟨⟨(K : Set X), K.nonempty,
    IsConeBounded.isDuallyConeBounded ⟨0, le_rfl, fun k hk ↦ ⟨0, by simp, k, hk, zero_add k⟩⟩,
    by exact tilde_cone_eq K⟩⟩
/-- Monoid addition `A ⊕ B = tilde K (A + B)` on `DuallyConeBoundedHull K`. -/
instance instAdd {K : ProperCone ℝ X} : Add (DuallyConeBoundedHull K) :=
  ⟨fun A B ↦ ⟨tilde K (A.carrier + B.carrier), (tilde_nonempty_iff K _).mpr
    (A.nonempty'.add B.nonempty'), (isDuallyConeBounded_tilde_iff K _).mpr
    (A.duallyConeBounded'.add B.duallyConeBounded'), tilde_idem K _⟩⟩
@[simp] theorem coe_zero (K : ProperCone ℝ X) :
    (0 : DuallyConeBoundedHull K).carrier = (K : Set X) := rfl
@[simp] theorem coe_add {K : ProperCone ℝ X} (A B : DuallyConeBoundedHull K) :
    (A + B).carrier = tilde K (A.carrier + B.carrier) := rfl

/-- Commutative monoid structure on `DuallyConeBoundedHull K`. -/
noncomputable instance instAddCommMonoid {K : ProperCone ℝ X} :
    AddCommMonoid (DuallyConeBoundedHull K) where
  add_assoc A B C := by
    ext x; simp only [coe_add]; rw [tilde_add_tilde, tilde_idem, ← tilde_add_tilde, add_assoc]
    conv_rhs => rw [tilde_add_tilde, tilde_idem, ← tilde_add_tilde]
  zero_add A := by ext x; simp [add_comm, tilde_add_cone_inside, A.isTilde']
  add_zero A := by ext x; simp [tilde_add_cone_inside, A.isTilde']
  add_comm A B := by ext x; simp only [coe_add, add_comm]
  nsmul := nsmulRec

private lemma tilde_add_eq_cancel {K : ProperCone ℝ X} {A B C : DuallyConeBoundedHull K}
    (h : A + C = B + C) : A = B :=
  DuallyConeBoundedHull.ext <| Subset.antisymm
    (subset_of_tilde_add_subset (congrArg carrier h).subset)
    (subset_of_tilde_add_subset (congrArg carrier h).symm.subset)
/-- Conic Rådström cancellation law on `DuallyConeBoundedHull K`. -/
instance instIsCancelAdd {K : ProperCone ℝ X} : IsCancelAdd (DuallyConeBoundedHull K) where
  add_left_cancel a b c h := tilde_add_eq_cancel (by rw [add_comm b a, add_comm c a]; exact h)
  add_right_cancel _ _ _ h := tilde_add_eq_cancel h

/-- Nonnegative scalar multiplication `c ⊙ A` on `DuallyConeBoundedHull K`. -/
@[no_expose] noncomputable instance instSMulNNReal {K : ProperCone ℝ X} :
    SMul ℝ≥0 (DuallyConeBoundedHull K) :=
  ⟨fun c A ↦ if hc : c = 0 then 0 else ⟨(c : ℝ) • A.carrier, A.nonempty'.smul_set,
    A.duallyConeBounded'.smul_nonneg c.coe_nonneg,
    by rw [tilde_smul_pos K (nnreal_coe_pos hc), A.isTilde']⟩⟩
@[simp] theorem coe_smul {K : ProperCone ℝ X} (c : ℝ≥0) (A : DuallyConeBoundedHull K) :
    (c • A).carrier = if c = 0 then (K : Set X) else (c : ℝ) • A.carrier := by
  change (if hc : c = 0 then (0 : DuallyConeBoundedHull K) else _).carrier = _; split_ifs <;> rfl
theorem coe_smul_pos {K : ProperCone ℝ X} {c : ℝ≥0} (hc : 0 < c) (A : DuallyConeBoundedHull K) :
    (c • A).carrier = (c : ℝ) • A.carrier := by simp [coe_smul, hc.ne']

/-- `ℝ≥0`-semimodule (giving `DistribMulAction ℝ≥0`) on `DuallyConeBoundedHull K`. -/
@[no_expose] noncomputable instance instModuleNNReal {K : ProperCone ℝ X} :
    Module ℝ≥0 (DuallyConeBoundedHull K) where
  one_smul _ := by ext x; simp
  zero_smul _ := by ext x; simp
  mul_smul c₁ c₂ A := by
    ext x; simp only [coe_smul]
    rcases eq_or_ne c₁ 0 with rfl | h₁ <;> [simp; rcases eq_or_ne c₂ 0 with rfl | h₂ <;>
      simp [*, smul_cone_eq_self K (nnreal_coe_pos h₁), mul_smul]]
  smul_zero c := by
    ext x; simp only [coe_smul, coe_zero]
    rcases eq_or_ne c 0 with rfl | hc <;> [simp; simp [hc, smul_cone_eq_self K (nnreal_coe_pos hc)]]
  smul_add c A B := by
    ext x; simp only [coe_smul, coe_add]
    rcases eq_or_ne c 0 with rfl | hc <;>
      [simp [tilde_cone_eq K]; simp [hc, ← tilde_smul_pos K (nnreal_coe_pos hc), smul_add]]
  add_smul c₁ c₂ A := by
    ext x; simp only [coe_add, coe_smul]
    rcases eq_or_ne c₁ 0 with rfl | h₁ <;> rcases eq_or_ne c₂ 0 with rfl | h₂
    · simp [tilde_cone_eq K]
    · simp [h₂, add_comm (K : Set X), tilde_smul_pos K (nnreal_coe_pos h₂), A.isTilde']
    · simp [h₁, tilde_smul_pos K (nnreal_coe_pos h₁), A.isTilde']
    · have hsum : c₁ + c₂ ≠ 0 := by positivity
      simp only [hsum, h₁, h₂, ↓reduceIte, NNReal.coe_add]
      rw [← A.convex.add_smul c₁.coe_nonneg c₂.coe_nonneg,
        tilde_smul_pos K (add_pos (nnreal_coe_pos h₁) (nnreal_coe_pos h₂)), A.isTilde']

end DuallyConeBoundedHull

namespace ConeBoundedHull

/-- Canonical inclusion from `ConeBoundedHull K` into `DuallyConeBoundedHull K`. -/
def toDually {K : ProperCone ℝ X} (A : ConeBoundedHull K) : DuallyConeBoundedHull K :=
  ⟨A.carrier, A.nonempty', A.coneBounded'.isDuallyConeBounded, A.isTilde'⟩
lemma toDually_injective {K : ProperCone ℝ X} : Function.Injective (toDually (K := K)) :=
  fun A B h ↦ by cases A; cases B; cases h; rfl
/-- Neutral element `K` of `ConeBoundedHull K`. -/
instance instZero {K : ProperCone ℝ X} : Zero (ConeBoundedHull K) :=
  ⟨⟨(K : Set X), K.nonempty, ⟨0, le_rfl, fun k hk ↦ ⟨0, by simp, k, hk, zero_add k⟩⟩,
    by exact tilde_cone_eq K⟩⟩
/-- Monoid addition `A ⊕ B = tilde K (A + B)` on `ConeBoundedHull K`. -/
instance instAdd {K : ProperCone ℝ X} : Add (ConeBoundedHull K) :=
  ⟨fun A B ↦ ⟨tilde K (A.carrier + B.carrier), (tilde_nonempty_iff K _).mpr
    (A.nonempty'.add B.nonempty'), (isConeBounded_tilde_iff K _).mpr
    (A.coneBounded'.add B.coneBounded'), tilde_idem K _⟩⟩
@[simp] theorem toDually_zero {K : ProperCone ℝ X} : (0 : ConeBoundedHull K).toDually = 0 := rfl
@[simp] theorem toDually_add {K : ProperCone ℝ X} (A B : ConeBoundedHull K) :
    (A + B).toDually = A.toDually + B.toDually := rfl
/-- Commutative monoid structure on `ConeBoundedHull K`. -/
noncomputable instance instAddCommMonoid {K : ProperCone ℝ X} :
    AddCommMonoid (ConeBoundedHull K) where
  add_assoc _ _ _ := toDually_injective (by simp [add_assoc]); nsmul := nsmulRec
  zero_add _ := toDually_injective (by simp); add_zero _ := toDually_injective (by simp)
  add_comm _ _ := toDually_injective (by simp [add_comm])
/-- Conic Rådström cancellation law on `ConeBoundedHull K`. -/
instance instIsCancelAdd {K : ProperCone ℝ X} : IsCancelAdd (ConeBoundedHull K) :=
  cancelAdd_of_inj toDually toDually_injective toDually_add
/-- Nonnegative scalar multiplication `c ⊙ A` on `ConeBoundedHull K`. -/
@[no_expose] noncomputable instance instSMulNNReal {K : ProperCone ℝ X} :
    SMul ℝ≥0 (ConeBoundedHull K) :=
  ⟨fun c A ↦ if hc : c = 0 then 0 else ⟨(c : ℝ) • A.carrier, A.nonempty'.smul_set,
    isConeBounded_smul_pos K (nnreal_coe_pos hc) A.coneBounded',
    by rw [tilde_smul_pos K (nnreal_coe_pos hc), A.isTilde']⟩⟩
@[simp] theorem toDually_smul {K : ProperCone ℝ X} (c : ℝ≥0) (A : ConeBoundedHull K) :
    (c • A).toDually = c • A.toDually := by
  ext x; change x ∈ (if hc : c = 0 then (0 : ConeBoundedHull K) else _).carrier ↔ _
  rw [DuallyConeBoundedHull.coe_smul]; split_ifs <;> rfl
/-- `ℝ≥0`-semimodule (giving `DistribMulAction ℝ≥0`) on `ConeBoundedHull K`. -/
noncomputable instance instModuleNNReal {K : ProperCone ℝ X} : Module ℝ≥0 (ConeBoundedHull K) where
  one_smul _ := toDually_injective (by simp); smul_zero _ := toDually_injective (by simp)
  zero_smul _ := toDually_injective (by simp); smul_add _ _ _ := toDually_injective (by simp)
  mul_smul _ _ _ := toDually_injective (by simp [mul_smul])
  add_smul _ _ _ := toDually_injective (by simp [add_smul])
/-- Monoid homomorphism embedding `ConeBoundedHull K` into `DuallyConeBoundedHull K`. -/
def toDuallyHom (K : ProperCone ℝ X) : ConeBoundedHull K →+ DuallyConeBoundedHull K where
  toFun := toDually; map_zero' := rfl; map_add' _ _ := rfl

end ConeBoundedHull

namespace GoossensMonoid

/-- Canonical inclusion from `GoossensMonoid K` into `DuallyConeBoundedHull K`. -/
def toDually {K : ProperCone ℝ X} (A : GoossensMonoid K) : DuallyConeBoundedHull K :=
  ⟨A.carrier, A.nonempty', A.duallyConeBounded', A.isTilde'⟩
lemma toDually_injective {K : ProperCone ℝ X} : Function.Injective (toDually (K := K)) :=
  fun A B h ↦ by cases A; cases B; cases h; rfl
/-- Neutral element `K` of `GoossensMonoid K`. -/
instance instZero {K : ProperCone ℝ X} : Zero (GoossensMonoid K) :=
  ⟨⟨(K : Set X), K.nonempty, (0 : DuallyConeBoundedHull K).duallyConeBounded', Or.inr rfl,
    by exact tilde_cone_eq K⟩⟩
/-- Monoid addition `A ⊕ B = tilde K (A + B)` on `GoossensMonoid K`. -/
@[no_expose] noncomputable instance instAdd {K : ProperCone ℝ X} : Add (GoossensMonoid K) :=
  ⟨fun A B ↦ ⟨tilde K (A.carrier + B.carrier), (tilde_nonempty_iff K _).mpr
    (A.nonempty'.add B.nonempty'), (isDuallyConeBounded_tilde_iff K _).mpr
    (A.duallyConeBounded'.add B.duallyConeBounded'), by
      rcases A.not_coneBounded_or_eq' with hA | hA
      · exact Or.inl (not_isConeBounded_tilde_add_left K A.nonempty' hA B.nonempty')
      · rcases B.not_coneBounded_or_eq' with hB | hB
        · exact Or.inl (add_comm A.carrier _ ▸
            not_isConeBounded_tilde_add_left K B.nonempty' hB A.nonempty')
        · exact Or.inr (by rw [hA, hB, tilde_add_cone_inside, tilde_cone_eq K]),
    tilde_idem K _⟩⟩
@[simp] theorem toDually_zero {K : ProperCone ℝ X} : (0 : GoossensMonoid K).toDually = 0 := rfl
@[simp] theorem toDually_add {K : ProperCone ℝ X} (A B : GoossensMonoid K) :
    (A + B).toDually = A.toDually + B.toDually := by ext x; rfl
/-- Commutative monoid structure on `GoossensMonoid K`. -/
noncomputable instance instAddCommMonoid {K : ProperCone ℝ X} :
    AddCommMonoid (GoossensMonoid K) where
  add_assoc _ _ _ := toDually_injective (by simp [add_assoc]); nsmul := nsmulRec
  zero_add _ := toDually_injective (by simp); add_zero _ := toDually_injective (by simp)
  add_comm _ _ := toDually_injective (by simp [add_comm])
/-- Conic Rådström cancellation law on `GoossensMonoid K`. -/
instance instIsCancelAdd {K : ProperCone ℝ X} : IsCancelAdd (GoossensMonoid K) :=
  cancelAdd_of_inj toDually toDually_injective toDually_add
/-- Nonnegative scalar multiplication `c ⊙ A` on `GoossensMonoid K`. -/
@[no_expose] noncomputable instance instSMulNNReal {K : ProperCone ℝ X} :
    SMul ℝ≥0 (GoossensMonoid K) :=
  ⟨fun c A ↦ if hc : c = 0 then 0 else ⟨(c : ℝ) • A.carrier, A.nonempty'.smul_set,
    A.duallyConeBounded'.smul_nonneg c.coe_nonneg,
    A.not_coneBounded_or_eq'.imp (fun h hcb ↦ h (isConeBounded_of_smul_pos (nnreal_coe_pos hc) hcb))
      fun h ↦ by rw [h, smul_cone_eq_self K (nnreal_coe_pos hc)],
    by rw [tilde_smul_pos K (nnreal_coe_pos hc), A.isTilde']⟩⟩
@[simp] theorem toDually_smul {K : ProperCone ℝ X} (c : ℝ≥0) (A : GoossensMonoid K) :
    (c • A).toDually = c • A.toDually := by
  ext x; change x ∈ (if hc : c = 0 then (0 : GoossensMonoid K) else _).carrier ↔ _
  rw [DuallyConeBoundedHull.coe_smul]; split_ifs <;> rfl
/-- `ℝ≥0`-semimodule (giving `DistribMulAction ℝ≥0`) on `GoossensMonoid K`. -/
noncomputable instance instModuleNNReal {K : ProperCone ℝ X} : Module ℝ≥0 (GoossensMonoid K) where
  one_smul _ := toDually_injective (by simp); smul_zero _ := toDually_injective (by simp)
  zero_smul _ := toDually_injective (by simp); smul_add _ _ _ := toDually_injective (by simp)
  mul_smul _ _ _ := toDually_injective (by simp [mul_smul])
  add_smul _ _ _ := toDually_injective (by simp [add_smul])
/-- Monoid homomorphism embedding `GoossensMonoid K` into `DuallyConeBoundedHull K`. -/
def toDuallyHom (K : ProperCone ℝ X) : GoossensMonoid K →+ DuallyConeBoundedHull K where
  toFun := toDually; map_zero' := rfl; map_add' _ _ := by rw [toDually_add]

end GoossensMonoid

end MonoidsAndHulls

section RadstromSpaces

/-- The Rådström space `\mathcal{G}_{K^+}(X)` associated to `\mathcal{C}_{K^+}(X)`. -/
abbrev RadstromDuallySpace (K : ProperCone ℝ X) :=
  Algebra.GrothendieckAddGroup (DuallyConeBoundedHull K)
/-- The Rådström space `\mathcal{G}_K(X)` associated to `\mathcal{C}_K(X)`. -/
abbrev RadstromConeBoundedSpace (K : ProperCone ℝ X) :=
  Algebra.GrothendieckAddGroup (ConeBoundedHull K)
/-- The Rådström space `\mathcal{G}_G(X)` associated to `\mathcal{C}_G(X) \cup \{K\}`. -/
abbrev RadstromGoossensSpace (K : ProperCone ℝ X) :=
  Algebra.GrothendieckAddGroup (GoossensMonoid K)

private lemma grothendieck_lift_of {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    (f : M →+ G) (m : M) : lift f (of m) = f m := DFunLike.congr_fun (lift.left_inv f) m
private lemma grothendieck_mk_eq_of_sub_of {M : Type*} [AddCommMonoid M] (a b : M) :
    AddLocalization.mk a ⟨b, trivial⟩ = of a - of b :=
  eq_sub_of_add_eq <| (AddLocalization.mk_add _ _ _ _).trans <|
    AddLocalization.mk_eq_mk_iff.mpr <| AddLocalization.r_of_eq (by simp [add_comm])
private lemma grothendieck_exists_of_sub_of {M : Type*} [AddCommMonoid M]
    (u : Algebra.GrothendieckAddGroup M) : ∃ a b : M, u = of a - of b := by
  induction u using AddLocalization.ind with
  | H y => exact ⟨y.1, y.2.1, grothendieck_mk_eq_of_sub_of _ _⟩
private lemma grothendieck_addHom_ext {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    {f g : Algebra.GrothendieckAddGroup M →+ G} (h : ∀ m : M, f (of m) = g (of m)) : f = g :=
  lift.symm.injective (AddMonoidHom.ext h)
private lemma toNNReal_coe_sub (r : ℝ) : (r.toNNReal : ℝ) - ((-r).toNNReal : ℝ) = r := by
  dsimp [Real.toNNReal]; simp only [max_def]; split_ifs <;> linarith

private noncomputable def grothendieckSmulAddHom {M : Type*} [AddCommMonoid M] [Module ℝ≥0 M]
    (r : ℝ) : Algebra.GrothendieckAddGroup M →+ Algebra.GrothendieckAddGroup M :=
  lift { toFun := fun m ↦ of (r.toNNReal • m) - of ((-r).toNNReal • m), map_zero' := by simp
         map_add' := fun _ _ ↦ by simp only [smul_add, map_add]; abel }
private lemma grothendieckSmulAddHom_of {M : Type*} [AddCommMonoid M] [Module ℝ≥0 M]
    (r : ℝ) (m : M) :
    grothendieckSmulAddHom r (of m) = of (r.toNNReal • m) - of ((-r).toNNReal • m) :=
  grothendieck_lift_of _ m
private lemma grothendieckSmulAddHom_sub {M : Type*} [AddCommMonoid M] [Module ℝ≥0 M]
    (a b : ℝ≥0) (m : M) :
    grothendieckSmulAddHom ((a : ℝ) - b) (of m) = of (a • m) - of (b • m) := by
  set r : ℝ := (a : ℝ) - b
  have hab : r.toNNReal + b = (-r).toNNReal + a :=
    NNReal.coe_injective (by simp only [NNReal.coe_add]; linarith [toNNReal_coe_sub r])
  rw [grothendieckSmulAddHom_of, sub_eq_sub_iff_add_eq_add, add_comm (of (a • m)),
    ← map_add, ← map_add, ← add_smul, ← add_smul, hab]
private lemma grothendieckSmulAddHom_of_nnreal {M : Type*} [AddCommMonoid M] [Module ℝ≥0 M]
    (c : ℝ≥0) (m : M) : grothendieckSmulAddHom (c : ℝ) (of m) = of (c • m) := by
  simpa using grothendieckSmulAddHom_sub c (0 : ℝ≥0) m

@[instance_reducible]
private noncomputable def grothendieckModule {M : Type*} [AddCommMonoid M] [Module ℝ≥0 M] :
    Module ℝ (Algebra.GrothendieckAddGroup M) where
  smul r x := grothendieckSmulAddHom r x
  one_smul x := DFunLike.congr_fun (grothendieck_addHom_ext fun m ↦ by
    simpa using grothendieckSmulAddHom_of_nnreal 1 m : grothendieckSmulAddHom (M := M) 1 = .id _) x
  zero_smul x := DFunLike.congr_fun (grothendieck_addHom_ext fun m ↦ by
    simpa using grothendieckSmulAddHom_of_nnreal 0 m : grothendieckSmulAddHom (M := M) 0 = 0) x
  smul_zero r := (grothendieckSmulAddHom r).map_zero
  smul_add r x y := (grothendieckSmulAddHom r).map_add x y
  mul_smul r s x := DFunLike.congr_fun (grothendieck_addHom_ext fun m ↦ by
    have hmul : r * s =
        ((r.toNNReal * s.toNNReal + (-r).toNNReal * (-s).toNNReal : ℝ≥0) : ℝ) -
          ((r.toNNReal * (-s).toNNReal + (-r).toNNReal * s.toNNReal : ℝ≥0) : ℝ) := by
      simp only [NNReal.coe_add, NNReal.coe_mul]
      (conv_lhs => rw [← toNNReal_coe_sub r, ← toNNReal_coe_sub s]); ring
    rw [AddMonoidHom.coe_comp, Function.comp_apply, hmul, grothendieckSmulAddHom_sub]
    simp only [grothendieckSmulAddHom_of, map_sub, add_smul, mul_smul, map_add]; abel :
      grothendieckSmulAddHom (M := M) (r * s) =
        (grothendieckSmulAddHom r).comp (grothendieckSmulAddHom s)) x
  add_smul r s x := DFunLike.congr_fun (grothendieck_addHom_ext fun m ↦ by
    have hsum : r + s = ((r.toNNReal + s.toNNReal : ℝ≥0) : ℝ) -
        (((-r).toNNReal + (-s).toNNReal : ℝ≥0) : ℝ) := by
      simp only [NNReal.coe_add]; linarith [toNNReal_coe_sub r, toNNReal_coe_sub s]
    rw [AddMonoidHom.add_apply, hsum, grothendieckSmulAddHom_sub]
    simp only [grothendieckSmulAddHom_of, add_smul, map_add]; abel :
      grothendieckSmulAddHom (M := M) (r + s) =
        grothendieckSmulAddHom r + grothendieckSmulAddHom s) x

/-- Real vector space structure on `RadstromDuallySpace K`. -/
@[no_expose] noncomputable instance instModuleRadstromDuallySpace (K : ProperCone ℝ X) :
    Module ℝ (RadstromDuallySpace K) := grothendieckModule
/-- Real vector space structure on `RadstromConeBoundedSpace K`. -/
@[no_expose] noncomputable instance instModuleRadstromConeBoundedSpace (K : ProperCone ℝ X) :
    Module ℝ (RadstromConeBoundedSpace K) := grothendieckModule
/-- Real vector space structure on `RadstromGoossensSpace K`. -/
@[no_expose] noncomputable instance instModuleRadstromGoossensSpace (K : ProperCone ℝ X) :
    Module ℝ (RadstromGoossensSpace K) := grothendieckModule

/-- The canonical monoid embedding `\varphi : \mathcal{C}_{K^+}(X) \hookrightarrow
\mathcal{G}_{K^+}(X)`. -/
noncomputable def radstromEmb (K : ProperCone ℝ X) :
    DuallyConeBoundedHull K →+ RadstromDuallySpace K := of
/-- Injectivity of the Rådström embedding `radstromEmb K`. -/
theorem radstromEmb_injective (K : ProperCone ℝ X) : Function.Injective (radstromEmb K) :=
  Algebra.GrothendieckAddGroup.of_injective
/-- Positive homogeneity of `radstromEmb K` under `ℝ≥0`-scaling. -/
theorem radstromEmb_smul_nonneg (K : ProperCone ℝ X) (c : ℝ≥0) (A : DuallyConeBoundedHull K) :
    radstromEmb K (c • A) = (c : ℝ) • radstromEmb K A := (grothendieckSmulAddHom_of_nnreal c A).symm
/-- Positive homogeneity of the Grothendieck embedding into `RadstromConeBoundedSpace K`. -/
theorem radstromConeBounded_smul_nonneg (K : ProperCone ℝ X) (c : ℝ≥0) (A : ConeBoundedHull K) :
    (of (c • A) : RadstromConeBoundedSpace K) = (c : ℝ) • of A :=
  (grothendieckSmulAddHom_of_nnreal c A).symm

/-- The image of `\mathcal{C}_{K^+}(X)` under `radstromEmb` as a convex cone in
`\mathcal{G}_{K^+}(X)`. -/
noncomputable def radstromEmbCone (K : ProperCone ℝ X) : PointedCone ℝ (RadstromDuallySpace K) where
  carrier := Set.range (radstromEmb K)
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A + B, map_add _ A B⟩
  smul_mem' := by
    rintro c _ ⟨A, rfl⟩; exact ⟨NNReal.mk (c : ℝ) c.2 • A, radstromEmb_smul_nonneg K _ A⟩
theorem coe_radstromEmbCone (K : ProperCone ℝ X) :
    (radstromEmbCone K : Set (RadstromDuallySpace K)) = Set.range (radstromEmb K) := rfl
/-- Convexity of the embedded image `\varphi(\mathcal{C}_{K^+}(X))` in `\mathcal{G}_{K^+}(X)`. -/
theorem convex_range_radstromEmb (K : ProperCone ℝ X) :
    Convex ℝ (Set.range (radstromEmb K)) := (radstromEmbCone K).convex

/-- The ordering cone `\mathcal{K}_{K^+}(X) = \{ \langle \tilde{A}, \tilde{B} \rangle \mid
\tilde{A} \subset \tilde{B} \}` in `\mathcal{G}_{K^+}(X)`. -/
noncomputable def orderingConeDually (K : ProperCone ℝ X) :
    PointedCone ℝ (RadstromDuallySpace K) where
  carrier := {u | ∃ A B : DuallyConeBoundedHull K, u = of A - of B ∧ A.carrier ⊆ B.carrier}
  zero_mem' := ⟨0, 0, by simp, Subset.rfl⟩
  add_mem' := by
    rintro _ _ ⟨A, B, rfl, hAB⟩ ⟨C, D, rfl, hCD⟩
    exact ⟨A + C, B + D, by rw [map_add, map_add]; abel, tilde_mono (add_subset_add hAB hCD)⟩
  smul_mem' := by
    rintro c _ ⟨A, B, rfl, hAB⟩; let c' : ℝ≥0 := ⟨c, c.2⟩
    refine ⟨c' • A, c' • B, by rw [smul_sub]; exact (congrArg₂ (· - ·)
      (radstromEmb_smul_nonneg K c' A).symm (radstromEmb_smul_nonneg K c' B).symm), ?_⟩
    rw [DuallyConeBoundedHull.coe_smul, DuallyConeBoundedHull.coe_smul]
    split_ifs <;> [exact Subset.rfl; exact Set.smul_set_mono hAB]

theorem mem_orderingConeDually_iff {K : ProperCone ℝ X} {A B : DuallyConeBoundedHull K} :
    of A - of B ∈ orderingConeDually K ↔ A.carrier ⊆ B.carrier := by
  refine ⟨?_, fun hAB ↦ ⟨A, B, rfl, hAB⟩⟩; rintro ⟨C, D, heq, hCD⟩
  have hadd : A + D = B + C := Algebra.GrothendieckAddGroup.of_injective <| by
    rw [map_add, map_add]; rw [sub_eq_sub_iff_add_eq_add, add_comm (of C)] at heq; exact heq
  exact DuallyConeBoundedHull.subset_of_tilde_add_subset <| by
    change (A + D).carrier ⊆ (B + D).carrier; rw [hadd]; exact tilde_mono (add_subset_add_left hCD)

/-- The ordering cone `\mathcal{K}_{K^+}(X)` is pointed (`K ∩ -K = {0}`). -/
theorem orderingConeDually_pointed (K : ProperCone ℝ X) {u : RadstromDuallySpace K}
    (hu : u ∈ orderingConeDually K) (hnu : -u ∈ orderingConeDually K) : u = 0 := by
  obtain ⟨A, B, rfl, hAB⟩ := hu; rw [neg_sub] at hnu
  rw [show A = B from by ext x; exact ⟨(hAB ·), (mem_orderingConeDually_iff.mp hnu ·)⟩, sub_self]

/-- The ordering cone `\mathcal{K}_K(X) = \{ \langle \tilde{A}, \tilde{B} \rangle \mid
\tilde{A} \subset \tilde{B} \}` in `\mathcal{G}_K(X)`. -/
noncomputable def orderingConeBounded (K : ProperCone ℝ X) :
    PointedCone ℝ (RadstromConeBoundedSpace K) where
  carrier := {u | ∃ A B : ConeBoundedHull K, u = of A - of B ∧ A.carrier ⊆ B.carrier}
  zero_mem' := ⟨0, 0, by simp, Subset.rfl⟩
  add_mem' := by
    rintro _ _ ⟨A, B, rfl, hAB⟩ ⟨C, D, rfl, hCD⟩
    exact ⟨A + C, B + D, by rw [map_add, map_add]; abel, tilde_mono (add_subset_add hAB hCD)⟩
  smul_mem' := by
    rintro c _ ⟨A, B, rfl, hAB⟩; let c' : ℝ≥0 := ⟨c, c.2⟩
    refine ⟨c' • A, c' • B, by rw [smul_sub]; exact (congrArg₂ (· - ·)
      (radstromConeBounded_smul_nonneg K c' A).symm
      (radstromConeBounded_smul_nonneg K c' B).symm), ?_⟩
    change (c' • A).toDually.carrier ⊆ (c' • B).toDually.carrier
    simp only [ConeBoundedHull.toDually_smul, DuallyConeBoundedHull.coe_smul]
    split_ifs <;> [exact Subset.rfl; exact Set.smul_set_mono hAB]

end RadstromSpaces

section ComparisonMaps

private noncomputable def grothendieckMapLinear {M N : Type*}
    [AddCommMonoid M] [Module ℝ≥0 M] [AddCommMonoid N] [Module ℝ≥0 N]
    (f : M →+ N) (hf : ∀ (c : ℝ≥0) (m : M), f (c • m) = c • f m)
    [Module ℝ (Algebra.GrothendieckAddGroup M)] [Module ℝ (Algebra.GrothendieckAddGroup N)]
    (hM : ∀ (r : ℝ) (x : Algebra.GrothendieckAddGroup M), r • x = grothendieckSmulAddHom r x)
    (hN : ∀ (r : ℝ) (y : Algebra.GrothendieckAddGroup N), r • y = grothendieckSmulAddHom r y) :
    Algebra.GrothendieckAddGroup M →ₗ[ℝ] Algebra.GrothendieckAddGroup N :=
  let liftF := lift (of.comp f)
  { toFun := liftF, map_add' := liftF.map_add
    map_smul' := fun r x ↦ by
      have hfun : liftF.comp (grothendieckSmulAddHom r) = (grothendieckSmulAddHom r).comp liftF :=
        grothendieck_addHom_ext fun m ↦ by
          dsimp only [AddMonoidHom.coe_comp, Function.comp_apply, liftF]
          rw [grothendieckSmulAddHom_of, map_sub, grothendieck_lift_of, grothendieck_lift_of,
            AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, grothendieck_lift_of,
            AddMonoidHom.comp_apply, grothendieckSmulAddHom_of, hf, hf]
      simpa [hM, hN] using DFunLike.congr_fun hfun x }

private lemma grothendieckMapLinear_injective {M N : Type*}
    [AddCommMonoid M] [AddCommMonoid N] [IsCancelAdd N]
    (f : M →+ N) (hf : Function.Injective f) : Function.Injective (lift (of.comp f)) :=
  (injective_iff_map_eq_zero _).mpr fun u hu ↦ by
    obtain ⟨a, b, rfl⟩ := grothendieck_exists_of_sub_of u
    simp only [map_sub, grothendieck_lift_of, AddMonoidHom.comp_apply, sub_eq_zero] at hu
    rw [hf (Algebra.GrothendieckAddGroup.of_injective hu), sub_self]

/-- The canonical injective linear map `\psi : \mathcal{G}_K(X) \to \mathcal{G}_{K^+}(X)`. -/
@[no_expose] noncomputable def psiLinearMap (K : ProperCone ℝ X) :
    RadstromConeBoundedSpace K →ₗ[ℝ] RadstromDuallySpace K :=
  grothendieckMapLinear (ConeBoundedHull.toDuallyHom K)
    (fun _ _ ↦ ConeBoundedHull.toDually_smul _ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
theorem psiLinearMap_apply (K : ProperCone ℝ X) (A B : ConeBoundedHull K) :
    psiLinearMap K (of A - of B) = of A.toDually - of B.toDually := by
  change lift (of.comp (ConeBoundedHull.toDuallyHom K)) (of A - of B) = _
  rw [map_sub, grothendieck_lift_of, grothendieck_lift_of]; rfl
/-- Injectivity of `\psi : \mathcal{G}_K(X) \to \mathcal{G}_{K^+}(X)`. -/
theorem psiLinearMap_injective (K : ProperCone ℝ X) : Function.Injective (psiLinearMap K) :=
  grothendieckMapLinear_injective _ ConeBoundedHull.toDually_injective
/-- Remark (`Durea_Stamate_db_arxiv.tex:1405`): `\psi(\mathcal{K}_K(X)) \subset
\mathcal{K}_{K^+}(X)`. -/
theorem psiLinearMap_orderingConeBounded_subset (K : ProperCone ℝ X) :
    psiLinearMap K '' (orderingConeBounded K : Set (RadstromConeBoundedSpace K)) ⊆
      (orderingConeDually K : Set (RadstromDuallySpace K)) := by
  rintro _ ⟨u, ⟨A, B, rfl, hAB⟩, rfl⟩
  rw [psiLinearMap_apply]; exact ⟨A.toDually, B.toDually, rfl, hAB⟩

/-- The canonical linear map `\omega : \mathcal{G}_G(X) \to \mathcal{G}_{K^+}(X)`. -/
@[no_expose] noncomputable def omegaLinearMap (K : ProperCone ℝ X) :
    RadstromGoossensSpace K →ₗ[ℝ] RadstromDuallySpace K :=
  grothendieckMapLinear (GoossensMonoid.toDuallyHom K)
    (fun _ _ ↦ GoossensMonoid.toDually_smul _ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
theorem omegaLinearMap_apply (K : ProperCone ℝ X) (A B : GoossensMonoid K) :
    omegaLinearMap K (of A - of B) = of A.toDually - of B.toDually := by
  change lift (of.comp (GoossensMonoid.toDuallyHom K)) (of A - of B) = _
  rw [map_sub, grothendieck_lift_of, grothendieck_lift_of]; rfl
/-- Injectivity of `\omega : \mathcal{G}_G(X) \to \mathcal{G}_{K^+}(X)`. -/
theorem omegaLinearMap_injective (K : ProperCone ℝ X) : Function.Injective (omegaLinearMap K) :=
  grothendieckMapLinear_injective _ GoossensMonoid.toDually_injective
/-- Surjectivity of `\omega : \mathcal{G}_G(X) \to \mathcal{G}_{K^+}(X)` when
`\mathcal{C}_G(X) \ne \emptyset`. -/
theorem omegaLinearMap_surjective (K : ProperCone ℝ X) (hG : IsNonemptyGoossens K) :
    Function.Surjective (omegaLinearMap K) := by
  obtain ⟨C₀, hC₀⟩ := hG
  let addC (A : DuallyConeBoundedHull K) : GoossensMonoid K :=
    ⟨tilde K (A.carrier + C₀.carrier), (tilde_nonempty_iff K _).mpr (A.nonempty'.add C₀.nonempty'),
      (isDuallyConeBounded_tilde_iff K _).mpr (A.duallyConeBounded'.add C₀.duallyConeBounded'),
      Or.inl (add_comm A.carrier _ ▸
        not_isConeBounded_tilde_add_left K C₀.nonempty' hC₀ A.nonempty'), tilde_idem K _⟩
  intro y; obtain ⟨A, B, rfl⟩ := grothendieck_exists_of_sub_of y
  refine ⟨of (addC A) - of (addC B), ?_⟩
  rw [omegaLinearMap_apply]; change of (A + C₀) - of (B + C₀) = _; rw [map_add, map_add]; abel

/-- Proposition (`Durea_Stamate_db_arxiv.tex:1363`): when `\mathcal{C}_G(X) \ne \emptyset`,
`\mathcal{G}_G(X)` is linearly isomorphic to `\mathcal{G}_{K^+}(X)`. -/
@[no_expose] noncomputable def omegaLinearEquiv (K : ProperCone ℝ X) (hG : IsNonemptyGoossens K) :
    RadstromGoossensSpace K ≃ₗ[ℝ] RadstromDuallySpace K :=
  LinearEquiv.ofBijective (omegaLinearMap K)
    ⟨omegaLinearMap_injective K, omegaLinearMap_surjective K hG⟩
theorem omegaLinearEquiv_apply (K : ProperCone ℝ X) (hG : IsNonemptyGoossens K)
    (A B : GoossensMonoid K) :
    omegaLinearEquiv K hG (of A - of B) = of A.toDually - of B.toDually :=
  omegaLinearMap_apply K A B

end ComparisonMaps

section HausdorffNorm

private lemma hausdorffEDist_le_of_add_eq (K : ProperCone ℝ X)
    {A B C D : DuallyConeBoundedHull K} (h : A + D = B + C) :
    Metric.hausdorffEDist C.carrier D.carrier ≤ Metric.hausdorffEDist A.carrier B.carrier := by
  by_cases htop : Metric.hausdorffEDist A.carrier B.carrier = ⊤
  · rw [htop]; exact le_top
  set r := Metric.hausdorffEDist A.carrier B.carrier; set α := r.toReal
  have hr_eq : ENNReal.ofReal α = r := ENNReal.ofReal_toReal htop
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hhalf : (0 : ℝ) < (δ : ℝ) / 2 := half_pos hδ
  have hlt_r : r < r + ENNReal.ofReal ((δ : ℝ) / 2) :=
    ENNReal.lt_add_right htop (ENNReal.ofReal_pos.mpr hhalf).ne'
  have h_step : ∀ {P Q U V : DuallyConeBoundedHull K}, P + V = Q + U →
      Metric.hausdorffEDist P.carrier Q.carrier < r + ENNReal.ofReal ((δ : ℝ) / 2) →
      ∀ u ∈ U.carrier, ∃ v ∈ V.carrier, edist u v ≤ r + (δ : ℝ≥0∞) := by
    intro P Q U V hPQV hdist u hu; let Ball := Metric.closedBall (0 : X) (α + (δ : ℝ) / 2)
    have hP_sub : P.carrier ⊆ Q.carrier + Ball := fun p hp ↦ by
      obtain ⟨q, hq, hpq⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hp hdist
      refine ⟨q, hq, p - q, ?_, add_sub_cancel q p⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      rw [edist_dist, ← hr_eq, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hhalf.le] at hpq
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hpq |>.le
    have hU_sub : U.carrier ⊆ closure (V.carrier + Ball) := by
      have hconv_cl : tilde K (V.carrier + Ball) = closure (V.carrier + Ball) := by
        rw [tilde_def, add_assoc, add_comm Ball, ← add_assoc, V.add_cone,
          (V.convex.add (convex_closedBall (0 : X) _)).convexHull_eq]
      rw [← hconv_cl]; refine pr_Rad_conic_dual K U.nonempty'
        (V.nonempty'.add ⟨0, Metric.mem_closedBall_self (by positivity)⟩) Q.nonempty'
        Q.duallyConeBounded' ?_
      have h2 : tilde K (Q.carrier + U.carrier) = closure (P.carrier + V.carrier) := by
        change (Q + U).carrier = _; rw [← hPQV]; change tilde K (P.carrier + V.carrier) = _
        rw [tilde_def, add_assoc, V.add_cone, (P.convex.add V.convex).convexHull_eq]
      have h3 : P.carrier + V.carrier ⊆ Q.carrier + (V.carrier + Ball) + (K : Set X) := by
        rintro _ ⟨p, hp, v, hv, rfl⟩; obtain ⟨q, hq, w, hw, rfl⟩ := hP_sub hp
        exact ⟨q + (v + w), ⟨q, hq, v + w, ⟨v, hv, w, hw, rfl⟩, rfl⟩, 0, K.zero_mem,
          by dsimp only; rw [add_zero]; abel⟩
      rw [add_comm U.carrier Q.carrier]
      exact (subset_tilde K (Q.carrier + U.carrier)).trans (h2.symm ▸ closure_mono h3)
    obtain ⟨y, ⟨v, hv, w, hw, rfl⟩, huy⟩ := Metric.mem_closure_iff.mp (hU_sub hu) _ hhalf
    rw [Metric.mem_closedBall, dist_zero_right] at hw; refine ⟨v, hv, ?_⟩
    rw [edist_dist, ← hr_eq, ← ENNReal.ofReal_coe_nnreal (p := δ),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg δ)]
    have hvw : dist (v + w) v ≤ α + (δ : ℝ) / 2 := by simpa [dist_eq_norm] using hw
    exact ENNReal.ofReal_le_ofReal (by linarith [dist_triangle u (v + w) v])
  exact Metric.hausdorffEDist_le_of_mem_edist (h_step h hlt_r)
    (h_step h.symm (by rwa [Metric.hausdorffEDist_comm]))

/-- Proposition (`Durea_Stamate_db_arxiv.tex:1426`, part (i)): the Hausdorff extended distance is
well-defined on equivalence classes in `\mathcal{G}_{K^+}(X)`. -/
theorem pr_norm_inf_wellDef (K : ProperCone ℝ X) {A B C D : DuallyConeBoundedHull K}
    (h : of A - of B = of C - of D) :
    Metric.hausdorffEDist A.carrier B.carrier = Metric.hausdorffEDist C.carrier D.carrier := by
  have hadd : A + D = B + C := Algebra.GrothendieckAddGroup.of_injective <| by
    rw [map_add, map_add]; rw [sub_eq_sub_iff_add_eq_add, add_comm (of C)] at h; exact h
  exact le_antisymm
    (hausdorffEDist_le_of_add_eq K (by rw [add_comm C B, add_comm D A]; exact hadd.symm))
    (hausdorffEDist_le_of_add_eq K hadd)

/-- Extended Hausdorff norm on `RadstromDuallySpace K`, taking values in `ℝ≥0∞`. -/
@[no_expose] noncomputable def radstromHausdorffNorm (K : ProperCone ℝ X) :
    RadstromDuallySpace K → ℝ≥0∞ :=
  fun u ↦ AddLocalization.liftOn u (fun A B ↦ Metric.hausdorffEDist A.carrier B.1.carrier)
    fun h ↦ pr_norm_inf_wellDef K <| by
      have hmk := AddLocalization.mk_eq_mk_iff.mpr h
      rwa [grothendieck_mk_eq_of_sub_of, grothendieck_mk_eq_of_sub_of] at hmk
theorem radstromHausdorffNorm_sub (K : ProperCone ℝ X) (A B : DuallyConeBoundedHull K) :
    radstromHausdorffNorm K (of A - of B) = Metric.hausdorffEDist A.carrier B.carrier := by
  rw [← grothendieck_mk_eq_of_sub_of]; rfl
/-- The extended Hausdorff norm vanishes iff the element in `\mathcal{G}_{K^+}(X)` is `0`. -/
theorem radstromHausdorffNorm_eq_zero_iff (K : ProperCone ℝ X) {u : RadstromDuallySpace K} :
    radstromHausdorffNorm K u = 0 ↔ u = 0 := by
  obtain ⟨A, B, rfl⟩ := grothendieck_exists_of_sub_of u
  rw [radstromHausdorffNorm_sub, A.isClosed.hausdorffEDist_zero_iff B.isClosed, sub_eq_zero]
  exact ⟨fun hAB ↦ congrArg of (by ext x; rw [hAB]),
    fun h ↦ congrArg DuallyConeBoundedHull.carrier (Algebra.GrothendieckAddGroup.of_injective h)⟩

/-- Proposition (`Durea_Stamate_db_arxiv.tex:1431`, part (ii)): the extended Hausdorff distance
between a non-`K`-bounded hull and a `K`-bounded hull is `\infty`. -/
theorem pr_norm_inf_eq_top (K : ProperCone ℝ X) {A B : DuallyConeBoundedHull K}
    (hA : ¬ IsConeBounded K A.carrier) (hB : IsConeBounded K B.carrier) :
    Metric.hausdorffEDist A.carrier B.carrier = ⊤ := by
  by_contra hne; let α : ℝ := (Metric.hausdorffEDist A.carrier B.carrier).toReal
  have hcoe : ENNReal.ofReal α = Metric.hausdorffEDist A.carrier B.carrier :=
    ENNReal.ofReal_toReal hne
  have hlt1 : Metric.hausdorffEDist A.carrier B.carrier <
      Metric.hausdorffEDist A.carrier B.carrier + 1 := ENNReal.lt_add_right hne one_ne_zero
  obtain ⟨ℓ, _, hBsub⟩ := hB; apply hA; refine ⟨α + 1 + ℓ, by positivity, fun a ha ↦ ?_⟩
  obtain ⟨b, hb, hab⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt ha hlt1
  obtain ⟨u, hu, k, hk, rfl⟩ := hBsub hb; rw [Metric.mem_closedBall, dist_zero_right] at hu
  rw [edist_dist, ← hcoe, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one] at hab
  refine ⟨a - (u + k) + u, ?_, k, hk, by abel_nf⟩; rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le _ _).trans <| add_le_add
    (by rw [← dist_eq_norm]; exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hab).le) hu

/-- Remark (`Durea_Stamate_db_arxiv.tex:1420`): `h(\tilde{A}, K) < \infty` iff `A` is
`K`-bounded. -/
theorem hausdorffEDist_cone_lt_top_iff (K : ProperCone ℝ X) (A : DuallyConeBoundedHull K) :
    Metric.hausdorffEDist A.carrier (K : Set X) < ⊤ ↔ IsConeBounded K A.carrier := by
  refine ⟨fun hlt ↦ by_contra fun hnot ↦ ?_, fun ⟨ℓ, _, hsub⟩ ↦ ?_⟩
  · have htop := pr_norm_inf_eq_top K (B := (0 : DuallyConeBoundedHull K)) hnot
      (0 : ConeBoundedHull K).coneBounded'
    rw [DuallyConeBoundedHull.coe_zero] at htop; exact (lt_irrefl ⊤) (htop ▸ hlt)
  · obtain ⟨a₀, ha₀⟩ := A.nonempty'
    refine lt_of_le_of_lt (Metric.hausdorffEDist_le_of_mem_edist
      (r := ENNReal.ofReal (max ℓ ‖a₀‖)) (fun a ha ↦ ?_) (fun k hk ↦ ?_)) ENNReal.ofReal_lt_top
    · obtain ⟨u, hu, k, hk, rfl⟩ := hsub ha; rw [Metric.mem_closedBall, dist_zero_right] at hu
      exact ⟨k, hk, by rw [edist_dist, dist_eq_norm, add_sub_cancel_right]
                       exact ENNReal.ofReal_le_ofReal (hu.trans (le_max_left _ _))⟩
    · refine ⟨a₀ + k, by rw [← A.add_cone]; exact ⟨a₀, ha₀, k, hk, rfl⟩, ?_⟩
      rw [edist_dist, dist_eq_norm, sub_add_cancel_right, norm_neg]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- Remark (`Durea_Stamate_db_arxiv.tex:1512`): when `\mathcal{C}_G(X) \ne \emptyset`, there
exist `A \in \mathcal{C}_K(X)` and `B \in \mathcal{C}_G(X)` with `A + 2^{-1} D_X \subseteq B`
and `h(A, B) = \infty`. -/
theorem rmk_norm_inf_interior_witness (K : ProperCone ℝ X) (hG : IsNonemptyGoossens K) :
    ∃ (A : ConeBoundedHull K) (B : GoossensMonoid K), ¬ IsConeBounded K B.carrier ∧
      A.carrier + Metric.closedBall (0 : X) (1 / 2 : ℝ) ⊆ B.carrier ∧
      Metric.hausdorffEDist A.carrier B.carrier = ⊤ := by
  obtain ⟨C, hC⟩ := hG
  have hB_du : IsDuallyConeBounded K (C.carrier ∪ Metric.closedBall (0 : X) 1) := fun xS hxS ↦ by
    rw [Set.image_union]; exact (C.duallyConeBounded' xS hxS).union
      ((isConeBounded_closedBall K zero_le_one).isDuallyConeBounded xS hxS)
  have hB_not : ¬ IsConeBounded K (tilde K (C.carrier ∪ Metric.closedBall (0 : X) 1)) := by
    rw [isConeBounded_tilde_iff]; exact fun hcb ↦ hC (hcb.subset Set.subset_union_left)
  let A : ConeBoundedHull K := ⟨tilde K (Metric.closedBall (0 : X) (1 / 2 : ℝ)),
    (tilde_nonempty_iff K _).mpr ⟨0, Metric.mem_closedBall_self (by norm_num)⟩,
    (isConeBounded_tilde_iff K _).mpr (isConeBounded_closedBall K (by norm_num)), tilde_idem K _⟩
  let B : GoossensMonoid K := ⟨tilde K (C.carrier ∪ Metric.closedBall (0 : X) 1),
    (tilde_nonempty_iff K _).mpr ⟨0, Or.inr (Metric.mem_closedBall_self zero_le_one)⟩,
    (isDuallyConeBounded_tilde_iff K _).mpr hB_du, Or.inl hB_not, tilde_idem K _⟩
  refine ⟨A, B, hB_not, fun _ ⟨a, ha, y, hy, heq⟩ ↦ heq ▸ ?_, Metric.hausdorffEDist_comm.trans
    (pr_norm_inf_eq_top K (A := B.toDually) (B := A.toDually) hB_not A.coneBounded')⟩
  have hS_conv : Convex ℝ {x : X | x + y ∈ B.carrier} := fun x₁ hx₁ x₂ hx₂ c₁ c₂ hc₁ hc₂ hsum ↦ by
    have hxy : (c₁ • x₁ + c₂ • x₂) + y = c₁ • (x₁ + y) + c₂ • (x₂ + y) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hsum, one_smul]
    exact show (c₁ • x₁ + c₂ • x₂) + y ∈ B.carrier from
      hxy ▸ (convex_tilde K _) hx₁ hx₂ hc₁ hc₂ hsum
  have hBall_S : Metric.closedBall (0 : X) (1 / 2 : ℝ) + (K : Set X) ⊆
      {x : X | x + y ∈ B.carrier} := by
    rintro _ ⟨x, hx, k, hk, rfl⟩; rw [Set.mem_ofPred_eq, show (x + k) + y = (x + y) + k by abel]
    change (x + y) + k ∈ tilde K (C.carrier ∪ Metric.closedBall (0 : X) 1)
    rw [← tilde_add_cone K _]; refine ⟨x + y, subset_tilde K _ (Or.inr ?_), k, hk, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy ⊢
    exact (norm_add_le x y).trans (by linarith)
  exact closure_minimal (convexHull_min hBall_S hS_conv)
    ((isClosed_tilde K _).preimage (continuous_id.add continuous_const)) ha

end HausdorffNorm

section LocallyConvexTopology

private lemma mFun_finite_of_dually {K : ProperCone ℝ X} (A : DuallyConeBoundedHull K)
    (xStar : K.strongDual) : mFun A.carrier xStar.1 ≠ ⊥ ∧ mFun A.carrier xStar.1 ≠ ⊤ :=
  ⟨mFun_ne_bot_iff_bddBelow.mpr (A.duallyConeBounded' xStar.1 xStar.2), mFun_ne_top A.nonempty' _⟩
private lemma mFun_cone_zero {K : ProperCone ℝ X} (xStar : K.strongDual) :
    mFun (K : Set X) xStar.1 = 0 :=
  le_antisymm (by simpa using mFun_le_apply (xStar := xStar.1) K.zero_mem)
    (coe_le_mFun_iff.mpr fun _ hk ↦ xStar.2 hk)
private lemma toReal_mFun_smul (K : ProperCone ℝ X) (c : ℝ≥0)
    (A : DuallyConeBoundedHull K) (xStar : K.strongDual) :
    (mFun (c • A).carrier xStar.1).toReal = (c : ℝ) * (mFun A.carrier xStar.1).toReal := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [mFun_cone_zero xStar]
  · have hA := mFun_finite_of_dually A xStar
    conv_lhs =>
      rw [DuallyConeBoundedHull.coe_smul_pos (pos_iff_ne_zero.mpr hc),
        mFun_smul_nonneg A.nonempty' (nnreal_coe_pos hc).le xStar.1,
        ← EReal.coe_toReal hA.2 hA.1, ← EReal.coe_mul, EReal.toReal_coe]

private noncomputable def radstromFunctionalHom (K : ProperCone ℝ X) (xStar : K.strongDual) :
    DuallyConeBoundedHull K →+ ℝ where
  toFun A := (mFun A.carrier xStar.1).toReal
  map_zero' := by dsimp; rw [mFun_cone_zero xStar, EReal.toReal_zero]
  map_add' A B := by
    have hA := mFun_finite_of_dually A xStar; have hB := mFun_finite_of_dually B xStar
    rw [DuallyConeBoundedHull.coe_add, mFun_tilde K _ xStar.2, mFun_add A.nonempty' B.nonempty']
    exact EReal.toReal_add hA.2 hA.1 hB.2 hB.1

/-- Support-infimum linear functional `p^\circ_{x*}(\langle \tilde{A}, \tilde{B} \rangle) =
\inf x*(A) - \inf x*(B)` on `RadstromDuallySpace K`. -/
@[no_expose] noncomputable def radstromLinearFunctional (K : ProperCone ℝ X)
    (xStar : K.strongDual) : RadstromDuallySpace K →ₗ[ℝ] ℝ :=
  let phi : RadstromDuallySpace K →+ ℝ := lift (radstromFunctionalHom K xStar)
  { toFun := phi, map_add' := phi.map_add
    map_smul' := fun r u ↦ DFunLike.congr_fun (grothendieck_addHom_ext fun A ↦ by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, phi, AddMonoidHom.coe_mulLeft,
        grothendieckSmulAddHom_of, map_sub, grothendieck_lift_of]
      change (mFun (r.toNNReal • A).carrier xStar.1).toReal -
        (mFun ((-r).toNNReal • A).carrier xStar.1).toReal = r * (mFun A.carrier xStar.1).toReal
      rw [toReal_mFun_smul, toReal_mFun_smul, ← sub_mul, toNNReal_coe_sub] :
        phi.comp (grothendieckSmulAddHom r) = (AddMonoidHom.mulLeft r).comp phi) u }
theorem radstromLinearFunctional_sub (K : ProperCone ℝ X) (xStar : K.strongDual)
    (A B : DuallyConeBoundedHull K) :
    radstromLinearFunctional K xStar (of A - of B) =
      (mFun A.carrier xStar.1).toReal - (mFun B.carrier xStar.1).toReal := by
  rw [map_sub]; change lift (radstromFunctionalHom K xStar) (of A) -
    lift (radstromFunctionalHom K xStar) (of B) = _
  rw [grothendieck_lift_of, grothendieck_lift_of]; rfl

/-- Seminorm `p_{x*}(\langle \tilde{A}, \tilde{B} \rangle) = |\inf x*(A) - \inf x*(B)|`. -/
noncomputable def radstromSeminorm (K : ProperCone ℝ X) (xStar : K.strongDual) :
    Seminorm ℝ (RadstromDuallySpace K) :=
  (normSeminorm ℝ ℝ).comp (radstromLinearFunctional K xStar)
lemma radstromSeminorm_apply (K : ProperCone ℝ X) (xStar : K.strongDual)
    (u : RadstromDuallySpace K) :
    radstromSeminorm K xStar u = |radstromLinearFunctional K xStar u| := rfl
/-- The family `\mathcal{P} = \{ p_{x*} \mid x* \in K^+ \}` of seminorms on
`\mathcal{G}_{K^+}(X)`. -/
noncomputable def radstromSeminormFamily (K : ProperCone ℝ X) :
    SeminormFamily ℝ (RadstromDuallySpace K) K.strongDual := radstromSeminorm K
/-- The locally convex topology `\tau_{\mathcal{P}}` on `\mathcal{G}_{K^+}(X)` induced by
`radstromSeminormFamily K`. -/
@[instance_reducible]
noncomputable def tauP (K : ProperCone ℝ X) : TopologicalSpace (RadstromDuallySpace K) :=
  (radstromSeminormFamily K).moduleFilterBasis.topology
/-- Witness that `tauP K` is generated by the seminorm family `radstromSeminormFamily K`. -/
theorem withSeminorms_tauP (K : ProperCone ℝ X) :
    @WithSeminorms ℝ (RadstromDuallySpace K) K.strongDual _ _ _
      (radstromSeminormFamily K) (tauP K) :=
  @WithSeminorms.mk ℝ (RadstromDuallySpace K) K.strongDual _ _ _
    (radstromSeminormFamily K) (tauP K) rfl
private lemma mem_nhds_tauP_iff (K : ProperCone ℝ X) (u : RadstromDuallySpace K)
    (U : Set (RadstromDuallySpace K)) :
    U ∈ @nhds _ (tauP K) u ↔
      ∃ s : Finset K.strongDual, ∃ r > 0, (s.sup (radstromSeminormFamily K)).ball u r ⊆ U :=
  @WithSeminorms.mem_nhds_iff ℝ (RadstromDuallySpace K) K.strongDual _ _ _
    (tauP K) (radstromSeminormFamily K) (withSeminorms_tauP K) u U

/-- Proposition (`Durea_Stamate_db_arxiv.tex:1543`, part (i)): the ordering cone
`\mathcal{K}_{K^+}(X)` is closed in `\tau_{\mathcal{P}}`. -/
theorem pr_con_cl_isClosed (K : ProperCone ℝ X) :
    @IsClosed _ (tauP K) (orderingConeDually K : Set (RadstromDuallySpace K)) := by
  refine @closure_subset_iff_isClosed _ (tauP K) _ |>.mp fun u hu ↦ ?_
  obtain ⟨A, B, rfl⟩ := grothendieck_exists_of_sub_of u
  have hlin_nonneg : ∀ xStar : K.strongDual,
      0 ≤ radstromLinearFunctional K xStar (of A - of B) := fun xStar ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨w, hw_ball, C, D, rfl, hCD⟩ := (@mem_closure_iff_nhds _ (tauP K) _ _).mp hu _
        ((mem_nhds_tauP_iff K _ _).mpr ⟨{xStar}, ε, hε, Subset.rfl⟩)
      have hC := mFun_finite_of_dually C xStar; have hD := mFun_finite_of_dually D xStar
      have hm : (mFun D.carrier xStar.1).toReal ≤ (mFun C.carrier xStar.1).toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hD.2 hD.1, EReal.coe_toReal hC.2 hC.1]
        exact sInf_le_sInf (Set.image_mono hCD)
      rw [Seminorm.mem_ball, Finset.sup_singleton] at hw_ball
      change |radstromLinearFunctional K xStar ((of C - of D) - (of A - of B))| < ε at hw_ball
      rw [map_sub, radstromLinearFunctional_sub] at hw_ball
      linarith [(abs_lt.mp hw_ball).2]
  refine mem_orderingConeDually_iff.mpr fun a ha ↦ ?_; by_contra ha_not
  obtain ⟨f, α, hfa, hfB⟩ := geometric_hahn_banach_point_closed B.convex B.isClosed ha_not
  have hfK : f ∈ K.strongDual := by
    obtain ⟨b₀, hb₀⟩ := B.nonempty'; intro k hk; by_contra! hneg
    obtain ⟨n, hn⟩ := exists_nat_gt ((f b₀ - α) / (-f k))
    have hlt := hfB (b₀ + (n : ℝ) • k)
      (B.add_cone ▸ ⟨b₀, hb₀, (n : ℝ) • k, K.smul_mem hk (Nat.cast_nonneg n), rfl⟩)
    rw [map_add, map_smul, smul_eq_mul] at hlt; linarith [(div_lt_iff₀ (neg_pos.mpr hneg)).mp hn]
  let xStar : K.strongDual := ⟨f, hfK⟩
  have hnonneg := hlin_nonneg xStar; rw [radstromLinearFunctional_sub] at hnonneg
  have hA := mFun_finite_of_dually A xStar; have hB := mFun_finite_of_dually B xStar
  have hm_le : mFun B.carrier f ≤ mFun A.carrier f := by
    rw [← EReal.coe_toReal hA.2 hA.1, ← EReal.coe_toReal hB.2 hB.1, EReal.coe_le_coe_iff]; linarith
  exact ((mFun_le_apply ha).trans_lt (EReal.coe_lt_coe_iff.mpr hfa)).not_ge
    ((coe_le_mFun_iff.mpr fun b hb ↦ (hfB b hb).le).trans hm_le)

private lemma bijective_inclusionInDoubleDual_of_finiteDimensional [FiniteDimensional ℝ X] :
    Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  refine ⟨(NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := X)).injective, fun Φ ↦ ?_⟩
  let toCLM : Module.Dual ℝ X →ₗ[ℝ] StrongDual ℝ X :=
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ X ≃ₗ[ℝ] StrongDual ℝ X).toLinearMap
  obtain ⟨x, hx⟩ := (Module.evalEquiv ℝ X).surjective (Φ.toLinearMap.comp toCLM)
  exact ⟨x, ContinuousLinearMap.ext fun g ↦ congrFun (congrArg DFunLike.coe hx) g.toLinearMap⟩

private lemma add_subset_of_ball_of_mFun_zero {K : ProperCone ℝ X}
    {A B : DuallyConeBoundedHull K} {s : Finset K.strongDual} {ε : ℝ} (hε : 0 < ε)
    (hball : (s.sup (radstromSeminormFamily K)).ball (of A - of B) ε ⊆
      (orderingConeDually K : Set (RadstromDuallySpace K)))
    {S : Set X} (hSne : S.Nonempty) (hSdu : IsDuallyConeBounded K S)
    (hSm : ∀ i ∈ s, mFun S i.1 = 0) : A.carrier + S ⊆ B.carrier := by
  let AS : DuallyConeBoundedHull K := ⟨tilde K (A.carrier + S), (tilde_nonempty_iff K _).mpr
    (A.nonempty'.add hSne), (isDuallyConeBounded_tilde_iff K _).mpr (A.duallyConeBounded'.add hSdu),
    tilde_idem K _⟩
  have hmem : of AS - of B ∈ (s.sup (radstromSeminormFamily K)).ball (of A - of B) ε := by
    rw [Seminorm.mem_ball]; refine Seminorm.finset_sup_apply_lt hε fun i hi ↦ ?_
    have hm_eq : mFun AS.carrier i.1 = mFun A.carrier i.1 := by
      change mFun (tilde K (A.carrier + S)) i.1 = mFun A.carrier i.1
      rw [mFun_tilde K _ i.2, mFun_add A.nonempty' hSne i.1, hSm i hi, add_zero]
    rw [show (of AS - of B) - (of A - of B) = of AS - of A by abel]
    change |radstromLinearFunctional K i (of AS - of A)| < ε
    rw [radstromLinearFunctional_sub, hm_eq, sub_self, abs_zero]; exact hε
  exact (subset_tilde K (A.carrier + S)).trans (mem_orderingConeDually_iff.mp (hball hmem))

private lemma mem_cone_of_forall_pos_add_smul_mem {K : ProperCone ℝ X}
    (B : DuallyConeBoundedHull K) {a₀ v : X} (ha₀ : a₀ ∈ B.carrier)
    (hray : ∀ r : ℝ, 0 < r → a₀ + r • v ∈ B.carrier) : v ∈ K := by
  have hrec_B : (Set.recessionCone ℝ B.carrier : Set X) = (K : Set X) :=
    B.isTilde' ▸ recessionCone_tilde_eq_of_isDuallyConeBounded K B.nonempty' B.duallyConeBounded'
  rw [← SetLike.mem_coe, ← hrec_B, recessionCone_eq_iInter_smul_sub B.isClosed B.convex ha₀]
  refine Set.mem_iInter₂.mpr fun α hα ↦
    ⟨(a₀ + α⁻¹ • v) - a₀, ⟨a₀ + α⁻¹ • v, hray α⁻¹ (inv_pos.mpr hα), a₀, rfl, rfl⟩,
      by simp [smul_smul, mul_inv_cancel₀ hα.ne']⟩

private lemma pr_con_cl_interior_empty_aux (K : ProperCone ℝ X) [FiniteDimensional ℝ X]
    (hG : IsNonemptyGoossens K) (A B : DuallyConeBoundedHull K) (s : Finset K.strongDual)
    {ε : ℝ} (hε : 0 < ε)
    (hball : (s.sup (radstromSeminormFamily K)).ball (of A - of B) ε ⊆
      (orderingConeDually K : Set (RadstromDuallySpace K))) : False := by
  let KhatCone : PointedCone ℝ (StrongDual ℝ X) :=
    PointedCone.hull ℝ (Subtype.val '' (s : Set K.strongDual))
  have hKhatFG : KhatCone.FG := Submodule.fg_span (s.finite_toSet.image Subtype.val)
  let Khat : ProperCone ℝ (StrongDual ℝ X) := ProperCone.ofFG KhatCone hKhatFG
  let P : ProperCone ℝ X := Khat.predual
  have hKlam_sub : ∀ lam : ℝ, 0 ≤ lam →
      A.carrier + ((P : Set X) ∩ Metric.closedBall 0 lam) ⊆ B.carrier := fun lam hlam ↦ by
    have h0 : (0 : X) ∈ (P : Set X) ∩ Metric.closedBall 0 lam :=
      ⟨P.zero_mem, Metric.mem_closedBall_self hlam⟩
    refine add_subset_of_ball_of_mFun_zero hε hball ⟨0, h0⟩
      (isConeBounded_closedBall K hlam |>.subset Set.inter_subset_right).isDuallyConeBounded
      fun i hi ↦ le_antisymm (by simpa using mFun_le_apply (xStar := i.1) h0)
        (coe_le_mFun_iff.mpr fun z hz ↦ hz.1 (PointedCone.subset_hull ⟨i, hi, rfl⟩))
  obtain ⟨a₀, ha₀⟩ := A.nonempty'
  have ha₀B : a₀ ∈ B.carrier :=
    by simpa using hKlam_sub 0 le_rfl ⟨a₀, ha₀, 0, ⟨P.zero_mem, by simp⟩, rfl⟩
  have hP_sub : (P : Set X) ⊆ (K : Set X) := fun p hp ↦
    mem_cone_of_forall_pos_add_smul_mem B ha₀B fun r hr ↦ hKlam_sub ‖r • p‖ (norm_nonneg _)
      ⟨a₀, ha₀, r • p, ⟨P.smul_mem hp hr.le, by simp [Metric.mem_closedBall, dist_zero_right]⟩, rfl⟩
  have hdual_eq : K.strongDual = Khat := le_antisymm
    ((ProperCone.strongDual_predual_eq bijective_inclusionInDoubleDual_of_finiteDimensional Khat) ▸
      ProperCone.strongDual_antitone hP_sub)
    (Submodule.span_le.mpr (by rintro _ ⟨i, _, rfl⟩; exact i.2))
  obtain ⟨C, hC⟩ := hG
  exact hC (rmk_inf_fg_dual K (hdual_eq ▸ hKhatFG) C.carrier C.duallyConeBounded')

/-- Proposition (`Durea_Stamate_db_arxiv.tex:1546`, part (ii)): if `K` is salient and Goossens'
class `\mathcal{C}_G(X)` is nonempty, then `\mathcal{K}_{K^+}(X)` has empty interior in
`\tau_{\mathcal{P}}`. -/
theorem pr_con_cl_interior_empty (K : ProperCone ℝ X) (hsal : K.IsSalient)
    (hG : IsNonemptyGoossens K) :
    @interior _ (tauP K) (orderingConeDually K : Set (RadstromDuallySpace K)) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_
  obtain ⟨s, ε, hε, hball⟩ :=
    (mem_nhds_tauP_iff K u _).mp ((@mem_interior_iff_mem_nhds _ (tauP K) _ _).mp hu)
  obtain ⟨A, B, rfl⟩ := grothendieck_exists_of_sub_of u
  have hcone_mem : ∀ v : X, (∀ i ∈ s, i.1 v = 0) → v ∈ K := fun v hv ↦ by
    have hAdd : ∀ r : ℝ, A.carrier + {r • v} ⊆ B.carrier := fun r ↦
      add_subset_of_ball_of_mFun_zero hε hball (Set.singleton_nonempty _)
        (fun xS _ ↦ ⟨xS (r • v), by rintro _ ⟨_, h, rfl⟩; rw [Set.mem_singleton_iff.mp h]⟩)
        fun i hi ↦ by simp [mFun_def, hv i hi]
    obtain ⟨a₀, ha₀⟩ := A.nonempty'
    exact mem_cone_of_forall_pos_add_smul_mem B (by simpa using hAdd 0 ⟨a₀, ha₀, _, rfl, rfl⟩)
      fun r _ ↦ hAdd r ⟨a₀, ha₀, _, rfl, rfl⟩
  let L : X →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun x i ↦ i.1.1 x, map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  have : FiniteDimensional ℝ X := FiniteDimensional.of_injective L
    ((injective_iff_map_eq_zero L).mpr fun x hx ↦
      hsal (hcone_mem x fun i hi ↦ congrFun hx ⟨i, hi⟩)
        (hcone_mem (-x) fun i hi ↦ by
          have hxi : i.1 x = 0 := congrFun hx ⟨i, hi⟩; rw [map_neg, hxi, neg_zero]))
  exact pr_con_cl_interior_empty_aux K hG A B s hε hball

end LocallyConvexTopology

end Papers.arxiv_2601_07517
