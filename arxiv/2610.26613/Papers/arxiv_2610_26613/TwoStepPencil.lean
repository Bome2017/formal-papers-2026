module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "The two-step spectral
   locus of the octonionic structure operator", arXiv:2610.26613,
   https://arxiv.org/abs/2610.26613v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2610_26613.Invariants
public import Papers.arxiv_2610_26613.StructureOperator

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Algebra.CayleyDickson.Artin

/-!
# Adapted Frame, Two-Step Reduction, Sign Twist, and Halves Decomposition

Frame splittings, projections $\Pi_\pm$, involution $\sigma = 1 - 2\Pi_{\hat{B}}$, Gram--Schmidt
frames, reduction to $P_{\mathbf{a}}$, invariants, $O(2)$ conjugation and surjectivity of
$\Gamma \to O(2)$, realizability, sign twist, and halves decomposition, under standard Lean axioms.
Source: `sections/03-two-step-pencil.tex` (`arXiv:2610.26613v1`),
Section 3.1 (`eq:frame-splittings`–`eq:pair-halves`). Source discrepancies: None.
-/

public section
open scoped InnerProductSpace Matrix Quaternion TensorProduct
open TauCeti DivisionOctonionReal
namespace Papers.arxiv_2610_26613
local notation "𝕆" => DivisionOctonionReal
local notation "Im𝕆" => Subtype (fun x : 𝕆 ↦ x ∈ (CayleyDickson.imaginary ℝ : Submodule ℝ 𝕆))

private lemma pair_fields {u v : 𝕆} (h : IsOrthonormalImagPair u v) :
    u ∈ CayleyDickson.imaginary ℝ ∧ v ∈ CayleyDickson.imaginary ℝ ∧
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 := (isOrthonormalImagPair_def u v).mp h
private lemma pair_inners {u v : 𝕆} (h : IsOrthonormalImagPair u v) :
    ⟪u, u⟫_ℝ = 1 ∧ ⟪v, v⟫_ℝ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧ ⟪v, u⟫_ℝ = 0 := by
  obtain ⟨_, _, hnu, hnv, huv⟩ := pair_fields h
  exact ⟨by rw [real_inner_self_eq_norm_sq, hnu, one_pow],
    by rw [real_inner_self_eq_norm_sq, hnv, one_pow], huv, by rw [real_inner_comm, huv]⟩
private lemma mem_orth_span_iff {s : Set 𝕆} {ξ : 𝕆} :
    ξ ∈ (Submodule.span ℝ s)ᗮ ↔ ∀ x ∈ s, ⟪x, ξ⟫_ℝ = 0 := by
  rw [Submodule.mem_orthogonal]; exact ⟨fun h x hx ↦ h x (Submodule.subset_span hx), fun h _ hx ↦
    Submodule.span_induction (p := fun z _ ↦ ⟪z, ξ⟫_ℝ = 0) h (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [inner_add_left, ha, hb, add_zero]) (fun _ _ _ ha ↦ by
        rw [real_inner_smul_left, ha, mul_zero]) hx⟩

/-! ### Frame splittings, orthogonal projections, involution $\sigma$, and halves -/

section FrameSubspaces
variable (u v : 𝕆)
/-- Associative quaternion subalgebra $\mathbb{H} = \mathrm{span}_{\mathbb{R}}\{1, u, v, uv\}$. -/
def quatH : Submodule ℝ 𝕆 := quatSubspace u v
/-- Defining formula for `quatH`. -/
theorem quatH_def : quatH u v = quatSubspace u v := (rfl)
/-- Imaginary part $\hat{A} = \mathrm{span}_{\mathbb{R}}\{u, v, uv\} = \mathrm{Im}\,\mathbb{H}$. -/
def hatA : Submodule ℝ 𝕆 := Submodule.span ℝ ({u, v, u * v} : Set 𝕆)
/-- Defining formula for `hatA`. -/
theorem hatA_def : hatA u v = Submodule.span ℝ ({u, v, u * v} : Set 𝕆) := (rfl)
/-- Orthogonal complement $\hat{B} = \mathbb{H}^\perp$ in $\mathbb{O}$. -/
noncomputable def hatB : Submodule ℝ 𝕆 := (quatH u v)ᗮ
/-- Defining formula for `hatB`. -/
theorem hatB_def : hatB u v = (quatH u v)ᗮ := (rfl)
/-- Membership criterion in $\hat{B} = \mathbb{H}^\perp$. -/
@[simp, grind =] theorem mem_hatB_iff {u v ξ : 𝕆} : ξ ∈ hatB u v ↔
    ξ ∈ CayleyDickson.imaginary ℝ ∧ ⟪u, ξ⟫_ℝ = 0 ∧ ⟪v, ξ⟫_ℝ = 0 ∧ ⟪u * v, ξ⟫_ℝ = 0 :=
  mem_quatSubspace_orthogonal_iff
/-- `hatB u v` consists of purely imaginary octonions. -/
theorem hatB_le_imaginary : hatB u v ≤ CayleyDickson.imaginary ℝ := fun _ h ↦ (mem_hatB_iff.mp h).1
/-- Orthogonal decomposition $\mathbb{O} = \mathbb{H} \oplus \hat{B}$. -/
theorem isCompl_quatH_hatB : IsCompl (quatH u v) (hatB u v) :=
  hatB_def u v ▸ Submodule.isCompl_orthogonal (K := quatH u v)
/-- `quatH u v` equals the linear span of $\{1, u, v, uv\}$. -/
theorem quatH_eq_span : quatH u v = Submodule.span ℝ ({1, u, v, u * v} : Set 𝕆) := by
  have horth : (quatH u v)ᗮ = (Submodule.span ℝ ({1, u, v, u * v} : Set 𝕆))ᗮ := by
    ext ξ; rw [← hatB_def, mem_hatB_iff, mem_orth_span_iff]; simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, mem_imaginary_iff_inner_one,
      real_inner_comm ξ (1 : 𝕆)]
  simpa only [Submodule.orthogonal_orthogonal] using congrArg (fun K : Submodule ℝ 𝕆 ↦ Kᗮ) horth
/-- Orthogonal projection $\Pi_{\mathbb{H}}$ of $\mathbb{O}$ onto $\mathbb{H}$. -/
noncomputable def projHatH : 𝕆 →ₗ[ℝ] 𝕆 := (quatH u v).starProjection.toLinearMap
/-- Defining formula for `projHatH`. -/
theorem projHatH_def : projHatH u v = (quatH u v).starProjection.toLinearMap := (rfl)
/-- Orthogonal projection $\Pi_{\hat{B}}$ of $\mathbb{O}$ onto $\hat{B} = \mathbb{H}^\perp$. -/
noncomputable def projHatB : 𝕆 →ₗ[ℝ] 𝕆 := (hatB u v).starProjection.toLinearMap
/-- Defining formula for `projHatB`. -/
theorem projHatB_def : projHatB u v = (hatB u v).starProjection.toLinearMap := (rfl)
/-- Involution $\sigma = 1 - 2\Pi_{\hat{B}}$ ($+1$ on $\mathbb{H}$, $-1$ on $\hat{B}$). -/
noncomputable def frameSigma : 𝕆 →ₗ[ℝ] 𝕆 := LinearMap.id - (2 : ℝ) • projHatB u v
/-- Defining formula for `frameSigma`. -/
theorem frameSigma_def : frameSigma u v = LinearMap.id - (2 : ℝ) • projHatB u v := (rfl)
/-- Complementary projection identity $\Pi_{\mathbb{H}} + \Pi_{\hat{B}} = I$. -/
@[simp, grind =] theorem projHatH_add_projHatB : projHatH u v + projHatB u v = LinearMap.id :=
  LinearMap.ext fun p ↦ Submodule.starProjection_add_starProjection_orthogonal (K := quatH u v) p
private lemma frameSigma_eq_sub : frameSigma u v = projHatH u v - projHatB u v := by
  rw [frameSigma_def, ← projHatH_add_projHatB u v]; module
/-- `frameSigma` acts as $+1$ on `quatH u v`. -/
theorem frameSigma_of_mem_quatH {u v p : 𝕆} (hp : p ∈ quatH u v) : frameSigma u v p = p := by
  rw [frameSigma_def]; simp [projHatB_def, hatB_def,
    Submodule.starProjection_orthogonal_apply_eq_zero hp]
/-- `frameSigma` acts as $-1$ on `hatB u v`. -/
theorem frameSigma_of_mem_hatB {u v p : 𝕆} (hp : p ∈ hatB u v) : frameSigma u v p = -p := by
  rw [frameSigma_def]; simp [projHatB_def, Submodule.starProjection_eq_self_iff.mpr hp]; module
/-- Involution property $\sigma^2 = I$. -/
@[simp, grind =] theorem frameSigma_comp_self : frameSigma u v ∘ₗ frameSigma u v = LinearMap.id :=
  LinearMap.ext fun p ↦ by
    have hB : projHatB u v (projHatB u v p) = projHatB u v p :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ p)
    simp only [LinearMap.comp_apply, frameSigma_def, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply, map_sub, map_smul, hB]; module
/-- `frameSigma` preserves the real inner product on $\mathbb{O}$. -/
theorem inner_frameSigma (p q : 𝕆) : ⟪frameSigma u v p, frameSigma u v q⟫_ℝ = ⟪p, q⟫_ℝ := by
  have hsym : (frameSigma u v).IsSymmetric := frameSigma_eq_sub u v ▸
    (quatH u v).starProjection_isSymmetric.sub (hatB u v).starProjection_isSymmetric
  rw [hsym, ← LinearMap.comp_apply, frameSigma_comp_self, LinearMap.id_apply]
/-- `frameSigma` is an isometry of $\mathbb{O}$. -/
theorem norm_frameSigma (p : 𝕆) : ‖frameSigma u v p‖ = ‖p‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_frameSigma]
/-- Forward frame quaternion $\hat{q} = a_0 + a_1 u + a_2 v + a_3 uv \in \mathbb{H}$. -/
def qHatOct (a : Fin 4 → ℝ) : 𝕆 := a 0 • (1 : 𝕆) + a 1 • u + a 2 • v + a 3 • (u * v)
/-- Defining formula for `qHatOct`. -/
theorem qHatOct_def (a : Fin 4 → ℝ) :
    qHatOct u v a = a 0 • (1 : 𝕆) + a 1 • u + a 2 • v + a 3 • (u * v) := (rfl)
/-- Reversed frame quaternion $\check{q} = a_0 + a_1 u + a_2 v - a_3 uv \in \mathbb{H}$. -/
def qCheckOct (a : Fin 4 → ℝ) : 𝕆 := a 0 • (1 : 𝕆) + a 1 • u + a 2 • v - a 3 • (u * v)
/-- Defining formula for `qCheckOct`. -/
theorem qCheckOct_def (a : Fin 4 → ℝ) :
    qCheckOct u v a = a 0 • (1 : 𝕆) + a 1 • u + a 2 • v - a 3 • (u * v) := (rfl)
end FrameSubspaces
section FrameDims
variable {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
include huv
/-- Real dimension $\dim_{\mathbb{R}} \mathbb{H} = 4$. -/
theorem finrank_quatH : Module.finrank ℝ (quatH u v) = 4 := finrank_quatSubspace huv
/-- Real dimension $\dim_{\mathbb{R}} \hat{B} = 4$. -/
theorem finrank_hatB : Module.finrank ℝ (hatB u v) = 4 := by
  have h := Submodule.finrank_add_finrank_orthogonal (quatH u v)
  rw [finrank_quatH huv, finrank_eq_eight] at h; rw [hatB_def]; omega
private lemma exists_quatEmbed_of_mem_quatH {p : 𝕆} (hp : p ∈ quatH u v) :
    ∃ q : ℍ[ℝ], quatEmbed huv q = p := by
  have hle : quatH u v ≤ LinearMap.range (quatLinearIsometry huv).toLinearMap := by
    rw [quatH_eq_span, Submodule.span_le]; rintro x (rfl | rfl | rfl | rfl)
    exacts [⟨1, by simp [quatEmbed_apply]⟩, ⟨qi, by simp [quatEmbed_apply, qi_def]⟩,
      ⟨qj, by simp [quatEmbed_apply, qj_def]⟩, ⟨qk, by simp [quatEmbed_apply, qk_def]⟩]
  obtain ⟨q, hq⟩ := hle hp
  exact ⟨q, (quatLinearIsometry_apply huv q).symm.trans hq⟩
private lemma hatA_le_imaginary : hatA u v ≤ CayleyDickson.imaginary ℝ := by
  obtain ⟨hu, hv, _, _, hinner⟩ := pair_fields huv; rw [hatA_def, Submodule.span_le]
  rintro x (rfl | rfl | rfl); exacts [hu, hv, mul_mem_imaginary_of_inner_eq_zero hu hv hinner]
/-- $\hat{A} = \mathbb{H} \cap \mathrm{Im}\,\mathbb{O}$. -/
theorem hatA_eq_quatH_inf_imaginary : hatA u v = quatH u v ⊓ CayleyDickson.imaginary ℝ := by
  refine le_antisymm (le_inf ?_ (hatA_le_imaginary huv)) fun p ⟨hpH, hpIm⟩ ↦ ?_
  · rw [hatA_def, quatH_eq_span]
    exact Submodule.span_mono fun _ h ↦ by simp_all
  obtain ⟨q, rfl⟩ := exists_quatEmbed_of_mem_quatH huv hpH
  have h1 : ⟪quatEmbed huv q, quatEmbed huv 1⟫_ℝ = 0 :=
    (map_one (quatEmbed huv)).symm ▸ mem_imaginary_iff_inner_one.mp hpIm
  rw [quatEmbed_inner, Quaternion.inner_def] at h1
  rw [quatEmbed_apply, show q.re = 0 by simpa using h1, zero_smul, zero_add, hatA_def]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
/-- Real dimension $\dim_{\mathbb{R}} \hat{A} = 3$. -/
theorem finrank_hatA : Module.finrank ℝ (hatA u v) = 3 := by
  have hsup : Submodule.span ℝ {(1 : 𝕆)} ⊔ hatA u v = quatH u v := by
    rw [hatA_def, quatH_eq_span, ← Submodule.span_union, Set.singleton_union]
  have hinf : Submodule.span ℝ {(1 : 𝕆)} ⊓ hatA u v = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x ⟨h1, hA⟩ ↦ by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp h1
      have hr : r = 0 := by
        simpa [octRe_smul, octRe_one] using octRe_eq_zero_iff.mpr (hatA_le_imaginary huv hA)
      simp [hr]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {(1 : 𝕆)}) (hatA u v)
  rw [hsup, hinf, finrank_quatH huv, finrank_bot, finrank_span_singleton one_ne_zero] at h; omega
/-- `qHatOct u v a` is the image of `qHatQuat a` under `quatEmbed huv`. -/
theorem qHatOct_eq_quatEmbed (a : Fin 4 → ℝ) : qHatOct u v a = quatEmbed huv (qHatQuat a) := by
  rw [qHatOct_def, quatEmbed_apply, qHatQuat_def]
/-- `qCheckOct u v a` is the image of `qCheckQuat a` under `quatEmbed huv`. -/
theorem qCheckOct_eq_quatEmbed (a : Fin 4 → ℝ) : qCheckOct u v a = quatEmbed huv (qCheckQuat a) :=
  by rw [qCheckOct_def, quatEmbed_apply, qCheckQuat_def]; simp [sub_eq_add_neg]
end FrameDims
section SubAB
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆)
/-- Subspace $A \subset V$ corresponding to $\hat{A} = \mathrm{Im}\,\mathbb{H}$ under $\iota$. -/
def subA (u v : 𝕆) : Submodule ℝ V :=
  (hatA u v).comap ((CayleyDickson.imaginary ℝ).subtype.comp ι.toLinearMap)
/-- Defining formula for `subA`. -/
theorem subA_def (u v : 𝕆) :
    subA ι u v = (hatA u v).comap ((CayleyDickson.imaginary ℝ).subtype.comp ι.toLinearMap) := (rfl)
/-- Membership criterion in `subA`. -/
@[simp, grind =] theorem mem_subA_iff {u v : 𝕆} {x : V} : x ∈ subA ι u v ↔ (ι x).1 ∈ hatA u v :=
  Iff.rfl
/-- Subspace $B \subset V$ corresponding to $\hat{B} = \mathbb{H}^\perp$ under $\iota$. -/
noncomputable def subB (u v : 𝕆) : Submodule ℝ V :=
  (hatB u v).comap ((CayleyDickson.imaginary ℝ).subtype.comp ι.toLinearMap)
/-- Defining formula for `subB`. -/
theorem subB_def (u v : 𝕆) :
    subB ι u v = (hatB u v).comap ((CayleyDickson.imaginary ℝ).subtype.comp ι.toLinearMap) := (rfl)
/-- Membership criterion in `subB`. -/
@[simp, grind =] theorem mem_subB_iff {u v : 𝕆} {x : V} : x ∈ subB ι u v ↔ (ι x).1 ∈ hatB u v :=
  Iff.rfl
/-- Orthogonality $B = A^\perp$ in $V$. -/
theorem subB_eq_orthogonal_subA {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    subB ι u v = (subA ι u v)ᗮ := by
  obtain ⟨hu, hv, _, _, hinner⟩ := pair_fields huv
  ext x; rw [mem_subB_iff, mem_hatB_iff, Submodule.mem_orthogonal]
  refine ⟨fun ⟨_, hux, hvx, hwx⟩ y hy ↦ ?_, fun h ↦ ?_⟩
  · rw [← ι.inner_map_map y x]
    exact mem_orth_span_iff.mpr (by rintro z (rfl | rfl | rfl) <;> assumption) _ hy
  have hm (z : 𝕆) (hzI : z ∈ CayleyDickson.imaginary ℝ) (hzA : z ∈ hatA u v) : ⟪z, (ι x).1⟫_ℝ = 0 :=
    by simpa [← ι.inner_map_map] using h (ι.symm ⟨z, hzI⟩) (by simp [hzA])
  refine ⟨(ι x).2, hm u hu ?_, hm v hv ?_,
    hm _ (mul_mem_imaginary_of_inner_eq_zero hu hv hinner) ?_⟩ <;>
    exact Submodule.subset_span (by simp)
/-- Orthogonal direct sum splitting $V = A \oplus B$. -/
theorem isCompl_subA_subB {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    IsCompl (subA ι u v) (subB ι u v) := by
  have := finiteDimensional_of_iso ι; rw [subB_eq_orthogonal_subA ι huv]
  exact Submodule.isCompl_orthogonal (K := subA ι u v)
/-- Real dimension $\dim_{\mathbb{R}} A = 3$. -/
theorem finrank_subA {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    Module.finrank ℝ (subA ι u v) = 3 :=
  (({ toFun := fun x ↦ ⟨(ι x.1).1, x.2⟩, map_add' := fun _ _ ↦ Subtype.ext (by simp),
      map_smul' := fun _ _ ↦ Subtype.ext (by simp),
      invFun := fun y ↦ ⟨ι.symm ⟨y.1, hatA_le_imaginary huv y.2⟩, by simp [y.2]⟩,
      left_inv := fun _ ↦ Subtype.ext (by simp),
      right_inv := fun _ ↦ Subtype.ext (by simp) } : subA ι u v ≃ₗ[ℝ] hatA u v)).finrank_eq.trans
    (finrank_hatA huv)
/-- Real dimension $\dim_{\mathbb{R}} B = 4$. -/
theorem finrank_subB {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    Module.finrank ℝ (subB ι u v) = 4 := by
  have := finiteDimensional_of_iso ι; have h := Submodule.finrank_add_finrank_orthogonal
    (subA ι u v); rw [← subB_eq_orthogonal_subA ι huv, finrank_subA ι huv, finrank_eq_seven ι] at h
  omega
end SubAB
section HalvesDefs
variable (V : Type*) [AddCommGroup V] [Module ℝ V] (u v : 𝕆)
local notation "W" => 𝕆 ⊗[ℝ] V
/-- Plus half $W_+ = \mathbb{H} \otimes_{\mathbb{R}} V \subset W$. -/
noncomputable def halfPlus : Submodule ℝ W := LinearMap.range ((quatH u v).subtype.rTensor V)
/-- Defining formula for `halfPlus`. -/
theorem halfPlus_def : halfPlus V u v = LinearMap.range ((quatH u v).subtype.rTensor V) := (rfl)
/-- Minus half $W_- = \hat{B} \otimes_{\mathbb{R}} V \subset W$. -/
noncomputable def halfMinus : Submodule ℝ W := LinearMap.range ((hatB u v).subtype.rTensor V)
/-- Defining formula for `halfMinus`. -/
theorem halfMinus_def : halfMinus V u v = LinearMap.range ((hatB u v).subtype.rTensor V) := (rfl)
/-- Projection $\Pi_+ = \Pi_{\mathbb{H}} \otimes 1$ onto $W_+$. -/
noncomputable def projPlus : Module.End ℝ W := (projHatH u v).rTensor V
/-- Defining formula for `projPlus`. -/
theorem projPlus_def : projPlus V u v = (projHatH u v).rTensor V := (rfl)
/-- Projection $\Pi_- = \Pi_{\hat{B}} \otimes 1$ onto $W_-$. -/
noncomputable def projMinus : Module.End ℝ W := (projHatB u v).rTensor V
/-- Defining formula for `projMinus`. -/
theorem projMinus_def : projMinus V u v = (projHatB u v).rTensor V := (rfl)
end HalvesDefs

section HalvesAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (u v : 𝕆)
local notation "W" => 𝕆 ⊗[ℝ] V
private lemma starProj_rTensor_idem (K : Submodule ℝ 𝕆) :
    K.starProjection.toLinearMap.rTensor V ∘ₗ K.starProjection.toLinearMap.rTensor V =
      K.starProjection.toLinearMap.rTensor V := TensorProduct.ext' fun p _ ↦ by
  simp [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K p)]
private lemma starProj_orth_rTensor (K : Submodule ℝ 𝕆) :
    Kᗮ.starProjection.toLinearMap.rTensor V ∘ₗ K.starProjection.toLinearMap.rTensor V = 0 :=
  TensorProduct.ext' fun p _ ↦ by
    simp [Submodule.starProjection_orthogonal_apply_eq_zero
      (Submodule.starProjection_apply_mem K p)]
private lemma range_starProj_rTensor (K : Submodule ℝ 𝕆) :
    LinearMap.range (K.starProjection.toLinearMap.rTensor V) =
      LinearMap.range (K.subtype.rTensor V) := le_antisymm
  (by rw [show K.starProjection.toLinearMap = K.subtype ∘ₗ K.orthogonalProjectionOnto.toLinearMap
        from rfl, LinearMap.rTensor_comp]; exact LinearMap.range_comp_le_range _ _)
  (by rintro _ ⟨w, rfl⟩; refine ⟨(K.subtype.rTensor V) w, ?_⟩
      induction w using TensorProduct.inductionOn with
      | tmul p x => exact congrArg (· ⊗ₜ[ℝ] x) (Submodule.starProjection_eq_self_iff.mpr p.2)
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂])
private lemma proj_of_mem_self {P : Module.End ℝ W} {w : W} (hw : w ∈ LinearMap.range P)
    (hP : P ∘ₗ P = P) : P w = w := let ⟨y, hy⟩ := hw; hy ▸ LinearMap.congr_fun hP y
private lemma proj_of_mem_zero {P Q : Module.End ℝ W} {w : W} (hw : w ∈ LinearMap.range Q)
    (hPQ : P ∘ₗ Q = 0) : P w = 0 := let ⟨y, hy⟩ := hw; hy ▸ LinearMap.congr_fun hPQ y
/-- Action of $\Pi_+$ on pure tensors. -/
@[simp, grind =] theorem projPlus_tmul (p : 𝕆) (x : V) :
    projPlus V u v (p ⊗ₜ[ℝ] x) = projHatH u v p ⊗ₜ[ℝ] x := (rfl)
/-- Action of $\Pi_-$ on pure tensors. -/
@[simp, grind =] theorem projMinus_tmul (p : 𝕆) (x : V) :
    projMinus V u v (p ⊗ₜ[ℝ] x) = projHatB u v p ⊗ₜ[ℝ] x := (rfl)
/-- Complementary projection identity $\Pi_+ + \Pi_- = I$ on $W$. -/
@[simp, grind =] theorem projPlus_add_projMinus :
    projPlus V u v + projMinus V u v = LinearMap.id := TensorProduct.ext' fun p x ↦ by
  have hp := LinearMap.congr_fun (projHatH_add_projHatB u v) p
  change projHatH u v p + projHatB u v p = p at hp; simp [← TensorProduct.add_tmul, hp]
/-- Idempotence $\Pi_+^2 = \Pi_+$. -/
@[simp, grind =] theorem projPlus_comp_projPlus :
    projPlus V u v ∘ₗ projPlus V u v = projPlus V u v := starProj_rTensor_idem (quatH u v)
/-- Idempotence $\Pi_-^2 = \Pi_-$. -/
@[simp, grind =] theorem projMinus_comp_projMinus :
    projMinus V u v ∘ₗ projMinus V u v = projMinus V u v := starProj_rTensor_idem (hatB u v)
/-- Orthogonality $\Pi_+ \Pi_- = 0$. -/
@[simp, grind =] theorem projPlus_comp_projMinus : projPlus V u v ∘ₗ projMinus V u v = 0 := by
  rw [projPlus_def, projMinus_def, projHatH_def, projHatB_def,
    ← Submodule.orthogonal_orthogonal (quatH u v), ← hatB_def]
  exact starProj_orth_rTensor (hatB u v)
/-- Orthogonality $\Pi_- \Pi_+ = 0$. -/
@[simp, grind =] theorem projMinus_comp_projPlus : projMinus V u v ∘ₗ projPlus V u v = 0 :=
  starProj_orth_rTensor (quatH u v)
/-- Range of `projPlus V u v` equals `halfPlus V u v`. -/
theorem range_projPlus : LinearMap.range (projPlus V u v) = halfPlus V u v :=
  range_starProj_rTensor (quatH u v)
/-- Range of `projMinus V u v` equals `halfMinus V u v`. -/
theorem range_projMinus : LinearMap.range (projMinus V u v) = halfMinus V u v :=
  range_starProj_rTensor (hatB u v)
/-- Direct sum decomposition $W = W_+ \oplus W_-$. -/
theorem isCompl_halfPlus_halfMinus : IsCompl (halfPlus V u v) (halfMinus V u v) :=
  ⟨Submodule.disjoint_def.mpr fun _ hp hm ↦
      (proj_of_mem_self (range_projPlus (V := V) u v ▸ hp) (projPlus_comp_projPlus u v)).symm.trans
        (proj_of_mem_zero (range_projMinus (V := V) u v ▸ hm) (projPlus_comp_projMinus u v)),
    codisjoint_iff.mpr <| eq_top_iff.mpr fun w _ ↦ by
      have hw : projPlus V u v w + projMinus V u v w = w :=
        LinearMap.congr_fun (projPlus_add_projMinus (V := V) u v) w
      exact hw ▸ Submodule.add_mem_sup
        (range_projPlus (V := V) u v ▸ LinearMap.mem_range_self _ w)
        (range_projMinus (V := V) u v ▸ LinearMap.mem_range_self _ w)⟩
end HalvesAlgebra

section HalvesInner
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "W" => 𝕆 ⊗[ℝ] V
private lemma rTensor_isSymmetric {T : 𝕆 →ₗ[ℝ] 𝕆} (hT : T.IsSymmetric) :
    (T.rTensor V).IsSymmetric := fun w w' ↦ by
  induction w using TensorProduct.inductionOn with
  | tmul p x => induction w' using TensorProduct.inductionOn with
    | tmul q y => simp only [LinearMap.rTensor_tmul, TensorProduct.inner_tmul, hT p q]
    | add _ _ h₁ h₂ => rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
  | add _ _ h₁ h₂ => rw [map_add, inner_add_left, inner_add_left, h₁, h₂]
private lemma finrank_range_rTensor_subtype (ι : V ≃ₗᵢ[ℝ] Im𝕆) (K : Submodule ℝ 𝕆) :
    Module.finrank ℝ (LinearMap.range (K.subtype.rTensor V)) = Module.finrank ℝ K * 7 := by
  have := finiteDimensional_of_iso ι
  refine (LinearMap.finrank_range_of_inj <| Function.LeftInverse.injective
    (g := K.orthogonalProjectionOnto.toLinearMap.rTensor V) fun w ↦ ?_).trans
    (by rw [Module.finrank_tensorProduct, finrank_eq_seven ι])
  induction w using TensorProduct.inductionOn with
  | tmul p x =>
      exact congrArg (· ⊗ₜ[ℝ] x) (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self p)
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
private lemma eq_starProj_of_compl [FiniteDimensional ℝ V] {P Q : Module.End ℝ W}
    {S T : Submodule ℝ W} (hP : LinearMap.range P = S) (hQ : LinearMap.range Q = T)
    (hadd : P + Q = LinearMap.id) (horth : T = Sᗮ) : P = S.starProjection.toLinearMap :=
  LinearMap.ext fun w ↦ (Submodule.eq_starProjection_of_mem_orthogonal
    (hP ▸ LinearMap.mem_range_self _ w) (horth ▸ hQ ▸ by
      rw [show w - P w = Q w from sub_eq_of_eq_add' (LinearMap.congr_fun hadd w).symm]
      exact LinearMap.mem_range_self _ w)).symm
/-- Self-adjointness of `projPlus V u v`. -/
theorem projPlus_isSymmetric (u v : 𝕆) : (projPlus V u v).IsSymmetric :=
  rTensor_isSymmetric (quatH u v).starProjection_isSymmetric
/-- Self-adjointness of `projMinus V u v`. -/
theorem projMinus_isSymmetric (u v : 𝕆) : (projMinus V u v).IsSymmetric :=
  rTensor_isSymmetric (hatB u v).starProjection_isSymmetric
/-- Orthogonality $W_- = W_+^\perp$ in $W$. -/
theorem halfMinus_eq_orthogonal_halfPlus (u v : 𝕆) : halfMinus V u v = (halfPlus V u v)ᗮ := by
  ext w; rw [Submodule.mem_orthogonal]
  refine ⟨fun hw w' hw' ↦ by
    have h1 := proj_of_mem_self (range_projPlus (V := V) u v ▸ hw') (projPlus_comp_projPlus u v)
    have h2 := proj_of_mem_zero (range_projMinus (V := V) u v ▸ hw) (projPlus_comp_projMinus u v)
    rw [← h1, projPlus_isSymmetric, h2, inner_zero_right], fun hw ↦ ?_⟩
  have hp0 : projPlus V u v w = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), projPlus_isSymmetric, ← LinearMap.comp_apply,
      projPlus_comp_projPlus, real_inner_comm]
    exact hw _ (range_projPlus (V := V) u v ▸ LinearMap.mem_range_self _ w)
  have hsum := LinearMap.congr_fun (projPlus_add_projMinus (V := V) u v) w
  simp only [LinearMap.add_apply, LinearMap.id_apply, hp0, zero_add] at hsum
  exact hsum ▸ range_projMinus (V := V) u v ▸ LinearMap.mem_range_self _ w
/-- `projPlus` coincides with the orthogonal projection onto $W_+$. -/
theorem projPlus_eq_starProjection [FiniteDimensional ℝ V] (u v : 𝕆) :
    projPlus V u v = (halfPlus V u v).starProjection.toLinearMap :=
  eq_starProj_of_compl (range_projPlus u v) (range_projMinus u v) (projPlus_add_projMinus u v)
    (halfMinus_eq_orthogonal_halfPlus u v)
/-- `projMinus` coincides with the orthogonal projection onto $W_-$. -/
theorem projMinus_eq_starProjection [FiniteDimensional ℝ V] (u v : 𝕆) :
    projMinus V u v = (halfMinus V u v).starProjection.toLinearMap :=
  eq_starProj_of_compl (range_projMinus u v) (range_projPlus u v)
    (add_comm (projPlus V u v) (projMinus V u v) ▸ projPlus_add_projMinus u v)
    (by rw [halfMinus_eq_orthogonal_halfPlus, Submodule.orthogonal_orthogonal])
/-- Real dimension $\dim_{\mathbb{R}} W_+ = 28$. -/
theorem finrank_halfPlus (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    Module.finrank ℝ (halfPlus V u v) = 28 := by
  rw [halfPlus_def, finrank_range_rTensor_subtype ι, finrank_quatH huv]
/-- Real dimension $\dim_{\mathbb{R}} W_- = 28$. -/
theorem finrank_halfMinus (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    Module.finrank ℝ (halfMinus V u v) = 28 := by
  rw [halfMinus_def, finrank_range_rTensor_subtype ι, finrank_hatB huv]
end HalvesInner

/-! ### Gram--Schmidt adapted frame, general reduction, invariants, and conjugation -/
private lemma unit_scale {x : 𝕆} (hx : x ∈ CayleyDickson.imaginary ℝ) (h0 : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ CayleyDickson.imaginary ℝ ∧ ‖‖x‖⁻¹ • x‖ = 1 ∧ x = ‖x‖ • (‖x‖⁻¹ • x) :=
  ⟨Submodule.smul_mem _ _ hx, by rw [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (norm_pos_iff.mpr h0), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)],
    by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]⟩
/-- Gram--Schmidt existence of an orthonormal imaginary frame adapted to $(\lambda_1,\lambda_2)$. -/
theorem exists_adapted_frame (lam₁ lam₂ : 𝕆) :
    ∃ (u v : 𝕆) (μ₁ Q₁ μ₂ α β : ℝ), IsOrthonormalImagPair u v ∧
      lam₁ = μ₁ • (1 : 𝕆) + Q₁ • u ∧ lam₂ = μ₂ • (1 : 𝕆) + α • u + β • v := by
  obtain ⟨u, Q₁, hu, hnu, hQ₁⟩ : ∃ (u : 𝕆) (Q₁ : ℝ),
      u ∈ CayleyDickson.imaginary ℝ ∧ ‖u‖ = 1 ∧ octIm lam₁ = Q₁ • u := by
    by_cases h0 : octIm lam₁ = 0
    · obtain ⟨hI, _, hnI, _⟩ := pair_fields isCayleyDicksonTriple_std.isOrthonormalImagPair
      exact ⟨stdI, 0, hI, hnI, by simp [h0]⟩
    · exact ⟨_, _, unit_scale (octIm_mem_imaginary lam₁) h0⟩
  let α := ⟪octIm lam₂, u⟫_ℝ; let w := octIm lam₂ - α • u
  have huw : ⟪u, w⟫_ℝ = 0 := by
    simp [w, α, inner_sub_right, real_inner_smul_right, hnu, real_inner_comm u (octIm lam₂)]
  obtain ⟨v, β, huv, hβ⟩ : ∃ (v : 𝕆) (β : ℝ), IsOrthonormalImagPair u v ∧ w = β • v := by
    by_cases hw0 : w = 0
    · exact let ⟨v, huv⟩ := exists_orthonormal_pair_of_unit_imaginary hu hnu
        ⟨v, 0, huv, by simp [hw0]⟩
    · obtain ⟨h1, h2, h3⟩ := unit_scale (Submodule.sub_mem _ (octIm_mem_imaginary lam₂)
        (Submodule.smul_mem _ α hu)) hw0
      exact ⟨_, _, (isOrthonormalImagPair_def _ _).mpr
        ⟨hu, h1, hnu, h2, by rw [real_inner_smul_right, huw, mul_zero]⟩, h3⟩
  exact ⟨u, v, octRe lam₁, Q₁, octRe lam₂, α, β, huv, hQ₁ ▸ eq_octRe_add_octIm lam₁, by
    rw [← hβ, add_assoc, show α • u + w = octIm lam₂ by simp [w]]; exact eq_octRe_add_octIm lam₂⟩
section ReducedCoords
variable (μ₁ Q₁ μ₂ α β : ℝ)
/-- Reduced pencil coordinates $\mathbf{a} \in \mathbb{R}^4$ for an adapted pair. -/
def reducedCoords : Fin 4 → ℝ := ![μ₁ * μ₂ - Q₁ * α, Q₁ * μ₂ + μ₁ * α, μ₁ * β, Q₁ * β]
/-- Defining formula for `reducedCoords`. -/
theorem reducedCoords_def :
    reducedCoords μ₁ Q₁ μ₂ α β = ![μ₁ * μ₂ - Q₁ * α, Q₁ * μ₂ + μ₁ * α, μ₁ * β, Q₁ * β] := (rfl)
/-- Zeroth coordinate of `reducedCoords`. -/
@[simp, grind =] theorem reducedCoords_zero :
    reducedCoords μ₁ Q₁ μ₂ α β 0 = μ₁ * μ₂ - Q₁ * α := (rfl)
/-- First coordinate of `reducedCoords`. -/
@[simp, grind =] theorem reducedCoords_one :
    reducedCoords μ₁ Q₁ μ₂ α β 1 = Q₁ * μ₂ + μ₁ * α := (rfl)
/-- Second coordinate of `reducedCoords`. -/
@[simp, grind =] theorem reducedCoords_two : reducedCoords μ₁ Q₁ μ₂ α β 2 = μ₁ * β := (rfl)
/-- Third coordinate of `reducedCoords`. -/
@[simp, grind =] theorem reducedCoords_three : reducedCoords μ₁ Q₁ μ₂ α β 3 = Q₁ * β := (rfl)
/-- Complex form of `reducedCoords` (`eq:reduced-point`). -/
theorem reducedCoords_complex :
    (⟨reducedCoords μ₁ Q₁ μ₂ α β 0, reducedCoords μ₁ Q₁ μ₂ α β 1⟩ : ℂ) = ⟨μ₁, Q₁⟩ * ⟨μ₂, α⟩ ∧
      (⟨reducedCoords μ₁ Q₁ μ₂ α β 2, reducedCoords μ₁ Q₁ μ₂ α β 3⟩ : ℂ) = (β : ℂ) * ⟨μ₁, Q₁⟩ :=
  ⟨by apply Complex.ext <;> simp [add_comm], by apply Complex.ext <;> simp [mul_comm]⟩
/-- Coordinate formula $y(\mathbf{a}) = Q_1^2 \beta^2$. -/
theorem invY_reducedCoords_eq_sq : invY (reducedCoords μ₁ Q₁ μ₂ α β) = Q₁ ^ 2 * β ^ 2 := by
  rw [invY_def, reducedCoords_three, mul_pow]
end ReducedCoords
/-- Relation $x(\mathbf{a}) = N(\mathbf{a}) - a_0^2 - y(\mathbf{a})$. -/
theorem invX_eq_invN_sub_sub (a : Fin 4 → ℝ) : invX a = invN a - a 0 ^ 2 - invY a := by
  rw [invN_def]; ring

section AdaptedPair
variable {u v lam₁ lam₂ : 𝕆} {μ₁ Q₁ μ₂ α β : ℝ} (huv : IsOrthonormalImagPair u v)
  (h₁ : lam₁ = μ₁ • (1 : 𝕆) + Q₁ • u) (h₂ : lam₂ = μ₂ • (1 : 𝕆) + α • u + β • v)
include huv h₁ h₂
local notation "rc" => reducedCoords μ₁ Q₁ μ₂ α β
/-- Reduction of $(p \lambda_1) \lambda_2$ on $\mathbb{O}$ in an adapted frame. -/
theorem mul_mul_adapted_frame (p : 𝕆) :
    (p * lam₁) * lam₂ = rc 0 • p + rc 1 • (p * u) + rc 2 • (p * v) + rc 3 • ((p * u) * v) := by
  obtain ⟨hu, _, hnu, _⟩ := pair_fields huv
  have hu2 : (p * u) * u = -p := by
    rw [CayleyDickson.right_alternative, mul_self_eq_neg_one hu hnu, mul_neg_one]
  rw [h₁, h₂]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hu2, smul_neg,
    reducedCoords_zero, reducedCoords_one, reducedCoords_two, reducedCoords_three]; module
/-- Reduction of $R_{\lambda_2} R_{\lambda_1}$ on $W$ in an adapted frame. -/
theorem octRightMul_comp_adapted_frame {V : Type*} [AddCommGroup V] [Module ℝ V] :
    octRightMul V lam₂ ∘ₗ octRightMul V lam₁ = rc 0 • LinearMap.id + rc 1 • octRightMul V u +
      rc 2 • octRightMul V v + rc 3 • (octRightMul V v ∘ₗ octRightMul V u) :=
  TensorProduct.ext' fun p _ ↦ by
    rw [octRightMul_comp_tmul, mul_mul_adapted_frame huv h₁ h₂ p]
    simp [TensorProduct.add_tmul, TensorProduct.smul_tmul']
/-- Reduction $h - R_{\lambda_2} R_{\lambda_1} = P_{\mathbf{a}}$ of the two-step operator. -/
theorem twoStepOp_eq_twoStepPencil {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V ≃ₗᵢ[ℝ] Im𝕆) : twoStepOp ι lam₁ lam₂ = twoStepPencil ι u v rc := by
  rw [twoStepOp_def, twoStepPencil_def, octRightMul_comp_adapted_frame huv h₁ h₂]; abel
private lemma adapted_embed :
    lam₁ = quatEmbed huv ⟨μ₁, Q₁, 0, 0⟩ ∧ lam₂ = quatEmbed huv ⟨μ₂, α, β, 0⟩ :=
  ⟨by simp [h₁, quatEmbed_apply], by simp [h₂, quatEmbed_apply]⟩
/-- Forward frame quaternion equals the product $\hat{q} = \lambda_1 \lambda_2$. -/
theorem qHatOct_reducedCoords : qHatOct u v rc = lam₁ * lam₂ := by
  rw [qHatOct_eq_quatEmbed huv, (adapted_embed huv h₁ h₂).1, (adapted_embed huv h₁ h₂).2,
    ← map_mul]; congr 1; ext <;> simp [qHatQuat_def] <;> ring
/-- Reversed frame quaternion equals the reversed product $\check{q} = \lambda_2 \lambda_1$. -/
theorem qCheckOct_reducedCoords : qCheckOct u v rc = lam₂ * lam₁ := by
  rw [qCheckOct_eq_quatEmbed huv, (adapted_embed huv h₁ h₂).1, (adapted_embed huv h₁ h₂).2,
    ← map_mul]; congr 1; ext <;> simp [qCheckQuat_def] <;> ring
private lemma adapted_imag_props : octIm lam₁ = Q₁ • u ∧ octIm lam₂ = α • u + β • v ∧
    ⟪octIm lam₁, octIm lam₂⟫_ℝ = Q₁ * α ∧ ‖octIm lam₁‖ ^ 2 = Q₁ ^ 2 ∧
      ‖octIm lam₂‖ ^ 2 = α ^ 2 + β ^ 2 := by
  obtain ⟨hu, hv, _⟩ := pair_fields huv; obtain ⟨huu, hvv, hinner, hvu⟩ := pair_inners huv
  have hi₁ : octIm lam₁ = Q₁ • u := by rw [octIm_def, h₁]; simp [octRe_eq_zero_iff.mpr hu]
  have hi₂ : octIm lam₂ = α • u + β • v := by
    rw [octIm_def, h₂]; simp [octRe_eq_zero_iff.mpr hu, octRe_eq_zero_iff.mpr hv]; abel
  refine ⟨hi₁, hi₂, ?_⟩; rw [hi₁, hi₂, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    huu, hvv, hinner, hvu]; exact ⟨by ring, by ring, by ring⟩
/-- Intrinsic formulas $a_0 = \mathrm{Re}(\lambda_1\lambda_2) = \mu_1\mu_2 -
\langle\mathrm{Im}\,\lambda_1, \mathrm{Im}\,\lambda_2\rangle$. -/
theorem reducedCoords_zero_eq :
    rc 0 = octRe (lam₁ * lam₂) ∧ rc 0 = μ₁ * μ₂ - ⟪octIm lam₁, octIm lam₂⟫_ℝ := by
  obtain ⟨hu, hv, _, _, hinner⟩ := pair_fields huv
  refine ⟨by rw [← qHatOct_reducedCoords huv h₁ h₂, qHatOct_def]; simp [octRe_eq_zero_iff.mpr hu,
    octRe_eq_zero_iff.mpr hv, octRe_eq_zero_iff.mpr (mul_mem_imaginary_of_inner_eq_zero hu hv
      hinner)], by rw [reducedCoords_zero, (adapted_imag_props huv h₁ h₂).2.2.1]⟩
/-- Intrinsic formula $N(\mathbf{a}) = \|\lambda_1\|^2 \|\lambda_2\|^2$. -/
theorem invN_reducedCoords : invN rc = ‖lam₁‖ ^ 2 * ‖lam₂‖ ^ 2 := by
  rw [← normSq_qHatQuat, Quaternion.normSq_eq_norm_mul_self, ← sq, ← quatEmbed_norm huv,
    ← qHatOct_eq_quatEmbed huv, qHatOct_reducedCoords huv h₁ h₂, norm_mul, mul_pow]
/-- Intrinsic Gram-determinant and cross-product formulas for $y(\mathbf{a})$. -/
theorem invY_reducedCoords_intrinsic :
    invY rc = ‖octIm lam₁‖ ^ 2 * ‖octIm lam₂‖ ^ 2 - ⟪octIm lam₁, octIm lam₂⟫_ℝ ^ 2 ∧
      invY rc = ‖CayleyDickson.cross (octIm lam₁) (octIm lam₂)‖ ^ 2 := by
  obtain ⟨hu, hv, hnu, hnv, hinner⟩ := pair_fields huv
  obtain ⟨hi₁, hi₂, h12, h1, h2⟩ := adapted_imag_props huv h₁ h₂
  refine ⟨by rw [invY_reducedCoords_eq_sq, h12, h1, h2]; ring, ?_⟩
  rw [hi₁, hi₂, map_smul, LinearMap.smul_apply, map_add, map_smul, map_smul,
    CayleyDickson.cross_self u, ← CayleyDickson.mul_eq_cross_of_inner_eq_zero hu hv hinner,
    smul_zero, zero_add, smul_smul, norm_smul, norm_mul u v, hnu, hnv, mul_one, mul_one,
    Real.norm_eq_abs, sq_abs, mul_pow, invY_reducedCoords_eq_sq]
/-- Vanishing of $y(\mathbf{a})$ characterizes linear dependence of imaginary parts. -/
theorem invY_reducedCoords_eq_zero_iff :
    invY rc = 0 ↔ ¬ LinearIndependent ℝ ![octIm lam₁, octIm lam₂] := by
  obtain ⟨hi₁, hi₂, _⟩ := adapted_imag_props huv h₁ h₂
  obtain ⟨huu, hvv, hinner, hvu⟩ := pair_inners huv
  rw [invY_reducedCoords_eq_sq, mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff, hi₁, hi₂]
  refine ⟨?_, fun hndep ↦ by_contra fun hne ↦ ?_⟩
  · rintro (rfl | rfl) hli
    · simpa using hli.ne_zero (0 : Fin 2)
    · rw [zero_smul, add_zero] at hli; by_cases hQ : Q₁ = 0
      · simpa [hQ] using hli.ne_zero (0 : Fin 2)
      · exact hQ (by simpa using (Fintype.linearIndependent_iff.mp hli ![-α, Q₁] (by
          rw [Fin.sum_univ_two]; simp; module)) 1)
  · push Not at hne; refine hndep (Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_)
    rw [Fin.sum_univ_two] at hc; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have h1 : c 1 * β = 0 := by
      have h := congrArg (⟪v, ·⟫_ℝ) hc
      simp only [inner_add_right, real_inner_smul_right, hvv, hvu, inner_zero_right,
        mul_zero, mul_one, zero_add] at h
      exact h
    have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right hne.2
    have h0 : c 0 * Q₁ = 0 := by
      have h := congrArg (⟪u, ·⟫_ℝ) hc
      simp only [hc1, zero_smul, add_zero, real_inner_smul_right, huu, inner_zero_right,
        mul_one] at h
      exact h
    have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right hne.1
    fin_cases i <;> assumption
/-- When $y(\mathbf{a}) = 0$, $R_{\lambda_2} R_{\lambda_1} = R_{\lambda_1\lambda_2}$. -/
theorem octRightMul_comp_eq_octRightMul_mul_of_invY_eq_zero {V : Type*} [AddCommGroup V]
    [Module ℝ V] (hy : invY rc = 0) :
    octRightMul V lam₂ ∘ₗ octRightMul V lam₁ = octRightMul V (lam₁ * lam₂) := by
  have ha3 : rc 3 = 0 := sq_eq_zero_iff.mp (invY_def _ ▸ hy)
  rw [octRightMul_comp_adapted_frame huv h₁ h₂, ← qHatOct_reducedCoords huv h₁ h₂, qHatOct_def,
    ha3, zero_smul, add_zero, zero_smul, add_zero, octRightMul_add, octRightMul_add,
    octRightMul_real, octRightMul_smul, octRightMul_smul]
end AdaptedPair
/-- The real plane $\mathcal{E} = \mathrm{span}_{\mathbb{R}}\{u, v\} \subset \mathbb{O}$. -/
def planeE (u v : 𝕆) : Submodule ℝ 𝕆 := Submodule.span ℝ ({u, v} : Set 𝕆)
/-- Defining formula for `planeE`. -/
theorem planeE_def (u v : 𝕆) : planeE u v = Submodule.span ℝ ({u, v} : Set 𝕆) := (rfl)
private lemma map_planeE_eq_of_mem {u v : 𝕆} {g : RingAut 𝕆}
    (hu : g u ∈ planeE u v) (hv : g v ∈ planeE u v) :
    Submodule.map (toLinearIsometryEquiv g).toLinearMap (planeE u v) = planeE u v :=
  Submodule.eq_of_le_of_finrank_eq
    (by rw [Submodule.map_le_iff_le_comap, planeE_def, Submodule.span_le]
        rintro x (rfl | rfl) <;> simpa [toLinearIsometryEquiv_apply])
    (LinearEquiv.finrank_map_eq (toLinearIsometryEquiv g).toLinearEquiv (planeE u v))
/-- Plane stabilizer subgroup $\Gamma = \{g \in G_2 : g \mathcal{E} = \mathcal{E}\}$. -/
def planeStab (u v : 𝕆) : Subgroup (RingAut 𝕆) where
  carrier := {g : RingAut 𝕆 | g u ∈ planeE u v ∧ g v ∈ planeE u v}
  one_mem' := ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
  mul_mem' {g₁ g₂} h₁ h₂ :=
    let ha (x : 𝕆) (hx : x ∈ planeE u v) : g₁ x ∈ planeE u v :=
      map_planeE_eq_of_mem h₁.1 h₁.2 ▸ ⟨x, hx, toLinearIsometryEquiv_apply g₁ x⟩
    ⟨ha _ h₂.1, ha _ h₂.2⟩
  inv_mem' {g} hg :=
    let hi (x : 𝕆) (hx : x ∈ planeE u v) : g⁻¹ x ∈ planeE u v := by
      obtain ⟨y, hy, hyx⟩ := map_planeE_eq_of_mem hg.1 hg.2 ▸ hx
      have hgy : g y = x := by simpa [toLinearIsometryEquiv_apply] using hyx
      exact (show g⁻¹ x = y from hgy ▸ g.symm_apply_apply y).symm ▸ hy
    ⟨hi u (Submodule.subset_span (by simp)), hi v (Submodule.subset_span (by simp))⟩
/-- Membership criterion in the plane stabilizer $\Gamma$. -/
@[simp, grind =] theorem mem_planeStab_iff {u v : 𝕆} {g : RingAut 𝕆} :
    g ∈ planeStab u v ↔ g u ∈ planeE u v ∧ g v ∈ planeE u v := Iff.rfl
/-- Characterization $g \in \Gamma \iff g(\mathcal{E}) = \mathcal{E}$ as a set image. -/
theorem mem_planeStab_iff_image_eq {u v : 𝕆} {g : RingAut 𝕆} :
    g ∈ planeStab u v ↔ g '' (planeE u v : Set 𝕆) = (planeE u v : Set 𝕆) :=
  ⟨fun h ↦ by simpa [Submodule.map_coe, toLinearIsometryEquiv_apply] using
      congrArg (fun S : Submodule ℝ 𝕆 ↦ (S : Set 𝕆)) (map_planeE_eq_of_mem h.1 h.2),
    fun h ↦ let hm (x : 𝕆) (hx : x ∈ planeE u v) : g x ∈ planeE u v :=
        show g x ∈ (planeE u v : Set 𝕆) from h ▸ Set.mem_image_of_mem g hx
      ⟨hm u (Submodule.subset_span (by simp)), hm v (Submodule.subset_span (by simp))⟩⟩
private lemma planeE_expand {u v x : 𝕆} (huv : IsOrthonormalImagPair u v) (hx : x ∈ planeE u v) :
    x = ⟪u, x⟫_ℝ • u + ⟪v, x⟫_ℝ • v := by
  obtain ⟨huu, hvv, hinner, hvu⟩ := pair_inners huv
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
  simp only [inner_add_right, real_inner_smul_right, huu, hvv, hinner, hvu, mul_one, mul_zero,
    add_zero, zero_add]
private lemma inner_linComb {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a b c d : ℝ) :
    ⟪a • u + b • v, c • u + d • v⟫_ℝ = a * c + b * d := by
  obtain ⟨huu, hvv, hinner, hvu⟩ := pair_inners huv
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    huu, hvv, hinner, hvu]; ring
private lemma o2_col_rels (κ : Matrix.orthogonalGroup (Fin 2) ℝ) :
    κ.1 0 0 * κ.1 0 0 + κ.1 1 0 * κ.1 1 0 = 1 ∧ κ.1 0 1 * κ.1 0 1 + κ.1 1 1 * κ.1 1 1 = 1 ∧
      κ.1 0 0 * κ.1 0 1 + κ.1 1 0 * κ.1 1 1 = 0 := by
  have h i j := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (A := κ.1)).mp κ.2) i) j
  exact ⟨by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h 0 0,
    by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h 1 1,
    by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h 0 1⟩
/-- Induced orthogonal $2 \times 2$ matrix $\kappa \in O(2)$ of $g \in \Gamma$ on $\mathcal{E}$. -/
noncomputable def planeStabMat {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (g : planeStab u v) :
    Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ ⟪(![u, v] : Fin 2 → 𝕆) i, g.1 ((![u, v] : Fin 2 → 𝕆) j)⟫_ℝ, by
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j
    obtain ⟨huu, hvv, hinner, hvu⟩ := pair_inners huv
    have hid x y (hx : x ∈ planeE u v) (hy : y ∈ planeE u v) :
        ⟪u, x⟫_ℝ * ⟪u, y⟫_ℝ + ⟪v, x⟫_ℝ * ⟪v, y⟫_ℝ = ⟪x, y⟫_ℝ := by
      conv_rhs => rw [planeE_expand huv hx, planeE_expand huv hy]
      rw [inner_linComb huv]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> dsimp <;>
      simp only [hid _ _ g.2.1 g.2.1, hid _ _ g.2.1 g.2.2, hid _ _ g.2.2 g.2.1, hid _ _ g.2.2 g.2.2,
        map_inner, huu, hvv, hinner, hvu]⟩
/-- Matrix entries of `planeStabMat huv g` in the orthonormal basis $(u, v)$. -/
@[simp, grind =] theorem planeStabMat_apply {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (g : planeStab u v) (i j : Fin 2) : (planeStabMat huv g : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ⟪(![u, v] : Fin 2 → 𝕆) i, g.1 ((![u, v] : Fin 2 → 𝕆) j)⟫_ℝ := (rfl)
/-- Surjectivity of the induced map $\Gamma \to O(2)$ on an orthonormal imaginary plane. -/
theorem planeStabMat_surjective {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    Function.Surjective (planeStabMat huv) := fun κ ↦ by
  obtain ⟨hu, hv, hnu, hnv, _⟩ := pair_fields huv
  obtain ⟨_, _, hinner, hvu⟩ := pair_inners huv; obtain ⟨h00, h11, h01⟩ := o2_col_rels κ
  have hn (a b : ℝ) (hab : a * a + b * b = 1) : ‖a • u + b • v‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [← real_inner_self_eq_norm_sq, inner_linComb huv]; linarith
  have him (a b : ℝ) := Submodule.add_mem _ (Submodule.smul_mem _ a hu) (Submodule.smul_mem _ b hv)
  obtain ⟨g, hgu, hgv⟩ := exists_aut_map_orthonormal_pair huv ((isOrthonormalImagPair_def _ _).mpr
    ⟨him _ _, him _ _, hn _ _ h00, hn _ _ h11, by rw [inner_linComb huv]; linarith⟩)
  refine ⟨⟨g, by rw [mem_planeStab_iff, hgu, hgv]; exact ⟨Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩,
    Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩⟩⟩, Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
  fin_cases i <;> fin_cases j <;>
    simp [hgu, hgv, inner_add_right, real_inner_smul_right, hnu, hnv, hinner, hvu]
section O2Action
variable (κ : Matrix.orthogonalGroup (Fin 2) ℝ) (a : Fin 4 → ℝ)
/-- Action $\kappa \cdot \mathbf{a} = (a_0, \kappa(a_1, a_2)^{\mathsf{T}}, (\det \kappa) a_3)$. -/
def o2Act : Fin 4 → ℝ :=
  ![a 0, κ.1 0 0 * a 1 + κ.1 0 1 * a 2, κ.1 1 0 * a 1 + κ.1 1 1 * a 2, κ.1.det * a 3]
/-- Defining formula for `o2Act`. -/
theorem o2Act_def : o2Act κ a =
    ![a 0, κ.1 0 0 * a 1 + κ.1 0 1 * a 2, κ.1 1 0 * a 1 + κ.1 1 1 * a 2, κ.1.det * a 3] := (rfl)
/-- Zeroth coordinate of `o2Act`. -/
@[simp, grind =] theorem o2Act_zero : o2Act κ a 0 = a 0 := (rfl)
/-- First coordinate of `o2Act`. -/
@[simp, grind =] theorem o2Act_one : o2Act κ a 1 = κ.1 0 0 * a 1 + κ.1 0 1 * a 2 := (rfl)
/-- Second coordinate of `o2Act`. -/
@[simp, grind =] theorem o2Act_two : o2Act κ a 2 = κ.1 1 0 * a 1 + κ.1 1 1 * a 2 := (rfl)
/-- Third coordinate of `o2Act`. -/
@[simp, grind =] theorem o2Act_three : o2Act κ a 3 = κ.1.det * a 3 := (rfl)
end O2Action
/-- Frame conjugation $g P_{\mathbf{a}} g^{-1} = P_{\kappa \cdot \mathbf{a}}$ ($g \in \Gamma$). -/
theorem g2Act_conj_twoStepPencil {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (g : planeStab u v)
    (a : Fin 4 → ℝ) :
    (g2Act ι g.1).toLinearMap ∘ₗ twoStepPencil ι u v a ∘ₗ (g2Act ι g.1⁻¹).toLinearMap =
      twoStepPencil ι u v (o2Act (planeStabMat huv g) a) := by
  obtain ⟨hu, hv, hnu, hnv, hinner⟩ := pair_fields huv
  let κ := planeStabMat huv g; have h01 := (o2_col_rels κ).2.2
  have hgu : g.1 u = κ.1 0 0 • u + κ.1 1 0 • v := planeE_expand huv g.2.1
  have hgv : g.1 v = κ.1 0 1 • u + κ.1 1 1 • v := planeE_expand huv g.2.2
  have hanti : octRightMul V u ∘ₗ octRightMul V v = -(octRightMul V v ∘ₗ octRightMul V u) :=
    add_eq_zero_iff_eq_neg.mp <| by simpa [hinner] using octRightMul_anticomm (V := V) hu hv
  have hcomp : octRightMul V (g.1 v) ∘ₗ octRightMul V (g.1 u) =
      κ.1.det • (octRightMul V v ∘ₗ octRightMul V u) := by
    rw [hgu, hgv, Matrix.det_fin_two]; simp only [octRightMul_add, octRightMul_smul,
      LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
      octRightMul_comp_self_unit hu hnu, octRightMul_comp_self_unit hv hnv, hanti]
    rw [show (κ.1 0 0 * κ.1 1 1 - κ.1 0 1 * κ.1 1 0) • (octRightMul V v ∘ₗ octRightMul V u) =
      (-(κ.1 0 1 * κ.1 0 0 + κ.1 1 1 * κ.1 1 0)) • LinearMap.id +
      (κ.1 0 0 * κ.1 1 1 - κ.1 0 1 * κ.1 1 0) • (octRightMul V v ∘ₗ octRightMul V u) by
        rw [show -(κ.1 0 1 * κ.1 0 0 + κ.1 1 1 * κ.1 1 0) = 0 by linarith]; simp]; module
  rw [show (g2Act ι g.1).toLinearMap ∘ₗ twoStepPencil ι u v a ∘ₗ (g2Act ι g.1⁻¹).toLinearMap =
      twoStepPencil ι (g.1 u) (g.1 v) a from LinearMap.ext fun w ↦ by
        simpa [g2Act_inv] using g2Act_twoStepPencil ι g.1 u v a (g2Act ι g.1⁻¹ w),
    twoStepPencil_def, twoStepPencil_def, hcomp, hgu, hgv, o2Act_zero, o2Act_one,
    o2Act_two, o2Act_three]; simp only [octRightMul_add, octRightMul_smul]; module

/-! ### Realizability, sign-twist identity, and halves decomposition -/
/-- Surjectivity of $(\mu_1, Q_1, \mu_2, \alpha, \beta) \mapsto \mathbf{a}$ onto $\mathbb{R}^4$. -/
theorem reducedCoords_surjective : Function.Surjective
    (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ reducedCoords p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := fun a ↦ by
  let c₁ : ℂ := ⟨a 0, a 1⟩; let c₂ : ℂ := ⟨a 2, a 3⟩
  by_cases hc : c₂ = 0
  · have h2 : a 2 = 0 := congrArg Complex.re hc; have h3 : a 3 = 0 := congrArg Complex.im hc
    refine ⟨(1, 0, a 0, a 1, 0), funext fun i ↦ ?_⟩; fin_cases i <;> simp [h2, h3]
  · let q : ℂ := c₁ / c₂; have hm : c₂ * q = c₁ := mul_div_cancel₀ c₁ hc
    refine ⟨(c₂.re, c₂.im, q.re, q.im, 1), funext fun i ↦ ?_⟩
    fin_cases i
    · simpa [Complex.mul_re, c₁] using congrArg Complex.re hm
    · have := congrArg Complex.im hm; simp only [Complex.mul_im, c₁] at this
      simp; linarith
    · simp [c₂]
    · simp [c₂]
/-- Sign-twist identity $(p u) v = \sigma(p)(u v)$ for all $p \in \mathbb{O}$. -/
theorem mul_u_mul_v_eq_frameSigma {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (p : 𝕆) :
    (p * u) * v = frameSigma u v p * (u * v) := by
  have hu : quatEmbed huv qi = u := by simp [quatEmbed_apply, qi_def]
  have hv : quatEmbed huv qj = v := by simp [quatEmbed_apply, qj_def]
  have hH : (projHatH u v p * u) * v = projHatH u v p * (u * v) := by
    obtain ⟨q, hq⟩ := exists_quatEmbed_of_mem_quatH huv
      (Submodule.starProjection_apply_mem (quatH u v) p)
    have hq' : quatEmbed huv q = projHatH u v p := hq
    calc (projHatH u v p * u) * v = quatEmbed huv ((q * qi) * qj) := by simp [hq', hu, hv]
      _ = projHatH u v p * (u * v) := by rw [mul_assoc]; simp [hq', hu, hv]
  have hB : (projHatB u v p * u) * v = (-projHatB u v p) * (u * v) := by
    have h := perp_mul_quatEmbed_mul_quatEmbed huv
      (Submodule.starProjection_apply_mem (hatB u v) p) qi qj
    rw [show qj * qi = -(qi * qj) by ext <;> simp [qi_def, qj_def], map_neg, map_mul,
      hu, hv, mul_neg, ← neg_mul] at h
    exact h
  conv_lhs => rw [show p = projHatH u v p + projHatB u v p from
    (LinearMap.congr_fun (projHatH_add_projHatB u v) p).symm]
  rw [add_mul, add_mul, hH, hB, ← add_mul, frameSigma_eq_sub, LinearMap.sub_apply, sub_eq_add_neg]
/-- Associator form $[p, u, v] = 2 (\Pi_{\hat{B}} p)(u v)$ of the sign-twist identity. -/
theorem octAssociator_eq_two_smul_projHatB {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (p : 𝕆) :
    octAssociator p u v = (2 : ℝ) • (projHatB u v p * (u * v)) := by
  rw [octAssociator_def, mul_u_mul_v_eq_frameSigma huv, frameSigma_def]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, sub_mul,
    smul_mul_assoc, sub_sub_cancel]
section TensorSignTwist
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
/-- Sign-twist identity $R_v R_u = R_{uv} \circ (\sigma \otimes 1)$ on $W$. -/
theorem octRightMul_v_comp_u {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    octRightMul V v ∘ₗ octRightMul V u = octRightMul V (u * v) ∘ₗ (frameSigma u v).rTensor V :=
  TensorProduct.ext' fun p _ ↦ by
    rw [octRightMul_comp_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul, octRightMul_tmul,
      mul_u_mul_v_eq_frameSigma huv p]
private lemma pencil_right_part_eq_halves {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) : a 0 • LinearMap.id + a 1 • octRightMul V u + a 2 • octRightMul V v +
        a 3 • (octRightMul V v ∘ₗ octRightMul V u) =
      octRightMul V (qHatOct u v a) ∘ₗ projPlus V u v +
        octRightMul V (qCheckOct u v a) ∘ₗ projMinus V u v := TensorProduct.ext' fun p x ↦ by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply,
    octRightMul_tmul, projPlus_tmul, projMinus_tmul, TensorProduct.smul_tmul',
    ← TensorProduct.add_tmul, mul_u_mul_v_eq_frameSigma huv, frameSigma_eq_sub,
    LinearMap.sub_apply, qHatOct_def, qCheckOct_def]
  congr 1
  set pH := projHatH u v p
  set pB := projHatB u v p
  have hp : p = pH + pB := (LinearMap.congr_fun (projHatH_add_projHatB u v) p).symm
  rw [hp]
  simp only [add_mul, sub_mul, mul_add, mul_sub, mul_smul_comm, mul_one]; module
/-- On $W_+$ and $W_-$, $(w\lambda_1)\lambda_2$ equals $w(\lambda_1\lambda_2)$ and
$w(\lambda_2\lambda_1)$ respectively. -/
theorem octRightMul_comp_on_halves {u v lam₁ lam₂ : 𝕆} {μ₁ Q₁ μ₂ α β : ℝ}
    (huv : IsOrthonormalImagPair u v) (h₁ : lam₁ = μ₁ • (1 : 𝕆) + Q₁ • u)
    (h₂ : lam₂ = μ₂ • (1 : 𝕆) + α • u + β • v) :
    (∀ w ∈ halfPlus V u v, octRightMul V lam₂ (octRightMul V lam₁ w) =
      octRightMul V (lam₁ * lam₂) w) ∧
    (∀ w ∈ halfMinus V u v, octRightMul V lam₂ (octRightMul V lam₁ w) =
      octRightMul V (lam₂ * lam₁) w) := by
  have hcomp : octRightMul V lam₂ ∘ₗ octRightMul V lam₁ =
      octRightMul V (lam₁ * lam₂) ∘ₗ projPlus V u v +
        octRightMul V (lam₂ * lam₁) ∘ₗ projMinus V u v := by
    rw [octRightMul_comp_adapted_frame huv h₁ h₂, pencil_right_part_eq_halves huv,
      qHatOct_reducedCoords huv h₁ h₂, qCheckOct_reducedCoords huv h₁ h₂]
  have hpp (w : 𝕆 ⊗[ℝ] V) (hw : w ∈ halfPlus V u v) :
      projPlus V u v w = w ∧ projMinus V u v w = 0 :=
    ⟨proj_of_mem_self (range_projPlus (V := V) u v ▸ hw) (projPlus_comp_projPlus u v),
      proj_of_mem_zero (range_projPlus (V := V) u v ▸ hw) (projMinus_comp_projPlus u v)⟩
  have hpm (w : 𝕆 ⊗[ℝ] V) (hw : w ∈ halfMinus V u v) :
      projPlus V u v w = 0 ∧ projMinus V u v w = w :=
    ⟨proj_of_mem_zero (range_projMinus (V := V) u v ▸ hw) (projPlus_comp_projMinus u v),
      proj_of_mem_self (range_projMinus (V := V) u v ▸ hw) (projMinus_comp_projMinus u v)⟩
  exact ⟨fun w hw ↦ by simpa [(hpp w hw).1, (hpp w hw).2] using LinearMap.congr_fun hcomp w,
    fun w hw ↦ by simpa [(hpm w hw).1, (hpm w hw).2] using LinearMap.congr_fun hcomp w⟩
end TensorSignTwist
section PencilIdentities
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆)
/-- Every coefficient point $\mathbf{a} \in \mathbb{R}^4$ is realized by an octonion pair. -/
theorem exists_twoStepOp_eq_twoStepPencil {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) : ∃ lam₁ lam₂ : 𝕆, twoStepOp ι lam₁ lam₂ = twoStepPencil ι u v a := by
  obtain ⟨⟨μ₁, Q₁, μ₂, α, β⟩, ha⟩ := reducedCoords_surjective a
  exact ⟨μ₁ • (1 : 𝕆) + Q₁ • u, μ₂ • (1 : 𝕆) + α • u + β • v,
    ha ▸ twoStepOp_eq_twoStepPencil huv rfl rfl ι⟩
/-- Sign-twist form of the two-step pencil $P_{\mathbf{a}}$. -/
theorem twoStepPencil_eq_sign_twist {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    twoStepPencil ι u v a = structureOp ι - a 0 • LinearMap.id - a 1 • octRightMul V u -
      a 2 • octRightMul V v - a 3 • (octRightMul V (u * v) ∘ₗ (frameSigma u v).rTensor V) := by
  rw [twoStepPencil_def, octRightMul_v_comp_u huv]
/-- Halves identity $P_{\mathbf{a}} = h - R_{\hat{q}} \Pi_+ - R_{\check{q}} \Pi_-$. -/
theorem twoStepPencil_eq_halves {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    twoStepPencil ι u v a = structureOp ι - octRightMul V (qHatOct u v a) ∘ₗ projPlus V u v -
      octRightMul V (qCheckOct u v a) ∘ₗ projMinus V u v := by
  rw [twoStepPencil_def, sub_sub, sub_sub, sub_sub, ← add_assoc, ← add_assoc,
    pencil_right_part_eq_halves huv a, ← sub_sub]
/-- Halves identity for the reduced point of $(\lambda_1, \lambda_2)$. -/
theorem twoStepPencil_reducedCoords_eq_halves {u v lam₁ lam₂ : 𝕆} {μ₁ Q₁ μ₂ α β : ℝ}
    (huv : IsOrthonormalImagPair u v) (h₁ : lam₁ = μ₁ • (1 : 𝕆) + Q₁ • u)
    (h₂ : lam₂ = μ₂ • (1 : 𝕆) + α • u + β • v) :
    twoStepPencil ι u v (reducedCoords μ₁ Q₁ μ₂ α β) =
      structureOp ι - octRightMul V (lam₁ * lam₂) ∘ₗ projPlus V u v -
        octRightMul V (lam₂ * lam₁) ∘ₗ projMinus V u v := by
  rw [twoStepPencil_eq_halves ι huv, qHatOct_reducedCoords huv h₁ h₂,
    qCheckOct_reducedCoords huv h₁ h₂]
end PencilIdentities
end Papers.arxiv_2610_26613
